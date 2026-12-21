import OMAReductions.R_Green46_green_46_variants_lower_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Green46_green_46_variants_lower_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 states the same proposition as OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1.H1,
-- solved in proofs/Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H1.lean (LTS cbca755). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbca7557de8ea4239ee3de83b0393f888fadec57/proofs/Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)

/- Combined FGKMT lower-bound step assembled from the merged Landau--Page, Vaughan, and character-reduction components. Credits to the original authors. -/

-- Reduction Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H1.R1 of step Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @carterleffen. The reciprocal Abel summation and prime-counting Abel transfer lemmas
-- below are adapted from Jonas Whidden (kimihiro64), kimihiro64/bombieri-vinogradov, commit
-- 7a1748306e026825ed6a5555516cc2f28989b2ac (Apache-2.0).

/-!
# Reducing FGKMT Lemma 7.2 to Landau-Page, Vaughan mean value, and coprime character reduction

Reduces `OMA.R_Green46_green_46_variants_lower_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1` (FGKMT Lemma 7.2:
effective primes in arithmetic progressions on `(x / 2, x]` for moduli `q <= x ^ (1 / 3)`
coprime to a single exceptional modulus `B <= exp(c_1 sqrt(log x))` with exponential saving
`C x exp(-c_2 sqrt(log x))`) to three decoupled hypotheses:

* `H1`: Effective Landau-Page bound for individual nonprincipal primitive characters of modulus
  `d <= exp(c_1 sqrt(log x))` coprime to `B` with saving `exp(-c_2 sqrt(log x))` (`c_1 < c_2`).
* `H2`: Unconditional Vaughan cumulative mean-value estimate for primitive characters.
* `H3`: Unconditional coprime-filtered character orthogonality and induction to primitive
  conductors (preserving `Nat.Coprime q B -> Nat.Coprime d B`).

Inside `main`, reciprocal Abel summation handles the large conductor tail `(R, Q]` with
`R = floor(exp(c_1 sqrt(log x)))` and `Q = floor(x ^ (1 / 3))`, while finite Abel summation at
`x` and `x / 2` removes the von Mangoldt weight and nonprime prime powers via
`Chebyshev.psi_sub_theta_le`.
-/

namespace OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Finset Filter Real ArithmeticFunction
open scoped Classical

private lemma quadratic_div_boundary_le (a b c q r : ℝ)
    (ha : 0 ≤ a) (hr : 0 < r) (hrq : r ≤ q) :
    (a + b * q + c * q ^ 2) / q ≤ a / r + b + c * q := by
  have hq : 0 < q := hr.trans_le hrq
  have hId : (a + b * q + c * q ^ 2) / q = a / q + b + c * q := by
    field_simp [hq.ne']
  have hConst : a / q ≤ a / r := div_le_div_of_nonneg_left ha hr hrq
  rw [hId]
  linarith

private lemma quadratic_div_reciprocal_kernel_le (a b c k : ℝ) (hc : 0 ≤ c) (hk : 0 < k) :
    (a + b * k + c * k ^ 2) / (k * (k + 1)) ≤
      a / (k * (k + 1)) + b / (k + 1) + c := by
  have hk1 : 0 < k + 1 := by linarith
  have hId : (a + b * k + c * k ^ 2) / (k * (k + 1)) =
      a / (k * (k + 1)) + b / (k + 1) + c - c / (k + 1) := by
    field_simp [hk.ne', hk1.ne']
    ring
  have hRem : 0 ≤ c / (k + 1) := div_nonneg hc hk1.le
  rw [hId]
  linarith

private lemma mul_sub_reciprocal_eq_div_mul (a x : ℝ)
    (hx : x ≠ 0) (hx1 : x + 1 ≠ 0) :
    a * (1 / x - 1 / (x + 1)) = a / (x * (x + 1)) := by
  field_simp [hx, hx1]
  ring

private lemma sum_reciprocal_product_Ico {R Q : ℕ} (hR : 1 ≤ R) (hRQ : R ≤ Q) :
    ∑ k ∈ Finset.Ico R Q, (1 / ((k : ℝ) * ((k : ℝ) + 1))) = 1 / (R : ℝ) - 1 / (Q : ℝ) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    have hQ : 0 < Q := Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans hRQ)
    have hQReal : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hDiff : 1 / (Q : ℝ) - 1 / ((Q : ℝ) + 1) = 1 / ((Q : ℝ) * ((Q : ℝ) + 1)) := by
      simpa only [one_mul] using mul_sub_reciprocal_eq_div_mul 1 (Q : ℝ)
        (by positivity) (by positivity)
    rw [Finset.sum_Ico_succ_top hRQ, ih, ← hDiff]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_one_div_add_one_Ico_le {R Q : ℕ} (hR : 1 ≤ R) :
    ∑ k ∈ Finset.Ico R Q, (1 / ((k : ℝ) + 1)) ≤ 1 + Real.log (Q : ℝ) := by
  have hSub : Finset.Ico R Q ⊆ Finset.Icc 1 Q := by
    intro k hk
    exact Finset.mem_Icc.mpr ⟨hR.trans (Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩
  calc ∑ k ∈ Finset.Ico R Q, (1 / ((k : ℝ) + 1))
      ≤ ∑ k ∈ Finset.Ico R Q, (1 / (k : ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkPos : (0 : ℝ) < (k : ℝ) := by
          exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans (Finset.mem_Ico.mp hk).1))
        exact one_div_le_one_div_of_le hkPos (by linarith)
    _ ≤ ∑ k ∈ Finset.Icc 1 Q, (1 / (k : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
    _ = (harmonic Q : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ ≤ 1 + Real.log (Q : ℝ) := harmonic_le_one_add_log Q

private lemma sum_Ioc_mul_eq_abel (F g : ℕ → ℝ) {R Q : ℕ} (hRQ : R ≤ Q) :
    ∑ n ∈ Finset.Ioc R Q, F n * g n =
      (∑ n ∈ Finset.Icc 1 Q, F n) * g Q -
      (∑ n ∈ Finset.Icc 1 R, F n) * g R +
      ∑ k ∈ Finset.Ico R Q, (∑ n ∈ Finset.Icc 1 k, F n) * (g k - g (k + 1)) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    rw [Finset.sum_Ioc_succ_top hRQ, Finset.sum_Ico_succ_top hRQ,
      Finset.sum_Icc_succ_top (Nat.succ_pos Q), ih]
    ring

private lemma sum_Ioc_div_le_of_scaled_quadratic_partial_sums
    (F : ℕ → ℝ) (L a b c : ℝ) (hL : 0 ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hF : ∀ n, 0 ≤ F n)
    {R Q : ℕ} (hR : 1 ≤ R) (hRQ : R ≤ Q)
    (hBound : ∀ k : ℕ, 1 ≤ k → k ≤ Q →
      ∑ n ∈ Finset.Icc 1 k, F n ≤ L * (a + b * (k : ℝ) + c * (k : ℝ) ^ 2)) :
    ∑ n ∈ Finset.Ioc R Q, F n / (n : ℝ) ≤
      L * (2 * a / (R : ℝ) + b * (2 + Real.log (Q : ℝ)) + 2 * c * (Q : ℝ)) := by
  have hRReal : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hRQReal : (R : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hRQ
  have hAbel : ∑ n ∈ Finset.Ioc R Q, F n / (n : ℝ) =
      (∑ n ∈ Finset.Icc 1 Q, F n) / (Q : ℝ) -
      (∑ n ∈ Finset.Icc 1 R, F n) / (R : ℝ) +
      ∑ k ∈ Finset.Ico R Q, (∑ n ∈ Finset.Icc 1 k, F n) / ((k : ℝ) * ((k : ℝ) + 1)) := by
    have h0 := sum_Ioc_mul_eq_abel F (fun n => 1 / (n : ℝ)) hRQ
    simp only [mul_one_div] at h0
    rw [h0]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hkPos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans (Finset.mem_Ico.mp hk).1))
    simp only [Nat.cast_add, Nat.cast_one]
    exact mul_sub_reciprocal_eq_div_mul (∑ n ∈ Finset.Icc 1 k, F n) (k : ℝ)
      (by positivity) (by positivity)
  have hBoundary : (∑ n ∈ Finset.Icc 1 Q, F n) / (Q : ℝ) ≤
      L * (a / (R : ℝ) + b + c * (Q : ℝ)) := by
    have h1 := hBound Q (hR.trans hRQ) (le_refl Q)
    have h2 : (∑ n ∈ Finset.Icc 1 Q, F n) / (Q : ℝ) ≤
        L * ((a + b * (Q : ℝ) + c * (Q : ℝ) ^ 2) / (Q : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg Q)
    exact h2.trans (mul_le_mul_of_nonneg_left
      (quadratic_div_boundary_le a b c (Q : ℝ) (R : ℝ) ha hRReal hRQReal) hL)
  have hKernel : ∑ k ∈ Finset.Ico R Q, (∑ n ∈ Finset.Icc 1 k, F n) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
      L * (a / (R : ℝ) + b * (1 + Real.log (Q : ℝ)) + c * (Q : ℝ)) := by
    have hStep1 : ∑ k ∈ Finset.Ico R Q, (∑ n ∈ Finset.Icc 1 k, F n) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
        ∑ k ∈ Finset.Ico R Q,
          L * ((a + b * (k : ℝ) + c * (k : ℝ) ^ 2) / ((k : ℝ) * ((k : ℝ) + 1))) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (hBound k (hR.trans (Finset.mem_Ico.mp hk).1) (Finset.mem_Ico.mp hk).2.le)
        (by positivity)
    have hStep2 : ∑ k ∈ Finset.Ico R Q,
          (a + b * (k : ℝ) + c * (k : ℝ) ^ 2) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
        a / (R : ℝ) + b * (1 + Real.log (Q : ℝ)) + c * (Q : ℝ) := by
      have hPt : ∑ k ∈ Finset.Ico R Q,
            (a + b * (k : ℝ) + c * (k : ℝ) ^ 2) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
          ∑ k ∈ Finset.Ico R Q,
            (a / ((k : ℝ) * ((k : ℝ) + 1)) + b / ((k : ℝ) + 1) + c) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkPos : (0 : ℝ) < (k : ℝ) := by
          exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans (Finset.mem_Ico.mp hk).1))
        exact quadratic_div_reciprocal_kernel_le a b c (k : ℝ) hc hkPos
      have hRec : ∑ k ∈ Finset.Ico R Q, (1 / ((k : ℝ) * ((k : ℝ) + 1))) ≤ 1 / (R : ℝ) := by
        rw [sum_reciprocal_product_Ico hR hRQ]
        have : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
        linarith
      have hCard : ((Finset.Ico R Q).card : ℝ) ≤ (Q : ℝ) := by
        rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le Q R
      calc _ ≤ ∑ k ∈ Finset.Ico R Q,
              (a / ((k : ℝ) * ((k : ℝ) + 1)) + b / ((k : ℝ) + 1) + c) := hPt
        _ = a * (∑ k ∈ Finset.Ico R Q, 1 / ((k : ℝ) * ((k : ℝ) + 1))) +
            b * (∑ k ∈ Finset.Ico R Q, 1 / ((k : ℝ) + 1)) +
            ((Finset.Ico R Q).card : ℝ) * c := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              Finset.mul_sum, mul_one_div]
        _ ≤ a * (1 / (R : ℝ)) + b * (1 + Real.log (Q : ℝ)) + (Q : ℝ) * c :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hRec ha)
              (mul_le_mul_of_nonneg_left (sum_one_div_add_one_Ico_le hR) hb))
              (mul_le_mul_of_nonneg_right hCard hc)
        _ = a / (R : ℝ) + b * (1 + Real.log (Q : ℝ)) + c * (Q : ℝ) := by ring
    rw [← Finset.mul_sum] at hStep1
    exact hStep1.trans (mul_le_mul_of_nonneg_left hStep2 hL)
  have hDiscard : 0 ≤ (∑ n ∈ Finset.Icc 1 R, F n) / (R : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun n _ => hF n) (Nat.cast_nonneg R)
  have hComb : L * (a / (R : ℝ) + b + c * (Q : ℝ)) +
      L * (a / (R : ℝ) + b * (1 + Real.log (Q : ℝ)) + c * (Q : ℝ)) =
      L * (2 * a / (R : ℝ) + b * (2 + Real.log (Q : ℝ)) + 2 * c * (Q : ℝ)) := by ring
  rw [hAbel]
  linarith

private lemma sum_log_reciprocal_diff {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Finset.Ico 2 N, (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) =
      1 / Real.log 2 - 1 / Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, ih]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

private lemma abs_sum_primesLE_le_of_vonMangoldt {x : ℕ} (hx : 2 ≤ x) (f : ℕ → ℝ) (M : ℝ)
    (hf : ∀ n ≤ x, |f n| ≤ 1)
    (hM : ∀ t ≤ x, |∑ n ∈ Finset.Icc 1 t, f n * (Λ n : ℝ)| ≤ M) :
    |∑ p ∈ Nat.primesLE x, f p| ≤ (M + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2 := by
  let F : ℕ → ℝ := fun n => if n.Prime then f n * (Λ n : ℝ) else 0
  have hOne : F 1 = 0 := by simp [F]
  have hPart : ∀ k : ℕ, 1 ≤ k → k ≤ x →
      |∑ n ∈ Finset.Icc 1 k, F n| ≤ M + (Chebyshev.psi x - Chebyshev.theta x) := by
    intro k _ hk
    let S := (Finset.Icc 1 k).filter (fun n => ¬ n.Prime)
    let G : ℕ → ℝ := fun n => f n * (Λ n : ℝ)
    have hSplit : (∑ n ∈ Finset.Icc 1 k, F n) = (∑ n ∈ Finset.Icc 1 k, G n) - ∑ n ∈ S, G n := by
      rw [eq_sub_iff_add_eq, ← Finset.sum_filter (s := Finset.Icc 1 k) Nat.Prime G]
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    have hRem : |∑ n ∈ S, G n| ≤ Chebyshev.psi x - Chebyshev.theta x := by
      calc |∑ n ∈ S, G n|
          ≤ ∑ n ∈ S, |G n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ S, (Λ n : ℝ) := by
            apply Finset.sum_le_sum
            intro n hn
            dsimp only [G]
            rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
            exact mul_le_of_le_one_left vonMangoldt_nonneg
              (hf n ((Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2.trans hk))
        _ ≤ Chebyshev.psi x - Chebyshev.theta x := by
            rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
            apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
            intro n hn
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
            obtain ⟨hn1, hnk⟩ := Finset.mem_Icc.mp h1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hnk.trans hk⟩, h2⟩
    rw [hSplit]
    exact (abs_sub _ _).trans (add_le_add (hM k hk) hRem)
  have hAbel : ∑ n ∈ Finset.Icc 2 x, F n / Real.log (n : ℝ) =
      (∑ n ∈ Finset.Icc 1 x, F n) / Real.log (x : ℝ) +
      ∑ k ∈ Finset.Ico 2 x, (∑ n ∈ Finset.Icc 1 k, F n) *
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) := by
    have h0 := sum_Ioc_mul_eq_abel F (fun n => 1 / Real.log (n : ℝ)) hx
    have hInit : ∑ n ∈ Finset.Icc 1 2, F n = F 2 := by
      norm_num [Finset.sum_Icc_succ_top, hOne]
    have hIns : Finset.Icc 2 x = insert 2 (Finset.Ioc 2 x) := (Finset.Ioc_insert_left hx).symm
    calc ∑ n ∈ Finset.Icc 2 x, F n / Real.log (n : ℝ)
        = F 2 / Real.log (2 : ℝ) + ∑ n ∈ Finset.Ioc 2 x, F n * (1 / Real.log (n : ℝ)) := by
          rw [hIns, Finset.sum_insert (by simp)]
          congr 1
          apply Finset.sum_congr rfl
          intro n _; ring
      _ = F 2 / Real.log (2 : ℝ) +
          ((∑ n ∈ Finset.Icc 1 x, F n) * (1 / Real.log (x : ℝ)) -
           (∑ n ∈ Finset.Icc 1 2, F n) * (1 / Real.log (2 : ℝ)) +
           ∑ k ∈ Finset.Ico 2 x, (∑ n ∈ Finset.Icc 1 k, F n) *
             (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1))) := by
          congr 1; simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h0
      _ = _ := by rw [hInit]; ring
  have hTele : ∑ k ∈ Finset.Ico 2 x, (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) =
      1 / Real.log 2 - 1 / Real.log (x : ℝ) := sum_log_reciprocal_diff hx
  have hEq : ∑ n ∈ Finset.Icc 2 x, F n / Real.log (n : ℝ) = ∑ p ∈ Nat.primesLE x, f p := by
    rw [Nat.primesLE_eq_filter_Icc_two, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n.Prime
    · have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn.one_lt)
      simp [F, hn, vonMangoldt_apply_prime hn, hl.ne']
    · simp [F, hn]
  rw [← hEq, hAbel]
  set D : ℝ := M + (Chebyshev.psi x - Chebyshev.theta x)
  have hLogx : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  calc |(∑ n ∈ Finset.Icc 1 x, F n) / Real.log (x : ℝ) +
        ∑ k ∈ Finset.Ico 2 x, (∑ n ∈ Finset.Icc 1 k, F n) *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1))|
      ≤ |(∑ n ∈ Finset.Icc 1 x, F n) / Real.log (x : ℝ)| +
        |∑ k ∈ Finset.Ico 2 x, (∑ n ∈ Finset.Icc 1 k, F n) *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1))| := abs_add_le _ _
    _ ≤ D / Real.log (x : ℝ) +
        ∑ k ∈ Finset.Ico 2 x, D * (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) := by
        apply add_le_add
        · rw [abs_div, abs_of_pos hLogx]
          exact div_le_div_of_nonneg_right (hPart x (by omega) (le_refl x)) hLogx.le
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          obtain ⟨hk2, hkx⟩ := Finset.mem_Ico.mp hk
          have hkLog : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
          have hDiff : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hkLog
              (Real.log_le_log (by positivity) (by linarith)))
          rw [abs_mul, abs_of_nonneg hDiff]
          exact mul_le_mul_of_nonneg_right (hPart k (by omega) hkx.le) hDiff
    _ = D / Real.log 2 := by
        rw [← Finset.mul_sum, hTele]
        ring

private lemma psi_sub_theta_mono {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.psi a - Chebyshev.theta a ≤ Chebyshev.psi b - Chebyshev.theta b := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.psi_sub_theta_eq_sum_not_prime,
    Nat.floor_natCast, Nat.floor_natCast]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro n hn
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
  obtain ⟨h0, ha⟩ := Finset.mem_Ioc.mp h1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h0, ha.trans hab⟩, h2⟩

private lemma poly_log_le_exp_sqrt (k : ℕ) {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ∀ᶠ x : ℕ in atTop, K * (Real.log (x : ℝ)) ^ k ≤ Real.exp (a * √(Real.log (x : ℝ))) := by
  have hu : Tendsto (fun x : ℕ => √(Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun u : ℝ => (a * u) ^ (2 * k) * Real.exp (-(a * u))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * k)).comp
      (tendsto_id.const_mul_atTop ha)
  have h2 : Tendsto (fun u : ℝ => (|K| / a ^ (2 * k)) * ((a * u) ^ (2 * k) * Real.exp (-(a * u))))
      atTop (nhds 0) := by
    simpa using h1.const_mul (|K| / a ^ (2 * k))
  filter_upwards [hu.eventually (h2.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (1 : ℝ))]
    with x hsmall hL1
  dsimp only [Function.comp_apply] at hL1
  set L : ℝ := Real.log (x : ℝ)
  set u : ℝ := √L
  have hL_nn : 0 ≤ L := by linarith only [hL1]
  have hu2 : u ^ (2 * k) = L ^ k := by
    rw [pow_mul, Real.sq_sqrt hL_nn]
  have hRewrite : (|K| / a ^ (2 * k)) * ((a * u) ^ (2 * k) * Real.exp (-(a * u))) =
      |K| * L ^ k / Real.exp (a * u) := by
    rw [mul_pow, ← hu2, Real.exp_neg]
    field_simp [(pow_pos ha (2 * k)).ne', (Real.exp_pos (a * u)).ne']
  rw [hRewrite] at hsmall
  have h3 : |K| * L ^ k ≤ Real.exp (a * u) := by
    have := (div_le_iff₀ (Real.exp_pos (a * u))).mp hsmall
    linarith only [this]
  have h4 : K * L ^ k ≤ |K| * L ^ k :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg hL_nn k)
  exact h4.trans h3

private lemma rpow_five_sixths_le_exp_sqrt {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      K * (Real.log (x : ℝ)) ^ 6 * (x : ℝ) ^ (5 / 6 : ℝ) ≤
        (x : ℝ) * Real.exp (-a * √(Real.log (x : ℝ))) := by
  have h1 : ∀ᶠ x : ℕ in atTop,
      K * (Real.log (x : ℝ)) ^ 6 ≤ Real.exp (a * √(Real.log (x : ℝ))) :=
    poly_log_le_exp_sqrt 6 ha K
  have hL : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun x : ℕ => √(Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hL
  filter_upwards [h1,
    hL.eventually (eventually_ge_atTop (1 : ℝ)),
    hsqrt.eventually (eventually_ge_atTop (12 * a)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 : ℝ))]
    with x hpoly hL1 hsq hx2
  set X : ℝ := (x : ℝ)
  set L : ℝ := Real.log X
  have hXpos : 0 < X := by linarith only [hx2]
  have hLpos : 0 < L := by linarith only [hL1]
  have h2a_le : 2 * a * √L ≤ (1 / 6 : ℝ) * L := by
    have hsq2 : √L * √L = L := Real.mul_self_sqrt hLpos.le
    nlinarith only [hsq, hsq2, ha]
  have hexp : Real.exp (2 * a * √L) ≤ X ^ (1 / 6 : ℝ) := by
    have h3 : Real.exp (2 * a * √L) ≤ Real.exp ((1 / 6 : ℝ) * L) := Real.exp_le_exp.mpr h2a_le
    have h4 : Real.exp ((1 / 6 : ℝ) * L) = X ^ (1 / 6 : ℝ) := by
      rw [Real.rpow_def_of_pos hXpos, mul_comm]
    rwa [h4] at h3
  have h56 : X ^ (5 / 6 : ℝ) * X ^ (1 / 6 : ℝ) = X := by
    rw [← Real.rpow_add hXpos]; norm_num
  have hstep1 : K * L ^ 6 * X ^ (5 / 6 : ℝ) ≤ Real.exp (a * √L) * X ^ (5 / 6 : ℝ) :=
    mul_le_mul_of_nonneg_right hpoly (by positivity)
  have hstep2 : Real.exp (a * √L) * Real.exp (a * √L) = Real.exp (2 * a * √L) := by
    rw [← Real.exp_add]; congr 1; ring
  have hstep3 : Real.exp (a * √L) * X ^ (5 / 6 : ℝ) ≤ X * Real.exp (-a * √L) := by
    have hpos := Real.exp_pos (a * √L)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos]
    calc Real.exp (a * √L) * X ^ (5 / 6 : ℝ) * Real.exp (a * √L)
        = X ^ (5 / 6 : ℝ) * Real.exp (2 * a * √L) := by rw [← hstep2]; ring
      _ ≤ X ^ (5 / 6 : ℝ) * X ^ (1 / 6 : ℝ) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = X := h56
  exact hstep1.trans hstep3

def H1 : Prop :=
  ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ 0 < C ∧ ∀ᶠ x : ℕ in Filter.atTop,
    ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ (B : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) ∧
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) → Nat.Coprime d B →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
          ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤
            C * (x : ℝ) * Real.exp (-c₂ * √(Real.log x))

def H2 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x + 1)).sup' (by simp) (fun y => ‖∑ n ∈ Finset.Icc 1 y,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∃ C > (0 : ℝ), ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
    ∑ d ∈ Finset.Icc 1 k, (d : ℝ) * P x d ≤ (C * Real.log ((x : ℝ) * k) ^ 3) *
      (x + (x : ℝ) ^ (5 / 6 : ℝ) * k + (x : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ 2)

def H3 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x + 1)).sup' (by simp) (fun y => ‖∑ n ∈ Finset.Icc 1 y,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∀ x Q B : ℕ, 2 < x → ∃ M : ℕ → ℝ,
    (∀ q ∈ Finset.Icc 1 Q, ∀ a : (ZMod q)ˣ, ∀ t ≤ x,
      |∑ n ∈ Finset.Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1 : ℝ) else 0)
        - 1 / (q.totient : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ)| ≤ M q) ∧
    ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q B), M q ≤
      (1 + Real.log Q) ^ 2 * (∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d B), P x d) +
      (Q : ℝ) * Real.log Q * Real.log x / Real.log 2

theorem main : H1 → H2 → H3 → OMA.R_Green46_green_46_variants_lower_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro hLP hVaugh hChar
  obtain ⟨c₁, c₂, C₁, hc₁, hc₁₂, hC₁, hLP_ev⟩ := hLP
  obtain ⟨V, hV, hvaughan⟩ := hVaugh
  set δ : ℝ := min (c₂ - c₁) c₁ with hδ_def
  have hδ_pos : 0 < δ := lt_min (by linarith) hc₁
  have hδ_le1 : δ ≤ c₂ - c₁ := min_le_left _ _
  have hδ_le2 : δ ≤ c₁ := min_le_right _ _
  set c₂' : ℝ := δ / 4 with hc₂'_def
  have hc₂'_pos : 0 < c₂' := by positivity
  refine ⟨c₁, c₂', 1, hc₁, hc₂'_pos, one_pos, ?_⟩
  have hL : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp_c1 : Tendsto (fun x : ℕ => Real.exp (c₁ * √(Real.log (x : ℝ)))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((Real.tendsto_sqrt_atTop.comp hL).const_mul_atTop hc₁)
  let hK1 : ℝ := (2 / Real.log 2) * 4 * (C₁ + 32 * V) * 4
  let hK2 : ℝ := (2 / Real.log 2) * (4 * (8 * V * 4) + 1 / Real.log 2 + 2) * 4
  filter_upwards [hLP_ev,
    eventually_ge_atTop 100,
    hL.eventually (eventually_ge_atTop (4 : ℝ)),
    hexp_c1.eventually (eventually_ge_atTop (4 : ℝ)),
    poly_log_le_exp_sqrt 5 (a := 3 * δ / 4) (by positivity) hK1,
    rpow_five_sixths_le_exp_sqrt (a := c₂') hc₂'_pos hK2]
    with x hxLP hx100 hL4 hexp4 hDom1 hDom2
  obtain ⟨B, hBprime, hBbound, hLP_x⟩ := hxLP
  set X : ℝ := (x : ℝ)
  set L : ℝ := Real.log X
  set Q : ℕ := ⌊X ^ (1 / 3 : ℝ)⌋₊
  set R : ℕ := ⌊Real.exp (c₁ * √L)⌋₊
  have hXpos : 0 < X := Nat.cast_pos.mpr (by omega)
  have hX1 : (1 : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast (by omega : 1 ≤ x)
  have hLpos : 0 < L := by linarith only [hL4]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let P (d : ℕ) : ℝ := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x + 1)).sup' (by simp) (fun y => ‖∑ n ∈ Finset.Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  have hP_nn : ∀ d : ℕ, 0 ≤ P d := fun d => by
    dsimp only [P]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro χ _
    exact (norm_nonneg _).trans (Finset.le_sup' (fun y => ‖∑ n ∈ Finset.Icc 1 y,
      (Λ n : ℂ) * χ (n : ZMod d)‖) (by simp : 0 ∈ Finset.range (x + 1)))
  have hR_le : (R : ℝ) ≤ Real.exp (c₁ * √L) := Nat.floor_le (Real.exp_pos _).le
  have hR_ge_half : Real.exp (c₁ * √L) / 2 ≤ (R : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp (c₁ * √L))
    linarith only [hlt, hexp4]
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ (R : ℝ) := by linarith only [hR_ge_half, hexp4]
    exact_mod_cast this
  have hQ_le : (Q : ℝ) ≤ X ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hQ_le_X : (Q : ℝ) ≤ X := hQ_le.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 3 : ℝ) ≤ 1))
  have hlogQ_le : Real.log (Q : ℝ) ≤ L := by
    by_cases hQ0 : Q = 0
    · simp [hQ0, hLpos.le]
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hQ0) hQ_le_X
  have h1logQ_sq : (1 + Real.log (Q : ℝ)) ^ 2 ≤ 4 * L ^ 2 := by
    have h1 : 0 ≤ Real.log (Q : ℝ) := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hQ0)
    have h2 : 1 + Real.log (Q : ℝ) ≤ 2 * L := by linarith only [hlogQ_le, hL4]
    have h3 : 0 ≤ 1 + Real.log (Q : ℝ) := by linarith only [h1]
    nlinarith only [h2, h3]
  have hSmall : ∑ d ∈ (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B), P d ≤
      C₁ * X * Real.exp (-δ * √L) := by
    have hEach : ∀ d ∈ (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B),
        P d ≤ C₁ * X * Real.exp (-c₂ * √L) := by
      intro d hd
      obtain ⟨hdIcc, hdCop⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1, hdR⟩ := Finset.mem_Icc.mp hdIcc
      have hd_le_exp : (d : ℝ) ≤ Real.exp (c₁ * √L) :=
        (Nat.cast_le.mpr hdR).trans hR_le
      have htot_pos : (0 : ℝ) < (d.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
      dsimp only [P]
      rw [div_le_iff₀ htot_pos]
      set T_d := (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1
      have hcard : T_d.card ≤ d.totient := by
        have h1 := Finset.card_le_univ T_d
        have : NeZero d := ⟨by omega⟩
        simpa only [← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using h1
      calc ∑ χ ∈ T_d, (Finset.range (x + 1)).sup' (by simp)
            (fun y => ‖∑ n ∈ Finset.Icc 1 y, (Λ n : ℂ) * χ (n : ZMod d)‖)
          ≤ ∑ _χ ∈ T_d, (C₁ * X * Real.exp (-c₂ * √L)) := by
            apply Finset.sum_le_sum
            intro χ hχ
            apply Finset.sup'_le
            intro y hy
            have hprim := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hχ)).2
            have hne1 := (Finset.mem_erase.mp hχ).1
            exact hLP_x d hd1 hd_le_exp hdCop χ hprim hne1 y (by have := Finset.mem_range.mp hy; omega)
        _ = (T_d.card : ℝ) * (C₁ * X * Real.exp (-c₂ * √L)) := by simp
        _ ≤ (d.totient : ℝ) * (C₁ * X * Real.exp (-c₂ * √L)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = C₁ * X * Real.exp (-c₂ * √L) * (d.totient : ℝ) := by ring
    have hSum : ∑ d ∈ (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B), P d ≤
        (R : ℝ) * (C₁ * X * Real.exp (-c₂ * √L)) := by
      have h1 := Finset.sum_le_sum hEach
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard_le : (((Finset.Icc 1 R).filter (fun d => Nat.Coprime d B)).card : ℝ) ≤ (R : ℝ) := by
        have h2 : ((Finset.Icc 1 R).filter (fun d => Nat.Coprime d B)).card ≤ (Finset.Icc 1 R).card :=
          Finset.card_filter_le _ _
        rw [Nat.card_Icc, Nat.add_sub_cancel] at h2
        exact_mod_cast h2
      exact h1.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
    have hExp : Real.exp (c₁ * √L) * Real.exp (-c₂ * √L) ≤ Real.exp (-δ * √L) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsqrt_nn : 0 ≤ √L := Real.sqrt_nonneg L
      nlinarith only [hδ_le1, hsqrt_nn]
    calc ∑ d ∈ (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B), P d
        ≤ Real.exp (c₁ * √L) * (C₁ * X * Real.exp (-c₂ * √L)) :=
          hSum.trans (mul_le_mul_of_nonneg_right hR_le (by positivity))
      _ = C₁ * X * (Real.exp (c₁ * √L) * Real.exp (-c₂ * √L)) := by ring
      _ ≤ C₁ * X * Real.exp (-δ * √L) := mul_le_mul_of_nonneg_left hExp (by positivity)
  have hTotalPrim : ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d B), P d ≤
      (C₁ + 32 * V) * L ^ 3 * X * Real.exp (-δ * √L) +
      8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ) := by
    by_cases hRQ : R ≤ Q
    · have hSplit : (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d B) ⊆
          ((Finset.Icc 1 R).filter (fun d => Nat.Coprime d B)) ∪ Finset.Ioc R Q := by
        intro d hd
        obtain ⟨hdIcc, hdCop⟩ := Finset.mem_filter.mp hd
        obtain ⟨hd1, hdQ⟩ := Finset.mem_Icc.mp hdIcc
        rw [Finset.mem_union]
        by_cases hdR : d ≤ R
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdR⟩, hdCop⟩)
        · exact Or.inr (Finset.mem_Ioc.mpr ⟨by omega, hdQ⟩)
      have hDisj : Disjoint ((Finset.Icc 1 R).filter (fun d => Nat.Coprime d B)) (Finset.Ioc R Q) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).2
        have hgt := (Finset.mem_Ioc.mp hd2).1
        omega
      have hSub : ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d B), P d ≤
          (∑ d ∈ (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B), P d) +
          ∑ d ∈ Finset.Ioc R Q, P d := by
        calc _ ≤ ∑ d ∈ ((Finset.Icc 1 R).filter (fun d => Nat.Coprime d B)) ∪ Finset.Ioc R Q, P d :=
              Finset.sum_le_sum_of_subset_of_nonneg hSplit (fun d _ _ => hP_nn d)
          _ = _ := Finset.sum_union hDisj
      have hQ1 : 1 ≤ Q := hR1.trans hRQ
      have hlogXQ : Real.log (X * (Q : ℝ)) ≤ 2 * L := by
        have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
        rw [Real.log_mul hXpos.ne' hQpos.ne']
        linarith only [hlogQ_le]
      have hlogXQ_nn : 0 ≤ Real.log (X * (Q : ℝ)) := by
        have hQ1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
        exact Real.log_nonneg (by nlinarith only [hX1, hQ1R])
      have hTail : ∑ d ∈ Finset.Ioc R Q, P d ≤
          (V * (2 * L) ^ 3) * (2 * X / (R : ℝ) + X ^ (5 / 6 : ℝ) * (2 + L) + 2 * X ^ (1 / 2 : ℝ) * (Q : ℝ)) := by
        have hCut : ∑ d ∈ Finset.Ioc R Q, P d = ∑ d ∈ Finset.Ioc R Q, ((d : ℝ) * P d) / (d : ℝ) := by
          apply Finset.sum_congr rfl
          intro d hd
          have hdpos : (0 : ℝ) < (d : ℝ) := by
            have := (Finset.mem_Ioc.mp hd).1
            exact_mod_cast (by omega : 0 < d)
          field_simp [hdpos.ne']
        rw [hCut]
        have hAbel := sum_Ioc_div_le_of_scaled_quadratic_partial_sums
          (fun d => (d : ℝ) * P d) (V * Real.log (X * (Q : ℝ)) ^ 3) X (X ^ (5 / 6 : ℝ)) (X ^ (1 / 2 : ℝ))
          (by positivity) hXpos.le (by positivity) (by positivity)
          (fun d => mul_nonneg (Nat.cast_nonneg d) (hP_nn d)) hR1 hRQ
          (fun k hk hkQ => by
            have hv := hvaughan x k (by omega) hk
            have hlogk : Real.log (X * (k : ℝ)) ≤ Real.log (X * (Q : ℝ)) := by
              apply Real.log_le_log (by positivity)
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkQ) hXpos.le
            have hlogk_nn : 0 ≤ Real.log (X * (k : ℝ)) := by
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              exact Real.log_nonneg (by nlinarith only [hX1, hk1])
            have hpow3 : Real.log (X * (k : ℝ)) ^ 3 ≤ Real.log (X * (Q : ℝ)) ^ 3 :=
              pow_le_pow_left₀ hlogk_nn hlogk 3
            exact hv.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow3 hV.le) (by positivity)))
        refine hAbel.trans ?_
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogXQ_nn hlogXQ 3) hV.le
        · have h1 : 2 + Real.log (Q : ℝ) ≤ 2 + L := by linarith only [hlogQ_le]
          have h2 : X ^ (5 / 6 : ℝ) * (2 + Real.log (Q : ℝ)) ≤ X ^ (5 / 6 : ℝ) * (2 + L) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith only [h2]
        · have hQ_nn : 0 ≤ 2 + Real.log (Q : ℝ) := by
            have h1 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1)
            linarith only [h1]
          positivity
        · positivity
      have hTerm1 : 2 * X / (R : ℝ) ≤ 4 * X * Real.exp (-δ * √L) := by
        have h1 : 2 * X / (R : ℝ) ≤ 2 * X / (Real.exp (c₁ * √L) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hR_ge_half
        have h2 : 2 * X / (Real.exp (c₁ * √L) / 2) = 4 * X * Real.exp (-c₁ * √L) := by
          rw [neg_mul, Real.exp_neg]; field_simp [(Real.exp_pos _).ne']; ring
        have h3 : Real.exp (-c₁ * √L) ≤ Real.exp (-δ * √L) := by
          apply Real.exp_le_exp.mpr
          have := Real.sqrt_nonneg L
          nlinarith only [hδ_le2, this]
        calc 2 * X / (R : ℝ) ≤ 4 * X * Real.exp (-c₁ * √L) := h1.trans_eq h2
          _ ≤ 4 * X * Real.exp (-δ * √L) := mul_le_mul_of_nonneg_left h3 (by positivity)
      have hTerm23 : X ^ (5 / 6 : ℝ) * (2 + L) + 2 * X ^ (1 / 2 : ℝ) * (Q : ℝ) ≤
          4 * L * X ^ (5 / 6 : ℝ) := by
        have hXQ : X ^ (1 / 2 : ℝ) * (Q : ℝ) ≤ X ^ (5 / 6 : ℝ) := by
          calc X ^ (1 / 2 : ℝ) * (Q : ℝ)
              ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hQ_le (by positivity)
            _ = X ^ (5 / 6 : ℝ) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
        have h56_nn : 0 ≤ X ^ (5 / 6 : ℝ) := by positivity
        nlinarith only [hXQ, hL4, h56_nn]
      have hTail2 : ∑ d ∈ Finset.Ioc R Q, P d ≤
          32 * V * L ^ 3 * X * Real.exp (-δ * √L) + 8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ) := by
        have hStep : (V * (2 * L) ^ 3) * (2 * X / (R : ℝ) + X ^ (5 / 6 : ℝ) * (2 + L) + 2 * X ^ (1 / 2 : ℝ) * (Q : ℝ)) ≤
            (V * (2 * L) ^ 3) * (4 * X * Real.exp (-δ * √L) + 4 * L * X ^ (5 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hTerm1, hTerm23]) (by positivity)
        have hEq : (V * (2 * L) ^ 3) * (4 * X * Real.exp (-δ * √L) + 4 * L * X ^ (5 / 6 : ℝ)) =
            32 * V * L ^ 3 * X * Real.exp (-δ * √L) + 8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ) := by ring
        linarith only [hTail, hStep, hEq]
      have hL3_ge1 : (1 : ℝ) ≤ L ^ 3 := by
        have : (1 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL4]) 3
        linarith only [this]
      have hSmall2 : C₁ * X * Real.exp (-δ * √L) ≤ C₁ * L ^ 3 * X * Real.exp (-δ * √L) := by
        have := mul_le_mul_of_nonneg_left hL3_ge1 (show 0 ≤ C₁ * X * Real.exp (-δ * √L) by positivity)
        linarith only [this]
      linarith only [hSub, hSmall, hSmall2, hTail2]
    · have hSub : (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d B) ⊆
          (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B) := by
        apply Finset.filter_subset_filter
        exact Finset.Icc_subset_Icc_right (by omega)
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun d _ _ => hP_nn d)).trans hSmall
      have hL3_ge1 : (1 : ℝ) ≤ L ^ 3 := by
        have : (1 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL4]) 3
        linarith only [this]
      have h2 : C₁ * X * Real.exp (-δ * √L) ≤ C₁ * L ^ 3 * X * Real.exp (-δ * √L) := by
        have := mul_le_mul_of_nonneg_left hL3_ge1 (show 0 ≤ C₁ * X * Real.exp (-δ * √L) by positivity)
        linarith only [this]
      have hExtra1 : 0 ≤ 32 * V * L ^ 3 * X * Real.exp (-δ * √L) := by positivity
      have hExtra2 : 0 ≤ 8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ) := by positivity
      linarith only [h1, h2, hExtra1, hExtra2]
  obtain ⟨Mψ, hMψ_pt, hMψ_sum⟩ := hChar x Q B (by omega)
  let M : ℕ → ℝ := fun q => (2 * Mψ q + 2 * (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2
  refine ⟨B, hBprime, hBbound, M, ?_, ?_⟩
  · intro q hq _ a
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have htot1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
    let f : ℕ → ℝ := fun n =>
      (if (n : ZMod q) = (a : ZMod q) then (1 : ℝ) else 0) - 1 / (q.totient : ℝ)
    have hf_abs : ∀ n : ℕ, |f n| ≤ 1 := fun n => by
      dsimp only [f]
      have hinv_nn : (0 : ℝ) ≤ 1 / (q.totient : ℝ) := by positivity
      have hinv_le : 1 / (q.totient : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith only [htot1])]; exact htot1
      split_ifs
      · rw [abs_le]; constructor <;> linarith only [hinv_nn, hinv_le]
      · rw [abs_le]; constructor <;> linarith only [hinv_nn, hinv_le]
    have hAb1 := abs_sum_primesLE_le_of_vonMangoldt (by omega : 2 ≤ x) f (Mψ q)
      (fun n _ => hf_abs n) (fun t ht => hMψ_pt q hq a t ht)
    have hAb2 := abs_sum_primesLE_le_of_vonMangoldt (by omega : 2 ≤ x / 2) f (Mψ q)
      (fun n _ => hf_abs n) (fun t ht => hMψ_pt q hq a t (ht.trans (Nat.div_le_self x 2)))
    have hSub_eq : (∑ p ∈ Nat.primesLE x, f p) - (∑ p ∈ Nat.primesLE (x / 2), f p) =
        (((Finset.Ioc (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card : ℝ) -
        (((Finset.Ioc (x / 2) x).filter Nat.Prime).card : ℝ) / (q.totient : ℝ) := by
      have hIoc : Nat.primesLE x = Nat.primesLE (x / 2) ∪ (Finset.Ioc (x / 2) x).filter Nat.Prime := by
        ext p
        simp only [Nat.mem_primesLE, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨hp1, hp2⟩
          by_cases hle : p ≤ x / 2
          · exact Or.inl ⟨hle, hp2⟩
          · exact Or.inr ⟨⟨by omega, hp1⟩, hp2⟩
        · rintro (⟨h1, h2⟩ | ⟨⟨_, h2⟩, h3⟩)
          · exact ⟨by omega, h2⟩
          · exact ⟨h2, h3⟩
      have hDisj : Disjoint (Nat.primesLE (x / 2)) ((Finset.Ioc (x / 2) x).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Nat.mem_primesLE.mp hp1).1
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
        omega
      rw [hIoc, Finset.sum_union hDisj, add_sub_cancel_left]
      dsimp only [f]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      congr 1
      rw [Finset.sum_boole, Finset.filter_filter]
    have hMono := psi_sub_theta_mono (Nat.div_le_self x 2)
    have hAb2' : |∑ p ∈ Nat.primesLE (x / 2), f p| ≤
        (Mψ q + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2 :=
      hAb2.trans (div_le_div_of_nonneg_right (by linarith only [hMono]) hlog2_pos.le)
    rw [← hSub_eq]
    have hTri := (abs_sub _ _).trans (add_le_add hAb1 hAb2')
    have hEqM : (Mψ q + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2 +
        (Mψ q + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2 = M q := by
      dsimp only [M]; ring
    linarith only [hTri, hEqM]
  · set S := (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q B)
    have hCard_S : (S.card : ℝ) ≤ (Q : ℝ) := by
      have h1 : S.card ≤ (Finset.Icc 1 Q).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact_mod_cast h1
    have hPsiTh : Chebyshev.psi x - Chebyshev.theta x ≤ 2 * √X * L :=
      Chebyshev.psi_sub_theta_le hX1
    have hSumM : ∑ q ∈ S, M q ≤
        (2 / Real.log 2) * (∑ q ∈ S, Mψ q) + (2 / Real.log 2) * (Q : ℝ) * (2 * √X * L) := by
      have hEq : ∑ q ∈ S, M q =
          (2 / Real.log 2) * (∑ q ∈ S, Mψ q) +
          (2 / Real.log 2) * (S.card : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := by
        dsimp only [M]
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hEq]
      have hPsiTh_nn : 0 ≤ Chebyshev.psi x - Chebyshev.theta x := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
        exact Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
      have h1 : (S.card : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) ≤ (Q : ℝ) * (2 * √X * L) :=
        mul_le_mul hCard_S hPsiTh hPsiTh_nn (Nat.cast_nonneg Q)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / Real.log 2 by positivity)
      linarith only [h2]
    have hQ_sqrt : (Q : ℝ) * (2 * √X * L) ≤ 2 * L ^ 6 * X ^ (5 / 6 : ℝ) := by
      have hQX : (Q : ℝ) * √X ≤ X ^ (5 / 6 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc (Q : ℝ) * X ^ (1 / 2 : ℝ)
            ≤ X ^ (1 / 3 : ℝ) * X ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hQ_le (by positivity)
          _ = X ^ (5 / 6 : ℝ) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
      have hL6 : L ≤ L ^ 6 := by
        have hL5_1 : (1 : ℝ) ≤ L ^ 5 := by
          have : (1 : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL4]) 5
          linarith only [this]
        have : L * 1 ≤ L * L ^ 5 := mul_le_mul_of_nonneg_left hL5_1 hLpos.le
        linarith only [this]
      calc (Q : ℝ) * (2 * √X * L) = 2 * L * ((Q : ℝ) * √X) := by ring
        _ ≤ 2 * L ^ 6 * X ^ (5 / 6 : ℝ) := mul_le_mul (by linarith only [hL6]) hQX (by positivity) (by positivity)
    have hQloglog : (Q : ℝ) * Real.log (Q : ℝ) * L / Real.log 2 ≤
        (1 / Real.log 2) * L ^ 6 * X ^ (5 / 6 : ℝ) := by
      have hQ_56 : (Q : ℝ) ≤ X ^ (5 / 6 : ℝ) := hQ_le.trans
        (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 3 : ℝ) ≤ 5 / 6))
      have hL2_6 : L ^ 2 ≤ L ^ 6 := by
        have hL4_1 : (1 : ℝ) ≤ L ^ 4 := by
          have : (1 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL4]) 4
          linarith only [this]
        have : L ^ 2 * 1 ≤ L ^ 2 * L ^ 4 := mul_le_mul_of_nonneg_left hL4_1 (sq_nonneg L)
        linarith only [this]
      have hQL : (Q : ℝ) * Real.log (Q : ℝ) * L ≤ L ^ 6 * X ^ (5 / 6 : ℝ) := by
        have h1 : (Q : ℝ) * Real.log (Q : ℝ) * L ≤ (Q : ℝ) * L * L := by
          have := mul_le_mul_of_nonneg_left hlogQ_le (Nat.cast_nonneg Q)
          exact mul_le_mul_of_nonneg_right this hLpos.le
        have h2 : (Q : ℝ) * L * L = L ^ 2 * (Q : ℝ) := by ring
        have h3 : L ^ 2 * (Q : ℝ) ≤ L ^ 6 * X ^ (5 / 6 : ℝ) :=
          mul_le_mul hL2_6 hQ_56 (Nat.cast_nonneg Q) (by positivity)
        linarith only [h1, h2, h3]
      have hdiv := div_le_div_of_nonneg_right hQL hlog2_pos.le
      have heq : L ^ 6 * X ^ (5 / 6 : ℝ) / Real.log 2 = (1 / Real.log 2) * L ^ 6 * X ^ (5 / 6 : ℝ) := by ring
      linarith only [hdiv, heq]
    have hSumMψ : ∑ q ∈ S, Mψ q ≤
        4 * (C₁ + 32 * V) * L ^ 5 * X * Real.exp (-δ * √L) +
        (4 * (8 * V * 4) + 1 / Real.log 2) * L ^ 6 * X ^ (5 / 6 : ℝ) := by
      have h1 := hMψ_sum
      have hP_nonneg : 0 ≤ ∑ d ∈ S, P d := Finset.sum_nonneg fun d _ => hP_nn d
      have h2 : (1 + Real.log (Q : ℝ)) ^ 2 * (∑ d ∈ S, P d) ≤
          4 * L ^ 2 * ((C₁ + 32 * V) * L ^ 3 * X * Real.exp (-δ * √L) +
            8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ)) :=
        mul_le_mul h1logQ_sq hTotalPrim hP_nonneg (by positivity)
      have hExpand : 4 * L ^ 2 * ((C₁ + 32 * V) * L ^ 3 * X * Real.exp (-δ * √L) +
            8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ)) =
          4 * (C₁ + 32 * V) * L ^ 5 * X * Real.exp (-δ * √L) +
          4 * (8 * V * 4) * L ^ 6 * X ^ (5 / 6 : ℝ) := by ring
      linarith only [h1, h2, hExpand, hQloglog]
    have hBig1 : (2 / Real.log 2) * (4 * (C₁ + 32 * V) * L ^ 5 * X * Real.exp (-δ * √L)) ≤
        (1 / 4 : ℝ) * X * Real.exp (-c₂' * √L) := by
      have hFactor : (2 / Real.log 2) * 4 * (C₁ + 32 * V) * 4 * L ^ 5 ≤ Real.exp ((3 * δ / 4) * √L) := hDom1
      have hExpComb : Real.exp ((3 * δ / 4) * √L) * Real.exp (-δ * √L) = Real.exp (-c₂' * √L) := by
        rw [← Real.exp_add]; congr 1; dsimp only [c₂']; ring
      have hMul := mul_le_mul_of_nonneg_right hFactor (show 0 ≤ X * Real.exp (-δ * √L) by positivity)
      have hLhs : (2 / Real.log 2) * (4 * (C₁ + 32 * V) * L ^ 5 * X * Real.exp (-δ * √L)) * 4 =
          (2 / Real.log 2) * 4 * (C₁ + 32 * V) * 4 * L ^ 5 * (X * Real.exp (-δ * √L)) := by ring
      have hRhs : Real.exp ((3 * δ / 4) * √L) * (X * Real.exp (-δ * √L)) = X * Real.exp (-c₂' * √L) := by
        rw [← hExpComb]; ring
      linarith only [hMul, hLhs, hRhs]
    have hBig2 : (2 / Real.log 2) * ((4 * (8 * V * 4) + 1 / Real.log 2) * L ^ 6 * X ^ (5 / 6 : ℝ)) +
        (2 / Real.log 2) * (2 * L ^ 6 * X ^ (5 / 6 : ℝ)) ≤
        (1 / 4 : ℝ) * X * Real.exp (-c₂' * √L) := by
      have hLhs : ((2 / Real.log 2) * ((4 * (8 * V * 4) + 1 / Real.log 2) * L ^ 6 * X ^ (5 / 6 : ℝ)) +
          (2 / Real.log 2) * (2 * L ^ 6 * X ^ (5 / 6 : ℝ))) * 4 =
          hK2 * L ^ 6 * X ^ (5 / 6 : ℝ) := by dsimp only [hK2]; ring
      linarith only [hDom2, hLhs]
    have hSumM' : ∑ q ∈ S, M q ≤
        (2 / Real.log 2) * (∑ q ∈ S, Mψ q) + (2 / Real.log 2) * ((Q : ℝ) * (2 * √X * L)) := by
      have : (2 / Real.log 2) * (Q : ℝ) * (2 * √X * L) = (2 / Real.log 2) * ((Q : ℝ) * (2 * √X * L)) := by ring
      linarith only [hSumM, this]
    have hComb := hSumM'.trans (add_le_add (mul_le_mul_of_nonneg_left hSumMψ (by positivity))
      (mul_le_mul_of_nonneg_left hQ_sqrt (by positivity)))
    have hHalf : (1 / 4 : ℝ) * X * Real.exp (-c₂' * √L) + (1 / 4 : ℝ) * X * Real.exp (-c₂' * √L) ≤
        1 * X * Real.exp (-c₂' * √L) := by
      have : 0 ≤ X * Real.exp (-c₂' * √L) := by positivity
      linarith only [this]
    linarith only [hComb, hBig1, hBig2, hHalf]

end OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H1_R1


noncomputable section
open Complex MeasureTheory Set Filter Topology DirichletCharacter Metric
open scoped ArithmeticFunction.vonMangoldt BigOperators FourierTransform Real
namespace M
abbrev Ā {s : ℂ} (h : 1 < s.re) := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr h
abbrev ā {s : ℂ} (h : 1 < s.re) := ArithmeticFunction.LSeriesSummable_vonMangoldt h
abbrev Ă {s : ℂ} (h : 1 < s.re) := ArithmeticFunction.LSeries_zeta_eq_riemannZeta h
abbrev ă {n} := ArithmeticFunction.vonMangoldt_nonneg (n := n)
abbrev Ą {n} := ArithmeticFunction.vonMangoldt_le_log (n := n)
abbrev ą {x y z : ℝ} (h1 : 1 ≤ x) (h2 : y ≤ z) := Real.rpow_le_rpow_of_exponent_le h1 h2
abbrev Ć {a : ℂ} (h : a.re < 0) (c : ℝ) := integrableOn_exp_mul_complex_Ioi h c
abbrev ć {s : ℂ} (h : 1 ≤ s.re) := riemannZeta_ne_zero_of_one_le_re h
abbrev Ĉ := ArithmeticFunction.vonMangoldt
abbrev ĉ {N} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (h1 : χ ≠ 1 ∨ s ≠ 1) (h2 : 1 ≤ s.re) := LFunction_ne_zero_of_one_le_re χ h1 h2
abbrev Ċ {N} (χ : DirichletCharacter ℂ N) (a : ZMod N) := χ.norm_le_one a
abbrev ċ {x} := ArithmeticFunction.zeta_apply (x := x)
abbrev Č {E} [PseudoMetricSpace E] {x : E} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) := Metric.closedBall_subset_closedBall (x := x) h
abbrev č {x : ℝ} (h : 0 < x) (y : ℂ) := norm_cpow_eq_rpow_re_of_pos h y
abbrev Ď {a c : ℝ} (h1 : c < -1) (h2 : 0 < a) := integrableOn_Ioi_rpow_of_lt h1 h2
abbrev ď := ArithmeticFunction.moebius
abbrev Đ {x : ℝ} (h : 0 < x) := Real.log_le_sub_one_of_pos h
abbrev đ {α} [MulZeroClass α] [PartialOrder α] [MulPosMono α] {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) := mul_le_mul_of_nonneg_right h hc
abbrev Ē {a b c : ℝ} (h1 : a ≤ b) (h2 : 0 ≤ c) := div_le_div_of_nonneg_right h1 h2
abbrev ē {α} [MulZeroClass α] [PartialOrder α] [PosMulMono α] {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) := mul_le_mul_of_nonneg_left h hc
abbrev Ĕ {N} [NeZero N] {χ : DirichletCharacter ℂ N} (h : χ ≠ 1) := differentiable_LFunction h
abbrev ĕ {n} (h : 0 < n) (s : ℂ) := norm_natCast_cpow_of_pos h s
abbrev Ė {f : ℕ → ℂ} {s : ℂ} {n} (h : n ≠ 0) := LSeries.term_of_ne_zero (f := f) (s := s) h
abbrev ė := ZMod.isUnit_iff_coprime
abbrev Ę {a b : ℝ} (h1 : 0 ≤ a) (h2 : b ≤ 1) := mul_le_of_le_one_right h1 h2
abbrev ę {E} [PseudoMetricSpace E] {x : E} {r : ℝ} := @Metric.ball_subset_closedBall E _ x r
abbrev Ě := convex_halfSpace_re_gt
abbrev ě {E} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : E) {s : Set ℂ} := differentiableOn_const (𝕜 := ℂ) (s := s) c
abbrev Ĝ {a b : ℝ} (h1 : 0 ≤ a) (h2 : b ≤ 1) := mul_le_of_le_one_left h1 h2
abbrev ĝ {α} {a b : α} (h : a ∈ [b]) := List.mem_singleton.mp h
abbrev Ğ := Real.exp_one_lt_three
abbrev ğ := DirichletCharacter ℂ
abbrev Ġ {N} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (h : 1 < s.re) := LFunction_eq_LSeries χ h
abbrev ġ {x : ℝ} (h : 0 < x) (y : ℝ) := Real.rpow_def_of_pos h y
abbrev Ģ {α} {f : Filter α} {p : α → Prop} (h : ∀ x, p x) := Filter.Eventually.of_forall (f := f) h
abbrev ģ {R} [AddMonoidWithOne R] [CharZero R] {n : ℕ} (h : n ≠ 0) : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr h
abbrev Ĥ {α} (b : α) {a : α} {l : List α} (h : a ∈ l) := List.mem_cons_of_mem b h
abbrev ĥ {a : ℝ} (h : 1 ≤ a) : 0 < a := zero_lt_one.trans_le h
abbrev Ħ {x : ℂ} (h : x ≠ 0) (y : ℂ) := cpow_def_of_ne_zero h y
abbrev ħ {r : ℝ} (h : 0 ≤ r) := Real.norm_of_nonneg h
abbrev Ĩ {x y : ℝ} (h : x ≤ y) := Real.exp_le_exp.mpr h
abbrev ĩ {E} [PseudoMetricSpace E] {x : E} {r : ℝ} (h : 0 ≤ r) := Metric.mem_closedBall_self (x := x) h
abbrev Ī {α} [Preorder α] (a : α) := Filter.eventually_ge_atTop a
abbrev ī {x : ℂ} := differentiableAt_id (𝕜 := ℂ) (x := x)
abbrev Ĭ {E} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (s : Set ℂ) := DifferentiableOn ℂ f s
abbrev ĭ {a : ℝ} (h : a ≠ 0) : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr h
abbrev Į {n} (h : n ≠ 0) := Nat.pos_of_ne_zero h
abbrev į {α} {a : α} {l : List α} : a ∈ a :: l := List.mem_cons_self
abbrev İ := normSq_eq_norm_sq
abbrev ı := measurable_ofReal
abbrev Ĳ {a : ℝ} := measurableSet_Ioi (a := a)
abbrev ĳ {a : ℝ} (h : 1 < a) : 0 < a := zero_lt_one.trans h
abbrev Ĵ {x : ℝ} (h : 0 < x) := Real.sqrt_pos.mpr h
abbrev ĵ {α β} [AddCommMonoid β] {s t : Finset α} {f g : α → β} (h1 : s = t) (h2 : ∀ x ∈ t, f x = g x) := Finset.sum_congr h1 h2
abbrev Ķ := Complex.exp_zero
abbrev ķ {x : ℝ} (h : 0 ≤ x) (y : ℝ) := Real.rpow_nonneg h y
abbrev ĸ := Real.norm_eq_abs
abbrev Ĺ {a b : ℝ} (h1 : 0 ≤ a) (h2 : a ≤ b) (n : ℕ) := pow_le_pow_left₀ h1 h2 n
abbrev ĺ {E} [NormedAddCommGroup E] {a : E} (h : a ≠ 0) : 0 < ‖a‖ := norm_pos_iff.mpr h
abbrev Ļ {R} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {n : ℕ} (h : 0 < n) : (0 : R) < n := Nat.cast_pos.mpr h
abbrev ļ {X Y} [TopologicalSpace X] [TopologicalSpace Y] {y : Y} := @continuous_const X Y _ _ y
abbrev Ľ {E} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (s : Set ℂ) := AnalyticOnNhd ℂ f s
abbrev ľ := Complex.exp_add
abbrev Ŀ {x : ℝ} (h : 1 ≤ x) := Real.log_nonneg h
abbrev ŀ {x y : ℝ} (h1 : 0 < x) (h2 : x ≤ y) := Real.log_le_log h1 h2
abbrev Ł {a b c d : ℝ} (h1 : 0 < b) (h2 : 0 < d) := div_le_div_iff₀ (a := a) (c := c) h1 h2
abbrev ł {R} [Semiring R] [PartialOrder R] [IsOrderedRing R] (n : ℕ) : (0 : R) ≤ n := Nat.cast_nonneg n
abbrev Ń {G} [AddGroup G] {a b : G} (h : a ≠ b) := sub_ne_zero.mpr h
abbrev ń {a b c : ℕ} := @Finset.mem_Icc ℕ _ _ a b c
abbrev Ņ := abs_re_le_norm
abbrev ņ := ofReal_natCast
abbrev Ň {E} [PseudoMetricSpace E] {x y : E} {r : ℝ} := @Metric.mem_closedBall E _ x y r
abbrev ň {G} [DivisionMonoid G] (a b : G) := div_eq_mul_inv a b
abbrev ŉ {a b : ℝ} (h : b ≤ a) : 0 ≤ a - b := sub_nonneg.mpr h
abbrev Ŋ := Complex.normSq
abbrev ŋ := starRingEnd ℂ
abbrev Ō := re_ofReal_mul
abbrev ō := continuous_re
abbrev Ŏ {x : ℝ} (h : 0 ≤ x) (y : ℝ) := Real.rpow_neg h y
abbrev ŏ := Real.one_rpow
abbrev Ő {α β} {f : α → β} {a : α} {l : List α} := @List.map_cons α β f a l
abbrev ő {α} [Add α] [Zero α] {a : α} {l : List α} := @List.sum_cons α _ _ a l
abbrev Œ := Real.rpow_two
abbrev œ := Finset.range
abbrev Ŕ := normSq_apply
abbrev ŕ {x y : ℝ} (h1 : x ≠ 0) (h2 : y ≠ 0) := Real.log_mul h1 h2
abbrev Ŗ := Real.log_exp
abbrev ŗ := Real.log_pow
abbrev Ř := Real.exp_pos
abbrev ř := Real.exp_add
abbrev Ś := Real.exp_neg
abbrev ś {E} [SeminormedAddCommGroup E] (a b : E) := dist_eq_norm a b
abbrev Ŝ {R} [AddMonoidWithOne R] : ((1 : ℕ) : R) = 1 := Nat.cast_one
abbrev ŝ {α β} {f : α → β} := @List.map_nil α β f
abbrev Ş {α} [Add α] [Zero α] := @List.sum_nil α _ _
abbrev ş {a : ℝ} (h : 0 ≤ a) := Nat.floor_le h
abbrev Š (a b : ℝ) := le_max_right a b
abbrev š {x : ℝ} (h : 0 ≤ x) (y : ℝ) := ofReal_cpow h y
abbrev Ţ := reCLM_apply
abbrev ţ := ofReal_zero
abbrev Ť {E} [SeminormedAddCommGroup E] (a : E) := norm_nonneg a
abbrev ť {z w : ℂ} (h1 : z.re = w.re) (h2 : z.im = w.im) := Complex.ext h1 h2
abbrev Ŧ (a b : ℝ) := le_max_left a b
abbrev ŧ := @Finset.Icc ℕ _
abbrev Ũ := ofReal_div
abbrev ũ := ofReal_one
abbrev Ū {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) := mul_le_mul h1 h2 hc hb
abbrev ū (n : ℕ) [NeZero n] := NeZero.pos n
abbrev Ŭ {a : ℝ} (h : 0 < a) := abs_of_pos h
abbrev ŭ {a b : ℝ} (h : -b ≤ a ∧ a ≤ b) := abs_le.mpr h
abbrev Ů := norm_real
abbrev ů := ofReal_re
abbrev Ű := ofReal_im
abbrev ű := cpow_zero
abbrev Ų := @sq_nonneg ℝ _ _ _
abbrev ų {a b : ℝ} (h : ¬ a < b) := not_lt.mp h
abbrev Ŵ {G} [Semigroup G] (a b c : G) := mul_assoc a b c
abbrev ŵ {a b : ℝ} (h : |a| ≤ b) := abs_le.mp h
abbrev Ŷ {E} [PseudoMetricSpace E] {x y : E} {r : ℝ} := @Metric.mem_ball E _ x y r
abbrev ŷ {E} [SeminormedRing E] [NormMulClass E] (a b : E) := norm_mul a b
abbrev Ÿ {E} [NormedDivisionRing E] (a b : E) := norm_div a b
abbrev Ź {M} [MulZeroClass M] (a : M) := mul_zero a
abbrev ź {M} [MulZeroClass M] (a : M) := zero_mul a
abbrev Ż {M} [AddZeroClass M] (a : M) := add_zero a
abbrev ż {G} [SubNegZeroMonoid G] (a : G) := sub_zero a
abbrev Ž {α} (a b : α) := eq_or_ne a b
abbrev ž {α β} [AddCommMonoid α] [TopologicalSpace α] (f : β → α) := Summable f
abbrev ſ {α β : Sort*} (f : α → β) {a₁ a₂ : α} (h : a₁ = a₂) := congrArg f h
abbrev ἀ := zero_re
abbrev ἁ {G} [DivInvMonoid G] (a : G) := one_div a
abbrev ἂ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) := div_pos ha hb
abbrev ἃ {M} [MulOneClass M] (a : M) := one_mul a
abbrev ἄ {M} [MulOneClass M] (a : M) := mul_one a
abbrev ἅ (n : ℕ) := NeZero n
abbrev ἆ := sub_re
abbrev ἇ := add_re
abbrev Ἀ := mul_re
abbrev Ἁ := one_re
abbrev Ἂ := inv_re
abbrev Ἃ := sub_im
variable (t : ℝ)
lemma Ô {s : ℂ} (ἰ : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) : 1 / 4 < s.re := by
  have h := Ņ (s - (2 + I * t)); rw [Ŷ, ś] at ἰ
  norm_num [ἆ, ἇ, Ἀ] at h; linarith [neg_abs_le (s.re - 2)]
lemma ϵ {s : ℂ} (ἱ : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) : ‖s‖ ≤ 4 + |t| := by
  rw [Ŷ, ś] at ἱ; have := norm_sub_norm_le s (2 + I * t); have ἰ := norm_add_le (2 : ℂ) (I * t); simp at ἰ; linarith
noncomputable def Ð {N : ℕ} [ἅ N] (χ : ğ N) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : ZMod N, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)
lemma ù {N : ℕ} [ἅ N] (χ : ğ N) (ἰ : χ ≠ 1) (k : ℕ) (s : ℂ) :
    Ð χ k s = ∑ j : ZMod N, χ j * (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) := by
  rw [Ð]; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, χ.sum_eq_zero_of_ne_one ἰ, ź, ż]
lemma ώ {N : ℕ} [ἅ N] (χ : ğ N) (ἱ : χ ≠ 1) (k : ℕ) :
    Ĭ (Ð χ k) (ball (2 + I * t : ℂ) (7 / 4 : ℝ)) := by
  have ἲ : N ≠ 1 := λ h ↦ by subst N; exact ἱ (Subsingleton.elim _ _)
  rw [show Ð χ k = λ s ↦ ∑ j : ZMod N, χ j * (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) by funext s; exact ù χ ἱ k s]
  refine λ s _ ↦ (DifferentiableAt.fun_sum λ j _ ↦ ?_).differentiableWithinAt
  by_cases ἰ : j = 0
  · subst j; rw [χ.map_zero' ἲ]; simp
  · have ἳ : ((k * N + j.val : ℕ) : ℂ) ≠ 0 := ģ (by have := (ZMod.val_ne_zero j).mpr ἰ; omega)
    have ἴ : ((((k + 1) * N : ℕ) : ℂ)) ≠ 0 := ģ (Nat.mul_ne_zero (by omega) (NeZero.ne N))
    exact (((ī.neg).const_cpow (Or.inl ἳ)).sub ((ī.neg).const_cpow (Or.inl ἴ))).const_mul (χ j)
lemma Ϧ {s : ℂ} {x y : ℝ} (ἲ : 1 ≤ x) (ἰ : x ≤ y) (Ô : (1 / 4 : ℝ) ≤ s.re) (ἶ : ‖s‖ ≤ 4 + |t|) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤ (4 + |t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by
  have ἳ : -s ≠ 0 := λ h ↦ by have := neg_eq_zero.mp h; subst s; norm_num at Ô
  have ἴ := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (f := λ u : ℝ => (u : ℂ) ^ (-s)) (C := (4 + |t|) * x ^ (-5 / 4 : ℝ))
    (λ u ἱ ↦ (hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le zero_lt_one (ἲ.trans ἱ.1)).ne' ἳ).hasDerivWithinAt)
    (λ u ἱ ↦ by
      have ἵ : 0 < u := lt_of_lt_of_le zero_lt_one (ἲ.trans ἱ.1)
      rw [ŷ, norm_neg, č ἵ]
      exact Ū ἶ ((ą (ἲ.trans ἱ.1) (by simp; linarith)).trans
        (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one ἲ) ἱ.1 (by norm_num))) (ķ ἵ.le _) (by positivity))
    (left_mem_Icc.mpr ἰ) (right_mem_Icc.mpr ἰ)
  rw [norm_sub_rev, ĸ, abs_of_nonneg (ŉ ἰ)] at ἴ
  linarith [show ((4 + |t|) * x ^ (-5 / 4 : ℝ)) * (y - x) = (4 + |t|) * (y - x) * x ^ (-5 / 4 : ℝ) by ring]
noncomputable def Ê (N k : ℕ) : ℝ :=
  (4 + |t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)
lemma ã {N : ℕ} [ἅ N] (χ : ğ N) (Ἰ : χ ≠ 1) (k : ℕ) {s : ℂ}
    (Ἱ : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :
    ‖Ð χ k s‖ ≤ Ê t N k := by
  have Ἲ : N ≠ 1 := λ h ↦ by subst N; exact Ἰ (Subsingleton.elim _ _)
  rw [ù χ Ἰ]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := λ _ ↦ (4 + |t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) λ j _ ↦ ?_).trans_eq ?_)
  · by_cases ἴ : j = 0
    · subst j; rw [χ.map_zero' Ἲ]; simp only [ź, norm_zero]; positivity
    · have Ἳ := (ZMod.val_ne_zero j).mpr ἴ; have ἷ := j.val_lt; have ἵ := ū N
      have ἰ : k * N + j.val ≤ (k + 1) * N := by rw [Nat.add_mul, ἃ]; omega
      have ἱ : (((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ) ≤ N := by
        rw [← Nat.cast_sub ἰ]; exact_mod_cast (show (k + 1) * N - (k * N + j.val) ≤ N by rw [Nat.add_mul, ἃ]; omega)
      have ἶ : ((k + 1 : ℕ) : ℝ) ≤ (k * N + j.val : ℕ) := by
        have Ἴ : k ≤ k * N := by simpa using Nat.mul_le_mul_left k ἵ
        exact_mod_cast (show k + 1 ≤ k * N + j.val by omega)
      have ἲ := Ϧ t (show (1 : ℝ) ≤ (k * N + j.val : ℕ) by exact_mod_cast (show 1 ≤ k * N + j.val by omega))
        (show ((k * N + j.val : ℕ) : ℝ) ≤ ((k + 1) * N : ℕ) by exact_mod_cast ἰ) (Ô t Ἱ).le (ϵ t Ἱ)
      have ἳ : ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) ἶ (by norm_num)
      rw [ŷ]
      exact (Ĝ (Ť _) (χ.norm_le_one j)).trans (ἲ.trans
        (Ū (ē ἱ (by positivity)) ἳ (ķ (by positivity) _) (by positivity)))
  · simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Ê]; ring
noncomputable def Î {N : ℕ} [ἅ N] (χ : ğ N) (s : ℂ) : ℂ :=
  ∑' k : ℕ, Ð χ k s
lemma à (N : ℕ) : ž (Ê t N) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))).mul_left ((4 + |t|) * (N : ℝ) ^ 2)
lemma ò {N : ℕ} [ἅ N] (χ : ğ N) (ἰ : χ ≠ 1) :
    Ĭ (Î χ) (ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :=
  Complex.differentiableOn_tsum_of_summable_norm (à t N)
    (λ k ↦ ώ t χ ἰ k) isOpen_ball (λ k _ ἱ ↦ ã t χ ἰ k ἱ)
lemma â {N : ℕ} [ἅ N] (χ : ğ N) (ἵ : N ≠ 1) {s : ℂ} (ἴ : 1 < s.re) :
    χ.LFunction s = Î χ s := by
  have ἰ : (λ n : ℕ ↦ χ n) 0 = 0 := by simpa using χ.map_zero' ἵ
  have ἲ : ž (λ n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) := by rw [← funext (LSeries.term_def₀ ἰ s)]; exact LSeriesSummable_of_one_lt_re χ ἴ
  have ἱ : ∀ (j : ZMod N) (k : ℕ), χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) = χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := λ j k ↦ by
    rw [show ((j.val + N * k : ℕ) : ZMod N) = j by simp [Nat.cast_add, Nat.cast_mul]]; congr 2; simp only [Nat.add_comm, Nat.mul_comm]
  have ἳ : ∀ j : ZMod N, ž (λ k : ℕ ↦ χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)) := λ j =>
    (ἲ.comp_injective λ _ _ h ↦ Nat.mul_left_cancel (ū N) (Nat.add_left_cancel h)).congr (ἱ j)
  calc χ.LFunction s = LSeries (χ ·) s := Ġ χ ἴ
    _ = ∑' n : ℕ, χ n * (n : ℂ) ^ (-s) := by rw [LSeries_def₀ ἰ]; exact tsum_congr λ n ↦ by rw [cpow_neg, ň]
    _ = ∑ j : ZMod N, ∑' k : ℕ, χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) := Nat.sumByResidueClasses ἲ N
    _ = ∑ j : ZMod N, ∑' k : ℕ, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := ĵ rfl λ j _ ↦ tsum_congr (ἱ j)
    _ = Î χ s := by unfold Î Ð; simpa only [Finset.mem_univ, ↓reduceIte] using (Summable.tsum_finsetSum (s := Finset.univ) λ j _ ↦ ἳ j).symm
lemma ϋ {N : ℕ} [ἅ N] (χ : ğ N) (ἰ : χ ≠ 1) {s : ℂ}
    (ἱ : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) : χ.LFunction s = Î χ s :=
  ((Ĕ ἰ).differentiableOn.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    ((ò t χ ἰ).analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected
    (show (2 + I * t : ℂ) ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ) by rw [Ŷ]; norm_num)
    (by filter_upwards [(ō.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num [Ἀ] : (2 + I * t : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
        exact â χ (by rintro rfl; exact ἰ (Subsingleton.elim _ _)) hz) ἱ
lemma ì {s : ℂ} (ἰ : 1 < s.re) :
    LSeries (λ n ↦ (Λ n : ℂ)) s = -deriv riemannZeta s / riemannZeta s := by
  simpa using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div ἰ
lemma Û {N : ℕ} [ἅ N]
    (χ : ğ N) {s : ℂ} (ἰ : 1 < s.re) :
    LSeries (λ n ↦ χ n * (Λ n : ℂ)) s =
      -deriv (LFunction χ) s / LFunction χ s := by
  rw [Ġ χ ἰ, deriv_LFunction_eq_deriv_LSeries χ ἰ]
  exact LSeries_twist_vonMangoldt_eq χ ἰ
def Æ (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s
def Â {q : ℕ} [ἅ q] (χ : ğ q) (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
lemma Å {s : ℂ} (ἰ : 1 < s.re) :
    Æ s = LSeries (λ n ↦ (Λ n : ℂ)) s :=
  (ì ἰ).symm
lemma Ã {q : ℕ} [ἅ q] (χ : ğ q)
    {s : ℂ} (ἰ : 1 < s.re) :
    Â χ s = LSeries (λ n ↦ χ n * (Λ n : ℂ)) s :=
  (Û χ ἰ).symm
lemma ϳ {f : ℕ → ℂ} (ἳ : ∀ n, ‖f n‖ ≤ 1) {σ : ℝ} (ἴ : 1 < σ) (t : ℝ) :
    ž (λ n : ℕ ↦ Λ n * (n : ℝ) ^ (-σ) * (f n * (n : ℂ) ^ (-(I * (t : ℂ)))).re) ∧
    (LSeries (λ n ↦ f n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ))).re =
      ∑' n : ℕ, Λ n * (n : ℝ) ^ (-σ) * (f n * (n : ℂ) ^ (-(I * (t : ℂ)))).re := by
  have ἰ : LSeriesSummable (λ n ↦ f n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
    refine Summable.of_norm ((ā (s := (σ : ℂ)) (by simpa)).norm.of_nonneg_of_le
      (λ _ ↦ Ť _) λ n ↦ ?_)
    rcases Ž n 0 with rfl | ἱ; · simp [LSeries.term]
    rw [Ė ἱ, Ė ἱ, Ÿ, Ÿ, ŷ,
      ĕ (Į ἱ),
      ĕ (Į ἱ)]
    simpa using Ē (Ĝ (Ť (Λ n : ℂ)) (ἳ n)) (by positivity)
  have ἲ : ∀ n : ℕ, (LSeries.term (λ k ↦ f k * (Λ k : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n).re =
      Λ n * (n : ℝ) ^ (-σ) * (f n * (n : ℂ) ^ (-(I * (t : ℂ)))).re := by
    intro n; rcases Ž n 0 with rfl | ἱ; · simp [LSeries.term]
    rw [Ė ἱ, ň, ← cpow_neg,
      show -((σ : ℂ) + I * (t : ℂ)) = ((-σ : ℝ) : ℂ) + -(I * (t : ℂ)) by push_cast; ring,
      cpow_add _ _ (ģ ἱ), ← ņ,
      ← š (ł n), ņ, ← Ŵ,
      show f n * (Λ n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (t : ℂ))) =
        (((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ)) * (f n * (n : ℂ) ^ (-(I * (t : ℂ)))) by push_cast; ring,
      Ō]
  refine ⟨by simpa [ἲ] using reCLM.summable ἰ, ?_⟩
  unfold LSeries; rw [← Ţ, reCLM.map_tsum ἰ]; exact tsum_congr ἲ
lemma Ö {σ : ℝ} (Ἲ : 1 < σ) (L : List (ℝ × (ℕ → ℂ) × ℝ))
    (Ἳ : ∀ p ∈ L, ∀ n, ‖p.2.1 n‖ ≤ 1)
    (ἶ : ∀ n : ℕ, n ≠ 0 → 0 ≤ (L.map (λ p ↦ p.1 * (p.2.1 n * (n : ℂ) ^ (-(I * (p.2.2 : ℂ)))).re)).sum) :
    0 ≤ (L.map (λ p ↦ p.1 * (LSeries (λ n ↦ p.2.1 n * (Λ n : ℂ)) ((σ : ℂ) + I * (p.2.2 : ℂ))).re)).sum := by
  have ἵ : ∀ M : List (ℝ × (ℕ → ℂ) × ℝ), (∀ p ∈ M, ∀ n, ‖p.2.1 n‖ ≤ 1) →
      ž (λ n : ℕ ↦ Λ n * (n : ℝ) ^ (-σ) * (M.map (λ p ↦ p.1 * (p.2.1 n * (n : ℂ) ^ (-(I * (p.2.2 : ℂ)))).re)).sum) ∧
      (M.map (λ p ↦ p.1 * (LSeries (λ n ↦ p.2.1 n * (Λ n : ℂ)) ((σ : ℂ) + I * (p.2.2 : ℂ))).re)).sum =
        ∑' n : ℕ, Λ n * (n : ℝ) ^ (-σ) * (M.map (λ p ↦ p.1 * (p.2.1 n * (n : ℂ) ^ (-(I * (p.2.2 : ℂ)))).re)).sum := by
    intro M; induction M with
    | nil => intro _; simp [summable_zero]
    | cons a t ih =>
      intro ἷ
      obtain ⟨ἱ, ἳ⟩ := ϳ (ἷ a į) Ἲ a.2.2
      obtain ⟨ἲ, ἴ⟩ := ih (λ p Ἱ ↦ ἷ p (Ĥ a Ἱ))
      have ἰ : (λ n : ℕ ↦ Λ n * (n : ℝ) ^ (-σ) * ((a :: t).map (λ p ↦ p.1 * (p.2.1 n * (n : ℂ) ^ (-(I * (p.2.2 : ℂ)))).re)).sum) =
          λ n ↦ a.1 * (Λ n * (n : ℝ) ^ (-σ) * (a.2.1 n * (n : ℂ) ^ (-(I * (a.2.2 : ℂ)))).re) +
            Λ n * (n : ℝ) ^ (-σ) * (t.map (λ p ↦ p.1 * (p.2.1 n * (n : ℂ) ^ (-(I * (p.2.2 : ℂ)))).re)).sum := by
        funext n; simp only [Ő, ő]; ring
      refine ⟨ἰ ▸ (ἱ.mul_left a.1).add ἲ, ?_⟩
      rw [ἰ]; simp only [Ő, ő, ἳ, ἴ, ← tsum_mul_left,
        ← (ἱ.mul_left a.1).tsum_add ἲ]
  rw [(ἵ L Ἳ).2]; refine tsum_nonneg λ n ↦ ?_
  rcases Ž n 0 with rfl | Ἰ; · simp
  exact mul_nonneg (mul_nonneg (ă (n := n)) (ķ (ł n) _)) (ἶ n Ἰ)
lemma ϟ {z : ℂ} (ἰ : ‖z‖ = 1) : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have ἱ : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := ſ (· ^ 2) ἰ; rw [← İ, Ŕ] at this; linarith
  have ἲ : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, Ἀ]; ring
  nlinarith [Ų (1 + z.re)]
lemma ç {q : ℕ} [ἅ q] (χ : ğ q)
    {σ : ℝ} (Ἰ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (Æ (σ : ℂ)).re +
        4 * (Â χ ((σ : ℂ) + I * (t : ℂ))).re +
        (Â (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have h := Ö Ἰ [(3, λ _ ↦ 1, 0), (4, λ n ↦ χ n, t), (1, λ n ↦ (χ ^ 2) n, 2 * t)]
    (by intro p ἵ n; simp only [List.mem_cons, List.not_mem_nil, or_false] at ἵ
        rcases ἵ with rfl | rfl | rfl <;> simp [Ċ])
    λ n ἶ ↦ by
      simp only [Ő, ŝ, ő, Ş, Ż, ţ,
        Ź, neg_zero, ű, ἃ, Ἁ, ἄ]
      by_cases ἰ : χ n = 0
      · have : (χ ^ 2) n = 0 := by rw [sq, MulChar.mul_apply, ἰ, ź]
        simp [ἰ, this]
      · obtain ⟨u, ἷ⟩ : IsUnit (n : ZMod q) := by by_contra ἴ; exact ἰ (χ.map_nonunit ἴ)
        set z : ℂ := χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
        have ἱ : ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by rw [ĕ (Į ἶ)]; simp
        have ἲ : ‖z‖ = 1 := by rw [ŷ, ἱ, ἄ, ← ἷ]; exact χ.unit_norm_eq_one u
        have ἳ : (χ ^ 2) n * (n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ))) = z ^ 2 := by
          rw [sq, MulChar.mul_apply, sq, show (n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ))) =
            (n : ℂ) ^ (-(I * (t : ℂ))) * (n : ℂ) ^ (-(I * (t : ℂ))) by
            rw [← cpow_add _ _ (ģ ἶ)]; congr 1; push_cast; ring]; ring
        rw [ἳ]; linarith [ϟ ἲ]
  simp only [Ő, ŝ, ő, Ş, Ż, ἃ,
    ţ, Ź, Ż] at h
  rw [Å (by simpa), Ã χ (by simpa),
    Ã (χ ^ 2) (by simpa),
    show (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) by push_cast; ring]
  linarith
lemma è {f : ℂ → ℂ} {ἰ z : ℂ} {M R r : ℝ}
    (ἶ : 0 < R) (Ἲ : r < R) (Ἳ : Ĭ f (ball ἰ R))
    (Ô : ∀ w ∈ ball ἰ R, (f w).re ≤ M) (ὂ : ‖z - ἰ‖ ≤ r) :
    ‖f z - f ἰ‖ ≤ (2 * r / (R - r)) * (M - (f ἰ).re) := by
  have ἱ : z - ἰ ∈ ball (0 : ℂ) R := by rw [Ŷ, dist_zero_right]; linarith
  have Ἴ : 0 ≤ M - (f ἰ).re := ŉ (Ô ἰ (mem_ball_self ἶ))
  set g : ℂ → ℂ := λ w ↦ f (ἰ + w) - f ἰ
  have ἲ : Ĭ g (ball (0 : ℂ) R) :=
    (Ἳ.comp (ě ἰ |>.fun_add differentiableOn_id) λ w ἵ ↦ by
      simpa [Ŷ, ś] using ἵ).sub (ě _)
  have ἷ : ∀ ε : ℝ, 0 < ε → ‖f z - f ἰ‖ ≤ (2 * r / (R - r)) * (M - (f ἰ).re + ε) := λ ε Ἱ ↦ by
    have ἳ := Complex.borelCaratheodory_zero (by linarith : 0 < M - (f ἰ).re + ε) ἲ
      (λ w ἵ ↦ by
        have ἴ : ἰ + w ∈ ball ἰ R := by simpa [Ŷ, ś] using ἵ
        show (f (ἰ + w) - f ἰ).re ≤ _; rw [ἆ]; linarith [Ô _ ἴ])
      ἶ ἱ (by simp [g])
    have Ἰ : ‖z - ἰ‖ / (R - ‖z - ἰ‖) ≤ r / (R - r) := by
      rw [Ł (by linarith) (by linarith)]; nlinarith [Ť (z - ἰ)]
    have Ἵ := ē Ἰ (by linarith : 0 ≤ 2 * (M - (f ἰ).re + ε))
    simp only [g, add_sub_cancel] at ἳ
    linarith [show 2 * (M - (f ἰ).re + ε) * (‖z - ἰ‖ / (R - ‖z - ἰ‖)) = 2 * (M - (f ἰ).re + ε) * ‖z - ἰ‖ / (R - ‖z - ἰ‖) by ring,
      show 2 * (M - (f ἰ).re + ε) * (r / (R - r)) = (2 * r / (R - r)) * (M - (f ἰ).re + ε) by ring]
  refine le_of_forall_pos_le_add λ δ ὁ ↦ ?_
  have Ἶ : 0 ≤ 2 * r / (R - r) := div_nonneg (by linarith [Ť (z - ἰ)]) (by linarith)
  have Ἷ := ἷ (δ / (2 * r / (R - r) + 1)) (by positivity)
  have ὀ : (2 * r / (R - r)) * (δ / (2 * r / (R - r) + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith [show (2 * r / (R - r)) * (M - (f ἰ).re + δ / (2 * r / (R - r) + 1)) =
      (2 * r / (R - r)) * (M - (f ἰ).re) + (2 * r / (R - r)) * (δ / (2 * r / (R - r) + 1)) by ring]
lemma ό {f : ℂ → ℂ} {ἰ : ℂ} {M R : ℝ}
    (ἳ : 0 < R) (ἴ : Ĭ f (ball ἰ R))
    (Ô : ∀ w ∈ ball ἰ R, (f w).re ≤ M) :
    ‖deriv f ἰ‖ ≤ (2 / R) * (M - (f ἰ).re) := by
  have ἵ := (ἴ.differentiableAt (ball_mem_nhds ἰ ἳ)).hasDerivAt
  have ἶ : Tendsto (λ w : ℂ ↦ (f (ἰ + w) - f ἰ) / w) (𝓝[≠] 0) (𝓝 (deriv f ἰ)) :=
    ἵ.tendsto_slope_zero.congr' (Ģ λ _ ↦ by simp [div_eq_inv_mul])
  have ἷ : Tendsto (λ t : ℝ ↦ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ἲ; exact ĭ (ne_of_gt ἲ))
  have ἱ : ContinuousAt (λ t : ℝ ↦ (2 / (R - t)) * (M - (f ἰ).re)) 0 :=
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simpa using ἳ.ne')).mul continuousAt_const
  refine le_of_tendsto_of_tendsto (ἶ.comp ἷ).norm (by simpa using ἱ.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT ἳ] with t ἲ
  have Ἰ := è ἳ ἲ.2 ἴ Ô (z := ἰ + (t : ℂ)) (r := t) (by simp [ħ ἲ.1.le])
  dsimp only [Function.comp_apply]
  rw [Ÿ, Ů, ħ ἲ.1.le, div_le_iff₀ ἲ.1]
  linarith [show (2 / (R - t)) * (M - (f ἰ).re) * t = (2 * t / (R - t)) * (M - (f ἰ).re) by ring]
lemma ϝ {f : ℂ → ℂ} {ἰ z : ℂ} {M R r : ℝ}
    (Ἰ : 0 < R) (Ἳ : r < R) (ἶ : Ĭ f (closedBall ἰ R))
    (Ô : ∀ ζ ∈ closedBall ἰ R, (f ζ).re ≤ M) (Ἴ : ‖z - ἰ‖ ≤ r) :
    ‖deriv f z‖ ≤ (8 * R / (R - r) ^ 2) * (M - (f ἰ).re) := by
  have ἱ : ∀ w : ℂ, ‖w - ἰ‖ ≤ ‖w - z‖ + ‖z - ἰ‖ := λ w ↦ by
    have := norm_add_le (w - z) (z - ἰ); rwa [show (w - z) + (z - ἰ) = w - ἰ by ring] at this
  have ἲ : closedBall z ((R - r) / 2) ⊆ ball ἰ R := λ w ἵ ↦ by
    rw [Ŷ, ś]; rw [Ň, ś] at ἵ; linarith [ἱ w]
  have Ἱ : 0 ≤ M - (f ἰ).re := ŉ (Ô ἰ (ĩ Ἰ.le))
  have ἳ : ∀ w ∈ sphere z ((R - r) / 2), ‖f w - f ἰ‖ ≤ (4 * R / (R - r)) * (M - (f ἰ).re) := λ w ἵ ↦ by
    rw [mem_sphere, ś] at ἵ
    have ἴ := è Ἰ (by linarith : (R + r) / 2 < R)
      (ἶ.mono ę) (λ u Ἲ ↦ Ô u (ę Ἲ)) (show ‖w - ἰ‖ ≤ (R + r) / 2 by linarith [ἱ w])
    exact ἴ.trans (đ (by rw [show R - (R + r) / 2 = (R - r) / 2 by ring, Ł (by linarith) (by linarith)]; nlinarith) Ἱ)
  have ἷ := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < (R - r) / 2)
    ⟨(ἶ.sub_const _).mono (ę.trans (ἲ.trans ę)),
     (ἶ.sub_const _).continuousOn.mono (closure_ball_subset_closedBall.trans (ἲ.trans ę))⟩ ἳ
  rw [deriv_sub_const] at ἷ
  refine ἷ.trans_eq ?_; field_simp [(by linarith : R - r ≠ 0)]; ring
def À (ἰ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - ŋ (ρ - ἰ) * (z - ἰ))
lemma Õ {ἰ ρ z : ℂ} {R : ℝ} (ἳ : 0 < R) (ἴ : ‖ρ - ἰ‖ < R) (ἵ : ‖z - ἰ‖ ≤ R) :
    (R : ℂ) ^ 2 - ŋ (ρ - ἰ) * (z - ἰ) ≠ 0 := λ ἲ ↦ by
  have ἱ := ſ norm (sub_eq_zero.mp ἲ)
  rw [norm_pow, Ů, ħ ἳ.le, ŷ, norm_conj] at ἱ
  nlinarith [Ť (ρ - ἰ), Ť (z - ἰ)]
lemma ú {ἰ ρ z : ℂ} {R : ℝ} (ἶ : 0 < R) (ἷ : ‖ρ - ἰ‖ < R) (ἱ : z ∈ sphere ἰ R) :
    ‖À ἰ R ρ z‖ = 1 := by
  rw [mem_sphere, ś] at ἱ
  rw [À, Ÿ, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (Õ ἶ ἷ ἱ.le))]
  have ἲ : ‖(R : ℂ) * (z - ρ)‖ ^ 2 = ‖(R : ℂ) ^ 2 - ŋ (ρ - ἰ) * (z - ἰ)‖ ^ 2 := by
    rw [← İ, ← İ]
    set a := ρ - ἰ; set w := z - ἰ
    have ἳ : Ŋ w = R ^ 2 := by rw [İ, ἱ]
    have ἴ : Ŋ (w - a) = Ŋ w - 2 * (w * ŋ a).re + Ŋ a := by
      rw [normSq_sub]; ring
    have Ô : ((R : ℂ) ^ 2 * ŋ (ŋ a * w)).re = R ^ 2 * (w * ŋ a).re := by
      rw [map_mul, conj_conj, show ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) by push_cast; rfl, Ō]
      have := conj_re (a * ŋ w); rw [map_mul, conj_conj, mul_comm] at this; rw [← this]
    have ἵ : Ŋ ((R : ℂ) ^ 2 - ŋ a * w) = R ^ 4 - 2 * R ^ 2 * (w * ŋ a).re + Ŋ a * Ŋ w := by
      rw [normSq_sub, map_pow, normSq_ofReal, map_mul, normSq_conj, Ô]; ring
    rw [show z - ρ = w - a by simp [a, w], map_mul, normSq_ofReal, ἴ, ἵ, ἳ]; ring
  nlinarith [Ť ((R : ℂ) * (z - ρ)), Ť ((R : ℂ) ^ 2 - ŋ (ρ - ἰ) * (z - ἰ))]
lemma Ü {ἰ ρ : ℂ} {R : ℝ} (ἱ : 0 < R) :
    À ἰ R ρ ἰ = -(ρ - ἰ) / (R : ℂ) := by
  unfold À; simp only [sub_self, Ź, ż]; field_simp [ĭ ἱ.ne']; ring
lemma ð {ἰ ρ : ℂ} {R : ℝ} (ἱ : 0 < R) :
    ‖À ἰ R ρ ἰ‖ = ‖ρ - ἰ‖ / R := by
  rw [Ü ἱ, Ÿ, norm_neg, Ů, ħ ἱ.le]
lemma Ñ {ἰ ρ : ℂ} {R : ℝ} (ἲ : 0 < R) :
    HasDerivAt (À ἰ R ρ) (1 / (R : ℂ) - (ρ - ἰ) * ŋ (ρ - ἰ) / (R : ℂ) ^ 3) ἰ := by
  have ἱ := ĭ ἲ.ne'
  refine (((((hasDerivAt_id' ἰ).sub_const ρ).const_mul (R : ℂ)).div
    ((hasDerivAt_const ἰ ((R : ℂ) ^ 2)).fun_sub (((hasDerivAt_id' ἰ).sub_const ἰ).const_mul (ŋ (ρ - ἰ))))
    (by simp [pow_ne_zero 2 ἱ]))).congr_deriv ?_
  simp only [sub_self, Ź, ż, zero_sub, ἄ]; field_simp [ἱ]; ring
lemma Þ {ἰ ρ : ℂ} {R : ℝ} (ἳ : 0 < R) (ἱ : ρ ≠ ἰ) :
    (deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ).re =
      (ἰ - ρ).re * (1 / ‖ἰ - ρ‖ ^ 2 - 1 / R ^ 2) := by
  have ἲ : deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ =
      1 / (ἰ - ρ) - ŋ (ἰ - ρ) / (R : ℂ) ^ 2 := by
    rw [(Ñ ἳ).deriv, Ü ἳ,
      show ŋ (ρ - ἰ) = -ŋ (ἰ - ρ) by rw [← map_neg]; congr 1; ring]
    field_simp [ĭ ἳ.ne', Ń ἱ.symm, Ń ἱ]; ring
  rw [ἲ, ἆ, ἁ, Ἂ, İ,
    show ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re, conj_re]; ring
lemma ϖ {g : ℂ → ℂ} {ἰ : ℂ} {R r M₀ : ℝ}
    (὘ : 0 < r) (ἷ : r < R) (὜ : Ľ g (closedBall ἰ R))
    (ὐ : g ἰ ≠ 0) (Ὑ : ∀ z ∈ sphere ἰ R, ‖g z‖ ≤ M₀) :
    ∃ (L : List ℂ) (h : ℂ → ℂ),
      (∀ ρ ∈ L, ρ ∈ closedBall ἰ r ∧ ρ ≠ ἰ ∧ g ρ = 0) ∧
      (∀ ρ ∈ closedBall ἰ r, g ρ = 0 → ρ ∈ L) ∧
      Ľ h (closedBall ἰ R) ∧
      (∀ z ∈ closedBall ἰ r, h z ≠ 0) ∧
      (∀ z ∈ closedBall ἰ R, g z = h z * (L.map (λ ρ ↦ À ἰ R ρ z)).prod) ∧
      (∀ z ∈ closedBall ἰ R, ‖h z‖ ≤ M₀) := by
  have Ἲ := lt_trans ὘ ἷ
  set q : ℝ := R / r
  obtain ⟨N, ὕ⟩ : ∃ N : ℕ, M₀ < ‖g ἰ‖ * q ^ N := by
    obtain ⟨N, ὕ⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ὘).mpr ἷ)).eventually
      (eventually_gt_atTop (M₀ / ‖g ἰ‖))).exists
    exact ⟨N, by have := (div_lt_iff₀ (ĺ ὐ)).mp ὕ; linarith⟩
  have ἵ : ∀ {f : ℂ → ℂ}, Ľ f (closedBall ἰ R) →
      (∀ z ∈ sphere ἰ R, ‖f z‖ ≤ M₀) → ∀ z ∈ closedBall ἰ R, ‖f z‖ ≤ M₀ := λ Ἰ Ἴ z ὂ =>
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨(Ἰ.mono ę).differentiableOn, by rw [closure_ball ἰ Ἲ.ne']; exact Ἰ.continuousOn⟩
      (λ w ὑ ↦ Ἴ w (by
        rw [mem_sphere]
        have ὄ : w ∈ closedBall ἰ R := by rw [← closure_ball ἰ Ἲ.ne']; exact ὑ.1
        have Ὓ : w ∉ ball ἰ R := by rw [← interior_eq_iff_isOpen.mpr isOpen_ball]; exact ὑ.2
        exact le_antisymm (Ň.mp ὄ) (ų (Ŷ.not.mp Ὓ))))
      (by rwa [closure_ball ἰ Ἲ.ne'])
  have ὅ : ∀ (n : ℕ) (f : ℂ → ℂ), Ľ f (closedBall ἰ R) → f ἰ ≠ 0 →
      (∀ z ∈ sphere ἰ R, ‖f z‖ ≤ M₀) → M₀ < ‖f ἰ‖ * q ^ n →
      ∃ (L : List ℂ) (h : ℂ → ℂ),
        (∀ ρ ∈ L, ρ ∈ closedBall ἰ r ∧ ρ ≠ ἰ) ∧
        Ľ h (closedBall ἰ R) ∧
        (∀ z ∈ closedBall ἰ r, h z ≠ 0) ∧
        (∀ z ∈ closedBall ἰ R, f z = h z * (L.map (λ ρ ↦ À ἰ R ρ z)).prod) ∧
        (∀ z ∈ closedBall ἰ R, ‖h z‖ ≤ M₀) := by
    intro n; induction n with
    | zero => intro f Ἰ _ Ἴ ὀ; simp only [pow_zero, ἄ] at ὀ; linarith [ἵ Ἰ Ἴ ἰ (ĩ Ἲ.le)]
    | succ k ih =>
      intro f Ἰ ὎ Ἴ ὀ
      by_cases ὆ : ∀ z ∈ closedBall ἰ r, f z ≠ 0
      · exact ⟨[], f, by simp, Ἰ, ὆, λ _ _ ↦ by simp, ἵ Ἰ Ἴ⟩
      · push Not at ὆; obtain ⟨ρ, ἱ, ἲ⟩ := ὆
        have ὇ : ρ ≠ ἰ := λ h ↦ ὎ (h ▸ ἲ)
        have ἶ : ‖ρ - ἰ‖ ≤ r := by simpa [Ň, ś] using ἱ
        have Ἵ : ‖ρ - ἰ‖ < R := lt_of_le_of_lt ἶ ἷ
        set Ἶ : ℂ → ℂ := λ z ↦ (((R : ℂ) ^ 2 - ŋ (ρ - ἰ) * (z - ἰ)) / (R : ℂ)) * dslope f ρ z
        have ὃ : Ľ Ἶ (closedBall ἰ R) := by
          have ὚ := isOpen_analyticAt ℂ f
          have Ὀ := ((Complex.differentiableOn_dslope (὚.mem_nhds (Ἰ ρ (Č ἷ.le ἱ)))).mpr
            (λ _ ὂ ↦ ὂ.differentiableAt.differentiableWithinAt)).analyticOnNhd ὚ |>.mono Ἰ
          exact (((analyticOnNhd_const.sub (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
            analyticOnNhd_const λ _ _ ↦ ĭ Ἲ.ne').mul Ὀ)
        have Ἳ : ∀ z ∈ closedBall ἰ R, f z = Ἶ z * À ἰ R ρ z := λ z ὂ ↦ by
          have Ὀ : (z - ρ) * dslope f ρ z = f z := by simpa [ἲ] using sub_smul_dslope f ρ z
          have Ἷ := Õ Ἲ Ἵ (by simpa [Ň, ś] using ὂ)
          have Ὂ := ĭ Ἲ.ne'
          dsimp only [Ἶ, À]; rw [← Ὀ]; field_simp [Ὂ, Ἷ]
        have Ὃ : Ἶ ἰ ≠ 0 := λ ὔ ↦ ὎ (by rw [Ἳ ἰ (ĩ Ἲ.le), ὔ, ź])
        have Ὄ : ∀ z ∈ sphere ἰ R, ‖Ἶ z‖ ≤ M₀ := λ z ὂ ↦ by
          have ὄ := ſ norm (Ἳ z (sphere_subset_closedBall ὂ))
          rw [ŷ, ú Ἲ Ἵ ὂ, ἄ] at ὄ; exact ὄ ▸ Ἴ z ὂ
        have Ὅ : M₀ < ‖Ἶ ἰ‖ * q ^ k := by
          have ὄ := ſ norm (Ἳ ἰ (ĩ Ἲ.le))
          rw [ŷ, ð Ἲ] at ὄ
          have ὓ : ‖f ἰ‖ * q ≤ ‖Ἶ ἰ‖ := by
            rw [ὄ, show q = R / r by rfl, mul_div_assoc', div_le_iff₀ ὘, show ‖Ἶ ἰ‖ * (‖ρ - ἰ‖ / R) * R = ‖Ἶ ἰ‖ * ‖ρ - ἰ‖ by field_simp [Ἲ.ne']]
            exact ē ἶ (Ť _)
          calc M₀ < ‖f ἰ‖ * q ^ (k + 1) := ὀ
            _ = (‖f ἰ‖ * q) * q ^ k := by rw [pow_succ']; ring
            _ ≤ ‖Ἶ ἰ‖ * q ^ k := đ ὓ (by positivity)
        obtain ⟨L₁, h, ὖ, Ἱ, ἴ, ἳ, ὁ⟩ := ih Ἶ ὃ Ὃ Ὄ Ὅ
        exact ⟨ρ :: L₁, h, λ w ὑ ↦ (List.mem_cons.mp ὑ).elim (λ e ↦ e ▸ ⟨ἱ, ὇⟩) (ὖ w),
          Ἱ, ἴ, λ z ὂ ↦ by rw [Ἳ z ὂ, ἳ z ὂ, Ő, List.prod_cons]; ring, ὁ⟩
  obtain ⟨L, h, Ὁ, Ἱ, ἴ, ἳ, ὁ⟩ := ὅ N g ὜ ὐ Ὑ ὕ
  refine ⟨L, h, λ ρ ὒ ↦ ⟨(Ὁ ρ ὒ).1, (Ὁ ρ ὒ).2, ?_⟩, λ ρ ἱ ἲ ↦ ?_, Ἱ, ἴ, ἳ, ὁ⟩
  · rw [ἳ ρ (Č ἷ.le (Ὁ ρ ὒ).1),
      List.prod_eq_zero (List.mem_map.mpr ⟨ρ, ὒ, by simp [À]⟩), Ź]
  · have ὔ := (mul_eq_zero.mp (ἲ ▸ ἳ ρ (Č ἷ.le ἱ)).symm).resolve_left (ἴ ρ ἱ)
    obtain ⟨w, ὏, ὗ⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp ὔ)
    have Ἷ := Õ Ἲ ((by simpa [Ň, ś] using (Ὁ w ὏).1 : ‖w - ἰ‖ ≤ r).trans_lt ἷ)
      (by simpa [Ň, ś] using Č ἷ.le ἱ)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp ὗ).resolve_right Ἷ)).resolve_left (ĭ Ἲ.ne'))) ▸ ὏
lemma í {h : ℂ → ℂ} {ἰ : ℂ} {r : ℝ} (Ἰ : 0 < r)
    (ἷ : Ĭ h (ball ἰ r)) (ἲ : ∀ z ∈ ball ἰ r, h z ≠ 0) :
    ∃ L : ℂ → ℂ, L ἰ = 0 ∧
      (∀ z ∈ ball ἰ r, HasDerivAt L (deriv h z / h z) z) ∧
      (∀ z ∈ ball ἰ r, cexp (L z) = h z / h ἰ) := by
  obtain ⟨F, Ἲ⟩ := ((ἷ.deriv isOpen_ball).div ἷ ἲ).isExactOn_ball
  set L : ℂ → ℂ := λ w ↦ F w - F ἰ
  have ἳ : ∀ z ∈ ball ἰ r, HasDerivAt L (deriv h z / h z) z := λ z ἶ ↦ (Ἲ z ἶ).sub_const _
  refine ⟨L, sub_self _, ἳ, λ z ἶ ↦ ?_⟩
  have ἴ : ∀ w ∈ ball ἰ r, HasDerivAt (λ x ↦ h x * cexp (-L x)) 0 w := λ w ἱ ↦ by
    refine ((ἷ.differentiableAt (isOpen_ball.mem_nhds ἱ)).hasDerivAt.mul (ἳ w ἱ).neg.cexp).congr_deriv ?_
    field_simp [ἲ w ἱ]; ring
  have ἵ := (convex_ball ἰ r).is_const_of_fderivWithin_eq_zero
    (λ w ἱ ↦ ((ἴ w ἱ).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt)
    (λ w ἱ ↦ by rw [fderivWithin_of_isOpen isOpen_ball ἱ, ((ἴ w ἱ).hasFDerivAt.restrictScalars ℝ).fderiv]; simp)
    ἶ (mem_ball_self Ἰ)
  simp only [L, sub_self, neg_zero, Ķ, ἄ] at ἵ
  have Ἱ : h z = h ἰ * cexp (L z) := by
    rw [← ἵ, Ŵ, ← ľ, neg_add_cancel, Ķ, ἄ]
  rw [Ἱ, mul_div_cancel_left₀ _ (ἲ ἰ (mem_ball_self Ἰ))]
lemma ϗ {ἱ : ℂ} {L : List ℂ} {F : ℂ → ℂ → ℂ} {F' : ℂ → ℂ}
    (ἴ : ∀ ρ ∈ L, HasDerivAt (F ρ) (F' ρ) ἱ) (ἲ : ∀ ρ ∈ L, F ρ ἱ ≠ 0) :
    HasDerivAt (λ z ↦ (L.map (λ ρ ↦ F ρ z)).prod)
      ((L.map (λ ρ ↦ F ρ ἱ)).prod * (L.map (λ ρ ↦ F' ρ / F ρ ἱ)).sum) ἱ := by
  induction L with
  | nil => simp [hasDerivAt_const]
  | cons a t ih =>
    have ἰ : (λ z ↦ ((a :: t).map (λ ρ ↦ F ρ z)).prod) = λ z ↦ F a z * (t.map (λ ρ ↦ F ρ z)).prod := by funext z; simp
    rw [ἰ]
    refine ((ἴ a (į ..)).fun_mul (ih (λ ρ ἳ ↦ ἴ ρ (Ĥ a ἳ))
      (λ ρ ἳ ↦ ἲ ρ (Ĥ a ἳ)))).congr_deriv ?_
    simp only [Ő, List.prod_cons, ő]; field_simp [ἲ a (į ..)]
lemma û {g : ℂ → ℂ} {ἰ : ℂ} {R r M : ℝ}
    (Ὃ : 0 < r) (Ἱ : r < R) (ὤ : 1 ≤ M)
    (ὣ : Ľ g (closedBall ἰ R)) (὘ : g ἰ ≠ 0)
    (Ὑ : ∀ z ∈ closedBall ἰ R, ‖g z‖ ≤ M * ‖g ἰ‖)
    (ὃ : ∀ ρ ∈ closedBall ἰ r, g ρ = 0 → ρ.re ≤ ἰ.re)
    {S : List ℂ} (὚ : S.Nodup) (Ὕ : ∀ ρ ∈ S, ρ ∈ closedBall ἰ r ∧ g ρ = 0) :
    (-deriv g ἰ / g ἰ).re ≤ (2 / r) * Real.log M -
      (S.map (λ ρ ↦ (1 / (ἰ - ρ)).re - (ἰ - ρ).re / R ^ 2)).sum := by
  have Ἲ := lt_trans Ὃ Ἱ
  obtain ⟨L, h, ὕ, ὂ, Ἷ, ἳ, ἴ, ὒ⟩ :=
    ϖ Ὃ Ἱ ὣ ὘ (λ z ἷ ↦ Ὑ z (sphere_subset_closedBall ἷ))
  have ὀ : ‖(L.map (λ ρ ↦ À ἰ R ρ ἰ)).prod‖ ≤ 1 := by
    have Ὄ : ∀ l : List ℂ, (∀ ρ ∈ l, ‖ρ - ἰ‖ ≤ R) → ‖(l.map (λ ρ ↦ À ἰ R ρ ἰ)).prod‖ ≤ 1 := λ l ↦ by
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro ὜; simp only [Ő, List.prod_cons, ŷ]
        have ὞ : ‖À ἰ R a ἰ‖ ≤ 1 := by rw [ð Ἲ, div_le_one Ἲ]; exact ὜ a (į ..)
        exact (Ū ὞ (ih λ ρ ἱ ↦ ὜ ρ (Ĥ a ἱ)) (Ť _) zero_le_one).trans_eq (ἃ 1)
    exact Ὄ L λ ρ ἱ ↦ (by simpa [Ň, ś] using (ὕ ρ ἱ).1 : ‖ρ - ἰ‖ ≤ r).trans Ἱ.le
  have ὁ : ‖g ἰ‖ ≤ ‖h ἰ‖ := by
    have ὔ := ſ norm (ἴ ἰ (ĩ Ἲ.le)); rw [ŷ] at ὔ
    exact ὔ.le.trans (Ę (Ť _) ὀ)
  have ἲ := ἳ ἰ (ĩ Ὃ.le)
  obtain ⟨Log, Ὁ, ἵ, Ἰ⟩ := í Ὃ
    (Ἷ.mono (ę.trans (Č Ἱ.le))).differentiableOn
    (λ z ἷ ↦ ἳ z (ę ἷ))
  have ὖ : ‖deriv h ἰ / h ἰ‖ ≤ (2 / r) * Real.log M := by
    have ὔ := ό Ὃ (λ z ἷ ↦ (ἵ z ἷ).differentiableAt.differentiableWithinAt)
      (λ z ἷ ↦ by
        have Ὗ : rexp (Log z).re = ‖h z / h ἰ‖ := by rw [← norm_exp, Ἰ z ἷ]
        rw [← Ŗ (Log z).re, Ὗ]
        exact ŀ (by rw [Ÿ]; exact ἂ (ĺ (ἳ z (ę ἷ))) (ĺ ἲ))
          (by rw [Ÿ, div_le_iff₀ (ĺ ἲ)]
              exact (ὒ z (Č Ἱ.le (ę ἷ))).trans (ē ὁ (by linarith))))
    rwa [(ἵ ἰ (mem_ball_self Ὃ)).deriv, Ὁ, ἀ, ż] at ὔ
  have Ἳ : ∀ ρ ∈ L, À ἰ R ρ ἰ ≠ 0 := λ ρ ἱ ↦ by
    rw [Ü Ἲ]
    exact div_ne_zero (neg_ne_zero.mpr (Ń (ὕ ρ ἱ).2.1)) (ĭ Ἲ.ne')
  have Ὅ := ϗ (L := L)
    (F := λ ρ z ↦ À ἰ R ρ z) (F' := λ ρ ↦ deriv (À ἰ R ρ) ἰ)
    (λ ρ _ ↦ (Ñ Ἲ).congr_deriv (Ñ Ἲ).deriv.symm) Ἳ
  have ἶ : g =ᶠ[𝓝 ἰ] λ z ↦ h z * (L.map (λ ρ ↦ À ἰ R ρ z)).prod := by
    filter_upwards [closedBall_mem_nhds ἰ Ἲ] with z ἷ; exact ἴ z ἷ
  have ὅ : (L.map (λ ρ ↦ À ἰ R ρ ἰ)).prod ≠ 0 :=
    List.prod_ne_zero λ Ὂ ↦ by obtain ⟨ρ, ἱ, ὡ⟩ := List.mem_map.mp Ὂ; exact Ἳ ρ ἱ ὡ
  have ὆ : deriv g ἰ / g ἰ = deriv h ἰ / h ἰ + (L.map (λ ρ ↦ deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ)).sum := by
    rw [ἶ.deriv_eq, ((Ἷ ἰ (ĩ Ἲ.le)).differentiableAt.hasDerivAt.fun_mul Ὅ).deriv,
      ἴ ἰ (ĩ Ἲ.le)]
    field_simp [ἲ, ὅ]
  set φ : ℂ → ℝ := λ ρ ↦ (1 / (ἰ - ρ)).re - (ἰ - ρ).re / R ^ 2
  have Ἴ : ∀ ρ ∈ L, (deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ).re = φ ρ := λ ρ ἱ ↦ by
    rw [Þ Ἲ (ὕ ρ ἱ).2.1]
    have ὎ : (1 / (ἰ - ρ)).re = (ἰ - ρ).re / ‖ἰ - ρ‖ ^ 2 := by rw [ἁ, Ἂ, İ]
    dsimp only [φ]; rw [὎]; ring
  have Ἵ : ((L.map (λ ρ ↦ deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ)).sum).re = (L.map φ).sum := by
    have Ὂ : ((L.map (λ ρ ↦ deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ)).sum).re =
        (L.map (λ ρ ↦ (deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ).re)).sum := by
      simpa [List.map_map, Function.comp_def] using map_list_sum reAddGroupHom (L.map (λ ρ ↦ deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ))
    rw [Ὂ]; congr 1; exact List.map_congr_left λ ρ ἱ ↦ Ἴ ρ ἱ
  have ὇ : ∀ ρ ∈ L, 0 ≤ φ ρ := λ ρ ἱ ↦ by
    obtain ⟨Ὂ, ὓ, ἷ⟩ := ὕ ρ ἱ
    rw [← Ἴ ρ ἱ, Þ Ἲ ὓ]
    have ὄ : 0 < ‖ἰ - ρ‖ := ĺ (Ń ὓ.symm)
    have ὗ : ‖ἰ - ρ‖ < R := by rw [norm_sub_rev]; exact (by simpa [Ň, ś] using Ὂ : ‖ρ - ἰ‖ ≤ r).trans_lt Ἱ
    exact mul_nonneg (by simp [ὃ ρ Ὂ ἷ]) (ŉ (by rw [ἁ, ἁ]; exact inv_anti₀ (sq_pos_of_pos ὄ) (Ĺ ὄ.le ὗ.le 2)))
  have ὏ : ∀ {A B : List ℂ}, A.Nodup → (∀ ρ ∈ A, ρ ∈ B) → (∀ ρ ∈ B, 0 ≤ φ ρ) → (A.map φ).sum ≤ (B.map φ).sum := by
    intro A; induction A with
    | nil => intro B _ _ Ὀ; exact List.sum_nonneg λ x ὢ => by obtain ⟨ρ, ἱ, rfl⟩ := List.mem_map.mp ὢ; exact Ὀ ρ ἱ
    | cons a t ih =>
      intro B ὐ ὑ Ὀ
      have Ἶ := List.nodup_cons.mp ὐ
      have Ὓ := ((List.perm_cons_erase (ὑ a (į ..))).map φ).sum_eq
      simp only [Ő, ő] at Ὓ ⊢
      rw [Ὓ]; linarith [ih Ἶ.2 (λ ρ ἱ ↦ (List.mem_erase_of_ne (λ e ↦ by subst e; exact Ἶ.1 ἱ)).mpr (ὑ ρ (Ĥ a ἱ)))
        (λ ρ ἱ ↦ Ὀ ρ (List.mem_of_mem_erase ἱ))]
  have ὠ := ὏ ὚ (λ ρ ἱ ↦ ὂ ρ (Ὕ ρ ἱ).1 (Ὕ ρ ἱ).2) ὇
  rw [show -deriv g ἰ / g ἰ = -(deriv g ἰ / g ἰ) by ring, ὆, neg_add, ἇ, neg_re, neg_re, Ἵ]
  linarith [(ŵ (Ņ (deriv h ἰ / h ἰ))).1]
def Á (t : ℝ) : ℝ := t - (⌊t⌋₊ : ℝ)
lemma õ {t : ℝ} (ἰ : 0 ≤ t) : 0 ≤ Á t :=
  ŉ (ş ἰ)
lemma Ϣ (t : ℝ) : Á t < 1 := by
  unfold Á
  linarith [Nat.lt_floor_add_one t]
lemma ϓ {t : ℝ} (ἰ : 0 ≤ t) : ‖((Á t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Ů, ħ (õ ἰ)]
  exact (Ϣ t).le
lemma ó : Measurable Á :=
  measurable_id.sub (measurable_from_top.comp Nat.measurable_floor)
lemma ϒ :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  set A : Set ℂ := {s | 1 < s.re}
  set B : Set ℂ := {s | 0 < s.re ∧ 0 < s.im}
  set C : Set ℂ := {s | 0 < s.re ∧ s.im < 0}
  set D : Set ℂ := {s | 0 < s.re ∧ s.re < 1}
  have ἰ : IsPreconnected (((A ∪ B) ∪ C) ∪ D) :=
    ((((Ě 1).isPreconnected.union' ⟨2 + I, by simp, by simp⟩
      ((Ě 0).inter (convex_halfSpace_im_gt 0)).isPreconnected).union'
      ⟨2 - I, Or.inl (by simp), by simp⟩
      ((Ě 0).inter (convex_halfSpace_im_lt 0)).isPreconnected).union'
      ⟨(1 / 2 : ℂ) + I, Or.inl (Or.inr (by norm_num [B])), by norm_num [D]⟩
      ((Ě 0).inter (convex_halfSpace_re_lt 1)).isPreconnected)
  convert ἰ using 1
  ext s; simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff, mem_union, A, B, C, D]
  constructor
  · rintro ⟨Ô, ἳ⟩
    rcases lt_trichotomy s.re 1 with h | h | h
    · exact Or.inr ⟨Ô, h⟩
    · rcases lt_or_gt_of_ne (λ ἲ ↦ ἳ (ť h ἲ)) with ἲ | ἲ
      · exact Or.inl (Or.inr ⟨Ô, ἲ⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨Ô, ἲ⟩))
    · exact Or.inl (Or.inl (Or.inl h))
  · rintro (((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact ⟨by linarith, λ ἱ ↦ by subst ἱ; norm_num at h⟩
    · exact ⟨h1, λ ἱ ↦ by subst ἱ; norm_num at h2⟩
    · exact ⟨h1, λ ἱ ↦ by subst ἱ; norm_num at h2⟩
    · exact ⟨h1, λ ἱ ↦ by subst ἱ; norm_num at h2⟩
lemma ö {s : ℂ} (ἲ : 0 < s.re) :
    IntegrableOn (λ t : ℝ ↦ ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
  refine (Ď (show -s.re - 1 < -1 by linarith) zero_lt_one).mono'
    (((ı.comp ó).mul
      (ı.pow_const (-s - 1))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem Ĳ] with t ἱ
  have ἰ : 0 < t := ĳ ἱ
  rw [ŷ, č ἰ]
  exact Ĝ (ķ ἰ.le _) (ϓ ἰ.le)
lemma ϙ {s : ℂ} (ἷ : 0 < s.re) :
    IntegrableOn (λ t : ℝ ↦ ((Á t : ℝ) : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1))) (Ioi (1 : ℝ)) ∧
    HasDerivAt (λ z : ℂ ↦ ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))
      (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1))) s := by
  set ε : ℝ := s.re / 3
  have ἳ : 0 < ε := by positivity
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := λ z t ↦ ((Á t : ℝ) : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-z - 1)))
    (ball_mem_nhds s ἳ)
    (Ģ λ z ↦ ((ı.comp ó).mul (ı.pow_const (-z - 1))).aestronglyMeasurable)
    (ö ἷ)
    (((ı.comp ó).mul ((ı.comp Real.measurable_log).neg.mul (ı.pow_const (-s - 1)))).aestronglyMeasurable)
    ?_ ((Ď (by linarith : -ε - 1 < -1) zero_lt_one).const_mul ε⁻¹) ?_
  · filter_upwards [ae_restrict_mem Ĳ] with t ἱ z ἶ
    have ἰ : 0 < t := ĳ ἱ
    have ἴ : 2 * ε < z.re := by
      have := (Ņ (z - s)).trans_lt (by simpa [ś] using Ŷ.mp ἶ)
      simp only [ἆ] at this; dsimp only [ε] at this ⊢; linarith [(abs_sub_lt_iff.mp this).2]
    simp only [ŷ, norm_neg, Ů, ħ (Ŀ ἱ.le),
      ħ (õ ἰ.le), č ἰ]
    have ἲ : Real.log t ≤ ε⁻¹ * t ^ ε := by linarith [Real.log_le_rpow_div ἰ.le ἳ, show t ^ ε / ε = ε⁻¹ * t ^ ε by ring]
    refine (Ĝ (mul_nonneg (Ŀ ἱ.le) (ķ ἰ.le _)) (Ϣ t).le).trans ?_
    refine (đ ἲ (ķ ἰ.le _)).trans ?_
    rw [Ŵ, ← Real.rpow_add ἰ]
    exact ē (ą ἱ.le (by simp; linarith)) (by positivity)
  · filter_upwards [ae_restrict_mem Ĳ] with t ἱ z _
    have ἵ : HasDerivAt (λ w : ℂ ↦ (t : ℂ) ^ (-w - 1)) ((t : ℂ) ^ (-z - 1) * Complex.log (t : ℂ) * (-1)) z := by
      simpa using ((hasDerivAt_id z).neg.sub_const 1).const_cpow (Or.inl (ĭ (ĳ ἱ).ne'))
    refine (ἵ.const_mul _).congr_deriv ?_; dsimp only [Function.comp_apply]; rw [ofReal_log (ĳ ἱ).le]; ring
lemma Ϡ :
    Ľ (λ s : ℂ ↦ ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) {s : ℂ | 0 < s.re} :=
  DifferentiableOn.analyticOnNhd (λ _ ἰ ↦ (ϙ ἰ).2.differentiableAt.differentiableWithinAt)
    (isOpen_lt ļ ō)
lemma Ì {s : ℂ} (Ὄ : 0 < s.re) (Ὁ : s ≠ 1) :
    riemannZeta s - 1 / (s - 1) = 1 - s * ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} \ {(1 : ℂ)}
  have Ἷ : Ľ (λ z ↦ riemannZeta z - 1 / (z - 1)) U :=
    DifferentiableOn.analyticOnNhd (λ z ἷ ↦ ((differentiableAt_riemannZeta ἷ.2).sub
      ((differentiableAt_const 1).div (ī.sub (differentiableAt_const 1)) (Ń ἷ.2))).differentiableWithinAt)
      ((isOpen_lt ļ ō).sdiff isClosed_singleton)
  have ὀ : Ľ (λ z ↦ 1 - z * ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) U :=
    analyticOnNhd_const.sub (analyticOnNhd_id.mul (Ϡ.mono sdiff_subset))
  refine Ἷ.eqOn_of_preconnected_of_eventuallyEq ὀ ϒ
    ⟨by norm_num, by norm_num⟩
    (eventually_of_mem ((isOpen_lt ļ ō).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)) λ z ἷ ↦ ?_) ⟨Ὄ, Ὁ⟩
  change 1 < z.re at ἷ
  have ὁ : 0 < z.re := ĳ ἷ
  have ἲ : z - 1 ≠ 0 := Ń λ h ↦ by rw [h, Ἁ] at ἷ; linarith
  have Ἰ : 1 - z ≠ 0 := λ h ↦ ἲ (by linear_combination -h)
  have ἱ : z ≠ 0 := λ h ↦ by rw [h, ἀ] at ὁ; linarith
  have ἰ := ö ὁ
  have Ἱ : ∀ n : ℕ, 1 ≤ n →
      z * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
        (1 / (1 - z)) * (((n + 1 : ℕ) : ℂ) ^ (1 - z) - (n : ℂ) ^ (1 - z)) - ((n + 1 : ℕ) : ℂ) ^ (-z) := λ n Ὀ ↦ by
    have Ἲ : (0 : ℝ) < n := Ļ (by omega)
    have ἴ : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((t : ℂ) ^ (-z) - (n : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ t ∂volume, t ≠ ((n + 1 : ℕ) : ℝ) by rw [ae_iff]; simp [measure_singleton]] with t Ἵ ὆
      rw [uIoc_of_le (by exact_mod_cast Nat.le_succ n)] at ὆
      have ἳ : (0 : ℝ) < t := Ἲ.trans_le ὆.1.le
      have ὇ : Nat.floor t = n := (Nat.floor_eq_iff ἳ.le).mpr ⟨὆.1.le, by exact_mod_cast lt_of_le_of_ne ὆.2 Ἵ⟩
      simp only [Á, ὇, ofReal_sub, ņ, sub_mul]; congr 1
      rw [show (t : ℂ) * (t : ℂ) ^ (-z - 1) = (t : ℂ) ^ (1 + (-z - 1)) by rw [cpow_add _ _ (ĭ ἳ.ne'), cpow_one]]; congr 1; ring
    rw [ἴ, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := λ x : ℝ ↦ (x : ℂ) ^ (1 - z) / (1 - z) + (n : ℂ) * ((x : ℂ) ^ (-z) / z))
      (λ t Ἵ ↦ by
        rw [uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at Ἵ
        have ἳ : (0 : ℝ) < t := Ἲ.trans_le Ἵ.1
        have ὂ : ∀ w : ℂ, HasDerivAt (λ x : ℝ ↦ (x : ℂ) ^ w) (w * (t : ℂ) ^ (w - 1)) t := λ w ↦ by
          simpa using ((hasDerivAt_id (t : ℂ)).cpow_const (c := w) (Or.inl (show 0 < (t : ℂ).re by simpa))).comp_ofReal
        refine (((ὂ (1 - z)).div_const (1 - z)).add (((ὂ (-z)).div_const z).const_mul (n : ℂ))).congr_deriv ?_
        rw [show (1 - z) - 1 = -z by ring]; field_simp [Ἰ, ἱ]; ring)
      (ContinuousOn.intervalIntegrable λ t Ἵ ↦ by
        rw [uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at Ἵ
        have ἳ : (0 : ℝ) < t := Ἲ.trans_le Ἵ.1
        exact ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ἳ.ne')).sub (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ἳ.ne')))).continuousWithinAt)]
    have ἵ : ∀ k : ℕ, 1 ≤ k → (k : ℂ) ^ (1 - z) = (k : ℂ) * (k : ℂ) ^ (-z) := λ k Ὂ ↦ by
      rw [show 1 - z = 1 + (-z) by ring, cpow_add _ _ (ģ (by omega)), cpow_one]
    simp only [ņ, ἵ (n + 1) (by omega), ἵ n Ὀ]; push_cast; field_simp [Ἰ, ἱ]; ring
  have ὃ : ∀ N : ℕ, 1 ≤ N →
      z * ∫ t in (1 : ℝ)..(N : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
        (1 / (1 - z)) * ((N : ℂ) ^ (1 - z) - 1) - (∑ k ∈ œ (N + 1), (k : ℂ) ^ (-z) - 1) := λ N Ἶ ↦ by
    have ἶ := intervalIntegral.sum_integral_adjacent_intervals_Ico Ἶ (a := λ n : ℕ ↦ (n : ℝ))
      (f := λ t : ℝ ↦ ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))
      (λ k Ὂ ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast Nat.le_succ k)).mpr
        (ἰ.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by exact_mod_cast Ὂ.1)))))
    simp only [Ŝ] at ἶ
    rw [← ἶ, Finset.mul_sum, ĵ rfl λ n Ὀ ↦ Ἱ n (Finset.mem_Ico.mp Ὀ).1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1; simpa using Finset.sum_Ico_sub (f := λ n : ℕ ↦ (n : ℂ) ^ (1 - z)) Ἶ
    · have Ὃ : ∑ k ∈ œ (N + 1), (k : ℂ) ^ (-z) = 1 + ∑ n ∈ Finset.Ico 1 N, ((n + 1 : ℕ) : ℂ) ^ (-z) := by
        rw [Finset.sum_range_succ', show ((0 : ℕ) : ℂ) ^ (-z) = 0 by simp [zero_cpow (neg_ne_zero.mpr ἱ)], Ż,
          ← Nat.sub_add_cancel Ἶ, Finset.sum_range_succ', zero_add, Ŝ, Complex.one_cpow, add_comm]
        congr 1; rw [Finset.sum_Ico_eq_sum_range]; refine ĵ rfl λ m _ ↦ by congr 1; push_cast; ring
      linear_combination -Ὃ
  have Ἳ : Tendsto (λ N : ℕ ↦ (N : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := λ N : ℕ ↦ (N : ℝ) ^ (1 - z.re))
      (by filter_upwards [Ī 1] with N Ἶ
          rw [norm_norm, ← ņ, č (Ļ (by omega))]; simp)
      (((tendsto_rpow_neg_atTop (show 0 < z.re - 1 by linarith)).comp tendsto_natCast_atTop_atTop).congr λ N ↦ by dsimp; congr 1; ring)
  have Ἴ : Tendsto (λ N : ℕ ↦ ∑ k ∈ œ (N + 1), (k : ℂ) ^ (-z)) atTop (𝓝 (riemannZeta z)) := by
    have ὄ := (Complex.summable_one_div_nat_cpow.mpr ἷ).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rw [← zeta_eq_tsum_one_div_nat_cpow ἷ] at ὄ
    exact ὄ.congr λ N ↦ ĵ rfl λ k _ ↦ by simp [cpow_neg]
  have ὅ := tendsto_nhds_unique
    ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 ἰ tendsto_natCast_atTop_atTop).const_mul z)
    ((((Ἳ.sub tendsto_const_nhds).const_mul (1 / (1 - z))).sub (Ἴ.sub tendsto_const_nhds)).congr'
      (by filter_upwards [Ī 1] with N Ἶ; exact (ὃ N Ἶ).symm))
  rw [show 1 / (1 - z) * (0 - 1) = 1 / (z - 1) by field_simp [Ἰ, ἲ]; ring] at ὅ; linear_combination ὅ
lemma Ú {a : ℝ} (ἵ : 1 ≤ a) {s : ℂ} (ἶ : 0 < s.re) :
    ‖∫ t in Ioi a, ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re) / s.re := by
  have ἲ : 0 < a := ĥ ἵ
  have Ô : -s.re - 1 < -1 := by linarith
  have ἰ : IntegrableOn (λ t : ℝ ↦ t ^ (-s.re - 1)) (Ioi a) :=
    Ď Ô ἲ
  have ἱ : ∫ t in Ioi a, t ^ (-s.re - 1) = a ^ (-s.re) / s.re := by
    rw [integral_Ioi_rpow_of_lt Ô ἲ]
    have ἷ : -s.re - 1 + 1 = -s.re := by ring
    rw [ἷ]; field_simp [ἶ.ne']
  calc ‖∫ t in Ioi a, ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ∫ t in Ioi a, ‖((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi a, t ^ (-s.re - 1) := by
        refine setIntegral_mono_on ?_ ἰ Ĳ λ t Ἰ ↦ ?_
        · exact ((ö ἶ).mono_set (Ioi_subset_Ioi ἵ)).norm
        · have ἳ : 0 < t := ἲ.trans Ἰ
          rw [ŷ, č ἳ]
          have ἴ : (-s - 1).re = -s.re - 1 := by simp
          rw [ἴ]
          exact Ĝ (ķ ἳ.le _) (ϓ ἳ.le)
    _ = a ^ (-s.re) / s.re := ἱ
lemma ä {σ : ℝ} (Ἰ : 1 < σ) :
    (riemannZeta (σ : ℂ)).im = 0 ∧
    1 / (σ - 1) ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have ἰ : 0 < (σ : ℂ).re := by simp; linarith
  have ἲ : (σ : ℂ) ≠ 1 := λ h ↦ by have := ſ Complex.re h; simp at this; linarith
  have ἳ := ſ Complex.re (Ì ἰ ἲ)
  rw [ἆ, ἆ, Ἁ, Ō,
    show (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) by rw [← ũ, ← ofReal_sub, ← Ũ, ů]] at ἳ
  have ἴ : (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re ≤ 1 / σ := by
    simpa [ŏ] using (re_le_norm _).trans (Ú le_rfl ἰ)
  have ἶ : 0 ≤ (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re := by
    rw [← Ţ, ← reCLM.integral_comp_comm (ö ἰ)]
    refine setIntegral_nonneg Ĳ λ t ἷ ↦ ?_
    have ἱ : 0 < t := ĳ ἷ
    rw [Ţ, show -(σ : ℂ) - 1 = ((-σ - 1 : ℝ) : ℂ) by push_cast; ring, ← š ἱ.le, ← ofReal_mul, ů]
    exact mul_nonneg (õ ἱ.le) (ķ ἱ.le _)
  have ἵ : σ * (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re ≤ 1 := by
    have := ē ἴ (by linarith : 0 ≤ σ); rwa [mul_one_div_cancel (by linarith : σ ≠ 0)] at this
  refine ⟨riemannZeta_im_eq_zero_of_one_lt Ἰ, by linarith, ?_⟩
  have : 1 / (σ - 1) + 1 = σ / (σ - 1) := by field_simp [(by linarith : σ - 1 ≠ 0)]; ring
  nlinarith
lemma Ò {f : ℕ → ℂ} (ἷ : ∀ n, ‖f n‖ ≤ 1)
    {σ : ℝ} (Ἰ : 1 < σ) (t : ℝ) :
    ‖LSeries f ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
  have ἵ : 1 < (σ : ℂ).re := by simp [Ἰ]
  have ἳ : ∀ n : ℕ, ‖LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n‖ ≤ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := λ n ↦ by
    rcases Ž n 0 with rfl | ἴ; · simp [LSeries.term]
    rw [Ė ἴ, Ÿ, ĕ (Į ἴ),
      show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg ἴ, Ŏ (ł n), ň]
    exact Ĝ (inv_nonneg.mpr (ķ (ł n) σ)) (ἷ n)
  have ἰ : ž (λ n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) :=
    (Ā ἵ).norm.congr λ n ↦ by
      rcases Ž n 0 with rfl | ἴ; · simp [LSeries.term]
      rw [Ė ἴ, ċ, if_neg ἴ, Ŝ, Ÿ, norm_one,
        ĕ (Į ἴ), ů, if_neg ἴ, ἁ, Ŏ (ł n)]
  have ἱ : ž (λ n : ℕ ↦ ‖LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n‖) :=
    Summable.of_nonneg_of_le (λ _ ↦ Ť _) ἳ ἰ
  have ἲ : (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    rw [← Ă ἵ]; unfold LSeries
    rw [← Ţ, reCLM.map_tsum (Ā ἵ)]
    refine tsum_congr λ n ↦ ?_
    rcases Ž n 0 with rfl | ἴ; · simp [LSeries.term]
    have ἶ : (0 : ℝ) < n := Ļ (Į ἴ)
    simp only [LSeries.term, ἴ, ↓reduceIte, ċ, Ŝ, Ţ]
    rw [show ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) by rw [← ņ, š ἶ.le],
      ← ũ, ← Ũ, ů, ἁ, Ŏ ἶ.le]
  rw [ἲ]; exact (norm_tsum_le_tsum_norm ἱ).trans (ἱ.tsum_le_tsum ἳ ἰ)
lemma ô (n : ℕ) : ‖(ď n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  · simp [ď, h]
lemma ø {σ : ℝ} (ἳ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have ἲ : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [ἳ]
  have ἵ : ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    rw [← Ă ἲ]
    refine Ò (λ n ↦ ?_) ἳ t
    rcases Ž n 0 with rfl | ἷ
    · simp
    · simp [ἷ]
  have ἶ : ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    have ἰ := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius ἲ
    rw [Ă ἲ] at ἰ
    have ἱ : 1 / riemannZeta ((σ : ℂ) + I * (t : ℂ)) =
        LSeries (λ n ↦ (ď n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
      have ἴ : riemannZeta ((σ : ℂ) + I * (t : ℂ)) ≠ 0 :=
        ć ἲ.le
      rw [div_eq_iff ἴ, mul_comm, ἰ]
    rw [ἱ]
    exact Ò ô ἳ t
  exact ⟨ἵ, ἶ, (ä ἳ).2.2⟩
lemma ϊ {σ : ℝ} (ὀ : 1 < σ) :
    (Æ (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
  have ἱ : 0 < (σ : ℂ).re := by simp; linarith
  have ἶ : (σ : ℂ) ≠ 1 := λ h ↦ by have := ſ Complex.re h; simp at this; linarith
  obtain ⟨ἳ, Ἰ⟩ := ϙ ἱ
  have Ἱ : riemannZeta =ᶠ[𝓝 (σ : ℂ)] λ z : ℂ ↦ 1 / (z - 1) + 1 - z * ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    filter_upwards [((isOpen_lt ļ ō).sdiff isClosed_singleton).mem_nhds ⟨ἱ, ἶ⟩] with z Ἵ
    linear_combination Ì Ἵ.1 Ἵ.2
  have ἰ : HasDerivAt (λ z : ℂ ↦ 1 / (z - 1)) (-1 / ((σ : ℂ) - 1) ^ 2) (σ : ℂ) :=
    ((((hasDerivAt_id' (σ : ℂ)).sub_const 1).inv (Ń ἶ)).congr_of_eventuallyEq (Ģ λ _ ↦ by simp)).congr_deriv (by ring)
  have Ἲ : deriv riemannZeta (σ : ℂ) = -1 / ((σ : ℂ) - 1) ^ 2 - (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)) -
      (σ : ℂ) * (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))) := by
    rw [Ἱ.deriv_eq, ((ἰ.add_const (1 : ℂ)).fun_sub ((hasDerivAt_id' (σ : ℂ)).fun_mul Ἰ)).deriv]; ring
  have Ἳ : (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re ≤ 1 / σ := by
    simpa [ŏ] using (re_le_norm _).trans (Ú le_rfl ἱ)
  have Ἴ : (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))).re ≤ 0 := by
    rw [← Ţ, ← reCLM.integral_comp_comm ἳ]
    refine setIntegral_nonpos Ĳ λ t Ἶ ↦ ?_
    have ἲ : 0 < t := ĳ Ἶ
    rw [Ţ, show (t : ℂ) ^ (-(σ : ℂ) - 1) = ((t ^ (-σ - 1) : ℝ) : ℂ) by rw [show -(σ : ℂ) - 1 = ((-σ - 1 : ℝ) : ℂ) by push_cast; ring, š ἲ.le]]
    simp only [Ἀ, neg_re, ů, Ű, Complex.neg_im, Ź, ż, ź]
    linarith [mul_nonneg (õ ἲ.le) (mul_nonneg (Ŀ Ἶ.le) (ķ ἲ.le (-σ - 1)))]
  have ἷ : (-deriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) ^ 2 + 1 / σ := by
    have Ἷ : (-1 / ((σ : ℂ) - 1) ^ 2).re = -(1 / (σ - 1) ^ 2) := by
      rw [show ((σ : ℂ) - 1) ^ 2 = (((σ - 1) ^ 2 : ℝ) : ℂ) by push_cast; ring, neg_div, neg_re, ← ũ, ← Ũ, ů]
    rw [Ἲ]; simp only [neg_sub, ἆ, Ō, Ἷ]; nlinarith
  obtain ⟨ἴ, ἵ, _⟩ := ä ὀ
  unfold Æ
  rw [show riemannZeta (σ : ℂ) = (((riemannZeta (σ : ℂ)).re : ℝ) : ℂ) from ť (by simp) (by simp [ἴ]), div_ofReal_re]
  calc (-deriv riemannZeta (σ : ℂ)).re / (riemannZeta (σ : ℂ)).re
      ≤ (1 / (σ - 1) ^ 2 + 1 / σ) / (1 / (σ - 1)) := div_le_div₀ (by positivity) ἷ (by positivity) ἵ
    _ = 1 / (σ - 1) + (σ - 1) / σ := by field_simp [(by linarith : σ - 1 ≠ 0), (by linarith : σ ≠ 0)]
    _ ≤ 1 / (σ - 1) + 1 := by linarith [(div_le_one (by linarith : 0 < σ)).mpr (by linarith : σ - 1 ≤ σ)]
def Ï (z : ℂ) : ℂ :=
  1 + (z - 1) *
    (1 - z * ∫ t in Ioi (1 : ℝ),
      ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))
def ü (z : ℂ) : ℂ :=
  -deriv Ï z / Ï z
lemma Ë {z : ℂ} (ἲ : 0 < z.re) (ἰ : z ≠ 1) :
    Ï z = (z - 1) * riemannZeta z := by
  unfold Ï
  rw [← Ì ἲ ἰ]
  have ἱ : z - 1 ≠ 0 := Ń ἰ
  field_simp [ἱ]
  ring
lemma ϡ : Ĭ Ï {z : ℂ | 0 < z.re} :=
  (ě 1).add ((differentiableOn_id.sub (ě 1)).mul
    ((ě 1).sub (differentiableOn_id.mul Ϡ.differentiableOn)))
lemma ϔ {z : ℂ} (Ἰ : 0 < z.re) (ἲ : z ≠ 1)
    (ἶ : riemannZeta z ≠ 0) :
    ü z = (-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) := by
  have ἳ : IsOpen ({w : ℂ | 0 < w.re} \ {(1 : ℂ)}) :=
    (isOpen_lt ļ ō).sdiff isClosed_singleton
  have ἴ : Ï =ᶠ[𝓝 z] λ w : ℂ ↦ (w - 1) * riemannZeta w := by
    filter_upwards [ἳ.mem_nhds ⟨Ἰ, ἲ⟩] with w ἷ
    exact Ë ἷ.1 ἷ.2
  have ἵ : HasDerivAt (λ w : ℂ ↦ (w - 1) * riemannZeta w)
      (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z :=
    ((hasDerivAt_id z).sub_const 1).mul (differentiableAt_riemannZeta ἲ).hasDerivAt
  have ἰ : deriv Ï z = riemannZeta z + (z - 1) * deriv riemannZeta z := by
    rw [ἴ.deriv_eq, ἵ.deriv, ἃ]
  unfold ü
  rw [ἰ, Ë Ἰ ἲ]
  have ἱ : z - 1 ≠ 0 := Ń ἲ
  field_simp [ἱ, ἶ]
  ring
def Í : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)
lemma ϰ : ž (λ k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
lemma å : (1 : ℝ) ≤ Í := by
  have ἰ : ((0 + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) = 1 := by simp
  rw [← ἰ]
  exact ϰ.le_tsum 0 (λ k _ ↦ by positivity)
lemma Ϙ {N : ℕ} [ἅ N]
    (χ : ğ N) (ἳ : χ ≠ 1) (t : ℝ) {z : ℂ}
    (ἴ : z ∈ ball (2 + I * (t : ℂ)) (7 / 4 : ℝ)) :
    ‖χ.LFunction z‖ ≤ Í * (4 + |t|) * (N : ℝ) ^ 2 := by
  rw [ϋ t χ ἳ ἴ, Î]
  have ἰ : ž (Ê t N) :=
    à t N
  have ἱ : ž (λ k ↦ ‖Ð χ k z‖) :=
    ἰ.of_nonneg_of_le (λ _ ↦ Ť _)
      (λ k ↦ ã t χ ἳ k ἴ)
  refine (norm_tsum_le_tsum_norm ἱ).trans ?_
  refine (ἱ.tsum_le_tsum (λ k ↦ ã t χ ἳ k ἴ) ἰ).trans ?_
  have ἲ : (∑' k : ℕ, Ê t N k) =
      ((4 + |t|) * (N : ℝ) ^ 2) * Í := by
    unfold Ê Í
    exact tsum_mul_left
  rw [ἲ]
  linarith [show ((4 + |t|) * (N : ℝ) ^ 2) * Í = Í * (4 + |t|) * (N : ℝ) ^ 2 by ring]
lemma é {N : ℕ} [ἅ N]
    (χ : ğ N) (ἳ : χ ≠ 1) {σ t : ℝ} (ἴ : 1 < σ) (ἵ : σ ≤ 5 / 4)
    {z : ℂ} (ἶ : z ∈ closedBall ((σ : ℂ) + I * (t : ℂ)) (1 / 2 : ℝ)) :
    ‖χ.LFunction z‖ ≤ Í * (4 + |t|) * (N : ℝ) ^ 2 := by
  apply Ϙ χ ἳ t
  rw [Ŷ]
  rw [Ň] at ἶ
  have ἱ : dist ((σ : ℂ) + I * (t : ℂ)) (2 + I * (t : ℂ)) = 2 - σ := by
    rw [ś]
    have ἰ : ((σ : ℂ) + I * (t : ℂ)) - (2 + I * (t : ℂ)) = (((σ - 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [ἰ, Ů, ĸ, abs_of_neg (by linarith)]
    ring
  have ἲ := dist_triangle z ((σ : ℂ) + I * (t : ℂ)) (2 + I * (t : ℂ))
  linarith
lemma æ {f : ℕ → ℂ} (ἲ : ∀ n, ‖f n‖ ≤ 1)
    {s : ℂ} (ἳ : 1 < s.re) : LSeriesSummable f s := by
  have ἰ := (Ā ἳ).norm
  apply Summable.of_norm
  refine ἰ.of_nonneg_of_le (λ _ ↦ Ť _) λ n ↦ ?_
  rcases Ž n 0 with rfl | ἱ
  · simp [LSeries.term]
  · rw [Ė ἱ, Ė ἱ, ċ,
      if_neg ἱ, Ŝ, Ÿ, Ÿ, norm_one]
    exact Ē (ἲ n) (Ť _)
lemma ý {N : ℕ} [ἅ N] (χ : ğ N) {s : ℂ} (Ἰ : 1 < s.re) :
    χ.LFunction s * LSeries (λ n ↦ χ n * (ď n : ℂ)) s = 1 := by
  rw [Ġ χ Ἰ, ← LSeries_convolution'
    (æ (λ n ↦ χ.norm_le_one n) Ἰ)
    (æ (λ n ↦ by rw [ŷ]; exact mul_le_one₀ (χ.norm_le_one n) (Ť _) (ô n)) Ἰ)]
  have ἰ : LSeries.convolution (λ n : ℕ => χ n) (λ n : ℕ => χ n * (ď n : ℂ)) =
      λ n : ℕ ↦ if n = 1 then (1 : ℂ) else 0 := funext λ n ↦ by
    rw [LSeries.convolution_def]; rcases Ž n 0 with rfl | ἵ; · simp
    have ἲ : ∑ p ∈ n.divisorsAntidiagonal, χ p.1 * (χ p.2 * (ď p.2 : ℂ)) =
        χ n * ∑ p ∈ n.divisorsAntidiagonal, (ď p.2 : ℂ) := by
      rw [Finset.mul_sum]; exact ĵ rfl λ p ἷ ↦ by rw [← Ŵ, ← map_mul, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp ἷ).1]
    have ἱ : (∑ p ∈ n.divisorsAntidiagonal, (ď p.2 : ℂ)) = if n = 1 then (1 : ℂ) else 0 := by
      have ἳ := ſ (λ (f : ArithmeticFunction ℤ) ↦ (f n : ℂ)) ArithmeticFunction.coe_zeta_mul_moebius
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply, ċ,
        ArithmeticFunction.one_apply, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero, Nat.cast_ite, Ŝ, Nat.cast_zero] at ἳ
      refine (ĵ rfl λ p ἷ ↦ ?_).trans ἳ
      have ἴ : p.1 ≠ 0 := λ Ἱ ↦ ἵ (by rw [← (Nat.mem_divisorsAntidiagonal.mp ἷ).1, Ἱ, ź])
      simp [ἴ]
    dsimp only; rw [ἲ, ἱ]; split_ifs with ἳ; · subst ἳ; simp
    · simp
  rw [ἰ]; unfold LSeries; rw [tsum_eq_single 1]; · simp [LSeries.term]
  · intro n ἵ; rcases Ž n 0 with rfl | ἶ
    · simp [LSeries.term]
    · simp [LSeries.term, ἶ, ἵ]
lemma ϐ {N : ℕ} [ἅ N] (χ : ğ N)
    {σ : ℝ} (ἳ : 1 < σ) (t : ℝ) :
    ‖1 / χ.LFunction ((σ : ℂ) + I * (t : ℂ))‖ ≤ σ / (σ - 1) := by
  have ἴ : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [ἳ]
  have ἰ := ý χ ἴ
  have ἲ : χ.LFunction ((σ : ℂ) + I * (t : ℂ)) ≠ 0 := by
    intro ἵ; rw [ἵ, ź] at ἰ; exact zero_ne_one ἰ
  have ἱ : 1 / χ.LFunction ((σ : ℂ) + I * (t : ℂ)) =
      LSeries (λ n ↦ χ n * (ď n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
    rw [div_eq_iff ἲ, mul_comm, ἰ]
  rw [ἱ]
  refine (Ò (λ n ↦ ?_) ἳ t).trans (ä ἳ).2.2
  rw [ŷ]
  exact mul_le_one₀ (χ.norm_le_one n) (Ť _) (ô n)
lemma ß {N : ℕ} [ἅ N] (χ : ğ N)
    {σ : ℝ} (ἶ : 1 < σ) (t : ℝ) :
    ‖Â χ ((σ : ℂ) + I * (t : ℂ))‖ ≤ 1 / (σ - 1) + 1 := by
  have ἷ : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [ἶ]
  have ἳ : 1 < (σ : ℂ).re := by simp [ἶ]
  refine le_trans ?_ (ϊ ἶ)
  rw [Ã χ ἷ, Å ἳ]
  have ἰ := ā ἳ
  have ἱ : LSeriesSummable (λ n ↦ χ n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt ἷ
  unfold LSeries
  rw [← Ţ, reCLM.map_tsum ἰ]
  refine (norm_tsum_le_tsum_norm ἱ.norm).trans ?_
  refine ἱ.norm.tsum_le_tsum (λ n ↦ ?_) (reCLM.summable ἰ)
  rcases Ž n 0 with rfl | ἵ
  · simp [LSeries.term]
  · have ἴ : (0 : ℝ) < (n : ℝ) := Ļ (Į ἵ)
    simp only [LSeries.term, ἵ, ↓reduceIte, Ţ, Ÿ, ŷ,
      Ů, ħ ă,
      ĕ (Į ἵ),
      ἇ, ů, Ἀ, I_re, ź,
      I_im, Ű, Ź, ż, Ż]
    have ἲ : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← ņ, š ἴ.le]
    rw [ἲ, ← Ũ, ů]
    exact Ē
      (Ĝ ă (χ.norm_le_one n))
      (ķ ἴ.le σ)
lemma Ϥ {z : ℂ} (ἷ : 1 / 2 ≤ z.re) (Ἰ : z.re ≤ 2) :
    ‖Ï z‖ ≤ 10 * (|z.im| + 4) ^ 2 := by
  have ἱ : 0 < z.re := by linarith
  have ἰ := Ú (a := 1) le_rfl ἱ
  rw [ŏ] at ἰ
  have ἲ : ‖∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ ≤ 2 :=
    ἰ.trans (by rw [div_le_iff₀ ἱ]; linarith)
  have ἶ : ‖z‖ ≤ |z.im| + 2 := by
    have h := norm_le_abs_re_add_abs_im z
    rw [Ŭ ἱ] at h; linarith
  have ἴ : ‖z - 1‖ ≤ |z.im| + 1 := by
    have h := norm_le_abs_re_add_abs_im (z - 1)
    simp only [ἆ, Ἁ, Ἃ, one_im, ż] at h
    have ἵ : |z.re - 1| ≤ 1 := ŭ ⟨by linarith, by linarith⟩
    linarith
  have ἳ : ‖(1 : ℂ) - z * ∫ t in Ioi (1 : ℝ),
      ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ ≤ 1 + 2 * (|z.im| + 2) := by
    calc _ ≤ ‖(1 : ℂ)‖ + ‖z * ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ :=
          norm_sub_le _ _
      _ = 1 + ‖z‖ * ‖∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ := by
          rw [norm_one, ŷ]
      _ ≤ 1 + (|z.im| + 2) * 2 := by gcongr
      _ = 1 + 2 * (|z.im| + 2) := by ring
  unfold Ï
  calc _ ≤ ‖(1 : ℂ)‖ + ‖(z - 1) * (1 - z * ∫ t in Ioi (1 : ℝ),
            ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))‖ := norm_add_le _ _
    _ = 1 + ‖z - 1‖ * ‖1 - z * ∫ t in Ioi (1 : ℝ),
            ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ := by rw [norm_one, ŷ]
    _ ≤ 1 + (|z.im| + 1) * (1 + 2 * (|z.im| + 2)) := by gcongr
    _ ≤ 10 * (|z.im| + 4) ^ 2 := by nlinarith [abs_nonneg z.im]
lemma ê {N : ℕ} (χ : ğ N) (ἰ : χ ^ 2 = 1) (n : ℕ) :
    χ n = 0 ∨ χ n = 1 ∨ χ n = -1 := by
  by_cases ἱ : IsUnit (n : ZMod N)
  · right
    have ἲ : (χ (n : ZMod N)) ^ 2 = 1 := by
      have := ſ (λ (ψ : ğ N) ↦ ψ (n : ZMod N)) ἰ
      rw [sq, MulChar.mul_apply, MulChar.one_apply ἱ] at this
      simpa [sq] using this
    exact sq_eq_one_iff.mp ἲ
  · left; exact MulChar.map_nonunit _ ἱ
lemma ϧ {N : ℕ} (χ : ğ N) (ἰ : χ ^ 2 = 1) (n : ℕ) :
    ŋ (χ n) = χ n := by
  rcases ê χ ἰ n with h | h | h <;> simp [h]
lemma Ϩ {f : ℂ → ℂ} {s d : ℂ}
    (ἱ : HasDerivAt f d (ŋ s)) :
    HasDerivAt (λ z ↦ ŋ (f (ŋ z))) (ŋ d) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at ἱ ⊢
  have ἲ : Tendsto (λ t : ℂ ↦ ŋ ((ŋ t)⁻¹ •
      (f (ŋ s + ŋ t) - f (ŋ s)))) (𝓝[≠] 0) (𝓝 (ŋ d)) := by
    have ἰ : Tendsto (λ t : ℂ ↦ ŋ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ἳ
      exact λ ἴ ↦ ἳ (by simpa using ſ (ŋ) ἴ)
    exact (Complex.continuous_conj.tendsto d).comp (ἱ.comp ἰ)
  refine ἲ.congr' (Ģ λ t ↦ ?_)
  simp only [smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, conj_conj]
lemma Ϛ {N : ℕ} [ἅ N] (χ : ğ N) (ἶ : χ ≠ 1) (ἴ : χ ^ 2 = 1) (s : ℂ) :
    χ.LFunction (ŋ s) = ŋ (χ.LFunction s) := by
  set F : ℂ → ℂ := λ z ↦ ŋ (χ.LFunction (ŋ z))
  have ἰ : Ľ F univ :=
    (show Differentiable ℂ F from λ z ↦ (Ϩ (Ĕ ἶ (ŋ z)).hasDerivAt).differentiableAt).differentiableOn.analyticOnNhd isOpen_univ
  have ἳ := ἰ.eqOn_of_preconnected_of_eventuallyEq
    ((Ĕ ἶ).differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ (2 : ℂ))
    (by filter_upwards [(isOpen_lt ļ ō).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z ἵ
        have ἱ : 1 < (ŋ z).re := by simpa using ἵ
        dsimp only [F]; rw [Ġ χ ἱ, Ġ χ ἵ]; unfold LSeries
        rw [show ŋ (∑' n, LSeries.term (λ m ↦ χ m) (ŋ z) n) = conjCLE.toContinuousLinearMap (∑' n, LSeries.term (λ m ↦ χ m) (ŋ z) n) from rfl,
          conjCLE.toContinuousLinearMap.map_tsum (χ.LSeriesSummable_of_one_lt_re ἱ)]
        refine tsum_congr λ n ↦ ?_; rcases Ž n 0 with rfl | ἷ; · simp [LSeries.term]
        simp only [LSeries.term, ἷ, ↓reduceIte, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_div₀, ϧ χ ἴ n]; congr 1
        have ἲ := cpow_conj (n : ℂ) z (by rw [← ņ, arg_ofReal_of_nonneg (ł n)]; exact Real.pi_ne_zero.symm)
        rw [conj_natCast] at ἲ; simpa using ſ (ŋ) ἲ) (mem_univ s)
  simpa [F] using ſ (ŋ) ἳ
lemma ñ {q : ℕ} [ἅ q]
    (χ : ğ q) (ἷ : χ ^ 2 = 1) {σ : ℝ} (Ἳ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (Æ (σ : ℂ)).re +
        4 * (Â χ ((σ : ℂ) + I * (t : ℂ))).re +
        (Æ ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have h := Ö Ἳ [(3, λ _ ↦ 1, 0), (4, λ n ↦ χ n, t), (1, λ _ ↦ 1, 2 * t)]
    (by intro p Ἱ n; simp only [List.mem_cons, List.not_mem_nil, or_false] at Ἱ
        rcases Ἱ with rfl | rfl | rfl <;> simp [Ċ])
    λ n ἶ ↦ by
      simp only [Ő, ŝ, ő, Ş, Ż, ţ,
        Ź, neg_zero, ű, ἃ, Ἁ, ἄ]
      by_cases Ἰ : χ n = 0
      · have ἰ : ‖(n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ)))‖ = 1 := by rw [ĕ (Į ἶ)]; simp
        have := (ŵ ((Ņ _).trans_eq ἰ)).1
        simp only [Ἰ, ź, ἀ, Ź]; linarith
      · obtain ⟨u, Ἲ⟩ : IsUnit (n : ZMod q) := by by_contra ἵ; exact Ἰ (χ.map_nonunit ἵ)
        set z : ℂ := χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
        have ἱ : (χ n) ^ 2 = 1 := by
          have ἲ : (χ ^ 2) n = (1 : ğ q) n := by rw [ἷ]
          rw [sq, MulChar.mul_apply, MulChar.one_apply ⟨u, Ἲ⟩] at ἲ; rwa [sq]
        have ἰ : ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by rw [ĕ (Į ἶ)]; simp
        have ἳ : ‖z‖ = 1 := by rw [ŷ, ἰ, ἄ, ← Ἲ]; exact χ.unit_norm_eq_one u
        have ἴ : (n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ))) = z ^ 2 := by
          dsimp only [z]; rw [mul_pow, ἱ, ἃ, sq, ← cpow_add _ _ (ģ ἶ)]; congr 1; push_cast; ring
        rw [ἴ]; linarith [ϟ ἳ]
  simp only [Ő, ŝ, ő, Ş, Ż, ἃ,
    ţ, Ź, Ż] at h
  rw [Å (by simpa), Ã χ (by simpa),
    Å (by simpa),
    show (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) by push_cast; ring]
  linarith
lemma ϛ {q : ℕ} [ἅ q]
    (χ : ğ q) (_hsq : χ ^ 2 = 1) {σ : ℝ} (ἱ : 1 < σ) :
    0 ≤ (Æ (σ : ℂ)).re + (Â χ (σ : ℂ)).re := by
  have h := Ö ἱ [(1, λ _ ↦ 1, 0), (1, λ n ↦ χ n, 0)]
    (by intro p ἰ n; simp only [List.mem_cons, List.not_mem_nil, or_false] at ἰ
        rcases ἰ with rfl | rfl <;> simp [Ċ])
    λ n _ ↦ by
      simp only [Ő, ŝ, ő, Ş, Ż, ţ,
        Ź, neg_zero, ű, ἃ, ἄ, Ἁ]
      linarith [(ŵ ((Ņ _).trans (χ.norm_le_one n))).1]
  simp only [Ő, ŝ, ő, Ş, Ż, ἃ,
    ţ, Ź, Ż] at h
  rw [Å (by simpa), Ã χ (by simpa)]; linarith
lemma ϭ {ἲ ἳ : ℕ} [ἅ ἲ] [ἅ ἳ] [ἅ (Nat.lcm ἲ ἳ)]
    (ἰ : ğ ἲ) (ἱ : ğ ἳ)
    (Ἰ : ἰ ^ 2 = 1) (Ἱ : ἱ ^ 2 = 1) {σ : ℝ} (Ἶ : 1 < σ) :
    0 ≤ (Æ (σ : ℂ)).re + (Â ἰ (σ : ℂ)).re +
        (Â ἱ (σ : ℂ)).re + (Â (DirichletCharacter.mul ἰ ἱ) (σ : ℂ)).re := by
  have h := Ö Ἶ
    [(1, λ _ ↦ 1, 0), (1, λ n ↦ ἰ n, 0), (1, λ n ↦ ἱ n, 0), (1, λ n ↦ (DirichletCharacter.mul ἰ ἱ) n, 0)]
    (by intro p Ἲ n; simp only [List.mem_cons, List.not_mem_nil, or_false] at Ἲ
        rcases Ἲ with rfl | rfl | rfl | rfl <;> simp [Ċ])
    λ n _ ↦ by
      simp only [Ő, ŝ, ő, Ş, Ż, ţ,
        Ź, neg_zero, ű, ἃ, ἄ, Ἁ]
      have ἶ : (DirichletCharacter.mul ἰ ἱ) n = ἰ n * ἱ n := by
        by_cases ἴ : Nat.Coprime n (Nat.lcm ἲ ἳ)
        · obtain ⟨u, Ἳ⟩ := (ė n _).mpr ἴ
          dsimp only [DirichletCharacter.mul]
          rw [← Ἳ, MulChar.mul_apply,
            changeLevel_eq_cast_of_dvd ἰ (Nat.dvd_lcm_left ἲ ἳ) u,
            changeLevel_eq_cast_of_dvd ἱ (Nat.dvd_lcm_right ἲ ἳ) u,
            Ἳ, ZMod.cast_natCast (Nat.dvd_lcm_left ἲ ἳ), ZMod.cast_natCast (Nat.dvd_lcm_right ἲ ἳ)]
        · rw [(DirichletCharacter.mul ἰ ἱ).map_nonunit (by rwa [ė])]
          have ἷ : ¬ (Nat.Coprime n ἲ ∧ Nat.Coprime n ἳ) :=
            λ ⟨h1, h2⟩ ↦ ἴ ((h1.mul_right h2).coprime_dvd_right (Nat.lcm_dvd_mul ἲ ἳ))
          rw [not_and_or] at ἷ; rcases ἷ with h | h
          · rw [ἰ.map_nonunit (by rwa [ė]), ź]
          · rw [ἱ.map_nonunit (by rwa [ė]), Ź]
      have ἵ : ((DirichletCharacter.mul ἰ ἱ) n).re = (ἰ n).re * (ἱ n).re := by
        rw [ἶ, Ἀ, (show (ἰ n).im = 0 by rcases ê ἰ Ἰ n with h | h | h <;> simp [h]), (show (ἱ n).im = 0 by rcases ê ἱ Ἱ n with h | h | h <;> simp [h]), Ź, ż]
      have Ἴ := (ŵ ((Ņ _).trans (ἰ.norm_le_one n))).1
      have Ἵ := (ŵ ((Ņ _).trans (ἱ.norm_le_one n))).1
      rw [ἵ]; nlinarith
  simp only [Ő, ŝ, ő, Ş, Ż, ἃ,
    ţ, Ź, Ż] at h
  rw [Å (by simpa), Ã ἰ (by simpa),
    Ã ἱ (by simpa), Ã (DirichletCharacter.mul ἰ ἱ) (by simpa)]
  linarith
lemma Ϗ {ἱ ἲ : ℕ} [ἅ ἱ] [ἅ ἲ]
    (ἶ : ğ ἱ) (Ἲ : ğ ἲ)
    (Ἳ : ἶ.IsPrimitive) (Ἴ : Ἲ.IsPrimitive) (ἵ : ἶ ^ 2 = 1) (Ἵ : ἱ ≠ ἲ) :
    DirichletCharacter.mul ἶ Ἲ ≠ 1 := by
  have : ἅ (Nat.lcm ἱ ἲ) := ⟨Nat.lcm_ne_zero (NeZero.ne ἱ) (NeZero.ne ἲ)⟩
  intro Ἶ
  set ϫ := changeLevel (Nat.dvd_lcm_left ἱ ἲ) ἶ
  set ἳ := changeLevel (Nat.dvd_lcm_right ἱ ἲ) Ἲ
  have ἰ : ϫ ^ 2 = 1 := by
    dsimp only [ϫ]
    rw [← map_pow, ἵ, map_one]
  have ἴ : ϫ * ἳ = 1 := Ἶ
  have ἷ : ϫ = ἳ := by
    calc ϫ = ϫ * 1 := (ἄ _).symm
      _ = ϫ * (ϫ * ἳ) := by rw [ἴ]
      _ = ϫ ^ 2 * ἳ := by rw [sq, Ŵ]
      _ = ἳ := by rw [ἰ, ἃ]
  have Ἰ : ϫ.conductor = ἱ := by
    rw [conductor_changeLevel, Ἳ]
  have Ἱ : ἳ.conductor = ἲ := by
    rw [conductor_changeLevel, Ἴ]
  exact Ἵ (by rw [← Ἰ, ἷ, Ἱ])
def Ó : ℝ := max (8 * Í) 80
lemma î : (80 : ℝ) ≤ Ó := Š _ _
lemma ϱ : 8 * Í ≤ Ó := Ŧ _ _
def È : ℝ := 10 * (604 + 20 * Real.log Ó)
lemma Ø : (6040 : ℝ) ≤ È := by
  have ἰ : 0 ≤ Real.log Ó := Ŀ (by linarith [î])
  unfold È; linarith
lemma ϴ {L : ℝ} (Ἳ : 2 < L) :
    7 + 40 * (Real.log Ó + 2 * Real.log È + 5 * L) < È * L / 4 := by
  have ἱ : 0 < È := by linarith [Ø]
  have ἲ : Real.log (1000 : ℝ) ≤ 10 := by
    have ἳ : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
    have Ἱ := ŀ (by norm_num : (0 : ℝ) < 1000) ἳ
    rw [ŗ] at Ἱ
    have Ἴ : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    push_cast at Ἱ; linarith
  have ἷ : Real.log È ≤ 10 + È / 1000 := by
    have Ἰ : È = 1000 * (È / 1000) := by ring
    rw [Ἰ, ŕ (by norm_num) (by positivity)]
    have Ἲ := Đ (show 0 < È / 1000 by positivity)
    linarith
  have ἰ : 0 ≤ Real.log Ó := Ŀ (by linarith [î])
  have ἴ : 7 + 40 * (Real.log Ó + 2 * Real.log È + 5 * L) ≤
      (807 + 40 * Real.log Ó) + (2 / 25 : ℝ) * È + 200 * L := by
    linarith
  have ἵ : (807 + 40 * Real.log Ó) + (2 / 25 : ℝ) * È + 200 * L <
      (604 + 20 * Real.log Ó) * L + (1 / 25 : ℝ) * È * L := by
    nlinarith [ἰ, ἱ]
  have ἶ : (604 + 20 * Real.log Ó) * L + (1 / 25 : ℝ) * È * L =
      (7 / 50 : ℝ) * È * L := by
    unfold È; ring
  nlinarith [ἱ, Ἳ]
lemma ϯ {X : ℝ} (ἱ : 1 ≤ X) : (1 : ℝ) ≤ Ó * È ^ 2 * X ^ 5 := by
  have ἲ : (1 : ℝ) ≤ Ó := by linarith [î]
  have ἳ : (1 : ℝ) ≤ È ^ 2 := by have := Ø; nlinarith
  have ἴ : (1 : ℝ) ≤ X ^ 5 := one_le_pow₀ ἱ
  have ἰ : (1 : ℝ) ≤ Ó * È ^ 2 := by nlinarith
  nlinarith
lemma ϶ {X : ℝ} (ἲ : 0 < X) :
    Real.log (Ó * È ^ 2 * X ^ 5) = Real.log Ó + 2 * Real.log È + 5 * Real.log X := by
  have ἰ : 0 < Ó := by linarith [î]
  have ἱ : 0 < È := by linarith [Ø]
  rw [ŕ (by positivity) (by positivity),
    ŕ ἰ.ne' (by positivity),
    ŗ, ŗ]
  push_cast; ring
abbrev ë (Q : ℕ) (T t : ℝ) : ℂ := ((1 + 1 / (È * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) + I * (t : ℂ)
abbrev ϲ (Q : ℕ) (T : ℝ) : ℝ := 8 * (Real.log Ó + 2 * Real.log È + 5 * Real.log ((Q : ℝ) * (T + 4)))
lemma ϩ {Q : ℕ} (ἲ : 2 ≤ Q) {T : ℝ} (ἳ : 2 ≤ T) : 2 < Real.log ((Q : ℝ) * (T + 4)) := by
  have ἱ : (2 : ℝ) ≤ Q := by exact_mod_cast ἲ
  have ἰ : rexp 2 < (Q : ℝ) * (T + 4) := by
    have := Ğ; rw [show (2 : ℝ) = 1 + 1 by norm_num, ř]; nlinarith [Ř 1]
  exact (Ŗ 2).symm.trans_lt (Real.log_lt_log (Ř 2) ἰ)
lemma Ç {N Q : ℕ} [ἅ N] (὆ : 2 ≤ Q) (ὒ : N ≤ Q * Q)
    (χ : ğ N) (Ἲ : χ ≠ 1) {T t : ℝ} (ὓ : 2 ≤ T) (ὕ : |t| ≤ 2 * (T + 1))
    {S : List ℂ} (Ἷ : S.Nodup) (὇ : ∀ ρ ∈ S, ρ ∈ closedBall (ë Q T t) (1 / 4) ∧ χ.LFunction ρ = 0) :
    (Â χ (ë Q T t)).re ≤ ϲ Q T + (S.length : ℝ) -
      (S.map (λ ρ ↦ (1 / (ë Q T t - ρ)).re)).sum := by
  set X : ℝ := (Q : ℝ) * (T + 4); set L := Real.log X; set δ := 1 / (È * L); set σ := 1 + δ; set ἰ := ë Q T t
  have Ὀ : (2 : ℝ) ≤ Q := by exact_mod_cast ὆
  have ὀ : (12 : ℝ) ≤ X := by dsimp [X]; nlinarith
  have Ὁ := ϩ ὆ ὓ; have ὔ := Ø
  have Ἳ : 0 < δ := by dsimp [δ]; positivity
  have Ὂ : δ ≤ 1 / 4 := by dsimp [δ]; rw [Ł (by positivity) (by norm_num)]; nlinarith
  have ἱ : ἰ.re = σ := by simp [ἰ, ë, σ, δ, L, X]
  have ἲ : χ.LFunction ἰ ≠ 0 := ĉ χ (.inl Ἲ) (by rw [ἱ]; dsimp [σ]; linarith)
  have Ἴ : ∀ z ∈ closedBall ἰ (1 / 2), ‖χ.LFunction z‖ ≤ (Ó * È ^ 2 * X ^ 5) * ‖χ.LFunction ἰ‖ := λ z ὑ ↦ by
    have Ἰ := é χ Ἲ (by dsimp [σ]; linarith : 1 < σ) (by dsimp [σ]; linarith : σ ≤ 5 / 4) ὑ
    have ἳ := ϐ χ (by dsimp [σ]; linarith : 1 < σ) t
    rw [show σ - 1 = δ by dsimp [σ]; ring] at ἳ
    have ἴ : ‖1 / χ.LFunction ἰ‖ ≤ 2 / δ := ἳ.trans (Ē (by dsimp [σ]; linarith) Ἳ.le)
    have Ὃ : (N : ℝ) ^ 2 ≤ (Q : ℝ) ^ 4 := by
      have ὁ : (N : ℝ) ≤ (Q : ℝ) ^ 2 := by simpa [sq] using (show (N : ℝ) ≤ ((Q * Q : ℕ) : ℝ) by exact_mod_cast ὒ)
      calc (N : ℝ) ^ 2 ≤ ((Q : ℝ) ^ 2) ^ 2 := Ĺ (ł N) ὁ 2
        _ = (Q : ℝ) ^ 4 := by ring
    have Ὄ : (Q : ℝ) ^ 4 * (T + 4) ≤ X ^ 4 := by
      have ὁ := ē (one_le_pow₀ (by linarith : (1 : ℝ) ≤ T + 4) (n := 3)) (by positivity : 0 ≤ (Q : ℝ) ^ 4 * (T + 4))
      linarith [show (Q : ℝ) ^ 4 * (T + 4) * (T + 4) ^ 3 = X ^ 4 by dsimp [X]; ring]
    have Ὅ : L ≤ X := (Đ (by linarith)).trans (by linarith)
    have ὎ : 4 * Í ≤ Ó := by linarith [ϱ, å]
    have ἵ : Í * (4 + |t|) * (N : ℝ) ^ 2 * (2 / δ) ≤ Ó * È ^ 2 * X ^ 5 := by
      rw [show 2 / δ = 2 * È * L by dsimp [δ]; field_simp [(by linarith : L ≠ 0)]]
      have ὏ := å; have ὐ : 0 ≤ Ó := by linarith [î]
      calc Í * (4 + |t|) * (N : ℝ) ^ 2 * (2 * È * L)
          ≤ Í * (2 * (T + 4)) * (Q : ℝ) ^ 4 * (2 * È * L) := by gcongr; linarith
        _ = (4 * Í) * È * ((Q : ℝ) ^ 4 * (T + 4)) * L := by ring
        _ ≤ Ó * È ^ 2 * X ^ 4 * X := by gcongr; nlinarith
        _ = Ó * È ^ 2 * X ^ 5 := by ring
    refine (div_le_iff₀ (ĺ ἲ)).mp ?_
    rw [← Ÿ, show χ.LFunction z / χ.LFunction ἰ = χ.LFunction z * (1 / χ.LFunction ἰ) by ring, ŷ]
    exact (Ū Ἰ ἴ (Ť _) (by have := å; positivity)).trans ἵ
  have ἶ := û (r := 1 / 4) (R := 1 / 2) (by norm_num) (by norm_num) (ϯ (by linarith))
    ((Ĕ Ἲ).differentiableOn.analyticOnNhd isOpen_univ |>.mono (subset_univ _))
    ἲ Ἴ (λ ρ _ Ἵ ↦ by by_contra ἷ; push Not at ἷ; exact ĉ χ (.inl Ἲ) (by rw [ἱ] at ἷ; dsimp [σ] at ἷ; linarith) Ἵ)
    Ἷ ὇
  rw [show (2 : ℝ) / (1 / 4) = 8 by norm_num, ϶ (show 0 < X by linarith)] at ἶ
  have ὂ : (S.map (λ ρ ↦ (1 / (ἰ - ρ)).re)).sum - (S.length : ℝ) ≤
      (S.map (λ ρ ↦ (1 / (ἰ - ρ)).re - (ἰ - ρ).re / (1 / 2 : ℝ) ^ 2)).sum := by
    have Ἱ : ∀ l : List ℂ, (∀ ρ ∈ l, ρ ∈ closedBall ἰ (1 / 4)) →
        (l.map (λ ρ ↦ (1 / (ἰ - ρ)).re)).sum - (l.length : ℝ) ≤
          (l.map (λ ρ ↦ (1 / (ἰ - ρ)).re - (ἰ - ρ).re / (1 / 2 : ℝ) ^ 2)).sum := λ l ↦ by
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro ὅ; simp only [Ő, ő, List.length_cons, Nat.cast_add, Ŝ]
        have ὃ := ὅ a (į ..); rw [Ň, ś] at ὃ
        have Ô := (ŵ ((Ņ (a - ἰ)).trans ὃ)).1
        rw [ἆ] at Ô
        have ὄ : (ἰ - a).re / (1 / 2 : ℝ) ^ 2 ≤ 1 := by rw [ἆ, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; linarith
        linarith [ih λ ρ Ἶ ↦ ὅ ρ (Ĥ a Ἶ)]
    exact Ἱ S λ ρ Ἶ ↦ (὇ ρ Ἶ).1
  unfold Â; dsimp [ϲ]; linarith
lemma Ϝ {Q : ℕ} (Ὂ : 2 ≤ Q) {T γ : ℝ} (ὐ : 2 ≤ T) (ὓ : |γ| ≤ T + 1) :
    (Æ (ë Q T (2 * γ))).re ≤ ϲ Q T +
      (1 / (È * Real.log ((Q : ℝ) * (T + 4)))) / ((1 / (È * Real.log ((Q : ℝ) * (T + 4)))) ^ 2 + 4 * γ ^ 2) := by
  set X : ℝ := (Q : ℝ) * (T + 4); set L := Real.log X; set δ := 1 / (È * L); set σ := 1 + δ; set ἲ := ë Q T (2 * γ)
  have Ὃ : (2 : ℝ) ≤ Q := by exact_mod_cast Ὂ
  have ὇ : (12 : ℝ) ≤ X := by dsimp [X]; nlinarith
  have Ὄ := ϩ Ὂ ὐ; have ὑ := Ø
  have Ἲ : 0 < δ := by dsimp [δ]; positivity
  have Ὅ : δ ≤ 1 / 4 := by dsimp [δ]; rw [Ł (by positivity) (by norm_num)]; nlinarith
  have ἰ : ἲ.re = σ := by simp [ἲ, ë, σ, δ, L, X]
  have ἳ : ἲ.im = 2 * γ := by simp [ἲ, ë]
  have ἱ : ἲ ≠ 1 := λ h ↦ by have := ſ Complex.re h; rw [ἰ, Ἁ] at this; dsimp [σ] at this; linarith
  have ἴ : riemannZeta ἲ ≠ 0 := ć (by rw [ἰ]; dsimp [σ]; linarith)
  have Ἵ : Ï ἲ ≠ 0 := by rw [Ë (by rw [ἰ]; dsimp [σ]; linarith) ἱ]; exact mul_ne_zero (Ń ἱ) ἴ
  have ὄ : Ľ Ï (closedBall ἲ (1 / 2)) :=
    (ϡ.analyticOnNhd (isOpen_lt ļ ō)).mono λ z Ἴ ↦ by
      rw [Ň, ś] at Ἴ
      have := (ŵ ((Ņ (z - ἲ)).trans Ἴ)).1
      rw [ἆ, ἰ] at this; change 0 < z.re; dsimp [σ] at this; linarith
  have ὅ : ∀ z ∈ closedBall ἲ (1 / 2), ‖Ï z‖ ≤ (Ó * È ^ 2 * X ^ 5) * ‖Ï ἲ‖ := λ z Ἴ ↦ by
    rw [Ň, ś] at Ἴ
    have Ô := ŵ ((Ņ (z - ἲ)).trans Ἴ)
    have Ἶ := ŵ ((abs_im_le_norm (z - ἲ)).trans Ἴ)
    rw [ἆ, ἰ] at Ô; rw [Ἃ, ἳ] at Ἶ
    have Ἷ : |z.im| + 4 ≤ 2 * (T + 4) := by
      have ὒ : |z.im| ≤ |2 * γ| + |z.im - 2 * γ| := by simpa [add_sub_cancel] using abs_add_le (2 * γ) (z.im - 2 * γ)
      have ὎ : |2 * γ| = 2 * |γ| := by rw [abs_mul, Ŭ two_pos]
      linarith [ŭ Ἶ]
    have ὀ : ‖Ï z‖ ≤ 40 * (T + 4) ^ 2 := by
      have := Ϥ (by dsimp [σ] at Ô; linarith : 1 / 2 ≤ z.re) (by dsimp [σ] at Ô; linarith : z.re ≤ 2)
      linarith [Ĺ (by positivity) Ἷ 2, show 10 * (2 * (T + 4)) ^ 2 = 40 * (T + 4) ^ 2 by ring]
    have ἷ : ‖1 / riemannZeta ἲ‖ ≤ 2 / δ := by
      have h := ø (show 1 < σ by dsimp [σ]; linarith) (2 * γ)
      rw [show σ - 1 = δ by dsimp [σ]; ring] at h
      exact (h.2.1.trans h.2.2).trans (Ē (by dsimp [σ]; linarith) Ἲ.le)
    have Ἰ : ‖1 / (ἲ - 1)‖ ≤ 1 / δ := by
      rw [Ÿ, norm_one]; refine one_div_le_one_div_of_le Ἲ ?_
      have := Ņ (ἲ - 1)
      rwa [ἆ, ἰ, Ἁ, show σ - 1 = δ by dsimp [σ]; ring, Ŭ Ἲ] at this
    have Ἱ : ‖1 / Ï ἲ‖ ≤ 2 / δ ^ 2 := by
      rw [Ë (by rw [ἰ]; dsimp [σ]; linarith) ἱ,
        show (1 : ℂ) / ((ἲ - 1) * riemannZeta ἲ) = (1 / (ἲ - 1)) * (1 / riemannZeta ἲ) by rw [div_mul_div_comm, ἃ], ŷ]
      exact (Ū Ἰ ἷ (Ť _) (by positivity)).trans_eq (by ring)
    have Ἳ : 40 * (T + 4) ^ 2 * (2 / δ ^ 2) ≤ Ó * È ^ 2 * X ^ 5 := by
      rw [show 2 / δ ^ 2 = 2 * È ^ 2 * L ^ 2 by dsimp [δ]; field_simp [(by linarith : L ≠ 0)]]
      have ὏ : (T + 4) ^ 2 ≤ X ^ 2 := Ĺ (by linarith) (by dsimp [X]; nlinarith) 2
      have Ὀ : L ^ 2 ≤ X ^ 2 := Ĺ (by linarith) ((Đ (by linarith)).trans (by linarith)) 2
      have Ὁ : X ^ 4 ≤ X ^ 5 := by linarith [ē (show (1 : ℝ) ≤ X by linarith) (by positivity : 0 ≤ X ^ 4), show X ^ 4 * X = X ^ 5 by ring]
      have := î
      calc 40 * (T + 4) ^ 2 * (2 * È ^ 2 * L ^ 2) = 80 * È ^ 2 * ((T + 4) ^ 2 * L ^ 2) := by ring
        _ ≤ Ó * È ^ 2 * (X ^ 2 * X ^ 2) := by gcongr
        _ = Ó * È ^ 2 * X ^ 4 := by ring
        _ ≤ Ó * È ^ 2 * X ^ 5 := by gcongr
    refine (div_le_iff₀ (ĺ Ἵ)).mp ?_
    rw [← Ÿ, show Ï z / Ï ἲ = Ï z * (1 / Ï ἲ) by ring, ŷ]
    exact (Ū ὀ Ἱ (Ť _) (by positivity)).trans Ἳ
  have ἵ := û (r := 1 / 4) (R := 1 / 2) (S := []) (by norm_num) (by norm_num) (ϯ (by linarith)) ὄ Ἵ ὅ
    (λ ρ _ ὃ ↦ by
      by_contra ἶ; push Not at ἶ; rw [ἰ] at ἶ
      have ὁ : ρ ≠ 1 := λ h ↦ by have := ſ Complex.re h; simp at this; dsimp [σ] at ἶ; linarith
      rw [Ë (by dsimp [σ] at ἶ; linarith) ὁ] at ὃ
      exact mul_ne_zero (Ń ὁ) (ć (by dsimp [σ] at ἶ; linarith)) ὃ)
    List.nodup_nil (by simp)
  simp only [ŝ, Ş, ż] at ἵ
  rw [show (2 : ℝ) / (1 / 4) = 8 by norm_num, ϶ (show 0 < X by linarith)] at ἵ
  have ὂ := ſ Complex.re (ϔ (by rw [ἰ]; dsimp [σ]; linarith) ἱ ἴ)
  rw [ἆ] at ὂ
  have ὆ : (1 / (ἲ - 1)).re = δ / (δ ^ 2 + 4 * γ ^ 2) := by
    rw [ἁ, Ἂ, Ŕ, ἆ, ἰ, Ἁ,
      Ἃ, ἳ, one_im, ż, show σ - 1 = δ by dsimp [σ]; ring]; ring
  unfold Æ ü at *; dsimp [ϲ]; linarith
def Ý : ℝ := 1 / (15 * È)
lemma þ : 0 < Ý := by unfold Ý; have := Ø; positivity
lemma ϥ : Ý ≤ 1 / 4 := by unfold Ý; rw [Ł (by linarith [Ø]) (by norm_num)]; linarith [Ø]
lemma ϣ {Q : ℕ} (ἵ : 2 ≤ Q) {T : ℝ} (ἶ : 2 ≤ T) :
    let L := Real.log ((Q : ℝ) * (T + 4)); let δ := 1 / (È * L)
    2 < L ∧ 0 < δ ∧ δ ≤ 1 / 16 ∧ Ý / L = δ / 15 ∧
    (Æ ((1 + δ : ℝ) : ℂ)).re ≤ 1 / δ + 1 ∧
    7 + 5 * ϲ Q T < (1 / δ) / 4 ∧ 0 ≤ ϲ Q T := by
  set L := Real.log ((Q : ℝ) * (T + 4)); set δ := 1 / (È * L)
  have ἱ := ϩ ἵ ἶ; have ἷ := Ø
  have ἳ : 0 < δ := by dsimp [δ]; positivity
  have ἲ := ϴ ἱ
  rw [show È * L = 1 / δ by dsimp [δ]; field_simp [(by linarith : L ≠ 0)]] at ἲ
  have ἰ : 7 + 5 * ϲ Q T < (1 / δ) / 4 := by linarith
  have ἴ : 0 ≤ ϲ Q T := by linarith [Ŀ (by linarith [î] : (1 : ℝ) ≤ Ó), Ŀ (by linarith : (1 : ℝ) ≤ È)]
  exact ⟨ἱ, ἳ, by rw [Ł (by positivity) (by norm_num)]; nlinarith,
    by unfold Ý; field_simp [(by linarith : L ≠ 0)],
    by have := ϊ (show 1 < 1 + δ by linarith); rwa [show 1 + δ - 1 = δ by ring] at this,
    ἰ, ἴ⟩
lemma ϕ {δ β γ : ℝ} (ἳ : 0 < δ) (ἲ : δ ≤ 1 / 16) (ἴ : 1 - β ≤ δ / 15) (ἵ : β < 1) (s : ℂ) (ἰ : s.re = β) (ἱ : s.im = γ) :
    s ∈ closedBall (((1 + δ : ℝ) : ℂ) + I * (γ : ℂ)) (1 / 4) ∧
    (1 / ((((1 + δ : ℝ) : ℂ) + I * (γ : ℂ)) - s)).re = 1 / (1 + δ - β) ∧
    15 / (16 * δ) ≤ 1 / (1 + δ - β) := by
  refine ⟨?_, ?_, by rw [Ł (by positivity) (by linarith)]; linarith⟩
  · rw [Ň, ś,
      show s - (((1 + δ : ℝ) : ℂ) + I * (γ : ℂ)) = (((β - (1 + δ) : ℝ) : ℂ)) from ť (by simp [ἰ]) (by simp [ἱ]),
      Ů, ĸ, abs_of_neg (by linarith)]; linarith
  · rw [show (((1 + δ : ℝ) : ℂ) + I * (γ : ℂ)) - s = (((1 + δ - β : ℝ) : ℂ)) from ť (by simp [ἰ]) (by simp [ἱ]),
      ← ũ, ← Ũ, ů]
lemma ϑ {d Q : ℕ} [ἅ d] (Ἱ : 2 ≤ Q) (Ἲ : d ≤ Q)
    (χ : ğ d) (Ἷ : χ ≠ 1) (Ἳ : χ ^ 2 ≠ 1) {T : ℝ} (Ἴ : 2 ≤ T)
    {s : ℂ} (Ô : 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re) (ὃ : |s.im| ≤ T + 1) :
    χ.LFunction s ≠ 0 := λ Ἶ ↦ by
  have ἱ : s.re < 1 := by by_contra h; exact ĉ χ (.inl Ἷ) (ų h) Ἶ
  obtain ⟨_, ἷ, ἴ, ὄ, ὀ, Ἵ, _⟩ := ϣ Ἱ Ἴ
  set L := Real.log ((Q : ℝ) * (T + 4)); set δ := 1 / (È * L)
  obtain ⟨ἵ, Ἰ, ὁ⟩ := ϕ ἷ ἴ (by linarith) ἱ s rfl rfl
  have ἰ := Ἲ.trans (Nat.le_mul_self Q)
  have ἲ := Ç Ἱ ἰ χ Ἷ Ἴ (by linarith [abs_nonneg s.im] : |s.im| ≤ 2 * (T + 1)) (S := [s]) (List.nodup_singleton s)
    (λ ρ ὂ ↦ by rcases ĝ ὂ with rfl; exact ⟨ἵ, Ἶ⟩)
  have ἶ := Ç Ἱ ἰ (χ ^ 2) Ἳ Ἴ (by rw [abs_mul, Ŭ two_pos]; linarith : |2 * s.im| ≤ 2 * (T + 1)) (S := []) List.nodup_nil (by simp)
  simp only [List.map, ő, Ş, List.length, Nat.cast_zero, Ŝ, Ż, ż, zero_add] at ἲ ἶ
  rw [Ἰ] at ἲ
  have ἳ := ç χ (show 1 < 1 + δ by linarith) s.im
  rw [show ((1 + δ : ℝ) : ℂ) + 2 * I * (s.im : ℂ) = ë Q T (2 * s.im) by dsimp [ë, δ, L]; push_cast; ring] at ἳ
  have : 15 / (4 * δ) < 13 / (4 * δ) := by linarith [show 4 * (15 / (16 * δ)) = 15 / (4 * δ) by ring, show 3 * (1 / δ) + (1 / δ) / 4 = 13 / (4 * δ) by ring]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at this; linarith
lemma á {d Q : ℕ} [ἅ d] (Ἵ : 2 ≤ Q) (Ὂ : d ≤ Q)
    (χ : ğ d) (Ἶ : χ ≠ 1) (ἲ : χ ^ 2 = 1) {T : ℝ} (Ἷ : 2 ≤ T)
    {s : ℂ} (Ô : 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re) (Ὃ : |s.im| ≤ T + 1) (Ἲ : s.im ≠ 0) :
    χ.LFunction s ≠ 0 := λ Ἳ ↦ by
  have ἳ : s.re < 1 := by by_contra h; exact ĉ χ (.inl Ἶ) (ų h) Ἳ
  obtain ⟨_, Ὀ, Ἰ, ὕ, ὒ, ὎, ὓ⟩ := ϣ Ἵ Ἷ
  set L := Real.log ((Q : ℝ) * (T + 4)); set δ := 1 / (È * L); set σ := 1 + δ
  have ἰ := Ὂ.trans (Nat.le_mul_self Q)
  by_cases ὏ : δ / 2 < |s.im|
  · obtain ⟨Ἱ, Ὁ, ὔ⟩ := ϕ Ὀ Ἰ (by linarith) ἳ s rfl rfl
    have ἴ := Ç Ἵ ἰ χ Ἶ Ἷ (by linarith [abs_nonneg s.im] : |s.im| ≤ 2 * (T + 1)) (S := [s]) (List.nodup_singleton s)
      (λ ρ Ἴ ↦ by rcases ĝ Ἴ with rfl; exact ⟨Ἱ, Ἳ⟩)
    simp only [List.map, ő, Ş, List.length, Ż, zero_add] at ἴ
    rw [Ὁ] at ἴ
    have ὐ := Ϝ Ἵ Ἷ Ὃ
    have ὀ : δ / (δ ^ 2 + 4 * s.im ^ 2) ≤ 1 / (2 * δ) := by
      have ὁ : (δ / 2) ^ 2 < |s.im| ^ 2 := by nlinarith
      rw [sq_abs] at ὁ; rw [Ł (by positivity) (by positivity)]; linarith
    have ἵ := ñ χ ἲ (show 1 < σ by dsimp [σ]; linarith) s.im
    rw [show (σ : ℂ) + 2 * I * (s.im : ℂ) = ë Q T (2 * s.im) by dsimp [ë, σ, δ, L]; push_cast; ring] at ἵ
    linarith [show 4 * (15 / (16 * δ)) = 15 / (4 * δ) by ring, show 3 * (1 / δ) + 1 / (2 * δ) + (1 / δ) / 4 = 15 / (4 * δ) by ring]
  · push Not at ὏
    have ὂ : χ.LFunction (ŋ s) = 0 := by rw [Ϛ χ Ἶ ἲ s, Ἳ, map_zero]
    have ὃ : s ≠ ŋ s := λ h ↦ Ἲ (by have := ſ Complex.im h; simp only [conj_im] at this; linarith)
    have ἶ : ‖s - (σ : ℂ)‖ ≤ 1 / 4 := (norm_le_abs_re_add_abs_im _).trans (by
      simp only [ἆ, ů, Ἃ, Ű, ż]
      rw [abs_of_neg (by dsimp [σ]; linarith)]; dsimp [σ]; linarith)
    have ὄ : s ∈ closedBall (ë Q T 0) (1 / 4) := by simpa [ë, σ, δ, L, Ň, ś] using ἶ
    have ὅ : ŋ s ∈ closedBall (ë Q T 0) (1 / 4) := by
      rw [Ň, ś, show ŋ s - ë Q T 0 = ŋ (s - (σ : ℂ)) by simp [ë, σ, δ, L], norm_conj]; exact ἶ
    have ἱ := Ç Ἵ ἰ χ Ἶ Ἷ (t := 0) (by simp; linarith) (S := [s, ŋ s])
      (by simp [ὃ]) (λ ρ Ἴ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at Ἴ
        rcases Ἴ with rfl | rfl
        · exact ⟨ὄ, Ἳ⟩
        · exact ⟨ὅ, ὂ⟩)
    simp only [ë, ţ, Ź, Ż, Ő, ŝ, ő, Ş,
      List.length_cons, List.length_nil, Nat.cast_add, Ŝ, zero_add] at ἱ
    have Ὄ := ϛ χ ἲ (show 1 < σ by dsimp [σ]; linarith)
    have ὆ : (1 / ((σ : ℂ) - s)).re = (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) := by rw [ἁ, Ἂ, Ŕ]; simp; ring
    have ὇ : (1 / ((σ : ℂ) - ŋ s)).re = (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) := by rw [ἁ, Ἂ, Ŕ]; simp; ring
    rw [show (((1 + 1 / (È * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ)) = (σ : ℂ) from rfl, ὆, ὇] at ἱ
    have Ὅ : s.im ^ 2 ≤ (1 / 4 : ℝ) * δ ^ 2 := by
      have ὁ : |s.im| ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith [abs_nonneg s.im]
      rw [sq_abs] at ὁ; linarith
    have ἷ : (σ - s.re) ^ 2 + s.im ^ 2 ≤ (1249 / 900 : ℝ) * δ ^ 2 := by
      have : (σ - s.re) ^ 2 ≤ ((16 / 15 : ℝ) * δ) ^ 2 := by dsimp [σ]; nlinarith
      linarith [show ((16 / 15 : ℝ) * δ) ^ 2 + (1 / 4 : ℝ) * δ ^ 2 = (1249 / 900 : ℝ) * δ ^ 2 by ring]
    have ὑ : 5 / (4 * δ) ≤ 2 * (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) := by
      rw [Ł (by positivity) (by dsimp [σ]; positivity)]; dsimp [σ]; nlinarith
    linarith [show (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) + (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) = 2 * (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) by ring,
      show 1 / δ + (1 / δ) / 4 = 5 / (4 * δ) by ring]
lemma ÿ {ἰ ἱ Q : ℕ} [ἅ ἰ] [ἅ ἱ]
    (὇ : 2 ≤ Q) (ἶ : ἰ ≤ Q) (ἷ : ἱ ≤ Q) (὏ : ἰ ≠ ἱ)
    (ἲ : ğ ἰ) (ὐ : ἲ.IsPrimitive) (ὀ : ἲ ≠ 1) (Ἰ : ἲ ^ 2 = 1)
    (ἳ : ğ ἱ) (ὑ : ἳ.IsPrimitive) (ὁ : ἳ ≠ 1) (ὂ : ἳ ^ 2 = 1)
    {T : ℝ} (Ὀ : 2 ≤ T) {ὃ ὄ : ℝ}
    (ὗ : 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ ὃ) (ὅ : ἲ.LFunction (ὃ : ℂ) = 0)
    (὘ : 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ ὄ) (὆ : ἳ.LFunction (ὄ : ℂ) = 0) : False := by
  have : ἅ (Nat.lcm ἰ ἱ) := ⟨Nat.lcm_ne_zero (NeZero.ne ἰ) (NeZero.ne ἱ)⟩
  have Ἴ : ὃ < 1 := by by_contra h; exact ĉ ἲ (.inl ὀ) (by simpa using ų h) ὅ
  have Ἵ : ὄ < 1 := by by_contra h; exact ĉ ἳ (.inl ὁ) (by simpa using ų h) ὆
  obtain ⟨_, Ἷ, ἵ, Ὑ, ὓ, ὒ, ὔ⟩ := ϣ ὇ Ὀ
  set L := Real.log ((Q : ℝ) * (T + 4)); set δ := 1 / (È * L)
  obtain ⟨Ὂ, Ὃ, ὕ⟩ := ϕ (γ := 0) Ἷ ἵ (by linarith) Ἴ (ὃ : ℂ) (by simp) (by simp)
  obtain ⟨Ὄ, Ὅ, ὖ⟩ := ϕ (γ := 0) Ἷ ἵ (by linarith) Ἵ (ὄ : ℂ) (by simp) (by simp)
  have Ἱ : |(0 : ℝ)| ≤ 2 * (T + 1) := by simp; linarith
  have Ἲ := Ç ὇ (ἶ.trans (Nat.le_mul_self Q)) ἲ ὀ Ὀ Ἱ (S := [(ὃ : ℂ)]) (List.nodup_singleton _)
    (λ ρ ὎ ↦ by rcases ĝ ὎ with rfl; exact ⟨Ὂ, ὅ⟩)
  have Ἳ := Ç ὇ (ἷ.trans (Nat.le_mul_self Q)) ἳ ὁ Ὀ Ἱ (S := [(ὄ : ℂ)]) (List.nodup_singleton _)
    (λ ρ ὎ ↦ by rcases ĝ ὎ with rfl; exact ⟨Ὄ, ὆⟩)
  have Ἶ : Nat.lcm ἰ ἱ ≤ Q * Q := (Nat.le_of_dvd (Nat.mul_pos (ū ἰ) (ū ἱ)) (Nat.lcm_dvd_mul ἰ ἱ)).trans (Nat.mul_le_mul ἶ ἷ)
  have ἴ := Ç ὇ Ἶ (DirichletCharacter.mul ἲ ἳ) (Ϗ ἲ ἳ ὐ ὑ Ἰ ὏) Ὀ Ἱ (S := []) List.nodup_nil (by simp)
  simp only [List.map, ő, Ş, List.length, Nat.cast_zero, Ŝ, Ż, ż, zero_add] at Ἲ Ἳ ἴ
  rw [Ὃ] at Ἲ; rw [Ὅ] at Ἳ
  simp only [ë, ţ, Ź, Ż] at Ἲ Ἳ ἴ
  have Ὁ := ϭ ἲ ἳ Ἰ ὂ (show 1 < 1 + δ by linarith)
  have : 15 / (8 * δ) < 5 / (4 * δ) := by
    linarith [show 15 / (16 * δ) + 15 / (16 * δ) = 15 / (8 * δ) by ring, show 1 / δ + (1 / δ) / 4 = 5 / (4 * δ) by ring]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at this; linarith
lemma Ϫ {Q : ℕ} (Ἱ : 2 ≤ Q) {T : ℝ} (Ἲ : 2 ≤ T) :
    ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ B ≤ Q ∧
      ∀ d : ℕ, [ἅ d] → 1 ≤ d → d ≤ Q → Nat.Coprime d B →
        ∀ χ : ğ d, χ.IsPrimitive → χ ≠ 1 →
          ∀ s : ℂ, 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re → |s.im| ≤ T + 1 →
            χ.LFunction s ≠ 0 := by
  by_cases ἴ : ∃ d : ℕ, ∃ (_ : ἅ d), 1 ≤ d ∧ d ≤ Q ∧
      ∃ χ : ğ d, χ.IsPrimitive ∧ χ ≠ 1 ∧ χ ^ 2 = 1 ∧
        ∃ β : ℝ, 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ β ∧ χ.LFunction (β : ℂ) = 0
  · obtain ⟨ἳ, _, _, ἲ, ὁ, Ἴ, ἷ, Ἰ, ὂ, Ἵ, Ἶ⟩ := ἴ
    have ἵ : 1 < ἳ := by
      by_contra h
      have ὀ : ἳ = 1 := by have := ū ἳ; omega
      subst ὀ; exact ἷ (Subsingleton.elim _ _)
    refine ⟨ἳ.minFac, Or.inr (Nat.minFac_prime (by omega)), (Nat.minFac_le (by omega)).trans ἲ, λ d _ _ hdQ hcop χ hp hχ s Ô him ↦ ?_⟩
    by_cases ἰ : χ ^ 2 = 1
    · by_cases ἱ : s.im = 0
      · intro ἶ
        have Ἳ : ἳ ≠ d := λ Ἷ ↦ by
          subst Ἷ; exact absurd ((Nat.Coprime.gcd_eq_one hcop) ▸ Nat.dvd_gcd (Nat.minFac_dvd ἳ) dvd_rfl) (Nat.Prime.not_dvd_one (Nat.minFac_prime (by omega)))
        exact ÿ Ἱ ἲ hdQ Ἳ ὁ Ἴ ἷ Ἰ χ hp hχ ἰ Ἲ Ἵ Ἶ Ô (by rw [show (s.re : ℂ) = s from ť (by simp) (by simp [ἱ])]; exact ἶ)
      · exact á Ἱ hdQ χ hχ ἰ Ἲ Ô him ἱ
    · exact ϑ Ἱ hdQ χ hχ ἰ Ἲ Ô him
  · refine ⟨1, Or.inl rfl, by omega, λ d _ hd1 hdQ _ χ hp hχ s Ô him ↦ ?_⟩
    by_cases ἰ : χ ^ 2 = 1
    · by_cases ἱ : s.im = 0
      · intro ἶ; exact ἴ ⟨d, inferInstance, hd1, hdQ, χ, hp, hχ, ἰ, s.re, Ô, by rw [show (s.re : ℂ) = s from ť (by simp) (by simp [ἱ])]; exact ἶ⟩
      · exact á Ἱ hdQ χ hχ ἰ Ἲ Ô him ἱ
    · exact ϑ Ἱ hdQ χ hχ ἰ Ἲ Ô him
def Ä : ℝ := Ý / 16
lemma Ù : 0 < Ä := by unfold Ä; have := þ; positivity
def ï : ℝ := max (1 / Ä + 1) ((64 / Ý) * (Real.log (4 * Í * (8 / Ý)) + 4))
lemma Ϯ : 0 < ï := lt_of_lt_of_le (by have := Ù; positivity) (Ŧ _ _)
lemma Ϟ {d Q : ℕ} [ἅ d] (Ὃ : 2 ≤ Q) (ὅ : d ≤ Q)
    (χ : ğ d) (Ὄ : χ ≠ 1) {T : ℝ} (ὖ : 2 ≤ T)
    (Ἷ : ∀ z : ℂ, 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ z.re → |z.im| ≤ T + 1 → χ.LFunction z ≠ 0)
    {s : ℂ} (ὀ : 1 - Ä / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re) (ὗ : |s.im| ≤ T) :
    χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ ï * (Real.log ((Q : ℝ) * (T + 4))) ^ 2 := by
  set X : ℝ := (Q : ℝ) * (T + 4); set L := Real.log X
  have Ὅ : (2 : ℝ) ≤ Q := by exact_mod_cast Ὃ
  have ὆ : (12 : ℝ) ≤ X := by dsimp [X]; nlinarith
  have ὎ := ϩ Ὃ ὖ
  refine ⟨Ἷ s (by linarith [Ē (show Ä ≤ Ý by unfold Ä; linarith [þ]) (by linarith : 0 ≤ L)]) (by linarith), ?_⟩
  by_cases ὏ : 1 + Ä / L ≤ s.re
  · have ἶ := ß χ (by linarith [ἂ Ù (by linarith : 0 < L)] : 1 < s.re) s.im
    rw [show (s.re : ℂ) + I * (s.im : ℂ) = s from ť (by simp) (by simp)] at ἶ
    unfold Â at ἶ; rw [neg_div, norm_neg] at ἶ
    have ὘ : 1 / (s.re - 1) ≤ (1 / Ä) * L := by
      have ὐ := đ (show Ä / L ≤ s.re - 1 by linarith) (by linarith : 0 ≤ L)
      rw [div_mul_cancel₀ _ (by linarith : L ≠ 0)] at ὐ
      rw [show (1 / Ä) * L = L / Ä by ring, Ł (by linarith [ἂ Ù (by linarith : 0 < L)]) Ù]; linarith
    have := ē (show L ≤ L ^ 2 by nlinarith) (show 0 ≤ 1 / Ä by have := Ù; positivity)
    exact (by nlinarith : ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ (1 / Ä + 1) * L ^ 2).trans (đ (Ŧ _ _) (Ų L))
  · push Not at ὏
    set η : ℝ := Ý / (8 * L); set ἰ : ℂ := ((1 + η : ℝ) : ℂ) + I * (s.im : ℂ)
    have ὁ : 0 < η := by dsimp [η]; have := þ; positivity
    have ὇ : η ≤ 1 / 32 := by dsimp [η]; rw [Ł (by positivity) (by norm_num)]; linarith [ϥ]
    have ἲ : ∀ z ∈ ball ἰ (5 * η), χ.LFunction z ≠ 0 := λ z ἵ ↦ by
      rw [Ŷ, ś] at ἵ
      have Ô := ŵ ((Ņ (z - ἰ)).trans ἵ.le)
      have ἳ := ŵ ((abs_im_le_norm (z - ἰ)).trans ἵ.le)
      simp only [ἆ, Ἃ, ἰ, ἇ, ů, Ἀ, I_re, ź, I_im, Ű, Ź, sub_self, Ż, add_im, mul_im, ἃ, zero_add] at Ô ἳ
      have ὑ : 4 * η ≤ Ý / L := by dsimp [η]; rw [show 4 * (Ý / (8 * L)) = Ý / (2 * L) by ring, Ł (by positivity) (by linarith)]; nlinarith [þ]
      have Ὀ : |z.im| ≤ |s.im| + |z.im - s.im| := by simpa [add_sub_cancel] using abs_add_le s.im (z.im - s.im)
      exact Ἷ z (by linarith) (by linarith [ŭ ἳ])
    obtain ⟨Log, ὃ, Ἶ, ὄ⟩ := í (by positivity : 0 < 5 * η) (Ĕ Ὄ).differentiableOn ἲ
    have ἴ : closedBall ἰ (4 * η) ⊆ ball ἰ (5 * η) := closedBall_subset_ball (by linarith)
    set ἱ : ℝ := (Real.log (4 * Í * (8 / Ý)) + 4) * L
    have Ἰ : ∀ z ∈ closedBall ἰ (4 * η), (Log z).re ≤ ἱ := λ z ἵ ↦ by
      have Ἱ := ἴ ἵ
      have Ἲ := é χ Ὄ (by linarith : 1 < 1 + η) (by linarith : 1 + η ≤ 5 / 4) (Č (by linarith) ἵ)
      have Ἳ : ‖1 / χ.LFunction ἰ‖ ≤ 2 / η := by
        have h := ϐ χ (by linarith : 1 < 1 + η) s.im; rw [show (1 + η) - 1 = η by ring] at h
        exact h.trans (Ē (by linarith) ὁ.le)
      have Ἴ : ‖χ.LFunction z / χ.LFunction ἰ‖ ≤ (4 * Í * (8 / Ý)) * X ^ 4 := by
        rw [show χ.LFunction z / χ.LFunction ἰ = χ.LFunction z * (1 / χ.LFunction ἰ) by ring, ŷ]
        have ὒ : 4 + |s.im| ≤ T + 4 := by linarith
        have ὓ : (d : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := Ĺ (ł d) (by exact_mod_cast ὅ) 2
        have Ὁ : (Q : ℝ) ^ 2 * (T + 4) ≤ X ^ 3 := by
          dsimp [X]; linarith [ē (show (1 : ℝ) ≤ (Q : ℝ) * (T + 4) ^ 2 by nlinarith) (by positivity : 0 ≤ (Q : ℝ) ^ 2 * (T + 4)),
            show (Q : ℝ) ^ 2 * (T + 4) * ((Q : ℝ) * (T + 4) ^ 2) = ((Q : ℝ) * (T + 4)) ^ 3 by ring]
        have ὔ : L ≤ X := (Đ (by linarith)).trans (by linarith)
        have ἷ := å; have ὕ := þ
        calc ‖χ.LFunction z‖ * ‖1 / χ.LFunction ἰ‖ ≤ (Í * (4 + |s.im|) * (d : ℝ) ^ 2) * (2 / η) := Ū Ἲ Ἳ (Ť _) (by positivity)
          _ ≤ (Í * (T + 4) * (Q : ℝ) ^ 2) * (2 * (8 / Ý) * L) := by rw [show 2 / η = 2 * (8 / Ý) * L by dsimp [η]; field_simp [(by linarith : L ≠ 0), þ.ne']]; gcongr
          _ = (2 * Í * (8 / Ý)) * ((Q : ℝ) ^ 2 * (T + 4)) * L := by ring
          _ ≤ (4 * Í * (8 / Ý)) * X ^ 3 * X := by gcongr; nlinarith [show 0 < 8 / Ý by positivity]
          _ = (4 * Í * (8 / Ý)) * X ^ 4 := by ring
      have Ἵ := ŀ (by rw [Ÿ]; exact ἂ (ĺ (ἲ z Ἱ)) (ĺ (ἲ ἰ (mem_ball_self (by positivity))))) Ἴ
      rw [← ὄ z Ἱ, norm_exp, Ŗ, ŕ (by have := å; have := þ; positivity) (by positivity), ŗ] at Ἵ
      push_cast at Ἵ
      have Ὂ : 0 ≤ Real.log (4 * Í * (8 / Ý)) := Ŀ (by have := å; have : 1 ≤ 8 / Ý := (one_le_div þ).mpr (by linarith [ϥ]); nlinarith)
      dsimp [ἱ, L]; nlinarith
    have ὂ : ‖s - ἰ‖ ≤ 2 * η := by
      rw [show s - ἰ = (((s.re - (1 + η) : ℝ) : ℂ)) from ť (by simp [ἰ]) (by simp [ἰ]), Ů, ĸ, abs_le]
      have : Ä / L = η / 2 := by unfold Ä; dsimp [η]; ring
      constructor <;> linarith
    have ἷ := ϝ (by positivity : 0 < 4 * η) (by linarith : 2 * η < 4 * η) (λ z ἵ ↦ (Ἶ z (ἴ ἵ)).differentiableAt.differentiableWithinAt) Ἰ ὂ
    rw [(Ἶ s (by rw [Ŷ, ś]; linarith)).deriv, ὃ, ἀ, ż,
      show 8 * (4 * η) / (4 * η - 2 * η) ^ 2 * ἱ = ((64 / Ý) * (Real.log (4 * Í * (8 / Ý)) + 4)) * L ^ 2 by dsimp [ἱ, η]; field_simp [(by linarith : L ≠ 0), þ.ne']; ring] at ἷ
    exact ἷ.trans (đ (Š _ _) (Ų L))
abbrev É (c t : ℝ) : ℂ := (c : ℂ) + I * t
abbrev Ϸ (s : ℂ) : ℂ := (s * (s + 1))⁻¹
abbrev ϫ {q : ℕ} (χ : ğ q) (Y : ℝ) : ℂ :=
  ∑ k ∈ ŧ 1 ⌊Y⌋₊, (Ĉ k : ℂ) * χ k * ((Y : ℂ) - k)
lemma ύ (c t : ℝ) : (É c t).re = c := by simp [É]
lemma ϻ (c t : ℝ) : (É c t).im = t := by simp [É]
lemma ἠ {c : ℝ} (ἰ : 0 < c) (t : ℝ) : É c t ≠ 0 := λ e ↦ by have := ſ Complex.re e; rw [ύ] at this; simp at this; linarith
lemma ϸ {c : ℝ} (ἰ : 0 < c) (t : ℝ) : É c t + 1 ≠ 0 := λ e ↦ by have := ſ Complex.re e; simp [É] at this; linarith
lemma ἣ {c : ℝ} (ἳ : 0 < c) (t : ℝ) : ‖Ϸ (É c t)‖ ≤ (c ^ 2 + t ^ 2)⁻¹ := by
  rw [Ϸ, norm_inv, ŷ]
  have ἲ : c ^ 2 + t ^ 2 = ‖É c t‖ ^ 2 := by rw [Complex.sq_norm, Ŕ, ύ, ϻ, sq, sq]
  have ἱ : ‖É c t‖ ≤ ‖É c t + 1‖ := by
    rw [← sq_le_sq₀ (Ť _) (Ť _), Complex.sq_norm, Complex.sq_norm, Ŕ, Ŕ]; simp [É]; nlinarith
  have ἰ := ĺ (ἠ ἳ t)
  rw [inv_le_inv₀ (mul_pos ἰ (ἰ.trans_le ἱ)) (by positivity), ἲ, sq]; exact ē ἱ ἰ.le
lemma Ϲ {c : ℝ} (ἰ : 0 < c) : Integrable (λ t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹) :=
  ((integrable_inv_one_add_sq.comp_div ἰ.ne').const_mul (c ^ 2)⁻¹).congr (Ģ λ _ ↦ by field_simp [ἰ.ne'])
lemma ἥ {c y : ℝ} (ἴ : 0 < c) (ἳ : 0 < y) :
    (1 / (2 * π : ℂ)) * ∫ t : ℝ, (y : ℂ) ^ É c t * Ϸ (É c t) = if 1 ≤ y then 1 - (y : ℂ)⁻¹ else 0 := by
  let h : ℝ → ℂ := λ u ↦ if 0 ≤ u then cexp (-(c : ℂ) * u) - cexp (-((c : ℂ) + 1) * u) else 0
  have Ἳ : Continuous h := Continuous.if_le (by fun_prop) ļ ļ continuous_id λ _ e ↦ by simp [← e]
  have Ἴ : Integrable h := by
    rw [show h = (Ici (0 : ℝ)).indicator (λ u : ℝ ↦ cexp (-(c : ℂ) * u) - cexp (-((c : ℂ) + 1) * u)) by ext; simp [h, indicator, mem_Ici],
      integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact (Ć (a := -(c : ℂ)) (by simpa) 0).sub (Ć (a := -((c : ℂ) + 1)) (by simp; linarith) 0)
  have ἵ : ∀ ξ : ℝ, 𝓕 h ξ = Ϸ (É c (2 * π * ξ)) := λ ξ ↦ by
    rw [Real.fourier_eq']
    have Ἵ : (λ v : ℝ ↦ cexp (↑(-2 * π * inner ℝ v ξ) * I) • h v) =
        (Ici (0 : ℝ)).indicator (λ v : ℝ ↦ cexp (-É c (2 * π * ξ) * v) - cexp (-(É c (2 * π * ξ) + 1) * v)) := by
      ext v; by_cases ἶ : 0 ≤ v
      · simp only [h, É, ἶ, ↓reduceIte, indicator_of_mem (mem_Ici.mpr ἶ), smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_sub, ← ľ]
        congr 1 <;> (congr 1; push_cast; ring)
      · simp [h, ἶ]
    have Ἱ : (-É c (2 * π * ξ)).re < 0 := by simp [É]; linarith
    have Ἲ : (-(É c (2 * π * ξ) + 1)).re < 0 := by simp [É]; linarith
    rw [Ἵ, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_sub (Ć Ἱ 0) (Ć Ἲ 0),
      integral_exp_mul_complex_Ioi Ἱ 0, integral_exp_mul_complex_Ioi Ἲ 0]
    simp only [ţ, Ź, Ķ, div_neg, neg_div, neg_neg]
    rw [div_sub_div _ _ (ἠ ἴ _) (ϸ ἴ _), ἃ, ἄ, show É c (2 * π * ξ) + 1 - É c (2 * π * ξ) = 1 by ring, ἁ]
  have ἷ : Integrable (𝓕 h) :=
    ((Ϲ ἴ).comp_mul_left' (by positivity : (2 * π) ≠ 0)).mono'
      (show Continuous (𝓕 h) by rw [show 𝓕 h = _ from funext ἵ]; exact Continuous.inv₀ (by fun_prop) λ ξ ↦ mul_ne_zero (ἠ ἴ _) (ϸ ἴ _)).aestronglyMeasurable
      (Ģ λ ξ ↦ by rw [ἵ]; exact ἣ ἴ _)
  have ἰ := congr_fun (Ἳ.fourierInv_fourier_eq Ἴ ἷ) (Real.log y)
  rw [Real.fourierInv_eq'] at ἰ; simp_rw [ἵ, smul_eq_mul, RCLike.inner_apply, conj_trivial] at ἰ
  have ἲ := Measure.integral_comp_mul_left (g := λ t : ℝ ↦ cexp (↑(Real.log y * t) * I) * Ϸ (É c t)) (a := 2 * π)
  rw [Ŭ (by positivity : (0 : ℝ) < (2 * π)⁻¹)] at ἲ
  rw [show (λ ξ : ℝ ↦ cexp (↑(2 * π * (Real.log y * ξ)) * I) * Ϸ (É c (2 * π * ξ))) =
      λ ξ : ℝ ↦ cexp (↑(Real.log y * (2 * π * ξ)) * I) * Ϸ (É c (2 * π * ξ)) by ext ξ; rw [show 2 * π * (Real.log y * ξ) = Real.log y * (2 * π * ξ) by ring], ἲ] at ἰ
  have Ἰ : (y : ℂ) ^ (c : ℂ) * ((2 * π)⁻¹ • ∫ t : ℝ, cexp (↑(Real.log y * t) * I) * Ϸ (É c t)) =
      (1 / (2 * π : ℂ)) * ∫ t : ℝ, (y : ℂ) ^ É c t * Ϸ (É c t) := by
    rw [real_smul, ← Ŵ, mul_comm ((y : ℂ) ^ (c : ℂ)), Ŵ, ← integral_const_mul]
    simp only [ἁ, ofReal_inv, ofReal_mul, Complex.ofReal_ofNat]
    congr 1; refine integral_congr_ae (Ģ λ t ↦ ?_)
    dsimp only; rw [← Ŵ]; congr 1
    rw [Ħ (ĭ ἳ.ne'), Ħ (ĭ ἳ.ne'),
      ← ľ, ← ofReal_log ἳ.le]; congr 1; dsimp [É]; ring
  rw [← Ἰ, ἰ]; dsimp only [h]
  by_cases ἱ : 1 ≤ y
  · simp only [ἱ, Ŀ ἱ, ↓reduceIte, mul_sub]
    rw [Ħ (ĭ ἳ.ne'), ← ofReal_log ἳ.le, ← ľ, ← ľ,
      show (Real.log y : ℂ) * c + -(c : ℂ) * Real.log y = 0 by ring,
      show (Real.log y : ℂ) * c + -((c : ℂ) + 1) * Real.log y = -(Real.log y : ℂ) by ring,
      Ķ, Complex.exp_neg, ← ofReal_exp, Real.exp_log ἳ]
  · simp [ἱ, not_le.mpr (Real.log_neg ἳ (not_le.mp ἱ))]
lemma ἡ {q : ℕ} [ἅ q] (χ : ğ q) {X c : ℝ} (ὂ : 1 ≤ X) (ὁ : 1 < c) :
    ϫ χ X = (1 / (2 * π : ℂ)) * ∫ t : ℝ, Â χ (É c t) * (X : ℂ) ^ (É c t + 1) * Ϸ (É c t) := by
  have ἰ : 0 < X := ĥ ὂ; have ἱ : 0 < c := ĳ ὁ
  have ἵ : ž (λ n : ℕ ↦ Ĉ n / (n : ℝ) ^ c) :=
    (ā (s := (c : ℂ)) (by simpa)).norm.congr λ n ↦ by
      rcases Ž n 0 with rfl | h; · simp [LSeries.term]
      rw [Ė h, Ÿ, ĕ (Į h)]
      simp [abs_of_nonneg (ă (n := n))]
  let F : ℕ → ℝ → ℂ := λ n t ↦ LSeries.term (λ k ↦ (Ĉ k : ℂ) * χ k) (É c t) n * (X : ℂ) ^ (É c t + 1) * Ϸ (É c t)
  have Ἰ : ∀ n, AEStronglyMeasurable (F n) volume := λ n ↦ by
    rcases Ž n 0 with rfl | ἲ; · simp [F, LSeries.term]; exact aestronglyMeasurable_const
    refine Continuous.aestronglyMeasurable ?_; dsimp [F, Ϸ]; simp only [Ė ἲ]
    exact ((ļ.div (Continuous.const_cpow (by fun_prop) (Or.inl (ģ ἲ))) λ _ ↦ by rw [Ħ (ģ ἲ)]; exact Complex.exp_ne_zero _).mul
      (Continuous.const_cpow (by fun_prop) (Or.inl (ĭ ἰ.ne')))).mul
      (Continuous.inv₀ (by fun_prop) λ t ↦ mul_ne_zero (ἠ ἱ t) (ϸ ἱ t))
  have Ἱ : (∑' n : ℕ, ∫⁻ t, ‖F n t‖ₑ) ≠ ⊤ := by
    have Ἲ : ∀ n, ∫⁻ t, ‖F n t‖ₑ ≤ ENNReal.ofReal ((Ĉ n / (n : ℝ) ^ c) * X ^ (c + 1)) * ∫⁻ t, ENNReal.ofReal ((c ^ 2 + t ^ 2)⁻¹) := λ n ↦ by
      rw [← lintegral_const_mul _ (by fun_prop)]; refine lintegral_mono λ t ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity [ă (n := n)]), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_; dsimp [F]
      rw [ŷ, ŷ, č ἰ, ἇ, ύ, Ἁ]
      have Ἳ : ‖LSeries.term (λ k ↦ (Ĉ k : ℂ) * χ k) (É c t) n‖ ≤ Ĉ n / (n : ℝ) ^ c := by
        rcases Ž n 0 with rfl | ἲ; · simp [LSeries.term]
        rw [Ė ἲ, Ÿ, ŷ, ĕ (Į ἲ), ύ,
          Ů, ħ (ă (n := n))]
        gcongr; exact Ę (ă (n := n)) (χ.norm_le_one n)
      exact Ū (đ Ἳ (by positivity)) (ἣ ἱ t) (Ť _) (by positivity)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum Ἲ)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top (by rw [← ENNReal.ofReal_tsum_of_nonneg (λ n ↦ by positivity [ă (n := n)]) (ἵ.mul_right _)]; exact ENNReal.ofReal_ne_top)
      ((hasFiniteIntegral_iff_ofReal (Ģ λ _ ↦ by positivity)).mp (Ϲ ἱ).hasFiniteIntegral).ne
  have ἶ := (MeasureTheory.integral_tsum Ἰ Ἱ).symm
  have Ἴ : ∀ t : ℝ, (∑' n : ℕ, F n t) = Â χ (É c t) * (X : ℂ) ^ (É c t + 1) * Ϸ (É c t) := λ t ↦ by
    have Ἵ : ∑' n : ℕ, LSeries.term (λ k ↦ (Ĉ k : ℂ) * χ k) (É c t) n = Â χ (É c t) := by
      rw [Ã χ (by rw [ύ]; exact ὁ)]; change LSeries _ _ = LSeries _ _; congr 1; funext k; exact mul_comm _ _
    simp_rw [F, Ŵ, tsum_mul_right, Ἵ]
  simp_rw [Ἴ] at ἶ; rw [← ἶ, ← tsum_mul_left]
  have Ἶ : ∀ n : ℕ, (1 / (2 * π : ℂ)) * ∫ t : ℝ, F n t =
      if n ∈ ŧ 1 ⌊X⌋₊ then (Ĉ n : ℂ) * χ n * ((X : ℂ) - n) else 0 := λ n ↦ by
    rcases Ž n 0 with rfl | ἲ; · simp [F, LSeries.term]
    have ἴ : (0 : ℝ) < n := Ļ (Į ἲ)
    have Ἷ : (λ t : ℝ ↦ F n t) = λ t : ℝ ↦ ((Ĉ n : ℂ) * χ n * (X : ℂ)) * (((X / n : ℝ) : ℂ) ^ É c t * Ϸ (É c t)) := by
      ext t; dsimp [F]; rw [Ė ἲ]
      have ὀ : (X : ℂ) ^ (É c t + 1) / (n : ℂ) ^ É c t = (X : ℂ) * ((X / n : ℝ) : ℂ) ^ É c t := by
        rw [add_comm, cpow_add _ _ (ĭ ἰ.ne'), cpow_one, mul_div_assoc]; congr 1
        rw [Ħ (ĭ ἰ.ne'), Ħ (ģ ἲ),
          Ħ (ĭ (ἂ ἰ ἴ).ne'), ← Complex.exp_sub,
          ← ofReal_log ἰ.le, ← ņ, ← ofReal_log ἴ.le,
          ← ofReal_log (ἂ ἰ ἴ).le, Real.log_div ἰ.ne' ἴ.ne']; congr 1; push_cast; ring
      rw [show (Ĉ n : ℂ) * χ n / (n : ℂ) ^ É c t * (X : ℂ) ^ (É c t + 1) * Ϸ (É c t) =
        (Ĉ n : ℂ) * χ n * ((X : ℂ) ^ (É c t + 1) / (n : ℂ) ^ É c t) * Ϸ (É c t) by ring, ὀ]; ring
    rw [Ἷ, integral_const_mul, ← Ŵ, mul_comm (1 / (2 * π : ℂ)), Ŵ, ἥ ἱ (ἂ ἰ ἴ)]
    have ἳ : 1 ≤ X / n ↔ n ∈ ŧ 1 ⌊X⌋₊ := by
      rw [one_le_div ἴ, ń, Nat.le_floor_iff ἰ.le]; exact ⟨λ h ↦ ⟨Nat.one_le_iff_ne_zero.mpr ἲ, h⟩, λ h ↦ h.2⟩
    by_cases ἷ : n ∈ ŧ 1 ⌊X⌋₊
    · simp only [ἷ, ἳ.mpr ἷ, ↓reduceIte, Ũ, inv_div]; push_cast; field_simp [ĭ ἰ.ne']
    · simp [ἷ, show ¬ 1 ≤ X / n from λ h ↦ ἷ (ἳ.mp h)]
  simp_rw [Ἶ]; rw [tsum_eq_sum (s := ŧ 1 ⌊X⌋₊) λ _ h ↦ if_neg h]
  exact (ĵ rfl λ _ h ↦ if_pos h).symm
lemma ἤ {q : ℕ} [ἅ q] (χ : ğ q) (Ὃ : χ ≠ 1)
    {Y a c T M : ℝ} (Ὁ : 1 ≤ Y) (ὖ : 1 / 2 ≤ a) (ἶ : a ≤ c) (ἷ : 1 < c) (὏ : c ≤ 2) (ὐ : 1 ≤ T) (ὑ : 0 ≤ M)
    (H : ∀ s : ℂ, a ≤ s.re → s.re ≤ c → |s.im| ≤ T → χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M) :
    ‖ϫ χ Y‖ ≤ (4 / (c - 1)) * Y ^ (c + 1) / T + 4 * M * Y ^ (a + 1) * T + 4 * M * Y ^ (c + 1) / T ^ 2 := by
  have ἲ : 0 < Y := ĥ Ὁ; have ἰ : 0 < T := ĥ ὐ; have Ἱ : 0 < c := ĳ ἷ
  let g : ℂ → ℂ := λ s ↦ Â χ s * (Y : ℂ) ^ (s + 1) * Ϸ s
  rw [ἡ χ Ὁ ἷ, ŷ]
  refine (Ĝ (Ť _) (by
    rw [ἁ, norm_inv, ŷ, Complex.norm_ofNat, Ů, ĸ, Ŭ Real.pi_pos]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))).trans ?_
  have Ἲ : ∀ t : ℝ, ‖g (É c t)‖ ≤ (2 / (c - 1)) * Y ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := λ t ↦ by
    have Ὄ : ‖Â χ (É c t)‖ ≤ 2 / (c - 1) :=
      (ß χ ἷ t).trans (by rw [show 2 / (c - 1) = 1 / (c - 1) + 1 / (c - 1) by ring]; linarith [(one_le_div (by linarith : 0 < c - 1)).mpr (by linarith : c - 1 ≤ 1)])
    dsimp [g]; rw [ŷ, ŷ, č ἲ, ἇ, ύ, Ἁ]
    exact Ū (đ Ὄ (by positivity)) (ἣ Ἱ t) (Ť _) (by positivity)
  have Ἵ : ∀ s : ℂ, 0 < s.re → χ.LFunction s ≠ 0 → DifferentiableAt ℂ g s := λ s Ἳ ὆ ↦ by
    have Ἶ := Ĕ Ὃ
    exact (((Ἶ.deriv.differentiableAt.neg.div Ἶ.differentiableAt ὆).mul
      ((ī.add (differentiableAt_const 1)).const_cpow (Or.inl (ĭ ἲ.ne')))).mul
      ((ī.mul (ī.add (differentiableAt_const 1))).inv
        (mul_ne_zero (λ e ↦ by subst e; simp at Ἳ) (λ e ↦ by have := ſ Complex.re e; simp at this; linarith))))
  have ἳ : Integrable (λ t : ℝ ↦ g (É c t)) :=
    ((Ϲ Ἱ).const_mul _).mono'
      (continuous_iff_continuousAt.mpr λ t ↦ ContinuousAt.comp (f := É c)
        (Ἵ _ (by rw [ύ]; exact Ἱ) (ĉ χ (.inl Ὃ) (by rw [ύ]; exact ἷ.le))).continuousAt (by fun_prop)).aestronglyMeasurable
      (Ģ Ἲ)
  have Ἷ : ∀ f : ℝ → ℂ, Integrable f → (∀ t : ℝ, ‖f t‖ ≤ (2 / (c - 1)) * Y ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹) →
      ‖∫ t in Ioi T, f t‖ ≤ (2 / (c - 1)) * Y ^ (c + 1) / T := λ f ὇ Ὀ ↦ by
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on ὇.norm.integrableOn
      ((Ď (by norm_num : (-2 : ℝ) < -1) ἰ).const_mul _) Ĳ λ t ἵ =>
        (Ὀ t).trans (ē (by rw [Ŏ (ἰ.trans ἵ).le, Œ]; exact inv_anti₀ (sq_pos_of_pos (ἰ.trans ἵ)) (by nlinarith)) (by positivity))).trans_eq ?_)
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ἰ, show -(2 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one]; ring
  have ὃ : (∫ t : ℝ, g (É c t)) = (∫ t in -T..T, g (É c t)) + (∫ t in Iic (-T), g (É c t)) + (∫ t in Ioi T, g (É c t)) := by
    have ὁ := integral_add_compl measurableSet_Ioc ἳ (s := Ioc (-T) T)
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [show (Ioc (-T) T)ᶜ = Iic (-T) ∪ Ioi T by ext t; simp only [mem_compl_iff, mem_Ioc, mem_union, mem_Iic, mem_Ioi]; by_cases ἵ : t ≤ -T <;> constructor <;> intro h <;> first | exact Or.inl ἵ | exact Or.inr (lt_of_not_ge λ Ἴ ↦ h ⟨lt_of_not_ge ἵ, Ἴ⟩) | (rcases h with h | h <;> intro Ἴ <;> linarith [Ἴ.1, Ἴ.2]),
      setIntegral_union (disjoint_left.mpr λ _ ὁ Ἴ ↦ by simp only [mem_Iic, mem_Ioi] at ὁ Ἴ; linarith) Ĳ ἳ.integrableOn ἳ.integrableOn] at ὁ
    rw [← ὁ]; ring
  have Ἰ := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g (⟨a, -T⟩ : ℂ) (⟨c, T⟩ : ℂ) λ s Ἳ ↦ by
    simp only [mem_reProdIm, uIcc_of_le ἶ, uIcc_of_le (show -T ≤ T by linarith)] at Ἳ
    exact (Ἵ s (by linarith [Ἳ.1.1]) (H s Ἳ.1.1 Ἳ.1.2 (ŭ Ἳ.2)).1).differentiableWithinAt
  simp only [smul_eq_mul, show ∀ t : ℝ, (c : ℂ) + (t : ℂ) * I = É c t by intro; dsimp [É]; ring,
    show ∀ t : ℝ, (a : ℂ) + (t : ℂ) * I = É a t by intro; dsimp [É]; ring] at Ἰ
  have ὄ : (∫ t in -T..T, g (É c t)) = (∫ t in -T..T, g (É a t)) +
      I * (∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)) - I * (∫ x in a..c, g ((x : ℂ) + (T : ℝ) * I)) := by
    have Ὂ := ſ ((-I) * ·) Ἰ; simp only [Ź, mul_add, mul_sub, neg_mul, ← Ŵ, I_mul_I, neg_neg, ἃ] at Ὂ; linear_combination Ὂ
  have Ὅ : ‖∫ t in -T..T, g (É a t)‖ ≤ 4 * M * Y ^ (a + 1) * T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M * Y ^ (a + 1)) λ t ἵ ↦ ?_).trans_eq (by rw [sub_neg_eq_add, Ŭ (by linarith)]; ring)
    rw [uIoc_of_le (by linarith)] at ἵ
    have ὅ := (H (É a t) (by rw [ύ]) (by rw [ύ]; exact ἶ) (by rw [ϻ]; exact ŭ ⟨ἵ.1.le, ἵ.2⟩)).2
    dsimp [g, Â, Ϸ]; rw [ŷ, ŷ, norm_inv, ← ň, neg_div, norm_neg, č ἲ, ἇ, ύ, Ἁ]
    have ὒ : 1 / 2 ≤ ‖É a t‖ := by have := Ņ (É a t); rw [ύ] at this; linarith [le_abs_self a]
    have ὓ : 1 ≤ ‖É a t + 1‖ := by have := Ņ (É a t + 1); simp [É] at this; linarith [le_abs_self (a + 1)]
    exact (div_le_div₀ (by positivity) (đ ὅ (ķ ἲ.le _)) (by norm_num : (0 : ℝ) < 1 / 2) (by rw [ŷ]; nlinarith)).trans_eq (by ring)
  have ὀ : ∀ ἱ : ℝ, |ἱ| = T → ‖I * ∫ x in a..c, g ((x : ℂ) + (ἱ : ℂ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := λ ἱ ἴ ↦ by
    rw [ŷ, norm_I, ἃ]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * Y ^ (c + 1) / T ^ 2) λ x ὂ ↦ ?_).trans ?_
    · rw [uIoc_of_le ἶ] at ὂ
      have ὅ := (H ((x : ℂ) + (ἱ : ℂ) * I) (by simp; exact ὂ.1.le) (by simp; exact ὂ.2) (by simp [ἴ])).2
      dsimp [g, Â, Ϸ]; rw [ŷ, ŷ, norm_inv, ← ň, neg_div, norm_neg, č ἲ, show ((x : ℂ) + (ἱ : ℂ) * I + 1).re = x + 1 by simp]
      exact div_le_div₀ (by positivity) (Ū ὅ (ą Ὁ (by linarith [ὂ.2])) (by positivity) ὑ)
        (by positivity) (by rw [ŷ, sq]; exact Ū (by simpa [ἴ] using abs_im_le_norm ((x : ℂ) + (ἱ : ℂ) * I)) (by simpa [ἴ] using abs_im_le_norm ((x : ℂ) + (ἱ : ℂ) * I + 1)) ἰ.le (Ť _))
    · rw [abs_of_nonneg (ŉ ἶ)]; exact (ē (show c - a ≤ 2 by linarith) (by positivity)).trans_eq (by ring)
  have ὔ : ‖∫ t in Iic (-T), g (É c t)‖ ≤ (2 / (c - 1)) * Y ^ (c + 1) / T := by
    rw [show ∫ t in Iic (-T), g (É c t) = ∫ t in Ioi T, g (É c (-t)) by simpa using integral_comp_neg_Iic (-T) λ t : ℝ ↦ g (É c (-t))]
    exact Ἷ _ ἳ.comp_neg λ t ↦ by simpa [neg_sq] using Ἲ (-t)
  have ὎ : ‖∫ t in -T..T, g (É c t)‖ ≤ 4 * M * Y ^ (a + 1) * T + 4 * M * Y ^ (c + 1) / T ^ 2 := by
    rw [ὄ]; refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    have ὕ : ‖I * ∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := by simpa using ὀ (-T) (by rw [abs_neg, Ŭ ἰ])
    linarith [ὀ T (Ŭ ἰ), show 4 * M * Y ^ (c + 1) / T ^ 2 = 2 * M * Y ^ (c + 1) / T ^ 2 + 2 * M * Y ^ (c + 1) / T ^ 2 by ring]
  change ‖∫ t : ℝ, g (É c t)‖ ≤ _; rw [ὃ]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  linarith [Ἷ _ ἳ Ἲ, show (4 / (c - 1)) * Y ^ (c + 1) / T = (2 / (c - 1)) * Y ^ (c + 1) / T + (2 / (c - 1)) * Y ^ (c + 1) / T by ring]
lemma Ϻ {q : ℕ} [ἅ q] (χ : ğ q) {y : ℕ} {h : ℝ} (ἷ : 1 ≤ y) (ἵ : 0 < h) :
    h * ‖∑ k ∈ ŧ 1 y, (Ĉ k : ℂ) * χ k‖ ≤
      ‖ϫ χ ((y : ℝ) + h)‖ + ‖ϫ χ (y : ℝ)‖ + h * ((h + 1) * Real.log ((y : ℝ) + h)) := by
  have ἰ : y ≤ ⌊(y : ℝ) + h⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by linarith)
  have ἶ : (1 : ℝ) ≤ y := by exact_mod_cast ἷ
  have ἱ : (h : ℂ) * (∑ k ∈ ŧ 1 y, (Ĉ k : ℂ) * χ k) =
      ϫ χ ((y : ℝ) + h) - ϫ χ (y : ℝ) -
      (∑ k ∈ Finset.Ioc y ⌊(y : ℝ) + h⌋₊, (Ĉ k : ℂ) * χ k * ((((y : ℝ) + h : ℝ) : ℂ) - k)) := by
    dsimp [ϫ]; rw [Nat.floor_natCast,
      show ŧ 1 ⌊(y : ℝ) + h⌋₊ = ŧ 1 y ∪ Finset.Ioc y ⌊(y : ℝ) + h⌋₊ by ext k; simp only [ń, Finset.mem_union, Finset.mem_Ioc]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr λ _ a b ↦ by simp only [ń, Finset.mem_Ioc] at a b; omega),
      add_sub_right_comm, add_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact ĵ rfl λ _ _ ↦ by push_cast; ring
  have ἲ : ‖∑ k ∈ Finset.Ioc y ⌊(y : ℝ) + h⌋₊, (Ĉ k : ℂ) * χ k * ((((y : ℝ) + h : ℝ) : ℂ) - k)‖ ≤
      h * ((h + 1) * Real.log ((y : ℝ) + h)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := λ _ ↦ h * Real.log ((y : ℝ) + h)) λ k ἴ ↦ ?_).trans ?_)
    · rw [Finset.mem_Ioc] at ἴ
      have ἳ : (k : ℝ) ≤ y + h := (Nat.cast_le.mpr ἴ.2).trans (ş (by positivity))
      rw [ŷ, ŷ, Ů, ħ (ă (n := k)),
        show ((((y : ℝ) + h : ℝ) : ℂ) - k) = (((y : ℝ) + h - k : ℝ) : ℂ) by push_cast; ring, Ů, ħ (by linarith)]
      exact (Ū ((Ę (ă (n := k)) (χ.norm_le_one k)).trans
        (Ą.trans (ŀ (Ļ (by omega)) ἳ)))
        (show (y : ℝ) + h - k ≤ h by linarith [show (y : ℝ) < k from Nat.cast_lt.mpr ἴ.1]) (by linarith) (Ŀ (by linarith))).trans_eq (mul_comm _ _)
    · rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      exact (đ (by rw [Nat.cast_sub ἰ]; linarith [ş (by positivity : (0 : ℝ) ≤ y + h)] : ((⌊(y : ℝ) + h⌋₊ - y : ℕ) : ℝ) ≤ h + 1)
        (mul_nonneg ἵ.le (Ŀ (by linarith)))).trans_eq (by ring)
  have ϵ := ſ norm ἱ; rw [ŷ, Ů, ħ ἵ.le] at ϵ
  rw [ϵ]; exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans (by linarith)
lemma Ϭ {d : ℕ} [ἅ d] (χ : ğ d) (὘ : χ ≠ 1)
    {X L Y : ℝ} (ὃ : 1 ≤ X) (ὑ : 4 ≤ Real.log X)
    (ἵ : 0 < L) (Ἰ : L ≤ 2 * (√Ä / 4) * √(Real.log X))
    (Ὑ : 1 / 2 ≤ 1 - Ä / L) (ὒ : 2 ≤ rexp ((√Ä / 4) * √(Real.log X)))
    (ὄ : max 4 (8 * ï * (√Ä / 4) ^ 2) * (√(Real.log X)) ^ 2 ≤ rexp (1 / 12 * (√Ä / 4) * √(Real.log X)))
    (ὅ : √X ≤ Y) (ὓ : Y ≤ 2 * X)
    (὚ : ∀ s : ℂ, 1 - Ä / L ≤ s.re → s.re ≤ 1 + 1 / Real.log X → |s.im| ≤ rexp ((√Ä / 4) * √(Real.log X)) →
      χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ ï * L ^ 2) :
    ‖ϫ χ Y‖ ≤ 208 * (X ^ 2 * rexp (-(7 / 12 * (√Ä / 4)) * √(Real.log X))) := by
  set ἰ := √Ä / 4; set u := √(Real.log X); set a := 1 - Ä / L; set c := 1 + 1 / Real.log X
  set T := rexp (ἰ * u); set M := ï * L ^ 2; set Ἱ := X ^ 2 * rexp (-(7 / 12 * ἰ) * u)
  set ὆ := max 4 (8 * ï * ἰ ^ 2); set B := ï * ἰ ^ 2 * u ^ 2
  have ἱ : 0 < X := ĥ ὃ; have ἲ : 0 < u := Ĵ (by linarith)
  have Ἲ : u ^ 2 = Real.log X := Real.sq_sqrt (by linarith)
  have ἳ : 0 < ἰ := by dsimp [ἰ]; have := Ù; positivity
  have Ἳ : Ä = 16 * ἰ ^ 2 := by dsimp [ἰ]; rw [div_pow, Real.sq_sqrt Ù.le]; ring
  have Ἴ : 1 ≤ Y := (by simpa using Real.sqrt_le_sqrt ὃ : (1 : ℝ) ≤ √X).trans ὅ
  have ἴ : 0 < Y := ĥ Ἴ
  have ὇ : 1 < c := by dsimp [c]; linarith [one_div_pos.mpr (by linarith : 0 < Real.log X)]
  have Ὀ : c ≤ 2 := by dsimp [c]; linarith [(div_le_one (by linarith : 0 < Real.log X)).mpr (by linarith : 1 ≤ Real.log X)]
  have ὔ := ἤ χ ὘ Ἴ Ὑ (by dsimp [a, c]; linarith [ἂ Ù ἵ, one_div_pos.mpr (by linarith : 0 < Real.log X)]) ὇ Ὀ (by linarith) (by dsimp [M]; have := Ϯ; positivity) ὚
  have Ἵ : Y ^ (c + 1) ≤ 24 * X ^ 2 := by
    have ὕ : Y ^ (c + 1) ≤ (2 : ℝ) ^ (c + 1) * X ^ (c + 1) := by rw [← Real.mul_rpow (by norm_num) ἱ.le]; exact Real.rpow_le_rpow ἴ.le ὓ (by linarith)
    have ἷ : (2 : ℝ) ^ (c + 1) ≤ 8 := (ą (by norm_num) (by linarith : c + 1 ≤ (3 : ℝ))).trans_eq (by norm_num)
    have ὖ : X ^ (c + 1) ≤ 3 * X ^ 2 := by
      rw [show c + 1 = 2 + 1 / Real.log X by dsimp [c]; ring, Real.rpow_add ἱ, Œ, ġ ἱ, mul_one_div_cancel (by linarith : Real.log X ≠ 0)]
      nlinarith [Ğ, Ų X]
    exact ὕ.trans ((Ū ἷ ὖ (by positivity) (by norm_num)).trans_eq (by ring))
  have Ὁ : Y ^ (a + 1) ≤ 4 * X ^ 2 * rexp (-4 * ἰ * u) := by
    rw [show Y ^ (a + 1) = Y ^ 2 * Y ^ (a - 1) by rw [← Œ Y, ← Real.rpow_add ἴ]; congr 1; ring]
    refine Ū (by nlinarith) ((Real.rpow_le_rpow_of_nonpos (Ĵ ἱ) ὅ (by dsimp [a]; linarith [ἂ Ù ἵ])).trans ?_) (ķ ἴ.le _) (by positivity)
    rw [ġ (Ĵ ἱ), Real.log_sqrt ἱ.le, ← Ἲ, show a - 1 = -(Ä / L) by dsimp [a]; ring]
    apply Ĩ
    have Ἶ : 8 * ἰ / u ≤ Ä / L := by rw [Ἳ, Ł ἲ ἵ]; nlinarith
    nlinarith [đ Ἶ (by positivity : 0 ≤ u ^ 2 / 2), show 8 * ἰ / u * (u ^ 2 / 2) = 4 * ἰ * u by field_simp [ἲ.ne']; ring]
  have Ὂ : (4 : ℝ) ≤ ὆ := Ŧ _ _; have Ὃ : 8 * ï * ἰ ^ 2 ≤ ὆ := Š _ _
  have Ἷ : 0 ≤ B := by dsimp [B]; have := Ϯ; positivity
  have ὀ : 4 * M ≤ 16 * B := by
    have ὗ := ē (Ĺ ἵ.le Ἰ 2) Ϯ.le
    dsimp [M, B]; linarith [show ï * (2 * ἰ * u) ^ 2 = 4 * (ï * ἰ ^ 2 * u ^ 2) by ring]
  have ἶ : 8 * B ≤ rexp (1 / 12 * ἰ * u) := (show 8 * B ≤ ὆ * u ^ 2 by dsimp [B]; rw [show 8 * (ï * ἰ ^ 2 * u ^ 2) = (8 * ï * ἰ ^ 2) * u ^ 2 by ring]; exact đ Ὃ (Ų u)).trans ὄ
  have Ὄ : (4 / (c - 1)) * Y ^ (c + 1) / T ≤ 96 * Ἱ := by
    rw [show c - 1 = 1 / u ^ 2 by dsimp [c]; rw [Ἲ]; ring, ἁ, div_inv_eq_mul, ň, show T⁻¹ = rexp (-ἰ * u) by dsimp [T]; rw [← Ś]; congr 1; ring, Ŵ]
    have ὁ : u ^ 2 ≤ rexp (5 / 12 * ἰ * u) :=
      ((show u ^ 2 ≤ ὆ * u ^ 2 by nlinarith only [Ὂ, Ų u]).trans ὄ).trans (Ĩ (by nlinarith only [ἳ, ἲ]))
    have ἷ : u ^ 2 * rexp (-ἰ * u) ≤ rexp (-(7 / 12 * ἰ) * u) :=
      (đ ὁ (Ř _).le).trans_eq (by rw [← ř]; congr 1; ring)
    exact (ē (đ Ἵ (Ř _).le) (by positivity : 0 ≤ 4 * u ^ 2)).trans
      ((show 4 * u ^ 2 * (24 * X ^ 2 * rexp (-ἰ * u)) = 96 * X ^ 2 * (u ^ 2 * rexp (-ἰ * u)) by ring).le.trans
        ((ē ἷ (by positivity)).trans_eq (by dsimp [Ἱ]; ring)))
  have Ὅ : 4 * M * Y ^ (a + 1) * T ≤ 64 * Ἱ := by
    have ὎ : B ≤ rexp (29 / 12 * ἰ * u) := (show B ≤ 8 * B by linarith only [Ἷ]).trans (ἶ.trans (Ĩ (by nlinarith only [ἳ, ἲ])))
    have ἷ : B * rexp (-4 * ἰ * u) * T ≤ rexp (-(7 / 12 * ἰ) * u) := by
      dsimp [T]; exact (đ (đ ὎ (Ř _).le) (Ř _).le).trans_eq (by rw [← ř, ← ř]; congr 1; ring)
    exact (đ (Ū ὀ Ὁ (ķ ἴ.le _) (by positivity)) (by linarith only [ὒ] : 0 ≤ T)).trans
      ((show 16 * B * (4 * X ^ 2 * rexp (-4 * ἰ * u)) * T = 64 * X ^ 2 * (B * rexp (-4 * ἰ * u) * T) by ring).le.trans
        ((ē ἷ (by positivity)).trans_eq (by dsimp [Ἱ]; ring)))
  have ὏ : 4 * M * Y ^ (c + 1) / T ^ 2 ≤ 48 * Ἱ := by
    have ὂ : (T ^ 2)⁻¹ = rexp (-2 * ἰ * u) := by dsimp [T]; rw [← Real.exp_nat_mul, ← Ś]; congr 1; push_cast; ring
    have ὐ : 8 * B ≤ rexp (17 / 12 * ἰ * u) := ἶ.trans (Ĩ (by nlinarith only [ἳ, ἲ]))
    have ἷ : 8 * B * rexp (-2 * ἰ * u) ≤ rexp (-(7 / 12 * ἰ) * u) :=
      (đ ὐ (Ř _).le).trans_eq (by rw [← ř]; congr 1; ring)
    exact (Ē (Ū ὀ Ἵ (ķ ἴ.le _) (by positivity)) (Ų T)).trans
      ((show 16 * B * (24 * X ^ 2) / T ^ 2 = 48 * X ^ 2 * (8 * B * rexp (-2 * ἰ * u)) by rw [ň, ὂ]; ring).le.trans
        ((ē ἷ (by positivity)).trans_eq (by dsimp [Ἱ]; ring)))
  linarith only [ὔ, Ὄ, Ὅ, ὏]
lemma ἢ :
    ∃ Ἱ Ἰ C : ℝ, 0 < Ἱ ∧ Ἱ < Ἰ ∧ 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ (B : ℝ) ≤ rexp (Ἱ * √(Real.log x)) ∧
        ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ rexp (Ἱ * √(Real.log x)) → Nat.Coprime d B →
          ∀ χ : ğ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
            ‖∑ n ∈ ŧ 1 y, (Ĉ n : ℂ) * χ (n : ZMod d)‖ ≤
              C * (x : ℝ) * rexp (-Ἰ * √(Real.log x)) := by
  set ἰ : ℝ := √Ä / 4; set Ἱ : ℝ := ἰ / 8; set Ἰ : ℝ := ἰ / 4
  have ἴ : 0 < ἰ := by dsimp [ἰ]; have := Ù; positivity
  refine ⟨Ἱ, Ἰ, 500, by positivity, by dsimp [Ἱ, Ἰ]; linarith, by norm_num, ?_⟩
  have ἵ : Tendsto (λ x : ℕ ↦ Real.log (x : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ἱ : Tendsto (λ x : ℕ ↦ √(Real.log (x : ℝ))) atTop atTop := Real.tendsto_sqrt_atTop.comp ἵ
  set Ἲ : ℝ := 1 / 12 * ἰ; set ὒ : ℝ := max 4 (8 * ï * ἰ ^ 2)
  have ὄ : ∀ᶠ x : ℕ in atTop, ὒ * (√(Real.log (x : ℝ))) ^ 2 ≤ rexp (Ἲ * √(Real.log (x : ℝ))) := by
    have ὓ : Tendsto (λ u : ℝ ↦ (ὒ / Ἲ ^ 2) * ((Ἲ * u) ^ 2 * rexp (-(Ἲ * u)))) atTop (nhds 0) := by
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_id.const_mul_atTop (by positivity : 0 < Ἲ))).const_mul (ὒ / Ἲ ^ 2)
    filter_upwards [ἱ.eventually (ὓ.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)))] with x έ
    rwa [show (ὒ / Ἲ ^ 2) * ((Ἲ * √(Real.log (x : ℝ))) ^ 2 * rexp (-(Ἲ * √(Real.log (x : ℝ))))) =
        ὒ * (√(Real.log (x : ℝ))) ^ 2 / rexp (Ἲ * √(Real.log (x : ℝ))) by rw [mul_pow, Ś]; field_simp [(by positivity : Ἲ ≠ 0), (Ř _).ne']; ring,
      div_le_one (Ř _)] at έ
  filter_upwards [Ī 100, ἵ.eventually (Ī (4 : ℝ)),
    ἱ.eventually (Ī (max (4 * Ä / ἰ + 1) (max (4 / ἰ) (max (4 * Ἰ) (ἰ / 3))))),
    (Real.tendsto_exp_atTop.comp (ἱ.const_mul_atTop (show 0 < Ἱ by positivity))).eventually (Ī (4 : ℝ)),
    (Real.tendsto_exp_atTop.comp (ἱ.const_mul_atTop ἴ)).eventually (Ī (4 : ℝ)),
    ὄ] with x ὐ ἷ ἳ ὁ ὂ ὑ
  simp only [Function.comp_apply] at ὁ ὂ
  set X : ℝ := (x : ℝ); set u : ℝ := √(Real.log X)
  have Ἴ : 0 < X := Ļ (by omega); have Ὁ : 1 ≤ X := by dsimp [X]; exact_mod_cast (show 1 ≤ x by omega)
  have ὅ : 0 < u := Ĵ (by linarith); have Ἶ : u ^ 2 = Real.log X := Real.sq_sqrt (by linarith)
  set Q : ℕ := ⌊rexp (Ἱ * u)⌋₊; set T : ℝ := rexp (ἰ * u); set L : ℝ := Real.log ((Q : ℝ) * (T + 4))
  have Ἷ : (Q : ℝ) ≤ rexp (Ἱ * u) := ş (Ř _).le
  have Ἳ : 2 ≤ Q := by
    have : (2 : ℝ) ≤ Q := by linarith [Nat.lt_floor_add_one (rexp (Ἱ * u))]
    exact_mod_cast this
  have ἲ : 2 ≤ T := by dsimp [T]; linarith
  have Ὂ : ἰ * u ≤ L := by
    have ὰ : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
    have ὓ := ŀ (Ř _) (show T ≤ (Q : ℝ) * (T + 4) by nlinarith); rwa [Ŗ] at ὓ
  have ἶ : 0 < L := lt_of_lt_of_le (by positivity) Ὂ
  have ὀ : L ≤ 2 * ἰ * u := by
    have Ἵ := ē ((Ŧ _ _).trans ((Š _ _).trans ἳ)) ἴ.le; rw [mul_div_cancel₀ _ ἴ.ne'] at Ἵ
    have Ὃ : (Q : ℝ) * (T + 4) ≤ rexp (2 * ἰ * u) :=
      (Ū Ἷ (show T + 4 ≤ 2 * T by dsimp [T]; linarith) (by linarith) (Ř _).le).trans
        ((show rexp (Ἱ * u) * (2 * T) = 2 * rexp ((Ἱ + ἰ) * u) by dsimp [T]; rw [add_mul, ř]; ring).le.trans
          ((đ ((by linarith : (2 : ℝ) ≤ (7 / 8 : ℝ) * ἰ * u + 1).trans (Real.add_one_le_exp _)) (Ř _).le).trans_eq (by rw [← ř]; congr 1; dsimp [Ἱ]; ring)))
    have ὔ := ŀ (mul_pos (by exact_mod_cast (by omega : 0 < Q)) (by linarith)) Ὃ; rwa [Ŗ] at ὔ
  obtain ⟨B, Ὡ, Ὢ, Ὣ⟩ := Ϫ Ἳ ἲ
  refine ⟨B, Ὡ, (Nat.cast_le.mpr Ὢ).trans Ἷ, λ d Ὤ ὇ ὜ χ ὴ Ὗ y Ὕ ↦ ?_⟩
  let _ : ἅ d := ⟨by omega⟩; have ὕ : d ≤ Q := Nat.le_floor ὇
  set ὃ : ℝ := X * rexp (-Ἰ * u); have ὖ : 0 ≤ ὃ := by positivity
  have Ὀ : u ^ 2 ≤ rexp (Ἲ * u) := (show u ^ 2 ≤ ὒ * u ^ 2 by nlinarith only [Ŧ (4 : ℝ) (8 * ï * ἰ ^ 2), Ų u]).trans ὑ
  by_cases Ὄ : (y : ℝ) ≤ √X
  · have Ὅ : ‖∑ n ∈ ŧ 1 y, (Ĉ n : ℂ) * χ (n : ZMod d)‖ ≤ √X * Real.log X :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := λ _ ↦ Real.log X) λ n Ὧ ↦ by
        rw [ŷ, Ů, ħ ă]
        have ά := (ń.mp Ὧ).1
        exact (Ę ă (χ.norm_le_one _)).trans
          (Ą.trans (ŀ (Ļ (by omega)) (by dsimp [X]; exact_mod_cast (ń.mp Ὧ).2.trans Ὕ)))).trans
        (by simpa using đ Ὄ (Ŀ Ὁ)))
    have ὠ : √X = X * rexp (-(1 / 2 : ℝ) * u ^ 2) := by
      rw [Real.sqrt_eq_rpow, ġ Ἴ]; conv_rhs => rw [← Real.exp_log Ἴ]
      rw [← ř, Ἶ]; congr 1; ring
    have ὗ : 4 * Ἰ ≤ u := (Ŧ _ _).trans ((Š _ _).trans ((Š _ _).trans ἳ))
    have ὘ : rexp (-(1 / 2 : ℝ) * u ^ 2) * Real.log X ≤ rexp (-Ἰ * u) := by
      have ὡ : rexp (-(1 / 2 : ℝ) * u ^ 2) ≤ rexp (-(2 * Ἰ * u)) := Ĩ (by nlinarith only [ὗ, ὅ])
      have ὢ : Real.log X ≤ rexp (Ἰ * u) := by rw [← Ἶ]; exact Ὀ.trans (Ĩ (by dsimp [Ἲ, Ἰ]; nlinarith only [ἴ, ὅ]))
      exact (Ū ὡ ὢ (by linarith only [ἷ]) (Ř _).le).trans_eq (by rw [← ř]; congr 1; ring)
    have Ἵ := Ὅ.trans ((show √X * Real.log X = X * (rexp (-(1 / 2 : ℝ) * u ^ 2) * Real.log X) by rw [ὠ]; ring).le.trans (ē ὘ Ἴ.le))
    linarith only [Ἵ, ὖ, show 500 * X * rexp (-Ἰ * u) = 500 * ὃ by dsimp [ὃ]; ring]
  · push Not at Ὄ
    have Ὑ : 1 ≤ y := by
      have : (10 : ℝ) ≤ √X := (show (10 : ℝ) = √100 by norm_num).le.trans (Real.sqrt_le_sqrt (by dsimp [X]; exact_mod_cast ὐ))
      exact_mod_cast (show (1 : ℝ) ≤ (y : ℝ) by linarith)
    have ὣ : (y : ℝ) ≤ X := by dsimp [X]; exact_mod_cast Ὕ
    set h : ℝ := X * rexp (-(ἰ / 3) * u); have ὆ : 0 < h := by positivity
    have Ὥ : 1 / 2 ≤ 1 - Ä / L := by
      have Ἵ := ē (show 4 * Ä / ἰ ≤ u by linarith [(Ŧ _ _).trans ἳ]) ἴ.le
      rw [mul_div_cancel₀ _ ἴ.ne'] at Ἵ
      linarith [show Ä / L ≤ 1 / 2 from (Ł ἶ (by norm_num)).mpr (by linarith)]
    have ὎ : h ≤ X := Ę Ἴ.le (Real.exp_le_one_iff.mpr (by nlinarith only [ἴ, ὅ]))
    have ὤ : 1 ≤ h := by
      have ὥ : ἰ / 3 ≤ u := (Š _ _).trans ((Š _ _).trans ((Š _ _).trans ἳ))
      have ὲ : rexp (ἰ / 3 * u) ≤ X := by rw [← Real.exp_log Ἴ, ← Ἶ]; exact Ĩ (by nlinarith only [ὥ, ὅ])
      dsimp [h]; rw [show -(ἰ / 3) * u = -(ἰ / 3 * u) by ring, Ś]
      have := đ ὲ (inv_nonneg.mpr (Ř (ἰ / 3 * u)).le); rwa [mul_inv_cancel₀ (Ř _).ne'] at this
    have ὦ : X ^ 2 * rexp (-(7 / 12 * ἰ) * u) = h * ὃ := by
      dsimp [h, ὃ, Ἰ]; rw [show X * rexp (-(ἰ / 3) * u) * (X * rexp (-(ἰ / 4) * u)) = X ^ 2 * (rexp (-(ἰ / 3) * u) * rexp (-(ἰ / 4) * u)) by ring, ← ř]; congr 2; ring
    have Ὦ : ∀ s : ℂ, 1 - Ä / L ≤ s.re → s.re ≤ 1 + 1 / Real.log X → |s.im| ≤ T → χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ ï * L ^ 2 :=
      λ s Ἵ _ ὞ ↦ Ϟ Ἳ ὕ χ Ὗ ἲ (Ὣ d Ὤ ὕ ὜ χ ὴ Ὗ) Ἵ ὞
    have ὓ := Ϭ χ Ὗ Ὁ ἷ ἶ ὀ Ὥ ἲ ὑ (show √X ≤ (y : ℝ) + h by linarith) (show (y : ℝ) + h ≤ 2 * X by linarith) Ὦ
    have ὞ := Ϭ χ Ὗ Ὁ ἷ ἶ ὀ Ὥ ἲ ὑ Ὄ.le (show (y : ℝ) ≤ 2 * X by linarith) Ὦ
    rw [ὦ] at ὓ ὞
    have ὏ : Real.log ((y : ℝ) + h) ≤ 2 * u ^ 2 := by
      have Ἵ := ŀ (by positivity) (show (y : ℝ) + h ≤ 2 * X by linarith only [ὣ, ὎])
      rw [ŕ (by norm_num) Ἴ.ne', ← Ἶ] at Ἵ
      linarith only [Ἵ, ἷ, Ἶ, Đ (by norm_num : (0 : ℝ) < 2)]
    have ὧ : (h + 1) * Real.log ((y : ℝ) + h) ≤ 4 * ὃ := by
      have ὚ : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast Ὑ
      have Ἵ := Ū (show h + 1 ≤ 2 * h by linarith only [ὤ]) ὏ (Ŀ (by linarith only [὚, ὆])) (by positivity)
      have Ὠ : u ^ 2 * rexp (-(ἰ / 3) * u) ≤ rexp (-Ἰ * u) :=
        (đ Ὀ (Ř _).le).trans_eq (by rw [← ř]; congr 1; dsimp [Ἲ, Ἰ]; ring)
      exact Ἵ.trans ((show (2 * h) * (2 * u ^ 2) = 4 * X * (u ^ 2 * rexp (-(ἰ / 3) * u)) by dsimp [h]; ring).le.trans ((ē Ὠ (by positivity)).trans_eq (by dsimp [ὃ]; ring)))
    have Ὓ := le_of_mul_le_mul_left (show h * ‖∑ n ∈ ŧ 1 y, (Ĉ n : ℂ) * χ (n : ZMod d)‖ ≤ h * (420 * ὃ) by linarith only [Ϻ χ Ὑ ὆, ὓ, ὞, ē ὧ ὆.le]) ὆
    linarith only [Ὓ, ὖ, show 500 * X * rexp (-Ἰ * u) = 500 * ὃ by dsimp [ὃ]; ring]
end M
end
theorem OMA_FGKMT_H1.sol :
  ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ 0 < C ∧ ∀ᶠ x : ℕ in Filter.atTop,
    ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ (B : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) ∧
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) → Nat.Coprime d B →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
          ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤
            C * (x : ℝ) * Real.exp (-c₂ * √(Real.log x)) :=
  M.ἢ

theorem erdos687LandauPageProof : OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA_FGKMT_H1.sol


noncomputable section
namespace V
open MeasureTheory Real
open DirichletCharacter (IsPrimitive isPrimitive_def conductor_inv)
open scoped BigOperators Classical ComplexConjugate Convolution FourierTransform Interval
instance (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _
abbrev D := DirichletCharacter ℂ
abbrev Z := ZMod
abbrev Λ := ArithmeticFunction.vonMangoldt
abbrev μ : ArithmeticFunction ℝ := ArithmeticFunction.moebius
abbrev ζ : ArithmeticFunction ℝ := ArithmeticFunction.zeta
abbrev φ := Nat.totient
abbrev β := Nat.divisorsAntidiagonal
abbrev γ := @Nat.mem_divisorsAntidiagonal
abbrev η := @Nat.right_ne_zero_of_mem_divisorsAntidiagonal
abbrev θ := @ArithmeticFunction.mul_apply
abbrev κ := @mul_le_mul_of_nonneg_left
abbrev ν := @mul_le_mul_of_nonneg_right
abbrev σ := @mul_le_mul
abbrev τ := @mul_nonneg
abbrev ψ := @abs_of_nonneg
abbrev ω := Real.log_natCast_nonneg
abbrev Γ := @Real.log_le_log
abbrev Δ := @div_le_div_of_nonneg_right
abbrev Θ := @Finset.sum_congr
abbrev Ξ := @Finset.sum_le_sum
abbrev Φ := @Finset.sum_le_sum_of_subset_of_nonneg
abbrev Ψ := @Finset.mem_Icc
abbrev Ω := @Finset.mem_filter
abbrev υ := @Finset.mem_range
abbrev ς := @norm_sum_le
abbrev Α := @pow_le_pow_left₀
abbrev Β := Real.fourierChar
abbrev Ε := @ZMod.stdAddChar
abbrev Ζ := @ArithmeticFunction.vonMangoldt_nonneg
abbrev Η := @ArithmeticFunction.vonMangoldt_le_log
abbrev Κ := ArithmeticFunction.moebius_eq_or
abbrev Μ := @ArithmeticFunction.zeta_apply_ne
abbrev Ν := @DirichletCharacter.norm_le_one
abbrev Ο := @norm_nonneg
abbrev Ρ := @sq_nonneg
abbrev Τ := @Real.sqrt_nonneg
abbrev Υ := @Real.sqrt_le_sqrt
abbrev Χ := @Complex.normSq_eq_conj_mul_self
abbrev À := @Nat.le_div_iff_mul_le
abbrev Á := @Nat.pos_of_ne_zero
abbrev Â := @MeasureTheory.integral_indicator
abbrev Ã := @norm_mul
abbrev Ä := @Finset.mul_sum
abbrev Å := @Finset.sum_mul
abbrev Æ := @Finset.sum_nonneg
abbrev Ç := @Finset.sum_eq_zero
abbrev È := @Finset.sum_add_distrib
abbrev É := @Complex.norm_real
abbrev Ê := @Complex.ofReal_sum
abbrev Ë := @Complex.ofReal_mul
abbrev Ì := Complex.I
abbrev Í := Complex.exp
abbrev Î := @Complex.normSq_eq_norm_sq
abbrev Ï := @Complex.norm_conj
abbrev Ð := @Nat.mul_comm
abbrev Ñ := @Nat.mul_pos
abbrev Ò := @Nat.ne_of_gt
abbrev Ó := @Nat.cast_mul
abbrev Ô := @Nat.one_le_iff_ne_zero
abbrev Õ := @Nat.le_of_lt_succ
abbrev Ö := @Nat.le_mul_of_pos_right
abbrev Ø := @Nat.lt_floor_add_one
abbrev Ù := ArithmeticFunction.vonMangoldt_mul_zeta
abbrev Ú := Real.continuous_fourierChar
abbrev Û := @Circle.smul_def
abbrev Ü := @Nat.pow_log_le_self
abbrev Ý := @Real.log_nonneg
abbrev Þ := @Real.log_mul
abbrev ß := @Real.sqrt_eq_rpow
abbrev à := @Real.sq_sqrt
abbrev á := @Real.rpow_mul
abbrev â := @Finset.sum_comm
abbrev ã := @Finset.le_sup'
abbrev ä := @norm_add_le
abbrev å := @pow_nonneg
abbrev æ := @MeasureTheory.ae_of_all
abbrev ç := @Finset.sum_filter
abbrev è := @Real.log_le_sub_one_of_pos
abbrev é := @Real.mul_self_sqrt
abbrev ê := @nsmul_eq_mul
section
open Finset

lemma č
    {A : Type*} [AddCommMonoid A] (F : ℕ → ℕ → A) (y : ℕ) :
    ∑ n ∈ Icc 1 y, ∑ pr ∈ β n,
        F pr.1 pr.2 =
      ∑ m ∈ Icc 1 y, ∑ k ∈ Icc 1 (y / m), F m k := by
  classical
  rw [sum_sigma', sum_sigma']
  apply sum_bij
    (fun x _ => Sigma.mk x.2.1 x.2.2)
  · intro x hx
    rcases mem_sigma.1 hx with ⟨hn, hp⟩
    rcases γ.1 hp with ⟨a, hn0⟩
    have g : Ne x.2.1 0 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
    have h : Ne x.2.2 0 := η hp
    apply mem_sigma.2
    constructor
    · exact Ψ.2 ⟨Ô.2 g, by
        calc
          x.2.1 ≤ x.2.1 * x.2.2 :=
            Ö x.2.1 (Á h)
          _ = x.1 := a
          _ ≤ y := (Ψ.1 hn).2⟩
    · apply Ψ.2
      constructor
      · exact Ô.2 h
      · apply (À (Á g)).2
        simpa [Ð, a] using (Ψ.1 hn).2
  · intro x hx z hz f
    rcases x with ⟨n, ⟨m, k⟩⟩
    rcases z with ⟨n', ⟨m', k'⟩⟩
    simp only [Sigma.mk.injEq] at f
    rcases f with ⟨rfl, rfl⟩
    have e := (γ.1
      (mem_sigma.1 hx).2).1
    have d := (γ.1
      (mem_sigma.1 hz).2).1
    have i : n = n' := e.symm.trans d
    cases i
    rfl
  · intro z hz
    rcases z with ⟨m, k⟩
    rcases mem_sigma.1 hz with ⟨hm, hk⟩
    have b : 0 < m := (Ψ.1 hm).1
    have c : 0 < k := (Ψ.1 hk).1
    have a : m * k ≤ y :=
      (by
        have := (À b).1 (Ψ.1 hk).2
        simpa [Ð] using this)
    refine ⟨Sigma.mk (m * k) (m, k), ?_, ?_⟩
    · apply mem_sigma.2
      constructor
      · exact Ψ.2 ⟨Ñ b c, a⟩
      · exact γ.2 ⟨rfl,
          (Ñ b c).ne'⟩
    · rfl
  · intro x hx
    rfl

def ë (q : ℕ) : Finset (D q) := by
  classical
  exact univ.filter IsPrimitive
def ô (a : ℤ → ℂ) (M : ℤ) (N q : ℕ)
    (χ : D q) : ℂ :=
  ∑ n ∈ Ioc M (M + (N : ℤ)), a n * χ (n : Z q)
def ù {q : ℕ} (a : (Z q)ˣ → ℂ)
    (χ : D q) : ℂ := by
  letI : Fintype (Z q)ˣ := Fintype.ofFinite _
  exact ∑ x, a x * χ (x : Z q)

def ð (a b : ℕ → ℂ)
    (M N Y q : ℕ) (χ : D q) : ℂ :=
  ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
    if m * n ≤ Y then a m * b n * χ ((m * n : ℕ) : Z q) else 0
def Ė (a b : ℕ → ℂ)
    (M N X : ℕ) {q : ℕ} (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y =>
    ‖ð a b M N Y q χ‖
def ą (a : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 M, ‖a m‖ ^ 2
def ċ (a : ℕ → ℂ) (n : ℤ) : ℂ :=
  a n.toNat
def ñ (a : ℕ → ℂ) (M q : ℕ)
    (χ : D q) : ℂ :=
  ô (ċ a) 0 M q χ
def ú (a : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ n ∈ Ioc (0 : ℤ) (M : ℤ), ‖ċ a n‖ ^ 2
def ě (a b : ℕ → ℂ) (M N q : ℕ)
    (χ : D q) : ℂ :=
  ñ a M q χ * ñ b N q χ

lemma aj {q : ℕ} [NeZero q] (x : Z q) :
    star (Ε x) = Ε (-x) := by
  have a : 0 < ringChar (Z q) := by
    rw [ZMod.ringChar_zmod_n]
    exact Á (NeZero.ne q)
  simpa only [RCLike.star_def, AddChar.inv_apply] using
    (AddChar.starComp_apply a (φ := Ε) x)
lemma ab {q : ℕ} [NeZero q] (x y : Z q) :
    (∑ a : Z q,
        star (Ε (x * a)) * Ε (y * a)) =
      if x = y then (q : ℂ) else 0 := by
  have b (a : Z q) : -(x * a) + y * a = a * (y - x) := by
    ring
  simp_rw [aj, ← AddChar.map_add_eq_mul, b]
  simpa [sub_eq_zero, eq_comm] using
    (AddChar.sum_mulShift (R := Z q) (R' := ℂ) (y - x)
      (ZMod.isPrimitive_stdAddChar q))
def Ĝ {q : ℕ} [NeZero q] (f : Z q → ℂ)
    (a : Z q) : ℂ :=
  ∑ x, f x * Ε (x * a)
lemma bd {q : ℕ} [NeZero q] (f : Z q → ℂ) :
    (∑ a : Z q, star (Ĝ f a) * Ĝ f a) =
      (q : ℂ) * ∑ x, star (f x) * f x := by
  classical
  unfold Ĝ
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [â]
  conv_lhs =>
    enter [2, x]
    rw [â]
  have b (a x y : Z q) :
      star (Ε (x * a)) * star (f x) *
          (f y * Ε (y * a)) =
        (star (f x) * f y) *
          (star (Ε (x * a)) * Ε (y * a)) := by
    ring
  simp_rw [b]
  simp_rw [← Ä]
  simp_rw [ab]
  simp [mul_ite]
  rw [← Å]
  ring

lemma ay (q : ℕ) (f : D q → ℝ)
    (hf : ∀ χ, 0 ≤ f χ) :
    ∑ χ ∈ ë q, f χ ≤ ∑ χ, f χ := by
  classical
  exact Finset.sum_le_univ_sum_of_nonneg (s := ë q) hf
lemma a1 {q : ℕ} (χ : D q)
    (x : (Z q)ˣ) :
    star (χ (x : Z q)) = χ ((x : Z q)⁻¹) := by
  rw [MulChar.star_apply']
  rw [MulChar.inv_apply_eq_inv']
  simp
lemma ū {q : ℕ} [NeZero q]
    (x y : (Z q)ˣ) :
    (∑ χ : D q,
        star (χ (x : Z q)) * χ (y : Z q)) =
      if x = y then ((φ q) : ℂ) else 0 := by
  simp_rw [a1]
  simpa only [Units.val_inj] using
    (DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ)
      x.isUnit (y : Z q))
lemma b7 {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    (∑ χ : D q,
        star (ù a χ) * ù a χ) =
      ((φ q) : ℂ) * ∑ x, star (a x) * a x := by
  classical
  unfold ù
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [â]
  conv_lhs =>
    enter [2, y]
    rw [â]
  have b (χ : D q) (x y : (Z q)ˣ) :
      star (χ (x : Z q)) * star (a x) *
          (a y * χ (y : Z q)) =
        (star (a x) * a y) *
          (star (χ (x : Z q)) * χ (y : Z q)) := by
    ring
  simp_rw [b]
  simp_rw [← Ä]
  simp_rw [ū]
  simp [mul_ite]
  rw [← Å]
  ring
lemma a6 {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    (∑ χ : D q, ‖ù a χ‖ ^ 2) =
      (φ q : ℝ) * ∑ x, ‖a x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp_rw [← Î]
  push_cast
  simpa only [Χ, RCLike.star_def] using
    (b7 a)
lemma Ŭ {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    ∑ χ ∈ ë q, ‖ù a χ‖ ^ 2 ≤
      (φ q : ℝ) * ∑ x, ‖a x‖ ^ 2 := by
  calc
    _ ≤ ∑ χ : D q,
        ‖ù a χ‖ ^ 2 :=
      ay q _ (fun χ => Ρ ‖ù a χ‖)
    _ = _ := a6 a

lemma ō {q : ℕ} [NeZero q]
    (χ : D q) :
    (∑ x : Z q, star (χ x) * χ x) = ((φ q) : ℂ) := by
  calc
    _ = ∑ x : Z q, (star χ * χ) x := by
      simp only [MulChar.star_apply, MulChar.mul_apply]
    _ = ∑ x : Z q, (1 : D q) x := by
      rw [MulChar.star_eq_inv]
      simp
    _ = _ := by
      rw [MulChar.sum_one_eq_card_units]
      norm_cast
      convert ZMod.card_units_eq_totient q
lemma ak {q : ℕ} [NeZero q]
    (χ : D q) :
    (∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a)) =
      (q : ℂ) * ((φ q) : ℂ) := by
  calc
    _ = ∑ a : Z q,
        star (Ĝ (fun x => χ x) a) *
          Ĝ (fun x => χ x) a := by
      simp only [Ĝ, gaussSum, AddChar.mulShift_apply, mul_comm]
    _ = (q : ℂ) * ∑ x : Z q, star (χ x) * χ x :=
      bd (fun x => χ x)
    _ = _ := by rw [ō]
lemma Ŗ {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ) :
    (∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a)) =
      ((φ q) : ℂ) *
        (star (gaussSum χ Ε) * gaussSum χ Ε) := by
  simp_rw [gaussSum_mulShift_of_isPrimitive Ε c]
  simp_rw [star_mul]
  have b (a : Z q) :
      star (gaussSum χ Ε) * star (χ⁻¹ a) *
          (χ⁻¹ a * gaussSum χ Ε) =
        (star (χ⁻¹ a) * χ⁻¹ a) *
          (star (gaussSum χ Ε) * gaussSum χ Ε) := by
    ring
  simp_rw [b]
  rw [← Å]
  rw [ō (χ := χ⁻¹)]
lemma Ō {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ) :
    star (gaussSum χ Ε) * gaussSum χ Ε =
      (q : ℂ) := by
  have b : ((φ q) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  apply mul_left_cancel₀ b
  calc
    ((φ q) : ℂ) *
        (star (gaussSum χ Ε) * gaussSum χ Ε) =
      ∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a) :=
      (Ŗ c).symm
    _ = (q : ℂ) * ((φ q) : ℂ) := ak χ
    _ = ((φ q) : ℂ) * (q : ℂ) := by ring
lemma ż {q : ℕ} [NeZero q]
    {χ : D q} (a : IsPrimitive χ) :
    Complex.normSq (gaussSum χ Ε) = (q : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  rw [Χ]
  simpa only [RCLike.star_def] using Ō a
lemma ļ {q : ℕ} [NeZero q]
    {χ : D q} (a : IsPrimitive χ) :
    ‖gaussSum χ Ε‖ ^ 2 = (q : ℝ) := by
  rw [← Î]
  exact ż a

lemma be {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (k : ι → ι → ℝ) (hk : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ k i j)
    (d : ∀ i ∈ s, ∀ j ∈ s, k i j = k j i)
    {B : ℝ} (c : ∀ i ∈ s, ∑ j ∈ s, k i j ≤ B) (b : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j ≤
      B * ∑ i ∈ s, b i ^ 2 := by
  have a (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      2 * (b i * b j * k i j) ≤ b i ^ 2 * k i j + b j ^ 2 * k i j := by
    have g : 2 * (b i * b j) ≤ b i ^ 2 + b j ^ 2 := by
      nlinarith [Ρ (b i - b j)]
    nlinarith [ν g (hk i hi j hj)]
  have e (j : ι) (hj : j ∈ s) : ∑ i ∈ s, k i j ≤ B := by
    calc
      ∑ i ∈ s, k i j = ∑ i ∈ s, k j i := by
        apply Θ rfl
        intro i hi
        exact d i hi j hj
      _ ≤ B := c j hj
  have f :
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) ≤
        2 * (B * ∑ i ∈ s, b i ^ 2) := by
    calc
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) =
          ∑ i ∈ s, ∑ j ∈ s, 2 * (b i * b j * k i j) := by
        simp_rw [Ä]
      _ ≤ ∑ i ∈ s, ∑ j ∈ s,
          (b i ^ 2 * k i j + b j ^ 2 * k i j) := by
        exact Ξ fun i hi => Ξ fun j hj =>
          a i hi j hj
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ i ∈ s, ∑ j ∈ s, b j ^ 2 * k i j) := by
        simp_rw [È, Ä]
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ j ∈ s, b j ^ 2 * ∑ i ∈ s, k i j) := by
        congr 1
        rw [â]
        simp_rw [Ä]
      _ ≤ (∑ i ∈ s, b i ^ 2 * B) + (∑ j ∈ s, b j ^ 2 * B) := by
        apply add_le_add
        · exact Ξ fun i hi =>
            κ (c i hi) (Ρ (b i))
        · exact Ξ fun j hj =>
            κ (e j hj) (Ρ (b j))
      _ = 2 * (B * ∑ i ∈ s, b i ^ 2) := by
        simp_rw [← Å]
        ring
  linarith

lemma ŵ {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ → ι → ℂ) (b : ι → ℂ) :
    (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℝ) : ℂ) =
      ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
        ∑ r ∈ sr, conj (A r i) * A r j := by
  have a (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Î, Χ]
  rw [Ê]
  simp_rw [a]
  simp_rw [map_sum, map_mul, Å, Ä]
  rw [â]
  apply Θ rfl
  intro i hi
  rw [â]
  apply Θ rfl
  intro j hj
  apply Θ rfl
  intro r hr
  ring
lemma Ŷ {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ → ι → ℂ) (b : ι → ℂ)
    (k : ι → ι → ℝ)
    (hk : ∀ i ∈ si, ∀ j ∈ si, 0 ≤ k i j)
    (c : ∀ i ∈ si, ∀ j ∈ si, k i j = k j i)
    {B : ℝ} (e : ∀ i ∈ si, ∑ j ∈ si, k i j ≤ B)
    (d : ∀ i ∈ si, ∀ j ∈ si,
      ‖∑ r ∈ sr, conj (A r i) * A r j‖ ≤ k i j) :
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 ≤
      B * ∑ i ∈ si, ‖b i‖ ^ 2 := by
  let G : ℂ := ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
    ∑ r ∈ sr, conj (A r i) * A r j
  have a := ŵ sr si A b
  change ((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℂ) = G at a
  have f : ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := by
    calc
      ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 =
          (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℂ)).re :=
        (Complex.ofReal_re _).symm
      _ = G.re := congrArg Complex.re a
  calc
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := f
    _ ≤ ‖G‖ := Complex.re_le_norm G
    _ ≤ ∑ i ∈ si, ‖∑ j ∈ si, conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact ς _ _
    _ ≤ ∑ i ∈ si, ∑ j ∈ si, ‖conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact Ξ fun i hi => ς _ _
    _ = ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ *
          ‖∑ r ∈ sr, conj (A r i) * A r j‖ := by
      apply Θ rfl
      intro i hi
      apply Θ rfl
      intro j hj
      simp only [Ã, Ï]
    _ ≤ ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ * k i j := by
      exact Ξ fun i hi => Ξ fun j hj =>
        κ (d i hi j hj)
          (τ (Ο _) (Ο _))
    _ ≤ B * ∑ i ∈ si, ‖b i‖ ^ 2 :=
      be si k hk c e (fun i => ‖b i‖)
lemma Ű {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (e : α → β) (he : Function.Injective e)
    (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ a, g (e a) ≤ ∑ b, g b := by
  have c : univ.image e ⊆ (univ : Finset β) := by
    exact fun b hb => Finset.mem_univ b
  calc
    ∑ a, g (e a) = ∑ b ∈ univ.image e, g b :=
      (sum_image he.injOn).symm
    _ ≤ ∑ b, g b :=
      Φ c (by
        intro b hb d
        exact hg b)

lemma a7 {D : ℕ} (hD : 0 < D) {z : ℚ}
    (e : z.den ≤ D) (hz : Ne z 0) :
    (1 : ℝ) / (D : ℝ) ≤ |(z : ℝ)| := by
  have b : 1 ≤ z.num.natAbs :=
    Ô.2 (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hz))
  have f : (1 : ℝ) ≤ |(z.num : ℝ)| := by
    calc
      (1 : ℝ) ≤ (z.num.natAbs : ℝ) := by exact_mod_cast b
      _ = |(z.num : ℝ)| := by simp
  have d : 0 < (D : ℝ) := by exact_mod_cast hD
  have a : 0 < (z.den : ℝ) := by exact_mod_cast z.den_pos
  have c : (1 : ℝ) / (D : ℝ) ≤ 1 / (z.den : ℝ) := by
    gcongr
  calc
    (1 : ℝ) / (D : ℝ) ≤ 1 / (z.den : ℝ) := c
    _ ≤ |(z.num : ℝ)| / (z.den : ℝ) := by gcongr
    _ = |(z : ℝ)| := by
      rw [Rat.cast_def, abs_div, abs_of_pos a]
lemma az {Q : ℕ} (hQ : 0 < Q) {x y : ℚ}
    (hx : x.den ≤ Q) (hy : y.den ≤ Q) (c : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(x : ℝ) - (y : ℝ)| := by
  let z : ℚ := x - y
  have d : Ne z 0 := sub_ne_zero.2 c
  have b : z.den ≤ x.den * y.den :=
    Nat.le_of_dvd (Ñ x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
  have a : z.den ≤ Q ^ 2 := by
    calc
      z.den ≤ x.den * y.den := b
      _ ≤ Q * Q := Nat.mul_le_mul hx hy
      _ = Q ^ 2 := by ring
  simpa [z, Nat.cast_pow] using
    a7 (D := Q ^ 2) (Nat.pow_pos hQ) a d
def ĩ (x y : ℚ) : ℝ :=
  min |(x : ℝ) - (y : ℝ)| (1 - |(x : ℝ) - (y : ℝ)|)
lemma b0 {Q : ℕ} (hQ : 0 < Q) {x y : ℚ}
    (o : 0 ≤ x) (k : x < 1) (n : 0 ≤ y) (m : y < 1)
    (e : x.den ≤ Q) (c : y.den ≤ Q) (j : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ ĩ x y := by
  have f := az hQ e c j
  have a : |x - y| < (1 : ℚ) := by
    rw [abs_lt]
    constructor <;> linarith
  let w : ℚ := 1 - |x - y|
  have d : 0 < w := sub_pos.2 a
  have i : w.den ≤ Q ^ 2 := by
    have g : (x - y).den ≤ Q ^ 2 := by
      apply Nat.le_trans
      · exact Nat.le_of_dvd (Ñ x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
      · simpa [pow_two] using Nat.mul_le_mul e c
    simpa [w] using g
  have b : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(w : ℝ)| := by
    simpa only [Nat.cast_pow] using
      a7 (D := Q ^ 2) (Nat.pow_pos hQ) i d.ne'
  have h : |(w : ℝ)| = 1 - |(x : ℝ) - (y : ℝ)| := by
    rw [abs_of_pos]
    · simp [w]
    · exact_mod_cast d
  rw [ĩ, le_min_iff]
  exact And.intro f (h ▸ b)

def ø {q : ℕ} (a : (Z q)ˣ) : ℚ :=
  (a.1.val : ℚ) / (q : ℚ)
lemma ł {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    Nat.Coprime a.1.val q := by
  rw [← ZMod.isUnit_iff_coprime]
  simpa only [ZMod.natCast_zmod_val] using a.isUnit
lemma bf {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    (ø a).den = q := by
  have b : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have c : Nat.Coprime (a.1.val : ℤ).natAbs (q : ℤ).natAbs := by
    change Nat.Coprime a.1.val q
    exact ł a
  have d : ((ø a).den : ℤ) = (q : ℤ) := by
    simpa [ø] using Rat.den_div_eq_of_coprime b c
  exact Int.ofNat_inj.1 d
lemma a8 {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    (ø a).num = (a.1.val : ℤ) := by
  have b : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have c : Nat.Coprime (a.1.val : ℤ).natAbs (q : ℤ).natAbs := by
    change Nat.Coprime a.1.val q
    exact ł a
  simpa [ø] using Rat.num_div_eq_of_coprime b c
abbrev Ā (Q : ℕ) :=
  Sigma fun q : {q : ℕ // q ∈ Icc 1 Q} => (Z q.1)ˣ
def í {Q : ℕ} (i : Ā Q) : ℚ :=
  ø i.2
lemma Ő {Q : ℕ} (i : Ā Q) :
    (í i).den = i.1.1 := by
  let _ : NeZero i.1.1 := ⟨Ò (Ψ.1 i.1.2).1⟩
  exact bf i.2
lemma ĝ {Q : ℕ} (i : Ā Q) :
    0 ≤ í i := by
  unfold í ø
  positivity
lemma Ğ {Q : ℕ} (i : Ā Q) :
    í i < 1 := by
  let _ : NeZero i.1.1 := ⟨Ò (Ψ.1 i.1.2).1⟩
  unfold í ø
  rw [div_lt_one]
  · exact_mod_cast ZMod.val_lt i.2.val
  · exact_mod_cast NeZero.pos i.1.1
lemma ī (Q : ℕ) :
    Function.Injective (í (Q := Q)) := by
  intro x y g
  have e : 0 < x.1.1 := (Ψ.1 x.1.2).1
  have f : 0 < y.1.1 := (Ψ.1 y.1.2).1
  let _ : NeZero x.1.1 := ⟨e.ne'⟩
  let _ : NeZero y.1.1 := ⟨f.ne'⟩
  have i : x.1.1 = y.1.1 := by
    calc
      x.1.1 = (í x).den := (Ő x).symm
      _ = (í y).den := congrArg Rat.den g
      _ = y.1.1 := Ő y
  cases x with
  | mk q a =>
      cases y with
      | mk r b =>
          simp only at i
          have k : q = r := Subtype.ext i
          subst r
          have h : (a.1.val : ℤ) = (b.1.val : ℤ) := by
            calc
              (a.1.val : ℤ) = (ø a).num := (a8 a).symm
              _ = (ø b).num := congrArg Rat.num g
              _ = (b.1.val : ℤ) := a8 b
          have d : a.1.val = b.1.val := Int.ofNat_inj.1 h
          have c : a.val = b.val := ZMod.val_injective q.1 d
          have j : a = b := Units.ext c
          subst b
          rfl
lemma ű {Q : ℕ} (hQ : 0 < Q)
    {x y : Ā Q} (b : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ ĩ (í x) (í y) := by
  apply b0 hQ
  · exact ĝ x
  · exact Ğ x
  · exact ĝ y
  · exact Ğ y
  · rw [Ő]
    exact (Ψ.1 x.1.2).2
  · rw [Ő]
    exact (Ψ.1 y.1.2).2
  · intro a
    exact b (ī Q a)

def ì (x : ℝ) : ℂ :=
  circleMap 0 1 (2 * π * x)
@[simp]
lemma ŷ (x : ℝ) : ‖ì x‖ = 1 := by
  simp [ì]
@[simp]
lemma bp : ì 0 = 1 := by
  simp [ì, circleMap_zero]
lemma ē (x y : ℝ) :
    ì (x + y) = ì x * ì y := by
  simpa [ì, mul_add] using
    (circleMap_zero_mul 1 1 (2 * π * x) (2 * π * y)).symm
lemma š (n : ℕ) (x : ℝ) :
    ì ((n : ℝ) * x) = ì x ^ n := by
  rw [ì, ì, circleMap_zero, circleMap_zero]
  norm_num
  rw [← Complex.exp_nat_mul]
  congr 1
  ring
@[simp]
lemma bq : ì 1 = 1 := by
  simp [ì, circleMap_zero, Complex.exp_two_pi_mul_I]
@[simp]
lemma b8 (n : ℕ) : ì (n : ℝ) = 1 := by
  calc
    ì (n : ℝ) = ì ((n : ℝ) * 1) := by simp
    _ = ì 1 ^ n := š n 1
    _ = 1 := by simp
@[simp]
lemma į (x : ℝ) :
    conj (ì x) = ì (-x) := by
  rw [ì, ì, conj_circleMap_zero]
  congr 2
  ring
def ò (N : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ range N, ì ((j : ℝ) * x)
lemma bo (N : ℕ) (x : ℝ) :
    conj (ò N x) = ò N (-x) := by
  simp [ò, į]
lemma bg (N : ℕ) (x : ℝ) :
    ò N (1 - x) = conj (ò N x) := by
  rw [ò, ò]
  simp_rw [map_sum]
  apply Θ rfl
  intro j hj
  calc
    ì ((j : ℝ) * (1 - x)) =
        ì ((j : ℝ) + (-((j : ℝ) * x))) := by
      congr 1
      ring
    _ = ì (j : ℝ) * ì (-((j : ℝ) * x)) :=
      ē _ _
    _ = 1 * conj (ì ((j : ℝ) * x)) := by
      rw [b8, į]
    _ = conj (ì ((j : ℝ) * x)) := one_mul _
@[simp]
lemma Ž (N : ℕ) (x : ℝ) :
    ‖ò N (-x)‖ = ‖ò N x‖ := by
  rw [← bo]
  exact Ï _
@[simp]
lemma al (N : ℕ) (x : ℝ) :
    ‖ò N (1 - x)‖ = ‖ò N x‖ := by
  rw [bg]
  exact Ï _
@[simp]
lemma ž (N : ℕ) (x : ℝ) :
    ‖ò N |x|‖ = ‖ò N x‖ := by
  by_cases a : 0 ≤ x
  · rw [ψ a]
  · rw [abs_of_neg (lt_of_not_ge a), Ž]
def þ (x : ℝ) : ℝ := min |x| (1 - |x|)
lemma b9 {x : ℝ} (b : Ne x 0) (a : |x| < 1) :
    0 < þ x := by
  rw [þ, lt_min_iff]
  exact And.intro (abs_pos.2 b) (sub_pos.2 a)
def ā (N : ℕ) (x : ℝ) : ℝ :=
  (2 / (N : ℝ)) * ‖ò N x‖ ^ 2
@[simp]
lemma af (N : ℕ) (x : ℝ) :
    ā N (-x) = ā N x := by
  unfold ā
  rw [Ž]
lemma b1 (N : ℕ) (x : ℝ) :
    0 ≤ ā N x := by
  unfold ā
  positivity
@[simp]
lemma br (x : ℝ) : ā 0 x = 0 := by
  simp [ā]
lemma bh (N : ℕ) (x : ℝ) :
    ‖ò N x‖ ≤ N := by
  calc
    ‖ò N x‖ ≤ ∑ j ∈ range N, ‖ì ((j : ℝ) * x)‖ :=
      ς _ _
    _ = N := by simp
lemma am (N : ℕ) (x : ℝ) :
    ā N x ≤ 2 * N := by
  by_cases a : N = 0
  · simp [a]
  have c : (0 : ℝ) < N := by exact_mod_cast Á a
  have b : ‖ò N x‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
    exact Α (Ο _) (bh N x) 2
  calc
    ā N x ≤ (2 / (N : ℝ)) * (N : ℝ) ^ 2 := by
      exact κ b (by positivity)
    _ = 2 * N := by field_simp
lemma bi (N : ℕ) (x : ℝ) :
    ò N x = ∑ j ∈ range N, ì x ^ j := by
  apply Θ rfl
  intro j hj
  exact š j x
lemma au (N : ℕ) (x : ℝ) :
    ò N x * (ì x - 1) = ì x ^ N - 1 := by
  rw [bi]
  exact geom_sum_mul (ì x) N
lemma ś {x : ℝ}
    (f : 0 ≤ x) (hx : x ≤ 1 / 2) :
    4 * x ≤ ‖ì x - 1‖ := by
  have a : 0 ≤ π * x := τ pi_pos.le f
  have b : |π * x| ≤ π / 2 := by
    rw [ψ a]
    nlinarith [pi_pos]
  have c := Real.mul_abs_le_abs_sin b
  rw [ψ a] at c
  rw [ì, circleMap_zero]
  norm_num
  have d : (2 : ℂ) * π * x * Ì =
      Ì * ((2 * π * x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [d, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * π * x) / 2 = π * x by ring]
  rw [norm_eq_abs, abs_mul, ψ (by norm_num : (0 : ℝ) ≤ 2)]
  have e : 2 / π * (π * x) = 2 * x := by
    field_simp [pi_ne_zero]
  nlinarith [pi_pos]
lemma Ŧ {N : ℕ} {x : ℝ}
    (d : 0 < x) (hx : x ≤ 1 / 2) :
    ‖ò N x‖ ≤ 1 / (2 * x) := by
  have e := ś d.le hx
  have a := congrArg norm (au N x)
  rw [Ã] at a
  have b : ‖ì x ^ N - 1‖ ≤ 2 := by
    calc
      ‖ì x ^ N - 1‖ ≤
          ‖ì x ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [ŷ]
  have c : ‖ò N x‖ * ‖ì x - 1‖ ≤ 2 := by
    rw [a]
    exact b
  have g : ‖ò N x‖ * (4 * x) ≤ 2 := by
    calc
      ‖ò N x‖ * (4 * x) ≤
          ‖ò N x‖ * ‖ì x - 1‖ :=
        κ e (Ο _)
      _ ≤ 2 := c
  have f : ‖ò N x‖ * (2 * x) ≤ 1 := by
    nlinarith [Ο (ò N x)]
  exact (le_div_iff₀ (mul_pos (by norm_num) d)).2 f
lemma Ĵ {N : ℕ} {x : ℝ}
    (f : Ne x 0) (e : |x| < 1) :
    ‖ò N x‖ ≤ 1 / (2 * þ x) := by
  have d : 0 < |x| := abs_pos.2 f
  by_cases a : |x| ≤ 1 / 2
  · have b : min |x| (1 - |x|) = |x| := min_eq_left (by linarith)
    calc
      ‖ò N x‖ = ‖ò N |x|‖ := (ž N x).symm
      _ ≤ 1 / (2 * |x|) := Ŧ d a
      _ = 1 / (2 * þ x) := by rw [þ, b]
  · have a' : 1 - |x| ≤ 1 / 2 := by linarith
    have c : 0 < 1 - |x| := sub_pos.2 e
    have b : min |x| (1 - |x|) = 1 - |x| := min_eq_right (by linarith)
    calc
      ‖ò N x‖ = ‖ò N |x|‖ := (ž N x).symm
      _ = ‖ò N (1 - |x|)‖ := (al N |x|).symm
      _ ≤ 1 / (2 * (1 - |x|)) := Ŧ c a'
      _ = 1 / (2 * þ x) := by rw [þ, b]
lemma Ŝ {N : ℕ} (hN : 0 < N)
    {x : ℝ} (d : Ne x 0) (c : |x| < 1) :
    ā N x ≤ 1 / (2 * (N : ℝ) * þ x ^ 2) := by
  have a := b9 d c
  have b := Ĵ (N := N) d c
  have e : ‖ò N x‖ ^ 2 ≤ (1 / (2 * þ x)) ^ 2 :=
    Α (Ο _) b 2
  unfold ā
  calc
    2 / (N : ℝ) * ‖ò N x‖ ^ 2 ≤
        2 / (N : ℝ) * (1 / (2 * þ x)) ^ 2 := by
      exact κ e (by positivity)
    _ = 1 / (2 * (N : ℝ) * þ x ^ 2) := by
      field_simp [Ò hN, ne_of_gt a]
lemma Ţ (x y : ℚ) :
    þ ((x : ℝ) - (y : ℝ)) = ĩ x y := rfl
lemma ag {N : ℕ} (hN : 0 < N)
    {x y : ℚ} (e : 0 ≤ x) (b : x < 1)
    (d : 0 ≤ y) (c : y < 1) (h : Ne x y) :
    ā N ((x : ℝ) - (y : ℝ)) ≤
      1 / (2 * (N : ℝ) * ĩ x y ^ 2) := by
  have e' : (0 : ℝ) ≤ x := by exact_mod_cast e
  have b' : (x : ℝ) < 1 := by exact_mod_cast b
  have d' : (0 : ℝ) ≤ y := by exact_mod_cast d
  have c' : (y : ℝ) < 1 := by exact_mod_cast c
  have a : Ne (x : ℝ) (y : ℝ) := by exact_mod_cast h
  have g : Ne ((x : ℝ) - (y : ℝ)) 0 := sub_ne_zero.2 a
  have f : |(x : ℝ) - (y : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  simpa [Ţ] using
    Ŝ hN g f

def õ (Q : ℕ) : Finset (Ā Q) :=
  (Icc 1 Q).attach.sigma fun q => by
    let : Fintype (Z q.1)ˣ := Fintype.ofFinite _
    exact univ
@[simp]
lemma bj {Q : ℕ} (x : Ā Q) : x ∈ õ Q := by
  rcases x with ⟨q, a⟩; simp [õ]

lemma bk {α : Type*} [DecidableEq α] {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ) (S : Finset α) (d f : α → ℝ)
    (hd : ∀ y ∈ S, 0 ≤ d y)
    (t : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → δ ≤ |d y - d z|)
    (w : ∀ y ∈ S, f y ≤ 2 * N)
    (x : ∀ y ∈ S, 0 < d y → f y ≤ 1 / (2 * N * (d y) ^ 2)) :
    ∑ y ∈ S, f y ≤ 2 * N + 3 / δ := by
  let a (y : α) : ℕ := ⌊d y / δ⌋₊
  have p : Set.InjOn a S := by
    intro y hy z hz e
    by_contra hne
    have ø := Nat.floor_le (div_nonneg (hd y hy) hδ.le)
    have ö := Ø (d y / δ)
    have ù := Nat.floor_le (div_nonneg (hd z hz) hδ.le)
    have ú := Ø (d z / δ)
    have î : |d y / δ - d z / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith [show (a y : ℝ) = (a z : ℝ) by exact_mod_cast e]
    have q : δ / δ ≤ |d y - d z| / δ := Δ (t y hy z hz hne) hδ.le
    rw [div_self hδ.ne', ← abs_of_pos hδ, ← abs_div, sub_div] at q
    linarith
  let m : ℕ := ⌊1 / ((N : ℝ) * δ)⌋₊ + 1
  let M : ℕ := (S.image a).sup id + 1
  let g (k : ℕ) : ℝ := if k < m then 2 * N else 1 / (2 * N * ((k : ℝ) * δ) ^ 2)
  have í : (0 : ℝ) < N := by exact_mod_cast hN
  have ë : ∀ y ∈ S, f y ≤ g (a y) := by
    intro y hy
    dsimp [g]
    split_ifs with o
    · exact w y hy
    · have n : 1 ≤ a y := by omega
      have v : (a y : ℝ) * δ ≤ d y := (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg (hd y hy) hδ.le))
      have c : 0 < (a y : ℝ) * δ := by positivity
      exact (x y hy (c.trans_le v)).trans (by gcongr)
  have ì : ∑ y ∈ S, f y ≤ ∑ k ∈ range (max m M), g k := by
    calc ∑ y ∈ S, f y ≤ ∑ y ∈ S, g (a y) := Ξ ë
      _ = ∑ k ∈ S.image a, g k := (sum_image fun y hy z hz h => p hy hz h).symm
      _ ≤ ∑ k ∈ range (max m M), g k := by
        refine Φ (fun k hk => υ.2 ?_) (fun k _ _ => by dsimp [g]; split_ifs <;> positivity)
        have ð : k ≤ (S.image a).sup id := le_sup (f := id) hk
        omega
  have u : ∑ k ∈ range (max m M), g k = (∑ k ∈ range m, g k) + ∑ k ∈ Ico m (max m M), g k := by
    rw [← sum_range_add_sum_Ico _ (le_max_left m M)]
  have ò : ∑ k ∈ range m, g k ≤ 2 * N + 2 / δ := by
    have e : ∑ k ∈ range m, g k = (m : ℝ) * (2 * N) := by
      calc _ = ∑ _k ∈ range m, (2 * (N : ℝ)) := Θ rfl fun k hk => by simp [g, υ.1 hk]
        _ = _ := by simp
    rw [e]
    have s : ((m - 1 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) * δ) := Nat.floor_le (by positivity)
    have ï' : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by dsimp [m]; push_cast; ring
    rw [ï', add_mul, one_mul]
    have : ((m - 1 : ℕ) : ℝ) * (2 * N) ≤ 2 / δ := by
      calc _ ≤ (1 / ((N : ℝ) * δ)) * (2 * N) := ν s (by positivity)
        _ = 2 / δ := by field_simp
    linarith
  have j : ∀ b, m ≤ b → ∑ k ∈ Ico m b, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 1 / (m : ℝ) - 1 / (b : ℝ) := by
    intro b hb; induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih => rw [sum_Ico_succ_top hb, ih]; push_cast; ring
  have ô : ∑ k ∈ Ico m (max m M), g k ≤ 1 / δ := by
    calc ∑ k ∈ Ico m (max m M), g k
        ≤ ∑ k ∈ Ico m (max m M), (1 / ((N : ℝ) * δ ^ 2)) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
          refine Ξ fun k hk => ?_
          have ó : m ≤ k := (mem_Ico.1 hk).1
          have n : 1 ≤ k := by omega
          have ñ : (1 : ℝ) ≤ k := by exact_mod_cast n
          have õ : (0 : ℝ) < k := by linarith
          dsimp [g]; rw [if_neg (by omega)]
          have r : 1 / (2 * (k : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
            rw [show 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) by field_simp; ring]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          calc 1 / (2 * (N : ℝ) * ((k : ℝ) * δ) ^ 2) = (1 / ((N : ℝ) * δ ^ 2)) * (1 / (2 * (k : ℝ) ^ 2)) := by field_simp
            _ ≤ _ := κ r (by positivity)
      _ = (1 / ((N : ℝ) * δ ^ 2)) * (1 / (m : ℝ) - 1 / ((max m M : ℕ) : ℝ)) := by
          rw [← Ä, j _ (le_max_left m M)]
      _ ≤ (1 / ((N : ℝ) * δ ^ 2)) * (1 / (m : ℝ)) :=
          κ (sub_le_self _ (by positivity)) (by positivity)
      _ ≤ (1 / ((N : ℝ) * δ ^ 2)) * ((N : ℝ) * δ) := by
          refine κ ?_ (by positivity)
          have o : 1 / ((N : ℝ) * δ) < (m : ℝ) := by
            have := Ø (1 / ((N : ℝ) * δ)); dsimp [m]; push_cast; linarith
          have i : (0 : ℝ) < m := by positivity
          rw [div_le_iff₀ i]; have := (div_lt_iff₀ (show (0 : ℝ) < (N : ℝ) * δ by positivity)).1 o; linarith
      _ = 1 / δ := by field_simp
  linarith [show 2 / δ + 1 / δ = 3 / δ by ring]

lemma bl {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N) (x : Ā Q) :
    ∑ y ∈ õ Q, ā N ((í x : ℝ) - (í y : ℝ)) ≤
      18 * ((N : ℝ) + (Q : ℝ) ^ 2) := by
  let f (y : Ā Q) : ℝ := ā N ((í x : ℝ) - (í y : ℝ))
  let δ : ℝ := 1 / (Q : ℝ) ^ 2
  have j : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hδ : 0 < δ := by positivity
  have a : ∀ (S : Finset (Ā Q)) (s c : ℝ), (s = 1 ∨ s = -1) →
      (∀ y ∈ S, y ≠ x ∧ þ ((í x : ℝ) - (í y : ℝ)) = s * (í y : ℝ) + c) →
      ∑ y ∈ S, f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 := by
    intro S s c hs hS
    have g := bk hN hδ S (fun y => s * (í y : ℝ) + c) f
      (fun y hy => by rw [← (hS y hy).2]; exact le_min (abs_nonneg _) (by
        have o : (0 : ℝ) ≤ í x := by exact_mod_cast ĝ x
        have n : (í x : ℝ) < 1 := by exact_mod_cast Ğ x
        have r : (0 : ℝ) ≤ í y := by exact_mod_cast ĝ y
        have q : (í y : ℝ) < 1 := by exact_mod_cast Ğ y
        rw [sub_nonneg, abs_le]; constructor <;> linarith))
      (fun y hy z hz e => by
        have i : |s * (í y : ℝ) + c - (s * (í z : ℝ) + c)| = |(í y : ℝ) - (í z : ℝ)| := by
          rcases hs with rfl | rfl
          · simp
          · rw [show (-1 : ℝ) * (í y : ℝ) + c - ((-1 : ℝ) * (í z : ℝ) + c) =
              -((í y : ℝ) - (í z : ℝ)) by ring, abs_neg]
        rw [i]
        exact (ű hQ e).trans (min_le_left _ _))
      (fun y _ => am N _)
      (fun y hy _ => by
        rw [← (hS y hy).2, Ţ]
        exact ag hN (ĝ x) (Ğ x)
          (ĝ y) (Ğ y) (fun h => (hS y hy).1 (ī Q h).symm))
    simpa [δ] using g
  let E := (õ Q).erase x
  have m := (sum_filter_add_sum_filter_not E (fun y => (í x : ℝ) < (í y : ℝ)) f).symm
  have t := (sum_filter_add_sum_filter_not (E.filter fun y => (í x : ℝ) < (í y : ℝ))
    (fun y => (í y : ℝ) - (í x : ℝ) ≤ 1 / 2) f).symm
  have p := (sum_filter_add_sum_filter_not (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ))
    (fun y => (í x : ℝ) - (í y : ℝ) ≤ 1 / 2) f).symm
  have i : ∑ y ∈ (E.filter fun y => (í x : ℝ) < (í y : ℝ)).filter
      (fun y => (í y : ℝ) - (í x : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ 1 (-(í x : ℝ)) (Or.inl rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_neg (by linarith), min_eq_left (by linarith)]; ring
  have w : ∑ y ∈ (E.filter fun y => (í x : ℝ) < (í y : ℝ)).filter
      (fun y => ¬ (í y : ℝ) - (í x : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ (-1) (1 + (í x : ℝ)) (Or.inr rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
  have v : ∑ y ∈ (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ)).filter
      (fun y => (í x : ℝ) - (í y : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ (-1) (í x : ℝ) (Or.inr rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      have d : (í x : ℝ) ≠ (í y : ℝ) := fun h => hy.1.1.1 (ī Q (by exact_mod_cast h)).symm
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_pos (by linarith [lt_of_le_of_ne (not_lt.1 hy.1.2) d.symm]), min_eq_left (by linarith)]; ring
  have u : ∑ y ∈ (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ)).filter
      (fun y => ¬ (í x : ℝ) - (í y : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ 1 (1 - (í x : ℝ)) (Or.inl rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      have d : (í x : ℝ) ≠ (í y : ℝ) := fun h => hy.1.1.1 (ī Q (by exact_mod_cast h)).symm
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_pos (by linarith [lt_of_le_of_ne (not_lt.1 hy.1.2) d.symm]), min_eq_right (by linarith)]; ring
  have k : f x ≤ 2 * N := by simpa [f] using am N 0
  have b := sum_erase_add (õ Q) f (bj x)
  change (∑ y ∈ E, f y) + f x = ∑ y ∈ õ Q, f y at b
  linarith [show (0 : ℝ) ≤ N by positivity, show (0 : ℝ) ≤ (Q : ℝ) ^ 2 by positivity]

def Ą {ι : Type*} (L : ℕ) (x : ι → ℝ)
    (r : Fin L × Fin L) (i : ι) : ℂ :=
  ì ((r.1 : ℕ) * x i) * ì (-((r.2 : ℕ) * x i))
lemma ba {ι : Type*} (L : ℕ) (x : ι → ℝ) (i j : ι) :
    ∑ r : Fin L × Fin L,
        conj (Ą L x r i) * Ą L x r j =
      ò L (x j - x i) * conj (ò L (x j - x i)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Ą, map_mul, į]
  simp only [neg_neg]
  have b (u v : Fin L) :
      (ì (-((u : ℕ) * x i)) * ì ((v : ℕ) * x i)) *
          (ì ((u : ℕ) * x j) * ì (-((v : ℕ) * x j))) =
        ì ((u : ℕ) * (x j - x i)) *
          ì (-((v : ℕ) * (x j - x i))) := by
    calc
      (ì (-((u : ℕ) * x i)) * ì ((v : ℕ) * x i)) *
          (ì ((u : ℕ) * x j) * ì (-((v : ℕ) * x j))) =
        ì (-((u : ℕ) * x i) + (v : ℕ) * x i) *
          ì ((u : ℕ) * x j + (-((v : ℕ) * x j))) := by
            rw [ē, ē]
      _ = ì
          ((-((u : ℕ) * x i) + (v : ℕ) * x i) +
            ((u : ℕ) * x j + (-((v : ℕ) * x j)))) :=
        (ē _ _).symm
      _ = ì
          ((u : ℕ) * (x j - x i) + (-((v : ℕ) * (x j - x i)))) := by
        congr 1
        ring
      _ = ì ((u : ℕ) * (x j - x i)) *
          ì (-((v : ℕ) * (x j - x i))) := ē _ _
  simp_rw [b]
  simp_rw [← Ä]
  rw [← Å]
  have a : (∑ u : Fin L, ì ((u : ℕ) * (x j - x i))) =
      ò L (x j - x i) := by
    rw [ò]
    exact (sum_range (fun u => ì ((u : ℝ) * (x j - x i)))).symm
  have c : (∑ v : Fin L, ì (-((v : ℕ) * (x j - x i)))) =
      conj (ò L (x j - x i)) := by
    calc
      (∑ v : Fin L, ì (-((v : ℕ) * (x j - x i)))) =
          ∑ v : Fin L, conj (ì ((v : ℕ) * (x j - x i))) := by
        apply Θ rfl
        intro v hv
        rw [į]
      _ = conj (∑ v : Fin L, ì ((v : ℕ) * (x j - x i))) := by
        rw [map_sum]
      _ = conj (ò L (x j - x i)) := by rw [a]
  rw [a, c]
lemma ah {ι : Type*} {N : ℕ} (hN : 0 < N)
    (x : ι → ℝ) (i j : ι) :
    ‖∑ r : Fin (2 * N) × Fin (2 * N),
        conj (Ą (2 * N) x r i) *
          Ą (2 * N) x r j‖ =
      (N : ℝ) * ā (2 * N) (x j - x i) := by
  rw [ba, Ã, Ï]
  unfold ā
  have a : Ne (N : ℝ) 0 := by exact_mod_cast Ò hN
  push_cast
  field_simp [a]
lemma a9 {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (b : Ā Q → ℂ) :
    ∑ r ∈ (univ : Finset (Fin (2 * N) × Fin (2 * N))),
        ‖∑ i ∈ õ Q,
          Ą (2 * N)
            (fun y => (í y : ℝ)) r i * b i‖ ^ 2 ≤
      ((N : ℝ) * 18 * ((2 * N : ℕ) + (Q : ℝ) ^ 2)) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by
  let a : Ā Q → ℝ := fun y => (í y : ℝ)
  let k : Ā Q → Ā Q → ℝ := fun i j =>
    (N : ℝ) * ā (2 * N) (a j - a i)
  apply Ŷ
    (univ : Finset (Fin (2 * N) × Fin (2 * N)))
    (õ Q) (Ą (2 * N) a) b k
  · intro i hi j hj
    dsimp [k]
    exact τ (Nat.cast_nonneg N) (b1 _ _)
  · intro i hi j hj
    dsimp [k, a]
    congr 1
    rw [show (í j : ℝ) - (í i : ℝ) =
      -((í i : ℝ) - (í j : ℝ)) by ring, af]
  · intro i hi
    have c := bl hQ
      (Ñ (by norm_num : 0 < 2) hN) i
    dsimp [k, a]
    calc
      ∑ j ∈ õ Q, (N : ℝ) *
          ā (2 * N) ((í j : ℝ) - (í i : ℝ)) =
        (N : ℝ) * ∑ j ∈ õ Q,
          ā (2 * N) ((í j : ℝ) - (í i : ℝ)) := by
            rw [Ä]
      _ = (N : ℝ) * ∑ j ∈ õ Q,
          ā (2 * N) ((í i : ℝ) - (í j : ℝ)) := by
        congr 1
        apply Θ rfl
        intro j hj
        rw [show (í j : ℝ) - (í i : ℝ) =
          -((í i : ℝ) - (í j : ℝ)) by ring, af]
      _ ≤ (N : ℝ) *
          (18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2)) := by
        gcongr
      _ = (N : ℝ) * 18 * ((2 * N : ℕ) + (Q : ℝ) ^ 2) := by ring
  · intro i hi j hj
    simpa using (ah hN a i j).le
def Č {Q : ℕ} (b : Ā Q → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ õ Q,
    ì ((n : ℝ) * (í i : ℝ)) * b i
def ė (N : ℕ) :
    Fin N × Fin N → Fin (2 * N) × Fin (2 * N) := fun p =>
  (⟨p.1.1 + p.2.1, by omega⟩, ⟨p.2.1, by omega⟩)
lemma ŝ (N : ℕ) :
    Function.Injective (ė N) := by
  intro p q b
  have a : p.2.1 = q.2.1 := congrArg (fun z => z.2.1) b
  have c : p.1.1 + p.2.1 = q.1.1 + q.2.1 :=
    congrArg (fun z => z.1.1) b
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Fin.ext
    exact a
lemma Ų {Q N : ℕ}
    (b : Ā Q → ℂ) (p : Fin N × Fin N) :
    ∑ i ∈ õ Q,
        Ą (2 * N) (fun y => (í y : ℝ))
          (ė N p) i * b i =
      Č b p.1.1 := by
  apply Θ rfl
  intro i hi
  dsimp [Ą, ė, Č]
  congr 1
  rw [← ē]
  congr 1
  push_cast
  ring
lemma Ş {Q N : ℕ}
    (b : Ā Q → ℂ) :
    (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      ∑ r : Fin (2 * N) × Fin (2 * N),
        ‖∑ i ∈ õ Q,
          Ą (2 * N) (fun y => (í y : ℝ)) r i * b i‖ ^ 2 := by
  let g : (Fin (2 * N) × Fin (2 * N)) → ℝ := fun r =>
    ‖∑ i ∈ õ Q,
      Ą (2 * N) (fun y => (í y : ℝ)) r i * b i‖ ^ 2
  have a := ŝ N
  have c := Ű (ė N) a g
    (fun r => Ρ _)
  have d : ∑ p : Fin N × Fin N, g (ė N p) =
      (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [g, Ų]
    simp only [sum_const, card_univ, Fintype.card_fin, ê]
    rw [Ä]
  rw [← d]
  exact c
lemma bm {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (b : Ā Q → ℂ) :
    ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by
  have c := Ş (N := N) b
  have a := a9 hQ hN b
  have h : (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      (N : ℝ) *
        (18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
          ∑ i ∈ õ Q, ‖b i‖ ^ 2) := by
    exact c.trans (by simpa [mul_assoc] using a)
  have d : (0 : ℝ) < N := by exact_mod_cast hN
  have f : ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 :=
    (mul_le_mul_iff_of_pos_left d).1 h
  apply f.trans
  have g : 0 ≤ ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by positivity
  have e : 18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) := by
    push_cast
    nlinarith [Ρ (Q : ℝ)]
  exact ν e g
def Ă {Q : ℕ} (a : ℕ → ℂ) (N : ℕ)
    (i : Ā Q) : ℂ :=
  ∑ n ∈ range N,
    a n * ì ((n : ℝ) * (í i : ℝ))
lemma an {Q N : ℕ} (a : ℕ → ℂ) :
    (((∑ i ∈ õ Q, ‖Ă a N i‖ ^ 2 : ℝ) : ℝ) :
        ℂ) =
      ∑ n ∈ range N, a n *
        Č (Q := Q)
          (fun i : Ā Q => conj (Ă (Q := Q) a N i)) n := by
  have b (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Î, Χ]
  rw [Ê]
  simp_rw [b, Ă, Ä]
  rw [â]
  simp_rw [Č, Ä]
  apply Θ rfl
  intro n hn
  apply Θ rfl
  intro i hi
  ring
lemma b2 {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (a : ℕ → ℂ) :
    ∑ i ∈ õ Q, ‖Ă a N i‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  let S : Ā Q → ℂ := fun i => Ă a N i
  let E : ℝ := ∑ i ∈ õ Q, ‖S i‖ ^ 2
  let c : ℝ := ∑ n ∈ range N, ‖a n‖ ^ 2
  let b : Ā Q → ℂ := fun i => conj (S i)
  let T : ℕ → ℂ := fun n => Č b n
  let B : ℝ := 36 * ((N : ℝ) + (Q : ℝ) ^ 2)
  have e : 0 ≤ E := by dsimp [E]; positivity
  have k := an (Q := Q) (N := N) a
  change (E : ℂ) = ∑ n ∈ range N, a n * T n at k
  have h : E = ‖∑ n ∈ range N, a n * T n‖ := by
    calc
      E = ‖(E : ℂ)‖ := by simp [ψ e]
      _ = ‖∑ n ∈ range N, a n * T n‖ := congrArg norm k
  have o : E ≤ ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
    calc
      E = ‖∑ n ∈ range N, a n * T n‖ := h
      _ ≤ ∑ n ∈ range N, ‖a n * T n‖ := ς _ _
      _ = ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
        apply Θ rfl
        intro n hn
        rw [Ã]
  have r : E ^ 2 ≤ (∑ n ∈ range N, ‖a n‖ * ‖T n‖) ^ 2 :=
    Α e o 2
  have s := Finset.sum_mul_sq_le_sq_mul_sq (range N)
    (fun n => ‖a n‖) (fun n => ‖T n‖)
  have p : E ^ 2 ≤ c * ∑ n ∈ range N, ‖T n‖ ^ 2 := by
    exact r.trans (by simpa [c] using s)
  have d := bm hQ hN b
  have j : ∑ n ∈ range N, ‖T n‖ ^ 2 ≤ B * E := by
    rw [sum_range]
    simpa [T, B, b, E] using d
  have f : 0 ≤ c := by dsimp [c]; positivity
  have t : E ^ 2 ≤ c * (B * E) :=
    p.trans (κ j f)
  by_cases m : E = 0
  · change E ≤ B * c
    rw [m]
    dsimp [B, c]
    positivity
  · have g : 0 < E := lt_of_le_of_ne e (Ne.symm m)
    have q : E ≤ c * B := by
      apply (mul_le_mul_iff_of_pos_right g).1
      nlinarith [t]
    change E ≤ B * c
    nlinarith

lemma ŧ {q : ℕ} [NeZero q]
    (n : ℤ) (u : (Z q)ˣ) :
    ì ((n : ℝ) * (ø u : ℝ)) =
      Ε ((n : Z q) * (u : Z q)) := by
  rw [show (n : Z q) * (u : Z q) =
    (n * u.1.val : ℤ) by norm_num]
  rw [ZMod.stdAddChar_coe]
  rw [ì, circleMap_zero]
  unfold ø
  push_cast
  field_simp [NeZero.ne q]
lemma a2 {q : ℕ} [NeZero q]
    (χ : D q) (f : Z q → ℂ) :
    ∑ u : (Z q)ˣ, χ (u : Z q) * f u =
      ∑ x : Z q, χ x * f x := by
  classical
  let s : Finset (Z q) := univ.filter IsUnit
  have c : (∑ u : (Z q)ˣ, χ (u : Z q) * f u) =
      ∑ x ∈ s, χ x * f x := by
    apply sum_bij (s := (univ : Finset (Z q)ˣ))
      (t := s) (fun u hu => (u : Z q))
    · intro u hu
      simp [s, u.isUnit]
    · intro u hu v hv e
      exact Units.ext e
    · intro x hx
      have a : IsUnit x := by simpa [s] using hx
      exact ⟨a.unit, Finset.mem_univ _, a.unit_spec⟩
    · intro u hu
      rfl
  rw [c]
  apply sum_subset (filter_subset _ _)
  intro x g d
  have b : ¬IsUnit x := by simpa [s] using d
  rw [MulChar.map_nonunit χ b, zero_mul]
def î (a : ℤ → ℂ) (M : ℤ) (N q : ℕ)
    [NeZero q] (u : (Z q)ˣ) : ℂ :=
  ∑ n ∈ Ioc M (M + (N : ℤ)),
    a n * Ε ((n : Z q) * (u : Z q))
lemma ĵ {q : ℕ} [NeZero q]
    {χ : D q} (d : IsPrimitive χ)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    gaussSum χ⁻¹ Ε * ô a M N q χ =
      ù (î a M N q) χ⁻¹ := by
  classical
  have b : IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact d
  have c (n : ℤ) :
      ∑ u : (Z q)ˣ,
          χ⁻¹ (u : Z q) *
            Ε ((n : Z q) * (u : Z q)) =
        χ (n : Z q) * gaussSum χ⁻¹ Ε := by
    calc
      _ = ∑ x : Z q,
          χ⁻¹ x * Ε ((n : Z q) * x) :=
        a2 χ⁻¹ _
      _ = gaussSum χ⁻¹ (Ε.mulShift (n : Z q)) := by
        simp only [gaussSum, AddChar.mulShift_apply]
      _ = _ := by
        simpa using
          (gaussSum_mulShift_of_isPrimitive Ε b (n : Z q))
  unfold ô ù î
  rw [Ä]
  simp_rw [Å]
  rw [â]
  apply Θ rfl
  intro n hn
  calc
    gaussSum χ⁻¹ Ε * (a n * χ (n : Z q)) =
        a n * (χ (n : Z q) * gaussSum χ⁻¹ Ε) := by ring
    _ = a n * ∑ u : (Z q)ˣ,
        χ⁻¹ (u : Z q) * Ε ((n : Z q) * (u : Z q)) := by
      rw [c n]
    _ = ∑ u : (Z q)ˣ,
        a n * (χ⁻¹ (u : Z q) *
          Ε ((n : Z q) * (u : Z q))) := by
      rw [Ä]
    _ = ∑ u : (Z q)ˣ,
        a n * Ε ((n : Z q) * (u : Z q)) *
          χ⁻¹ (u : Z q) := by
      apply Θ rfl
      intro u hu
      ring
lemma ŗ {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (q : ℝ) * ‖ô a M N q χ‖ ^ 2 =
      ‖ù (î a M N q) χ⁻¹‖ ^ 2 := by
  have b : IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact c
  calc
    (q : ℝ) * ‖ô a M N q χ‖ ^ 2 =
        ‖gaussSum χ⁻¹ Ε‖ ^ 2 *
          ‖ô a M N q χ‖ ^ 2 := by
      rw [ļ b]
    _ = ‖gaussSum χ⁻¹ Ε * ô a M N q χ‖ ^ 2 := by
      rw [Ã]
      ring
    _ = _ := by
      rw [ĵ c a M N]
lemma bb (q : ℕ) (f : D q → ℝ) :
    ∑ χ ∈ ë q, f χ⁻¹ =
      ∑ χ ∈ ë q, f χ := by
  classical
  apply sum_bij (s := ë q) (t := ë q)
    (fun χ hchi => χ⁻¹)
  · intro χ hchi
    have a : IsPrimitive χ := by
      simpa [ë] using hchi
    have b : IsPrimitive χ⁻¹ := by
      rw [isPrimitive_def, conductor_inv]
      exact a
    simpa [ë] using b
  · intro χ hchi c d heq
    simpa only [inv_inv] using congrArg Inv.inv heq
  · intro c d
    refine ⟨c⁻¹, ?_, ?_⟩
    · have a : IsPrimitive c := by
        simpa [ë] using d
      have b : IsPrimitive c⁻¹ := by
        rw [isPrimitive_def, conductor_inv]
        exact a
      simpa [ë] using b
    · simp
  · intro χ hchi
    rfl
lemma ĺ {q : ℕ} [NeZero q]
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ((q : ℝ) / (φ q : ℝ)) *
        ∑ χ ∈ ë q,
          ‖ô a M N q χ‖ ^ 2 ≤
      ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2 := by
  classical
  let b : (Z q)ˣ → ℂ := î a M N q
  let S : ℝ := ∑ χ ∈ ë q,
    ‖ô a M N q χ‖ ^ 2
  let E : ℝ := ∑ u : (Z q)ˣ, ‖b u‖ ^ 2
  have e : (q : ℝ) * S =
      ∑ χ ∈ ë q, ‖ù b χ⁻¹‖ ^ 2 := by
    dsimp [S]
    rw [Ä]
    apply Θ rfl
    intro χ hchi
    have c : IsPrimitive χ := by
      simpa [ë] using hchi
    exact ŗ c a M N
  have h :
      (∑ χ ∈ ë q, ‖ù b χ⁻¹‖ ^ 2) =
        ∑ χ ∈ ë q, ‖ù b χ‖ ^ 2 := by
    exact bb q (fun χ => ‖ù b χ‖ ^ 2)
  have d :
      ∑ χ ∈ ë q, ‖ù b χ‖ ^ 2 ≤
        (φ q : ℝ) * E := by
    simpa [E] using Ŭ b
  have f : (q : ℝ) * S ≤ (φ q : ℝ) * E := by
    rw [e, h]
    exact d
  have g : 0 < (φ q : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  change ((q : ℝ) / (φ q : ℝ)) * S ≤ E
  calc
    ((q : ℝ) / (φ q : ℝ)) * S =
        ((q : ℝ) * S) / (φ q : ℝ) := by ring
    _ ≤ ((φ q : ℝ) * E) / (φ q : ℝ) := by
      exact (div_le_div_iff_of_pos_right g).2 f
    _ = E := by field_simp
lemma Ŏ {R : Type*} [AddCommMonoid R]
    (f : ℤ → R) (M : ℤ) (N : ℕ) :
    ∑ n ∈ Ioc M (M + (N : ℤ)), f n =
      ∑ k ∈ range N, f (M + (k : ℤ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have a : M ≤ M + (N : ℤ) := by omega
      rw [Nat.cast_succ]
      rw [← add_assoc]
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one a]
      rw [sum_insert]
      · rw [Finset.sum_range_succ, ih]
        simp [add_comm, add_assoc]
      · simp
def ÿ (a : ℤ → ℂ) (M : ℤ) (k : ℕ) : ℂ :=
  a (M + (k : ℤ) + 1)
lemma Ī
    {Q q : ℕ} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (u : (Z q)ˣ) :
    î a M N q u =
      ì (((M + 1 : ℤ) : ℝ) * (ø u : ℝ)) *
        Ă (ÿ a M) N ⟨⟨q, hq⟩, u⟩ := by
  rw [î, Ŏ]
  unfold Ă ÿ í
  rw [Ä]
  apply Θ rfl
  intro k hk
  rw [← ŧ (M + (k : ℤ) + 1) u]
  rw [show (((M + (k : ℤ) + 1 : ℤ) : ℝ) * (ø u : ℝ)) =
      (((M + 1 : ℤ) : ℝ) * (ø u : ℝ)) +
        ((k : ℝ) * (ø u : ℝ)) by
    push_cast
    ring]
  rw [ē]
  ring
lemma Ē
    {Q q : ℕ} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (u : (Z q)ˣ) :
    ‖î a M N q u‖ =
      ‖Ă (ÿ a M) N ⟨⟨q, hq⟩, u⟩‖ := by
  rw [Ī hq a M N u]
  rw [Ã, ŷ, one_mul]
lemma Ũ {Q : ℕ} (f : Ā Q → ℝ) :
    ∑ i ∈ õ Q, f i =
      ∑ q ∈ (Icc 1 Q).attach, ∑ u : (Z q.1)ˣ, f ⟨q, u⟩ := by
  unfold õ
  rw [sum_sigma]
def đ (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) : ℝ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2
lemma ŏ {q : ℕ} [NeZero q]
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    đ a M N q =
      ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2 := by
  simp [đ, NeZero.ne q]
lemma Ļ
    (Q : ℕ) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ q ∈ Icc 1 Q, đ a M N q =
      ∑ i ∈ õ Q,
        ‖Ă (ÿ a M) N i‖ ^ 2 := by
  rw [Ũ]
  rw [← Finset.sum_attach (Icc 1 Q) (đ a M N)]
  apply Θ rfl
  intro q b
  let _ : NeZero q.1 := ⟨Ò (Ψ.1 q.2).1⟩
  rw [ŏ]
  apply Θ rfl
  intro u hu
  rw [Ē q.2 a M N u]
lemma ai (M : ℤ) (N Q : ℕ) (a : ℤ → ℂ)
    (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q : ℝ)) *
        ∑ χ ∈ ë q,
          ‖ô a M N q χ‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 := by
  by_cases b : N = 0
  · subst N
    simp [ô]
  have e : 0 < N := Á b
  have d : 0 < Q := Nat.zero_lt_of_lt hQ
  have c :
      (∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q : ℝ)) *
          ∑ χ ∈ ë q,
            ‖ô a M N q χ‖ ^ 2) ≤
        ∑ q ∈ Icc 1 Q, đ a M N q := by
    apply Ξ
    intro q hq
    let _ : NeZero q := ⟨Ò (Ψ.1 hq).1⟩
    rw [ŏ]
    exact ĺ a M N
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, đ a M N q := c
    _ = ∑ i ∈ õ Q,
        ‖Ă (ÿ a M) N i‖ ^ 2 :=
      Ļ Q a M N
    _ ≤ 36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ k ∈ range N, ‖ÿ a M k‖ ^ 2 :=
      b2 d e (ÿ a M)
    _ = 36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 := by
      rw [Ŏ (fun n => ‖a n‖ ^ 2) M N]
      rfl

lemma ų (M N Q : ℕ) (a b : ℕ → ℂ) (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
        ‖ě a b M N q χ‖ ≤
      √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ú a M) *
        √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ú b N) := by
  let S := (Icc 1 Q).sigma ë
  let w (i : Σ q : ℕ, D q) : ℝ := √((i.1 : ℝ) / (φ i.1))
  have d : ∀ (L : ℕ) (c : ℕ → ℂ),
      ∑ i ∈ S, (w i * ‖ñ c L i.1 i.2‖) ^ 2 ≤
        36 * ((L : ℝ) + (Q : ℝ) ^ 2) * ú c L := fun L c => by
    have f : ∑ i ∈ S, (w i * ‖ñ c L i.1 i.2‖) ^ 2 =
        ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖ñ c L q χ‖ ^ 2 := by
      rw [sum_sigma]; refine Θ rfl fun q _ => ?_
      rw [Ä]; refine Θ rfl fun χ _ => ?_
      dsimp [w]; rw [mul_pow, à (by positivity)]
    rw [f]; simpa [ñ, ú] using
      ai 0 L Q (ċ c) hQ
  have g : ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      ‖ě a b M N q χ‖ =
      ∑ i ∈ S, (w i * ‖ñ a M i.1 i.2‖) * (w i * ‖ñ b N i.1 i.2‖) := by
    rw [sum_sigma]; refine Θ rfl fun q _ => ?_
    rw [Ä]; refine Θ rfl fun χ _ => ?_
    change ((q : ℝ) / (φ q)) * ‖ñ a M q χ * ñ b N q χ‖ = _
    rw [Ã]; dsimp [w]
    have e : √((q : ℝ) / (φ q)) * √((q : ℝ) / (φ q)) = (q : ℝ) / (φ q) := é (by positivity)
    calc ((q : ℝ) / (φ q)) * (‖ñ a M q χ‖ * ‖ñ b N q χ‖)
        = (√((q : ℝ) / (φ q)) * √((q : ℝ) / (φ q))) * (‖ñ a M q χ‖ * ‖ñ b N q χ‖) := by rw [e]
      _ = _ := by ring
  rw [g]
  exact (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans (σ (Υ (d M a)) (Υ (d N b)) (Τ _) (Τ _))
end
section
open Set
def ï (a b : ℝ) : ℝ → ℂ :=
  (Icc a b).indicator fun _ => 1
lemma Ģ (a b : ℝ) : Integrable (ï a b) := by
  exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
lemma av (a b : ℝ) (c : a ≤ b) :
    ∫ x : ℝ, ï a b x = (b - a : ℂ) := by
  rw [ï, Â measurableSet_Icc]
  simp [c]
lemma ņ (a b ξ : ℝ) (c : a ≤ b) :
    𝓕 (ï a b) ξ =
      ∫ x in a..b, Í ((-2 * π * Ì * (ξ : ℂ)) * x) := by
  rw [Real.fourier_eq]
  simp only [ï, Û, Real.fourierChar_apply]
  rw [intervalIntegral.integral_of_le c, ← integral_Icc_eq_integral_Ioc,
    ← Â measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases d : x ∈ Icc a b
  · simp only [indicator_of_mem d, smul_eq_mul, mul_one]
    congr 1
    push_cast
    simp
    ring
  · simp [d]
lemma a3 (a b ξ : ℝ) (c : a ≤ b) (d : Ne ξ 0) :
    𝓕 (ï a b) ξ =
      (Í ((-2 * π * Ì * (ξ : ℂ)) * b) -
          Í ((-2 * π * Ì * (ξ : ℂ)) * a)) /
        (-2 * π * Ì * (ξ : ℂ)) := by
  rw [ņ a b ξ c]
  have e : Ne (-2 * π * Ì * (ξ : ℂ)) 0 := by
    norm_num [d, pi_ne_zero]
  simpa using
    (integral_exp_mul_complex (a := a) (b := b) e)
lemma ę (a b ξ : ℝ) (e : a ≤ b)
    (f : Ne ξ 0) :
    ‖𝓕 (ï a b) ξ‖ ≤ 1 / (π * |ξ|) := by
  rw [a3 a b ξ e f, norm_div]
  have c :
      ‖Í ((-2 * π * Ì * (ξ : ℂ)) * b) -
          Í ((-2 * π * Ì * (ξ : ℂ)) * a)‖ ≤ 2 := by
    calc
      _ ≤ ‖Í ((-2 * π * Ì * (ξ : ℂ)) * b)‖ +
          ‖Í ((-2 * π * Ì * (ξ : ℂ)) * a)‖ :=
        norm_sub_le _ _
      _ = 2 := by
        simp [Complex.norm_exp]
        norm_num
  have d :
      ‖-2 * π * Ì * (ξ : ℂ)‖ = 2 * π * |ξ| := by
    simp [ψ pi_pos.le, norm_eq_abs]
  rw [d]
  calc
    _ ≤ 2 / (2 * π * |ξ|) :=
      Δ c (by positivity)
    _ = 1 / (π * |ξ|) := by
      field_simp
lemma Ĕ (a b ξ : ℝ) (c : a ≤ b) :
    ‖𝓕 (ï a b) ξ‖ ≤ b - a := by
  calc
    ‖𝓕 (ï a b) ξ‖ ≤ ∫ x : ℝ, ‖ï a b x‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm
        Β volume (innerₗ ℝ) (ï a b) ξ
    _ = b - a := by
      simp only [ï, norm_indicator_eq_indicator_norm, norm_one]
      rw [Â measurableSet_Icc]
      simp [c]

def ă (ε L : ℝ) : ℝ → ℂ :=
  (ε : ℂ)⁻¹ •
    (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
      ï (-2 * ε) (L + ε))
lemma Ŕ (ε L : ℝ) : Integrable (ă ε L) := by
  have h := (Ģ 0 ε).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ)
    (Ģ (-2 * ε) (L + ε))
  change Integrable (fun x : ℝ => (ε : ℂ)⁻¹ *
    (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
      ï (-2 * ε) (L + ε)) x)
  exact h.const_mul ((ε : ℂ)⁻¹)
lemma Ń (ε L ξ : ℝ) :
    𝓕 (ă ε L) ξ =
      (ε : ℂ)⁻¹ * 𝓕 (ï 0 ε) ξ *
        𝓕 (ï (-2 * ε) (L + ε)) ξ := by
  rw [ă]
  change VectorFourier.fourierIntegral Β volume (innerₗ ℝ)
      ((ε : ℂ)⁻¹ •
        (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
          ï (-2 * ε) (L + ε))) ξ = _
  rw [VectorFourier.fourierIntegral_const_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  have a := Real.fourier_mul_convolution_eq
    (Ģ 0 ε)
    (Ģ (-2 * ε) (L + ε)) ξ
  change VectorFourier.fourierIntegral Β volume (innerₗ ℝ)
      (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
        ï (-2 * ε) (L + ε)) ξ = _ at a
  rw [a]
  ring
lemma ő (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) :
    ‖𝓕 (ă ε L) ξ‖ ≤ L + 3 * ε := by
  have b : -2 * ε ≤ L + ε := by linarith
  have e : ‖𝓕 (ï 0 ε) ξ‖ ≤ ε := by
    simpa using Ĕ 0 ε ξ a.le
  have d : ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤ L + 3 * ε := by
    convert Ĕ (-2 * ε) (L + ε) ξ b using 1
    ring
  have c : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, c]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * ε * (L + 3 * ε) := by gcongr
    _ = L + 3 * ε := by field_simp [a.ne']
lemma ş (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) (f : Ne ξ 0) :
    ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (π * |ξ|) := by
  have b : -2 * ε ≤ L + ε := by linarith
  have e : ‖𝓕 (ï 0 ε) ξ‖ ≤ ε := by
    simpa using Ĕ 0 ε ξ a.le
  have d := ę
    (-2 * ε) (L + ε) ξ b f
  have c : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, c]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * ε * (1 / (π * |ξ|)) := by gcongr
    _ = 1 / (π * |ξ|) := by field_simp [a.ne']
lemma Œ (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) (b : Ne ξ 0) :
    ‖𝓕 (ă ε L) ξ‖ ≤
      1 / (ε * π ^ 2 * |ξ| ^ 2) := by
  have c : -2 * ε ≤ L + ε := by linarith
  have f := ę 0 ε ξ a.le b
  have e := ę
    (-2 * ε) (L + ε) ξ c b
  have d : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, d]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * (1 / (π * |ξ|)) *
        (1 / (π * |ξ|)) := by gcongr
    _ = 1 / (ε * π ^ 2 * |ξ| ^ 2) := by
      field_simp [a.ne', pi_ne_zero, abs_ne_zero.2 b]
def Ď (A : ℝ) : ℝ → ℝ :=
  (Icc 0 A⁻¹).indicator fun _ => A
def ď (A ε : ℝ) : ℝ → ℝ :=
  (Ioc A⁻¹ ε⁻¹).indicator fun x => x⁻¹
def Ę (ε : ℝ) : ℝ → ℝ :=
  (Ioi ε⁻¹).indicator fun x => ε⁻¹ * x ^ (-2 : ℝ)
def ü (A ε : ℝ) : ℝ → ℝ :=
  Ď A + ď A ε + Ę ε
def Ĉ (A ε : ℝ) (x : ℝ) : ℝ :=
  ü A ε |x|
lemma Ŋ (A : ℝ) : Integrable (Ď A) := by
  exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
lemma ŋ (A ε : ℝ) (hA : 0 < A) :
    Integrable (ď A ε) := by
  have a : ContinuousOn (fun x : ℝ => x⁻¹) (Icc A⁻¹ ε⁻¹) :=
    continuousOn_inv₀.mono fun x hx => ne_of_gt ((inv_pos.2 hA).trans_le hx.1)
  exact IntegrableOn.integrable_indicator
    (a.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
lemma ŕ (ε : ℝ) (c : 0 < ε) :
    Integrable (Ę ε) := by
  have b := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num)
    (inv_pos.2 c)
  exact IntegrableOn.integrable_indicator (b.const_mul ε⁻¹) measurableSet_Ioi
lemma œ (A ε : ℝ)
    (hA : 0 < A) (a : 0 < ε) :
    Integrable (ü A ε) := by
  exact ((Ŋ A).add (ŋ A ε hA)).add
    (ŕ ε a)
lemma ac (A : ℝ) (hA : 0 < A) :
    ∫ x : ℝ, Ď A x = 1 := by
  rw [Ď, Â measurableSet_Icc]
  simp only [integral_const, Measure.real, smul_eq_mul]
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp only [sub_zero, ENNReal.toReal_ofReal (inv_nonneg.2 hA.le)]
  field_simp [hA.ne']
lemma ad (A ε : ℝ) (hA : 0 < A)
    (a : 0 < ε) (c : ε ≤ A) :
    ∫ x : ℝ, ď A ε x = log (A / ε) := by
  have b : A⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ hA a).2 c
  rw [ď, Â measurableSet_Ioc]
  rw [← intervalIntegral.integral_of_le b]
  rw [integral_inv_of_pos (inv_pos.2 hA) (inv_pos.2 a)]
  congr 1
  field_simp [hA.ne', a.ne']
lemma ao (ε : ℝ) (b : 0 < ε) :
    ∫ x : ℝ, Ę ε x = 1 := by
  rw [Ę, Â measurableSet_Ioi]
  rw [integral_const_mul]
  rw [integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (inv_pos.2 b)]
  norm_num [Real.rpow_neg_one, b.ne']
lemma Ř (A ε : ℝ) (hA : 0 < A)
    (a : 0 < ε) (b : ε ≤ A) :
    ∫ x : ℝ, ü A ε x = 2 + log (A / ε) := by
  have d := Ŋ A
  have c := ŋ A ε hA
  have e := ŕ ε a
  change ∫ x : ℝ, (Ď A x + ď A ε x) +
    Ę ε x = _
  calc
    _ = (∫ x : ℝ, Ď A x + ď A ε x) +
        ∫ x : ℝ, Ę ε x := integral_add (d.add c) e
    _ = ((∫ x : ℝ, Ď A x) +
          ∫ x : ℝ, ď A ε x) +
        ∫ x : ℝ, Ę ε x := by rw [integral_add d c]
    _ = 2 + log (A / ε) := by
      rw [ac A hA,
        ad A ε hA a b,
        ao ε a]
      ring
lemma Ĺ (A ε x : ℝ)
    (hA : 0 < A) (g : 0 < ε) (hx : x < 0) :
    ü A ε x = 0 := by
  have f : 0 < A⁻¹ := inv_pos.2 hA
  have e : 0 < ε⁻¹ := inv_pos.2 g
  have b : x ∉ Icc (0 : ℝ) A⁻¹ := fun a =>
    (not_le_of_gt hx) a.1
  have c : x ∉ Ioc A⁻¹ ε⁻¹ := fun a =>
    (not_lt_of_ge f.le) (a.1.trans hx)
  have d : x ∉ Ioi ε⁻¹ := fun a =>
    (not_lt_of_ge e.le) (a.trans hx)
  simp [ü, Ď, ď,
    Ę, b, c, d]
lemma Ľ (A ε : ℝ) (hA : 0 < A)
    (d : 0 < ε) : Integrable (Ĉ A ε) := by
  have b := œ A ε hA d
  have a : IntegrableOn (Ĉ A ε) (Ioi (0 : ℝ)) := by
    refine b.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro x hx
    rw [Ĉ, abs_of_pos (mem_Ioi.1 hx)]
  change IntegrableOn (fun x : ℝ => ü A ε |x|)
    (Ioi (0 : ℝ)) at a
  have c : IntegrableOn (Ĉ A ε) (Iic (0 : ℝ)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simpa only [Function.comp_def, Ĉ, abs_neg, neg_preimage,
      neg_Iic, neg_zero] using
      (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi a)
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact c.union a
lemma a4 (A ε : ℝ) (hA : 0 < A)
    (b : 0 < ε) (c : ε ≤ A) :
    ∫ x : ℝ, Ĉ A ε x =
      4 + 2 * log (A / ε) := by
  change ∫ x : ℝ, ü A ε |x| = _
  rw [integral_comp_abs]
  have a :
      ∫ x : ℝ in Ioi 0, ü A ε x =
        ∫ x : ℝ, ü A ε x := by
    rw [← Â measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hxzero
    by_cases d : x ∈ Ioi (0 : ℝ)
    · simp [d]
    · simp only [Set.indicator_apply, if_neg d]
      exact (Ĺ A ε x hA b
        (lt_of_le_of_ne (not_lt.1 d) hxzero)).symm
  rw [a, Ř A ε hA b c]
  ring
lemma ae {A ε : ℝ} (hA : 0 ≤ A) (a : 0 ≤ ε) (ξ : ℝ) :
    0 ≤ Ĉ A ε ξ := by
  unfold Ĉ ü Ď ď Ę
  have c : 0 ≤ (Icc (0 : ℝ) A⁻¹).indicator (fun _ => A) |ξ| := indicator_nonneg (fun _ _ => hA) _
  have d : 0 ≤ (Ioc A⁻¹ ε⁻¹).indicator (fun x => x⁻¹) |ξ| := indicator_nonneg (fun x hx => inv_nonneg.2 ((inv_nonneg.2 hA).trans hx.1.le)) _
  have b : 0 ≤ (Ioi ε⁻¹).indicator (fun x => ε⁻¹ * x ^ (-2 : ℝ)) |ξ| := indicator_nonneg (fun x hx => τ (inv_nonneg.2 a) (rpow_nonneg ((inv_nonneg.2 a).trans hx.le) _)) _
  simp only [Pi.add_apply]; linarith

lemma ĕ {A ε L : ℝ} (a : 0 < ε) (hL : 0 ≤ L)
    (p : L + 3 * ε ≤ A) (ξ : ℝ) :
    ‖𝓕 (ă ε L) ξ‖ ≤ Ĉ A ε ξ := by
  have n : 0 < A := by linarith
  have j : ε ≤ A := by linarith
  have m : A⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ n a).2 j
  unfold Ĉ ü Ď ď Ę
  by_cases c : |ξ| ≤ A⁻¹
  · have b : |ξ| ∈ Icc (0 : ℝ) A⁻¹ := ⟨abs_nonneg ξ, c⟩
    have e : |ξ| ∉ Ioc A⁻¹ ε⁻¹ := fun h => not_lt_of_ge c h.1
    have d : |ξ| ∉ Ioi ε⁻¹ := fun h => not_lt_of_ge (c.trans m) h
    simp only [Pi.add_apply, indicator_of_mem b, indicator_of_notMem e, indicator_of_notMem d, add_zero]
    exact (ő ε L ξ a hL).trans p
  · push Not at c
    have f : ξ ≠ 0 := abs_pos.1 ((inv_pos.2 n).trans c)
    by_cases i : |ξ| ≤ ε⁻¹
    · have g : |ξ| ∉ Icc (0 : ℝ) A⁻¹ := fun h => not_lt_of_ge h.2 c
      have b : |ξ| ∈ Ioc A⁻¹ ε⁻¹ := ⟨c, i⟩
      have d : |ξ| ∉ Ioi ε⁻¹ := fun h => not_lt_of_ge i h
      simp only [Pi.add_apply, indicator_of_notMem g, indicator_of_mem b, indicator_of_notMem d, zero_add, add_zero]
      have o : (1 : ℝ) ≤ π := by linarith [pi_gt_three]
      calc ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (π * |ξ|) := ş ε L ξ a hL f
        _ ≤ 1 / (1 * |ξ|) := one_div_le_one_div_of_le (by positivity) (ν o (abs_nonneg ξ))
        _ = |ξ|⁻¹ := by simp
    · push Not at i
      have g : |ξ| ∉ Icc (0 : ℝ) A⁻¹ := fun h => not_lt_of_ge h.2 c
      have e : |ξ| ∉ Ioc A⁻¹ ε⁻¹ := fun h => not_lt_of_ge h.2 i
      have b : |ξ| ∈ Ioi ε⁻¹ := i
      simp only [Pi.add_apply, indicator_of_notMem g, indicator_of_notMem e, indicator_of_mem b, zero_add]
      have k : (1 : ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_three]
      calc ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (ε * π ^ 2 * |ξ| ^ 2) := Œ ε L ξ a hL f
        _ ≤ 1 / (ε * 1 * |ξ| ^ 2) := one_div_le_one_div_of_le (by positivity)
            (ν (κ k a.le) (Ρ _))
        _ = ε⁻¹ * |ξ| ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (abs_nonneg ξ), rpow_natCast]
            field_simp [a.ne', abs_ne_zero.2 f]

lemma Į (ε L : ℝ) (a : 0 < ε) (hL : 0 ≤ L) :
    Integrable (𝓕 (ă ε L)) :=
  (Ľ (L + 3 * ε) ε (by linarith) a).mono'
    (VectorFourier.fourierIntegral_continuous Ú (innerSL ℝ).continuous₂
      (Ŕ ε L)).aestronglyMeasurable
    (æ volume fun ξ => ĕ a hL le_rfl ξ)

lemma ů (ε L x : ℝ) (a : 0 < ε) (e : -ε ≤ x) (f : x ≤ L + ε) :
    ă ε L x = 1 := by
  have c : (fun t : ℝ => ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = ï 0 ε := by
    funext t; by_cases b : t ∈ Icc (0 : ℝ) ε
    · have d : x - t ∈ Icc (-2 * ε) (L + ε) := ⟨by linarith [b.2], by linarith [b.1]⟩
      simp only [ï, Set.indicator_apply, if_pos b, if_pos d, one_mul]
    · simp only [ï, Set.indicator_apply, if_neg b, zero_mul]
  change (ε : ℂ)⁻¹ * (∫ t : ℝ, ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 1
  rw [c, av 0 ε a.le]; norm_num [a.ne']

lemma Ň (ε L x : ℝ) (hx : L + 2 * ε < x) :
    ă ε L x = 0 := by
  have c : (fun t : ℝ => ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 0 := by
    funext t; by_cases a : t ∈ Icc (0 : ℝ) ε
    · have b : x - t ∉ Icc (-2 * ε) (L + ε) := fun h => by linarith [a.2, h.2]
      simp only [ï, Set.indicator_apply, if_pos a, if_neg b, mul_zero]; rfl
    · simp only [ï, Set.indicator_apply, if_neg a, zero_mul]; rfl
  change (ε : ℂ)⁻¹ * (∫ t : ℝ, ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 0
  rw [c]; simp

lemma Ķ (ε L x : ℝ) (b : 0 < ε) (hL : 0 ≤ L)
    (a : ContinuousAt (ă ε L) x) :
    ă ε L x = ∫ ξ : ℝ, Β (ξ * x) • 𝓕 (ă ε L) ξ := by
  have h := (Ŕ ε L).fourierInv_fourier_eq (Į ε L b hL) a
  rw [Real.fourierInv_eq] at h; simpa [mul_comm] using h.symm
end

section
open Finset

lemma Ě (a : ℕ → ℂ) (N q : ℕ) (χ : D q) :
    ñ a N q χ = ∑ n ∈ Icc 1 N, a n * χ (n : Z q) := by
  unfold ñ ô ċ
  simp only [zero_add]
  refine sum_bij (fun n _ => Int.toNat n) ?_ ?_ ?_ ?_
  · intro n hn; have := mem_Ioc.1 hn; exact Ψ.2 ⟨by omega, by omega⟩
  · intro n1 c n2 b h; have := mem_Ioc.1 c; have := mem_Ioc.1 b; omega
  · intro n hn; have := Ψ.1 hn
    exact ⟨(n : ℤ), mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro n hn; have e := (mem_Ioc.1 hn).1
    have d : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [← d]; simp

lemma û (a : ℕ → ℂ) (N : ℕ) :
    ú a N = ą a N := by
  unfold ú ą ċ
  refine sum_bij (fun n _ => Int.toNat n) ?_ ?_ ?_ ?_
  · intro n hn; have := mem_Ioc.1 hn; exact Ψ.2 ⟨by omega, by omega⟩
  · intro n1 c n2 b h; have := mem_Ioc.1 c; have := mem_Ioc.1 b; omega
  · intro n hn; have := Ψ.1 hn
    exact ⟨(n : ℤ), mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

lemma Ÿ (X M N : ℕ) (hX : 2 ≤ X) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    16 + 4 * log ((X : ℝ) + 1) ≤ 40 * log ((X * M * N : ℕ) : ℝ) := by
  have e : X ≤ X * M * N := by simpa [mul_assoc] using Nat.mul_le_mul (Nat.mul_le_mul_left X hM) hN
  have f : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have g : (X : ℝ) ≤ ((X * M * N : ℕ) : ℝ) := by exact_mod_cast e
  have a : (1 / 2 : ℝ) ≤ log 2 := by
    have := le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num); norm_num at this; linarith
  have d : (1 / 2 : ℝ) ≤ log ((X * M * N : ℕ) : ℝ) :=
    a.trans (Γ (by norm_num) (by linarith))
  have c : (X : ℝ) + 1 ≤ ((X * M * N : ℕ) : ℝ) ^ 2 := by nlinarith
  have b : log ((X : ℝ) + 1) ≤ 2 * log ((X * M * N : ℕ) : ℝ) := by
    have := Γ (by positivity) c
    simpa [log_pow] using this
  linarith

lemma ğ (X M N Q : ℕ) (a b : ℕ → ℂ)
    (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
        Ė a b M N X χ ≤
      (16 + 4 * log ((X : ℝ) + 1)) *
        (√(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ú a M) *
          √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ú b N)) := by
  let ε : ℝ := (log ((X + 1 : ℕ) : ℝ) - log X) / 4
  let A : ℝ := log X + 3 * ε
  have ď : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have f : 0 < ε := by
    dsimp [ε]; have := log_lt_log (by positivity) (show (X : ℝ) < ((X + 1 : ℕ) : ℝ) by push_cast; linarith); linarith
  have ö : 0 < A := by dsimp [A]; linarith [ω X]
  have ò : ε ≤ A := by dsimp [A]; linarith [ω X]
  let t (ξ : ℝ) (c : ℕ → ℂ) (n : ℕ) : ℂ := Β (ξ * log n) • c n
  let P q (χ : D q) (ξ : ℝ) : ℂ := ě (t ξ a) (t ξ b) M N q χ
  let Mf : ℝ → ℝ := Ĉ A ε
  have s : ∀ ξ c L, ú (t ξ c) L = ú c L := fun ξ c L => by
    rw [û, û]
    unfold ą; exact Θ rfl fun n _ => by simp [t]
  have h : ∀ ξ q (χ : D q),
      P q χ ξ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, Β (ξ * log ((m * n : ℕ) : ℝ)) •
        (a m * b n * χ ((m * n : ℕ) : Z q)) := by
    intro ξ q χ; dsimp [P]; unfold ě
    rw [Ě, Ě, sum_mul_sum]
    refine Θ rfl fun m hm => Θ rfl fun n hn => ?_
    have Ć : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by have := (Ψ.1 hm).1; omega)
    have Ā : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := (Ψ.1 hn).1; omega)
    have ā : Β (ξ * log ((m * n : ℕ) : ℝ)) =
        Β (ξ * log m) * Β (ξ * log n) := by
      rw [Ó, Þ Ć.ne' Ā.ne', mul_add, AddChar.map_add_eq_mul]
    rw [ā]; simp only [t, Û, Circle.coe_mul, Ó, map_mul]; ring
  have i : ∀ q (χ : D q), Continuous (P q χ) := fun q χ => by
    have Ă : P q χ = fun ξ => ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
        ((Β (ξ * log ((m * n : ℕ) : ℝ)) : ℂ) * (a m * b n * χ ((m * n : ℕ) : Z q))) := by
      funext ξ; rw [h]; exact Θ rfl fun _ _ => Θ rfl fun _ _ => rfl
    rw [Ă]; refine continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun n _ => ?_
    exact (Continuous.comp continuous_subtype_val (Ú.comp (continuous_id.mul continuous_const))).mul continuous_const
  have g : Integrable Mf := Ľ A ε ö f
  have e : ∀ ξ, 0 ≤ Mf ξ := ae ö.le f.le
  have d : ∀ q (χ : D q), Integrable fun ξ => Mf ξ * ‖P q χ ξ‖ := fun q χ => by
    let B : ℝ := ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, ‖a m * b n * χ ((m * n : ℕ) : Z q)‖
    refine (g.mul_const B).mono'
      (g.aestronglyMeasurable.mul (i q χ).norm.aestronglyMeasurable)
      (æ volume fun ξ => ?_)
    rw [norm_of_nonneg (τ (e ξ) (Ο _))]
    refine κ ?_ (e ξ)
    rw [h]; exact (ς _ _).trans (Ξ fun m _ => (ς _ _).trans (Ξ fun n _ => by simp))
  have w : ∀ q (χ : D q),
      Ė a b M N X χ ≤ ∫ ξ, Mf ξ * ‖P q χ ξ‖ := fun q χ => by
    refine sup'_le _ _ fun Y hY => ?_
    have Ą : Y ≤ X := Õ (υ.1 hY)
    rcases Y with _ | Y
    · have č : ð a b M N 0 q χ = 0 := by
        unfold ð; refine Ç fun m hm => Ç fun n hn => ?_
        have := (Ψ.1 hm).1; have := (Ψ.1 hn).1; have := Ñ (by omega : 0 < m) (by omega : 0 < n); simp [show ¬ m * n ≤ 0 by omega]
      rw [č, norm_zero]; exact integral_nonneg fun ξ => τ (e ξ) (Ο _)
    · set Y' := Y + 1
      let F := 𝓕 (ă ε (log Y'))
      have Ď : 4 * ε ≤ log ((Y' + 1 : ℕ) : ℝ) - log Y' := by
        have õ : (0 : ℝ) < Y' := by exact_mod_cast (show 1 ≤ Y' by omega)
        have ù : (0 : ℝ) < X := by linarith
        have ì : log ((X + 1 : ℕ) : ℝ) - log X = log (1 + 1 / (X : ℝ)) := by
          rw [← log_div (by positivity) ù.ne']; congr 1; push_cast; field_simp
        have ÿ : log ((Y' + 1 : ℕ) : ℝ) - log Y' = log (1 + 1 / (Y' : ℝ)) := by
          rw [← log_div (by positivity) õ.ne']; congr 1; push_cast; field_simp
        have Č : (1 : ℝ) + 1 / (X : ℝ) ≤ 1 + 1 / (Y' : ℝ) := by gcongr
        dsimp [ε]; rw [show 4 * ((log ((X + 1 : ℕ) : ℝ) - log X) / 4) = log ((X + 1 : ℕ) : ℝ) - log X by ring, ì, ÿ]
        exact Γ (by positivity) Č
      have ø : ∀ k : ℕ, 1 ≤ k → (if k ≤ Y' then (1 : ℂ) else 0) = ∫ ξ, Β (ξ * log k) • F ξ := fun k þ => by
        have ċ : 0 ≤ log k := ω k
        by_cases í : k ≤ Y'
        · rw [if_pos í]
          have Ċ : log k ≤ log Y' := Γ (by exact_mod_cast þ) (by exact_mod_cast í)
          have p : ContinuousAt (ă ε (log Y')) (log k) :=
            (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℂ)) (log k)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) fun y hy =>
                ů ε (log Y') y f hy.1.le hy.2.le)
          rw [← ů ε (log Y') (log k) f (by linarith) (by linarith)]
          exact Ķ ε (log Y') (log k) f (ω Y') p
        · rw [if_neg í]
          have ï : log Y' + 2 * ε < log k := by
            have := Γ (by positivity) (by exact_mod_cast (show Y' + 1 ≤ k by omega) : ((Y' + 1 : ℕ) : ℝ) ≤ k); linarith
          have p : ContinuousAt (ă ε (log Y')) (log k) :=
            (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℂ)) (log k)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ï) fun y hy => Ň ε (log Y') y hy)
          rw [← Ň ε (log Y') (log k) ï]
          exact Ķ ε (log Y') (log k) f (ω Y') p
      have j : Integrable F := Į ε (log Y') f (ω Y')
      have o : ∀ m n : ℕ, Integrable fun ξ =>
          Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) := fun m n => by
        have ì : Integrable fun ξ => Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ :=
          j.norm.mono'
            ((Continuous.comp continuous_subtype_val (Ú.comp (continuous_id.mul continuous_const))).aestronglyMeasurable.mul j.aestronglyMeasurable)
            (æ volume fun ξ => by simp)
        exact ì.mul_const _
      have ü : ð a b M N Y' q χ = ∫ ξ, F ξ * P q χ ξ := by
        unfold ð
        calc _ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, ∫ ξ, Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) := by
              refine Θ rfl fun m hm => Θ rfl fun n hn => ?_
              rw [integral_mul_const, ← ø (m * n) (Ñ (Ψ.1 hm).1 (Ψ.1 hn).1)]; split_ifs <;> simp
          _ = ∑ m ∈ Icc 1 M, ∫ ξ, ∑ n ∈ Icc 1 N, Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) :=
              Θ rfl fun m _ => (integral_finsetSum _ fun n _ => o m n).symm
          _ = ∫ ξ, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) :=
              (integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => o m n).symm
          _ = _ := integral_congr_ae (æ volume fun ξ => by
              dsimp only; symm; rw [h, Ä]
              refine Θ rfl fun m _ => ?_; rw [Ä]; refine Θ rfl fun n _ => ?_; simp only [Û]; ring)
      have ô : log Y' + 3 * ε ≤ A := by
        dsimp [A]; linarith [Γ (show (0 : ℝ) < Y' by exact_mod_cast (show 1 ≤ Y' by omega)) (show (Y' : ℝ) ≤ X by exact_mod_cast Ą)]
      have î : ∀ ξ, ‖F ξ * P q χ ξ‖ ≤ Mf ξ * ‖P q χ ξ‖ := fun ξ => by
        rw [Ã]; exact ν (ĕ f (ω Y') ô ξ) (Ο _)
      have v : Integrable fun ξ => ‖F ξ * P q χ ξ‖ :=
        (d q χ).mono' ((j.aestronglyMeasurable.mul (i q χ).aestronglyMeasurable).norm)
          (æ volume fun ξ => by rw [norm_of_nonneg (Ο _)]; exact î ξ)
      rw [ü]
      exact (norm_integral_le_integral_norm _).trans (integral_mono v (d q χ) î)
  let K : ℝ := √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ú a M) *
      √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ú b N)
  have r : (fun ξ => Mf ξ * ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖P q χ ξ‖) =
      fun ξ => ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, (Mf ξ * ‖P q χ ξ‖) := by
    funext ξ; rw [Ä]; refine Θ rfl fun q _ => ?_
    rw [← mul_assoc, mul_comm (Mf ξ), mul_assoc, Ä]
  have x : Integrable fun ξ => Mf ξ * ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖P q χ ξ‖ := by
    rw [r]; exact integrable_finsetSum _ fun q _ => (integrable_finsetSum _ fun χ _ => d q χ).const_mul _
  have u : ∫ ξ, Mf ξ ≤ 16 + 4 * log ((X : ℝ) + 1) := by
    dsimp [Mf]; rw [a4 A ε ö f ò]
    have ý : 1 / ((X : ℝ) + 1) ≤ log ((X + 1 : ℕ) : ℝ) - log X := by
      have ì := è (show (0 : ℝ) < (X : ℝ) / ((X : ℝ) + 1) by positivity)
      rw [log_div (by positivity) (by positivity)] at ì
      have ÿ : (X : ℝ) / ((X : ℝ) + 1) - 1 = -(1 / ((X : ℝ) + 1)) := by field_simp; ring
      push_cast; linarith
    have z : 1 / (4 * ((X : ℝ) + 1)) ≤ ε := by
      have : 1 / (4 * ((X : ℝ) + 1)) = (1 / ((X : ℝ) + 1)) / 4 := by field_simp
      dsimp [ε]; linarith
    have ó : A ≤ 2 * ((X : ℝ) + 1) := by
      have đ : log X ≤ (X : ℝ) - 1 := è (by positivity)
      have Đ : log ((X + 1 : ℕ) : ℝ) ≤ (X : ℝ) := by
        have := è (show (0 : ℝ) < ((X + 1 : ℕ) : ℝ) by positivity)
        have : ((X + 1 : ℕ) : ℝ) - 1 = (X : ℝ) := by push_cast; ring
        linarith
      dsimp [A, ε]; linarith [ω X]
    have ñ : A / ε ≤ 8 * ((X : ℝ) + 1) ^ 2 :=
      (div_le_div₀ (by positivity) ó (by positivity) z).trans (by field_simp; ring_nf; rfl)
    have ć : log 8 ≤ 6 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, log_pow]
      have := è (show (0 : ℝ) < 2 by norm_num); push_cast; linarith
    have ĉ : log (A / ε) ≤ 6 + 2 * log ((X : ℝ) + 1) := by
      calc log (A / ε) ≤ log (8 * ((X : ℝ) + 1) ^ 2) := Γ (by positivity) ñ
        _ = log 8 + 2 * log ((X : ℝ) + 1) := by rw [Þ (by norm_num) (by positivity), log_pow]; ring
        _ ≤ _ := by linarith
    linarith
  calc _ ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ∫ ξ, Mf ξ * ‖P q χ ξ‖ :=
        Ξ fun q _ => κ (Ξ fun χ _ => w q χ) (by positivity)
    _ = ∑ q ∈ Icc 1 Q, ∫ ξ, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, (Mf ξ * ‖P q χ ξ‖) :=
        Θ rfl fun q _ => by rw [← integral_finsetSum _ fun χ _ => d q χ, ← integral_const_mul]
    _ = ∫ ξ, ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, (Mf ξ * ‖P q χ ξ‖) :=
        (integral_finsetSum _ fun q _ => (integrable_finsetSum _ fun χ _ => d q χ).const_mul _).symm
    _ = ∫ ξ, Mf ξ * ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖P q χ ξ‖ := by rw [← r]
    _ ≤ ∫ ξ, Mf ξ * K := integral_mono x (g.mul_const K) fun ξ =>
        κ (by simpa only [K, P, s] using ų M N Q (t ξ a) (t ξ b) hQ) (e ξ)
    _ = (∫ ξ, Mf ξ) * K := integral_mul_const K _
    _ ≤ (16 + 4 * log ((X : ℝ) + 1)) * K := ν u (by dsimp [K]; positivity)
def a5 {R : Type*} [Zero R] (a : ArithmeticFunction R)
    (b : ℕ) : ArithmeticFunction R :=
  ⟨fun n => if n ≤ b then a n else 0, by simp⟩
@[simp]
def Đ (u : ℕ) : ArithmeticFunction ℝ :=
  a5 Λ u
def ň (v : ℕ) : ArithmeticFunction ℝ :=
  a5 μ v
def ģ (v : ℕ) : ArithmeticFunction ℝ :=
  ň v * ArithmeticFunction.log
def Ĥ (u v : ℕ) : ArithmeticFunction ℝ :=
  Đ u * ň v * ζ
def ĥ (u v : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.log - Đ u * ζ) *
    (μ - ň v)
def Ċ (a : ArithmeticFunction ℝ)
    (y : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Icc 1 y, (a n : ℂ) * f n
def ř (y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ Λ y f
def ľ (v y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (ģ v) y f
def Ł (u v y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (Ĥ u v) y f
def Ĭ (u v y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (ĥ u v) y f
def Ź (u y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (Đ u) y f

lemma ap (u v : ℕ) :
    Λ =
      ģ v - Ĥ u v + ĥ u v + Đ u := by
  have a :
      ζ *
          μ = 1 :=
    ArithmeticFunction.coe_zeta_mul_coe_moebius
  calc
    Λ =
        ArithmeticFunction.log *
          μ :=
      ArithmeticFunction.log_mul_moebius_eq_vonMangoldt.symm
    _ = ģ v - Ĥ u v + ĥ u v + Đ u := by
      calc
        ArithmeticFunction.log *
            μ =
          ģ v - Ĥ u v + ĥ u v + Đ u +
            Đ u *
              (ζ *
                μ - 1) := by
            unfold ģ Ĥ ĥ
            ring
        _ = _ := by rw [a]; simp
lemma b3 (v n : ℕ) :
    ģ v n =
      ∑ pr ∈ β n,
        (if pr.1 ≤ v then
          (μ pr.1)
        else 0) * log pr.2 := by
  unfold ģ
  rw [θ]
  apply Θ rfl
  intro pr a
  simp [ň, a5, ArithmeticFunction.log_apply]
lemma b4 (u v n : ℕ) :
    Ĥ u v n =
      ∑ pr ∈ β n,
        (∑ fc ∈ β pr.1,
          (if fc.1 ≤ u then Λ fc.1 else 0) *
            (if fc.2 ≤ v then
              (μ fc.2)
            else 0)) *
          (ζ pr.2) := by
  unfold Ĥ
  rw [θ]
  apply Θ rfl
  intro pr b
  apply congrArg (fun value : ℝ =>
    value * (ζ pr.2))
  rw [θ]
  apply Θ rfl
  intro fc a
  simp [Đ, ň, a5]
lemma ź (u : ℕ) :
    ArithmeticFunction.log - Đ u * ζ =
      (Λ - Đ u) * ζ := by
  rw [← Ù]
  ring
lemma b5 (u v n : ℕ) :
    ĥ u v n =
      ∑ pr ∈ β n,
        (∑ fc ∈ β pr.1,
          (if fc.1 ≤ u then 0 else Λ fc.1) *
            (ζ fc.2)) *
          (if pr.2 ≤ v then 0 else
            (μ pr.2)) := by
  rw [ĥ, ź]
  rw [θ]
  apply Θ rfl
  intro pr f
  have c :
      ((Λ - Đ u) *
          ζ) pr.1 =
        ∑ fc ∈ β pr.1,
          (if fc.1 ≤ u then 0 else Λ fc.1) *
            (ζ fc.2) := by
    rw [θ]
    apply Θ rfl
    intro fc e
    have d :
        (Λ - Đ u) fc.1 =
          if fc.1 ≤ u then 0 else Λ fc.1 := by
      change Λ fc.1 -
        (if fc.1 ≤ u then Λ fc.1 else 0) = _
      by_cases a : fc.1 ≤ u <;> simp [a]
    rw [d]
  have b :
      (μ - ň v) pr.2 =
        if pr.2 ≤ v then 0 else
          (μ pr.2) := by
    change (μ pr.2) -
      (if pr.2 ≤ v then
        (μ pr.2) else 0) = _
    by_cases a : pr.2 ≤ v <;> simp [a]
  rw [c, b]

lemma b6 {X u M N Q A B : ℝ} (hX : 0 ≤ X) (hu : 0 < u) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hQ : 0 ≤ Q) (g : M * N ≤ X) (c : u ≤ 2 * M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (e : 4 * M ^ 2 * N * Q ^ 2 ≤ 4 * A ^ 2) (h : X * Q / √u ≤ B) :
    √(((2 * M + Q ^ 2) * (2 * M)) * ((N + Q ^ 2) * N)) ≤ 2 * X + 2 * B + 2 * A + 2 * (√X * Q ^ 2) := by
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have j : 4 * M ^ 2 * N ^ 2 ≤ 4 * X ^ 2 := by nlinarith [τ hM hN]
  have k : 2 * M * N ^ 2 * Q ^ 2 ≤ 4 * B ^ 2 := by
    have b : M * N ^ 2 * u ≤ 2 * X ^ 2 := by
      have := κ c (show 0 ≤ M * N ^ 2 by positivity)
      nlinarith [τ hM hN]
    have a := (le_div_iff₀ hu).2 b
    have f : 2 * M * N ^ 2 * Q ^ 2 ≤ 4 * (X * Q / √u) ^ 2 := by
      rw [div_pow, mul_pow, à hu.le]
      calc 2 * M * N ^ 2 * Q ^ 2 = 2 * (M * N ^ 2) * Q ^ 2 := by ring
        _ ≤ 2 * (2 * X ^ 2 / u) * Q ^ 2 := ν (κ a (by norm_num)) (Ρ _)
        _ = 4 * (X ^ 2 * Q ^ 2 / u) := by ring
    nlinarith [show 0 ≤ X * Q / √u by positivity]
  have i : 2 * M * N * Q ^ 4 ≤ 4 * (√X * Q ^ 2) ^ 2 := by
    rw [mul_pow, à hX]; nlinarith [å hQ 4]
  have d : ((2 * M + Q ^ 2) * (2 * M)) * ((N + Q ^ 2) * N) =
      4 * M ^ 2 * N ^ 2 + 4 * M ^ 2 * N * Q ^ 2 + 2 * M * N ^ 2 * Q ^ 2 + 2 * M * N * Q ^ 4 := by ring
  rw [d]; nlinarith [show 0 ≤ √X * Q ^ 2 by positivity]

lemma ţ (a b : ℕ → ℂ) (X Q : ℕ) (hX : 2 ≤ X) (hQ : 1 ≤ Q)
    (P : ℕ → Prop) [DecidablePred P] (ú : a 1 = 0)
    (ha : ∀ m, 1 ≤ m → ‖a m‖ ≤ log m) (hb : ∀ n, 1 ≤ n → n ≤ X → ‖b n‖ ≤ 1)
    (ì : ∀ k ≤ Nat.log 2 X, ¬ P k →
      ∀ m, 2 ^ k < m → m ≤ 2 * 2 ^ k → ∀ n, 1 ≤ n → n ≤ X / 2 ^ k → a m * b n = 0)
    (C : ℝ) (hC : 0 ≤ C)
    (z : ∀ k ≤ Nat.log 2 X, P k →
      √((((2 * (2 ^ k : ℕ) : ℝ) + (Q : ℝ) ^ 2) * (2 * (2 ^ k : ℕ) : ℝ)) *
        ((((X / 2 ^ k : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ((X / 2 ^ k : ℕ) : ℝ))) ≤ C) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q)‖) ≤
      11520 * log X ^ 3 * C := by
  let K := (range (Nat.log 2 X + 1)).filter P
  let c (k m : ℕ) : ℂ := if 2 ^ k < m ∧ m ≤ 2 * 2 ^ k then a m else 0
  have v : ∀ Y ≤ X, ∀ q (χ : D q),
      ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q) =
        ∑ k ∈ K, ð (c k) b (2 * 2 ^ k) (X / 2 ^ k) Y q χ := by
    intro Y hYX q χ
    have ô : ∀ m ∈ Icc 1 Y, a m = ∑ k ∈ range (Nat.log 2 X + 1), c k m := by
      intro m hm
      have ā := (Ψ.1 hm).1; have Ă : m ≤ X := (Ψ.1 hm).2.trans hYX
      by_cases t : m = 1
      · subst t; rw [ú]; symm; refine Ç fun k _ => ?_
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega); simp [c]
      · set r := Nat.log 2 (m - 1)
        have g : 2 ^ r < m := by have := Ü 2 (show m - 1 ≠ 0 by omega); dsimp [r]; omega
        have ù : m ≤ 2 * 2 ^ r := by have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (m - 1); rw [pow_succ'] at this; dsimp [r]; omega
        rw [sum_eq_single r]
        · simp [c, g, ù]
        · intro k _ hk; simp only [c, ite_eq_right_iff]; intro ⟨t', ò'⟩; exfalso; apply hk
          exact (Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩) |>.2 ⟨by omega, by rw [pow_succ']; omega⟩).symm
        · intro h; exact absurd (υ.2 (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))) h
    have t : ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q) =
        ∑ k ∈ range (Nat.log 2 X + 1),
          ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), c k m * b n * χ ((m * n : ℕ) : Z q) := by
      calc _ = ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), (∑ k ∈ range (Nat.log 2 X + 1), c k m) * b n * χ ((m * n : ℕ) : Z q) :=
            Θ rfl fun m hm => Θ rfl fun n _ => by rw [← ô m hm]
        _ = ∑ m ∈ Icc 1 Y, ∑ k ∈ range (Nat.log 2 X + 1), ∑ n ∈ Icc 1 (Y / m), c k m * b n * χ ((m * n : ℕ) : Z q) :=
            Θ rfl fun m _ => by simp_rw [Å]; exact â
        _ = _ := â
    rw [t]
    have ò : ∀ k ∈ range (Nat.log 2 X + 1),
        ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), c k m * b n * χ ((m * n : ℕ) : Z q) =
          ð (c k) b (2 * 2 ^ k) (X / 2 ^ k) Y q χ := by
      intro k _; unfold ð
      rw [sum_sigma', sum_sigma']
      refine sum_bij_ne_zero (fun x _ _ => x) ?_ (fun _ _ _ _ _ _ h => h) ?_ ?_
      · rintro ⟨m, n⟩ hx hne; simp only [mem_sigma, Ψ] at hx ⊢
        have g : 2 ^ k < m ∧ m ≤ 2 * 2 ^ k := by by_contra hc; simp [c, hc] at hne
        have d : m * n ≤ Y := by simpa [Ð] using (À (by omega : 0 < m)).1 hx.2.2
        have ó : n ≤ X / 2 ^ k := (À (by positivity)).2 (by
          calc n * 2 ^ k ≤ n * m := Nat.mul_le_mul_left n g.1.le
            _ = m * n := Ð n m
            _ ≤ X := d.trans hYX)
        exact ⟨⟨hx.1.1, g.2⟩, ⟨hx.2.1, ó⟩⟩
      · rintro ⟨m, n⟩ hy hne; simp only [mem_sigma, Ψ] at hy
        have d : m * n ≤ Y := by by_contra hc; simp [hc] at hne
        refine ⟨⟨m, n⟩, mem_sigma.2 ⟨Ψ.2 ⟨hy.1.1, (Ö m (by omega : 0 < n)).trans d⟩,
          Ψ.2 ⟨hy.2.1, (À (by omega : 0 < m)).2 (by simpa [Ð] using d)⟩⟩,
          by simpa [d] using hne, rfl⟩
      · rintro ⟨m, n⟩ hx _; simp only [mem_sigma, Ψ] at hx
        have d : m * n ≤ Y := by simpa [Ð] using (À (by omega : 0 < m)).1 hx.2.2
        simp [d]
    rw [Θ rfl ò]; symm
    refine sum_subset (filter_subset _ _) fun k hk ï => ?_
    unfold ð
    refine Ç fun m _ => Ç fun n hn => ?_
    by_cases e : 2 ^ k < m ∧ m ≤ 2 * 2 ^ k
    · simp [c, e, ì k (Nat.lt_succ_iff.1 (υ.1 hk)) (fun hp => ï (Ω.2 ⟨hk, hp⟩)) m e.1 e.2 n (Ψ.1 hn).1 (Ψ.1 hn).2]
    · simp [c, e]
  have i : ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q)‖) ≤
      ∑ k ∈ K, ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
        Ė (c k) b (2 * 2 ^ k) (X / 2 ^ k) X χ := by
    calc _ ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
            ∑ k ∈ K, Ė (c k) b (2 * 2 ^ k) (X / 2 ^ k) X χ :=
          Ξ fun q _ => κ (Ξ fun χ _ =>
            sup'_le _ _ fun Y hY => by
              rw [v Y (Õ (υ.1 hY)) q χ]
              exact (ς _ _).trans (Ξ fun k _ =>
                ã (f := fun y => ‖ð (c k) b (2 * 2 ^ k) (X / 2 ^ k) y q χ‖) hY)) (by positivity)
      _ = _ := by simp_rw [â (s := ë _), Ä]; exact â
  have ö : 0 ≤ log X := ω X
  have p : ∀ k ∈ K, ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      Ė (c k) b (2 * 2 ^ k) (X / 2 ^ k) X χ ≤ 2880 * log X ^ 2 * C := by
    intro k hk
    have o : k ≤ Nat.log 2 X := Nat.lt_succ_iff.1 (υ.1 (Ω.1 hk).1)
    let M : ℕ := 2 * 2 ^ k; let N : ℕ := X / 2 ^ k
    have j := ğ X M N Q (c k) b hX hQ
    rw [û, û] at j
    have õ : ą (c k) M ≤ (M : ℝ) * log M ^ 2 := by
      calc ∑ m ∈ Icc 1 M, ‖c k m‖ ^ 2 ≤ ∑ _m ∈ Icc 1 M, log M ^ 2 := Ξ fun m hm => by
            have ø : ‖c k m‖ ≤ log M := by
              by_cases î : 2 ^ k < m ∧ m ≤ M
              · dsimp [c]; rw [if_pos î]
                exact (ha m (Ψ.1 hm).1).trans (Γ (by exact_mod_cast (Ψ.1 hm).1) (by exact_mod_cast î.2))
              · rw [show c k m = 0 by simp [c, M, î], norm_zero]; exact ω _
            exact Α (Ο _) ø 2
        _ = _ := by simp
    have ñ : ą b N ≤ N := by
      calc ∑ n ∈ Icc 1 N, ‖b n‖ ^ 2 ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := Ξ fun n hn => by
            have := hb n (Ψ.1 hn).1 ((Ψ.1 hn).2.trans (Nat.div_le_self X _))
            nlinarith [Ο (b n)]
        _ = _ := by simp
    have ý : 16 + 4 * log ((X : ℝ) + 1) ≤ 40 * log X := by
      simpa using Ÿ X 1 1 hX (by norm_num) (by norm_num)
    have ü : log M ≤ 2 * log X := by
      have í : 2 ^ k ≤ X := (Nat.pow_le_pow_right (by omega) o).trans (Ü 2 (by omega))
      dsimp [M]; rw [Ó, Nat.cast_ofNat, Þ (by norm_num) (by positivity)]
      linarith [Γ (by norm_num) (show (2 : ℝ) ≤ X by exact_mod_cast hX),
        Γ (by positivity) (show ((2 ^ k : ℕ) : ℝ) ≤ X by exact_mod_cast í)]
    have u : √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ą (c k) M) *
        √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ą b N) ≤ 36 * log M * C := by
      calc _ ≤ √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ((M : ℝ) * log M ^ 2)) *
              √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * N) :=
            σ (Υ (κ õ (by positivity)))
              (Υ (κ ñ (by positivity))) (Τ _) (Τ _)
        _ = 36 * log M * √((((M : ℝ) + (Q : ℝ) ^ 2) * M) * (((N : ℝ) + (Q : ℝ) ^ 2) * N)) := by
            rw [← sqrt_mul (by positivity),
              show 36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ((M : ℝ) * log M ^ 2) * (36 * ((N : ℝ) + (Q : ℝ) ^ 2) * N) =
                (36 * log M) ^ 2 * ((((M : ℝ) + (Q : ℝ) ^ 2) * M) * (((N : ℝ) + (Q : ℝ) ^ 2) * N)) by ring,
              sqrt_mul (Ρ _), sqrt_sq (by have := ω M; positivity)]
        _ ≤ 36 * log M * C := by
            refine κ ?_ (by have := ω M; positivity)
            simpa [M, N, Ó, Nat.cast_ofNat] using z k o (Ω.1 hk).2
    calc _ ≤ (16 + 4 * log ((X : ℝ) + 1)) * (36 * log M * C) :=
          j.trans (κ u (by have := Ý (show (1 : ℝ) ≤ X + 1 by linarith [show (2 : ℝ) ≤ X by exact_mod_cast hX]); positivity))
      _ ≤ (40 * log X) * (36 * (2 * log X) * C) := by gcongr
      _ = 2880 * log X ^ 2 * C := by ring
  have w : (K.card : ℝ) ≤ 4 * log X := by
    have þ : (Nat.log 2 X : ℝ) * log 2 ≤ log X := by
      simpa [log_pow] using Γ (by positivity) (show ((2 : ℝ) ^ Nat.log 2 X) ≤ X by exact_mod_cast Ü 2 (by omega))
    have ÿ : (1 / 2 : ℝ) ≤ log 2 := by have := le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num); norm_num at this; linarith
    have Ā : (K.card : ℝ) ≤ Nat.log 2 X + 1 := by exact_mod_cast (card_filter_le _ _).trans (by simp)
    nlinarith [Γ (by norm_num) (show (2 : ℝ) ≤ X by exact_mod_cast hX)]
  calc _ ≤ ∑ _k ∈ K, (2880 * log X ^ 2 * C) := i.trans (Ξ p)
    _ = (K.card : ℝ) * (2880 * log X ^ 2 * C) := by simp
    _ ≤ (4 * log X) * (2880 * log X ^ 2 * C) := ν w (by positivity)
    _ = 11520 * log X ^ 3 * C := by ring

def Ć (u v X q : ℕ) (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y => ‖Ĭ u v Y (fun n => χ (n : Z q))‖
def ń (u v X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, Ć u v X q χ
def Ġ (X u Q : ℕ) : ℝ :=
  2 * (X : ℝ) + 4 * ((X : ℝ) * Q / √u) + 2 * (√X * (Q : ℝ) ^ 2)
lemma Ť (u X Q : ℕ) (hu : 1 ≤ u) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    ń u u X Q ≤ 11520 * log X ^ 3 * Ġ X u Q := by
  let a (m : ℕ) : ℂ := ((∑ p ∈ β m,
    (if p.1 ≤ u then (0 : ℝ) else Λ p.1) * ζ p.2 : ℝ) : ℂ)
  let b (n : ℕ) : ℂ := if n ≤ u then 0 else ((μ n : ℝ) : ℂ)
  have s : ∀ Y q (χ : D q),
      Ĭ u u Y (fun n => χ (n : Z q)) =
        ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q) := by
    intro Y q χ; unfold Ĭ Ċ
    simp_rw [b5, Ê, Ë, Å]
    rw [← č (fun m n => a m * b n * χ ((m * n : ℕ) : Z q)) Y]
    refine Θ rfl fun k _ => Θ rfl fun p hp => ?_
    rw [(γ.1 hp).1]; dsimp [a, b]; by_cases h : p.2 ≤ u <;> simp [h]
  have d : ń u u X Q = ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q)‖) := by
    unfold ń Ć; simp_rw [s]
  rw [d]
  have e : ∀ m ≤ u, a m = 0 := fun m hm => by
    dsimp [a]; rw [Complex.ofReal_eq_zero]; refine Ç fun p hp => ?_
    have : p.1 ≤ u := ((Ö p.1 (Á (η hp))).trans_eq (γ.1 hp).1).trans hm
    simp [this]
  refine ţ a b X Q hX hQ (fun k => u < 2 * 2 ^ k ∧ u < X / 2 ^ k)
    (e 1 hu) ?_ ?_ ?_ (Ġ X u Q) (by unfold Ġ; positivity) ?_
  · intro m _
    have v : 0 ≤ ∑ p ∈ β m, (if p.1 ≤ u then (0 : ℝ) else Λ p.1) * ζ p.2 :=
      Æ fun p hp => by by_cases h : p.1 ≤ u <;> simp [h, Μ (η hp)]
    have r : ∑ p ∈ β m, (if p.1 ≤ u then (0 : ℝ) else Λ p.1) * ζ p.2 ≤ log m := by
      calc _ ≤ ∑ p ∈ β m, Λ p.1 * ζ p.2 :=
            Ξ fun p hp => by by_cases h : p.1 ≤ u <;> simp [h, Μ (η hp)]
        _ = (Λ * ζ) m := (θ (f := Λ) (g := ζ) (n := m)).symm
        _ = log m := by rw [Ù]; rfl
    simpa only [a, É, norm_eq_abs, ψ v] using r
  · intro n _ _; dsimp [b]; by_cases h : n ≤ u
    · simp [h]
    · rw [if_neg h]; rcases Κ n with h0 | h0 | h0 <;> simp [h0]
  · intro k _ x m _ z n _ y
    by_cases w : u < 2 * 2 ^ k
    · simp [b, show n ≤ u by omega]
    · simp [e m (by omega)]
  · intro k _ ⟨w, h2⟩
    have t : ((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) ≤ X := by exact_mod_cast (show 2 ^ k * (X / 2 ^ k) ≤ X by simpa [Ð] using Nat.div_mul_le_self X (2 ^ k))
    have c : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    have j : 4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * (Q : ℝ) ^ 2 ≤ 4 * ((X : ℝ) * Q / √u) ^ 2 := by
      have o : ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * u ≤ (X : ℝ) ^ 2 := by
        calc _ ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) :=
              κ (by exact_mod_cast h2.le) (by positivity)
          _ = (((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ)) ^ 2 := by ring
          _ ≤ (X : ℝ) ^ 2 := by nlinarith [show (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) by positivity]
      have i := (le_div_iff₀ c).2 o
      rw [div_pow, mul_pow, à c.le]
      calc 4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * (Q : ℝ) ^ 2 =
            4 * (((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ)) * (Q : ℝ) ^ 2 := by ring
        _ ≤ 4 * ((X : ℝ) ^ 2 / u) * (Q : ℝ) ^ 2 := ν (κ i (by norm_num)) (Ρ _)
        _ = 4 * ((X : ℝ) ^ 2 * (Q : ℝ) ^ 2 / u) := by ring
    have ì := b6 (by positivity) c (by positivity) (by positivity) (by positivity)
      t (by exact_mod_cast w.le) (by positivity) (by positivity) j le_rfl
    unfold Ġ; linarith

def ö (_ : ℤ) : ℂ := 1
lemma ĭ
    {q : ℕ} [NeZero q] (M : ℤ) (N : ℕ) (u : (Z q)ˣ) :
    ‖î ö M N q u‖ =
      ‖ò N (ø u : ℝ)‖ := by
  have a : q ∈ Icc 1 q :=
    Ψ.2 ⟨NeZero.pos q, le_rfl⟩
  rw [Ē a
    ö M N u]
  simp [Ă, ÿ,
    ö, ò, í]
lemma ax {q : ℕ} [NeZero q] (hq : 1 < q) (u : (Z q)ˣ) :
    0 < u.1.val := by
  have a := ł u
  have c : Ne u.1.val 0 := by
    intro b
    have : q = 1 := by simpa [b] using a
    omega
  exact Á c
lemma ŭ (N : ℕ) {q : ℕ} [NeZero q]
    (hq : 1 < q) (u : (Z q)ˣ) :
    ‖ò N (ø u : ℝ)‖ ≤
      ((q : ℝ) / 2) *
        (((u.1.val : ℝ))⁻¹ + ((q - u.1.val : ℕ) : ℝ)⁻¹) := by
  have e : 0 < (q : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hq)
  have g : 0 < u.1.val := ax hq u
  have i : 0 < (u.1.val : ℝ) := by exact_mod_cast g
  have c : u.1.val < q := ZMod.val_lt u.val
  have n : u.1.val ≤ q := c.le
  have h : 0 < q - u.1.val := Nat.sub_pos_of_lt c
  have j : 0 < ((q - u.1.val : ℕ) : ℝ) := by exact_mod_cast h
  have d : (ø u : ℝ) = (u.1.val : ℝ) / (q : ℝ) := by
    unfold ø
    push_cast
    rfl
  have b : 0 < (ø u : ℝ) := by rw [d]; positivity
  have m : (ø u : ℝ) < 1 := by
    rw [d, div_lt_one e]
    exact_mod_cast c
  have o := Ĵ (N := N)
    b.ne' (by rw [abs_of_pos b]; exact m)
  apply o.trans
  rw [þ, abs_of_pos b]
  by_cases k : (ø u : ℝ) ≤ 1 - (ø u : ℝ)
  · rw [min_eq_left k, d]
    have a : 1 / (2 * ((u.1.val : ℝ) / (q : ℝ))) =
        ((q : ℝ) / 2) * (u.1.val : ℝ)⁻¹ := by
      field_simp [e.ne', i.ne']
    rw [a]
    exact κ
      (le_add_of_nonneg_right (inv_nonneg.2 j.le)) (by positivity)
  · rw [min_eq_right (le_of_not_ge k), d]
    have f : 1 - (u.1.val : ℝ) / (q : ℝ) =
        ((q - u.1.val : ℕ) : ℝ) / (q : ℝ) := by
      rw [Nat.cast_sub n]
      field_simp [e.ne']
    rw [f]
    have a : 1 / (2 * (((q - u.1.val : ℕ) : ℝ) / (q : ℝ))) =
        ((q : ℝ) / 2) * ((q - u.1.val : ℕ) : ℝ)⁻¹ := by
      field_simp [e.ne', j.ne']
    rw [a]
    exact κ
      (le_add_of_nonneg_left (inv_nonneg.2 i.le)) (by positivity)
def ĉ (q a : ℕ) : ℝ :=
  ((q : ℝ) / 2) * (((a : ℝ))⁻¹ + ((q - a : ℕ) : ℝ)⁻¹)
def ũ (q : ℕ) : Finset ℕ :=
  univ.image fun u : (Z q)ˣ => u.1.val
lemma aq {q : ℕ} [NeZero q] (hq : 1 < q) :
    ũ q ⊆ Ico 1 q := by
  intro a ha
  rw [ũ] at ha
  rcases Finset.mem_image.1 ha with ⟨u, hu, rfl⟩
  exact mem_Ico.2 ⟨ax hq u, ZMod.val_lt u.val⟩
lemma Ś {q : ℕ} [NeZero q] :
    ∑ u : (Z q)ˣ, ĉ q u.1.val =
      ∑ a ∈ ũ q, ĉ q a := by
  rw [ũ]
  symm
  apply sum_image
  intro u hu v hv b
  apply Units.ext
  exact ZMod.val_injective q b
lemma Ů (q : ℕ) (hq : 1 ≤ q) :
    ∑ a ∈ Ico 1 q, ĉ q a =
      (q : ℝ) * (harmonic (q - 1) : ℝ) := by
  have d :
      (∑ a ∈ Ico 1 q, ((q - a : ℕ) : ℝ)⁻¹) =
        ∑ a ∈ Ico 1 q, (a : ℝ)⁻¹ := by
    simpa using
      (Finset.sum_Ico_reflect (fun a : ℕ => (a : ℝ)⁻¹) 1
        (m := q) (n := q) (by omega))
  have c : Ico 1 q = Icc 1 (q - 1) := by
    ext a
    simp only [mem_Ico, Ψ]
    omega
  have b :
      (∑ a ∈ Ico 1 q, (a : ℝ)⁻¹) =
        (harmonic (q - 1) : ℝ) := by
    rw [c, harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  unfold ĉ
  rw [← Ä]
  rw [È]
  rw [d, b]
  ring
lemma ť (M : ℤ) (N : ℕ)
    {q : ℕ} [NeZero q] (hq : 1 < q) :
    ∑ u : (Z q)ˣ,
        ‖î ö M N q u‖ ≤
      (q : ℝ) * (harmonic (q - 1) : ℝ) := by
  calc
    (∑ u : (Z q)ˣ,
        ‖î ö M N q u‖) =
        ∑ u : (Z q)ˣ, ‖ò N (ø u : ℝ)‖ := by
      apply Θ rfl
      intro u hu
      exact ĭ M N u
    _ ≤ ∑ u : (Z q)ˣ, ĉ q u.1.val := by
      apply Ξ
      intro u hu
      exact ŭ N hq u
    _ = ∑ a ∈ ũ q, ĉ q a :=
      Ś
    _ ≤ ∑ a ∈ Ico 1 q, ĉ q a := by
      apply Φ (aq hq)
      intro a c b
      unfold ĉ
      positivity
    _ = (q : ℝ) * (harmonic (q - 1) : ℝ) :=
      Ů q hq.le
lemma Ż (q : ℕ) (hq : 1 < q) :
    (harmonic (q - 1) : ℝ) ≤ 2 * log (2 * (q : ℝ)) := by
  have g : 1 ≤ q := hq.le
  have b : 0 < q - 1 := Nat.sub_pos_of_lt hq
  have c : 0 < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast b
  have d : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.sub_le q 1
  have f : log ((q - 1 : ℕ) : ℝ) ≤ log (q : ℝ) :=
    Γ c d
  have i : 0 ≤ log (q : ℝ) := Ý (by exact_mod_cast g)
  have e : (1 / 2 : ℝ) ≤ log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have a : log (2 * (q : ℝ)) =
      log 2 + log (q : ℝ) := by
    rw [Þ (by norm_num : Ne (2 : ℝ) 0)]
    exact_mod_cast (Ò (lt_trans Nat.zero_lt_one hq))
  calc
    (harmonic (q - 1) : ℝ) ≤ 1 + log ((q - 1 : ℕ) : ℝ) :=
      harmonic_le_one_add_log (q - 1)
    _ ≤ 2 * log (2 * (q : ℝ)) := by
      rw [a]
      linarith
lemma aa (M : ℤ) (N : ℕ)
    {q : ℕ} [NeZero q] (hq : 1 < q) :
    ∑ u : (Z q)ˣ,
        ‖î ö M N q u‖ ≤
      2 * (q : ℝ) * log (2 * (q : ℝ)) := by
  calc
    _ ≤ (q : ℝ) * (harmonic (q - 1) : ℝ) :=
      ť M N hq
    _ ≤ (q : ℝ) * (2 * log (2 * (q : ℝ))) := by
      exact κ (Ż q hq) (by positivity)
    _ = 2 * (q : ℝ) * log (2 * (q : ℝ)) := by ring
lemma Ņ (M : ℤ) (N : ℕ)
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : D q) :
    ‖ù
        (î ö M N q) χ‖ ≤
      2 * (q : ℝ) * log (2 * (q : ℝ)) := by
  unfold ù
  calc
    ‖∑ u : (Z q)ˣ,
        î ö M N q u *
          χ (u : Z q)‖ ≤
        ∑ u : (Z q)ˣ,
          ‖î ö M N q u *
            χ (u : Z q)‖ := ς _ _
    _ = ∑ u : (Z q)ˣ,
        ‖î ö M N q u‖ := by
      apply Θ rfl
      intro u hu
      rw [Ã, DirichletCharacter.unit_norm_eq_one, mul_one]
    _ ≤ _ := aa M N hq
lemma bn {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : D q}
    (g : IsPrimitive χ) (M : ℤ) (N : ℕ) :
    ‖ô ö M N q χ‖ ≤
      2 * √ (q : ℝ) * log (2 * (q : ℝ)) := by
  have d : IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact g
  have b : 0 ≤ (q : ℝ) := by positivity
  have c : 0 < √ (q : ℝ) := sqrt_pos.2 (by
    exact_mod_cast (lt_trans Nat.zero_lt_one hq))
  have f : ‖gaussSum χ⁻¹ Ε‖ = √ (q : ℝ) := by
    have i := ļ d
    nlinarith [à b, Ο (gaussSum χ⁻¹ Ε),
      Τ (q : ℝ)]
  have a := congrArg norm
    (ĵ g ö M N)
  rw [Ã, f] at a
  have h := Ņ M N hq χ⁻¹
  have e :
      √ (q : ℝ) *
          ‖ô ö M N q χ‖ ≤
        √ (q : ℝ) *
          (2 * √ (q : ℝ) * log (2 * (q : ℝ))) := by
    calc
      _ = ‖ù
          (î ö M N q) χ⁻¹‖ := a
      _ ≤ 2 * (q : ℝ) * log (2 * (q : ℝ)) := h
      _ = √ (q : ℝ) *
          (2 * √ (q : ℝ) * log (2 * (q : ℝ))) := by
        let L : ℝ := log (2 * (q : ℝ))
        change 2 * (q : ℝ) * L =
          √ (q : ℝ) * (2 * √ (q : ℝ) * L)
        calc
          2 * (q : ℝ) * L =
              2 * (√ (q : ℝ) * √ (q : ℝ)) * L := by
            rw [é b]
          _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_left c).1 e

lemma a0 {q : ℕ} (hq : 1 < q) {χ : D q}
    (a : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ (n : Z q)‖ ≤ 2 * √q * log (2 * q) := by
  have : NeZero q := ⟨by omega⟩
  have h := bn hq a 0 N
  have b : ô ö 0 N q χ = ∑ n ∈ Icc 1 N, χ (n : Z q) := by
    change ñ (fun _ => (1 : ℂ)) N q χ = _
    simpa using Ě (fun _ => (1 : ℂ)) N q χ
  rwa [b] at h

lemma ar {q : ℕ} (hq : 1 < q) {χ : D q}
    (e : χ.IsPrimitive) {L X : ℕ} (o : L ≤ X) :
    ‖∑ n ∈ Icc 1 L, (log n : ℂ) * χ (n : Z q)‖ ≤
      4 * √q * log (2 * q) * log ((X + 1 : ℕ) : ℝ) := by
  let S (k : ℕ) : ℂ := ∑ n ∈ Icc 1 k, χ (n : Z q)
  let PV : ℝ := 2 * √q * log (2 * q)
  have i : 0 ≤ PV := by
    have : (1 : ℝ) ≤ 2 * q := by exact_mod_cast (show 1 ≤ 2 * q by omega)
    dsimp [PV]; have := Ý this; positivity
  have g : ∀ k : ℕ, ‖S k‖ ≤ PV := fun k => a0 hq e k
  have a : ∀ k : ℕ, ∑ n ∈ Icc 1 k, (log n : ℂ) * χ (n : Z q) =
      (log k : ℂ) * S k - ∑ j ∈ Icc 1 (k - 1), ((log ((j + 1 : ℕ) : ℝ) - log j : ℝ) : ℂ) * S j := by
    intro k; induction k with
    | zero => simp [S]
    | succ k ih =>
      rcases k with _ | k
      · simp [S]
      · rw [sum_Icc_succ_top (by omega), ih]
        have f : χ ((k + 1 + 1 : ℕ) : Z q) = S (k + 2) - S (k + 1) := by
          dsimp [S]; rw [sum_Icc_succ_top (by omega)]; ring
        rw [f, show k + 1 + 1 - 1 = (k + 1 - 1) + 1 by omega,
          sum_Icc_succ_top (by omega), show k + 1 - 1 + 1 = k + 1 by omega]
        push_cast; ring
  have c : ∀ k : ℕ, 1 ≤ k → ∑ j ∈ Icc 1 (k - 1), (log ((j + 1 : ℕ) : ℝ) - log j) = log k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · rw [show k + 1 + 1 - 1 = (k + 1 - 1) + 1 by omega, sum_Icc_succ_top (by omega),
          ih (by omega), show k + 1 - 1 + 1 = k + 1 by omega]; ring
  rcases L with _ | L
  · simp only [show Icc 1 0 = ∅ by decide, sum_empty, norm_zero]
    exact τ (by dsimp [PV] at i; linarith) (ω (X + 1))
  · rw [a (L + 1)]
    have b : log ((L + 1 : ℕ) : ℝ) ≤ log ((X + 1 : ℕ) : ℝ) :=
      Γ (by positivity) (by exact_mod_cast (show L + 1 ≤ X + 1 by omega))
    have p : ‖(log ((L + 1 : ℕ) : ℝ) : ℂ) * S (L + 1)‖ ≤ log ((L + 1 : ℕ) : ℝ) * PV := by
      rw [Ã, É, norm_eq_abs, ψ (ω _)]
      exact κ (g _) (ω _)
    have r : ‖∑ j ∈ Icc 1 L, ((log ((j + 1 : ℕ) : ℝ) - log j : ℝ) : ℂ) * S j‖ ≤ log ((L + 1 : ℕ) : ℝ) * PV := by
      calc _ ≤ ∑ j ∈ Icc 1 L, ‖((log ((j + 1 : ℕ) : ℝ) - log j : ℝ) : ℂ) * S j‖ := ς _ _
        _ ≤ ∑ j ∈ Icc 1 L, (log ((j + 1 : ℕ) : ℝ) - log j) * PV := by
          refine Ξ fun j hj => ?_
          have d : 0 ≤ log ((j + 1 : ℕ) : ℝ) - log j := by
            have m : 0 < j := by have := (Ψ.1 hj).1; omega
            have := Γ (show (0 : ℝ) < j by exact_mod_cast m) (show (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ j)
            linarith
          rw [Ã, É, norm_eq_abs, ψ d]
          exact κ (g j) d
        _ = (∑ j ∈ Icc 1 L, (log ((j + 1 : ℕ) : ℝ) - log j)) * PV := (Å ..).symm
        _ = log ((L + 1 : ℕ) : ℝ) * PV := by
          have h := c (L + 1) (by omega)
          simp only [Nat.add_sub_cancel] at h; rw [h]
    calc _ ≤ ‖(log ((L + 1 : ℕ) : ℝ) : ℂ) * S (L + 1)‖ + ‖∑ j ∈ Icc 1 L, ((log ((j + 1 : ℕ) : ℝ) - log j : ℝ) : ℂ) * S j‖ := norm_sub_le _ _
      _ ≤ 2 * PV * log ((L + 1 : ℕ) : ℝ) := by linarith
      _ ≤ 2 * PV * log ((X + 1 : ℕ) : ℝ) := κ b (by positivity)
      _ = 4 * √q * log (2 * q) * log ((X + 1 : ℕ) : ℝ) := by dsimp [PV]; ring

def ó (u v m : ℕ) : ℝ :=
  ∑ p ∈ β m,
    (if p.1 ≤ u then Λ p.1 else 0) * (if p.2 ≤ v then μ p.2 else 0)

lemma Ħ (u v m : ℕ) :
    |ó u v m| ≤ log m := by
  calc |ó u v m|
      ≤ ∑ p ∈ β m, |(if p.1 ≤ u then Λ p.1 else 0) * (if p.2 ≤ v then μ p.2 else 0)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ β m, Λ p.1 * ζ p.2 := by
        refine Ξ fun p hp => ?_
        have a : |if p.1 ≤ u then Λ p.1 else 0| ≤ Λ p.1 := by
          by_cases h : p.1 ≤ u <;> simp [h, ψ Ζ]
        have b : |if p.2 ≤ v then μ p.2 else 0| ≤ 1 := by
          by_cases h : p.2 ≤ v
          · rw [if_pos h]; rcases Κ p.2 with h0 | a' | b'
            · simp [h0]
            · simp [a']
            · simp [b']
          · simp [h]
        have c : ζ p.2 = 1 := by
          simp [Μ (η hp)]
        rw [abs_mul, c, mul_one]
        exact (σ a b (abs_nonneg _) Ζ).trans (by simp)
    _ = (Λ * ζ) m :=
        (θ (f := Λ) (g := ζ) (n := m)).symm
    _ = log m := by rw [Ù]; rfl

def ć (u v Y q : ℕ) (χ : D q) : ℂ :=
  ∑ m ∈ (Icc 1 Y).filter (fun m => u < m), ∑ n ∈ Icc 1 (Y / m),
    (ó u v m : ℂ) * χ ((m * n : ℕ) : Z q)

def ý (u v X q : ℕ) (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y => ‖ć u v Y q χ‖
def ķ (u v X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ý u v X q χ
def ħ (X u Q : ℕ) : ℝ :=
  2 * (X : ℝ) + 2 * ((X : ℝ) * Q / √u) + 2 * ((u : ℝ) * √X * Q) + 2 * (√X * (Q : ℝ) ^ 2)

lemma Š (u X Q : ℕ) (hu : 1 ≤ u) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    ķ u u X Q ≤ 11520 * log X ^ 3 * ħ X u Q := by
  let a (m : ℕ) : ℂ := if u < m then (ó u u m : ℂ) else 0
  have i : ∀ Y q (χ : D q),
      ć u u Y q χ =
        ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * 1 * χ ((m * n : ℕ) : Z q) := by
    intro Y q χ; unfold ć; rw [ç]
    exact Θ rfl fun m _ => by by_cases h : u < m <;> simp [a, h]
  have c : ķ u u X Q = ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * 1 * χ ((m * n : ℕ) : Z q)‖) := by
    unfold ķ ý; simp_rw [i]
  rw [c]
  refine ţ a (fun _ => 1) X Q hX hQ (fun k => u < 2 * 2 ^ k ∧ 2 ^ k < u * u)
    (by simp [a]; omega) ?_ (fun _ _ _ => by simp) ?_ (ħ X u Q)
    (by unfold ħ; positivity) ?_
  · intro m _; dsimp [a]; by_cases h : u < m
    · rw [if_pos h, É, norm_eq_abs]; exact Ħ u u m
    · simp [h, ω]
  · intro k _ o m t s n _ _
    by_cases b : u < 2 * 2 ^ k
    · have r : ó u u m = 0 := by
        unfold ó; refine Ç fun p hp => ?_
        by_cases d : p.1 ≤ u ∧ p.2 ≤ u
        · exfalso; have := (γ.1 hp).1; have := Nat.mul_le_mul d.1 d.2; omega
        · by_cases b' : p.1 ≤ u <;> by_cases j' : p.2 ≤ u <;> simp_all
      simp [a, r]
    · simp [a, show ¬ u < m by omega]
  · intro k _ ⟨b, j⟩
    have e : ((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) ≤ X := by exact_mod_cast (show 2 ^ k * (X / 2 ^ k) ≤ X by simpa [Ð] using Nat.div_mul_le_self X (2 ^ k))
    have f : ((2 ^ k : ℕ) : ℝ) ≤ (u : ℝ) ^ 2 := by exact_mod_cast (show 2 ^ k ≤ u ^ 2 by simpa [pow_two] using j.le)
    have g : 4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * (Q : ℝ) ^ 2 ≤ 4 * ((u : ℝ) * √X * Q) ^ 2 := by
      have b' : ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) ≤ (u : ℝ) ^ 2 * X := by
        calc _ = ((2 ^ k : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ)) := by ring
          _ ≤ (u : ℝ) ^ 2 * X := σ f e (by positivity) (Ρ _)
      rw [mul_pow, mul_pow, à (by positivity)]
      nlinarith [ν b' (Ρ (Q : ℝ))]
    exact b6 (by positivity) (by exact_mod_cast (show 0 < u by omega)) (by positivity) (by positivity) (by positivity)
      e (by exact_mod_cast b.le) (by positivity) (by positivity) g le_rfl

def ġ (X q : ℕ) (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y => ‖ř Y (fun n => χ (n : Z q))‖

def bc (X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ġ X q χ

def Ĩ (X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ġ X q χ

lemma aw (Q : ℕ) (g : ∀ q, D q → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ q ∈ Icc 2 Q, ∀ χ ∈ ë q, g q χ ≤ C) :
    ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, g q χ ≤ (Q : ℝ) ^ 2 * C := by
  have a : ∀ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, g q χ ≤ (Q : ℝ) * C := by
    intro q hq
    have b : 0 < q := by have := (Ψ.1 hq).1; omega
    have : NeZero q := ⟨by omega⟩
    have c : (ë q).card ≤ (φ q) := by
      simpa only [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using
        card_le_univ (ë q)
    have d : (0 : ℝ) < (φ q) := by exact_mod_cast Nat.totient_pos.2 b
    calc _ ≤ ((q : ℝ) / (φ q)) * ∑ _chi ∈ ë q, C :=
          κ (Ξ fun χ hchi => hg q hq χ hchi) (by positivity)
      _ = ((q : ℝ) / (φ q)) * ((ë q).card * C) := by simp
      _ ≤ ((q : ℝ) / (φ q)) * ((φ q) * C) := by gcongr
      _ = (q : ℝ) * C := by field_simp
      _ ≤ (Q : ℝ) * C := ν (by exact_mod_cast (Ψ.1 hq).2) hC
  calc _ ≤ ∑ _q ∈ Icc 2 Q, (Q : ℝ) * C := Ξ a
    _ = ((Icc 2 Q).card : ℝ) * ((Q : ℝ) * C) := by simp
    _ ≤ (Q : ℝ) * ((Q : ℝ) * C) := ν (by exact_mod_cast (by simp : (Icc 2 Q).card ≤ Q)) (by positivity)
    _ = (Q : ℝ) ^ 2 * C := by ring

lemma Ŵ (u X Q : ℕ) (hu : 1 ≤ u) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    Ĩ X Q ≤
      (4 * (u : ℝ) * (Q : ℝ) ^ 2 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ)) +
      (2 * (u : ℝ) * log u * (Q : ℝ) ^ 2 * √Q * log (2 * Q) +
        11520 * log X ^ 3 * ħ X u Q) +
      (11520 * log X ^ 3 * Ġ X u Q) +
      ((u : ℝ) * (Q : ℝ) ^ 2 * log ((u + 1 : ℕ) : ℝ)) := by
  let B1 : ℝ := 4 * (u : ℝ) * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ)
  let B2 : ℝ := 2 * (u : ℝ) * log u * √Q * log (2 * Q)
  let B4 : ℝ := (u : ℝ) * log ((u + 1 : ℕ) : ℝ)
  have x : 0 ≤ log (2 * (Q : ℝ)) := Ý (by exact_mod_cast (show 1 ≤ 2 * Q by omega))
  have ô : 0 ≤ B1 + B2 + B4 := by
    dsimp [B1, B2, B4]; have := ω (X + 1); have := ω u; have := ω (u + 1); positivity
  have í : ∀ q ∈ Icc 2 Q, ∀ χ ∈ ë q,
      ġ X q χ ≤
        (B1 + B2 + B4) + ý u u X q χ + Ć u u X q χ := by
    intro q hq χ hchi
    have s : 1 < q := by have := (Ψ.1 hq).1; omega
    have r : q ≤ Q := (Ψ.1 hq).2
    have c : χ.IsPrimitive := (Ω.1 hchi).2
    let g (n : ℕ) : ℂ := χ (n : Z q)
    have v : 2 * √q * log (2 * q) ≤ 2 * √Q * log (2 * Q) := by
      have := Υ (show (q : ℝ) ≤ Q by exact_mod_cast r)
      have := Γ (by positivity) (show 2 * (q : ℝ) ≤ 2 * Q by exact_mod_cast Nat.mul_le_mul_left 2 r)
      have := Ý (show (1 : ℝ) ≤ 2 * q by exact_mod_cast (show 1 ≤ 2 * q by omega))
      gcongr
    refine sup'_le _ _ fun Y hY => ?_
    have ð : Y ≤ X := Õ (υ.1 hY)
    let Fc := (Icc 1 Y).filter (fun m => m ≤ u)
    have a : (Fc.card : ℝ) ≤ u := by
      exact_mod_cast ((card_le_card fun m b => Ψ.2 ⟨(Ψ.1 (Ω.1 b).1).1, (Ω.1 b).2⟩).trans (by simp : (Icc 1 u).card ≤ u))
    have z : ř Y g = ľ u Y g - Ł u u Y g + Ĭ u u Y g + Ź u Y g := by
      unfold ř ľ Ł Ĭ Ź Ċ
      simp_rw [← sum_sub_distrib, ← È]
      refine Θ rfl fun n _ => ?_
      have h : Λ n = ģ u n - Ĥ u u n + ĥ u u n + Đ u n := by
        simpa [sub_eq_add_neg] using congrFun (congrArg DFunLike.coe (ap u u)) n
      rw [h]; push_cast; ring
    have ú : ‖ľ u Y g‖ ≤ B1 := by
      have i : ľ u Y g = ∑ m ∈ Fc, (μ m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), (log n : ℂ) * g n := by
        unfold ľ Ċ; simp_rw [b3, Ê, Ë, Å]
        have d : ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal, ((if p.1 ≤ u then μ p.1 else 0 : ℝ) : ℂ) * (log p.2 : ℂ) * g k =
            ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal, ((if p.1 ≤ u then μ p.1 else 0 : ℝ) : ℂ) * (log p.2 : ℂ) * g (p.1 * p.2) :=
          Θ rfl fun k _ => Θ rfl fun p hp => by rw [(γ.1 hp).1]
        rw [d, č (fun m n => ((if m ≤ u then μ m else 0 : ℝ) : ℂ) * (log n : ℂ) * g (m * n)) Y,
          ç]
        refine Θ rfl fun m _ => ?_
        by_cases b : m ≤ u
        · simp only [b, ↓reduceIte, Ä]; refine Θ rfl fun n _ => ?_; dsimp only [g]; rw [Ó, map_mul]; ring
        · simp [b]
      rw [i]
      calc _ ≤ ∑ m ∈ Fc, ‖(μ m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), (log n : ℂ) * g n‖ := ς _ _
        _ ≤ ∑ _m ∈ Fc, (4 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ)) := Ξ fun m _ => by
          rw [Ã, Ã]
          have ì : ‖(μ m : ℂ)‖ ≤ 1 := by rcases Κ m with h0 | h0 | h0 <;> simp [h0]
          have o : ‖∑ n ∈ Icc 1 (Y / m), (log n : ℂ) * g n‖ ≤ 4 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ) := by
            have := ar s c ((Nat.div_le_self Y m).trans ð)
            have := ω (X + 1)
            calc _ ≤ 2 * (2 * √q * log (2 * q)) * log ((X + 1 : ℕ) : ℝ) := by dsimp only [g]; linarith
              _ ≤ 2 * (2 * √Q * log (2 * Q)) * log ((X + 1 : ℕ) : ℝ) := by gcongr
              _ = _ := by ring
          have ñ : ‖(μ m : ℂ)‖ * ‖g m‖ ≤ 1 :=
            (σ ì (Ν χ _) (Ο _) zero_le_one).trans (by norm_num)
          exact (σ ñ o (Ο _) zero_le_one).trans (by linarith)
        _ ≤ B1 := by
          simp only [sum_const, ê]
          exact (ν a (by have := ω (X + 1); positivity)).trans_eq (by dsimp [B1]; ring)
    have ù : ‖Ł u u Y g‖ ≤ B2 + ý u u X q χ := by
      have i : Ł u u Y g = (∑ m ∈ Fc, (ó u u m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), g n) + ć u u Y q χ := by
        unfold Ł Ċ; simp_rw [b4, Ê, Ë, Å]
        have d : ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal,
            ((∑ f ∈ p.1.divisorsAntidiagonal, (if f.1 ≤ u then Λ f.1 else 0) * (if f.2 ≤ u then μ f.2 else 0) : ℝ) : ℂ) *
              (ζ p.2 : ℂ) * g k =
            ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal, (ó u u p.1 : ℂ) * g (p.1 * p.2) :=
          Θ rfl fun k _ => Θ rfl fun p hp => by
            have õ : ζ p.2 = 1 := by simp [Μ (η hp)]
            rw [(γ.1 hp).1, õ]; simp [ó]
        rw [d, č (fun m n => (ó u u m : ℂ) * g (m * n)) Y,
          ← sum_filter_add_sum_filter_not (Icc 1 Y) (fun m => m ≤ u)]
        congr 1
        · refine Θ rfl fun m _ => ?_; rw [Ä]; refine Θ rfl fun n _ => ?_; dsimp [g]; rw [Ó, map_mul]; ring
        · unfold ć; congr 1; ext m; simp only [Ω, not_le]
      rw [i]
      have î : ‖∑ m ∈ Fc, (ó u u m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), g n‖ ≤ B2 := by
        calc _ ≤ ∑ m ∈ Fc, ‖(ó u u m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), g n‖ := ς _ _
          _ ≤ ∑ _m ∈ Fc, (log u * (2 * √Q * log (2 * Q))) := Ξ fun m b => by
            rw [Ã, Ã]
            have ö : ‖(ó u u m : ℂ)‖ ≤ log u := by
              rw [É, norm_eq_abs]
              exact (Ħ u u m).trans (Γ (by exact_mod_cast (Ψ.1 (Ω.1 b).1).1) (by exact_mod_cast (Ω.1 b).2))
            have w : ‖∑ n ∈ Icc 1 (Y / m), g n‖ ≤ 2 * √Q * log (2 * Q) := (a0 s c (Y / m)).trans v
            exact (σ (σ ö (Ν χ _) (Ο _) (ω u)) w (Ο _) (by have := ω u; positivity)).trans_eq (by ring)
          _ ≤ B2 := by
            simp only [sum_const, ê]
            exact (ν a (by have := ω u; positivity)).trans_eq (by dsimp [B2]; ring)
      exact (ä _ _).trans (add_le_add î (ã (f := fun y => ‖ć u u y q χ‖) hY))
    have ø : ‖Ĭ u u Y g‖ ≤ Ć u u X q χ :=
      ã (f := fun y => ‖Ĭ u u y g‖) hY
    have ü : ‖Ź u Y g‖ ≤ B4 := by
      unfold Ź Ċ
      calc _ ≤ ∑ n ∈ Icc 1 Y, ‖(Đ u n : ℂ) * g n‖ := ς _ _
        _ = ∑ n ∈ Fc, ‖(Λ n : ℂ) * g n‖ := by
          rw [ç]; refine Θ rfl fun n _ => ?_
          change ‖((if n ≤ u then Λ n else 0 : ℝ) : ℂ) * _‖ = _; by_cases h : n ≤ u <;> simp [h]
        _ ≤ ∑ _n ∈ Fc, log ((u + 1 : ℕ) : ℝ) := Ξ fun n hn => by
          rw [Ã, É, norm_eq_abs, ψ Ζ]
          have d : Λ n ≤ log ((u + 1 : ℕ) : ℝ) :=
            Η.trans (Γ (by exact_mod_cast (Ψ.1 (Ω.1 hn).1).1) (by exact_mod_cast Nat.le_succ_of_le (Ω.1 hn).2))
          exact (σ d (Ν χ _) (Ο _) (ω _)).trans (by simp)
        _ ≤ B4 := by simp only [sum_const, ê]; exact ν a (ω _)
    rw [z]
    have := ä (ľ u Y g - Ł u u Y g + Ĭ u u Y g) (Ź u Y g)
    have := ä (ľ u Y g - Ł u u Y g) (Ĭ u u Y g)
    have := norm_sub_le (ľ u Y g) (Ł u u Y g)
    linarith
  have ò := aw Q (fun _ _ => B1 + B2 + B4) (B1 + B2 + B4) ô (fun _ _ _ _ => le_refl _)
  have e : Icc 2 Q ⊆ Icc 1 Q := fun q hq => Ψ.2 ⟨by have := (Ψ.1 hq).1; omega, (Ψ.1 hq).2⟩
  have t : ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ý u u X q χ ≤ ķ u u X Q :=
    Φ e fun q _ _ => τ (by positivity) (Æ fun χ _ =>
      (Ο _).trans (ã (f := fun y => ‖ć u u y q χ‖) (υ.2 (Nat.succ_pos X))))
  have j : ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, Ć u u X q χ ≤ ń u u X Q :=
    Φ e fun q _ _ => τ (by positivity) (Æ fun χ _ =>
      (Ο _).trans (ã (f := fun y => ‖Ĭ u u y (fun n => χ (n : Z q))‖) (υ.2 (Nat.succ_pos X))))
  have ï : Ĩ X Q ≤
      (∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ _chi ∈ ë q, (B1 + B2 + B4)) +
      (∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ý u u X q χ) +
      (∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, Ć u u X q χ) := by
    unfold Ĩ
    calc _ ≤ ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
            ((B1 + B2 + B4) + ý u u X q χ + Ć u u X q χ) :=
          Ξ fun q hq => κ (Ξ fun χ hchi => í q hq χ hchi) (by positivity)
      _ = _ := by simp only [È, mul_add]
  have þ := t.trans (Š u X Q hu hX hQ)
  have û := j.trans (Ť u X Q hu hX hQ)
  have ÿ : (Q : ℝ) ^ 2 * (B1 + B2 + B4) =
      4 * (u : ℝ) * (Q : ℝ) ^ 2 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ) +
      2 * (u : ℝ) * log u * (Q : ℝ) ^ 2 * √Q * log (2 * Q) +
      (u : ℝ) * (Q : ℝ) ^ 2 * log ((u + 1 : ℕ) : ℝ) := by dsimp [B1, B2, B4]; ring
  linarith

set_option maxHeartbeats 800000 in
lemma Ū (X Q : ℕ) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    Ĩ X Q ≤
      (400000 * log ((X : ℝ) * Q) ^ 3) *
        ((X : ℝ) + (X : ℝ) ^ (5 / 6 : ℝ) * Q + (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2) := by
  let L : ℝ := log ((X : ℝ) * Q)
  let S : ℝ := (X : ℝ) + (X : ℝ) ^ (5 / 6 : ℝ) * Q + (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2
  have Ā : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have o : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have a : (0 : ℝ) < X := by linarith
  have j : (0 : ℝ) < Q := by linarith
  have i : 0 ≤ S := by dsimp [S]; positivity
  have ö : (1 / 2 : ℝ) ≤ L := by
    have ú : (1 / 2 : ℝ) ≤ log 2 := by have := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num); norm_num at this; linarith
    exact ú.trans (Γ (by norm_num) (by nlinarith))
  have m : 0 ≤ L := by linarith
  have k : log X ≤ L := Γ a (by nlinarith)
  have p : log (2 * Q) ≤ L := Γ (by positivity) (by nlinarith)
  have e : log ((X + 1 : ℕ) : ℝ) ≤ 2 * L := by
    have ù : log 2 ≤ L := Γ (by norm_num) (by nlinarith)
    calc log ((X + 1 : ℕ) : ℝ) ≤ log (2 * X) := Γ (by positivity) (by push_cast; linarith)
      _ = log 2 + log X := Þ (by norm_num) a.ne'
      _ ≤ 2 * L := by linarith
  have d : √X = (X : ℝ) ^ (1 / 2 : ℝ) := ß X
  have t : (X : ℝ) ≤ S := by dsimp [S]; linarith [show 0 ≤ (X : ℝ) ^ (5 / 6 : ℝ) * Q by positivity, show 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2 by positivity]
  have b : √X * (Q : ℝ) ^ 2 ≤ S := by rw [d]; dsimp [S]; linarith [show 0 ≤ (X : ℝ) ^ (5 / 6 : ℝ) * Q by positivity]
  have c : (X : ℝ) ^ (5 / 6 : ℝ) * Q ≤ S := by dsimp [S]; linarith [show 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2 by positivity]
  have ì : L ^ 2 ≤ 2 * L ^ 3 := by nlinarith [Ρ L]
  by_cases ă : X ≤ Q ^ 2
  · have ę : (X : ℝ) ≤ (Q : ℝ) ^ 2 := by exact_mod_cast ă
    have s := ğ X 1 X Q (fun _ => 1) (fun n => (Λ n : ℂ)) hX hQ
    rw [û, û] at s
    have ø : ą (fun _ => (1 : ℂ)) 1 = 1 := by simp [ą]
    have ó : ą (fun n => (Λ n : ℂ)) X ≤ X * log X ^ 2 := by
      calc ∑ n ∈ Icc 1 X, ‖(Λ n : ℂ)‖ ^ 2 ≤ ∑ _n ∈ Icc 1 X, log X ^ 2 := Ξ fun n hn => by
            have ú : ‖(Λ n : ℂ)‖ ≤ log X := by
              rw [É, norm_eq_abs, ψ Ζ]
              exact Η.trans (Γ (by exact_mod_cast (Ψ.1 hn).1) (by exact_mod_cast (Ψ.1 hn).2))
            nlinarith [Ο (Λ n : ℂ)]
        _ = _ := by simp
    have Č : ∑ q' ∈ Icc 1 Q, ((q' : ℝ) / q'.totient) * ∑ χ ∈ ë q',
        Ė (fun _ => 1) (fun n => (Λ n : ℂ)) 1 X X χ = bc X Q :=
      Θ rfl fun q' _ => congrArg _ (Θ rfl fun χ _ =>
        sup'_congr (H := by simp) rfl fun Y hY => congrArg norm (by
          have Ě := Õ (υ.1 hY)
          simp only [ð, ř, one_mul, Icc_self, sum_singleton]
          rw [← ç]; congr 1; ext n; simp only [Ω, Ψ]; omega))
    rw [Č, ø, Nat.cast_one, mul_one] at s
    have ú : √(36 * (1 + (Q : ℝ) ^ 2)) ≤ 9 * Q := sqrt_le_iff.2 ⟨by positivity, by nlinarith [Ρ ((Q : ℝ) - 1)]⟩
    have ù : √(36 * ((X : ℝ) + (Q : ℝ) ^ 2) * ą (fun n => (Λ n : ℂ)) X) ≤ 9 * Q * √X * log X := by
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc _ ≤ 36 * (2 * (Q : ℝ) ^ 2) * ((X : ℝ) * log X ^ 2) := σ (by linarith) ó (by unfold ą; positivity) (by positivity)
        _ ≤ 81 * (Q : ℝ) ^ 2 * X * log X ^ 2 := by nlinarith [τ (Ρ (Q : ℝ)) (τ a.le (Ρ (log X)))]
        _ = _ := by rw [mul_pow, mul_pow, mul_pow, à a.le]; ring
    have Ĉ : 16 + 4 * log ((X : ℝ) + 1) ≤ 40 * L := by have : log ((X : ℝ) + 1) ≤ 2 * L := (by simpa [Nat.cast_add, Nat.cast_one] using e); linarith
    have ü : √(36 * (1 + (Q : ℝ) ^ 2)) * √(36 * ((X : ℝ) + (Q : ℝ) ^ 2) * ą (fun n => (Λ n : ℂ)) X) ≤ 81 * S * L := by
      calc _ ≤ (9 * Q) * (9 * Q * √X * log X) := σ ú ù (Τ _) (by positivity)
        _ = 81 * (√X * (Q : ℝ) ^ 2) * log X := by ring
        _ ≤ _ := by nlinarith [σ b k (ω X) i]
    have ď : Ĩ X Q ≤ bc X Q :=
      Φ (fun q hq => Ψ.2 ⟨by have := (Ψ.1 hq).1; omega, (Ψ.1 hq).2⟩)
        (fun q _ _ => τ (by positivity) (Æ fun χ _ =>
          (Ο _).trans (ã (f := fun y => ‖ř y (fun n => χ (n : Z q))‖) (υ.2 (Nat.succ_pos X)))))
    calc Ĩ X Q ≤ (40 * L) * (81 * S * L) := ď.trans (s.trans (σ Ĉ ü (by positivity) (by positivity)))
      _ = 3240 * S * L ^ 2 := by ring
      _ ≤ 3240 * S * (2 * L ^ 3) := κ ì (by positivity)
      _ ≤ _ := by nlinarith [τ i (å m 3)]
  have g : ∀ r : ℝ, 1 ≤ r → r ≤ X →
      r * (Q : ℝ) ^ 2 * √Q ≤ S → (X : ℝ) * Q / √r ≤ 2 * S → r * √X * Q ≤ S →
      Ĩ X Q ≤ (400000 * L ^ 3) * S := by
    intro r ô Ċ ċ Ď ĉ
    let u : ℕ := Nat.ceil r
    have ā : 0 < r := by linarith only [ô]
    have w : r ≤ u := Nat.le_ceil r
    have ï : (u : ℝ) ≤ 2 * r := by have := Nat.ceil_lt_add_one ā.le; linarith only [this, ô]
    have Ē : 1 ≤ u := Ô.2 fun h => by have : (u : ℝ) = 0 := (by simp [h]); linarith only [this, ô, w]
    have ÿ : u ≤ X := Nat.ceil_le.2 Ċ
    have Ă : (u : ℝ) * (Q : ℝ) ^ 2 * √Q ≤ 2 * S :=
      (ν (ν ï (Ρ _)) (Τ _)).trans (by linarith only [ċ])
    have č : (X : ℝ) * Q / √u ≤ 2 * S :=
      (div_le_div_of_nonneg_left (by positivity) (sqrt_pos.2 ā) (Υ w)).trans Ď
    have Ę : (u : ℝ) * √X * Q ≤ 2 * S :=
      (ν (ν ï (Τ _)) j.le).trans (by linarith only [ĉ])
    have ñ := Ŵ u X Q Ē hX hQ
    dsimp [ħ, Ġ] at ñ
    have ý : log u ≤ L := (Γ (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast ÿ)).trans k
    have z : log ((u + 1 : ℕ) : ℝ) ≤ 2 * L := (Γ (by positivity) (by exact_mod_cast Nat.add_le_add_right ÿ 1)).trans e
    have õ : (u : ℝ) * (Q : ℝ) ^ 2 ≤ 2 * S :=
      le_trans (by simpa using κ (by simpa using Υ o : (1 : ℝ) ≤ √Q) (by positivity : (0 : ℝ) ≤ (u : ℝ) * (Q : ℝ) ^ 2)) Ă
    have v : S * L ^ 2 ≤ 2 * (S * L ^ 3) := by have := κ ì i; linarith only [this]
    have þ : S * L ≤ 4 * (S * L ^ 3) := by have := κ (show L ≤ 4 * L ^ 3 by nlinarith only [ö, Ρ L]) i; linarith only [this]
    have ù : (u : ℝ) * (Q : ℝ) ^ 2 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ) ≤ 8 * (S * L ^ 3) := by
      have ć : log (2 * Q) * log ((X + 1 : ℕ) : ℝ) ≤ 2 * L ^ 2 := by
        have := σ p e (ω (X + 1)) m; linarith only [this, show L * (2 * L) = 2 * L ^ 2 by ring]
      have î := σ Ă ć (τ (Ý (by linarith only [o])) (ω (X + 1))) (by positivity)
      linarith only [î, show (u : ℝ) * (Q : ℝ) ^ 2 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ) = ((u : ℝ) * (Q : ℝ) ^ 2 * √Q) * (log (2 * Q) * log ((X + 1 : ℕ) : ℝ)) by ring, v]
    have ē : (u : ℝ) * log u * (Q : ℝ) ^ 2 * √Q * log (2 * Q) ≤ 4 * (S * L ^ 3) := by
      have ć : log u * log (2 * Q) ≤ L ^ 2 := by simpa [sq] using σ ý p (Ý (by linarith only [o])) m
      have î := σ Ă ć (τ (ω u) (Ý (by linarith only [o]))) (by positivity)
      linarith only [î, show (u : ℝ) * log u * (Q : ℝ) ^ 2 * √Q * log (2 * Q) = (u : ℝ) * (Q : ℝ) ^ 2 * √Q * (log u * log (2 * Q)) by ring, v]
    have Đ : log X ^ 3 ≤ L ^ 3 := Α (ω X) k 3
    have ė : (u : ℝ) * (Q : ℝ) ^ 2 * log ((u + 1 : ℕ) : ℝ) ≤ 16 * (S * L ^ 3) := by
      have î := σ õ z (ω (u + 1)) (by positivity); linarith only [î, þ]
    have ø := σ Đ (show 2 * (X : ℝ) + 2 * ((X : ℝ) * Q / √u) + 2 * ((u : ℝ) * √X * Q) + 2 * (√X * (Q : ℝ) ^ 2) ≤ 12 * S by linarith only [t, č, Ę, b]) (by positivity) (å m 3)
    have ó := σ Đ (show 2 * (X : ℝ) + 4 * ((X : ℝ) * Q / √u) + 2 * (√X * (Q : ℝ) ^ 2) ≤ 12 * S by linarith only [t, č, b]) (by positivity) (å m 3)
    linarith only [ñ, ù, ē, ė, ø, ó, show 0 ≤ S * L ^ 3 by positivity]
  have ò : (Q : ℝ) ^ 2 ≤ X := by exact_mod_cast (show Q ^ 2 ≤ X by omega)
  by_cases Ą : Q ^ 3 ≤ X
  · have Ć : (Q : ℝ) ^ 3 ≤ X := by exact_mod_cast Ą
    let r : ℝ := (X : ℝ) ^ (1 / 3 : ℝ)
    have đ : (Q : ℝ) ≤ r := by
      have : (Q : ℝ) ^ (3 : ℝ) ≤ X := by simpa [rpow_natCast] using Ć
      calc (Q : ℝ) = ((Q : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by rw [← á j.le]; norm_num
        _ ≤ r := rpow_le_rpow (by positivity) this (by norm_num)
    refine g r (one_le_rpow (by linarith only [Ā]) (by norm_num))
      ((rpow_le_rpow_of_exponent_le (by linarith only [Ā]) (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (rpow_one X)) ?_ ?_ ?_
    · calc r * (Q : ℝ) ^ 2 * √Q ≤ r * (Q : ℝ) ^ 2 * √r := κ (Υ đ) (by positivity)
        _ = (r * √r) * (Q : ℝ) ^ 2 := by ring
        _ = √X * (Q : ℝ) ^ 2 := by rw [d, ß]; dsimp [r]; rw [← á a.le, ← rpow_add a]; norm_num
        _ ≤ S := b
    · calc (X : ℝ) * Q / √r = ((X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ (1 / 6 : ℝ)) * Q := by
            rw [ß]; dsimp [r]; rw [← á a.le, rpow_one]; norm_num; ring
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by rw [← rpow_sub a]; norm_num
        _ ≤ 2 * S := by linarith only [c, i]
    · calc r * √X * Q = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by rw [d]; dsimp [r]; rw [← rpow_add a]; norm_num
        _ ≤ S := c
  · have í : (X : ℝ) ≤ (Q : ℝ) ^ (3 : ℝ) := by simpa [rpow_natCast] using (show (X : ℝ) ≤ (Q : ℝ) ^ 3 by exact_mod_cast (show X ≤ Q ^ 3 by omega))
    have ĕ : (X : ℝ) ^ (1 / 6 : ℝ) ≤ √Q := by
      rw [ß]; exact (rpow_le_rpow a.le í (by norm_num)).trans_eq (by rw [← á j.le]; norm_num)
    have Ĕ : (X : ℝ) ^ (2 / 3 : ℝ) ≤ (Q : ℝ) ^ 2 :=
      (rpow_le_rpow a.le í (by norm_num)).trans_eq (by rw [← á j.le]; norm_num)
    refine g ((X : ℝ) / (Q : ℝ) ^ 2) ((one_le_div (by positivity)).2 ò) (div_le_self a.le (by nlinarith only [o])) ?_ ?_ ?_
    · calc (X : ℝ) / (Q : ℝ) ^ 2 * (Q : ℝ) ^ 2 * √Q = (X : ℝ) * √Q := by field_simp
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ) * √Q := by rw [← rpow_add a]; norm_num
        _ ≤ (X : ℝ) ^ (5 / 6 : ℝ) * √Q * √Q := by gcongr
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by rw [mul_assoc, é j.le]
        _ ≤ S := c
    · calc (X : ℝ) * Q / √((X : ℝ) / (Q : ℝ) ^ 2) = (X : ℝ) * Q / (√X / Q) := by rw [sqrt_div a.le, sqrt_sq j.le]
        _ = √X * (Q : ℝ) ^ 2 := by have : √X ≠ 0 := (sqrt_pos.2 a).ne'; field_simp; rw [à a.le]
        _ ≤ 2 * S := by linarith only [b, i]
    · calc (X : ℝ) / (Q : ℝ) ^ 2 * √X * Q = (X : ℝ) ^ (5 / 6 : ℝ) * (X : ℝ) ^ (2 / 3 : ℝ) / Q := by
            rw [d, ← rpow_add a, show (5 / 6 + 2 / 3 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add_one a.ne']; field_simp
        _ ≤ (X : ℝ) ^ (5 / 6 : ℝ) * (Q : ℝ) ^ 2 / Q := by gcongr
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by field_simp
        _ ≤ S := c
end
end V

open scoped Classical in
theorem OMA_LS8_H2.sol :
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Finset.Icc 1 y,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∃ C > (0:ℝ), ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
    ∑ d ∈ Finset.Icc 1 k, (d:ℝ) * P x d ≤ (C * Real.log ((x:ℝ)*k)^3) *
      (x + (x:ℝ)^(5/6:ℝ)*k + (x:ℝ)^(1/2:ℝ)*(k:ℝ)^2) := by
  refine ⟨400000, by norm_num, fun x k hx hk => ?_⟩
  refine le_trans ?_ (V.Ū x k hx hk)
  dsimp only
  have h1 : ∀ χ : DirichletCharacter ℂ 1, χ = 1 := fun χ => by ext a; simp [Subsingleton.elim a 1]
  rw [← Finset.insert_Icc_succ_left_eq_Icc hk, Finset.sum_insert (by simp)]
  unfold V.Ĩ
  change _ + ∑ d ∈ Finset.Icc 2 k, _ ≤ _
  refine (add_le_add ?_ (Finset.sum_le_sum fun d _ => ?_)).trans (by rw [zero_add])
  · exact le_of_eq (mul_eq_zero_of_right _ (div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero fun χ hχ => absurd (h1 χ) (by simp only [Finset.mem_erase] at hχ; exact hχ.1)))))
  · rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (fun χ hχ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_of_mem_erase hχ)).2⟩)
      fun χ _ _ => (norm_nonneg _).trans (Finset.le_sup' (f := fun y => ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖) (Finset.mem_range.2 (Nat.succ_pos x)))) (by positivity)

theorem erdos687VaughanProof : OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA_LS8_H2.sol


-- Step Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H1.R1
-- Credit: @carterleffen (coprime-filtered adapter). Character orthogonality, induction to primitive
-- conductors, and divisor-totient bounds adapted from Jonas Whidden (kimihiro64),
-- Bombieri-Vinogradov in Lean, commit 7a1748306e026825ed6a5555516cc2f28989b2ac (Apache-2.0),
-- via proofs/ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H1.R1.H1.lean.

/-!
# Coprime-filtered character reduction to primitive conductors

Proves `OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3`:
for all `x > 2` and all moduli cutoffs `Q` and exceptional moduli `B`, the maximal von Mangoldt
arithmetic progression discrepancy `M q` summed over `q ∈ [1, Q]` with `Nat.Coprime q B` is
bounded by `(1 + log Q)^2` times the primitive nonprincipal conductor mean summed only over
conductors `d ∈ [1, Q]` with `Nat.Coprime d B`, plus `Q * log Q * log x / log 2`.

Since every divisor `d ∣ q` of a modulus coprime to `B` is itself coprime to `B`, applying the
unconditional divisor-totient bound to the indicator-weighted primitive sum preserves coprimality
to `B`.
-/

section
noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.LargeSieve


def primitiveCharacters (q : Nat) : Finset (DirichletCharacter Complex q) := by
  classical
  exact Finset.univ.filter DirichletCharacter.IsPrimitive


end BombieriVinogradov.LargeSieve
end

section
noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.VaughanMeanValue

open BombieriVinogradov.LargeSieve


def psiCharacterSum (y q : Nat) (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Icc 1 y,
    (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q)


def maximalPsiNorm (x : Real) {q : Nat}
    (chi : DirichletCharacter Complex q) : Real :=
  (range (⌊x⌋₊ + 1)).sup' (by simp) fun y => ‖psiCharacterSum y q chi‖


end BombieriVinogradov.VaughanMeanValue
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov


noncomputable def nonprincipalPrimitiveMaximalSum (X : Real) (q : Nat) : Real :=
  Finset.sum ((LargeSieve.primitiveCharacters q).erase 1)
    (fun chi => VaughanMeanValue.maximalPsiNorm X chi)


noncomputable def primitiveConductorMean (X : Real) (Q : Nat) : Real :=
  Finset.sum (Finset.Icc 1 Q)
    (fun d => nonprincipalPrimitiveMaximalSum X d / (d.totient : Real))

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


noncomputable def psiGlobal (x : Nat) : Real :=
  Finset.sum (Finset.Icc 1 x) ArithmeticFunction.vonMangoldt


noncomputable def psiProgression (x N : Nat) (a : ZMod N) : Real :=
  Finset.sum (Finset.Icc 1 x)
    (fun n => if a = (n : ZMod N) then ArithmeticFunction.vonMangoldt n else 0)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


noncomputable def maximalWeightedDiscrepancy (X : Real) (q : Nat) : Real :=
  iSup (fun a : Units (ZMod q) => iSup (fun y : Fin (Nat.floor X + 1) =>
    abs (psiProgression y.val q (a : ZMod q) - psiGlobal y.val / (q.totient : Real))))


noncomputable def averageWeightedDiscrepancy (X : Real) (Q : Nat) : Real :=
  Finset.sum (Finset.Icc 1 Q) (maximalWeightedDiscrepancy X)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.VaughanMeanValue

theorem norm_psiCharacterSum_le_maximalPsiNorm {X : Real} {y q : Nat}
    (chi : _root_.DirichletCharacter Complex q) (hy : y <= Nat.floor X) :
    norm (psiCharacterSum y q chi) <= maximalPsiNorm X chi := by
  unfold maximalPsiNorm
  exact Finset.le_sup' (fun n => norm (psiCharacterSum n q chi))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hy))

theorem maximalPsiNorm_nonneg (X : Real) {q : Nat}
    (chi : _root_.DirichletCharacter Complex q) : 0 <= maximalPsiNorm X chi :=
  (norm_nonneg (psiCharacterSum 0 q chi)).trans
    (norm_psiCharacterSum_le_maximalPsiNorm chi (Nat.zero_le _))

end BombieriVinogradov.VaughanMeanValue
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem nonprincipalPrimitiveMaximalSum_nonneg (X : Real) (q : Nat) :
    0 <= nonprincipalPrimitiveMaximalSum X q := by
  unfold nonprincipalPrimitiveMaximalSum
  exact Finset.sum_nonneg (fun chi _ => VaughanMeanValue.maximalPsiNorm_nonneg X chi)


end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov

theorem divisorSigma_pair_inj (Q : Nat) :
    Set.InjOn (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2))
      (Finset.sigma (Finset.Icc 1 Q) Nat.divisors : Set (Sigma (fun _ : Nat => Nat))) := by
  intro p hp q hq h
  have hDivisor : p.2 = q.2 := congrArg Prod.fst h
  have hQuotient : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd h
  have hpDvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2
  have hqDvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hq).2
  have hLevel : p.1 = q.1 := by
    calc
      p.1 = p.2 * (p.1 / p.2) := (Nat.mul_div_cancel' hpDvd).symm
      _ = q.2 * (q.1 / q.2) := by rw [hQuotient, hDivisor]
      _ = q.1 := Nat.mul_div_cancel' hqDvd
  exact Sigma.ext hLevel (heq_of_eq hDivisor)

theorem divisorSigma_pair_mem_product {Q : Nat} (p : Sigma (fun _ : Nat => Nat))
    (hp : (Finset.sigma (Finset.Icc 1 Q) Nat.divisors :
      Set (Sigma (fun _ : Nat => Nat))) p) :
    ((Finset.Icc 1 Q).product (Finset.Icc 1 Q) : Set (Prod Nat Nat))
      (Prod.mk p.2 (p.1 / p.2)) := by
  have hData := Finset.mem_sigma.mp hp
  have hRange := Finset.mem_Icc.mp hData.1
  have hLevelPos := Nat.lt_of_lt_of_le Nat.zero_lt_one hRange.1
  have hDvd := Nat.dvd_of_mem_divisors hData.2
  have hDivisorPos := Nat.pos_of_mem_divisors hData.2
  have hDivisorLe := Nat.le_of_dvd hLevelPos hDvd
  exact Finset.mem_product.mpr (And.intro
    (Finset.mem_Icc.mpr (And.intro (Nat.succ_le_iff.mpr hDivisorPos)
      (hDivisorLe.trans hRange.2)))
    (Finset.mem_Icc.mpr (And.intro
      (Nat.succ_le_iff.mpr (Nat.div_pos hDivisorLe hDivisorPos))
      ((Nat.div_le_self p.1 p.2).trans hRange.2))))

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem sum_divisors_le_sum_product (Q : Nat) (h g : Nat -> Nat -> Real)
    (hBound : forall n d : Nat, (Finset.Icc 1 Q : Set Nat) n ->
      (n.divisors : Set Nat) d -> h n d <= g d (n / d))
    (hNonneg : forall a b : Nat, (Finset.Icc 1 Q : Set Nat) a ->
      (Finset.Icc 1 Q : Set Nat) b -> 0 <= g a b) :
    Finset.sum (Finset.Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) <=
      Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q) (g a)) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2) :=
      (Finset.sum_sigma (Finset.Icc 1 Q) Nat.divisors
        (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2)).symm
    _ <= Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
        (fun p : Sigma (fun _ : Nat => Nat) => g p.2 (p.1 / p.2)) :=
      Finset.sum_le_sum (fun p hp =>
        hBound p.1 p.2 (Finset.mem_sigma.mp hp).1 (Finset.mem_sigma.mp hp).2)
    _ = Finset.sum ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
        (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => g z.1 z.2) :=
      (Finset.sum_image (f := fun z : Prod Nat Nat => g z.1 z.2) (divisorSigma_pair_inj Q)).symm
    _ <= Finset.sum ((Finset.Icc 1 Q).product (Finset.Icc 1 Q))
        (fun z => g z.1 z.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr (fun p hp => divisorSigma_pair_mem_product p hp))
        (fun z hz _ => hNonneg z.1 z.2 (Finset.mem_product.mp hz).1
          (Finset.mem_product.mp hz).2)
    _ = Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q) (g a)) :=
      Finset.sum_product (Finset.Icc 1 Q) (Finset.Icc 1 Q) (fun z : Prod Nat Nat => g z.1 z.2)

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem one_div_nat_eq_divisor_reciprocal_product {n d : Nat} (hd : Dvd.dvd d n) :
    1 / (n : Real) = 1 / (d : Real) * (1 / ((n / d : Nat) : Real)) := by
  rw [one_div_mul_one_div, <- Nat.cast_mul, Nat.mul_div_cancel' hd]

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem sum_divisor_card_div_le_sum_one_div_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
  have hExpand :
      Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real)) := by
    rw [Finset.sum_sigma (Finset.Icc 1 Q) Nat.divisors
      (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real))]
    apply Finset.sum_congr rfl
    intro n _hn
    change (n.divisors.card : Real) / (n : Real) =
      Finset.sum n.divisors (fun _ => 1 / (n : Real))
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hSubset : forall z : Prod Nat Nat,
      ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
        (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)) :
          Set (Prod Nat Nat)) z ->
      ((Finset.Icc 1 Q).product (Finset.Icc 1 Q) : Set (Prod Nat Nat)) z := by
    intro z hz
    have hData := Finset.mem_image.mp hz
    rw [<- hData.choose_spec.2]
    exact divisorSigma_pair_mem_product hData.choose hData.choose_spec.1
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real)) := hExpand
    _ = Finset.sum ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
          (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => 1 / (z.1 : Real) * (1 / (z.2 : Real))) := by
      rw [Finset.sum_image (divisorSigma_pair_inj Q)]
      apply Finset.sum_congr rfl
      intro p hp
      exact one_div_nat_eq_divisor_reciprocal_product
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2)
    _ <= Finset.sum ((Finset.Icc 1 Q).product (Finset.Icc 1 Q))
        (fun z => 1 / (z.1 : Real) * (1 / (z.2 : Real))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun z _ _ =>
        mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg z.1))
          (one_div_nonneg.mpr (Nat.cast_nonneg z.2)))
    _ = Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q)
        (fun b => 1 / (a : Real) * (1 / (b : Real)))) :=
      Finset.sum_product (Finset.Icc 1 Q) (Finset.Icc 1 Q)
        (fun z : Prod Nat Nat => 1 / (z.1 : Real) * (1 / (z.2 : Real)))
    _ = (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
      rw [<- Finset.sum_mul_sum]
      ring

end BombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis

theorem sum_one_div_Icc_le_one_add_log (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      1 + Real.log (Q : Real) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) = (harmonic Q : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ <= 1 + Real.log (Q : Real) := harmonic_le_one_add_log Q

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov

theorem le_totient_mul_card_divisors {n : Nat} (hn : 0 < n) :
    n <= n.totient * n.divisors.card := by
  calc
    n = Finset.sum n.divisors Nat.totient := (Nat.sum_totient n).symm
    _ <= Finset.sum n.divisors (fun _ => n.totient) :=
      Finset.sum_le_sum (fun d hd => Nat.le_of_dvd (Nat.totient_pos.mpr hn)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
    _ = n.totient * n.divisors.card := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem one_div_totient_le_divisor_card_div {n : Nat} (hn : 0 < n) :
    1 / (n.totient : Real) <= (n.divisors.card : Real) / (n : Real) := by
  have hnReal : (0 : Real) < (n : Real) := Nat.cast_pos.mpr hn
  have hPhi : (0 : Real) < (n.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hCast : (n : Real) <= ((n.totient * n.divisors.card : Nat) : Real) :=
    Nat.cast_le.mpr (le_totient_mul_card_divisors hn)
  rw [Nat.cast_mul] at hCast
  have hFirst := div_le_div_of_nonneg_right hCast hPhi.le
  have hCancel :
      ((n.totient : Real) * (n.divisors.card : Real)) / (n.totient : Real) =
        (n.divisors.card : Real) := by field_simp
  rw [hCancel] at hFirst
  have hSecond := div_le_div_of_nonneg_right hFirst hnReal.le
  have hNormalize :
      (n : Real) / (n.totient : Real) / (n : Real) = 1 / (n.totient : Real) := by field_simp
  rw [hNormalize] at hSecond
  exact hSecond

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem sum_one_div_totient_le_sum_one_div_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) :=
      Finset.sum_le_sum (fun n hn => one_div_totient_le_divisor_card_div
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1))
    _ <= (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 :=
      sum_divisor_card_div_le_sum_one_div_sq Q

theorem sum_one_div_totient_le_one_add_log_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (1 + Real.log (Q : Real)) ^ 2 := by
  have hUpper := RealAnalysis.sum_one_div_Icc_le_one_add_log Q
  have hNonneg : 0 <= Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) :=
    Finset.sum_nonneg (fun n _ => one_div_nonneg.mpr (Nat.cast_nonneg n))
  have hSquare :
      Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) *
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      (1 + Real.log (Q : Real)) * (1 + Real.log (Q : Real)) :=
    (mul_le_mul_of_nonneg_right hUpper hNonneg).trans
      (mul_le_mul_of_nonneg_left hUpper (hNonneg.trans hUpper))
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
        (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 :=
      sum_one_div_totient_le_sum_one_div_sq Q
    _ = Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) *
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) := by ring
    _ <= (1 + Real.log (Q : Real)) * (1 + Real.log (Q : Real)) := hSquare
    _ = (1 + Real.log (Q : Real)) ^ 2 := by ring

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem one_div_totient_mul_le_product {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    1 / ((a * b).totient : Real) <=
      1 / (a.totient : Real) * (1 / (b.totient : Real)) := by
  have hPositive : (0 : Real) < (a.totient : Real) * (b.totient : Real) :=
    mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr ha))
      (Nat.cast_pos.mpr (Nat.totient_pos.mpr hb))
  have hCast : ((a.totient * b.totient : Nat) : Real) <= ((a * b).totient : Real) :=
    Nat.cast_le.mpr (Nat.totient_super_multiplicative a b)
  rw [Nat.cast_mul] at hCast
  calc
    1 / ((a * b).totient : Real) <= 1 / ((a.totient : Real) * (b.totient : Real)) :=
      one_div_le_one_div_of_le hPositive hCast
    _ = 1 / (a.totient : Real) * (1 / (b.totient : Real)) :=
      (one_div_mul_one_div (a := (a.totient : Real)) (b := (b.totient : Real))).symm

theorem div_totient_le_divisor_quotient_weight {n d : Nat}
    (hn : 0 < n) (hd : Dvd.dvd d n) (hdPos : 0 < d) (w : Real) (hw : 0 <= w) :
    w / (n.totient : Real) <=
      w / (d.totient : Real) * (1 / ((n / d).totient : Real)) := by
  have hQuotientPos := Nat.div_pos (Nat.le_of_dvd hn hd) hdPos
  have hWeight := one_div_totient_mul_le_product hdPos hQuotientPos
  rw [Nat.mul_div_cancel' hd] at hWeight
  calc
    w / (n.totient : Real) = w * (1 / (n.totient : Real)) := by ring
    _ <= w * (1 / (d.totient : Real) * (1 / ((n / d).totient : Real))) :=
      mul_le_mul_of_nonneg_left hWeight hw
    _ = w / (d.totient : Real) * (1 / ((n / d).totient : Real)) := by ring

end BombieriVinogradov
end

section
namespace BombieriVinogradov


theorem sum_weighted_divisors_div_totient_le_product (Q : Nat) (F : Nat -> Real)
    (hF : forall n, 0 <= F n) :
    Finset.sum (Finset.Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real))) *
        Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k.totient : Real)) := by
  calc
    Finset.sum (Finset.Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) =
        Finset.sum (Finset.Icc 1 Q)
          (fun n => Finset.sum n.divisors (fun d => F d / (n.totient : Real))) :=
      Finset.sum_congr rfl (fun n _ => Finset.sum_div n.divisors F (n.totient : Real))
    _ <= Finset.sum (Finset.Icc 1 Q) (fun d => Finset.sum (Finset.Icc 1 Q)
        (fun k => F d / (d.totient : Real) * (1 / (k.totient : Real)))) :=
      sum_divisors_le_sum_product Q
        (fun n d => F d / (n.totient : Real))
        (fun d k => F d / (d.totient : Real) * (1 / (k.totient : Real)))
        (fun n d hn hd => div_totient_le_divisor_quotient_weight
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1)
          (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_mem_divisors hd) (F d) (hF d))
        (fun a b _ _ => mul_nonneg (div_nonneg (hF a) (Nat.cast_nonneg a.totient))
          (one_div_nonneg.mpr (Nat.cast_nonneg b.totient)))
    _ = (Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real))) *
        Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k.totient : Real)) :=
      (Finset.sum_mul_sum (Finset.Icc 1 Q) (Finset.Icc 1 Q)
        (fun d => F d / (d.totient : Real)) (fun k => 1 / (k.totient : Real))).symm


theorem sum_weighted_divisors_div_totient_le_log_sq (Q : Nat) (F : Nat -> Real)
    (hF : forall n, 0 <= F n) :
    Finset.sum (Finset.Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) <=
      (1 + Real.log Q) ^ 2 *
        Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real)) := by
  have hNonneg : 0 <=
      Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real)) :=
    Finset.sum_nonneg (fun d _ => div_nonneg (hF d) (Nat.cast_nonneg d.totient))
  calc
    Finset.sum (Finset.Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) <=
        (Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real))) *
          Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k.totient : Real)) :=
      sum_weighted_divisors_div_totient_le_product Q F hF
    _ <= (Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real))) *
        (1 + Real.log Q) ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_one_div_totient_le_one_add_log_sq Q) hNonneg
    _ = (1 + Real.log Q) ^ 2 *
        Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real)) :=
      mul_comm _ _

end BombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_log_mul_log_div_log_two_le (Q : Nat) {X : Real} (hX : 1 <= X) :
    Finset.sum (Finset.Icc 1 Q)
        (fun q => Real.log q * Real.log X / Real.log (2 : Real)) <=
      (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) := by
  have hLogX : 0 <= Real.log X := Real.log_nonneg hX
  have hLogTwo : 0 <= Real.log (2 : Real) := Real.log_nonneg (by norm_num)
  calc
    Finset.sum (Finset.Icc 1 Q)
        (fun q => Real.log q * Real.log X / Real.log (2 : Real)) <=
        Finset.sum (Finset.Icc 1 Q)
          (fun _ => Real.log Q * Real.log X / Real.log (2 : Real)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqPos : 0 < q :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hq).1
      have hCast : (q : Real) <= (Q : Real) :=
        Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2
      have hLog : Real.log q <= Real.log Q :=
        Real.log_le_log (Nat.cast_pos.mpr hqPos) hCast
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLog hLogX) hLogTwo
    _ = (Q : Real) * (Real.log Q * Real.log X / Real.log (2 : Real)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp
    _ = (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) := by ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem psiGlobal_zero : psiGlobal 0 = 0 := by
  simp [psiGlobal]

theorem psiProgression_zero (N : Nat) (a : ZMod N) : psiProgression 0 N a = 0 := by
  simp [psiProgression]

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis

theorem log_mul_log_nat_le_of_le_floor {N y : Nat} {X : Real}
    (hX : 0 <= X) (hy : 0 < y) (hyX : y <= Nat.floor X) :
    Real.log N * Real.log y / Real.log (2 : Real) <=
      Real.log N * Real.log X / Real.log (2 : Real) := by
  have hLog := Real.log_le_log (Nat.cast_pos.mpr hy)
    ((Nat.cast_le.mpr hyX).trans (Nat.floor_le hX))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hLog (Real.log_natCast_nonneg N))
    (Real.log_pos (by norm_num : (1 : Real) < 2)).le

theorem log_mul_log_div_log_two_nonneg (N : Nat) {X : Real} (hX : 1 <= X) :
    0 <= Real.log N * Real.log X / Real.log (2 : Real) :=
  div_nonneg (mul_nonneg (Real.log_natCast_nonneg N) (Real.log_nonneg hX))
    (Real.log_pos (by norm_num : (1 : Real) < 2)).le

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.DirichletCharacter


theorem primitiveCharacter_ne_one_of_ne_one {N : Nat} [NeZero N]
    (chi : _root_.DirichletCharacter Complex N) (hchi : chi ≠ 1) :
    chi.primitiveCharacter ≠ 1 := by
  intro hprimitive
  apply hchi
  rw [← chi.changeLevel_primitiveCharacter, hprimitive]
  simp

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem primitive_sigma_eq_of_lift_eq {d e N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (he : Dvd.dvd e N)
    (chi : _root_.DirichletCharacter Complex d) (psi : _root_.DirichletCharacter Complex e)
    (hchi : chi.IsPrimitive) (hpsi : psi.IsPrimitive)
    (h : _root_.DirichletCharacter.changeLevel hd chi =
      _root_.DirichletCharacter.changeLevel he psi) :
    (Sigma.mk d chi : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) =
      Sigma.mk e psi := by
  have hConductor := congrArg
    (fun eta : _root_.DirichletCharacter Complex N => eta.conductor) h
  rw [_root_.DirichletCharacter.conductor_changeLevel,
    _root_.DirichletCharacter.conductor_changeLevel] at hConductor
  rw [(_root_.DirichletCharacter.isPrimitive_def chi).mp hchi,
    (_root_.DirichletCharacter.isPrimitive_def psi).mp hpsi] at hConductor
  subst e
  have hChar := _root_.DirichletCharacter.changeLevel_injective hd h
  cases hChar
  rfl

theorem primitiveCharacter_sigma_changeLevel_eq {d N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (chi : _root_.DirichletCharacter Complex d)
    (hchi : chi.IsPrimitive) :
    (Sigma.mk (_root_.DirichletCharacter.changeLevel hd chi).conductor
      (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter :
        Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) = Sigma.mk d chi := by
  exact primitive_sigma_eq_of_lift_eq
    (_root_.DirichletCharacter.changeLevel hd chi).conductor_dvd_level hd
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter chi
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter_isPrimitive hchi
    (_root_.DirichletCharacter.changeLevel hd chi).changeLevel_primitiveCharacter

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem sum_nonprincipal_eq_sum_primitive_conductors {N : Nat} [NeZero N]
    (F : (q : Nat) -> _root_.DirichletCharacter Complex q -> Real) :
    Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => F chi.conductor chi.primitiveCharacter) =
    Finset.sum N.divisors (fun q =>
      Finset.sum ((LargeSieve.primitiveCharacters q).erase 1) (F q)) := by
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p hp => _root_.DirichletCharacter.changeLevel
      (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2)
    ?mem ?inj ?surj ?weight
  case mem =>
    intro p hp
    have hChar := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
    apply Finset.mem_erase.mpr
    exact And.intro
      (fun h => hChar ((_root_.DirichletCharacter.changeLevel_eq_one_iff _).mp h))
      (Finset.mem_univ _)
  case inj =>
    intro p hp q hq h
    exact primitive_sigma_eq_of_lift_eq _ _ p.2 q.2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).2).2 h
  case surj =>
    intro chi hchi
    exact Exists.intro (Sigma.mk chi.conductor chi.primitiveCharacter)
      (Exists.intro (Finset.mem_sigma.mpr (And.intro
        (Nat.mem_divisors.mpr (And.intro chi.conductor_dvd_level (NeZero.ne N)))
        (Finset.mem_erase.mpr (And.intro
          (primitiveCharacter_ne_one_of_ne_one chi (Finset.mem_erase.mp hchi).1)
          (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
            chi.primitiveCharacter_isPrimitive)))))) chi.changeLevel_primitiveCharacter)
  case weight =>
    intro p hp
    exact (congrArg (fun z : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q) =>
      F z.1 z.2) (primitiveCharacter_sigma_changeLevel_eq
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2)).symm

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem card_nonprincipal_add_one_eq_totient {N : Nat} [NeZero N] :
    (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card + 1 = N.totient := by
  have hCard := Finset.card_erase_add_one
    (Finset.mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [Finset.card_univ, <- Nat.card_eq_fintype_card,
    _root_.DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex N] at hCard
  exact hCard

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov

theorem exists_primeFactor_pow_with_log_bound
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (Nat.Coprime n N)) (hPrimePow : IsPrimePow n) :
    exists p k : Nat, And ((N.primeFactors : Set Nat) p)
      (And (0 < k) (And (k <= Nat.log 2 x) (n = p ^ k))) := by
  have hWitness := (isPrimePow_nat_iff_bounded_log n).mp hPrimePow
  let k : Nat := hWitness.choose
  have hkBound : k <= Nat.log 2 n := hWitness.choose_spec.1
  have hkPos : 0 < k := hWitness.choose_spec.2.1
  have hPrimeWitness : exists p : Nat,
      And (p <= n) (And (n = p ^ k) (Nat.Prime p)) := hWitness.choose_spec.2.2
  let p : Nat := hPrimeWitness.choose
  have hPower : n = p ^ k := hPrimeWitness.choose_spec.2.1
  have hPrime : Nat.Prime p := hPrimeWitness.choose_spec.2.2
  have hDiv : Dvd.dvd p N := by
    by_cases h : Dvd.dvd p N
    case pos => exact h
    case neg =>
      have hCoprime : Nat.Coprime p N := hPrime.coprime_iff_not_dvd.mpr h
      have hPowerCoprime : Nat.Coprime (p ^ k) N := hCoprime.pow_left k
      have hNCoprime : Nat.Coprime n N := by
        rw [hPower]
        exact hPowerCoprime
      exact False.elim (hBad hNCoprime)
  have hpMem : (N.primeFactors : Set Nat) p :=
    Nat.mem_primeFactors.mpr (And.intro hPrime (And.intro hDiv hN))
  have hLogMono : Nat.log 2 n <= Nat.log 2 x := Nat.log_mono_right hn
  exact Exists.intro p (Exists.intro k
    (And.intro hpMem (And.intro hkPos (And.intro (hkBound.trans hLogMono) hPower))))

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem badPrimePower_dvd_level_pow_log
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (Nat.Coprime n N)) (hPrimePow : IsPrimePow n) :
    Dvd.dvd n (N ^ Nat.log 2 x) := by
  have hWitness := exists_primeFactor_pow_with_log_bound hN hn hBad hPrimePow
  let p : Nat := hWitness.choose
  let k : Nat := hWitness.choose_spec.choose
  have hData := hWitness.choose_spec.choose_spec
  have hDiv : Dvd.dvd p N := (Nat.mem_primeFactors.mp hData.1).2.1
  have hExponent : k <= Nat.log 2 x := hData.2.2.1
  have hPower : n = p ^ k := hData.2.2.2
  have hPowerDiv : Dvd.dvd (p ^ k) (N ^ Nat.log 2 x) :=
    pow_dvd_pow_of_dvd_of_le hDiv hExponent
  rw [hPower]
  exact hPowerDiv

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem nonCoprimeMangoldtSum_le_natLog_mul_log
    {N : Nat} (hN : Ne N 0) (x : Nat) :
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
      ArithmeticFunction.vonMangoldt <=
        (Nat.log 2 x : Real) * Real.log N := by
  classical
  let s : Finset Nat := (Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N))
  have hPowerNe : Ne (N ^ Nat.log 2 x) 0 := pow_ne_zero _ hN
  have hCover : forall n : Nat,
      (s.filter (fun m => Ne (ArithmeticFunction.vonMangoldt m) 0) : Set Nat) n ->
        ((N ^ Nat.log 2 x).divisors : Set Nat) n := by
    intro n hn
    have hNonzeroData :
        And ((s : Set Nat) n) (Ne (ArithmeticFunction.vonMangoldt n) 0) :=
      (Finset.mem_filter (s := s) (a := n)
        (p := fun m : Nat => Ne (ArithmeticFunction.vonMangoldt m) 0)).mp hn
    have hBadData :
        And ((Finset.Icc 1 x : Set Nat) n) (Not (Nat.Coprime n N)) :=
      (Finset.mem_filter (s := Finset.Icc 1 x) (a := n)
        (p := fun m : Nat => Not (Nat.Coprime m N))).mp hNonzeroData.1
    have hnLe : n <= x := (Finset.mem_Icc.mp hBadData.1).2
    have hDiv := badPrimePower_dvd_level_pow_log hN hnLe hBadData.2
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hNonzeroData.2)
    exact Nat.mem_divisors.mpr (And.intro hDiv hPowerNe)
  change Finset.sum s ArithmeticFunction.vonMangoldt <= _
  calc
    Finset.sum s ArithmeticFunction.vonMangoldt =
        Finset.sum (s.filter (fun n => Ne (ArithmeticFunction.vonMangoldt n) 0))
          ArithmeticFunction.vonMangoldt :=
      (Finset.sum_filter_ne_zero s).symm
    _ <= Finset.sum (N ^ Nat.log 2 x).divisors ArithmeticFunction.vonMangoldt :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((N ^ Nat.log 2 x : Nat) : Real) := ArithmeticFunction.vonMangoldt_sum
    _ = (Nat.log 2 x : Real) * Real.log N := by
      rw [Nat.cast_pow, Real.log_pow]

end BombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis

theorem natLog_two_le_real_log_div {x : Nat} (hx : 0 < x) :
    (Nat.log 2 x : Real) <= Real.log x / Real.log (2 : Real) := by
  have hxNe : Ne x 0 := by omega
  have hPower : 2 ^ Nat.log 2 x <= x := Nat.pow_log_le_self 2 hxNe
  have hRaw : ((2 ^ Nat.log 2 x : Nat) : Real) <= (x : Real) :=
    Nat.cast_le.mpr hPower
  norm_num only [Nat.cast_pow] at hRaw
  have hLogPower : Real.log ((2 : Real) ^ Nat.log 2 x) <= Real.log x :=
    Real.log_le_log (by positivity) hRaw
  rw [Real.log_pow] at hLogPower
  have hLogTwo : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have hLogTwoNe : Ne (Real.log (2 : Real)) 0 := by linarith
  have hCancel :
      (Real.log x / Real.log (2 : Real)) * Real.log (2 : Real) = Real.log x := by
    field_simp [hLogTwoNe]
  nlinarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov

theorem nonCoprimeMangoldtSum_le_log_mul_log
    {N x : Nat} (hN : Ne N 0) (hx : 0 < x) :
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
      ArithmeticFunction.vonMangoldt <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  calc
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
        ArithmeticFunction.vonMangoldt <=
          (Nat.log 2 x : Real) * Real.log N :=
      nonCoprimeMangoldtSum_le_natLog_mul_log hN x
    _ <= (Real.log x / Real.log (2 : Real)) * Real.log N :=
      mul_le_mul_of_nonneg_right (RealAnalysis.natLog_two_le_real_log_div hx)
        (Real.log_natCast_nonneg N)
    _ = Real.log N * Real.log x / Real.log (2 : Real) := by ring

end BombieriVinogradov
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem natCast_sub_primitiveCharacter_eq {N : Nat}
    (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor) =
      if Nat.Coprime n N then 0
      else -chi.primitiveCharacter (n : ZMod chi.conductor) := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    have hInt := chi.primitiveCharacter_apply_of_isCoprime
      (Nat.isCoprime_iff_coprime.mpr h)
    have hNat :
        chi.primitiveCharacter (n : ZMod chi.conductor) = chi (n : ZMod N) := by
      simpa only [Int.cast_natCast] using hInt
    rw [hNat]
    ring
  case neg =>
    rw [if_neg h]
    have hZero : chi (n : ZMod N) = 0 :=
      chi.map_nonunit (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))
    rw [hZero]
    ring

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem norm_mangoldt_mul_natCast_sub_primitive_le
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    norm ((ArithmeticFunction.vonMangoldt n : Complex) *
      (chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor))) <=
        if Nat.Coprime n N then 0 else ArithmeticFunction.vonMangoldt n := by
  rw [natCast_sub_primitiveCharacter_eq]
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h, if_pos h]
    simp only [mul_zero, norm_zero, le_refl]
  case neg =>
    simp only [h, if_false]
    rw [norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
      (chi.primitiveCharacter.norm_le_one n)

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.VaughanMeanValue

theorem norm_psiCharacterSum_sub_primitive_le_mangoldt
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (x : Nat) :
    norm (psiCharacterSum x N chi -
      psiCharacterSum x chi.conductor chi.primitiveCharacter) <=
        Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
          ArithmeticFunction.vonMangoldt := by
  classical
  unfold psiCharacterSum
  rw [<- Finset.sum_sub_distrib]
  calc
    norm (Finset.sum (Finset.Icc 1 x) (fun n =>
        (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod N) -
          (ArithmeticFunction.vonMangoldt n : Complex) *
            chi.primitiveCharacter (n : ZMod chi.conductor))) <=
        Finset.sum (Finset.Icc 1 x) (fun n => norm
          ((ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod N) -
            (ArithmeticFunction.vonMangoldt n : Complex) *
              chi.primitiveCharacter (n : ZMod chi.conductor))) := norm_sum_le _ _
    _ <= Finset.sum (Finset.Icc 1 x) (fun n =>
        if Nat.Coprime n N then 0 else ArithmeticFunction.vonMangoldt n) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [<- mul_sub]
      exact DirichletCharacter.norm_mangoldt_mul_natCast_sub_primitive_le chi n
    _ = Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
        ArithmeticFunction.vonMangoldt := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases h : Nat.Coprime n N
      case pos =>
        have hh : Not (Not (Nat.Coprime n N)) := fun hn => hn h
        rw [if_pos h, if_neg hh]
      case neg => rw [if_neg h, if_pos h]

end BombieriVinogradov.VaughanMeanValue
end

section
namespace BombieriVinogradov.VaughanMeanValue

theorem norm_psiCharacterSum_le_primitive_add_log_mul_log
    {N x : Nat} [NeZero N] (chi : _root_.DirichletCharacter Complex N) (hx : 0 < x) :
    norm (psiCharacterSum x N chi) <=
      norm (psiCharacterSum x chi.conductor chi.primitiveCharacter) +
        Real.log N * Real.log x / Real.log (2 : Real) := by
  exact (norm_le_norm_add_norm_sub' (psiCharacterSum x N chi)
    (psiCharacterSum x chi.conductor chi.primitiveCharacter)).trans
    (add_le_add (le_refl _) ((norm_psiCharacterSum_sub_primitive_le_mangoldt chi x).trans
      (nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne N) hx)))

end BombieriVinogradov.VaughanMeanValue
end

section
namespace BombieriVinogradov.RealAnalysis

theorem sum_div_add_error_div_le_sum_div_add_error
    {I : Type} (s : Finset I) (f g : I -> Real) {B t : Real}
    (ht : 0 < t) (hCard : (s.card : Real) + 1 = t)
    (hfg : forall i : I, (s : Set I) i -> f i <= g i + B) :
    Finset.sum s f / t + B / t <= Finset.sum s g / t + B := by
  have hSum := Finset.sum_le_sum hfg
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hSum
  have hDiv := div_le_div_of_nonneg_right hSum ht.le
  have hCancel : t * B / t = B := by field_simp
  calc
    Finset.sum s f / t + B / t <=
        (Finset.sum s g + (s.card : Real) * B) / t + B / t :=
      add_le_add hDiv (le_refl _)
    _ = Finset.sum s g / t + ((s.card : Real) + 1) * B / t := by ring
    _ = Finset.sum s g / t + B := by rw [hCard, hCancel]

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem ofReal_psiGlobal (x : Nat) :
    (psiGlobal x : Complex) =
      Finset.sum (Finset.Icc 1 x) (fun n => (ArithmeticFunction.vonMangoldt n : Complex)) := by
  rw [psiGlobal, Complex.ofReal_sum]

theorem ofReal_psiProgression (x N : Nat) (a : ZMod N) :
    (psiProgression x N a : Complex) =
      Finset.sum (Finset.Icc 1 x) (fun n =>
        if a = (n : ZMod N) then (ArithmeticFunction.vonMangoldt n : Complex) else 0) := by
  rw [psiProgression, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n _hn
  by_cases h : a = (n : ZMod N)
  case pos => simp only [if_pos h]
  case neg => simp only [if_neg h, Complex.ofReal_zero]

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem sum_characters_weighted_eq_totient_mul_residue
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
      chi (Inv.inv (a : ZMod N)) *
        Finset.sum s (fun n => f n * chi (n : ZMod N))) =
      (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _hn
  calc
    Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
        chi (Inv.inv (a : ZMod N)) * (f n * chi (n : ZMod N))) =
        f n * Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
          chi (Inv.inv (a : ZMod N)) * chi (n : ZMod N)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro chi _hchi
      ring
    _ = f n * (if (a : ZMod N) = (n : ZMod N) then (N.totient : Complex) else 0) := by
      rw [_root_.DirichletCharacter.sum_char_inv_mul_char_eq (R := Complex) a.isUnit]
    _ = (N.totient : Complex) *
        (if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
      by_cases h : (a : ZMod N) = (n : ZMod N)
      case pos => rw [if_pos h, if_pos h]; ring
      case neg => rw [if_neg h, if_neg h]; ring

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem totient_mul_residue_eq_nonprincipal_add_principal
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) =
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N))) +
        Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) := by
  have hOne : (1 : _root_.DirichletCharacter Complex N)
      (Inv.inv (a : ZMod N)) = 1 := by
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe (Inv.inv a)
  have hSplit := Finset.sum_erase_add
    (Finset.univ : Finset (_root_.DirichletCharacter Complex N))
    (fun chi => chi (Inv.inv (a : ZMod N)) *
      Finset.sum s (fun n => f n * chi (n : ZMod N)))
    (Finset.mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [hOne, one_mul, sum_characters_weighted_eq_totient_mul_residue] at hSplit
  exact hSplit.symm

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem norm_totient_mul_residue_sub_sum_le
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    norm ((N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) -
          Finset.sum s f) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
      norm (Finset.sum s f - Finset.sum s (fun n => f n *
        (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) := by
  have hRest :
      norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N)))) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro chi _hchi
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (chi.norm_le_one (Inv.inv (a : ZMod N)))
  calc
    norm ((N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) -
          Finset.sum s f) =
      norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N))) -
        (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)))) := by
      rw [totient_mul_residue_eq_nonprincipal_add_principal]
      congr 1
      ring
    _ <= norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
        norm (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) := norm_sub_le _ _
    _ <= Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
        norm (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) :=
      add_le_add hRest (le_refl _)

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem principal_natCast_eq_indicator (N n : Nat) :
    (1 : _root_.DirichletCharacter Complex N) (n : ZMod N) =
      if Nat.Coprime n N then 1 else 0 := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)
  case neg =>
    rw [if_neg h]
    exact (1 : _root_.DirichletCharacter Complex N).map_nonunit
      (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem sum_sub_principal_eq_sum_filter (N : Nat)
    (s : Finset Nat) (f : Nat -> Complex) :
    Finset.sum s f - Finset.sum s (fun n =>
      f n * (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) =
      Finset.sum (s.filter (fun n => Not (Nat.Coprime n N))) f := by
  rw [<- Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _hn
  rw [principal_natCast_eq_indicator]
  by_cases h : Nat.Coprime n N
  case pos =>
    have hNot : Not (Not (Nat.Coprime n N)) := fun hBad => hBad h
    rw [if_pos h, if_neg hNot, mul_one, sub_self]
  case neg =>
    rw [if_neg h, if_pos h, mul_zero, sub_zero]

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem norm_psiGlobal_sub_principal_le_log_mul_log
    {N x : Nat} [NeZero N] (hx : 0 < x) :
    norm ((WeightedBombieriVinogradov.psiGlobal x : Complex) -
      VaughanMeanValue.psiCharacterSum x N (1 : _root_.DirichletCharacter Complex N)) <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  rw [WeightedBombieriVinogradov.ofReal_psiGlobal, VaughanMeanValue.psiCharacterSum,
    sum_sub_principal_eq_sum_filter, <- Complex.ofReal_sum]
  rw [Complex.norm_of_nonneg
    (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))]
  exact nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne N) hx

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.RealAnalysis

theorem abs_sub_div_le_of_abs_mul_sub_le {t p q B : Real}
    (ht : 0 < t) (h : abs (t * p - q) <= B) :
    abs (p - q / t) <= B / t := by
  have hId : t * (p - q / t) = t * p - q := by field_simp
  have hQuotient : t * (B / t) = B := by field_simp
  have hAbs : abs (t * p - q) = t * abs (p - q / t) := by
    rw [<- hId, abs_mul, abs_of_pos ht]
  have hScaled : t * abs (p - q / t) <= t * (B / t) := by
    rw [<- hAbs, hQuotient]
    exact h
  exact le_of_mul_le_mul_left hScaled ht

end BombieriVinogradov.RealAnalysis
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem abs_psiProgression_sub_psiGlobal_div_totient_le
    {N x : Nat} [NeZero N] (a : Units (ZMod N)) (hx : 0 < x) :
    abs (psiProgression x N (a : ZMod N) - psiGlobal x / (N.totient : Real)) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi)) / (N.totient : Real) +
      Real.log N * Real.log x / ((N.totient : Real) * Real.log (2 : Real)) := by
  have hFinite := DirichletCharacter.norm_totient_mul_residue_sub_sum_le a
    (Finset.Icc 1 x) (fun n => (ArithmeticFunction.vonMangoldt n : Complex))
  rw [<- ofReal_psiProgression, <- ofReal_psiGlobal] at hFinite
  change norm ((N.totient : Complex) * (psiProgression x N (a : ZMod N) : Complex) -
      (psiGlobal x : Complex)) <=
    Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi)) +
    norm ((psiGlobal x : Complex) - VaughanMeanValue.psiCharacterSum x N
      (1 : _root_.DirichletCharacter Complex N)) at hFinite
  have hBound := hFinite.trans (add_le_add (le_refl _)
    (DirichletCharacter.norm_psiGlobal_sub_principal_le_log_mul_log hx))
  rw [<- Complex.ofReal_natCast N.totient, <- Complex.ofReal_mul,
    <- Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hBound
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hNormalized := RealAnalysis.abs_sub_div_le_of_abs_mul_sub_le hTotient hBound
  simpa only [add_div, div_div, mul_comm (Real.log (2 : Real)) (N.totient : Real)]
    using hNormalized

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem abs_psiProgression_sub_psiGlobal_div_totient_le_primitive
    {N x : Nat} [NeZero N] (a : Units (ZMod N)) (hx : 0 < x) :
    abs (psiProgression x N (a : ZMod N) - psiGlobal x / (N.totient : Real)) <=
      Finset.sum N.divisors (fun d =>
        Finset.sum ((LargeSieve.primitiveCharacters d).erase 1)
          (fun chi => norm (VaughanMeanValue.psiCharacterSum x d chi))) / (N.totient : Real) +
      Real.log N * Real.log x / Real.log (2 : Real) := by
  have hCard :
      ((Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card : Real) + 1 =
        (N.totient : Real) := by
    have hCast := congrArg (fun m : Nat => (m : Real))
      (DirichletCharacter.card_nonprincipal_add_one_eq_totient (N := N))
    simpa only [Nat.cast_add, Nat.cast_one] using hCast
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hAverage := RealAnalysis.sum_div_add_error_div_le_sum_div_add_error
    (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
    (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi))
    (fun chi => norm (VaughanMeanValue.psiCharacterSum x chi.conductor chi.primitiveCharacter))
    hTotient hCard
    (fun chi _ => VaughanMeanValue.norm_psiCharacterSum_le_primitive_add_log_mul_log chi hx)
  simp only [div_div, mul_comm (Real.log (2 : Real)) (N.totient : Real)] at hAverage
  have hCombined := (abs_psiProgression_sub_psiGlobal_div_totient_le a hx).trans hAverage
  rw [DirichletCharacter.sum_nonprincipal_eq_sum_primitive_conductors (N := N)
    (fun d chi => norm (VaughanMeanValue.psiCharacterSum x d chi))] at hCombined
  exact hCombined

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive
    {X : Real} {N y : Nat} [NeZero N] (a : Units (ZMod N))
    (hX : 2 <= X) (hy : y <= Nat.floor X) :
    abs (psiProgression y N (a : ZMod N) - psiGlobal y / (N.totient : Real)) <=
      Finset.sum N.divisors (fun d =>
        Finset.sum ((LargeSieve.primitiveCharacters d).erase 1)
          (fun chi => VaughanMeanValue.maximalPsiNorm X chi)) / (N.totient : Real) +
      Real.log N * Real.log X / Real.log (2 : Real) := by
  have hX0 : 0 <= X := by linarith
  have hX1 : 1 <= X := by linarith
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  by_cases hZero : y = 0
  case pos =>
    subst y
    rw [psiProgression_zero, psiGlobal_zero, zero_div, sub_zero, abs_zero]
    exact add_nonneg (div_nonneg
      (Finset.sum_nonneg (fun d _ => Finset.sum_nonneg
        (fun chi _ => VaughanMeanValue.maximalPsiNorm_nonneg X chi))) hTotient.le)
      (RealAnalysis.log_mul_log_div_log_two_nonneg N hX1)
  case neg =>
    apply (abs_psiProgression_sub_psiGlobal_div_totient_le_primitive a
      (Nat.pos_of_ne_zero hZero)).trans
    exact add_le_add (div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun d _ => Finset.sum_le_sum
        (fun chi _ => VaughanMeanValue.norm_psiCharacterSum_le_maximalPsiNorm chi hy)))
      hTotient.le) (RealAnalysis.log_mul_log_nat_le_of_le_floor hX0
        (Nat.pos_of_ne_zero hZero) hy)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem maximalWeightedDiscrepancy_le_primitive
    {X : Real} {N : Nat} [NeZero N] (hX : 2 <= X) :
    maximalWeightedDiscrepancy X N <=
      Finset.sum N.divisors (nonprincipalPrimitiveMaximalSum X) / (N.totient : Real) +
        Real.log N * Real.log X / Real.log (2 : Real) := by
  unfold maximalWeightedDiscrepancy
  exact ciSup_le (fun a => ciSup_le (fun y =>
    abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive
      a hX (Nat.le_of_lt_succ y.isLt)))

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem averageWeightedDiscrepancy_le_primitiveConductorMean
    (Q : Nat) {X : Real} (hX : 2 <= X) :
    averageWeightedDiscrepancy X Q <=
      (1 + Real.log Q) ^ 2 * primitiveConductorMean X Q +
        (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) := by
  have hX1 : 1 <= X := by linarith
  unfold averageWeightedDiscrepancy
  calc
    Finset.sum (Finset.Icc 1 Q) (maximalWeightedDiscrepancy X) <=
        Finset.sum (Finset.Icc 1 Q) (fun q =>
          Finset.sum q.divisors (nonprincipalPrimitiveMaximalSum X) / (q.totient : Real) +
            Real.log q * Real.log X / Real.log (2 : Real)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqPos : 0 < q :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hq).1
      let : NeZero q := NeZero.mk (Nat.ne_of_gt hqPos)
      exact maximalWeightedDiscrepancy_le_primitive hX
    _ = Finset.sum (Finset.Icc 1 Q)
          (fun q => Finset.sum q.divisors (nonprincipalPrimitiveMaximalSum X) /
            (q.totient : Real)) +
        Finset.sum (Finset.Icc 1 Q)
          (fun q => Real.log q * Real.log X / Real.log (2 : Real)) :=
      Finset.sum_add_distrib
    _ <= (1 + Real.log Q) ^ 2 * primitiveConductorMean X Q +
        (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) :=
      add_le_add
        (sum_weighted_divisors_div_totient_le_log_sq Q
          (nonprincipalPrimitiveMaximalSum X) (nonprincipalPrimitiveMaximalSum_nonneg X))
        (RealAnalysis.sum_log_mul_log_div_log_two_le Q (X := X) hX1)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.PrimeCountingConversion


noncomputable def centeredPsiCoefficient (n q : Nat) (a : ZMod q) : Real :=
  (if a = (n : ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
    ArithmeticFunction.vonMangoldt n / (q.totient : Real)


end BombieriVinogradov.PrimeCountingConversion
end

section
namespace BombieriVinogradov.PrimeCountingConversion


theorem sum_centeredPsiCoefficient (N q : Nat) (a : ZMod q) :
    Finset.sum (Finset.Icc 1 N) (fun n => centeredPsiCoefficient n q a) =
      WeightedBombieriVinogradov.psiProgression N q a -
        WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real) := by
  unfold centeredPsiCoefficient WeightedBombieriVinogradov.psiProgression
    WeightedBombieriVinogradov.psiGlobal
  rw [Finset.sum_sub_distrib, Finset.sum_div]


end BombieriVinogradov.PrimeCountingConversion
end

section
namespace BombieriVinogradov.PrimeCountingConversion


theorem abs_sum_centeredPsiCoefficient_le_maximal {X : Real} {q k : Nat}
    (a : Units (ZMod q)) (hk : k <= Nat.floor X) :
    abs (Finset.sum (Finset.Icc 1 k)
      (fun n => centeredPsiCoefficient n q (a : ZMod q))) <=
      WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q := by
  let F : Units (ZMod q) -> Real := fun u =>
    iSup (fun y : Fin (Nat.floor X + 1) =>
      abs (WeightedBombieriVinogradov.psiProgression y.val q (u : ZMod q) -
        WeightedBombieriVinogradov.psiGlobal y.val / (q.totient : Real)))
  let H : Fin (Nat.floor X + 1) -> Real := fun y =>
    abs (WeightedBombieriVinogradov.psiProgression y.val q (a : ZMod q) -
      WeightedBombieriVinogradov.psiGlobal y.val / (q.totient : Real))
  let y : Fin (Nat.floor X + 1) :=
    { val := k, isLt := Nat.lt_succ_of_le hk }
  unfold WeightedBombieriVinogradov.maximalWeightedDiscrepancy
  change abs (Finset.sum (Finset.Icc 1 k)
    (fun n => centeredPsiCoefficient n q (a : ZMod q))) <= iSup F
  calc
    abs (Finset.sum (Finset.Icc 1 k)
      (fun n => centeredPsiCoefficient n q (a : ZMod q))) = H y := by
        dsimp [H, y]
        rw [sum_centeredPsiCoefficient]
    _ <= iSup H := le_ciSup (Set.finite_range H).bddAbove y
    _ = F a := by rfl
    _ <= iSup F := le_ciSup (Set.finite_range F).bddAbove a

end BombieriVinogradov.PrimeCountingConversion
end

open Finset ArithmeticFunction BombieriVinogradov BombieriVinogradov.WeightedBombieriVinogradov

theorem erdos687CharacterProof : OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  classical
  intro x Q B hx
  refine ⟨maximalWeightedDiscrepancy x, ?_, ?_⟩
  · intro q _ a t ht
    have he := PrimeCountingConversion.abs_sum_centeredPsiCoefficient_le_maximal (X := (x : ℝ)) a
      (show t ≤ ⌊(x : ℝ)⌋₊ by simpa using ht)
    have ee : (∑ n ∈ Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1 : ℝ) else 0)
        - 1 / (q.totient : ℝ)) * (Λ n : ℝ)) =
        ∑ n ∈ Icc 1 t, PrimeCountingConversion.centeredPsiCoefficient n q a := by
      apply sum_congr rfl
      intro n _
      unfold PrimeCountingConversion.centeredPsiCoefficient
      by_cases h : (n : ZMod q) = (a : ZMod q)
      · simp [h, sub_mul, div_eq_mul_inv, mul_comm]
      · simp [h, Ne.symm h, div_eq_mul_inv, mul_comm]
    simpa only [ee] using he
  · have hx' : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx.le
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by linarith
    let F : ℕ → ℝ := fun d => if Nat.Coprime d B then nonprincipalPrimitiveMaximalSum (x : ℝ) d else 0
    have hF_nn : ∀ d : ℕ, 0 ≤ F d := fun d => by
      dsimp only [F]
      split_ifs
      · exact nonprincipalPrimitiveMaximalSum_nonneg (x : ℝ) d
      · exact le_refl 0
    have hS1 : ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B), maximalWeightedDiscrepancy (x : ℝ) q ≤
        (∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B), (∑ d ∈ q.divisors, F d) / (q.totient : ℝ)) +
        ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B), Real.log (q : ℝ) * Real.log (x : ℝ) / Real.log 2 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hqIcc, hqCop⟩ := Finset.mem_filter.mp hq
      have hqPos : 0 < q := Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hqIcc).1
      have : NeZero q := NeZero.mk (Nat.ne_of_gt hqPos)
      have hprim := maximalWeightedDiscrepancy_le_primitive (X := (x : ℝ)) (N := q) hx'
      have hdiv_eq : ∑ d ∈ q.divisors, nonprincipalPrimitiveMaximalSum (x : ℝ) d = ∑ d ∈ q.divisors, F d := by
        apply Finset.sum_congr rfl
        intro d hd
        dsimp only [F]
        rw [if_pos (hqCop.coprime_dvd_left (Nat.dvd_of_mem_divisors hd))]
      rwa [hdiv_eq] at hprim
    have hPart1 : ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B), (∑ d ∈ q.divisors, F d) / (q.totient : ℝ) ≤
        (1 + Real.log (Q : ℝ)) ^ 2 *
          ∑ d ∈ (Icc 1 Q).filter (fun d => Nat.Coprime d B),
            nonprincipalPrimitiveMaximalSum (x : ℝ) d / (d.totient : ℝ) := by
      have hSub : ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B), (∑ d ∈ q.divisors, F d) / (q.totient : ℝ) ≤
          ∑ q ∈ Icc 1 Q, (∑ d ∈ q.divisors, F d) / (q.totient : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun q _ _ =>
          div_nonneg (Finset.sum_nonneg fun d _ => hF_nn d) (Nat.cast_nonneg _))
      have hLogSq := sum_weighted_divisors_div_totient_le_log_sq Q F hF_nn
      have hFilt : ∑ d ∈ Icc 1 Q, F d / (d.totient : ℝ) =
          ∑ d ∈ (Icc 1 Q).filter (fun d => Nat.Coprime d B),
            nonprincipalPrimitiveMaximalSum (x : ℝ) d / (d.totient : ℝ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d _
        dsimp only [F]
        split_ifs <;> simp
      rw [hFilt] at hLogSq
      exact hSub.trans hLogSq
    have hPart2 : ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B), Real.log (q : ℝ) * Real.log (x : ℝ) / Real.log 2 ≤
        (Q : ℝ) * Real.log (Q : ℝ) * Real.log (x : ℝ) / Real.log 2 := by
      have hSub : ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B), Real.log (q : ℝ) * Real.log (x : ℝ) / Real.log 2 ≤
          ∑ q ∈ Icc 1 Q, Real.log (q : ℝ) * Real.log (x : ℝ) / Real.log 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun q _ _ =>
          RealAnalysis.log_mul_log_div_log_two_nonneg q hx1)
      exact hSub.trans (RealAnalysis.sum_log_mul_log_div_log_two_le Q (X := (x : ℝ)) hx1)
    have hTotal := hS1.trans (add_le_add hPart1 hPart2)
    simpa only [nonprincipalPrimitiveMaximalSum, LargeSieve.primitiveCharacters,
      VaughanMeanValue.maximalPsiNorm, VaughanMeanValue.psiCharacterSum, Nat.floor_natCast] using hTotal


theorem OMA.solution : OMA.R_Green46_green_46_variants_lower_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H1_R1.main erdos687LandauPageProof erdos687VaughanProof erdos687CharacterProof
