import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 states the same proposition as OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2,
-- solved in proofs/Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean (LTS 3401819). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/340181907016a9f0dab71b5eb9cd7bb08db05a91/proofs/Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

/-!
# Proof of Elementary van der Corput / Kusmin–Landau Bound (`VK_split_R1.H2`)
(`Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2`)

Proves `‖∑_{N < n ≤ M} n^{-iτ}‖ ≤ C * N * exp(-c * (log N)^3 / (log |τ|)^2)` for `|τ|^(2/3) ≤ N ≤ |τ|^2`
using:
1. Kusmin–Landau summation by parts (`|τ| ≤ N ≤ |τ|^2`), and
2. Weyl–van der Corput A-process + Kusmin–Landau (`|τ|^(2/3) ≤ N < |τ|`).
-/

open Finset Real Complex
open scoped BigOperators ComplexConjugate

namespace KusminLandauWeyl

/-! ### Part 1: Kusmin–Landau Lemma -/

private noncomputable def klWeight (θ : ℝ) : ℂ :=
  -((1 / 2 : ℝ) : ℂ) - Complex.I * ((Real.cos (θ / 2) / (2 * Real.sin (θ / 2)) : ℝ) : ℂ)

private lemma klWeight_mul_exp_sub_one {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    klWeight θ * (Complex.exp (Complex.I * (θ : ℂ)) - 1) = 1 := by
  have hθ : θ = 2 * (θ / 2) := by ring
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      (((Real.cos θ - 1 : ℝ) : ℂ) + Complex.I * (Real.sin θ : ℂ)) := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    push_cast; ring
  rw [hexp]
  have hcos : Real.cos θ - 1 = -2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [hθ, Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [hθ, Real.sin_two_mul]
  rw [hcos, hsin2]
  apply Complex.ext
  · simp only [klWeight, Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_re, Complex.mul_im,
      Complex.sub_im, Complex.neg_im, Complex.add_im, Complex.one_re, zero_mul, sub_zero,
      one_mul, zero_add, mul_zero]
    field_simp [hsin]
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  · simp only [klWeight, Complex.mul_im, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_re, Complex.mul_re,
      Complex.sub_im, Complex.neg_im, Complex.add_im, Complex.one_im, zero_mul, sub_zero,
      one_mul, zero_add, mul_zero]
    field_simp [hsin]; ring

private lemma norm_klWeight_le {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ ≤ Real.pi) :
    ‖klWeight θ‖ ≤ Real.pi / (2 * θ) := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_ge : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have h := Real.mul_le_sin (show 0 ≤ θ / 2 by linarith) (show θ / 2 ≤ Real.pi / 2 by linarith)
    linarith [show (2 / Real.pi) * (θ / 2) = θ / Real.pi by field_simp [Real.pi_pos.ne']]
  have hsq : ‖klWeight θ‖ ^ 2 = (1 / (2 * Real.sin (θ / 2))) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [klWeight, Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.neg_im,
      Complex.mul_im, zero_mul, sub_zero, one_mul, mul_zero, add_zero]
    field_simp [hsin_pos.ne']
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hnorm : ‖klWeight θ‖ = 1 / (2 * Real.sin (θ / 2)) := by
    have h1 : 0 ≤ ‖klWeight θ‖ := norm_nonneg _
    have h2 : 0 ≤ 1 / (2 * Real.sin (θ / 2)) := by positivity
    nlinarith
  rw [hnorm]
  calc 1 / (2 * Real.sin (θ / 2))
      ≤ 1 / (2 * (θ / Real.pi)) := one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = Real.pi / (2 * θ) := by field_simp [Real.pi_pos.ne', hθ0.ne']

private lemma norm_klWeight_sub_eq {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ ≤ θ₂) (h2 : θ₂ ≤ Real.pi) :
    ‖klWeight θ₁ - klWeight θ₂‖ =
      Real.cos (θ₁ / 2) / (2 * Real.sin (θ₁ / 2)) - Real.cos (θ₂ / 2) / (2 * Real.sin (θ₂ / 2)) := by
  have hs1 : 0 < Real.sin (θ₁ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hs2 : 0 < Real.sin (θ₂ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hdiff : klWeight θ₁ - klWeight θ₂ =
      -Complex.I * (((Real.cos (θ₁ / 2) / (2 * Real.sin (θ₁ / 2)) -
        Real.cos (θ₂ / 2) / (2 * Real.sin (θ₂ / 2)) : ℝ) : ℂ)) := by
    simp only [klWeight]; push_cast; ring
  rw [hdiff, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  apply abs_of_nonneg
  have hcos_le : Real.cos (θ₂ / 2) ≤ Real.cos (θ₁ / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  have hsin_le : Real.sin (θ₁ / 2) ≤ Real.sin (θ₂ / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hcos_nn : 0 ≤ Real.cos (θ₂ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have h1 : Real.cos (θ₂ / 2) / (2 * Real.sin (θ₂ / 2)) ≤ Real.cos (θ₁ / 2) / (2 * Real.sin (θ₁ / 2)) :=
    div_le_div₀ (by linarith) hcos_le (by positivity) (by linarith)
  linarith

private lemma kusmin_landau_antitone {N M : ℕ} (hNM : N ≤ M) (φ : ℕ → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hd_lo : ∀ n ∈ Finset.Ico (N + 1) M, lam ≤ φ (n + 1) - φ n)
    (hd_hi : ∀ n ∈ Finset.Ico (N + 1) M, φ (n + 1) - φ n ≤ Real.pi)
    (hd_anti : ∀ n ∈ Finset.Ico (N + 1) (M - 1), φ (n + 2) - φ (n + 1) ≤ φ (n + 1) - φ n) :
    ‖∑ n ∈ Finset.Ioc N M, Complex.exp (Complex.I * (φ n : ℂ))‖ ≤ 1 + 8 / lam := by
  by_cases hM : M ≤ N + 1
  · have hcard : (Finset.Ioc N M).card ≤ 1 := by rw [Nat.card_Ioc]; omega
    calc ‖∑ n ∈ Finset.Ioc N M, Complex.exp (Complex.I * (φ n : ℂ))‖
        ≤ ∑ n ∈ Finset.Ioc N M, ‖Complex.exp (Complex.I * (φ n : ℂ))‖ := norm_sum_le _ _
      _ = ((Finset.Ioc N M).card : ℝ) := by
          have : ∀ n : ℕ, ‖Complex.exp (Complex.I * (φ n : ℂ))‖ = 1 := fun n => by
            rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
          simp [this]
      _ ≤ 1 := by exact_mod_cast hcard
      _ ≤ 1 + 8 / lam := by linarith [show 0 < 8 / lam by positivity]
  · push Not at hM
    let e : ℕ → ℂ := fun n => Complex.exp (Complex.I * (φ n : ℂ))
    let d : ℕ → ℝ := fun n => φ (n + 1) - φ n
    let w : ℕ → ℂ := fun n => klWeight (d n)
    have he_norm : ∀ n : ℕ, ‖e n‖ = 1 := fun n => by
      simp only [e]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hstep : ∀ n ∈ Finset.Ico (N + 1) M, e n = w n * (e (n + 1) - e n) := by
      intro n hn
      have hd0 : 0 < d n := lt_of_lt_of_le hlam (hd_lo n hn)
      have hdπ : d n ≤ Real.pi := hd_hi n hn
      have hsin : Real.sin (d n / 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
      have hdiff : e (n + 1) - e n = e n * (Complex.exp (Complex.I * (d n : ℂ)) - 1) := by
        simp only [e, d, mul_sub, ← Complex.exp_add]; push_cast; ring_nf
      rw [hdiff, ← mul_assoc, mul_comm (w n) (e n), mul_assoc,
          klWeight_mul_exp_sub_one hsin, mul_one]
    -- Split off n = M
    have hsplitM : Finset.Ioc N M = insert M (Finset.Ico (N + 1) M) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnotM : M ∉ Finset.Ico (N + 1) M := by simp only [Finset.mem_Ico]; omega
    -- Summation by parts on Ico (N + 1) M
    have hsbp : ∀ K : ℕ, N + 1 < K →
        ∑ n ∈ Finset.Ico (N + 1) K, w n * (e (n + 1) - e n) =
          w (K - 1) * e K - w (N + 1) * e (N + 1) +
            ∑ n ∈ Finset.Ico (N + 1) (K - 1), (w n - w (n + 1)) * e (n + 1) := by
      intro K hK
      induction K with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = N + 1
        · subst hk
          have h1 : Finset.Ico (N + 1) (N + 1 + 1) = {N + 1} := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
          have h2 : Finset.Ico (N + 1) (N + 1) = ∅ := Finset.Ico_self _
          rw [h1, Nat.add_sub_cancel, h2, Finset.sum_singleton, Finset.sum_empty]; ring
        · have hkgt : N + 1 < k := by omega
          have hIco1 : Finset.Ico (N + 1) (k + 1) = insert k (Finset.Ico (N + 1) k) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hIco2 : Finset.Ico (N + 1) k = insert (k - 1) (Finset.Ico (N + 1) (k - 1)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco1, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), ih hkgt,
              Nat.add_sub_cancel, hIco2, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
          have hkm1 : k - 1 + 1 = k := by omega
          rw [hkm1]; ring
    have hsum_eq : ∑ n ∈ Finset.Ioc N M, e n =
        e M + (w (M - 1) * e M - w (N + 1) * e (N + 1) +
          ∑ n ∈ Finset.Ico (N + 1) (M - 1), (w n - w (n + 1)) * e (n + 1)) := by
      rw [hsplitM, Finset.sum_insert hnotM, Finset.sum_congr rfl hstep, hsbp M hM]
    -- Telescope ∑ ‖w n - w (n + 1)‖
    let cotH : ℕ → ℝ := fun n => Real.cos (d n / 2) / (2 * Real.sin (d n / 2))
    have hdiff_norm : ∀ n ∈ Finset.Ico (N + 1) (M - 1), ‖w n - w (n + 1)‖ = cotH (n + 1) - cotH n := by
      intro n hn
      have hn1 : n ∈ Finset.Ico (N + 1) M := by
        simp only [Finset.mem_Ico] at hn ⊢; omega
      have hn2 : n + 1 ∈ Finset.Ico (N + 1) M := by
        simp only [Finset.mem_Ico] at hn ⊢; omega
      rw [norm_sub_rev]
      exact norm_klWeight_sub_eq (lt_of_lt_of_le hlam (hd_lo (n + 1) hn2)) (hd_anti n hn) (hd_hi n hn1)
    have htel : ∑ n ∈ Finset.Ico (N + 1) (M - 1), (cotH (n + 1) - cotH n) = cotH (M - 1) - cotH (N + 1) := by
      suffices ∀ K : ℕ, N + 1 ≤ K →
          ∑ n ∈ Finset.Ico (N + 1) K, (cotH (n + 1) - cotH n) = cotH K - cotH (N + 1) from
        this (M - 1) (by omega)
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ k hNk ih =>
        have hIco : Finset.Ico (N + 1) (k + 1) = insert k (Finset.Ico (N + 1) k) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), ih]; ring
    have hw_M1 : ‖w (M - 1)‖ ≤ Real.pi / (2 * lam) := by
      have hm : M - 1 ∈ Finset.Ico (N + 1) M := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      exact (norm_klWeight_le (lt_of_lt_of_le hlam (hd_lo _ hm)) (hd_hi _ hm)).trans
        (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith [hd_lo _ hm]))
    have hw_N1 : ‖w (N + 1)‖ ≤ Real.pi / (2 * lam) := by
      have hm : N + 1 ∈ Finset.Ico (N + 1) M := Finset.mem_Ico.mpr ⟨le_rfl, hM⟩
      exact (norm_klWeight_le (lt_of_lt_of_le hlam (hd_lo _ hm)) (hd_hi _ hm)).trans
        (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith [hd_lo _ hm]))
    have hcot_le : cotH (M - 1) - cotH (N + 1) ≤ Real.pi / (2 * lam) := by
      have hm : M - 1 ∈ Finset.Ico (N + 1) M := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hn : N + 1 ∈ Finset.Ico (N + 1) M := Finset.mem_Ico.mpr ⟨le_rfl, hM⟩
      have hcotN_nn : 0 ≤ cotH (N + 1) := by
        apply div_nonneg
        · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hlam, hd_lo _ hn, Real.pi_pos], by linarith [hd_hi _ hn]⟩
        · exact mul_nonneg (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith [hlam, hd_lo _ hn]) (by linarith [hd_hi _ hn, Real.pi_pos])).le
      have hcotM_le : cotH (M - 1) ≤ ‖w (M - 1)‖ := by
        have h1 : |cotH (M - 1)| ≤ ‖w (M - 1)‖ := by
          have : (w (M - 1)).im = -cotH (M - 1) := by
            simp only [w, klWeight, cotH, Complex.sub_im, Complex.neg_im, Complex.ofReal_im,
              Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
            ring
          have h2 := Complex.abs_im_le_norm (w (M - 1))
          rwa [this, abs_neg] at h2
        exact (le_abs_self _).trans h1
      linarith
    have hint_le : ‖∑ n ∈ Finset.Ico (N + 1) (M - 1), (w n - w (n + 1)) * e (n + 1)‖ ≤ Real.pi / (2 * lam) := by
      calc ‖∑ n ∈ Finset.Ico (N + 1) (M - 1), (w n - w (n + 1)) * e (n + 1)‖
          ≤ ∑ n ∈ Finset.Ico (N + 1) (M - 1), ‖(w n - w (n + 1)) * e (n + 1)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Ico (N + 1) (M - 1), (cotH (n + 1) - cotH n) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [norm_mul, he_norm, mul_one, hdiff_norm n hn]
        _ = cotH (M - 1) - cotH (N + 1) := htel
        _ ≤ Real.pi / (2 * lam) := hcot_le
    rw [hsum_eq]
    have htri : ‖e M + (w (M - 1) * e M - w (N + 1) * e (N + 1) +
        ∑ n ∈ Finset.Ico (N + 1) (M - 1), (w n - w (n + 1)) * e (n + 1))‖ ≤
        ‖e M‖ + ‖w (M - 1) * e M‖ + ‖w (N + 1) * e (N + 1)‖ +
        ‖∑ n ∈ Finset.Ico (N + 1) (M - 1), (w n - w (n + 1)) * e (n + 1)‖ := by
      have h1 := norm_add_le (e M) (w (M - 1) * e M - w (N + 1) * e (N + 1) +
        ∑ n ∈ Finset.Ico (N + 1) (M - 1), (w n - w (n + 1)) * e (n + 1))
      have h2 := norm_add_le (w (M - 1) * e M - w (N + 1) * e (N + 1))
        (∑ n ∈ Finset.Ico (N + 1) (M - 1), (w n - w (n + 1)) * e (n + 1))
      have h3 := norm_sub_le (w (M - 1) * e M) (w (N + 1) * e (N + 1))
      linarith
    rw [he_norm M, norm_mul, he_norm M, mul_one, norm_mul, he_norm (N + 1), mul_one] at htri
    have hpi_le : 3 * Real.pi / (2 * lam) ≤ 8 / lam := by
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      rw [div_le_div_iff₀ (by positivity) hlam]
      nlinarith
    linarith [show Real.pi / (2 * lam) + Real.pi / (2 * lam) + Real.pi / (2 * lam) = 3 * Real.pi / (2 * lam) by ring]

/-! ### Part 2: Weyl–van der Corput Inequality -/

private lemma weyl_vdc {N M H : ℕ} (hNM : N ≤ M) (hH : 1 ≤ H) (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    (H : ℝ) * ‖∑ n ∈ Finset.Ioc N M, a n‖ ^ 2 ≤
      ((M - N + H : ℕ) : ℝ) * (((M - N : ℕ) : ℝ) +
        2 * ∑ h ∈ Finset.Icc 1 (H - 1), ‖∑ n ∈ Finset.Ioc N (M - h), a (n + h) * conj (a n)‖) := by
  let b : ℕ → ℂ := fun n => if n ∈ Finset.Ioc N M then a n else 0
  have hb_sum : (H : ℂ) * ∑ n ∈ Finset.Ioc N M, a n =
      ∑ m ∈ Finset.Ioc N (M + H), ∑ h ∈ Finset.range H, b (m - h) := by
    rw [Finset.sum_comm]
    have hinner : ∀ h ∈ Finset.range H, ∑ m ∈ Finset.Ioc N (M + H), b (m - h) = ∑ n ∈ Finset.Ioc N M, a n := by
      intro h hh
      have hh_lt : h < H := Finset.mem_range.mp hh
      have hsub : (Finset.Ioc N (M + H)).filter (fun m => m - h ∈ Finset.Ioc N M) =
          (Finset.Ioc N M).image (fun n => n + h) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
        constructor
        · rintro ⟨⟨_, _⟩, h1, h2⟩
          exact ⟨m - h, ⟨h1, h2⟩, by omega⟩
        · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
          exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      calc ∑ m ∈ Finset.Ioc N (M + H), b (m - h)
          = ∑ m ∈ (Finset.Ioc N (M + H)).filter (fun m => m - h ∈ Finset.Ioc N M), a (m - h) := by
            rw [Finset.sum_filter]
        _ = ∑ m ∈ (Finset.Ioc N M).image (fun n => n + h), a (m - h) := by rw [hsub]
        _ = ∑ n ∈ Finset.Ioc N M, a n := by
            rw [Finset.sum_image (fun x _ y _ hxy => by omega)]
            refine Finset.sum_congr rfl fun n _ => by simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Cauchy–Schwarz on m ∈ Ioc N (M + H)
  have hcs : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ioc N M, a n‖ ^ 2 ≤
      ((M - N + H : ℕ) : ℝ) * ∑ m ∈ Finset.Ioc N (M + H), ‖∑ h ∈ Finset.range H, b (m - h)‖ ^ 2 := by
    have h1 : ‖(H : ℂ) * ∑ n ∈ Finset.Ioc N M, a n‖ ^ 2 =
        (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ioc N M, a n‖ ^ 2 := by
      rw [norm_mul, Complex.norm_natCast, mul_pow]
    rw [← h1, hb_sum]
    have htri : ‖∑ m ∈ Finset.Ioc N (M + H), ∑ h ∈ Finset.range H, b (m - h)‖ ≤
        ∑ m ∈ Finset.Ioc N (M + H), ‖∑ h ∈ Finset.range H, b (m - h)‖ := norm_sum_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs' := sq_sum_le_card_mul_sum_sq (s := Finset.Ioc N (M + H))
      (f := fun m => ‖∑ h ∈ Finset.range H, b (m - h)‖)
    have hcard : (Finset.Ioc N (M + H)).card = M - N + H := by rw [Nat.card_Ioc]; omega
    rw [hcard] at hcs'
    exact hsq.trans hcs'
  -- Expand ∑_m ‖∑_h b(m - h)‖^2 = Re ∑_{h₁, h₂} ∑_m b(m - h₁) * conj(b(m - h₂))
  have hexpand : ∑ m ∈ Finset.Ioc N (M + H), ‖∑ h ∈ Finset.range H, b (m - h)‖ ^ 2 =
      ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
        (∑ m ∈ Finset.Ioc N (M + H), b (m - h₁) * conj (b (m - h₂))).re := by
    have hterm : ∀ m : ℕ, ‖∑ h ∈ Finset.range H, b (m - h)‖ ^ 2 =
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H, (b (m - h₁) * conj (b (m - h₂))).re := by
      intro m
      have h1 : ((‖∑ h ∈ Finset.range H, b (m - h)‖ ^ 2 : ℝ) : ℂ) =
          (∑ h ∈ Finset.range H, b (m - h)) * conj (∑ h ∈ Finset.range H, b (m - h)) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hre := congrArg Complex.re h1
      rw [Complex.ofReal_re, map_sum, Finset.sum_mul] at hre
      simp_rw [Finset.mul_sum] at hre
      rw [Complex.re_sum] at hre
      rw [hre]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Complex.re_sum]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Complex.re_sum]
  -- Bound each (h₁, h₂) pair
  have hpair_eq : ∀ h₁ ∈ Finset.range H, ∀ h₂ ∈ Finset.range H,
      (∑ m ∈ Finset.Ioc N (M + H), b (m - h₁) * conj (b (m - h₂))).re ≤
        if h₁ = h₂ then ((M - N : ℕ) : ℝ)
        else if h₂ < h₁ then ‖∑ n ∈ Finset.Ioc N (M - (h₁ - h₂)), a (n + (h₁ - h₂)) * conj (a n)‖
        else ‖∑ n ∈ Finset.Ioc N (M - (h₂ - h₁)), a (n + (h₂ - h₁)) * conj (a n)‖ := by
    intro h₁ hh₁ h₂ hh₂
    have h1_lt : h₁ < H := Finset.mem_range.mp hh₁
    have h2_lt : h₂ < H := Finset.mem_range.mp hh₂
    by_cases heq : h₁ = h₂
    · subst heq; rw [if_pos rfl]
      have hsub : (Finset.Ioc N (M + H)).filter (fun m => m - h₁ ∈ Finset.Ioc N M) =
          (Finset.Ioc N M).image (fun n => n + h₁) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
        constructor
        · rintro ⟨⟨_, _⟩, h1, h2⟩; exact ⟨m - h₁, ⟨h1, h2⟩, by omega⟩
        · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      calc (∑ m ∈ Finset.Ioc N (M + H), b (m - h₁) * conj (b (m - h₁))).re
          = ∑ m ∈ Finset.Ioc N (M + H), ‖b (m - h₁)‖ ^ 2 := by
            rw [Complex.re_sum]; refine Finset.sum_congr rfl fun m _ => ?_
            rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        _ = ∑ m ∈ (Finset.Ioc N (M + H)).filter (fun m => m - h₁ ∈ Finset.Ioc N M), ‖a (m - h₁)‖ ^ 2 := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ => ?_; simp only [b]; split_ifs <;> simp
        _ = ∑ n ∈ Finset.Ioc N M, ‖a n‖ ^ 2 := by
            rw [hsub, Finset.sum_image (fun x _ y _ hxy => by omega)]
            refine Finset.sum_congr rfl fun n _ => by simp
        _ ≤ ∑ _n ∈ Finset.Ioc N M, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
            nlinarith [ha n, norm_nonneg (a n)]
        _ = ((M - N : ℕ) : ℝ) := by simp [Nat.card_Ioc]
    · rw [if_neg heq]
      have hshift : ∀ p q : ℕ, p < H → q < H → p < q →
          ∑ m ∈ Finset.Ioc N (M + H), b (m - q) * conj (b (m - p)) =
            ∑ n ∈ Finset.Ioc N (M - (q - p)), conj (a (n + (q - p)) * conj (a n)) := by
        intro p q hp hq hpq
        have hsub : (Finset.Ioc N (M + H)).filter (fun m => m - q ∈ Finset.Ioc N M ∧ m - p ∈ Finset.Ioc N M) =
            (Finset.Ioc N (M - (q - p))).image (fun n => n + q) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
          constructor
          · rintro ⟨⟨_, _⟩, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
            exact ⟨m - q, ⟨h1, by omega⟩, by omega⟩
          · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
            exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        calc ∑ m ∈ Finset.Ioc N (M + H), b (m - q) * conj (b (m - p))
            = ∑ m ∈ (Finset.Ioc N (M + H)).filter (fun m => m - q ∈ Finset.Ioc N M ∧ m - p ∈ Finset.Ioc N M),
                a (m - q) * conj (a (m - p)) := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ => ?_
              simp only [b]; split_ifs <;> simp_all
          _ = ∑ m ∈ (Finset.Ioc N (M - (q - p))).image (fun n => n + q), a (m - q) * conj (a (m - p)) := by
              rw [hsub]
          _ = ∑ n ∈ Finset.Ioc N (M - (q - p)), conj (a (n + (q - p)) * conj (a n)) := by
              rw [Finset.sum_image (fun x _ y _ hxy => by omega)]
              refine Finset.sum_congr rfl fun n _ => ?_
              have h1 : n + q - q = n := by omega
              have h2 : n + q - p = n + (q - p) := by omega
              rw [h1, h2, map_mul, starRingEnd_self_apply, mul_comm]
      by_cases hlt : h₂ < h₁
      · rw [if_pos hlt, hshift h₂ h₁ h2_lt h1_lt hlt, ← map_sum, Complex.conj_re]
        exact Complex.re_le_norm _
      · rw [if_neg hlt]
        have hlt' : h₁ < h₂ := by omega
        have hconj : ∑ m ∈ Finset.Ioc N (M + H), b (m - h₁) * conj (b (m - h₂)) =
            conj (∑ m ∈ Finset.Ioc N (M + H), b (m - h₂) * conj (b (m - h₁))) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_mul, starRingEnd_self_apply, mul_comm]
        rw [hconj, Complex.conj_re, hshift h₁ h₂ h1_lt h2_lt hlt', ← map_sum, Complex.conj_re]
        exact Complex.re_le_norm _
  -- Sum over h₁, h₂ ∈ range H
  have hdouble_le : ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
      (∑ m ∈ Finset.Ioc N (M + H), b (m - h₁) * conj (b (m - h₂))).re ≤
      (H : ℝ) * (((M - N : ℕ) : ℝ) +
        2 * ∑ h ∈ Finset.Icc 1 (H - 1), ‖∑ n ∈ Finset.Ioc N (M - h), a (n + h) * conj (a n)‖) := by
    let F : ℕ → ℝ := fun h => ‖∑ n ∈ Finset.Ioc N (M - h), a (n + h) * conj (a n)‖
    have hstep1 : ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
        (∑ m ∈ Finset.Ioc N (M + H), b (m - h₁) * conj (b (m - h₂))).re ≤
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
          (if h₁ = h₂ then ((M - N : ℕ) : ℝ)
           else if h₂ < h₁ then F (h₁ - h₂) else F (h₂ - h₁)) :=
      Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ => hpair_eq h₁ hh₁ h₂ hh₂
    have hstep2 : ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
        (if h₁ = h₂ then ((M - N : ℕ) : ℝ)
         else if h₂ < h₁ then F (h₁ - h₂) else F (h₂ - h₁)) ≤
        (H : ℝ) * (((M - N : ℕ) : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1), F h) := by
      have hrow : ∀ h₁ ∈ Finset.range H,
          ∑ h₂ ∈ Finset.range H, (if h₁ = h₂ then ((M - N : ℕ) : ℝ)
            else if h₂ < h₁ then F (h₁ - h₂) else F (h₂ - h₁)) ≤
          ((M - N : ℕ) : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1), F h := by
        intro h₁ hh₁
        have h1_lt : h₁ < H := Finset.mem_range.mp hh₁
        have hsplit : ∑ h₂ ∈ Finset.range H, (if h₁ = h₂ then ((M - N : ℕ) : ℝ)
            else if h₂ < h₁ then F (h₁ - h₂) else F (h₂ - h₁)) =
            ((M - N : ℕ) : ℝ) +
              (∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₂ < h₁), F (h₁ - h₂)) +
              (∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₁ < h₂), F (h₂ - h₁)) := by
          have hdisj1 : Disjoint ({h₁} : Finset ℕ) ((Finset.range H).filter (fun h₂ => h₂ < h₁)) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_singleton] at hx1
            simp only [Finset.mem_filter] at hx2; omega
          have hdisj2 : Disjoint ({h₁} ∪ (Finset.range H).filter (fun h₂ => h₂ < h₁))
              ((Finset.range H).filter (fun h₂ => h₁ < h₂)) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hx1 hx2; omega
          have hunion : Finset.range H = ({h₁} ∪ (Finset.range H).filter (fun h₂ => h₂ < h₁)) ∪
              (Finset.range H).filter (fun h₂ => h₁ < h₂) := by
            ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_range]
            omega
          conv_lhs => rw [hunion]
          rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton, if_pos rfl]
          congr 1; congr 1
          · refine Finset.sum_congr rfl fun x hx => ?_
            have := (Finset.mem_filter.mp hx).2
            rw [if_neg (by omega), if_pos this]
          · refine Finset.sum_congr rfl fun x hx => ?_
            have := (Finset.mem_filter.mp hx).2
            rw [if_neg (by omega), if_neg (by omega)]
        rw [hsplit]
        have hlt_le : ∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₂ < h₁), F (h₁ - h₂) ≤
            ∑ h ∈ Finset.Icc 1 (H - 1), F h := by
          have hinj : ∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₂ < h₁), F (h₁ - h₂) =
              ∑ h ∈ ((Finset.range H).filter (fun h₂ => h₂ < h₁)).image (fun h₂ => h₁ - h₂), F h := by
            symm; refine Finset.sum_image fun x hx y hy hxy => ?_
            have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega
          rw [hinj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
          intro h hh
          rcases Finset.mem_image.mp hh with ⟨x, hx, rfl⟩
          have := (Finset.mem_filter.mp hx).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hgt_le : ∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₁ < h₂), F (h₂ - h₁) ≤
            ∑ h ∈ Finset.Icc 1 (H - 1), F h := by
          have hinj : ∑ h₂ ∈ (Finset.range H).filter (fun h₂ => h₁ < h₂), F (h₂ - h₁) =
              ∑ h ∈ ((Finset.range H).filter (fun h₂ => h₁ < h₂)).image (fun h₂ => h₂ - h₁), F h := by
            symm; refine Finset.sum_image fun x hx y hy hxy => ?_
            have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega
          rw [hinj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
          intro h hh
          rcases Finset.mem_image.mp hh with ⟨x, hx, rfl⟩
          have hx1 := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
          have hx2 := (Finset.mem_filter.mp hx).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        linarith
      calc ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
            (if h₁ = h₂ then ((M - N : ℕ) : ℝ) else if h₂ < h₁ then F (h₁ - h₂) else F (h₂ - h₁))
          ≤ ∑ _h₁ ∈ Finset.range H, (((M - N : ℕ) : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1), F h) :=
            Finset.sum_le_sum hrow
        _ = (H : ℝ) * (((M - N : ℕ) : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1), F h) := by simp; ring
    exact hstep1.trans hstep2
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hcomb : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ioc N M, a n‖ ^ 2 ≤
      ((M - N + H : ℕ) : ℝ) * ((H : ℝ) * (((M - N : ℕ) : ℝ) +
        2 * ∑ h ∈ Finset.Icc 1 (H - 1), ‖∑ n ∈ Finset.Ioc N (M - h), a (n + h) * conj (a n)‖)) := by
    rw [hexpand] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hdouble_le (Nat.cast_nonneg _))
  nlinarith

/-! ### Part 3: Application to `n^{-iτ}` for `|τ|^(2/3) ≤ N ≤ |τ|^2` -/

private lemma harmonic_le_log_add_one (H : ℕ) (hH : 1 ≤ H) :
    ∑ h ∈ Finset.Icc 1 H, (1 : ℝ) / (h : ℝ) ≤ Real.log (H : ℝ) + 1 := by
  induction H with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hih := ih hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
      have hdiff : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by
        field_simp [hm1_pos.ne']; ring
      push_cast; linarith

private lemma nat_cpow_neg_I_mul (n : ℕ) (hn : 1 ≤ n) (τ : ℝ) :
    (n : ℂ) ^ (-Complex.I * (τ : ℂ)) = Complex.exp (Complex.I * ((-τ * Real.log (n : ℝ) : ℝ) : ℂ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
      ← Complex.ofReal_natCast n, ← Complex.ofReal_log hn_pos.le]
  congr 1; push_cast; ring

private lemma sum_neg_tau_eq (N M : ℕ) (τ : ℝ) :
    ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * ((-τ : ℝ) : ℂ))‖ =
      ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ := by
  have hconj : ∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * ((-τ : ℝ) : ℂ)) =
      conj (∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (τ : ℂ))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    rw [nat_cpow_neg_I_mul n hn1 (-τ), nat_cpow_neg_I_mul n hn1 τ, ← Complex.exp_conj]
    congr 1; rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  rw [hconj, Complex.norm_conj]

private lemma exp_sum_pos_tau_mid (τ : ℝ) (N M : ℕ) (hτ : 1000 ≤ τ) (hN : 2 ≤ N)
    (hNM : N ≤ M) (hM2N : M ≤ 2 * N) (hlo : τ ^ (2 / 3 : ℝ) ≤ (N : ℝ)) (hNτ : (N : ℝ) < τ) :
    ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ ≤
      100 * (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hτ_pos : 0 < τ := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set H : ℕ := ⌊(N : ℝ) ^ 2 / τ⌋₊
  have hN2τ_ge10 : 10 ≤ (N : ℝ) ^ 2 / τ := by
    have h1 : τ ^ (4 / 3 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have h := Real.rpow_le_rpow (by positivity) hlo (by norm_num : (0 : ℝ) ≤ 2)
      rw [← Real.rpow_mul hτ_pos.le, show (2 / 3 : ℝ) * 2 = 4 / 3 by norm_num, Real.rpow_two] at h
      exact h
    have h2 : τ ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ 2 / τ := by
      rw [le_div_iff₀ hτ_pos]
      calc τ ^ (1 / 3 : ℝ) * τ = τ ^ (1 / 3 : ℝ) * τ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = τ ^ (4 / 3 : ℝ) := by rw [← Real.rpow_add hτ_pos]; norm_num
        _ ≤ (N : ℝ) ^ 2 := h1
    have h3 : (10 : ℝ) ≤ τ ^ (1 / 3 : ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num) hτ (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h10 : (1000 : ℝ) ^ (1 / 3 : ℝ) = 10 := by
        rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    linarith
  have hH10 : 10 ≤ H := Nat.le_floor (by exact_mod_cast hN2τ_ge10)
  have hH_le : (H : ℝ) ≤ (N : ℝ) ^ 2 / τ := Nat.floor_le (by positivity)
  have hH_ge : (N : ℝ) ^ 2 / (2 * τ) ≤ (H : ℝ) := by
    have h1 : (N : ℝ) ^ 2 / τ < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiv : (N : ℝ) ^ 2 / (2 * τ) = ((N : ℝ) ^ 2 / τ) / 2 := by ring
    linarith
  have hH_le_N : H ≤ N := by
    have h1 : (H : ℝ) ≤ (N : ℝ) := by
      calc (H : ℝ) ≤ (N : ℝ) ^ 2 / τ := hH_le
        _ ≤ (N : ℝ) ^ 2 / (N : ℝ) := div_le_div_of_nonneg_left (by positivity) hN_pos hNτ.le
        _ = (N : ℝ) := by field_simp [hN_pos.ne']
    exact_mod_cast h1
  let a : ℕ → ℂ := fun n => if 1 ≤ n then (n : ℂ) ^ (-Complex.I * (τ : ℂ)) else 0
  have ha_bd : ∀ n, ‖a n‖ ≤ 1 := fun n => by
    simp only [a]; split_ifs with h
    · rw [nat_cpow_neg_I_mul n h τ, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    · simp
  have hsum_eq_a : ∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (τ : ℂ)) = ∑ n ∈ Finset.Ioc N M, a n :=
    Finset.sum_congr rfl fun n hn => by simp [a, show 1 ≤ n by have := (Finset.mem_Ioc.mp hn).1; omega]
  rw [hsum_eq_a]
  have hvdc := weyl_vdc hNM (by omega : 1 ≤ H) a ha_bd
  -- Bound each inner sum h ∈ Icc 1 (H - 1) by Kusmin–Landau
  have hinner : ∀ h ∈ Finset.Icc 1 (H - 1),
      ‖∑ n ∈ Finset.Ioc N (M - h), a (n + h) * conj (a n)‖ ≤
        1 + 160 * (N : ℝ) ^ 2 / (τ * (h : ℝ)) := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hhH : h ≤ H - 1 := (Finset.mem_Icc.mp hh).2
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    by_cases hMN : M - h ≤ N
    · have hempty : Finset.Ioc N (M - h) = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty, norm_zero]; positivity
    · push Not at hMN
      let φ : ℕ → ℝ := fun n => -τ * (Real.log ((n + h : ℕ) : ℝ) - Real.log (n : ℝ))
      have hinner_eq : ∑ n ∈ Finset.Ioc N (M - h), a (n + h) * conj (a n) =
          ∑ n ∈ Finset.Ioc N (M - h), Complex.exp (Complex.I * (φ n : ℂ)) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        simp only [a, if_pos (by omega : 1 ≤ n + h), if_pos hn1]
        rw [nat_cpow_neg_I_mul (n + h) (by omega) τ, nat_cpow_neg_I_mul n hn1 τ,
            ← Complex.exp_conj, ← Complex.exp_add]
        congr 1; simp only [φ, map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
      rw [hinner_eq]
      have hd_eq : ∀ n : ℕ, 1 ≤ n →
          φ (n + 1) - φ n = τ * Real.log (1 + (h : ℝ) / ((n : ℝ) * ((n + h + 1 : ℕ) : ℝ))) := by
        intro n hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have h1 : (0 : ℝ) < ((n + h : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have h3 : (0 : ℝ) < ((n + h + 1 : ℕ) : ℝ) := by positivity
        have hrat : ((n + h : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / ((n : ℝ) * ((n + h + 1 : ℕ) : ℝ)) =
            1 + (h : ℝ) / ((n : ℝ) * ((n + h + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hn_pos.ne', h3.ne']; ring
        have hlog : Real.log (1 + (h : ℝ) / ((n : ℝ) * ((n + h + 1 : ℕ) : ℝ))) =
            (Real.log ((n + h : ℕ) : ℝ) - Real.log (n : ℝ)) -
            (Real.log ((n + 1 + h : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) := by
          rw [← hrat, Real.log_div (by positivity) (by positivity),
              Real.log_mul h1.ne' h2.ne', Real.log_mul hn_pos.ne' h3.ne',
              show (n + 1 + h : ℕ) = n + h + 1 by omega]
          ring
        simp only [φ]; rw [hlog]; ring
      have hkl := kusmin_landau_antitone hMN.le φ (τ * (h : ℝ) / (20 * (N : ℝ) ^ 2)) (by positivity)
        (fun n hn => by
          have hn1 : N + 1 ≤ n := (Finset.mem_Ico.mp hn).1
          have hn2 : n < M - h := (Finset.mem_Ico.mp hn).2
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          rw [hd_eq n (by omega)]
          set u : ℝ := (h : ℝ) / ((n : ℝ) * ((n + h + 1 : ℕ) : ℝ))
          have hu_pos : 0 < u := by positivity
          have hu_le1 : u ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : h ≤ n)
            have : (1 : ℝ) ≤ ((n + h + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + h + 1)
            nlinarith
          have hlog_ge : u / 2 ≤ Real.log (1 + u) := by
            have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 + u) by positivity)
            rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub] at h
            have h1 : u / (1 + u) ≤ Real.log (1 + u) := by
              have : 1 / (1 + u) - 1 = -(u / (1 + u)) := by field_simp [(by positivity : 1 + u ≠ 0)]; ring
              linarith
            have h2 : u / 2 ≤ u / (1 + u) := div_le_div_of_nonneg_left hu_pos.le (by positivity) (by linarith)
            linarith
          have hden_le : (n : ℝ) * ((n + h + 1 : ℕ) : ℝ) ≤ 10 * (N : ℝ) ^ 2 := by
            have h1 : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * N)
            have h2 : ((n + h + 1 : ℕ) : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast (by omega : n + h + 1 ≤ 5 * N)
            nlinarith
          have hu_ge : (h : ℝ) / (10 * (N : ℝ) ^ 2) ≤ u :=
            div_le_div_of_nonneg_left hh_pos.le (by positivity) hden_le
          have h3 := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hu_ge (by norm_num)).trans hlog_ge) hτ_pos.le
          linarith [show τ * ((h : ℝ) / (10 * (N : ℝ) ^ 2) / 2) = τ * (h : ℝ) / (20 * (N : ℝ) ^ 2) by ring])
        (fun n hn => by
          have hn1 : N + 1 ≤ n := (Finset.mem_Ico.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          rw [hd_eq n (by omega)]
          set u : ℝ := (h : ℝ) / ((n : ℝ) * ((n + h + 1 : ℕ) : ℝ))
          have hlog_le : Real.log (1 + u) ≤ u := by
            linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + u by positivity)]
          have hu_le : u ≤ (h : ℝ) / (N : ℝ) ^ 2 := by
            apply div_le_div_of_nonneg_left hh_pos.le (by positivity)
            have h1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N ≤ n)
            have h2 : (N : ℝ) ≤ ((n + h + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ n + h + 1)
            nlinarith
          have h1 : τ * Real.log (1 + u) ≤ τ * ((h : ℝ) / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hlog_le.trans hu_le) hτ_pos.le
          have h2 : τ * ((h : ℝ) / (N : ℝ) ^ 2) ≤ 1 := by
            have h3 : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : h ≤ H)
            have h4 : (h : ℝ) ≤ (N : ℝ) ^ 2 / τ := h3.trans hH_le
            have h5 := (le_div_iff₀ hτ_pos).mp h4
            rw [mul_div_assoc', div_le_one (by positivity)]; linarith
          linarith [Real.two_le_pi])
        (fun n hn => by
          have hn1 : N + 1 ≤ n := (Finset.mem_Ico.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          rw [hd_eq (n + 1) (by omega), hd_eq n (by omega)]
          apply mul_le_mul_of_nonneg_left _ hτ_pos.le
          apply Real.log_le_log (by positivity)
          apply add_le_add_right
          apply div_le_div_of_nonneg_left hh_pos.le (by positivity)
          exact mul_le_mul (by exact_mod_cast Nat.le_succ n)
            (by exact_mod_cast (by omega : n + h + 1 ≤ n + 1 + h + 1)) (by positivity) (by positivity))
      calc ‖∑ n ∈ Finset.Ioc N (M - h), Complex.exp (Complex.I * (φ n : ℂ))‖
          ≤ 1 + 8 / (τ * (h : ℝ) / (20 * (N : ℝ) ^ 2)) := hkl
        _ = 1 + 160 * (N : ℝ) ^ 2 / (τ * (h : ℝ)) := by field_simp [hτ_pos.ne', hh_pos.ne']; ring
  -- Sum hinner over h ∈ Icc 1 (H - 1)
  have hsum_h : ∑ h ∈ Finset.Icc 1 (H - 1), ‖∑ n ∈ Finset.Ioc N (M - h), a (n + h) * conj (a n)‖ ≤
      (H : ℝ) + 160 * ((N : ℝ) ^ 2 / τ) * (Real.log (N : ℝ) + 1) := by
    have hharm : ∑ h ∈ Finset.Icc 1 (H - 1), (1 : ℝ) / (h : ℝ) ≤ Real.log (N : ℝ) + 1 := by
      have h1 := harmonic_le_log_add_one (H - 1) (by omega)
      have h2 : Real.log ((H - 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < H - 1)) (by exact_mod_cast (by omega : H - 1 ≤ N))
      linarith
    calc ∑ h ∈ Finset.Icc 1 (H - 1), ‖∑ n ∈ Finset.Ioc N (M - h), a (n + h) * conj (a n)‖
        ≤ ∑ h ∈ Finset.Icc 1 (H - 1), (1 + 160 * (N : ℝ) ^ 2 / (τ * (h : ℝ))) := Finset.sum_le_sum hinner
      _ = ((H - 1 : ℕ) : ℝ) + 160 * ((N : ℝ) ^ 2 / τ) * ∑ h ∈ Finset.Icc 1 (H - 1), (1 : ℝ) / (h : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Finset.mul_sum,
              show H - 1 + 1 - 1 = H - 1 by omega]
          congr 1
          refine Finset.sum_congr rfl fun h _ => by ring
      _ ≤ (H : ℝ) + 160 * ((N : ℝ) ^ 2 / τ) * (Real.log (N : ℝ) + 1) := by
          have hH1 : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
          have h2 := mul_le_mul_of_nonneg_left hharm (by positivity : 0 ≤ 160 * ((N : ℝ) ^ 2 / τ))
          linarith
  have hMN_le : ((M - N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : M - N ≤ N)
  have hMNH_le : ((M - N + H : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : M - N + H ≤ 2 * N)
  have hlogN_le_rpow : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hN_pos] at h1
    linarith
  have hτ_le_N32 : τ ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hlo (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← Real.rpow_mul hτ_pos.le, show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    exact h
  have hN_le_N32 : (N : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  have hN_rpow_54 : (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (5 / 4 : ℝ) by
      conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]; norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  have hS_sq : ‖∑ n ∈ Finset.Ioc N M, a n‖ ^ 2 ≤ 10000 * (N : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : ((N : ℝ) ^ 2 / (2 * τ)) * ‖∑ n ∈ Finset.Ioc N M, a n‖ ^ 2 ≤
        2 * (N : ℝ) * ((N : ℝ) + 2 * ((N : ℝ) ^ 2 / τ) + 320 * ((N : ℝ) ^ 2 / τ) * (4 * (N : ℝ) ^ (1 / 4 : ℝ) + 1)) := by
      have ha1 : ((N : ℝ) ^ 2 / (2 * τ)) * ‖∑ n ∈ Finset.Ioc N M, a n‖ ^ 2 ≤
          (H : ℝ) * ‖∑ n ∈ Finset.Ioc N M, a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hH_ge (sq_nonneg _)
      have ha2 : ((M - N : ℕ) : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1),
          ‖∑ n ∈ Finset.Ioc N (M - h), a (n + h) * conj (a n)‖ ≤
          (N : ℝ) + 2 * ((N : ℝ) ^ 2 / τ) + 320 * ((N : ℝ) ^ 2 / τ) * (4 * (N : ℝ) ^ (1 / 4 : ℝ) + 1) := by
        have h1' : 160 * ((N : ℝ) ^ 2 / τ) * (Real.log (N : ℝ) + 1) ≤
            160 * ((N : ℝ) ^ 2 / τ) * (4 * (N : ℝ) ^ (1 / 4 : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have ha3 := mul_le_mul hMNH_le ha2 (by positivity) (by positivity)
      exact ha1.trans (hvdc.trans ha3)
    have h2 : ‖∑ n ∈ Finset.Ioc N M, a n‖ ^ 2 ≤
        4 * τ + 8 * (N : ℝ) + 1280 * (N : ℝ) * (4 * (N : ℝ) ^ (1 / 4 : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * τ / (N : ℝ) ^ 2 by positivity)
      have hL : (2 * τ / (N : ℝ) ^ 2) * (((N : ℝ) ^ 2 / (2 * τ)) * ‖∑ n ∈ Finset.Ioc N M, a n‖ ^ 2) =
          ‖∑ n ∈ Finset.Ioc N M, a n‖ ^ 2 := by
        field_simp [hτ_pos.ne', hN_pos.ne']
      have hR : (2 * τ / (N : ℝ) ^ 2) * (2 * (N : ℝ) * ((N : ℝ) + 2 * ((N : ℝ) ^ 2 / τ) +
          320 * ((N : ℝ) ^ 2 / τ) * (4 * (N : ℝ) ^ (1 / 4 : ℝ) + 1))) =
          4 * τ + 8 * (N : ℝ) + 1280 * (N : ℝ) * (4 * (N : ℝ) ^ (1 / 4 : ℝ) + 1) := by
        field_simp [hτ_pos.ne', hN_pos.ne']; ring
      linarith
    linarith
  have hS_le : ‖∑ n ∈ Finset.Ioc N M, a n‖ ≤ 100 * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hsq : (100 * (N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = 10000 * (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (3 / 4 : ℝ)), ← Real.rpow_mul hN_pos.le]; norm_num
    nlinarith [norm_nonneg (∑ n ∈ Finset.Ioc N M, a n), Real.rpow_nonneg hN_pos.le (3 / 4 : ℝ)]
  have hN34_eq : (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    conv_rhs => lhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos]; norm_num
  rw [hN34_eq] at hS_le
  linarith [show 100 * ((N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ))) = 100 * (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) by ring]

private lemma exp_sum_pos_tau_ge (τ : ℝ) (N M : ℕ) (hτ : 1000 ≤ τ) (hN : 2 ≤ N)
    (hNM : N ≤ M) (hM2N : M ≤ 2 * N) (hlo : τ ^ (2 / 3 : ℝ) ≤ (N : ℝ)) (hhi : (N : ℝ) ≤ τ ^ 2) :
    ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ ≤
      100 * (N : ℝ) * Real.exp (-(1 / 32 : ℝ) * (Real.log (N : ℝ)) ^ 3 / (Real.log τ) ^ 2) := by
  have hτ_pos : 0 < τ := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogτ_pos : 0 < Real.log τ := Real.log_pos (by linarith)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.log τ := by
    have := Real.log_le_log hN_pos hhi
    rwa [Real.log_pow] at this
  have hcube_le : (Real.log (N : ℝ)) ^ 3 / (Real.log τ) ^ 2 ≤ 4 * Real.log (N : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : (Real.log (N : ℝ)) ^ 2 ≤ 4 * (Real.log τ) ^ 2 := by nlinarith
    nlinarith
  have hexp_ge : (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      Real.exp (-(1 / 32 : ℝ) * (Real.log (N : ℝ)) ^ 3 / (Real.log τ) ^ 2) := by
    rw [Real.rpow_def_of_pos hN_pos]
    apply Real.exp_le_exp.mpr
    have h1 : -(1 / 32 : ℝ) * (Real.log (N : ℝ)) ^ 3 / (Real.log τ) ^ 2 =
        -(1 / 32 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (Real.log τ) ^ 2) := by ring
    linarith
  by_cases hNτ : τ ≤ (N : ℝ)
  · -- Case 1: τ ≤ N ≤ τ^2 via Kusmin–Landau directly (with conj to flip sign)
    have hconj : ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ =
        ‖∑ n ∈ Finset.Ioc N M, Complex.exp (Complex.I * ((τ * Real.log (n : ℝ) : ℝ) : ℂ))‖ := by
      rw [← sum_neg_tau_eq]
      congr 1; refine Finset.sum_congr rfl fun n hn => ?_
      rw [nat_cpow_neg_I_mul n (by have := (Finset.mem_Ioc.mp hn).1; omega) (-τ)]
      simp
    rw [hconj]
    have hkl := kusmin_landau_antitone hNM (fun n => τ * Real.log (n : ℝ)) (τ / (3 * (N : ℝ)))
      (by positivity)
      (fun n hn => by
        have hn1 : N + 1 ≤ n := (Finset.mem_Ico.mp hn).1
        have hn2 : n < M := (Finset.mem_Ico.mp hn).2
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hlog_ge : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (div_pos hn_pos hnp1_pos)
          rw [Real.log_div hn_pos.ne' hnp1_pos.ne'] at h
          have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hnp1_pos.ne']; ring
          linarith
        have hnp1_le : ((n + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 3 * N)
        have h1 : 1 / (3 * (N : ℝ)) ≤ 1 / ((n + 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le hnp1_pos hnp1_le
        have h2 : τ * (1 / (3 * (N : ℝ))) ≤ τ * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (h1.trans hlog_ge) hτ_pos.le
        linarith [show τ * (1 / (3 * (N : ℝ))) = τ / (3 * (N : ℝ)) by ring])
      (fun n hn => by
        have hn1 : N + 1 ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (div_pos hnp1_pos hn_pos)
          rw [Real.log_div hnp1_pos.ne' hn_pos.ne'] at h
          have hsub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
            push_cast; field_simp [hn_pos.ne']; ring
          linarith
        have h1 : τ * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ τ / (N : ℝ) := by
          have h2 : 1 / (n : ℝ) ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hN_pos (by exact_mod_cast (by omega : N ≤ n))
          have h3 := mul_le_mul_of_nonneg_left (hlog_le.trans h2) hτ_pos.le
          linarith [show τ * (1 / (N : ℝ)) = τ / (N : ℝ) by ring]
        have hτN : τ / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hNτ
        linarith [Real.two_le_pi])
      (fun n hn => by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by have := (Finset.mem_Ico.mp hn).1; exact_mod_cast (by omega : 0 < n)
        have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hnp2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
        have hrat : ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ hnp1_pos hn_pos]; push_cast; nlinarith
        have hlog := Real.log_le_log (div_pos hnp2_pos hnp1_pos) hrat
        rw [Real.log_div hnp2_pos.ne' hnp1_pos.ne', Real.log_div hnp1_pos.ne' hn_pos.ne'] at hlog
        have := mul_le_mul_of_nonneg_left hlog hτ_pos.le
        linarith)
    have hN_sqrt : (N : ℝ) / τ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ hτ_pos]
      have hsq : (N : ℝ) ^ (1 / 2 : ℝ) ≤ τ := by
        have h1 := Real.rpow_le_rpow hN_pos.le hhi (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hτ_pos.le, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
          Real.rpow_one] at h1
        exact h1
      have hmul : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      nlinarith [Real.rpow_nonneg hN_pos.le (1 / 2 : ℝ)]
    have hdiv_eq : 8 / (τ / (3 * (N : ℝ))) = 24 * ((N : ℝ) / τ) := by field_simp [hτ_pos.ne', hN_pos.ne']; ring
    have hN12_le : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [show (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) = (N : ℝ) ^ (3 / 4 : ℝ) by
        conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]; norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    calc ‖∑ n ∈ Finset.Ioc N M, Complex.exp (Complex.I * ((τ * Real.log (n : ℝ) : ℝ) : ℂ))‖
        ≤ 1 + 8 / (τ / (3 * (N : ℝ))) := hkl
      _ = 1 + 24 * ((N : ℝ) / τ) := by rw [hdiv_eq]
      _ ≤ 25 * (N : ℝ) ^ (1 / 2 : ℝ) := by linarith
      _ ≤ 100 * ((N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by nlinarith [Real.rpow_nonneg hN_pos.le (1 / 2 : ℝ)]
      _ ≤ 100 * ((N : ℝ) * Real.exp (-(1 / 32 : ℝ) * (Real.log (N : ℝ)) ^ 3 / (Real.log τ) ^ 2)) := by
          gcongr
      _ = 100 * (N : ℝ) * Real.exp (-(1 / 32 : ℝ) * (Real.log (N : ℝ)) ^ 3 / (Real.log τ) ^ 2) := by ring
  · push Not at hNτ
    have hmid := exp_sum_pos_tau_mid τ N M hτ hN hNM hM2N hlo hNτ
    exact hmid.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity))

end KusminLandauWeyl

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨1 / 32, 100, by norm_num, by norm_num, ?_⟩
  intro τ N M hτ hN hNM hM2N hlo hhi
  -- Reduce to τ > 0 via conjugation
  have hpos_case : ∀ t : ℝ, 3 ≤ t → t ^ (2 / 3 : ℝ) ≤ (N : ℝ) → (N : ℝ) ≤ t ^ 2 →
      ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (t : ℂ))‖ ≤
        100 * (N : ℝ) * Real.exp (-(1 / 32 : ℝ) * (Real.log (N : ℝ)) ^ 3 / (Real.log t) ^ 2) := by
    intro t ht htlo hthi
    by_cases ht1000 : 1000 ≤ t
    · exact KusminLandauWeyl.exp_sum_pos_tau_ge t N M ht1000 hN hNM hM2N htlo hthi
    · push Not at ht1000
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have ht_pos : 0 < t := by linarith
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
      have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.log t := by
        have := Real.log_le_log hN_pos hthi; rwa [Real.log_pow] at this
      have hcube_le : (Real.log (N : ℝ)) ^ 3 / (Real.log t) ^ 2 ≤ 4 * Real.log (N : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
        have hsq : (Real.log (N : ℝ)) ^ 2 ≤ 4 * (Real.log t) ^ 2 := by nlinarith
        nlinarith
      have hexp_ge : (1 / 100 : ℝ) ≤ Real.exp (-(1 / 32 : ℝ) * (Real.log (N : ℝ)) ^ 3 / (Real.log t) ^ 2) := by
        have h1 : (N : ℝ) ^ (-(1 / 8 : ℝ)) ≤
            Real.exp (-(1 / 32 : ℝ) * (Real.log (N : ℝ)) ^ 3 / (Real.log t) ^ 2) := by
          rw [Real.rpow_def_of_pos hN_pos]
          apply Real.exp_le_exp.mpr
          have : -(1 / 32 : ℝ) * (Real.log (N : ℝ)) ^ 3 / (Real.log t) ^ 2 =
              -(1 / 32 : ℝ) * ((Real.log (N : ℝ)) ^ 3 / (Real.log t) ^ 2) := by ring
          linarith
        have h2 : (1 / 100 : ℝ) ≤ (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
          have hN_le : (N : ℝ) ≤ 1000000 := by nlinarith
          calc (1 / 100 : ℝ) ≤ (1000000 : ℝ) ^ (-(1 / 8 : ℝ)) := by
                rw [Real.rpow_neg (by norm_num), one_div, one_div]
                apply inv_anti₀ (by positivity)
                have hpow : ((1000000 : ℝ) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) = 1000000 := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
                have h100 : (100 : ℝ) ^ (8 : ℕ) = 10000000000000000 := by norm_num
                by_contra hlt; push Not at hlt
                have := pow_lt_pow_left₀ hlt (by norm_num) (show 8 ≠ 0 by norm_num)
                linarith
            _ ≤ (N : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_le_rpow_of_nonpos hN_pos hN_le (by norm_num)
        exact h2.trans h1
      have htriv : ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (t : ℂ))‖ ≤ (N : ℝ) := by
        calc ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (t : ℂ))‖
            ≤ ∑ n ∈ Finset.Ioc N M, ‖(n : ℂ) ^ (-Complex.I * (t : ℂ))‖ := norm_sum_le _ _
          _ = ((Finset.Ioc N M).card : ℝ) := by
              have h1 : ∀ n ∈ Finset.Ioc N M, ‖(n : ℂ) ^ (-Complex.I * (t : ℂ))‖ = 1 := fun n hn => by
                rw [KusminLandauWeyl.nat_cpow_neg_I_mul n (by have := (Finset.mem_Ioc.mp hn).1; omega) t,
                    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
              rw [Finset.sum_congr rfl h1]; simp
          _ ≤ (N : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast (by omega : M - N ≤ N)
      calc ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (t : ℂ))‖
          ≤ (N : ℝ) := htriv
        _ = 100 * (N : ℝ) * (1 / 100) := by ring
        _ ≤ 100 * (N : ℝ) * Real.exp (-(1 / 32 : ℝ) * (Real.log (N : ℝ)) ^ 3 / (Real.log t) ^ 2) := by
            gcongr
  rcases le_or_gt 0 τ with hτ0 | hτ0
  · rw [abs_of_nonneg hτ0] at hτ hlo hhi ⊢
    exact hpos_case τ hτ hlo hhi
  · rw [abs_of_neg hτ0] at hτ hlo hhi ⊢
    rw [← KusminLandauWeyl.sum_neg_tau_eq]
    exact hpos_case (-τ) hτ hlo hhi
