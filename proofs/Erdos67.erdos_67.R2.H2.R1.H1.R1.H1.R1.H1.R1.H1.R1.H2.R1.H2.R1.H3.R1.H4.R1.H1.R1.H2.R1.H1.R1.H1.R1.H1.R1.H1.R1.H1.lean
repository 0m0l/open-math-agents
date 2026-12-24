import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 states the same proposition as OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1,
-- solved in proofs/Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.lean (LTS 006d05f). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/006d05f9b193bed392ef4d82a3e57fbb19b064a1/proofs/Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)

/-!
# Proof of Vinogradov–Korobov Dyadic Exponential Sum Bound (`2 ≤ N ≤ |τ|^(2/3)`)

Proves `OMA.R_...H1` directly via:
1. `VKHelpers`: Vinogradov's shift `n ↦ n + x y`, Taylor expansion of `log(1 + x y / n)`,
   two discrete Hölder steps, and 1D Dirichlet kernel spacing bounds, reducing to VMVT (`s = 13 k²`).
2. `VMVTProof`: Classical Vinogradov Mean Value Theorem (`s = 13 k²`, error `k² / 160000`) via
   Karatsuba's `p`-adic method (`12 k` steps, DFT on `(Fin N)^k`, Bertrand's postulate,
   Newton's identities + `Matrix.det_vandermonde` Hensel lifting).
-/

open Finset Real Complex
open scoped Classical BigOperators

namespace VKHelpers

/-- Classical Vinogradov Mean Value Theorem at `s = 13 k²` with saving `k(k+1)/2 - k²/160000`. -/
def VMVTProp : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (k P : ℕ), 3 ≤ k → 1 ≤ P →
      let s := 13 * k ^ 2
      let box := Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 P)
      let J := ((box ×ˢ box).filter (fun xy =>
        ∀ j ∈ Finset.Icc 1 k, ∑ i : Fin s, (xy.1 i) ^ j = ∑ i : Fin s, (xy.2 i) ^ j)).card
      (J : ℝ) ≤ (C * (k : ℝ)) ^ (C * (k : ℝ) ^ 3) *
        (P : ℝ) ^ (2 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + (k : ℝ) ^ 2 / 160000)

section Helpers

/-! ### Part 1: 1D Dirichlet Kernel and Spacing Bound -/

private noncomputable def dirKernel (Q : ℕ) (θ : ℝ) : ℝ :=
  if θ - (round θ : ℝ) = 0 then 2 * (Q : ℝ) + 1
  else min (2 * (Q : ℝ) + 1) (1 / (2 * |θ - (round θ : ℝ)|))

private lemma dirKernel_nonneg (Q : ℕ) (θ : ℝ) : 0 ≤ dirKernel Q θ := by
  unfold dirKernel; split_ifs
  · positivity
  · exact le_min (by positivity) (by positivity)

private lemma dirKernel_le_triv (Q : ℕ) (θ : ℝ) : dirKernel Q θ ≤ 2 * (Q : ℝ) + 1 := by
  unfold dirKernel; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma abs_sin_pi_ge (t : ℝ) (ht : |t| ≤ 1 / 2) : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
  have hpos : ∀ u : ℝ, 0 ≤ u → u ≤ Real.pi / 2 → (2 / Real.pi) * u ≤ Real.sin u := fun u hu0 hu1 =>
    Real.mul_le_sin hu0 hu1
  have habs_le : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have h1 := hpos (Real.pi * |t|) (by positivity) habs_le
  have h2 : (2 / Real.pi) * (Real.pi * |t|) = 2 * |t| := by field_simp [Real.pi_pos.ne']
  rw [h2] at h1
  have hsin_abs : Real.sin (Real.pi * |t|) = |Real.sin (Real.pi * t)| := by
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, abs_of_nonneg ht0]))]
    · rw [abs_of_neg ht0, mul_neg, Real.sin_neg, abs_of_nonpos (by
        have h := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos] : 0 ≤ Real.pi * (-t))
          (by nlinarith [Real.pi_pos, abs_of_neg ht0])
        rw [mul_neg, Real.sin_neg] at h; linarith)]
  linarith

private lemma norm_geom_exp_Icc_le (Q : ℕ) (θ : ℝ) :
    ‖∑ m ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ))‖ ≤
      dirKernel Q θ := by
  have htriv : ‖∑ m ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ))‖ ≤
      2 * (Q : ℝ) + 1 := by
    calc _ ≤ ∑ m ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _m ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          have heq : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (m : ℂ) = ((2 * Real.pi * θ * (m : ℝ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [heq, Complex.norm_exp_ofReal_mul_I]
      _ = ((Finset.Icc (-(Q : ℤ)) (Q : ℤ)).card : ℝ) := by simp
      _ = 2 * (Q : ℝ) + 1 := by
          rw [Int.card_Icc]
          have : (((Q : ℤ) + 1 - -(Q : ℤ)).toNat : ℤ) = 2 * (Q : ℤ) + 1 := by omega
          have h1 : (((Q : ℤ) + 1 - -(Q : ℤ)).toNat : ℝ) = ((2 * (Q : ℤ) + 1 : ℤ) : ℝ) := by exact_mod_cast this
          rw [h1]; push_cast; ring
  unfold dirKernel
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    set t := θ - (round θ : ℝ)
    have ht_le : |t| ≤ 1 / 2 := abs_sub_round θ
    have ht_ne : t ≠ 0 := h0
    set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))
    have hz_ne1 : z ≠ 1 := by
      intro hz1
      have hsin0 : Real.sin (Real.pi * t) = 0 := by
        have h1 : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) = 1 := by
          have : 2 * Real.pi * Complex.I * (t : ℂ) = 2 * Real.pi * Complex.I * (θ : ℂ) - ((round θ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            simp only [t]; push_cast; ring
          have hz1' : Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) = 1 := hz1
          rw [this, Complex.exp_sub, hz1', Complex.exp_int_mul_two_pi_mul_I, div_one]
        have h2 : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1 =
            Complex.exp (Real.pi * Complex.I * (t : ℂ)) * (2 * Complex.I * (Real.sin (Real.pi * t) : ℂ)) := by
          have h3 : Complex.exp (Real.pi * Complex.I * (t : ℂ)) * Complex.exp (Real.pi * Complex.I * (t : ℂ)) =
              Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
          have h4 : Complex.exp (Real.pi * Complex.I * (t : ℂ)) * Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) = 1 := by
            rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
          have h5 : (Complex.ofReal (Real.pi * t) * Complex.I) = Real.pi * Complex.I * (t : ℂ) := by simp only [Complex.ofReal_mul]; ring
          have h6 : (-Complex.ofReal (Real.pi * t) * Complex.I) = -(Real.pi * Complex.I * (t : ℂ)) := by simp only [Complex.ofReal_mul]; ring
          rw [Complex.ofReal_sin, Complex.sin, h5, h6]
          rw [show Complex.exp (Real.pi * Complex.I * (t : ℂ)) * (2 * Complex.I * ((Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) - Complex.exp (Real.pi * Complex.I * (t : ℂ))) * Complex.I / 2)) =
              Complex.I ^ 2 * (Complex.exp (Real.pi * Complex.I * (t : ℂ)) * Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) - Complex.exp (Real.pi * Complex.I * (t : ℂ)) * Complex.exp (Real.pi * Complex.I * (t : ℂ))) by ring,
              Complex.I_sq, h3, h4]; ring
        rw [h1, sub_self] at h2
        have hne_exp : Complex.exp (Real.pi * Complex.I * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
        have hne_2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
        have hzero : (Real.sin (Real.pi * t) : ℂ) = 0 := by
          have := mul_eq_zero.1 h2.symm
          rcases this with h' | h'
          · exact absurd h' hne_exp
          · exact (mul_eq_zero.1 h').resolve_left hne_2I
        exact_mod_cast hzero
      have hge := abs_sin_pi_ge t ht_le
      rw [hsin0, abs_zero] at hge
      exact ht_ne (abs_eq_zero.1 (by linarith [abs_nonneg t]))
    -- Reindex Icc (-Q) Q to range (2*Q + 1)
    have hsum_eq : ∑ m ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ)) =
        Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (Q : ℂ))) * ∑ j ∈ Finset.range (2 * Q + 1), z ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => (m + Q).toNat) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        refine ⟨(j : ℤ) - Q, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        have hcast : ((m + (Q : ℤ)).toNat : ℂ) = (m : ℂ) + (Q : ℂ) := by
          have : ((m + (Q : ℤ)).toNat : ℤ) = m + Q := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        simp only [z, ← Complex.exp_nat_mul, ← Complex.exp_add, hcast]
        congr 1; ring
    rw [hsum_eq, geom_sum_eq hz_ne1, norm_mul, norm_div]
    have hnorm_pref : ‖Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (Q : ℂ)))‖ = 1 := by
      have : -(2 * Real.pi * Complex.I * (θ : ℂ) * (Q : ℂ)) = ((-(2 * Real.pi * θ * (Q : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hnorm_num : ‖z ^ (2 * Q + 1) - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have hz1 : ‖z‖ = 1 := by
        have : 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        simp only [z, this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_pow, hz1, one_pow, norm_one]; norm_num
    have hnorm_den : ‖z - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
      have hz_t : z = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
        have : 2 * Real.pi * Complex.I * (θ : ℂ) = 2 * Real.pi * Complex.I * (t : ℂ) + ((round θ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          simp only [t]; push_cast; ring
        simp only [z, this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hz_t]
      have hfac : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1 =
          Complex.exp (Real.pi * Complex.I * (t : ℂ)) * (2 * Complex.I * (Real.sin (Real.pi * t) : ℂ)) := by
        have h3 : Complex.exp (Real.pi * Complex.I * (t : ℂ)) * Complex.exp (Real.pi * Complex.I * (t : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
        have h4 : Complex.exp (Real.pi * Complex.I * (t : ℂ)) * Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) = 1 := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        have h5 : (Complex.ofReal (Real.pi * t) * Complex.I) = Real.pi * Complex.I * (t : ℂ) := by simp only [Complex.ofReal_mul]; ring
        have h6 : (-Complex.ofReal (Real.pi * t) * Complex.I) = -(Real.pi * Complex.I * (t : ℂ)) := by simp only [Complex.ofReal_mul]; ring
        rw [Complex.ofReal_sin, Complex.sin, h5, h6]
        rw [show Complex.exp (Real.pi * Complex.I * (t : ℂ)) * (2 * Complex.I * ((Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) - Complex.exp (Real.pi * Complex.I * (t : ℂ))) * Complex.I / 2)) =
            Complex.I ^ 2 * (Complex.exp (Real.pi * Complex.I * (t : ℂ)) * Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) - Complex.exp (Real.pi * Complex.I * (t : ℂ)) * Complex.exp (Real.pi * Complex.I * (t : ℂ))) by ring,
            Complex.I_sq, h3, h4]; ring
      rw [hfac, norm_mul, norm_mul, norm_mul]
      have h1 : ‖Complex.exp (Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
        have : Real.pi * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_pref, one_mul, hnorm_den]
    have hsin_ge : 2 * |t| ≤ |Real.sin (Real.pi * t)| := abs_sin_pi_ge t ht_le
    have ht_pos : 0 < |t| := abs_pos.2 ht_ne
    calc ‖z ^ (2 * Q + 1) - 1‖ / (2 * |Real.sin (Real.pi * t)|)
        ≤ 2 / (2 * (2 * |t|)) := div_le_div₀ (by norm_num) hnorm_num (by positivity) (by linarith)
      _ = 1 / (2 * |t|) := by field_simp [ht_pos.ne']

private lemma sum_dirKernel_1d_le (A : ℝ) (Q : ℕ) (hA0 : 0 < A) (hA_le : A ≤ 1 / 2) (hQ : 1 ≤ Q) :
    ∑ m ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), dirKernel Q (A * (m : ℝ)) ≤
      64 * (A * (Q : ℝ) + 1) * ((Q : ℝ) + (1 / A) * (Real.log (2 / A) + 2)) := by
  -- Group m ∈ [-Q, Q] by k = round(A * m) ∈ [-⌈AQ⌉ - 1, ⌈AQ⌉ + 1]
  set K : ℕ := ⌊A * (Q : ℝ)⌋₊ + 1
  have hmaps : ∀ m ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
      round (A * (m : ℝ)) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    have hm_abs : |(m : ℝ)| ≤ (Q : ℝ) := abs_le.2 ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
    have hAm : |A * (m : ℝ)| ≤ A * (Q : ℝ) := by
      rw [abs_mul, abs_of_pos hA0]; exact mul_le_mul_of_nonneg_left hm_abs hA0.le
    have hr : |(round (A * (m : ℝ)) : ℝ)| ≤ A * (Q : ℝ) + 1 / 2 := by
      have h1 := abs_sub_round (A * (m : ℝ))
      linarith [abs_sub_abs_le_abs_sub (round (A * (m : ℝ)) : ℝ) (A * (m : ℝ)), abs_sub_comm (round (A * (m : ℝ)) : ℝ) (A * (m : ℝ))]
    have hK_gt : A * (Q : ℝ) + 1 / 2 < (K : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (A * (Q : ℝ)); simp only [K]; push_cast; linarith
    have hle_K : |(round (A * (m : ℝ)) : ℝ)| < (K : ℝ) + 1 := lt_of_le_of_lt hr hK_gt
    have ⟨hl, hu⟩ := abs_lt.1 hle_K
    have hl' : (-(K : ℤ) - 1 : ℤ) < round (A * (m : ℝ)) := by exact_mod_cast (by push_cast; linarith : (-(K : ℝ) - 1) < (round (A * (m : ℝ)) : ℝ))
    have hu' : round (A * (m : ℝ)) < ((K : ℤ) + 1 : ℤ) := by exact_mod_cast (by push_cast; linarith : (round (A * (m : ℝ)) : ℝ) < (K : ℝ) + 1)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  -- Bound each fiber k: at most 1/A + 2 integers m have round(A * m) = k
  have hfiber : ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      ∑ m ∈ (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).filter (fun m : ℤ => round (A * (m : ℝ)) = k),
        dirKernel Q (A * (m : ℝ)) ≤ 6 * (Q : ℝ) + 3 + (2 / A) * (Real.log (2 / A) + 2) := by
    intro k _
    set F : Finset ℤ := (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).filter (fun m : ℤ => round (A * (m : ℝ)) = k)
    set m₀ : ℤ := round ((k : ℝ) / A)
    -- Every m ∈ F has |A * m - k| ≤ 1/2, so |m - m₀| ≤ 1/(2A) + 1 =: R
    set R : ℕ := ⌊1 / (2 * A)⌋₊ + 2
    have hF_sub : F ⊆ Finset.Icc (m₀ - (R : ℤ)) (m₀ + (R : ℤ)) := by
      intro m hm
      simp only [F, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have h1 : |A * (m : ℝ) - (k : ℝ)| ≤ 1 / 2 := hm.2 ▸ abs_sub_round (A * (m : ℝ))
      have h2 : |(m : ℝ) - (k : ℝ) / A| ≤ 1 / (2 * A) := by
        rw [show (m : ℝ) - (k : ℝ) / A = (A * (m : ℝ) - (k : ℝ)) / A by field_simp [hA0.ne'],
            abs_div, abs_of_pos hA0]
        calc |A * (m : ℝ) - (k : ℝ)| / A ≤ (1 / 2) / A := div_le_div_of_nonneg_right h1 hA0.le
          _ = 1 / (2 * A) := by ring
      have h3 : |(k : ℝ) / A - (m₀ : ℝ)| ≤ 1 / 2 := abs_sub_round ((k : ℝ) / A)
      have h4 : |(m : ℝ) - (m₀ : ℝ)| ≤ 1 / (2 * A) + 1 / 2 := by
        calc |(m : ℝ) - (m₀ : ℝ)| = |((m : ℝ) - (k : ℝ) / A) + ((k : ℝ) / A - (m₀ : ℝ))| := by ring_nf
          _ ≤ |(m : ℝ) - (k : ℝ) / A| + |(k : ℝ) / A - (m₀ : ℝ)| := abs_add_le _ _
          _ ≤ 1 / (2 * A) + 1 / 2 := by linarith
      have hR_gt : 1 / (2 * A) + 1 / 2 < (R : ℝ) := by
        have := Nat.lt_floor_add_one (1 / (2 * A)); simp only [R]; push_cast; linarith
      have ⟨hl, hu⟩ := abs_lt.1 (lt_of_le_of_lt h4 hR_gt)
      have hl' : m₀ - (R : ℤ) < m := by exact_mod_cast (by push_cast; linarith : (m₀ : ℝ) - (R : ℝ) < (m : ℝ))
      have hu' : m < m₀ + (R : ℤ) := by exact_mod_cast (by push_cast; linarith : (m : ℝ) < (m₀ : ℝ) + (R : ℝ))
      omega
    -- Split F into |m - m₀| ≤ 1 (at most 3 elements, each ≤ 2Q+1) and |m - m₀| ≥ 2
    set F_near := F.filter (fun m => |m - m₀| ≤ 1)
    set F_far := F.filter (fun m => 1 < |m - m₀|)
    have hF_split : ∑ m ∈ F, dirKernel Q (A * (m : ℝ)) =
        (∑ m ∈ F_near, dirKernel Q (A * (m : ℝ))) + (∑ m ∈ F_far, dirKernel Q (A * (m : ℝ))) := by
      rw [← Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega)]
      congr 1; ext m; simp only [F_near, F_far, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hm; by_cases hle : |m - m₀| ≤ 1
        · exact Or.inl ⟨hm, hle⟩
        · exact Or.inr ⟨hm, by omega⟩
      · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    rw [hF_split]
    have hnear : ∑ m ∈ F_near, dirKernel Q (A * (m : ℝ)) ≤ 6 * (Q : ℝ) + 3 := by
      have hsub3 : F_near ⊆ Finset.Icc (m₀ - 1) (m₀ + 1) := by
        intro m hm; simp only [F_near, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        have := abs_le.1 hm.2; omega
      calc ∑ m ∈ F_near, dirKernel Q (A * (m : ℝ))
          ≤ ∑ _m ∈ F_near, (2 * (Q : ℝ) + 1) := Finset.sum_le_sum fun m _ => dirKernel_le_triv Q _
        _ = (F_near.card : ℝ) * (2 * (Q : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * (2 * (Q : ℝ) + 1) := by
            have hcard : F_near.card ≤ 3 := (Finset.card_le_card hsub3).trans (by rw [Int.card_Icc]; omega)
            have : (F_near.card : ℝ) ≤ 3 := by exact_mod_cast hcard
            nlinarith
        _ = 6 * (Q : ℝ) + 3 := by ring
    have hfar : ∑ m ∈ F_far, dirKernel Q (A * (m : ℝ)) ≤ (2 / A) * (Real.log (2 / A) + 2) := by
      -- For m ∈ F_far, |m - m₀| ≥ 2, so |A * m - k| ≥ A * (|m - m₀| - 1/2) ≥ (A / 2) * |m - m₀|
      have hpt : ∀ m ∈ F_far, dirKernel Q (A * (m : ℝ)) ≤ (1 / A) * (1 / ((Int.natAbs (m - m₀) : ℕ) : ℝ)) := by
        intro m hm
        simp only [F_far, F, Finset.mem_filter] at hm
        have hdist_ge : (2 : ℝ) ≤ |(m : ℝ) - (m₀ : ℝ)| := by
          have : (2 : ℤ) ≤ |m - m₀| := by omega
          exact_mod_cast this
        have h1 : |(k : ℝ) / A - (m₀ : ℝ)| ≤ 1 / 2 := abs_sub_round ((k : ℝ) / A)
        have h2 : |(m : ℝ) - (k : ℝ) / A| ≥ |(m : ℝ) - (m₀ : ℝ)| - 1 / 2 := by
          have := abs_sub_abs_le_abs_sub ((m : ℝ) - (m₀ : ℝ)) ((k : ℝ) / A - (m₀ : ℝ))
          rw [show ((m : ℝ) - (m₀ : ℝ)) - ((k : ℝ) / A - (m₀ : ℝ)) = (m : ℝ) - (k : ℝ) / A by ring] at this
          linarith
        have h3 : (1 / 2 : ℝ) * |(m : ℝ) - (m₀ : ℝ)| ≤ |(m : ℝ) - (k : ℝ) / A| := by linarith
        have h4 : (A / 2) * |(m : ℝ) - (m₀ : ℝ)| ≤ |A * (m : ℝ) - (round (A * (m : ℝ)) : ℝ)| := by
          rw [hm.1.2, show A * (m : ℝ) - (k : ℝ) = A * ((m : ℝ) - (k : ℝ) / A) by field_simp [hA0.ne'],
              abs_mul, abs_of_pos hA0]
          nlinarith
        have hne : A * (m : ℝ) - (round (A * (m : ℝ)) : ℝ) ≠ 0 := by
          intro h0; rw [h0, abs_zero] at h4; nlinarith
        unfold dirKernel; rw [if_neg hne]
        refine (min_le_right _ _).trans ?_
        have hcast : ((Int.natAbs (m - m₀) : ℕ) : ℝ) = |(m : ℝ) - (m₀ : ℝ)| := by
          have : ((Int.natAbs (m - m₀) : ℤ) : ℝ) = |(m : ℝ) - (m₀ : ℝ)| := by
            rw [Int.natCast_natAbs]; exact_mod_cast rfl
          simpa using this
        rw [hcast, one_div_mul_one_div]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hsub_far : F_far ⊆ (Finset.Icc 2 R).image (fun j : ℕ => m₀ + (j : ℤ)) ∪
          (Finset.Icc 2 R).image (fun j : ℕ => m₀ - (j : ℤ)) := by
        intro m hm
        have hmR := hF_sub (Finset.mem_filter.mp hm).1
        have hgt1 := (Finset.mem_filter.mp hm).2
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image] at hmR ⊢
        by_cases hge : m₀ ≤ m
        · left; rw [abs_of_nonneg (by omega)] at hgt1; refine ⟨(m - m₀).toNat, ⟨by omega, by omega⟩, by omega⟩
        · right; rw [abs_of_neg (by omega)] at hgt1; refine ⟨(m₀ - m).toNat, ⟨by omega, by omega⟩, by omega⟩
      have hharm : ∑ j ∈ Finset.Icc 1 R, (1 : ℝ) / (j : ℝ) ≤ Real.log (R : ℝ) + 1 := by
        have hgen : ∀ m : ℕ, 1 ≤ m → ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) ≤ Real.log (m : ℝ) + 1 := by
          intro m
          induction m with
          | zero => intro h0; omega
          | succ n ih =>
            intro _
            by_cases hn : n = 0
            · subst hn; simp
            · have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
                ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
              have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
              rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog
              have hd : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by field_simp [hn1_pos.ne']; ring
              push_cast; linarith [ih (by omega)]
        exact hgen R (by simp only [R]; omega)
      have hlogR : Real.log (R : ℝ) + 1 ≤ Real.log (2 / A) + 2 := by
        have hR_le : (R : ℝ) ≤ 2 / A := by
          have h1 : (⌊1 / (2 * A)⌋₊ : ℝ) ≤ 1 / (2 * A) := Nat.floor_le (by positivity)
          have h1' : 1 / (2 * A) = (1 / A) / 2 := by ring
          have h2A : 2 / A = 2 * (1 / A) := by ring
          have h2 : (2 : ℝ) ≤ 1 / A := by rw [le_div_iff₀ hA0]; linarith
          simp only [R]; push_cast; linarith
        have hR_pos : (0 : ℝ) < (R : ℝ) := by simp only [R]; positivity
        linarith [Real.log_le_log hR_pos hR_le]
      calc ∑ m ∈ F_far, dirKernel Q (A * (m : ℝ))
          ≤ ∑ m ∈ F_far, (1 / A) * (1 / ((Int.natAbs (m - m₀) : ℕ) : ℝ)) := Finset.sum_le_sum hpt
        _ ≤ ∑ m ∈ (Finset.Icc 2 R).image (fun j : ℕ => m₀ + (j : ℤ)) ∪ (Finset.Icc 2 R).image (fun j : ℕ => m₀ - (j : ℤ)),
              (1 / A) * (1 / ((Int.natAbs (m - m₀) : ℕ) : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_far (fun _ _ _ => by positivity)
        _ ≤ (∑ m ∈ (Finset.Icc 2 R).image (fun j : ℕ => m₀ + (j : ℤ)), (1 / A) * (1 / ((Int.natAbs (m - m₀) : ℕ) : ℝ))) +
            (∑ m ∈ (Finset.Icc 2 R).image (fun j : ℕ => m₀ - (j : ℤ)), (1 / A) * (1 / ((Int.natAbs (m - m₀) : ℕ) : ℝ))) := by
            have h := Finset.sum_union_inter (s₁ := (Finset.Icc 2 R).image (fun j : ℕ => m₀ + (j : ℤ)))
              (s₂ := (Finset.Icc 2 R).image (fun j : ℕ => m₀ - (j : ℤ)))
              (f := fun m => (1 / A) * (1 / ((Int.natAbs (m - m₀) : ℕ) : ℝ)))
            have hnn : 0 ≤ ∑ m ∈ (Finset.Icc 2 R).image (fun j : ℕ => m₀ + (j : ℤ)) ∩ (Finset.Icc 2 R).image (fun j : ℕ => m₀ - (j : ℤ)),
                (1 / A) * (1 / ((Int.natAbs (m - m₀) : ℕ) : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
            linarith
        _ = (2 / A) * ∑ j ∈ Finset.Icc 2 R, (1 : ℝ) / (j : ℝ) := by
            rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.sum_image (fun a _ b _ h => by omega)]
            have h1 : ∑ j ∈ Finset.Icc 2 R, (1 / A) * (1 / ((Int.natAbs (m₀ + (j : ℤ) - m₀) : ℕ) : ℝ)) =
                (1 / A) * ∑ j ∈ Finset.Icc 2 R, (1 : ℝ) / (j : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp
            have h2 : ∑ j ∈ Finset.Icc 2 R, (1 / A) * (1 / ((Int.natAbs (m₀ - (j : ℤ) - m₀) : ℕ) : ℝ)) =
                (1 / A) * ∑ j ∈ Finset.Icc 2 R, (1 : ℝ) / (j : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
                have : m₀ - (j : ℤ) - m₀ = -(j : ℤ) := by ring
                rw [this, Int.natAbs_neg, Int.natAbs_natCast]
            rw [h1, h2]; ring
        _ ≤ (2 / A) * ∑ j ∈ Finset.Icc 1 R, (1 : ℝ) / (j : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩) (fun _ _ _ => by positivity))
              (by positivity)
        _ ≤ (2 / A) * (Real.log (2 / A) + 2) := by gcongr; exact hharm.trans hlogR
    linarith
  calc ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ∑ m ∈ (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).filter (fun m : ℤ => round (A * (m : ℝ)) = k), dirKernel Q (A * (m : ℝ))
      ≤ ∑ _k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (6 * (Q : ℝ) + 3 + (2 / A) * (Real.log (2 / A) + 2)) :=
        Finset.sum_le_sum hfiber
    _ = ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) * (6 * (Q : ℝ) + 3 + (2 / A) * (Real.log (2 / A) + 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (A * (Q : ℝ) + 1)) * (9 * ((Q : ℝ) + (1 / A) * (Real.log (2 / A) + 2))) := by
        have hcard : ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) ≤ 4 * (A * (Q : ℝ) + 1) := by
          rw [Int.card_Icc]; push_cast
          have h1 : (K : ℝ) ≤ A * (Q : ℝ) + 1 := by simp only [K]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ A * (Q : ℝ))]
          have h2 : (-(K : ℤ) : ℝ) = -(K : ℝ) := by push_cast; rfl
          have h3 : (((K : ℤ) + 1 - -(K : ℤ)).toNat : ℝ) = 2 * (K : ℝ) + 1 := by
            have : (((K : ℤ) + 1 - -(K : ℤ)).toNat : ℤ) = 2 * (K : ℤ) + 1 := by omega
            exact_mod_cast this
          rw [h3]; linarith [mul_nonneg hA0.le (Nat.cast_nonneg Q)]
        have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
        have hlog_nn : 0 ≤ Real.log (2 / A) + 2 := by
          have : (4 : ℝ) ≤ 2 / A := by rw [le_div_iff₀ hA0]; linarith
          linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 / A)]
        have h2nd : 6 * (Q : ℝ) + 3 + (2 / A) * (Real.log (2 / A) + 2) ≤ 9 * ((Q : ℝ) + (1 / A) * (Real.log (2 / A) + 2)) := by
          have : (2 / A) * (Real.log (2 / A) + 2) = 2 * ((1 / A) * (Real.log (2 / A) + 2)) := by ring
          nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / A) hlog_nn]
        exact mul_le_mul hcard h2nd (by positivity) (by positivity)
    _ ≤ 64 * (A * (Q : ℝ) + 1) * ((Q : ℝ) + (1 / A) * (Real.log (2 / A) + 2)) := by
        have hlog_nn : 0 ≤ Real.log (2 / A) + 2 := by
          have : (4 : ℝ) ≤ 2 / A := by rw [le_div_iff₀ hA0]; linarith
          linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 / A)]
        have hpos : 0 ≤ (A * (Q : ℝ) + 1) * ((Q : ℝ) + (1 / A) * (Real.log (2 / A) + 2)) := by positivity
        nlinarith

/-! ### Part 2: Taylor Remainder for `log (1 + z)` and Discrete Hölder -/

private lemma log_one_add_taylor_err (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 4) (k : ℕ) (hk : 1 ≤ k) :
    |Real.log (1 + z) - ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) * z ^ j / (j : ℝ)| ≤ z ^ (k + 1) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt (fun x => Real.log (1 + x) - ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) * x ^ j / (j : ℝ))
        ((-t) ^ k / (1 + t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hz0] at ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) 1 t := (hasDerivAt_id t).const_add 1
      have h2 := (Real.hasDerivAt_log ht1).comp t h1
      rw [mul_one, ← one_div] at h2
      exact h2
    have hsum : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) * x ^ j / (j : ℝ))
        (∑ j ∈ Finset.Icc 1 k, (-t) ^ (j - 1)) t := by
      have h1 := HasDerivAt.fun_sum (u := Finset.Icc 1 k) (A := fun j x => (-1 : ℝ) ^ (j - 1) * x ^ j / (j : ℝ))
        (A' := fun j => (-t) ^ (j - 1)) fun j hj => by
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hj_ne : (j : ℝ) ≠ 0 := by positivity
          have hp := ((hasDerivAt_pow j t).const_mul ((-1 : ℝ) ^ (j - 1))).div_const (j : ℝ)
          rw [show (-1 : ℝ) ^ (j - 1) * ((j : ℝ) * t ^ (j - 1)) / (j : ℝ) = (-t) ^ (j - 1) by
            rw [neg_eq_neg_one_mul, mul_pow]; field_simp [hj_ne]; ring] at hp
          exact hp
      exact h1
    have hgeom : 1 / (1 + t) - ∑ j ∈ Finset.Icc 1 k, (-t) ^ (j - 1) = (-t) ^ k / (1 + t) := by
      have hreidx : ∑ j ∈ Finset.Icc 1 k, (-t) ^ (j - 1) = ∑ j ∈ Finset.range k, (-t) ^ j := by
        refine Finset.sum_bij (fun j _ => j - 1) (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Icc.mp hj; omega))
          (fun j₁ h₁ j₂ h₂ he => by have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
          (fun j hj => ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
          (fun _ _ => rfl)
      rw [hreidx]
      have hmul : (1 + t) * ∑ j ∈ Finset.range k, (-t) ^ j = 1 - (-t) ^ k := by
        have := mul_geom_sum (-t) k
        linarith [show (-t - 1) * ∑ j ∈ Finset.range k, (-t) ^ j = -((1 + t) * ∑ j ∈ Finset.range k, (-t) ^ j) by ring]
      field_simp [ht1]; linarith
    exact hgeom ▸ hlog.sub hsum
  have hint : IntervalIntegrable (fun t : ℝ => (-t) ^ k / (1 + t)) MeasureTheory.volume 0 z := by
    have hcont : ContinuousOn (fun t : ℝ => (-t) ^ k / (1 + t)) (Set.Icc 0 z) :=
      ContinuousOn.div (continuousOn_id.neg.pow k) (continuousOn_const.add continuousOn_id) fun t ht => by linarith [ht.1]
    exact hcont.intervalIntegrable_of_Icc hz0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h0_eq : Real.log (1 + 0) - ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) * (0 : ℝ) ^ j / (j : ℝ) = 0 := by
    rw [add_zero, Real.log_one, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun j hj => by rw [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega)]; ring
  rw [h0_eq, sub_zero] at hftc
  rw [← hftc]
  have hle : |∫ t in (0 : ℝ)..z, (-t) ^ k / (1 + t)| ≤ ∫ t in (0 : ℝ)..z, t ^ k := by
    calc |∫ t in (0 : ℝ)..z, (-t) ^ k / (1 + t)|
        = ‖∫ t in (0 : ℝ)..z, (-t) ^ k / (1 + t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in (0 : ℝ)..z, ‖(-t) ^ k / (1 + t)‖ := intervalIntegral.norm_integral_le_integral_norm hz0
      _ ≤ ∫ t in (0 : ℝ)..z, t ^ k := by
          refine intervalIntegral.integral_mono_on hz0 hint.norm (continuous_pow k |>.intervalIntegrable 0 z) fun t ht => ?_
          rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg ht.1, abs_of_pos (by linarith [ht.1] : 0 < 1 + t)]
          exact div_le_self (pow_nonneg ht.1 k) (by linarith [ht.1])
  refine hle.trans ?_
  rw [integral_pow, zero_pow (by omega), sub_zero]
  exact div_le_self (pow_nonneg hz0 (k + 1)) (by exact_mod_cast (by omega : 1 ≤ k + 1))

private lemma holder_weighted_pow {ι : Type*} (S : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (ha : ∀ i ∈ S, 0 ≤ a i) (m : ℕ) (hm : 1 ≤ m) :
    (∑ i ∈ S, w i * a i) ^ m ≤ (∑ i ∈ S, w i) ^ (m - 1) * ∑ i ∈ S, w i * (a i) ^ m := by
  by_cases hW : ∑ i ∈ S, w i = 0
  · have hw0 : ∀ i ∈ S, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).1 hW
    have hlhs : ∑ i ∈ S, w i * a i = 0 := Finset.sum_eq_zero fun i hi => by rw [hw0 i hi, zero_mul]
    rw [hlhs, zero_pow (by omega), hW]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (pow_nonneg (ha i hi) m))
  · have hW_pos : 0 < ∑ i ∈ S, w i := lt_of_le_of_ne (Finset.sum_nonneg hw) (Ne.symm hW)
    have hconv := (convexOn_pow m).map_sum_le (t := S) (w := fun i => w i / ∑ j ∈ S, w j) (p := a)
      (fun i hi => div_nonneg (hw i hi) hW_pos.le)
      (by rw [← Finset.sum_div, div_self hW_pos.ne'])
      (fun i hi => ha i hi)
    simp only [smul_eq_mul] at hconv
    have h1 : ∑ i ∈ S, w i / (∑ j ∈ S, w j) * a i = (∑ i ∈ S, w i * a i) / (∑ j ∈ S, w j) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i ∈ S, w i / (∑ j ∈ S, w j) * (a i) ^ m = (∑ i ∈ S, w i * (a i) ^ m) / (∑ j ∈ S, w j) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, div_pow, div_le_div_iff₀ (pow_pos hW_pos m) hW_pos] at hconv
    have hpow : (∑ j ∈ S, w j) ^ m = (∑ j ∈ S, w j) ^ (m - 1) * (∑ j ∈ S, w j) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hpow] at hconv
    have h3 : (∑ i ∈ S, w i * a i) ^ m * (∑ j ∈ S, w j) ≤
        ((∑ j ∈ S, w j) ^ (m - 1) * ∑ i ∈ S, w i * (a i) ^ m) * (∑ j ∈ S, w j) := by linarith
    exact le_of_mul_le_mul_right h3 hW_pos

/-! ### Part 3: Discrete Bilinear Weyl Sum Bound via VMVT -/

private noncomputable def e1 (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private lemma e1_add (a b : ℝ) : e1 (a + b) = e1 a * e1 b := by
  simp only [e1, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma e1_neg (a : ℝ) : e1 (-a) = starRingEnd ℂ (e1 a) := by
  simp only [e1, Complex.ofReal_neg, mul_neg, ← Complex.exp_conj]
  congr 1; simp [map_ofNat, mul_comm]

private lemma e1_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    e1 (∑ i ∈ S, f i) = ∏ i ∈ S, e1 (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [e1]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, e1_add, ih]

private lemma norm_pow_2s_expand (s k P : ℕ) (γ : Fin k → ℝ) :
    let box := Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 P)
    let Λ := Fintype.piFinset (fun j : Fin k => Finset.Icc (-(s * P ^ (j.1 + 1) : ℤ)) (s * P ^ (j.1 + 1)))
    let φ : (Fin s → ℕ) → (Fin k → ℤ) := fun y j => ∑ i : Fin s, ((y i) ^ (j.1 + 1) : ℤ)
    let r : (Fin k → ℤ) → ℕ := fun l => ((box ×ˢ box).filter (fun yz => φ yz.1 - φ yz.2 = l)).card
    ((‖∑ y ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, γ j * (y : ℝ) ^ (j.1 + 1))‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ l ∈ Λ, (r l : ℂ) * e1 (∑ j : Fin k, γ j * (l j : ℝ)) := by
  intro box Λ φ r
  set S : ℂ := ∑ y ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, γ j * (y : ℝ) ^ (j.1 + 1))
  have h1 : ((‖S‖ ^ (2 * s) : ℝ) : ℂ) = (S ^ s) * (starRingEnd ℂ S) ^ s := by
    have hns : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [pow_mul, Complex.ofReal_pow, hns, mul_pow]
  rw [h1]
  have hSs : S ^ s = ∑ y ∈ box, e1 (∑ j : Fin k, γ j * ((φ y j : ℤ) : ℝ)) := by
    have hpow : S ^ s = ∏ _i : Fin s, ∑ y ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, γ j * (y : ℝ) ^ (j.1 + 1)) := by
      simp [S, Finset.prod_const]
    have hpi : ∏ _i : Fin s, (∑ y ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, γ j * (y : ℝ) ^ (j.1 + 1))) =
        ∑ y ∈ box, ∏ i : Fin s, e1 (∑ j : Fin k, γ j * ((y i : ℕ) : ℝ) ^ (j.1 + 1)) :=
      Finset.prod_univ_sum (fun _ : Fin s => Finset.Icc 1 P) (fun _ y => e1 (∑ j : Fin k, γ j * (y : ℝ) ^ (j.1 + 1)))
    rw [hpow, hpi]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← e1_sum]
    congr 1
    simp only [φ, Int.cast_sum, Int.cast_pow, Int.cast_natCast, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hSsc : (starRingEnd ℂ S) ^ s = ∑ z ∈ box, e1 (-(∑ j : Fin k, γ j * ((φ z j : ℤ) : ℝ))) := by
    rw [← map_pow, hSs, map_sum]
    refine Finset.sum_congr rfl fun z _ => (e1_neg _).symm
  rw [hSs, hSsc, Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ yz ∈ box ×ˢ box, φ yz.1 - φ yz.2 ∈ Λ := by
    intro yz hyz
    simp only [Finset.mem_product, box, Fintype.mem_piFinset, Finset.mem_Icc] at hyz
    simp only [Λ, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply]
    intro j
    have hle1 : φ yz.1 j ≤ (s * P ^ (j.1 + 1) : ℤ) := by
      have h1 : φ yz.1 j ≤ ∑ _i : Fin s, ((P ^ (j.1 + 1) : ℕ) : ℤ) :=
        Finset.sum_le_sum fun i _ => by exact_mod_cast Nat.pow_le_pow_left (hyz.1 i).2 _
      simpa using h1
    have hge1 : 0 ≤ φ yz.1 j := Finset.sum_nonneg fun i _ => by positivity
    have hle2 : φ yz.2 j ≤ (s * P ^ (j.1 + 1) : ℤ) := by
      have h1 : φ yz.2 j ≤ ∑ _i : Fin s, ((P ^ (j.1 + 1) : ℕ) : ℤ) :=
        Finset.sum_le_sum fun i _ => by exact_mod_cast Nat.pow_le_pow_left (hyz.2 i).2 _
      simpa using h1
    have hge2 : 0 ≤ φ yz.2 j := Finset.sum_nonneg fun i _ => by positivity
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hterm : ∀ yz ∈ (box ×ˢ box).filter (fun yz => φ yz.1 - φ yz.2 = l),
      e1 (∑ j : Fin k, γ j * ((φ yz.1 j : ℤ) : ℝ)) * e1 (-(∑ j : Fin k, γ j * ((φ yz.2 j : ℤ) : ℝ))) =
      e1 (∑ j : Fin k, γ j * (l j : ℝ)) := by
    intro yz hyz
    have hl : φ yz.1 - φ yz.2 = l := (Finset.mem_filter.mp hyz).2
    rw [← e1_add]; congr 1
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : φ yz.1 j - φ yz.2 j = l j := congrFun hl j
    have hjR : ((φ yz.1 j : ℤ) : ℝ) - ((φ yz.2 j : ℤ) : ℝ) = (l j : ℝ) := by exact_mod_cast hj
    rw [← mul_sub, hjR]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

private lemma rep_count_le_J (s k P : ℕ) (l : Fin k → ℤ) :
    let box := Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 P)
    let φ : (Fin s → ℕ) → (Fin k → ℤ) := fun y j => ∑ i : Fin s, ((y i) ^ (j.1 + 1) : ℤ)
    let r : (Fin k → ℤ) → ℕ := fun l => ((box ×ˢ box).filter (fun yz => φ yz.1 - φ yz.2 = l)).card
    let J := ((box ×ˢ box).filter (fun xy =>
      ∀ j ∈ Finset.Icc 1 k, ∑ i : Fin s, (xy.1 i) ^ j = ∑ i : Fin s, (xy.2 i) ^ j)).card
    (r l : ℝ) ≤ (J : ℝ) := by
  intro box φ r J
  set V := box.image φ
  let c : (Fin k → ℤ) → ℝ := fun a => ((box.filter (fun y => φ y = a)).card : ℝ)
  have hJ_eq : (J : ℝ) = ∑ a ∈ V, (c a) ^ 2 := by
    have hfilt : (box ×ˢ box).filter (fun xy => ∀ j ∈ Finset.Icc 1 k, ∑ i : Fin s, (xy.1 i) ^ j = ∑ i : Fin s, (xy.2 i) ^ j) =
        (box ×ˢ box).filter (fun xy => φ xy.1 = φ xy.2) := by
      ext xy; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hxy, h⟩; refine ⟨hxy, funext fun j => ?_⟩
        have := h (j.1 + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        simp only [φ]; exact_mod_cast this
      · rintro ⟨hxy, h⟩; refine ⟨hxy, fun j hj => ?_⟩
        have h1 := congrFun h ⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩
        simp only [φ, Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1] at h1
        exact_mod_cast h1
    rw [show (J : ℝ) = (((box ×ˢ box).filter (fun xy => φ xy.1 = φ xy.2)).card : ℝ) by simp only [J, hfilt]]
    have hcard : ((box ×ˢ box).filter (fun xy => φ xy.1 = φ xy.2)).card =
        ∑ a ∈ V, (box.filter (fun y => φ y = a)).card * (box.filter (fun y => φ y = a)).card := by
      have h1 : ∑ a ∈ V, ((box ×ˢ box).filter (fun xy => φ xy.1 = φ xy.2 ∧ φ xy.1 = a)).card =
          ((box ×ˢ box).filter (fun xy => φ xy.1 = φ xy.2)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext xy; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, V, Finset.mem_image]
          constructor
          · rintro ⟨a, _, hxy, h1, _⟩; exact ⟨hxy, h1⟩
          · rintro ⟨hxy, h1⟩; exact ⟨φ xy.1, ⟨xy.1, hxy.1, rfl⟩, hxy, h1, rfl⟩
        · intro a₁ _ a₂ _ hne; show Disjoint _ _; rw [Finset.disjoint_left]; intro xy h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.2.symm.trans h2.2.2)
      rw [← h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.card_product]
      congr 1; ext xy; simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h4⟩, h2, h3.symm.trans h4⟩,
        fun ⟨⟨h1, h4⟩, h2, h5⟩ => ⟨⟨h1, h2⟩, h4.trans h5.symm, h4⟩⟩
    rw [hcard, Nat.cast_sum]; refine Finset.sum_congr rfl fun a _ => by simp only [c, sq, Nat.cast_mul]
  have hr_eq : (r l : ℝ) = ∑ a ∈ V, c a * c (a - l) := by
    have hcard : r l = ∑ a ∈ V, (box.filter (fun y => φ y = a)).card * (box.filter (fun z => φ z = a - l)).card := by
      have h1 : ∑ a ∈ V, ((box ×ˢ box).filter (fun yz => φ yz.1 - φ yz.2 = l ∧ φ yz.1 = a)).card = r l := by
        rw [← Finset.card_biUnion]
        · congr 1; ext yz; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, V, Finset.mem_image]
          constructor
          · rintro ⟨a, _, hyz, h1, _⟩; exact ⟨hyz, h1⟩
          · rintro ⟨hyz, h1⟩; exact ⟨φ yz.1, ⟨yz.1, hyz.1, rfl⟩, hyz, h1, rfl⟩
        · intro a₁ _ a₂ _ hne; show Disjoint _ _; rw [Finset.disjoint_left]; intro yz h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.2.symm.trans h2.2.2)
      rw [← h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.card_product]
      congr 1; ext yz; simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨h1, h2⟩, hsub, ha⟩; exact ⟨⟨h1, ha⟩, ⟨h2, by rw [← ha, ← hsub]; abel⟩⟩
      · rintro ⟨⟨h1, ha⟩, ⟨h2, hb⟩⟩; exact ⟨⟨h1, h2⟩, by rw [ha, hb]; abel, ha⟩
    rw [hcard, Nat.cast_sum]; refine Finset.sum_congr rfl fun a _ => by simp only [c, Nat.cast_mul]
  have hcs : (∑ a ∈ V, c a * c (a - l)) ^ 2 ≤ (∑ a ∈ V, (c a) ^ 2) * (∑ a ∈ V, (c (a - l)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq V c (fun a => c (a - l))
  have hshift : ∑ a ∈ V, (c (a - l)) ^ 2 ≤ ∑ a ∈ V, (c a) ^ 2 := by
    have h1 : ∑ a ∈ V, (c (a - l)) ^ 2 = ∑ b ∈ V.image (fun a => a - l), (c b) ^ 2 :=
      (Finset.sum_image (f := fun b => (c b) ^ 2) (fun a₁ _ a₂ _ h => sub_left_inj.1 h)).symm
    rw [h1]
    have h2 : ∑ b ∈ V.image (fun a => a - l), (c b) ^ 2 = ∑ b ∈ (V.image (fun a => a - l)) ∩ V, (c b) ^ 2 := by
      symm; refine Finset.sum_subset Finset.inter_subset_left fun b hb hnot => ?_
      have hc0 : c b = 0 := by
        simp only [c, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hy hφ; exact hnot (Finset.mem_inter.2 ⟨hb, Finset.mem_image.2 ⟨y, hy, hφ⟩⟩)
      rw [hc0, zero_pow (by norm_num)]
    rw [h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => sq_nonneg _)
  have hsq : (r l : ℝ) ^ 2 ≤ (J : ℝ) ^ 2 := by
    rw [hr_eq, hJ_eq]
    calc (∑ a ∈ V, c a * c (a - l)) ^ 2
        ≤ (∑ a ∈ V, (c a) ^ 2) * (∑ a ∈ V, (c (a - l)) ^ 2) := hcs
      _ ≤ (∑ a ∈ V, (c a) ^ 2) * (∑ a ∈ V, (c a) ^ 2) := mul_le_mul_of_nonneg_left hshift (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (∑ a ∈ V, (c a) ^ 2) ^ 2 := (sq _).symm
  nlinarith [show (0 : ℝ) ≤ (r l : ℝ) by positivity, show (0 : ℝ) ≤ (J : ℝ) by positivity]

set_option maxHeartbeats 800000 in
private lemma bilinear_weyl_vmvt_bound (s k P : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) (hP : 1 ≤ P) (α : Fin k → ℝ) :
    let box := Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 P)
    let J := ((box ×ˢ box).filter (fun xy =>
      ∀ j ∈ Finset.Icc 1 k, ∑ i : Fin s, (xy.1 i) ^ j = ∑ i : Fin s, (xy.2 i) ^ j)).card
    ‖∑ x ∈ Finset.Icc 1 P, ∑ y ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, α j * ((x * y : ℕ) : ℝ) ^ (j.1 + 1))‖ ^ (4 * s ^ 2) ≤
      (P : ℝ) ^ (8 * s ^ 2 - 4 * s) * (J : ℝ) ^ 2 *
        ∏ j : Fin k, ∑ μ ∈ Finset.Icc (-(s * P ^ (j.1 + 1) : ℤ)) (s * P ^ (j.1 + 1)),
          dirKernel (s * P ^ (j.1 + 1)) (α j * (μ : ℝ)) := by
  intro box J
  set Λ := Fintype.piFinset (fun j : Fin k => Finset.Icc (-(s * P ^ (j.1 + 1) : ℤ)) (s * P ^ (j.1 + 1)))
  let φ : (Fin s → ℕ) → (Fin k → ℤ) := fun y j => ∑ i : Fin s, ((y i) ^ (j.1 + 1) : ℤ)
  let r : (Fin k → ℤ) → ℕ := fun l => ((box ×ˢ box).filter (fun yz => φ yz.1 - φ yz.2 = l)).card
  set W : ℂ := ∑ x ∈ Finset.Icc 1 P, ∑ y ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, α j * ((x * y : ℕ) : ℝ) ^ (j.1 + 1))
  -- Step 1: Hölder (2*s)-th power in x
  have hstep1 : ‖W‖ ^ (2 * s) ≤ (P : ℝ) ^ (2 * s - 1) *
      ∑ x ∈ Finset.Icc 1 P, ‖∑ y ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (x : ℝ) ^ (j.1 + 1)) * (y : ℝ) ^ (j.1 + 1))‖ ^ (2 * s) := by
    have htri : ‖W‖ ≤ ∑ x ∈ Finset.Icc 1 P, ‖∑ y ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (x : ℝ) ^ (j.1 + 1)) * (y : ℝ) ^ (j.1 + 1))‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      apply le_of_eq; congr 1
      refine Finset.sum_congr rfl fun y _ => by congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, mul_pow]; ring
    have hh := holder_weighted_pow (Finset.Icc 1 P) (fun _ => (1 : ℝ))
      (fun x => ‖∑ y ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (x : ℝ) ^ (j.1 + 1)) * (y : ℝ) ^ (j.1 + 1))‖)
      (fun _ _ => zero_le_one) (fun _ _ => norm_nonneg _) (2 * s) (by omega)
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one, one_mul] at hh
    exact (pow_le_pow_left₀ (norm_nonneg _) htri _).trans hh
  -- Step 2: Expand inner sum via norm_pow_2s_expand and swap ∑_x and ∑_l
  have hsum_x_eq : (∑ x ∈ Finset.Icc 1 P, ‖∑ y ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (x : ℝ) ^ (j.1 + 1)) * (y : ℝ) ^ (j.1 + 1))‖ ^ (2 * s)) ≤
      ∑ l ∈ Λ, (r l : ℝ) * ‖∑ x ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (l j : ℝ)) * (x : ℝ) ^ (j.1 + 1))‖ := by
    have hC : ((∑ x ∈ Finset.Icc 1 P, ‖∑ y ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (x : ℝ) ^ (j.1 + 1)) * (y : ℝ) ^ (j.1 + 1))‖ ^ (2 * s) : ℝ) : ℂ) =
        ∑ l ∈ Λ, (r l : ℂ) * ∑ x ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (l j : ℝ)) * (x : ℝ) ^ (j.1 + 1)) := by
      rw [Complex.ofReal_sum]
      calc ∑ x ∈ Finset.Icc 1 P, ((‖∑ y ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (x : ℝ) ^ (j.1 + 1)) * (y : ℝ) ^ (j.1 + 1))‖ ^ (2 * s) : ℝ) : ℂ)
          = ∑ x ∈ Finset.Icc 1 P, ∑ l ∈ Λ, (r l : ℂ) * e1 (∑ j : Fin k, (α j * (x : ℝ) ^ (j.1 + 1)) * (l j : ℝ)) :=
            Finset.sum_congr rfl fun x _ => norm_pow_2s_expand s k P (fun j => α j * (x : ℝ) ^ (j.1 + 1))
        _ = ∑ l ∈ Λ, ∑ x ∈ Finset.Icc 1 P, (r l : ℂ) * e1 (∑ j : Fin k, (α j * (l j : ℝ)) * (x : ℝ) ^ (j.1 + 1)) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => by
              congr 2; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ l ∈ Λ, (r l : ℂ) * ∑ x ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (l j : ℝ)) * (x : ℝ) ^ (j.1 + 1)) :=
            Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    have hnn : 0 ≤ ∑ x ∈ Finset.Icc 1 P, ‖∑ y ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (x : ℝ) ^ (j.1 + 1)) * (y : ℝ) ^ (j.1 + 1))‖ ^ (2 * s) :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [← Real.norm_of_nonneg hnn, ← Complex.norm_real, hC]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul, Complex.norm_natCast]
  -- Step 3: Weighted Hölder (2*s)-th power in l with weight r l
  have hsum_r : ∑ l ∈ Λ, (r l : ℝ) = (P : ℝ) ^ (2 * s) := by
    have hmaps : ∀ yz ∈ box ×ˢ box, φ yz.1 - φ yz.2 ∈ Λ := by
      intro yz hyz
      simp only [Finset.mem_product, box, Fintype.mem_piFinset, Finset.mem_Icc] at hyz
      simp only [Λ, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply]
      intro j
      have h1 : φ yz.1 j ≤ (s * P ^ (j.1 + 1) : ℤ) := by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun i : Fin s => fun _ =>
          (by exact_mod_cast Nat.pow_le_pow_left (hyz.1 i).2 _ : ((yz.1 i) ^ (j.1 + 1) : ℤ) ≤ ((P ^ (j.1 + 1) : ℕ) : ℤ))
      have h2 : φ yz.2 j ≤ (s * P ^ (j.1 + 1) : ℤ) := by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun i : Fin s => fun _ =>
          (by exact_mod_cast Nat.pow_le_pow_left (hyz.2 i).2 _ : ((yz.2 i) ^ (j.1 + 1) : ℤ) ≤ ((P ^ (j.1 + 1) : ℕ) : ℤ))
      have h3 : 0 ≤ φ yz.1 j := Finset.sum_nonneg fun i _ => by positivity
      have h4 : 0 ≤ φ yz.2 j := Finset.sum_nonneg fun i _ => by positivity
      omega
    have hcard : ∑ l ∈ Λ, r l = (box ×ˢ box).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext yz; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hyz, _⟩ => hyz, fun hyz => ⟨φ yz.1 - φ yz.2, hmaps yz hyz, hyz, rfl⟩⟩
      · intro l₁ _ l₂ _ hne; show Disjoint _ _; rw [Finset.disjoint_left]; intro yz h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    have hbox_card : box.card = P ^ s := by
      simp [box, Fintype.card_piFinset, Nat.card_Icc]
    have hprod_card : (box ×ˢ box).card = P ^ (2 * s) := by
      rw [Finset.card_product, hbox_card, ← pow_add, two_mul]
    exact_mod_cast (hcard.trans hprod_card)
  have hstep3 : (∑ l ∈ Λ, (r l : ℝ) * ‖∑ x ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (l j : ℝ)) * (x : ℝ) ^ (j.1 + 1))‖) ^ (2 * s) ≤
      ((P : ℝ) ^ (2 * s)) ^ (2 * s - 1) * (J : ℝ) *
        ∑ l ∈ Λ, ‖∑ x ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (l j : ℝ)) * (x : ℝ) ^ (j.1 + 1))‖ ^ (2 * s) := by
    have hh := holder_weighted_pow Λ (fun l => (r l : ℝ))
      (fun l => ‖∑ x ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (l j : ℝ)) * (x : ℝ) ^ (j.1 + 1))‖)
      (fun _ _ => by positivity) (fun _ _ => norm_nonneg _) (2 * s) (by omega)
    rw [hsum_r] at hh
    refine hh.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (rep_count_le_J s k P l) (by positivity)
  -- Step 4: Expand ∑_{l ∈ Λ} ‖∑_x ...‖^(2s) = ∑_{μ ∈ Λ} r μ * ∏_j ∑_{l_j} e1(α_j μ_j l_j)
  have hstep4 : ∑ l ∈ Λ, ‖∑ x ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (l j : ℝ)) * (x : ℝ) ^ (j.1 + 1))‖ ^ (2 * s) ≤
      (J : ℝ) * ∏ j : Fin k, ∑ μ ∈ Finset.Icc (-(s * P ^ (j.1 + 1) : ℤ)) (s * P ^ (j.1 + 1)),
        dirKernel (s * P ^ (j.1 + 1)) (α j * (μ : ℝ)) := by
    have hC : ((∑ l ∈ Λ, ‖∑ x ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (l j : ℝ)) * (x : ℝ) ^ (j.1 + 1))‖ ^ (2 * s) : ℝ) : ℂ) =
        ∑ μ ∈ Λ, (r μ : ℂ) * ∏ j : Fin k, ∑ m ∈ Finset.Icc (-(s * P ^ (j.1 + 1) : ℤ)) (s * P ^ (j.1 + 1)),
          e1 (α j * (μ j : ℝ) * (m : ℝ)) := by
      rw [Complex.ofReal_sum]
      calc ∑ l ∈ Λ, ((‖∑ x ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (l j : ℝ)) * (x : ℝ) ^ (j.1 + 1))‖ ^ (2 * s) : ℝ) : ℂ)
          = ∑ l ∈ Λ, ∑ μ ∈ Λ, (r μ : ℂ) * e1 (∑ j : Fin k, (α j * (l j : ℝ)) * (μ j : ℝ)) :=
            Finset.sum_congr rfl fun l _ => norm_pow_2s_expand s k P (fun j => α j * (l j : ℝ))
        _ = ∑ μ ∈ Λ, (r μ : ℂ) * ∑ l ∈ Λ, ∏ j : Fin k, e1 (α j * (μ j : ℝ) * (l j : ℝ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
            congr 1; rw [← e1_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ μ ∈ Λ, (r μ : ℂ) * ∏ j : Fin k, ∑ m ∈ Finset.Icc (-(s * P ^ (j.1 + 1) : ℤ)) (s * P ^ (j.1 + 1)),
              e1 (α j * (μ j : ℝ) * (m : ℝ)) := by
            refine Finset.sum_congr rfl fun μ _ => by
              congr 1; symm
              exact Finset.prod_univ_sum
                (fun j : Fin k => Finset.Icc (-(s * P ^ (j.1 + 1) : ℤ)) (s * P ^ (j.1 + 1)))
                (fun j m => e1 (α j * (μ j : ℝ) * (m : ℝ)))
    have hnn : 0 ≤ ∑ l ∈ Λ, ‖∑ x ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (l j : ℝ)) * (x : ℝ) ^ (j.1 + 1))‖ ^ (2 * s) :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [← Real.norm_of_nonneg hnn, ← Complex.norm_real, hC]
    calc ‖∑ μ ∈ Λ, (r μ : ℂ) * ∏ j : Fin k, ∑ m ∈ Finset.Icc (-(s * P ^ (j.1 + 1) : ℤ)) (s * P ^ (j.1 + 1)),
            e1 (α j * (μ j : ℝ) * (m : ℝ))‖
        ≤ ∑ μ ∈ Λ, (J : ℝ) * ∏ j : Fin k, dirKernel (s * P ^ (j.1 + 1)) (α j * (μ j : ℝ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
          rw [norm_mul, Complex.norm_natCast, norm_prod]
          refine mul_le_mul (rep_count_le_J s k P μ)
            (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
          have hsum_eq : ∑ m ∈ Finset.Icc (-(s * P ^ (j.1 + 1) : ℤ)) (s * P ^ (j.1 + 1)), e1 (α j * (μ j : ℝ) * (m : ℝ)) =
              ∑ m ∈ Finset.Icc (-(s * P ^ (j.1 + 1) : ℤ)) (s * P ^ (j.1 + 1)),
                Complex.exp (2 * Real.pi * Complex.I * ((α j * (μ j : ℝ) : ℝ) : ℂ) * (m : ℂ)) :=
            Finset.sum_congr rfl fun m _ => by simp only [e1]; congr 1; push_cast; ring
          rw [hsum_eq]; exact norm_geom_exp_Icc_le (s * P ^ (j.1 + 1)) (α j * (μ j : ℝ))
      _ = (J : ℝ) * ∑ μ ∈ Λ, ∏ j : Fin k, dirKernel (s * P ^ (j.1 + 1)) (α j * (μ j : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ = (J : ℝ) * ∏ j : Fin k, ∑ μ ∈ Finset.Icc (-(s * P ^ (j.1 + 1) : ℤ)) (s * P ^ (j.1 + 1)),
            dirKernel (s * P ^ (j.1 + 1)) (α j * (μ : ℝ)) := by
          congr 1; symm
          exact Finset.prod_univ_sum
            (fun j : Fin k => Finset.Icc (-(s * P ^ (j.1 + 1) : ℤ)) (s * P ^ (j.1 + 1)))
            (fun j μ => dirKernel (s * P ^ (j.1 + 1)) (α j * (μ : ℝ)))
  -- Step 5: Combine Steps 1-4
  have hcomb1 : ‖W‖ ^ (2 * s) ≤ (P : ℝ) ^ (2 * s - 1) *
      ∑ l ∈ Λ, (r l : ℝ) * ‖∑ x ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (l j : ℝ)) * (x : ℝ) ^ (j.1 + 1))‖ :=
    hstep1.trans (mul_le_mul_of_nonneg_left hsum_x_eq (by positivity))
  have hpow : 4 * s ^ 2 = (2 * s) * (2 * s) := by ring
  rw [hpow, pow_mul]
  calc (‖W‖ ^ (2 * s)) ^ (2 * s)
      ≤ ((P : ℝ) ^ (2 * s - 1) * ∑ l ∈ Λ, (r l : ℝ) * ‖∑ x ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (l j : ℝ)) * (x : ℝ) ^ (j.1 + 1))‖) ^ (2 * s) :=
        pow_le_pow_left₀ (by positivity) hcomb1 (2 * s)
    _ = ((P : ℝ) ^ (2 * s - 1)) ^ (2 * s) * (∑ l ∈ Λ, (r l : ℝ) * ‖∑ x ∈ Finset.Icc 1 P, e1 (∑ j : Fin k, (α j * (l j : ℝ)) * (x : ℝ) ^ (j.1 + 1))‖) ^ (2 * s) :=
        mul_pow _ _ _
    _ ≤ ((P : ℝ) ^ (2 * s - 1)) ^ (2 * s) *
        (((P : ℝ) ^ (2 * s)) ^ (2 * s - 1) * (J : ℝ) *
          ((J : ℝ) * ∏ j : Fin k, ∑ μ ∈ Finset.Icc (-(s * P ^ (j.1 + 1) : ℤ)) (s * P ^ (j.1 + 1)),
            dirKernel (s * P ^ (j.1 + 1)) (α j * (μ : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hstep3.trans (mul_le_mul_of_nonneg_left hstep4 (by positivity))) (by positivity)
    _ = (P : ℝ) ^ (8 * s ^ 2 - 4 * s) * (J : ℝ) ^ 2 *
        ∏ j : Fin k, ∑ μ ∈ Finset.Icc (-(s * P ^ (j.1 + 1) : ℤ)) (s * P ^ (j.1 + 1)),
          dirKernel (s * P ^ (j.1 + 1)) (α j * (μ : ℝ)) := by
        rw [← pow_mul, ← pow_mul]
        have hexp : (2 * s - 1) * (2 * s) + (2 * s) * (2 * s - 1) = 8 * s ^ 2 - 4 * s := by
          zify [show 1 ≤ 2 * s by omega, show 4 * s ≤ 8 * s ^ 2 by nlinarith]; ring
        have hcomb : (P : ℝ) ^ ((2 * s - 1) * (2 * s)) *
            ((P : ℝ) ^ ((2 * s) * (2 * s - 1)) * (J : ℝ) *
              ((J : ℝ) * ∏ j : Fin k, ∑ μ ∈ Finset.Icc (-(s * P ^ (j.1 + 1) : ℤ)) (s * P ^ (j.1 + 1)),
                dirKernel (s * P ^ (j.1 + 1)) (α j * (μ : ℝ)))) =
            ((P : ℝ) ^ ((2 * s - 1) * (2 * s)) * (P : ℝ) ^ ((2 * s) * (2 * s - 1))) * (J : ℝ) ^ 2 *
              ∏ j : Fin k, ∑ μ ∈ Finset.Icc (-(s * P ^ (j.1 + 1) : ℤ)) (s * P ^ (j.1 + 1)),
                dirKernel (s * P ^ (j.1 + 1)) (α j * (μ : ℝ)) := by ring
        rw [hcomb, ← pow_add, hexp]

/-! ### Part 4: Shift, Taylor Expansion, and Saving Assembly -/

private lemma dirKernel_neg (Q : ℕ) (θ : ℝ) : dirKernel Q (-θ) = dirKernel Q θ := by
  have hdist : |-θ - (round (-θ) : ℝ)| = |θ - (round θ : ℝ)| := by
    have h1 : |-θ - (round (-θ) : ℝ)| ≤ 1 / 2 := abs_sub_round (-θ)
    have h2 : |θ - (round θ : ℝ)| ≤ 1 / 2 := abs_sub_round θ
    by_cases heq : round (-θ) = -round θ
    · rw [heq]; push_cast; rw [show -θ - -(round θ : ℝ) = -(θ - (round θ : ℝ)) by ring, abs_neg]
    · have hge1 : (1 : ℝ) ≤ |(round (-θ) : ℝ) + (round θ : ℝ)| := by
        have hne : round (-θ) + round θ ≠ 0 := by omega
        have h1' : (1 : ℤ) ≤ |round (-θ) + round θ| := Int.one_le_abs hne
        exact_mod_cast h1'
      have htri : |(round (-θ) : ℝ) + (round θ : ℝ)| ≤ |-θ - (round (-θ) : ℝ)| + |θ - (round θ : ℝ)| := by
        have : (round (-θ) : ℝ) + (round θ : ℝ) = -((-θ - (round (-θ) : ℝ)) + (θ - (round θ : ℝ))) := by ring
        rw [this, abs_neg]; exact abs_add_le _ _
      linarith
  unfold dirKernel
  have hiff : -θ - (round (-θ) : ℝ) = 0 ↔ θ - (round θ : ℝ) = 0 := by
    rw [← abs_eq_zero (a := -θ - (round (-θ) : ℝ)), hdist, abs_eq_zero]
  by_cases ha : -θ - (round (-θ) : ℝ) = 0
  · rw [if_pos ha, if_pos (hiff.1 ha)]
  · rw [if_neg ha, if_neg (mt hiff.2 ha), hdist]

private lemma shift_dyadic_sum_err (τ : ℝ) (N M d : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) :
    ‖(∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (τ : ℂ))) -
      (∑ n ∈ Finset.Ioc N M, ((n + d : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ)))‖ ≤ 2 * (d : ℝ) := by
  have hnorm1 : ∀ n : ℕ, 1 ≤ n → ‖(n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ = 1 := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    simp
  have hrew : ∑ n ∈ Finset.Ioc N M, ((n + d : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ)) =
      ∑ m ∈ Finset.Ioc (N + d) (M + d), (m : ℂ) ^ (-Complex.I * (τ : ℂ)) := by
    refine Finset.sum_bij (fun n _ => n + d)
      (fun n hn => Finset.mem_Ioc.2 ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, by have := (Finset.mem_Ioc.mp hn).2; omega⟩)
      (fun n₁ _ n₂ _ h => by omega)
      (fun m hm => ⟨m - d, Finset.mem_Ioc.2 ⟨by have := Finset.mem_Ioc.mp hm; omega, by have := Finset.mem_Ioc.mp hm; omega⟩, by have := Finset.mem_Ioc.mp hm; omega⟩)
      (fun _ _ => rfl)
  rw [hrew]
  set A := Finset.Ioc N M
  set B := Finset.Ioc (N + d) (M + d)
  have hdiff : (∑ n ∈ A, (n : ℂ) ^ (-Complex.I * (τ : ℂ))) - (∑ m ∈ B, (m : ℂ) ^ (-Complex.I * (τ : ℂ))) =
      (∑ n ∈ A \ B, (n : ℂ) ^ (-Complex.I * (τ : ℂ))) - (∑ m ∈ B \ A, (m : ℂ) ^ (-Complex.I * (τ : ℂ))) := by
    have hA : ∑ n ∈ A, (n : ℂ) ^ (-Complex.I * (τ : ℂ)) =
        (∑ n ∈ A \ B, (n : ℂ) ^ (-Complex.I * (τ : ℂ))) + (∑ n ∈ A ∩ B, (n : ℂ) ^ (-Complex.I * (τ : ℂ))) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
    have hB : ∑ m ∈ B, (m : ℂ) ^ (-Complex.I * (τ : ℂ)) =
        (∑ m ∈ B \ A, (m : ℂ) ^ (-Complex.I * (τ : ℂ))) + (∑ m ∈ A ∩ B, (m : ℂ) ^ (-Complex.I * (τ : ℂ))) := by
      rw [← Finset.sum_union ((Finset.disjoint_sdiff_inter B A).mono_right (by rw [Finset.inter_comm])),
          Finset.inter_comm A B, Finset.sdiff_union_inter]
    rw [hA, hB]; ring
  rw [hdiff]
  have hsubA : A \ B ⊆ Finset.Ioc N (N + d) := by
    intro n hn; simp only [A, B, Finset.mem_sdiff, Finset.mem_Ioc] at hn ⊢; omega
  have hsubB : B \ A ⊆ Finset.Ioc M (M + d) := by
    intro m hm; simp only [A, B, Finset.mem_sdiff, Finset.mem_Ioc] at hm ⊢; omega
  have h1 : ‖∑ n ∈ A \ B, (n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ ≤ (d : ℝ) := by
    calc _ ≤ ∑ n ∈ A \ B, ‖(n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ := norm_sum_le _ _
      _ = ((A \ B).card : ℝ) := by
          rw [Finset.sum_congr rfl fun n hn => hnorm1 n (by have := (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hn).1).1; omega)]
          simp
      _ ≤ ((Finset.Ioc N (N + d)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsubA
      _ = (d : ℝ) := by rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
  have h2 : ‖∑ m ∈ B \ A, (m : ℂ) ^ (-Complex.I * (τ : ℂ))‖ ≤ (d : ℝ) := by
    calc _ ≤ ∑ m ∈ B \ A, ‖(m : ℂ) ^ (-Complex.I * (τ : ℂ))‖ := norm_sum_le _ _
      _ = ((B \ A).card : ℝ) := by
          rw [Finset.sum_congr rfl fun m hm => hnorm1 m (by have := (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hm).1).1; omega)]
          simp
      _ ≤ ((Finset.Ioc M (M + d)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsubB
      _ = (d : ℝ) := by rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
  exact (norm_sub_le _ _).trans (by linarith)

set_option maxHeartbeats 1600000 in
private lemma prod_dirKernel_saving_bound
    (τ : ℝ) (N n k P : ℕ) (hτ : 3 ≤ τ) (hN : 2 ≤ N)
    (hn_lo : N < n) (hn_hi : n ≤ 2 * N)
    (hlogN_ge : 10 ^ 6 * (Real.log τ / Real.log (N : ℝ)) ^ 2 < Real.log (N : ℝ))
    (hr_ge : 3 / 2 ≤ Real.log τ / Real.log (N : ℝ))
    (hk_def : k = ⌊4 * (Real.log τ / Real.log (N : ℝ))⌋₊ + 4)
    (hP_def : P = ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊) :
    let s : ℕ := 13 * k ^ 2
    let α : Fin k → ℝ := fun j => (-1 : ℝ) ^ j.1 * (-τ) / (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (n : ℝ) ^ (j.1 + 1))
    (∏ j : Fin k, ∑ μ ∈ Finset.Icc (-((s * P ^ (j.1 + 1) : ℕ) : ℤ)) ((s * P ^ (j.1 + 1) : ℕ) : ℤ),
      dirKernel (s * P ^ (j.1 + 1)) (α j * (μ : ℝ))) ≤
    (100 * (s : ℝ)) ^ (2 * k) * (P : ℝ) ^ (k * (k + 1)) * (P : ℝ) ^ (-(k : ℝ) ^ 2 / 40000) := by
  intro s α
  set r := Real.log τ / Real.log (N : ℝ)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogN_big : 2 * 10 ^ 6 < Real.log (N : ℝ) := by nlinarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hP_le : (P : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hP_def ▸ Nat.floor_le (by positivity)
  have hN14_ge : (1000 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos hN_pos]
    have h1 : (10 : ℝ) ≤ Real.log (N : ℝ) * (1 / 4) := by linarith
    have h2 : (1000 : ℝ) ≤ Real.exp 10 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h10]; calc (1000 : ℝ) ≤ 2 ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) this 10
    exact h2.trans (Real.exp_le_exp.2 h1)
  have hP_ge_half : (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (P : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 4 : ℝ))
    rw [← hP_def] at this; linarith
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have hP_ge1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by linarith
    exact_mod_cast this
  have hk_ge10 : 10 ≤ k := by
    have h1 : 6 ≤ ⌊4 * r⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega
  have hk_le : (k : ℝ) ≤ 4 * r + 4 := by
    rw [hk_def]; push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ 4 * r)]
  have hk_ge : 4 * r + 3 ≤ (k : ℝ) := by
    rw [hk_def]; push_cast; linarith [Nat.lt_floor_add_one (4 * r)]
  -- Trivial bound for every j : Fin k
  let S : Fin k → ℝ := fun j =>
    ∑ μ ∈ Finset.Icc (-((s * P ^ (j.1 + 1) : ℕ) : ℤ)) ((s * P ^ (j.1 + 1) : ℕ) : ℤ),
      dirKernel (s * P ^ (j.1 + 1)) (α j * (μ : ℝ))
  have hS_nn : ∀ j : Fin k, 0 ≤ S j := fun j => Finset.sum_nonneg fun _ _ => dirKernel_nonneg _ _
  have hS_triv : ∀ j : Fin k, S j ≤ 9 * (s : ℝ) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1)) := fun j => by
    set Q := s * P ^ (j.1 + 1)
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by
      have : 1 ≤ Q := Nat.mul_pos (by simp only [s]; positivity) (pow_pos hP_ge1 _)
      exact_mod_cast this
    calc S j ≤ ∑ _μ ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), (2 * (Q : ℝ) + 1) :=
          Finset.sum_le_sum fun _ _ => dirKernel_le_triv Q _
      _ = (2 * (Q : ℝ) + 1) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
          have h1 : (((Q : ℤ) + 1 - -(Q : ℤ)).toNat : ℤ) = 2 * (Q : ℤ) + 1 := by omega
          have h2 : (((Q : ℤ) + 1 - -(Q : ℤ)).toNat : ℝ) = 2 * (Q : ℝ) + 1 := by
            have : (((Q : ℤ) + 1 - -(Q : ℤ)).toNat : ℝ) = ((2 * (Q : ℤ) + 1 : ℤ) : ℝ) := by exact_mod_cast h1
            rw [this]; push_cast; ring
          rw [h2, sq]
      _ ≤ (3 * (Q : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 9 * (s : ℝ) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1)) := by
          simp only [Q, Nat.cast_mul, Nat.cast_pow]; ring
  -- Product of P^(2*(j+1)) over Fin k equals P^(k*(k+1))
  have hprod_P : (∏ j : Fin k, (P : ℝ) ^ (2 * (j.1 + 1))) = (P : ℝ) ^ (k * (k + 1)) := by
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have hsum : ∑ j : Fin k, (2 * (j.1 + 1)) = k * (k + 1) := by
      have h1 : ∑ j : Fin k, (j.1 + 1) = ∑ j ∈ Finset.range k, (j + 1) := by
        rw [Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun i hi => by rw [dif_pos (Finset.mem_range.1 hi)]
      have h2 : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, (j + 1) = m * (m + 1) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      rw [← Finset.mul_sum, h1, h2 k]
    exact hsum
  -- For any j : Fin k and any saving e ≤ min(d - r, d/4 - 1/32, r - d/2 - 1/32),
  -- S j ≤ (100 s)^2 * P^(2 d) * N^(-e).
  have hS_good : ∀ (j : Fin k) (e : ℝ), r + 1 / 4 ≤ ((j.1 + 1 : ℕ) : ℝ) →
      ((j.1 + 1 : ℕ) : ℝ) ≤ 2 * r →
      e ≤ ((j.1 + 1 : ℕ) : ℝ) - r →
      e ≤ ((j.1 + 1 : ℕ) : ℝ) / 4 - 1 / 32 →
      e ≤ r - ((j.1 + 1 : ℕ) : ℝ) / 2 - 1 / 32 →
      S j ≤ (100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1)) * (N : ℝ) ^ (-e) := by
    intro j e hj_lo hj_hi he1 he2 he3
    set d : ℕ := j.1 + 1
    set Q := s * P ^ d
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hQ1 : 1 ≤ Q := Nat.mul_pos (by simp only [s]; nlinarith [hk_ge10]) (pow_pos hP_ge1 _)
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
    set A := τ / (2 * Real.pi * (d : ℝ) * (n : ℝ) ^ d)
    have hA_pos : 0 < A := by positivity
    have hA_abs : |α j| = A := by
      simp only [α, A, d, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by linarith : 0 < τ), abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (n : ℝ) ^ (j.1 + 1))]
    have hS_eq : S j = ∑ μ ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), dirKernel Q (A * (μ : ℝ)) := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      rcases le_or_gt 0 (α j) with h0 | h0
      · rw [← hA_abs, abs_of_nonneg h0]
      · rw [← hA_abs, abs_of_neg h0, neg_mul, dirKernel_neg]
    have hτ_eq : τ = (N : ℝ) ^ r := by
      rw [Real.rpow_def_of_pos hN_pos]
      have : Real.log (N : ℝ) * r = Real.log τ := by simp only [r]; field_simp [hlogN_pos.ne']
      rw [this, Real.exp_log (by linarith)]
    have hA_le_N : A ≤ (N : ℝ) ^ (-((d : ℝ) - r)) := by
      have h1 : (N : ℝ) ^ d ≤ (n : ℝ) ^ d := pow_le_pow_left₀ hN_pos.le (by exact_mod_cast hn_lo.le) d
      have h2 : (1 : ℝ) ≤ 2 * Real.pi * (d : ℝ) := by nlinarith [Real.pi_gt_three]
      calc A = τ / (2 * Real.pi * (d : ℝ) * (n : ℝ) ^ d) := rfl
        _ ≤ τ / (1 * (N : ℝ) ^ d) := div_le_div_of_nonneg_left (by linarith) (by positivity) (mul_le_mul h2 h1 (by positivity) (by positivity))
        _ = (N : ℝ) ^ r / (N : ℝ) ^ (d : ℝ) := by rw [one_mul, hτ_eq, Real.rpow_natCast]
        _ = (N : ℝ) ^ (-((d : ℝ) - r)) := by rw [← Real.rpow_sub hN_pos]; congr 1; ring
    have hA_le_half : A ≤ 1 / 2 := by
      refine hA_le_N.trans ?_
      have h1 : (N : ℝ) ^ (-((d : ℝ) - r)) ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
      refine h1.trans ?_
      rw [Real.rpow_neg hN_pos.le, ← one_div]
      exact (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by linarith)
    -- Lower bound on A: A ≥ N^(-(d - r)) / (2 π d 2^d)
    have hA_ge : (N : ℝ) ^ (-((d : ℝ) - r)) / (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d) ≤ A := by
      have hn_le : (n : ℝ) ^ d ≤ (2 : ℝ) ^ d * (N : ℝ) ^ d := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hn_pos.le (by exact_mod_cast hn_hi) d
      have hden : 2 * Real.pi * (d : ℝ) * (n : ℝ) ^ d ≤ (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d) * (N : ℝ) ^ d := by
        have := mul_le_mul_of_nonneg_left hn_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (d : ℝ))
        linarith
      calc (N : ℝ) ^ (-((d : ℝ) - r)) / (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d)
          = (N : ℝ) ^ r / ((2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d) * (N : ℝ) ^ d) := by
              rw [show -((d : ℝ) - r) = r - (d : ℝ) by ring, Real.rpow_sub hN_pos, Real.rpow_natCast, div_div, mul_comm ((N : ℝ) ^ d)]
        _ = τ / ((2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d) * (N : ℝ) ^ d) := by rw [hτ_eq]
        _ ≤ τ / (2 * Real.pi * (d : ℝ) * (n : ℝ) ^ d) :=
              div_le_div_of_nonneg_left (by linarith) (by positivity) hden
    -- Upper bound on L_A = log(2/A) + 2 ≤ 4 * d * log N
    set L_A := Real.log (2 / A) + 2
    have hLA_nn : 0 ≤ L_A := by
      have : (1 : ℝ) ≤ 2 / A := by rw [one_le_div hA_pos]; linarith
      have := Real.log_nonneg this; linarith
    have hLA_le : L_A ≤ 4 * (d : ℝ) * Real.log (N : ℝ) := by
      have h2A : 2 / A ≤ (N : ℝ) ^ (2 * (d : ℝ)) := by
        have h1 : 2 / A ≤ 2 * (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d) * (N : ℝ) ^ ((d : ℝ) - r) := by
          rw [div_le_iff₀ hA_pos]
          have hge := mul_le_mul_of_nonneg_right hA_ge (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d)
          rw [div_mul_cancel₀ _ (by positivity)] at hge
          have hprod : (N : ℝ) ^ (-((d : ℝ) - r)) * (N : ℝ) ^ ((d : ℝ) - r) = 1 := by
            rw [← Real.rpow_add hN_pos]; simp
          have hmul := mul_le_mul_of_nonneg_right hge (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) ^ ((d : ℝ) - r))
          calc (2 : ℝ) = 2 * ((N : ℝ) ^ (-((d : ℝ) - r)) * (N : ℝ) ^ ((d : ℝ) - r)) := by rw [hprod, mul_one]
            _ = (N : ℝ) ^ (-((d : ℝ) - r)) * (2 * (N : ℝ) ^ ((d : ℝ) - r)) := by ring
            _ ≤ (A * (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d)) * (2 * (N : ℝ) ^ ((d : ℝ) - r)) := hmul
            _ = 2 * (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d) * (N : ℝ) ^ ((d : ℝ) - r) * A := by ring
        have h2 : 2 * (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d) ≤ (N : ℝ) ^ (d : ℝ) := by
          have h2_le_N : (16 : ℝ) ≤ (N : ℝ) := by
            have h14 : (1000 : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hN14_ge 4
            have hpow : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (N : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
            linarith
          have h16 : 2 * (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d) ≤ (16 : ℝ) ^ d := by
            have hpi : 4 * Real.pi ≤ 16 := by linarith [Real.pi_lt_four]
            have hd2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by
              have : d < 2 ^ d := Nat.lt_two_pow_self
              exact_mod_cast this.le
            have h16_eq : (16 : ℝ) ^ d = (4 : ℝ) ^ d * (4 : ℝ) ^ d := by rw [← mul_pow]; norm_num
            have h4d : (16 : ℝ) * (2 : ℝ) ^ d * (2 : ℝ) ^ d ≤ (16 : ℝ) ^ d := by
              have h4 : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by rw [← mul_pow]; norm_num
              have h4ge : (16 : ℝ) ≤ (4 : ℝ) ^ d := by
                have hd2' : 2 ≤ d := by
                  have : (7 / 4 : ℝ) ≤ (d : ℝ) := by linarith
                  exact_mod_cast (by linarith : (1 : ℝ) < (d : ℝ))
                calc (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
                  _ ≤ (4 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd2'
              rw [h16_eq, mul_assoc, ← h4]; exact mul_le_mul_of_nonneg_right h4ge (by positivity)
            calc 2 * (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d)
                = (4 * Real.pi) * (d : ℝ) * (2 : ℝ) ^ d := by ring
              _ ≤ 16 * (2 : ℝ) ^ d * (2 : ℝ) ^ d := by gcongr
              _ ≤ (16 : ℝ) ^ d := h4d
          calc 2 * (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d) ≤ (16 : ℝ) ^ d := h16
            _ ≤ (N : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) h2_le_N d
            _ = (N : ℝ) ^ (d : ℝ) := (Real.rpow_natCast (N : ℝ) d).symm
        calc 2 / A ≤ 2 * (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d) * (N : ℝ) ^ ((d : ℝ) - r) := h1
          _ ≤ (N : ℝ) ^ (d : ℝ) * (N : ℝ) ^ (d : ℝ) := by
              refine mul_le_mul h2 ?_ (by positivity) (by positivity)
              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
          _ = (N : ℝ) ^ (2 * (d : ℝ)) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
      have hlog := Real.log_le_log (by positivity) h2A
      rw [Real.log_rpow hN_pos] at hlog
      nlinarith
    -- Smallness helper: (4 * d * log N + 1) * (2 * π * d * 8^d) ≤ N^(1/32)
    have hsmall : (L_A + 1) * (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d) ≤ (N : ℝ) ^ (1 / 32 : ℝ) := by
      have hlog_lhs : Real.log ((L_A + 1) * (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d)) ≤ (1 / 32 : ℝ) * Real.log (N : ℝ) := by
        have h1 : L_A + 1 ≤ 5 * (d : ℝ) * Real.log (N : ℝ) := by nlinarith
        have h2 : 2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d ≤ Real.exp (3 * (d : ℝ) + 4) := by
          have h8 : (8 : ℝ) ^ d ≤ Real.exp (2.1 * (d : ℝ)) := by
            rw [show (8 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 8) by
              rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 8), Real.rpow_natCast]]
            refine Real.exp_le_exp.2 ?_
            have hlog8 : Real.log 8 ≤ 2.1 := by
              have h8e : (8 : ℝ) ≤ Real.exp 2.1 := by
                have hser := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2.1) 7
                norm_num [Finset.sum_range_succ, Nat.factorial] at hser; linarith
              exact (Real.log_le_iff_le_exp (by norm_num)).2 h8e
            nlinarith
          have h2pid : 2 * Real.pi * (d : ℝ) ≤ Real.exp (0.9 * (d : ℝ) + 4) := by
            have h1' : 2 * Real.pi * (d : ℝ) ≤ 8 * (d : ℝ) := by nlinarith [Real.pi_lt_four]
            have h2' : (8 : ℝ) ≤ Real.exp 4 := by
              have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 3
              norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
            have h3' : (d : ℝ) ≤ Real.exp (0.9 * (d : ℝ)) * 2 := by
              have := Real.add_one_le_exp (0.9 * (d : ℝ)); linarith
            calc 2 * Real.pi * (d : ℝ) ≤ 8 * (d : ℝ) := h1'
              _ ≤ 16 * Real.exp (0.9 * (d : ℝ)) := by nlinarith
              _ ≤ Real.exp 4 * Real.exp (0.9 * (d : ℝ)) := by
                  have h16 : (16 : ℝ) ≤ Real.exp 4 := by
                    have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 4
                    norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
                  exact mul_le_mul_of_nonneg_right h16 (by positivity)
              _ = Real.exp (0.9 * (d : ℝ) + 4) := by rw [← Real.exp_add]; ring_nf
          calc 2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d
              ≤ Real.exp (0.9 * (d : ℝ) + 4) * Real.exp (2.1 * (d : ℝ)) :=
                mul_le_mul h2pid h8 (by positivity) (by positivity)
            _ = Real.exp (3 * (d : ℝ) + 4) := by rw [← Real.exp_add]; ring_nf
        have h3 : 5 * (d : ℝ) * Real.log (N : ℝ) ≤ Real.exp (0.01 * Real.log (N : ℝ) + 2 * (d : ℝ) + 3) := by
          have h5d : 5 * (d : ℝ) ≤ Real.exp (2 * (d : ℝ) + 3) := by
            have := Real.add_one_le_exp (2 * (d : ℝ) + 3)
            have h23 : 5 * (d : ℝ) ≤ (2 * (d : ℝ) + 3) ^ 2 / 2 + (2 * (d : ℝ) + 3) + 1 := by nlinarith
            have hser := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ) + 3) 3
            norm_num [Finset.sum_range_succ, Nat.factorial] at hser; linarith
          have hlog : Real.log (N : ℝ) ≤ Real.exp (0.01 * Real.log (N : ℝ)) := by
            have hser := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 0.01 * Real.log (N : ℝ)) 3
            norm_num [Finset.sum_range_succ, Nat.factorial] at hser
            nlinarith
          calc 5 * (d : ℝ) * Real.log (N : ℝ)
              ≤ Real.exp (2 * (d : ℝ) + 3) * Real.exp (0.01 * Real.log (N : ℝ)) :=
                mul_le_mul h5d hlog (by positivity) (by positivity)
            _ = Real.exp (0.01 * Real.log (N : ℝ) + 2 * (d : ℝ) + 3) := by rw [← Real.exp_add]; ring_nf
        have hprod_le : (L_A + 1) * (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d) ≤
            Real.exp (0.01 * Real.log (N : ℝ) + 5 * (d : ℝ) + 7) := by
          calc _ ≤ (5 * (d : ℝ) * Real.log (N : ℝ)) * Real.exp (3 * (d : ℝ) + 4) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ ≤ Real.exp (0.01 * Real.log (N : ℝ) + 2 * (d : ℝ) + 3) * Real.exp (3 * (d : ℝ) + 4) :=
                mul_le_mul_of_nonneg_right h3 (by positivity)
            _ = Real.exp (0.01 * Real.log (N : ℝ) + 5 * (d : ℝ) + 7) := by rw [← Real.exp_add]; ring_nf
        calc Real.log ((L_A + 1) * (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d))
            ≤ Real.log (Real.exp (0.01 * Real.log (N : ℝ) + 5 * (d : ℝ) + 7)) :=
              Real.log_le_log (by positivity) hprod_le
          _ = 0.01 * Real.log (N : ℝ) + 5 * (d : ℝ) + 7 := Real.log_exp _
          _ ≤ (1 / 32 : ℝ) * Real.log (N : ℝ) := by nlinarith
      rw [Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ))]
      exact (Real.log_le_iff_le_exp (by positivity)).1 hlog_lhs
    -- Now apply sum_dirKernel_1d_le and bound the 3 terms after factoring out Q^2
    rw [hS_eq]
    have h1d := sum_dirKernel_1d_le A Q hA_pos hA_le_half hQ1
    have hfac : (A * (Q : ℝ) + 1) * ((Q : ℝ) + 1 / A * L_A) =
        (Q : ℝ) ^ 2 * (A + (L_A + 1) / (Q : ℝ) + L_A / (A * (Q : ℝ) ^ 2)) := by
      field_simp [hA_pos.ne', hQ_pos.ne']; ring
    have hL_eq : Real.log (2 / A) + 2 = L_A := rfl
    rw [hL_eq, mul_assoc, hfac] at h1d
    -- Term 1: A ≤ N^(-e)
    have hterm1 : A ≤ (N : ℝ) ^ (-e) :=
      hA_le_N.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith))
    -- Term 2: (L_A + 1) / Q ≤ N^(-e)
    have hQ_ge : (N : ℝ) ^ ((d : ℝ) / 4) / (2 : ℝ) ^ d ≤ (Q : ℝ) := by
      have hPd : ((N : ℝ) ^ (1 / 4 : ℝ) / 2) ^ d ≤ (P : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hP_ge_half d
      rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hN_pos.le] at hPd
      have h1 : (1 / 4 : ℝ) * (d : ℝ) = (d : ℝ) / 4 := by ring
      rw [h1] at hPd
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by simp only [s]; nlinarith [hk_ge10])
      calc (N : ℝ) ^ ((d : ℝ) / 4) / (2 : ℝ) ^ d ≤ (P : ℝ) ^ d := hPd
        _ = 1 * (P : ℝ) ^ d := (one_mul _).symm
        _ ≤ (s : ℝ) * (P : ℝ) ^ d := mul_le_mul_of_nonneg_right hs1 (by positivity)
        _ = (Q : ℝ) := by simp only [Q, Nat.cast_mul, Nat.cast_pow]
    have hterm2 : (L_A + 1) / (Q : ℝ) ≤ (N : ℝ) ^ (-e) := by
      have h2le : (2 : ℝ) ^ d ≤ 2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d := by
        have h28 : (2 : ℝ) ^ d ≤ (8 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
        have h2p : (1 : ℝ) ≤ 2 * Real.pi * (d : ℝ) := by nlinarith [Real.pi_gt_three]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) d]
      calc (L_A + 1) / (Q : ℝ) ≤ (L_A + 1) / ((N : ℝ) ^ ((d : ℝ) / 4) / (2 : ℝ) ^ d) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hQ_ge
        _ = ((L_A + 1) * (2 : ℝ) ^ d) / (N : ℝ) ^ ((d : ℝ) / 4) := div_div_eq_mul_div _ _ _
        _ ≤ (N : ℝ) ^ (1 / 32 : ℝ) / (N : ℝ) ^ ((d : ℝ) / 4) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact (mul_le_mul_of_nonneg_left h2le (by positivity)).trans hsmall
        _ = (N : ℝ) ^ ((1 / 32 : ℝ) - (d : ℝ) / 4) := (Real.rpow_sub hN_pos _ _).symm
        _ ≤ (N : ℝ) ^ (-e) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    -- Term 3: L_A / (A * Q^2) ≤ N^(-e)
    have hterm3 : L_A / (A * (Q : ℝ) ^ 2) ≤ (N : ℝ) ^ (-e) := by
      have hQ2 : (N : ℝ) ^ ((d : ℝ) / 2) / (4 : ℝ) ^ d ≤ (Q : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hQ_ge 2
        rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((d : ℝ) / 4)), ← Real.rpow_mul hN_pos.le,
            ← pow_mul, mul_comm d 2, pow_mul] at hsq
        norm_num at hsq
        have h1 : (d : ℝ) / 4 * 2 = (d : ℝ) / 2 := by ring
        rwa [h1] at hsq
      have hAQ2 : (N : ℝ) ^ (r - (d : ℝ) / 2) / (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d) ≤ A * (Q : ℝ) ^ 2 := by
        have hmul := mul_le_mul hA_ge hQ2 (by positivity) (by positivity)
        have hpow : (N : ℝ) ^ (-((d : ℝ) - r)) * (N : ℝ) ^ ((d : ℝ) / 2) = (N : ℝ) ^ (r - (d : ℝ) / 2) := by
          rw [← Real.rpow_add hN_pos]; congr 1; ring
        have h24 : (2 : ℝ) ^ d * (4 : ℝ) ^ d = (8 : ℝ) ^ d := by rw [← mul_pow]; norm_num
        calc (N : ℝ) ^ (r - (d : ℝ) / 2) / (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d)
            = ((N : ℝ) ^ (-((d : ℝ) - r)) / (2 * Real.pi * (d : ℝ) * (2 : ℝ) ^ d)) *
              ((N : ℝ) ^ ((d : ℝ) / 2) / (4 : ℝ) ^ d) := by
              rw [div_mul_div_comm, hpow, mul_assoc (2 * Real.pi * (d : ℝ)), h24]
          _ ≤ A * (Q : ℝ) ^ 2 := hmul
      calc L_A / (A * (Q : ℝ) ^ 2)
          ≤ L_A / ((N : ℝ) ^ (r - (d : ℝ) / 2) / (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d)) :=
            div_le_div_of_nonneg_left hLA_nn (by positivity) hAQ2
        _ = (L_A * (2 * Real.pi * (d : ℝ) * (8 : ℝ) ^ d)) / (N : ℝ) ^ (r - (d : ℝ) / 2) := div_div_eq_mul_div _ _ _
        _ ≤ (N : ℝ) ^ (1 / 32 : ℝ) / (N : ℝ) ^ (r - (d : ℝ) / 2) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact (mul_le_mul_of_nonneg_right (by linarith : L_A ≤ L_A + 1) (by positivity)).trans hsmall
        _ = (N : ℝ) ^ ((1 / 32 : ℝ) - (r - (d : ℝ) / 2)) := (Real.rpow_sub hN_pos _ _).symm
        _ ≤ (N : ℝ) ^ (-e) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    have hQ2_eq : (Q : ℝ) ^ 2 = (s : ℝ) ^ 2 * (P : ℝ) ^ (2 * d) := by
      simp only [Q, Nat.cast_mul, Nat.cast_pow]; ring
    calc ∑ μ ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), dirKernel Q (A * (μ : ℝ))
        ≤ 64 * ((Q : ℝ) ^ 2 * (A + (L_A + 1) / (Q : ℝ) + L_A / (A * (Q : ℝ) ^ 2))) := h1d
      _ ≤ 64 * ((Q : ℝ) ^ 2 * ((N : ℝ) ^ (-e) + (N : ℝ) ^ (-e) + (N : ℝ) ^ (-e))) := by gcongr
      _ = 192 * (s : ℝ) ^ 2 * (P : ℝ) ^ (2 * d) * (N : ℝ) ^ (-e) := by rw [hQ2_eq]; ring
      _ ≤ (100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * d) * (N : ℝ) ^ (-e) := by
          have h192 : 192 * (s : ℝ) ^ 2 ≤ (100 * (s : ℝ)) ^ 2 := by nlinarith [sq_nonneg (s : ℝ)]
          gcongr
  -- Now split into r < 20 (single good index) and r ≥ 20 (range of good indices)
  have h100_le : ∀ j : Fin k, 9 * (s : ℝ) ^ 2 ≤ (100 * (s : ℝ)) ^ 2 := fun _ => by nlinarith [sq_nonneg (s : ℝ)]
  have hprod_id : (∏ j : Fin k, ((100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1)))) =
      (100 * (s : ℝ)) ^ (2 * k) * (P : ℝ) ^ (k * (k + 1)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, hprod_P]
  have hN_ge_P4 : (P : ℝ) ^ 4 ≤ (N : ℝ) := by
    calc (P : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ hP_pos.le hP_le 4
      _ = (N : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
  have hN_rpow_le_P : ∀ e : ℝ, 0 ≤ e → (N : ℝ) ^ (-e) ≤ (P : ℝ) ^ (-4 * e) := fun e he => by
    rw [Real.rpow_neg hN_pos.le, show -4 * e = -(4 * e) by ring, Real.rpow_neg hP_pos.le]
    refine inv_anti₀ (by positivity) ?_
    calc (P : ℝ) ^ (4 * e) = ((P : ℝ) ^ (4 : ℕ)) ^ e := by rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; norm_num
      _ ≤ (N : ℝ) ^ e := Real.rpow_le_rpow (by positivity) hN_ge_P4 he
  by_cases hr20 : r < 20
  · -- Case 1: 3/2 ≤ r < 20. Pick single index j₀ with j₀.1 + 1 = ⌊r + 1/4⌋₊ + 1.
    set d₀ := ⌊r + 1 / 4⌋₊ + 1
    have hd₀_lo : r + 1 / 4 ≤ (d₀ : ℝ) := by
      simp only [d₀, Nat.cast_add, Nat.cast_one]; linarith [Nat.lt_floor_add_one (r + 1 / 4)]
    have hd₀_hi : (d₀ : ℝ) ≤ r + 5 / 4 := by
      simp only [d₀, Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le (by linarith : 0 ≤ r + 1 / 4)]
    have hd₀_lt_k : d₀ - 1 < k := by
      have : (d₀ : ℝ) ≤ (k : ℝ) := by linarith
      have hd₀_le_k : d₀ ≤ k := by exact_mod_cast this
      omega
    let j₀ : Fin k := ⟨d₀ - 1, hd₀_lt_k⟩
    have hj₀_val : j₀.1 + 1 = d₀ := by simp only [j₀]; omega
    have hgood₀ : S j₀ ≤ (100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j₀.1 + 1)) * (N : ℝ) ^ (-(1 / 16 : ℝ)) :=
      hS_good j₀ (1 / 16) (by rw [hj₀_val]; exact hd₀_lo) (by rw [hj₀_val]; linarith)
        (by rw [hj₀_val]; linarith) (by rw [hj₀_val]; linarith) (by rw [hj₀_val]; linarith)
    have hprod_le : (∏ j : Fin k, S j) ≤
        (∏ j : Fin k, ((100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1)))) * (N : ℝ) ^ (-(1 / 16 : ℝ)) := by
      rw [← Finset.mul_prod_erase Finset.univ S (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase Finset.univ (fun j : Fin k => (100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1))) (Finset.mem_univ j₀)]
      have hrest : (∏ j ∈ Finset.univ.erase j₀, S j) ≤
          ∏ j ∈ Finset.univ.erase j₀, ((100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1))) :=
        Finset.prod_le_prod (fun j _ => hS_nn j) (fun j _ => (hS_triv j).trans (mul_le_mul_of_nonneg_right (h100_le j) (by positivity)))
      calc S j₀ * ∏ j ∈ Finset.univ.erase j₀, S j
          ≤ ((100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j₀.1 + 1)) * (N : ℝ) ^ (-(1 / 16 : ℝ))) *
            ∏ j ∈ Finset.univ.erase j₀, ((100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1))) :=
            mul_le_mul hgood₀ hrest (Finset.prod_nonneg fun j _ => hS_nn j) (by positivity)
        _ = (((100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j₀.1 + 1))) *
            ∏ j ∈ Finset.univ.erase j₀, ((100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1)))) * (N : ℝ) ^ (-(1 / 16 : ℝ)) := by ring
    rw [hprod_id] at hprod_le
    refine hprod_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : (N : ℝ) ^ (-(1 / 16 : ℝ)) ≤ (P : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have := hN_rpow_le_P (1 / 16) (by norm_num); norm_num at this; exact this
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP_ge1) ?_)
    have hk84 : (k : ℝ) ≤ 84 := by linarith
    nlinarith
  · -- Case 2: r ≥ 20. Take all j : Fin k with ⌊r⌋₊ + 2 ≤ j.1 + 1 ≤ ⌊(6/5) * r⌋₊.
    push Not at hr20
    set a := ⌊r⌋₊ + 2
    set b := ⌊(6 / 5 : ℝ) * r⌋₊
    set G : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => a ≤ j.1 + 1 ∧ j.1 + 1 ≤ b)
    have hG_good : ∀ j ∈ G, S j ≤ (100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1)) *
        (N : ℝ) ^ (-(((j.1 + 1 : ℕ) : ℝ) - r)) := by
      intro j hj
      have hj' := (Finset.mem_filter.1 hj).2
      have hd_lo : r + 1 ≤ ((j.1 + 1 : ℕ) : ℝ) := by
        have h1 : (⌊r⌋₊ : ℝ) + 2 ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hj'.1
        linarith [Nat.lt_floor_add_one r]
      have hd_hi : ((j.1 + 1 : ℕ) : ℝ) ≤ (6 / 5 : ℝ) * r := by
        have h1 : ((j.1 + 1 : ℕ) : ℝ) ≤ (⌊(6 / 5 : ℝ) * r⌋₊ : ℝ) := by exact_mod_cast hj'.2
        linarith [Nat.floor_le (by linarith : 0 ≤ (6 / 5 : ℝ) * r)]
      exact hS_good j (((j.1 + 1 : ℕ) : ℝ) - r) (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
    have hprod_le : (∏ j : Fin k, S j) ≤
        (∏ j : Fin k, ((100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1)))) *
          ∏ j ∈ G, (N : ℝ) ^ (-(((j.1 + 1 : ℕ) : ℝ) - r)) := by
      have hsplit : (∏ j : Fin k, S j) = (∏ j ∈ G, S j) * (∏ j ∈ Finset.univ \ G, S j) :=
        (Finset.prod_sdiff (Finset.subset_univ G)).symm.trans (mul_comm _ _)
      have hsplit2 : (∏ j : Fin k, ((100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1)))) =
          (∏ j ∈ G, ((100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1)))) *
          (∏ j ∈ Finset.univ \ G, ((100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1)))) :=
        (Finset.prod_sdiff (Finset.subset_univ G)).symm.trans (mul_comm _ _)
      rw [hsplit, hsplit2]
      have h1 : (∏ j ∈ G, S j) ≤
          (∏ j ∈ G, ((100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1)))) *
            ∏ j ∈ G, (N : ℝ) ^ (-(((j.1 + 1 : ℕ) : ℝ) - r)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod (fun j _ => hS_nn j) hG_good
      have h2 : (∏ j ∈ Finset.univ \ G, S j) ≤
          ∏ j ∈ Finset.univ \ G, ((100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1))) :=
        Finset.prod_le_prod (fun j _ => hS_nn j) (fun j _ => (hS_triv j).trans (mul_le_mul_of_nonneg_right (h100_le j) (by positivity)))
      calc (∏ j ∈ G, S j) * (∏ j ∈ Finset.univ \ G, S j)
          ≤ ((∏ j ∈ G, ((100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1)))) *
              ∏ j ∈ G, (N : ℝ) ^ (-(((j.1 + 1 : ℕ) : ℝ) - r))) *
            (∏ j ∈ Finset.univ \ G, ((100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1)))) :=
            mul_le_mul h1 h2 (Finset.prod_nonneg fun j _ => hS_nn j) (by positivity)
        _ = ((∏ j ∈ G, ((100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1)))) *
            (∏ j ∈ Finset.univ \ G, ((100 * (s : ℝ)) ^ 2 * (P : ℝ) ^ (2 * (j.1 + 1))))) *
            ∏ j ∈ G, (N : ℝ) ^ (-(((j.1 + 1 : ℕ) : ℝ) - r)) := by ring
    rw [hprod_id] at hprod_le
    refine hprod_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    -- Express ∏_{j ∈ G} N^(-(d - r)) = N^(-∑_{j ∈ G} (d - r))
    have hprod_rpow : (∏ j ∈ G, (N : ℝ) ^ (-(((j.1 + 1 : ℕ) : ℝ) - r))) =
        (N : ℝ) ^ (-(∑ j ∈ G, (((j.1 + 1 : ℕ) : ℝ) - r))) := by
      have h1 : ∀ S' : Finset (Fin k), (∏ j ∈ S', (N : ℝ) ^ (-(((j.1 + 1 : ℕ) : ℝ) - r))) =
          (N : ℝ) ^ (∑ j ∈ S', -(((j.1 + 1 : ℕ) : ℝ) - r)) := by
        intro S'; induction S' using Finset.induction_on with
        | empty => simp
        | @insert x S' hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, ← Real.rpow_add hN_pos]
      rw [h1 G, Finset.sum_neg_distrib]
    rw [hprod_rpow]
    -- Lower bound ∑_{j ∈ G} ((j.1 + 1) - r) ≥ k^2 / 10000
    have hb_le_k : b ≤ k := by
      have : (b : ℝ) ≤ (k : ℝ) := by
        have := Nat.floor_le (by linarith : 0 ≤ (6 / 5 : ℝ) * r)
        linarith
      exact_mod_cast this
    have ha_cast : (a : ℝ) = (⌊r⌋₊ : ℝ) + 2 := by simp only [a, Nat.cast_add, Nat.cast_ofNat]
    have hb_cast : (b : ℝ) = (⌊(6 / 5 : ℝ) * r⌋₊ : ℝ) := rfl
    have ha_le_b : a ≤ b := by
      have h1 : (a : ℝ) ≤ (b : ℝ) := by
        have hfl1 := Nat.floor_le (by linarith : 0 ≤ r)
        have hfl2 := Nat.lt_floor_add_one ((6 / 5 : ℝ) * r)
        linarith
      exact_mod_cast h1
    set M := b + 1 - a
    have hM_ge : r / 10 ≤ (M : ℝ) := by
      have hfl1 := Nat.floor_le (by linarith : 0 ≤ r)
      have hfl2 := Nat.lt_floor_add_one ((6 / 5 : ℝ) * r)
      have hcast : (M : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
        simp only [M]; rw [Nat.cast_sub (by omega : a ≤ b + 1), Nat.cast_add, Nat.cast_one]
      linarith
    have hsum_ge : (k : ℝ) ^ 2 / 10000 ≤ ∑ j ∈ G, (((j.1 + 1 : ℕ) : ℝ) - r) := by
      -- Map m ∈ Finset.range M ↦ ⟨a + m - 1, _⟩ ∈ G
      have hbij : ∑ m ∈ Finset.range M, (((a + m : ℕ) : ℝ) - r) ≤ ∑ j ∈ G, (((j.1 + 1 : ℕ) : ℝ) - r) := by
        have heq : ∑ m ∈ Finset.range M, (((a + m : ℕ) : ℝ) - r) =
            ∑ j ∈ G, (((j.1 + 1 : ℕ) : ℝ) - r) := by
          refine Finset.sum_bij (fun m hm => ⟨a + m - 1, by
              have hm' := Finset.mem_range.1 hm; omega⟩)
            (fun m hm => by
              have hm' := Finset.mem_range.1 hm
              simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
            (fun m₁ hm₁ m₂ hm₂ h => by
              have hval := congrArg Fin.val h; dsimp at hval; omega)
            (fun j hj => by
              have hj' := (Finset.mem_filter.1 hj).2
              refine ⟨j.1 + 1 - a, Finset.mem_range.2 (by omega), Fin.ext (by dsimp; omega)⟩)
            (fun m hm => by
              have hm' := Finset.mem_range.1 hm
              congr 1; exact_mod_cast (by omega : a + m = a + m - 1 + 1))
        exact heq.le
      have hterm_ge : ∀ m ∈ Finset.range M, (m : ℝ) + 1 ≤ ((a + m : ℕ) : ℝ) - r := fun m _ => by
        simp only [a, Nat.cast_add, Nat.cast_ofNat]; linarith [Nat.lt_floor_add_one r]
      have hsum_m : (M : ℝ) ^ 2 / 2 ≤ ∑ m ∈ Finset.range M, ((m : ℝ) + 1) := by
        have hgen : ∀ n : ℕ, (n : ℝ) ^ 2 / 2 ≤ ∑ m ∈ Finset.range n, ((m : ℝ) + 1) := fun n => by
          have hnat : n * (n + 1) = 2 * ∑ m ∈ Finset.range n, (m + 1) := by
            induction n with
            | zero => simp
            | succ t ih => rw [Finset.sum_range_succ, mul_add 2, ← ih]; ring
          have hreal : (n : ℝ) * ((n : ℝ) + 1) = 2 * ∑ m ∈ Finset.range n, ((m : ℝ) + 1) := by
            exact_mod_cast hnat
          nlinarith
        exact hgen M
      have hk5r : (k : ℝ) ≤ 5 * r := by linarith
      calc (k : ℝ) ^ 2 / 10000 ≤ (5 * r) ^ 2 / 10000 := by gcongr
        _ = (r / 10) ^ 2 / 4 := by ring
        _ ≤ (M : ℝ) ^ 2 / 2 := by nlinarith
        _ ≤ ∑ m ∈ Finset.range M, ((m : ℝ) + 1) := hsum_m
        _ ≤ ∑ m ∈ Finset.range M, (((a + m : ℕ) : ℝ) - r) := Finset.sum_le_sum hterm_ge
        _ ≤ ∑ j ∈ G, (((j.1 + 1 : ℕ) : ℝ) - r) := hbij
    have hstep1 : (N : ℝ) ^ (-(∑ j ∈ G, (((j.1 + 1 : ℕ) : ℝ) - r))) ≤ (N : ℝ) ^ (-((k : ℝ) ^ 2 / 10000)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    refine hstep1.trans ?_
    have hstep2 := hN_rpow_le_P ((k : ℝ) ^ 2 / 10000) (by positivity)
    refine hstep2.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP_ge1) ?_)
    nlinarith

end Helpers

set_option maxHeartbeats 4000000 in
theorem vk_from_vmvt :
    VMVTProp →
      OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨C, hC1, hVMVT⟩
  -- Choose universal constants c and C_out depending only on C
  let c : ℝ := 1 / (10 ^ 11)
  let K₀ : ℝ := max (10 ^ 6) (10 ^ 11 * (C * (C + 1) + 20))
  let C_out : ℝ := max 10 (Real.exp (c * K₀))
  refine ⟨c, C_out, by positivity, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  -- First reduce to τ ≥ 3 using complex conjugation
  suffices hpos : ∀ (τ : ℝ) (N M : ℕ), 3 ≤ τ → 2 ≤ N → N ≤ M → M ≤ 2 * N → (N : ℝ) ≤ τ ^ (2 / 3 : ℝ) →
      ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ ≤
        C_out * (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ 3 / (Real.log τ) ^ 2) by
    intro τ N M hτ hN hNM hM2N hNτ
    rcases le_or_gt 0 τ with hτ0 | hτ0
    · rw [abs_of_nonneg hτ0] at hτ hNτ ⊢
      exact hpos τ N M hτ hN hNM hM2N hNτ
    · rw [abs_of_neg hτ0] at hτ hNτ ⊢
      have hconj : ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ =
          ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * ((-τ : ℝ) : ℂ))‖ := by
        rw [← Complex.norm_conj, map_sum]
        congr 1; refine Finset.sum_congr rfl fun n hn => ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have := (Finset.mem_Ioc.1 hn).1; exact_mod_cast (by omega : 0 < n)
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl,
            Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
            Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
            ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hn_pos.le, Complex.conj_ofReal]
        congr 1; simp [Complex.conj_I]
      rw [hconj]
      exact hpos (-τ) N M hτ hN hNM hM2N hNτ
  intro τ N M hτ hN hNM hM2N hNτ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogτ_pos : 0 < Real.log τ := Real.log_pos (by linarith)
  set r := Real.log τ / Real.log (N : ℝ)
  have hr_ge : 3 / 2 ≤ r := by
    have h1 := Real.log_le_log hN_pos hNτ
    rw [Real.log_rpow (by linarith : 0 < τ)] at h1
    simp only [r]; rw [le_div_iff₀ hlogN_pos]; linarith
  have hratio : (Real.log (N : ℝ)) ^ 3 / (Real.log τ) ^ 2 = Real.log (N : ℝ) / r ^ 2 := by
    simp only [r]; field_simp [hlogN_pos.ne', hlogτ_pos.ne']
  rw [show -c * (Real.log (N : ℝ)) ^ 3 / (Real.log τ) ^ 2 = -(c * (Real.log (N : ℝ) / r ^ 2)) by rw [← hratio]; ring]
  -- Trivial bound for small log N / r^2 ≤ K₀
  by_cases hsmall : Real.log (N : ℝ) / r ^ 2 ≤ K₀
  · have htriv : ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ ≤ (N : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.Ioc N M, ‖(n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ := norm_sum_le _ _
        _ = ((Finset.Ioc N M).card : ℝ) := by
            rw [Finset.sum_congr rfl fun (n : ℕ) hn => show ‖(n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ = 1 by
              have hn_pos : (0 : ℝ) < (n : ℝ) := by have := (Finset.mem_Ioc.1 hn).1; exact_mod_cast (by omega : 0 < n)
              rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp]
            simp
        _ ≤ (N : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast (by omega : M - N ≤ N)
    have hC_ge : Real.exp (c * K₀) ≤ C_out := le_max_right _ _
    have hexp_ge : 1 ≤ Real.exp (c * K₀) * Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2))) := by
      rw [← Real.exp_add]
      have hc0 : 0 < c := by positivity
      exact Real.one_le_exp (by nlinarith)
    calc ‖∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (τ : ℂ))‖ ≤ (N : ℝ) := htriv
      _ = 1 * (N : ℝ) := (one_mul _).symm
      _ ≤ (Real.exp (c * K₀) * Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2)))) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hexp_ge hN_pos.le
      _ = Real.exp (c * K₀) * (N : ℝ) * Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2))) := by ring
      _ ≤ C_out * (N : ℝ) * Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2))) := by gcongr
  · -- Large regime: log N / r^2 > K₀ ≥ 10^6
    push Not at hsmall
    have hlogN_ge_K : K₀ * r ^ 2 < Real.log (N : ℝ) := (lt_div_iff₀ (by positivity)).1 hsmall
    have hlogN_ge : 10 ^ 6 * r ^ 2 < Real.log (N : ℝ) := by
      have : (10 ^ 6 : ℝ) ≤ K₀ := le_max_left _ _
      nlinarith [sq_nonneg r]
    set k := ⌊4 * r⌋₊ + 4
    set P := ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊
    set s := 13 * k ^ 2
    have hk_ge10 : 10 ≤ k := by
      have h1 : 6 ≤ ⌊4 * r⌋₊ := Nat.le_floor (by norm_num; linarith)
      omega
    have hk_le : (k : ℝ) ≤ 7 * r := by
      have hfl := Nat.floor_le (by linarith : 0 ≤ 4 * r)
      simp only [k, Nat.cast_add, Nat.cast_ofNat]; linarith
    have hk_ge : 4 * r + 3 ≤ (k : ℝ) := by
      have hfl := Nat.lt_floor_add_one (4 * r)
      simp only [k, Nat.cast_add, Nat.cast_ofNat]; linarith
    have hP_le : (P : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    have hN14_ge : (1000 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hN_pos]
      have h1 : (10 : ℝ) ≤ Real.log (N : ℝ) * (1 / 4) := by nlinarith
      have h2 : (1000 : ℝ) ≤ Real.exp 10 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h10]; calc (1000 : ℝ) ≤ 2 ^ 10 := by norm_num
          _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) this 10
      exact h2.trans (Real.exp_le_exp.2 h1)
    have hP_ge_half : (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (P : ℝ) := by
      linarith [Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 4 : ℝ))]
    have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
    have hP_ge1 : 1 ≤ P := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (P : ℝ))
    have hP_ge_N18 : (N : ℝ) ^ (1 / 8 : ℝ) ≤ (P : ℝ) := by
      have hsq : ((N : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
      have hge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by nlinarith [Real.rpow_nonneg hN_pos.le (1 / 8 : ℝ)]
      nlinarith [Real.rpow_nonneg hN_pos.le (1 / 8 : ℝ)]
    -- Step 1: Shift average over (x, y) ∈ [1, P]^2
    set S₀ := ∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-Complex.I * (τ : ℂ))
    set I_P := Finset.Icc 1 P
    have hIP_card : (I_P.card : ℝ) = (P : ℝ) := by simp [I_P, Nat.card_Icc]
    have hshift : ‖S₀ - (1 / ((P : ℂ) ^ 2)) * ∑ x ∈ I_P, ∑ y ∈ I_P,
        ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))‖ ≤ 2 * (P : ℝ) ^ 2 := by
      have h1 : S₀ - (1 / ((P : ℂ) ^ 2)) * ∑ x ∈ I_P, ∑ y ∈ I_P,
          ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ)) =
          (1 / ((P : ℂ) ^ 2)) * ∑ x ∈ I_P, ∑ y ∈ I_P,
            (S₀ - ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))) := by
        have hconst : ∑ _x ∈ I_P, ∑ _y ∈ I_P, S₀ = ((P : ℂ) ^ 2) * S₀ := by
          simp only [Finset.sum_const, nsmul_eq_mul, I_P, Nat.card_Icc, Nat.add_sub_cancel]; ring
        have hconst2 : ∑ x ∈ I_P, (∑ _y ∈ I_P, S₀ - ∑ y ∈ I_P, ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))) =
            ((P : ℂ) ^ 2) * S₀ - ∑ x ∈ I_P, ∑ y ∈ I_P, ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ)) := by
          rw [Finset.sum_sub_distrib, hconst]
        have hP2_ne : (P : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_ne_zero 2 hP_pos.ne')
        calc S₀ - 1 / (P : ℂ) ^ 2 * ∑ x ∈ I_P, ∑ y ∈ I_P, ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))
            = 1 / (P : ℂ) ^ 2 * ((P : ℂ) ^ 2 * S₀ - ∑ x ∈ I_P, ∑ y ∈ I_P, ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))) := by
              rw [mul_sub, ← mul_assoc, one_div_mul_cancel hP2_ne, one_mul]
          _ = 1 / (P : ℂ) ^ 2 * ∑ x ∈ I_P, (∑ _y ∈ I_P, S₀ - ∑ y ∈ I_P, ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))) := by
              rw [hconst2]
          _ = 1 / (P : ℂ) ^ 2 * ∑ x ∈ I_P, ∑ y ∈ I_P, (S₀ - ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))) := by
              congr 1; refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_sub_distrib]
      rw [h1, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
      have hsum_le : ‖∑ x ∈ I_P, ∑ y ∈ I_P, (S₀ - ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ)))‖ ≤
          (P : ℝ) ^ 2 * (2 * (P : ℝ) ^ 2) := by
        calc _ ≤ ∑ x ∈ I_P, ‖∑ y ∈ I_P, (S₀ - ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ)))‖ := norm_sum_le _ _
          _ ≤ ∑ x ∈ I_P, ∑ y ∈ I_P, ‖S₀ - ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))‖ :=
              Finset.sum_le_sum fun _ _ => norm_sum_le _ _
          _ ≤ ∑ _x ∈ I_P, ∑ _y ∈ I_P, (2 * (P : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
              have hxy : ((x * y : ℕ) : ℝ) ≤ (P : ℝ) ^ 2 := by
                have hx' : (x : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hx).2
                have hy' : (y : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hy).2
                push_cast; nlinarith
              exact (shift_dyadic_sum_err τ N M (x * y) (by omega) hNM).trans (by linarith)
          _ = (P : ℝ) ^ 2 * (2 * (P : ℝ) ^ 2) := by
              simp only [Finset.sum_const, nsmul_eq_mul, hIP_card]; ring
      calc 1 / (P : ℝ) ^ 2 * ‖∑ x ∈ I_P, ∑ y ∈ I_P, (S₀ - ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ)))‖
          ≤ 1 / (P : ℝ) ^ 2 * ((P : ℝ) ^ 2 * (2 * (P : ℝ) ^ 2)) := by gcongr
        _ = 2 * (P : ℝ) ^ 2 := by field_simp [hP_pos.ne']
    -- Step 2: For each n ∈ (N, M], Taylor-expand (n + x y)^(-i τ) and bound the bilinear Weyl sum W(n)
    have hinner : ∀ n ∈ Finset.Ioc N M,
        ‖∑ x ∈ I_P, ∑ y ∈ I_P, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))‖ ≤
          (P : ℝ) ^ 2 * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) + Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2)))) := by
      intro n hn
      have hn_lo : N < n := (Finset.mem_Ioc.1 hn).1
      have hn_hi : n ≤ 2 * N := (Finset.mem_Ioc.1 hn).2.trans hM2N
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      let α : Fin k → ℝ := fun j => (-1 : ℝ) ^ j.1 * (-τ) / (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (n : ℝ) ^ (j.1 + 1))
      -- Factor out n^(-i τ) and compare with e1(∑ α_j (x y)^j)
      have hterm_diff : ∀ x ∈ I_P, ∀ y ∈ I_P,
          ‖((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ)) -
            (n : ℂ) ^ (-Complex.I * (τ : ℂ)) * e1 (∑ j : Fin k, α j * ((x * y : ℕ) : ℝ) ^ (j.1 + 1))‖ ≤
          2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        intro x hx y hy
        have hx' : (x : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hx).2
        have hy' : (y : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hy).2
        set u : ℝ := ((x * y : ℕ) : ℝ) / (n : ℝ)
        have hu0 : 0 ≤ u := by positivity
        have hP2_le_N12 : (P : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
          calc (P : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hP_pos.le hP_le 2
            _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
        have hu_le_N : u ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have hxy : ((x * y : ℕ) : ℝ) ≤ (P : ℝ) ^ 2 := by push_cast; nlinarith
          calc u ≤ (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 : ℝ) := by
                rw [Real.rpow_one]
                exact div_le_div₀ (by positivity) (hxy.trans hP2_le_N12) hN_pos (by exact_mod_cast hn_lo.le)
            _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
                rw [← Real.rpow_sub hN_pos]; norm_num
        have hu_half : u ≤ 1 / 2 := by
          refine hu_le_N.trans ?_
          rw [Real.rpow_neg hN_pos.le, ← one_div]
          have hN12 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
            have h1 : (1000 : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hN14_ge 2
            have h2 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
            linarith
          exact (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by linarith)
        have hsplit_cpow : ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ)) =
            (n : ℂ) ^ (-Complex.I * (τ : ℂ)) * Complex.exp (Complex.I * ((-τ * Real.log (1 + u) : ℝ) : ℂ)) := by
          have hnxy_pos : (0 : ℝ) < ((n + x * y : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + x * y)
          have hnxy_eq : ((n + x * y : ℕ) : ℝ) = (n : ℝ) * (1 + u) := by
            simp only [u]; push_cast; field_simp [hn_pos.ne']
          rw [show ((n + x * y : ℕ) : ℂ) = (((n + x * y : ℕ) : ℝ) : ℂ) from rfl,
              show (n : ℂ) = ((n : ℝ) : ℂ) from rfl,
              Complex.cpow_def_of_ne_zero (by exact_mod_cast hnxy_pos.ne'),
              Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
              ← Complex.exp_add, ← Complex.ofReal_log hnxy_pos.le, ← Complex.ofReal_log hn_pos.le,
              hnxy_eq, Real.log_mul hn_pos.ne' (by linarith : 1 + u ≠ 0)]
          congr 1; push_cast; ring
        have hphase : e1 (∑ j : Fin k, α j * ((x * y : ℕ) : ℝ) ^ (j.1 + 1)) =
            Complex.exp (Complex.I * ((-τ * ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (j + 1) / ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
          unfold e1; congr 1
          have hsum_eq : 2 * Real.pi * ∑ j : Fin k, α j * ((x * y : ℕ) : ℝ) ^ (j.1 + 1) =
              -τ * ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_fin_eq_sum_range]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [dif_pos (Finset.mem_range.1 hj)]
            simp only [α, u, div_pow]
            field_simp [Real.pi_pos.ne', hn_pos.ne']
          have hcast : 2 * (Real.pi : ℂ) * Complex.I * ((∑ j : Fin k, α j * ((x * y : ℕ) : ℝ) ^ (j.1 + 1) : ℝ) : ℂ) =
              Complex.I * ((2 * Real.pi * ∑ j : Fin k, α j * ((x * y : ℕ) : ℝ) ^ (j.1 + 1) : ℝ) : ℂ) := by push_cast; ring
          rw [hcast, hsum_eq]
        rw [hsplit_cpow, hphase, ← mul_sub, norm_mul, show (n : ℂ) = ((n : ℝ) : ℂ) from rfl,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, show (-Complex.I * (τ : ℂ)).re = 0 by simp, Real.rpow_zero, one_mul]
        -- ‖exp(i θ₁) - exp(i θ₂)‖ ≤ |θ₁ - θ₂|
        have hexp_lip : ∀ θ₁ θ₂ : ℝ, ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤ |θ₁ - θ₂| := by
          intro θ₁ θ₂
          have h1 : Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ)) =
              Complex.exp (Complex.I * (θ₂ : ℂ)) * (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1) := by
            rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
          rw [h1, norm_mul, show Complex.I * (θ₂ : ℂ) = (θ₂ : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
          have h2 : Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1 =
              Complex.exp (Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ)) *
                (2 * Complex.I * (Real.sin ((θ₁ - θ₂) / 2) : ℂ)) := by
            -- Directly use Complex.exp_mul_I
            have hsin : Complex.exp (Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ)) -
                Complex.exp (-(Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ))) =
                2 * Complex.I * (Real.sin ((θ₁ - θ₂) / 2) : ℂ) := by
              rw [show Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ) = (((θ₁ - θ₂) / 2 : ℝ) : ℂ) * Complex.I by ring,
                  show -((((θ₁ - θ₂) / 2 : ℝ) : ℂ) * Complex.I) = (((-((θ₁ - θ₂) / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
                  Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
                  ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
              push_cast; ring
            rw [← hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
            have hsum : Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ) + Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ) =
                Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ) := by push_cast; ring
            rw [hsum, add_neg_cancel, Complex.exp_zero]
          rw [h2, norm_mul, show Complex.I * (((θ₁ - θ₂) / 2 : ℝ) : ℂ) = (((θ₁ - θ₂) / 2 : ℝ) : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
              mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hsin_le := Real.abs_sin_le_abs (x := (θ₁ - θ₂) / 2)
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin_le
          linarith
        refine (hexp_lip _ _).trans ?_
        have hdiff_eq : -τ * Real.log (1 + u) - -τ * ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (j + 1) / ((j + 1 : ℕ) : ℝ) =
            -τ * (Real.log (1 + u) - ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) := by ring
        rw [hdiff_eq, abs_mul, abs_neg, abs_of_pos (by linarith)]
        have hu_quarter : u ≤ 1 / 4 := by
          refine hu_le_N.trans ?_
          rw [Real.rpow_neg hN_pos.le, ← one_div]
          have hN12 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
            have h1 : (1000 : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hN14_ge 2
            have h2 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
            linarith
          exact (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by linarith)
        have hsum_reidx : ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (j + 1) / ((j + 1 : ℕ) : ℝ) =
            ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) * u ^ j / (j : ℝ) := by
          refine Finset.sum_bij (fun j _ => j + 1)
            (fun j hj => Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hj; omega⟩)
            (fun _ _ _ _ h => by omega)
            (fun j hj => ⟨j - 1, Finset.mem_range.2 (by have := Finset.mem_Icc.1 hj; omega), by have := (Finset.mem_Icc.1 hj).1; omega⟩)
            (fun _ _ => by simp)
        have htay := hsum_reidx ▸ log_one_add_taylor_err u hu0 hu_quarter k (by omega)
        have hτ_eq : τ = (N : ℝ) ^ r := by
          rw [Real.rpow_def_of_pos hN_pos]
          have : Real.log (N : ℝ) * r = Real.log τ := by simp only [r]; field_simp [hlogN_pos.ne']
          rw [this, Real.exp_log (by linarith)]
        have huk : u ^ (k + 1) ≤ (N : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
          calc u ^ (k + 1) ≤ ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) := pow_le_pow_left₀ hu0 hu_le_N (k + 1)
            _ = (N : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; ring
        calc τ * |Real.log (1 + u) - ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (j + 1) / ((j + 1 : ℕ) : ℝ)|
            ≤ τ * u ^ (k + 1) := mul_le_mul_of_nonneg_left htay (by linarith)
          _ ≤ τ * (2 * u ^ (k + 1)) := by nlinarith [pow_nonneg hu0 (k + 1)]
          _ ≤ (N : ℝ) ^ r * (2 * (N : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2))) := by
              rw [hτ_eq]; gcongr
          _ = 2 * (N : ℝ) ^ (r - ((k + 1 : ℕ) : ℝ) / 2) := by
              rw [show (N : ℝ) ^ r * (2 * (N : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2))) =
                  2 * ((N : ℝ) ^ r * (N : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2))) by ring, ← Real.rpow_add hN_pos, ← sub_eq_add_neg]
          _ ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) ?_) (by norm_num)
              have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
              linarith
      -- Bound the bilinear Weyl sum W(n) using bilinear_weyl_vmvt_bound + H1 + prod_dirKernel_saving_bound
      set W := ∑ x ∈ I_P, ∑ y ∈ I_P, e1 (∑ j : Fin k, α j * ((x * y : ℕ) : ℝ) ^ (j.1 + 1))
      have hW_bound : ‖W‖ ≤ (P : ℝ) ^ 2 * Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2))) := by
        have hs1 : 1 ≤ s := by simp only [s]; nlinarith [hk_ge10]
        have hvm := bilinear_weyl_vmvt_bound s k P hs1 (by omega) hP_ge1 α
        have hJ := hVMVT k P (by omega) hP_ge1
        have hK := prod_dirKernel_saving_bound τ N n k P hτ hN hn_lo hn_hi hlogN_ge hr_ge rfl rfl
        set box := Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 P)
        set J := ((box ×ˢ box).filter (fun xy =>
          ∀ j ∈ Finset.Icc 1 k, ∑ i : Fin s, (xy.1 i) ^ j = ∑ i : Fin s, (xy.2 i) ^ j)).card
        set Sprod := ∏ j : Fin k, ∑ μ ∈ Finset.Icc (-(s * P ^ (j.1 + 1) : ℤ)) (s * P ^ (j.1 + 1)),
            dirKernel (s * P ^ (j.1 + 1)) (α j * (μ : ℝ))
        have hJ_sq : (J : ℝ) ^ 2 ≤ ((C * (k : ℝ)) ^ (C * (k : ℝ) ^ 3)) ^ 2 *
            (P : ℝ) ^ (4 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) + (k : ℝ) ^ 2 / 80000) := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg J) hJ 2
          rw [mul_pow, ← Real.rpow_natCast ((P : ℝ) ^ _), ← Real.rpow_mul hP_pos.le] at h1
          refine h1.trans_eq ?_; congr 2; ring
        have hSprod_nn : 0 ≤ Sprod := Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => dirKernel_nonneg _ _
        have hW4s2 : ‖W‖ ^ (4 * s ^ 2) ≤
            (((C * (k : ℝ)) ^ (C * (k : ℝ) ^ 3)) ^ 2 * (100 * (s : ℝ)) ^ (2 * k)) *
              (P : ℝ) ^ (8 * (s : ℝ) ^ 2 - (k : ℝ) ^ 2 / 80000) := by
          have hP_comb : (P : ℝ) ^ (8 * s ^ 2 - 4 * s) *
              (P : ℝ) ^ (4 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) + (k : ℝ) ^ 2 / 80000) *
              ((P : ℝ) ^ (k * (k + 1)) * (P : ℝ) ^ (-(k : ℝ) ^ 2 / 40000)) =
              (P : ℝ) ^ (8 * (s : ℝ) ^ 2 - (k : ℝ) ^ 2 / 80000) := by
            have hle4s : 4 * s ≤ 8 * s ^ 2 := by
              have h : ∀ m : ℕ, 1 ≤ m → 4 * m ≤ 8 * m ^ 2 := fun m hm => by nlinarith
              exact h s hs1
            rw [← Real.rpow_natCast (P : ℝ) (8 * s ^ 2 - 4 * s), ← Real.rpow_natCast (P : ℝ) (k * (k + 1)),
                ← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]
            congr 1
            rw [Nat.cast_sub hle4s]; push_cast; ring
          calc ‖W‖ ^ (4 * s ^ 2)
              ≤ (P : ℝ) ^ (8 * s ^ 2 - 4 * s) * (J : ℝ) ^ 2 * Sprod := hvm
            _ ≤ (P : ℝ) ^ (8 * s ^ 2 - 4 * s) *
                (((C * (k : ℝ)) ^ (C * (k : ℝ) ^ 3)) ^ 2 * (P : ℝ) ^ (4 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) + (k : ℝ) ^ 2 / 80000)) *
                ((100 * (s : ℝ)) ^ (2 * k) * (P : ℝ) ^ (k * (k + 1)) * (P : ℝ) ^ (-(k : ℝ) ^ 2 / 40000)) := by
                  have h1 := mul_le_mul_of_nonneg_left hJ_sq (by positivity : (0 : ℝ) ≤ (P : ℝ) ^ (8 * s ^ 2 - 4 * s))
                  exact mul_le_mul h1 hK hSprod_nn (by positivity)
            _ = (((C * (k : ℝ)) ^ (C * (k : ℝ) ^ 3)) ^ 2 * (100 * (s : ℝ)) ^ (2 * k)) *
                ((P : ℝ) ^ (8 * s ^ 2 - 4 * s) *
                  (P : ℝ) ^ (4 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) + (k : ℝ) ^ 2 / 80000) *
                  ((P : ℝ) ^ (k * (k + 1)) * (P : ℝ) ^ (-(k : ℝ) ^ 2 / 40000))) := by ring
            _ = (((C * (k : ℝ)) ^ (C * (k : ℝ) ^ 3)) ^ 2 * (100 * (s : ℝ)) ^ (2 * k)) *
                (P : ℝ) ^ (8 * (s : ℝ) ^ 2 - (k : ℝ) ^ 2 / 80000) := by rw [hP_comb]
        -- Take (4 s^2)-th root by showing RHS ≤ ((P^2) * exp(-c * log N / r^2))^(4 s^2)
        have h4s2_pos : 0 < 4 * s ^ 2 := by simp only [s]; positivity
        have h4s2_eq : ((4 * s ^ 2 : ℕ) : ℝ) = 676 * (k : ℝ) ^ 4 := by simp only [s]; push_cast; ring
        suffices hpow : ‖W‖ ^ (4 * s ^ 2) ≤ ((P : ℝ) ^ 2 * Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2)))) ^ (4 * s ^ 2) by
          exact le_of_pow_le_pow_left₀ h4s2_pos.ne' (by positivity) hpow
        refine hW4s2.trans ?_
        conv_rhs => rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
        -- Factor out P^(8 s^2)
        have hP8 : (P : ℝ) ^ (8 * (s : ℝ) ^ 2 - (k : ℝ) ^ 2 / 80000) =
            (P : ℝ) ^ (2 * (4 * s ^ 2)) * (P : ℝ) ^ (-((k : ℝ) ^ 2 / 80000)) := by
          rw [← Real.rpow_natCast (P : ℝ) (2 * (4 * s ^ 2)), ← Real.rpow_add hP_pos]
          congr 1; push_cast; ring
        rw [hP8, mul_comm ((P : ℝ) ^ (2 * (4 * s ^ 2))), ← mul_assoc, mul_comm _ ((P : ℝ) ^ (2 * (4 * s ^ 2))), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        -- Need: (((C*k)^(C*k^3))^2 * (100*s)^(2*k)) * P^(-k^2/80000) ≤ exp(-(4*s^2) * c * log N / r^2)
        -- Compare logs!
        have hlhs_pos : 0 < (((C * (k : ℝ)) ^ (C * (k : ℝ) ^ 3)) ^ 2 * (100 * (s : ℝ)) ^ (2 * k)) * (P : ℝ) ^ (-((k : ℝ) ^ 2 / 80000)) := by
          have hs_pos : (0 : ℝ) < (s : ℝ) := by simp only [s]; positivity
          positivity
        rw [← mul_assoc, ← Real.log_le_iff_le_exp hlhs_pos]
        have hlog_lhs : Real.log ((((C * (k : ℝ)) ^ (C * (k : ℝ) ^ 3)) ^ 2 * (100 * (s : ℝ)) ^ (2 * k)) * (P : ℝ) ^ (-((k : ℝ) ^ 2 / 80000))) =
            2 * (C * (k : ℝ) ^ 3) * Real.log (C * (k : ℝ)) + (2 * (k : ℝ)) * Real.log (100 * (s : ℝ)) -
              ((k : ℝ) ^ 2 / 80000) * Real.log (P : ℝ) := by
          have hs_pos : (0 : ℝ) < (s : ℝ) := by simp only [s]; positivity
          rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity),
              Real.log_pow, Real.log_rpow (by positivity), Real.log_pow, Real.log_rpow hP_pos]
          push_cast; ring
        rw [hlog_lhs, h4s2_eq]
        -- Bound the two positive log terms by 576 * k^4 * (C * (C + 1) + 20)
        have hlogCk : Real.log (C * (k : ℝ)) ≤ C + (k : ℝ) := by
          rw [Real.log_mul (by linarith) (by positivity)]
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < C), Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ))]
        have hlog100s : Real.log (100 * (s : ℝ)) ≤ 2 * (k : ℝ) + 10 := by
          have h100s : 100 * (s : ℝ) = 1300 * (k : ℝ) ^ 2 := by simp only [s]; push_cast; ring
          rw [h100s, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          have h1300 : Real.log 1300 ≤ 10 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have : (2.7 : ℝ) ≤ Real.exp 1 := by
              have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
              norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
            have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
            rw [h10]; calc (1300 : ℝ) ≤ (2.7 : ℝ) ^ 10 := by norm_num
              _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) this 10
          have hlk := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ))
          push_cast; linarith
        have hpos_terms : 2 * (C * (k : ℝ) ^ 3) * Real.log (C * (k : ℝ)) + (2 * (k : ℝ)) * Real.log (100 * (s : ℝ)) ≤
            676 * (k : ℝ) ^ 4 * (C * (C + 1) + 20) := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          have h1 : 2 * (C * (k : ℝ) ^ 3) * Real.log (C * (k : ℝ)) ≤ 2 * C * (k : ℝ) ^ 4 * (C + 1) := by
            have hCk : Real.log (C * (k : ℝ)) ≤ (k : ℝ) * (C + 1) := by nlinarith
            calc 2 * (C * (k : ℝ) ^ 3) * Real.log (C * (k : ℝ))
                ≤ 2 * (C * (k : ℝ) ^ 3) * ((k : ℝ) * (C + 1)) := mul_le_mul_of_nonneg_left hCk (by positivity)
              _ = 2 * C * (k : ℝ) ^ 4 * (C + 1) := by ring
          have h2 : (2 * (k : ℝ)) * Real.log (100 * (s : ℝ)) ≤ 24 * (k : ℝ) ^ 4 := by
            have h100 : Real.log (100 * (s : ℝ)) ≤ 12 * (k : ℝ) := by linarith [hlog100s, hk1]
            have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [hk1]
            have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by nlinarith [hk2_ge1, sq_nonneg (k : ℝ)]
            calc (2 * (k : ℝ)) * Real.log (100 * (s : ℝ))
                ≤ (2 * (k : ℝ)) * (12 * (k : ℝ)) := mul_le_mul_of_nonneg_left h100 (by positivity)
              _ = 24 * (k : ℝ) ^ 2 := by ring
              _ ≤ 24 * (k : ℝ) ^ 4 := by linarith
          have hk4_nn : (0 : ℝ) ≤ (k : ℝ) ^ 4 := by positivity
          have hCC : (0 : ℝ) ≤ C * (C + 1) := by positivity
          nlinarith
        -- Lower bound (k^2 / 80000) * log P using log P ≥ (1/8) * log N
        have hlogP_ge : (1 / 8 : ℝ) * Real.log (N : ℝ) ≤ Real.log (P : ℝ) := by
          have h1 := Real.log_le_log (by positivity) hP_ge_N18
          rwa [Real.log_rpow hN_pos] at h1
        have hneg_term : (k : ℝ) ^ 2 / 640000 * Real.log (N : ℝ) ≤ ((k : ℝ) ^ 2 / 80000) * Real.log (P : ℝ) := by
          nlinarith [sq_nonneg (k : ℝ)]
        -- Compare with 676 * k^4 * (C*(C+1) + 20) + 676 * k^4 * c * log N / r^2
        have hK_ge : 10 ^ 11 * (C * (C + 1) + 20) ≤ K₀ := le_max_right _ _
        have hC_term : 676 * (k : ℝ) ^ 4 * (C * (C + 1) + 20) ≤ 676 * (k : ℝ) ^ 4 * (c * (Real.log (N : ℝ) / r ^ 2)) := by
          have h1 : C * (C + 1) + 20 ≤ c * (Real.log (N : ℝ) / r ^ 2) := by
            have hc_eq : c = 1 / (10 ^ 11) := rfl
            rw [hc_eq]; nlinarith
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hmain_cmp : 2 * (676 * (k : ℝ) ^ 4 * (c * (Real.log (N : ℝ) / r ^ 2))) ≤ (k : ℝ) ^ 2 / 640000 * Real.log (N : ℝ) := by
          have hc_eq : c = 1 / (10 ^ 11) := rfl
          rw [hc_eq]
          have hk2_le : (k : ℝ) ^ 2 ≤ 49 * r ^ 2 := by nlinarith
          have hdiv : (k : ℝ) ^ 2 / r ^ 2 ≤ 49 := (div_le_iff₀ (by positivity)).2 hk2_le
          have hrew : 2 * (676 * (k : ℝ) ^ 4 * (1 / (10 ^ 11) * (Real.log (N : ℝ) / r ^ 2))) =
              ((k : ℝ) ^ 2 * Real.log (N : ℝ)) * ((1352 / (10 ^ 11)) * ((k : ℝ) ^ 2 / r ^ 2)) := by ring
          rw [hrew]
          have hcoef : (1352 / (10 ^ 11 : ℝ)) * ((k : ℝ) ^ 2 / r ^ 2) ≤ 1 / 640000 :=
            (mul_le_mul_of_nonneg_left hdiv (by norm_num)).trans (by norm_num)
          exact (mul_le_mul_of_nonneg_left hcoef (by positivity : 0 ≤ (k : ℝ) ^ 2 * Real.log (N : ℝ))).trans_eq (by ring)
        calc 2 * (C * (k : ℝ) ^ 3) * Real.log (C * (k : ℝ)) + (2 * (k : ℝ)) * Real.log (100 * (s : ℝ)) -
              ((k : ℝ) ^ 2 / 80000) * Real.log (P : ℝ)
            ≤ 676 * (k : ℝ) ^ 4 * (C * (C + 1) + 20) - (k : ℝ) ^ 2 / 640000 * Real.log (N : ℝ) :=
              sub_le_sub hpos_terms hneg_term
          _ ≤ 676 * (k : ℝ) ^ 4 * (c * (Real.log (N : ℝ) / r ^ 2)) -
              2 * (676 * (k : ℝ) ^ 4 * (c * (Real.log (N : ℝ) / r ^ 2))) :=
              sub_le_sub hC_term hmain_cmp
          _ = 676 * (k : ℝ) ^ 4 * -(c * (Real.log (N : ℝ) / r ^ 2)) := by ring
      -- Combine Taylor error + W bound for fixed n
      have hdiff_sum : ‖(∑ x ∈ I_P, ∑ y ∈ I_P, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))) -
          (n : ℂ) ^ (-Complex.I * (τ : ℂ)) * W‖ ≤ (P : ℝ) ^ 2 * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
        have hrew : (∑ x ∈ I_P, ∑ y ∈ I_P, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))) -
            (n : ℂ) ^ (-Complex.I * (τ : ℂ)) * W =
            ∑ x ∈ I_P, ∑ y ∈ I_P, (((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ)) -
              (n : ℂ) ^ (-Complex.I * (τ : ℂ)) * e1 (∑ j : Fin k, α j * ((x * y : ℕ) : ℝ) ^ (j.1 + 1))) := by
          simp only [W, Finset.mul_sum, Finset.sum_sub_distrib]
        rw [hrew]
        calc _ ≤ ∑ x ∈ I_P, ∑ y ∈ I_P, ‖((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ)) -
              (n : ℂ) ^ (-Complex.I * (τ : ℂ)) * e1 (∑ j : Fin k, α j * ((x * y : ℕ) : ℝ) ^ (j.1 + 1))‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
          _ ≤ ∑ _x ∈ I_P, ∑ _y ∈ I_P, (2 * (N : ℝ) ^ (-(1 / 2 : ℝ))) :=
              Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hterm_diff x hx y hy
          _ = (P : ℝ) ^ 2 * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
              simp only [Finset.sum_const, nsmul_eq_mul, hIP_card]; ring
      have htri : ‖∑ x ∈ I_P, ∑ y ∈ I_P, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))‖ ≤
          ‖(n : ℂ) ^ (-Complex.I * (τ : ℂ)) * W‖ +
          ‖(∑ x ∈ I_P, ∑ y ∈ I_P, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))) -
            (n : ℂ) ^ (-Complex.I * (τ : ℂ)) * W‖ := by
        have := norm_add_le ((n : ℂ) ^ (-Complex.I * (τ : ℂ)) * W)
          ((∑ x ∈ I_P, ∑ y ∈ I_P, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))) -
            (n : ℂ) ^ (-Complex.I * (τ : ℂ)) * W)
        simpa using this
      rw [norm_mul, show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          show (-Complex.I * (τ : ℂ)).re = 0 by simp, Real.rpow_zero, one_mul] at htri
      calc ‖∑ x ∈ I_P, ∑ y ∈ I_P, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))‖
          ≤ ‖W‖ + ‖(∑ x ∈ I_P, ∑ y ∈ I_P, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))) -
            (n : ℂ) ^ (-Complex.I * (τ : ℂ)) * W‖ := htri
        _ ≤ (P : ℝ) ^ 2 * Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2))) + (P : ℝ) ^ 2 * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ))) :=
            add_le_add hW_bound hdiff_sum
        _ = (P : ℝ) ^ 2 * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) + Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2)))) := by ring
    -- Step 3: Assemble shift error + swapped sum over n ∈ (N, M]
    have hswap : ∑ x ∈ I_P, ∑ y ∈ I_P, ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ)) =
        ∑ n ∈ Finset.Ioc N M, ∑ x ∈ I_P, ∑ y ∈ I_P, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ)) := by
      calc ∑ x ∈ I_P, ∑ y ∈ I_P, ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))
          = ∑ x ∈ I_P, ∑ n ∈ Finset.Ioc N M, ∑ y ∈ I_P, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ n ∈ Finset.Ioc N M, ∑ x ∈ I_P, ∑ y ∈ I_P, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ)) :=
            Finset.sum_comm
    have havg_le : ‖(1 / ((P : ℂ) ^ 2)) * ∑ x ∈ I_P, ∑ y ∈ I_P,
        ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))‖ ≤
        (N : ℝ) * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) + Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2)))) := by
      rw [hswap, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
      have hsum : ‖∑ n ∈ Finset.Ioc N M, ∑ x ∈ I_P, ∑ y ∈ I_P, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))‖ ≤
          (N : ℝ) * ((P : ℝ) ^ 2 * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) + Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2))))) := by
        calc _ ≤ ∑ n ∈ Finset.Ioc N M, ‖∑ x ∈ I_P, ∑ y ∈ I_P, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Ioc N M, ((P : ℝ) ^ 2 * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) + Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2))))) :=
              Finset.sum_le_sum hinner
          _ = ((Finset.Ioc N M).card : ℝ) * ((P : ℝ) ^ 2 * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) + Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2))))) := by
              simp [nsmul_eq_mul]
          _ ≤ (N : ℝ) * ((P : ℝ) ^ 2 * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) + Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2))))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [Nat.card_Ioc]; exact_mod_cast (by omega : M - N ≤ N)
      calc 1 / (P : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ioc N M, ∑ x ∈ I_P, ∑ y ∈ I_P, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))‖
          ≤ 1 / (P : ℝ) ^ 2 * ((N : ℝ) * ((P : ℝ) ^ 2 * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) + Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2)))))) := by gcongr
        _ = (N : ℝ) * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) + Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2)))) := by
            field_simp [hP_pos.ne']
    have htri0 : ‖S₀‖ ≤ 2 * (P : ℝ) ^ 2 +
        (N : ℝ) * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) + Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2)))) := by
      have h1 := norm_add_le
        (S₀ - (1 / ((P : ℂ) ^ 2)) * ∑ x ∈ I_P, ∑ y ∈ I_P, ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ)))
        ((1 / ((P : ℂ) ^ 2)) * ∑ x ∈ I_P, ∑ y ∈ I_P, ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ)))
      have h2 : (S₀ - (1 / ((P : ℂ) ^ 2)) * ∑ x ∈ I_P, ∑ y ∈ I_P, ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))) +
          ((1 / ((P : ℂ) ^ 2)) * ∑ x ∈ I_P, ∑ y ∈ I_P, ∑ n ∈ Finset.Ioc N M, ((n + x * y : ℕ) : ℂ) ^ (-Complex.I * (τ : ℂ))) = S₀ := by ring
      rw [h2] at h1; linarith
    -- Absorb 2 * P^2 ≤ 2 * N^(1/2) = 2 * N * N^(-1/2) and N^(-1/2) ≤ exp(-c * log N / r^2)
    have hN12_le_exp : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2))) := by
      rw [Real.rpow_def_of_pos hN_pos]
      refine Real.exp_le_exp.2 ?_
      have hc_le : c / r ^ 2 ≤ 1 / 2 := by
        have hr1 : (1 : ℝ) ≤ r ^ 2 := by nlinarith
        have hc_eq : c = 1 / (10 ^ 11) := rfl
        rw [hc_eq, div_le_iff₀ (by positivity)]; nlinarith
      have : c * (Real.log (N : ℝ) / r ^ 2) = (c / r ^ 2) * Real.log (N : ℝ) := by ring
      nlinarith
    have hP2_le : (P : ℝ) ^ 2 ≤ (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have h1 : (P : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        calc (P : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hP_pos.le hP_le 2
          _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
      have h2 : (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ (1 / 2 : ℝ) := by
        calc (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      linarith
    have hC10 : (10 : ℝ) ≤ C_out := le_max_left _ _
    calc ‖S₀‖ ≤ 2 * ((N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))) +
          (N : ℝ) * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) + Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2)))) := by linarith
      _ = 4 * (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) * Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2))) := by ring
      _ ≤ 4 * (N : ℝ) * Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2))) + (N : ℝ) * Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2))) := by gcongr
      _ = 5 * (N : ℝ) * Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2))) := by ring
      _ ≤ C_out * (N : ℝ) * Real.exp (-(c * (Real.log (N : ℝ) / r ^ 2))) := by gcongr; linarith


end VKHelpers

namespace VMVTProof

/-! ### Part 1: Counting Function, DFT on `(Fin N)^k`, Translation/Scaling, Power Mean -/

/-- Number of solutions `(x, y) ∈ A^s × A^s` to `∑ x_i^j = ∑ y_i^j` for `1 ≤ j ≤ k`. -/
noncomputable def Jcount (s k : ℕ) (A : Finset ℕ) : ℕ :=
  let box := Fintype.piFinset (fun _ : Fin s => A)
  ((box ×ˢ box).filter (fun xy =>
    ∀ j ∈ Finset.Icc 1 k, ∑ i : Fin s, (xy.1 i) ^ j = ∑ i : Fin s, (xy.2 i) ^ j)).card

/-- Discrete Fourier exponential sum on `(Fin N)^k`. -/
noncomputable def dftSum (k N : ℕ) (A : Finset ℕ) (a : Fin k → Fin N) : ℂ :=
  ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
    (∑ j : Fin k, ((a j : ℕ) : ℂ) * ((x ^ (j.1 + 1) : ℕ) : ℂ)) / (N : ℂ))

/-- 1D discrete orthogonality on `Fin N`: for `|v| < N`, `∑_{a : Fin N} e(a v / N) = N * [v = 0]`. -/
lemma dft_orthog_1d (N : ℕ) (hN : 1 ≤ N) (v : ℤ) (hv : |v| < (N : ℤ)) :
    (∑ a : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) : ℂ) * (v : ℂ) / (N : ℂ))) =
      if v = 0 then (N : ℂ) else 0 := by
  split_ifs with h0
  · subst h0; simp [Finset.sum_const, Fintype.card_fin]
  · set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) / (N : ℂ))
    have hsum : (∑ a : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) : ℂ) * (v : ℂ) / (N : ℂ))) =
        ∑ a ∈ Finset.range N, ω ^ a := by
      rw [Fin.sum_univ_eq_sum_range (fun a => Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (v : ℂ) / (N : ℂ)))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hsum]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
      have hEq : (v : ℂ) = (m : ℂ) * (N : ℂ) := by
        have h1' : (2 * (Real.pi : ℂ) * Complex.I) * ((v : ℂ) / (N : ℂ)) =
            (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by
          have : 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) / (N : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I * ((v : ℂ) / (N : ℂ)) := by ring
          rw [← this, hm]; ring
        have h2' := mul_left_cancel₀ h2piI_ne h1'
        exact (div_eq_iff hN_ne).1 h2'
      have hv_eq : v = m * (N : ℤ) := by exact_mod_cast hEq
      have hm_ne : m ≠ 0 := by intro hm0; subst hm0; simp at hv_eq; exact h0 hv_eq
      have h1 : (N : ℤ) ≤ |m * (N : ℤ)| := by
        rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (N : ℤ))]
        have : 1 ≤ |m| := Int.one_le_abs hm_ne
        nlinarith
      rw [← hv_eq] at h1; omega
    have hωN : ω ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have h1 : (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) / (N : ℂ)) =
          (v : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by field_simp [hN_ne]
      rw [h1, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ω N
    rw [hωN, sub_self] at hgeom
    exact (mul_eq_zero.1 hgeom).resolve_right (sub_ne_zero.2 hω_ne)

/-- `k`-dimensional discrete orthogonality on `(Fin N)^k`. -/
lemma dft_orthog_kd (k N : ℕ) (hN : 1 ≤ N) (v : Fin k → ℤ) (hv : ∀ j, |v j| < (N : ℤ)) :
    (∑ a : Fin k → Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin k, ((a j : ℕ) : ℂ) * (v j : ℂ)) / (N : ℂ))) =
      if ∀ j : Fin k, v j = 0 then ((N : ℂ) ^ k) else 0 := by
  have hprod : ∀ a : Fin k → Fin N,
      Complex.exp (2 * Real.pi * Complex.I * (∑ j : Fin k, ((a j : ℕ) : ℂ) * (v j : ℂ)) / (N : ℂ)) =
      ∏ j : Fin k, Complex.exp (2 * Real.pi * Complex.I * ((a j : ℕ) : ℂ) * (v j : ℂ) / (N : ℂ)) := by
    intro a
    rw [← Complex.exp_sum, Finset.mul_sum, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hprod]
  rw [(Fintype.prod_sum (fun j (a : Fin N) => Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) : ℂ) * (v j : ℂ) / (N : ℂ)))).symm]
  have h1 : (∏ j : Fin k, ∑ a : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) : ℂ) * (v j : ℂ) / (N : ℂ))) =
      ∏ j : Fin k, (if v j = 0 then (N : ℂ) else 0) :=
    Finset.prod_congr rfl fun j _ => dft_orthog_1d N hN (v j) (hv j)
  rw [h1]
  split_ifs with hall
  · simp [hall, Finset.prod_const, Fintype.card_fin]
  · push Not at hall
    rcases hall with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)

/-- DFT representation of `Jcount s k A`. -/
lemma Jcount_eq_dft (s k P N : ℕ) (A : Finset ℕ) (hA : ∀ x ∈ A, x ≤ P)
    (hN : 2 * s * P ^ k + 1 ≤ N) :
    (Jcount s k A : ℝ) = (1 / (N : ℝ) ^ k) * ∑ a : Fin k → Fin N, ‖dftSum k N A a‖ ^ (2 * s) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set box := Fintype.piFinset (fun _ : Fin s => A)
  -- Express ‖dftSum k N A a‖^(2s) = (dftSum)^s * conj(dftSum)^s as a double sum over box ×ˢ box
  have hexpand : ∀ a : Fin k → Fin N,
      ((‖dftSum k N A a‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ xy ∈ box ×ˢ box, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin k, ((a j : ℕ) : ℂ) *
          (((∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) : ℕ) : ℤ) - ((∑ i : Fin s, (xy.2 i) ^ (j.1 + 1) : ℕ) : ℤ) : ℤ)) / (N : ℂ)) := by
    intro a
    have hnorm2 : ((‖dftSum k N A a‖ ^ (2 * s) : ℝ) : ℂ) =
        (dftSum k N A a) ^ s * (starRingEnd ℂ (dftSum k N A a)) ^ s := by
      rw [pow_mul, Complex.ofReal_pow, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hnorm2]
    have hpow : (dftSum k N A a) ^ s =
        ∑ x ∈ box, Complex.exp (2 * Real.pi * Complex.I *
          (∑ j : Fin k, ((a j : ℕ) : ℂ) * ((∑ i : Fin s, (x i) ^ (j.1 + 1) : ℕ) : ℂ)) / (N : ℂ)) := by
      unfold dftSum
      have h1 : (∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I * (∑ j : Fin k, ((a j : ℕ) : ℂ) * ((x ^ (j.1 + 1) : ℕ) : ℂ)) / (N : ℂ))) ^ s =
          ∏ _i : Fin s, ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I * (∑ j : Fin k, ((a j : ℕ) : ℂ) * ((x ^ (j.1 + 1) : ℕ) : ℂ)) / (N : ℂ)) := by
        simp [Finset.prod_const]
      rw [h1, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Complex.exp_sum]
      congr 1
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]
      congr 2; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]; congr 1; push_cast; rfl
    have hpow_conj : (starRingEnd ℂ (dftSum k N A a)) ^ s =
        ∑ y ∈ box, Complex.exp (-(2 * Real.pi * Complex.I *
          (∑ j : Fin k, ((a j : ℕ) : ℂ) * ((∑ i : Fin s, (y i) ^ (j.1 + 1) : ℕ) : ℂ)) / (N : ℂ))) := by
      rw [← map_pow, hpow, map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_sum, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast]
      ring
    rw [hpow, hpow_conj, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [← Complex.exp_add]
    congr 1
    rw [← sub_eq_add_neg, ← sub_div, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 2; refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  have hsumC : ((∑ a : Fin k → Fin N, ‖dftSum k N A a‖ ^ (2 * s) : ℝ) : ℂ) =
      (N : ℂ) ^ k * (Jcount s k A : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hinner : ∀ xy ∈ box ×ˢ box,
        (∑ a : Fin k → Fin N, Complex.exp (2 * Real.pi * Complex.I *
          (∑ j : Fin k, ((a j : ℕ) : ℂ) *
            (((∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) : ℕ) : ℤ) - ((∑ i : Fin s, (xy.2 i) ^ (j.1 + 1) : ℕ) : ℤ) : ℤ)) / (N : ℂ))) =
        if (∀ j ∈ Finset.Icc 1 k, ∑ i : Fin s, (xy.1 i) ^ j = ∑ i : Fin s, (xy.2 i) ^ j) then (N : ℂ) ^ k else 0 := by
      intro xy hxy
      have hxy1 : xy.1 ∈ box := (Finset.mem_product.1 hxy).1
      have hxy2 : xy.2 ∈ box := (Finset.mem_product.1 hxy).2
      let v : Fin k → ℤ := fun j =>
        ((∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) : ℕ) : ℤ) - ((∑ i : Fin s, (xy.2 i) ^ (j.1 + 1) : ℕ) : ℤ)
      have hv : ∀ j : Fin k, |v j| < (N : ℤ) := fun j => by
        have hbd : ∀ z ∈ box, ∑ i : Fin s, (z i) ^ (j.1 + 1) ≤ s * P ^ k := fun z hz => by
          have hz' := Fintype.mem_piFinset.1 hz
          calc ∑ i : Fin s, (z i) ^ (j.1 + 1)
              ≤ ∑ _i : Fin s, P ^ k := Finset.sum_le_sum fun i _ => by
                have hzi : z i ≤ P := hA (z i) (hz' i)
                by_cases hP0 : P = 0
                · subst hP0; have : z i = 0 := by omega
                  rw [this, zero_pow (by omega)]; exact Nat.zero_le _
                · calc (z i) ^ (j.1 + 1) ≤ P ^ (j.1 + 1) := Nat.pow_le_pow_left hzi _
                    _ ≤ P ^ k := Nat.pow_le_pow_right (by omega) (by omega)
            _ = s * P ^ k := by simp
        have h1Z : ((∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) : ℕ) : ℤ) ≤ ((s * P ^ k : ℕ) : ℤ) := by exact_mod_cast hbd xy.1 hxy1
        have h2Z : ((∑ i : Fin s, (xy.2 i) ^ (j.1 + 1) : ℕ) : ℤ) ≤ ((s * P ^ k : ℕ) : ℤ) := by exact_mod_cast hbd xy.2 hxy2
        have hN' : 2 * (s * P ^ k) + 1 ≤ N := by linarith
        have hNZ : 2 * ((s * P ^ k : ℕ) : ℤ) + 1 ≤ (N : ℤ) := by exact_mod_cast hN'
        simp only [v]
        rw [abs_lt]; constructor <;> linarith
      rw [dft_orthog_kd k N hN1 v hv]
      have hiff : (∀ j : Fin k, v j = 0) ↔
          (∀ j ∈ Finset.Icc 1 k, ∑ i : Fin s, (xy.1 i) ^ j = ∑ i : Fin s, (xy.2 i) ^ j) := by
        constructor
        · intro h j hj
          have hj' := Finset.mem_Icc.1 hj
          have h0 := h ⟨j - 1, by omega⟩
          simp only [v, sub_eq_zero, Nat.sub_add_cancel hj'.1] at h0
          exact_mod_cast h0
        · intro h j
          simp only [v, sub_eq_zero]
          exact_mod_cast h (j.1 + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      by_cases hc : ∀ j : Fin k, v j = 0
      · rw [if_pos hc, if_pos (hiff.1 hc)]
      · rw [if_neg hc, if_neg (mt hiff.2 hc)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    simp only [Jcount]; ring
  have hsumR : (∑ a : Fin k → Fin N, ‖dftSum k N A a‖ ^ (2 * s)) = (N : ℝ) ^ k * (Jcount s k A : ℝ) := by
    have hre := congrArg Complex.re hsumC
    have hre_rhs : ((N : ℂ) ^ k * (Jcount s k A : ℂ)).re = (N : ℝ) ^ k * (Jcount s k A : ℝ) := by
      have : ((N : ℂ) ^ k * (Jcount s k A : ℂ)) = ((((N : ℝ) ^ k * (Jcount s k A : ℝ)) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [Complex.ofReal_re, hre_rhs] at hre
    exact hre
  rw [hsumR]; field_simp [hN_pos.ne']

/-- Finite power-mean inequality for complex sums: `‖∑_{r ∈ S} z r‖^m ≤ |S|^(m - 1) ∑_{r ∈ S} ‖z r‖^m`. -/
lemma norm_sum_pow_le {ι : Type*} (S : Finset ι) (z : ι → ℂ) (m : ℕ) (hm : 1 ≤ m) :
    ‖∑ r ∈ S, z r‖ ^ m ≤ (S.card : ℝ) ^ (m - 1) * ∑ r ∈ S, ‖z r‖ ^ m := by
  by_cases hS : S.Nonempty
  · have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
    have hconv := (convexOn_pow m).map_sum_le (t := S) (w := fun _ => (1 : ℝ) / (S.card : ℝ))
      (p := fun r => ‖z r‖) (fun _ _ => by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, hcard.ne'])
      (fun _ _ => norm_nonneg _)
    simp only [smul_eq_mul] at hconv
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow] at hconv
    have htri : ‖∑ r ∈ S, z r‖ ^ m ≤ (∑ r ∈ S, ‖z r‖) ^ m :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) m
    have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ (S.card : ℝ) ^ m)
    have h1 : (S.card : ℝ) ^ m * ((1 / (S.card : ℝ)) ^ m * (∑ r ∈ S, ‖z r‖) ^ m) = (∑ r ∈ S, ‖z r‖) ^ m := by
      rw [one_div_pow]; field_simp [hcard.ne']
    have h2 : (S.card : ℝ) ^ m * (1 / (S.card : ℝ) * ∑ r ∈ S, ‖z r‖ ^ m) =
        (S.card : ℝ) ^ (m - 1) * ∑ r ∈ S, ‖z r‖ ^ m := by
      have hm1 : (S.card : ℝ) ^ m = (S.card : ℝ) ^ (m - 1) * (S.card : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [hm1]; field_simp [hcard.ne']
    rw [h1, h2] at hmul
    exact htri.trans hmul
  · rw [Finset.not_nonempty_iff_eq_empty.1 hS]
    simp [zero_pow (by omega : m ≠ 0)]

/-- Translation + scaling invariance of `Jcount`: if all `x ∈ A ⊆ [1, P]` satisfy `x % p = b`,
then `Jcount s k A ≤ Jcount s k (Icc 1 (P / p + 1))`. -/
lemma Jcount_mod_le (s k P p b : ℕ) (hp : 1 ≤ p) (A : Finset ℕ)
    (hA_le : ∀ x ∈ A, x ≤ P) (hA_mod : ∀ x ∈ A, x % p = b) :
    Jcount s k A ≤ Jcount s k (Finset.Icc 1 (P / p + 1)) := by
  set boxA := Fintype.piFinset (fun _ : Fin s => A)
  set boxQ := Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 (P / p + 1))
  let f : (Fin s → ℕ) × (Fin s → ℕ) → (Fin s → ℕ) × (Fin s → ℕ) :=
    fun xy => (fun i => xy.1 i / p + 1, fun i => xy.2 i / p + 1)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro xy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, boxA, boxQ, Fintype.mem_piFinset] at hxy ⊢
    rcases hxy with ⟨⟨h1, h2⟩, heq⟩
    refine ⟨⟨fun i => Finset.mem_Icc.2 ⟨Nat.succ_pos _, Nat.add_le_add_right (Nat.div_le_div_right (hA_le _ (h1 i))) 1⟩,
             fun i => Finset.mem_Icc.2 ⟨Nat.succ_pos _, Nat.add_le_add_right (Nat.div_le_div_right (hA_le _ (h2 i))) 1⟩⟩, ?_⟩
    -- First show ∑ (x_i / p)^j = ∑ (y_i / p)^j for all 0 ≤ j ≤ k by strong induction
    have hdiv : ∀ j : ℕ, j ≤ k → ∑ i : Fin s, (xy.1 i / p) ^ j = ∑ i : Fin s, (xy.2 i / p) ^ j := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hjk
        by_cases hj0 : j = 0
        · subst hj0; simp
        · have hx_eq : ∀ i : Fin s, xy.1 i = b + p * (xy.1 i / p) := fun i => by
            have := Nat.mod_add_div (xy.1 i) p; rw [hA_mod _ (h1 i)] at this; linarith
          have hy_eq : ∀ i : Fin s, xy.2 i = b + p * (xy.2 i / p) := fun i => by
            have := Nat.mod_add_div (xy.2 i) p; rw [hA_mod _ (h2 i)] at this; linarith
          have hbin : ∀ (z : Fin s → ℕ), (∀ i, z i = b + p * (z i / p)) →
              ∑ i : Fin s, (z i) ^ j =
              (∑ r ∈ Finset.range j, (j.choose r) * b ^ (j - r) * p ^ r * ∑ i : Fin s, (z i / p) ^ r) +
              p ^ j * ∑ i : Fin s, (z i / p) ^ j := by
            intro z hz
            have h1' : ∑ i : Fin s, (z i) ^ j =
                ∑ i : Fin s, ∑ r ∈ Finset.range (j + 1), (p * (z i / p)) ^ r * b ^ (j - r) * j.choose r := by
              refine Finset.sum_congr rfl fun i _ => ?_
              conv_lhs => rw [hz i, add_comm, add_pow]
              simp only [Nat.cast_id]
            rw [h1', Finset.sum_comm, Finset.sum_range_succ]
            congr 1
            · refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_pow]; ring
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_pow, Nat.sub_self, pow_zero, Nat.choose_self]; ring
          have hEj := heq j (Finset.mem_Icc.2 ⟨by omega, hjk⟩)
          rw [hbin xy.1 hx_eq, hbin xy.2 hy_eq] at hEj
          have hlower : ∑ r ∈ Finset.range j, (j.choose r) * b ^ (j - r) * p ^ r * ∑ i : Fin s, (xy.1 i / p) ^ r =
              ∑ r ∈ Finset.range j, (j.choose r) * b ^ (j - r) * p ^ r * ∑ i : Fin s, (xy.2 i / p) ^ r :=
            Finset.sum_congr rfl fun r hr => by
              have hlt : r < j := Finset.mem_range.1 hr
              rw [ih r hlt (by omega)]
          rw [hlower] at hEj
          exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < p) j) (Nat.add_left_cancel hEj)
    -- Now shift by +1: ∑ (x_i / p + 1)^j = ∑ (y_i / p + 1)^j
    intro j hj
    have hj' := Finset.mem_Icc.1 hj
    have hshift : ∀ z : Fin s → ℕ, ∑ i : Fin s, (z i / p + 1) ^ j =
        ∑ r ∈ Finset.range (j + 1), (j.choose r) * ∑ i : Fin s, (z i / p) ^ r := by
      intro z
      simp_rw [add_pow, one_pow, mul_one, Nat.cast_id]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hshift xy.1, hshift xy.2]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    rw [hdiv r (by omega)]
  · intro xy₁ hxy₁ xy₂ hxy₂ hfeq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, boxA, Fintype.mem_piFinset] at hxy₁ hxy₂
    simp only [f, Prod.mk.injEq] at hfeq
    ext i
    · have hd : xy₁.1 i / p = xy₂.1 i / p := by
        have := congrFun hfeq.1 i; omega
      have hm1 := hA_mod _ (hxy₁.1.1 i)
      have hm2 := hA_mod _ (hxy₂.1.1 i)
      have h1 := Nat.div_add_mod (xy₁.1 i) p
      have h2 := Nat.div_add_mod (xy₂.1 i) p
      rw [← h1, ← h2, hd, hm1, hm2]
    · have hd : xy₁.2 i / p = xy₂.2 i / p := by
        have := congrFun hfeq.2 i; omega
      have hm1 := hA_mod _ (hxy₁.1.2 i)
      have hm2 := hA_mod _ (hxy₂.1.2 i)
      have h1 := Nat.div_add_mod (xy₁.2 i) p
      have h2 := Nat.div_add_mod (xy₂.2 i) p
      rw [← h1, ← h2, hd, hm1, hm2]

/-! ### Part 2: Newton's Identities & Vandermonde `p`-adic Hensel Lifting -/

/-- Reversed polynomial `R(u) = ∏ (1 - u_i X)` determines the monic polynomial `P(u) = ∏ (X - u_i)`. -/
lemma coeff_prod_X_sub_eq_coeff_prod_one_sub {R : Type*} [CommRing R] {ι : Type*} (S : Finset ι) (u : ι → R) :
    ∀ m ≤ S.card,
      (∏ i ∈ S, (Polynomial.X - Polynomial.C (u i))).coeff (S.card - m) =
      (∏ i ∈ S, (1 - Polynomial.C (u i) * Polynomial.X)).coeff m := by
  induction S using Finset.induction_on with
  | empty =>
    intro m hm
    simp only [Finset.card_empty] at hm
    have hm0 : m = 0 := by omega
    subst hm0; simp
  | @insert a S ha ih =>
    intro m hm
    rw [Finset.card_insert_of_notMem ha] at hm
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
    set P := ∏ i ∈ S, (Polynomial.X - Polynomial.C (u i))
    set Q := ∏ i ∈ S, (1 - Polynomial.C (u i) * Polynomial.X)
    have hP_deg : P.natDegree ≤ S.card := by
      refine (Polynomial.natDegree_prod_le S (fun i => Polynomial.X - Polynomial.C (u i))).trans ?_
      refine (Finset.sum_le_sum (s := S) (f := fun i => (Polynomial.X - Polynomial.C (u i)).natDegree) (g := fun _ => 1) fun _ _ =>
        (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _))).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_one])
    have hQ_deg : Q.natDegree ≤ S.card := by
      refine (Polynomial.natDegree_prod_le S (fun i => 1 - Polynomial.C (u i) * Polynomial.X)).trans ?_
      refine (Finset.sum_le_sum (s := S) (f := fun i => (1 - Polynomial.C (u i) * Polynomial.X).natDegree) (g := fun _ => 1) fun _ _ =>
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by rw [Polynomial.natDegree_one]; exact Nat.zero_le _)
          ((Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)))).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_one])
    have hLHS : ((Polynomial.X - Polynomial.C (u a)) * P).coeff (S.card + 1 - m) =
        (if m ≤ S.card then P.coeff (S.card - m) else 0) -
        u a * (if 1 ≤ m then P.coeff (S.card - (m - 1)) else 0) := by
      rw [sub_mul, Polynomial.coeff_sub, show Polynomial.X * P = Polynomial.X ^ 1 * P by simp,
          Polynomial.coeff_X_pow_mul', Polynomial.coeff_C_mul]
      congr 1
      · by_cases hmS : m ≤ S.card
        · rw [if_pos hmS, if_pos (by omega : 1 ≤ S.card + 1 - m)]
          congr 1; omega
        · rw [if_neg hmS, if_neg (by omega : ¬(1 ≤ S.card + 1 - m))]
      · by_cases hm1 : 1 ≤ m
        · rw [if_pos hm1]; congr 2; omega
        · have hm0 : m = 0 := by omega
          subst hm0; rw [if_neg (by omega), mul_zero]
          have : P.coeff (S.card + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [this]
    have hRHS : ((1 - Polynomial.C (u a) * Polynomial.X) * Q).coeff m =
        (if m ≤ S.card then Q.coeff m else 0) -
        u a * (if 1 ≤ m then Q.coeff (m - 1) else 0) := by
      rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          show Polynomial.X * Q = Polynomial.X ^ 1 * Q by simp, Polynomial.coeff_X_pow_mul']
      congr 1
      by_cases hmS : m ≤ S.card
      · rw [if_pos hmS]
      · rw [if_neg hmS]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hLHS, hRHS]
    congr 1
    · by_cases hmS : m ≤ S.card
      · rw [if_pos hmS, if_pos hmS, ih m hmS]
      · rw [if_neg hmS, if_neg hmS]
    · congr 1
      by_cases hm1 : 1 ≤ m
      · rw [if_pos hm1, if_pos hm1, ih (m - 1) (by omega)]
      · rw [if_neg hm1, if_neg hm1]

/-- Newton's identities over `ZMod p` (for prime `p > k`): equal power sums `1 ≤ j ≤ k` imply
equal multisets of elements in `ZMod p`. -/
lemma multiset_eq_of_power_sums_mod_p (k p : ℕ) [Fact p.Prime] (hkp : k < p)
    (u w : Fin k → ZMod p)
    (hpow : ∀ j ∈ Finset.Icc 1 k, ∑ i : Fin k, (u i) ^ j = ∑ i : Fin k, (w i) ^ j) :
    Finset.univ.val.map u = Finset.univ.val.map w := by
  let R : (Fin k → ZMod p) → Polynomial (ZMod p) := fun v => ∏ i : Fin k, (1 - Polynomial.C (v i) * Polynomial.X)
  -- Newton identity: for 1 ≤ m ≤ k, m * (R v).coeff m = - ∑_{j=0}^{m-1} (R v).coeff (m - 1 - j) * ∑_i (v i)^(j+1)
  have hnewton : ∀ (v : Fin k → ZMod p) (m : ℕ), 1 ≤ m → m ≤ k →
      (m : ZMod p) * (R v).coeff m =
        - ∑ j ∈ Finset.range m, (R v).coeff (m - 1 - j) * (∑ i : Fin k, (v i) ^ (j + 1)) := by
    intro v m hm1 hmk
    let Q : Fin k → Polynomial (ZMod p) := fun i => ∏ r ∈ Finset.univ.erase i, (1 - Polynomial.C (v r) * Polynomial.X)
    have hR_eq : ∀ i : Fin k, (1 - Polynomial.C (v i) * Polynomial.X) * Q i = R v := fun i =>
      Finset.mul_prod_erase Finset.univ (fun r => 1 - Polynomial.C (v r) * Polynomial.X) (Finset.mem_univ i)
    have hderiv : (R v).derivative = ∑ i : Fin k, (-Polynomial.C (v i)) * Q i := by
      have hprod_deriv : ∀ (S : Finset (Fin k)) (g : Fin k → Polynomial (ZMod p)),
          (∏ i ∈ S, g i).derivative = ∑ i ∈ S, (g i).derivative * ∏ r ∈ S.erase i, g r := by
        intro S g
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
              Finset.erase_insert ha, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]; ring
      dsimp only [R]
      rw [hprod_deriv]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd : (1 - Polynomial.C (v i) * Polynomial.X).derivative = -Polynomial.C (v i) := by
        simp [Polynomial.derivative_sub, Polynomial.derivative_mul]
      rw [hd]
    have hgeom : ∀ i : Fin k,
        R v * (- ∑ j ∈ Finset.range k, Polynomial.C ((v i) ^ (j + 1)) * Polynomial.X ^ j) =
        (-Polynomial.C (v i)) * Q i + Polynomial.X ^ k * (Polynomial.C ((v i) ^ (k + 1)) * Q i) := by
      intro i
      have h1 : (1 - Polynomial.C (v i) * Polynomial.X) *
          (∑ j ∈ Finset.range k, (Polynomial.C (v i) * Polynomial.X) ^ j) =
          1 - (Polynomial.C (v i) * Polynomial.X) ^ k := by
        have := mul_geom_sum (Polynomial.C (v i) * Polynomial.X) k
        -- (x - 1) * ∑ x^j = x^k - 1 ⇒ (1 - x) * ∑ x^j = 1 - x^k
        calc (1 - Polynomial.C (v i) * Polynomial.X) * (∑ j ∈ Finset.range k, (Polynomial.C (v i) * Polynomial.X) ^ j)
            = -((Polynomial.C (v i) * Polynomial.X - 1) * ∑ j ∈ Finset.range k, (Polynomial.C (v i) * Polynomial.X) ^ j) := by ring
          _ = -((Polynomial.C (v i) * Polynomial.X) ^ k - 1) := by rw [this]
          _ = 1 - (Polynomial.C (v i) * Polynomial.X) ^ k := by ring
      have h2 : ∑ j ∈ Finset.range k, Polynomial.C ((v i) ^ (j + 1)) * Polynomial.X ^ j =
          Polynomial.C (v i) * ∑ j ∈ Finset.range k, (Polynomial.C (v i) * Polynomial.X) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, pow_succ']
      rw [h2, ← hR_eq i]
      calc (1 - Polynomial.C (v i) * Polynomial.X) * Q i *
              (-(Polynomial.C (v i) * ∑ j ∈ Finset.range k, (Polynomial.C (v i) * Polynomial.X) ^ j))
          = (-Polynomial.C (v i) * Q i) *
              ((1 - Polynomial.C (v i) * Polynomial.X) * ∑ j ∈ Finset.range k, (Polynomial.C (v i) * Polynomial.X) ^ j) := by ring
        _ = (-Polynomial.C (v i) * Q i) * (1 - (Polynomial.C (v i) * Polynomial.X) ^ k) := by rw [h1]
        _ = (-Polynomial.C (v i)) * Q i + Polynomial.X ^ k * (Polynomial.C ((v i) ^ (k + 1)) * Q i) := by
            rw [mul_pow, ← Polynomial.C_pow, pow_succ', Polynomial.C_mul]; ring
    have hpoly : R v * (- ∑ j ∈ Finset.range k, Polynomial.C (∑ i : Fin k, (v i) ^ (j + 1)) * Polynomial.X ^ j) =
        (R v).derivative + Polynomial.X ^ k * (∑ i : Fin k, Polynomial.C ((v i) ^ (k + 1)) * Q i) := by
      have hL : R v * (- ∑ j ∈ Finset.range k, Polynomial.C (∑ i : Fin k, (v i) ^ (j + 1)) * Polynomial.X ^ j) =
          ∑ i : Fin k, R v * (- ∑ j ∈ Finset.range k, Polynomial.C ((v i) ^ (j + 1)) * Polynomial.X ^ j) := by
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_neg_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum, Finset.sum_mul]
      rw [hL, Finset.sum_congr rfl fun i _ => hgeom i, Finset.sum_add_distrib, ← hderiv, ← Finset.mul_sum]
    have hcoeff := congrArg (fun f => f.coeff (m - 1)) hpoly
    -- RHS coeff at m - 1 < k is m * (R v).coeff m
    have hrhs : ((R v).derivative + Polynomial.X ^ k * ∑ i : Fin k, Polynomial.C ((v i) ^ (k + 1)) * Q i).coeff (m - 1) =
        (m : ZMod p) * (R v).coeff m := by
      rw [Polynomial.coeff_add, Polynomial.coeff_derivative, Polynomial.coeff_X_pow_mul',
          if_neg (by omega : ¬(k ≤ m - 1)), add_zero, Nat.sub_add_cancel hm1, mul_comm]
      have hcast : ((m - 1 : ℕ) : ZMod p) + 1 = (m : ZMod p) := by
        rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, Nat.sub_add_cancel hm1]
      rw [hcast]
    -- LHS coeff at m - 1 is - ∑_{j=0}^{m-1} (R v).coeff (m - 1 - j) * p_{j+1}(v)
    have hlhs : (R v * (- ∑ j ∈ Finset.range k, Polynomial.C (∑ i : Fin k, (v i) ^ (j + 1)) * Polynomial.X ^ j)).coeff (m - 1) =
        - ∑ j ∈ Finset.range m, (R v).coeff (m - 1 - j) * (∑ i : Fin k, (v i) ^ (j + 1)) := by
      rw [mul_neg, Polynomial.coeff_neg, Polynomial.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      congr 1
      simp only [Prod.fst_swap, Prod.snd_swap, Nat.succ_eq_add_one, Nat.sub_add_cancel hm1]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j < m := Finset.mem_range.1 hj
      have hjk : j < k := lt_of_lt_of_le hjm hmk
      congr 1
      rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single j]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
      · intro r _ hrj
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hrj.symm, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.2 hjk) hnot
    rw [hlhs, hrhs] at hcoeff
    exact hcoeff.symm
  -- Strong induction: (R u).coeff m = (R w).coeff m for all m ≤ k
  have hR_coeff : ∀ m ≤ k, (R u).coeff m = (R w).coeff m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hmk
      by_cases hm0 : m = 0
      · subst hm0
        simp only [R, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, sub_zero,
          Finset.prod_const_one]
      · have hm1 : 1 ≤ m := by omega
        have h1 := hnewton u m hm1 hmk
        have h2 := hnewton w m hm1 hmk
        have hsum_eq : ∑ j ∈ Finset.range m, (R u).coeff (m - 1 - j) * (∑ i : Fin k, (u i) ^ (j + 1)) =
            ∑ j ∈ Finset.range m, (R w).coeff (m - 1 - j) * (∑ i : Fin k, (w i) ^ (j + 1)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j < m := Finset.mem_range.1 hj
          rw [ih (m - 1 - j) (by omega) (by omega), hpow (j + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)]
        have hm_ne : (m : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).1 h0
          have := Nat.le_of_dvd (by omega) hdvd; omega
        exact mul_left_cancel₀ hm_ne (by rw [h1, h2, hsum_eq])
  -- Conclude P u = P w where P v = ∏ (X - C (v i))
  set Pu := ∏ i : Fin k, (Polynomial.X - Polynomial.C (u i))
  set Pw := ∏ i : Fin k, (Polynomial.X - Polynomial.C (w i))
  have hP_deg : ∀ v : Fin k → ZMod p, (∏ i : Fin k, (Polynomial.X - Polynomial.C (v i))).natDegree ≤ k := fun v => by
    refine (Polynomial.natDegree_prod_le Finset.univ (fun i => Polynomial.X - Polynomial.C (v i))).trans ?_
    refine (Finset.sum_le_sum (f := fun i => (Polynomial.X - Polynomial.C (v i)).natDegree) (g := fun _ => 1) fun _ _ =>
      (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _))).trans
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one])
  have hP_eq : Pu = Pw := by
    ext d
    by_cases hdk : d ≤ k
    · have h1 := coeff_prod_X_sub_eq_coeff_prod_one_sub Finset.univ u (k - d) (by simp)
      have h2 := coeff_prod_X_sub_eq_coeff_prod_one_sub Finset.univ w (k - d) (by simp)
      simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_sub_self hdk] at h1 h2
      rw [h1, h2, hR_coeff (k - d) (by omega)]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP_deg u) (by omega)),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP_deg w) (by omega))]
  -- Extract multiset of roots!
  have hroots : ∀ v : Fin k → ZMod p,
      (∏ i : Fin k, (Polynomial.X - Polynomial.C (v i))).roots = Finset.univ.val.map v := by
    intro v
    have hne : (∏ i : Fin k, (Polynomial.X - Polynomial.C (v i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.X_sub_C_ne_zero (v i)
    rw [Polynomial.roots_prod (fun i => Polynomial.X - Polynomial.C (v i)) Finset.univ hne]
    simp [Polynomial.roots_X_sub_C]
  rw [← hroots u, ← hroots w]
  exact congrArg Polynomial.roots hP_eq

/-- `p`-adic Hensel lifting via `Matrix.det_vandermonde`: for prime `p > k`, `P ≤ p^k`, shift `b : ℤ`,
and `u : Fin k → ℕ` with pairwise distinct residues mod `p`, at most `k^k * p^(k*(k-1)/2)`
tuples `w ∈ [1, P]^k` satisfy `∑ (w_i - b)^j ≡ ∑ (u_i - b)^j (mod p^j)` for `1 ≤ j ≤ k`. -/
lemma hensel_lift_card_le (k p P : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k < p) (hPp : P ≤ p ^ k)
    (b : ℤ) (u : Fin k → ℕ) (hu_inj : Function.Injective (fun i : Fin k => (u i : ZMod p))) :
    let box := Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 P)
    (box.filter (fun w => ∀ j ∈ Finset.Icc 1 k,
      ((p : ℤ) ^ j) ∣ ((∑ i : Fin k, ((w i : ℤ) - b) ^ j) - (∑ i : Fin k, ((u i : ℤ) - b) ^ j)))).card ≤
      k ^ k * p ^ (k * (k - 1) / 2) := by
  intro box
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  set Sk := box.filter (fun w => ∀ j ∈ Finset.Icc 1 k,
      ((p : ℤ) ^ j) ∣ ((∑ i : Fin k, ((w i : ℤ) - b) ^ j) - (∑ i : Fin k, ((u i : ℤ) - b) ^ j)))
  let proj : ∀ m : ℕ, (Fin k → ℕ) → (Fin k → Fin (p ^ m)) :=
    fun m w i => ⟨w i % p ^ m, Nat.mod_lt _ (pow_pos hp_pos m)⟩
  let T : ∀ m : ℕ, Finset (Fin k → Fin (p ^ m)) := fun m => Sk.image (proj m)
  -- Step 1: Sk.card = (T k).card because proj k is injective on box (1 ≤ w i ≤ P ≤ p^k)
  have hSk_eq : Sk.card = (T k).card := by
    symm
    refine Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ heq => ?_
    simp only [Sk, Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
    have h1 := Fintype.mem_piFinset.1 hw₁.1
    have h2 := Fintype.mem_piFinset.1 hw₂.1
    ext i
    have hi1 := Finset.mem_Icc.1 (h1 i)
    have hi2 := Finset.mem_Icc.1 (h2 i)
    have hmod : w₁ i % p ^ k = w₂ i % p ^ k := by
      have := congrArg (fun f => (f i).1) heq; exact this
    by_cases hlt1 : w₁ i < p ^ k
    · by_cases hlt2 : w₂ i < p ^ k
      · rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
      · have hw2 : w₂ i = p ^ k := by omega
        rw [hw2, Nat.mod_self, Nat.mod_eq_of_lt hlt1] at hmod; omega
    · have hw1 : w₁ i = p ^ k := by omega
      by_cases hlt2 : w₂ i < p ^ k
      · rw [hw1, Nat.mod_self, Nat.mod_eq_of_lt hlt2] at hmod; omega
      · omega
  -- Step 2: (T 1).card ≤ k^k and every v ∈ T 1 is injective mod p
  have hT1_inj : ∀ v ∈ T 1, Function.Injective (fun i : Fin k => ((v i : ℕ) : ZMod p)) ∧
      ∀ i : Fin k, ((v i : ℕ) : ZMod p) ∈ Finset.univ.image (fun r : Fin k => (u r : ZMod p)) := by
    intro v hv
    rcases Finset.mem_image.1 hv with ⟨w, hw, rfl⟩
    simp only [Sk, Finset.mem_filter] at hw
    have hw_cong := hw.2
    have hpow_zmod : ∀ j ∈ Finset.Icc 1 k,
        ∑ i : Fin k, (((proj 1 w i : ℕ) : ZMod p) - (b : ZMod p)) ^ j = ∑ i : Fin k, ((u i : ZMod p) - (b : ZMod p)) ^ j := by
      intro j hj
      have hj' := Finset.mem_Icc.1 hj
      have hdvd := hw_cong j hj
      have hp_dvd : (p : ℤ) ∣ ((∑ i : Fin k, ((w i : ℤ) - b) ^ j) - (∑ i : Fin k, ((u i : ℤ) - b) ^ j)) :=
        dvd_trans (dvd_pow_self (p : ℤ) (by omega)) hdvd
      have h0 : (((∑ i : Fin k, ((w i : ℤ) - b) ^ j) - (∑ i : Fin k, ((u i : ℤ) - b) ^ j) : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hp_dvd
      rw [Int.cast_sub, sub_eq_zero] at h0
      simp only [Int.cast_sum, Int.cast_pow, Int.cast_sub, Int.cast_natCast] at h0
      convert h0 using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [proj, pow_one, ZMod.natCast_mod]
    have hms_b := multiset_eq_of_power_sums_mod_p k p hkp
      (fun i => ((proj 1 w i : ℕ) : ZMod p) - (b : ZMod p)) (fun i => (u i : ZMod p) - (b : ZMod p)) hpow_zmod
    have hms : Finset.univ.val.map (fun i : Fin k => ((proj 1 w i : ℕ) : ZMod p)) =
        Finset.univ.val.map (fun i : Fin k => (u i : ZMod p)) := by
      have h1 := congrArg (Multiset.map (fun z : ZMod p => z + (b : ZMod p))) hms_b
      simp only [Multiset.map_map, Function.comp_def, sub_add_cancel] at h1
      exact h1
    constructor
    · have hnodup_u : (Finset.univ.val.map (fun i : Fin k => (u i : ZMod p))).Nodup :=
        Finset.univ.nodup.map hu_inj
      rw [← hms] at hnodup_u
      have hcard : (Finset.univ.image (fun i : Fin k => ((proj 1 w i : ℕ) : ZMod p))).card = (Finset.univ : Finset (Fin k)).card := by
        change (Finset.univ.val.map (fun i : Fin k => ((proj 1 w i : ℕ) : ZMod p))).toFinset.card = _
        rw [Multiset.toFinset_card_of_nodup hnodup_u, Multiset.card_map, Finset.card_val]
      intro i₁ i₂ heq
      exact Finset.card_image_iff.1 hcard (Finset.mem_univ i₁) (Finset.mem_univ i₂) heq
    · intro i
      have hmem : ((proj 1 w i : ℕ) : ZMod p) ∈ Finset.univ.val.map (fun r : Fin k => (u r : ZMod p)) := by
        rw [← hms]; exact Multiset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩
      rcases Multiset.mem_map.1 hmem with ⟨r, _, hr⟩
      exact Finset.mem_image.2 ⟨r, Finset.mem_univ r, hr⟩
  have hT1_card : (T 1).card ≤ k ^ k := by
    set U := Finset.univ.image (fun r : Fin k => (u r : ZMod p))
    have hU_card : U.card ≤ k := (Finset.card_image_le).trans (by simp)
    let g : (Fin k → Fin (p ^ 1)) → (Fin k → ZMod p) := fun v i => ((v i : ℕ) : ZMod p)
    have hg_inj : Set.InjOn g (T 1) := fun v₁ _ v₂ _ heq => by
      ext i
      have hi := congrFun heq i
      simp only [g] at hi
      have h1 : (v₁ i).1 < p := by have := (v₁ i).2; simpa using this
      have h2 : (v₂ i).1 < p := by have := (v₂ i).2; simpa using this
      have hval := congrArg ZMod.val hi
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
      exact hval
    have hg_sub : (T 1).image g ⊆ Fintype.piFinset (fun _ : Fin k => U) := by
      intro z hz
      rcases Finset.mem_image.1 hz with ⟨v, hv, rfl⟩
      exact Fintype.mem_piFinset.2 fun i => (hT1_inj v hv).2 i
    calc (T 1).card = ((T 1).image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ (Fintype.piFinset (fun _ : Fin k => U)).card := Finset.card_le_card hg_sub
      _ = U.card ^ k := by simp [Fintype.card_piFinset, Finset.prod_const]
      _ ≤ k ^ k := Nat.pow_le_pow_left hU_card k
  -- Step 3: Lifting step (T (m + 1)).card ≤ p ^ m * (T m).card for 1 ≤ m < k
  have hstep : ∀ m : ℕ, 1 ≤ m → m < k → (T (m + 1)).card ≤ p ^ m * (T m).card := by
    intro m hm1 hmk
    let piMap : (Fin k → Fin (p ^ (m + 1))) → (Fin k → Fin (p ^ m)) :=
      fun v i => ⟨(v i).1 % p ^ m, Nat.mod_lt _ (pow_pos hp_pos m)⟩
    have hπ_maps : ∀ v ∈ T (m + 1), piMap v ∈ T m := fun v hv => by
      rcases Finset.mem_image.1 hv with ⟨w, hw, rfl⟩
      refine Finset.mem_image.2 ⟨w, hw, ?_⟩
      ext i; simp only [piMap, proj, Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ m))]
    -- Sum over fibers of piMap
    have hfib_sum : (T (m + 1)).card = ∑ x ∈ T m, ((T (m + 1)).filter (fun v => piMap v = x)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hv => ⟨piMap v, hπ_maps v hv, hv, rfl⟩, fun ⟨_, _, hv, _⟩ => hv⟩
      · intro x₁ _ x₂ _ hne
        exact Finset.disjoint_filter.2 fun _ _ h1 h2 => hne (h1.symm.trans h2)
    rw [hfib_sum]
    calc ∑ x ∈ T m, ((T (m + 1)).filter (fun v => piMap v = x)).card
        ≤ ∑ _x ∈ T m, p ^ m := Finset.sum_le_sum fun x hx => ?_
      _ = p ^ m * (T m).card := by simp [mul_comm]
    -- Bound each fiber over x ∈ T m by p^m via Vandermonde matrix invertibility
    set F := (T (m + 1)).filter (fun v => piMap v = x)
    -- Extract x mod p and show it is injective (since x ∈ T m projects to T 1)
    have hx_inj : Function.Injective (fun i : Fin k => ((x i : ℕ) : ZMod p)) := by
      rcases Finset.mem_image.1 hx with ⟨w, hw, rfl⟩
      have hv1 : proj 1 w ∈ T 1 := Finset.mem_image.2 ⟨w, hw, rfl⟩
      have h1 := (hT1_inj (proj 1 w) hv1).1
      intro i₁ i₂ heq
      apply h1
      have hmod1 : ∀ i, (((proj m w i : ℕ) : ZMod p)) = ((proj 1 w i : ℕ) : ZMod p) := fun i => by
        simp only [proj, pow_one]
        rw [← ZMod.natCast_mod (w i % p ^ m) p, Nat.mod_mod_of_dvd (w i) (dvd_pow_self p (by omega))]
      dsimp only at heq
      rw [hmod1 i₁, hmod1 i₂] at heq
      exact heq
    -- Define Vandermonde transpose Vᵀ_{j, i} = (x i - b)^j in ZMod p, and map v ∈ F ↦ first m entries of Vᵀ * t
    let xmod : Fin k → ZMod p := fun i => ((x i : ℕ) : ZMod p) - (b : ZMod p)
    let V : Matrix (Fin k) (Fin k) (ZMod p) := Matrix.vandermonde xmod
    have hV_det : V.det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
      have hij : i < j := (Finset.mem_Ioi.1 hj)
      exact sub_ne_zero.2 fun h => (ne_of_lt hij) (hx_inj (sub_left_injective h.symm))
    have hVT_det : V.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
    let digit : (Fin k → Fin (p ^ (m + 1))) → (Fin k → ZMod p) := fun v i => (((v i).1 / p ^ m : ℕ) : ZMod p)
    let trunc : (Fin k → Fin (p ^ (m + 1))) → (Fin m → ZMod p) :=
      fun v j => (V.transpose.mulVec (digit v)) ⟨j.1, lt_trans j.2 hmk⟩
    have htrunc_inj : Set.InjOn trunc F := by
      intro v₁ hv₁ v₂ hv₂ hteq
      have hv₁' := Finset.mem_filter.1 hv₁
      have hv₂' := Finset.mem_filter.1 hv₂
      -- Show V.transpose.mulVec (digit v₁ - digit v₂) = 0
      have hmul_zero : V.transpose.mulVec (digit v₁ - digit v₂) = 0 := by
        ext j
        by_cases hjm : j.1 < m
        · have hj1 : (V.transpose.mulVec (digit v₁)) j = (V.transpose.mulVec (digit v₂)) j := by
            have := congrFun hteq ⟨j.1, hjm⟩; exact this
          simp [Matrix.mulVec_sub, hj1]
        · -- j.1 ≥ m: use the (j.1 + 1)-th power sum congruence mod p^(m + 1)
          set d := j.1 + 1
          have hd_lo : m + 1 ≤ d := by omega
          have hd_hi : d ≤ k := by omega
          have hexp_v : ∀ v ∈ F,
              ((p : ℤ) ^ (m + 1)) ∣
                ((∑ i : Fin k, (((x i).1 : ℤ) - b) ^ d) + (d : ℤ) * (p : ℤ) ^ m * (∑ i : Fin k, (((x i).1 : ℤ) - b) ^ j.1 * ((v i).1 / p ^ m : ℤ)) -
                  (∑ i : Fin k, ((u i : ℤ) - b) ^ d)) := by
            intro v hv
            have hvF := Finset.mem_filter.1 hv
            rcases Finset.mem_image.1 hvF.1 with ⟨w, hw, rfl⟩
            simp only [Sk, Finset.mem_filter] at hw
            have hwdvd := hw.2 d (Finset.mem_Icc.2 ⟨by omega, hd_hi⟩)
            have hpm1_dvd_pd : ((p : ℤ) ^ (m + 1)) ∣ ((p : ℤ) ^ d) := pow_dvd_pow (p : ℤ) hd_lo
            have h1 : ((p : ℤ) ^ (m + 1)) ∣ ((∑ i : Fin k, ((w i : ℤ) - b) ^ d) - (∑ i : Fin k, ((u i : ℤ) - b) ^ d)) :=
              dvd_trans hpm1_dvd_pd hwdvd
            have h2 : ((p : ℤ) ^ (m + 1)) ∣ ((∑ i : Fin k, ((w i : ℤ) - b) ^ d) - (∑ i : Fin k, (((proj (m + 1) w i).1 : ℤ) - b) ^ d)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.dvd_sum fun i _ => ?_
              have hmod_i : ((p : ℤ) ^ (m + 1)) ∣ (((w i : ℤ) - b) - (((proj (m + 1) w i).1 : ℤ) - b)) := by
                rw [sub_sub_sub_cancel_right]
                simp only [proj]
                have hdm := Int.emod_add_mul_ediv (w i : ℤ) ((p : ℤ) ^ (m + 1))
                refine ⟨(w i : ℤ) / ((p : ℤ) ^ (m + 1)), ?_⟩
                have hcast : ((w i % p ^ (m + 1) : ℕ) : ℤ) = (w i : ℤ) % ((p : ℤ) ^ (m + 1)) := by
                  push_cast; rfl
                linarith
              exact dvd_trans hmod_i (sub_dvd_pow_sub_pow _ _ d)
            have h3 : ((p : ℤ) ^ (m + 1)) ∣
                ((∑ i : Fin k, (((proj (m + 1) w i).1 : ℤ) - b) ^ d) -
                  ((∑ i : Fin k, (((x i).1 : ℤ) - b) ^ d) + (d : ℤ) * (p : ℤ) ^ m * (∑ i : Fin k, (((x i).1 : ℤ) - b) ^ j.1 * ((proj (m + 1) w i).1 / p ^ m : ℤ)))) := by
              have hsum_eq : (∑ i : Fin k, (((proj (m + 1) w i).1 : ℤ) - b) ^ d) -
                  ((∑ i : Fin k, (((x i).1 : ℤ) - b) ^ d) + (d : ℤ) * (p : ℤ) ^ m * (∑ i : Fin k, (((x i).1 : ℤ) - b) ^ j.1 * ((proj (m + 1) w i).1 / p ^ m : ℤ))) =
                  ∑ i : Fin k, ((((proj (m + 1) w i).1 : ℤ) - b) ^ d - (((x i).1 : ℤ) - b) ^ d -
                    (d : ℤ) * (p : ℤ) ^ m * ((((x i).1 : ℤ) - b) ^ j.1 * ((proj (m + 1) w i).1 / p ^ m : ℤ))) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [hsum_eq]
              refine Finset.dvd_sum fun i _ => ?_
              have hxi : (proj (m + 1) w i).1 % p ^ m = (x i).1 := by
                have := congrArg (fun f => (f i).1) hvF.2; exact this
              have hdecomp : (((proj (m + 1) w i).1 : ℤ) - b) = (((x i).1 : ℤ) - b) + (p : ℤ) ^ m * ((proj (m + 1) w i).1 / p ^ m : ℤ) := by
                have hnat := Nat.mod_add_div (proj (m + 1) w i).1 (p ^ m)
                rw [hxi] at hnat
                have hZ : (((x i).1 + p ^ m * ((proj (m + 1) w i).1 / p ^ m) : ℕ) : ℤ) = ((proj (m + 1) w i).1 : ℤ) := by
                  exact_mod_cast hnat
                rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natCast_ediv, Nat.cast_pow] at hZ
                linarith
              rw [hdecomp, add_comm (((x i).1 : ℤ) - b), add_pow]
              have hsplit_bin : ∀ (a₁ b₁ : ℤ),
                  (∑ r ∈ Finset.range (d + 1), a₁ ^ r * b₁ ^ (d - r) * (d.choose r : ℤ)) =
                    b₁ ^ d + (d : ℤ) * a₁ * b₁ ^ j.1 +
                    ∑ r ∈ (Finset.range (d + 1)).filter (fun r => 2 ≤ r), a₁ ^ r * b₁ ^ (d - r) * (d.choose r : ℤ) := by
                intro a₁ b₁
                have hpart : Finset.range (d + 1) = insert 0 (insert 1 ((Finset.range (d + 1)).filter (fun r => 2 ≤ r))) := by
                  ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
                conv_lhs => rw [hpart]
                rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
                have hd1 : d - 1 = j.1 := by omega
                simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
                  pow_one, hd1, Nat.choose_one_right]; ring
              rw [hsplit_bin]
              have hsub_eq : ((((x i).1 : ℤ) - b) ^ d + (d : ℤ) * ((p : ℤ) ^ m * ((proj (m + 1) w i).1 / p ^ m : ℤ)) * (((x i).1 : ℤ) - b) ^ j.1 +
                  ∑ r ∈ (Finset.range (d + 1)).filter (fun r => 2 ≤ r),
                    ((p : ℤ) ^ m * ((proj (m + 1) w i).1 / p ^ m : ℤ)) ^ r * (((x i).1 : ℤ) - b) ^ (d - r) * (d.choose r : ℤ)) -
                  (((x i).1 : ℤ) - b) ^ d - (d : ℤ) * (p : ℤ) ^ m * ((((x i).1 : ℤ) - b) ^ j.1 * ((proj (m + 1) w i).1 / p ^ m : ℤ)) =
                  ∑ r ∈ (Finset.range (d + 1)).filter (fun r => 2 ≤ r),
                    ((p : ℤ) ^ m * ((proj (m + 1) w i).1 / p ^ m : ℤ)) ^ r * (((x i).1 : ℤ) - b) ^ (d - r) * (d.choose r : ℤ) := by ring
              rw [hsub_eq]
              refine Finset.dvd_sum fun r hr => ?_
              have hr2 : 2 ≤ r := (Finset.mem_filter.1 hr).2
              rw [mul_pow, ← pow_mul]
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by nlinarith)) _) _) _
            obtain ⟨c1, hc1⟩ := h1
            obtain ⟨c2, hc2⟩ := h2
            obtain ⟨c3, hc3⟩ := h3
            exact ⟨c1 - c2 - c3, by linarith⟩
          have hsub_dvd := dvd_sub (hexp_v v₁ hv₁) (hexp_v v₂ hv₂)
          have hsimpl : ((∑ i : Fin k, (((x i).1 : ℤ) - b) ^ d) + (d : ℤ) * (p : ℤ) ^ m * (∑ i : Fin k, (((x i).1 : ℤ) - b) ^ j.1 * ((v₁ i).1 / p ^ m : ℤ)) -
                (∑ i : Fin k, ((u i : ℤ) - b) ^ d)) -
              ((∑ i : Fin k, (((x i).1 : ℤ) - b) ^ d) + (d : ℤ) * (p : ℤ) ^ m * (∑ i : Fin k, (((x i).1 : ℤ) - b) ^ j.1 * ((v₂ i).1 / p ^ m : ℤ)) -
                (∑ i : Fin k, ((u i : ℤ) - b) ^ d)) =
              (p : ℤ) ^ m * ((d : ℤ) * ∑ i : Fin k, (((x i).1 : ℤ) - b) ^ j.1 * (((v₁ i).1 / p ^ m : ℤ) - ((v₂ i).1 / p ^ m : ℤ))) := by
            have hstep1 : ((∑ i : Fin k, (((x i).1 : ℤ) - b) ^ d) + (d : ℤ) * (p : ℤ) ^ m * (∑ i : Fin k, (((x i).1 : ℤ) - b) ^ j.1 * ((v₁ i).1 / p ^ m : ℤ)) -
                  (∑ i : Fin k, ((u i : ℤ) - b) ^ d)) -
                ((∑ i : Fin k, (((x i).1 : ℤ) - b) ^ d) + (d : ℤ) * (p : ℤ) ^ m * (∑ i : Fin k, (((x i).1 : ℤ) - b) ^ j.1 * ((v₂ i).1 / p ^ m : ℤ)) -
                  (∑ i : Fin k, ((u i : ℤ) - b) ^ d)) =
                (p : ℤ) ^ m * ((d : ℤ) * ((∑ i : Fin k, (((x i).1 : ℤ) - b) ^ j.1 * ((v₁ i).1 / p ^ m : ℤ)) -
                  (∑ i : Fin k, (((x i).1 : ℤ) - b) ^ j.1 * ((v₂ i).1 / p ^ m : ℤ)))) := by ring
            rw [hstep1, ← Finset.sum_sub_distrib]
            congr 2; refine Finset.sum_congr rfl fun i _ => by ring
          rw [hsimpl, pow_succ] at hsub_dvd
          have hpZ_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp_pos.ne'
          have hp_dvd : (p : ℤ) ∣ ((d : ℤ) * ∑ i : Fin k, (((x i).1 : ℤ) - b) ^ j.1 * (((v₁ i).1 / p ^ m : ℤ) - ((v₂ i).1 / p ^ m : ℤ))) :=
            (mul_dvd_mul_iff_left (pow_ne_zero m hpZ_ne)).1 hsub_dvd
          have hz0 : (((d : ℤ) * ∑ i : Fin k, (((x i).1 : ℤ) - b) ^ j.1 * (((v₁ i).1 / p ^ m : ℤ) - ((v₂ i).1 / p ^ m : ℤ)) : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hp_dvd
          have hd_ne : (d : ZMod p) ≠ 0 := by
            intro h0
            have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff d p).1 h0); omega
          have hz0' : (d : ZMod p) * ∑ i : Fin k, (((x i).1 : ZMod p) - (b : ZMod p)) ^ j.1 * ((((v₁ i).1 / p ^ m : ℕ) : ZMod p) - (((v₂ i).1 / p ^ m : ℕ) : ZMod p)) = 0 := by
            convert hz0 using 1
            push_cast
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            rw [← Nat.cast_pow, ← Int.natCast_ediv, ← Int.natCast_ediv, Int.cast_natCast, Int.cast_natCast]
          have hsum0 : (∑ i : Fin k, (((x i).1 : ZMod p) - (b : ZMod p)) ^ j.1 * ((((v₁ i).1 / p ^ m : ℕ) : ZMod p) - (((v₂ i).1 / p ^ m : ℕ) : ZMod p))) = 0 :=
            (mul_eq_zero.1 hz0').resolve_left hd_ne
          simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V, Matrix.vandermonde_apply,
            xmod, digit, Pi.sub_apply, Pi.zero_apply] using hsum0
      -- Since Vᵀ is invertible, digit v₁ = digit v₂, hence v₁ = v₂!
      have hdig_eq : digit v₁ = digit v₂ := by
        have hzero : digit v₁ - digit v₂ = 0 := by
          have h1 := congrArg (V.transpose⁻¹.mulVec) hmul_zero
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hVT_det),
              Matrix.one_mulVec, Matrix.mulVec_zero] at h1
          exact h1
        exact sub_eq_zero.1 hzero
      ext i
      have hdiv_lt : ∀ v : Fin k → Fin (p ^ (m + 1)), (v i).1 / p ^ m < p := fun v => by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp_pos m), ← pow_succ']; exact (v i).2
      have hdiv_eq : (v₁ i).1 / p ^ m = (v₂ i).1 / p ^ m := by
        have hi := congrArg ZMod.val (congrFun hdig_eq i)
        simp only [digit, ZMod.val_natCast, Nat.mod_eq_of_lt (hdiv_lt v₁), Nat.mod_eq_of_lt (hdiv_lt v₂)] at hi
        exact hi
      have hmod_eq : (v₁ i).1 % p ^ m = (v₂ i).1 % p ^ m := by
        have h1 := congrArg (fun f => (f i).1) hv₁'.2
        have h2 := congrArg (fun f => (f i).1) hv₂'.2
        exact h1.trans h2.symm
      have hd1 := Nat.div_add_mod (v₁ i).1 (p ^ m)
      have hd2 := Nat.div_add_mod (v₂ i).1 (p ^ m)
      rw [← hd1, ← hd2, hdiv_eq, hmod_eq]
    calc F.card = (F.image trunc).card := (Finset.card_image_of_injOn htrunc_inj).symm
      _ ≤ Fintype.card (Fin m → ZMod p) := Finset.card_le_univ _
      _ = p ^ m := by simp [Fintype.card_fun, ZMod.card]
  -- Step 4: Induct m = 1 .. k to get (T k).card ≤ k^k * p^(k*(k-1)/2)
  have hTk : ∀ m : ℕ, 1 ≤ m → m ≤ k → (T m).card ≤ k ^ k * p ^ (m * (m - 1) / 2) := by
    intro m hm1 hmk
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; simpa using hT1_card
      · have hr1 : 1 ≤ r := by omega
        have h1 := hstep r hr1 (by omega)
        have h2 := ih hr1 (by omega)
        have hexp : r + r * (r - 1) / 2 = (r + 1) * r / 2 := by
          have heven : 2 ∣ r * (r - 1) := by
            rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
            · exact ⟨t * (r - 1), by rw [ht]; ring⟩
            · exact ⟨r * t, by rw [show r - 1 = 2 * t by omega]; ring⟩
          have hmul : 2 * (r + r * (r - 1) / 2) = (r + 1) * r := by
            rw [mul_add, Nat.mul_div_cancel' heven]
            cases r with | zero => omega | succ q => simp; ring
          omega
        calc (T (r + 1)).card ≤ p ^ r * (T r).card := h1
          _ ≤ p ^ r * (k ^ k * p ^ (r * (r - 1) / 2)) := Nat.mul_le_mul_left _ h2
          _ = k ^ k * p ^ (r + r * (r - 1) / 2) := by rw [pow_add]; ring
          _ = k ^ k * p ^ ((r + 1) * r / 2) := by rw [hexp]
  rw [hSk_eq]
  exact hTk k hk le_rfl

/-! ### Part 3: Karatsuba Good/Bad Decomposition Step -/

/-- Shifted counting bound via Cauchy–Schwarz on representation counts: for any shift `c`,
the number of `(v, y) ∈ A^s × A^s` with `∑ v_i^j - ∑ y_i^j = c j` is at most `Jcount s k A`. -/
lemma Jcount_shifted_le (s k : ℕ) (A : Finset ℕ) (c : Fin k → ℤ) :
    let box := Fintype.piFinset (fun _ : Fin s => A)
    ((box ×ˢ box).filter (fun vy => ∀ j : Fin k,
      ((∑ i : Fin s, (vy.1 i) ^ (j.1 + 1) : ℕ) : ℤ) - ((∑ i : Fin s, (vy.2 i) ^ (j.1 + 1) : ℕ) : ℤ) = c j)).card ≤
      Jcount s k A := by
  intro box
  let Φ : (Fin s → ℕ) → (Fin k → ℤ) := fun v j => ((∑ i : Fin s, (v i) ^ (j.1 + 1) : ℕ) : ℤ)
  set vals := box.image Φ
  let r : (Fin k → ℤ) → ℕ := fun μ => (box.filter (fun v => Φ v = μ)).card
  have hcard_shift : ((box ×ˢ box).filter (fun vy => ∀ j : Fin k, Φ vy.1 j - Φ vy.2 j = c j)).card =
      ∑ μ ∈ vals, r μ * r (μ - c) := by
    have hrew : (box ×ˢ box).filter (fun vy => ∀ j : Fin k, Φ vy.1 j - Φ vy.2 j = c j) =
        vals.biUnion (fun μ => (box.filter (fun v => Φ v = μ)) ×ˢ (box.filter (fun y => Φ y = μ - c))) := by
      ext ⟨v, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, vals, Finset.mem_image]
      constructor
      · rintro ⟨⟨hv, hy⟩, heq⟩
        refine ⟨Φ v, ⟨v, hv, rfl⟩, ⟨hv, rfl⟩, ⟨hy, ?_⟩⟩
        ext j; have := heq j; simp only [Pi.sub_apply]; linarith
      · rintro ⟨μ, _, ⟨hv, rfl⟩, ⟨hy, hy_eq⟩⟩
        refine ⟨⟨hv, hy⟩, fun j => ?_⟩
        have := congrFun hy_eq j; simp only [Pi.sub_apply] at this; linarith
    rw [hrew, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun μ _ => Finset.card_product _ _
    · intro μ₁ _ μ₂ _ hne
      show Disjoint _ _; rw [Finset.disjoint_left]
      intro ⟨v, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
  have hcard_J : Jcount s k A = ∑ μ ∈ vals, r μ * r μ := by
    have hrew : (box ×ˢ box).filter (fun xy => ∀ j ∈ Finset.Icc 1 k, ∑ i : Fin s, (xy.1 i) ^ j = ∑ i : Fin s, (xy.2 i) ^ j) =
        vals.biUnion (fun μ => (box.filter (fun v => Φ v = μ)) ×ˢ (box.filter (fun y => Φ y = μ))) := by
      ext ⟨v, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, vals, Finset.mem_image]
      constructor
      · rintro ⟨⟨hv, hy⟩, heq⟩
        refine ⟨Φ v, ⟨v, hv, rfl⟩, ⟨hv, rfl⟩, ⟨hy, ?_⟩⟩
        ext j; simp only [Φ]; exact_mod_cast (heq (j.1 + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).symm
      · rintro ⟨μ, _, ⟨hv, rfl⟩, ⟨hy, hy_eq⟩⟩
        refine ⟨⟨hv, hy⟩, fun j hj => ?_⟩
        have hj' := Finset.mem_Icc.1 hj
        have := congrFun hy_eq ⟨j - 1, by omega⟩
        simp only [Φ, Nat.sub_add_cancel hj'.1] at this
        exact_mod_cast this.symm
    unfold Jcount; dsimp only
    rw [hrew, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun μ _ => Finset.card_product _ _
    · intro μ₁ _ μ₂ _ hne
      show Disjoint _ _; rw [Finset.disjoint_left]
      intro ⟨v, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
  rw [hcard_shift, hcard_J]
  -- 2 * ∑ r μ * r (μ - c) ≤ ∑ r μ^2 + ∑ r (μ - c)^2 ≤ 2 * ∑ r μ^2
  have h2 : 2 * ∑ μ ∈ vals, r μ * r (μ - c) ≤ (∑ μ ∈ vals, r μ * r μ) + ∑ μ ∈ vals, r (μ - c) * r (μ - c) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun μ _ => ?_
    have : (r μ : ℤ) * (r μ : ℤ) + (r (μ - c) : ℤ) * (r (μ - c) : ℤ) - 2 * ((r μ : ℤ) * (r (μ - c) : ℤ)) =
        ((r μ : ℤ) - (r (μ - c) : ℤ)) ^ 2 := by ring
    have hnn : 0 ≤ ((r μ : ℤ) - (r (μ - c) : ℤ)) ^ 2 := sq_nonneg _
    omega
  have hshift_sum : ∑ μ ∈ vals, r (μ - c) * r (μ - c) ≤ ∑ μ ∈ vals, r μ * r μ := by
    have hzero : ∀ μ, μ ∉ vals → r μ = 0 := fun μ hnot => by
      simp only [r, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv heq; exact hnot (Finset.mem_image.2 ⟨v, hv, heq⟩)
    calc ∑ μ ∈ vals, r (μ - c) * r (μ - c)
        = ∑ ν ∈ vals.image (fun μ => μ - c), r ν * r ν :=
            (Finset.sum_image (f := fun ν => r ν * r ν) (g := fun μ => μ - c) fun μ₁ _ μ₂ _ heq => sub_left_injective heq).symm
      _ = ∑ ν ∈ (vals.image (fun μ => μ - c)) ∩ vals, r ν * r ν := by
            symm; refine Finset.sum_subset Finset.inter_subset_left fun ν _ hnot => ?_
            have : ν ∉ vals := fun hv => hnot (Finset.mem_inter.2 ⟨‹_›, hv⟩)
            simp [hzero ν this]
      _ ≤ ∑ ν ∈ vals, r ν * r ν := Finset.sum_le_sum_of_subset Finset.inter_subset_right
  omega

/-- Bilinear counting Cauchy–Schwarz: for any two subsets `B₁, B₂ ⊆ [1, P]`,
`|{(x, y) ∈ B₁^t × B₂^t : ∑ x^j = ∑ y^j}| ≤ max (Jcount t k B₁) (Jcount t k B₂)`. -/
lemma Jcount_cross_le (t k : ℕ) (B₁ B₂ : Finset ℕ) :
    let box₁ := Fintype.piFinset (fun _ : Fin t => B₁)
    let box₂ := Fintype.piFinset (fun _ : Fin t => B₂)
    ((box₁ ×ˢ box₂).filter (fun xy => ∀ j ∈ Finset.Icc 1 k, ∑ i : Fin t, (xy.1 i) ^ j = ∑ i : Fin t, (xy.2 i) ^ j)).card ≤
      max (Jcount t k B₁) (Jcount t k B₂) := by
  intro box₁ box₂
  let Φ : (Fin t → ℕ) → (Fin k → ℕ) := fun x j => ∑ i : Fin t, (x i) ^ (j.1 + 1)
  set vals := box₁.image Φ ∪ box₂.image Φ
  let r₁ : (Fin k → ℕ) → ℕ := fun μ => (box₁.filter (fun x => Φ x = μ)).card
  let r₂ : (Fin k → ℕ) → ℕ := fun μ => (box₂.filter (fun y => Φ y = μ)).card
  have hcross : ∀ (C₁ C₂ : Finset (Fin t → ℕ)) (hsub₁ : C₁.image Φ ⊆ vals) (hsub₂ : C₂.image Φ ⊆ vals),
      ((C₁ ×ˢ C₂).filter (fun xy => ∀ j ∈ Finset.Icc 1 k, ∑ i : Fin t, (xy.1 i) ^ j = ∑ i : Fin t, (xy.2 i) ^ j)).card =
      ∑ μ ∈ vals, (C₁.filter (fun x => Φ x = μ)).card * (C₂.filter (fun y => Φ y = μ)).card := by
    intro C₁ C₂ hsub₁ _
    have hrew : (C₁ ×ˢ C₂).filter (fun xy => ∀ j ∈ Finset.Icc 1 k, ∑ i : Fin t, (xy.1 i) ^ j = ∑ i : Fin t, (xy.2 i) ^ j) =
        vals.biUnion (fun μ => (C₁.filter (fun x => Φ x = μ)) ×ˢ (C₂.filter (fun y => Φ y = μ))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨hx, hy⟩, heq⟩
        refine ⟨Φ x, hsub₁ (Finset.mem_image.2 ⟨x, hx, rfl⟩), ⟨hx, rfl⟩, ⟨hy, ?_⟩⟩
        ext j; exact (heq (j.1 + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).symm
      · rintro ⟨μ, _, ⟨hx, rfl⟩, ⟨hy, hy_eq⟩⟩
        refine ⟨⟨hx, hy⟩, fun j hj => ?_⟩
        have hj' := Finset.mem_Icc.1 hj
        have := congrFun hy_eq ⟨j - 1, by omega⟩
        simp only [Φ, Nat.sub_add_cancel hj'.1] at this
        exact this.symm
    rw [hrew, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun μ _ => Finset.card_product _ _
    · intro μ₁ _ μ₂ _ hne
      show Disjoint _ _; rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
  rw [hcross box₁ box₂ Finset.subset_union_left Finset.subset_union_right]
  have hJ1 : Jcount t k B₁ = ∑ μ ∈ vals, r₁ μ * r₁ μ :=
    hcross box₁ box₁ Finset.subset_union_left Finset.subset_union_left
  have hJ2 : Jcount t k B₂ = ∑ μ ∈ vals, r₂ μ * r₂ μ :=
    hcross box₂ box₂ Finset.subset_union_right Finset.subset_union_right
  have h2 : 2 * ∑ μ ∈ vals, r₁ μ * r₂ μ ≤ (∑ μ ∈ vals, r₁ μ * r₁ μ) + ∑ μ ∈ vals, r₂ μ * r₂ μ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun μ _ => ?_
    have hnn : 0 ≤ ((r₁ μ : ℤ) - (r₂ μ : ℤ)) ^ 2 := sq_nonneg _
    have : (r₁ μ : ℤ) * (r₁ μ : ℤ) + (r₂ μ : ℤ) * (r₂ μ : ℤ) - 2 * ((r₁ μ : ℤ) * (r₂ μ : ℤ)) =
        ((r₁ μ : ℤ) - (r₂ μ : ℤ)) ^ 2 := by ring
    omega
  rw [← hJ1, ← hJ2] at h2
  have hmax : Jcount t k B₁ + Jcount t k B₂ ≤ 2 * max (Jcount t k B₁) (Jcount t k B₂) := by
    have := le_max_left (Jcount t k B₁) (Jcount t k B₂)
    have := le_max_right (Jcount t k B₁) (Jcount t k B₂)
    omega
  linarith

set_option maxHeartbeats 1600000 in
/-- Karatsuba's `p`-adic recurrence step `s ↦ s + k`. -/
lemma karatsuba_step (k s P p : ℕ) [Fact p.Prime]
    (hk : 3 ≤ k) (hkp : k < p) (hPp : P ≤ p ^ k) (hP1 : 1 ≤ P) :
    (Jcount (s + k) k (Finset.Icc 1 P) : ℝ) ≤
      2 * (((s + k : ℝ) ^ (2 * k) * (k : ℝ) ^ k * (P : ℝ) ^ k * (p : ℝ) ^ (2 * s + k * (k - 1) / 2)) +
           ((p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * (s + k)) * ((P / p + 1 : ℕ) : ℝ) ^ (2 * k))) *
      (Jcount s k (Finset.Icc 1 (P / p + 1)) : ℝ) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  set I := Finset.Icc 1 P
  set Q := P / p + 1
  set N := 2 * (s + k) * P ^ k + 1
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set box := Fintype.piFinset (fun _ : Fin (s + k) => I)
  let isGood : (Fin (s + k) → ℕ) → Prop :=
    fun x => ∃ J : Finset (Fin (s + k)), J.card = k ∧ ∀ i ∈ J, ∀ j ∈ J, i ≠ j → x i % p ≠ x j % p
  set boxG := box.filter isGood
  set boxB := box.filter (fun x => ¬ isGood x)
  let eqP : (Fin (s + k) → ℕ) × (Fin (s + k) → ℕ) → Prop :=
    fun xy => ∀ j ∈ Finset.Icc 1 k, ∑ i : Fin (s + k), (xy.1 i) ^ j = ∑ i : Fin (s + k), (xy.2 i) ^ j
  -- Split Jcount (s + k) k I ≤ 2 * J_good + 2 * J_bad using (r_G + r_B)^2 ≤ 2 r_G^2 + 2 r_B^2
  have hsplit_GB : Jcount (s + k) k I ≤
      2 * ((boxG ×ˢ boxG).filter eqP).card + 2 * ((boxB ×ˢ boxB).filter eqP).card := by
    let Φ : (Fin (s + k) → ℕ) → (Fin k → ℕ) := fun x j => ∑ i : Fin (s + k), (x i) ^ (j.1 + 1)
    set vals := box.image Φ
    have hcount_sub : ∀ C : Finset (Fin (s + k) → ℕ), C ⊆ box →
        ((C ×ˢ C).filter eqP).card = ∑ μ ∈ vals, (C.filter (fun x => Φ x = μ)).card ^ 2 := by
      intro C hC
      have hrew : (C ×ˢ C).filter eqP =
          vals.biUnion (fun μ => (C.filter (fun x => Φ x = μ)) ×ˢ (C.filter (fun y => Φ y = μ))) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, eqP]
        constructor
        · rintro ⟨⟨hx, hy⟩, heq⟩
          refine ⟨Φ x, Finset.mem_image.2 ⟨x, hC hx, rfl⟩, ⟨hx, rfl⟩, ⟨hy, ?_⟩⟩
          ext j; exact (heq (j.1 + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).symm
        · rintro ⟨μ, _, ⟨hx, rfl⟩, ⟨hy, hy_eq⟩⟩
          refine ⟨⟨hx, hy⟩, fun j hj => ?_⟩
          have hj' := Finset.mem_Icc.1 hj
          have := congrFun hy_eq ⟨j - 1, by omega⟩
          simp only [Φ, Nat.sub_add_cancel hj'.1] at this
          exact this.symm
      rw [hrew, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun μ _ => by rw [Finset.card_product, sq]
      · intro μ₁ _ μ₂ _ hne
        show Disjoint _ _; rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hne (h1.1.2.symm.trans h2.1.2)
    have hJ : Jcount (s + k) k I = ∑ μ ∈ vals, (box.filter (fun x => Φ x = μ)).card ^ 2 :=
      hcount_sub box Finset.Subset.rfl
    have hG : ((boxG ×ˢ boxG).filter eqP).card = ∑ μ ∈ vals, (boxG.filter (fun x => Φ x = μ)).card ^ 2 :=
      hcount_sub boxG (Finset.filter_subset _ _)
    have hB : ((boxB ×ˢ boxB).filter eqP).card = ∑ μ ∈ vals, (boxB.filter (fun x => Φ x = μ)).card ^ 2 :=
      hcount_sub boxB (Finset.filter_subset _ _)
    rw [hJ, hG, hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun μ _ => ?_
    have hadd : (box.filter (fun x => Φ x = μ)).card =
        (boxG.filter (fun x => Φ x = μ)).card + (boxB.filter (fun x => Φ x = μ)).card := by
      have hdisj : Disjoint (boxG.filter (fun x => Φ x = μ)) (boxB.filter (fun x => Φ x = μ)) :=
        Finset.disjoint_left.2 fun x h1 h2 => (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).2 (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x; simp only [boxG, boxB, Finset.mem_union, Finset.mem_filter]; by_cases hG : isGood x <;> simp [hG]
    rw [hadd]
    have hsq : ∀ a b : ℕ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
      have : 0 ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
      nlinarith
    exact hsq _ _
  -- Part A: Bound J_good = ((boxG ×ˢ boxG).filter eqP).card
  have hGood_bound : (((boxG ×ˢ boxG).filter eqP).card : ℝ) ≤
      (s + k : ℝ) ^ (2 * k) * (k : ℝ) ^ k * (P : ℝ) ^ k * (p : ℝ) ^ (2 * s + k * (k - 1) / 2) *
      (Jcount s k (Finset.Icc 1 Q) : ℝ) := by
    set boxK := Fintype.piFinset (fun _ : Fin k => I)
    set boxS := Fintype.piFinset (fun _ : Fin s => I)
    set boxK_dist := boxK.filter (fun u => ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → u i₁ % p ≠ u i₂ % p)
    -- Standard ordered good count: first k coords distinct mod p, remaining s coords arbitrary in I
    let eqStd : ((Fin k → ℕ) × (Fin s → ℕ)) × ((Fin k → ℕ) × (Fin s → ℕ)) → Prop :=
      fun p12 => ∀ j ∈ Finset.Icc 1 k,
        (∑ i : Fin k, (p12.1.1 i) ^ j) + (∑ i : Fin s, (p12.1.2 i) ^ j) =
        (∑ i : Fin k, (p12.2.1 i) ^ j) + (∑ i : Fin s, (p12.2.2 i) ^ j)
    set Jstd := (((boxK_dist ×ˢ boxS) ×ˢ (boxK_dist ×ˢ boxS)).filter eqStd).card
    -- Union bound over pairs (J₁, J₂) of k-subsets of Fin (s + k)
    have hunion_G : ((boxG ×ˢ boxG).filter eqP).card ≤ ((s + k) ^ (2 * k)) * Jstd := by
      set subs := (Finset.univ : Finset (Fin (s + k))).powersetCard k
      have hsubs_card : subs.card ≤ (s + k) ^ k := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact Nat.choose_le_pow (s + k) k
      have hcov : (boxG ×ˢ boxG).filter eqP ⊆
          (subs ×ˢ subs).biUnion (fun JJ =>
            (box ×ˢ box).filter (fun xy =>
              (∀ i ∈ JJ.1, ∀ j ∈ JJ.1, i ≠ j → xy.1 i % p ≠ xy.1 j % p) ∧
              (∀ i ∈ JJ.2, ∀ j ∈ JJ.2, i ≠ j → xy.2 i % p ≠ xy.2 j % p) ∧ eqP xy)) := by
        intro ⟨x, y⟩ hxy
        simp only [Finset.mem_filter, Finset.mem_product, boxG, isGood] at hxy
        rcases hxy with ⟨⟨⟨hx, J₁, hJ₁c, hJ₁d⟩, ⟨hy, J₂, hJ₂c, hJ₂d⟩⟩, heq⟩
        exact Finset.mem_biUnion.2 ⟨(J₁, J₂),
          Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hJ₁c⟩,
                                Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hJ₂c⟩⟩,
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hJ₁d, hJ₂d, heq⟩⟩
      have hfiber_le : ∀ JJ ∈ subs ×ˢ subs,
          ((box ×ˢ box).filter (fun xy =>
            (∀ i ∈ JJ.1, ∀ j ∈ JJ.1, i ≠ j → xy.1 i % p ≠ xy.1 j % p) ∧
            (∀ i ∈ JJ.2, ∀ j ∈ JJ.2, i ≠ j → xy.2 i % p ≠ xy.2 j % p) ∧ eqP xy)).card ≤ Jstd := by
        intro ⟨J₁, J₂⟩ hJJ
        have hJ₁c : J₁.card = k := (Finset.mem_powersetCard.1 (Finset.mem_product.1 hJJ).1).2
        have hJ₂c : J₂.card = k := (Finset.mem_powersetCard.1 (Finset.mem_product.1 hJJ).2).2
        -- Construct bijections e₁, e₂ : Fin k ⊕ Fin s ≃ Fin (s + k) mapping inl to J₁ (resp. J₂)
        have hcompl1 : (Finset.univ \ J₁).card = s := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ J₁), Finset.card_univ, Fintype.card_fin, hJ₁c]; omega
        have hcompl2 : (Finset.univ \ J₂).card = s := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ J₂), Finset.card_univ, Fintype.card_fin, hJ₂c]; omega
        let e₁K : Fin k ≃ J₁ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJ₁c])).symm
        let e₁S : Fin s ≃ (Finset.univ \ J₁ : Finset (Fin (s + k))) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl1])).symm
        let e₂K : Fin k ≃ J₂ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJ₂c])).symm
        let e₂S : Fin s ≃ (Finset.univ \ J₂ : Finset (Fin (s + k))) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl2])).symm
        let mapE : (Fin (s + k) → ℕ) × (Fin (s + k) → ℕ) → ((Fin k → ℕ) × (Fin s → ℕ)) × ((Fin k → ℕ) × (Fin s → ℕ)) :=
          fun xy => ((fun i => xy.1 (e₁K i).1, fun i => xy.1 (e₁S i).1),
                     (fun i => xy.2 (e₂K i).1, fun i => xy.2 (e₂S i).1))
        refine Finset.card_le_card_of_injOn mapE ?_ ?_
        · intro ⟨x, y⟩ hxy
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, box, Fintype.mem_piFinset] at hxy
          rcases hxy with ⟨⟨hx, hy⟩, hd1, hd2, heq⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, boxK_dist, boxK, boxS, Fintype.mem_piFinset, mapE, eqStd]
          refine ⟨⟨⟨⟨fun i => hx _, fun i₁ i₂ hne => hd1 _ (e₁K i₁).2 _ (e₁K i₂).2 (fun h => hne (e₁K.injective (Subtype.ext h)))⟩,
                    fun i => hx _⟩,
                   ⟨⟨fun i => hy _, fun i₁ i₂ hne => hd2 _ (e₂K i₁).2 _ (e₂K i₂).2 (fun h => hne (e₂K.injective (Subtype.ext h)))⟩,
                    fun i => hy _⟩⟩, fun j hj => ?_⟩
          have hsum_split : ∀ (z : Fin (s + k) → ℕ) (J : Finset (Fin (s + k)))
              (eK : Fin k ≃ J) (eS : Fin s ≃ (Finset.univ \ J : Finset (Fin (s + k)))),
              (∑ i : Fin k, (z (eK i).1) ^ j) + (∑ i : Fin s, (z (eS i).1) ^ j) = ∑ i : Fin (s + k), (z i) ^ j := by
            intro z J eK eS
            have h1 : ∑ i : Fin k, (z (eK i).1) ^ j = ∑ i ∈ J, (z i) ^ j := by
              rw [← Finset.sum_coe_sort J (fun i => (z i) ^ j)]
              exact Fintype.sum_equiv eK _ _ (fun _ => rfl)
            have h2 : ∑ i : Fin s, (z (eS i).1) ^ j = ∑ i ∈ Finset.univ \ J, (z i) ^ j := by
              rw [← Finset.sum_coe_sort (Finset.univ \ J) (fun i => (z i) ^ j)]
              exact Fintype.sum_equiv eS _ _ (fun _ => rfl)
            rw [h1, h2, add_comm, Finset.sum_sdiff (Finset.subset_univ J)]
          rw [hsum_split x J₁ e₁K e₁S, hsum_split y J₂ e₂K e₂S]
          exact heq j hj
        · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ hfeq
          simp only [mapE, Prod.mk.injEq] at hfeq
          ext i
          · by_cases hi : i ∈ J₁
            · have := congrFun hfeq.1.1 (e₁K.symm ⟨i, hi⟩)
              simpa using this
            · have hi' : i ∈ Finset.univ \ J₁ := Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩
              have := congrFun hfeq.1.2 (e₁S.symm ⟨i, hi'⟩)
              simpa using this
          · by_cases hi : i ∈ J₂
            · have := congrFun hfeq.2.1 (e₂K.symm ⟨i, hi⟩)
              simpa using this
            · have hi' : i ∈ Finset.univ \ J₂ := Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩
              have := congrFun hfeq.2.2 (e₂S.symm ⟨i, hi'⟩)
              simpa using this
      calc ((boxG ×ˢ boxG).filter eqP).card
          ≤ ((subs ×ˢ subs).biUnion _).card := Finset.card_le_card hcov
        _ ≤ ∑ JJ ∈ subs ×ˢ subs, ((box ×ˢ box).filter _).card := Finset.card_biUnion_le
        _ ≤ ∑ _JJ ∈ subs ×ˢ subs, Jstd := Finset.sum_le_sum hfiber_le
        _ = (subs.card * subs.card) * Jstd := by simp [Finset.card_product]
        _ ≤ ((s + k) ^ k * (s + k) ^ k) * Jstd := Nat.mul_le_mul_right _ (Nat.mul_le_mul hsubs_card hsubs_card)
        _ = (s + k) ^ (2 * k) * Jstd := by rw [← pow_add, two_mul]
    -- Bound Jstd via DFT + norm_sum_pow_le over residues mod p + hensel_lift_card_le + Jcount_shifted_le + Jcount_mod_le
    have hJstd_bound : (Jstd : ℝ) ≤ (k : ℝ) ^ k * (P : ℝ) ^ k * (p : ℝ) ^ (2 * s + k * (k - 1) / 2) * (Jcount s k (Finset.Icc 1 Q) : ℝ) := by
      -- Express Jstd via DFT on (Fin N)^k
      let Gp : (Fin k → Fin N) → ℂ := fun a =>
        ∑ u ∈ boxK_dist, Complex.exp (2 * Real.pi * Complex.I *
          (∑ j : Fin k, ((a j : ℕ) : ℂ) * ((∑ i : Fin k, (u i) ^ (j.1 + 1) : ℕ) : ℂ)) / (N : ℂ))
      -- Helper: for any A ⊆ I, (1/N^k) ∑_a ‖Gp a‖^2 * ‖dftSum k N A a‖^(2s) = count with v, y ∈ A^s
      have hdft_mix : ∀ A : Finset ℕ, A ⊆ I →
          let boxSA := Fintype.piFinset (fun _ : Fin s => A)
          ((((boxK_dist ×ˢ boxSA) ×ˢ (boxK_dist ×ˢ boxSA)).filter eqStd).card : ℝ) =
            (1 / (N : ℝ) ^ k) * ∑ a : Fin k → Fin N, ‖Gp a‖ ^ 2 * ‖dftSum k N A a‖ ^ (2 * s) := by
        intro A hAI
        set boxSA := Fintype.piFinset (fun _ : Fin s => A)
        have hsumC : ((∑ a : Fin k → Fin N, ‖Gp a‖ ^ 2 * ‖dftSum k N A a‖ ^ (2 * s) : ℝ) : ℂ) =
            (N : ℂ) ^ k * ((((boxK_dist ×ˢ boxSA) ×ˢ (boxK_dist ×ˢ boxSA)).filter eqStd).card : ℂ) := by
          rw [Complex.ofReal_sum]
          have hexp : ∀ a : Fin k → Fin N,
              ((‖Gp a‖ ^ 2 * ‖dftSum k N A a‖ ^ (2 * s) : ℝ) : ℂ) =
              ∑ p12 ∈ (boxK_dist ×ˢ boxSA) ×ˢ (boxK_dist ×ˢ boxSA),
                Complex.exp (2 * Real.pi * Complex.I *
                  (∑ j : Fin k, ((a j : ℕ) : ℂ) *
                    ((((∑ i : Fin k, (p12.1.1 i) ^ (j.1 + 1) : ℕ) + (∑ i : Fin s, (p12.1.2 i) ^ (j.1 + 1) : ℕ) : ℕ) : ℤ) -
                     (((∑ i : Fin k, (p12.2.1 i) ^ (j.1 + 1) : ℕ) + (∑ i : Fin s, (p12.2.2 i) ^ (j.1 + 1) : ℕ) : ℕ) : ℤ) : ℤ)) / (N : ℂ)) := by
            intro a
            have h1 : ((‖Gp a‖ ^ 2 * ‖dftSum k N A a‖ ^ (2 * s) : ℝ) : ℂ) =
                (Gp a * (dftSum k N A a) ^ s) * (starRingEnd ℂ (Gp a * (dftSum k N A a) ^ s)) := by
              rw [map_mul, map_pow]
              have hA1 : Gp a * starRingEnd ℂ (Gp a) = ((‖Gp a‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
              have hA2 : (dftSum k N A a) ^ s * (starRingEnd ℂ (dftSum k N A a)) ^ s = ((‖dftSum k N A a‖ ^ (2 * s) : ℝ) : ℂ) := by
                rw [← mul_pow, Complex.mul_conj, pow_mul, Complex.ofReal_pow, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
              calc ((‖Gp a‖ ^ 2 * ‖dftSum k N A a‖ ^ (2 * s) : ℝ) : ℂ)
                  = ((‖Gp a‖ ^ 2 : ℝ) : ℂ) * ((‖dftSum k N A a‖ ^ (2 * s) : ℝ) : ℂ) := by push_cast; ring
                _ = (Gp a * starRingEnd ℂ (Gp a)) * ((dftSum k N A a) ^ s * (starRingEnd ℂ (dftSum k N A a)) ^ s) := by rw [hA1, hA2]
                _ = (Gp a * (dftSum k N A a) ^ s) * (starRingEnd ℂ (Gp a) * (starRingEnd ℂ (dftSum k N A a)) ^ s) := by ring
            have hhalf : Gp a * (dftSum k N A a) ^ s =
                ∑ uv ∈ boxK_dist ×ˢ boxSA, Complex.exp (2 * Real.pi * Complex.I *
                  (∑ j : Fin k, ((a j : ℕ) : ℂ) *
                    (((∑ i : Fin k, (uv.1 i) ^ (j.1 + 1) : ℕ) + (∑ i : Fin s, (uv.2 i) ^ (j.1 + 1) : ℕ) : ℕ) : ℂ)) / (N : ℂ)) := by
              have hpow : (dftSum k N A a) ^ s =
                  ∑ v ∈ boxSA, Complex.exp (2 * Real.pi * Complex.I *
                    (∑ j : Fin k, ((a j : ℕ) : ℂ) * ((∑ i : Fin s, (v i) ^ (j.1 + 1) : ℕ) : ℂ)) / (N : ℂ)) := by
                unfold dftSum
                have h1p : (∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I * (∑ j : Fin k, ((a j : ℕ) : ℂ) * ((x ^ (j.1 + 1) : ℕ) : ℂ)) / (N : ℂ))) ^ s =
                    ∏ _i : Fin s, ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I * (∑ j : Fin k, ((a j : ℕ) : ℂ) * ((x ^ (j.1 + 1) : ℕ) : ℂ)) / (N : ℂ)) := by
                  simp [Finset.prod_const]
                rw [h1p, Finset.prod_univ_sum]
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [← Complex.exp_sum]; congr 1
                rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]
                congr 2; refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]; congr 1; push_cast; rfl
              rw [hpow, show Gp a = ∑ u ∈ boxK_dist, Complex.exp (2 * Real.pi * Complex.I *
                (∑ j : Fin k, ((a j : ℕ) : ℂ) * ((∑ i : Fin k, (u i) ^ (j.1 + 1) : ℕ) : ℂ)) / (N : ℂ)) from rfl,
                Finset.sum_mul_sum, ← Finset.sum_product']
              refine Finset.sum_congr rfl fun uv _ => ?_
              rw [← Complex.exp_add]; congr 1
              rw [← add_div, ← mul_add, ← Finset.sum_add_distrib]
              congr 2; refine Finset.sum_congr rfl fun j _ => by push_cast; ring
            rw [h1, hhalf, map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
            refine Finset.sum_congr rfl fun p12 _ => ?_
            rw [← Complex.exp_conj, ← Complex.exp_add]
            congr 1
            simp only [map_div₀, map_mul, map_sum, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast]
            rw [show 2 * (Real.pi : ℂ) * -Complex.I *
                (∑ j : Fin k, ((a j : ℕ) : ℂ) * (((∑ i : Fin k, (p12.2.1 i) ^ (j.1 + 1) : ℕ) + (∑ i : Fin s, (p12.2.2 i) ^ (j.1 + 1) : ℕ) : ℕ) : ℂ)) / (N : ℂ) =
                -(2 * (Real.pi : ℂ) * Complex.I *
                  (∑ j : Fin k, ((a j : ℕ) : ℂ) * (((∑ i : Fin k, (p12.2.1 i) ^ (j.1 + 1) : ℕ) + (∑ i : Fin s, (p12.2.2 i) ^ (j.1 + 1) : ℕ) : ℕ) : ℂ)) / (N : ℂ)) by ring,
              ← sub_eq_add_neg, ← sub_div, ← mul_sub, ← Finset.sum_sub_distrib]
            congr 2; refine Finset.sum_congr rfl fun j _ => by push_cast; ring
          simp_rw [hexp]; rw [Finset.sum_comm]
          have hinner : ∀ p12 ∈ (boxK_dist ×ˢ boxSA) ×ˢ (boxK_dist ×ˢ boxSA),
              (∑ a : Fin k → Fin N, Complex.exp (2 * Real.pi * Complex.I *
                (∑ j : Fin k, ((a j : ℕ) : ℂ) *
                  ((((∑ i : Fin k, (p12.1.1 i) ^ (j.1 + 1) : ℕ) + (∑ i : Fin s, (p12.1.2 i) ^ (j.1 + 1) : ℕ) : ℕ) : ℤ) -
                   (((∑ i : Fin k, (p12.2.1 i) ^ (j.1 + 1) : ℕ) + (∑ i : Fin s, (p12.2.2 i) ^ (j.1 + 1) : ℕ) : ℕ) : ℤ) : ℤ)) / (N : ℂ))) =
              if eqStd p12 then (N : ℂ) ^ k else 0 := by
            intro p12 hp12
            let v : Fin k → ℤ := fun j =>
              (((∑ i : Fin k, (p12.1.1 i) ^ (j.1 + 1) : ℕ) + (∑ i : Fin s, (p12.1.2 i) ^ (j.1 + 1) : ℕ) : ℕ) : ℤ) -
              (((∑ i : Fin k, (p12.2.1 i) ^ (j.1 + 1) : ℕ) + (∑ i : Fin s, (p12.2.2 i) ^ (j.1 + 1) : ℕ) : ℕ) : ℤ)
            have hv : ∀ j : Fin k, |v j| < (N : ℤ) := fun j => by
              have hbd : ∀ (u : Fin k → ℕ) (w : Fin s → ℕ), u ∈ boxK_dist → w ∈ boxSA →
                  (∑ i : Fin k, (u i) ^ (j.1 + 1)) + (∑ i : Fin s, (w i) ^ (j.1 + 1)) ≤ (s + k) * P ^ k := by
                intro u w hu hw
                have hu' := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hu).1
                have hw' := Fintype.mem_piFinset.1 hw
                have h1 : ∑ i : Fin k, (u i) ^ (j.1 + 1) ≤ k * P ^ k := by
                  calc _ ≤ ∑ _i : Fin k, P ^ k := Finset.sum_le_sum fun i _ =>
                        (Nat.pow_le_pow_left (Finset.mem_Icc.1 (hu' i)).2 _).trans (Nat.pow_le_pow_right hP1 (by omega))
                    _ = k * P ^ k := by simp
                have h2 : ∑ i : Fin s, (w i) ^ (j.1 + 1) ≤ s * P ^ k := by
                  calc _ ≤ ∑ _i : Fin s, P ^ k := Finset.sum_le_sum fun i _ =>
                        (Nat.pow_le_pow_left (Finset.mem_Icc.1 (hAI (hw' i))).2 _).trans (Nat.pow_le_pow_right hP1 (by omega))
                    _ = s * P ^ k := by simp
                nlinarith
              have h1 := hbd p12.1.1 p12.1.2 (Finset.mem_product.1 (Finset.mem_product.1 hp12).1).1 (Finset.mem_product.1 (Finset.mem_product.1 hp12).1).2
              have h2 := hbd p12.2.1 p12.2.2 (Finset.mem_product.1 (Finset.mem_product.1 hp12).2).1 (Finset.mem_product.1 (Finset.mem_product.1 hp12).2).2
              have h1Z : (((∑ i : Fin k, (p12.1.1 i) ^ (j.1 + 1)) + (∑ i : Fin s, (p12.1.2 i) ^ (j.1 + 1)) : ℕ) : ℤ) ≤ (((s + k) * P ^ k : ℕ) : ℤ) := by exact_mod_cast h1
              have h2Z : (((∑ i : Fin k, (p12.2.1 i) ^ (j.1 + 1)) + (∑ i : Fin s, (p12.2.2 i) ^ (j.1 + 1)) : ℕ) : ℤ) ≤ (((s + k) * P ^ k : ℕ) : ℤ) := by exact_mod_cast h2
              have hN' : 2 * ((s + k) * P ^ k) + 1 ≤ N := by simp only [N]; linarith
              have hNZ : 2 * (((s + k) * P ^ k : ℕ) : ℤ) + 1 ≤ (N : ℤ) := by exact_mod_cast hN'
              simp only [v]; rw [abs_lt]; constructor <;> linarith
            rw [dft_orthog_kd k N hN1 v hv]
            have hiff : (∀ j : Fin k, v j = 0) ↔ eqStd p12 := by
              constructor
              · intro h j hj
                have hj' := Finset.mem_Icc.1 hj
                have h0 := h ⟨j - 1, by omega⟩
                simp only [v, sub_eq_zero, Nat.sub_add_cancel hj'.1] at h0
                exact_mod_cast h0
              · intro h j
                simp only [v, sub_eq_zero]
                exact_mod_cast h (j.1 + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
            by_cases hc : ∀ j : Fin k, v j = 0
            · rw [if_pos hc, if_pos (hiff.1 hc)]
            · rw [if_neg hc, if_neg (mt hiff.2 hc)]
          rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          ring
        have hsumR : (∑ a : Fin k → Fin N, ‖Gp a‖ ^ 2 * ‖dftSum k N A a‖ ^ (2 * s)) =
            (N : ℝ) ^ k * ((((boxK_dist ×ˢ boxSA) ×ˢ (boxK_dist ×ˢ boxSA)).filter eqStd).card : ℝ) := by
          have hre := congrArg Complex.re hsumC
          have hr : ((N : ℂ) ^ k * ((((boxK_dist ×ˢ boxSA) ×ˢ (boxK_dist ×ˢ boxSA)).filter eqStd).card : ℂ)).re =
              (N : ℝ) ^ k * ((((boxK_dist ×ˢ boxSA) ×ˢ (boxK_dist ×ˢ boxSA)).filter eqStd).card : ℝ) := by
            have : ((N : ℂ) ^ k * ((((boxK_dist ×ˢ boxSA) ×ˢ (boxK_dist ×ˢ boxSA)).filter eqStd).card : ℂ)) =
                ((((N : ℝ) ^ k * ((((boxK_dist ×ˢ boxSA) ×ˢ (boxK_dist ×ˢ boxSA)).filter eqStd).card : ℝ)) : ℝ) : ℂ) := by
              push_cast; ring
            rw [this, Complex.ofReal_re]
          rw [Complex.ofReal_re, hr] at hre; exact hre
        rw [hsumR]; field_simp [hN_pos.ne']
      -- Split dftSum k N I a = ∑_{b ∈ range p} dftSum k N (A b) a and apply norm_sum_pow_le
      let Ab : ℕ → Finset ℕ := fun b => I.filter (fun x => x % p = b)
      have hdft_split : ∀ a : Fin k → Fin N, dftSum k N I a = ∑ b ∈ Finset.range p, dftSum k N (Ab b) a := fun a => by
        unfold dftSum
        rw [← Finset.sum_biUnion]
        · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Ab, Finset.mem_filter]
          exact ⟨fun hx => ⟨x % p, Nat.mod_lt x hp_pos, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
        · intro b₁ _ b₂ _ hne
          exact Finset.disjoint_filter.2 fun _ _ h1 h2 => hne (h1.symm.trans h2)
      -- Handle s = 0 separately? Wait: in our induction s ≥ k^2 ≥ 9, or handle s = 0 too!
      by_cases hs0 : s = 0
      · subst hs0
        -- When s = 0, Jcount 0 k (Icc 1 Q) = 1 and Jstd ≤ P^k * k^k * p^(k*(k-1)/2) directly by hensel_lift_card_le!
        have hJ0 : Jcount 0 k (Finset.Icc 1 Q) = 1 := by
          simp [Jcount, Fintype.piFinset]
        have hJstd0 : Jstd ≤ P ^ k * (k ^ k * p ^ (k * (k - 1) / 2)) := by
          -- Each (u, w) in boxK_dist × boxK_dist with ∑ u^j = ∑ w^j satisfies p^j | (∑ w^j - ∑ u^j)
          have hle : Jstd ≤ ∑ u ∈ boxK_dist, (boxK.filter (fun w => ∀ j ∈ Finset.Icc 1 k,
              ((p : ℤ) ^ j) ∣ ((∑ i : Fin k, ((w i : ℤ) - 0) ^ j) - (∑ i : Fin k, ((u i : ℤ) - 0) ^ j)))).card := by
            have hmap : (((boxK_dist ×ˢ boxS) ×ˢ (boxK_dist ×ˢ boxS)).filter eqStd).card ≤
                (boxK_dist.biUnion (fun u => (boxK.filter (fun w => ∀ j ∈ Finset.Icc 1 k,
                  ((p : ℤ) ^ j) ∣ ((∑ i : Fin k, ((w i : ℤ) - 0) ^ j) - (∑ i : Fin k, ((u i : ℤ) - 0) ^ j)))).image (fun w => (u, w)))).card := by
              refine Finset.card_le_card_of_injOn (fun p12 => (p12.1.1, p12.2.1)) ?_ ?_
              · intro p12 hp12
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, eqStd, Finset.sum_empty, add_zero] at hp12
                refine Finset.mem_biUnion.2 ⟨p12.1.1, hp12.1.1.1, Finset.mem_image.2 ⟨p12.2.1, ?_, rfl⟩⟩
                simp only [Finset.mem_filter]
                refine ⟨(Finset.mem_filter.1 hp12.1.2.1).1, fun j hj => ?_⟩
                have hEqZ : (∑ i : Fin k, (p12.1.1 i : ℤ) ^ j) = ∑ i : Fin k, (p12.2.1 i : ℤ) ^ j := by
                  exact_mod_cast hp12.2 j hj
                simp only [sub_zero]
                rw [hEqZ, sub_self]
                exact dvd_zero _
              · intro p1 _ p2 _ heq
                simp only [Prod.mk.injEq] at heq
                exact Prod.ext (Prod.ext heq.1 (funext fun i => i.elim0)) (Prod.ext heq.2 (funext fun i => i.elim0))
            refine hmap.trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ => Finset.card_image_le))
          have hcard_u : boxK_dist.card ≤ P ^ k :=
            (Finset.card_filter_le _ _).trans (by simp [boxK, Fintype.card_piFinset, I, Nat.card_Icc])
          calc Jstd
              ≤ ∑ u ∈ boxK_dist, (boxK.filter (fun w => ∀ j ∈ Finset.Icc 1 k,
                  ((p : ℤ) ^ j) ∣ ((∑ i : Fin k, ((w i : ℤ) - 0) ^ j) - (∑ i : Fin k, ((u i : ℤ) - 0) ^ j)))).card := hle
            _ ≤ ∑ _u ∈ boxK_dist, (k ^ k * p ^ (k * (k - 1) / 2)) := Finset.sum_le_sum fun u hu => by
                  have hu_inj : Function.Injective (fun i : Fin k => (u i : ZMod p)) := fun i₁ i₂ heq => by
                    by_contra hne
                    have hd := (Finset.mem_filter.1 hu).2 i₁ i₂ hne
                    have hv := congrArg ZMod.val heq
                    simp only [ZMod.val_natCast] at hv; exact hd hv
                  convert hensel_lift_card_le k p P (by omega) hkp hPp 0 u hu_inj
            _ = boxK_dist.card * (k ^ k * p ^ (k * (k - 1) / 2)) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ P ^ k * (k ^ k * p ^ (k * (k - 1) / 2)) := Nat.mul_le_mul_right _ hcard_u
        rw [hJ0, Nat.cast_one, mul_one, mul_zero, zero_add]
        have hJstd0R : (Jstd : ℝ) ≤ (P : ℝ) ^ k * ((k : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2)) := by exact_mod_cast hJstd0
        linarith
      · -- s ≥ 1: apply norm_sum_pow_le with m = 2 * s ≥ 2
        have h2s1 : 1 ≤ 2 * s := by omega
        have hJstd_p : (Jstd : ℝ) ≤ (p : ℝ) ^ (2 * s - 1) * ∑ b ∈ Finset.range p,
            ((((boxK_dist ×ˢ Fintype.piFinset (fun _ : Fin s => Ab b)) ×ˢ
               (boxK_dist ×ˢ Fintype.piFinset (fun _ : Fin s => Ab b))).filter eqStd).card : ℝ) := by
          rw [hdft_mix I Finset.Subset.rfl]
          have h1 : ∑ a : Fin k → Fin N, ‖Gp a‖ ^ 2 * ‖dftSum k N I a‖ ^ (2 * s) ≤
              ∑ a : Fin k → Fin N, ‖Gp a‖ ^ 2 * ((p : ℝ) ^ (2 * s - 1) * ∑ b ∈ Finset.range p, ‖dftSum k N (Ab b) a‖ ^ (2 * s)) := by
            refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [hdft_split a]
            simpa [Finset.card_range] using norm_sum_pow_le (Finset.range p) (fun b => dftSum k N (Ab b) a) (2 * s) h2s1
          calc (1 / (N : ℝ) ^ k) * ∑ a : Fin k → Fin N, ‖Gp a‖ ^ 2 * ‖dftSum k N I a‖ ^ (2 * s)
              ≤ (1 / (N : ℝ) ^ k) * ∑ a : Fin k → Fin N, ‖Gp a‖ ^ 2 * ((p : ℝ) ^ (2 * s - 1) * ∑ b ∈ Finset.range p, ‖dftSum k N (Ab b) a‖ ^ (2 * s)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (p : ℝ) ^ (2 * s - 1) * ∑ b ∈ Finset.range p, ((1 / (N : ℝ) ^ k) * ∑ a : Fin k → Fin N, ‖Gp a‖ ^ 2 * ‖dftSum k N (Ab b) a‖ ^ (2 * s)) := by
                have hinner_eq : ∑ a : Fin k → Fin N, ‖Gp a‖ ^ 2 * ((p : ℝ) ^ (2 * s - 1) * ∑ b ∈ Finset.range p, ‖dftSum k N (Ab b) a‖ ^ (2 * s)) =
                    (p : ℝ) ^ (2 * s - 1) * ∑ b ∈ Finset.range p, ∑ a : Fin k → Fin N, ‖Gp a‖ ^ 2 * ‖dftSum k N (Ab b) a‖ ^ (2 * s) := by
                  calc ∑ a : Fin k → Fin N, ‖Gp a‖ ^ 2 * ((p : ℝ) ^ (2 * s - 1) * ∑ b ∈ Finset.range p, ‖dftSum k N (Ab b) a‖ ^ (2 * s))
                      = ∑ a : Fin k → Fin N, ∑ b ∈ Finset.range p, (p : ℝ) ^ (2 * s - 1) * (‖Gp a‖ ^ 2 * ‖dftSum k N (Ab b) a‖ ^ (2 * s)) :=
                        Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
                    _ = ∑ b ∈ Finset.range p, ∑ a : Fin k → Fin N, (p : ℝ) ^ (2 * s - 1) * (‖Gp a‖ ^ 2 * ‖dftSum k N (Ab b) a‖ ^ (2 * s)) :=
                        Finset.sum_comm
                    _ = (p : ℝ) ^ (2 * s - 1) * ∑ b ∈ Finset.range p, ∑ a : Fin k → Fin N, ‖Gp a‖ ^ 2 * ‖dftSum k N (Ab b) a‖ ^ (2 * s) := by
                        simp_rw [← Finset.mul_sum]
                rw [hinner_eq, ← Finset.mul_sum]; ring
            _ = (p : ℝ) ^ (2 * s - 1) * ∑ b ∈ Finset.range p,
                ((((boxK_dist ×ˢ Fintype.piFinset (fun _ : Fin s => Ab b)) ×ˢ
                   (boxK_dist ×ˢ Fintype.piFinset (fun _ : Fin s => Ab b))).filter eqStd).card : ℝ) := by
                congr 1; refine Finset.sum_congr rfl fun b _ => (hdft_mix (Ab b) (Finset.filter_subset _ _)).symm
        -- For each b ∈ range p, bound the b-th fiber by P^k * (k^k * p^(k*(k-1)/2)) * Jcount s k (Icc 1 Q)
        have hfiber_b : ∀ b ∈ Finset.range p,
            (((boxK_dist ×ˢ Fintype.piFinset (fun _ : Fin s => Ab b)) ×ˢ
              (boxK_dist ×ˢ Fintype.piFinset (fun _ : Fin s => Ab b))).filter eqStd).card ≤
            P ^ k * (k ^ k * p ^ (k * (k - 1) / 2)) * Jcount s k (Finset.Icc 1 Q) := by
          intro b _
          set boxSb := Fintype.piFinset (fun _ : Fin s => Ab b)
          -- For any ((u, v), (w, y)) in the filtered set, p^j ∣ ∑ (w i - b)^j - ∑ (u i - b)^j for 1 ≤ j ≤ k!
          have hcong : ∀ p12 ∈ ((boxK_dist ×ˢ boxSb) ×ˢ (boxK_dist ×ˢ boxSb)).filter eqStd,
              ∀ j ∈ Finset.Icc 1 k,
                ((p : ℤ) ^ j) ∣ ((∑ i : Fin k, ((p12.2.1 i : ℤ) - (b : ℤ)) ^ j) - (∑ i : Fin k, ((p12.1.1 i : ℤ) - (b : ℤ)) ^ j)) := by
            intro ⟨⟨u, v⟩, ⟨w, y⟩⟩ hp12 j hj
            have hp12' := Finset.mem_filter.1 hp12
            have hv := Fintype.mem_piFinset.1 (Finset.mem_product.1 (Finset.mem_product.1 hp12'.1).1).2
            have hy := Fintype.mem_piFinset.1 (Finset.mem_product.1 (Finset.mem_product.1 hp12'.1).2).2
            -- Shift equality ∑ (u i - b)^j + ∑ (v i - b)^j = ∑ (w i - b)^j + ∑ (y i - b)^j
            have hsh : (∑ i : Fin k, ((u i : ℤ) - (b : ℤ)) ^ j) + (∑ i : Fin s, ((v i : ℤ) - (b : ℤ)) ^ j) =
                (∑ i : Fin k, ((w i : ℤ) - (b : ℤ)) ^ j) + (∑ i : Fin s, ((y i : ℤ) - (b : ℤ)) ^ j) := by
              have hexp : ∀ {m : ℕ} (z : Fin m → ℕ),
                  ∑ i : Fin m, ((z i : ℤ) - (b : ℤ)) ^ j =
                  ∑ r ∈ Finset.range (j + 1), (-(b : ℤ)) ^ (j - r) * (j.choose r : ℤ) * (∑ i : Fin m, (z i : ℤ) ^ r) := fun z => by
                simp_rw [sub_eq_add_neg, add_pow]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              rw [hexp u, hexp v, hexp w, hexp y, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r hr => ?_
              have hrj : r ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
              rw [← mul_add, ← mul_add]; congr 1
              by_cases hr0 : r = 0
              · subst hr0; simp
              · have := hp12'.2 r (Finset.mem_Icc.2 ⟨by omega, hrj.trans (Finset.mem_Icc.1 hj).2⟩)
                exact_mod_cast this
            have hdvd_vy : ((p : ℤ) ^ j) ∣ ((∑ i : Fin s, ((v i : ℤ) - (b : ℤ)) ^ j) - (∑ i : Fin s, ((y i : ℤ) - (b : ℤ)) ^ j)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.dvd_sum fun i _ => dvd_sub ?_ ?_
              · have hm : v i % p = b := (Finset.mem_filter.1 (hv i)).2
                have hd : (p : ℤ) ∣ ((v i : ℤ) - (b : ℤ)) := by
                  refine ⟨(v i / p : ℕ), ?_⟩
                  have hdm := Nat.div_add_mod (v i) p; rw [hm] at hdm
                  have hZ : ((p * (v i / p) + b : ℕ) : ℤ) = (v i : ℤ) := by exact_mod_cast hdm
                  rw [Nat.cast_add, Nat.cast_mul] at hZ; linarith
                exact pow_dvd_pow_of_dvd hd j
              · have hm : y i % p = b := (Finset.mem_filter.1 (hy i)).2
                have hd : (p : ℤ) ∣ ((y i : ℤ) - (b : ℤ)) := by
                  refine ⟨(y i / p : ℕ), ?_⟩
                  have hdm := Nat.div_add_mod (y i) p; rw [hm] at hdm
                  have hZ : ((p * (y i / p) + b : ℕ) : ℤ) = (y i : ℤ) := by exact_mod_cast hdm
                  rw [Nat.cast_add, Nat.cast_mul] at hZ; linarith
                exact pow_dvd_pow_of_dvd hd j
            have heq_sub : (∑ i : Fin k, ((w i : ℤ) - (b : ℤ)) ^ j) - (∑ i : Fin k, ((u i : ℤ) - (b : ℤ)) ^ j) =
                (∑ i : Fin s, ((v i : ℤ) - (b : ℤ)) ^ j) - (∑ i : Fin s, ((y i : ℤ) - (b : ℤ)) ^ j) := by linarith
            rwa [heq_sub]
          -- Group by (u, w): for fixed u ∈ boxK_dist, at most k^k * p^(k*(k-1)/2) valid w, and for each (u, w), at most Jcount s k (Ab b) ≤ Jcount s k (Icc 1 Q) pairs (v, y)
          set validPairs := boxK_dist.biUnion (fun u =>
            (boxK.filter (fun w => ∀ j ∈ Finset.Icc 1 k,
              ((p : ℤ) ^ j) ∣ ((∑ i : Fin k, ((w i : ℤ) - (b : ℤ)) ^ j) - (∑ i : Fin k, ((u i : ℤ) - (b : ℤ)) ^ j)))).image (fun w => (u, w)))
          have hvalid_card : validPairs.card ≤ P ^ k * (k ^ k * p ^ (k * (k - 1) / 2)) := by
            have hcard_u : boxK_dist.card ≤ P ^ k :=
              (Finset.card_filter_le _ _).trans (by simp [boxK, Fintype.card_piFinset, I, Nat.card_Icc])
            calc validPairs.card
                ≤ ∑ u ∈ boxK_dist, ((boxK.filter (fun w => ∀ j ∈ Finset.Icc 1 k,
                    ((p : ℤ) ^ j) ∣ ((∑ i : Fin k, ((w i : ℤ) - (b : ℤ)) ^ j) - (∑ i : Fin k, ((u i : ℤ) - (b : ℤ)) ^ j)))).image (fun w => (u, w))).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _u ∈ boxK_dist, (k ^ k * p ^ (k * (k - 1) / 2)) := Finset.sum_le_sum fun u hu => Finset.card_image_le.trans (by
                    have hu_inj : Function.Injective (fun i : Fin k => (u i : ZMod p)) := fun i₁ i₂ heq => by
                      by_contra hne
                      have hd := (Finset.mem_filter.1 hu).2 i₁ i₂ hne
                      have hv := congrArg ZMod.val heq
                      simp only [ZMod.val_natCast] at hv; exact hd hv
                    convert hensel_lift_card_le k p P (by omega) hkp hPp (b : ℤ) u hu_inj)
              _ = boxK_dist.card * (k ^ k * p ^ (k * (k - 1) / 2)) := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ P ^ k * (k ^ k * p ^ (k * (k - 1) / 2)) := Nat.mul_le_mul_right _ hcard_u
          have hcov_b : ((boxK_dist ×ˢ boxSb) ×ˢ (boxK_dist ×ˢ boxSb)).filter eqStd ⊆
              validPairs.biUnion (fun uw =>
                ((boxSb ×ˢ boxSb).filter (fun vy => ∀ j : Fin k,
                  ((∑ i : Fin s, (vy.1 i) ^ (j.1 + 1) : ℕ) : ℤ) - ((∑ i : Fin s, (vy.2 i) ^ (j.1 + 1) : ℕ) : ℤ) =
                  ((∑ i : Fin k, (uw.2 i) ^ (j.1 + 1) : ℕ) : ℤ) - ((∑ i : Fin k, (uw.1 i) ^ (j.1 + 1) : ℕ) : ℤ))).image
                  (fun vy => ((uw.1, vy.1), (uw.2, vy.2)))) := by
            intro ⟨⟨u, v⟩, ⟨w, y⟩⟩ hmem
            have hmem' := Finset.mem_filter.1 hmem
            refine Finset.mem_biUnion.2 ⟨(u, w), ?_, Finset.mem_image.2 ⟨(v, y), ?_, rfl⟩⟩
            · exact Finset.mem_biUnion.2 ⟨u, (Finset.mem_product.1 (Finset.mem_product.1 hmem'.1).1).1,
                Finset.mem_image.2 ⟨w, by simp only [Finset.mem_filter]; exact ⟨(Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_product.1 hmem'.1).2).1).1, hcong _ hmem⟩, rfl⟩⟩
            · refine Finset.mem_filter.2 ⟨Finset.mem_product.2
                ⟨(Finset.mem_product.1 (Finset.mem_product.1 hmem'.1).1).2,
                 (Finset.mem_product.1 (Finset.mem_product.1 hmem'.1).2).2⟩, fun j => ?_⟩
              have hj := hmem'.2 (j.1 + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
              have hjZ : ((∑ i : Fin k, (u i) ^ (j.1 + 1) : ℕ) : ℤ) + ((∑ i : Fin s, (v i) ^ (j.1 + 1) : ℕ) : ℤ) =
                  ((∑ i : Fin k, (w i) ^ (j.1 + 1) : ℕ) : ℤ) + ((∑ i : Fin s, (y i) ^ (j.1 + 1) : ℕ) : ℤ) := by
                exact_mod_cast hj
              linarith
          have hJ_Ab : Jcount s k (Ab b) ≤ Jcount s k (Finset.Icc 1 Q) :=
            Jcount_mod_le s k P p b hp_pos (Ab b) (fun x hx => (Finset.mem_Icc.1 (Finset.mem_filter.1 hx).1).2)
              (fun x hx => (Finset.mem_filter.1 hx).2)
          calc (((boxK_dist ×ˢ boxSb) ×ˢ (boxK_dist ×ˢ boxSb)).filter eqStd).card
              ≤ (validPairs.biUnion _).card := Finset.card_le_card hcov_b
            _ ≤ ∑ uw ∈ validPairs, ((boxSb ×ˢ boxSb).filter _).card :=
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
            _ ≤ ∑ _uw ∈ validPairs, Jcount s k (Finset.Icc 1 Q) :=
                Finset.sum_le_sum fun uw _ => (Jcount_shifted_le s k (Ab b) _).trans hJ_Ab
            _ = validPairs.card * Jcount s k (Finset.Icc 1 Q) := by simp
            _ ≤ P ^ k * (k ^ k * p ^ (k * (k - 1) / 2)) * Jcount s k (Finset.Icc 1 Q) :=
                Nat.mul_le_mul_right _ hvalid_card
        calc (Jstd : ℝ)
            ≤ (p : ℝ) ^ (2 * s - 1) * ∑ _b ∈ Finset.range p,
                ((P : ℝ) ^ k * ((k : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2)) * (Jcount s k (Finset.Icc 1 Q) : ℝ)) := by
              refine hJstd_p.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb => ?_) (by positivity))
              exact_mod_cast hfiber_b b hb
          _ = (p : ℝ) ^ (2 * s - 1) * ((p : ℝ) * ((P : ℝ) ^ k * ((k : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2)) * (Jcount s k (Finset.Icc 1 Q) : ℝ))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = (k : ℝ) ^ k * (P : ℝ) ^ k * ((p : ℝ) ^ (2 * s - 1) * (p : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2)) * (Jcount s k (Finset.Icc 1 Q) : ℝ) := by ring
          _ = (k : ℝ) ^ k * (P : ℝ) ^ k * (p : ℝ) ^ (2 * s + k * (k - 1) / 2) * (Jcount s k (Finset.Icc 1 Q) : ℝ) := by
              rw [← pow_succ, Nat.sub_add_cancel h2s1, ← pow_add]
    have h1 : (((boxG ×ˢ boxG).filter eqP).card : ℝ) ≤ ((s + k : ℝ) ^ (2 * k)) * (Jstd : ℝ) := by
      exact_mod_cast hunion_G
    calc (((boxG ×ˢ boxG).filter eqP).card : ℝ)
        ≤ (s + k : ℝ) ^ (2 * k) * ((k : ℝ) ^ k * (P : ℝ) ^ k * (p : ℝ) ^ (2 * s + k * (k - 1) / 2) * (Jcount s k (Finset.Icc 1 Q) : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left hJstd_bound (by positivity))
      _ = (s + k : ℝ) ^ (2 * k) * (k : ℝ) ^ k * (P : ℝ) ^ k * (p : ℝ) ^ (2 * s + k * (k - 1) / 2) * (Jcount s k (Finset.Icc 1 Q) : ℝ) := by ring
  -- Part B: Bound J_bad = ((boxB ×ˢ boxB).filter eqP).card
  have hBad_bound : (((boxB ×ˢ boxB).filter eqP).card : ℝ) ≤
      (p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * (s + k)) * (Q : ℝ) ^ (2 * k) *
      (Jcount s k (Finset.Icc 1 Q) : ℝ) := by
    let Br : (Fin (k - 1) → Fin p) → Finset ℕ := fun r =>
      I.filter (fun z => ∃ t : Fin (k - 1), z % p = (r t).1)
    -- Every x ∈ boxB has image of (x · % p) of size ≤ k - 1, hence covered by some r : Fin (k - 1) → Fin p
    have hbad_cov : ∀ x ∈ boxB, ∃ r : Fin (k - 1) → Fin p, x ∈ Fintype.piFinset (fun _ : Fin (s + k) => Br r) := by
      intro x hx
      have hx' := Finset.mem_filter.1 hx
      set img := (Finset.univ : Finset (Fin (s + k))).image (fun i => (⟨x i % p, Nat.mod_lt _ hp_pos⟩ : Fin p))
      have himg_le : img.card ≤ k - 1 := by
        by_contra hgt
        push Not at hgt
        have hge : k ≤ img.card := by omega
        rcases Finset.exists_subset_card_eq hge with ⟨S, hSsub, hScard⟩
        -- Choose one preimage in Fin (s + k) for each element of S
        have hpre : ∀ a ∈ S, ∃ i : Fin (s + k), (⟨x i % p, Nat.mod_lt _ hp_pos⟩ : Fin p) = a := fun a ha => by
          rcases Finset.mem_image.1 (hSsub ha) with ⟨i, _, hi⟩
          exact ⟨i, hi⟩
        let J := S.attach.image (fun a => Classical.choose (hpre a.1 a.2))
        have hJ_card : J.card = k := by
          rw [Finset.card_image_of_injOn]
          · simp [hScard]
          · intro a₁ _ a₂ _ heq
            have h1 := Classical.choose_spec (hpre a₁.1 a₁.2)
            have h2 := Classical.choose_spec (hpre a₂.1 a₂.2)
            have heq' : Classical.choose (hpre a₁.1 a₁.2) = Classical.choose (hpre a₂.1 a₂.2) := heq
            rw [heq'] at h1; exact Subtype.ext (h1.symm.trans h2)
        have hJ_dist : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → x i % p ≠ x j % p := by
          intro i hi j hj hne hmod
          rcases Finset.mem_image.1 hi with ⟨a₁, _, rfl⟩
          rcases Finset.mem_image.1 hj with ⟨a₂, _, rfl⟩
          have h1 := Classical.choose_spec (hpre a₁.1 a₁.2)
          have h2 := Classical.choose_spec (hpre a₂.1 a₂.2)
          have ha : a₁ = a₂ := Subtype.ext (by
            rw [← h1, ← h2]; exact Fin.ext hmod)
          subst ha; exact hne rfl
        exact hx'.2 ⟨J, hJ_card, hJ_dist⟩
      have himg_ne : img.Nonempty := by
        have hne_fin : Nonempty (Fin (s + k)) := ⟨⟨0, by omega⟩⟩
        exact Finset.Nonempty.image Finset.univ_nonempty _
      rcases himg_ne with ⟨a₀, ha₀⟩
      have hkm1 : 1 ≤ k - 1 := by omega
      -- Enumerate img using Fin img.card ≃ img and pad with a₀
      let eImg : Fin img.card ≃ img := (Fintype.equivFinOfCardEq (by simp)).symm
      let r : Fin (k - 1) → Fin p := fun t => if h : t.1 < img.card then (eImg ⟨t.1, h⟩).1 else a₀
      refine ⟨r, Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2 ⟨Fintype.mem_piFinset.1 hx'.1 i, ?_⟩⟩
      have hmem : (⟨x i % p, Nat.mod_lt _ hp_pos⟩ : Fin p) ∈ img :=
        Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
      let idx := eImg.symm ⟨⟨x i % p, Nat.mod_lt _ hp_pos⟩, hmem⟩
      refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 himg_le⟩, ?_⟩
      simp only [r, dif_pos idx.2]
      have hval := congrArg (fun z : img => z.1.1) (eImg.apply_symm_apply ⟨⟨x i % p, Nat.mod_lt _ hp_pos⟩, hmem⟩)
      exact hval.symm
    -- Bound Jcount (s + k) k (Br r) for any r : Fin (k - 1) → Fin p
    have hBr_bound : ∀ r : Fin (k - 1) → Fin p,
        (Jcount (s + k) k (Br r) : ℝ) ≤ (k : ℝ) ^ (2 * (s + k)) * (Q : ℝ) ^ (2 * k) * (Jcount s k (Finset.Icc 1 Q) : ℝ) := by
      intro r
      -- Write Br r as disjoint union over unique residues S_r = univ.image r (size ≤ k - 1 ≤ k)
      set Sr := (Finset.univ : Finset (Fin (k - 1))).image r
      have hSr_card : Sr.card ≤ k := (Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      let Ab : Fin p → Finset ℕ := fun b => I.filter (fun z => z % p = b.1)
      have hBr_eq : Br r = Sr.biUnion Ab := by
        ext z; simp only [Br, Finset.mem_filter, Finset.mem_biUnion, Sr, Finset.mem_image, Finset.mem_univ, true_and, Ab]
        constructor
        · rintro ⟨hz, t, ht⟩; exact ⟨r t, ⟨t, rfl⟩, hz, ht⟩
        · rintro ⟨b, ⟨t, rfl⟩, hz, ht⟩; exact ⟨hz, t, ht⟩
      have hAb_disj : Set.PairwiseDisjoint (Sr : Set (Fin p)) Ab := fun b₁ _ b₂ _ hne =>
        Finset.disjoint_filter.2 fun _ _ h1 h2 => hne (Fin.ext (h1.symm.trans h2))
      have hdft_Br : ∀ a : Fin k → Fin N, dftSum k N (Br r) a = ∑ b ∈ Sr, dftSum k N (Ab b) a := fun a => by
        unfold dftSum; rw [hBr_eq, Finset.sum_biUnion hAb_disj]
      have hAb_card : ∀ b : Fin p, (Ab b).card ≤ Q := fun b => by
        have hinj : Set.InjOn (fun z => z / p) (Ab b) := fun z₁ hz₁ z₂ hz₂ heq => by
          have h1 := (Finset.mem_filter.1 hz₁).2
          have h2 := (Finset.mem_filter.1 hz₂).2
          have heq' : z₁ / p = z₂ / p := heq
          have d1 := Nat.div_add_mod z₁ p; have d2 := Nat.div_add_mod z₂ p
          rw [← d1, ← d2, heq', h1, h2]
        have hsub : (Ab b).image (fun z => z / p) ⊆ Finset.range Q := by
          intro q hq; rcases Finset.mem_image.1 hq with ⟨z, hz, rfl⟩
          have hzP : z ≤ P := (Finset.mem_Icc.1 (Finset.mem_filter.1 hz).1).2
          exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hzP))
        calc (Ab b).card = ((Ab b).image (fun z => z / p)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range Q).card := Finset.card_le_card hsub
          _ = Q := Finset.card_range Q
      have hdft_Ab_le : ∀ (b : Fin p) (a : Fin k → Fin N), ‖dftSum k N (Ab b) a‖ ≤ (Q : ℝ) := fun b a => by
        unfold dftSum
        calc ‖∑ x ∈ Ab b, Complex.exp _‖
            ≤ ∑ x ∈ Ab b, ‖Complex.exp _‖ := norm_sum_le _ _
          _ = ((Ab b).card : ℝ) := by
              rw [Finset.sum_congr rfl fun x _ => by
                have hrew : 2 * (Real.pi : ℂ) * Complex.I * (∑ j : Fin k, ((a j : ℕ) : ℂ) * ((x ^ (j.1 + 1) : ℕ) : ℂ)) / (N : ℂ) =
                    ((2 * Real.pi * (∑ j : Fin k, ((a j : ℕ) : ℝ) * ((x ^ (j.1 + 1) : ℕ) : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                rw [hrew, Complex.norm_exp_ofReal_mul_I]]
              simp
          _ ≤ (Q : ℝ) := by exact_mod_cast hAb_card b
      rw [Jcount_eq_dft (s + k) k P N (Br r) (fun x hx => (Finset.mem_Icc.1 (Finset.mem_filter.1 hx).1).2) le_rfl]
      have h2sk : 1 ≤ 2 * (s + k) := by omega
      have hsum_le : ∑ a : Fin k → Fin N, ‖dftSum k N (Br r) a‖ ^ (2 * (s + k)) ≤
          (Sr.card : ℝ) ^ (2 * (s + k) - 1) * (Q : ℝ) ^ (2 * k) *
            ∑ b ∈ Sr, ∑ a : Fin k → Fin N, ‖dftSum k N (Ab b) a‖ ^ (2 * s) := by
        calc ∑ a : Fin k → Fin N, ‖dftSum k N (Br r) a‖ ^ (2 * (s + k))
            ≤ ∑ a : Fin k → Fin N, ((Sr.card : ℝ) ^ (2 * (s + k) - 1) * ∑ b ∈ Sr, ‖dftSum k N (Ab b) a‖ ^ (2 * (s + k))) := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [hdft_Br a]; exact norm_sum_pow_le Sr (fun b => dftSum k N (Ab b) a) (2 * (s + k)) h2sk
          _ = (Sr.card : ℝ) ^ (2 * (s + k) - 1) * ∑ b ∈ Sr, ∑ a : Fin k → Fin N, ‖dftSum k N (Ab b) a‖ ^ (2 * (s + k)) := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ ≤ (Sr.card : ℝ) ^ (2 * (s + k) - 1) * ∑ b ∈ Sr, ∑ a : Fin k → Fin N, ((Q : ℝ) ^ (2 * k) * ‖dftSum k N (Ab b) a‖ ^ (2 * s)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => ?_) (by positivity)
              rw [mul_add, pow_add, mul_comm ((Q : ℝ) ^ (2 * k))]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hdft_Ab_le b a) (2 * k)) (by positivity)
          _ = (Sr.card : ℝ) ^ (2 * (s + k) - 1) * (Q : ℝ) ^ (2 * k) * ∑ b ∈ Sr, ∑ a : Fin k → Fin N, ‖dftSum k N (Ab b) a‖ ^ (2 * s) := by
              simp_rw [← Finset.mul_sum]; ring
      calc (1 / (N : ℝ) ^ k) * ∑ a : Fin k → Fin N, ‖dftSum k N (Br r) a‖ ^ (2 * (s + k))
          ≤ (Sr.card : ℝ) ^ (2 * (s + k) - 1) * (Q : ℝ) ^ (2 * k) *
              ∑ b ∈ Sr, ((1 / (N : ℝ) ^ k) * ∑ a : Fin k → Fin N, ‖dftSum k N (Ab b) a‖ ^ (2 * s)) := by
            have := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ) ^ k)
            simpa only [Finset.mul_sum, mul_assoc, mul_left_comm (1 / (N : ℝ) ^ k)] using this
        _ = (Sr.card : ℝ) ^ (2 * (s + k) - 1) * (Q : ℝ) ^ (2 * k) * ∑ b ∈ Sr, (Jcount s k (Ab b) : ℝ) := by
            congr 1; refine Finset.sum_congr rfl fun b _ => ?_
            exact (Jcount_eq_dft s k P N (Ab b) (fun x hx => (Finset.mem_Icc.1 (Finset.mem_filter.1 hx).1).2)
              (by have : 2 * s * P ^ k ≤ 2 * (s + k) * P ^ k := Nat.mul_le_mul_right _ (by omega); omega)).symm
        _ ≤ (Sr.card : ℝ) ^ (2 * (s + k) - 1) * (Q : ℝ) ^ (2 * k) * ∑ _b ∈ Sr, (Jcount s k (Finset.Icc 1 Q) : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (by positivity)
            exact_mod_cast Jcount_mod_le s k P p b.1 hp_pos (Ab b)
              (fun x hx => (Finset.mem_Icc.1 (Finset.mem_filter.1 hx).1).2) (fun x hx => (Finset.mem_filter.1 hx).2)
        _ = (Sr.card : ℝ) ^ (2 * (s + k)) * (Q : ℝ) ^ (2 * k) * (Jcount s k (Finset.Icc 1 Q) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hpow : (Sr.card : ℝ) ^ (2 * (s + k) - 1) * (Sr.card : ℝ) = (Sr.card : ℝ) ^ (2 * (s + k)) := by
              rw [← pow_succ, Nat.sub_add_cancel h2sk]
            calc _ = ((Sr.card : ℝ) ^ (2 * (s + k) - 1) * (Sr.card : ℝ)) * (Q : ℝ) ^ (2 * k) * (Jcount s k (Finset.Icc 1 Q) : ℝ) := by ring
              _ = _ := by rw [hpow]
        _ ≤ (k : ℝ) ^ (2 * (s + k)) * (Q : ℝ) ^ (2 * k) * (Jcount s k (Finset.Icc 1 Q) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hSr_card) _) (by positivity)) (by positivity)
    -- Union bound over pairs (r₁, r₂) : (Fin (k - 1) → Fin p) × (Fin (k - 1) → Fin p) + Jcount_cross_le
    set Rall := (Finset.univ : Finset ((Fin (k - 1) → Fin p) × (Fin (k - 1) → Fin p)))
    have hcov_B : (boxB ×ˢ boxB).filter eqP ⊆
        Rall.biUnion (fun rr =>
          ((Fintype.piFinset (fun _ : Fin (s + k) => Br rr.1)) ×ˢ
           (Fintype.piFinset (fun _ : Fin (s + k) => Br rr.2))).filter eqP) := by
      intro ⟨x, y⟩ hxy
      have hxy' := Finset.mem_filter.1 hxy
      rcases hbad_cov x (Finset.mem_product.1 hxy'.1).1 with ⟨r₁, hr₁⟩
      rcases hbad_cov y (Finset.mem_product.1 hxy'.1).2 with ⟨r₂, hr₂⟩
      exact Finset.mem_biUnion.2 ⟨(r₁, r₂), Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hr₁, hr₂⟩, hxy'.2⟩⟩
    have hRall_card : (Rall.card : ℝ) = (p : ℝ) ^ (2 * (k - 1)) := by
      simp only [Rall, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      push_cast; rw [two_mul, pow_add]
    calc (((boxB ×ˢ boxB).filter eqP).card : ℝ)
        ≤ ∑ rr ∈ Rall, ((((Fintype.piFinset (fun _ : Fin (s + k) => Br rr.1)) ×ˢ
            (Fintype.piFinset (fun _ : Fin (s + k) => Br rr.2))).filter eqP).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcov_B).trans Finset.card_biUnion_le
      _ ≤ ∑ rr ∈ Rall, ((k : ℝ) ^ (2 * (s + k)) * (Q : ℝ) ^ (2 * k) * (Jcount s k (Finset.Icc 1 Q) : ℝ)) := by
          refine Finset.sum_le_sum fun rr _ => ?_
          have hcr : ((((Fintype.piFinset (fun _ : Fin (s + k) => Br rr.1)) ×ˢ
              (Fintype.piFinset (fun _ : Fin (s + k) => Br rr.2))).filter eqP).card : ℝ) ≤
              max (Jcount (s + k) k (Br rr.1) : ℝ) (Jcount (s + k) k (Br rr.2) : ℝ) := by
            have := Jcount_cross_le (s + k) k (Br rr.1) (Br rr.2)
            exact_mod_cast this
          exact hcr.trans (max_le (hBr_bound rr.1) (hBr_bound rr.2))
      _ = (p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * (s + k)) * (Q : ℝ) ^ (2 * k) * (Jcount s k (Finset.Icc 1 Q) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hRall_card]; ring
  -- Combine Good + Bad!
  have hGB_R : (Jcount (s + k) k I : ℝ) ≤
      2 * (((boxG ×ˢ boxG).filter eqP).card : ℝ) + 2 * (((boxB ×ˢ boxB).filter eqP).card : ℝ) := by
    exact_mod_cast hsplit_GB
  linarith

/-! ### Part 4: Karatsuba Induction (`m = 0 .. 12 k`) and `OMA.solution` -/

set_option maxHeartbeats 1600000 in
lemma karatsuba_induction (k : ℕ) (hk : 3 ≤ k) :
    ∀ m : ℕ, m ≤ 12 * k → ∀ P : ℕ, 1 ≤ P →
      let s := k ^ 2 + m * k
      let Δ := (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ^ m
      (Jcount s k (Finset.Icc 1 P) : ℝ) ≤
        (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 3 + 60 * (m : ℝ) * (k : ℝ) ^ 2) *
        (P : ℝ) ^ (2 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + Δ) := by
  intro m
  induction m with
  | zero =>
    intro _ P hP1
    dsimp only
    simp only [Nat.cast_zero]
    have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
    have htriv : (Jcount (k ^ 2 + 0 * k) k (Finset.Icc 1 P) : ℝ) ≤ (P : ℝ) ^ (2 * ((k ^ 2 + 0 * k : ℕ) : ℝ)) := by
      have hnat : Jcount (k ^ 2 + 0 * k) k (Finset.Icc 1 P) ≤ P ^ (2 * (k ^ 2 + 0 * k)) := by
        unfold Jcount
        refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
        rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Nat.card_Icc, Nat.add_sub_cancel, ← pow_add, two_mul]
      have hreal : (Jcount (k ^ 2 + 0 * k) k (Finset.Icc 1 P) : ℝ) ≤ (P : ℝ) ^ (2 * (k ^ 2 + 0 * k)) := by
        exact_mod_cast hnat
      rwa [← Real.rpow_natCast (P : ℝ), Nat.cast_mul, Nat.cast_ofNat] at hreal
    have hC1 : (1 : ℝ) ≤ (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 3 + 60 * (0 : ℝ) * (k : ℝ) ^ 2) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ 60 * k)) (by positivity)
    have hexp : 2 * ((k ^ 2 + 0 * k : ℕ) : ℝ) ≤
        2 * ((k ^ 2 + 0 * k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ^ 0 := by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      simp only [pow_zero, mul_one]; nlinarith
    calc (Jcount (k ^ 2 + 0 * k) k (Finset.Icc 1 P) : ℝ)
        ≤ 1 * (P : ℝ) ^ (2 * ((k ^ 2 + 0 * k : ℕ) : ℝ)) := by rw [one_mul]; exact htriv
      _ ≤ (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 3 + 60 * (0 : ℝ) * (k : ℝ) ^ 2) *
          (P : ℝ) ^ (2 * ((k ^ 2 + 0 * k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ^ 0) :=
          mul_le_mul hC1 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP1) hexp) (by positivity) (by positivity)
  | succ m ih =>
    intro hm12 P hP1
    set s := k ^ 2 + m * k
    have hs_next : k ^ 2 + (m + 1) * k = s + k := by simp only [s]; ring
    rw [hs_next]
    set Δ := (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ^ m
    set Δ' := (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ^ (m + 1)
    have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
    have h1mk_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
      have : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).2 (by linarith)
      linarith
    have hΔ_nn : 0 ≤ Δ := by positivity
    have hΔ_le : Δ ≤ (k : ℝ) ^ 2 := by
      have h1 : (1 - 1 / (k : ℝ)) ^ m ≤ 1 := pow_le_one₀ h1mk_nn (by linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity])
      nlinarith [sq_nonneg (k : ℝ)]
    have hΔ'_eq : Δ' = Δ - Δ / (k : ℝ) := by
      simp only [Δ', Δ, pow_succ]; ring
    have hs_le : (s : ℝ) ≤ 13 * (k : ℝ) ^ 2 := by
      have hm_le : (m : ℝ) ≤ 12 * (k : ℝ) := by exact_mod_cast (by omega : m ≤ 12 * k)
      simp only [s, Nat.cast_add, Nat.cast_pow, Nat.cast_mul]; nlinarith
    -- Subcase 1: P < (4 * k) ^ k (trivial bound)
    by_cases hP_small : P < (4 * k) ^ k
    · have htriv : (Jcount (s + k) k (Finset.Icc 1 P) : ℝ) ≤ (P : ℝ) ^ (2 * ((s + k : ℕ) : ℝ)) := by
        have hnat : Jcount (s + k) k (Finset.Icc 1 P) ≤ P ^ (2 * (s + k)) := by
          unfold Jcount
          refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
          rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Nat.card_Icc, Nat.add_sub_cancel, ← pow_add, two_mul]
        have hreal : (Jcount (s + k) k (Finset.Icc 1 P) : ℝ) ≤ (P : ℝ) ^ (2 * (s + k)) := by exact_mod_cast hnat
        rwa [← Real.rpow_natCast (P : ℝ), Nat.cast_mul, Nat.cast_ofNat] at hreal
      have hP_kk : (P : ℝ) ^ ((k : ℝ) * ((k : ℝ) + 1) / 2) ≤ (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 3 + 60 * ((m + 1 : ℕ) : ℝ) * (k : ℝ) ^ 2) := by
        have hPle : (P : ℝ) ≤ (4 * (k : ℝ)) ^ k := by exact_mod_cast hP_small.le
        have h1 : (P : ℝ) ^ ((k : ℝ) * ((k : ℝ) + 1) / 2) ≤ ((4 * (k : ℝ)) ^ (k : ℝ)) ^ ((k : ℝ) * ((k : ℝ) + 1) / 2) := by
          rw [Real.rpow_natCast]
          exact Real.rpow_le_rpow hP_pos.le hPle (by positivity)
        rw [← Real.rpow_mul (by positivity)] at h1
        have h2 : (4 * (k : ℝ)) ^ ((k : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) / 2)) ≤
            (60 * (k : ℝ)) ^ ((k : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) / 2)) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        refine (h1.trans h2).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
        nlinarith [pow_nonneg hk_pos.le 2]
      have hsplit_P : (P : ℝ) ^ (2 * ((s + k : ℕ) : ℝ)) =
          (P : ℝ) ^ ((k : ℝ) * ((k : ℝ) + 1) / 2) * (P : ℝ) ^ (2 * ((s + k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2) := by
        rw [← Real.rpow_add hP_pos]; congr 1; ring
      have hΔ'_nn : 0 ≤ Δ' := by positivity
      calc (Jcount (s + k) k (Finset.Icc 1 P) : ℝ)
          ≤ (P : ℝ) ^ ((k : ℝ) * ((k : ℝ) + 1) / 2) * (P : ℝ) ^ (2 * ((s + k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2) := by
            rw [← hsplit_P]; exact htriv
        _ ≤ (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 3 + 60 * ((m + 1 : ℕ) : ℝ) * (k : ℝ) ^ 2) *
            (P : ℝ) ^ (2 * ((s + k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + Δ') :=
            mul_le_mul hP_kk (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP1) (by linarith)) (by positivity) (by positivity)
    · -- Subcase 2: (4 * k) ^ k ≤ P. Apply Bertrand's postulate + karatsuba_step + ih!
      push Not at hP_small
      set M := ⌊(P : ℝ) ^ (1 / (k : ℝ))⌋₊
      have hP1k_ge : (4 * (k : ℝ)) ≤ (P : ℝ) ^ (1 / (k : ℝ)) := by
        have h1 : (4 * (k : ℝ)) ^ (k : ℝ) ≤ (P : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast hP_small
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / (k : ℝ))
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h2
        exact h2
      have hM_ge : 4 * k ≤ M := Nat.le_floor (by exact_mod_cast hP1k_ge)
      rcases Nat.exists_prime_lt_and_le_two_mul M (by omega) with ⟨p, hp_pr, hMp, hp2M⟩
      haveI : Fact p.Prime := ⟨hp_pr⟩
      have hp_gt_P1k : (P : ℝ) ^ (1 / (k : ℝ)) < (p : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((P : ℝ) ^ (1 / (k : ℝ)))
        have hM1 : (M : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (show M + 1 ≤ p by omega)
        linarith
      have hp_le_2P1k : (p : ℝ) ≤ 2 * (P : ℝ) ^ (1 / (k : ℝ)) := by
        have h1 : (p : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hp2M
        have h2 : (M : ℝ) ≤ (P : ℝ) ^ (1 / (k : ℝ)) := Nat.floor_le (by positivity)
        linarith
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hkp : k < p := by omega
      have hPp : P ≤ p ^ k := by
        have h1 : (P : ℝ) ≤ (p : ℝ) ^ k := by
          have hpow := pow_le_pow_left₀ (by positivity) hp_gt_P1k.le k
          rw [← Real.rpow_natCast ((P : ℝ) ^ _), ← Real.rpow_mul hP_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one] at hpow
          exact hpow
        exact_mod_cast h1
      -- Bound Q = P / p + 1 ≤ 2 * P / p
      set Q := P / p + 1
      have hQ_le : (Q : ℝ) ≤ 2 * (P : ℝ) / (p : ℝ) := by
        have hP_ge_2p : 2 * (p : ℝ) ≤ (P : ℝ) := by
          have hP_fac : (P : ℝ) = (P : ℝ) ^ (1 / (k : ℝ)) * (P : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            rw [← Real.rpow_add hP_pos]; ring_nf; simp
          have hge4 : (4 : ℝ) ≤ (P : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            have h1 : (P : ℝ) ^ (1 / (k : ℝ)) ≤ (P : ℝ) ^ (1 - 1 / (k : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP1) (by
                have : 1 / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk_r
                linarith)
            linarith
          rw [hP_fac]; nlinarith
        have hdiv : ((P / p : ℕ) : ℝ) ≤ (P : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self P p
        have h1le : (1 : ℝ) ≤ (P : ℝ) / (p : ℝ) := (one_le_div hp_pos).2 (by linarith)
        have h2p : 2 * (P : ℝ) / (p : ℝ) = (P : ℝ) / (p : ℝ) + (P : ℝ) / (p : ℝ) := by ring
        simp only [Q, Nat.cast_add, Nat.cast_one]; linarith
      have hstep := karatsuba_step k s P p hk hkp hPp hP1
      have hih := ih (by omega) Q (Nat.succ_pos _)
      set E := 2 * (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + Δ
      have hE_nn : 0 ≤ E := by
        have hs_ge : (k : ℝ) ^ 2 ≤ (s : ℝ) := by simp only [s]; exact_mod_cast Nat.le_add_right (k ^ 2) (m * k)
        simp only [E]; nlinarith
      have hE_le : E ≤ 27 * (k : ℝ) ^ 2 := by simp only [E]; nlinarith
      set Dm := (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 3 + 60 * (m : ℝ) * (k : ℝ) ^ 2)
      have hQ_E : (Q : ℝ) ^ E ≤ (2 : ℝ) ^ (27 * (k : ℝ) ^ 2) * (P : ℝ) ^ E * (p : ℝ) ^ (-E) := by
        calc (Q : ℝ) ^ E ≤ (2 * (P : ℝ) / (p : ℝ)) ^ E := Real.rpow_le_rpow (by positivity) hQ_le hE_nn
          _ = (2 : ℝ) ^ E * ((P : ℝ) ^ E / (p : ℝ) ^ E) := by
              rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity), Real.div_rpow hP_pos.le hp_pos.le]
          _ = (2 : ℝ) ^ E * (P : ℝ) ^ E * (p : ℝ) ^ (-E) := by rw [Real.rpow_neg hp_pos.le, div_eq_mul_inv]; ring
          _ ≤ (2 : ℝ) ^ (27 * (k : ℝ) ^ 2) * (P : ℝ) ^ E * (p : ℝ) ^ (-E) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hE_le) (by positivity)) (by positivity)
      -- Helper: bound both Good and Bad terms by (1/2) * (60 * k)^(60 * k^2) * Dm * P^(E_next)
      set E_next := 2 * ((s + k : ℕ) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + Δ'
      have hGood_term : 2 * ((s + k : ℝ) ^ (2 * k) * (k : ℝ) ^ k * (P : ℝ) ^ k * (p : ℝ) ^ (2 * s + k * (k - 1) / 2)) *
          ((2 : ℝ) ^ (27 * (k : ℝ) ^ 2) * (P : ℝ) ^ E * (p : ℝ) ^ (-E)) ≤
          (1 / 2 : ℝ) * (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 2) * (P : ℝ) ^ E_next := by
        -- Combine powers of P and p
        have hkk1 : ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
          have hev : 2 ∣ k * (k - 1) := by
            rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
            · exact ⟨t * (k - 1), by rw [ht]; ring⟩
            · exact ⟨k * t, by rw [show k - 1 = 2 * t by omega]; ring⟩
          have h1 : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hev
          have h2 : (2 : ℝ) * ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
            have : ((2 * (k * (k - 1) / 2) : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast h1
            rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
            exact this
          linarith
        have hp_exp : (p : ℝ) ^ (2 * s + k * (k - 1) / 2) * (p : ℝ) ^ (-E) = (p : ℝ) ^ ((k : ℝ) ^ 2 - Δ) := by
          rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_add hp_pos]
          congr 1; push_cast; rw [hkk1]; simp only [E]; ring
        have hp_bd : (p : ℝ) ^ ((k : ℝ) ^ 2 - Δ) ≤ (2 : ℝ) ^ ((k : ℝ) ^ 2) * (P : ℝ) ^ ((k : ℝ) - Δ / (k : ℝ)) := by
          calc (p : ℝ) ^ ((k : ℝ) ^ 2 - Δ)
              ≤ (2 * (P : ℝ) ^ (1 / (k : ℝ))) ^ ((k : ℝ) ^ 2 - Δ) :=
                Real.rpow_le_rpow hp_pos.le hp_le_2P1k (by linarith)
            _ = (2 : ℝ) ^ ((k : ℝ) ^ 2 - Δ) * ((P : ℝ) ^ (1 / (k : ℝ))) ^ ((k : ℝ) ^ 2 - Δ) :=
                Real.mul_rpow (by norm_num) (by positivity)
            _ ≤ (2 : ℝ) ^ ((k : ℝ) ^ 2) * (P : ℝ) ^ ((k : ℝ) - Δ / (k : ℝ)) := by
                rw [← Real.rpow_mul hP_pos.le, show (1 / (k : ℝ)) * ((k : ℝ) ^ 2 - Δ) = (k : ℝ) - Δ / (k : ℝ) by field_simp [hk_pos.ne']]
                exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)) (by positivity)
        have hP_comb : (P : ℝ) ^ k * (P : ℝ) ^ E * (P : ℝ) ^ ((k : ℝ) - Δ / (k : ℝ)) = (P : ℝ) ^ E_next := by
          rw [← Real.rpow_natCast (P : ℝ) k, ← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]
          congr 1; simp only [E, E_next, hΔ'_eq, Nat.cast_add]; ring
        have hcoef : 2 * (s + k : ℝ) ^ (2 * k) * (k : ℝ) ^ k * (2 : ℝ) ^ (27 * (k : ℝ) ^ 2) * (2 : ℝ) ^ ((k : ℝ) ^ 2) ≤
            (1 / 2 : ℝ) * (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 2) := by
          have hsk : (s + k : ℝ) ≤ (60 * (k : ℝ)) ^ 2 := by nlinarith
          have h1 : (s + k : ℝ) ^ (2 * k) ≤ (60 * (k : ℝ)) ^ (4 * (k : ℝ) ^ 2) := by
            calc (s + k : ℝ) ^ (2 * k) ≤ ((60 * (k : ℝ)) ^ 2) ^ (2 * k) := pow_le_pow_left₀ (by positivity) hsk _
              _ = (60 * (k : ℝ)) ^ (4 * k) := by rw [← pow_mul]; ring_nf
              _ = (60 * (k : ℝ)) ^ ((4 * k : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
              _ ≤ (60 * (k : ℝ)) ^ (4 * (k : ℝ) ^ 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; nlinarith)
          have h2 : (k : ℝ) ^ k ≤ (60 * (k : ℝ)) ^ ((k : ℝ) ^ 2) := by
            calc (k : ℝ) ^ k ≤ (60 * (k : ℝ)) ^ k := pow_le_pow_left₀ hk_pos.le (by linarith) k
              _ = (60 * (k : ℝ)) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
              _ ≤ (60 * (k : ℝ)) ^ ((k : ℝ) ^ 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
          have h3 : (2 : ℝ) ^ (27 * (k : ℝ) ^ 2) * (2 : ℝ) ^ ((k : ℝ) ^ 2) ≤ (60 * (k : ℝ)) ^ (28 * (k : ℝ) ^ 2) := by
            rw [← Real.rpow_add (by norm_num), show 27 * (k : ℝ) ^ 2 + (k : ℝ) ^ 2 = 28 * (k : ℝ) ^ 2 by ring]
            exact Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
          have h4 : (4 : ℝ) ≤ (60 * (k : ℝ)) ^ (27 * (k : ℝ) ^ 2) :=
            (by linarith : (4 : ℝ) ≤ 60 * (k : ℝ)).trans (by
              conv_lhs => rw [← Real.rpow_one (60 * (k : ℝ))]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith))
          have hprod : (60 * (k : ℝ)) ^ (4 * (k : ℝ) ^ 2) * (60 * (k : ℝ)) ^ ((k : ℝ) ^ 2) *
              (60 * (k : ℝ)) ^ (28 * (k : ℝ) ^ 2) * (60 * (k : ℝ)) ^ (27 * (k : ℝ) ^ 2) =
              (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 2) := by
            rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
            congr 1; ring
          have hmul : 4 * ((s + k : ℝ) ^ (2 * k) * (k : ℝ) ^ k * ((2 : ℝ) ^ (27 * (k : ℝ) ^ 2) * (2 : ℝ) ^ ((k : ℝ) ^ 2))) ≤
              (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 2) := by
            rw [← hprod]
            have ha := mul_le_mul h1 h2 (by positivity) (by positivity)
            have hb := mul_le_mul ha h3 (by positivity) (by positivity)
            have hc := mul_le_mul h4 hb (by positivity) (by positivity)
            linarith
          linarith
        calc 2 * ((s + k : ℝ) ^ (2 * k) * (k : ℝ) ^ k * (P : ℝ) ^ k * (p : ℝ) ^ (2 * s + k * (k - 1) / 2)) *
              ((2 : ℝ) ^ (27 * (k : ℝ) ^ 2) * (P : ℝ) ^ E * (p : ℝ) ^ (-E))
            = (2 * (s + k : ℝ) ^ (2 * k) * (k : ℝ) ^ k * (2 : ℝ) ^ (27 * (k : ℝ) ^ 2)) *
              ((P : ℝ) ^ k * (P : ℝ) ^ E) * ((p : ℝ) ^ (2 * s + k * (k - 1) / 2) * (p : ℝ) ^ (-E)) := by ring
          _ ≤ (2 * (s + k : ℝ) ^ (2 * k) * (k : ℝ) ^ k * (2 : ℝ) ^ (27 * (k : ℝ) ^ 2)) *
              ((P : ℝ) ^ k * (P : ℝ) ^ E) * ((2 : ℝ) ^ ((k : ℝ) ^ 2) * (P : ℝ) ^ ((k : ℝ) - Δ / (k : ℝ))) := by
              rw [hp_exp]; gcongr
          _ = (2 * (s + k : ℝ) ^ (2 * k) * (k : ℝ) ^ k * (2 : ℝ) ^ (27 * (k : ℝ) ^ 2) * (2 : ℝ) ^ ((k : ℝ) ^ 2)) *
              ((P : ℝ) ^ k * (P : ℝ) ^ E * (P : ℝ) ^ ((k : ℝ) - Δ / (k : ℝ))) := by ring
          _ ≤ (1 / 2 : ℝ) * (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 2) * (P : ℝ) ^ E_next := by
              rw [hP_comb]; gcongr
      have hBad_term : 2 * ((p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * (s + k)) * (Q : ℝ) ^ (2 * k)) *
          ((2 : ℝ) ^ (27 * (k : ℝ) ^ 2) * (P : ℝ) ^ E * (p : ℝ) ^ (-E)) ≤
          (1 / 2 : ℝ) * (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 2) * (P : ℝ) ^ E_next := by
        have hQ2k : (Q : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ (2 * k) * (P : ℝ) ^ (2 * k) * (p : ℝ) ^ (-((2 * k : ℕ) : ℝ)) := by
          calc (Q : ℝ) ^ (2 * k) ≤ (2 * (P : ℝ) / (p : ℝ)) ^ (2 * k) := pow_le_pow_left₀ (by positivity) hQ_le _
            _ = (2 : ℝ) ^ (2 * k) * (P : ℝ) ^ (2 * k) * ((p : ℝ) ^ (2 * k))⁻¹ := by rw [div_pow, mul_pow, div_eq_mul_inv]
            _ = (2 : ℝ) ^ (2 * k) * (P : ℝ) ^ (2 * k) * (p : ℝ) ^ (-((2 * k : ℕ) : ℝ)) := by
                rw [Real.rpow_neg hp_pos.le, Real.rpow_natCast]
        have hp_exp : (p : ℝ) ^ (2 * (k - 1)) * (p : ℝ) ^ (-((2 * k : ℕ) : ℝ)) * (p : ℝ) ^ (-E) ≤ (P : ℝ) ^ (-Δ / (k : ℝ)) := by
          rw [← Real.rpow_natCast (p : ℝ) (2 * (k - 1)), ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
          have hexp_le : ((2 * (k - 1) : ℕ) : ℝ) + -((2 * k : ℕ) : ℝ) + -E ≤ -Δ := by
            have hkm1 : ((2 * (k - 1) : ℕ) : ℝ) = 2 * (k : ℝ) - 2 := by
              rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
            have hs_ge : (k : ℝ) ^ 2 ≤ (s : ℝ) := by simp only [s]; exact_mod_cast Nat.le_add_right (k ^ 2) (m * k)
            rw [hkm1]; push_cast; simp only [E]; nlinarith
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.one_le
          calc (p : ℝ) ^ (((2 * (k - 1) : ℕ) : ℝ) + -((2 * k : ℕ) : ℝ) + -E)
              ≤ (p : ℝ) ^ (-Δ) := Real.rpow_le_rpow_of_exponent_le hp1 hexp_le
            _ ≤ ((P : ℝ) ^ (1 / (k : ℝ))) ^ (-Δ) := by
                rw [Real.rpow_neg hp_pos.le, Real.rpow_neg (by positivity)]
                exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hp_gt_P1k.le hΔ_nn)
            _ = (P : ℝ) ^ (-Δ / (k : ℝ)) := by rw [← Real.rpow_mul hP_pos.le]; congr 1; ring
        have hP_comb : (P : ℝ) ^ (2 * k) * (P : ℝ) ^ E * (P : ℝ) ^ (-Δ / (k : ℝ)) = (P : ℝ) ^ E_next := by
          rw [← Real.rpow_natCast (P : ℝ) (2 * k), ← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]
          congr 1; simp only [E, E_next, hΔ'_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
        have hcoef : 2 * (k : ℝ) ^ (2 * (s + k)) * (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (27 * (k : ℝ) ^ 2) ≤
            (1 / 2 : ℝ) * (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 2) := by
          have h1 : (k : ℝ) ^ (2 * (s + k)) ≤ (60 * (k : ℝ)) ^ (28 * (k : ℝ) ^ 2) := by
            calc (k : ℝ) ^ (2 * (s + k)) ≤ (60 * (k : ℝ)) ^ (2 * (s + k)) := pow_le_pow_left₀ hk_pos.le (by linarith) _
              _ = (60 * (k : ℝ)) ^ ((2 * (s + k) : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
              _ ≤ (60 * (k : ℝ)) ^ (28 * (k : ℝ) ^ 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; nlinarith)
          have h2 : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (27 * (k : ℝ) ^ 2) ≤ (60 * (k : ℝ)) ^ (29 * (k : ℝ) ^ 2) := by
            rw [← Real.rpow_natCast (2 : ℝ) (2 * k), ← Real.rpow_add (by norm_num)]
            calc (2 : ℝ) ^ (((2 * k : ℕ) : ℝ) + 27 * (k : ℝ) ^ 2)
                ≤ (2 : ℝ) ^ (29 * (k : ℝ) ^ 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; nlinarith)
              _ ≤ (60 * (k : ℝ)) ^ (29 * (k : ℝ) ^ 2) := Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
          have h3 : (4 : ℝ) ≤ (60 * (k : ℝ)) ^ (3 * (k : ℝ) ^ 2) :=
            (by linarith : (4 : ℝ) ≤ 60 * (k : ℝ)).trans (by
              conv_lhs => rw [← Real.rpow_one (60 * (k : ℝ))]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith))
          have hprod : (60 * (k : ℝ)) ^ (28 * (k : ℝ) ^ 2) * (60 * (k : ℝ)) ^ (29 * (k : ℝ) ^ 2) * (60 * (k : ℝ)) ^ (3 * (k : ℝ) ^ 2) =
              (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 2) := by
            rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; congr 1; ring
          have hmul : 4 * ((k : ℝ) ^ (2 * (s + k)) * ((2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (27 * (k : ℝ) ^ 2))) ≤
              (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 2) := by
            rw [← hprod]
            have ha := mul_le_mul h1 h2 (by positivity) (by positivity)
            have hb := mul_le_mul ha h3 (by positivity) (by positivity)
            linarith
          linarith
        calc 2 * ((p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * (s + k)) * (Q : ℝ) ^ (2 * k)) *
              ((2 : ℝ) ^ (27 * (k : ℝ) ^ 2) * (P : ℝ) ^ E * (p : ℝ) ^ (-E))
            ≤ 2 * ((p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * (s + k)) * ((2 : ℝ) ^ (2 * k) * (P : ℝ) ^ (2 * k) * (p : ℝ) ^ (-((2 * k : ℕ) : ℝ)))) *
              ((2 : ℝ) ^ (27 * (k : ℝ) ^ 2) * (P : ℝ) ^ E * (p : ℝ) ^ (-E)) := by gcongr
          _ = (2 * (k : ℝ) ^ (2 * (s + k)) * (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (27 * (k : ℝ) ^ 2)) *
              ((P : ℝ) ^ (2 * k) * (P : ℝ) ^ E) * ((p : ℝ) ^ (2 * (k - 1)) * (p : ℝ) ^ (-((2 * k : ℕ) : ℝ)) * (p : ℝ) ^ (-E)) := by ring
          _ ≤ (2 * (k : ℝ) ^ (2 * (s + k)) * (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (27 * (k : ℝ) ^ 2)) *
              ((P : ℝ) ^ (2 * k) * (P : ℝ) ^ E) * (P : ℝ) ^ (-Δ / (k : ℝ)) := by gcongr
          _ = (2 * (k : ℝ) ^ (2 * (s + k)) * (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (27 * (k : ℝ) ^ 2)) *
              ((P : ℝ) ^ (2 * k) * (P : ℝ) ^ E * (P : ℝ) ^ (-Δ / (k : ℝ))) := by ring
          _ ≤ (1 / 2 : ℝ) * (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 2) * (P : ℝ) ^ E_next := by
              rw [hP_comb]; gcongr
      -- Combine hstep, hih, hQ_E, hGood_term, hBad_term!
      have hJ_Q : (Jcount s k (Finset.Icc 1 Q) : ℝ) ≤ Dm * ((2 : ℝ) ^ (27 * (k : ℝ) ^ 2) * (P : ℝ) ^ E * (p : ℝ) ^ (-E)) :=
        hih.trans (mul_le_mul_of_nonneg_left hQ_E (by positivity))
      have hD_next : Dm * (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 2) =
          (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 3 + 60 * ((m + 1 : ℕ) : ℝ) * (k : ℝ) ^ 2) := by
        simp only [Dm]; rw [← Real.rpow_add (by positivity)]; congr 1; push_cast; ring
      calc (Jcount (s + k) k (Finset.Icc 1 P) : ℝ)
          ≤ 2 * (((s + k : ℝ) ^ (2 * k) * (k : ℝ) ^ k * (P : ℝ) ^ k * (p : ℝ) ^ (2 * s + k * (k - 1) / 2)) +
                 ((p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * (s + k)) * (Q : ℝ) ^ (2 * k))) *
            (Dm * ((2 : ℝ) ^ (27 * (k : ℝ) ^ 2) * (P : ℝ) ^ E * (p : ℝ) ^ (-E))) :=
            hstep.trans (mul_le_mul_of_nonneg_left hJ_Q (by positivity))
        _ = Dm * (2 * ((s + k : ℝ) ^ (2 * k) * (k : ℝ) ^ k * (P : ℝ) ^ k * (p : ℝ) ^ (2 * s + k * (k - 1) / 2)) *
                    ((2 : ℝ) ^ (27 * (k : ℝ) ^ 2) * (P : ℝ) ^ E * (p : ℝ) ^ (-E)) +
                  2 * ((p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * (s + k)) * (Q : ℝ) ^ (2 * k)) *
                    ((2 : ℝ) ^ (27 * (k : ℝ) ^ 2) * (P : ℝ) ^ E * (p : ℝ) ^ (-E))) := by ring
        _ ≤ Dm * ((1 / 2 : ℝ) * (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 2) * (P : ℝ) ^ E_next +
                  (1 / 2 : ℝ) * (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 2) * (P : ℝ) ^ E_next) :=
            mul_le_mul_of_nonneg_left (add_le_add hGood_term hBad_term) (by positivity)
        _ = (Dm * (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 2)) * (P : ℝ) ^ E_next := by ring
        _ = (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 3 + 60 * ((m + 1 : ℕ) : ℝ) * (k : ℝ) ^ 2) * (P : ℝ) ^ E_next := by
            rw [hD_next]

end VMVTProof

theorem vmvt_proved : VKHelpers.VMVTProp := by
  refine ⟨780, by norm_num, fun k P hk hP => ?_⟩
  have hmain := VMVTProof.karatsuba_induction k hk (12 * k) le_rfl P hP
  have hs_eq : k ^ 2 + 12 * k * k = 13 * k ^ 2 := by ring
  rw [hs_eq] at hmain
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1 : (60 * (k : ℝ)) ^ (60 * (k : ℝ) ^ 3 + 60 * ((12 * k : ℕ) : ℝ) * (k : ℝ) ^ 2) ≤
      (780 * (k : ℝ)) ^ (780 * (k : ℝ) ^ 3) := by
    have hexp : 60 * (k : ℝ) ^ 3 + 60 * ((12 * k : ℕ) : ℝ) * (k : ℝ) ^ 2 = 780 * (k : ℝ) ^ 3 := by push_cast; ring
    rw [hexp]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have h2 : (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ^ (12 * k) ≤ (k : ℝ) ^ 2 / 160000 := by
    have h1mk : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
      have := Real.add_one_le_exp (-(1 / (k : ℝ))); linarith
    have hnn : 0 ≤ 1 - 1 / (k : ℝ) := by
      have : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).2 (by exact_mod_cast (by omega : 1 ≤ k))
      linarith
    have hpow : (1 - 1 / (k : ℝ)) ^ (12 * k) ≤ Real.exp (-12) := by
      calc (1 - 1 / (k : ℝ)) ^ (12 * k) ≤ (Real.exp (-(1 / (k : ℝ)))) ^ (12 * k) := pow_le_pow_left₀ hnn h1mk _
        _ = Real.exp (((12 * k : ℕ) : ℝ) * -(1 / (k : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-12) := by congr 1; push_cast; field_simp [hk_pos.ne']
    have hexp12 : Real.exp (-12) ≤ 1 / 160000 := by
      rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by
        have hser := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 7
        norm_num [Finset.sum_range_succ, Nat.factorial] at hser; linarith
      have he12 : Real.exp 12 = (Real.exp 1) ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he12]
      calc (160000 : ℝ) ≤ (2.718 : ℝ) ^ 12 := by norm_num
        _ ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) he1 12
    have hle := hpow.trans hexp12
    calc (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ^ (12 * k) ≤ (k : ℝ) ^ 2 * (1 / 160000) :=
          mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = (k : ℝ) ^ 2 / 160000 := by ring
  refine hmain.trans (mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP) (by linarith)) (by positivity) (by positivity))


theorem OMA.solution : OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  VKHelpers.vk_from_vmvt vmvt_proved
