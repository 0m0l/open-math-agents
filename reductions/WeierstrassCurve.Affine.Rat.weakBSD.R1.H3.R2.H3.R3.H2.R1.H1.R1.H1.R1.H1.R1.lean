import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
A bound of order strictly below one at the cusp zero suffices for central regularity.
The proof compares the Mellin transform and the given meromorphic continuation on a
right half-plane containing the center.

The Fourier series estimates specialize the Mellin arguments of @tugayabdulla and
@ancientastronauttheorist in earlier weak BSD reductions.
-/

open Asymptotics Filter MeasureTheory Set WeierstrassCurve
open scoped Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1

private lemma norm_qterm (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖a n * (Real.exp (-(n : ℝ) * t) : ℂ)‖ = ‖a n‖ * Real.exp (-(n : ℝ) * t) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]

private lemma coefficient_bound {a : ℕ → ℂ} (ha : a 0 = 0) (h₂ : LSeriesSummable a 2) :
    ∃ C : ℝ, ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2 := by
  let C := ∑' k, ‖LSeries.term a 2 k‖
  refine ⟨C, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h := h₂.norm.le_tsum n (fun _ _ ↦ norm_nonneg _)
  rw [LSeries.norm_term_eq, if_neg hn] at h
  norm_num at h
  exact (div_le_iff₀ (sq_pos_of_pos hn')).mp h

private lemma qterm_le {a : ℕ → ℂ} {C δ t : ℝ}
    (hC : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2) (ht : δ ≤ t) (n : ℕ) :
    ‖a n * (Real.exp (-(n : ℝ) * t) : ℂ)‖ ≤
      C * ((n : ℝ) ^ 2 * Real.exp (-δ * n)) := by
  rw [norm_qterm, ← mul_assoc]
  apply mul_le_mul (hC n) _ (Real.exp_pos _).le ((norm_nonneg _).trans (hC n))
  exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

private lemma qsum_hasSum {a : ℕ → ℂ} {C : ℝ}
    (hC : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    HasSum (fun n : ℕ ↦ a n * (Real.exp (-(n : ℝ) * t) : ℂ))
      (∑' n : ℕ, a n * (Real.exp (-(n : ℝ) * t) : ℂ)) := by
  exact (Summable.of_norm_bounded
    ((Real.summable_pow_mul_exp_neg_nat_mul 2 ht).mul_left C) (qterm_le hC le_rfl)).hasSum

private lemma qsum_continuousOn {a : ℕ → ℂ} {C : ℝ}
    (hC : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2) :
    ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-(n : ℝ) * t) : ℂ)) (Ioi 0) := by
  let F (t : ℝ) := ∑' n : ℕ, a n * (Real.exp (-(n : ℝ) * t) : ℂ)
  change ContinuousOn F (Ioi 0)
  intro t ht
  have ht' : 0 < t / 2 := half_pos ht
  have hc : ContinuousOn F (Ioi (t / 2)) := by
    dsimp only [F]
    refine continuousOn_tsum
      (u := fun n : ℕ ↦ C * ((n : ℝ) ^ 2 * Real.exp (-(t / 2) * n)))
      (fun _ ↦ by fun_prop) ((Real.summable_pow_mul_exp_neg_nat_mul 2 ht').mul_left C)
      (fun n _ hy ↦ qterm_le hC (le_of_lt hy) n)
  exact (hc.continuousAt (Ioi_mem_nhds (half_lt_self ht))).continuousWithinAt

private lemma qsum_isBigO_atTop {a : ℕ → ℂ} {C : ℝ} (ha : a 0 = 0)
    (hC : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2) :
    (fun t : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-(n : ℝ) * t) : ℂ))
      =O[atTop] (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t)) := by
  let B (n : ℕ) := C * ((n : ℝ) ^ 2 * Real.exp (-(1 / 2 : ℝ) * n))
  have hB : Summable B := (Real.summable_pow_mul_exp_neg_nat_mul 2 (by norm_num)).mul_left C
  refine IsBigO.of_bound (∑' n, B n) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [Real.norm_eq_abs, Real.abs_exp]
  refine tsum_of_norm_bounded (hB.hasSum.mul_right _) (fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha, B]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  calc
    ‖a n * (Real.exp (-(n : ℝ) * t) : ℂ)‖ = ‖a n‖ * Real.exp (-(n : ℝ) * t) :=
      norm_qterm a n t
    _ ≤ (C * (n : ℝ) ^ 2) * Real.exp (-(1 / 2 : ℝ) * n + -(1 / 2 : ℝ) * t) := by
      refine mul_le_mul (hC n) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        ((norm_nonneg _).trans (hC n))
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hn')]
    _ = B n * Real.exp (-(1 / 2 : ℝ) * t) := by
      dsimp only [B]
      simp only [Real.exp_add, mul_assoc]

private lemma mellin_qsum_eq {a : ℕ → ℂ} {C : ℝ} (ha : a 0 = 0)
    (hC : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2)
    {s : ℂ} (hs : 0 < s.re) (hsum : LSeriesSummable a s) :
    mellin (fun t : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-(n : ℝ) * t) : ℂ)) s =
      Complex.Gamma s * LSeries a s := by
  have hp (n : ℕ) : a n = 0 ∨ 0 < (n : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact Or.inl ha
    · exact Or.inr (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have hsum' : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ s.re := by
    refine hsum.norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ha]
    · simp [hn]
  have h := hasSum_mellin hp hs (fun _ ht ↦ qsum_hasSum hC ht) hsum'
  rw [← h.tsum_eq, LSeries, ← tsum_mul_left]
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha]
  · rw [LSeries.term_of_ne_zero hn, mul_div_assoc]
    norm_cast

/-- Absolute convergence at the single real point 2. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 2

/-- A power bound at the cusp zero for the Fourier series on the positive imaginary axis. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    ∃ b : ℝ, b < 1 ∧
      (fun t : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n : ℝ) * t) : ℂ))
        =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-b))

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1.H1 := by
  intro hsum hgrowth E _ L hL
  let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  have ha : a 0 = 0 := by simp [a]
  have h₂ : LSeriesSummable a 2 := hsum E
  obtain ⟨C, hC⟩ := coefficient_bound ha h₂
  obtain ⟨b, hb, hbot⟩ := hgrowth E
  let U : Set ℂ := {s | max 0 b < s.re}
  let F (t : ℝ) := ∑' n : ℕ, a n * (Real.exp (-(n : ℝ) * t) : ℂ)
  let A : ℂ → ℂ := fun s ↦ (Complex.Gamma s)⁻¹ * mellin F s
  have hU : IsOpen U := Complex.isOpen_re_gt _
  have hpre : IsPreconnected U := by
    exact ((convex_Ioi (max 0 b)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have h₁ : (1 : ℂ) ∈ U := by
    change max 0 b < Complex.re 1
    simpa using max_lt (by norm_num : (0 : ℝ) < 1) hb
  have h₃ : (3 : ℂ) ∈ U := by
    change max 0 b < Complex.re 3
    simp only [Complex.re_ofNat]
    exact max_lt (by norm_num) (hb.trans (by norm_num))
  have hGamma {s : ℂ} (hs : 0 < s.re) (n : ℕ) : s ≠ -(n : ℂ) := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdiff : DifferentiableOn ℂ A U := by
    intro s hs
    change max 0 b < s.re at hs
    have hs0 := lt_of_le_of_lt (le_max_left 0 b) hs
    have hsb := lt_of_le_of_lt (le_max_right 0 b) hs
    have hm := mellin_differentiableAt_of_isBigO_rpow_exp
      (by norm_num : (0 : ℝ) < 1 / 2)
      ((qsum_continuousOn hC).locallyIntegrableOn measurableSet_Ioi) (qsum_isBigO_atTop ha hC)
      hbot hsb
    exact (((Complex.differentiableAt_Gamma s (hGamma hs0)).inv
      (Complex.Gamma_ne_zero (hGamma hs0))).mul hm).differentiableWithinAt
  have hA := hdiff.analyticOnNhd hU
  have hagree (s : ℂ) (hs : 2 < s.re) : A s = L s := by
    have hs0 : 0 < s.re := by linarith
    have h := h₂.of_re_le_re (by simpa using hs.le : (2 : ℂ).re ≤ s.re)
    have he := mellin_qsum_eq ha hC hs0 h
    change (Complex.Gamma s)⁻¹ * mellin F s = L s
    dsimp only [F]
    rw [he, ← mul_assoc, inv_mul_cancel₀ (Complex.Gamma_ne_zero (hGamma hs0)), one_mul,
      hL.2 s (by linarith)]
    rfl
  have hmer : MeromorphicOn (A - L) U :=
    (fun s hs ↦ (hA s hs).meromorphicAt.sub (hL.1 s))
  have horder : meromorphicOrderAt (A - L) 3 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    apply Filter.eventually_of_mem
      (nhdsWithin_le_nhds ((Complex.isOpen_re_gt 2).mem_nhds
        (show (3 : ℂ) ∈ {s : ℂ | 2 < s.re} by norm_num)))
    intro s hs
    exact sub_eq_zero.mpr (hagree s hs)
  have hcenter : meromorphicOrderAt (A - L) 1 = ⊤ := by
    by_contra hne
    exact hmer.meromorphicOrderAt_ne_top_of_isPreconnected hpre h₁ h₃ hne horder
  exact ⟨A, hA 1 h₁, (meromorphicOrderAt_eq_top_iff.mp hcenter).mono
    (fun s hs ↦ sub_eq_zero.mp hs)⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1
