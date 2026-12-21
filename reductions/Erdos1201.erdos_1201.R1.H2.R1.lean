import OMAReductions.R_Erdos1201_erdos_1201_R1
import Mathlib

/-!
# Erdős Problem 1201, the range `0 < ε < 1/2`: split at the analytic inputs

`H1` collects five classical bounds, stated without auxiliary definitions: the mean value theorem for
Dirichlet polynomials (integral form and well-spaced form), the bound for partial sums of `n^(-1-it)`,
the van der Corput power saving for dyadic zeta sums, and a Halász-Montgomery large value estimate on
`[X, 4X]`. `H2` is the step itself given those bounds: the Matomäki-Radziwiłł style argument.

The lemmas before the hypotheses are helpers shared by the two steps. They use no definitions of their own:
prime sums (Chebyshev, Mertens, Turán-Kubilius) and elementary real and finite-sum inequalities.

The proofs are by Mira Leung: github.com/miraleung/formal-conjectures-proofs, erdos-1201, commit c1c94d8,
Apache-2.0, Palomar registry PALOMAR-2026-12-12-000012, written for Lean 4.35. They were ported to Lean 4.33.1
and split into three files to fit the 512 KiB limit: comments and module headers removed, four renamed Mathlib
lemmas adjusted, unused lemmas dropped. The mathematics is unchanged.

Notices kept from the source files and from the NOTICE file of the source folder (Apache License,
Version 2.0, https://www.apache.org/licenses/LICENSE-2.0):
  Copyright 2026 The Formal Conjectures Authors.
  Erdős Problem 1201. Copyright 2026 Mira Leung. This product includes Lean 4 statement definitions
  adapted from google-deepmind/formal-conjectures (Apache-2.0 License):
  FormalConjectures/ErdosProblems/1201.lean
-/

-- Credit: @gearashi
-- Source: https://github.com/miraleung/formal-conjectures-proofs/tree/c1c94d8ad5cf4b2b9718d0fc8488249825257322/erdos-1201 (Mira Leung, Apache-2.0)

section Port_Ws54Reduction
open Finset
namespace Erdos1201.Ws54
open scoped Classical in
theorem liminf_density_mono {A B : Set ℕ} (hAB : A ⊆ B) :
    Filter.atTop.liminf (fun x : ℕ ↦ (((Nat.count (· ∈ A) x : ℝ) / (x : ℝ)) : EReal)) ≤
      Filter.atTop.liminf (fun x : ℕ ↦ (((Nat.count (· ∈ B) x : ℝ) / (x : ℝ)) : EReal)) := by
  refine Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [← EReal.coe_div, ← EReal.coe_div, EReal.coe_le_coe_iff]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg x)
  have hcnt : Nat.count (· ∈ A) x ≤ Nat.count (· ∈ B) x := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    refine Finset.card_le_card fun n hn ↦ ?_
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hAB hn.2⟩
  exact_mod_cast hcnt
lemma sum_two_pow_le (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), 2 ^ j ≤ 2 * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
lemma one_sub_ereal_le {η : EReal} {δ : ℝ} (hη : 0 < η) (hδ : (δ : EReal) < η) :
    (1 - η : EReal) ≤ ((1 - δ : ℝ) : EReal) := by
  cases η with
  | bot => exact absurd hη (not_lt_bot)
  | top =>
    have htop : (1 : EReal) - ⊤ = ⊥ := by simp
    rw [htop]
    exact bot_le
  | coe r =>
    have hδr : δ < r := EReal.coe_lt_coe_iff.mp hδ
    have hsub : (1 : EReal) - (r : EReal) = ((1 - r : ℝ) : EReal) := by
      rw [← EReal.coe_one, ← EReal.coe_sub]
    rw [hsub, EReal.coe_le_coe_iff]
    linarith
end Erdos1201.Ws54
end Port_Ws54Reduction
section Port_Ws54MVT
namespace Erdos1201.Ws54
lemma integral_odd_symm {f : ℝ → ℝ} (L : ℝ) (hodd : ∀ t, f (-t) = -f t) :
    ∫ t in (-L)..L, f t = 0 := by
  have h1 : ∫ t in (-L)..L, f (-t) = ∫ t in (-L)..L, f t := by
    have h := intervalIntegral.integral_comp_neg (a := -L) (b := L) f
    simp only [neg_neg] at h
    exact h
  have h2 : ∫ t in (-L)..L, f (-t) = -(∫ t in (-L)..L, f t) := by
    simp_rw [hodd]
    exact intervalIntegral.integral_neg
  linarith
lemma integral_even_symm {f : ℝ → ℝ} (L : ℝ)
    (heven : ∀ t, f (-t) = f t) (hcont : Continuous f) :
    ∫ t in (-L)..L, f t = 2 * ∫ t in (0 : ℝ)..L, f t := by
  have hsplit : (∫ t in (-L)..(0 : ℝ), f t) + (∫ t in (0 : ℝ)..L, f t) = ∫ t in (-L)..L, f t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hneg : ∫ t in (-L)..(0 : ℝ), f t = ∫ t in (0 : ℝ)..L, f t := by
    have h := intervalIntegral.integral_comp_neg (a := -L) (b := (0 : ℝ)) f
    simp only [neg_zero, neg_neg, heven] at h
    exact h
  linarith
lemma fejer_sin_integral_zero (L α : ℝ) :
    ∫ t in (-L)..L, (1 - |t| / L) * Real.sin (α * t) = 0 := by
  refine integral_odd_symm L fun t ↦ ?_
  simp [abs_neg, Real.sin_neg]
lemma fejer_cos_integral_zero (L : ℝ) (hL : 0 < L) :
    ∫ t in (-L)..L, (1 - |t| / L) * Real.cos (0 * t) = L := by
  have hcont : Continuous (fun t : ℝ ↦ (1 - |t| / L) * Real.cos (0 * t)) :=
    (continuous_const.sub (continuous_abs.div_const L)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [integral_even_symm L (fun t ↦ by simp [abs_neg]) hcont]
  have hcongr :
      ∫ t in (0 : ℝ)..L, (1 - |t| / L) * Real.cos (0 * t) =
        ∫ t in (0 : ℝ)..L, (1 - t / L) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hL.le] at ht
    simp [abs_of_nonneg ht.1]
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / (2 * L)) (1 - t / L) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * L)) ((2 * t) / (2 * L)) t :=
      h2.div_const (2 * L)
    refine (h1.fun_sub h3).congr_deriv ?_
    field_simp [hL.ne']
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 - t / L) MeasureTheory.volume 0 L :=
    (continuous_const.sub (continuous_id.div_const L)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp [hL.ne']
  ring
lemma fejer_cos_integral_ne (L α : ℝ) (hL : 0 < L) (hα : α ≠ 0) :
    ∫ t in (-L)..L, (1 - |t| / L) * Real.cos (α * t) =
      2 * (1 - Real.cos (α * L)) / (L * α ^ 2) := by
  have hcont : Continuous (fun t : ℝ ↦ (1 - |t| / L) * Real.cos (α * t)) :=
    (continuous_const.sub (continuous_abs.div_const L)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [integral_even_symm L (fun t ↦ by simp [abs_neg, Real.cos_neg]) hcont]
  have hcongr :
      ∫ t in (0 : ℝ)..L, (1 - |t| / L) * Real.cos (α * t) =
        ∫ t in (0 : ℝ)..L, (1 - t / L) * Real.cos (α * t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hL.le] at ht
    simp [abs_of_nonneg ht.1]
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt
        (fun x : ℝ ↦ (1 - x / L) * (Real.sin (α * x) / α) - Real.cos (α * x) / (L * α ^ 2))
        ((1 - t / L) * Real.cos (α * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x / L) (-(1 / L)) t := by
      refine ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const L)).congr_deriv ?_
      ring
    have hαt : HasDerivAt (fun x : ℝ ↦ α * x) α t := by
      simpa using ((hasDerivAt_id t).const_mul α)
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (α * x) / α) (Real.cos (α * t)) t := by
      refine ((hαt.sin).div_const α).congr_deriv ?_
      exact mul_div_cancel_right₀ (Real.cos (α * t)) hα
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (α * x) / (L * α ^ 2))
        (-Real.sin (α * t) * α / (L * α ^ 2)) t :=
      (hαt.cos).div_const (L * α ^ 2)
    refine ((hlin.fun_mul hsin).fun_sub hcos).congr_deriv ?_
    field_simp [hL.ne', hα]
    ring
  have hint :
      IntervalIntegrable (fun t : ℝ ↦ (1 - t / L) * Real.cos (α * t)) MeasureTheory.volume 0 L :=
    ((continuous_const.sub (continuous_id.div_const L)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, zero_div, sub_zero, div_self hL.ne',
    sub_self, zero_mul]
  field_simp [hL.ne', hα]
  ring
lemma abs_log_sub_ge {N m n : ℕ}
    (hm : m ∈ Finset.Icc 1 N) (hn : n ∈ Finset.Icc 1 N) :
    |(n : ℝ) - (m : ℝ)| / (N : ℝ) ≤ |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hmpos : (0 : ℝ) < m := by positivity
  have hnpos : (0 : ℝ) < n := by positivity
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans hm1 hmN
    positivity
  have hlog_ge : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ (N : ℝ) →
      (b - a) / (N : ℝ) ≤ Real.log b - Real.log a := by
    intro a b ha hab hbN
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have h2 : Real.log (a / b) = Real.log a - Real.log b := Real.log_div ha.ne' hb.ne'
    have h3 : (b - a) / b ≤ Real.log b - Real.log a := by
      have : 1 - a / b = (b - a) / b := by field_simp [hb.ne']
      linarith
    have h4 : (b - a) / (N : ℝ) ≤ (b - a) / b :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hb hbN
    linarith
  rcases le_total (m : ℝ) (n : ℝ) with hmn | hnm
  · have hstep := hlog_ge hmpos hmn (by exact_mod_cast hnN)
    rw [abs_of_nonneg (sub_nonneg.mpr hmn),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hmpos hmn))]
    exact hstep
  · have hstep := hlog_ge hnpos hnm (by exact_mod_cast hmN)
    rw [abs_sub_comm (n : ℝ) (m : ℝ), abs_sub_comm (Real.log (n : ℝ)) (Real.log (m : ℝ)),
      abs_of_nonneg (sub_nonneg.mpr hnm),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hnpos hnm))]
    exact hstep
lemma sum_inv_sq_Icc_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have haux : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hsplit, Finset.sum_insert hnotmem]
        have hmpos : (0 : ℝ) < m := by positivity
        have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hdiff : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
          have : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
            field_simp [hmpos.ne', hm1pos.ne']
            ring
          rw [this]
          apply one_div_le_one_div_of_le (mul_pos hmpos hm1pos)
          nlinarith
        push_cast
        linarith
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    have hMpos : (0 : ℝ) < M := by positivity
    have hle := haux M hM1
    have : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
    linarith
lemma sum_inv_sub_sq_erase_le (N m : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).erase m, (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2 ≤ 4 := by
  have hsplit :
      (Finset.Icc 1 N).erase m =
        ((Finset.Icc 1 N).filter (· < m)) ∪ ((Finset.Icc 1 N).filter (m < ·)) := by
    ext n
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_filter]
    omega
  have hdisj : Disjoint ((Finset.Icc 1 N).filter (· < m)) ((Finset.Icc 1 N).filter (m < ·)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft :
      ∑ n ∈ (Finset.Icc 1 N).filter (· < m), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2 ≤ 2 := by
    have hinj : Set.InjOn (fun n : ℕ ↦ m - n) ((Finset.Icc 1 N).filter (· < m) : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
      dsimp only at hxy
      omega
    have hmaps :
        Set.MapsTo (fun n : ℕ ↦ m - n)
          ((Finset.Icc 1 N).filter (· < m) : Set ℕ) (Finset.Icc 1 m : Set ℕ) := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      omega
    have hle :
        ∑ n ∈ (Finset.Icc 1 N).filter (· < m), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2 ≤
          ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 := by
      calc
        ∑ n ∈ (Finset.Icc 1 N).filter (· < m), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2
            = ∑ n ∈ (Finset.Icc 1 N).filter (· < m), (1 : ℝ) / ((m - n : ℕ) : ℝ) ^ 2 := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              have hlt : n < m := (Finset.mem_filter.mp hn).2
              rw [Nat.cast_sub hlt.le]
              ring
        _ = ∑ k ∈ ((Finset.Icc 1 N).filter (· < m)).image (fun n ↦ m - n),
              (1 : ℝ) / (k : ℝ) ^ 2 := by
              rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)]
        _ ≤ ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
              intro k hk
              rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
              exact hmaps hn
    exact le_trans hle (sum_inv_sq_Icc_le m)
  have hright :
      ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2 ≤ 2 := by
    have hinj : Set.InjOn (fun n : ℕ ↦ n - m) ((Finset.Icc 1 N).filter (m < ·) : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
      dsimp only at hxy
      omega
    have hmaps :
        Set.MapsTo (fun n : ℕ ↦ n - m)
          ((Finset.Icc 1 N).filter (m < ·) : Set ℕ) (Finset.Icc 1 N : Set ℕ) := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      omega
    have hle :
        ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2 ≤
          ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
      calc
        ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), (1 : ℝ) / ((n : ℝ) - (m : ℝ)) ^ 2
            = ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), (1 : ℝ) / ((n - m : ℕ) : ℝ) ^ 2 := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              have hlt : m < n := (Finset.mem_filter.mp hn).2
              rw [Nat.cast_sub hlt.le]
        _ = ∑ k ∈ ((Finset.Icc 1 N).filter (m < ·)).image (fun n ↦ n - m),
              (1 : ℝ) / (k : ℝ) ^ 2 := by
              rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)]
        _ ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
              intro k hk
              rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
              exact hmaps hn
    exact le_trans hle (sum_inv_sq_Icc_le N)
  linarith
lemma hasDerivAt_norm_sq_complex {F F' : ℝ → ℂ} {t : ℝ}
    (h : HasDerivAt F (F' t) t) :
    HasDerivAt (fun s : ℝ ↦ ‖F s‖ ^ 2) (2 * (F t * starRingEnd ℂ (F' t)).re) t := by
  have hre : HasDerivAt (fun s : ℝ ↦ (F s).re) (F' t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have him : HasDerivAt (fun s : ℝ ↦ (F s).im) (F' t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  have hsum :
      HasDerivAt (fun s : ℝ ↦ (F s).re ^ 2 + (F s).im ^ 2)
        (2 * (F t).re * (F' t).re + 2 * (F t).im * (F' t).im) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (F s).re ^ 2) (2 * (F t).re ^ 1 * (F' t).re) t :=
      hre.pow 2
    have h2 : HasDerivAt (fun s : ℝ ↦ (F s).im ^ 2) (2 * (F t).im ^ 1 * (F' t).im) t :=
      him.pow 2
    refine (h1.fun_add h2).congr_deriv ?_
    ring
  have hfn : (fun s : ℝ ↦ ‖F s‖ ^ 2) = fun s : ℝ ↦ (F s).re ^ 2 + (F s).im ^ 2 := by
    ext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hfn]
  convert hsum using 1
  simp [Complex.mul_re]
  ring
theorem gallagher_sobolev {F F' : ℝ → ℂ} {a t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a (a + 1))
    (hderiv : ∀ t ∈ Set.Icc a (a + 1), HasDerivAt F (F' t) t)
    (hcont : ContinuousOn F' (Set.Icc a (a + 1))) :
    ‖F t₀‖ ^ 2 ≤ 3 * (∫ t in a..(a + 1), ‖F t‖ ^ 2) + ∫ t in a..(a + 1), ‖F' t‖ ^ 2 := by
  have hF_cont : ContinuousOn F (Set.Icc a (a + 1)) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn (fun t : ℝ ↦ 2 * (F t * starRingEnd ℂ (F' t)).re)
      (Set.Icc a (a + 1)) := by
    refine continuousOn_const.mul (Complex.continuous_re.comp_continuousOn ?_)
    exact hF_cont.mul (Complex.continuous_conj.comp_continuousOn hcont)
  have hFsq_cont : ContinuousOn (fun t : ℝ ↦ ‖F t‖ ^ 2) (Set.Icc a (a + 1)) :=
    (continuous_norm.comp_continuousOn hF_cont).pow 2
  have hF'sq_cont : ContinuousOn (fun t : ℝ ↦ ‖F' t‖ ^ 2) (Set.Icc a (a + 1)) :=
    (continuous_norm.comp_continuousOn hcont).pow 2
  have hFsq_int : IntervalIntegrable (fun t : ℝ ↦ ‖F t‖ ^ 2) MeasureTheory.volume a (a + 1) :=
    hFsq_cont.intervalIntegrable_of_Icc (by linarith)
  have hF'sq_int : IntervalIntegrable (fun t : ℝ ↦ ‖F' t‖ ^ 2) MeasureTheory.volume a (a + 1) :=
    hF'sq_cont.intervalIntegrable_of_Icc (by linarith)
  have hg_bound : ∀ u : ℝ,
      |2 * (F u * starRingEnd ℂ (F' u)).re| ≤ ‖F u‖ ^ 2 + ‖F' u‖ ^ 2 := by
    intro u
    have hre : |(F u * starRingEnd ℂ (F' u)).re| ≤ ‖F u‖ * ‖F' u‖ := by
      calc
        |(F u * starRingEnd ℂ (F' u)).re| ≤ ‖F u * starRingEnd ℂ (F' u)‖ :=
          Complex.abs_re_le_norm _
        _ = ‖F u‖ * ‖F' u‖ := by simp
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg (‖F u‖ - ‖F' u‖)]
  have hpt : ∀ s ∈ Set.Icc a (a + 1),
      ‖F t₀‖ ^ 2 ≤
        ‖F s‖ ^ 2 + ((∫ u in a..(a + 1), ‖F u‖ ^ 2) + ∫ u in a..(a + 1), ‖F' u‖ ^ 2) := by
    intro s hs
    have hsub_uIcc : Set.uIcc s t₀ ⊆ Set.Icc a (a + 1) :=
      Set.uIcc_subset_Icc hs ht₀
    have hg_int_st :
        IntervalIntegrable (fun u : ℝ ↦ 2 * (F u * starRingEnd ℂ (F' u)).re)
          MeasureTheory.volume s t₀ :=
      (hg_cont.mono hsub_uIcc).intervalIntegrable
    have hftc :
        ∫ u in s..t₀, 2 * (F u * starRingEnd ℂ (F' u)).re = ‖F t₀‖ ^ 2 - ‖F s‖ ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ hasDerivAt_norm_sq_complex (hderiv u (hsub_uIcc hu))) hg_int_st
    have habs_int :
        |∫ u in s..t₀, 2 * (F u * starRingEnd ℂ (F' u)).re| ≤
          (∫ u in a..(a + 1), ‖F u‖ ^ 2) + ∫ u in a..(a + 1), ‖F' u‖ ^ 2 := by
      have hsub_le : ∀ {p q : ℝ}, a ≤ p → p ≤ q → q ≤ a + 1 →
          |∫ u in p..q, 2 * (F u * starRingEnd ℂ (F' u)).re| ≤
            ∫ u in a..(a + 1), (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) := by
        intro p q hap hpq hqa
        have hpq_sub : Set.Icc p q ⊆ Set.Icc a (a + 1) :=
          fun u hu ↦ ⟨le_trans hap hu.1, le_trans hu.2 hqa⟩
        have hg_abs_int :
            IntervalIntegrable (fun u : ℝ ↦ |2 * (F u * starRingEnd ℂ (F' u)).re|)
              MeasureTheory.volume p q :=
          ((continuous_abs.comp_continuousOn (hg_cont.mono hpq_sub))).intervalIntegrable_of_Icc hpq
        have hsum_cont :
            ContinuousOn (fun u : ℝ ↦ ‖F u‖ ^ 2 + ‖F' u‖ ^ 2) (Set.Icc a (a + 1)) :=
          hFsq_cont.add hF'sq_cont
        have h1 :
            |∫ u in p..q, 2 * (F u * starRingEnd ℂ (F' u)).re| ≤
              ∫ u in p..q, |2 * (F u * starRingEnd ℂ (F' u)).re| :=
          intervalIntegral.abs_integral_le_integral_abs hpq
        have h2 :
            ∫ u in p..q, |2 * (F u * starRingEnd ℂ (F' u)).re| ≤
              ∫ u in p..q, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) :=
          intervalIntegral.integral_mono_on hpq hg_abs_int
            ((hsum_cont.mono hpq_sub).intervalIntegrable_of_Icc hpq) (fun u _ ↦ hg_bound u)
        have h3 :
            ∫ u in p..q, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) ≤
              ∫ u in a..(a + 1), (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) := by
          have ha_p :
              (∫ u in a..p, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2)) +
                (∫ u in p..q, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2)) =
              ∫ u in a..q, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) :=
            intervalIntegral.integral_add_adjacent_intervals
              ((hsum_cont.mono (fun u hu ↦ ⟨hu.1, le_trans hu.2 (le_trans hpq hqa)⟩)).intervalIntegrable_of_Icc hap)
              ((hsum_cont.mono hpq_sub).intervalIntegrable_of_Icc hpq)
          have ha_q :
              (∫ u in a..q, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2)) +
                (∫ u in q..(a + 1), (‖F u‖ ^ 2 + ‖F' u‖ ^ 2)) =
              ∫ u in a..(a + 1), (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) :=
            intervalIntegral.integral_add_adjacent_intervals
              ((hsum_cont.mono (fun u hu ↦ ⟨hu.1, le_trans hu.2 hqa⟩)).intervalIntegrable_of_Icc
                (le_trans hap hpq))
              ((hsum_cont.mono (fun u hu ↦ ⟨le_trans (le_trans hap hpq) hu.1, hu.2⟩)).intervalIntegrable_of_Icc hqa)
          have hnn1 : 0 ≤ ∫ u in a..p, (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) :=
            intervalIntegral.integral_nonneg hap fun _ _ ↦ by positivity
          have hnn2 : 0 ≤ ∫ u in q..(a + 1), (‖F u‖ ^ 2 + ‖F' u‖ ^ 2) :=
            intervalIntegral.integral_nonneg hqa fun _ _ ↦ by positivity
          linarith
        exact le_trans h1 (le_trans h2 h3)
      rw [← intervalIntegral.integral_add hFsq_int hF'sq_int]
      rcases le_total s t₀ with hst | hts
      · exact hsub_le hs.1 hst ht₀.2
      · rw [intervalIntegral.integral_symm, abs_neg]
        exact hsub_le ht₀.1 hts hs.2
    have hle_abs : ∫ u in s..t₀, 2 * (F u * starRingEnd ℂ (F' u)).re ≤
        |∫ u in s..t₀, 2 * (F u * starRingEnd ℂ (F' u)).re| := le_abs_self _
    linarith
  have hint_mono :=
    intervalIntegral.integral_mono_on (a := a) (b := a + 1) (by linarith)
      intervalIntegrable_const
      (hFsq_int.add intervalIntegrable_const)
      hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hFsq_int intervalIntegrable_const,
    intervalIntegral.integral_const] at hint_mono
  simp only [add_sub_cancel_left, smul_eq_mul, one_mul] at hint_mono
  have hFsq_nn : 0 ≤ ∫ t in a..(a + 1), ‖F t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  linarith
end Erdos1201.Ws54
end Port_Ws54MVT
section Port_Ws54Parseval
open MeasureTheory Filter Set Finset Real
open scoped Topology FourierTransform ComplexInnerProductSpace SchwartzMap ENNReal
namespace Erdos1201.Ws54
lemma plancherel_L1_L2 {f : ℝ → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hFf2 : MemLp (𝓕 f) 2 volume) :
    ∫ u : ℝ, ‖f u‖ ^ 2 = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let fL2 : Lp ℂ 2 volume := hf2.toLp f
  let F1 : Lp ℂ 2 volume := 𝓕 fL2
  let F2 : Lp ℂ 2 volume := hFf2.toLp (𝓕 f)
  have hF_eq : F1 = F2 := by
    have hker : F1 - F2 ∈ (Lp.toTemperedDistributionCLM ℂ volume 2).ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
      simp only [Lp.toTemperedDistributionCLM_apply]
      change ((𝓕 fL2 : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) = (F2 : 𝓢'(ℝ, ℂ))
      rw [← Lp.fourier_toTemperedDistribution_eq]
      ext g
      rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
        Lp.toTemperedDistribution_apply]
      have h1 : ∫ x : ℝ, (𝓕 g) x • fL2 x = ∫ x : ℝ, (𝓕 (g : ℝ → ℂ)) x • f x := by
        apply integral_congr_ae
        filter_upwards [hf2.coeFn_toLp] with x hx
        rw [hx, SchwartzMap.fourier_coe]
      have h2 : ∫ x : ℝ, g x • F2 x = ∫ x : ℝ, g x • (𝓕 f) x := by
        apply integral_congr_ae
        filter_upwards [hFf2.coeFn_toLp] with x hx
        rw [hx]
      rw [h1, h2]
      have hflip : (innerₗ ℝ).flip = innerₗ ℝ :=
        LinearMap.ext₂ fun x y ↦ by simp [mul_comm]
      have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner (g.integrable (μ := volume)) hf1
      rw [hflip] at hswap
      exact hswap
    rw [Lp.ker_toTemperedDistributionCLM_eq_bot] at hker
    exact sub_eq_zero.mp hker
  have hinner : ⟪F2, F2⟫ = ⟪fL2, fL2⟫ := by
    rw [← hF_eq]
    exact Lp.inner_fourier_eq fL2 fL2
  have h_re : RCLike.re ⟪fL2, fL2⟫ = RCLike.re ⟪F2, F2⟫ := congrArg RCLike.re hinner.symm
  have hL : RCLike.re ⟪fL2, fL2⟫ = ∫ u : ℝ, ‖f u‖ ^ 2 := by
    rw [L2.inner_def]
    have heq : (fun u : ℝ ↦ ⟪fL2 u, fL2 u⟫) =ᵐ[volume]
        (fun u : ℝ ↦ Complex.ofRealLI (‖f u‖ ^ 2)) := by
      filter_upwards [hf2.coeFn_toLp] with u hu
      rw [hu, inner_self_eq_norm_sq_to_K]
      simp [Complex.ofRealLI_apply]
    rw [integral_congr_ae heq, Complex.ofRealLI.integral_comp_comm]
    simp [Complex.ofRealLI_apply]
  have hR : RCLike.re ⟪F2, F2⟫ = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 := by
    rw [L2.inner_def]
    have heq : (fun ξ : ℝ ↦ ⟪F2 ξ, F2 ξ⟫) =ᵐ[volume]
        (fun ξ : ℝ ↦ Complex.ofRealLI (‖𝓕 f ξ‖ ^ 2)) := by
      filter_upwards [hFf2.coeFn_toLp] with ξ hξ
      rw [hξ, inner_self_eq_norm_sq_to_K]
      simp [Complex.ofRealLI_apply]
    rw [integral_congr_ae heq, Complex.ofRealLI.integral_comp_comm]
    simp [Complex.ofRealLI_apply]
  linarith
lemma norm_exp_mul_I_sub_one_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((u : ℂ) * Complex.I) * Complex.I) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I
    exact h1.cexp
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I) * Complex.I) volume 0 x :=
    (Continuous.intervalIntegrable (by fun_prop) 0 x)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at heq
  rw [← heq]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) x,
      ‖Complex.exp ((u : ℂ) * Complex.I) * Complex.I‖ ≤ (1 : ℝ) := by
    intro u _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound
lemma mem_Ico_log_iff {n : ℕ} (hn : 0 < n) (δ u : ℝ) :
    (Real.exp u < (n : ℝ) ∧ (n : ℝ) ≤ Real.exp u * Real.exp δ) ↔
      u ∈ Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ)) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h2' : (n : ℝ) ≤ Real.exp (u + δ) := by rwa [Real.exp_add]
      have hlog := Real.log_le_log hn' h2'
      rw [Real.log_exp] at hlog
      linarith
    · have hlog := Real.log_lt_log (Real.exp_pos u) h1
      rwa [Real.log_exp] at hlog
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hexp := Real.exp_lt_exp.mpr h2
      rwa [Real.exp_log hn'] at hexp
    · have hexp := Real.exp_le_exp.mpr (show Real.log (n : ℝ) ≤ u + δ by linarith)
      rwa [Real.exp_log hn', Real.exp_add] at hexp
lemma integral_univ_eq_two_mul_Ioi_of_even {g : ℝ → ℝ}
    (heven : ∀ t : ℝ, g (-t) = g t) :
    ∫ t : ℝ, g t = 2 * ∫ t in Set.Ioi (0 : ℝ), g t := by
  have habs : (fun t : ℝ ↦ g t) = fun t : ℝ ↦ g |t| := by
    ext t
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, heven]
  nth_rw 1 [habs]
  rw [_root_.integral_comp_abs]
lemma sum_sq_coeff_le (c : ℕ → ℝ) {X : ℕ} (hX : 4 ≤ X)
    (hc0 : ∀ n, 0 ≤ c n) (hc1 : ∀ n, c n ≤ 1) :
    ∑ n ∈ Finset.Icc X (4 * X), (c n / (n : ℝ)) ^ 2 ≤ 4 / (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  calc
    ∑ n ∈ Finset.Icc X (4 * X), (c n / (n : ℝ)) ^ 2
        ≤ ∑ _n ∈ Finset.Icc X (4 * X), (1 / (X : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hnX : (X : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1
      exact pow_le_pow_left₀ (div_nonneg (hc0 n) (by positivity))
        (div_le_div₀ zero_le_one (hc1 n) hXpos hnX) 2
    _ = ((Finset.Icc X (4 * X)).card : ℝ) * (1 / (X : ℝ)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (X : ℝ)) * (1 / (X : ℝ)) ^ 2 := by
      have hcard : ((Finset.Icc X (4 * X)).card : ℝ) ≤ 4 * (X : ℝ) := by
        rw [Nat.card_Icc]
        have : 4 * X + 1 - X ≤ 4 * X := by omega
        exact_mod_cast this
      gcongr
    _ = 4 / (X : ℝ) := by field_simp [hXpos.ne']
lemma Ioi_eq_iUnion_dyadic {Tmax : ℝ} (hT : 0 < Tmax) :
    Set.Ioi Tmax = ⋃ k : ℕ, Set.Ioc ((2 : ℝ) ^ k * Tmax) ((2 : ℝ) ^ (k + 1) * Tmax) := by
  ext t
  simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
  constructor
  · intro ht
    have hratio : 1 < t / Tmax := (one_lt_div hT).mpr ht
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.log (t / Tmax) / Real.log 2)
    have h2k : t / Tmax < (2 : ℝ) ^ k := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : Real.log (t / Tmax) < (k : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hk
      rw [← Real.log_pow] at h1
      exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp h1
    open scoped Classical in
    have hex : ∃ m : ℕ, t ≤ (2 : ℝ) ^ (m + 1) * Tmax := by
      refine ⟨k, ?_⟩
      have : t < (2 : ℝ) ^ k * Tmax := (div_lt_iff₀ hT).mp h2k
      have : (2 : ℝ) ^ k * Tmax ≤ (2 : ℝ) ^ (k + 1) * Tmax := by
        rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      linarith
    have hm_le : t ≤ (2 : ℝ) ^ (Nat.find hex + 1) * Tmax := Nat.find_spec hex
    generalize hm : Nat.find hex = m at hm_le ⊢
    refine ⟨m, ?_, hm_le⟩
    cases m with
    | zero => simpa using ht
    | succ m' =>
      have hlt : ¬ (t ≤ (2 : ℝ) ^ (m' + 1) * Tmax) :=
        Nat.find_min hex (hm.symm ▸ Nat.lt_succ_self m')
      exact lt_of_not_ge hlt
  · rintro ⟨k, h1, _⟩
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith
lemma pairwise_disjoint_dyadic {Tmax : ℝ} (hT : 0 < Tmax) :
    Pairwise (Function.onFun Disjoint fun k : ℕ ↦
      Set.Ioc ((2 : ℝ) ^ k * Tmax) ((2 : ℝ) ^ (k + 1) * Tmax)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Function.onFun, Set.disjoint_left]
  intro t hti htj
  have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
  have : (2 : ℝ) ^ (i + 1) * Tmax ≤ (2 : ℝ) ^ j * Tmax := by nlinarith
  linarith [hti.2, htj.1]
end Erdos1201.Ws54
end Port_Ws54Parseval
section Port_Ws54Primes
open Finset
namespace Erdos1201.Ws54
theorem chebyshev_pi_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * x / Real.log x := by
  refine ⟨2 * Real.log 4 + 2, by positivity, fun x hx ↦ ?_⟩
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hpi := Chebyshev.pi_le_log4_mul_div hx1
  have hsqrt_log : Real.log √x = Real.log x / 2 := Real.log_sqrt hx0.le
  have hlog_le : Real.log x ≤ 2 * √x := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    linarith [hsqrt_log]
  have hsqrt_le : √x ≤ 2 * x / Real.log x := by
    rw [le_div_iff₀ hlog]
    calc
      √x * Real.log x ≤ √x * (2 * √x) :=
        mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg x)
      _ = 2 * (√x * √x) := by ring
      _ = 2 * x := by rw [Real.mul_self_sqrt hx0.le]
  calc
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ Real.log 4 * x / Real.log √x + √x := hpi
    _ = 2 * Real.log 4 * x / Real.log x + √x := by
      rw [hsqrt_log]
      ring
    _ ≤ 2 * Real.log 4 * x / Real.log x + 2 * x / Real.log x := by linarith
    _ = (2 * Real.log 4 + 2) * x / Real.log x := by ring
lemma harmonic_Ioc_le_log (M N : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, (1 : ℝ) / (n : ℝ) ≤ Real.log ((N : ℝ) / (M : ℝ)) := by
  induction N, hMN using Nat.le_induction with
  | base =>
    simp [div_self (show (M : ℝ) ≠ 0 by positivity)]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      have h2 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) =
          -Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      rw [h2] at h1
      have h3 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      linarith
    rw [Finset.sum_Ioc_succ_top hk]
    calc
      ∑ n ∈ Finset.Ioc M k, (1 : ℝ) / (n : ℝ) + (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
        ≤ Real.log ((k : ℝ) / (M : ℝ)) + Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) :=
          add_le_add ih hstep
      _ = Real.log (((k : ℝ) / (M : ℝ)) * (((k + 1 : ℕ) : ℝ) / (k : ℝ))) :=
          (Real.log_mul (div_pos hk_pos hM_pos).ne' (div_pos hk1_pos hk_pos).ne').symm
      _ = Real.log (((k + 1 : ℕ) : ℝ) / (M : ℝ)) := by
          congr 1
          field_simp
theorem harmonic_Ioc_le (M N : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, (1 : ℝ) / (n : ℝ) ≤ Real.log ((N : ℝ) / (M : ℝ)) + 1 / (M : ℝ) := by
  have h1 := harmonic_Ioc_le_log M N hM hMN
  have h2 : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  linarith
lemma recip_sq_Ioc_le (P N : ℕ) (hP : 1 ≤ P) (hPN : P ≤ N) :
    ∑ n ∈ Finset.Ioc P N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (P : ℝ) - 1 / (N : ℝ) := by
  induction N, hPN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      have hdiff : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
          1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      rw [hdiff]
      gcongr
      rw [sq]
      gcongr
      omega
    rw [Finset.sum_Ioc_succ_top hk]
    linarith
theorem prime_recip_sq_sum_le (P N : ℕ) (hP : 2 ≤ P) :
    ∑ p ∈ (Finset.Ioc P N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 / (P : ℝ) := by
  have hsub :
      ∑ p ∈ (Finset.Ioc P N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      ∑ n ∈ Finset.Ioc P N, (1 : ℝ) / ((n : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
  rcases le_or_gt N P with hNP | hPN
  · rw [Finset.Ioc_eq_empty_of_le hNP, Finset.filter_empty, Finset.sum_empty]
    positivity
  · have h1 := recip_sq_Ioc_le P N (by omega) hPN.le
    have h2 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have h3 : (0 : ℝ) ≤ 1 / (P : ℝ) := by positivity
    have h4 : (2 : ℝ) / (P : ℝ) = 2 * (1 / (P : ℝ)) := by ring
    linarith
lemma log_factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) ∧
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  constructor
  · have hst := Stirling.le_log_factorial_stirling (n := n) (by omega)
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg h2pi
    linarith
  · have hfac_le : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast Nat.factorial_le_pow n
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    calc
      Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hfac_pos hfac_le
      _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n
lemma sum_inv_mul_sqrt_le (n : ℕ) :
    ∑ m ∈ Finset.Icc 2 n, (1 : ℝ) / ((m : ℝ) * √(m : ℝ)) ≤ 2 := by
  rcases lt_or_ge n 2 with hn | hn
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    norm_num
  · have htele :
        ∑ m ∈ Finset.Icc 2 n, (1 : ℝ) / ((m : ℝ) * √(m : ℝ)) ≤
        2 / √(1 : ℝ) - 2 / √(n : ℝ) := by
      induction n, hn using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_ofNat, Real.sqrt_one, div_one]
        have hsqrt2_pos : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
        have hsq2 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
        have hdiv2 : (2 : ℝ) / √(2 : ℝ) = √(2 : ℝ) := by
          rw [div_eq_iff hsqrt2_pos.ne']
          linarith
        have hge : (5 / 4 : ℝ) ≤ √(2 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
        rw [hdiv2, div_le_iff₀ (by positivity)]
        nlinarith
      | succ k hk ih =>
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hsk_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
        have hsk1_pos : 0 < √((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
        have hsk_le : √(k : ℝ) ≤ √((k + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
        have hsq_diff : (√((k + 1 : ℕ) : ℝ) - √(k : ℝ)) * (√((k + 1 : ℕ) : ℝ) + √(k : ℝ)) = 1 := by
          have h1 := Real.mul_self_sqrt hk1_pos.le
          have h2 := Real.mul_self_sqrt hk_pos.le
          push_cast at h1 ⊢
          nlinarith
        have hstep :
            (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ)) ≤
            2 / √(k : ℝ) - 2 / √((k + 1 : ℕ) : ℝ) := by
          have hdenom :
              √(k : ℝ) * √((k + 1 : ℕ) : ℝ) * (√((k + 1 : ℕ) : ℝ) + √(k : ℝ)) ≤
              2 * (((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ)) := by
            have h1 : √(k : ℝ) * √((k + 1 : ℕ) : ℝ) ≤ √((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hsk_le hsk1_pos.le
            have h2 : √((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
              Real.mul_self_sqrt hk1_pos.le
            have h3 : √((k + 1 : ℕ) : ℝ) + √(k : ℝ) ≤ 2 * √((k + 1 : ℕ) : ℝ) := by linarith
            calc
              √(k : ℝ) * √((k + 1 : ℕ) : ℝ) * (√((k + 1 : ℕ) : ℝ) + √(k : ℝ))
                ≤ ((k + 1 : ℕ) : ℝ) * (2 * √((k + 1 : ℕ) : ℝ)) :=
                  mul_le_mul (h1.trans_eq h2) h3 (by positivity) hk1_pos.le
              _ = 2 * (((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ)) := by ring
          have hdiff_eq :
              2 / √(k : ℝ) - 2 / √((k + 1 : ℕ) : ℝ) =
              2 / (√(k : ℝ) * √((k + 1 : ℕ) : ℝ) * (√((k + 1 : ℕ) : ℝ) + √(k : ℝ))) := by
            have hsum_pos : 0 < √((k + 1 : ℕ) : ℝ) + √(k : ℝ) := by positivity
            field_simp
            linarith [hsq_diff]
          rw [hdiff_eq]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        rw [Finset.sum_Icc_succ_top (by omega)]
        linarith
    have hnonneg : (0 : ℝ) ≤ 2 / √(n : ℝ) := by positivity
    simp only [Real.sqrt_one, div_one] at htele
    linarith
lemma log_prime_div_mul_sub_one_sum_le (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hsub : (Finset.Icc 1 n).filter Nat.Prime ⊆ Finset.Icc 2 n := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.2.two_le, hp.1.2⟩
  have hterm : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      4 * ((1 : ℝ) / ((p : ℝ) * √(p : ℝ))) := by
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hlogp : Real.log (p : ℝ) ≤ 2 * √(p : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp_pos)
      have h2 : Real.log √(p : ℝ) = Real.log (p : ℝ) / 2 := Real.log_sqrt hp_pos.le
      linarith
    have hpm1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hsq : √(p : ℝ) * √(p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
    calc
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ (2 * √(p : ℝ)) / ((p : ℝ) * ((p : ℝ) / 2)) := by
          gcongr
      _ = 4 * ((1 : ℝ) / ((p : ℝ) * √(p : ℝ))) := by
          have hsp : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
          field_simp
          nlinarith [hsq]
  calc
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          4 * ((1 : ℝ) / ((p : ℝ) * √(p : ℝ))) := Finset.sum_le_sum hterm
    _ = 4 * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          (1 : ℝ) / ((p : ℝ) * √(p : ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ 4 * ∑ m ∈ Finset.Icc 2 n, (1 : ℝ) / ((m : ℝ) * √(m : ℝ)) := by
        gcongr
    _ ≤ 4 * 2 := by
        exact mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le n) (by norm_num)
    _ = 8 := by norm_num
lemma log_factorial_eq_sum_padicValNat (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) := by
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hpf : n.factorial.primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨hp.one_le, hp.dvd_factorial.mp hdvd⟩, hp⟩
    · rintro ⟨⟨_, hpn⟩, hp⟩
      exact ⟨hp, hp.dvd_factorial.mpr hpn, hfac_ne⟩
  have hprod : (n.factorial : ℝ) =
      ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        ((p : ℝ) ^ (padicValNat p n.factorial)) := by
    have hnat : n.factorial =
        ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ^ (n.factorial.factorization p) := by
      rw [← hpf, ← Nat.prod_factorization_eq_prod_primeFactors,
        Nat.prod_factorization_pow_eq_self hfac_ne]
    conv_lhs => rw [hnat]
    push_cast
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.factorization_def _ (Finset.mem_filter.mp hp).2]
  rw [hprod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Real.log_pow]
  · intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    exact (pow_pos hp_pos _).ne'
lemma mertens_first_nat {n : ℕ} (hn : 1 ≤ n) :
    |∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) -
      Real.log (n : ℝ)| ≤ 9 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let Ps := (Finset.Icc 1 n).filter Nat.Prime
  have hval : ∀ p ∈ Ps,
      (padicValNat p n.factorial : ℝ) =
        ((n / p : ℕ) : ℝ) + (padicValNat p (n / p).factorial : ℝ) := by
    intro p hp
    have : Fact p.Prime := ⟨(Finset.mem_filter.mp hp).2⟩
    have h1 : padicValNat p n.factorial = padicValNat p (p * (n / p)).factorial :=
      (padicValNat_mul_div_factorial n).symm
    have h2 : padicValNat p (p * (n / p)).factorial =
        padicValNat p (n / p).factorial + n / p :=
      padicValNat_factorial_mul (n / p)
    have h3 : padicValNat p n.factorial = n / p + padicValNat p (n / p).factorial := by
      omega
    exact_mod_cast h3
  have hlogfac :
      Real.log (n.factorial : ℝ) =
        ∑ p ∈ Ps, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) +
        ∑ p ∈ Ps, (padicValNat p (n / p).factorial : ℝ) * Real.log (p : ℝ) := by
    rw [log_factorial_eq_sum_padicValNat, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hval p hp, add_mul]
  let E1 : ℝ := (1 / (n : ℝ)) *
      ∑ p ∈ Ps, ((n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ)) * Real.log (p : ℝ)
  let E2 : ℝ := (1 / (n : ℝ)) *
      ∑ p ∈ Ps, (padicValNat p (n / p).factorial : ℝ) * Real.log (p : ℝ)
  have hM_eq :
      ∑ p ∈ Ps, Real.log (p : ℝ) / (p : ℝ) - Real.log (n.factorial : ℝ) / (n : ℝ) =
        E1 - E2 := by
    have hsum1 :
        ∑ p ∈ Ps, Real.log (p : ℝ) / (p : ℝ) =
          (1 / (n : ℝ)) * ∑ p ∈ Ps, ((n : ℝ) / (p : ℝ)) * Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      field_simp
    rw [hsum1, hlogfac]
    simp only [E1, E2]
    have hsub_eq :
        ∑ p ∈ Ps, ((n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ)) * Real.log (p : ℝ) =
        ∑ p ∈ Ps, ((n : ℝ) / (p : ℝ)) * Real.log (p : ℝ) -
        ∑ p ∈ Ps, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsub_eq]
    ring
  have hE1_nonneg : 0 ≤ E1 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp ↦ ?_)
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    have hdiv_le : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := Nat.cast_div_le
    exact mul_nonneg (by linarith) hlogp
  have hE1_le : E1 ≤ Real.log 4 := by
    have hsum_le :
        ∑ p ∈ Ps, ((n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ)) * Real.log (p : ℝ) ≤
          ∑ p ∈ Ps, Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      have hrem : (n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ) ≤ 1 := by
        have hmod := Nat.div_add_mod n p
        have hmod_lt : ((n % p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast Nat.mod_lt n hp_prime.pos
        have hcast : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) := by
          exact_mod_cast hmod.symm
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
        linarith
      nlinarith
    have htheta_eq : ∑ p ∈ Ps, Real.log (p : ℝ) = Chebyshev.theta (n : ℝ) := by
      rw [Chebyshev.theta, Nat.floor_natCast]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p
      simp only [Ps, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.pos, h2⟩, hp⟩, fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.one_le, h2⟩, hp⟩⟩
    have htheta_le : Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) :=
      Chebyshev.theta_le_log4_mul_x hn_pos.le
    calc
      E1 ≤ (1 / (n : ℝ)) * ∑ p ∈ Ps, Real.log (p : ℝ) := by
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / (n : ℝ)) * Chebyshev.theta (n : ℝ) := by rw [htheta_eq]
      _ ≤ (1 / (n : ℝ)) * (Real.log 4 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left htheta_le (by positivity)
      _ = Real.log 4 := by field_simp
  have hE2_nonneg : 0 ≤ E2 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp ↦ ?_)
    have hlogp : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
    positivity
  have hE2_le : E2 ≤ 8 := by
    have hterm_le : ∀ p ∈ Ps,
        (padicValNat p (n / p).factorial : ℝ) * Real.log (p : ℝ) ≤
          (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have : Fact p.Prime := ⟨hp_prime⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        linarith
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      have hval_le : ((p : ℝ) - 1) * (padicValNat p (n / p).factorial : ℝ) ≤ ((n / p : ℕ) : ℝ) := by
        rcases eq_or_ne (n / p) 0 with h0 | hne
        · simp [h0]
        · have hlt := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hne
          have hcast : ((p - 1 : ℕ) : ℝ) * (padicValNat p (n / p).factorial : ℝ) ≤
              ((n / p : ℕ) : ℝ) := by
            exact_mod_cast hlt.le
          rwa [Nat.cast_sub hp_prime.one_le, Nat.cast_one] at hcast
      have hdiv_le : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := Nat.cast_div_le
      have hv : (padicValNat p (n / p).factorial : ℝ) ≤
          (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [le_div_iff₀ (mul_pos hp_pos hpm1_pos)]
        have h1 : ((p : ℝ) - 1) * (padicValNat p (n / p).factorial : ℝ) ≤ (n : ℝ) / (p : ℝ) :=
          hval_le.trans hdiv_le
        have h2 := (le_div_iff₀ hp_pos).mp h1
        linarith
      calc
        (padicValNat p (n / p).factorial : ℝ) * Real.log (p : ℝ)
          ≤ ((n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hv hlogp
        _ = (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    calc
      E2 ≤ (1 / (n : ℝ)) * ∑ p ∈ Ps,
            (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
      _ = ∑ p ∈ Ps, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel hn_pos.ne', one_mul]
      _ ≤ 8 := log_prime_div_mul_sub_one_sum_le n
  have hlog4_le : Real.log 4 ≤ 8 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hfac := log_factorial_bounds hn
  have hfac_div_lo : Real.log (n : ℝ) - 1 ≤ Real.log (n.factorial : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    linarith [hfac.1]
  have hfac_div_hi : Real.log (n.factorial : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    linarith [hfac.2]
  rw [abs_le]
  constructor <;> linarith
theorem mertens_first :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) - Real.log x| ≤ C := by
  refine ⟨10, by norm_num, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hn2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hn1 : 1 ≤ ⌊x⌋₊ := by omega
  have hn_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by positivity
  have hnat := mertens_first_nat hn1
  have hlog_diff : 0 ≤ Real.log x - Real.log (⌊x⌋₊ : ℝ) ∧
      Real.log x - Real.log (⌊x⌋₊ : ℝ) ≤ 1 := by
    constructor
    · have : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
        Real.log_le_log hn_pos (Nat.floor_le hx0)
      linarith
    · rw [← Real.log_div (by linarith : x ≠ 0) hn_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x) hn_pos)
      have h2 : x / (⌊x⌋₊ : ℝ) - 1 ≤ 1 := by
        have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have hge : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn1
        rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]
        linarith
      linarith
  rw [abs_le] at hnat ⊢
  constructor <;> linarith
lemma hasDerivAt_neg_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ -(Real.log u)⁻¹) (1 / (t * Real.log t ^ 2)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
  have h2 : HasDerivAt (fun u ↦ (Real.log u)⁻¹) (-(t⁻¹) / Real.log t ^ 2) t :=
    h1.inv hlog0
  have h3 : HasDerivAt (fun u ↦ -(Real.log u)⁻¹) (-(-(t⁻¹) / Real.log t ^ 2)) t := h2.neg
  convert h3 using 1
  field_simp
lemma hasDerivAt_log_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u)) (1 / (t * Real.log t)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
  have h2 := h1.log hlog0
  convert h2 using 1
  field_simp
lemma integrableOn_inv_mul_log_sq {a : ℝ} (ha : 1 < a) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ 1 / (t * Real.log t ^ 2)) (Set.Ioi a) := by
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (g := fun u ↦ -(Real.log u)⁻¹) (l := 0) ?_ ?_ ?_
  · intro t ht
    exact hasDerivAt_neg_inv_log (ha.trans_le ht)
  · intro t ht
    have ht1 : 1 < t := ha.trans ht
    have hlog : 0 < Real.log t := Real.log_pos ht1
    positivity
  · simpa using Real.tendsto_log_atTop.inv_tendsto_atTop.neg
lemma integral_Ioi_inv_mul_log_sq {a : ℝ} (ha : 1 < a) :
    ∫ t in Set.Ioi a, 1 / (t * Real.log t ^ 2) = 1 / Real.log a := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun u ↦ -(Real.log u)⁻¹) (l := 0)
    (fun t ht ↦ hasDerivAt_neg_inv_log (ha.trans_le ht))
    (fun t ht ↦ by
      have ht1 : 1 < t := ha.trans ht
      have hlog : 0 < Real.log t := Real.log_pos ht1
      positivity)
    (by simpa using Real.tendsto_log_atTop.inv_tendsto_atTop.neg)
  rw [h]
  simp [one_div]
theorem mertens_second :
    ∃ (B C : ℝ), 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x) - B| ≤ C / Real.log x := by
  obtain ⟨C1, hC1, hM1⟩ := mertens_first
  let c : ℕ → ℝ := fun k ↦ if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  let A : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
  let R : ℝ → ℝ := fun t ↦ A t - Real.log t
  let g : ℝ → ℝ := fun t ↦ R t / (t * Real.log t ^ 2)
  have hc0 : c 0 = 0 := by simp [c, Nat.not_prime_zero]
  have hc1 : c 1 = 0 := by simp [c, Nat.not_prime_one]
  have hA_eq : ∀ t : ℝ, A t =
      ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    intro t
    simp only [A, c, Finset.sum_filter]
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    simp only [Nat.not_prime_zero, ↓reduceIte, zero_add]
    rfl
  have hR_bdd : ∀ t : ℝ, 2 ≤ t → |R t| ≤ C1 := by
    intro t ht
    simpa [R, hA_eq t] using hM1 t ht
  have hg_loc_A : MeasureTheory.LocallyIntegrableOn
      (fun t : ℝ ↦ (1 / (t * Real.log t ^ 2)) * A t) (Set.Ici (2 : ℝ)) := by
    refine locallyIntegrableOn_mul_sum_Icc c (by norm_num) ?_
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hg_loc_log : MeasureTheory.LocallyIntegrableOn
      (fun t : ℝ ↦ 1 / (t * Real.log t)) (Set.Ici (2 : ℝ)) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hden : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlog0
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hg_meas : MeasureTheory.AEStronglyMeasurable g
      (MeasureTheory.volume.restrict (Set.Ioi (2 : ℝ))) := by
    have hsub := (hg_loc_A.sub hg_loc_log).aestronglyMeasurable.mono_set Set.Ioi_subset_Ici_self
    refine hsub.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := lt_trans (by norm_num) ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    simp only [Pi.sub_apply, g, R]
    field_simp
  have hg_int_Ioi2 : MeasureTheory.IntegrableOn g (Set.Ioi (2 : ℝ)) := by
    refine MeasureTheory.Integrable.mono'
      ((integrableOn_inv_mul_log_sq (a := 2) (by norm_num)).const_mul C1)
      hg_meas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht2 : 2 ≤ t := le_of_lt ht
    have ht1 : 1 < t := by linarith
    have ht0 : 0 < t := by linarith
    have hlog0 : 0 < Real.log t := Real.log_pos ht1
    rw [Real.norm_eq_abs]
    simp only [g, abs_div, abs_of_pos (mul_pos ht0 (pow_pos hlog0 2))]
    calc
      |R t| / (t * Real.log t ^ 2) ≤ C1 / (t * Real.log t ^ 2) :=
        div_le_div_of_nonneg_right (hR_bdd t ht2) (by positivity)
      _ = C1 * (1 / (t * Real.log t ^ 2)) := by ring
  let I_inf : ℝ := ∫ t in Set.Ioi (2 : ℝ), g t
  refine ⟨1 - Real.log (Real.log 2) + I_inf, 2 * C1, by positivity, fun x hx ↦ ?_⟩
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hsum_lhs :
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log (k : ℝ))⁻¹ * c k := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    simp only [Nat.cast_zero, hc0, mul_zero, zero_add]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.Prime
    · have hlogk : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      simp only [c, hk, ↓reduceIte]
      field_simp
    · simp [c, hk]
  have hderiv_inv_log : ∀ t : ℝ, 1 < t →
      deriv (fun u ↦ (Real.log u)⁻¹) t = -(t * Real.log t ^ 2)⁻¹ := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    have hd : HasDerivAt (fun u ↦ (Real.log u)⁻¹) (-(t * Real.log t ^ 2)⁻¹) t := by
      have h1 := (Real.hasDerivAt_log ht0).inv hlog0
      rwa [show -t⁻¹ / Real.log t ^ 2 = -(t * Real.log t ^ 2)⁻¹ by field_simp] at h1
    exact hd.deriv
  have habel :
      ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log (k : ℝ))⁻¹ * c k =
        (Real.log x)⁻¹ * A x -
          ∫ t in Set.Ioc (2 : ℝ) x, deriv (fun u ↦ (Real.log u)⁻¹) t * A t := by
    refine sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x (f := fun u ↦ (Real.log u)⁻¹) ?_ ?_
    · intro t ht
      have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht.1
      have ht0 : t ≠ 0 := by linarith
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      fun_prop
    · refine (ContinuousOn.integrableOn_Icc (f := fun t ↦ -(t * Real.log t ^ 2)⁻¹) fun t ht ↦ ?_).congr_fun
        (fun t ht ↦ (hderiv_inv_log t (lt_of_lt_of_le (by norm_num) ht.1)).symm) measurableSet_Icc
      have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht.1
      have ht0 : t ≠ 0 := by linarith
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
      exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hint_eq :
      -(∫ t in Set.Ioc (2 : ℝ) x, deriv (fun u ↦ (Real.log u)⁻¹) t * A t) =
        ∫ t in Set.Ioc (2 : ℝ) x, (1 / (t * Real.log t)) + g t := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht1 : 1 < t := lt_trans (by norm_num) ht.1
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    rw [hderiv_inv_log t ht1]
    simp only [g, R]
    field_simp
    ring
  have hlog_int_Ioc : MeasureTheory.IntegrableOn (fun t : ℝ ↦ 1 / (t * Real.log t))
      (Set.Ioc (2 : ℝ) x) :=
    (hg_loc_log.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hg_int_Ioc : MeasureTheory.IntegrableOn g (Set.Ioc (2 : ℝ) x) :=
    hg_int_Ioi2.mono_set (Set.Ioc_subset_Ioi_self)
  have hg_int_Ioix : MeasureTheory.IntegrableOn g (Set.Ioi x) :=
    hg_int_Ioi2.mono_set (Set.Ioi_subset_Ioi hx)
  have hint_loglog :
      ∫ t in Set.Ioc (2 : ℝ) x, 1 / (t * Real.log t) =
        Real.log (Real.log x) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le hx]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ Real.log (Real.log u)) ?_ ?_
    · intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact hasDerivAt_log_log (lt_of_lt_of_le (by norm_num) ht.1)
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
      exact hlog_int_Ioc
  have hsplit : I_inf = (∫ t in Set.Ioc (2 : ℝ) x, g t) + ∫ t in Set.Ioi x, g t := by
    have hunion : Set.Ioi (2 : ℝ) = Set.Ioc (2 : ℝ) x ∪ Set.Ioi x :=
      (Set.Ioc_union_Ioi_eq_Ioi hx).symm
    have hdisj : Disjoint (Set.Ioc (2 : ℝ) x) (Set.Ioi x) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      exact not_lt.mpr ht1.2 ht2
    dsimp only [I_inf]
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hg_int_Ioc hg_int_Ioix]
  have htail : |∫ t in Set.Ioi x, g t| ≤ C1 / Real.log x := by
    calc
      |∫ t in Set.Ioi x, g t|
        ≤ ∫ t in Set.Ioi x, |g t| := by
          simpa only [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm (f := g)
      _ ≤ ∫ t in Set.Ioi x, C1 * (1 / (t * Real.log t ^ 2)) := by
          refine MeasureTheory.setIntegral_mono_on hg_int_Ioix.abs
            ((integrableOn_inv_mul_log_sq hx1).const_mul C1) measurableSet_Ioi fun t ht ↦ ?_
          have ht2 : 2 ≤ t := le_trans hx (le_of_lt ht)
          have ht1 : 1 < t := by linarith
          have ht0 : 0 < t := by linarith
          have hlogt : 0 < Real.log t := Real.log_pos ht1
          simp only [g, abs_div, abs_of_pos (mul_pos ht0 (pow_pos hlogt 2))]
          calc
            |R t| / (t * Real.log t ^ 2) ≤ C1 / (t * Real.log t ^ 2) :=
              div_le_div_of_nonneg_right (hR_bdd t ht2) (by positivity)
            _ = C1 * (1 / (t * Real.log t ^ 2)) := by ring
      _ = C1 * ∫ t in Set.Ioi x, 1 / (t * Real.log t ^ 2) :=
          MeasureTheory.integral_const_mul _ _
      _ = C1 * (1 / Real.log x) := by rw [integral_Ioi_inv_mul_log_sq hx1]
      _ = C1 / Real.log x := by ring
  have hident :
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x) - (1 - Real.log (Real.log 2) + I_inf) =
      R x / Real.log x - ∫ t in Set.Ioi x, g t := by
    have hint_add :
        ∫ t in Set.Ioc (2 : ℝ) x, (1 / (t * Real.log t)) + g t =
          (∫ t in Set.Ioc (2 : ℝ) x, 1 / (t * Real.log t)) + ∫ t in Set.Ioc (2 : ℝ) x, g t :=
      MeasureTheory.integral_add hlog_int_Ioc hg_int_Ioc
    have hAx : (Real.log x)⁻¹ * A x = 1 + R x / Real.log x := by
      simp only [R]
      field_simp
      ring
    linarith [hsum_lhs, habel, hint_eq, hint_add, hint_loglog, hsplit, hAx]
  rw [hident]
  calc
    |R x / Real.log x - ∫ t in Set.Ioi x, g t|
      ≤ |R x / Real.log x| + |∫ t in Set.Ioi x, g t| := abs_sub _ _
    _ = |R x| / Real.log x + |∫ t in Set.Ioi x, g t| := by
        rw [abs_div, abs_of_pos hlogx]
    _ ≤ C1 / Real.log x + C1 / Real.log x :=
        add_le_add (div_le_div_of_nonneg_right (hR_bdd x hx) hlogx.le) htail
    _ = 2 * C1 / Real.log x := by ring
theorem mertens_prime_recip_Ioc :
    ∃ C : ℝ, 0 < C ∧ ∀ (y x : ℝ), 2 ≤ y → y ≤ x →
      |∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x / Real.log y)| ≤ C / Real.log y := by
  obtain ⟨B, C, hC, hM2⟩ := mertens_second
  refine ⟨2 * C, by positivity, fun y x hy hyx ↦ ?_⟩
  have hx : 2 ≤ x := hy.trans hyx
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_le : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
  have hfl_y : 1 ≤ ⌊y⌋₊ := by
    have : 2 ≤ ⌊y⌋₊ := Nat.le_floor hy
    omega
  have hfl_le : ⌊y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hyx
  have hsum_split :
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) +
        ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [← Finset.sum_union]
    · congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · intro ⟨⟨h1, h2⟩, hp⟩
        rcases le_or_gt p ⌊y⌋₊ with hpy | hpy
        · exact Or.inl ⟨⟨h1, hpy⟩, hp⟩
        · exact Or.inr ⟨⟨hpy, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hfl_le⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
      omega
  have hdiff :
      ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x / Real.log y) =
      (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x) - B) -
      (∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log y) - B) := by
    rw [Real.log_div hlogx.ne' hlogy.ne']
    linarith
  rw [hdiff]
  calc
    |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x) - B) -
      (∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log y) - B)|
      ≤ |∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
          Real.log (Real.log x) - B| +
        |∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
          Real.log (Real.log y) - B| := abs_sub _ _
    _ ≤ C / Real.log x + C / Real.log y := add_le_add (hM2 x hx) (hM2 y hy)
    _ ≤ C / Real.log y + C / Real.log y := by
        gcongr
    _ = 2 * C / Real.log y := by ring
lemma card_Ioc_multiples (A d : ℕ) (hd : 1 ≤ d) :
    #((Finset.Ioc A (2 * A)).filter fun a ↦ d ∣ a) = 2 * A / d - A / d := by
  have hd_pos : 0 < d := by omega
  have hbij :
      #((Finset.Ioc A (2 * A)).filter fun a ↦ d ∣ a) =
        #(Finset.Ioc (A / d) (2 * A / d)) := by
    symm
    refine Finset.card_bij (fun k _ ↦ d * k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ioc, Finset.mem_filter] at hk ⊢
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · have h1 := (Nat.div_lt_iff_lt_mul hd_pos).mp hk.1
        linarith
      · have h2 := (Nat.le_div_iff_mul_le hd_pos).mp hk.2
        linarith
    · intro k1 _ k2 _ h
      exact Nat.eq_of_mul_eq_mul_left hd_pos h
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Ioc] at ha
      obtain ⟨k, rfl⟩ := ha.2
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.mem_Ioc]
      refine ⟨(Nat.div_lt_iff_lt_mul hd_pos).mpr (by linarith),
        (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)⟩
  rw [hbij, Nat.card_Ioc]
lemma card_Ioc_multiples_bounds (A d : ℕ) (hd : 1 ≤ d) :
    (A : ℝ) / (d : ℝ) - 1 ≤ (#((Finset.Ioc A (2 * A)).filter fun a ↦ d ∣ a) : ℝ) ∧
    (#((Finset.Ioc A (2 * A)).filter fun a ↦ d ∣ a) : ℝ) ≤ (A : ℝ) / (d : ℝ) + 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [card_Ioc_multiples A d hd]
  have hle : A / d ≤ 2 * A / d := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub hle]
  have h1 : (A : ℝ) / (d : ℝ) - 1 ≤ ((A / d : ℕ) : ℝ) ∧
      ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / (d : ℝ) := by
    refine ⟨?_, Nat.cast_div_le⟩
    have hmod := Nat.div_add_mod A d
    have hlt : ((A % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt A (by omega)
    have hcast : (A : ℝ) = (d : ℝ) * ((A / d : ℕ) : ℝ) + ((A % d : ℕ) : ℝ) := by
      exact_mod_cast hmod.symm
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    linarith
  have h2 : (2 * A : ℝ) / (d : ℝ) - 1 ≤ ((2 * A / d : ℕ) : ℝ) ∧
      ((2 * A / d : ℕ) : ℝ) ≤ (2 * A : ℝ) / (d : ℝ) := by
    refine ⟨?_, by exact_mod_cast (Nat.cast_div_le (m := 2 * A) (n := d) (α := ℝ))⟩
    have hmod := Nat.div_add_mod (2 * A) d
    have hlt : (((2 * A) % d : ℕ) : ℝ) < (d : ℝ) := by
      exact_mod_cast Nat.mod_lt (2 * A) (by omega)
    have hcast : (2 * A : ℝ) = (d : ℝ) * ((2 * A / d : ℕ) : ℝ) + (((2 * A) % d : ℕ) : ℝ) := by
      exact_mod_cast hmod.symm
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    linarith
  have htwo : (2 * A : ℝ) / (d : ℝ) - (A : ℝ) / (d : ℝ) = (A : ℝ) / (d : ℝ) := by ring
  constructor <;> linarith
theorem turan_kubilius_missing_primes (P Q A : ℕ) (hP : 2 ≤ P) (hPQ : P < Q) (hA : 1 ≤ A) :
    let S : ℝ := ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
    0 < S →
      (#((Finset.Ioc A (2 * A)).filter fun a ↦
        ∀ p ∈ (Finset.Ioc P Q).filter Nat.Prime, ¬ (p ∣ a)) : ℝ) ≤
        (A : ℝ) / S + 4 * (Q : ℝ) ^ 2 / S ^ 2 := by
  intro S hS
  let I := Finset.Ioc A (2 * A)
  let Ps := (Finset.Ioc P Q).filter Nat.Prime
  let ω : ℕ → ℝ := fun a ↦ ∑ p ∈ Ps, if p ∣ a then (1 : ℝ) else 0
  have hI_card : (#I : ℝ) = (A : ℝ) := by
    simp only [I, Nat.card_Ioc]
    have : 2 * A - A = A := by omega
    exact_mod_cast this
  have hmarkov :
      S ^ 2 * (#(I.filter fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)) : ℝ) ≤
        ∑ a ∈ I, (ω a - S) ^ 2 := by
    have hsub :
        ∑ a ∈ I.filter (fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)), (ω a - S) ^ 2 ≤
          ∑ a ∈ I, (ω a - S) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    have hconst :
        ∑ a ∈ I.filter (fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)), (ω a - S) ^ 2 =
          S ^ 2 * (#(I.filter fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)) : ℝ) := by
      calc
        ∑ a ∈ I.filter (fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)), (ω a - S) ^ 2
          = ∑ _a ∈ I.filter (fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)), S ^ 2 := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            have h0 : ω a = 0 := by
              refine Finset.sum_eq_zero fun p hp ↦ ?_
              simp [(Finset.mem_filter.mp ha).2 p hp]
            rw [h0]
            ring
        _ = S ^ 2 * (#(I.filter fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  have hexpand :
      ∑ a ∈ I, (ω a - S) ^ 2 =
        (∑ a ∈ I, ω a ^ 2) - 2 * S * (∑ a ∈ I, ω a) + (A : ℝ) * S ^ 2 := by
    have h1 : ∀ a ∈ I, (ω a - S) ^ 2 = ω a ^ 2 - 2 * S * ω a + S ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hI_card]
  have hfirst_eq : ∑ a ∈ I, ω a = ∑ p ∈ Ps, (#(I.filter fun a ↦ p ∣ a) : ℝ) := by
    simp only [ω]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfirst_lo : (A : ℝ) * S - (#Ps : ℝ) ≤ ∑ a ∈ I, ω a := by
    rw [hfirst_eq]
    calc
      (A : ℝ) * S - (#Ps : ℝ)
        = ∑ p ∈ Ps, ((A : ℝ) / (p : ℝ) - 1) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1
          simp only [S, Ps, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ ∑ p ∈ Ps, (#(I.filter fun a ↦ p ∣ a) : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          exact (card_Ioc_multiples_bounds A p (Finset.mem_filter.mp hp).2.one_le).1
  have hsecond_eq :
      ∑ a ∈ I, ω a ^ 2 =
        ∑ p ∈ Ps, ∑ q ∈ Ps, (#(I.filter fun a ↦ p ∣ a ∧ q ∣ a) : ℝ) := by
    have hsq : ∀ a ∈ I,
        ω a ^ 2 = ∑ p ∈ Ps, ∑ q ∈ Ps, if p ∣ a ∧ q ∣ a then (1 : ℝ) else 0 := by
      intro a _
      simp only [ω, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsecond_hi :
      ∑ a ∈ I, ω a ^ 2 ≤ (A : ℝ) * S + (A : ℝ) * S ^ 2 + (#Ps : ℝ) ^ 2 := by
    rw [hsecond_eq]
    have hpair : ∀ p ∈ Ps, ∀ q ∈ Ps,
        (#(I.filter fun a ↦ p ∣ a ∧ q ∣ a) : ℝ) ≤
          (if p = q then (A : ℝ) / (p : ℝ) else (A : ℝ) / ((p : ℝ) * (q : ℝ))) + 1 := by
      intro p hp q hq
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte, and_self]
        exact (card_Ioc_multiples_bounds A p hp_prime.one_le).2
      · simp only [hpq, ↓reduceIte]
        have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
        have hfilt :
            (I.filter fun a ↦ p ∣ a ∧ q ∣ a) = (I.filter fun a ↦ p * q ∣ a) := by
          ext a
          simp only [Finset.mem_filter]
          exact and_congr_right fun _ ↦
            ⟨fun ⟨h1, h2⟩ ↦ hcop.mul_dvd_of_dvd_of_dvd h1 h2,
              fun h ↦ ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩⟩
        rw [hfilt]
        have hpq1 : 1 ≤ p * q := Nat.mul_pos hp_prime.pos hq_prime.pos
        have hbd := (card_Ioc_multiples_bounds A (p * q) hpq1).2
        simpa [Nat.cast_mul] using hbd
    have hsum_le :
        ∑ p ∈ Ps, ∑ q ∈ Ps, (#(I.filter fun a ↦ p ∣ a ∧ q ∣ a) : ℝ) ≤
          ∑ p ∈ Ps, ∑ q ∈ Ps,
            ((if p = q then (A : ℝ) / (p : ℝ) else (A : ℝ) / ((p : ℝ) * (q : ℝ))) + 1) :=
      Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hpair p hp q hq
    have hdiag_le :
        ∑ p ∈ Ps, ∑ q ∈ Ps,
          ((if p = q then (A : ℝ) / (p : ℝ) else (A : ℝ) / ((p : ℝ) * (q : ℝ))) + 1) ≤
        (A : ℝ) * S + (A : ℝ) * S ^ 2 + (#Ps : ℝ) ^ 2 := by
      have hterm_le : ∀ p ∈ Ps, ∀ q ∈ Ps,
          (if p = q then (A : ℝ) / (p : ℝ) else (A : ℝ) / ((p : ℝ) * (q : ℝ))) + 1 ≤
            (if p = q then (A : ℝ) / (p : ℝ) else 0) + (A : ℝ) / ((p : ℝ) * (q : ℝ)) + 1 := by
        intro p _ q _
        split_ifs
        · have : (0 : ℝ) ≤ (A : ℝ) / ((p : ℝ) * (q : ℝ)) := by positivity
          linarith
        · linarith
      calc
        ∑ p ∈ Ps, ∑ q ∈ Ps,
            ((if p = q then (A : ℝ) / (p : ℝ) else (A : ℝ) / ((p : ℝ) * (q : ℝ))) + 1)
          ≤ ∑ p ∈ Ps, ∑ q ∈ Ps,
              ((if p = q then (A : ℝ) / (p : ℝ) else 0) +
                (A : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) :=
            Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hterm_le p hp q hq
        _ = (∑ p ∈ Ps, ∑ q ∈ Ps, if p = q then (A : ℝ) / (p : ℝ) else 0) +
            (∑ p ∈ Ps, ∑ q ∈ Ps, (A : ℝ) / ((p : ℝ) * (q : ℝ))) +
            ∑ p ∈ Ps, ∑ _q ∈ Ps, (1 : ℝ) := by
            simp only [Finset.sum_add_distrib]
        _ = (A : ℝ) * S + (A : ℝ) * S ^ 2 + (#Ps : ℝ) ^ 2 := by
            have h1 : ∑ p ∈ Ps, ∑ q ∈ Ps, (if p = q then (A : ℝ) / (p : ℝ) else 0) =
                (A : ℝ) * S := by
              have hinner : ∀ p ∈ Ps,
                  ∑ q ∈ Ps, (if p = q then (A : ℝ) / (p : ℝ) else 0) = (A : ℝ) / (p : ℝ) := by
                intro p hp
                rw [Finset.sum_ite_eq Ps p]
                simp [hp]
              rw [Finset.sum_congr rfl hinner]
              simp only [S, Ps, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ by ring
            have h2 : ∑ p ∈ Ps, ∑ q ∈ Ps, (A : ℝ) / ((p : ℝ) * (q : ℝ)) =
                (A : ℝ) * S ^ 2 := by
              simp only [S, Ps, sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
            have h3 : ∑ _p ∈ Ps, ∑ _q ∈ Ps, (1 : ℝ) = (#Ps : ℝ) ^ 2 := by
              simp [sq]
            rw [h1, h2, h3]
    exact hsum_le.trans hdiag_le
  have hPs_le : (#Ps : ℝ) ≤ (Q : ℝ) := by
    have h1 : #Ps ≤ #(Finset.Ioc P Q) := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : #(Finset.Ioc P Q) ≤ Q := by
      rw [Nat.card_Ioc]
      omega
    exact_mod_cast h1.trans h2
  have hS_le : S ≤ (#Ps : ℝ) := by
    calc
      S = ∑ p ∈ Ps, (1 : ℝ) / (p : ℝ) := rfl
      _ ≤ ∑ _p ∈ Ps, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
          exact div_le_one_of_le₀ hp1 (by positivity)
      _ = (#Ps : ℝ) := by simp
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have herr_le : (#Ps : ℝ) ^ 2 + 2 * S * (#Ps : ℝ) ≤ 4 * (Q : ℝ) ^ 2 := by
    have hPs_nonneg : (0 : ℝ) ≤ (#Ps : ℝ) := by positivity
    have hS_le_Q : S ≤ (Q : ℝ) := hS_le.trans hPs_le
    nlinarith
  have hmoment :
      S ^ 2 * (#(I.filter fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)) : ℝ) ≤
        (A : ℝ) * S + 4 * (Q : ℝ) ^ 2 := by
    have h1 : ∑ a ∈ I, (ω a - S) ^ 2 ≤
        (A : ℝ) * S + (#Ps : ℝ) ^ 2 + 2 * S * (#Ps : ℝ) := by
      rw [hexpand]
      nlinarith [hfirst_lo, hsecond_hi]
    linarith
  have hS2_pos : 0 < S ^ 2 := sq_pos_of_pos hS
  rw [show (A : ℝ) / S + 4 * (Q : ℝ) ^ 2 / S ^ 2 =
      ((A : ℝ) * S + 4 * (Q : ℝ) ^ 2) / S ^ 2 by field_simp]
  rw [le_div_iff₀ hS2_pos]
  linarith
open scoped Classical in
theorem card_div_prime_sq_le (P A : ℕ) (hP : 2 ≤ P) (hA : 1 ≤ A) :
    (#((Finset.Ioc A (2 * A)).filter fun a ↦
      ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ a) : ℝ) ≤
      2 * (A : ℝ) / (P : ℝ) + Real.sqrt (2 * (A : ℝ)) := by
  let N := Nat.sqrt (2 * A)
  let I := Finset.Ioc A (2 * A)
  let Ps := (Finset.Ioc P N).filter Nat.Prime
  have hsub :
      (I.filter fun a ↦ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ a) ⊆
        Ps.biUnion fun p ↦ I.filter fun a ↦ p ^ 2 ∣ a := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ioc, I, Ps, N] at ha ⊢
    obtain ⟨⟨ha1, ha2⟩, p, hp, hPp, hdvd⟩ := ha
    have ha_pos : 0 < a := by omega
    have hp2_le : p ^ 2 ≤ 2 * A := (Nat.le_of_dvd ha_pos hdvd).trans ha2
    have hp_le_N : p ≤ Nat.sqrt (2 * A) := by
      rw [Nat.le_sqrt, ← sq]
      exact hp2_le
    exact ⟨p, ⟨⟨hPp, hp_le_N⟩, hp⟩, ⟨ha1, ha2⟩, hdvd⟩
  have hcard_le :
      (#(I.filter fun a ↦ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ a) : ℝ) ≤
        ∑ p ∈ Ps, (#(I.filter fun a ↦ p ^ 2 ∣ a) : ℝ) := by
    have hnat :
        #(I.filter fun a ↦ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ a) ≤
          ∑ p ∈ Ps, #(I.filter fun a ↦ p ^ 2 ∣ a) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hsum_bd :
      ∑ p ∈ Ps, (#(I.filter fun a ↦ p ^ 2 ∣ a) : ℝ) ≤
        ∑ p ∈ Ps, ((A : ℝ) / ((p : ℝ) ^ 2) + 1) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2_pos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp_prime.pos
    have hbd := (card_Ioc_multiples_bounds A (p ^ 2) hp2_pos).2
    simpa [Nat.cast_pow] using hbd
  have hPs_le_sqrt : (#Ps : ℝ) ≤ Real.sqrt (2 * (A : ℝ)) := by
    have h1 : #Ps ≤ N := by
      calc
        #Ps ≤ #(Finset.Ioc P N) := Finset.card_le_card (Finset.filter_subset _ _)
        _ = N - P := Nat.card_Ioc P N
        _ ≤ N := Nat.sub_le N P
    have h2 : (N : ℝ) ≤ Real.sqrt (2 * (A : ℝ)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg N) (by positivity)]
      have hsq : N * N ≤ 2 * A := Nat.sqrt_le (2 * A)
      have hsq' : (N : ℝ) * (N : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast hsq
      nlinarith
    exact (Nat.cast_le.mpr h1).trans h2
  calc
    (#(I.filter fun a ↦ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ a) : ℝ)
      ≤ ∑ p ∈ Ps, ((A : ℝ) / ((p : ℝ) ^ 2) + 1) := hcard_le.trans hsum_bd
    _ = (A : ℝ) * (∑ p ∈ Ps, (1 : ℝ) / ((p : ℝ) ^ 2)) + (#Ps : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ by ring
    _ ≤ (A : ℝ) * (2 / (P : ℝ)) + Real.sqrt (2 * (A : ℝ)) := by
        gcongr
        exact prime_recip_sq_sum_le P N hP
    _ = 2 * (A : ℝ) / (P : ℝ) + Real.sqrt (2 * (A : ℝ)) := by ring
end Erdos1201.Ws54
end Port_Ws54Primes
section Port_Ws54CofactorSetup
open Finset
namespace Erdos1201.Ws54
lemma real_ge_one_of_rpow_ge_four {X : ℕ} {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (hX : 4 ≤ (X : ℝ) ^ θ) : 4 ≤ (X : ℝ) := by
  by_contra hlt
  push Not at hlt
  rcases eq_or_ne X 0 with rfl | hX0
  · simp [Real.zero_rpow hθ_pos.ne'] at hX
    linarith
  · have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hX0
    have hpow : (X : ℝ) ^ θ ≤ (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 hθ_le
    rw [Real.rpow_one] at hpow
    linarith
lemma card_multiples_prime_quot_le {X a : ℕ} (ha : 1 ≤ a) :
    #((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) ≤
      Nat.primeCounting (4 * X / a) := by
  have ha_pos : 0 < a := by omega
  have hcard :
      #((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) ≤
        #((Finset.Icc 1 (4 * X / a)).filter Nat.Prime) := by
    refine Finset.card_le_card_of_injOn (fun n ↦ n / a) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨hn.2.2.one_le, Nat.div_le_div_right hn.1.2⟩, hn.2.2⟩
    · intro n₁ hn₁ n₂ hn₂ hdiv
      simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      dsimp only at hdiv
      have h1 : a * (n₁ / a) = n₁ := Nat.mul_div_cancel' hn₁.2.1
      have h2 : a * (n₂ / a) = n₂ := Nat.mul_div_cancel' hn₂.2.1
      rw [hdiv] at h1
      exact h1.symm.trans h2
  refine hcard.trans ?_
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp ⊢
  exact ⟨Nat.lt_succ_of_le hp.1.2, hp.2⟩
lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hexp1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]
lemma sum_range_inv_mul_succ (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
      1 - 1 / ((J : ℝ) + 1) := by
  induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
lemma sum_fin_inv_mul_succ_le (J : ℕ) :
    ∑ j : Fin J, (1 : ℝ) / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)))]
  rw [sum_range_inv_mul_succ]
  have : (0 : ℝ) ≤ 1 / ((J : ℝ) + 1) := by positivity
  linarith
lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]
lemma log_add_one_le_self {x : ℝ} (hx : 1 ≤ x) : Real.log x + 1 ≤ x := by
  linarith [Real.log_le_sub_one_of_pos (show 0 < x by linarith)]
lemma log_le_mul_add_log_inv {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ c * x + Real.log (1 / c) := by
  have h1 : x = (c * x) * (1 / c) := by field_simp
  have h2 : Real.log x = Real.log (c * x) + Real.log (1 / c) := by
    conv_lhs => rw [h1]
    exact Real.log_mul (mul_pos hc hx).ne' (one_div_pos.mpr hc).ne'
  linarith [log_le_self_of_pos (mul_pos hc hx)]
lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
lemma floor_exp_bounds {u : ℝ} (hu : 2 ≤ u) :
    4 ≤ ⌊Real.exp u⌋₊ ∧
    u - 1 ≤ Real.log (⌊Real.exp u⌋₊ : ℝ) ∧
    Real.log (⌊Real.exp u⌋₊ : ℝ) ≤ u := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith only [hexp1, hsq]
  have hexp_ge4 : (4 : ℝ) ≤ Real.exp u := hexp2.trans (Real.exp_le_exp.mpr hu)
  have hfl_ge4 : 4 ≤ ⌊Real.exp u⌋₊ := Nat.le_floor hexp_ge4
  have hfl_pos : (0 : ℝ) < (⌊Real.exp u⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊Real.exp u⌋₊ by omega)
  have hfl_le : (⌊Real.exp u⌋₊ : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hfl_lo : Real.exp u / 2 ≤ (⌊Real.exp u⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp u)
    linarith
  refine ⟨hfl_ge4, ?_, ?_⟩
  · have hlog := Real.log_le_log (by positivity) hfl_lo
    rw [Real.log_div (Real.exp_pos u).ne' (by norm_num), Real.log_exp] at hlog
    linarith [log_two_le_one]
  · have hlog := Real.log_le_log hfl_pos hfl_le
    rwa [Real.log_exp] at hlog
lemma log_factorial_le_mul_log {n : ℕ} (_hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac_le : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc
    Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hfac_pos hfac_le
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n
end Erdos1201.Ws54
end Port_Ws54CofactorSetup
section Port_Ws54RamareLadder
open Finset
namespace Erdos1201.Ws54
lemma exp_one_div_sub_one_le {H : ℕ} (hH : 1 ≤ H) :
    Real.exp (1 / (H : ℝ)) - 1 ≤ 2 / (H : ℝ) := by
  set x : ℝ := 1 / (H : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    exact div_le_one_of_le₀ hH1 (by positivity)
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - x by linarith) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hx2 : 2 / (H : ℝ) = 2 * x := by ring
  nlinarith
lemma one_sub_inv_exp_one_div_le (H : ℕ) :
    1 - (Real.exp (1 / (H : ℝ)))⁻¹ ≤ 1 / (H : ℝ) := by
  rw [← Real.exp_neg]
  linarith [Real.add_one_le_exp (-(1 / (H : ℝ)))]
lemma X_rpow_facts {X : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hX16 : 16 ≤ (X : ℝ) ^ (ε / 4)) :
    4 ≤ (X : ℝ) ^ (ε / 8) ∧
    256 ≤ (X : ℝ) ^ (ε / 2) ∧
    256 ≤ (X : ℝ) ∧
    256 ≤ (X : ℝ) ^ (1 - ε) ∧
    (X : ℝ) ^ (ε / 8) < (X : ℝ) ^ (1 - ε / 2) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    by_contra hle
    push Not at hle
    have hX0 : X = 0 := by
      have : (X : ℝ) ≤ 0 := hle
      exact_mod_cast (le_antisymm this (Nat.cast_nonneg X))
    subst hX0
    simp [Real.zero_rpow (show ε / 4 ≠ 0 by linarith)] at hX16
    linarith
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by
    have : 1 ≤ X := by
      by_contra hlt
      have : X = 0 := by omega
      subst this
      simp [Real.zero_rpow (show ε / 4 ≠ 0 by linarith)] at hX16
      linarith
    exact_mod_cast this
  have h8 : 4 ≤ (X : ℝ) ^ (ε / 8) := by
    have hsq : ((X : ℝ) ^ (ε / 8)) ^ 2 = (X : ℝ) ^ (ε / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      congr 1; ring
    nlinarith [Real.rpow_pos_of_pos hXpos (ε / 8)]
  have h2 : 256 ≤ (X : ℝ) ^ (ε / 2) := by
    have hsq : ((X : ℝ) ^ (ε / 4)) ^ 2 = (X : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      congr 1; ring
    nlinarith
  have hX256 : 256 ≤ (X : ℝ) := by
    have h1 : (X : ℝ) ^ (ε / 2) ≤ (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    rw [Real.rpow_one] at h1
    linarith
  have h1e : 256 ≤ (X : ℝ) ^ (1 - ε) := by
    have h1 : (X : ℝ) ^ (ε / 2) ≤ (X : ℝ) ^ (1 - ε) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    linarith
  have hlt : (X : ℝ) ^ (ε / 8) < (X : ℝ) ^ (1 - ε / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
  exact ⟨h8, h2, hX256, h1e, hlt⟩
lemma card_multiples_Icc_le (N a : ℕ) (ha : 1 ≤ a) :
    (#((Finset.Icc 1 N).filter fun n ↦ a ∣ n) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
  have ha_pos : 0 < a := by omega
  have hcard : #((Finset.Icc 1 N).filter fun n ↦ a ∣ n) ≤ N / a := by
    calc
      #((Finset.Icc 1 N).filter fun n ↦ a ∣ n)
        ≤ #(Finset.Icc 1 (N / a)) := by
          refine Finset.card_le_card_of_injOn (fun n ↦ n / a) ?_ ?_
          · intro n hn
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
            refine ⟨?_, Nat.div_le_div_right hn.1.2⟩
            obtain ⟨k, rfl⟩ := hn.2
            have hk : 1 ≤ k := by
              by_contra h0; simp only [Nat.eq_zero_of_not_pos (by omega : ¬ 0 < k), mul_zero] at hn
              omega
            rwa [Nat.mul_div_right k ha_pos]
          · intro n₁ hn₁ n₂ hn₂ hdiv
            simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
            dsimp only at hdiv
            have h1 : a * (n₁ / a) = n₁ := Nat.mul_div_cancel' hn₁.2
            have h2 : a * (n₂ / a) = n₂ := Nat.mul_div_cancel' hn₂.2
            rw [hdiv] at h1
            exact h1.symm.trans h2
      _ = N / a := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel (N / a) 1
  exact (Nat.cast_le.mpr hcard).trans Nat.cast_div_le
open scoped Classical in
lemma card_div_by_window_le {X H P : ℕ} {A : ℝ}
    (hH : 1 ≤ H) (hP : 4 ≤ P) (hA16 : 16 ≤ A) (hPA : (P : ℝ) ≤ A) :
    (#((Finset.Icc 1 (12 * X)).filter fun n ↦
      ∃ a : ℕ, A / Real.exp (1 / (H : ℝ)) ≤ (a : ℝ) ∧
        (a : ℝ) ≤ A * Real.exp (1 / (H : ℝ)) ∧ a ∣ n) : ℝ) ≤
      24 * (X : ℝ) / (H : ℝ) + 120 * (X : ℝ) / (P : ℝ) := by
  set E : ℝ := Real.exp (1 / (H : ℝ))
  have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
  have hE_lt3 : E < 3 := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h1 : E ≤ Real.exp 1 := Real.exp_le_exp.mpr (div_le_one_of_le₀ hH1 (by positivity))
    linarith [Real.exp_one_lt_d9]
  let M : ℕ := ⌈A / E⌉₊
  let N : ℕ := ⌊A * E⌋₊
  have hM6 : 6 ≤ M := by
    have hgt5 : (5 : ℝ) < A / E := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have : (5 : ℝ) < (M : ℝ) := hgt5.trans_le (Nat.le_ceil _)
    have : 5 < M := by exact_mod_cast this
    omega
  have hsub :
      ((Finset.Icc 1 (12 * X)).filter fun n ↦
        ∃ a : ℕ, A / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ A * E ∧ a ∣ n) ⊆
      (Finset.Ioc (M - 1) N).biUnion fun a ↦ (Finset.Icc 1 (12 * X)).filter (a ∣ ·) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ioc] at hn ⊢
    obtain ⟨hnIcc, a, hlo, hhi, hdvd⟩ := hn
    have hMa : M ≤ a := Nat.ceil_le.mpr hlo
    have haN : a ≤ N := Nat.le_floor hhi
    exact ⟨a, ⟨by omega, haN⟩, hnIcc, hdvd⟩
  have hcard1 :
      (#((Finset.Icc 1 (12 * X)).filter fun n ↦
        ∃ a : ℕ, A / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ A * E ∧ a ∣ n) : ℝ) ≤
      12 * (X : ℝ) * ∑ a ∈ Finset.Ioc (M - 1) N, (1 : ℝ) / (a : ℝ) := by
    have hnat :
        #((Finset.Icc 1 (12 * X)).filter fun n ↦
          ∃ a : ℕ, A / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ A * E ∧ a ∣ n) ≤
        ∑ a ∈ Finset.Ioc (M - 1) N, #((Finset.Icc 1 (12 * X)).filter (a ∣ ·)) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc
      (#((Finset.Icc 1 (12 * X)).filter fun n ↦
          ∃ a : ℕ, A / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ A * E ∧ a ∣ n) : ℝ)
        ≤ ∑ a ∈ Finset.Ioc (M - 1) N, (#((Finset.Icc 1 (12 * X)).filter (a ∣ ·)) : ℝ) := by
          exact_mod_cast hnat
      _ ≤ ∑ a ∈ Finset.Ioc (M - 1) N, (12 * (X : ℝ)) / (a : ℝ) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha1 : 1 ≤ a := by have := (Finset.mem_Ioc.mp ha).1; omega
          simpa [Nat.cast_mul] using card_multiples_Icc_le (12 * X) a ha1
      _ = 12 * (X : ℝ) * ∑ a ∈ Finset.Ioc (M - 1) N, (1 : ℝ) / (a : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
  rcases lt_or_ge N (M - 1) with hNM | hMN
  · rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.sum_empty, mul_zero] at hcard1
    exact hcard1.trans (by positivity)
  · have hharm := harmonic_Ioc_le (M - 1) N (by omega) hMN
    have hM1_ge : A / E - 1 ≤ ((M - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith [Nat.le_ceil (A / E)]
    have hM1_ge_A4 : A / 4 ≤ ((M - 1 : ℕ) : ℝ) := by
      have h1 : A / 3 ≤ A / E := div_le_div_of_nonneg_left (by linarith) (by linarith) hE_lt3.le
      linarith
    have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    have hinv_le : (1 : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ 4 / (P : ℝ) := by
      calc
        (1 : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ 1 / (A / 4) := one_div_le_one_div_of_le (by linarith) hM1_ge_A4
        _ = 4 / A := by ring
        _ ≤ 4 / (P : ℝ) := div_le_div_of_nonneg_left (by norm_num) hP_pos hPA
    have hu_lt : E / A < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have h1mu_pos : 0 < 1 - E / A := by linarith
    have hM1_fac : (A / E) * (1 - E / A) ≤ ((M - 1 : ℕ) : ℝ) := by
      have : (A / E) * (1 - E / A) = A / E - 1 := by field_simp [show A ≠ 0 by linarith, show E ≠ 0 by linarith]
      linarith
    have hratio : (N : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ E ^ 2 * (1 - E / A)⁻¹ := by
      have hN_le : (N : ℝ) ≤ A * E := Nat.floor_le (by positivity)
      calc
        (N : ℝ) / ((M - 1 : ℕ) : ℝ)
          ≤ (A * E) / ((A / E) * (1 - E / A)) :=
            div_le_div₀ (by positivity) hN_le (by positivity) hM1_fac
        _ = E ^ 2 * (1 - E / A)⁻¹ := by
            field_simp [show A ≠ 0 by linarith, show E ≠ 0 by linarith, h1mu_pos.ne']
    have hlog_inv : Real.log ((1 - E / A)⁻¹) ≤ 6 / (P : ℝ) := by
      calc
        Real.log ((1 - E / A)⁻¹) ≤ (1 - E / A)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu_pos)
        _ = (E / A) / (1 - E / A) := by
            rw [eq_div_iff h1mu_pos.ne', sub_mul, inv_mul_cancel₀ h1mu_pos.ne', one_mul]
            ring
        _ ≤ (E / A) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        _ = 2 * E / A := by ring
        _ ≤ 6 / A := div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ 6 / (P : ℝ) := div_le_div_of_nonneg_left (by norm_num) hP_pos hPA
    have hlog_le : Real.log ((N : ℝ) / ((M - 1 : ℕ) : ℝ)) ≤ 2 / (H : ℝ) + 6 / (P : ℝ) := by
      calc
        Real.log ((N : ℝ) / ((M - 1 : ℕ) : ℝ))
          ≤ Real.log (E ^ 2 * (1 - E / A)⁻¹) := Real.log_le_log (div_pos hN_pos hM1_pos) hratio
        _ = 2 * Real.log E + Real.log ((1 - E / A)⁻¹) := by
            rw [Real.log_mul (by positivity) (inv_pos.mpr h1mu_pos).ne', Real.log_pow]
            norm_num
        _ = 2 / (H : ℝ) + Real.log ((1 - E / A)⁻¹) := by
            simp only [E, Real.log_exp]; ring
        _ ≤ 2 / (H : ℝ) + 6 / (P : ℝ) := by linarith
    have hsum_le : ∑ a ∈ Finset.Ioc (M - 1) N, (1 : ℝ) / (a : ℝ) ≤ 2 / (H : ℝ) + 10 / (P : ℝ) := by
      have hP10 : 4 / (P : ℝ) + 6 / (P : ℝ) = 10 / (P : ℝ) := by ring
      linarith [hharm, hinv_le, hlog_le, hP10]
    calc
      (#((Finset.Icc 1 (12 * X)).filter fun n ↦
          ∃ a : ℕ, A / E ≤ (a : ℝ) ∧ (a : ℝ) ≤ A * E ∧ a ∣ n) : ℝ)
        ≤ 12 * (X : ℝ) * ∑ a ∈ Finset.Ioc (M - 1) N, (1 : ℝ) / (a : ℝ) := hcard1
      _ ≤ 12 * (X : ℝ) * (2 / (H : ℝ) + 10 / (P : ℝ)) := by gcongr
      _ = 24 * (X : ℝ) / (H : ℝ) + 120 * (X : ℝ) / (P : ℝ) := by ring
lemma exists_partial_inj_lcm :
    ∀ {m n : ℕ} (p : Fin m → ℕ) (q : Fin n → ℕ),
      (∀ i, (p i).Prime) → (∀ j, (q j).Prime) →
      ∃ f : Fin m → Option (Fin n),
        (∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂) ∧
        (∀ i j, f i = some j → p i = q j) ∧
        Nat.lcm (∏ i, p i) (∏ j, q j) =
          (∏ i, p i) * ∏ j ∈ Finset.univ.filter (fun j ↦ ∀ i, f i ≠ some j), q j := by
  intro m
  induction m with
  | zero =>
    intro n p q _ _
    refine ⟨Fin.elim0, fun i₁ ↦ i₁.elim0, fun i ↦ i.elim0, ?_⟩
    simp
  | succ m ih =>
    intro n p q hp hq
    let p' : Fin m → ℕ := fun i ↦ p i.castSucc
    obtain ⟨f', hf'_inj, hf'_eq, hf'_lcm⟩ := ih p' q (fun i ↦ hp i.castSucc) hq
    let r : ℕ := p (Fin.last m)
    have hr : r.Prime := hp (Fin.last m)
    let U' : Finset (Fin n) := Finset.univ.filter (fun j ↦ ∀ i : Fin m, f' i ≠ some j)
    let P' : ℕ := ∏ i : Fin m, p' i
    let Q : ℕ := ∏ j : Fin n, q j
    have hP'_prod : (∏ i : Fin (m + 1), p i) = P' * r := Fin.prod_univ_castSucc p
    have hP'_pos : 0 < P' := Finset.prod_pos fun i _ ↦ (hp i.castSucc).pos
    by_cases hmatch : ∃ j₀ ∈ U', q j₀ = r
    · obtain ⟨j₀, hj₀_U', hqj₀⟩ := hmatch
      have hj₀_free : ∀ i : Fin m, f' i ≠ some j₀ := (Finset.mem_filter.mp hj₀_U').2
      let f : Fin (m + 1) → Option (Fin n) := Fin.snoc f' (some j₀)
      have hf_inj : ∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂ := by
        intro i₁ i₂ j
        refine Fin.lastCases ?_ (fun a₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun a₂ ↦ ?_) i₂
        · intro _ _; rfl
        · intro h1 h2
          simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at h1 h2
          have hj : j₀ = j := Option.some.inj h1
          subst hj
          exact absurd h2 (hj₀_free a₂)
        · intro h1 h2
          simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at h1 h2
          have hj : j₀ = j := Option.some.inj h2
          subst hj
          exact absurd h1 (hj₀_free a₁)
        · intro h1 h2
          simp only [f, Fin.snoc_castSucc] at h1 h2
          exact congrArg Fin.castSucc (hf'_inj a₁ a₂ j h1 h2)
      have hf_eq : ∀ i j, f i = some j → p i = q j := by
        intro i j
        refine Fin.lastCases ?_ (fun a ↦ ?_) i
        · intro hij
          simp only [f, Fin.snoc_last] at hij
          have hj : j₀ = j := Option.some.inj hij
          subst hj
          exact hqj₀.symm
        · intro hij
          simp only [f, Fin.snoc_castSucc] at hij
          exact hf'_eq a j hij
      have hU_eq : Finset.univ.filter (fun j ↦ ∀ i : Fin (m + 1), f i ≠ some j) = U'.erase j₀ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, U']
        constructor
        · intro h
          refine ⟨?_, fun i ↦ by simpa [f] using h i.castSucc⟩
          intro hj
          subst hj
          exact h (Fin.last m) (by simp [f])
        · rintro ⟨hne, hrest⟩ i
          refine Fin.lastCases ?_ (fun a ↦ ?_) i
          · simp [f, Ne.symm hne]
          · simpa [f] using hrest a
      have hU'_prod : (∏ j ∈ U', q j) = r * ∏ j ∈ U'.erase j₀, q j := by
        rw [← Finset.mul_prod_erase U' q hj₀_U', hqj₀]
      have hlcm_eq : Nat.lcm (P' * r) Q = Nat.lcm P' Q := by
        apply Nat.dvd_antisymm
        · refine Nat.lcm_dvd ?_ (Nat.dvd_lcm_right P' Q)
          rw [hf'_lcm, hU'_prod]
          exact ⟨∏ j ∈ U'.erase j₀, q j, by ring⟩
        · exact Nat.lcm_dvd ((dvd_mul_right P' r).trans (Nat.dvd_lcm_left _ _))
            (Nat.dvd_lcm_right _ _)
      refine ⟨f, hf_inj, hf_eq, ?_⟩
      rw [hP'_prod, hU_eq, hlcm_eq, hf'_lcm, hU'_prod]
      ring
    · push Not at hmatch
      let f : Fin (m + 1) → Option (Fin n) := Fin.snoc f' none
      have hf_inj : ∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂ := by
        intro i₁ i₂ j
        refine Fin.lastCases ?_ (fun a₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun a₂ ↦ ?_) i₂
        · intro _ _; rfl
        · intro h1 _; simp [f] at h1
        · intro _ h2; simp [f] at h2
        · intro h1 h2
          simp only [f, Fin.snoc_castSucc] at h1 h2
          exact congrArg Fin.castSucc (hf'_inj a₁ a₂ j h1 h2)
      have hf_eq : ∀ i j, f i = some j → p i = q j := by
        intro i j
        refine Fin.lastCases ?_ (fun a ↦ ?_) i
        · intro hij; simp [f] at hij
        · intro hij
          simp only [f, Fin.snoc_castSucc] at hij
          exact hf'_eq a j hij
      have hU_eq : Finset.univ.filter (fun j ↦ ∀ i : Fin (m + 1), f i ≠ some j) = U' := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, U']
        constructor
        · intro h i
          simpa [f] using h i.castSucc
        · intro h i
          refine Fin.lastCases ?_ (fun a ↦ ?_) i
          · simp [f]
          · simpa [f] using h a
      let M : ℕ := ∏ j ∈ U', q j
      have hcop : Nat.Coprime r M := by
        refine Nat.Coprime.prod_right fun j hj ↦ ?_
        exact (Nat.coprime_primes hr (hq j)).mpr (Ne.symm (hmatch j hj))
      have hlcm_eq : Nat.lcm (P' * r) Q = (P' * r) * M := by
        apply Nat.dvd_antisymm
        · refine Nat.lcm_dvd (dvd_mul_right _ _) ?_
          have hQ_dvd : Q ∣ P' * M := by
            rw [← hf'_lcm]
            exact Nat.dvd_lcm_right P' Q
          exact hQ_dvd.trans ⟨r, by ring⟩
        · have hPr_dvd : P' * r ∣ Nat.lcm (P' * r) Q := Nat.dvd_lcm_left _ _
          obtain ⟨t, ht⟩ := hPr_dvd
          have hPM_dvd : P' * M ∣ Nat.lcm (P' * r) Q := by
            rw [← hf'_lcm]
            exact Nat.lcm_dvd ((dvd_mul_right P' r).trans (Nat.dvd_lcm_left _ _))
              (Nat.dvd_lcm_right _ _)
          rw [ht] at hPM_dvd
          have hM_dvd_rt : M ∣ r * t := by
            have h1 : P' * M ∣ P' * (r * t) := by
              simpa [mul_assoc] using hPM_dvd
            exact (Nat.mul_dvd_mul_iff_left hP'_pos).mp h1
          have hM_dvd_t : M ∣ t := hcop.symm.dvd_of_dvd_mul_left hM_dvd_rt
          obtain ⟨s, rfl⟩ := hM_dvd_t
          exact ⟨s, by rw [ht]; ring⟩
      refine ⟨f, hf_inj, hf_eq, ?_⟩
      rw [hP'_prod, hU_eq, hlcm_eq]
lemma sum_prod_piFinset {R : Type*} [CommSemiring R] {k : ℕ} (S : Finset ℕ)
    (g : Fin k → ℕ → R) :
    ∑ q ∈ Fintype.piFinset (fun _ : Fin k ↦ S), ∏ j : Fin k, g j (q j) =
      ∏ j : Fin k, ∑ r ∈ S, g j r := by
  have h1 : (∏ j : Fin k, ∑ r ∈ S, g j r) = ∏ j : Fin k, ∑ r : S, g j r.1 :=
    Finset.prod_congr rfl fun j _ ↦ (Finset.sum_coe_sort S (g j)).symm
  rw [h1, Fintype.prod_sum]
  symm
  refine Finset.sum_bij (fun (q : Fin k → S) _ (j : Fin k) ↦ (q j).1) ?_ ?_ ?_ ?_
  · intro q _
    exact Fintype.mem_piFinset.mpr fun j ↦ (q j).2
  · intro q₁ _ q₂ _ h
    funext j
    exact Subtype.ext (congrFun h j)
  · intro q hq
    refine ⟨fun j ↦ ⟨q j, Fintype.mem_piFinset.mp hq j⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl
lemma sum_inv_lcm_prime_tuples_le (k : ℕ) (S : Finset ℕ)
    (hS_prime : ∀ r ∈ S, r.Prime)
    (hS_sum : ∑ r ∈ S, (1 : ℝ) / (r : ℝ) ≤ 1) :
    let Sk := Fintype.piFinset fun _ : Fin k ↦ S
    ∑ p ∈ Sk, ∑ q ∈ Sk, (1 : ℝ) / (Nat.lcm (∏ i, p i) (∏ j, q j) : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) ^ k := by
  open scoped Classical in
  intro Sk
  let Pinj : Finset (Fin k → Option (Fin k)) :=
    Finset.univ.filter fun f ↦ ∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂
  let U : (Fin k → Option (Fin k)) → Finset (Fin k) :=
    fun f ↦ Finset.univ.filter fun j ↦ ∀ i : Fin k, f i ≠ some j
  have hpt : ∀ p ∈ Sk, ∀ q ∈ Sk,
      (1 : ℝ) / (Nat.lcm (∏ i, p i) (∏ j, q j) : ℝ) ≤
        ∑ f ∈ Pinj,
          if (∀ i j, f i = some j → p i = q j) then
            (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
          else 0 := by
    intro p hp q hq
    have hp_prime : ∀ i, (p i).Prime := fun i ↦ hS_prime (p i) (Fintype.mem_piFinset.mp hp i)
    have hq_prime : ∀ j, (q j).Prime := fun j ↦ hS_prime (q j) (Fintype.mem_piFinset.mp hq j)
    obtain ⟨f₀, hf₀_inj, hf₀_eq, hf₀_lcm⟩ := exists_partial_inj_lcm p q hp_prime hq_prime
    have hf₀_mem : f₀ ∈ Pinj := Finset.mem_filter.mpr ⟨Finset.mem_univ f₀, hf₀_inj⟩
    calc
      (1 : ℝ) / (Nat.lcm (∏ i, p i) (∏ j, q j) : ℝ)
        = (if (∀ i j, f₀ i = some j → p i = q j) then
            (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f₀, (q j : ℝ))
          else 0) := by
            rw [if_pos hf₀_eq, hf₀_lcm]
            push_cast
            rfl
      _ ≤ ∑ f ∈ Pinj,
            (if (∀ i j, f i = some j → p i = q j) then
              (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
            else 0) :=
          Finset.single_le_sum
            (f := fun f ↦ if (∀ i j, f i = some j → p i = q j) then
              (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ)) else 0)
            (fun f _ ↦ by split_ifs <;> positivity) hf₀_mem
  have hinner : ∀ f ∈ Pinj, ∀ p ∈ Sk,
      ∑ q ∈ Sk,
        (if (∀ i j, f i = some j → p i = q j) then
          (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
        else 0) ≤
        (1 : ℝ) / (∏ i, (p i : ℝ)) := by
    intro f hf p hp
    have hf_inj := (Finset.mem_filter.mp hf).2
    let g : Fin k → ℕ → ℝ := fun j r ↦
      if h : ∃ i, f i = some j then (if r = p h.choose then 1 else 0)
      else (1 : ℝ) / (r : ℝ)
    have hprod_eq : ∀ q : Fin k → ℕ,
        (if (∀ i j, f i = some j → p i = q j) then
          (1 : ℝ) / (∏ j ∈ U f, (q j : ℝ))
        else 0) = ∏ j : Fin k, g j (q j) := by
      intro q
      by_cases hcond : ∀ i j, f i = some j → p i = q j
      · rw [if_pos hcond, one_div, ← Finset.prod_inv_distrib]
        have hsplit : (∏ j : Fin k, g j (q j)) =
            (∏ j ∈ U f, g j (q j)) * ∏ j ∈ (Finset.univ : Finset (Fin k)) \ U f, g j (q j) := by
          rw [← Finset.prod_union disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        rw [hsplit]
        have h1 : ∏ j ∈ U f, g j (q j) = ∏ j ∈ U f, ((q j : ℝ))⁻¹ := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hno : ¬ ∃ i, f i = some j := by
            push Not
            exact (Finset.mem_filter.mp hj).2
          simp [g, hno, one_div]
        have h2 : ∏ j ∈ (Finset.univ : Finset (Fin k)) \ U f, g j (q j) = 1 := by
          refine Finset.prod_eq_one fun j hj ↦ ?_
          have hex : ∃ i, f i = some j := by
            have hnot := (Finset.mem_sdiff.mp hj).2
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
              not_not] at hnot
            exact hnot
          have hEq : q j = p hex.choose := (hcond hex.choose j hex.choose_spec).symm
          simp [g, hex, hEq]
        rw [h1, h2, mul_one]
      · rw [if_neg hcond]
        push Not at hcond
        obtain ⟨i, j, hij, hne⟩ := hcond
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        have hex : ∃ i', f i' = some j := ⟨i, hij⟩
        have hch : hex.choose = i := hf_inj hex.choose i j hex.choose_spec hij
        have hne' : q j ≠ p hex.choose := by rw [hch]; exact Ne.symm hne
        simp [g, hex, hne']
    have hq_sum_le :
        ∑ q ∈ Sk,
          (if (∀ i j, f i = some j → p i = q j) then
            (1 : ℝ) / (∏ j ∈ U f, (q j : ℝ))
          else 0) ≤ 1 := by
      simp_rw [hprod_eq]
      rw [sum_prod_piFinset S g]
      calc
        ∏ j : Fin k, ∑ r ∈ S, g j r
          ≤ ∏ _j : Fin k, (1 : ℝ) := by
            refine Finset.prod_le_prod (fun j _ ↦ Finset.sum_nonneg fun r _ ↦ ?_) fun j _ ↦ ?_
            · dsimp only [g]
              split_ifs <;> positivity
            · by_cases hex : ∃ i, f i = some j
              · have hmem : p hex.choose ∈ S := Fintype.mem_piFinset.mp hp hex.choose
                have hsum1 : ∑ r ∈ S, g j r = 1 := by
                  simp only [g, dif_pos hex]
                  rw [Finset.sum_ite_eq' S (p hex.choose), if_pos hmem]
                exact hsum1.le
              · have hsumS : ∑ r ∈ S, g j r = ∑ r ∈ S, (1 : ℝ) / (r : ℝ) := by
                  refine Finset.sum_congr rfl fun r _ ↦ by simp [g, hex]
                rw [hsumS]
                exact hS_sum
        _ = 1 := by simp
    have hfactor :
        ∑ q ∈ Sk,
          (if (∀ i j, f i = some j → p i = q j) then
            (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
          else 0) =
        ((1 : ℝ) / (∏ i, (p i : ℝ))) *
          ∑ q ∈ Sk,
            (if (∀ i j, f i = some j → p i = q j) then
              (1 : ℝ) / (∏ j ∈ U f, (q j : ℝ))
            else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> ring
    rw [hfactor]
    have hPpos : 0 ≤ (1 : ℝ) / (∏ i, (p i : ℝ)) := by positivity
    calc
      ((1 : ℝ) / (∏ i, (p i : ℝ))) * _ ≤ ((1 : ℝ) / (∏ i, (p i : ℝ))) * 1 :=
        mul_le_mul_of_nonneg_left hq_sum_le hPpos
      _ = (1 : ℝ) / (∏ i, (p i : ℝ)) := mul_one _
  have hp_sum_le : ∑ p ∈ Sk, (1 : ℝ) / (∏ i, (p i : ℝ)) ≤ 1 := by
    have hprod : ∑ p ∈ Sk, (1 : ℝ) / (∏ i, (p i : ℝ)) =
        ∏ _i : Fin k, ∑ r ∈ S, (1 : ℝ) / (r : ℝ) := by
      rw [← sum_prod_piFinset S (fun (_ : Fin k) (r : ℕ) ↦ (1 : ℝ) / (r : ℝ))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ by rw [one_div]
    rw [hprod]
    calc
      ∏ _i : Fin k, ∑ r ∈ S, (1 : ℝ) / (r : ℝ)
        ≤ ∏ _i : Fin k, (1 : ℝ) :=
          Finset.prod_le_prod (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
            fun _ _ ↦ hS_sum
      _ = 1 := by simp
  have hPinj_card : (Pinj.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ k := by
    have h1 : Pinj.card ≤ Fintype.card (Fin k → Option (Fin k)) :=
      Finset.card_le_univ Pinj
    have h2 : Fintype.card (Fin k → Option (Fin k)) = (k + 1) ^ k := by
      simp [Fintype.card_option, Fintype.card_fin]
    exact_mod_cast (h1.trans_eq h2)
  calc
    ∑ p ∈ Sk, ∑ q ∈ Sk, (1 : ℝ) / (Nat.lcm (∏ i, p i) (∏ j, q j) : ℝ)
      ≤ ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ f ∈ Pinj,
          (if (∀ i j, f i = some j → p i = q j) then
            (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
          else 0) :=
        Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hpt p hp q hq
    _ = ∑ f ∈ Pinj, ∑ p ∈ Sk, ∑ q ∈ Sk,
          (if (∀ i j, f i = some j → p i = q j) then
            (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
          else 0) := by
        calc
          ∑ p ∈ Sk, ∑ q ∈ Sk, ∑ f ∈ Pinj,
              (if (∀ i j, f i = some j → p i = q j) then
                (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
              else 0)
            = ∑ p ∈ Sk, ∑ f ∈ Pinj, ∑ q ∈ Sk,
                (if (∀ i j, f i = some j → p i = q j) then
                  (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
                else 0) := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ f ∈ Pinj, ∑ p ∈ Sk, ∑ q ∈ Sk,
                (if (∀ i j, f i = some j → p i = q j) then
                  (1 : ℝ) / ((∏ i, (p i : ℝ)) * ∏ j ∈ U f, (q j : ℝ))
                else 0) := Finset.sum_comm
    _ ≤ ∑ _f ∈ Pinj, (1 : ℝ) := by
        refine Finset.sum_le_sum fun f hf ↦ ?_
        exact (Finset.sum_le_sum fun p hp ↦ hinner f hf p hp).trans hp_sum_le
    _ = (Pinj.card : ℝ) := by simp
    _ ≤ ((k + 1 : ℕ) : ℝ) ^ k := hPinj_card
lemma setIntegral_le_intervalIntegral_zero {S : Set ℝ} {T₁ Tmax : ℝ}
    (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ Tmax) (hS : S ⊆ Set.Icc T₁ Tmax)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ t, 0 ≤ f t) :
    ∫ t in S, f t ≤ ∫ t in (0 : ℝ)..Tmax, f t := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hsub : S ⊆ Set.Ioc 0 Tmax := fun t ht ↦ by
    have hIcc := hS ht
    exact ⟨by linarith [hIcc.1], hIcc.2⟩
  exact MeasureTheory.setIntegral_mono_set
    ((hf_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall hf_nn)
    (Filter.Eventually.of_forall hsub)
lemma sum_inv_two_pow_fin_le_one (J : ℕ) :
    ∑ j : Fin J, (1 : ℝ) / (2 : ℝ) ^ (j.val + 1) ≤ 1 := by
  have h1 : ∑ j : Fin J, (1 : ℝ) / (2 : ℝ) ^ (j.val + 1) =
      ∑ k ∈ Finset.range J, (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (1 : ℝ) / (2 : ℝ) ^ (k + 1))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ', one_div_pow]
    ring
  rw [h1, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
  have hsimp : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ J := by ring
  linarith
end Erdos1201.Ws54
end Port_Ws54RamareLadder
section Port_Ws54ExpSums
open Finset
namespace Erdos1201.Ws54
lemma abel_identity_Ioc (M N : ℕ) (hMN : M < N) (w : ℕ → ℝ) (z : ℕ → ℂ) :
    ∑ n ∈ Finset.Ioc M N, (w n : ℂ) * z n =
      (w N : ℂ) * (∑ k ∈ Finset.Ioc M N, z k) -
        ∑ n ∈ Finset.Ico (M + 1) N,
          (((w (n + 1) - w n : ℝ) : ℂ)) * (∑ k ∈ Finset.Ioc M n, z k) := by
  induction N, hMN using Nat.le_induction with
  | base =>
    have h1 : Finset.Ioc M (M + 1) = {M + 1} := by ext x; simp
    simp [h1]
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih]
    rw [Finset.sum_Ico_succ_top hm]
    rw [Finset.sum_Ioc_succ_top (by omega)]
    push_cast
    ring
lemma sum_Ico_sub_eq (a b : ℕ) (hab : a ≤ b) (g : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico a b, (g (n + 1) - g n) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring
lemma abel_summation_Ioc {M N : ℕ} (hMN : M ≤ N) (w : ℕ → ℝ) (z : ℕ → ℂ)
    {W B : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hw_bd : ∀ n ∈ Finset.Ioc M N, 0 ≤ w n ∧ w n ≤ W)
    (hw_mono : (∀ m n, M < m → m ≤ n → n ≤ N → w m ≤ w n) ∨
      (∀ m n, M < m → m ≤ n → n ≤ N → w n ≤ w m))
    (hS : ∀ k, M ≤ k → k ≤ N → ‖∑ n ∈ Finset.Ioc M k, z n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc M N, (w n : ℂ) * z n‖ ≤ 2 * W * B := by
  by_cases hlt : M < N
  · rw [abel_identity_Ioc M N hlt w z]
    have hterm1 : ‖(w N : ℂ) * ∑ k ∈ Finset.Ioc M N, z k‖ ≤ W * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hwN := hw_bd N (Finset.mem_Ioc.mpr ⟨hlt, le_refl N⟩)
      rw [abs_of_nonneg hwN.1]
      exact mul_le_mul hwN.2 (hS N hMN (le_refl N)) (norm_nonneg _) hW
    have hvar : ∑ n ∈ Finset.Ico (M + 1) N, |w (n + 1) - w n| ≤ W := by
      have hwM1 := hw_bd (M + 1) (Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self M, hlt⟩)
      have hwN := hw_bd N (Finset.mem_Ioc.mpr ⟨hlt, le_refl N⟩)
      rcases hw_mono with hinc | hdec
      · have hcongr : ∑ n ∈ Finset.Ico (M + 1) N, |w (n + 1) - w n| =
            ∑ n ∈ Finset.Ico (M + 1) N, (w (n + 1) - w n) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [Finset.mem_Ico] at hn
          rw [abs_of_nonneg]
          linarith [hinc n (n + 1) (by omega) (Nat.le_succ n) (by omega)]
        rw [hcongr, sum_Ico_sub_eq (M + 1) N hlt w]
        linarith [hwM1.1, hwN.2]
      · have hcongr : ∑ n ∈ Finset.Ico (M + 1) N, |w (n + 1) - w n| =
            ∑ n ∈ Finset.Ico (M + 1) N, (-(w (n + 1)) - (-(w n))) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [Finset.mem_Ico] at hn
          rw [abs_of_nonpos]
          · ring
          · linarith [hdec n (n + 1) (by omega) (Nat.le_succ n) (by omega)]
        rw [hcongr, sum_Ico_sub_eq (M + 1) N hlt (fun n ↦ -w n)]
        linarith [hwM1.2, hwN.1]
    have hterm2 : ‖∑ n ∈ Finset.Ico (M + 1) N,
        (((w (n + 1) - w n : ℝ) : ℂ)) * ∑ k ∈ Finset.Ioc M n, z k‖ ≤ W * B := by
      calc ‖∑ n ∈ Finset.Ico (M + 1) N,
            (((w (n + 1) - w n : ℝ) : ℂ)) * ∑ k ∈ Finset.Ioc M n, z k‖
          ≤ ∑ n ∈ Finset.Ico (M + 1) N,
              ‖(((w (n + 1) - w n : ℝ) : ℂ)) * ∑ k ∈ Finset.Ioc M n, z k‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ico (M + 1) N, |w (n + 1) - w n| * B := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            rw [Finset.mem_Ico] at hn
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hS n (by omega) (by omega)) (abs_nonneg _)
        _ = (∑ n ∈ Finset.Ico (M + 1) N, |w (n + 1) - w n|) * B := by
            rw [← Finset.sum_mul]
        _ ≤ W * B := mul_le_mul_of_nonneg_right hvar hB
    calc ‖(w N : ℂ) * ∑ k ∈ Finset.Ioc M N, z k -
          ∑ n ∈ Finset.Ico (M + 1) N,
            (((w (n + 1) - w n : ℝ) : ℂ)) * ∑ k ∈ Finset.Ioc M n, z k‖
        ≤ ‖(w N : ℂ) * ∑ k ∈ Finset.Ioc M N, z k‖ +
            ‖∑ n ∈ Finset.Ico (M + 1) N,
              (((w (n + 1) - w n : ℝ) : ℂ)) * ∑ k ∈ Finset.Ioc M n, z k‖ :=
          norm_sub_le _ _
      _ ≤ W * B + W * B := add_le_add hterm1 hterm2
      _ = 2 * W * B := by ring
  · have heq : M = N := by omega
    subst heq
    simp only [Finset.Ioc_eq_empty_of_le (le_refl M), Finset.sum_empty, norm_zero]
    positivity
lemma sin_pi_ge_two_mul_theta {x θ : ℝ} (hθ : 0 < θ) (hx1 : θ ≤ x) (hx2 : x ≤ 1 - θ) :
    2 * θ ≤ Real.sin (Real.pi * x) := by
  by_cases hhalf : x ≤ 1 / 2
  · have h0 : 0 ≤ Real.pi * x := by nlinarith [Real.pi_pos]
    have h1 : Real.pi * x ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin h0 h1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsimp : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    linarith
  · push Not at hhalf
    have h0 : 0 ≤ Real.pi * (1 - x) := by nlinarith [Real.pi_pos]
    have h1 : Real.pi * (1 - x) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin h0 h1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsimp : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
    have hsym : Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) := by
      have : Real.pi * (1 - x) = Real.pi - Real.pi * x := by ring
      rw [this, Real.sin_pi_sub]
    linarith
lemma cot_pi_antitone {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) :
    Real.cos (Real.pi * y) / Real.sin (Real.pi * y) ≤
      Real.cos (Real.pi * x) / Real.sin (Real.pi * x) := by
  have hsx : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hsy : 0 < Real.sin (Real.pi * y) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [div_le_div_iff₀ hsy hsx]
  have hsub : Real.cos (Real.pi * x) * Real.sin (Real.pi * y) -
      Real.cos (Real.pi * y) * Real.sin (Real.pi * x) =
      Real.sin (Real.pi * (y - x)) := by
    have : Real.pi * (y - x) = Real.pi * y - Real.pi * x := by ring
    rw [this, Real.sin_sub]
    ring
  have hnonneg : 0 ≤ Real.sin (Real.pi * (y - x)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  linarith
lemma sum_Ico_parts (a b : ℕ) (hab : a < b) (c s : ℕ → ℂ) :
    ∑ n ∈ Finset.Ico a b, c n * (s (n + 1) - s n) =
      c (b - 1) * s b - c a * s a -
        ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
    ring
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]
    have hm1 : a ≤ m - 1 := by omega
    have hsplit : Finset.Ico a m = insert (m - 1) (Finset.Ico a (m - 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : m - 1 ∉ Finset.Ico a (m - 1) := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hsucc : m - 1 + 1 = m := by omega
    rw [hsucc]
    ring
lemma constant_sign_on_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc a b)) {lam : ℝ} (hlam : 0 < lam)
    (habs : ∀ x ∈ Set.Icc a b, lam ≤ |g x|) :
    (∀ x ∈ Set.Icc a b, lam ≤ g x) ∨ (∀ x ∈ Set.Icc a b, lam ≤ -g x) := by
  have ha : a ∈ Set.Icc a b := ⟨le_refl a, hab⟩
  rcases le_total 0 (g a) with hga | hga
  · left
    intro x hx
    have hgx_pos : 0 < g x := by
      by_contra hle
      push Not at hle
      have hga_pos : 0 < g a := by
        have := habs a ha
        rw [abs_of_nonneg hga] at this
        linarith
      have h0_mem : (0 : ℝ) ∈ Set.Icc (g x) (g a) := ⟨hle, le_of_lt hga_pos⟩
      have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' hx.1 (hcont.mono hsub) h0_mem
      have := habs c (hsub hc)
      rw [hgc, abs_zero] at this
      linarith
    have := habs x hx
    rwa [abs_of_pos hgx_pos] at this
  · right
    intro x hx
    have hgx_neg : g x < 0 := by
      by_contra hge
      push Not at hge
      have hga_neg : g a < 0 := by
        have := habs a ha
        rw [abs_of_nonpos hga] at this
        linarith
      have h0_mem : (0 : ℝ) ∈ Set.Icc (g a) (g x) := ⟨le_of_lt hga_neg, hge⟩
      have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc hx.1 (hcont.mono hsub) h0_mem
      have := habs c (hsub hc)
      rw [hgc, abs_zero] at this
      linarith
    have := habs x hx
    rwa [abs_of_neg hgx_neg] at this
lemma continuousAt_iteratedDeriv_of_contDiffAt {k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ k f x) : ContinuousAt (iteratedDeriv k f) x := by
  have h1 := hf.continuousAt_iteratedFDeriv (le_refl (k : WithTop ℕ∞))
  have h2 : iteratedDeriv k f =
      (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℝ ↦ L (fun _ ↦ 1)) ∘
        iteratedFDeriv ℝ k f := by
    ext y; exact iteratedDeriv_eq_iteratedFDeriv
  rw [h2]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ (fun _ ↦ 1)).continuous.continuousAt.comp h1
lemma hasDerivAt_iteratedDeriv_of_contDiffAt (k : ℕ) {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f x) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hdiffF : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
    hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  have hcomp : DifferentiableAt ℝ (iteratedDeriv k f) x := by
    have h2 : iteratedDeriv k f =
        (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℝ ↦ L (fun _ ↦ 1)) ∘
          iteratedFDeriv ℝ k f := by
      ext y; exact iteratedDeriv_eq_iteratedFDeriv
    rw [h2]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ (fun _ ↦ 1)).differentiableAt.comp
      x hdiffF
  rw [iteratedDeriv_succ]
  exact hcomp.hasDerivAt
lemma trapezoid_unit_err (k : ℕ) {g g' g'' : ℝ → ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (hg : ∀ u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt g (g' u) u)
    (hg' : ∀ u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt g' (g'' u) u)
    (hg''_cont : ContinuousOn g'' (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)))
    (hg''_bd : ∀ u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), ‖g'' u‖ ≤ M) :
    ‖(g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 -
        ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u‖ ≤ M / 2 := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hlen : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  let p : ℝ → ℂ := fun u ↦ (((u - (k : ℝ)) * (u - ((k + 1 : ℕ) : ℝ)) / 2 : ℝ) : ℂ)
  let p' : ℝ → ℂ := fun u ↦ ((u - ((k : ℝ) + 1 / 2) : ℝ) : ℂ)
  let H : ℝ → ℂ := fun u ↦ p u * g' u - p' u * g u
  have hp_deriv : ∀ u : ℝ, HasDerivAt p (p' u) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ ↦ x - (k : ℝ)) 1 u := (hasDerivAt_id u).sub_const _
    have h2 : HasDerivAt (fun x : ℝ ↦ x - ((k + 1 : ℕ) : ℝ)) 1 u := (hasDerivAt_id u).sub_const _
    have h3 := (h1.mul h2).div_const (2 : ℝ)
    refine h3.ofReal_comp.congr_deriv ?_
    simp only [p']
    push_cast
    ring
  have hp'_deriv : ∀ u : ℝ, HasDerivAt p' 1 u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ ↦ x - ((k : ℝ) + 1 / 2)) 1 u := (hasDerivAt_id u).sub_const _
    simpa [p'] using h1.ofReal_comp
  have hH_deriv : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt H (p u * g'' u - g u) u := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hd1 := (hp_deriv u).mul (hg' u hu)
    have hd2 := (hp'_deriv u).mul (hg u hu)
    refine (hd1.sub hd2).congr_deriv ?_
    ring
  have hg_cont : ContinuousOn g (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
    fun u hu ↦ (hg u hu).continuousAt.continuousWithinAt
  have hp_cont : ContinuousOn p (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
    fun u _ ↦ (hp_deriv u).continuousAt.continuousWithinAt
  have hint_g : IntervalIntegrable g MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    hg_cont.intervalIntegrable_of_Icc hle
  have hint_pg'' : IntervalIntegrable (fun u ↦ p u * g'' u) MeasureTheory.volume
      (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    (hp_cont.mul hg''_cont).intervalIntegrable_of_Icc hle
  have hftc : ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p u * g'' u - g u) =
      H ((k + 1 : ℕ) : ℝ) - H (k : ℝ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hint_pg''.sub hint_g)
  have hH_val : H ((k + 1 : ℕ) : ℝ) - H (k : ℝ) = -(g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 := by
    simp only [H, p, p']
    push_cast
    ring
  rw [intervalIntegral.integral_sub hint_pg'' hint_g, hH_val] at hftc
  have hdiff : (g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u =
      -(∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), p u * g'' u) := by
    linear_combination hftc
  rw [hdiff, norm_neg]
  have hnorm_bd : ∀ u ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ), ‖p u * g'' u‖ ≤ M / 2 := by
    intro u hu
    rw [Set.uIoc_of_le hle] at hu
    have huIcc : u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := ⟨le_of_lt hu.1, hu.2⟩
    have hp_le : ‖p u‖ ≤ 1 / 2 := by
      simp only [p, Complex.norm_real, Real.norm_eq_abs]
      have h1 : 0 ≤ u - (k : ℝ) := by linarith [huIcc.1]
      have h2 : u - (k : ℝ) ≤ 1 := by linarith [huIcc.2, hlen]
      have h3 : 0 ≤ ((k + 1 : ℕ) : ℝ) - u := by linarith [huIcc.2]
      have h4 : ((k + 1 : ℕ) : ℝ) - u ≤ 1 := by linarith [huIcc.1, hlen]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
        abs_of_nonneg h1]
      have habs : |u - ((k + 1 : ℕ) : ℝ)| = ((k + 1 : ℕ) : ℝ) - u := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [habs]
      nlinarith
    calc ‖p u * g'' u‖ = ‖p u‖ * ‖g'' u‖ := norm_mul _ _
      _ ≤ (1 / 2) * M := mul_le_mul hp_le (hg''_bd u huIcc) (norm_nonneg _) (by norm_num)
      _ = M / 2 := by ring
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_bd
  rwa [hlen, abs_of_pos zero_lt_one, mul_one] at hbound
lemma sum_Ico_trapezoid (p q : ℕ) (hpq : p < q) (g : ℕ → ℂ) :
    ∑ k ∈ Finset.Ico p q, (g k + g (k + 1)) / 2 =
      (g p + g q) / 2 + ∑ k ∈ Finset.Ioo p q, g k := by
  induction q, hpq using Nat.le_induction with
  | base =>
    have h1 : Finset.Ico p (p + 1) = {p} := by ext x; simp
    have h2 : Finset.Ioo p (p + 1) = ∅ := by ext x; simp
    simp [h1, h2]
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    have hsplit : Finset.Ioo p (m + 1) = insert m (Finset.Ioo p m) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hnotmem : m ∉ Finset.Ioo p m := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    ring
lemma trapezoid_interval_err {p q : ℕ} (hpq : p < q) {g g' g'' : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ u ∈ Set.Icc (p : ℝ) (q : ℝ), HasDerivAt g (g' u) u)
    (hg' : ∀ u ∈ Set.Icc (p : ℝ) (q : ℝ), HasDerivAt g' (g'' u) u)
    (hg''_cont : ContinuousOn g'' (Set.Icc (p : ℝ) (q : ℝ)))
    (hg''_bd : ∀ u ∈ Set.Icc (p : ℝ) (q : ℝ), ‖g'' u‖ ≤ M) :
    ‖((g (p : ℝ) + g (q : ℝ)) / 2 + ∑ k ∈ Finset.Ioo p q, g (k : ℝ)) -
        ∫ u in (p : ℝ)..(q : ℝ), g u‖ ≤ ((q - p : ℕ) : ℝ) * (M / 2) := by
  have hg_cont : ContinuousOn g (Set.Icc (p : ℝ) (q : ℝ)) :=
    fun u hu ↦ (hg u hu).continuousAt.continuousWithinAt
  have hint_sum : ∑ k ∈ Finset.Ico p q, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u =
      ∫ u in (p : ℝ)..(q : ℝ), g u := by
    have hle : p ≤ q := le_of_lt hpq
    clear hpq
    induction q, hle using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hsub1 : Set.Icc (p : ℝ) (m : ℝ) ⊆ Set.Icc (p : ℝ) ((m + 1 : ℕ) : ℝ) :=
        Set.Icc_subset_Icc_right (by exact_mod_cast Nat.le_succ m)
      have hsub2 : Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Icc (p : ℝ) ((m + 1 : ℕ) : ℝ) :=
        Set.Icc_subset_Icc_left (by exact_mod_cast hm)
      rw [Finset.sum_Ico_succ_top hm, ih (fun u hu ↦ hg u (hsub1 hu))
        (fun u hu ↦ hg' u (hsub1 hu)) (hg''_cont.mono hsub1) (fun u hu ↦ hg''_bd u (hsub1 hu))
        (hg_cont.mono hsub1)]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont.mono hsub1).intervalIntegrable_of_Icc (by exact_mod_cast hm))
        ((hg_cont.mono hsub2).intervalIntegrable_of_Icc (by exact_mod_cast Nat.le_succ m))
  rw [← sum_Ico_trapezoid p q hpq (fun k ↦ g (k : ℝ)), ← hint_sum, ← Finset.sum_sub_distrib]
  calc ‖∑ k ∈ Finset.Ico p q,
        ((g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u)‖
      ≤ ∑ k ∈ Finset.Ico p q,
          ‖(g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Ico p q, (M / 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have hsub : Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.Icc (p : ℝ) (q : ℝ) :=
          Set.Icc_subset_Icc (by exact_mod_cast hk.1) (by exact_mod_cast hk.2)
        exact trapezoid_unit_err k hM (fun u hu ↦ hg u (hsub hu)) (fun u hu ↦ hg' u (hsub hu))
          (hg''_cont.mono hsub) (fun u hu ↦ hg''_bd u (hsub hu))
    _ = ((q - p : ℕ) : ℝ) * (M / 2) := by simp
lemma iteratedDeriv_two_log {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv 2 Real.log x = -(x ^ 2)⁻¹ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv Real.log =ᶠ[nhds x] (fun u : ℝ ↦ u⁻¹) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with u hu
    exact (Real.hasDerivAt_log hu).deriv
  rw [heq.deriv_eq]
  exact (hasDerivAt_inv hx).deriv
lemma norm_sq_eq_mul_conj_re (w : ℂ) : ‖w‖ ^ 2 = (w * starRingEnd ℂ w).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
lemma van_der_corput_ineq {M N H : ℕ} (hMN : M ≤ N) (hH : 1 ≤ H)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ = 1) :
    ‖∑ n ∈ Finset.Ioc M N, z n‖ ^ 2 ≤
      (((N - M : ℕ) : ℝ) + (H : ℝ)) / (H : ℝ) *
        (((N - M : ℕ) : ℝ) +
          2 * ∑ d ∈ Finset.Ico 1 H,
            ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖) := by
  set I : Finset ℕ := Finset.Ioc M (N + H)
  let g : ℕ → ℕ → ℂ := fun m h ↦ if M + h < m ∧ m ≤ N + h then z (m - h) else 0
  have hI_card : (I.card : ℝ) = ((N - M : ℕ) : ℝ) + (H : ℝ) := by
    have hc : I.card = N - M + H := by simp only [I, Nat.card_Ioc]; omega
    rw [hc]; push_cast; ring
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hshift : ∀ h ∈ Finset.range H, ∑ m ∈ I, g m h = ∑ n ∈ Finset.Ioc M N, z n := by
    intro h hh
    rw [Finset.mem_range] at hh
    have hfilt : ∑ m ∈ I, g m h =
        ∑ m ∈ I.filter (fun m ↦ M + h < m ∧ m ≤ N + h), z (m - h) := by
      simp only [g, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hfilt]
    have hset : I.filter (fun m ↦ M + h < m ∧ m ≤ N + h) = Finset.Ioc (M + h) (N + h) := by
      ext m; simp only [I, Finset.mem_filter, Finset.mem_Ioc]; omega
    rw [hset]
    symm
    refine Finset.sum_nbij (fun n ↦ n + h) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Ioc] at hn ⊢; omega
    · intro a _ b _ hab; dsimp only at hab; omega
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Ioc] at hm
      exact ⟨m - h, by rw [Finset.mem_coe, Finset.mem_Ioc]; omega, by dsimp only; omega⟩
    · intro n _; simp
  have hH_mul : ((H : ℕ) : ℂ) * ∑ n ∈ Finset.Ioc M N, z n =
      ∑ m ∈ I, ∑ h ∈ Finset.range H, g m h := by
    rw [Finset.sum_comm]
    calc ((H : ℕ) : ℂ) * ∑ n ∈ Finset.Ioc M N, z n
        = ∑ _h ∈ Finset.range H, ∑ n ∈ Finset.Ioc M N, z n := by simp
      _ = ∑ h ∈ Finset.range H, ∑ m ∈ I, g m h :=
          Finset.sum_congr rfl fun h hh ↦ (hshift h hh).symm
  have hcs : ((H : ℝ) * ‖∑ n ∈ Finset.Ioc M N, z n‖) ^ 2 ≤
      (I.card : ℝ) * ∑ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 := by
    have hnorm_eq : (H : ℝ) * ‖∑ n ∈ Finset.Ioc M N, z n‖ =
        ‖∑ m ∈ I, ∑ h ∈ Finset.range H, g m h‖ := by
      rw [← hH_mul, norm_mul, Complex.norm_natCast]
    rw [hnorm_eq]
    have htri : ‖∑ m ∈ I, ∑ h ∈ Finset.range H, g m h‖ ≤
        ∑ m ∈ I, (1 : ℝ) * ‖∑ h ∈ Finset.range H, g m h‖ := by
      simpa using norm_sum_le I (fun m ↦ ∑ h ∈ Finset.range H, g m h)
    have hsq : ‖∑ m ∈ I, ∑ h ∈ Finset.range H, g m h‖ ^ 2 ≤
        (∑ m ∈ I, (1 : ℝ) * ‖∑ h ∈ Finset.range H, g m h‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs' := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ ↦ (1 : ℝ))
      (fun m ↦ ‖∑ h ∈ Finset.range H, g m h‖)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs'
    exact le_trans hsq hcs'
  let K : ℕ → ℕ → ℂ := fun h₁ h₂ ↦ ∑ m ∈ I, g m h₁ * starRingEnd ℂ (g m h₂)
  have hexpand : ∑ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 =
      ∑ p ∈ Finset.range H ×ˢ Finset.range H, (K p.1 p.2).re := by
    have h1 : ∀ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 =
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H, (g m h₁ * starRingEnd ℂ (g m h₂)).re := by
      intro m _
      rw [norm_sq_eq_mul_conj_re, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
      rw [Complex.re_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
    rw [Complex.re_sum]
  have hK_diag : ∀ h ∈ Finset.range H, (K h h).re = ((N - M : ℕ) : ℝ) := by
    intro h hh
    rw [Finset.mem_range] at hh
    have h1 : K h h = ∑ m ∈ I, (if M + h < m ∧ m ≤ N + h then (1 : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [g]
      split_ifs
      · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
      · simp
    rw [h1, Complex.re_sum]
    have h2 : ∑ m ∈ I, (if M + h < m ∧ m ≤ N + h then (1 : ℂ) else 0).re =
        ((I.filter (fun m ↦ M + h < m ∧ m ≤ N + h)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp
    rw [h2]
    have hset : I.filter (fun m ↦ M + h < m ∧ m ≤ N + h) = Finset.Ioc (M + h) (N + h) := by
      ext m; simp only [I, Finset.mem_filter, Finset.mem_Ioc]; omega
    rw [hset, Nat.card_Ioc]
    have : N + h - (M + h) = N - M := by omega
    rw [this]
  have hK_lt : ∀ h₁ ∈ Finset.range H, ∀ h₂ ∈ Finset.range H, h₁ < h₂ →
      K h₁ h₂ = ∑ n ∈ Finset.Ioc M (N - (h₂ - h₁)),
        z (n + (h₂ - h₁)) * starRingEnd ℂ (z n) := by
    intro h₁ hh₁ h₂ hh₂ hlt
    rw [Finset.mem_range] at hh₁ hh₂
    have h1 : K h₁ h₂ = ∑ m ∈ I.filter (fun m ↦ M + h₂ < m ∧ m ≤ N + h₁),
        z (m - h₁) * starRingEnd ℂ (z (m - h₂)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [g]
      by_cases hc1 : M + h₁ < m ∧ m ≤ N + h₁ <;> by_cases hc2 : M + h₂ < m ∧ m ≤ N + h₂
      · rw [if_pos hc1, if_pos hc2, if_pos ⟨hc2.1, hc1.2⟩]
      · rw [if_pos hc1, if_neg hc2, map_zero, mul_zero, if_neg (by omega)]
      · rw [if_neg hc1, zero_mul, if_neg (by omega)]
      · rw [if_neg hc1, zero_mul, if_neg (by omega)]
    rw [h1]
    have hset : I.filter (fun m ↦ M + h₂ < m ∧ m ≤ N + h₁) = Finset.Ioc (M + h₂) (N + h₁) := by
      ext m; simp only [I, Finset.mem_filter, Finset.mem_Ioc]; omega
    rw [hset]
    refine Finset.sum_nbij (fun m ↦ m - h₂) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Ioc] at hm ⊢; omega
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Ioc] at ha hb; dsimp only at hab; omega
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_Ioc] at hn
      exact ⟨n + h₂, by rw [Finset.mem_coe, Finset.mem_Ioc]; omega, by dsimp only; omega⟩
    · intro m hm
      rw [Finset.mem_Ioc] at hm
      have hsub : m - h₁ = m - h₂ + (h₂ - h₁) := by omega
      rw [hsub]
  have hK_symm : ∀ h₁ h₂, (K h₂ h₁).re = (K h₁ h₂).re := by
    intro h₁ h₂
    have hc : K h₂ h₁ = starRingEnd ℂ (K h₁ h₂) := by
      simp only [K, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [hc, Complex.conj_re]
  set P := Finset.range H ×ˢ Finset.range H
  set Pdiag := P.filter (fun p ↦ p.1 = p.2)
  set Plt := P.filter (fun p ↦ p.1 < p.2)
  set Pgt := P.filter (fun p ↦ p.2 < p.1)
  have hP_union : P = Pdiag ∪ (Plt ∪ Pgt) := by
    ext p
    simp only [Pdiag, Plt, Pgt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inr (Or.inl ⟨hp, h⟩)
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr (Or.inr ⟨hp, h⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj1 : Disjoint Pdiag (Plt ∪ Pgt) := by
    rw [Finset.disjoint_left]
    intro p hp; simp only [Pdiag, Plt, Pgt, Finset.mem_filter, Finset.mem_union] at hp ⊢; omega
  have hdisj2 : Disjoint Plt Pgt := by
    rw [Finset.disjoint_left]
    intro p hp; simp only [Plt, Pgt, Finset.mem_filter] at hp ⊢; omega
  have hdiag_sum : ∑ p ∈ Pdiag, (K p.1 p.2).re = (H : ℝ) * ((N - M : ℕ) : ℝ) := by
    have hbij : ∑ p ∈ Pdiag, (K p.1 p.2).re = ∑ h ∈ Finset.range H, (K h h).re := by
      symm
      refine Finset.sum_nbij (fun h ↦ (h, h)) ?_ ?_ ?_ ?_
      · intro h hh; simp [Pdiag, P, hh]
      · intro a _ b _ hab; simpa using hab
      · intro p hp
        simp only [Finset.mem_coe, Pdiag, P, Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨p.1, hp.1.1, Prod.ext rfl hp.2⟩
      · intro _ _; rfl
    rw [hbij]
    calc ∑ h ∈ Finset.range H, (K h h).re
        = ∑ _h ∈ Finset.range H, ((N - M : ℕ) : ℝ) := Finset.sum_congr rfl hK_diag
      _ = (H : ℝ) * ((N - M : ℕ) : ℝ) := by simp
  have hgt_eq_lt : ∑ p ∈ Pgt, (K p.1 p.2).re = ∑ p ∈ Plt, (K p.1 p.2).re := by
    refine Finset.sum_nbij (fun p ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Pgt, Plt, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro a _ b _ hab; exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    · intro p hp
      simp only [Finset.mem_coe, Plt, P, Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_coe, Pgt, P, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _; exact hK_symm p.2 p.1
  have hlt_bd : ∑ p ∈ Plt, (K p.1 p.2).re ≤
      (H : ℝ) * ∑ d ∈ Finset.Ico 1 H,
        ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖ := by
    have hmaps : ∀ p ∈ Plt, p.2 - p.1 ∈ Finset.Ico 1 H := by
      intro p hp
      simp only [Plt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rw [Finset.mem_Ico]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    set F := Plt.filter (fun p ↦ p.2 - p.1 = d)
    have hF_card : (F.card : ℝ) ≤ (H : ℝ) := by
      have hinj : F.card ≤ (Finset.range H).card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          simp only [F, Plt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_coe] at hp ⊢
          exact hp.1.1.1
        · intro a ha b hb hab
          simp only [F, Plt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_coe] at ha hb
          exact Prod.ext hab (by omega)
      simpa using (Nat.cast_le (α := ℝ)).mpr hinj
    calc ∑ p ∈ F, (K p.1 p.2).re
        ≤ ∑ _p ∈ F, ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖ := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          simp only [F, Plt, P, Finset.mem_filter, Finset.mem_product] at hp
          rw [hK_lt p.1 hp.1.1.1 p.2 hp.1.1.2 hp.1.2, hp.2]
          exact Complex.re_le_norm _
      _ = (F.card : ℝ) * ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖ := by simp
      _ ≤ (H : ℝ) * ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖ :=
          mul_le_mul_of_nonneg_right hF_card (norm_nonneg _)
  have hsum_bd : ∑ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 ≤
      (H : ℝ) * (((N - M : ℕ) : ℝ) +
        2 * ∑ d ∈ Finset.Ico 1 H,
          ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖) := by
    rw [hexpand, hP_union, Finset.sum_union hdisj1, Finset.sum_union hdisj2,
      hdiag_sum, hgt_eq_lt]
    linarith
  have hmain : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ioc M N, z n‖ ^ 2 ≤
      (((N - M : ℕ) : ℝ) + (H : ℝ)) *
        ((H : ℝ) * (((N - M : ℕ) : ℝ) +
          2 * ∑ d ∈ Finset.Ico 1 H,
            ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖)) := by
    calc (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ioc M N, z n‖ ^ 2
        = ((H : ℝ) * ‖∑ n ∈ Finset.Ioc M N, z n‖) ^ 2 := by ring
      _ ≤ (I.card : ℝ) * ∑ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 := hcs
      _ = (((N - M : ℕ) : ℝ) + (H : ℝ)) * ∑ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 := by
          rw [hI_card]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_bd (by positivity)
  have hH2_pos : (0 : ℝ) < (H : ℝ) ^ 2 := sq_pos_of_pos hH_pos
  have hdiv := (le_div_iff₀' hH2_pos).mpr hmain
  refine le_trans hdiv ?_
  have heq : (((N - M : ℕ) : ℝ) + (H : ℝ)) *
      ((H : ℝ) * (((N - M : ℕ) : ℝ) +
        2 * ∑ d ∈ Finset.Ico 1 H,
          ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖)) / (H : ℝ) ^ 2 =
      (((N - M : ℕ) : ℝ) + (H : ℝ)) / (H : ℝ) *
        (((N - M : ℕ) : ℝ) +
          2 * ∑ d ∈ Finset.Ico 1 H,
            ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖) := by
    field_simp [ne_of_gt hH_pos]
  rw [heq]
lemma sum_rpow_neg_le {H : ℕ} (hH : 1 ≤ H) {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 1 / 2) :
    ∑ d ∈ Finset.Ico 1 H, (d : ℝ) ^ (-α) ≤ 2 * (H : ℝ) ^ (1 - α) := by
  have hstep : ∀ d ∈ Finset.Ico 1 H,
      (1 - α) * (d : ℝ) ^ (-α) ≤ (d : ℝ) ^ (1 - α) - ((d - 1 : ℕ) : ℝ) ^ (1 - α) := by
    intro d hd
    rw [Finset.mem_Ico] at hd
    have hlt : ((d - 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : d - 1 < d)
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - α)) (Set.Icc ((d - 1 : ℕ) : ℝ) (d : ℝ)) := by
      intro x _
      exact (Real.continuousAt_rpow_const x (1 - α) (Or.inr (by linarith))).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo ((d - 1 : ℕ) : ℝ) (d : ℝ),
        HasDerivAt (fun u : ℝ ↦ u ^ (1 - α)) ((1 - α) * x ^ (-α)) x := by
      intro x hx
      have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx.1
      have h := Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl (ne_of_gt hx0))
      refine h.congr_deriv ?_
      have : 1 - α - 1 = -α := by ring
      rw [this]
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (1 - α))
      (fun x ↦ (1 - α) * x ^ (-α)) hlt hcont hderiv
    have hlen : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hd1]
      push_cast
      ring
    rw [hlen, div_one] at hξ_eq
    have hξ_pos : 0 < ξ := lt_of_le_of_lt (by positivity) hξ.1
    have hrpow : (d : ℝ) ^ (-α) ≤ ξ ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos (le_of_lt hξ.2) (by linarith)
    nlinarith
  have htele : ∑ d ∈ Finset.Ico 1 H, ((d : ℝ) ^ (1 - α) - ((d - 1 : ℕ) : ℝ) ^ (1 - α)) =
      ((H - 1 : ℕ) : ℝ) ^ (1 - α) := by
    have h : ∑ d ∈ Finset.Ico 1 H, ((d : ℝ) ^ (1 - α) - ((d - 1 : ℕ) : ℝ) ^ (1 - α)) =
        ∑ d ∈ Finset.Ico 0 (H - 1), (((d + 1 : ℕ) : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) := by
      refine Finset.sum_nbij (fun d ↦ d - 1) ?_ ?_ ?_ ?_
      · intro d hd; rw [Finset.mem_Ico] at hd ⊢; omega
      · intro a ha b hb hab; dsimp only at hab; rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨k + 1, by rw [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
      · intro d hd
        rw [Finset.mem_Ico] at hd
        have : d - 1 + 1 = d := by omega
        rw [this]
    rw [h, sum_Ico_sub_eq 0 (H - 1) (Nat.zero_le _) (fun d ↦ (d : ℝ) ^ (1 - α))]
    simp [Real.zero_rpow (by linarith : 1 - α ≠ 0)]
  have hsum : (1 - α) * ∑ d ∈ Finset.Ico 1 H, (d : ℝ) ^ (-α) ≤ (H : ℝ) ^ (1 - α) := by
    calc (1 - α) * ∑ d ∈ Finset.Ico 1 H, (d : ℝ) ^ (-α)
        = ∑ d ∈ Finset.Ico 1 H, (1 - α) * (d : ℝ) ^ (-α) := Finset.mul_sum _ _ _
      _ ≤ ∑ d ∈ Finset.Ico 1 H, ((d : ℝ) ^ (1 - α) - ((d - 1 : ℕ) : ℝ) ^ (1 - α)) :=
          Finset.sum_le_sum hstep
      _ = ((H - 1 : ℕ) : ℝ) ^ (1 - α) := htele
      _ ≤ (H : ℝ) ^ (1 - α) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sub_le H 1) (by linarith)
  have hsum_nonneg : 0 ≤ ∑ d ∈ Finset.Ico 1 H, (d : ℝ) ^ (-α) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  nlinarith
lemma vdc_shift_deriv_bounds {k M N d : ℕ} (hMd : M < N - d) (hd : 1 ≤ d)
    {g : ℝ → ℝ} {lam R : ℝ} (hlam : 0 < lam)
    (hg_diff : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ (k + 1) g x)
    (hg_bd : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam ≤ iteratedDeriv (k + 1) g x ∧ iteratedDeriv (k + 1) g x ≤ R * lam) :
    (∀ x ∈ Set.Icc (M : ℝ) ((N - d : ℕ) : ℝ), ContDiffAt ℝ k (fun u ↦ g (u + (d : ℝ)) - g u) x) ∧
    (∀ x ∈ Set.Icc (M : ℝ) ((N - d : ℕ) : ℝ),
      (d : ℝ) * lam ≤ |iteratedDeriv k (fun u ↦ g (u + (d : ℝ)) - g u) x| ∧
      |iteratedDeriv k (fun u ↦ g (u + (d : ℝ)) - g u) x| ≤ R * ((d : ℝ) * lam)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsub_eq : ((N - d : ℕ) : ℝ) + (d : ℝ) = (N : ℝ) := by
    have : N - d + d = N := by omega
    exact_mod_cast this
  have hIcc_sub : ∀ x ∈ Set.Icc (M : ℝ) ((N - d : ℕ) : ℝ),
      Set.Icc x (x + (d : ℝ)) ⊆ Set.Icc (M : ℝ) (N : ℝ) := by
    intro x hx u hu
    exact ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2, hsub_eq]⟩
  have hdiff_shift : ∀ x ∈ Set.Icc (M : ℝ) ((N - d : ℕ) : ℝ),
      ContDiffAt ℝ k (fun u ↦ g (u + (d : ℝ))) x ∧ ContDiffAt ℝ k g x := by
    intro x hx
    have hx1 : x ∈ Set.Icc (M : ℝ) (N : ℝ) := hIcc_sub x hx ⟨le_refl _, by linarith⟩
    have hx2 : x + (d : ℝ) ∈ Set.Icc (M : ℝ) (N : ℝ) := hIcc_sub x hx ⟨by linarith, le_refl _⟩
    have h1 : ContDiffAt ℝ k (fun u ↦ g (u + (d : ℝ))) x :=
      ((hg_diff (x + (d : ℝ)) hx2).comp x (contDiffAt_id.add contDiffAt_const)).of_le
        (by exact_mod_cast Nat.le_succ k)
    have h2 : ContDiffAt ℝ k g x := (hg_diff x hx1).of_le (by exact_mod_cast Nat.le_succ k)
    exact ⟨h1, h2⟩
  refine ⟨fun x hx ↦ (hdiff_shift x hx).1.sub (hdiff_shift x hx).2, ?_⟩
  intro x hx
  have hsub := hIcc_sub x hx
  have ⟨h1, h2⟩ := hdiff_shift x hx
  have hid : iteratedDeriv k (fun u ↦ g (u + (d : ℝ)) - g u) x =
      iteratedDeriv k g (x + (d : ℝ)) - iteratedDeriv k g x := by
    have h := iteratedDeriv_sub h1 h2
    rw [iteratedDeriv_comp_add_const] at h
    exact h
  have hderiv_k : ∀ u ∈ Set.Icc x (x + (d : ℝ)),
      HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g u) u :=
    fun u hu ↦ hasDerivAt_iteratedDeriv_of_contDiffAt k (hg_diff u (hsub hu))
  have hcont_k : ContinuousOn (iteratedDeriv k g) (Set.Icc x (x + (d : ℝ))) :=
    fun u hu ↦ (hderiv_k u hu).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (iteratedDeriv k g)
    (iteratedDeriv (k + 1) g) (by linarith : x < x + (d : ℝ)) hcont_k
    (fun u hu ↦ hderiv_k u ⟨le_of_lt hu.1, le_of_lt hu.2⟩)
  have hval : iteratedDeriv k (fun u ↦ g (u + (d : ℝ)) - g u) x =
      (d : ℝ) * iteratedDeriv (k + 1) g ξ := by
    rw [hid]
    have hden : x + (d : ℝ) - x = (d : ℝ) := by ring
    rw [hden, eq_div_iff (ne_of_gt hd_pos)] at hξ_eq
    linarith
  have hξ_bd := hg_bd ξ (hsub ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩)
  rw [hval, abs_of_pos (mul_pos hd_pos (lt_of_lt_of_le hlam hξ_bd.1))]
  exact ⟨mul_le_mul_of_nonneg_left hξ_bd.1 (le_of_lt hd_pos), by nlinarith [hξ_bd.2]⟩
lemma iteratedDeriv_log (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv k Real.log x =
      (-1 : ℝ) ^ (k - 1) * ((Nat.factorial (k - 1) : ℕ) : ℝ) / x ^ k := by
  induction k, hk using Nat.le_induction generalizing x with
  | base =>
    simp only [iteratedDeriv_one, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, pow_one, one_div]
    exact (Real.hasDerivAt_log hx).deriv
  | succ m hm ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv m Real.log =ᶠ[nhds x]
        (fun u : ℝ ↦ (-1 : ℝ) ^ (m - 1) * ((Nat.factorial (m - 1) : ℕ) : ℝ) / u ^ m) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with u hu
      exact ih hu
    rw [heq.deriv_eq]
    have hpow : HasDerivAt (fun u : ℝ ↦ (u ^ m)⁻¹) (-(m : ℝ) * x ^ (m - 1) / (x ^ m) ^ 2) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ m) ((m : ℝ) * x ^ (m - 1)) x := hasDerivAt_pow m x
      have h2 := h1.inv (pow_ne_zero m hx)
      refine h2.congr_deriv ?_
      ring
    have hconst := hpow.const_mul ((-1 : ℝ) ^ (m - 1) * ((Nat.factorial (m - 1) : ℕ) : ℝ))
    have hfn : (fun u : ℝ ↦ (-1 : ℝ) ^ (m - 1) * ((Nat.factorial (m - 1) : ℕ) : ℝ) / u ^ m) =
        (fun u : ℝ ↦ (-1 : ℝ) ^ (m - 1) * ((Nat.factorial (m - 1) : ℕ) : ℝ) * (u ^ m)⁻¹) := by
      ext u; rw [div_eq_mul_inv]
    rw [hfn, hconst.deriv]
    have hm1 : m = (m - 1) + 1 := by omega
    have hfac : (Nat.factorial m : ℝ) = (m : ℝ) * (Nat.factorial (m - 1) : ℝ) := by
      have hm1R : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hm1
      conv_lhs => rw [hm1, Nat.factorial_succ]
      push_cast
      rw [hm1R]
    simp only [Nat.add_sub_cancel]
    rw [hfac]
    have hpow_simp : x ^ (m - 1) / (x ^ m) ^ 2 = 1 / x ^ (m + 1) := by
      have h1 : x ^ (m + 1) * x ^ (m - 1) = (x ^ m) ^ 2 := by
        rw [← pow_add, ← pow_mul]
        congr 1; omega
      field_simp [pow_ne_zero m hx, pow_ne_zero (m + 1) hx]
      linarith
    have hsign : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - 1) * (-1) := by
      conv_lhs => rw [hm1, pow_succ]
    rw [hsign]
    have hx_ne : x ^ m ≠ 0 := pow_ne_zero m hx
    have hx1_ne : x ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hx
    calc (-1 : ℝ) ^ (m - 1) * (Nat.factorial (m - 1) : ℝ) * (-(m : ℝ) * x ^ (m - 1) / (x ^ m) ^ 2)
        = (-1 : ℝ) ^ (m - 1) * (-1) * ((m : ℝ) * (Nat.factorial (m - 1) : ℝ)) *
            (x ^ (m - 1) / (x ^ m) ^ 2) := by ring
      _ = (-1 : ℝ) ^ (m - 1) * (-1) * ((m : ℝ) * (Nat.factorial (m - 1) : ℝ)) *
            (1 / x ^ (m + 1)) := by rw [hpow_simp]
      _ = _ := by ring
lemma exists_interval_cover (K : ℕ) (hK : 2 ≤ K) {A t_abs : ℝ} (hA : 1 ≤ A)
    (ht_lo : A ^ ((1 : ℝ) / 2) ≤ t_abs) (ht_hi : t_abs ≤ A ^ K) :
    ∃ k ∈ Finset.Icc 2 (K + 1),
      A ^ ((k : ℝ) - 3 / 2) ≤ t_abs ∧ t_abs ≤ A ^ ((k : ℝ) - 1 / 2) := by
  induction K, hK using Nat.le_induction with
  | base =>
    by_cases h1 : t_abs ≤ A ^ ((3 : ℝ) / 2)
    · refine ⟨2, by simp, ?_, ?_⟩
      · rw [show ((2 : ℕ) : ℝ) - 3 / 2 = 1 / 2 by norm_num]; exact ht_lo
      · rw [show ((2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 by norm_num]; exact h1
    · push Not at h1
      refine ⟨3, by simp, ?_, ?_⟩
      · rw [show ((3 : ℕ) : ℝ) - 3 / 2 = 3 / 2 by norm_num]; exact le_of_lt h1
      · have hle : A ^ (2 : ℕ) ≤ A ^ ((3 : ℝ) - 1 / 2) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
        exact le_trans ht_hi hle
  | succ m hm ih =>
    by_cases hle : t_abs ≤ A ^ m
    · obtain ⟨k, hk, h1, h2⟩ := ih hle
      exact ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        le_trans (Finset.mem_Icc.mp hk).2 (Nat.le_succ _)⟩, h1, h2⟩
    · push Not at hle
      by_cases hmid : t_abs ≤ A ^ ((m : ℝ) + 1 / 2)
      · refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
        · have h1 : A ^ (((m + 1 : ℕ) : ℝ) - 3 / 2) ≤ A ^ m := by
            rw [← Real.rpow_natCast]
            apply Real.rpow_le_rpow_of_exponent_le hA
            push_cast; linarith
          exact le_trans h1 (le_of_lt hle)
        · have heq : ((m + 1 : ℕ) : ℝ) - 1 / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
          rw [heq]; exact hmid
      · push Not at hmid
        refine ⟨m + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
        · have heq : ((m + 2 : ℕ) : ℝ) - 3 / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
          rw [heq]; exact le_of_lt hmid
        · have h1 : A ^ (m + 1) ≤ A ^ (((m + 2 : ℕ) : ℝ) - 1 / 2) := by
            rw [← Real.rpow_natCast]
            apply Real.rpow_le_rpow_of_exponent_le hA
            push_cast; linarith
          exact le_trans ht_hi h1
end Erdos1201.Ws54
end Port_Ws54ExpSums
section Port_Ws54HalaszMont
open Finset
namespace Erdos1201.Ws54
lemma sum_inv_sq_Icc_le_two (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have haux : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hdiff : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
          have : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
            field_simp [hmpos.ne', hm1pos.ne']
            ring
          rw [this]
          apply one_div_le_one_div_of_le (mul_pos hmpos hm1pos)
          nlinarith
        push_cast
        linarith
    have hle := haux M (Nat.pos_of_ne_zero hM)
    have : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
    linarith
end Erdos1201.Ws54
end Port_Ws54HalaszMont
section Port_Ws54TopScaleU
open Finset
namespace Erdos1201.Ws54
lemma norm_sub_sq_le_two_mul (z w : ℂ) :
    ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have htri : ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
  have hsq : ‖z - w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
lemma integral_inv_sq_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / t ^ 2 = 1 / a - 1 / b := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ -(1 / u)) (1 / x ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u⁻¹)) (-(-(x ^ 2)⁻¹)) x := (hasDerivAt_inv hx0).neg
    have hfn : (fun u : ℝ ↦ -(1 / u)) = (fun u : ℝ ↦ -(u⁻¹)) := by ext u; simp [one_div]
    rw [hfn]
    refine h1.congr_deriv ?_
    simp [one_div]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) / t ^ 2) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    refine continuousOn_const.div (continuousOn_id.pow 2) fun x hx ↦ ?_
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha hx.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring
lemma integral_sq_Icc (a b : ℝ) :
    ∫ t in a..b, t ^ 2 = b ^ 3 / 3 - a ^ 3 / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (x ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * x ^ 2) x := by
      simpa using (hasDerivAt_pow 3 x)
    refine (h1.div_const 3).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) MeasureTheory.volume a b :=
    (continuous_id.pow 2).intervalIntegrable a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
lemma sum_Ioc_dyadic_split {M N : ℕ} (hN8 : N ≤ 8 * M) (f : ℕ → ℂ) :
    ∑ a ∈ Finset.Ioc M N, f a =
      (∑ a ∈ Finset.Ioc M (min N (2 * M)), f a) +
      (∑ a ∈ Finset.Ioc (2 * M) (min N (4 * M)), f a) +
      (∑ a ∈ Finset.Ioc (4 * M) (min N (8 * M)), f a) := by
  have hunion : Finset.Ioc M N =
      (Finset.Ioc M (min N (2 * M)) ∪ Finset.Ioc (2 * M) (min N (4 * M))) ∪
      Finset.Ioc (4 * M) (min N (8 * M)) := by
    ext a
    simp only [Finset.mem_Ioc, Finset.mem_union, le_min_iff]
    omega
  have hd1 : Disjoint (Finset.Ioc M (min N (2 * M))) (Finset.Ioc (2 * M) (min N (4 * M))) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_Ioc, le_min_iff] at h1 h2
    omega
  have hd2 : Disjoint (Finset.Ioc M (min N (2 * M)) ∪ Finset.Ioc (2 * M) (min N (4 * M)))
      (Finset.Ioc (4 * M) (min N (8 * M))) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_union, Finset.mem_Ioc, le_min_iff] at h1 h2
    omega
  rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
end Erdos1201.Ws54
end Port_Ws54TopScaleU
section Port_Ws54Assembly
open Finset
namespace Erdos1201.Ws54
lemma exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t)
    linarith
  have hpos : 0 < 1 - t := by linarith
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hprod : (1 - t) * Real.exp t ≤ 1 := by
    calc (1 - t) * Real.exp t
        ≤ Real.exp (-t) * Real.exp t := mul_le_mul_of_nonneg_right h1 hexp_pos.le
      _ = Real.exp (-t + t) := (Real.exp_add (-t) t).symm
      _ = 1 := by simp
  have hquad : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have hle : (1 - t) * Real.exp t ≤ (1 - t) * (1 + 2 * t) := hprod.trans hquad
  exact le_of_mul_le_mul_left hle hpos
end Erdos1201.Ws54
end Port_Ws54Assembly

namespace OMA.R_Erdos1201_erdos_1201_R1_H2_R1

/-- The analytic inputs: mean value theorems, zeta sum bounds and a Halász-Montgomery estimate. -/
def H1 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
  ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2 ≤
  C * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ) (W : Finset ℝ),
  1 ≤ T → 1 ≤ N → (∀ t₁ ∈ W, ∀ t₂ ∈ W, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) → (∀ t ∈ W, |t| ≤ T) →
  ∑ t ∈ W, ‖∑ n ∈ Finset.Icc 1 N, a n * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2 ≤
  C * (T + (N : ℝ)) * (1 + (Real.log (N : ℝ)) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ) (t : ℝ), 1 ≤ M → M ≤ N → t ≠ 0 →
  ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ≤
  C * (1 / |t| + (1 + |t|) / (M : ℝ))) ∧
  (∀ K : ℕ, 2 ≤ K → ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∀ (A M N : ℕ) (t : ℝ),
  4 ≤ A → A ≤ M → M ≤ N → N ≤ 2 * A →
  (A : ℝ) ^ ((1 : ℝ) / 2) ≤ |t| → |t| ≤ (A : ℝ) ^ K →
  ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ≤ C * (A : ℝ) ^ (-δ)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (W : Finset ℝ) (a : ℕ → ℂ),
  4 ≤ X → (∀ t₁ ∈ W, ∀ t₂ ∈ W, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) → (∀ t₁ ∈ W, ∀ t₂ ∈ W, |t₁ - t₂| ≤ 4 * (X : ℝ)) →
  ∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (4 * X), a n * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2 ≤
  C * ((X : ℝ) + (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)) *
  ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2)

open scoped Classical in
/-- The range `0 < ε < 1/2` of Erdős 1201, assuming the analytic inputs. -/
def H2 : Prop :=
  ((∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
  ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2 ≤
  C * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ) (W : Finset ℝ),
  1 ≤ T → 1 ≤ N → (∀ t₁ ∈ W, ∀ t₂ ∈ W, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) → (∀ t ∈ W, |t| ≤ T) →
  ∑ t ∈ W, ‖∑ n ∈ Finset.Icc 1 N, a n * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2 ≤
  C * (T + (N : ℝ)) * (1 + (Real.log (N : ℝ)) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ) (t : ℝ), 1 ≤ M → M ≤ N → t ≠ 0 →
  ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ≤
  C * (1 / |t| + (1 + |t|) / (M : ℝ))) ∧
  (∀ K : ℕ, 2 ≤ K → ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∀ (A M N : ℕ) (t : ℝ),
  4 ≤ A → A ≤ M → M ≤ N → N ≤ 2 * A →
  (A : ℝ) ^ ((1 : ℝ) / 2) ≤ |t| → |t| ≤ (A : ℝ) ^ K →
  ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ≤ C * (A : ℝ) ^ (-δ)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (W : Finset ℝ) (a : ℕ → ℂ),
  4 ≤ X → (∀ t₁ ∈ W, ∀ t₂ ∈ W, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) → (∀ t₁ ∈ W, ∀ t₂ ∈ W, |t₁ - t₂| ≤ 4 * (X : ℝ)) →
  ∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (4 * X), a n * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2 ≤
  C * ((X : ℝ) + (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)) *
  ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2)) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ η > 0, ∃ k : ℕ,
  Filter.atTop.liminf (fun x : ℕ ↦
  (((Nat.count (· ∈ Erdos1201.Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal)

theorem main : H1 → H2 → OMA.R_Erdos1201_erdos_1201_R1.H2 := fun h1 h2 => h2 h1

end OMA.R_Erdos1201_erdos_1201_R1_H2_R1
