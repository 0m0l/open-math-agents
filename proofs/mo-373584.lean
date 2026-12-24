import OMAStatements.S_mo_373584
import Mathlib

open MeasureTheory Real intervalIntegral Filter

private lemma sin_sub_cubic_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u ∧
    0 ≤ Real.sin u - (u - u ^ 3 / 6) := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht => by
    have hd : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt (fun x => x - Real.sin x) (1 - Real.cos x) x :=
      fun x _ => (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
    have hm : MonotoneOn (fun x => x - Real.sin x) (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; linarith [Real.cos_le_one x])
    simpa using hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht => by
    have hd : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun x => Real.cos x - (1 - x ^ 2 / 2)) (x - Real.sin x) x := fun x _ => by
      have h0 := (Real.hasDerivAt_cos x).sub ((hasDerivAt_const x (1 : ℝ)).sub
        ((hasDerivAt_pow 2 x).div_const 2))
      have heq : -Real.sin x - (0 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) = x - Real.sin x := by
        norm_num; ring
      exact heq ▸ h0
    have hm : MonotoneOn (fun x => Real.cos x - (1 - x ^ 2 / 2)) (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact h1 x (interior_subset hx).1)
    simpa using hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht => by
    have hd : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun x => Real.sin x - (x - x ^ 3 / 6)) (Real.cos x - (1 - x ^ 2 / 2)) x :=
      fun x _ => by
        have h0 := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub
          ((hasDerivAt_pow 3 x).div_const 6))
        have heq : Real.cos x - (1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6) =
            Real.cos x - (1 - x ^ 2 / 2) := by norm_num; ring
        exact heq ▸ h0
    have hm : MonotoneOn (fun x => Real.sin x - (x - x ^ 3 / 6)) (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact h2 x (interior_subset hx).1)
    simpa using hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := fun t ht => by
    have hd : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
          (Real.sin x - (x - x ^ 3 / 6)) x := fun x _ => by
      have h0 := (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)
      have heq : 0 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * x ^ (4 - 1) / 24 -
          -Real.sin x = Real.sin x - (x - x ^ 3 / 6) := by norm_num; ring
      exact heq ▸ h0
    have hm : MonotoneOn (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact h3 x (interior_subset hx).1)
    simpa using hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have h5 : 0 ≤ u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u := by
    have hd : ∀ x ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt (fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
          ((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) x := fun x _ => by
      have h0 := (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)
      have heq : 1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6 + ((5 : ℕ) : ℝ) * x ^ (5 - 1) / 120 -
          Real.cos x = (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := by norm_num; ring
      exact heq ▸ h0
    have hm : MonotoneOn (fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x) (Set.Icc 0 u) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact h4 x (interior_subset hx).1)
    simpa using hm ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  exact ⟨h5, h3 u hu⟩

private lemma abs_sin_sub_cubic_le (u : ℝ) :
    |Real.sin u - (u - u ^ 3 / 6)| ≤ |u| ^ 5 / 120 := by
  rcases le_total 0 u with hu | hu
  · obtain ⟨hhi, hlo⟩ := sin_sub_cubic_nonneg_of_nonneg hu
    rw [abs_of_nonneg hu, abs_of_nonneg hlo]; linarith
  · have hnu : 0 ≤ -u := neg_nonneg.mpr hu
    obtain ⟨hhi, hlo⟩ := sin_sub_cubic_nonneg_of_nonneg hnu
    rw [abs_of_nonpos hu]
    have h1 : Real.sin (-u) - ((-u) - (-u) ^ 3 / 6) = -(Real.sin u - (u - u ^ 3 / 6)) := by
      rw [Real.sin_neg]; ring
    have h2 : (-u) - (-u) ^ 3 / 6 + (-u) ^ 5 / 120 - Real.sin (-u) =
        (Real.sin u - (u - u ^ 3 / 6)) + (-u) ^ 5 / 120 := by
      rw [Real.sin_neg]; ring
    rw [h1] at hlo
    rw [h2] at hhi
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_373584.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: smooth 1-periodic counterexample f(x) = (1/2) * (cos(2πx) + cos(4πx))
    let f : ℝ → ℝ := fun x => (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * x) + Real.cos (4 * Real.pi * x))
    have hc_cos : ∀ k : ℕ, Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) :=
      fun k => Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hf_cont : Continuous f :=
      continuous_const.mul
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).add
         (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    have hcos_int : ∀ k : ℕ, 1 ≤ k →
        ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * x) = 0 := by
      intro k hk
      have hc : 2 * Real.pi * (k : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (Nat.cast_ne_zero.mpr (by omega))
      have h := integral_comp_mul_left (fun t => Real.cos t) (a := (0 : ℝ)) (b := 1) hc
      simp only [mul_zero, mul_one, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul] at h
      have hsin0 : ∀ n : ℕ, Real.sin (2 * Real.pi * (n : ℝ)) = 0 := fun n => by
        induction n with
        | zero => simp
        | succ m ih =>
          push_cast
          rw [show 2 * Real.pi * ((m : ℝ) + 1) = 2 * Real.pi * (m : ℝ) + 2 * Real.pi by ring,
            Real.sin_add_two_pi, ih]
      rw [hsin0 k, mul_zero] at h
      exact h
    have hf_int0 : ∫ x in (0 : ℝ)..1, f x = 0 := by
      change ∫ x in (0 : ℝ)..1,
        (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * x) + Real.cos (4 * Real.pi * x)) = 0
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          (f := fun x => Real.cos (2 * Real.pi * x))
          (g := fun x => Real.cos (4 * Real.pi * x))
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      have h1 : ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) = 0 := by
        have h := hcos_int 1 (by norm_num)
        simp only [Nat.cast_one, mul_one] at h
        exact h
      have h2 : ∫ x in (0 : ℝ)..1, Real.cos (4 * Real.pi * x) = 0 := by
        have := hcos_int 2 (by norm_num)
        convert this using 2; ext x; ring_nf
      rw [h1, h2]; norm_num
    refine ⟨f, ?_, ?_, hf_int0, ?_⟩
    · exact contDiff_const.mul
        ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).add
         (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
    · intro x
      dsimp only [f]
      rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
        show 4 * Real.pi * (x + 1) = 4 * Real.pi * x + (2 : ℕ) * (2 * Real.pi) by norm_num; ring,
        Real.cos_add_two_pi, Real.cos_add_nat_mul_two_pi]
    · have hf_bdd : ∀ x : ℝ, |f x| ≤ 1 := fun x => by
        dsimp only [f]
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have h1 := Real.abs_cos_le_one (2 * Real.pi * x)
        have h2 := Real.abs_cos_le_one (4 * Real.pi * x)
        linarith [abs_add_le (Real.cos (2 * Real.pi * x)) (Real.cos (4 * Real.pi * x))]
      have hf3_eq : ∀ x : ℝ, (f x) ^ 3 =
          (3 / 32 : ℝ) +
          (9 / 32 : ℝ) * Real.cos (2 * Real.pi * (1 : ℕ) * x) +
          (9 / 32 : ℝ) * Real.cos (2 * Real.pi * (2 : ℕ) * x) +
          (1 / 8 : ℝ) * Real.cos (2 * Real.pi * (3 : ℕ) * x) +
          (3 / 32 : ℝ) * Real.cos (2 * Real.pi * (4 : ℕ) * x) +
          (3 / 32 : ℝ) * Real.cos (2 * Real.pi * (5 : ℕ) * x) +
          (1 / 32 : ℝ) * Real.cos (2 * Real.pi * (6 : ℕ) * x) := by
        intro x
        dsimp only [f]
        set θ : ℝ := 2 * Real.pi * x
        have hcos4 : 4 * Real.pi * x = 2 * θ := by dsimp only [θ]; ring
        have he1 : 2 * Real.pi * ((1 : ℕ) : ℝ) * x = θ := by dsimp only [θ]; norm_num
        have he2 : 2 * Real.pi * ((2 : ℕ) : ℝ) * x = 2 * θ := by dsimp only [θ]; norm_num; ring
        have he3 : 2 * Real.pi * ((3 : ℕ) : ℝ) * x = 3 * θ := by dsimp only [θ]; norm_num; ring
        have he4 : 2 * Real.pi * ((4 : ℕ) : ℝ) * x = 4 * θ := by dsimp only [θ]; norm_num; ring
        have he5 : 2 * Real.pi * ((5 : ℕ) : ℝ) * x = 5 * θ := by dsimp only [θ]; norm_num; ring
        have he6 : 2 * Real.pi * ((6 : ℕ) : ℝ) * x = 6 * θ := by dsimp only [θ]; norm_num; ring
        rw [hcos4, he1, he2, he3, he4, he5, he6]
        have h2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
        have h3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
        have h4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
          rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
        have h5 : Real.cos (5 * θ) = 2 * Real.cos (3 * θ) * Real.cos (2 * θ) - Real.cos θ := by
          have ha := Real.cos_add (3 * θ) (2 * θ)
          have hb := Real.cos_sub (3 * θ) (2 * θ)
          rw [show 3 * θ + 2 * θ = 5 * θ by ring] at ha
          rw [show 3 * θ - 2 * θ = θ by ring] at hb
          linarith
        have h6 : Real.cos (6 * θ) = 2 * Real.cos (3 * θ) ^ 2 - 1 := by
          rw [show 6 * θ = 2 * (3 * θ) by ring, Real.cos_two_mul]
        rw [h6, h5, h4, h3, h2]; ring
      have hf3_int : ∫ x in (0 : ℝ)..1, (f x) ^ 3 = 3 / 32 := by
        simp_rw [hf3_eq]
        have hterm : ∀ c : ℝ, ∀ k : ℕ, 1 ≤ k →
            IntervalIntegrable (fun x : ℝ => c * Real.cos (2 * Real.pi * (k : ℝ) * x)) volume 0 1 :=
          fun c k _ => (continuous_const.mul (hc_cos k)).intervalIntegrable _ _
        have hi0 : ∫ _ in (0 : ℝ)..1, (3 / 32 : ℝ) = 3 / 32 := by simp
        have hti : ∀ c : ℝ, ∀ k : ℕ, 1 ≤ k →
            ∫ x in (0 : ℝ)..1, c * Real.cos (2 * Real.pi * (k : ℝ) * x) = 0 := fun c k hk => by
          rw [intervalIntegral.integral_const_mul, hcos_int k hk, mul_zero]
        have add_zero_int : ∀ (u v : ℝ → ℝ),
            IntervalIntegrable u volume 0 1 → IntervalIntegrable v volume 0 1 →
            ∫ x in (0 : ℝ)..1, v x = 0 →
            ∫ x in (0 : ℝ)..1, (u x + v x) = ∫ x in (0 : ℝ)..1, u x := fun u v hu hv hv0 => by
          rw [intervalIntegral.integral_add hu hv, hv0, add_zero]
        have hci : ∀ {u : ℝ → ℝ}, Continuous u → IntervalIntegrable u volume 0 1 :=
          fun hu => hu.intervalIntegrable _ _
        rw [add_zero_int _ _ (hci (by fun_prop)) (hterm _ 6 (by norm_num)) (hti _ 6 (by norm_num))]
        rw [add_zero_int _ _ (hci (by fun_prop)) (hterm _ 5 (by norm_num)) (hti _ 5 (by norm_num))]
        rw [add_zero_int _ _ (hci (by fun_prop)) (hterm _ 4 (by norm_num)) (hti _ 4 (by norm_num))]
        rw [add_zero_int _ _ (hci (by fun_prop)) (hterm _ 3 (by norm_num)) (hti _ 3 (by norm_num))]
        rw [add_zero_int _ _ (hci (by fun_prop)) (hterm _ 2 (by norm_num)) (hti _ 2 (by norm_num))]
        rw [add_zero_int _ _ (hci (by fun_prop)) (hterm _ 1 (by norm_num)) (hti _ 1 (by norm_num))]
        exact hi0
      have hcub_int : ∫ x in (0 : ℝ)..1, (f x - (f x) ^ 3 / 6) = -(1 / 64 : ℝ) := by
        rw [intervalIntegral.integral_sub (f := f) (g := fun x => (f x) ^ 3 / 6)
          (hf_cont.intervalIntegrable _ _)
          (((hf_cont.pow 3).div_const 6).intervalIntegrable _ _),
          intervalIntegral.integral_div, hf_int0, hf3_int]
        norm_num
      have hrem : |∫ x in (0 : ℝ)..1, (Real.sin (f x) - (f x - (f x) ^ 3 / 6))| ≤ 1 / 120 := by
        calc |∫ x in (0 : ℝ)..1, (Real.sin (f x) - (f x - (f x) ^ 3 / 6))|
            ≤ ∫ x in (0 : ℝ)..1, |Real.sin (f x) - (f x - (f x) ^ 3 / 6)| :=
              intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ _ in (0 : ℝ)..1, (1 / 120 : ℝ) :=
              intervalIntegral.integral_mono_on (by norm_num)
                ((((Real.continuous_sin.comp hf_cont).sub
                  (hf_cont.sub ((hf_cont.pow 3).div_const 6))).abs).intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _)
                (fun x _ => (abs_sin_sub_cubic_le (f x)).trans (by
                  have h5 : |f x| ^ 5 ≤ 1 := by
                    have := pow_le_pow_left₀ (abs_nonneg (f x)) (hf_bdd x) 5
                    simpa using this
                  linarith))
          _ = 1 / 120 := by simp
      have hdiff : ∫ x in (0 : ℝ)..1, (Real.sin (f x) - (f x - (f x) ^ 3 / 6)) =
          (∫ x in (0 : ℝ)..1, Real.sin (f x)) - (-(1 / 64 : ℝ)) := by
        rw [intervalIntegral.integral_sub
          (f := fun x => Real.sin (f x)) (g := fun x => f x - (f x) ^ 3 / 6)
          ((Real.continuous_sin.comp hf_cont).intervalIntegrable _ _)
          ((hf_cont.sub ((hf_cont.pow 3).div_const 6)).intervalIntegrable _ _), hcub_int]
      rw [hdiff] at hrem
      have := (abs_le.mp hrem).2
      linarith
  · -- Part 2: exact step-function witness g(x) = if x ≤ 2/3 then π/2 else -π
    intro g
    have hg1 : IntervalIntegrable g volume 0 (2 / 3) :=
      (intervalIntegrable_const (c := Real.pi / 2)).congr fun x hx => by
        rw [Set.uIoc_of_le (by norm_num)] at hx
        simp [g, hx.2]
    have hg2 : IntervalIntegrable g volume (2 / 3) 1 :=
      (intervalIntegrable_const (c := -Real.pi)).congr fun x hx => by
        rw [Set.uIoc_of_le (by norm_num)] at hx
        simp [g, not_le_of_gt hx.1]
    have hs1 : IntervalIntegrable (fun x => Real.sin (g x)) volume 0 (2 / 3) :=
      (intervalIntegrable_const (c := (1 : ℝ))).congr fun x hx => by
        rw [Set.uIoc_of_le (by norm_num)] at hx
        simp [g, hx.2, Real.sin_pi_div_two]
    have hs2 : IntervalIntegrable (fun x => Real.sin (g x)) volume (2 / 3) 1 :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr fun x hx => by
        rw [Set.uIoc_of_le (by norm_num)] at hx
        simp [g, not_le_of_gt hx.1, Real.sin_neg, Real.sin_pi]
    constructor
    · rw [← intervalIntegral.integral_add_adjacent_intervals hg1 hg2]
      have h1 : ∫ x in (0 : ℝ)..(2 / 3), g x = (2 / 3) * (Real.pi / 2) := by
        calc _ = ∫ _ in (0 : ℝ)..(2 / 3), (Real.pi / 2) :=
              intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => by
                rw [Set.uIoc_of_le (by norm_num)] at hx; simp [g, hx.2])
          _ = (2 / 3) * (Real.pi / 2) := by simp; ring
      have h2 : ∫ x in (2 / 3 : ℝ)..1, g x = (1 / 3) * (-Real.pi) := by
        calc _ = ∫ _ in (2 / 3 : ℝ)..1, (-Real.pi) :=
              intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => by
                rw [Set.uIoc_of_le (by norm_num)] at hx; simp [g, not_le_of_gt hx.1])
          _ = (1 / 3) * (-Real.pi) := by simp; ring
      rw [h1, h2]; ring
    · rw [← intervalIntegral.integral_add_adjacent_intervals hs1 hs2]
      have h1 : ∫ x in (0 : ℝ)..(2 / 3), Real.sin (g x) = 2 / 3 := by
        calc _ = ∫ _ in (0 : ℝ)..(2 / 3), (1 : ℝ) :=
              intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => by
                rw [Set.uIoc_of_le (by norm_num)] at hx; simp [g, hx.2, Real.sin_pi_div_two])
          _ = 2 / 3 := by simp
      have h2 : ∫ x in (2 / 3 : ℝ)..1, Real.sin (g x) = 0 := by
        calc _ = ∫ _ in (2 / 3 : ℝ)..1, (0 : ℝ) :=
              intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => by
                rw [Set.uIoc_of_le (by norm_num)] at hx; simp [g, not_le_of_gt hx.1, Real.sin_neg, Real.sin_pi])
          _ = 0 := by simp
      rw [h1, h2, add_zero]
  · -- Part 3: odd-frequency (half-period antiperiodic) invariance under sin and sinh
    intro L f hL hanti
    have hsin : ∀ x : ℝ, Real.sin (f (x + L / 2)) = -Real.sin (f x) := fun x => by
      rw [hanti x, Real.sin_neg]
    have hsinh : ∀ x : ℝ, Real.sinh (f (x + L / 2)) = -Real.sinh (f x) := fun x => by
      rw [hanti x, Real.sinh_neg]
    refine ⟨hsin, hsinh, ?_, ?_, ?_, ?_⟩
    · intro x; dsimp only
      rw [show x + L = (x + L / 2) + L / 2 by ring, hsin, hsin, neg_neg]
    · intro x; dsimp only
      rw [show x + L = (x + L / 2) + L / 2 by ring, hsinh, hsinh, neg_neg]
    · intro hi
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := L / 2) (c := L)
        (hi.mono_set (by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
          intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩))
        (hi.mono_set (by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
          intro x hx; exact ⟨by linarith [hx.1], hx.2⟩))
      have hshift : ∫ x in (L / 2)..L, Real.sin (f x) = -(∫ x in (0 : ℝ)..(L / 2), Real.sin (f x)) := by
        have hc := intervalIntegral.integral_comp_add_right (fun x => Real.sin (f x)) (L / 2)
          (a := (0 : ℝ)) (b := L / 2)
        rw [zero_add, add_halves] at hc
        rw [← hc]
        simp_rw [hsin]
        exact intervalIntegral.integral_neg
      linarith
    · intro hi
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := L / 2) (c := L)
        (hi.mono_set (by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
          intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩))
        (hi.mono_set (by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
          intro x hx; exact ⟨by linarith [hx.1], hx.2⟩))
      have hshift : ∫ x in (L / 2)..L, Real.sinh (f x) = -(∫ x in (0 : ℝ)..(L / 2), Real.sinh (f x)) := by
        have hc := intervalIntegral.integral_comp_add_right (fun x => Real.sinh (f x)) (L / 2)
          (a := (0 : ℝ)) (b := L / 2)
        rw [zero_add, add_halves] at hc
        rw [← hc]
        simp_rw [hsinh]
        exact intervalIntegral.integral_neg
      linarith
