-- Credit: @lastguru-net
import OMAStatements.S_mo_437251
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Sampling convolutional integral operators

On the uniform ball, approximate the normalized kernel direction by a bounded
Lipschitz map and cut it off at the sampling nodes. On a Hölder ball, use the
oscillation on each midpoint cell. On a C² ball, use the trapezoidal error bound
on two nested grids to control the composite midpoint rule.
-/

open MeasureTheory Set intervalIntegral Finset Metric Filter
open scoped NNReal Interval Topology ContDiff

namespace OMA.Quadrature437251

/-- Bound each cell error by its width times the Hölder oscillation. -/
private theorem holderMidpointError {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) {M : ℝ} (hM : 0 ≤ M)
    (hH : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, |g s - g u| ≤ M * Real.sqrt |s - u|)
    {N : ℕ} (hN : 0 < N) :
    |(∫ s in (0 : ℝ)..T, g s) - ∑ i : Fin N, (T / (N : ℝ)) * g (((i : ℝ) + 1/2) * (T / N))| ≤
      (T * M * Real.sqrt T) / Real.sqrt (N : ℝ) := by
  let h : ℝ := T / (N : ℝ)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := div_pos hT hN'
  have hend : (N : ℝ) * h = T := by dsimp [h]; field_simp
  have hp (k : ℕ) (hk : k ≤ N) : (k : ℝ) * h ∈ Icc 0 T := by
    refine ⟨by positivity, ?_⟩
    rw [← hend]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le
  have hint (k : ℕ) (hk : k < N) : IntervalIntegrable g volume (k * h) ((k + 1 : ℕ) * h) := by
    refine (hg.mono (Icc_subset_Icc (hp k hk.le).1 (hp (k + 1) hk).2)).intervalIntegrable_of_Icc ?_
    exact mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ k) hh.le
  have hsum : (∫ s in (0 : ℝ)..T, g s) =
      ∑ k ∈ range N, ∫ s in (k : ℝ) * h..((k + 1 : ℕ) : ℝ) * h, g s := by
    simpa [hend] using (sum_integral_adjacent_intervals
      (a := fun k : ℕ => (k : ℝ) * h) hint).symm
  change |(∫ s in (0 : ℝ)..T, g s) - ∑ i : Fin N, h * g (((i.val : ℝ) + 1/2) * h)| ≤ _
  rw [hsum, Fin.sum_univ_eq_sum_range (fun k : ℕ => h * g (((k : ℝ) + 1/2) * h)), ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ range N, |(∫ s in (k : ℝ) * h..((k + 1 : ℕ) : ℝ) * h, g s) -
      h * g (((k : ℝ) + 1/2) * h)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range N, h * (M * Real.sqrt h) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hwidth : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by push_cast; ring
      have hab : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by linarith
      let m := ((k : ℝ)+1/2)*h
      have hm₀ : (k : ℝ)*h ≤ m := by dsimp [m]; linarith
      have hm₁ : m ≤ ((k+1:ℕ):ℝ)*h := by dsimp [m]; push_cast; linarith
      have hm : m ∈ Icc 0 T := ⟨(hp k hk'.le).1.trans hm₀,hm₁.trans (hp (k+1) hk').2⟩
      have heq : h * g (((k : ℝ) + 1/2) * h) =
          ∫ _s in (k : ℝ) * h..((k + 1 : ℕ) : ℝ) * h, g (((k : ℝ) + 1/2) * h) := by
        rw [intervalIntegral.integral_const, hwidth, smul_eq_mul]
      rw [heq, ← integral_sub (hint k hk') intervalIntegrable_const, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * Real.sqrt h) ?_).trans_eq ?_
      · rw [uIoc_of_le hab]
        intro s hs
        have hs' : s ∈ Icc 0 T := ⟨(hp k hk'.le).1.trans hs.1.le, hs.2.trans (hp (k+1) hk').2⟩
        simp only [Real.norm_eq_abs]
        refine (hH s hs' m hm).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hM)
        apply abs_le.mpr
        exact ⟨by linarith [hs.1.le], by linarith [hs.2]⟩
      · rw [hwidth, abs_of_pos hh, mul_comm]
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, hend]
      dsimp [h]
      rw [Real.sqrt_div hT.le]
      ring

private theorem holderCont {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {s : Set ℝ}
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ M * Real.sqrt |x-y|) :
    ContinuousOn f s := by
  intro a ha
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let r := ε / (M + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r^2, by positivity, ?_⟩
  intro x hx hxa
  rw [Real.dist_eq] at hxa
  rw [dist_eq_norm]
  have hs : Real.sqrt |x-a| ≤ r := by
    rw [← Real.sqrt_sq hr.le]
    exact Real.sqrt_le_sqrt hxa.le
  calc
    _ ≤ M * Real.sqrt |x-a| := h x hx a ha
    _ ≤ M * r := mul_le_mul_of_nonneg_left hs hM
    _ < ε := by dsimp [r]; rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < M + 1)]; nlinarith

private theorem holderRule (T : ℝ) (n : ℕ) (κ : ℝ → EuclideanSpace ℝ (Fin n))
    (Lκ : NNReal) (M : ℝ) (hT : 0 < T) (hk : LipschitzOnWith Lκ κ (Icc 0 T)) (hM : 0 ≤ M) :
    ∃ (N : ℝ → ℕ) (t : ∀ ε : ℝ, Fin (N ε) → ℝ) (w : ∀ ε : ℝ, Fin (N ε) → ℝ) (C : ℝ),
      0 < C ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → (N ε : ℝ) ≤ C / ε ^ 2) ∧
      (∀ ε : ℝ, 0 < ε → (∀ m : Fin (N ε), t ε m ∈ Icc 0 T) ∧ Monotone (t ε) ∧
        ∀ f : ℝ → EuclideanSpace ℝ (Fin n),
          (∀ s ∈ Icc 0 T, ‖f s‖ ≤ 1) →
          (∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, ‖f s - f u‖ ≤ M * Real.sqrt |s - u|) →
          |(∫ s in (0 : ℝ)..T, inner ℝ (f s) (κ (T - s))) -
            ∑ m : Fin (N ε), w ε m * inner ℝ (f (t ε m)) (κ (T - t ε m))| < ε) := by
  obtain ⟨K₀,hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hk.continuousOn
  let K := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  let D := M * K + (Lκ : ℝ) * Real.sqrt T
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let A := T * D * Real.sqrt T
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let N (ε : ℝ) := ⌈((A + 1) / ε)^2⌉₊ + 1
  let t (ε : ℝ) (i : Fin (N ε)) := ((i.val : ℝ)+1/2) * (T / (N ε : ℝ))
  let w (ε : ℝ) (_ : Fin (N ε)) := T / (N ε : ℝ)
  have hN (ε : ℝ) : 0 < N ε := by dsimp [N]; omega
  refine ⟨N,t,w,(A + 1)^2 + 2, by positivity, ?_, ?_⟩
  · intro ε hε hε1
    have hb := Nat.ceil_lt_add_one (sq_nonneg ((A+1)/ε))
    have he : ε^2 ≤ 1 := by nlinarith
    apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    dsimp [N]
    push_cast
    have ht : ((A + 1) / ε)^2 * ε^2 = (A + 1)^2 := by rw [← mul_pow, div_mul_cancel₀ _ hε.ne']
    nlinarith [mul_lt_mul_of_pos_right hb (sq_pos_of_pos hε)]
  · intro ε hε
    have hNreal : (0 : ℝ) < N ε := by exact_mod_cast hN ε
    have hh : 0 ≤ T / (N ε : ℝ) := by positivity
    have hBounds (s : ℝ) (hs : s ∈ Icc 0 T) : T - s ∈ Icc 0 T := by
      exact ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    refine ⟨?_,?_,?_⟩
    · intro i
      refine ⟨by dsimp [t]; positivity, ?_⟩
      have hi : (i.val : ℝ)+1/2 ≤ N ε := by
        have hle : (i.val:ℝ)+1 ≤ N ε := by exact_mod_cast i.isLt
        linarith
      exact (mul_le_mul_of_nonneg_right hi hh).trans_eq (by field_simp)
    · intro i j hij
      dsimp [t]
      have hle : (i.val:ℝ) ≤ (j.val:ℝ) := by exact_mod_cast hij
      exact mul_le_mul_of_nonneg_right (by linarith) hh
    · intro f hf hfH
      let g (s : ℝ) := inner ℝ (f s) (κ (T-s))
      have hg : ContinuousOn g (Icc 0 T) := (holderCont hM hfH).inner
        (hk.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hBounds)
      have hHg : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, |g s - g u| ≤ D * Real.sqrt |s-u| := by
        intro s hs u hu
        have hsK : ‖κ (T-s)‖ ≤ K := (hK₀ _ (hBounds _ hs)).trans (le_max_left _ _)
        have hdist : ‖κ (T-s) - κ (T-u)‖ ≤ (Lκ : ℝ) * |s-u| := by
          have hk' := hk.dist_le_mul (T-s) (hBounds s hs) (T-u) (hBounds u hu)
          rwa [dist_eq_norm, Real.dist_eq, show T-s-(T-u) = -(s-u) by ring, abs_neg] at hk'
        have hle : |s-u| ≤ T := abs_le.mpr ⟨by linarith [hs.1,hu.2], by linarith [hs.2,hu.1]⟩
        have habs : |s-u| ≤ Real.sqrt T * Real.sqrt |s-u| := by
          calc
            _ = Real.sqrt |s-u| * Real.sqrt |s-u| := (Real.mul_self_sqrt (abs_nonneg _)).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)
        have he : g s - g u = inner ℝ (f s - f u) (κ (T-s)) + inner ℝ (f u) (κ (T-s) - κ (T-u)) := by
          dsimp [g]; rw [inner_sub_left, inner_sub_right]; ring
        rw [he]
        calc
          _ ≤ |inner ℝ (f s - f u) (κ (T-s))| + |inner ℝ (f u) (κ (T-s) - κ (T-u))| := abs_add_le _ _
          _ ≤ (M * Real.sqrt |s-u|) * K + 1 * ((Lκ : ℝ) * |s-u|) :=
            add_le_add ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul (hfH s hs u hu) hsK (norm_nonneg _) (by positivity)))
              ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul (hf u hu) hdist (norm_nonneg _) zero_le_one))
          _ ≤ D * Real.sqrt |s-u| := by
            dsimp [D]
            have hh := mul_le_mul_of_nonneg_left habs (show (0:ℝ) ≤ Lκ by positivity)
            nlinarith only [hh]
      have hL : (A+1)/ε ≤ Real.sqrt (N ε : ℝ) := by
        apply (Real.le_sqrt (by positivity) (by positivity)).2
        exact (Nat.le_ceil _).trans (by dsimp [N]; push_cast; linarith)
      have hsmall : A / Real.sqrt (N ε : ℝ) < ε := by
        apply (div_lt_iff₀ (Real.sqrt_pos.mpr hNreal)).mpr
        have hb := mul_le_mul_of_nonneg_left hL hε.le
        rw [← mul_div_assoc, mul_comm ε, mul_div_cancel_right₀ _ hε.ne'] at hb
        linarith
      exact (holderMidpointError hT hg hD hHg (hN ε)).trans_lt hsmall

set_option maxHeartbeats 1500000 in
private theorem smoothDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f by convert hf using 1; norm_num)).2.2

private theorem pairSum (F : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ range (2*N), F j) = ∑ j ∈ range N, (F (2*j) + F (2*j+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [show 2*(N+1) = 2*N+1+1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ]
      ring

/-- Each cell's midpoint rule is twice its two-panel trapezoid rule minus its one-panel rule. -/
private theorem midpointTrapezoid (g : ℝ → ℝ) (T : ℝ) {N : ℕ} (hN : 0 < N) :
    (∑ i : Fin N, (T/(N:ℝ)) * g (((i.val:ℝ)+1/2)*(T/(N:ℝ)))) =
      2 * trapezoidal_integral g (2*N) 0 T - trapezoidal_integral g N 0 T := by
  let h := T / (N:ℝ)
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hend : (N:ℝ) * h = T := by dsimp [h]; field_simp
  have hend' : ((2*N:ℕ):ℝ) * (h/2) = T := by push_cast; linear_combination hend
  have eq₁ : ∑ i ∈ range N, trapezoidal_integral g 1 ((i:ℝ)*h) (((i:ℝ)+1)*h) =
      trapezoidal_integral g N 0 T := by
    simpa [hend] using
      (sum_trapezoidal_integral_adjacent_intervals (f := g) (a := 0) (h := h) hN)
  have eq₂ : ∑ i ∈ range (2*N), trapezoidal_integral g 1 ((i:ℝ)*(h/2)) (((i:ℝ)+1)*(h/2)) =
      trapezoidal_integral g (2*N) 0 T := by
    simpa only [zero_add,hend'] using
      (sum_trapezoidal_integral_adjacent_intervals (f := g) (a := 0) (h := h/2) (by omega : 0 < 2*N))
  change (∑ i : Fin N, h * g (((i.val:ℝ)+1/2)*h)) = _
  rw [← eq₁, ← eq₂, pairSum, Fin.sum_univ_eq_sum_range (fun i : ℕ => h * g (((i:ℝ)+1/2)*h)),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [trapezoidal_integral_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [show (2*(i:ℝ))*(h/2) = (i:ℝ)*h by ring,
    show (2*(i:ℝ)+1)*(h/2) = ((i:ℝ)+1/2)*h by ring,
    show (2*(i:ℝ)+1+1)*(h/2) = ((i:ℝ)+1)*h by ring]
  ring

set_option maxHeartbeats 1800000 in
private theorem smoothRule (T : ℝ) (n : ℕ) (κ : ℝ → EuclideanSpace ℝ (Fin n))
    (M₁ M₂ : ℝ) (hT : 0 < T) (hk : ContDiff ℝ 2 κ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    ∃ (N : ℝ → ℕ) (t : ∀ ε : ℝ, Fin (N ε) → ℝ) (w : ∀ ε : ℝ, Fin (N ε) → ℝ) (C : ℝ),
      0 < C ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → (N ε : ℝ) ≤ C / Real.sqrt ε) ∧
      (∀ ε : ℝ, 0 < ε → (∀ m : Fin (N ε), t ε m ∈ Icc 0 T) ∧ Monotone (t ε) ∧
        ∀ f : ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ 2 f →
          (∀ s ∈ Icc 0 T, ‖f s‖ ≤ 1) →
          (∀ s ∈ Icc 0 T, ‖deriv f s‖ ≤ M₁) →
          (∀ s ∈ Icc 0 T, ‖deriv (deriv f) s‖ ≤ M₂) →
          |(∫ s in (0 : ℝ)..T, inner ℝ (f s) (κ (T-s))) -
            ∑ m : Fin (N ε), w ε m * inner ℝ (f (t ε m)) (κ (T-t ε m))| < ε) := by
  let k (s : ℝ) := κ (T-s)
  have hkc : ContDiff ℝ 2 k := hk.comp (contDiff_const.sub contDiff_id)
  have hkd := smoothDeriv hkc
  obtain ⟨K₀,hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hkc.continuous.continuousOn
  obtain ⟨K₁,hK₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hkd.continuous.continuousOn
  obtain ⟨K₂,hK₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
    (hkd.continuous_deriv le_rfl).continuousOn
  have hn₀ : 0 ≤ K₀ := (norm_nonneg _).trans (hK₀ 0 ⟨le_rfl,hT.le⟩)
  have hn₁ : 0 ≤ K₁ := (norm_nonneg _).trans (hK₁ 0 ⟨le_rfl,hT.le⟩)
  have hn₂ : 0 ≤ K₂ := (norm_nonneg _).trans (hK₂ 0 ⟨le_rfl,hT.le⟩)
  let J := K₂ + 2*M₁*K₁ + M₂*K₀
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let B := T^3*J/4
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let A := Real.sqrt (B+1)
  have hA : 0 < A := by dsimp [A]; positivity
  let N (ε : ℝ) := ⌈A / Real.sqrt ε⌉₊ + 1
  let t (ε : ℝ) (i : Fin (N ε)) := ((i.val : ℝ)+1/2) * (T/(N ε : ℝ))
  let w (ε : ℝ) (_ : Fin (N ε)) := T/(N ε : ℝ)
  have hN (ε : ℝ) : 0 < N ε := by dsimp [N]; omega
  refine ⟨N,t,w,A+2,by positivity,?_,?_⟩
  · intro ε hε hε1
    have hp := Real.sqrt_pos.mpr hε
    have hs : Real.sqrt ε ≤ 1 := by exact (Real.sqrt_le_sqrt hε1).trans_eq Real.sqrt_one
    have hc := Nat.ceil_lt_add_one (div_nonneg hA.le hp.le)
    apply (le_div_iff₀ hp).mpr
    dsimp [N]
    push_cast
    have he := mul_lt_mul_of_pos_right hc hp
    rw [add_mul, div_mul_cancel₀ _ hp.ne',one_mul] at he
    nlinarith
  · intro ε hε
    have hLr : (0 : ℝ) < N ε := by exact_mod_cast hN ε
    have hh : 0 ≤ T / (N ε : ℝ) := by positivity
    refine ⟨?_,?_,?_⟩
    · intro i
      refine ⟨by dsimp [t]; positivity,?_⟩
      have hi : (i.val : ℝ)+1/2 ≤ N ε := by
        have hle : (i.val:ℝ)+1 ≤ N ε := by exact_mod_cast i.isLt
        linarith
      exact (mul_le_mul_of_nonneg_right hi hh).trans_eq (by field_simp)
    · intro i j hij
      dsimp [t]
      have hle : (i.val:ℝ) ≤ (j.val:ℝ) := by exact_mod_cast hij
      exact mul_le_mul_of_nonneg_right (by linarith) hh
    · intro f hf hf₀ hf₁ hf₂
      let g (x : ℝ) := inner ℝ (f x) (k x)
      have hgc : ContDiff ℝ 2 g := hf.inner ℝ hkc
      have hfd := smoothDeriv hf
      have dg : deriv g = fun x => inner ℝ (f x) (deriv k x) + inner ℝ (deriv f x) (k x) := by
        funext x
        exact (((hf.differentiable (by decide) x).hasDerivAt).inner ℝ
          ((hkc.differentiable (by decide) x).hasDerivAt)).deriv
      have ddg (x : ℝ) : deriv (deriv g) x =
          (inner ℝ (f x) (deriv (deriv k) x) + inner ℝ (deriv f x) (deriv k x)) +
          (inner ℝ (deriv f x) (deriv k x) + inner ℝ (deriv (deriv f) x) (k x)) := by
        rw [dg]
        exact ((((hf.differentiable (by decide) x).hasDerivAt).inner ℝ
          ((hkd.differentiable (by decide) x).hasDerivAt)).fun_add
          (((hfd.differentiable (by decide) x).hasDerivAt).inner ℝ
          ((hkc.differentiable (by decide) x).hasDerivAt))).deriv
      have hb : ∀ x, |iteratedDerivWithin 2 g [[(0:ℝ),T]] x| ≤ J := by
        intro x
        rw [uIcc_of_le hT.le]
        by_cases hx : x ∈ Icc 0 T
        · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT) (by exact hgc.contDiffAt) hx]
          rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,ddg]
          have h₀ := (abs_real_inner_le_norm (f x) (deriv (deriv k) x)).trans
            (mul_le_mul (hf₀ x hx) (hK₂ x hx) (norm_nonneg _) zero_le_one)
          have h₁ := (abs_real_inner_le_norm (deriv f x) (deriv k x)).trans
            (mul_le_mul (hf₁ x hx) (hK₁ x hx) (norm_nonneg _) hM₁)
          have h₂ := (abs_real_inner_le_norm (deriv (deriv f) x) (k x)).trans
            (mul_le_mul (hf₂ x hx) (hK₀ x hx) (norm_nonneg _) hM₂)
          have ha := abs_add_le (inner ℝ (f x) (deriv (deriv k) x)) (inner ℝ (deriv f x) (deriv k x))
          have hb := abs_add_le (inner ℝ (deriv f x) (deriv k x)) (inner ℝ (deriv (deriv f) x) (k x))
          dsimp [J]
          exact (abs_add_le _ _).trans (by linarith)
        · rw [show (2:ℕ) = 1+1 by rfl, iteratedDerivWithin_succ,
              derivWithin_zero_of_notMem_closure (by rwa [closure_Icc]), abs_zero]
          exact hJ
      let E (m : ℕ) := trapezoidal_error g m 0 T
      have htrap (m : ℕ) (hm : 0 < m) : |E m| ≤ T^3*J/(12*(m:ℝ)^2) := by
        have ht := trapezoidal_error_le_of_c2 (a := 0) (b := T) (f := g) hgc.contDiffOn hb hm
        simpa [E, sub_zero, abs_of_pos hT] using ht
      have h₂ : 0 < 2*N ε := by have := hN ε; omega
      have he₂ : |E (2*N ε)| ≤ T^3*J/(12*(N ε:ℝ)^2) := (htrap _ h₂).trans (by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        push_cast
        nlinarith only [sq_nonneg (N ε : ℝ)])
      change |(∫ s in (0:ℝ)..T, g s) - ∑ i : Fin (N ε), w ε i * g (t ε i)| < ε
      rw [show (∑ i : Fin (N ε), w ε i * g (t ε i)) =
          2 * trapezoidal_integral g (2*N ε) 0 T - trapezoidal_integral g (N ε) 0 T
          from midpointTrapezoid g T (hN ε)]
      rw [show (∫ s in (0:ℝ)..T, g s) -
          (2 * trapezoidal_integral g (2*N ε) 0 T - trapezoidal_integral g (N ε) 0 T) =
          E (N ε) - 2*E (2*N ε) by dsimp [E, trapezoidal_error]; ring]
      have hb₃ : |E (N ε) - 2*E (2*N ε)| ≤ T^3*J/(4*(N ε:ℝ)^2) := by
        calc
          _ ≤ |E (N ε)| + 2*|E (2*N ε)| := by
            simpa only [← sub_eq_add_neg, abs_neg, abs_mul, show |(2:ℝ)| = 2 by norm_num] using
              abs_add_le (E (N ε)) (-(2*E (2*N ε)))
          _ ≤ T^3*J/(12*(N ε:ℝ)^2) + 2*(T^3*J/(12*(N ε:ℝ)^2)) :=
            add_le_add (htrap _ (hN ε)) (mul_le_mul_of_nonneg_left he₂ (by norm_num))
          _ = _ := by ring
      apply hb₃.trans_lt
      have he := Real.sqrt_pos.mpr hε
      have hLa : A/Real.sqrt ε ≤ (N ε : ℝ) := by
        apply (Nat.le_ceil _).trans
        push_cast [N]
        linarith
      have hAA : A ≤ (N ε : ℝ) * Real.sqrt ε := (div_le_iff₀ he).mp hLa
      have hsq := pow_le_pow_left₀ hA.le hAA 2
      rw [mul_pow,Real.sq_sqrt hε.le] at hsq
      dsimp [A] at hsq
      rw [Real.sq_sqrt (by positivity : 0 ≤ B+1)] at hsq
      apply (div_lt_iff₀ (by positivity : 0 < 4*(N ε : ℝ)^2)).mpr
      dsimp [B] at hsq
      nlinarith only [hsq]


/-- Approximate on the compact interval, retaining the unit bound and global Lipschitzness. -/
private theorem clipApprox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    (hg₁ : ∀ s ∈ Icc 0 T, ‖g s‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℝ → E, (∃ L, LipschitzWith L p) ∧ (∀ s, ‖p s‖ ≤ 1) ∧
      ∀ s ∈ Icc 0 T, ‖p s - g s‖ ≤ 2*δ := by
  let c (s : ℝ) := max 0 (min T s)
  have hc : LipschitzWith 1 c := by
    simpa [c] using (LipschitzWith.const (α := ℝ) (0:ℝ)).max
      ((LipschitzWith.const (α := ℝ) T).min (LipschitzWith.id (α := ℝ)))
  have hcI (s : ℝ) : c s ∈ Icc 0 T := ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hcE (s : ℝ) (hs : s ∈ Icc 0 T) : c s = s := by
    dsimp [c]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hgU : UniformContinuous (g ∘ c) :=
    uniformContinuousOn_univ.mp ((isCompact_Icc.uniformContinuousOn_of_continuous hg).comp
      (uniformContinuousOn_univ.mpr hc.uniformContinuous) (fun x _ => hcI x))
  obtain ⟨b, hb, hd⟩ := hgU.exists_contDiff_dist_le hδ
  have hbD := hb.differentiable (by decide)
  have hbC : ContinuousOn (deriv b) (Icc 0 T) := (hb.continuous_deriv (by decide)).continuousOn
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hbC
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, hT.le⟩)
  have hbL : LipschitzOnWith K.toNNReal b (Icc 0 T) := by
    apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_deriv_le (fun x _ => hbD x)
    intro x hx
    change ((‖deriv b x‖₊ : NNReal) : ℝ) ≤ (K.toNNReal : ℝ)
    simpa [Real.toNNReal_of_nonneg hK₀] using hK x hx
  have hbc : LipschitzWith K.toNNReal (b ∘ c) := by
    simpa using lipschitzOnWith_univ.mp (hbL.comp (hc.lipschitzOnWith (s := univ))
      (fun x _ => hcI x))
  let a := (1+δ)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hδa : a * (1+δ) = 1 := by dsimp [a]; field_simp
  have ha₁ : a ≤ 1 := by dsimp [a]; exact inv_le_one_of_one_le₀ (by linarith)
  have ha₂ : 1-a ≤ δ := by nlinarith only [hδa, mul_le_mul_of_nonneg_right ha₁ hδ.le]
  let p (x : ℝ) := a • b (c x)
  have hbn (s : ℝ) : ‖b (c s)‖ ≤ 1+δ := by
    have e := (hd (c s)).le
    rw [dist_eq_norm] at e
    simpa [Function.comp_def,hcE _ (hcI s)] using
      (calc
        ‖b (c s)‖ = ‖(b (c s) - g (c (c s))) + g (c (c s))‖ := by rw [sub_add_cancel]
        _ ≤ ‖b (c s) - g (c (c s))‖ + ‖g (c (c s))‖ := norm_add_le _ _
        _ ≤ δ + 1 := add_le_add e (hg₁ _ (hcI _))
        _ = 1+δ := add_comm _ _)
  have hpL : LipschitzWith (a.toNNReal * K.toNNReal) p := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [dist_eq_norm, show p x - p y = a • (b (c x) - b (c y)) by simp [p,smul_sub],
      norm_smul, Real.norm_eq_abs, abs_of_pos ha, NNReal.coe_mul,
      Real.toNNReal_of_nonneg ha.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm, Function.comp_def] using hbc.dist_le_mul x y) ha.le
  refine ⟨p, ⟨_, hpL⟩, ?_, ?_⟩
  · intro s
    rw [show p s = a • b (c s) by rfl, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (hbn s) ha.le).trans_eq hδa
  · intro s hs
    have hdist : ‖b (c s) - g s‖ ≤ δ := by
      simpa [dist_eq_norm,Function.comp_def,hcE s hs] using (hd s).le
    calc
      ‖p s - g s‖ =
          ‖a • (b (c s) - g s) + (a-1) • g s‖ := by
            congr 1
            simp only [p, smul_sub, sub_smul, one_smul]
            abel
      _ ≤ a * ‖b (c s)-g s‖ + (1-a) * ‖g s‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        simp [norm_smul, Real.norm_eq_abs, abs_of_pos ha, abs_of_nonpos (sub_nonpos.mpr ha₁), neg_sub]
      _ ≤ 2*δ := by
        have h1 := mul_le_mul ha₁ hdist (norm_nonneg _) zero_le_one
        have h2 := mul_le_mul ha₂ (hg₁ s hs) (norm_nonneg _) hδ.le
        linarith

/-- The unit Lipschitz functions approximate the integral of the kernel norm. -/
private theorem nearIntegral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 < T) {k : ℝ → E}
    (hk : ContinuousOn k (Icc 0 T)) {η : ℝ} (hη : 0 < η) :
    ∃ p : ℝ → E, (∃ L, LipschitzWith L p) ∧ (∀ s, ‖p s‖ ≤ 1) ∧
      (∫ s in (0:ℝ)..T, ‖k s‖) - η/2 ≤ ∫ s in (0:ℝ)..T, inner ℝ (p s) (k s) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hk
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, hT.le⟩)
  let δ := η / (8*(T+1)*(K+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let g (s : ℝ) := (δ+‖k s‖)⁻¹ • k s
  have hd (s : ℝ) : 0 < δ+‖k s‖ := by positivity
  have hg : ContinuousOn g (Icc 0 T) :=
    ((continuousOn_const.add hk.norm).inv₀ (fun s _ => (hd s).ne')).smul hk
  have hg₁ (s : ℝ) (_ : s ∈ Icc 0 T) : ‖g s‖ ≤ 1 := by
    rw [show g s = (δ+‖k s‖)⁻¹ • k s by rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hd s)), inv_mul_eq_div]
    exact (div_le_one (hd s)).mpr (by linarith)
  obtain ⟨p, ⟨L, hL⟩, hp, hpg⟩ := clipApprox hT hg hg₁ hδ
  refine ⟨p, ⟨L, hL⟩, hp, ?_⟩
  let v (s : ℝ) := ‖k s‖ - inner ℝ (p s) (k s)
  have he (s : ℝ) (hs : s ∈ Icc 0 T) : ‖v s‖ ≤ δ*(1+2*K) := by
    have hgE : ‖k s‖ - inner ℝ (g s) (k s) = δ*‖k s‖/(δ+‖k s‖) := by
      dsimp [g]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [(hd s).ne']
      ring
    have hgd : |‖k s‖ - inner ℝ (g s) (k s)| ≤ δ := by
      rw [hgE,abs_of_nonneg (by positivity)]
      apply (div_le_iff₀ (hd s)).mpr
      nlinarith only [sq_nonneg δ]
    have hed : |inner ℝ (g s) (k s) - inner ℝ (p s) (k s)| ≤ 2*δ*K := by
      rw [← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (by rw [norm_sub_rev]; exact hpg s hs) (hK s hs)
          (norm_nonneg _) (by positivity))
    rw [Real.norm_eq_abs, show v s =
      (‖k s‖ - inner ℝ (g s) (k s)) + (inner ℝ (g s) (k s) - inner ℝ (p s) (k s)) by dsimp [v]; ring]
    exact (abs_add_le _ _).trans ((add_le_add hgd hed).trans_eq (by ring))
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := T) (E := ℝ) (f := v) (C := δ*(1+2*K)) (by
        rw [uIoc_of_le hT.le]
        intro x hx
        exact he x ⟨hx.1.le, hx.2⟩)
  rw [sub_zero, abs_of_pos hT] at hi
  have hsmall : δ*(1+2*K)*T ≤ η/2 := by
    have hh : 0 < 8*(T+1)*(K+1) := by positivity
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_le_iff₀ hh).mpr
    have he : (1+2*K)*T ≤ (8*(T+1)*(K+1))/2 := by
      nlinarith only [hT.le,hK₀,mul_nonneg hT.le hK₀]
    nlinarith only [mul_le_mul_of_nonneg_left he hη.le]
  have hv : (∫ s in (0:ℝ)..T, v s) =
      (∫ s in (0:ℝ)..T, ‖k s‖) - ∫ s in (0:ℝ)..T, inner ℝ (p s) (k s) :=
    intervalIntegral.integral_sub (hk.norm.intervalIntegrable_of_Icc hT.le)
      ((hL.continuous.continuousOn.inner hk).intervalIntegrable_of_Icc hT.le)
  have hh := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hi).trans hsmall)
  rw [hv] at hh
  linarith

private theorem boundedSmulLip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → ℝ} {p : ℝ → E} {Q P : NNReal} (ha : LipschitzWith Q a)
    (hp : LipschitzWith P p) (ha₁ : ∀ s, |a s| ≤ 1) (hp₁ : ∀ s, ‖p s‖ ≤ 1) :
    LipschitzWith (P+Q) (fun s => a s • p s) := by
  refine lipschitzWith_iff_dist_le_mul.mpr ?_
  intro s u
  rw [dist_eq_norm, show a s • p s - a u • p u =
    a s • (p s-p u) + (a s-a u) • p u by simp only [smul_sub,sub_smul]; abel]
  calc
    _ ≤ |a s| * ‖p s-p u‖ + |a s-a u| * ‖p u‖ :=
      (norm_add_le _ _).trans_eq (by simp [norm_smul,Real.norm_eq_abs])
    _ ≤ 1 * ((P:ℝ)*dist s u) + ((Q:ℝ)*dist s u) * 1 := by
      exact add_le_add
        (mul_le_mul (ha₁ s) (by simpa [dist_eq_norm] using hp.dist_le_mul s u) (norm_nonneg _) zero_le_one)
        (mul_le_mul (by simpa only [Real.dist_eq] using ha.dist_le_mul s u) (hp₁ u)
          (norm_nonneg _) (by positivity))
    _ = _ := by push_cast; ring

/-- A finite collection of point evaluations cannot see the approximating integral. -/
private theorem lowerRule (T : ℝ) (n : ℕ) (κ : ℝ → EuclideanSpace ℝ (Fin n))
    (hT : 0 < T) (hκ : ContinuousOn κ (Icc 0 T))
    (h₀ : ∃ t₀ ∈ Icc 0 T, κ (T-t₀) ≠ 0) :
    0 < ∫ s in (0:ℝ)..T, ‖κ (T-s)‖ ∧
    ∀ (N : ℕ) (t : Fin N → ℝ) (w : Fin N → ℝ), (∀ m, t m ∈ Icc 0 T) →
      ∀ η : ℝ, 0 < η →
        ∃ f : ℝ → EuclideanSpace ℝ (Fin n),
          (∃ L : NNReal, LipschitzWith L f) ∧
          (∃ H : ℝ, 0 ≤ H ∧ ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T,
            ‖f s - f u‖ ≤ H * Real.sqrt |s-u|) ∧
          (∀ s ∈ Icc 0 T, ‖f s‖ ≤ 1) ∧
          (∀ m, f (t m) = 0) ∧
          (∫ s in (0:ℝ)..T, ‖κ (T-s)‖) - η ≤
            |(∫ s in (0:ℝ)..T, inner ℝ (f s) (κ (T-s))) -
              ∑ m : Fin N, w m * inner ℝ (f (t m)) (κ (T-t m))| := by
  let k (s : ℝ) := κ (T-s)
  have hk : ContinuousOn k (Icc 0 T) :=
    hκ.comp ((continuous_const.sub continuous_id).continuousOn)
      (fun s hs => ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩)
  constructor
  · obtain ⟨s, hs, hne⟩ := h₀
    exact intervalIntegral.integral_pos hT hk.norm (fun _ _ => norm_nonneg _)
      ⟨s, hs, norm_pos_iff.mpr hne⟩
  · intro N t w _ η hη
    obtain ⟨p, ⟨P,hP⟩, hp, hnear⟩ := nearIntegral hT hk hη
    -- The extra point makes the distance set nonempty, even when there are no nodes.
    let S : Set ℝ := insert (T+1) (Set.range t)
    have hS : S.Finite := (Set.finite_range t).insert _
    have hSne : S.Nonempty := ⟨T+1, Set.mem_insert _ _⟩
    let a (q : ℕ) (s : ℝ) := min 1 ((q:ℝ)*Metric.infDist s S)
    have ha₀ (q : ℕ) (s : ℝ) : 0 ≤ a q s := by
      exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)
    have ha₁ (q : ℕ) (s : ℝ) : |a q s| ≤ 1 := by
      rw [abs_of_nonneg (ha₀ q s)]
      exact min_le_left _ _
    have haL (q : ℕ) : LipschitzWith (q : NNReal) (a q) := by
      have hmul : LipschitzWith (q : NNReal) (fun s : ℝ => (q:ℝ)*Metric.infDist s S) := by
        refine lipschitzWith_iff_dist_le_mul.mpr ?_
        intro s u
        rw [NNReal.coe_natCast, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using
            (Metric.lipschitz_infDist_pt S).dist_le_mul s u) (Nat.cast_nonneg q)
      simpa [a] using (LipschitzWith.const (α := ℝ) (1:ℝ)).min hmul
    let f (q : ℕ) (s : ℝ) := a q s • p s
    have hLip (q : ℕ) : LipschitzWith (P+(q:NNReal)) (f q) :=
      boundedSmulLip (haL q) hP (ha₁ q) hp
    have hf₁ (q : ℕ) (s : ℝ) : ‖f q s‖ ≤ 1 := by
      rw [show f q s = a q s • p s by rfl,norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul (ha₁ q s) (hp s) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hlim : Tendsto (fun q : ℕ => ∫ s in (0:ℝ)..T, inner ℝ (f q s) (k s)) atTop
        (𝓝 (∫ s in (0:ℝ)..T, inner ℝ (p s) (k s))) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun s => ‖k s‖)
      · refine Filter.Eventually.of_forall (fun q => ?_)
        rw [uIoc_of_le hT.le]
        exact ((hLip q).continuous.continuousOn.inner hk).intervalIntegrable_of_Icc hT.le
          |>.aestronglyMeasurable
      · exact Filter.Eventually.of_forall (fun q => Filter.Eventually.of_forall (fun s _ => by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (by simpa using mul_le_mul_of_nonneg_right (hf₁ q s) (norm_nonneg (k s)))))
      · exact hk.norm.intervalIntegrable_of_Icc hT.le
      · have hnot : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ S := ae_iff.mpr (by simpa using hS.measure_zero volume)
        filter_upwards [hnot] with s hs _
        have hd : 0 < Metric.infDist s S := (hS.isClosed.notMem_iff_infDist_pos hSne).mp hs
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop ⌈1 / Metric.infDist s S⌉₊] with q hq
        have hq' := (Nat.le_ceil (1 / Metric.infDist s S)).trans (show (⌈1 / Metric.infDist s S⌉₊ : ℝ) ≤ q by exact_mod_cast hq)
        have hq₁ := (div_le_iff₀ hd).mp hq'
        simp [f,a,min_eq_left hq₁]
    have hh : (∫ s in (0:ℝ)..T, ‖k s‖) - η < ∫ s in (0:ℝ)..T, inner ℝ (p s) (k s) :=
      lt_of_lt_of_le (by linarith) hnear
    obtain ⟨q,hq⟩ := (hlim.eventually_const_lt hh).exists
    let L := P+(q:NNReal)
    refine ⟨f q, ⟨L,hLip q⟩, ⟨(L:ℝ)*Real.sqrt T, by positivity, ?_⟩,
      (fun s _ => hf₁ q s), ?_, ?_⟩
    · intro s hs u hu
      have hsu : |s-u| ≤ T := abs_le.mpr ⟨by linarith [hs.1,hu.2], by linarith [hs.2,hu.1]⟩
      have hb : |s-u| ≤ Real.sqrt T * Real.sqrt |s-u| :=
        (Real.mul_self_sqrt (abs_nonneg (s-u))).symm.trans_le
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsu) (Real.sqrt_nonneg _))
      have hL := (hLip q).dist_le_mul s u
      rw [dist_eq_norm, Real.dist_eq] at hL
      exact hL.trans ((mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ L by positivity)).trans_eq (by ring))
    · intro m
      have hm : t m ∈ S := Set.mem_insert_of_mem _ (Set.mem_range_self m)
      simp [f,a,Metric.infDist_zero_of_mem hm]
    · have hzero : (∑ m : Fin N, w m * inner ℝ (f q (t m)) (κ (T-t m))) = 0 := by
        apply Finset.sum_eq_zero
        intro m _
        have hm : t m ∈ S := Set.mem_insert_of_mem _ (Set.mem_range_self m)
        simp [f,a,Metric.infDist_zero_of_mem hm]
      rw [hzero,sub_zero]
      exact hq.le.trans (le_abs_self _)

end OMA.Quadrature437251

theorem OMA.solution : type_of% @OMA.S_mo_437251.main :=
  ⟨OMA.Quadrature437251.lowerRule, OMA.Quadrature437251.holderRule,
    OMA.Quadrature437251.smoothRule⟩
