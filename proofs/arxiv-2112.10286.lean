import OMAStatements.S_arxiv_2112_10286
import Mathlib

namespace OMA_H_S
open MeasureTheory

lemma meas_bd (f : ℝ → ℝ) (a L C : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hb : ∀ θ, |f θ| ≤ C) (hz : ∀ θ, f θ ≠ 0 → a ≤ θ^2 ∧ θ^2 ≤ a + L) :
    |∫ θ, f θ| ≤ C * (2 * Real.sqrt L) := by
  set u := Real.sqrt (max a 0) with hu
  set v := Real.sqrt (a+L) with hv
  let g : ℝ → ℝ := fun θ => (Set.Icc u v).indicator (fun _ => C) θ + (Set.Icc (-v) (-u)).indicator (fun _ => C) θ
  have hi : ∀ x y : ℝ, Integrable ((Set.Icc x y).indicator (fun _ => C)) := fun x y =>
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hg : Integrable g := (hi _ _).add (hi _ _)
  have h1 : ‖∫ θ, f θ‖ ≤ ∫ θ, g θ := by
    refine norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun θ => ?_)
    have n1 : ∀ x y : ℝ, 0 ≤ (Set.Icc x y).indicator (fun _ => C) θ := fun x y =>
      Set.indicator_nonneg (fun _ _ => hC) θ
    by_cases h : f θ = 0
    · rw [h, norm_zero]; exact add_nonneg (n1 _ _) (n1 _ _)
    obtain ⟨h2, h3⟩ := hz θ h
    have e1 : u ≤ |θ| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (max_le h2 (sq_nonneg _))
    have e2 : |θ| ≤ v := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h3
    rcases le_total 0 θ with ht | ht
    · rw [abs_of_nonneg ht] at e1 e2
      have : (Set.Icc u v).indicator (fun _ => C) θ = C := Set.indicator_of_mem (show θ ∈ Set.Icc u v from ⟨e1, e2⟩) _
      have := n1 (-v) (-u)
      show |f θ| ≤ _ + _
      linarith [hb θ]
    · rw [abs_of_nonpos ht] at e1 e2
      have : (Set.Icc (-v) (-u)).indicator (fun _ => C) θ = C :=
        Set.indicator_of_mem (show θ ∈ Set.Icc (-v) (-u) from ⟨by linarith, by linarith⟩) _
      have := n1 u v
      show |f θ| ≤ _ + _
      linarith [hb θ]
  have h4 : v - u ≤ Real.sqrt L := by
    have : v ≤ u + Real.sqrt L := by
      rw [hv, Real.sqrt_le_left (by positivity)]
      have a1 : u^2 = max a 0 := Real.sq_sqrt (le_max_right _ _)
      have a2 := Real.sq_sqrt hL
      nlinarith [le_max_left a 0, mul_nonneg (Real.sqrt_nonneg (max a 0)) (Real.sqrt_nonneg L)]
    linarith
  have h5 : ∀ x y : ℝ, y - x ≤ Real.sqrt L → ∫ θ, (Set.Icc x y).indicator (fun _ => C) θ ≤ C * Real.sqrt L := by
    intro x y h
    rw [integral_indicator_const C measurableSet_Icc, Real.volume_real_Icc, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (max_le h (Real.sqrt_nonneg _)) hC
  have h6 : ∫ θ, g θ ≤ C * (2 * Real.sqrt L) := by
    rw [integral_add (hi _ _) (hi _ _)]
    have := h5 u v h4
    have := h5 (-v) (-u) (by linarith)
    linarith
  exact le_trans h1 h6

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10286.main := by
  intro K H0 w A0 R0 M LH γ B Mw Lw CK c1 c2 μ δ hR hM hLH hγ hγ1 hB hMw hLw hCK hc1 hc2 hμ hμ1 hδ hδ1 hH hHb hHh hw hwb hwl hK hKh
  have wc : Continuous w := by
    have : LipschitzWith Lw.toNNReal w := LipschitzWith.of_dist_le_mul (fun x y => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hLw]; exact hwl x y)
    exact this.continuous
  let F : ℝ → ℝ → ℝ → ℝ := fun α s θ => ∫ t in (0:ℝ)..H0 (α+θ), w (s - (R0/2)*θ^2 - t)
  let a : ℝ → ℝ := fun s => 2*(s - B - M - 1)/R0
  let L : ℝ := 4*(B+M+1)/R0
  have hL : 0 ≤ L := by positivity
  have supp : ∀ (s s' h θ : ℝ), |s' - s| ≤ 1 → |h| ≤ M →
      (∫ t in (0:ℝ)..h, w (s' - (R0/2)*θ^2 - t)) ≠ 0 → a s ≤ θ^2 ∧ θ^2 ≤ a s + L := by
    intro s s' h θ hs hh hne
    have : ∃ t, |t| ≤ M ∧ |s' - (R0/2)*θ^2 - t| ≤ B := by
      by_contra hc
      apply hne
      apply intervalIntegral.integral_zero_ae
      refine Filter.Eventually.of_forall fun t ht => hw _ ?_
      have htM : |t| ≤ M := by
        have := Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc ht)
        simp only [sub_zero] at this
        exact this.trans hh
      by_contra h2
      exact hc ⟨t, htM, not_lt.1 h2⟩
    obtain ⟨t, t1, t2⟩ := this
    rw [abs_le] at t1 t2 hs
    have e : a s + L = 2*(s + B + M + 1)/R0 := by simp only [a, L]; ring
    constructor
    · simp only [a]; rw [div_le_iff₀ hR]; nlinarith
    · rw [e, le_div_iff₀ hR]; nlinarith
  have Fc : ∀ α s, Continuous (F α s) := by
    intro α s
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    · have : Continuous (fun p : ℝ × ℝ => w (s - (R0/2)*p.1^2 - p.2)) := wc.comp (by fun_prop)
      exact this
    · exact hH.comp (by fun_prop)
  have Fi : ∀ α s, MeasureTheory.Integrable (F α s) := by
    intro α s
    refine (Fc α s).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_Icc (a := -(Real.sqrt (a s + L))) (b := Real.sqrt (a s + L))) ?_
    intro θ hθ
    by_contra hne
    have := (supp s s _ θ (by simp) (hHb _) hne).2
    have := Real.abs_le_sqrt this
    exact hθ (abs_le.1 this)
  have inner : ∀ s h θ : ℝ, |∫ t in (0:ℝ)..h, w (s - (R0/2)*θ^2 - t)| ≤ Mw * |h| := by
    intro s h θ
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := Mw)
      (f := fun t => w (s - (R0/2)*θ^2 - t)) (fun t _ => hwb _)
    simpa using this
  have iw : ∀ s θ x y : ℝ, IntervalIntegrable (fun t => w (s - (R0/2)*θ^2 - t)) MeasureTheory.volume x y :=
    fun s θ x y => (wc.comp (by fun_prop)).intervalIntegrable _ _
  set W := 2 * Real.sqrt L with hW
  have hW0 : 0 ≤ W := by positivity
  let G := OMA.S_arxiv_2112_10286.gL A0 R0 H0 w
  have Geq : ∀ α s, G α s = A0 * ∫ θ, F α s θ := fun _ _ => rfl
  let G0 := |A0| * ((Mw * M) * W)
  have Gb : ∀ α s, |G α s| ≤ G0 := by
    intro α s
    rw [Geq, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine OMA_H_S.meas_bd _ (a s) L _ hL (by positivity) (fun θ => ?_) (fun θ h => supp s s _ θ (by simp) (hHb _) h)
    exact (inner _ _ _).trans (mul_le_mul_of_nonneg_left (hHb _) hMw)
  have Gd : ∀ α α' s s' X : ℝ, |s' - s| ≤ 1 → 0 ≤ X →
      (∀ θ, |F α' s' θ - F α s θ| ≤ X) → |G α' s' - G α s| ≤ |A0| * (X * (W + W)) := by
    intro α α' s s' X hs hX hb
    rw [Geq, Geq, ← mul_sub, abs_mul, ← MeasureTheory.integral_sub (Fi _ _) (Fi _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hs' : |s - s'| ≤ 1 := by rwa [abs_sub_comm]
    -- split by supports
    let I1 : ℝ → ℝ := fun θ => if a s ≤ θ^2 ∧ θ^2 ≤ a s + L then F α' s' θ - F α s θ else 0
    have e : (fun θ => F α' s' θ - F α s θ) = I1 := by
      funext θ
      simp only [I1]
      split_ifs with h
      · rfl
      have z1 : F α' s' θ = 0 := by
        by_contra hne
        exact h (supp s s' _ θ hs (hHb _) hne)
      have z2 : F α s θ = 0 := by
        by_contra hne
        exact h (supp s s _ θ (by simp) (hHb _) hne)
      rw [z1, z2, sub_zero]
    rw [e]
    have := OMA_H_S.meas_bd I1 (a s) L X hL hX (fun θ => by
      simp only [I1]; split_ifs
      · exact hb θ
      · simpa using hX) (fun θ h => by
      simp only [I1] at h
      split_ifs at h with h'
      · exact h'
      · exact absurd rfl h)
    refine this.trans ?_
    rw [← hW]
    exact mul_le_mul_of_nonneg_left (by linarith) hX
  -- series
  let e : ℝ → ℤ → ℝ := fun p j => 1/(1+(p - j)^2)
  have s0 : Summable (fun j : ℤ => 1/(1+(j:ℝ)^2)) := by
    have h2 : Summable (fun j : ℤ => 1/(j:ℝ)^2) := Real.summable_one_div_int_pow.2 one_lt_two
    have h3 : Summable (fun j : ℤ => if j = 0 then (1:ℝ) else 0) := (hasSum_ite_eq 0 1).summable
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (h2.add h3)
    by_cases hj : j = 0
    · subst hj; simp
    rw [if_neg hj, add_zero]
    have : (j:ℝ) ≠ 0 := Int.cast_ne_zero.2 hj
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  let S0 := ∑' j : ℤ, 3 * (1/(1+(j:ℝ)^2))
  have es : ∀ p, Summable (e p) ∧ ∑' j, e p j ≤ S0 := by
    intro p
    let n := ⌊p⌋
    have hb : ∀ j : ℤ, e p (j + n) ≤ 3 * (1/(1+(j:ℝ)^2)) := by
      intro j
      have r0 : 0 ≤ p - n := by have := Int.floor_le p; simp only [n]; linarith
      have r1 : p - n ≤ 1 := by have := Int.lt_floor_add_one p; simp only [n]; linarith
      simp only [e]
      have : p - ((j+n : ℤ):ℝ) = (p - n) - j := by push_cast; ring
      rw [this, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((j:ℝ) - 2*(p-n))]
    have s1 : Summable (fun j => e p (j+n)) :=
      Summable.of_nonneg_of_le (fun j => by simp only [e]; positivity) hb (s0.mul_left 3)
    have s2 : Summable (e p) := (Equiv.addRight n).summable_iff.1 s1
    refine ⟨s2, ?_⟩
    rw [← (Equiv.addRight n).tsum_eq (e p)]
    exact s1.tsum_le_tsum hb (s0.mul_left 3)
  have S00 : 0 ≤ S0 := tsum_nonneg (fun j => by positivity)
  have bound : ∀ (f : ℤ → ℝ) (p D : ℝ), 0 ≤ D → (∀ j, |f j| ≤ D * e p j) → Summable f ∧ |∑' j, f j| ≤ D * S0 := by
    intro f p D hD h
    have s1 := (es p).1.mul_left D
    have s2 : Summable (fun j => |f j|) := Summable.of_nonneg_of_le (fun j => abs_nonneg _) h s1
    refine ⟨s2.of_abs, ?_⟩
    have t1 : ‖∑' j, f j‖ ≤ ∑' j, ‖f j‖ := norm_tsum_le_tsum_norm s2
    have t2 := s2.tsum_le_tsum h s1
    rw [tsum_mul_left] at t2
    exact t1.trans (t2.trans (mul_le_mul_of_nonneg_left (es p).2 hD))
  have G00 : 0 ≤ G0 := by positivity
  have Kb : ∀ (p : ℝ) (j : ℤ), |K (p - j)| ≤ CK * e p j := by
    intro p j; simp only [e]; rw [mul_one_div]; exact hK _
  have summ : ∀ α p q, Summable (fun j : ℤ => K (p - j) * G α (j - q)) := by
    intro α p q
    refine (bound _ p (CK * G0) (by positivity) (fun j => ?_)).1
    rw [abs_mul]
    have := mul_le_mul (Kb p j) (Gb α (j-q)) (abs_nonneg _) (by simp only [e]; positivity)
    linarith
  let P := OMA.S_arxiv_2112_10286.psiL K A0 R0 H0 w
  have Peq : ∀ α p q, P α p q = ∑' j : ℤ, K (p - j) * G α (j - q) := fun _ _ _ => rfl
  let X1 := |A0| * ((Mw * LH) * (W+W))
  let X2 := c1 * (1 + c2^2)
  let X3 := |A0| * ((Lw * M) * (W+W))
  refine ⟨CK * X1 * S0, X2 * G0 * S0, CK * X3 * S0, by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro α p q d hd
    show |P (α+d) p q - P α p q| ≤ _
    rw [Peq, Peq, ← (summ _ _ _).tsum_sub (summ _ _ _)]
    have hg : ∀ s, |G (α+d) s - G α s| ≤ X1 * |d|^γ := by
      intro s
      have := Gd α (α+d) s s (Mw * (LH * |d|^γ)) (by simp) (by positivity) (fun θ => by
        simp only [F]
        rw [intervalIntegral.integral_interval_sub_left (iw _ _ _ _) (iw _ _ _ _)]
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := H0 (α+θ)) (b := H0 (α+d+θ)) (C := Mw)
          (f := fun t => w (s - (R0/2)*θ^2 - t)) (fun t _ => hwb _)
        refine le_trans this (mul_le_mul_of_nonneg_left ?_ hMw)
        have e1 : α + d + θ = α + θ + d := by ring
        rw [e1]; exact hHh _ _)
      refine this.trans (le_of_eq ?_)
      simp only [X1]; ring
    have := (bound (fun j : ℤ => K (p - j) * G (α+d) (j - q) - K (p - j) * G α (j - q)) p (CK * (X1 * |d|^γ)) (by positivity) (fun j => by
      rw [← mul_sub, abs_mul]
      have := mul_le_mul (Kb p j) (hg (j-q)) (abs_nonneg _) (by simp only [e]; positivity)
      refine this.trans (le_of_eq ?_); ring)).2
    refine this.trans (le_of_eq ?_); ring
  · intro α p q d hd
    show |P α (p+d) q - P α p q| ≤ _
    rw [Peq, Peq, ← (summ _ _ _).tsum_sub (summ _ _ _)]
    have hd1 : |d| ≤ 1 := hd.trans hδ1
    have hdμ : |d| ≤ |d|^μ := by
      have := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg d) hd1 hμ.le hμ1.le
      simpa using this
    have hk : ∀ j : ℤ, |K (p+d - j) - K (p - j)| ≤ X2 * |d|^μ * e p j := by
      intro j
      have e1 : p + d - (j:ℝ) = (p - j) + d := by ring
      rw [e1]
      refine (hKh (p-j) d hd).trans ?_
      simp only [e, X2]
      have h0 : 0 ≤ |d|^μ := by positivity
      rw [mul_one_div]
      split_ifs with h
      · apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul _ hdμ (abs_nonneg _) (by positivity)
        nlinarith [mul_nonneg hc1 (sq_nonneg c2)]
      · rw [le_div_iff₀ (by positivity)]
        have : (p - j)^2 ≤ c2^2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (not_le.1 h).le 2
        have := mul_le_mul_of_nonneg_left (add_le_add_right this 1) (mul_nonneg hc1 h0)
        nlinarith
    have := (bound (fun j : ℤ => K (p+d - j) * G α (j - q) - K (p - j) * G α (j - q)) p (X2 * |d|^μ * G0) (by positivity) (fun j => by
      rw [← sub_mul, abs_mul]
      have := mul_le_mul (hk j) (Gb α (j-q)) (abs_nonneg _) (by simp only [e, X2]; positivity)
      refine this.trans (le_of_eq ?_); ring)).2
    refine this.trans (le_of_eq ?_); ring
  · intro α p q d hd
    show |P α p (q+d) - P α p q| ≤ _
    rw [Peq, Peq, ← (summ _ _ _).tsum_sub (summ _ _ _)]
    have hd1 : |d| ≤ 1 := hd.trans hδ1
    have hg : ∀ s, |G α (s - d) - G α s| ≤ X3 * |d| := by
      intro s
      have := Gd α α s (s-d) (Lw * |d| * M) (by simpa using hd1) (by positivity) (fun θ => by
        simp only [F]
        rw [← intervalIntegral.integral_sub (iw _ _ _ _) (iw _ _ _ _)]
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := H0 (α+θ)) (C := Lw * |d|)
          (f := fun t => w (s - d - (R0/2)*θ^2 - t) - w (s - (R0/2)*θ^2 - t)) (fun t _ => by
            refine (hwl _ _).trans (le_of_eq ?_)
            have : s - d - (R0/2)*θ^2 - t - (s - (R0/2)*θ^2 - t) = -d := by ring
            rw [this, abs_neg])
        refine le_trans this ?_
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (hHb _) (by positivity))
      refine this.trans (le_of_eq ?_)
      simp only [X3]; ring
    have := (bound (fun j : ℤ => K (p - j) * G α (j - (q+d)) - K (p - j) * G α (j - q)) p (CK * (X3 * |d|)) (by positivity) (fun j => by
      rw [← mul_sub, abs_mul]
      have e1 : (j:ℝ) - (q+d) = (j - q) - d := by ring
      rw [e1]
      have := mul_le_mul (Kb p j) (hg (j-q)) (abs_nonneg _) (by simp only [e]; positivity)
      refine this.trans (le_of_eq ?_); ring)).2
    refine this.trans (le_of_eq ?_); ring
