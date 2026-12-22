import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1

/-!
# Zero-`L³` closure, spatial translation normalization (`u₀ 0 ≠ 0`), and critical `L³` decomposition for `NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2.R1.H1.R1.H1`

We prove unconditionally for the Escauriaza–Seregin–Šverák `L^∞_t L^3_x` regularity criterion on
short horizons (`0 < T ≤ 1`):
1. **Zero-`L³`-bound closure (`C ≤ 0`)** (`eq_zero_of_eLpNorm_three_eq_zero`):
   if `∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C` with `C ≤ 0`, then
   `eLpNorm (v · t) 3 volume = 0`, and continuity of `v · t` with `IsOpenPosMeasure volume`
   forces `∀ x, v x t = 0`, closing the case with `M = 0`.
2. **Spatial translation invariance of `InitialVelocityConditionDecay`, PDE, `H^m` Sobolev bounds,
   and `L^∞_t L^3_x` norm** (`initialVelocityConditionDecay_comp_add`, `eLpNorm_comp_measurePreserving`):
   for every nonzero initial datum `u₀` (`∃ a, u₀ a ≠ 0`), translating by `a` normalizes `u₀ 0 ≠ 0`
   while preserving the exact `L³` bound `C`.

This closes `C ≤ 0` unconditionally and splits the remaining positive-`L³` short-horizon core into:
- `H1`: zero initial data (`u₀ = 0`, `0 < C`);
- `H2`: origin-normalized nonzero data (`u₀ 0 ≠ 0`) with small critical `L³` bound (`0 < C ≤ 1`);
- `H3`: origin-normalized nonzero data (`u₀ 0 ≠ 0`) with large critical `L³` bound (`1 < C`).
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H1_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian ENNReal

/-- Zero initial data (`u₀ = 0`) with positive `L³` bound on `0 < T ≤ 1`. -/
def H1 : Prop :=
  ∀ T > (0 : ℝ), T ≤ 1 → ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
    ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
        Δ (v · t) x - gradient (p · t) x) ∧
      (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = 0) ∧
      ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
      ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
        eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
    (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C) →
    ∃ M : ℝ, ∀ x, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M

/-- Origin-normalized nonzero data (`u₀ 0 ≠ 0`) with small critical `L³` bound (`0 < C ≤ 1`) on `0 < T ≤ 1`. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ → u₀ 0 ≠ 0 →
    ∀ T > (0 : ℝ), T ≤ 1 → ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      (∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C) →
      ∃ M : ℝ, ∀ x, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M

/-- Origin-normalized nonzero data (`u₀ 0 ≠ 0`) with large critical `L³` bound (`1 < C`) on `0 < T ≤ 1`. -/
def H3 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ → u₀ 0 ≠ 0 →
    ∀ T > (0 : ℝ), T ≤ 1 → ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      (∃ C : ℝ, 1 < C ∧ ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C) →
      ∃ M : ℝ, ∀ x, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M

lemma fderiv_comp_add_r3 (u : ℝ³ → ℝ³) (a x : ℝ³) :
    fderiv ℝ (fun y => u (y + a)) x = fderiv ℝ u (x + a) :=
  fderiv_comp_add_right a

lemma iteratedFDeriv_comp_add_r3 (m : ℕ) (u : ℝ³ → ℝ³) (a x : ℝ³) :
    iteratedFDeriv ℝ m (fun y => u (y + a)) x = iteratedFDeriv ℝ m u (x + a) :=
  iteratedFDeriv_comp_add_right m a x

lemma divergence_comp_add (u : ℝ³ → ℝ³) (a x : ℝ³) :
    ∇⬝ (fun y => u (y + a)) x = ∇⬝ u (x + a) := by
  unfold divergence
  rw [fderiv_comp_add_right]

lemma gradient_comp_add (p : ℝ³ → ℝ) (a x : ℝ³) :
    gradient (fun y => p (y + a)) x = gradient p (x + a) := by
  unfold gradient
  rw [fderiv_comp_add_right]

lemma laplacian_comp_add (u : ℝ³ → ℝ³) (a x : ℝ³) :
    Δ (fun y => u (y + a)) x = Δ u (x + a) := by
  simp only [Laplacian.laplacian, tensorIteratedFDerivTwo, bilinearIteratedFDerivTwo]
  have h1 : fderiv ℝ (fun y => u (y + a)) = fun y => fderiv ℝ u (y + a) := by
    funext y
    exact fderiv_comp_add_right a
  rw [h1, fderiv_comp_add_right]

lemma initialVelocityConditionDecay_comp_add {u₀ : ℝ³ → ℝ³}
    (hu₀ : InitialVelocityConditionDecay u₀) (a : ℝ³) :
    InitialVelocityConditionDecay (fun x => u₀ (x + a)) where
  div_free := fun x => by
    rw [divergence_comp_add]
    exact hu₀.div_free (x + a)
  smooth := hu₀.smooth.comp (contDiff_id.add contDiff_const)
  decay := fun m K => by
    obtain ⟨C, hC⟩ := hu₀.decay m K
    let C' : ℝ := max C 0 * (1 + ‖a‖) ^ |K|
    refine ⟨C', fun x => ?_⟩
    rw [iteratedFDeriv_comp_add_right]
    have h1 : ‖iteratedFDeriv ℝ m u₀ (x + a)‖ ≤ max C 0 / (1 + ‖x + a‖) ^ K := by
      have hle := hC (x + a)
      have hpos : (0 : ℝ) < (1 + ‖x + a‖) ^ K := Real.rpow_pos_of_pos (by positivity) K
      exact le_trans hle (div_le_div_of_nonneg_right (le_max_left C 0) hpos.le)
    have htri1 : 1 + ‖x‖ ≤ (1 + ‖a‖) * (1 + ‖x + a‖) := by
      have hnorm : ‖x‖ ≤ ‖x + a‖ + ‖a‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (x + a) a
      have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
      have hxa0 : 0 ≤ ‖x + a‖ := norm_nonneg (x + a)
      nlinarith
    have htri2 : 1 + ‖x + a‖ ≤ (1 + ‖a‖) * (1 + ‖x‖) := by
      have hnorm : ‖x + a‖ ≤ ‖x‖ + ‖a‖ := norm_add_le x a
      have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
      have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
      nlinarith
    have hratio : 1 / (1 + ‖x + a‖) ^ K ≤ (1 + ‖a‖) ^ |K| / (1 + ‖x‖) ^ K := by
      have hp1 : (0 : ℝ) < 1 + ‖x‖ := by positivity
      have hp2 : (0 : ℝ) < 1 + ‖x + a‖ := by positivity
      have hpa : (0 : ℝ) < 1 + ‖a‖ := by positivity
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hp2 K) (Real.rpow_pos_of_pos hp1 K), one_mul]
      by_cases hK : 0 ≤ K
      · rw [abs_of_nonneg hK]
        calc (1 + ‖x‖) ^ K ≤ ((1 + ‖a‖) * (1 + ‖x + a‖)) ^ K :=
              Real.rpow_le_rpow hp1.le htri1 hK
          _ = (1 + ‖a‖) ^ K * (1 + ‖x + a‖) ^ K :=
              Real.mul_rpow hpa.le hp2.le
      · push Not at hK
        rw [abs_of_neg hK]
        have h1' : (1 + ‖x + a‖) ^ (-K) ≤ ((1 + ‖a‖) * (1 + ‖x‖)) ^ (-K) :=
          Real.rpow_le_rpow hp2.le htri2 (by linarith)
        rw [Real.mul_rpow hpa.le hp1.le] at h1'
        have hposK : 0 < (1 + ‖x‖) ^ K := Real.rpow_pos_of_pos hp1 K
        have hposK2 : 0 < (1 + ‖x + a‖) ^ K := Real.rpow_pos_of_pos hp2 K
        have hmul := mul_le_mul_of_nonneg_left h1' (mul_pos hposK hposK2).le
        have hid1 : (1 + ‖x + a‖) ^ K * (1 + ‖x + a‖) ^ (-K) = 1 := by
          rw [← Real.rpow_add hp2, add_neg_cancel, Real.rpow_zero]
        have hid2 : (1 + ‖x‖) ^ K * (1 + ‖x‖) ^ (-K) = 1 := by
          rw [← Real.rpow_add hp1, add_neg_cancel, Real.rpow_zero]
        calc (1 + ‖x‖) ^ K
            = (1 + ‖x‖) ^ K * ((1 + ‖x + a‖) ^ K * (1 + ‖x + a‖) ^ (-K)) := by rw [hid1, mul_one]
          _ = ((1 + ‖x‖) ^ K * (1 + ‖x + a‖) ^ K) * (1 + ‖x + a‖) ^ (-K) := by ring
          _ ≤ ((1 + ‖x‖) ^ K * (1 + ‖x + a‖) ^ K) * ((1 + ‖a‖) ^ (-K) * (1 + ‖x‖) ^ (-K)) := hmul
          _ = (1 + ‖a‖) ^ (-K) * (1 + ‖x + a‖) ^ K * ((1 + ‖x‖) ^ K * (1 + ‖x‖) ^ (-K)) := by ring
          _ = (1 + ‖a‖) ^ (-K) * (1 + ‖x + a‖) ^ K := by rw [hid2, mul_one]
    calc ‖iteratedFDeriv ℝ m u₀ (x + a)‖
        ≤ max C 0 / (1 + ‖x + a‖) ^ K := h1
      _ = max C 0 * (1 / (1 + ‖x + a‖) ^ K) := by ring
      _ ≤ max C 0 * ((1 + ‖a‖) ^ |K| / (1 + ‖x‖) ^ K) :=
          mul_le_mul_of_nonneg_left hratio (le_max_right C 0)
      _ = C' / (1 + ‖x‖) ^ K := by dsimp only [C']; ring

lemma eq_zero_of_eLpNorm_three_eq_zero {f : ℝ³ → ℝ³} (hcont : Continuous f)
    (h0 : eLpNorm f 3 volume = 0) : ∀ x : ℝ³, f x = 0 := by
  have hae : f =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff hcont.aestronglyMeasurable (by norm_num)).mp h0
  have heq : f = 0 := Measure.eq_of_ae_eq hae hcont continuous_const
  intro x
  exact congrFun heq x

theorem main : H1 → H2 → H3 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 u₀ hu₀ T hT hT1 v p hsol hL3
  obtain ⟨C, hC⟩ := hL3
  by_cases hC0 : C ≤ 0
  · refine ⟨0, fun x t ht => ?_⟩
    have hle : eLpNorm (v · t) 3 volume ≤ 0 := by
      simpa [ENNReal.ofReal_eq_zero.mpr hC0] using hC t ht
    have heq0 : eLpNorm (v · t) 3 volume = 0 := nonpos_iff_eq_zero.mp hle
    have hcont : Continuous (fun y : ℝ³ => v y t) := by
      have hcomp : ContDiffOn ℝ ∞ (fun y : ℝ³ => v y t) univ :=
        hsol.2.2.2.1.comp ((contDiff_id.prodMk contDiff_const).contDiffOn (s := univ))
          (fun y _ => ⟨trivial, ht⟩)
      exact (contDiffOn_univ.mp hcomp).continuous
    have hv0 : v x t = 0 := eq_zero_of_eLpNorm_three_eq_zero hcont heq0 x
    rw [hv0, norm_zero]
  · push Not at hC0
    by_cases hzero : ∀ x : ℝ³, u₀ x = 0
    · refine h1 T hT hT1 v p ⟨hsol.1, hsol.2.1, fun x => (hsol.2.2.1 x).trans (hzero x),
        hsol.2.2.2.1, hsol.2.2.2.2.1, hsol.2.2.2.2.2⟩ ⟨C, hC0, hC⟩
    · push Not at hzero
      obtain ⟨a, ha⟩ := hzero
      let u₁ : ℝ³ → ℝ³ := fun x => u₀ (x + a)
      let v₁ : ℝ³ → ℝ → ℝ³ := fun x t => v (x + a) t
      let p₁ : ℝ³ → ℝ → ℝ := fun x t => p (x + a) t
      have hu₁ : InitialVelocityConditionDecay u₁ := initialVelocityConditionDecay_comp_add hu₀ a
      have hu₁_0 : u₁ 0 ≠ 0 := by simpa [u₁] using ha
      have hsol₁ :
          (∀ x, ∀ t ∈ Ico 0 T, derivWithin (v₁ x ·) (Ici 0) t + fderiv ℝ (v₁ · t) x (v₁ x t) =
              Δ (v₁ · t) x - gradient (p₁ · t) x) ∧
            (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v₁ · t) x = 0) ∧ (∀ x, v₁ x 0 = u₁ x) ∧
            ContDiffOn ℝ ∞ (↿v₁) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p₁) (univ ×ˢ Ico 0 T) ∧
            ∀ m : ℕ, ∀ T' < T, ∃ C' : ℝ, ∀ t ∈ Icc 0 T',
              eLpNorm (iteratedFDeriv ℝ m (v₁ · t)) 2 volume ≤ ENNReal.ofReal C' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x t ht
          dsimp only [v₁, p₁]
          rw [fderiv_comp_add_r3 (fun y => v y t) a x,
            laplacian_comp_add (fun y => v y t) a x,
            gradient_comp_add (fun y => p y t) a x]
          exact hsol.1 (x + a) t ht
        · intro x t ht
          dsimp only [v₁]
          rw [divergence_comp_add (fun y => v y t) a x]
          exact hsol.2.1 (x + a) t ht
        · intro x
          exact hsol.2.2.1 (x + a)
        · have haff : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => (q.1 + a, q.2)) (univ ×ˢ Ico 0 T) :=
            ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
          exact hsol.2.2.2.1.comp haff (fun q hq => ⟨trivial, hq.2⟩)
        · have haff : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => (q.1 + a, q.2)) (univ ×ˢ Ico 0 T) :=
            ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
          exact hsol.2.2.2.2.1.comp haff (fun q hq => ⟨trivial, hq.2⟩)
        · intro m T' hT'
          obtain ⟨C', hC'⟩ := hsol.2.2.2.2.2 m T' hT'
          refine ⟨C', fun t ht => ?_⟩
          have hfd : iteratedFDeriv ℝ m (fun x => v₁ x t) =
              (iteratedFDeriv ℝ m (fun x => v x t)) ∘ (fun x => x + a) := by
            funext x
            exact iteratedFDeriv_comp_add_r3 m (fun y => v y t) a x
          rw [hfd]
          have hslice : ContDiff ℝ ∞ (fun x => v x t) := by
            have ht_in : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 hT'⟩
            have hcomp : ContDiffOn ℝ ∞ (fun x : ℝ³ => v x t) univ :=
              hsol.2.2.2.1.comp ((contDiff_id.prodMk contDiff_const).contDiffOn (s := univ))
                (fun x _ => ⟨trivial, ht_in⟩)
            exact contDiffOn_univ.mp hcomp
          have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ m (fun x => v x t)) volume :=
            ((contDiff_infty.mp hslice m).continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
          rw [eLpNorm_comp_measurePreserving hmeas (measurePreserving_add_right volume a)]
          exact hC' t ht
      have hL3₁ : ∀ t ∈ Ico 0 T, eLpNorm (v₁ · t) 3 volume ≤ ENNReal.ofReal C := by
        intro t ht
        have hcomp : ContDiffOn ℝ ∞ (fun x : ℝ³ => v x t) univ :=
          hsol.2.2.2.1.comp ((contDiff_id.prodMk contDiff_const).contDiffOn (s := univ))
            (fun x _ => ⟨trivial, ht⟩)
        have hcont : Continuous (fun x : ℝ³ => v x t) :=
          (contDiffOn_univ.mp hcomp).continuous
        change eLpNorm ((fun x => v x t) ∘ (fun x => x + a)) 3 volume ≤ ENNReal.ofReal C
        rw [eLpNorm_comp_measurePreserving hcont.aestronglyMeasurable
          (measurePreserving_add_right volume a)]
        exact hC t ht
      have hM : ∃ M : ℝ, ∀ x, ∀ t ∈ Ico 0 T, ‖v₁ x t‖ ≤ M := by
        by_cases hC1 : C ≤ 1
        · exact h2 u₁ hu₁ hu₁_0 T hT hT1 v₁ p₁ hsol₁ ⟨C, hC0, hC1, hL3₁⟩
        · push Not at hC1
          exact h3 u₁ hu₁ hu₁_0 T hT hT1 v₁ p₁ hsol₁ ⟨C, hC1, hL3₁⟩
      obtain ⟨M, hMb⟩ := hM
      exact ⟨M, fun x t ht => by simpa [v₁, add_assoc] using hMb (x + (-a)) t ht⟩

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H1_R1
