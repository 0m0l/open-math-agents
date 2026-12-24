import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1

/-!
# Spatial translation normalization (`u₀ 0 ≠ 0`), zero-data isolation, and initial `L²` energy split for `NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2.R1.H2.R1.H2`

We prove unconditionally for the long-horizon (`1 < T`) a priori `L^∞_t L^3_x` bound stage:
1. **Spatial translation invariance**: `InitialVelocityConditionDecay`, divergence, gradient,
   Laplacian (`Laplacian.laplacian`), smooth PDE solutions, `H^m` Sobolev bounds, and the target
   `L³` norm `eLpNorm (v · t) 3 volume` are all invariant under `x ↦ x + a`.
2. **Origin normalization (`u₀ 0 ≠ 0`)**: every nonzero initial datum `u₀` translates to `u₁ 0 ≠ 0`,
   splitting the remaining long-horizon `L^∞_t L^3_x` core cleanly into:
   - `H1`: zero initial data (`u₀ = 0`);
   - `H2`: origin-normalized nonzero data (`u₀ 0 ≠ 0`) with small initial `L²` norm (`eLpNorm u₀ 2 volume ≤ 1`);
   - `H3`: origin-normalized nonzero data (`u₀ 0 ≠ 0`) with large initial `L²` norm (`1 < eLpNorm u₀ 2 volume`).
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian ENNReal

/-- Zero initial data (`u₀ = 0`) a priori `L^∞_t L^3_x` bound on `1 < T`. -/
def H1 : Prop :=
  ∀ T > (0 : ℝ), 1 < T → ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
    ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
        Δ (v · t) x - gradient (p · t) x) ∧
      (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = 0) ∧
      ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
      ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
        eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
    ∃ C : ℝ, ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C

/-- Origin-normalized nonzero data (`u₀ 0 ≠ 0`) with small initial `L²` energy (`≤ 1`) on `1 < T`. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ → u₀ 0 ≠ 0 →
    eLpNorm u₀ 2 volume ≤ 1 →
    ∀ T > (0 : ℝ), 1 < T → ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      ∃ C : ℝ, ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C

/-- Origin-normalized nonzero data (`u₀ 0 ≠ 0`) with large initial `L²` energy (`> 1`) on `1 < T`. -/
def H3 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ → u₀ 0 ≠ 0 →
    1 < eLpNorm u₀ 2 volume →
    ∀ T > (0 : ℝ), 1 < T → ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      ∃ C : ℝ, ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C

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

theorem main : H1 → H2 → H3 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 u₀ hu₀ T hT hT1 v p hsol
  by_cases hzero : ∀ x : ℝ³, u₀ x = 0
  · exact h1 T hT hT1 v p ⟨hsol.1, hsol.2.1, fun x => (hsol.2.2.1 x).trans (hzero x),
      hsol.2.2.2.1, hsol.2.2.2.2.1, hsol.2.2.2.2.2⟩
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
    have hL3₁ : ∃ C : ℝ, ∀ t ∈ Ico 0 T, eLpNorm (v₁ · t) 3 volume ≤ ENNReal.ofReal C := by
      by_cases hE : eLpNorm u₁ 2 volume ≤ 1
      · exact h2 u₁ hu₁ hu₁_0 hE T hT hT1 v₁ p₁ hsol₁
      · push Not at hE
        exact h3 u₁ hu₁ hu₁_0 hE T hT hT1 v₁ p₁ hsol₁
    obtain ⟨C, hC⟩ := hL3₁
    refine ⟨C, fun t ht => ?_⟩
    have hcomp : ContDiffOn ℝ ∞ (fun x : ℝ³ => v x t) univ :=
      hsol.2.2.2.1.comp ((contDiff_id.prodMk contDiff_const).contDiffOn (s := univ))
        (fun x _ => ⟨trivial, ht⟩)
    have hcont : Continuous (fun x : ℝ³ => v x t) :=
      (contDiffOn_univ.mp hcomp).continuous
    have heq : eLpNorm (v₁ · t) 3 volume = eLpNorm (v · t) 3 volume := by
      change eLpNorm ((fun x => v x t) ∘ (fun x => x + a)) 3 volume = _
      exact eLpNorm_comp_measurePreserving hcont.aestronglyMeasurable
        (measurePreserving_add_right volume a)
    rw [← heq]
    exact hC t ht

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1
