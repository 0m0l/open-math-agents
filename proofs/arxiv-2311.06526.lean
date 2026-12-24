import OMAStatements.S_arxiv_2311_06526

open OMA.S_arxiv_2311_06526
open MeasureTheory Set

namespace OMA.P_arxiv_2311_06526

lemma primitive_deriv (L : ℝ) (b : ℝ → ℝ) (hb : Continuous b) (s : ℝ) :
    HasDerivAt (fun z => ∫ v in L..z, b v) (b s) s :=
  intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
    hb.aestronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt

lemma primitive_zero (L : ℝ) (b : ℝ → ℝ) (hb : ∀ v ≤ L, b v = 0) {s : ℝ} (hs : s ≤ L) :
    (∫ v in L..s, b v) = 0 := by
  rw [show (∫ v in L..s, b v) = ∫ v in L..s, (0 : ℝ) from
    intervalIntegral.integral_congr (by
      rw [uIcc_of_ge hs]
      intro v hv
      exact hb v hv.2)]
  simp

lemma primitive_pos (L : ℝ) (b : ℝ → ℝ) (hb : Continuous b)
    (hp : ∀ v > L, 0 < b v) {s : ℝ} (hs : L < s) :
    0 < ∫ v in L..s, b v :=
  intervalIntegral.integral_pos hs hb.continuousOn (fun v hv => (hp v hv.1).le)
    ⟨s, ⟨hs.le, le_rfl⟩, hp s hs⟩

lemma cint {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν] {p : X → ℝ}
    (hp : Continuous p) : Integrable p ν :=
  hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace p)

lemma cov_nonneg {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν] {p h : X → ℝ}
    (hp : Continuous p) (hh : Continuous h)
    (hm : ∀ x y, 0 ≤ (p x - p y) * (h x - h y)) :
    0 ≤ ∫ x, p x * (h x - ∫ y, h y ∂ν) ∂ν := by
  let a := ∫ x, p x ∂ν
  let b := ∫ x, h x ∂ν
  let c := ∫ x, p x * h x ∂ν
  have hi : ∀ x, h x * a - c ≤ p x * h x - p x * b := by
    intro x
    have e : 0 ≤ ∫ y, (p x * h x - p x * h y) - (h x * p y - p y * h y) ∂ν := by
      apply integral_nonneg
      intro y
      change 0 ≤ (p x * h x - p x * h y) - (h x * p y - p y * h y)
      nlinarith [hm x y]
    rw [integral_sub (cint ν (by fun_prop)) (cint ν (by fun_prop)),
        integral_sub (integrable_const _) (cint ν (by fun_prop)),
        integral_sub (cint ν (by fun_prop)) (cint ν (show Continuous (fun y => p y * h y) from hp.mul hh)),
        integral_const, integral_const_mul, integral_const_mul] at e
    simp at e
    change h x * a - c ≤ p x * h x - p x * b
    dsimp [a,b,c]
    linarith
  have e : (∫ x, h x * a - c ∂ν) ≤ ∫ x, p x * h x - p x * b ∂ν :=
    integral_mono (cint ν (by fun_prop)) (cint ν (by fun_prop)) hi
  rw [integral_sub (cint ν (by fun_prop)) (integrable_const _), integral_mul_const,
      integral_const, integral_sub (cint ν (show Continuous (fun y => p y * h y) from hp.mul hh)) (cint ν (by fun_prop)),
      integral_mul_const] at e
  simp at e
  change 0 ≤ ∫ x, p x * (h x - b) ∂ν
  simp_rw [mul_sub]
  rw [integral_sub (cint ν (show Continuous (fun y => p y * h y) from hp.mul hh)) (cint ν (by fun_prop)), integral_mul_const]
  change 0 ≤ c - a * b
  change b * a ≤ c - a * b + c at e
  linarith [mul_comm b a]

end OMA.P_arxiv_2311_06526

open OMA.P_arxiv_2311_06526

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_06526.main := by
  intro X _ _ _ _ ν _ _ u gn mix f g m₁ m lam mu r chi xi T K hT hK hlam hmu hr hchi hxi hf hg hmon hu model hinit t ht x
  let L := max K ((lam/mu)^((r-1)⁻¹))
  have hL : 0 ≤ L := hK.trans (le_max_left _ _)
  let B : ℝ → ℝ := fun s => max (s-L) 0
  let A : ℝ → ℝ := fun s => ∫ v in L..s, B v
  let F : ℝ → ℝ := fun s => ∫ v in L..s, A v
  have hB : Continuous B := (continuous_id.sub continuous_const).max continuous_const
  have dA : ∀ s, HasDerivAt A (B s) s := primitive_deriv L B hB
  have hA : Continuous A := continuous_iff_continuousAt.mpr (fun s => (dA s).continuousAt)
  have dF : ∀ s, HasDerivAt F (A s) s := primitive_deriv L A hA
  have hF : Continuous F := continuous_iff_continuousAt.mpr (fun s => (dF s).continuousAt)
  have zA : ∀ s ≤ L, A s = 0 := fun s hs => primitive_zero L B
    (fun v hv => max_eq_right (sub_nonpos.mpr hv)) hs
  have pA : ∀ s > L, 0 < A s := fun s hs => primitive_pos L B hB
    (fun v hv => lt_of_lt_of_le (sub_pos.mpr hv) (le_max_left _ _)) hs
  have zF : ∀ s ≤ L, F s = 0 := fun s hs => primitive_zero L A zA hs
  have pF : ∀ s > L, 0 < F s := fun s hs => primitive_pos L A hA pA hs
  have nF : ∀ s, 0 ≤ F s := fun s => if hs : s ≤ L then (zF s hs).ge else (pF s (lt_of_not_ge hs)).le
  have nB : ∀ s, 0 ≤ B s := fun _ => le_max_right _ _
  have cd : ∀ k, Continuous (diffusion k) := by
    intro k
    unfold diffusion
    apply (continuous_const.add (continuous_id.max continuous_const)).rpow_const
    intro s
    exact Or.inl (by change 1 + max s 0 ≠ 0; have := le_max_right s (0:ℝ); linarith)
  have nd : ∀ k s, 0 ≤ diffusion k s := by
    intro k s
    unfold diffusion
    exact Real.rpow_nonneg (by have := le_max_right s (0:ℝ); linarith) _
  let C : ℝ → ℝ := fun s => B s * s * diffusion m s
  have hC : Continuous C := (hB.mul continuous_id).mul (cd m)
  let P : ℝ → ℝ := fun s => ∫ v in L..s, C v
  have dP : ∀ s, HasDerivAt P (C s) s := primitive_deriv L C hC
  have hP : Continuous P := continuous_iff_continuousAt.mpr (fun s => (dP s).continuousAt)
  have mP : MonotoneOn P (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hP.continuousOn
      (fun s _ => (dP s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(dP s).deriv]
    exact mul_nonneg (mul_nonneg (nB s) (interior_subset hs)) (nd m s)
  have henergy := model.1 F A B dF dA hB
  have anti : AntitoneOn (fun t => ∫ x, F (u t x) ∂ν) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) henergy.1
      (f' := fun t => 0 - (∫ x, B (u t x) * diffusion m₁ (u t x) * (gn t x)^2 ∂ν) -
        (∫ x, C (u t x) * mix t x ∂ν) +
        (∫ x, A (u t x) * (u t x * (lam - mu * (u t x)^(r-1))) ∂ν))
    · intro v hv
      rw [interior_Icc] at hv
      exact (henergy.2 v hv).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have ⟨hc, hn⟩ := hu v ⟨hv.1.le, hv.2.le⟩
      have d : 0 ≤ ∫ x, B (u v x) * diffusion m₁ (u v x) * (gn v x)^2 ∂ν :=
        integral_nonneg fun x => mul_nonneg (mul_nonneg (nB _) (nd _ _)) (sq_nonneg _)
      have e : 0 ≤ ∫ x, C (u v x) * mix v x ∂ν := by
        rw [model.2 P C dP hC v hv]
        apply cov_nonneg ν (hP.comp hc) (((continuous_const.mul hg).sub (continuous_const.mul hf)).comp hc)
        intro x y
        rcases le_total (u v x) (u v y) with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mP (hn x) (hn y) h))
            (sub_nonpos.mpr (hmon (hn x) (hn y) h))
        · exact mul_nonneg (sub_nonneg.mpr (mP (hn y) (hn x) h))
            (sub_nonneg.mpr (hmon (hn y) (hn x) h))
      have q : (∫ x, A (u v x) * (u v x * (lam - mu * (u v x)^(r-1))) ∂ν) ≤ 0 := by
        apply integral_nonpos
        intro x
        by_cases hs : u v x ≤ L
        · simp [zA _ hs]
        have hcap : (lam/mu)^((r-1)⁻¹) ≤ u v x := (le_max_right _ _).trans (le_of_not_ge hs)
        have hp := Real.rpow_le_rpow (by positivity) hcap (sub_nonneg.mpr hr.le)
        rw [Real.rpow_inv_rpow (by positivity) (sub_ne_zero.mpr hr.ne')] at hp
        exact mul_nonpos_of_nonneg_of_nonpos (pA _ (lt_of_not_ge hs)).le
          (mul_nonpos_of_nonneg_of_nonpos (hn x) (sub_nonpos.mpr ((div_le_iff₀ hmu).mp hp |>.trans_eq (mul_comm _ _))))
      linarith
  have initial : (∫ x, F (u 0 x) ∂ν) = 0 := by
    have hz : (fun x => F (u 0 x)) = fun _ => (0:ℝ) :=
      funext fun x => zF _ ((hinit x).trans (le_max_left _ _))
    rw [hz]
    simp
  have ez : (∫ x, F (u t x) ∂ν) = 0 := le_antisymm
    ((anti ⟨le_rfl,hT⟩ ht ht.1).trans_eq initial) (integral_nonneg fun x => nF _)
  have hc := hF.comp (hu t ht).1
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => nF (u t x)) (cint ν hc)).mp ez
  have hz := (hc.ae_eq_iff_eq ν continuous_zero).mp hae
  by_contra h
  exact (pF _ (lt_of_not_ge h)).ne' (congrFun hz x)
