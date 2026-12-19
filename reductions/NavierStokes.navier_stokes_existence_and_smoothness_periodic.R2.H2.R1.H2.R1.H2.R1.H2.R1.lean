import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
# Second-order energy inequality plus a Lipschitz criterion give the uniform `H²` bound

This file reduces
`OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1.H2`
(a uniform bound on `∫_{[0,1]³} ‖∇²v(·, t)‖²` over `[0, T)` for a smooth `1`-periodic
Navier–Stokes solution) to two statements.

The hypotheses:
* `H1` (second-order energy inequality). The Frobenius second-order energy
  `Z(t) = ∫_{[0,1]³} ∑ᵢ ∑ⱼ ‖∂ᵢ∂ⱼ v(·, t)‖²` is differentiable at every `t ∈ (0, T)`, and
  `Z'(t) ≤ 6 L Z(t)` whenever `‖∇v(x, t)‖ ≤ L` for all `x`. This is the classical torus
  computation: with `wᵢⱼ = ∂ᵢ∂ⱼ v`, after substituting the equation and integrating by parts,
  `Z' = -2 ∑ ‖∇wᵢⱼ‖² - 2 ∑ ∫ ⟪wᵢⱼ, (∂ᵢv·∇)∂ⱼv + (∂ⱼv·∇)∂ᵢv + (wᵢⱼ·∇)v⟫`, because the transport
  term `(v·∇)wᵢⱼ` and the pressure term integrate to zero (both by `div v = 0`). Each of the
  three remaining sums is at most `L Z` in absolute value (for the first two:
  `|tr(MᵀM ∇v)| ≤ ‖∇v‖ tr(MᵀM)`).
* `H2` (Lipschitz regularity criterion). `‖∇v(x, t)‖` has a continuous majorant `K(t)` on
  `[0, T)` with uniformly bounded integral `∫₀ᵗ K ≤ M` (Beale–Kato–Majda type).

What `main` proves unconditionally:
1. **Joint continuity of the second spatial derivative up to `t = 0`**
   (`continuousOn_fderiv_fderiv_slice`). The spatial derivative of a slice is the joint
   `fderivWithin` on `univ ×ˢ Ico 0 T` composed with `inl`; applying this twice shows that
   `(x, t) ↦ ∇²v(x, t)` is the restriction of a function continuous on `ℝ³ × [0, T)`.
2. **Continuity of the energy on `[0, T)`** (`continuousOn_cube_integral`), by clamping time with
   `projIcc` and continuity of parametric integrals over the compact cube.
3. **Norm comparison** (`opNorm_sq_le_sum`, `norm_iteratedFDeriv_two_sq_le`):
   `‖∇²f(x)‖² ≤ ∑ᵢ ∑ⱼ ‖∂ᵢ∂ⱼ f(x)‖²` for the operator norm of the second derivative, by
   Cauchy–Schwarz in coordinates applied twice.
4. **Exponential Grönwall on `[0, T)`** (`exp_gronwall`): `t ↦ Z(t) exp(-6 ∫₀ᵗ K)` is antitone,
   since its derivative on `(0, T)` is `(Z' - 6 K Z) exp(-6 ∫₀ᵗ K) ≤ 0`; hence
   `Z(t) ≤ Z(0) e^{6M}`.
5. **Assembly**: `∫ ‖∇²v‖² ≤ Z(t) ≤ Z(0) e^{6M}` on `[0, T)`.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H2_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry intervalIntegral
open Filter Topology
open scoped Laplacian

/-- Second-order energy inequality for a smooth periodic solution: at every interior time, the
Frobenius second-order energy satisfies `Z' ≤ 6 L Z` whenever `L` bounds `‖∇v(·, t)‖`. -/
def H1 : Prop :=
  ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
    ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
        Δ (v · t) x - gradient (p · t) x) ∧
      (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
      ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
      ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
      (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
    ∀ t ∈ Ioo 0 T, ∀ L : ℝ, (∀ x, ‖fderiv ℝ (v · t) x‖ ≤ L) →
      ∃ d : ℝ,
        HasDerivAt (fun s => ∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
          ∑ i : Fin 3, ∑ j : Fin 3, ‖fderiv ℝ (fderiv ℝ (v · s)) x
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))‖ ^ 2) d t ∧
        d ≤ 6 * L * ∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
          ∑ i : Fin 3, ∑ j : Fin 3, ‖fderiv ℝ (fderiv ℝ (v · t)) x
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))‖ ^ 2

/-- Lipschitz regularity criterion: the velocity gradient has a continuous majorant on `[0, T)`
whose integral stays bounded. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      ∃ (K : ℝ → ℝ) (M : ℝ), ContinuousOn K (Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, ∀ x, ‖fderiv ℝ (v · t) x‖ ≤ K t) ∧
        ∀ t ∈ Ico 0 T, (∫ s in (0 : ℝ)..t, K s) ≤ M

-- ### Real-variable lemmas on `[0, T)`

/-- Continuity on `[0, T)` follows from continuity on every `[0, b]` with `b < T`. -/
theorem continuousOn_Ico_of_Icc {f : ℝ → ℝ} {T : ℝ}
    (h : ∀ b, b < T → ContinuousOn f (Icc 0 b)) : ContinuousOn f (Ico 0 T) := by
  intro t ht
  have hb : t < (t + T) / 2 := by linarith [ht.2]
  have hbT : (t + T) / 2 < T := by linarith [ht.2]
  have h1 : ContinuousWithinAt f (Icc 0 ((t + T) / 2)) t := h _ hbT t ⟨ht.1, hb.le⟩
  apply h1.mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin]
  exact ⟨Iio ((t + T) / 2), isOpen_Iio, hb, fun y hy => ⟨hy.2.1, le_of_lt hy.1⟩⟩

/-- Exponential Grönwall inequality on `[0, T)`: if `Z' ≤ c K Z` on `(0, T)`, with `Z` and `K`
continuous on `[0, T)`, `c ≥ 0` and `∫₀ᵗ K ≤ M`, then `Z(t) ≤ Z(0) e^{c M}`. -/
theorem exp_gronwall {T : ℝ} (hT : 0 < T) {Z K : ℝ → ℝ} {M c : ℝ} (hc : 0 ≤ c)
    (hZ : ContinuousOn Z (Ico 0 T)) (hK : ContinuousOn K (Ico 0 T)) (hZ0 : 0 ≤ Z 0)
    (hd : ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt Z d t ∧ d ≤ c * K t * Z t)
    (hKM : ∀ t ∈ Ico 0 T, (∫ s in (0 : ℝ)..t, K s) ≤ M) :
    ∀ t ∈ Ico 0 T, Z t ≤ Z 0 * Real.exp (c * M) := by
  have hint : ∀ t ∈ Ico 0 T, IntervalIntegrable K volume 0 t := by
    intro t ht
    apply ContinuousOn.intervalIntegrable
    apply hK.mono
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Ico_right ht.2
  have hP : ∀ t ∈ Ioo 0 T, HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, K s) (K t) t := by
    intro t ht
    have hnhds : Ico 0 T ∈ 𝓝 t :=
      mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self
    exact integral_hasDerivAt_right (hint t (Ioo_subset_Ico_self ht))
      ((hK.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hK.continuousAt hnhds)
  have hPc : ContinuousOn (fun u => ∫ s in (0 : ℝ)..u, K s) (Ico 0 T) := by
    apply continuousOn_Ico_of_Icc
    intro b hb
    rcases lt_or_ge b 0 with hb0 | hb0
    · rw [Icc_eq_empty_of_lt hb0]
      exact continuousOn_empty _
    have h0 : (0 : ℝ) ∈ uIcc 0 b := left_mem_uIcc
    have := intervalIntegral.continuousOn_primitive_interval' (hint b ⟨hb0, hb⟩) h0
    rwa [uIcc_of_le hb0] at this
  choose! d hd1 hd2 using hd
  set Φ : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, K s with hΦ
  have hGc : ContinuousOn (fun t => Z t * Real.exp (-(c * Φ t))) (Ico 0 T) :=
    hZ.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hPc).neg)
  have hanti : AntitoneOn (fun t => Z t * Real.exp (-(c * Φ t))) (Ico 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) hGc
      (f' := fun t => d t * Real.exp (-(c * Φ t)) +
        Z t * (Real.exp (-(c * Φ t)) * (-(c * K t))))
    · intro t ht
      rw [interior_Ico] at ht ⊢
      exact ((hd1 t ht).mul (((hP t ht).const_mul c).neg.exp)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have h2 := hd2 t ht
      have he := Real.exp_pos (-(c * Φ t))
      have : d t * Real.exp (-(c * Φ t)) + Z t * (Real.exp (-(c * Φ t)) * (-(c * K t))) =
          Real.exp (-(c * Φ t)) * (d t - c * K t * Z t) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos he.le (by linarith)
  intro t ht
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hmono := hanti h0 ht ht.1
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  simp only [hΦ0, mul_zero, neg_zero, Real.exp_zero, mul_one] at hmono
  have hsplit : Z t = Z t * Real.exp (-(c * Φ t)) * Real.exp (c * Φ t) := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hexp : Real.exp (c * Φ t) ≤ Real.exp (c * M) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hKM t ht) hc)
  calc Z t = Z t * Real.exp (-(c * Φ t)) * Real.exp (c * Φ t) := hsplit
    _ ≤ Z 0 * Real.exp (c * Φ t) :=
        mul_le_mul_of_nonneg_right hmono (Real.exp_pos _).le
    _ ≤ Z 0 * Real.exp (c * M) := mul_le_mul_of_nonneg_left hexp hZ0

-- ### The unit cube and the norm comparison

theorem isCompact_cube : IsCompact ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³) =
        ⋂ i : Fin 3, (fun z : ℝ³ => z i) ⁻¹' Icc 0 1 := by
      ext z
      simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨3, fun z hz => ?_⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    have hi : ∀ i : Fin 3, ‖z i‖ ^ 2 ≤ 1 := by
      intro i
      have := hz i
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [this.1, this.2]
    rw [Real.sqrt_le_left (by norm_num)]
    rw [Fin.sum_univ_three]
    linarith [hi 0, hi 1, hi 2]

/-- `‖A‖² ≤ ∑ⱼ ‖A eⱼ‖²` for a continuous linear map on `ℝ³` with values in any normed space. -/
theorem opNorm_sq_le_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ³ →L[ℝ] F) :
    ‖A‖ ^ 2 ≤ ∑ j : Fin 3, ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 := by
  have hS : 0 ≤ ∑ j : Fin 3, ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have key : ‖A‖ ≤ √(∑ j : Fin 3, ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    have hx : x = ∑ j : Fin 3, x j • EuclideanSpace.single j (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x]
      simp [EuclideanSpace.basisFun_apply]
    have h1 : ‖A x‖ ≤ ∑ j : Fin 3, ‖x j‖ * ‖A (EuclideanSpace.single j (1 : ℝ))‖ := by
      conv_lhs => rw [hx]
      rw [map_sum]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, norm_smul]
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j : Fin 3 => ‖x j‖)
      (fun j : Fin 3 => ‖A (EuclideanSpace.single j (1 : ℝ))‖)
    rw [EuclideanSpace.norm_eq x]
    linarith
  calc ‖A‖ ^ 2 ≤ (√(∑ j : Fin 3, ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) key 2
    _ = _ := Real.sq_sqrt hS

/-- The operator norm of the second derivative is dominated by its Frobenius norm. -/
theorem norm_iteratedFDeriv_two_sq_le (f : ℝ³ → ℝ³) (x : ℝ³) :
    ‖iteratedFDeriv ℝ 2 f x‖ ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖fderiv ℝ (fderiv ℝ f) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 := by
  have h : ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
    have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := x) (n := 1)
    rw [norm_iteratedFDeriv_one] at this
    exact this.symm
  rw [h]
  exact (opNorm_sq_le_sum _).trans (Finset.sum_le_sum fun i _ => opNorm_sq_le_sum _)

-- ### Regularity of the spatial derivatives up to `t = 0`

theorem hasFDerivAt_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}
    {g : ℝ³ × ℝ → F} (hg : DifferentiableOn ℝ g (univ ×ˢ Ico 0 T)) {x : ℝ³} {t : ℝ}
    (ht : t ∈ Ico 0 T) :
    HasFDerivAt (fun y => g (y, t))
      ((fderivWithin ℝ g (univ ×ˢ Ico 0 T) (x, t)).comp
        (ContinuousLinearMap.inl ℝ ℝ³ ℝ)) x := by
  have hd : HasFDerivWithinAt g (fderivWithin ℝ g (univ ×ˢ Ico 0 T) (x, t))
      (univ ×ˢ Ico 0 T) (x, t) :=
    (hg (x, t) ⟨mem_univ _, ht⟩).hasFDerivWithinAt
  have hgm : HasFDerivAt (fun y : ℝ³ => (y, t)) (ContinuousLinearMap.inl ℝ ℝ³ ℝ) x :=
    hasFDerivAt_prodMk_left x t
  have hmaps : MapsTo (fun y : ℝ³ => (y, t)) univ (univ ×ˢ Ico 0 T) :=
    fun y _ => ⟨mem_univ y, ht⟩
  have := hd.comp x hgm.hasFDerivWithinAt hmaps
  rw [hasFDerivWithinAt_univ] at this
  exact this

/-- `(x, t) ↦ ∇²v(x, t)` is continuous on `ℝ³ × [0, T)` for `ContDiffOn` data. -/
theorem continuousOn_fderiv_fderiv_slice {T : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) :
    ContinuousOn (fun q : ℝ³ × ℝ => fderiv ℝ (fderiv ℝ (v · q.2)) q.1) (univ ×ˢ Ico 0 T) := by
  have hU : UniqueDiffOn ℝ (univ ×ˢ Ico 0 T : Set (ℝ³ × ℝ)) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 T)
  set W : ℝ³ × ℝ → (ℝ³ →L[ℝ] ℝ³) := fun q =>
    (fderivWithin ℝ (↿v) (univ ×ˢ Ico 0 T) q).comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ) with hW
  have hW1 : ContDiffOn ℝ 1 W (univ ×ˢ Ico 0 T) :=
    (hv.fderivWithin hU (by decide)).clm_comp contDiffOn_const
  have hslice : ∀ t ∈ Ico 0 T, (fun y => fderiv ℝ (v · t) y) = fun y => W (y, t) := by
    intro t ht
    funext y
    exact (hasFDerivAt_slice (g := ↿v) (hv.differentiableOn (by simp)) ht).fderiv
  have hc : ContinuousOn (fun q => (fderivWithin ℝ W (univ ×ˢ Ico 0 T) q).comp
      (ContinuousLinearMap.inl ℝ ℝ³ ℝ)) (univ ×ˢ Ico 0 T) :=
    (hW1.continuousOn_fderivWithin hU le_rfl).clm_comp continuousOn_const
  refine hc.congr ?_
  rintro ⟨x, t⟩ ⟨-, ht⟩
  change fderiv ℝ (fun y => fderiv ℝ (v · t) y) x = _
  rw [hslice t ht]
  exact (hasFDerivAt_slice (hW1.differentiableOn one_ne_zero) ht).fderiv

/-- Integrals over the unit cube of a function continuous on `ℝ³ × [0, T)` are continuous in
time on `[0, T)`. -/
theorem continuousOn_cube_integral {T : ℝ} {F : ℝ³ × ℝ → ℝ}
    (hF : ContinuousOn F (univ ×ˢ Ico 0 T)) :
    ContinuousOn (fun t => ∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
      F (x, t)) (Ico 0 T) := by
  apply continuousOn_Ico_of_Icc
  intro b hb
  rcases lt_or_ge b 0 with hb0 | hb0
  · rw [Icc_eq_empty_of_lt hb0]
    exact continuousOn_empty _
  have hG : Continuous (fun q : ℝ × ℝ³ => F (q.2, (projIcc 0 b hb0 q.1 : ℝ))) := by
    refine hF.comp_continuous
      (continuous_snd.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)))
      ?_
    intro q
    exact ⟨mem_univ _, (projIcc 0 b hb0 q.1).2.1,
      lt_of_le_of_lt (projIcc 0 b hb0 q.1).2.2 hb⟩
  have := continuous_parametric_integral_of_continuous
    (f := fun t x => F (x, (projIcc 0 b hb0 t : ℝ))) (μ := volume) hG isCompact_cube
  refine this.continuousOn.congr ?_
  intro t ht
  simp only [projIcc_of_mem hb0 ht]

-- ### Main theorem

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 u₀ hu₀ T hT v p hsol
  obtain ⟨K, M, hKc, hKb, hKM⟩ := h2 u₀ hu₀ T hT v p hsol
  obtain ⟨hmom, hdiv, -, hv, hp, hvper, hpper⟩ := hsol
  have hD2 := continuousOn_fderiv_fderiv_slice hv
  have hFc : ContinuousOn (fun q : ℝ³ × ℝ => ∑ i : Fin 3, ∑ j : Fin 3,
      ‖fderiv ℝ (fderiv ℝ (v · q.2)) q.1
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))‖ ^ 2)
      (univ ×ˢ Ico 0 T) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (((hD2.clm_apply continuousOn_const).clm_apply continuousOn_const).norm.pow 2)
  have hZc := continuousOn_cube_integral hFc
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hZ0 : 0 ≤ ∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
      ∑ i : Fin 3, ∑ j : Fin 3, ‖fderiv ℝ (fderiv ℝ (v · (0 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      sq_nonneg _
  have hgr := exp_gronwall (c := 6) hT (by norm_num) hZc hKc hZ0
    (fun t ht => h1 T hT v p ⟨hmom, hdiv, hv, hp, hvper, hpper⟩ t ht (K t)
      (hKb t (Ioo_subset_Ico_self ht))) hKM
  refine ⟨_, mul_nonneg hZ0 (Real.exp_pos (6 * M)).le, fun t ht => ?_⟩
  refine le_trans ?_ (hgr t ht)
  have hsmooth : ContDiff ℝ ∞ (v · t) := by
    have : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿v) (x, t)) univ :=
      hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨mem_univ _, ht⟩)
    exact contDiffOn_univ.mp this
  have hint1 : IntegrableOn (fun x => ‖iteratedFDeriv ℝ 2 (v · t) x‖ ^ 2)
      ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³) :=
    ((hsmooth.continuous_iteratedFDeriv (m := 2) (by decide)).norm.pow 2).continuousOn.integrableOn_compact
      isCompact_cube
  have hint2 : IntegrableOn (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
      ‖fderiv ℝ (fderiv ℝ (v · t)) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))‖ ^ 2)
      ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³) := by
    have hc : Continuous (fun x : ℝ³ => ∑ i : Fin 3, ∑ j : Fin 3,
        ‖fderiv ℝ (fderiv ℝ (v · t)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))‖ ^ 2) :=
      have hd2 : Continuous (fun x => fderiv ℝ (fderiv ℝ (v · t)) x) :=
        (hsmooth.fderiv_right (m := 1) (by decide)).continuous_fderiv one_ne_zero
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((hd2.clm_apply continuous_const).clm_apply continuous_const).norm.pow 2
    exact hc.continuousOn.integrableOn_compact isCompact_cube
  exact setIntegral_mono hint1 hint2 fun x => norm_iteratedFDeriv_two_sq_le _ x

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H2_R1
