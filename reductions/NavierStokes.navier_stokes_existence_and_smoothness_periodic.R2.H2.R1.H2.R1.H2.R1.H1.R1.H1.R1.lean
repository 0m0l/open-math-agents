import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-!
# Enstrophy inequality plus a Lipschitz criterion imply the Grönwall data on `[0, T)`

This file reduces
`OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H1_R1.H1`
to two statements about a smooth `1`-periodic Navier–Stokes solution `(v, p)` on `ℝ³ × [0, T)`.
That target asks for a continuous rate `K ≥ 0` with bounded integral, and constants, such that
the enstrophy `Z(t) = ∫_{[0,1]³} ‖∇v(·, t)‖²` (operator norm) satisfies
`Z(t) ≤ Z₀ + ∫₀ᵗ K Z` on `[0, T)`, and asks for `Z` to be continuous there.

The hypotheses:
* `H1` (the enstrophy differential inequality). The Frobenius enstrophy
  `Z_F(t) = ∫_{[0,1]³} ∑ⱼ ‖∂ⱼ v(·, t)‖²` is differentiable at every `t ∈ (0, T)`, and
  `Z_F'(t) ≤ 2 L Z_F(t)` whenever `‖∇v(x, t)‖ ≤ L` for all `x`. This is the classical computation:
  after substituting the equation and integrating by parts on the torus, `Z_F' = -2‖Δv‖² -
  2 ∑ⱼ ∫ ⟪∂ⱼ v, (∇v) ∂ⱼ v⟫`, because the transport term and the pressure term integrate to zero
  (both by `div v = 0`).
* `H2` (Lipschitz regularity criterion). `‖∇v(x, t)‖` has a continuous majorant `K(t)` on
  `[0, T)` with uniformly bounded integral `∫₀ᵗ K ≤ M`. This is a regularity criterion of
  Beale–Kato–Majda type, phrased with the full velocity gradient.

What `main` proves unconditionally:
1. **Continuity of the spatial gradient** (`continuousOn_fderiv_slice`). For `ContDiffOn` data on
   `univ ×ˢ Ico 0 T`, the spatial derivative `fderiv ℝ (v · t) x` is the restriction of the
   joint derivative within the product set, so `(x, t) ↦ ∇v(x, t)` is continuous there, also at
   `t = 0`.
2. **Continuity of both enstrophies on `[0, T)`** (`continuousOn_cube_integral`): parametric
   integrals over the compact cube of a jointly continuous integrand, after clamping time to a
   compact interval `[0, b] ⊂ [0, T)` with `projIcc`.
3. **Norm comparison** (`opNorm_sq_le_sum`, `sum_le_three_opNorm_sq`):
   `‖A‖² ≤ ∑ⱼ ‖A eⱼ‖² ≤ 3 ‖A‖²` for `A : ℝ³ →L[ℝ] ℝ³`, by Cauchy–Schwarz in coordinates.
4. **Integral Grönwall form from the differential inequality** (`gronwall_integral_form`):
   `t ↦ Z_F(t) - ∫₀ᵗ 2K Z_F` is antitone on `[0, T)`, because its derivative on `(0, T)` is
   `Z_F' - 2K Z_F ≤ 0` (fundamental theorem of calculus for the continuous integrand).
5. **Assembly** (`assemble`): `Z ≤ Z_F ≤ Z_F(0) + ∫₀ᵗ 2K Z_F ≤ Z_F(0) + ∫₀ᵗ 6K Z`, so the target
   holds with rate `6K`, `Z₀ = Z_F(0)` and `M_K = 6M`.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry intervalIntegral
open Filter Topology
open scoped Laplacian

/-- The enstrophy differential inequality for the Frobenius enstrophy of a smooth periodic
solution: at every interior time, `Z_F' ≤ 2 L Z_F` whenever `L` bounds `‖∇v(·, t)‖`. -/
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
          ∑ j : Fin 3, ‖fderiv ℝ (v · s) x (EuclideanSpace.single j (1 : ℝ))‖ ^ 2) d t ∧
        d ≤ 2 * L * ∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
          ∑ j : Fin 3, ‖fderiv ℝ (v · t) x (EuclideanSpace.single j (1 : ℝ))‖ ^ 2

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

/-- Integral form of Grönwall's differential inequality: if `Z' ≤ K Z` on `(0, T)` and `Z`, `K`
are continuous on `[0, T)`, then `Z(t) ≤ Z(0) + ∫₀ᵗ K Z`. -/
theorem gronwall_integral_form {T : ℝ} (hT : 0 < T) {Z K : ℝ → ℝ}
    (hZ : ContinuousOn Z (Ico 0 T)) (hK : ContinuousOn K (Ico 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt Z d t ∧ d ≤ K t * Z t) :
    ∀ t ∈ Ico 0 T, Z t ≤ Z 0 + ∫ s in (0 : ℝ)..t, K s * Z s := by
  have hKZ : ContinuousOn (fun s => K s * Z s) (Ico 0 T) := hK.mul hZ
  have hint : ∀ t ∈ Ico 0 T, IntervalIntegrable (fun s => K s * Z s) volume 0 t := by
    intro t ht
    apply ContinuousOn.intervalIntegrable
    apply hKZ.mono
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Ico_right ht.2
  have hP : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, K s * Z s) (K t * Z t) t := by
    intro t ht
    have hnhds : Ico 0 T ∈ 𝓝 t :=
      mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self
    exact integral_hasDerivAt_right (hint t (Ioo_subset_Ico_self ht))
      ((hKZ.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hKZ.continuousAt hnhds)
  have hPc : ContinuousOn (fun u => ∫ s in (0 : ℝ)..u, K s * Z s) (Ico 0 T) := by
    apply continuousOn_Ico_of_Icc
    intro b hb
    rcases lt_or_ge b 0 with hb0 | hb0
    · rw [Icc_eq_empty_of_lt hb0]
      exact continuousOn_empty _
    have h0 : (0 : ℝ) ∈ uIcc 0 b := left_mem_uIcc
    have := intervalIntegral.continuousOn_primitive_interval' (hint b ⟨hb0, hb⟩) h0
    rwa [uIcc_of_le hb0] at this
  choose! d hd1 hd2 using hd
  have hanti : AntitoneOn (fun t => Z t - ∫ s in (0 : ℝ)..t, K s * Z s) (Ico 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) (hZ.sub hPc)
      (f' := fun t => d t - K t * Z t)
    · intro t ht
      rw [interior_Ico] at ht ⊢
      exact ((hd1 t ht).sub (hP t ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have := hd2 t ht
      linarith
  intro t ht
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have := hanti h0 ht ht.1
  simp only [intervalIntegral.integral_same, sub_zero] at this
  linarith

/-- The abstract assembly: two enstrophies comparable up to the factor `3`, a differential
inequality for the larger one, and a rate with bounded integral give the target data. -/
theorem assemble {T : ℝ} (hT : 0 < T) {Zo ZF K : ℝ → ℝ} {M : ℝ}
    (hZo : ContinuousOn Zo (Ico 0 T)) (hZF : ContinuousOn ZF (Ico 0 T))
    (hK : ContinuousOn K (Ico 0 T)) (hK0 : ∀ t ∈ Ico 0 T, 0 ≤ K t)
    (hZo0 : ∀ t ∈ Ico 0 T, 0 ≤ Zo t)
    (hle1 : ∀ t ∈ Ico 0 T, Zo t ≤ ZF t) (hle2 : ∀ t ∈ Ico 0 T, ZF t ≤ 3 * Zo t)
    (hd : ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt ZF d t ∧ d ≤ 2 * K t * ZF t)
    (hKM : ∀ t ∈ Ico 0 T, (∫ s in (0 : ℝ)..t, K s) ≤ M) :
    ∃ (K' : ℝ → ℝ) (Z₀ M_K : ℝ),
      ContinuousOn Zo (Ico 0 T) ∧
      ContinuousOn K' (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, 0 ≤ Zo t) ∧
      (∀ t ∈ Ico 0 T, 0 ≤ K' t) ∧
      0 ≤ Z₀ ∧
      0 ≤ M_K ∧
      (∀ t ∈ Ico 0 T, (∫ s in (0 : ℝ)..t, K' s) ≤ M_K) ∧
      (∀ t ∈ Ico 0 T, Zo t ≤ Z₀ + ∫ s in (0 : ℝ)..t, K' s * Zo s) := by
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hgr := gronwall_integral_form (K := fun t => 2 * K t) hT hZF (continuousOn_const.mul hK) hd
  have hM : 0 ≤ M := by
    have := hKM 0 h0
    simpa using this
  have hsub : ∀ t ∈ Ico 0 T, uIcc 0 t ⊆ Ico 0 T := by
    intro t ht
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Ico_right ht.2
  refine ⟨fun s => 6 * K s, ZF 0, 6 * M, hZo, continuousOn_const.mul hK, hZo0,
    fun t ht => by have := hK0 t ht; positivity, le_trans (hZo0 0 h0) (hle1 0 h0),
    by positivity, ?_, ?_⟩
  · intro t ht
    rw [intervalIntegral.integral_const_mul]
    have := hKM t ht
    linarith
  · intro t ht
    show Zo t ≤ ZF 0 + ∫ s in (0 : ℝ)..t, 6 * K s * Zo s
    have h1 : ZF t ≤ ZF 0 + ∫ s in (0 : ℝ)..t, 2 * K s * ZF s := hgr t ht
    have h2 : (∫ s in (0 : ℝ)..t, 2 * K s * ZF s) ≤ ∫ s in (0 : ℝ)..t, 6 * K s * Zo s := by
      apply intervalIntegral.integral_mono_on ht.1
      · exact ((continuousOn_const.mul hK).mul hZF |>.mono (hsub t ht)).intervalIntegrable
      · exact ((continuousOn_const.mul hK).mul hZo |>.mono (hsub t ht)).intervalIntegrable
      · intro s hs
        have hs' : s ∈ Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
        have := mul_le_mul_of_nonneg_left (hle2 s hs') (hK0 s hs')
        nlinarith
    linarith [hle1 t ht]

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

theorem opNorm_sq_le_sum (A : ℝ³ →L[ℝ] ℝ³) :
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

theorem sum_le_three_opNorm_sq (A : ℝ³ →L[ℝ] ℝ³) :
    ∑ j : Fin 3, ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 ≤ 3 * ‖A‖ ^ 2 := by
  have h : ∀ j : Fin 3, ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    intro j
    have := A.le_opNorm (EuclideanSpace.single j (1 : ℝ))
    rw [PiLp.norm_single, norm_one, mul_one] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  calc _ ≤ ∑ _j : Fin 3, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ => h j
    _ = 3 * ‖A‖ ^ 2 := by simp

-- ### Regularity of the spatial gradient up to `t = 0`

theorem hasFDerivAt_slice {T : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) {x : ℝ³} {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasFDerivAt (v · t)
      ((fderivWithin ℝ (↿v) (univ ×ˢ Ico 0 T) (x, t)).comp
        (ContinuousLinearMap.inl ℝ ℝ³ ℝ)) x := by
  have hd : HasFDerivWithinAt (↿v) (fderivWithin ℝ (↿v) (univ ×ˢ Ico 0 T) (x, t))
      (univ ×ˢ Ico 0 T) (x, t) :=
    ((hv.differentiableOn (by simp)) (x, t) ⟨mem_univ _, ht⟩).hasFDerivWithinAt
  have hg : HasFDerivAt (fun y : ℝ³ => (y, t)) (ContinuousLinearMap.inl ℝ ℝ³ ℝ) x :=
    hasFDerivAt_prodMk_left x t
  have hmaps : MapsTo (fun y : ℝ³ => (y, t)) univ (univ ×ˢ Ico 0 T) :=
    fun y _ => ⟨mem_univ y, ht⟩
  have := hd.comp x hg.hasFDerivWithinAt hmaps
  rw [hasFDerivWithinAt_univ] at this
  exact this

theorem continuousOn_fderiv_slice {T : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) :
    ContinuousOn (fun q : ℝ³ × ℝ => fderiv ℝ (v · q.2) q.1) (univ ×ˢ Ico 0 T) := by
  have hc := hv.continuousOn_fderivWithin (uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 T))
    (by simp)
  have heq : EqOn (fun q : ℝ³ × ℝ => fderiv ℝ (v · q.2) q.1)
      (fun q => (fderivWithin ℝ (↿v) (univ ×ˢ Ico 0 T) q).comp
        (ContinuousLinearMap.inl ℝ ℝ³ ℝ)) (univ ×ˢ Ico 0 T) := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    exact (hasFDerivAt_slice hv ht).fderiv
  exact (hc.clm_comp continuousOn_const).congr heq

theorem continuous_fderiv_slice {T : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Continuous (fun x => fderiv ℝ (v · t) x) :=
  (continuousOn_fderiv_slice hv).comp_continuous (continuous_id.prodMk continuous_const)
    (fun x => ⟨mem_univ x, ht⟩)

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
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 u₀ hu₀ T hT v p hsol
  obtain ⟨K, M, hKc, hKb, hKM⟩ := h2 u₀ hu₀ T hT v p hsol
  obtain ⟨hmom, hdiv, -, hv, hp, hvper, hpper⟩ := hsol
  have hcont := continuousOn_fderiv_slice hv
  have hK0 : ∀ t ∈ Ico 0 T, 0 ≤ K t := fun t ht => (norm_nonneg _).trans (hKb t ht 0)
  have hint_o : ∀ t ∈ Ico 0 T, IntegrableOn (fun x => ‖fderiv ℝ (v · t) x‖ ^ 2)
      ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³) := fun t ht =>
    ((continuous_fderiv_slice hv ht).norm.pow 2).continuousOn.integrableOn_compact isCompact_cube
  have hint_F : ∀ t ∈ Ico 0 T, IntegrableOn
      (fun x => ∑ j : Fin 3, ‖fderiv ℝ (v · t) x (EuclideanSpace.single j (1 : ℝ))‖ ^ 2)
      ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³) := fun t ht => by
    have hc : Continuous
        (fun x => ∑ j : Fin 3, ‖fderiv ℝ (v · t) x (EuclideanSpace.single j (1 : ℝ))‖ ^ 2) :=
      continuous_finsetSum _ fun j _ =>
        (((continuous_fderiv_slice hv ht).clm_apply continuous_const).norm.pow 2)
    exact hc.continuousOn.integrableOn_compact isCompact_cube
  apply assemble hT (K := K) (M := M)
    (ZF := fun s => ∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
      ∑ j : Fin 3, ‖fderiv ℝ (v · s) x (EuclideanSpace.single j (1 : ℝ))‖ ^ 2)
  · exact continuousOn_cube_integral (F := fun q => ‖fderiv ℝ (v · q.2) q.1‖ ^ 2)
      ((hcont.norm).pow 2)
  · exact continuousOn_cube_integral
      (F := fun q => ∑ j : Fin 3, ‖fderiv ℝ (v · q.2) q.1 (EuclideanSpace.single j (1 : ℝ))‖ ^ 2)
      (continuousOn_finsetSum _ fun j _ => ((hcont.clm_apply continuousOn_const).norm.pow 2))
  · exact hKc
  · exact hK0
  · intro t _
    exact integral_nonneg fun x => sq_nonneg _
  · intro t ht
    exact setIntegral_mono (hint_o t ht) (hint_F t ht) fun x => opNorm_sq_le_sum _
  · intro t ht
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_mono (hint_F t ht) ((hint_o t ht).const_mul 3)
      fun x => sum_le_three_opNorm_sq _
  · intro t ht
    exact h1 T hT v p ⟨hmom, hdiv, hv, hp, hvper, hpper⟩ t ht (K t)
      (hKb t (Ioo_subset_Ico_self ht))
  · exact hKM

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
