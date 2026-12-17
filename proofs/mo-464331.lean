import OMAStatements.S_mo_464331

/-!
# Counterexample to `mo-464331`

We refute `OMA.S_mo_464331.main` using the flat planar open wedge
`S = {(x, y, 0) ∈ ℝ³ | |x| < y}`.
- `S` is a nonempty connected oriented embedded $C^1$ (in fact $C^∞$) surface with
  constant unit normal `e₃ = (0, 0, 1)`, which trivially extends continuously to
  `closure S = {(x, y, 0) ∈ ℝ³ | |x| ≤ y}`.
- `closure S` is globally homeomorphic to `halfPlane = ℝ × [0, ∞)` via
  `(x, y) ↦ (x, y + |x|, 0)`, so it is an embedded $C^0$ surface with boundary.
- However, `closure S` has a corner at `0` along `y = |x|` and admits no $C^1$
  immersion chart from `halfPlane` around `0`: in the boundary case, Hestenes'
  reflection extension of the planar projection yields a local homeomorphism on an
  open ball around `0`, forcing the boundary curve `u ↦ (x(u), |x(u)|)` to be
  differentiable with zero derivative at `0`, contradicting injectivity of `dφ`.
-/

namespace OMA.S_mo_464331

open Metric Filter Set
open scoped Topology

noncomputable abbrev R3 := EuclideanSpace ℝ (Fin 3)

noncomputable def mkR3 (x y z : ℝ) : R3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]

@[simp] lemma mkR3_zero (x y z : ℝ) : (mkR3 x y z) 0 = x := by simp [mkR3]
@[simp] lemma mkR3_one (x y z : ℝ) : (mkR3 x y z) 1 = y := by simp [mkR3]
@[simp] lemma mkR3_two (x y z : ℝ) : (mkR3 x y z) 2 = z := by simp [mkR3]

noncomputable def e3Vec : R3 := mkR3 0 0 1

noncomputable def proj2 : R3 →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (p 0, p 1)
      map_add' := fun p q => by ext <;> simp
      map_smul' := fun c p => by ext <;> simp }

@[simp] lemma proj2_apply (p : R3) : proj2 p = (p 0, p 1) := rfl

noncomputable def coord2L : R3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => p 2
      map_add' := fun p q => by simp
      map_smul' := fun c p => by simp }

@[simp] lemma coord2L_apply (p : R3) : coord2L p = p 2 := rfl

noncomputable def embed2L : ℝ × ℝ →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => mkR3 q.1 q.2 0
      map_add' := fun q r => by
        ext i; fin_cases i <;> simp [mkR3]
      map_smul' := fun c q => by
        ext i; fin_cases i <;> simp [mkR3] }

@[simp] lemma embed2L_apply (q : ℝ × ℝ) : embed2L q = mkR3 q.1 q.2 0 := rfl

def wedgeS : Set R3 := {p | |p 0| < p 1 ∧ p 2 = 0}

def wedgeClosure : Set R3 := {p | |p 0| ≤ p 1 ∧ p 2 = 0}

lemma e3Vec_norm : ‖e3Vec‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [e3Vec, mkR3, Fin.sum_univ_three]

lemma inner_e3Vec (v : R3) : inner ℝ e3Vec v = v 2 := by
  simp [e3Vec, mkR3, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]

lemma wedgeS_nonempty : wedgeS.Nonempty := by
  refine ⟨mkR3 0 1 0, ?_⟩
  simp [wedgeS, mkR3]

lemma wedgeS_convex : Convex ℝ wedgeS := by
  intro p hp q hq a b ha hb _
  refine ⟨?_, ?_⟩
  · have hp0 : |p 0| < p 1 := hp.1
    have hq0 : |q 0| < q 1 := hq.1
    have htri : |a * p 0 + b * q 0| ≤ a * |p 0| + b * |q 0| := by
      calc |a * p 0 + b * q 0|
          ≤ |a * p 0| + |b * q 0| := abs_add_le _ _
        _ = a * |p 0| + b * |q 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hlt : a * |p 0| + b * |q 0| < a * p 1 + b * q 1 := by
      rcases lt_or_eq_of_le ha with ha_pos | ha0
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp0 ha_pos)
          (mul_le_mul_of_nonneg_left hq0.le hb)
      · have hb1 : b = 1 := by linarith
        subst ha0; subst hb1
        simpa using hq0
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using lt_of_le_of_lt htri hlt
  · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp.2, hq.2]

lemma wedgeS_isConnected : IsConnected wedgeS :=
  (wedgeS_convex.isPathConnected wedgeS_nonempty).isConnected

lemma closure_wedgeS : closure wedgeS = wedgeClosure := by
  apply Subset.antisymm
  · refine closure_minimal (fun p hp => ⟨hp.1.le, hp.2⟩) ?_
    have hc1 : IsClosed {p : R3 | |p 0| ≤ p 1} :=
      isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ (0 : Fin 3)))
        (PiLp.continuous_apply 2 _ (1 : Fin 3))
    have hc2 : IsClosed {p : R3 | p 2 = 0} :=
      isClosed_eq (PiLp.continuous_apply 2 _ (2 : Fin 3)) continuous_const
    exact hc1.inter hc2
  · intro p hp
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨mkR3 (p 0) (p 1 + ε / 2) 0, ?_, ?_⟩
    · refine ⟨?_, by simp⟩
      simpa using lt_of_le_of_lt hp.1 (lt_add_of_pos_right _ (half_pos hε))
    · have hdist : dist p (mkR3 (p 0) (p 1 + ε / 2) 0) = ε / 2 := by
        rw [EuclideanSpace.dist_eq]
        have hp2 : p 2 = 0 := hp.2
        simp [mkR3, Fin.sum_univ_three, hp2, abs_of_pos hε, Real.sqrt_sq (half_pos hε).le]
      linarith

lemma wedgeS_oriented :
    IsOrientedC1Surface wedgeS (fun _ => e3Vec) := by
  refine ⟨?_, continuous_const, fun _ => e3Vec_norm, ?_⟩
  · intro p _
    let U : Set (ℝ × ℝ) := {q | |q.1| < q.2}
    have hU : IsOpen U :=
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_snd
    let e0 : U ≃ₜ ↥(Set.univ ∩ wedgeS) :=
      { toFun := fun q => ⟨embed2L q.1, ⟨mem_univ _, by
          have hq : |(q.1).1| < (q.1).2 := q.2
          refine ⟨?_, by simp⟩
          simpa using hq⟩⟩
        invFun := fun r => ⟨proj2 r.1, by
          have hr : |r.1 0| < r.1 1 := r.2.2.1
          simpa [U] using hr⟩
        left_inv := fun q => by ext <;> simp
        right_inv := fun r => by
          ext i; fin_cases i <;> simp [r.2.2.2]
        continuous_toFun :=
          Continuous.subtype_mk
            (embed2L.continuous.comp (continuous_subtype_val : Continuous (fun q : U => q.1)))
            (fun q => ⟨mem_univ _, by
              have hq : |(q.1).1| < (q.1).2 := q.2
              refine ⟨?_, by simp⟩
              simpa using hq⟩)
        continuous_invFun :=
          Continuous.subtype_mk
            (proj2.continuous.comp
              (continuous_subtype_val : Continuous (fun r : ↥(Set.univ ∩ wedgeS) => r.1)))
            (fun r => by
              have hr : |r.1 0| < r.1 1 := r.2.2.1
              simpa [U] using hr) }
    refine ⟨U, Set.univ, embed2L, e0, hU, isOpen_univ, mem_univ p, ?_, ?_, ?_⟩
    · intro q; rfl
    · exact embed2L.contDiff.contDiffOn
    · intro x _ u v huv
      rw [embed2L.fderiv] at huv
      have hu0 : (embed2L u) 0 = (embed2L v) 0 := congrArg (fun z : R3 => z 0) huv
      have hu1 : (embed2L u) 1 = (embed2L v) 1 := congrArg (fun z : R3 => z 1) huv
      simp at hu0 hu1
      exact Prod.ext hu0 hu1
  · intro p U W φ hU _ ⟨e, he⟩ hφ x hxU _ v
    have hcoord : ∀ y ∈ U, (coord2L ∘ φ) y = 0 := by
      intro y hy
      have hmem : (e ⟨y, hy⟩ : R3) ∈ W ∩ wedgeS := (e ⟨y, hy⟩).2
      rw [he ⟨y, hy⟩] at hmem
      exact hmem.2.2
    have hd0 : HasFDerivAt (coord2L ∘ φ) (0 : ℝ × ℝ →L[ℝ] ℝ) x := by
      have hzero : ∀ᶠ y in 𝓝 x, (coord2L ∘ φ) y = (fun _ => (0 : ℝ)) y :=
        Filter.eventually_of_mem (hU.mem_nhds hxU) hcoord
      exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hzero
    have hdiffφ : HasFDerivAt φ (fderiv ℝ φ x) x :=
      ((hφ x hxU).differentiableWithinAt one_ne_zero).differentiableAt (hU.mem_nhds hxU)
        |>.hasFDerivAt
    have hd1 : HasFDerivAt (coord2L ∘ φ) (coord2L.comp (fderiv ℝ φ x)) x :=
      coord2L.hasFDerivAt.comp x hdiffφ
    have hfeq := hd1.unique hd0
    have hv2 : (fderiv ℝ φ x v) 2 = 0 := by
      simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) hfeq
    rw [inner_e3Vec, hv2]

lemma wedgeClosure_C0 : IsEmbeddedC0SurfaceWithBoundary (closure wedgeS) := by
  rw [closure_wedgeS]
  intro p _
  let toFun0 : ↥(Set.univ ∩ halfPlane) → ↥(Set.univ ∩ wedgeClosure) :=
    fun q => ⟨mkR3 q.1.1 (q.1.2 + |q.1.1|) 0, ⟨mem_univ _, by
      have hq2 : 0 ≤ q.1.2 := q.2.2
      simp only [mkR3_zero, mkR3_one]
      linarith, by simp⟩⟩
  let invFun0 : ↥(Set.univ ∩ wedgeClosure) → ↥(Set.univ ∩ halfPlane) :=
    fun r => ⟨(r.1 0, r.1 1 - |r.1 0|), ⟨mem_univ _, by
      have hr1 : |r.1 0| ≤ r.1 1 := r.2.2.1
      change 0 ≤ r.1 1 - |r.1 0|
      linarith⟩⟩
  let e0 : ↥(Set.univ ∩ halfPlane) ≃ₜ ↥(Set.univ ∩ wedgeClosure) :=
    { toFun := toFun0
      invFun := invFun0
      left_inv := fun q => by
        ext <;> simp [toFun0, invFun0]
      right_inv := fun r => by
        ext i
        fin_cases i <;> simp [toFun0, invFun0, r.2.2.2]
      continuous_toFun := by
        have hsub : Continuous (fun q : ↥(Set.univ ∩ halfPlane) => q.1) :=
          continuous_subtype_val
        have hpair : Continuous (fun q : ↥(Set.univ ∩ halfPlane) => (q.1.1, q.1.2 + |q.1.1|)) :=
          (continuous_fst.comp hsub).prodMk
            ((continuous_snd.comp hsub).add (continuous_abs.comp (continuous_fst.comp hsub)))
        exact (embed2L.continuous.comp hpair).subtype_mk _
      continuous_invFun := by
        have hc0 : Continuous (fun r : ↥(Set.univ ∩ wedgeClosure) => r.1 0) :=
          (PiLp.continuous_apply 2 _ (0 : Fin 3)).comp continuous_subtype_val
        have hc1 : Continuous (fun r : ↥(Set.univ ∩ wedgeClosure) => r.1 1) :=
          (PiLp.continuous_apply 2 _ (1 : Fin 3)).comp continuous_subtype_val
        exact (hc0.prodMk (hc1.sub (continuous_abs.comp hc0))).subtype_mk _ }
  exact ⟨Set.univ, Set.univ, e0, isOpen_univ, isOpen_univ, mem_univ p⟩

lemma halfPlane_convex : Convex ℝ halfPlane := by
  intro p hp q hq a b ha hb _
  change 0 ≤ a * p.2 + b * q.2
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

lemma uniqueDiffOn_ball_inter_halfPlane (r : ℝ) (hr : 0 < r) :
    UniqueDiffOn ℝ (ball (0 : ℝ × ℝ) r ∩ halfPlane) := by
  have hconv : Convex ℝ (ball (0 : ℝ × ℝ) r ∩ halfPlane) :=
    (convex_ball 0 r).inter halfPlane_convex
  refine uniqueDiffOn_convex hconv ?_
  have hopen : IsOpen (ball (0 : ℝ × ℝ) r ∩ {q : ℝ × ℝ | 0 < q.2}) :=
    isOpen_ball.inter (isOpen_lt continuous_const continuous_snd)
  have hsub : ball (0 : ℝ × ℝ) r ∩ {q : ℝ × ℝ | 0 < q.2} ⊆ ball 0 r ∩ halfPlane :=
    inter_subset_inter_right _ fun q hq => (le_of_lt (hq : 0 < q.2) : 0 ≤ q.2)
  refine ⟨(0, r / 2), (interior_maximal hsub hopen) ?_⟩
  refine ⟨?_, half_pos hr⟩
  rw [mem_ball_zero_iff, Prod.norm_def]
  simp [abs_of_pos hr, hr]

/-- Reflection map across the horizontal axis `v = 0` with slope factor `k`. -/
noncomputable def reflectL (k : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => (q.1, k * q.2)
      map_add' := fun p q => by ext <;> simp [mul_add]
      map_smul' := fun c p => by ext <;> simp [mul_left_comm] }

@[simp] lemma reflectL_apply (k : ℝ) (q : ℝ × ℝ) : reflectL k q = (q.1, k * q.2) := rfl

lemma norm_reflectL_le (k : ℝ) (hk : 1 ≤ |k|) : ‖reflectL k‖ ≤ |k| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg k) fun q => ?_
  rw [Prod.norm_def, Prod.norm_def]
  simp only [reflectL_apply, Real.norm_eq_abs, abs_mul]
  refine max_le ?_ ?_
  · calc |q.1| = 1 * |q.1| := (one_mul _).symm
      _ ≤ |k| * |q.1| := mul_le_mul_of_nonneg_right hk (abs_nonneg _)
      _ ≤ |k| * max |q.1| |q.2| := mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)

/-- Hestenes $C^1$ extension of a map on `halfPlane` near `0`. -/
noncomputable def hestenes (g : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  if 0 ≤ q.2 then g q else (3 : ℝ) • g (reflectL (-1) q) - (2 : ℝ) • g (reflectL (-2) q)

/-- An injective continuous linear endomorphism of `ℝ × ℝ` is a continuous linear
equivalence. -/
noncomputable def cleOfInjective (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (hL : Function.Injective L) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL
  let eLin : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    LinearEquiv.ofBijective (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ⟨hL, hsurj⟩
  { toLinearEquiv := eLin
    continuous_toFun := L.continuous
    continuous_invFun := eLin.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Hestenes' reflection extension of a $C^1$ map on `ball 0 r ∩ halfPlane` has
strict derivative `fderivWithin ℝ g (ball 0 r ∩ halfPlane) 0` at `0`. -/
lemma hestenes_hasStrictFDerivAt (g : ℝ × ℝ → ℝ × ℝ) {r : ℝ} (hr : 0 < r)
    (hg_deriv : ∀ q ∈ ball (0 : ℝ × ℝ) r ∩ halfPlane,
      HasFDerivWithinAt g (fderivWithin ℝ g (ball (0 : ℝ × ℝ) r ∩ halfPlane) q)
        (ball (0 : ℝ × ℝ) r ∩ halfPlane) q)
    (hg_cont : ContinuousOn (fderivWithin ℝ g (ball (0 : ℝ × ℝ) r ∩ halfPlane))
      (ball (0 : ℝ × ℝ) r ∩ halfPlane)) :
    HasStrictFDerivAt (hestenes g)
      (fderivWithin ℝ g (ball (0 : ℝ × ℝ) r ∩ halfPlane) 0) 0 := by
  let s₀ : Set (ℝ × ℝ) := ball 0 r ∩ halfPlane
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := fderivWithin ℝ g s₀ 0
  let G : ℝ × ℝ → ℝ × ℝ := hestenes g
  have h0s₀ : (0 : ℝ × ℝ) ∈ s₀ := ⟨mem_ball_self hr, show (0 : ℝ) ≤ (0 : ℝ × ℝ).2 from le_rfl⟩
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let ε : ℝ := c / 8
  have hε : 0 < ε := by positivity
  have hcont0 : ContinuousWithinAt (fderivWithin ℝ g s₀) s₀ 0 := hg_cont 0 h0s₀
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.continuousWithinAt_iff.mp hcont0 ε hε
  let δ : ℝ := min (r / 4) (δ₁ / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have h2δ_r : 2 * δ < r := by
    calc 2 * δ ≤ 2 * (r / 4) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ = r / 2 := by ring
      _ < r := half_lt_self hr
  have h2δ_δ₁ : 2 * δ < δ₁ := by
    calc 2 * δ ≤ 2 * (δ₁ / 4) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ = δ₁ / 2 := by ring
      _ < δ₁ := half_lt_self hδ₁
  have hbound_s₀ : ∀ y ∈ ball (0 : ℝ × ℝ) (2 * δ) ∩ halfPlane,
      y ∈ s₀ ∧ ‖fderivWithin ℝ g s₀ y - L‖ ≤ ε := by
    intro y hy
    have hy_r : y ∈ s₀ := ⟨mem_ball_zero_iff.mpr (lt_trans (mem_ball_zero_iff.mp hy.1) h2δ_r), hy.2⟩
    refine ⟨hy_r, ?_⟩
    have hy_δ₁ : dist y 0 < δ₁ := by
      rw [dist_zero_right]
      exact lt_trans (mem_ball_zero_iff.mp hy.1) h2δ_δ₁
    rw [← dist_eq_norm]
    exact (hδ₁_bound hy_r hy_δ₁).le
  let B_up : Set (ℝ × ℝ) := ball 0 δ ∩ halfPlane
  have hB_up_conv : Convex ℝ B_up := (convex_ball 0 δ).inter halfPlane_convex
  have hmvt_up : ∀ p ∈ B_up, ∀ q ∈ B_up,
      ‖(G q - L q) - (G p - L p)‖ ≤ 7 * ε * ‖q - p‖ := by
    intro p hp q hq
    have hGp : G p = g p := if_pos hp.2
    have hGq : G q = g q := if_pos hq.2
    rw [hGp, hGq]
    refine hB_up_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => g z - L z) (f' := fun z => fderivWithin ℝ g s₀ z - L)
      (C := 7 * ε) ?_ ?_ hp hq
    · intro z hz
      have hz2 : z ∈ ball (0 : ℝ × ℝ) (2 * δ) ∩ halfPlane :=
        ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hz.1]), hz.2⟩
      have hgz : HasFDerivWithinAt g (fderivWithin ℝ g s₀ z) B_up z :=
        (hg_deriv z (hbound_s₀ z hz2).1).mono fun w hw =>
          ⟨mem_ball_zero_iff.mpr (lt_trans (mem_ball_zero_iff.mp hw.1) (by linarith)), hw.2⟩
      exact hgz.sub L.hasFDerivAt.hasFDerivWithinAt
    · intro z hz
      have hz2 : z ∈ ball (0 : ℝ × ℝ) (2 * δ) ∩ halfPlane :=
        ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hz.1]), hz.2⟩
      have hle : ‖fderivWithin ℝ g s₀ z - L‖ ≤ ε := (hbound_s₀ z hz2).2
      calc ‖fderivWithin ℝ g s₀ z - L‖ ≤ ε := hle
        _ ≤ 7 * ε := by linarith
  let B_lo : Set (ℝ × ℝ) := ball 0 δ ∩ {z : ℝ × ℝ | z.2 ≤ 0}
  have hlo_conv : Convex ℝ {z : ℝ × ℝ | z.2 ≤ 0} := by
    intro a ha b hb s t hs ht _
    change s * a.2 + t * b.2 ≤ 0
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs ha) (mul_nonpos_of_nonneg_of_nonpos ht hb)
  have hB_lo_conv : Convex ℝ B_lo := (convex_ball 0 δ).inter hlo_conv
  let G_lo : ℝ × ℝ → ℝ × ℝ := fun z => (3 : ℝ) • g (reflectL (-1) z) - (2 : ℝ) • g (reflectL (-2) z)
  have hG_eq_lo : ∀ z ∈ B_lo, G z = G_lo z := by
    intro z hz
    by_cases hz0 : 0 ≤ z.2
    · have hzeq : z.2 = 0 := le_antisymm hz.2 hz0
      have hr1 : reflectL (-1) z = z := by ext <;> simp [hzeq]
      have hr2 : reflectL (-2) z = z := by ext <;> simp [hzeq]
      simp only [G, hestenes, if_pos hz0, G_lo, hr1, hr2]
      ext <;> simp <;> ring
    · simp [G, hestenes, if_neg hz0, G_lo]
  have hL_refl : (3 : ℝ) • (L.comp (reflectL (-1))) - (2 : ℝ) • (L.comp (reflectL (-2))) = L := by
    apply ContinuousLinearMap.ext
    intro v
    calc ((3 : ℝ) • (L.comp (reflectL (-1))) - (2 : ℝ) • (L.comp (reflectL (-2)))) v
        = (3 : ℝ) • L (reflectL (-1) v) - (2 : ℝ) • L (reflectL (-2) v) := by simp
      _ = L ((3 : ℝ) • reflectL (-1) v) - L ((2 : ℝ) • reflectL (-2) v) := by
            simp only [map_smul]
      _ = L ((3 : ℝ) • reflectL (-1) v - (2 : ℝ) • reflectL (-2) v) := by
            rw [map_sub]
      _ = L v := by
            congr 1; ext <;> simp <;> ring
  have hmvt_lo : ∀ p ∈ B_lo, ∀ q ∈ B_lo,
      ‖(G q - L q) - (G p - L p)‖ ≤ 7 * ε * ‖q - p‖ := by
    intro p hp q hq
    rw [hG_eq_lo q hq, hG_eq_lo p hp]
    let D : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fderivWithin ℝ g s₀
    let F' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun z =>
      (3 : ℝ) • ((D (reflectL (-1) z)).comp (reflectL (-1))) -
      (2 : ℝ) • ((D (reflectL (-2) z)).comp (reflectL (-2))) - L
    refine hB_lo_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => G_lo z - L z) (f' := F') (C := 7 * ε) ?_ ?_ hp hq
    · intro z hz
      have hz_norm : ‖z‖ < δ := mem_ball_zero_iff.mp hz.1
      have hz_le0 : z.2 ≤ 0 := hz.2
      have hz1_mem : reflectL (-1) z ∈ ball 0 (2 * δ) ∩ halfPlane := by
        refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
        · calc ‖reflectL (-1) z‖ ≤ ‖reflectL (-1)‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ |-1| * ‖z‖ := mul_le_mul_of_nonneg_right (norm_reflectL_le (-1) (by norm_num)) (norm_nonneg _)
            _ < 2 * δ := by norm_num; linarith
        · change 0 ≤ -1 * z.2; linarith
      have hz2_mem : reflectL (-2) z ∈ ball 0 (2 * δ) ∩ halfPlane := by
        refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
        · calc ‖reflectL (-2) z‖ ≤ ‖reflectL (-2)‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ |-2| * ‖z‖ := mul_le_mul_of_nonneg_right (norm_reflectL_le (-2) (by norm_num)) (norm_nonneg _)
            _ < 2 * δ := by norm_num; linarith
        · change 0 ≤ -2 * z.2; linarith
      have hm1 : MapsTo (reflectL (-1)) B_lo s₀ := fun w hw => by
        refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
        · calc ‖reflectL (-1) w‖ ≤ |-1| * ‖w‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (norm_reflectL_le (-1) (by norm_num)) (norm_nonneg _))
            _ < r := by norm_num; exact lt_trans (mem_ball_zero_iff.mp hw.1) (by linarith)
        · change 0 ≤ -1 * w.2; have hw2 : w.2 ≤ 0 := hw.2; linarith
      have hm2 : MapsTo (reflectL (-2)) B_lo s₀ := fun w hw => by
        refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
        · calc ‖reflectL (-2) w‖ ≤ |-2| * ‖w‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (norm_reflectL_le (-2) (by norm_num)) (norm_nonneg _))
            _ < r := by norm_num; linarith [mem_ball_zero_iff.mp hw.1]
        · change 0 ≤ -2 * w.2; have hw2 : w.2 ≤ 0 := hw.2; linarith
      have hd1 := ((hg_deriv _ (hbound_s₀ _ hz1_mem).1).comp z (reflectL (-1)).hasFDerivWithinAt hm1).const_smul (3 : ℝ)
      have hd2 := ((hg_deriv _ (hbound_s₀ _ hz2_mem).1).comp z (reflectL (-2)).hasFDerivWithinAt hm2).const_smul (2 : ℝ)
      exact (hd1.sub hd2).sub L.hasFDerivAt.hasFDerivWithinAt
    · intro z hz
      have hz_norm : ‖z‖ < δ := mem_ball_zero_iff.mp hz.1
      have hz_le0 : z.2 ≤ 0 := hz.2
      have hz1_mem : reflectL (-1) z ∈ ball 0 (2 * δ) ∩ halfPlane := by
        refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
        · calc ‖reflectL (-1) z‖ ≤ |-1| * ‖z‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (norm_reflectL_le (-1) (by norm_num)) (norm_nonneg _))
            _ < 2 * δ := by norm_num; linarith
        · change 0 ≤ -1 * z.2; linarith
      have hz2_mem : reflectL (-2) z ∈ ball 0 (2 * δ) ∩ halfPlane := by
        refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
        · calc ‖reflectL (-2) z‖ ≤ |-2| * ‖z‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (norm_reflectL_le (-2) (by norm_num)) (norm_nonneg _))
            _ < 2 * δ := by norm_num; linarith
        · change 0 ≤ -2 * z.2; linarith
      have hb1 := (hbound_s₀ _ hz1_mem).2
      have hb2 := (hbound_s₀ _ hz2_mem).2
      have hrewrite : F' z = (3 : ℝ) • ((D (reflectL (-1) z) - L).comp (reflectL (-1))) -
          (2 : ℝ) • ((D (reflectL (-2) z) - L).comp (reflectL (-2))) := by
        apply ContinuousLinearMap.ext
        intro v
        calc F' z v
            = (3 : ℝ) • D (reflectL (-1) z) (reflectL (-1) v) -
              (2 : ℝ) • D (reflectL (-2) z) (reflectL (-2) v) - L v := by simp [F']
          _ = (3 : ℝ) • D (reflectL (-1) z) (reflectL (-1) v) -
              (2 : ℝ) • D (reflectL (-2) z) (reflectL (-2) v) -
              ((3 : ℝ) • L (reflectL (-1) v) - (2 : ℝ) • L (reflectL (-2) v)) := by
                congr 1
                simpa using congrArg (fun M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => M v) hL_refl.symm
          _ = (3 : ℝ) • (D (reflectL (-1) z) (reflectL (-1) v) - L (reflectL (-1) v)) -
              (2 : ℝ) • (D (reflectL (-2) z) (reflectL (-2) v) - L (reflectL (-2) v)) := by
                simp only [smul_sub]; abel
          _ = ((3 : ℝ) • ((D (reflectL (-1) z) - L).comp (reflectL (-1))) -
              (2 : ℝ) • ((D (reflectL (-2) z) - L).comp (reflectL (-2)))) v := by simp
      rw [hrewrite]
      calc ‖(3 : ℝ) • ((D (reflectL (-1) z) - L).comp (reflectL (-1))) -
              (2 : ℝ) • ((D (reflectL (-2) z) - L).comp (reflectL (-2)))‖
          ≤ ‖(3 : ℝ) • ((D (reflectL (-1) z) - L).comp (reflectL (-1)))‖ +
            ‖(2 : ℝ) • ((D (reflectL (-2) z) - L).comp (reflectL (-2)))‖ := norm_sub_le _ _
        _ = 3 * ‖(D (reflectL (-1) z) - L).comp (reflectL (-1))‖ +
            2 * ‖(D (reflectL (-2) z) - L).comp (reflectL (-2))‖ := by
              simp [norm_smul]
        _ ≤ 3 * (‖D (reflectL (-1) z) - L‖ * ‖reflectL (-1)‖) +
            2 * (‖D (reflectL (-2) z) - L‖ * ‖reflectL (-2)‖) := by
              gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 3 * (ε * 1) + 2 * (ε * 2) := by
              gcongr
              · exact (norm_reflectL_le (-1) (by norm_num)).trans (by norm_num)
              · exact (norm_reflectL_le (-2) (by norm_num)).trans (by norm_num)
        _ = 7 * ε := by ring
  have hmvt_all : ∀ p ∈ ball (0 : ℝ × ℝ) δ, ∀ q ∈ ball (0 : ℝ × ℝ) δ,
      ‖(G q - L q) - (G p - L p)‖ ≤ c * ‖q - p‖ := by
    have h7c : 7 * ε ≤ c := by dsimp [ε]; linarith
    suffices h7 : ∀ p ∈ ball (0 : ℝ × ℝ) δ, ∀ q ∈ ball (0 : ℝ × ℝ) δ,
        ‖(G q - L q) - (G p - L p)‖ ≤ 7 * ε * ‖q - p‖ by
      intro p hp q hq
      exact (h7 p hp q hq).trans (mul_le_mul_of_nonneg_right h7c (norm_nonneg _))
    intro p hp q hq
    by_cases hp0 : 0 ≤ p.2 <;> by_cases hq0 : 0 ≤ q.2
    · exact hmvt_up p ⟨hp, hp0⟩ q ⟨hq, hq0⟩
    · have hq_lt : q.2 < 0 := lt_of_not_ge hq0
      have hp_gt : 0 ≤ p.2 := hp0
      by_cases hp_eq : p.2 = 0
      · exact hmvt_lo p ⟨hp, le_of_eq hp_eq⟩ q ⟨hq, hq_lt.le⟩
      · have hp_pos : 0 < p.2 := lt_of_le_of_ne hp_gt (Ne.symm hp_eq)
        let t : ℝ := (-q.2) / (p.2 - q.2)
        have hden : 0 < p.2 - q.2 := by linarith
        have ht0 : 0 < t := div_pos (by linarith) hden
        have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
        let m : ℝ × ℝ := (1 - t) • q + t • p
        have hm_ball : m ∈ ball (0 : ℝ × ℝ) δ :=
          (convex_ball 0 δ) hq hp (by linarith) ht0.le (by ring)
        have hm2 : m.2 = 0 := by
          change (1 - t) * q.2 + t * p.2 = 0
          dsimp [t]; field_simp [hden.ne']; ring
        have h1 : ‖(G m - L m) - (G q - L q)‖ ≤ 7 * ε * ‖m - q‖ :=
          hmvt_lo q ⟨hq, hq_lt.le⟩ m ⟨hm_ball, hm2.le⟩
        have h2 : ‖(G p - L p) - (G m - L m)‖ ≤ 7 * ε * ‖p - m‖ :=
          hmvt_up m ⟨hm_ball, hm2.ge⟩ p ⟨hp, hp_gt⟩
        have hmq : m - q = t • (p - q) := by
          ext <;> simp [m, smul_eq_mul] <;> ring
        have hpm : p - m = (1 - t) • (p - q) := by
          ext <;> simp [m, smul_eq_mul] <;> ring
        have hnorm_sum : ‖m - q‖ + ‖p - m‖ = ‖q - p‖ := by
          rw [hmq, hpm, norm_smul, norm_smul, Real.norm_of_nonneg ht0.le,
            Real.norm_of_nonneg (by linarith), norm_sub_rev p q]
          ring
        calc ‖(G q - L q) - (G p - L p)‖
            = ‖(G p - L p) - (G q - L q)‖ := norm_sub_rev _ _
          _ = ‖((G p - L p) - (G m - L m)) + ((G m - L m) - (G q - L q))‖ := by
                congr 1; abel
          _ ≤ ‖(G p - L p) - (G m - L m)‖ + ‖(G m - L m) - (G q - L q)‖ := norm_add_le _ _
          _ ≤ 7 * ε * ‖p - m‖ + 7 * ε * ‖m - q‖ := add_le_add h2 h1
          _ = 7 * ε * (‖m - q‖ + ‖p - m‖) := by ring
          _ = 7 * ε * ‖q - p‖ := by rw [hnorm_sum]
    · have hp_lt : p.2 < 0 := lt_of_not_ge hp0
      by_cases hq_eq : q.2 = 0
      · exact hmvt_lo p ⟨hp, hp_lt.le⟩ q ⟨hq, le_of_eq hq_eq⟩
      · have hq_pos : 0 < q.2 := lt_of_le_of_ne hq0 (Ne.symm hq_eq)
        let t : ℝ := (-p.2) / (q.2 - p.2)
        have hden : 0 < q.2 - p.2 := by linarith
        have ht0 : 0 < t := div_pos (by linarith) hden
        have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
        let m : ℝ × ℝ := (1 - t) • p + t • q
        have hm_ball : m ∈ ball (0 : ℝ × ℝ) δ :=
          (convex_ball 0 δ) hp hq (by linarith) ht0.le (by ring)
        have hm2 : m.2 = 0 := by
          change (1 - t) * p.2 + t * q.2 = 0
          dsimp [t]; field_simp [hden.ne']; ring
        have h1 : ‖(G m - L m) - (G p - L p)‖ ≤ 7 * ε * ‖m - p‖ :=
          hmvt_lo p ⟨hp, hp_lt.le⟩ m ⟨hm_ball, hm2.le⟩
        have h2 : ‖(G q - L q) - (G m - L m)‖ ≤ 7 * ε * ‖q - m‖ :=
          hmvt_up m ⟨hm_ball, hm2.ge⟩ q ⟨hq, hq_pos.le⟩
        have hmp : m - p = t • (q - p) := by
          ext <;> simp [m, smul_eq_mul] <;> ring
        have hqm : q - m = (1 - t) • (q - p) := by
          ext <;> simp [m, smul_eq_mul] <;> ring
        have hnorm_sum : ‖m - p‖ + ‖q - m‖ = ‖q - p‖ := by
          rw [hmp, hqm, norm_smul, norm_smul, Real.norm_of_nonneg ht0.le,
            Real.norm_of_nonneg (by linarith)]
          ring
        calc ‖(G q - L q) - (G p - L p)‖
            = ‖((G q - L q) - (G m - L m)) + ((G m - L m) - (G p - L p))‖ := by
                congr 1; abel
          _ ≤ ‖(G q - L q) - (G m - L m)‖ + ‖(G m - L m) - (G p - L p)‖ := norm_add_le _ _
          _ ≤ 7 * ε * ‖q - m‖ + 7 * ε * ‖m - p‖ := add_le_add h2 h1
          _ = 7 * ε * (‖m - p‖ + ‖q - m‖) := by ring
          _ = 7 * ε * ‖q - p‖ := by rw [hnorm_sum]
    · exact hmvt_lo p ⟨hp, le_of_not_ge hp0⟩ q ⟨hq, le_of_not_ge hq0⟩
  have hnhds_pair : (ball (0 : ℝ × ℝ) δ ×ˢ ball (0 : ℝ × ℝ) δ) ∈ 𝓝 ((0, 0) : (ℝ × ℝ) × (ℝ × ℝ)) :=
    prod_mem_nhds (ball_mem_nhds 0 hδ) (ball_mem_nhds 0 hδ)
  filter_upwards [hnhds_pair] with pq hpq
  have hrewrite : G pq.1 - G pq.2 - L (pq.1 - pq.2) = (G pq.1 - L pq.1) - (G pq.2 - L pq.2) := by
    rw [map_sub]; abel
  rw [hrewrite]
  exact hmvt_all pq.2 hpq.2 pq.1 hpq.1

/-- A differentiable curve `(α(u), |α(u)|)` passing through `(0, 0)` must have zero
derivative at `0`. -/
lemma deriv_abs_eq_zero {α β : ℝ → ℝ} {a b : ℝ}
    (hα : HasDerivAt α a 0) (hβ : HasDerivAt β b 0)
    (hα0 : α 0 = 0) (hβ0 : β 0 = 0)
    (heq : ∀ᶠ u in 𝓝 0, β u = |α u|) : a = 0 ∧ b = 0 := by
  have hα_slope : Tendsto (fun u => u⁻¹ * α u) (𝓝[≠] 0) (𝓝 a) := by
    simpa [hα0] using (hasDerivAt_iff_tendsto_slope_zero.mp hα)
  have hβ_slope : Tendsto (fun u => u⁻¹ * β u) (𝓝[≠] 0) (𝓝 b) := by
    simpa [hβ0] using (hasDerivAt_iff_tendsto_slope_zero.mp hβ)
  have hpos : Tendsto (fun u => u⁻¹ * β u) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 |a|) := by
    have hα_pos : Tendsto (fun u => |u⁻¹ * α u|) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 |a|) :=
      (continuous_abs.tendsto a).comp
        (hα_slope.mono_left (nhdsWithin_mono 0 fun _ hu => ne_of_gt hu))
    refine hα_pos.congr' ?_
    filter_upwards [heq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hupos
    have hupos' : 0 < u := hupos
    rw [hu, abs_mul, abs_inv, abs_of_pos hupos']
  have hneg : Tendsto (fun u => u⁻¹ * β u) (𝓝[Iio (0 : ℝ)] 0) (𝓝 (-|a|)) := by
    have hα_neg : Tendsto (fun u => -|u⁻¹ * α u|) (𝓝[Iio (0 : ℝ)] 0) (𝓝 (-|a|)) :=
      (continuous_neg.tendsto |a|).comp
        ((continuous_abs.tendsto a).comp
          (hα_slope.mono_left (nhdsWithin_mono 0 fun _ hu => ne_of_lt hu)))
    refine hα_neg.congr' ?_
    filter_upwards [heq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu huneg
    have huneg' : u < 0 := huneg
    rw [hu, abs_mul, abs_inv, abs_of_neg huneg', inv_neg, neg_mul, neg_neg]
  have : (𝓝[Ioi (0 : ℝ)] 0).NeBot := nhdsGT_neBot (0 : ℝ)
  have : (𝓝[Iio (0 : ℝ)] 0).NeBot := nhdsLT_neBot (0 : ℝ)
  have hβ_pos : Tendsto (fun u => u⁻¹ * β u) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 b) :=
    hβ_slope.mono_left (nhdsWithin_mono 0 fun _ hu => ne_of_gt hu)
  have hβ_neg : Tendsto (fun u => u⁻¹ * β u) (𝓝[Iio (0 : ℝ)] 0) (𝓝 b) :=
    hβ_slope.mono_left (nhdsWithin_mono 0 fun _ hu => ne_of_lt hu)
  have hb_pos : b = |a| := tendsto_nhds_unique hβ_pos hpos
  have hb_neg : b = -|a| := tendsto_nhds_unique hβ_neg hneg
  have ha0 : a = 0 := abs_eq_zero.mp (by linarith)
  exact ⟨ha0, by rw [hb_pos, ha0, abs_zero]⟩

lemma not_C1_wedgeClosure : ¬ IsEmbeddedC1SurfaceWithBoundary wedgeClosure := by
  intro hC1
  have h0mem : (0 : R3) ∈ wedgeClosure := by simp [wedgeClosure]
  obtain ⟨U, W, φ, e, hU, hW, h0W, he, hφ⟩ := hC1 0 h0mem
  let x₀ : ↥(U ∩ halfPlane) := e.symm ⟨0, h0W, h0mem⟩
  have hx₀_mem : x₀.1 ∈ U ∩ halfPlane := x₀.2
  have hφx₀ : φ x₀.1 = 0 := by
    have h := he x₀
    simp only [x₀, Homeomorph.apply_symm_apply] at h
    exact h.symm
  have hx₀2 : 0 ≤ x₀.1.2 := hx₀_mem.2
  rcases lt_or_eq_of_le hx₀2 with hx₀_pos | hx₀_zero
  · -- Interior case: `φ` is `C^1` on an open neighborhood of `x₀.1`
    let U' : Set (ℝ × ℝ) := U ∩ {q | 0 < q.2}
    have hU' : IsOpen U' := hU.inter (isOpen_lt continuous_const continuous_snd)
    have hx₀U' : x₀.1 ∈ U' := ⟨hx₀_mem.1, hx₀_pos⟩
    have hU'sub : U' ⊆ U ∩ halfPlane :=
      inter_subset_inter_right _ fun q hq => (le_of_lt (hq : 0 < q.2) : 0 ≤ q.2)
    have hnhds : U ∩ halfPlane ∈ 𝓝 x₀.1 := Filter.mem_of_superset (hU'.mem_nhds hx₀U') hU'sub
    have hcd : ContDiffAt ℝ 1 φ x₀.1 := (hφ x₀.1 hx₀_mem).1.contDiffAt hnhds
    have hd_within : HasFDerivWithinAt φ (fderiv ℝ φ x₀.1) (U ∩ halfPlane) x₀.1 :=
      (hcd.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    have huniq : UniqueDiffWithinAt ℝ (U ∩ halfPlane) x₀.1 :=
      (hU'.uniqueDiffWithinAt hx₀U').mono hU'sub
    have hfd_eq : fderiv ℝ φ x₀.1 = fderivWithin ℝ φ (U ∩ halfPlane) x₀.1 :=
      (hd_within.fderivWithin huniq).symm
    have hinj : Function.Injective (fderiv ℝ φ x₀.1) := by
      rw [hfd_eq]; exact (hφ x₀.1 hx₀_mem).2
    have hcoord2 : ∀ y ∈ U', (coord2L ∘ φ) y = 0 := by
      intro y hy
      have hmem : (e ⟨y, hU'sub hy⟩ : R3) ∈ W ∩ wedgeClosure := (e ⟨y, hU'sub hy⟩).2
      rw [he ⟨y, hU'sub hy⟩] at hmem
      exact hmem.2.2
    have hc2_deriv : HasFDerivAt (coord2L ∘ φ) (0 : ℝ × ℝ →L[ℝ] ℝ) x₀.1 :=
      (hasFDerivAt_const (0 : ℝ) x₀.1).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU'.mem_nhds hx₀U') hcoord2)
    have hc2_comp : HasFDerivAt (coord2L ∘ φ) (coord2L.comp (fderiv ℝ φ x₀.1)) x₀.1 :=
      coord2L.hasFDerivAt.comp x₀.1 (hcd.differentiableAt one_ne_zero).hasFDerivAt
    have hv2 : ∀ v : ℝ × ℝ, (fderiv ℝ φ x₀.1 v) 2 = 0 := fun v => by
      simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (hc2_comp.unique hc2_deriv)
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := proj2.comp (fderiv ℝ φ x₀.1)
    have hLinj : Function.Injective L := by
      intro u v huv
      apply hinj
      ext i
      fin_cases i
      · exact congrArg Prod.fst huv
      · exact congrArg Prod.snd huv
      · simp; rw [hv2 u, hv2 v]
    have hstrict0 : HasStrictFDerivAt (proj2 ∘ φ) (fderiv ℝ (proj2 ∘ φ) x₀.1) x₀.1 :=
      (proj2.contDiff.contDiffAt.comp x₀.1 hcd).hasStrictFDerivAt one_ne_zero
    have hfd_comp : fderiv ℝ (proj2 ∘ φ) x₀.1 = L :=
      (proj2.hasFDerivAt.comp x₀.1 (hcd.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    have hstrict : HasStrictFDerivAt (proj2 ∘ φ) L x₀.1 := hfd_comp ▸ hstrict0
    let L_equiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := cleOfInjective L hLinj
    have hstrict' : HasStrictFDerivAt (proj2 ∘ φ) (L_equiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) x₀.1 := hstrict
    let F_int := hstrict'.toOpenPartialHomeomorph (proj2 ∘ φ)
    have hx₀_src : x₀.1 ∈ F_int.source := hstrict'.mem_toOpenPartialHomeomorph_source
    have h0_tgt : (0 : ℝ × ℝ) ∈ F_int.target := by
      have hsrc := F_int.map_source hx₀_src
      have hFx : F_int x₀.1 = (0 : ℝ × ℝ) := by
        change (proj2 ∘ φ) x₀.1 = 0
        simp [hφx₀]
      rwa [← hFx]
    have hsymm_cont : ContinuousAt F_int.symm (0 : ℝ × ℝ) :=
      F_int.continuousOn_symm.continuousAt (F_int.open_target.mem_nhds h0_tgt)
    have hsymm_val : F_int.symm (0 : ℝ × ℝ) = x₀.1 := by
      have hFx : F_int x₀.1 = (0 : ℝ × ℝ) := by
        change (proj2 ∘ φ) x₀.1 = 0
        simp [hφx₀]
      rw [← hFx]
      exact F_int.left_inv hx₀_src
    have hpre_U' : F_int.symm ⁻¹' U' ∈ 𝓝 (0 : ℝ × ℝ) :=
      hsymm_cont.preimage_mem_nhds (by rw [hsymm_val]; exact hU'.mem_nhds hx₀U')
    have hmem_tgt : F_int.target ∩ F_int.symm ⁻¹' U' ∈ 𝓝 (0 : ℝ × ℝ) :=
      Filter.inter_mem (F_int.open_target.mem_nhds h0_tgt) hpre_U'
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hmem_tgt
    have hneg_mem : (0, -(δ / 2)) ∈ F_int.target ∩ F_int.symm ⁻¹' U' := by
      apply hδ_sub
      rw [mem_ball_zero_iff, Prod.norm_def]
      simp [abs_of_pos hδ, hδ]
    let q : ℝ × ℝ := F_int.symm (0, -(δ / 2))
    have hqU' : q ∈ U' := hneg_mem.2
    have hq_eq : (proj2 ∘ φ) q = (0, -(δ / 2)) := by
      have hright := F_int.right_inv hneg_mem.1
      simpa [F_int, q] using hright
    have hmemW : (e ⟨q, hU'sub hqU'⟩ : R3) ∈ W ∩ wedgeClosure := (e ⟨q, hU'sub hqU'⟩).2
    rw [he ⟨q, hU'sub hqU'⟩] at hmemW
    have hq1_le : |φ q 0| ≤ φ q 1 := hmemW.2.1
    have hq1_eq : φ q 1 = -(δ / 2) := congrArg Prod.snd hq_eq
    linarith [abs_nonneg (φ q 0)]
  · -- Boundary case: `x₀.1.2 = 0`
    let ψ : ℝ × ℝ → R3 := fun q => φ (x₀.1 + q)
    let U₀ : Set (ℝ × ℝ) := (fun q => x₀.1 + q) ⁻¹' U
    have hU₀ : IsOpen U₀ := hU.preimage (continuous_const.add continuous_id)
    have h0U₀ : (0 : ℝ × ℝ) ∈ U₀ := by simpa [U₀] using hx₀_mem.1
    obtain ⟨r, hr, hrU₀⟩ := Metric.isOpen_iff.mp hU₀ 0 h0U₀
    let s₀ : Set (ℝ × ℝ) := ball 0 r ∩ halfPlane
    have hs₀_unique : UniqueDiffOn ℝ s₀ := uniqueDiffOn_ball_inter_halfPlane r hr
    have h0s₀ : (0 : ℝ × ℝ) ∈ s₀ := ⟨mem_ball_self hr, show (0 : ℝ) ≤ (0 : ℝ × ℝ).2 from le_rfl⟩
    let g : ℝ × ℝ → ℝ × ℝ := proj2 ∘ ψ
    have hs₀_sub : ∀ q ∈ s₀, x₀.1 + q ∈ U ∩ halfPlane := by
      intro q hq
      refine ⟨hrU₀ hq.1, ?_⟩
      change 0 ≤ (x₀.1 + q).2
      have hq2 : 0 ≤ q.2 := hq.2
      simp [← hx₀_zero, hq2]
    have hψ_cd : ContDiffOn ℝ 1 ψ s₀ := by
      intro q hq
      have hshift : ContDiffWithinAt ℝ 1 (fun z : ℝ × ℝ => x₀.1 + z) s₀ q :=
        (contDiff_const.add contDiff_id).contDiffWithinAt
      exact (hφ (x₀.1 + q) (hs₀_sub q hq)).1.comp q hshift (fun z hz => hs₀_sub z hz)
    have hg_cd : ContDiffOn ℝ 1 g s₀ :=
      fun q hq => proj2.contDiff.contDiffWithinAt.comp q (hψ_cd q hq) (mapsTo_univ _ _)
    have hg_deriv : ∀ q ∈ s₀, HasFDerivWithinAt g (fderivWithin ℝ g s₀ q) s₀ q :=
      fun q hq => ((hg_cd q hq).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    have hg_cont : ContinuousOn (fderivWithin ℝ g s₀) s₀ :=
      hg_cd.continuousOn_fderivWithin hs₀_unique le_rfl
    let Lψ := fderivWithin ℝ ψ s₀ 0
    have hψ_diff0 : HasFDerivWithinAt ψ Lψ s₀ 0 :=
      ((hψ_cd 0 h0s₀).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    have hφ_diff0 : HasFDerivWithinAt φ (fderivWithin ℝ φ (U ∩ halfPlane) x₀.1) (U ∩ halfPlane) (x₀.1 + 0) := by
      simpa using ((hφ x₀.1 hx₀_mem).1.differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    have hshift0 : HasFDerivWithinAt (fun z : ℝ × ℝ => x₀.1 + z) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) s₀ 0 :=
      ((hasFDerivAt_id (0 : ℝ × ℝ)).const_add x₀.1).hasFDerivWithinAt
    have hψ_match : HasFDerivWithinAt ψ (fderivWithin ℝ φ (U ∩ halfPlane) x₀.1) s₀ 0 := by
      have hcomp := hφ_diff0.comp 0 hshift0 (fun z hz => hs₀_sub z hz)
      rw [ContinuousLinearMap.comp_id] at hcomp
      exact hcomp
    have hLψ_eq : Lψ = fderivWithin ℝ φ (U ∩ halfPlane) x₀.1 :=
      hψ_match.fderivWithin (hs₀_unique 0 h0s₀)
    have hLψ_inj : Function.Injective Lψ := by
      rw [hLψ_eq]; exact (hφ x₀.1 hx₀_mem).2
    have hc2_s₀ : ∀ q ∈ s₀, (coord2L ∘ ψ) q = 0 := by
      intro q hq
      have hmem : (e ⟨x₀.1 + q, hs₀_sub q hq⟩ : R3) ∈ W ∩ wedgeClosure :=
        (e ⟨x₀.1 + q, hs₀_sub q hq⟩).2
      rw [he ⟨x₀.1 + q, hs₀_sub q hq⟩] at hmem
      exact hmem.2.2
    have hc2_d0 : HasFDerivWithinAt (coord2L ∘ ψ) (0 : ℝ × ℝ →L[ℝ] ℝ) s₀ 0 :=
      (hasFDerivWithinAt_const (0 : ℝ) (0 : ℝ × ℝ) s₀).congr hc2_s₀ (hc2_s₀ 0 h0s₀)
    have hc2_d1 : HasFDerivWithinAt (coord2L ∘ ψ) (coord2L.comp Lψ) s₀ 0 :=
      coord2L.hasFDerivAt.comp_hasFDerivWithinAt 0 hψ_diff0
    have hLψ_v2 : ∀ v : ℝ × ℝ, (Lψ v) 2 = 0 := fun v => by
      have heq0 : coord2L.comp Lψ = 0 :=
        (hc2_d1.fderivWithin (hs₀_unique 0 h0s₀)).symm.trans (hc2_d0.fderivWithin (hs₀_unique 0 h0s₀))
      simpa using congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M v) heq0
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderivWithin ℝ g s₀ 0
    have hL_comp : L = proj2.comp Lψ :=
      (proj2.hasFDerivAt.comp_hasFDerivWithinAt 0 hψ_diff0).fderivWithin (hs₀_unique 0 h0s₀)
    have hL_inj : Function.Injective L := by
      rw [hL_comp]
      intro u v huv
      apply hLψ_inj
      ext i
      fin_cases i
      · exact congrArg Prod.fst huv
      · exact congrArg Prod.snd huv
      · simp; rw [hLψ_v2 u, hLψ_v2 v]
    let G : ℝ × ℝ → ℝ × ℝ := hestenes g
    have hG_strict : HasStrictFDerivAt G L 0 :=
      hestenes_hasStrictFDerivAt g hr hg_deriv hg_cont
    let L_equiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := cleOfInjective L hL_inj
    have hG_strict' : HasStrictFDerivAt G (L_equiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 := hG_strict
    let F := hG_strict'.toOpenPartialHomeomorph G
    have h0F : (0 : ℝ × ℝ) ∈ F.source := hG_strict'.mem_toOpenPartialHomeomorph_source
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.isOpen_iff.mp F.open_source 0 h0F
    let δ₀ : ℝ := min δ₂ r
    have hδ₀ : 0 < δ₀ := lt_min hδ₂ hr
    have hG_inj : Set.InjOn G (ball 0 δ₀) :=
      F.injOn.mono (fun z hz => hδ₂_sub (mem_ball_zero_iff.mpr (lt_of_lt_of_le (mem_ball_zero_iff.mp hz) (min_le_left _ _))))
    have hG_cont : ContinuousOn G (ball 0 δ₀) :=
      F.continuousOn.mono (fun z hz => hδ₂_sub (mem_ball_zero_iff.mpr (lt_of_lt_of_le (mem_ball_zero_iff.mp hz) (min_le_left _ _))))
    have hbdry : ∀ u ∈ Ioo (-δ₀) δ₀, (g (u, 0)).2 = |(g (u, 0)).1| := by
      classical
      intro u hu
      have hu_ball : (u, 0) ∈ ball (0 : ℝ × ℝ) δ₀ := by
        rw [mem_ball_zero_iff, Prod.norm_def]
        simp [abs_lt.mpr hu]
      have hu_s₀ : (u, 0) ∈ s₀ :=
        ⟨mem_ball_zero_iff.mpr (lt_of_lt_of_le (mem_ball_zero_iff.mp hu_ball) (min_le_right _ _)),
          show (0 : ℝ) ≤ (u, 0).2 from le_rfl⟩
      have hψu_mem : (e ⟨x₀.1 + (u, 0), hs₀_sub _ hu_s₀⟩ : R3) ∈ W ∩ wedgeClosure :=
        (e ⟨x₀.1 + (u, 0), hs₀_sub _ hu_s₀⟩).2
      rw [he ⟨x₀.1 + (u, 0), hs₀_sub _ hu_s₀⟩] at hψu_mem
      have hψu2 : (ψ (u, 0)) 2 = 0 := hψu_mem.2.2
      have hemb_eq : embed2L (g (u, 0)) = ψ (u, 0) := by
        ext i; fin_cases i <;> simp [g, hψu2]
      have hψu_le : |ψ (u, 0) 0| ≤ ψ (u, 0) 1 := hψu_mem.2.1
      have hg_le : |(g (u, 0)).1| ≤ (g (u, 0)).2 := by simpa [g] using hψu_le
      refine le_antisymm ?_ hg_le
      by_contra hlt
      have hg_lt : |(g (u, 0)).1| < (g (u, 0)).2 := lt_of_not_ge hlt
      have hG_tendsto : Tendsto (fun t : ℝ => G (u, -t)) (𝓝[>] (0 : ℝ)) (𝓝 (g (u, 0))) := by
        have hq_tend : Tendsto (fun t : ℝ => (u, -t)) (𝓝[>] (0 : ℝ)) (𝓝 (u, (0 : ℝ))) := by
          have h0 : Tendsto (fun t : ℝ => (u, -t)) (𝓝 (0 : ℝ)) (𝓝 (u, -(0 : ℝ))) :=
            (continuous_const.prodMk continuous_neg).continuousAt.tendsto
          have h0' : Tendsto (fun t : ℝ => (u, -t)) (𝓝 (0 : ℝ)) (𝓝 (u, (0 : ℝ))) := by
            simpa only [neg_zero] using h0
          exact h0'.mono_left nhdsWithin_le_nhds
        have hG_at : ContinuousAt G (u, (0 : ℝ)) :=
          hG_cont.continuousAt (isOpen_ball.mem_nhds hu_ball)
        have hG0u : G (u, (0 : ℝ)) = g (u, 0) := if_pos (le_refl 0)
        rw [← hG0u]
        exact hG_at.tendsto.comp hq_tend
      have hopen_wedge : IsOpen {q : ℝ × ℝ | |q.1| < q.2} :=
        isOpen_lt (continuous_abs.comp continuous_fst) continuous_snd
      have hopen_embed : IsOpen (embed2L ⁻¹' W) := hW.preimage embed2L.continuous
      have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (u, -t) ∈ ball (0 : ℝ × ℝ) δ₀ := by
        have hcont_m : Continuous (fun t : ℝ => (u, -t)) := continuous_const.prodMk continuous_neg
        have hmem_m : (u, -(0 : ℝ)) ∈ ball (0 : ℝ × ℝ) δ₀ := by simpa using hu_ball
        have hpre : (fun t : ℝ => (u, -t)) ⁻¹' ball (0 : ℝ × ℝ) δ₀ ∈ 𝓝 (0 : ℝ) :=
          hcont_m.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hmem_m)
        exact nhdsWithin_le_nhds hpre
      have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |((G (u, -t)).1)| < (G (u, -t)).2 :=
        hG_tendsto (hopen_wedge.mem_nhds hg_lt)
      have hev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), embed2L (G (u, -t)) ∈ W := by
        have hemb_tend : Tendsto (fun t : ℝ => embed2L (G (u, -t))) (𝓝[>] (0 : ℝ)) (𝓝 (ψ (u, 0))) := by
          rw [← hemb_eq]
          exact embed2L.continuous.continuousAt.tendsto.comp hG_tendsto
        exact hemb_tend (hW.mem_nhds hψu_mem.1)
      have hev_tpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      have hev_ball : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          ∃ p : ↥(W ∩ wedgeClosure), p.1 = embed2L (G (u, -t)) ∧ (e.symm p).1 - x₀.1 ∈ ball (0 : ℝ × ℝ) δ₀ := by
        let qmap : ℝ × ℝ → ↥(W ∩ wedgeClosure) := fun w =>
          if hw : w ∈ {q | |q.1| < q.2} ∩ (embed2L ⁻¹' W) then
            ⟨embed2L w, ⟨hw.2, ⟨by simpa using hw.1.le, by simp⟩⟩⟩
          else ⟨ψ (u, 0), hψu_mem⟩
        have hq_cont : ContinuousAt qmap (g (u, 0)) := by
          have hnhd_q : {q | |q.1| < q.2} ∩ (embed2L ⁻¹' W) ∈ 𝓝 (g (u, 0)) :=
            (hopen_wedge.inter hopen_embed).mem_nhds ⟨hg_lt, by simpa [hemb_eq] using hψu_mem.1⟩
          rw [Metric.continuousAt_iff]
          intro ε hε
          obtain ⟨δq, hδq, hδq_ball⟩ := Metric.mem_nhds_iff.mp hnhd_q
          obtain ⟨δe, hδe, hδe_dist⟩ := Metric.continuousAt_iff.mp embed2L.continuous.continuousAt ε hε
          refine ⟨min δq δe, lt_min hδq hδe, fun {w} hw => ?_⟩
          have hw_nhd : w ∈ {q | |q.1| < q.2} ∩ (embed2L ⁻¹' W) :=
            hδq_ball (lt_of_lt_of_le hw (min_le_left _ _))
          have hg_nhd : g (u, 0) ∈ {q | |q.1| < q.2} ∩ (embed2L ⁻¹' W) :=
            ⟨hg_lt, by simpa [hemb_eq] using hψu_mem.1⟩
          change dist (qmap w) (qmap (g (u, 0))) < ε
          rw [Subtype.dist_eq]
          dsimp only [qmap]
          rw [dif_pos hw_nhd, dif_pos hg_nhd]
          exact hδe_dist (lt_of_lt_of_le hw (min_le_right _ _))
        have he_cont : ContinuousAt (fun w => (e.symm (qmap w)).1 - x₀.1) (g (u, 0)) :=
          ((continuous_subtype_val.continuousAt.comp (e.symm.continuous.continuousAt.comp hq_cont)).sub
            continuousAt_const)
        have he_val : (e.symm (qmap (g (u, 0)))).1 - x₀.1 = (u, 0) := by
          have hq0 : qmap (g (u, 0)) = ⟨ψ (u, 0), hψu_mem⟩ := by
            apply Subtype.ext
            have hw : g (u, 0) ∈ {q | |q.1| < q.2} ∩ (embed2L ⁻¹' W) :=
              ⟨hg_lt, by simpa [hemb_eq] using hψu_mem.1⟩
            dsimp only [qmap]
            rw [dif_pos hw]
            exact hemb_eq
          rw [hq0]
          have hsym : e.symm ⟨ψ (u, 0), hψu_mem⟩ = ⟨x₀.1 + (u, 0), hs₀_sub _ hu_s₀⟩ := by
            apply e.injective
            rw [Homeomorph.apply_symm_apply]
            apply Subtype.ext
            exact (he ⟨x₀.1 + (u, 0), hs₀_sub _ hu_s₀⟩).symm
          simp [hsym]
        have he_nhds : (fun w => (e.symm (qmap w)).1 - x₀.1) ⁻¹' ball (0 : ℝ × ℝ) δ₀ ∈ 𝓝 (g (u, 0)) :=
          he_cont.preimage_mem_nhds (by rw [he_val]; exact isOpen_ball.mem_nhds hu_ball)
        filter_upwards [hev2, hev3, hG_tendsto he_nhds] with t ht2 ht3 ht_nhd
        have hwt : G (u, -t) ∈ {q | |q.1| < q.2} ∩ (embed2L ⁻¹' W) := ⟨ht2, ht3⟩
        refine ⟨qmap (G (u, -t)), ?_, ht_nhd⟩
        dsimp only [qmap]
        rw [dif_pos hwt]
      obtain ⟨t, ht_ball, _, _, ht_pos, p, hp_eq, hy_ball⟩ :=
        (hev1.and (hev2.and (hev3.and (hev_tpos.and hev_ball)))).exists
      let y : ℝ × ℝ := (e.symm p).1 - x₀.1
      have hy_half : y ∈ halfPlane := by
        have hy2 : 0 ≤ (e.symm p).1.2 := (e.symm p).2.2
        change 0 ≤ (e.symm p).1.2 - x₀.1.2
        linarith [hx₀_zero]
      have hGy : G y = G (u, -t) := by
        have hepy : ψ y = p.1 := by
          have h1 : x₀.1 + y = (e.symm p).1 := by dsimp [y]; abel
          have h2 : (e (e.symm p) : R3) = φ (e.symm p).1 := he (e.symm p)
          rw [Homeomorph.apply_symm_apply] at h2
          simp [ψ, h1, ← h2]
        rw [show G y = g y from if_pos hy_half]
        simp [g, hepy, hp_eq]
      have hy_eq : y = (u, -t) := hG_inj hy_ball ht_ball hGy
      have h0_le : 0 ≤ (-t : ℝ) := by
        have : (u, -t) ∈ halfPlane := hy_eq ▸ hy_half
        exact this
      linarith
    have hG_diff0 : HasFDerivAt G L 0 := hG_strict.hasFDerivAt
    let line0 : ℝ → ℝ × ℝ := fun u => (u, 0)
    have hline0 : HasDerivAt line0 (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) 0)
    have hG_diff0' : HasFDerivAt G L (line0 (0 : ℝ)) := hG_diff0
    have hcomp0 : HasDerivAt (G ∘ line0) (L (1, 0)) (0 : ℝ) :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hG_diff0' hline0
    have hα : HasDerivAt (fun u => (G (u, 0)).1) (L (1, 0)).1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hcomp0
    have hβ : HasDerivAt (fun u => (G (u, 0)).2) (L (1, 0)).2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hcomp0
    have hg0 : g (0, 0) = (0, 0) := by
      have hψ0 : ψ (0, 0) = 0 := by
        change φ (x₀.1 + (0, 0)) = 0
        rw [show x₀.1 + (0, 0) = x₀.1 from add_zero x₀.1]
        exact hφx₀
      simp [g, hψ0]
    have hG01 : (G (0, 0)).1 = 0 := by simp [G, hestenes, hg0]
    have hG02 : (G (0, 0)).2 = 0 := by simp [G, hestenes, hg0]
    have hev_abs : ∀ᶠ u in 𝓝 (0 : ℝ), (G (u, 0)).2 = |(G (u, 0)).1| := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ₀) hδ₀] with u hu
      simpa [G, hestenes] using hbdry u hu
    have hzero := deriv_abs_eq_zero hα hβ hG01 hG02 hev_abs
    have hL10 : L (1, 0) = 0 := Prod.ext hzero.1 hzero.2
    have h10 : (1, 0) = (0 : ℝ × ℝ) := hL_inj (by simpa using hL10)
    exact one_ne_zero (congrArg Prod.fst h10)

end OMA.S_mo_464331

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464331.main) := by
  intro hmain
  exact OMA.S_mo_464331.not_C1_wedgeClosure
    (by
      rw [← OMA.S_mo_464331.closure_wedgeS]
      exact hmain OMA.S_mo_464331.wedgeS (fun _ => OMA.S_mo_464331.e3Vec)
        OMA.S_mo_464331.wedgeS_nonempty OMA.S_mo_464331.wedgeS_isConnected
        OMA.S_mo_464331.wedgeS_oriented OMA.S_mo_464331.wedgeClosure_C0
        ⟨fun _ => OMA.S_mo_464331.e3Vec, continuous_const, fun _ => rfl⟩)
