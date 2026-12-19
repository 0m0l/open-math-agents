import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1
import Mathlib.Tactic

/-!
# Coordinate-permutation symmetry for the generic periodic Navier–Stokes step

Step `NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H1.R1.H2` asks for the
global-existence / blow-up dichotomy at viscosity `1` for smooth divergence-free `1`-periodic
initial data that are *not* invariant under translations in the third coordinate (and lie outside
the solved Beltrami and multi-mode shear classes).

Such data may still be invariant along the first or the second coordinate axis. This file proves
that these two classes are solved by the `x₃`-invariant case, using the symmetry of the periodic
Navier–Stokes system under permutations of coordinates.

**Proved here (transport lemma).** Let `σ : ℝ³ ≃ₗᵢ[ℝ] ℝ³` be a linear isometry whose inverse maps
every standard basis vector to a standard basis vector. If `(v, p)` is a global smooth periodic
solution with data `u₀`, then
`ṽ (x, t) = σ (v (σ⁻¹ x, t))`, `p̃ (x, t) = p (σ⁻¹ x, t)` is a global smooth periodic solution with
data `σ ∘ u₀ ∘ σ⁻¹`:
* time derivative and convective term: `σ` is a continuous linear equivalence, so
  `∂ₜ ṽ = σ ∂ₜ v` and `Dṽ (x) = σ ∘ Dv (σ⁻¹ x) ∘ σ⁻¹`, hence `(ṽ · ∇) ṽ = σ ((v · ∇) v)`;
* Laplacian: `Δ (σ ∘ f) = σ ∘ Δ f`, and `Δ (f ∘ σ⁻¹) = (Δ f) ∘ σ⁻¹` by evaluating the Laplacian
  in the orthonormal basis `σ (eᵢ)`;
* gradient: `∇ (q ∘ σ⁻¹) = σ (∇ q ∘ σ⁻¹)` via the Riesz representation and `⟪σ a, σ b⟫ = ⟪a, b⟫`;
* divergence: `tr (σ ∘ A ∘ σ⁻¹) = tr A`;
* smoothness is preserved by composition with linear maps, and `1`-periodicity is preserved
  because `σ⁻¹ eᵢ = eⱼ`.
The initial-data conditions (smooth, divergence-free, `1`-periodic) are transported in the same way.

**Reduction.** If `u₀` is invariant along `e₀` (resp. `e₁`), the swap `σ` of the coordinates
`0 ↔ 2` (resp. `1 ↔ 2`) turns `σ ∘ u₀ ∘ σ⁻¹` into `x₃`-invariant data; `H1` (the `x₃`-invariant
global existence statement) gives a solution for it, and transporting back by `σ⁻¹` gives a
global solution for `u₀`, i.e. the first alternative of the dichotomy.

* `H1`: global smooth periodic existence at viscosity `1` for `x₃`-invariant data;
* `H2`: the dichotomy for data invariant along none of the three coordinate axes, outside the
  Beltrami and multi-mode shear classes.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1_H2_R1

open NavierStokes Set InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

private theorem grad_inner' (f : ℝ³ → ℝ) (x d : ℝ³) :
    ⟪d, gradient f x⟫_ℝ = fderiv ℝ f x d := by
  rw [real_inner_comm]
  exact toDual_symm_apply

private theorem fderiv_conj (σ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (f : ℝ³ → ℝ³) (x d : ℝ³) :
    fderiv ℝ (fun y => σ (f (σ.symm y))) x d = σ (fderiv ℝ f (σ.symm x) (σ.symm d)) := by
  have h1 : (fun y => σ (f (σ.symm y))) =
      σ.toContinuousLinearEquiv ∘ (f ∘ σ.symm.toContinuousLinearEquiv) := rfl
  rw [h1, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
  rfl

private theorem fderiv_conj_scalar (σ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (q : ℝ³ → ℝ) (x d : ℝ³) :
    fderiv ℝ (fun y => q (σ.symm y)) x d = fderiv ℝ q (σ.symm x) (σ.symm d) := by
  have h1 : (fun y => q (σ.symm y)) = q ∘ σ.symm.toContinuousLinearEquiv := rfl
  rw [h1, ContinuousLinearEquiv.comp_right_fderiv]
  rfl

private theorem grad_conj (σ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (q : ℝ³ → ℝ) (x : ℝ³) :
    gradient (fun y => q (σ.symm y)) x = σ (gradient q (σ.symm x)) := by
  apply ext_inner_left ℝ
  intro d
  rw [grad_inner', fderiv_conj_scalar, ← grad_inner']
  conv_rhs => rw [show d = σ (σ.symm d) from (σ.apply_symm_apply d).symm]
  rw [LinearIsometryEquiv.inner_map_map]

private theorem lap_right (σ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (f : ℝ³ → ℝ³) (hf : ContDiff ℝ 2 f) (x : ℝ³) :
    Δ (fun y => f (σ.symm y)) x = Δ f (σ.symm x) := by
  have hc : (fun y => f (σ.symm y)) =
      f ∘ (σ.symm.toContinuousLinearEquiv : ℝ³ →L[ℝ] ℝ³) := rfl
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ ((EuclideanSpace.basisFun (Fin 3) ℝ).map σ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only
  rw [hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hf _ (by norm_num)]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;> simp [OrthonormalBasis.map_apply]

private theorem lap_conj (σ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (f : ℝ³ → ℝ³) (hf : ContDiff ℝ 2 f) (x : ℝ³) :
    Δ (fun y => σ (f (σ.symm y))) x = σ (Δ f (σ.symm x)) := by
  have h1 : (fun y => σ (f (σ.symm y))) =
      σ.toContinuousLinearEquiv ∘ (fun y => f (σ.symm y)) := rfl
  rw [h1, laplacian_CLE_comp_left]
  show σ (Δ (fun y => f (σ.symm y)) x) = σ (Δ f (σ.symm x))
  rw [lap_right σ f hf x]

private theorem div_conj (σ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (f : ℝ³ → ℝ³) (x : ℝ³) :
    ∇⬝ (fun y => σ (f (σ.symm y))) x = ∇⬝ f (σ.symm x) := by
  unfold divergence
  rw [← LinearMap.trace_conj' ((fderiv ℝ f (σ.symm x)) : ℝ³ →ₗ[ℝ] ℝ³) σ.toLinearEquiv]
  congr 1
  refine LinearMap.ext fun d => ?_
  rw [LinearEquiv.conj_apply]
  simp only [ContinuousLinearMap.coe_coe, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply]
  rw [fderiv_conj]
  rfl

private theorem dt_conj (σ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (g : ℝ → ℝ³) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    derivWithin (fun s => σ (g s)) (Ici 0) t = σ (derivWithin g (Ici 0) t) := by
  have h := LinearIsometryEquiv.comp_fderivWithin σ (f := g) ((uniqueDiffOn_Ici 0) t ht)
  rw [← fderivWithin_derivWithin, ← fderivWithin_derivWithin]
  rw [show (fun s => σ (g s)) = σ ∘ g from rfl, h]
  rfl

private theorem slice_x {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : ℝ³ → ℝ → F}
    (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0)) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    ContDiff ℝ ∞ (w · t) := by
  have : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿w) (x, t)) univ :=
    hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨mem_univ _, ht⟩)
  exact contDiffOn_univ.mp this

private theorem smooth_conj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (σ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {w : ℝ³ → ℝ → F} (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0)) :
    ContDiffOn ℝ ∞ (↿(fun x t => w (σ.symm x) t)) (univ ×ˢ Ici 0) := by
  have hΦ : ContDiff ℝ ∞ (fun q : ℝ³ × ℝ => (σ.symm q.1, q.2)) :=
    ((σ.symm.toContinuousLinearEquiv : ℝ³ →L[ℝ] ℝ³).contDiff.comp contDiff_fst).prodMk
      contDiff_snd
  exact hw.comp hΦ.contDiffOn (fun q hq => ⟨mem_univ _, hq.2⟩)

private theorem per_conj {α : Type*} (σ : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hσ : ∀ i, ∃ j, σ.symm (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single j 1)
    (g : ℝ³ → α) (hg : IsOnePeriodic g) : IsOnePeriodic (fun x => g (σ.symm x)) := by
  intro x i
  obtain ⟨j, hj⟩ := hσ i
  show g (σ.symm (x + EuclideanSpace.single i 1)) = g (σ.symm x)
  rw [map_add, hj, hg]

private theorem init_conj (σ : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hσ : ∀ i, ∃ j, σ.symm (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single j 1)
    {u₀ : ℝ³ → ℝ³} (hu : InitialVelocityConditionPeriodic u₀) :
    InitialVelocityConditionPeriodic (fun x => σ (u₀ (σ.symm x))) where
  div_free x := by
    rw [div_conj]
    exact hu.div_free _
  smooth := (σ.toContinuousLinearEquiv : ℝ³ →L[ℝ] ℝ³).contDiff.comp
    (hu.smooth.comp (σ.symm.toContinuousLinearEquiv : ℝ³ →L[ℝ] ℝ³).contDiff)
  isOnePeriodic := per_conj σ hσ (fun y => σ (u₀ y)) (fun y i => by
    show σ (u₀ (y + EuclideanSpace.single i 1)) = σ (u₀ y)
    rw [hu.isOnePeriodic y i])

private theorem transfer (σ : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hσ : ∀ i, ∃ j, σ.symm (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single j 1)
    {u₀ : ℝ³ → ℝ³} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothnessPeriodic 1 u₀ 0 v p) :
    NavierStokesExistenceAndSmoothnessPeriodic 1 (fun x => σ (u₀ (σ.symm x))) 0
      (fun x t => σ (v (σ.symm x) t)) (fun x t => p (σ.symm x) t) where
  navier_stokes := by
    intro x t ht
    have ht' : t ∈ Ici (0 : ℝ) := ht
    have hA := h.navier_stokes (σ.symm x) t ht
    have hv2 : ContDiff ℝ 2 (v · t) :=
      (slice_x h.velocity_smooth ht').of_le (WithTop.coe_le_coe.mpr le_top)
    simp only [one_smul, Pi.zero_apply, add_zero] at hA ⊢
    rw [dt_conj σ (fun s => v (σ.symm x) s) ht', fderiv_conj σ (v · t) x,
      lap_conj σ (v · t) hv2 x, grad_conj σ (p · t) x, LinearIsometryEquiv.symm_apply_apply,
      ← map_add, ← map_sub, hA]
  div_free := by
    intro x t ht
    exact (div_conj σ (v · t) x).trans (h.div_free _ t ht)
  initial_condition := by
    intro x
    show σ (v (σ.symm x) 0) = σ (u₀ (σ.symm x))
    rw [h.initial_condition]
  velocity_smooth := by
    have hs := smooth_conj σ h.velocity_smooth
    have he : (↿(fun x t => σ (v (σ.symm x) t))) =
        (σ.toContinuousLinearEquiv : ℝ³ →L[ℝ] ℝ³) ∘ (↿(fun x t => v (σ.symm x) t)) := rfl
    rw [he]
    exact (σ.toContinuousLinearEquiv : ℝ³ →L[ℝ] ℝ³).contDiff.comp_contDiffOn hs
  pressure_smooth := smooth_conj σ h.pressure_smooth
  isOnePeriodic_velocity := by
    intro t ht
    exact per_conj σ hσ (fun y => σ (v y t)) (fun y i => by
      exact congrArg σ (h.isOnePeriodic_velocity t ht y i))
  isOnePeriodic_pressure := by
    intro t ht
    exact per_conj σ hσ (fun y => p y t) (h.isOnePeriodic_pressure t ht)

private noncomputable def sw (a : Fin 3) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a 2)

private theorem sw_single (a i : Fin 3) :
    sw a (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single (Equiv.swap a 2 i) 1 :=
  EuclideanSpace.piLpCongrLeft_single _ _ _

private theorem sw_symm_single (a i : Fin 3) :
    (sw a).symm (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single (Equiv.swap a 2 i) 1 := by
  unfold sw
  rw [LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_swap]
  exact EuclideanSpace.piLpCongrLeft_single _ _ _

/-- Global existence for axis-invariant data from the `x₃`-invariant case. -/
private theorem axis_case
    (h1 : ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
      (∀ x : ℝ³, ∀ s : ℝ, u₀ (x + s • EuclideanSpace.single ⟨2, by decide⟩ 1) = u₀ x) →
      ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 u₀ 0 v p)
    (a : Fin 3) {u₀ : ℝ³ → ℝ³} (hu₀ : InitialVelocityConditionPeriodic u₀)
    (hinv : ∀ x : ℝ³, ∀ s : ℝ, u₀ (x + s • EuclideanSpace.single a 1) = u₀ x) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 u₀ 0 v p := by
  have hσ : ∀ i, ∃ j, (sw a).symm (EuclideanSpace.single i (1 : ℝ)) =
      EuclideanSpace.single j 1 := fun i => ⟨Equiv.swap a 2 i, sw_symm_single a i⟩
  have hσ' : ∀ i, ∃ j, (sw a).symm.symm (EuclideanSpace.single i (1 : ℝ)) =
      EuclideanSpace.single j 1 := fun i => ⟨Equiv.swap a 2 i, by
        rw [LinearIsometryEquiv.symm_symm, sw_single]⟩
  have hinit := init_conj (sw a) hσ hu₀
  have hz : ∀ x : ℝ³, ∀ s : ℝ, (fun x => sw a (u₀ ((sw a).symm x)))
      (x + s • EuclideanSpace.single ⟨2, by decide⟩ 1) =
        (fun x => sw a (u₀ ((sw a).symm x))) x := by
    intro x s
    show sw a (u₀ ((sw a).symm (x + s • EuclideanSpace.single (2 : Fin 3) 1))) =
      sw a (u₀ ((sw a).symm x))
    rw [map_add, map_smul, sw_symm_single, Equiv.swap_apply_right, hinv]
  obtain ⟨v, p, hv⟩ := h1 _ hinit hz
  have hT := transfer (sw a).symm hσ' hv
  have heq : (fun x => (sw a).symm ((sw a) (u₀ ((sw a).symm ((sw a).symm.symm x))))) = u₀ := by
    funext x
    simp
  rw [heq] at hT
  exact ⟨_, _, hT⟩

/-- Global smooth existence for `x₃`-invariant periodic data at viscosity `1`. -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    (∀ x : ℝ³, ∀ s : ℝ, u₀ (x + s • EuclideanSpace.single ⟨2, by decide⟩ 1) = u₀ x) →
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 u₀ 0 v p

/-- The global-existence / blow-up dichotomy for data invariant along none of the coordinate
axes and outside the Beltrami and multi-mode shear classes. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ¬ (∀ x : ℝ³, ∀ s : ℝ, u₀ (x + s • EuclideanSpace.single ⟨0, by decide⟩ 1) = u₀ x) →
    ¬ (∀ x : ℝ³, ∀ s : ℝ, u₀ (x + s • EuclideanSpace.single ⟨1, by decide⟩ 1) = u₀ x) →
    ¬ (∀ x : ℝ³, ∀ s : ℝ, u₀ (x + s • EuclideanSpace.single ⟨2, by decide⟩ 1) = u₀ x) →
    ¬ (∃ (μ : ℝ) (q₀ : ℝ³ → ℝ), ContDiff ℝ ∞ q₀ ∧ IsOnePeriodic q₀ ∧
        (∀ x, Δ u₀ x = -(μ • u₀ x)) ∧ (∀ x, fderiv ℝ u₀ x (u₀ x) = -gradient q₀ x)) →
    ¬ (∃ (m : ℕ) (μ : Fin m → ℝ) (w : Fin m → ℝ³ → ℝ³),
        (∀ j, InitialVelocityConditionPeriodic (w j)) ∧ (∀ x, (∑ j, w j x) = u₀ x) ∧
        (∀ j x, Δ (w j) x = -(μ j • w j x)) ∧ (∀ j k x, fderiv ℝ (w j) x (w k x) = 0)) →
    (∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 u₀ 0 v p) ∨
    ∃ T > (0 : ℝ), ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) ∧
      ∀ M : ℝ, ∃ x, ∃ t ∈ Ico 0 T, M < ‖v x t‖

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1.H2 := by
  intro h1 h2 u₀ hu₀ hz hbel hmul
  by_cases hx : ∀ x : ℝ³, ∀ s : ℝ,
      u₀ (x + s • EuclideanSpace.single ⟨0, by decide⟩ 1) = u₀ x
  · exact Or.inl (axis_case h1 _ hu₀ hx)
  by_cases hy : ∀ x : ℝ³, ∀ s : ℝ,
      u₀ (x + s • EuclideanSpace.single ⟨1, by decide⟩ 1) = u₀ x
  · exact Or.inl (axis_case h1 _ hu₀ hy)
  exact h2 u₀ hu₀ hx hy hz hbel hmul

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1_H2_R1
