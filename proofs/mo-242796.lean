import OMAStatements.S_mo_242796

open OMA.S_mo_242796
open scoped ContDiff
open Set MeasureTheory

private theorem smooth_dx {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry (dx u)) := by
  have hd : ContDiff ℝ ∞
      (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry u) p (1, 0)) :=
    (hu.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const
  convert hd using 1
  funext p
  have hline : HasDerivAt (fun y : ℝ => (y, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (HasFDerivAt.comp_hasDerivAt_of_eq p.1
    (hu.differentiable (by simp) p).hasFDerivAt hline (Prod.eta p).symm).deriv

private theorem periodic_dx {u : ℝ → ℝ → ℝ} {L t : ℝ}
    (hu : Function.Periodic (fun x => u x t) L) :
    Function.Periodic (fun x => dx u x t) L := by
  intro x
  have hshift : (fun y => u (y + L) t) = fun y => u y t := funext hu
  simpa only [dx, hshift] using (deriv_comp_add_const (fun y => u y t) L x).symm

private theorem period_momentum {u : ℝ → ℝ → ℝ} {L a b : ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hper : ∀ t, Function.Periodic (fun x => u x t) L)
    (heq : ∀ t ∈ uIcc a b, Equation u t) :
    (∫ x in (0 : ℝ)..L, (u x a - dx (dx u) x a)) =
      ∫ x in (0 : ℝ)..L, (u x b - dx (dx u) x b) := by
  have hux := smooth_dx hu
  have huxx := smooth_dx hux
  have huxxx := smooth_dx huxx
  let rhs (x t : ℝ) :=
    u x t * dx (dx (dx u)) x t + 3 * dx u x t * dx (dx u) x t - 4 * u x t ^ 2 * dx u x t
  let flux (x t : ℝ) := u x t * dx (dx u) x t + dx u x t ^ 2 - (4 / 3) * u x t ^ 3
  have hrhs : Continuous (Function.uncurry rhs) :=
    ((hu.continuous.mul huxxx.continuous).add
      ((continuous_const.mul hux.continuous).mul huxx.continuous)).sub
        ((continuous_const.mul (hu.continuous.pow 2)).mul hux.continuous)
  have spatial {v : ℝ → ℝ → ℝ} (hv : ContDiff ℝ ∞ (Function.uncurry v)) (x t : ℝ) :
      HasDerivAt (fun y => v y t) (dx v x t) x := by
    have hh : ContDiff ℝ ∞ (fun y : ℝ => (y, t)) := by fun_prop
    exact ((hv.comp hh).differentiable (by simp) x).hasDerivAt
  have hflux (x t : ℝ) : HasDerivAt (fun y => flux y t) (rhs x t) x := by
    have hd : HasDerivAt (fun y => flux y t) _ x :=
      (((spatial hu x t).mul (spatial huxx x t)).add
        ((spatial hux x t).pow 2)).sub (((spatial hu x t).pow 3).const_mul (4 / 3))
    convert hd using 1
    dsimp [rhs]
    ring
  have hintegrate (t : ℝ) : (∫ x in (0 : ℝ)..L, rhs x t) = 0 := by
    have hcont : Continuous fun x => rhs x t :=
      hrhs.comp (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hflux x t)
      (hcont.intervalIntegrable 0 L)]
    have h₀ : u L t = u 0 t := by simpa using hper t 0
    have h₁ : dx u L t = dx u 0 t := by simpa using periodic_dx (hper t) 0
    have h₂ : dx (dx u) L t = dx (dx u) 0 t := by
      simpa using periodic_dx (periodic_dx (hper t)) 0
    simp [flux, h₀, h₁, h₂]
  have htime (x : ℝ) : (∫ t in a..b, rhs x t) =
      (u x b - dx (dx u) x b) - (u x a - dx (dx u) x a) := by
    have hcont : Continuous fun t => rhs x t :=
      hrhs.comp (continuous_const.prodMk continuous_id)
    have hline : ContDiff ℝ ∞ (fun t : ℝ => (x, t)) := by fun_prop
    have hm : ContDiff ℝ ∞ (fun t => u x t - dx (dx u) x t) :=
      (hu.comp hline).sub (huxx.comp hline)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => u x t - dx (dx u) x t) (fun t ht => ?_)
      (hcont.intervalIntegrable a b)
    have hd := (hm.differentiable (by simp) t).hasDerivAt
    rw [heq t ht x] at hd
    exact hd
  have hswap : IntegrableOn (Function.uncurry rhs) (uIoc 0 L ×ˢ uIoc a b) :=
    (hrhs.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hzero : (∫ x in (0 : ℝ)..L,
      ((u x b - dx (dx u) x b) - (u x a - dx (dx u) x a))) = 0 := by
    simp_rw [← htime]
    rw [intervalIntegral_intervalIntegral_swap hswap]
    simp_rw [hintegrate, intervalIntegral.integral_zero]
  have hm (t : ℝ) : Continuous fun x => u x t - dx (dx u) x t :=
    (hu.continuous.sub huxx.continuous).comp (continuous_id.prodMk continuous_const)
  rw [intervalIntegral.integral_sub ((hm b).intervalIntegrable 0 L)
    ((hm a).intervalIntegrable 0 L),
    sub_eq_zero] at hzero
  exact hzero.symm

private theorem integral_momentum (L : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    conservedIntegral (n := 2) (fun z => z 0 - z 2) L u t =
      ∫ x in (0 : ℝ)..L, (u x t - dx (dx u) x t) := by
  simp only [conservedIntegral]
  congr 1
  funext x
  change iteratedDeriv 0 (fun y => u y t) x - iteratedDeriv 2 (fun y => u y t) x = _
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_242796.main := by
  refine ⟨2, fun z => z 0 - z 2, (contDiff_apply ℝ ℝ 0).sub (contDiff_apply ℝ ℝ 2), ?_⟩
  intro L hL
  constructor
  · intro u a b hu hper heq
    simpa only [integral_momentum] using period_momentum hu hper heq
  · refine ⟨fun _ _ => 0, fun _ _ => 1, contDiff_const, contDiff_const, ?_, ?_⟩
    · intro t
      refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_⟩ <;> simp [Equation, dx]
    · simpa [integral_momentum, dx] using hL.ne
