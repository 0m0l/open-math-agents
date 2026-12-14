import OMAStatements.S_mo_366534
import Mathlib

open scoped ContDiff

namespace OMA.P_mo_366534

lemma d1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : ℝ × ℝ × ℝ → F)
    (hψ : Differentiable ℝ ψ) (s r t : ℝ) :
    HasDerivAt (fun s' => ψ (s', r, t)) (fderiv ℝ ψ (s, r, t) (1, 0, 0)) s := by
  have h : HasDerivAt (fun s' : ℝ => ((s', r, t) : ℝ × ℝ × ℝ)) ((1, 0, 0) : ℝ × ℝ × ℝ) s :=
    (hasDerivAt_id s).prodMk ((hasDerivAt_const s r).prodMk (hasDerivAt_const s t))
  exact (hψ _).hasFDerivAt.comp_hasDerivAt s h

lemma d2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : ℝ × ℝ × ℝ → F)
    (hψ : Differentiable ℝ ψ) (s r t : ℝ) :
    HasDerivAt (fun r' => ψ (s, r', t)) (fderiv ℝ ψ (s, r, t) (0, 1, 0)) r := by
  have h : HasDerivAt (fun r' : ℝ => ((s, r', t) : ℝ × ℝ × ℝ)) ((0, 1, 0) : ℝ × ℝ × ℝ) r :=
    (hasDerivAt_const r s).prodMk ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))
  exact (hψ _).hasFDerivAt.comp_hasDerivAt r h

lemma d3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : ℝ × ℝ × ℝ → F)
    (hψ : Differentiable ℝ ψ) (s r t : ℝ) :
    HasDerivAt (fun u => ψ (s, r, u)) (fderiv ℝ ψ (s, r, t) (0, 0, 1)) t := by
  have h : HasDerivAt (fun u : ℝ => ((s, r, u) : ℝ × ℝ × ℝ)) ((0, 0, 1) : ℝ × ℝ × ℝ) t :=
    (hasDerivAt_const t s).prodMk ((hasDerivAt_const t r).prodMk (hasDerivAt_id t))
  exact (hψ _).hasFDerivAt.comp_hasDerivAt t h

end OMA.P_mo_366534

open OMA.P_mo_366534 in
theorem OMA.solution : type_of% @OMA.S_mo_366534.main := by
  intro E _ _ _ a g ha hg t p X Y V W
  have hone : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hg1 : Differentiable ℝ g := hg.differentiable hone
  have hDg : ContDiff ℝ ∞ (fderiv ℝ g) := (contDiff_infty_iff_fderiv.mp hg).2
  have hDa : ContDiff ℝ ∞ (fderiv ℝ a) := (contDiff_infty_iff_fderiv.mp ha).2
  have ha1 : Differentiable ℝ a := ha.differentiable hone
  have hDa1 : Differentiable ℝ (fderiv ℝ a) := hDa.differentiable hone
  let ψY : ℝ × ℝ × ℝ → E := fun q => fderiv ℝ g q (0, 1, 0)
  let φ : ℝ × ℝ × ℝ → E := fun q => fderiv ℝ g q (0, 0, 1)
  have hφ : ContDiff ℝ ∞ φ := hDg.clm_apply contDiff_const
  have hψY : ContDiff ℝ ∞ ψY := hDg.clm_apply contDiff_const
  let ψW : ℝ × ℝ × ℝ → E := fun q => fderiv ℝ φ q (0, 1, 0)
  have hψW : ContDiff ℝ ∞ ψW := (contDiff_infty_iff_fderiv.mp hφ).2.clm_apply contDiff_const
  have hφ1 : Differentiable ℝ φ := hφ.differentiable hone
  have hYeq : Y = fun s => ψY (s, 0, t) := funext fun s => (d2 g hg1 s 0 t).deriv
  have hVeq : V = fun s r => φ (s, r, t) := funext fun s => funext fun r => (d3 g hg1 s r t).deriv
  have hWeq : W = fun s => ψW (s, 0, t) := by
    funext s
    show deriv (V s) 0 = _
    rw [hVeq]
    exact (d2 φ hφ1 s 0 t).deriv
  have inner : ∀ s, HasDerivAt (fun r => a (g (s, r, t)) (V s r))
      (fderiv ℝ a (g (s, 0, t)) (Y s) (V s 0) + a (g (s, 0, t)) (W s)) 0 := by
    intro s
    have hgr : HasDerivAt (fun r => g (s, r, t)) (Y s) 0 := by
      rw [hYeq]; exact d2 g hg1 s 0 t
    have har : HasDerivAt (fun r => a (g (s, r, t))) (fderiv ℝ a (g (s, 0, t)) (Y s)) 0 :=
      (ha1 (g (s, 0, t))).hasFDerivAt.comp_hasDerivAt 0 hgr
    have hVr : HasDerivAt (V s) (W s) 0 := by
      rw [hWeq, hVeq]; exact d2 φ hφ1 s 0 t
    exact har.clm_apply hVr
  have houter : (fun s => deriv (fun r => a (g (s, r, t)) (V s r)) 0) =
      (fun s => fderiv ℝ a (g (s, 0, t)) (Y s) (V s 0) + a (g (s, 0, t)) (W s)) := by
    funext s; exact (inner s).deriv
  rw [houter]
  have hγ : HasDerivAt (fun s => g (s, 0, t)) X 0 := (d1 g hg1 0 0 t).differentiableAt.hasDerivAt
  have hYd : HasDerivAt Y (deriv Y 0) 0 := by
    rw [hYeq]; exact (d1 ψY (hψY.differentiable hone) 0 0 t).differentiableAt.hasDerivAt
  have hV0 : HasDerivAt (fun s => V s 0) (deriv (fun s => V s 0) 0) 0 := by
    rw [hVeq]; exact (d1 φ hφ1 0 0 t).differentiableAt.hasDerivAt
  have hWd : HasDerivAt W (deriv W 0) 0 := by
    rw [hWeq]; exact (d1 ψW (hψW.differentiable hone) 0 0 t).differentiableAt.hasDerivAt
  have hDaγ : HasDerivAt (fun s => fderiv ℝ a (g (s, 0, t))) (fderiv ℝ (fderiv ℝ a) (g (0, 0, t)) X) 0 :=
    by
      have h1 := (hDa1 (g (0, 0, t))).hasFDerivAt
      have h2 := HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ a) (0 : ℝ) h1 hγ
      exact h2
  have haγ : HasDerivAt (fun s => a (g (s, 0, t))) (fderiv ℝ a (g (0, 0, t)) X) 0 :=
    (ha1 (g (0, 0, t))).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ rfl
  have htot := ((hDaγ.clm_apply hYd).clm_apply hV0).add (haγ.clm_apply hWd)
  refine Eq.trans htot.deriv ?_
  simp only [p, ContinuousLinearMap.add_apply]
  abel
