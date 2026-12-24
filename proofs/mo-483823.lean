import OMAStatements.S_mo_483823
import Mathlib

-- Problem: mo-483823
-- Upstream: https://mathoverflow.net/questions/483823
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped ContDiff
open OMA.S_mo_483823 Filter Topology
namespace OMA.Aux_mo_483823

lemma jets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : E → ℝ → ℝ) (g : E → ℝ) (x : E)
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (x, g x))
    (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => iteratedDeriv k (f y) (g y)) x := by
  induction k generalizing E with
  | zero => simpa [Function.comp_def] using hf.comp x (contDiffAt_id.prodMk hg)
  | succ k ih =>
    have h : ContDiffAt ℝ ∞ (Function.uncurry (fun y => iteratedDeriv k (f y))) (x, g x) := by
      apply ih (fun p : E × ℝ => f p.1) Prod.snd (x, g x) _ contDiffAt_snd
      exact hf.comp ((x, g x), g x) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
    simp only [iteratedDeriv_succ]
    exact (h.fderiv hg (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

variable {d : ℕ}
abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

lemma smooth (k : ℕ) (f : V d → ℝ) (hf : ContDiffOn ℝ ∞ f {0}ᶜ) :
    IsSmoothOnSphere (radialDerivOnSphere k f) := by
  intro x hx
  change x ≠ 0 at hx
  let u := fun y : V d => ‖y‖⁻¹ • y
  have hu : ContDiffAt ℝ ∞ u x :=
    ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  have hn : (1 : ℝ) • u x ≠ 0 := by
    rw [one_smul]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)) hx
  have h := jets k (fun y r => f (r • u y)) (fun _ => 1) x
    ((hf.contDiffAt (isOpen_compl_singleton.mem_nhds hn)).comp (x, (1 : ℝ))
      (contDiffAt_snd.smul (hu.comp (x, (1 : ℝ)) (f := Prod.fst) contDiffAt_fst))) contDiffAt_const
  apply h.contDiffWithinAt.congr
  · intro y hy
    rw [radialExt, dif_neg (show y ≠ 0 from hy)]
    rfl
  · rw [radialExt, dif_neg hx]
    rfl

end OMA.Aux_mo_483823
open OMA.Aux_mo_483823

theorem OMA.solution : type_of% @OMA.S_mo_483823.main := by
  intro d n U
  constructor
  · intro h k hk g hg
    let φ := fun x : V d => (‖x‖ - 1) ^ (k.val - 1) * radialExt g x / (‖x‖ + 1)
    have hp : ContDiffOn ℝ ∞ φ {0}ᶜ := by
      have hn : ContDiffOn ℝ ∞ (fun x : V d => ‖x‖) {0}ᶜ :=
        contDiffOn_id.norm ℝ (fun _ hx => hx)
      exact (((hn.sub contDiffOn_const).pow _).mul hg).div (hn.add contDiffOn_const)
        (fun x _ => by positivity)
    have he (j : Fin (n+1)) :
        radialDerivOnSphere j.val (fun x => (‖x‖ ^ 2 - 1) * φ x) =
        (if j = k then (k.val.factorial : ℝ) else 0) • g := by
      funext w
      have hw : ‖(w : V d)‖ = 1 := by simp
      have eq : (fun r : ℝ => (‖r • (w : V d)‖ ^ 2 - 1) * φ (r • (w : V d))) =ᶠ[𝓝 1]
          fun r => (r - 1) ^ k.val * g w := by
        filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with r hr
        change 0 < r at hr
        have hn : ‖r • (w : V d)‖ = r := by rw [norm_smul, hw, mul_one, Real.norm_of_nonneg hr.le]
        have hrw : r • (w : V d) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact hr.ne' : ‖r • (w : V d)‖ ≠ 0)
        have eg : radialExt g (r • (w : V d)) = g w := by
          rw [radialExt, dif_neg hrw]
          congr 1
          apply Subtype.ext
          change ‖r • (w : V d)‖⁻¹ • r • (w : V d) = _
          rw [hn, inv_smul_smul₀ hr.ne']
        unfold φ
        rw [eg, hn, show (r - 1) ^ k.val = (r - 1) ^ (k.val - 1) * (r - 1) by
          rw [← pow_succ, Nat.sub_add_cancel hk]]
        field_simp
        ring
      rw [radialDerivOnSphere, eq.iteratedDeriv_eq j.val, iteratedDeriv_mul_const_field,
        iteratedDeriv_comp_sub_const j.val (fun t : ℝ => t ^ k.val) 1]
      simp only [sub_self, iteratedDeriv_fun_pow_zero, Pi.smul_apply, smul_eq_mul, Fin.ext_iff, apply_ite Nat.cast, Nat.cast_zero]
    specialize h φ hp
    simp only [he, map_smul, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  · intro h φ hp
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val = 0
    · have he : radialDerivOnSphere k.val (fun x => (‖x‖ ^ 2 - 1) * φ x) = 0 := by
        funext w
        have hw : ‖(w : V d)‖ = 1 := by simp
        simp [radialDerivOnSphere, hk, hw]
      rw [he, map_zero]
    · apply h k (Nat.pos_of_ne_zero hk)
      apply smooth
      have hn : ContDiffOn ℝ ∞ (fun x : V d => ‖x‖) {0}ᶜ :=
        contDiffOn_id.norm ℝ (fun _ hx => hx)
      exact ((hn.pow 2).sub contDiffOn_const).mul hp
