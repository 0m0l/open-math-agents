import OMAStatements.S_mo_209604
import Mathlib

namespace OMA.P_mo_209604

open scoped ContDiff
open OMA.S_mo_209604

noncomputable def ex {n r : ℕ} (w : Spinor r) : Spacetime n → Spinor r :=
  fun x => Real.exp (x 0) • w

theorem ex_fderiv_axis {n r : ℕ} (w : Spinor r) (x : Spacetime n) (i : Fin (n+1)) :
    fderiv ℝ (ex (n := n) w) x (axis i) = if i = 0 then ex w x else 0 := by
  have h2 := ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin (n+1) => ℝ) 0 x).exp).smul_const w
  rw [show ex (n := n) w = fun y => Real.exp (y 0) • w from rfl, h2.fderiv]
  by_cases h : i = 0
  · subst h; simp [axis]
  · have : (0 : Fin (n+1)) ≠ i := fun e => h e.symm
    simp [axis, h, this]

theorem dirac_ex {n r : ℕ} (gamma : Fin (n + 1) → Spinor r →L[ℂ] Spinor r) (w : Spinor r) :
    diracValue gamma (ex w) = ex (n := n) (gamma 0 w) := by
  funext x
  simp only [diracValue, ex_fderiv_axis]
  rw [Finset.sum_eq_single 0]
  · simp [ex]
  · intro b _ hb; simp [hb]
  · simp

theorem ex_smooth {n r : ℕ} (w : Spinor r) : ContDiff ℝ ∞ (ex (n := n) w) := by
  unfold ex
  exact (Real.contDiff_exp.comp (contDiff_apply ℝ ℝ (0 : Fin (n+1)))).smul contDiff_const

theorem dirac_smooth {n r : ℕ} (gamma : Fin (n + 1) → Spinor r →L[ℂ] Spinor r)
    (f : Spacetime n → Spinor r) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (diracValue gamma f) := by
  have hd := (contDiff_infty_iff_fderiv.mp hf).2
  unfold diracValue
  refine ContDiff.sum (fun i _ => ?_)
  exact ((gamma i).restrictScalars ℝ).contDiff.comp (hd.clm_apply contDiff_const)

theorem dirac_add {n r : ℕ} (gamma : Fin (n + 1) → Spinor r →L[ℂ] Spinor r)
    (f g : Spacetime n → Spinor r) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    diracValue gamma (f + g) = diracValue gamma f + diracValue gamma g := by
  funext x
  have df := (hf.differentiable (by simp)) x
  have dg := (hg.differentiable (by simp)) x
  simp only [diracValue, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [fderiv_add df dg]
  simp

theorem dirac_smul {n r : ℕ} (gamma : Fin (n + 1) → Spinor r →L[ℂ] Spinor r)
    (c : ℂ) (f : Spacetime n → Spinor r) (hf : ContDiff ℝ ∞ f) :
    diracValue gamma (c • f) = c • diracValue gamma f := by
  funext x
  have df := (hf.differentiable (by simp)) x
  simp only [diracValue, Pi.smul_apply]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [fderiv_const_smul df c]
  simp

end OMA.P_mo_209604

open OMA.P_mo_209604 in
/-- D = Σ γᵢ∂ᵢ preserves smoothness; on exp(x₀)·v it acts by γ₀, so D² ≠ 0 there; D restricts to ker D². -/
theorem OMA.solution : type_of% @OMA.S_mo_209604.main := by
  intro n r gamma hcl
  let D : (OMA.S_mo_209604.smoothFields n r) →ₗ[ℂ] (OMA.S_mo_209604.smoothFields n r) :=
    { toFun := fun f => ⟨OMA.S_mo_209604.diracValue gamma f.val, dirac_smooth gamma f.val f.2⟩
      map_add' := fun f g => Subtype.ext (dirac_add gamma f.val g.val f.2 g.2)
      map_smul' := fun c f => Subtype.ext (dirac_smul gamma c f.val f.2) }
  refine ⟨D, fun f x => rfl, ?_, ?_⟩
  · let v : OMA.S_mo_209604.Spinor r := fun _ => 1
    refine ⟨⟨ex v, ex_smooth v⟩, fun h => ?_⟩
    have h1 := congrArg (fun F : OMA.S_mo_209604.smoothFields n r => F.val 0) h
    simp only [D, LinearMap.coe_mk, AddHom.coe_mk, dirac_ex] at h1
    have hc := hcl 0 0 v
    simp only [OMA.S_mo_209604.metric, if_true, one_smul] at hc
    have h2 : gamma 0 (gamma 0 v) = 0 := by
      simpa [ex] using h1
    rw [h2, add_zero] at hc
    have := congrFun hc 0
    simp [v] at this
  · let δ : LinearMap.ker (D.comp D) →ₗ[ℂ] LinearMap.ker (D.comp D) :=
      { toFun := fun f => ⟨D f.val, by
          have hf := f.2
          rw [LinearMap.mem_ker] at hf ⊢
          simp only [LinearMap.comp_apply] at hf ⊢
          rw [hf, map_zero]⟩
        map_add' := fun f g => Subtype.ext (map_add D _ _)
        map_smul' := fun c f => Subtype.ext (map_smul D _ _) }
    refine ⟨δ, fun f => rfl, ?_⟩
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    have hf := f.2
    rw [LinearMap.mem_ker] at hf
    exact hf
