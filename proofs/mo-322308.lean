import OMAStatements.S_mo_322308

open scoped Manifold ContDiff Topology
open OMA.S_mo_322308
namespace Aux322308
noncomputable section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {c : Bool} (F : SmoothEndAction V W c)

lemma prod (a b : (End V)ˣ) :
    action F (↑(a * b)) = action F a * action F b := by
  cases c <;> simp [action, Ring.inverse_unit, mul_inv_rev, F.map_mul, ← Units.val_mul] <;> simp [F.map_mul]

lemma identity : action F 1 = 1 := by
  simp [action, F.map_one]

def phi : (End V)ˣ →* (End W)ˣ where
  toFun a := ⟨action F a, action F ↑a⁻¹,
    by rw [← prod, mul_inv_cancel, Units.val_one, identity],
    by rw [← prod, inv_mul_cancel, Units.val_one, identity]⟩
  map_one' := Units.ext (identity F)
  map_mul' a b := Units.ext (prod F a b)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

lemma smooth (a : (End V)ˣ) : ContDiffAt ℝ ∞ (action F) (a : End V) := by
  haveI := FiniteDimensional.complete ℝ V
  cases c
  · exact F.smooth.contDiffAt
  · exact F.smooth.contDiffAt.comp _ (contDiffAt_ringInverse ℝ a)

lemma sign :
    fderiv ℝ (action F) 1 = if c then -fderiv ℝ F.map 1 else fderiv ℝ F.map 1 := by
  haveI := FiniteDimensional.complete ℝ V
  cases c
  · rfl
  · change fderiv ℝ (F.map ∘ Ring.inverse) ↑(1 : (End V)ˣ) = -_
    rw [fderiv_comp _ (F.smooth.differentiable (by simp) _)
      (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (End V)ˣ)).differentiableAt]
    rw [(hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (End V)ˣ)).fderiv]
    ext x
    simp

lemma intertwine (a : (End V)ˣ) (L : End V →L[ℝ] End V) (R : End W →L[ℝ] End W)
    (h : L 1 = a) (hm : ∀ b : (End V)ˣ, action F (L b) = R (action F b)) (x : End V) :
    fderiv ℝ (action F) a (L x) = R (fderiv ℝ (action F) 1 x) := by
  haveI := FiniteDimensional.complete ℝ V
  have ha := (smooth F a).differentiableAt (by simp)
  have ho : DifferentiableAt ℝ (action F) 1 :=
    (smooth F 1).differentiableAt (by simp)
  have he : (action F ∘ L) =ᶠ[𝓝 1] R ∘ action F := by
    filter_upwards [Units.isOpen.mem_nhds (isUnit_one : IsUnit (1 : End V))] with b hb
    exact hm (IsUnit.unit hb)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (show DifferentiableAt ℝ (action F) (L 1) by rw [h]; exact ha)
      L.differentiableAt, fderiv_comp _ R.differentiableAt ho, h, L.fderiv, R.fderiv] at hd
  exact DFunLike.congr_fun hd x

lemma gauge (a : (End V)ˣ) (x y z : End V) (h : x * ↑a + z = ↑a * y) :
    fderiv ℝ (action F) 1 x * action F a + fderiv ℝ (action F) a z =
      action F a * fderiv ℝ (action F) 1 y := by
  have e := congrArg (fderiv ℝ (action F) a) h
  rw [map_add] at e
  have l := intertwine F a (ContinuousLinearMap.mul ℝ (End V) a)
    (ContinuousLinearMap.mul ℝ (End W) (action F a)) (mul_one _) (prod F a) y
  have r := intertwine F a ((ContinuousLinearMap.mul ℝ (End V)).flip a)
    ((ContinuousLinearMap.mul ℝ (End W)).flip (action F a)) (one_mul _) (fun b => prod F b a) x
  exact (congrArg (· + fderiv ℝ (action F) a z) r.symm).trans (e.trans l)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

lemma chain (f : M → (End V)ˣ) (x : M)
    (hf : ContMDiffAt I 𝓘(ℝ, End V) ∞ (fun z => (f z : End V)) x) :
    dToEnd I (fun z => (phi F (f z) : End W)) x =
      (fderiv ℝ (action F) (f x)).comp (dToEnd I (fun z => (f z : End V)) x) := by
  change dToEnd I (action F ∘ fun z => (f z : End V)) x = _
  unfold dToEnd
  rw [mfderiv_comp x ((smooth F (f x)).contMDiffAt.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

end
end Aux322308

open Aux322308

theorem OMA.solution : type_of% @OMA.S_mo_322308.main := by
  intro V W _ _ _ _ E H M _ _ _ I _ _ _ _ _ _ ι K L G _ _ _ _ J _ _ _ _ c F U g form A C
  let D := fderiv ℝ (action F) 1
  refine ⟨phi F, D, fun i x => D.comp (form i x), fun _ => rfl, rfl, sign F,
    ⟨A.openSet, A.cover, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, fun _ _ _ => rfl, ?_⟩
  · intro i j x hx
    change ContMDiffWithinAt I 𝓘(ℝ, End W) ∞ (action F ∘ transition g i j) (U i ∩ U j) x
    exact (smooth F (g i j x)).contMDiffAt.comp_contMDiffWithinAt x (A.smooth i j x hx)
  · intro i x hx
    rw [A.ident i x hx, map_one]
  · intro i j k x hi hj hk
    rw [← map_mul, A.cocycle i j k x hi hj hk]
  · intro i p hp
    exact (D.contDiff.contMDiff.contMDiffAt).comp_contMDiffWithinAt p (C.smooth i p hp)
  · intro i j x hi hj v
    have hf := (A.smooth i j).contMDiffAt
      (((A.openSet i).inter (A.openSet j)).mem_nhds (show x ∈ U i ∩ U j from ⟨hi, hj⟩))
    unfold transition
    rw [chain F I (g i j) x hf]
    exact gauge F (g i j x) _ _ _ (C.gauge i j x hi hj v)
  · intro ρ hρ
    constructor
    · intro z
      change ContMDiffAt J 𝓘(ℝ, End W) ∞ (action F ∘ fun t => (ρ t : End V)) z
      exact (smooth F (ρ z)).contMDiffAt.comp z (hρ z)
    · rw [chain F J ρ 1 (hρ 1), map_one, Units.val_one]
