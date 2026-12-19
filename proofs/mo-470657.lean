import OMAStatements.S_mo_470657
import Mathlib

theorem Yle1 : ((↑(⊤ : ℕ∞) : WithTop ℕ∞)) + 1 ≤ ((↑(⊤ : ℕ∞) : WithTop ℕ∞)) := by
  exact le_of_eq (by rfl)

noncomputable def YD (s : OMA.S_mo_470657.Section ℝ) : OMA.S_mo_470657.Form ℝ :=
  ⟨fun x => fderiv ℝ s.val x + s.val x • ContinuousLinearMap.id ℝ ℝ,
    (s.2.fderiv_right Yle1).add (s.2.smul contDiff_const)⟩

theorem Ydiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (s : OMA.S_mo_470657.Section X) :
    Differentiable ℝ s.val := s.2.differentiable (by simp)

theorem Yp1 : ∃ D : OMA.S_mo_470657.Section ℝ → OMA.S_mo_470657.Form ℝ,
    OMA.S_mo_470657.IsConnection ℝ D ∧
    ∀ (ω : ℝ → ℝ →L[ℝ] OMA.S_mo_470657.ZeroLie) (ρstar : OMA.S_mo_470657.ZeroLie →ₗ[ℝ] ℝ),
      ¬ ∀ (s : OMA.S_mo_470657.Section ℝ) x v, (D s).val x v =
        fderiv ℝ s.val x v + ρstar (ω x v) * s.val x := by
  refine ⟨YD, ⟨fun s t x v => ?_, fun a s x v => ?_⟩, fun ω ρstar h => ?_⟩
  · simp only [YD]
    rw [fderiv_add ((Ydiff s) x) ((Ydiff t) x)]
    simp; ring
  · simp only [YD]
    rw [fderiv_mul ((Ydiff a) x) ((Ydiff s) x)]
    simp; ring
  · have := h ⟨fun _ => 1, contDiff_const⟩ 0 1
    have hz : ω 0 1 = 0 := Subsingleton.elim _ _
    have h0 : ρstar (ω 0 1) = 0 := by rw [hz, map_zero]
    rw [h0] at this
    simp [YD] at this

theorem Yp2 (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : OMA.S_mo_470657.Section X → OMA.S_mo_470657.Form X) (hD : OMA.S_mo_470657.IsConnection X D) :
    ∃ ω : OMA.S_mo_470657.LineFrameForm X, OMA.S_mo_470657.IsLineFrameConnection X ω ∧
      ∀ (s : OMA.S_mo_470657.Section X) x v, (D s).val x v =
        fderiv ℝ s.val x v + ω (x, 1) (v, 0) * s.val x := by
  let one : OMA.S_mo_470657.Section X := ⟨fun _ => 1, contDiff_const⟩
  let A := (D one).val
  have hA : ContDiff ℝ (↑(⊤ : ℕ∞)) A := (D one).2
  let ω : OMA.S_mo_470657.LineFrameForm X := fun p =>
    (A p.1).comp (ContinuousLinearMap.fst ℝ X ℝ) + (p.2)⁻¹ • ContinuousLinearMap.snd ℝ X ℝ
  have hω : ∀ x g v, ω (x, g) v = A x v.1 + g⁻¹ * v.2 := fun x g v => by simp [ω]
  refine ⟨ω, ⟨?_, fun x g h v => ?_, fun x g ξ => ?_⟩, fun s x v => ?_⟩
  · intro p hp
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.add
    · exact ((ContinuousLinearMap.compL ℝ (X × ℝ) X ℝ).flip (ContinuousLinearMap.fst ℝ X ℝ)).contDiff.contDiffAt.comp p
        (hA.contDiffAt.comp p contDiffAt_fst)
    · exact (contDiffAt_inv ℝ hp |>.comp p contDiffAt_snd).smul contDiffAt_const
  · rw [hω, hω]
    simp only [Units.val_mul]
    field_simp
  · rw [hω]; simp
  · have := hD.2 s one x v
    have he : (⟨s.val * one.val, s.property.mul one.property⟩ : OMA.S_mo_470657.Section X) = s :=
      Subtype.ext (funext fun y => mul_one _)
    rw [he] at this
    rw [this, hω]
    simp [one]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_470657.main := ⟨Yp1, Yp2⟩
