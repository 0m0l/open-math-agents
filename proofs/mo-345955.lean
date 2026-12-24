import OMAStatements.S_mo_345955
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_345955.main := by
  classical
  intro G H _ _ α n ρ hirr hex
  have schur : ∀ M : OMA.S_mo_345955.GLn n, (∀ x, ρ x * M = M * ρ x) →
      M ∈ Subgroup.center (OMA.S_mo_345955.GLn n) := by
    intro M hM
    have : Nonempty (Fin n) := ⟨⟨0, hirr.1⟩⟩
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M.1)
    have htop : Module.End.eigenspace (Matrix.toLin' M.1) c = ⊤ := by
      refine (hirr.2 _ ?_).resolve_left hc
      intro g w hw
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hw ⊢
      have h : (ρ g).1 * M.1 = M.1 * (ρ g).1 := by
        have := congrArg Units.val (hM g)
        simpa using this
      rw [Matrix.mulVec_mulVec, ← h, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
    have hs : ∀ w, M.1.mulVec w = c • w := by
      intro w
      have : w ∈ Module.End.eigenspace (Matrix.toLin' M.1) c := htop ▸ Submodule.mem_top
      rwa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at this
    rw [Subgroup.mem_center_iff]
    intro N
    apply Units.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro w
    simp only [Units.val_mul, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hs, Matrix.mulVec_smul]
  choose g hg using hex
  have key : ∀ τ (b : OMA.S_mo_345955.GLn n), (∀ x, ρ (α τ x) * b = b * ρ x) →
      (QuotientGroup.mk (g τ) : OMA.S_mo_345955.PGLn n) = QuotientGroup.mk b := by
    intro τ b hb
    rw [QuotientGroup.eq]
    apply schur
    intro x
    have h1 : ρ x * (g τ)⁻¹ = (g τ)⁻¹ * ρ (α τ x) := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hg τ x, mul_inv_cancel_right]
    rw [← mul_assoc, h1, mul_assoc, hb x, mul_assoc]
  let φ : H →* OMA.S_mo_345955.PGLn n := MonoidHom.mk' (fun τ => QuotientGroup.mk (g τ)) (by
    intro a b
    rw [← QuotientGroup.mk_mul]
    apply key
    intro x
    rw [map_mul, MulAut.mul_apply, ← mul_assoc, hg a, mul_assoc, hg b, mul_assoc])
  refine ⟨φ, ?_, ?_⟩
  · intro τ b hb x
    change QuotientGroup.mk b = QuotientGroup.mk (g τ) at hb
    have hz := QuotientGroup.eq.1 hb.symm
    have hbz : b = g τ * ((g τ)⁻¹ * b) := by group
    have hc := Subgroup.mem_center_iff.1 hz (ρ x)
    rw [hbz, ← mul_assoc, hg τ x, mul_assoc, hc]
    simp only [mul_assoc]
  · intro ψ hψ
    ext τ
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (ψ τ)
    rw [← hb]
    exact (key τ b (hψ τ b hb)).symm
