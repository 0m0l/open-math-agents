import OMAStatements.S_mo_462312

open MeasureTheory OMA.S_mo_462312

theorem OMA.solution : type_of% @OMA.S_mo_462312.main := by
  intro N L V _ _ _ _ _ H χ σ hz hmul hnorm hstab hunit
  have formula (F : wigner H χ σ) (n : N) (l : L) :
      F.val n l = χ (l⁻¹ • n) • F.val 0 l := by
    simpa using F.property 0 l (l⁻¹ • n) (1 : H)
  let res : wigner H χ σ → lorentz H σ := fun F =>
    ⟨F.val 0, fun l h => by simpa [hz] using F.property 0 l 0 h⟩
  let ext : lorentz H σ → wigner H χ σ := fun f =>
    ⟨fun n l => χ (l⁻¹ • n) • f.val l, by
      intro n l m h
      change χ ((l * (h : L))⁻¹ • (n + l • m)) • f.val (l * h) =
        χ m • σ h⁻¹ (χ (l⁻¹ • n) • f.val l)
      rw [mul_inv_rev, mul_smul, ← Subgroup.coe_inv, hstab, smul_add,
        inv_smul_smul, hmul, f.property l h, map_smul, smul_smul, mul_comm]⟩
  let T : wigner H χ σ ≃ₗ[ℂ] lorentz H σ := {
    toFun := res
    invFun := ext
    left_inv := by
      intro F
      exact Subtype.ext (funext fun n => funext fun l => (formula F n l).symm)
    right_inv := by
      intro f
      apply Subtype.ext
      funext l
      change χ (l⁻¹ • (0 : N)) • f.val l = f.val l
      rw [smul_zero, hz, one_smul]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  refine ⟨T, fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · intro a F
    have translated : (fun n l => F.val (a⁻¹ • n) (a⁻¹ * l)) ∈ wigner H χ σ := by
      intro n l m h
      dsimp only
      rw [smul_add, ← mul_smul, ← mul_assoc]
      exact F.property _ _ _ _
    refine ⟨⟨_, translated⟩, fun _ _ => rfl, fun l => ?_⟩
    change F.val (a⁻¹ • (0 : N)) (a⁻¹ * l) = F.val 0 (a⁻¹ * l)
    rw [smul_zero]
  · intro Ω _ μ s b k F
    apply lintegral_congr
    intro x
    have e : F.val (b x) (s x * k x) =
        χ ((s x)⁻¹ • b x) • σ (k x)⁻¹ (F.val 0 (s x)) := by
      simpa using F.property 0 (s x) ((s x)⁻¹ • b x) (k x)
    rw [e, norm_smul, hnorm, one_mul, hunit]
    rfl
