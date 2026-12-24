import OMAStatements.S_arxiv_2101_04517

open OMA.S_arxiv_2101_04517 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_04517.main := by
  intro V E _ _ src dst gain potential S
  let ψ : (Option V → ℚ) →ₗ[ℚ] (Option V → ℚ) :=
    { toFun := fun f o => Option.elim o (f none) (fun v => f (some v) - potential v * f none)
      map_add' := by
        intro f g; funext o; cases o <;> simp <;> ring
      map_smul' := by
        intro c f; funext o; cases o <;> simp <;> ring }
  have hψ : Function.Surjective ψ := by
    intro g
    refine ⟨fun o => Option.elim o (g none) (fun v => g (some v) + potential v * g none), ?_⟩
    funext o; cases o <;> simp [ψ]
  have hinj : Function.Injective ψ.dualMap := LinearMap.dualMap_injective_of_surjective hψ
  have key : liftNormal src dst (fun e => -potential (src e) + gain e + potential (dst e)) =
      ψ.dualMap ∘ liftNormal src dst gain := by
    funext o
    cases o with
    | none =>
      apply LinearMap.ext; intro f
      simp [liftNormal, liftCoordinate, LinearMap.dualMap_apply, ψ]
    | some e =>
      apply LinearMap.ext; intro f
      simp [liftNormal, liftCoordinate, LinearMap.dualMap_apply, ψ]
      ring
  rw [key]
  exact (ψ.dualMap.linearIndepOn_iff_of_injOn hinj.injOn).symm
