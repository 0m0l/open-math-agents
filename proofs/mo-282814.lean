import OMAStatements.S_mo_282814

open OMA.S_mo_282814

theorem OMA.solution : type_of% @OMA.S_mo_282814.main := by
  intro k G Γ _ _ _ A a b h _
  have hmem : ∀ v : A, (∑ γ : Γ, b γ v) ∈ b.invariants := by
    intro v δ
    rw [map_sum]
    simp only [← Module.End.mul_apply, ← map_mul]
    exact Fintype.sum_bijective (fun γ => δ * γ) (Group.mulLeft_bijective δ) _ _ (fun _ => rfl)
  let L : A →ₗ[k] b.invariants :=
    LinearMap.codRestrict b.invariants (∑ γ : Γ, b γ) (fun v => by
      rw [LinearMap.sum_apply]; exact hmem v)
  let N : Rep.res (fixedGroup a).subtype A ⟶ fixedRep A a b h :=
    Rep.ofHom ⟨L, fun g => by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change (∑ γ : Γ, b γ) (A.ρ g.1 v) = A.ρ g.1 ((∑ γ : Γ, b γ) v)
      rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl (fun γ _ => ?_)
      rw [h, g.2 γ]⟩
  refine ⟨N, fun v => ?_, fun n => groupCohomology.map (fixedGroup a).subtype N n, fun n => rfl⟩
  change (∑ γ : Γ, b γ) v = ∑ γ : Γ, b γ v
  rw [LinearMap.sum_apply]
