import OMAStatements.S_mo_278869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_278869.main := by
  intro F K _ _ _ _ M₁ M₂ γ
  let τ : K ≃ₐ[F] K := γ.liftNormal K
  have hτ : ∀ (L : FiniteGaloisIntermediateField F K) (x : L),
      ((τ.restrictNormal L x : L) : K) = τ (x : K) := fun L x =>
    τ.restrictNormal_commutes L x
  let σ₀ : OMA.S_mo_278869.Family F K := fun L => τ.restrictNormal L
  have hσ₀ : ∀ N, σ₀ ∈ OMA.S_mo_278869.Cylinder γ N := by
    intro N
    refine ⟨fun x hx => ?_, fun L h x => ?_⟩
    · rw [hτ N x]
      exact γ.liftNormal_commutes K ⟨(x : K), hx⟩
    · rw [hτ L x, hτ N]
      rfl
  refine ⟨fun N => ?_, fun s => ⟨σ₀, ?_⟩, fun σ hσ N => (Set.mem_iInter.mp hσ N).2⟩
  · letI : ∀ L : FiniteGaloisIntermediateField F K, TopologicalSpace (L ≃ₐ[F] L) := fun _ => ⊥
    haveI : ∀ L : FiniteGaloisIntermediateField F K, DiscreteTopology (L ≃ₐ[F] L) :=
      fun _ => ⟨rfl⟩
    have : OMA.S_mo_278869.Cylinder γ N = ⋂ L : FiniteGaloisIntermediateField F K,
        (fun σ : OMA.S_mo_278869.Family F K => (σ L, σ N)) ⁻¹'
          {p | (∀ (x : N) (hx : (x : K) ∈ M₁), (p.2 x : K) = (γ ⟨(x : K), hx⟩ : K)) ∧
            ∀ (h : L ≤ N) (x : L), (p.1 x : K) = (p.2 (IntermediateField.inclusion
              (show L.toIntermediateField ≤ N.toIntermediateField from h) x) : K)} := by
      ext σ
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq]
      constructor
      · intro hσ L
        exact ⟨hσ.1, fun h x => hσ.2 L h x⟩
      · intro hσ
        exact ⟨(hσ N).1, fun L h x => (hσ L).2 h x⟩
    rw [this]
    refine isClosed_iInter fun L => ?_
    exact (isClosed_discrete _).preimage ((continuous_apply L).prodMk (continuous_apply N))
  · simp only [Set.mem_iInter]
    intro N _
    exact hσ₀ N
