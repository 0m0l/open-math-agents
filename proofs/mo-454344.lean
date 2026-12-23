import OMAStatements.S_mo_454344
import Mathlib

open OMA.S_mo_454344

theorem OMA.solution : type_of% @OMA.S_mo_454344.main := by
  intro R I X _ _ _ _ _ f
  have hmem : ∀ i : I, ((-f i, f i) : X × X) ∈ pushoutRel R I X f := fun i =>
    ⟨-i, by simp⟩
  have hle : pushoutRel R I X f ≤ LinearMap.ker
      ((LinearMap.fst R X X + LinearMap.snd R X X).prod
        ((LinearMap.range f).mkQ ∘ₗ LinearMap.snd R X X)) := by
    rintro _ ⟨i, rfl⟩
    rw [LinearMap.mem_ker]
    refine Prod.ext (by simp) ?_
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨-i, by simp⟩
  have hle2 : LinearMap.range f ≤ LinearMap.ker
      ((pushoutRel R I X f).mkQ ∘ₗ ((-LinearMap.id).prod LinearMap.id : X →ₗ[R] X × X)) := by
    rintro _ ⟨i, rfl⟩
    rw [LinearMap.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero _).2 (hmem i)
  let φ : ((X × X) ⧸ pushoutRel R I X f) →ₗ[R] (X × (X ⧸ LinearMap.range f)) :=
    (pushoutRel R I X f).liftQ _ hle
  let ψ : (X × (X ⧸ LinearMap.range f)) →ₗ[R] ((X × X) ⧸ pushoutRel R I X f) :=
    LinearMap.coprod ((pushoutRel R I X f).mkQ ∘ₗ LinearMap.inl R X X)
      ((LinearMap.range f).liftQ _ hle2)
  have h1 : φ ∘ₗ ψ = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨s, q⟩
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      show φ ((pushoutRel R I X f).mkQ (s, 0) + (pushoutRel R I X f).mkQ (-x, x)) = _
      rw [← map_add]
      rw [Prod.mk_add_mk]
      show ((s + -x + (0 + x) : X), (LinearMap.range f).mkQ (0 + x)) = _
      simp
  have h2 : ψ ∘ₗ φ = LinearMap.id := by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      obtain ⟨x₁, x₂⟩ := x
      show (pushoutRel R I X f).mkQ (x₁ + x₂, 0) + (pushoutRel R I X f).mkQ (-x₂, x₂) = _
      rw [← map_add]
      simp
  refine ⟨LinearEquiv.ofLinear φ ψ h1 h2, fun x₁ x₂ => rfl⟩
