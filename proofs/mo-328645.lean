import OMAStatements.S_mo_328645

open OMA.S_mo_328645
open scoped InnerProductSpace

namespace OMA.P_mo_328645

private lemma norm_smul_le_of_cstar {A E : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E]
    (a : A) (x : E) : ‖a • x‖ ≤ ‖a‖ * ‖x‖ := by
  have hsq : ‖a • x‖ ^ 2 ≤ (‖a‖ * ‖x‖) ^ 2 := by
    calc ‖a • x‖ ^ 2 = ‖⟪a • x, a • x⟫_A‖ := CStarModule.norm_sq_eq A
      _ = ‖a * (⟪x, x⟫_A * star a)‖ := by
          simp only [CStarModule.inner_op_smul_right, CStarModule.inner_op_smul_left]
      _ ≤ ‖a‖ * ‖⟪x, x⟫_A * star a‖ := norm_mul_le _ _
      _ ≤ ‖a‖ * (‖⟪x, x⟫_A‖ * ‖star a‖) := by
          gcongr
          exact norm_mul_le _ _
      _ = ‖a‖ * (‖x‖ ^ 2 * ‖a‖) := by
          rw [← CStarModule.norm_sq_eq A, norm_star]
      _ = (‖a‖ * ‖x‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by decide)).mp hsq

private lemma continuous_smul_of_cstar {A E : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E]
    (a : A) : Continuous (fun x : E => a • x) := by
  refine LipschitzWith.continuous (K := ‖a‖₊) ?_
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
  exact norm_smul_le_of_cstar a (x - y)

end OMA.P_mo_328645

theorem OMA.solution : type_of% @OMA.S_mo_328645.main := by
  intro A E _ _ _ _ _ _ _ _ dom T _ hadj
  have hzero : ((0 : E), (0 : E)) ∈ closure (graph T) :=
    subset_closure ⟨0, by simp⟩
  have hadd : ∀ {p q : E × E}, p ∈ closure (graph T) → q ∈ closure (graph T) →
      p + q ∈ closure (graph T) := by
    intro p q hp hq
    have hmem : (p, q) ∈ closure (graph T ×ˢ graph T) := by
      rw [closure_prod_eq]
      exact ⟨hp, hq⟩
    have hsub : (fun r : (E × E) × (E × E) => r.1 + r.2) '' (graph T ×ˢ graph T) ⊆ graph T := by
      rintro _ ⟨⟨_, _⟩, ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩, rfl⟩
      exact ⟨x + y, by simp⟩
    exact closure_mono hsub (image_closure_subset_closure_image continuous_add ⟨(p, q), hmem, rfl⟩)
  have hsmul : ∀ (a : A) {p : E × E}, p ∈ closure (graph T) → a • p ∈ closure (graph T) := by
    intro a p hp
    have hcont : Continuous (fun q : E × E => a • q) :=
      ((OMA.P_mo_328645.continuous_smul_of_cstar a).comp continuous_fst).prodMk
        ((OMA.P_mo_328645.continuous_smul_of_cstar a).comp continuous_snd)
    have hsub : (fun q : E × E => a • q) '' graph T ⊆ graph T := by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨a • x, by simp⟩
    exact closure_mono hsub (image_closure_subset_closure_image hcont ⟨p, hp, rfl⟩)
  have hfunc : ∀ v : E, ((0 : E), v) ∈ closure (graph T) → v = 0 := by
    intro v hv
    have hinner_zero : ∀ y ∈ adjointDomain T, ⟪v, y⟫_A = 0 := by
      rintro y ⟨z, hz⟩
      have hclosed : IsClosed {p : E × E | ⟪p.2, y⟫_A = ⟪p.1, z⟫_A} :=
        isClosed_eq
          (CStarModule.continuous_inner.comp (continuous_snd.prodMk continuous_const))
          (CStarModule.continuous_inner.comp (continuous_fst.prodMk continuous_const))
      have hsub : graph T ⊆ {p : E × E | ⟪p.2, y⟫_A = ⟪p.1, z⟫_A} := by
        rintro _ ⟨x, rfl⟩
        exact hz x
      have hmem := closure_minimal hsub hclosed hv
      simpa using hmem
    have hclosed2 : IsClosed {y : E | ⟪v, y⟫_A = 0} :=
      isClosed_eq
        (CStarModule.continuous_inner.comp (continuous_const.prodMk continuous_id))
        continuous_const
    have hall : ∀ y : E, ⟪v, y⟫_A = 0 := by
      intro y
      have hmem : y ∈ closure (adjointDomain T) := hadj y
      exact closure_minimal hinner_zero hclosed2 hmem
    exact (CStarModule.inner_self (A := A)).mp (hall v)
  have huniq : ∀ {x y₁ y₂ : E}, (x, y₁) ∈ closure (graph T) → (x, y₂) ∈ closure (graph T) →
      y₁ = y₂ := by
    intro x y₁ y₂ h₁ h₂
    have hsub : ((0 : E), y₁ - y₂) ∈ closure (graph T) := by
      have h := hadd h₁ (hsmul (-1 : A) h₂)
      simpa [sub_eq_add_neg] using h
    exact sub_eq_zero.mp (hfunc (y₁ - y₂) hsub)
  let dom' : Submodule A E :=
    { carrier := {x : E | ∃ y : E, (x, y) ∈ closure (graph T)}
      zero_mem' := ⟨0, hzero⟩
      add_mem' := fun ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ => ⟨y₁ + y₂, hadd h₁ h₂⟩
      smul_mem' := fun a _ ⟨y, h⟩ => ⟨a • y, hsmul a h⟩ }
  let S : dom' →ₗ[A] E :=
    { toFun := fun x => Classical.choose x.2
      map_add' := fun x₁ x₂ =>
        huniq (Classical.choose_spec (x₁ + x₂).2)
          (hadd (Classical.choose_spec x₁.2) (Classical.choose_spec x₂.2))
      map_smul' := fun a x =>
        huniq (Classical.choose_spec (a • x).2)
          (hsmul a (Classical.choose_spec x.2)) }
  refine ⟨dom', S, ?_⟩
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨x', hx'⟩, h⟩
    cases h
    exact Classical.choose_spec hx'
  · intro hxy
    have hx : x ∈ dom' := ⟨y, hxy⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    exact Prod.ext rfl (huniq (Classical.choose_spec hx) hxy)
