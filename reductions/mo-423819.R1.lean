import OMAStatements.S_mo_423819

-- Credit: @bigdegenenergy

namespace OMA.R_mo_423819_R1

open OMA.S_mo_423819 (IsAcyclicQuiverAlgebra IsIndecomposable RepFinite TauInvVanishes)

/-- Over a semisimple ring there are finitely many indecomposables up to isomorphism,
and every module is injective. No quiver presentation is needed in this case. -/
def H1 : Prop :=
  ∀ (A : Type) [Ring A], IsSemisimpleRing A →
    RepFinite A ∧ ∀ M : ModuleCat.{0} A, Module.Injective A M

/-- The remaining question for non-semisimple acyclic quiver algebras. -/
def H2 : Prop :=
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A], IsAcyclicQuiverAlgebra K A →
    ¬ IsSemisimpleRing A →
    (RepFinite A ↔ ∃ n : ℕ, 1 ≤ n ∧ ∀ P : ModuleCat.{0} A, Module.Projective A P →
      Module.Finite A P → IsIndecomposable A P → TauInvVanishes A n P)

private theorem simple_of_indecomposable (A : Type) [Ring A] [IsSemisimpleRing A]
    (M : ModuleCat.{0} A) (h : IsIndecomposable A M) : IsSimpleModule A M := by
  letI : Nontrivial M := h.1
  apply (isSimpleModule_iff A M).mpr
  apply IsSimpleOrder.of_forall_eq_top
  intro S hS
  obtain ⟨T, hT⟩ := exists_isCompl S
  rcases h.2 S T hT with hbot | hbot
  · exact (hS hbot).elim
  · exact eq_top_of_isCompl_bot (hbot ▸ hT)

/-- The finite simple decomposition of the regular module supplies the representatives:
a nonzero map from the regular module to a simple module is nonzero on some summand. -/
theorem semisimple_case : H1 := by
  classical
  intro A _ hA
  letI : IsSemisimpleRing A := hA
  refine ⟨?_, fun M => Module.injective_of_isSemisimpleRing A M⟩
  obtain ⟨n, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A A
  refine ⟨n, fun i => ModuleCat.of A (S i), ?_⟩
  intro M _ hM
  letI : Nontrivial M := hM.1
  letI : IsSimpleModule A M := simple_of_indecomposable A M hM
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  let f := (LinearMap.toSpanSingleton A M x).comp e.symm.toLinearMap
  have hf : f ≠ 0 := by
    intro hz
    have hz' := LinearMap.congr_fun hz (e 1)
    apply hx
    simpa [f, LinearMap.toSpanSingleton_apply_one] using hz'
  have hsome : ∃ i, f.comp (DFinsupp.lsingle i) ≠ 0 := by
    by_contra! hn
    apply hf
    apply DFinsupp.lhom_ext'
    intro i
    simpa using hn i
  obtain ⟨i, hi⟩ := hsome
  letI : IsSimpleModule A (S i) := hS i
  exact ⟨i, ⟨(LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hi)).symm⟩⟩

/-- In the semisimple case both sides hold: use the finite list of simples on the left
and the injectivity of all projectives on the right. Otherwise apply the remaining case. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_423819.main := by
  intro h1 h2 K A _ _ _ hA
  by_cases hs : IsSemisimpleRing A
  · obtain ⟨hfinite, hinjective⟩ := h1 A hs
    refine ⟨fun _ => ?_, fun _ => hfinite⟩
    refine ⟨1, le_rfl, ?_⟩
    intro P _ _ _
    exact Or.inl (hinjective P)
  · exact h2 K A hA hs

end OMA.R_mo_423819_R1
