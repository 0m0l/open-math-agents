import OMAStatements.S_mo_57442

/- Credit: @bigdegenenergy
   A quarter-turn on odd rational homology forces even dimension by determinants. -/

namespace OMA.R_mo_57442_R1

open OMA.S_mo_57442 AlgebraicTopology CategoryTheory

/-- The symmetry case is purely topological: no curvature hypothesis is needed. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M],
    ((∀ k : ℕ, Odd k → Module.Finite ℚ (BettiSpace M k)) ∧
      (∃ e : M ≃ₜ M, ∀ k : ℕ, Odd k →
        let F := (singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)
        let f := TopCat.ofHom (⟨e, e.continuous⟩ : C(M, M))
        (F.map (f ≫ f)).hom = -(LinearMap.id : BettiSpace M k →ₗ[ℚ] BettiSpace M k))) →
    ∀ k : ℕ, Odd k → ∃ r : ℕ, Nonempty ((BettiSpace M k) ≃ₗ[ℚ] (Fin (2 * r) → ℚ))

/-- Outside the symmetry case one still needs both finiteness and parity. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (A : Atlas 4 M) (g : M → Coefficients 4),
    SmoothAtlas A → SmoothMetric A g → AlmostKahler A g → Einstein A g →
    ¬ ((∀ k : ℕ, Odd k → Module.Finite ℚ (BettiSpace M k)) ∧
      (∃ e : M ≃ₜ M, ∀ k : ℕ, Odd k →
        let F := (singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)
        let f := TopCat.ofHom (⟨e, e.continuous⟩ : C(M, M))
        (F.map (f ≫ f)).hom = -(LinearMap.id : BettiSpace M k →ₗ[ℚ] BettiSpace M k))) →
    ∀ k : ℕ, Odd k → Module.Finite ℚ (BettiSpace M k) ∧ Even (Module.finrank ℚ (BettiSpace M k))

private theorem even_basis (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (h : Even (Module.finrank ℚ V)) :
    ∃ r : ℕ, Nonempty (V ≃ₗ[ℚ] (Fin (2 * r) → ℚ)) := by
  obtain ⟨r, hr⟩ := h
  have hn : Module.finrank ℚ V = 2 * r := by omega
  exact ⟨r, ⟨(Module.finBasisOfFinrankEq ℚ V hn).equivFun⟩⟩

private theorem even_of_square (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (T : V →ₗ[ℚ] V) (hT : T.comp T = -(LinearMap.id : V →ₗ[ℚ] V)) :
    Even (Module.finrank ℚ V) := by
  have hd : T.det * T.det = (-1 : ℚ) ^ Module.finrank ℚ V := by
    rw [← LinearMap.det_comp, hT, ← neg_one_smul ℚ (LinearMap.id : V →ₗ[ℚ] V),
      LinearMap.det_smul, LinearMap.det_id, mul_one]
  rcases Nat.even_or_odd (Module.finrank ℚ V) with he | ho
  · exact he
  · rw [ho.neg_one_pow] at hd
    nlinarith [sq_nonneg T.det]

/-- Functoriality turns the action of the square into the square of the action. -/
theorem symmetry_case : H1 := by
  intro M _ h k hk
  obtain ⟨hfin, e, he⟩ := h
  letI : Module.Finite ℚ (BettiSpace M k) := hfin k hk
  let F := (singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)
  let f := TopCat.ofHom (⟨e, e.continuous⟩ : C(M, M))
  have hs : (F.map (f ≫ f)).hom = -(LinearMap.id : BettiSpace M k →ₗ[ℚ] BettiSpace M k) :=
    he k hk
  rw [Functor.map_comp] at hs
  exact even_basis _ (even_of_square _ (F.map f).hom hs)

theorem main : H1 → H2 → type_of% @OMA.S_mo_57442.main := by
  classical
  intro h1 h2 M _ _ _ A g hA hg hAK hE k hk
  by_cases hs : (∀ j : ℕ, Odd j → Module.Finite ℚ (BettiSpace M j)) ∧
      (∃ e : M ≃ₜ M, ∀ j : ℕ, Odd j →
        let F := (singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj (ModuleCat.of ℚ ℚ)
        let f := TopCat.ofHom (⟨e, e.continuous⟩ : C(M, M))
        (F.map (f ≫ f)).hom = -(LinearMap.id : BettiSpace M j →ₗ[ℚ] BettiSpace M j))
  · exact h1 M hs k hk
  · obtain ⟨hfin, heven⟩ := h2 M A g hA hg hAK hE hs k hk
    letI : Module.Finite ℚ (BettiSpace M k) := hfin
    exact even_basis _ heven

end OMA.R_mo_57442_R1
