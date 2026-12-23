import OMAStatements.S_mo_490165

-- Credit: @bigdegenenergy
namespace OMA.R_mo_490165_R1

open CategoryTheory
open OMA.S_mo_490165 (InInducedBlock)

/-- A nonzero invariant subspace gives a nonzero monomorphism in `FDRep`.
Simplicity makes that inclusion an isomorphism. -/
private theorem irreducible_of_simple {K : Type} [Group K] (W : FDRep ℂ K) [Simple W] :
    Representation.IsIrreducible W.ρ := by
  have hW : Nontrivial W := by
    by_contra! h
    let : Subsingleton W := h
    apply id_nonzero W
    apply ConcreteCategory.ext_apply
    intro x
    exact Subsingleton.elim _ _
  let : Nontrivial W := hW
  change IsSimpleOrder (Subrepresentation W.ρ)
  refine { toNontrivial := ?_, eq_bot_or_eq_top := ?_ }
  · apply nontrivial_of_ne (⊤ : Subrepresentation W.ρ) ⊥
    intro e
    obtain ⟨x, hx⟩ := exists_ne (0 : W)
    have ht : x ∈ (⊤ : Subrepresentation W.ρ).toSubmodule := Submodule.mem_top
    rw [e] at ht
    exact hx ((Submodule.mem_bot ℂ).mp ht)
  · intro S
    by_cases hS : S = ⊥
    · exact Or.inl hS
    right
    let f : FDRep.of S.toRepresentation ⟶ W :=
      ⟨FGModuleCat.ofHom S.toSubmodule.subtype, fun g => by
        apply ConcreteCategory.ext_apply
        intro x
        rfl⟩
    let : Mono f := ConcreteCategory.mono_of_injective f Subtype.val_injective
    have hn : f ≠ 0 := by
      intro he
      apply hS
      apply Subrepresentation.toSubmodule_injective
      apply le_antisymm _ bot_le
      intro x hx
      have hval := ConcreteCategory.congr_hom he (⟨x, hx⟩ : S.toSubmodule)
      exact (Submodule.mem_bot ℂ).mpr (show x = 0 from hval)
    let : IsIso f := (Simple.mono_isIso_iff_nonzero f).mpr hn
    apply Subrepresentation.toSubmodule_injective
    apply le_antisymm le_top
    intro x _
    obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso f).2 x
    change (y : W) = x at hy
    exact hy ▸ y.property

/-- In the abelian-centralizer case the local degree is one, independently of the
block congruences and exceptionality. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (D : Subgroup G),
    IsMulCommutative (Subgroup.centralizer (D : Set G)) →
    ∀ (W : FDRep ℂ (Subgroup.centralizer (D : Set G))), Simple W →
      Module.finrank ℂ W = 1

theorem abelianCentralizer : H1 := by
  intro G _ _ D hc W hs
  let := hc
  let := hs
  let := irreducible_of_simple W
  exact Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative (ρ := W.ρ)

/-- The remaining divisibility question, for nonabelian centralizers. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Fintype G]
    (P : Ideal (integralClosure ℤ ℂ)), P.IsMaximal → (p : integralClosure ℤ ℂ) ∈ P →
    ∀ (D : Subgroup G), IsCyclic D → IsPGroup p D →
    ¬ IsMulCommutative (Subgroup.centralizer (D : Set G)) →
    ∀ (W : FDRep ℂ (Subgroup.centralizer (D : Set G))), Simple W →
    (∀ h : Subgroup.centralizer (D : Set G), (h : G) ∈ D → W.ρ h = 1) →
    p ^ (Nat.card (Subgroup.centralizer (D : Set G)) / Nat.card D).factorization p ∣
      Module.finrank ℂ W →
    ∀ (V : FDRep ℂ G), Simple V → InInducedBlock P (Subgroup.centralizer (D : Set G)) W V →
    (∃ x ∈ D, ∀ q : ℚ, V.character x ≠ (q : ℂ)) →
    Module.finrank ℂ W ∣ Module.finrank ℂ V

theorem main : H1 → H2 → type_of% @OMA.S_mo_490165.main := by
  intro h1 h2 p hp G _ _ P hP hpP D hcyc hpg W hW hker hdef V hV hb hex
  by_cases hc : IsMulCommutative (Subgroup.centralizer (D : Set G))
  · rw [h1 G D hc W hW]
    exact one_dvd _
  · exact h2 p hp G P hP hpP D hcyc hpg hc W hW hker hdef V hV hb hex

end OMA.R_mo_490165_R1
