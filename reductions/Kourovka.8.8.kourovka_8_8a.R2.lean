import FormalConjectures.Kourovka.«8_8»
import Mathlib.GroupTheory.Nilpotent

-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R2

/-- A finite nilpotent group with a conjugacy-class representative in every
class coming from a single cyclic subgroup must be cyclic. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] (a : G),
    (∀ g : G, ∃ n : ℤ, IsConj g (a ^ n)) → IsCyclic G

/-- A sufficient construction in the complementary regime: an infinite,
finitely generated group with exactly two conjugacy classes. -/
def H2 : Prop :=
  ∃ (G : Type) (_ : Group G), Infinite G ∧ Group.FG G ∧
    ∃ a : G, a ≠ 1 ∧ ∀ g : G, g ≠ 1 → IsConj g a

/-- A proper cyclic subgroup would lie in a normal maximal subgroup, which
would then contain every conjugate of every power of its generator. -/
theorem finite_nilpotent_case : H1 := by
  intro G instG instFinite instNilpotent a h
  classical
  letI : Finite (Subgroup G) := Finite.of_injective
    (fun M : Subgroup G => (M : Set G)) SetLike.coe_injective
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨a, ?_⟩
  rcases eq_top_or_exists_le_coatom (Subgroup.zpowers a) with ha | ⟨M, hM, hle⟩
  · exact ha
  · exfalso
    have hn : M.Normal :=
      Subgroup.NormalizerCondition.normal_of_coatom M
        (Group.normalizerCondition_of_isNilpotent (G := G)) hM
    apply hM.ne_top
    apply top_unique
    intro g _
    obtain ⟨n, hn'⟩ := h g
    obtain ⟨x, hx⟩ := isConj_iff.mp hn'.symm
    exact hx ▸ hn.conj_mem _ (hle (Subgroup.zpow_mem_zpowers a n)) x

/-- Under the finite obstruction, adding an explicit exclusion of the finite
nilpotent regime to the witness conditions does not change the search. -/
private theorem witness_iff_outside (h₁ : H1) {G : Type} [Group G] {a : G}
    (hcover : ∀ g : G, ∃ n : ℤ, IsConj g (a ^ n)) :
    (¬ IsCyclic G) ↔ (¬ (Finite G ∧ Group.IsNilpotent G)) ∧ ¬ IsCyclic G := by
  constructor
  · intro hnc
    refine ⟨?_, hnc⟩
    rintro ⟨hfin, hnil⟩
    exact hnc (@h₁ G _ hfin hnil a hcover)
  · exact And.right

/-- In an abelian group the two classes would be singletons, contrary to
infinitude. -/
private theorem infinite_two_classes_not_cyclic {G : Type} [Group G] [Infinite G]
    {a : G} (hc : ∀ g : G, g ≠ 1 → IsConj g a) : ¬ IsCyclic G := by
  intro hcyc
  classical
  letI : CommGroup G := IsCyclic.commGroup
  have hf : Function.Surjective (fun b : Bool => if b then a else (1 : G)) := by
    intro g
    by_cases hg : g = 1
    · exact ⟨false, by simpa using hg.symm⟩
    · exact ⟨true, by simpa using (isConj_iff_eq.mp (hc g hg)).symm⟩
  letI : Finite G := Finite.of_surjective _ hf
  exact not_finite G

-- In the two-class construction the only powers needed are a⁰ and a¹.
theorem main : H1 → H2 → type_of% @Kourovka.«8.8».kourovka_8_8a := by
  intro h₁ h₂
  obtain ⟨G, instG, hinf, hfg, a, _, hc⟩ := h₂
  letI : Infinite G := hinf
  have hcover : ∀ g : G, ∃ n : ℤ, IsConj g (a ^ n) := by
    intro g
    by_cases hg : g = 1
    · exact ⟨0, by simp [hg]⟩
    · exact ⟨1, by simpa using hc g hg⟩
  have hout : ¬ (Finite G ∧ Group.IsNilpotent G) := by
    rintro ⟨hfin, _⟩
    exact @not_finite G hinf hfin
  exact ⟨G, instG, (witness_iff_outside h₁ hcover).mpr
    ⟨hout, infinite_two_classes_not_cyclic hc⟩, hfg, a, hcover⟩

end OMA.R_Kourovka_8_8_kourovka_8_8a_R2
