-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2407_01164
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff

/-!
Reduction R1 for arxiv-2407.01164 (Coxeter groups and elementary equivalence
with torsion generation, Andre and Paolini, Conjecture 1.3).

We unconditionally prove:
1. Transport of `IsCoxeterGroup` along group isomorphisms.
2. All finite Coxeter groups: any group elementarily equivalent to a finite
   group `W` in `groupLanguage` is isomorphic to `W`, hence a Coxeter group
   whenever `W` is.
3. All finitely generated commutative Coxeter groups: every simple reflection
   is an involution, so commutativity forces every element to have order
   dividing 2; finite generation then forces finiteness, discharged by (2).

The remaining infinite non-commutative finitely generated Coxeter groups split
cleanly into:
- `H1`: the infinite dihedral case `Nonempty (W ≃* DihedralGroup 0)`;
- `H2`: all other infinite non-commutative finitely generated Coxeter groups.
-/

namespace OMA.R_arxiv_2407_01164_R1

private lemma isCoxeterGroup_of_mulEquiv {W G : Type} [Group W] [Group G]
    (e : W ≃* G) (hW : IsCoxeterGroup W) : IsCoxeterGroup G := by
  rcases hW.nonempty_system with ⟨B, M, ⟨cs⟩⟩
  exact ⟨⟨B, M, ⟨cs.map e⟩⟩⟩

private lemma mulEquiv_of_finite_of_elementarilyEquivalent
    {W G : Type} [Group W] [Group G]
    (hfin : Finite W)
    (heq : @FirstOrder.Language.ElementarilyEquivalent
      OMA.S_arxiv_2407_01164.groupLanguage W G
      (OMA.S_arxiv_2407_01164.groupStructure W)
      (OMA.S_arxiv_2407_01164.groupStructure G)) :
    Nonempty (W ≃* G) := by
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq W := Classical.decEq W
  let _ := OMA.S_arxiv_2407_01164.groupStructure W
  let _ := OMA.S_arxiv_2407_01164.groupStructure G
  let m : ℕ := Fintype.card W
  let e : Fin m ≃ W := (Fintype.equivFin W).symm
  let varFin : ∀ {k : ℕ}, Fin k →
      OMA.S_arxiv_2407_01164.groupLanguage.Term (Empty ⊕ Fin k) :=
    fun i => FirstOrder.Language.Term.var (Sum.inr i)
  let mulTerm : ∀ {k : ℕ},
      OMA.S_arxiv_2407_01164.groupLanguage.Term (Empty ⊕ Fin k) →
      OMA.S_arxiv_2407_01164.groupLanguage.Term (Empty ⊕ Fin k) →
      OMA.S_arxiv_2407_01164.groupLanguage.Term (Empty ⊕ Fin k) :=
    fun t₁ t₂ => FirstOrder.Language.Functions.apply₂
      (L := OMA.S_arxiv_2407_01164.groupLanguage)
      OMA.S_arxiv_2407_01164.GroupSymbol.mul t₁ t₂
  let φ_inj : OMA.S_arxiv_2407_01164.groupLanguage.BoundedFormula Empty m :=
    FirstOrder.Language.BoundedFormula.iInf fun p : Fin m × Fin m =>
      if p.1 = p.2 then ⊤ else ((varFin p.1).bdEqual (varFin p.2)).not
  let φ_surj : OMA.S_arxiv_2407_01164.groupLanguage.BoundedFormula Empty m :=
    FirstOrder.Language.BoundedFormula.all <|
      FirstOrder.Language.BoundedFormula.iSup fun i : Fin m =>
        (varFin (Fin.last m)).bdEqual (varFin (Fin.castSucc i))
  let φ_mul : OMA.S_arxiv_2407_01164.groupLanguage.BoundedFormula Empty m :=
    FirstOrder.Language.BoundedFormula.iInf fun p : Fin m × Fin m =>
      (mulTerm (varFin p.1) (varFin p.2)).bdEqual (varFin (e.symm (e p.1 * e p.2)))
  let ψ : OMA.S_arxiv_2407_01164.groupLanguage.Sentence := (φ_inj ⊓ φ_surj ⊓ φ_mul).exs
  have hreal : ∀ (H : Type) [Group H],
      @FirstOrder.Language.Sentence.Realize
        OMA.S_arxiv_2407_01164.groupLanguage H
        (OMA.S_arxiv_2407_01164.groupStructure H) ψ ↔
      ∃ xs : Fin m → H,
        (∀ i j : Fin m, i ≠ j → xs i ≠ xs j) ∧
        (∀ y : H, ∃ i : Fin m, y = xs i) ∧
        (∀ i j : Fin m, xs i * xs j = xs (e.symm (e i * e j))) := by
    intro H _
    let _ := OMA.S_arxiv_2407_01164.groupStructure H
    simp only [ψ, φ_inj, φ_surj, φ_mul, varFin, mulTerm,
      FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.BoundedFormula.realize_exs,
      FirstOrder.Language.BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_iInf,
      FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_iSup,
      FirstOrder.Language.BoundedFormula.realize_bdEqual,
      FirstOrder.Language.Term.realize_var,
      Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    refine exists_congr fun xs => ?_
    constructor
    · rintro ⟨⟨hinj, hsurj⟩, hmul⟩
      refine ⟨fun i j hij => ?_, hsurj, fun i j => ?_⟩
      · have h := hinj (i, j)
        simp only [hij, ↓reduceIte,
          FirstOrder.Language.BoundedFormula.realize_not,
          FirstOrder.Language.BoundedFormula.realize_bdEqual,
          FirstOrder.Language.Term.realize_var, Sum.elim_inr] at h
        exact h
      · exact hmul (i, j)
    · rintro ⟨hinj, hsurj, hmul⟩
      refine ⟨⟨fun p => ?_, hsurj⟩, fun p => ?_⟩
      · by_cases hp : p.1 = p.2
        · simp [hp]
        · simp only [hp, ↓reduceIte,
            FirstOrder.Language.BoundedFormula.realize_not,
            FirstOrder.Language.BoundedFormula.realize_bdEqual,
            FirstOrder.Language.Term.realize_var, Sum.elim_inr]
          exact hinj p.1 p.2 hp
      · exact hmul p.1 p.2
  have hW : W ⊨ ψ := by
    rw [hreal W]
    refine ⟨e, fun i j hij h => hij (e.injective h),
      fun y => ⟨e.symm y, (e.apply_symm_apply y).symm⟩,
      fun i j => (e.apply_symm_apply (e i * e j)).symm⟩
  have hG : G ⊨ ψ := (heq.realize_sentence ψ).mp hW
  rw [hreal G] at hG
  rcases hG with ⟨xs, hinj, hsurj, hmul⟩
  have hxs_inj : Function.Injective xs := by
    intro i j hij
    by_contra hne
    exact hinj i j hne hij
  have hxs_surj : Function.Surjective xs := fun y => by
    rcases hsurj y with ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  let f : W → G := fun w => xs (e.symm w)
  have hf_mul : ∀ w₁ w₂ : W, f (w₁ * w₂) = f w₁ * f w₂ := by
    intro w₁ w₂
    dsimp [f]
    have h := hmul (e.symm w₁) (e.symm w₂)
    rw [e.apply_symm_apply w₁, e.apply_symm_apply w₂] at h
    exact h.symm
  have hf_bij : Function.Bijective f :=
    ⟨hxs_inj.comp e.symm.injective, hxs_surj.comp e.symm.surjective⟩
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' f hf_mul) hf_bij⟩

private lemma case_finite {W G : Type} [Group W] [Group G]
    (hfin : Finite W) (hcox : IsCoxeterGroup W)
    (heq : @FirstOrder.Language.ElementarilyEquivalent
      OMA.S_arxiv_2407_01164.groupLanguage W G
      (OMA.S_arxiv_2407_01164.groupStructure W)
      (OMA.S_arxiv_2407_01164.groupStructure G)) :
    IsCoxeterGroup G := by
  rcases mulEquiv_of_finite_of_elementarilyEquivalent hfin heq with ⟨e⟩
  exact isCoxeterGroup_of_mulEquiv e hcox

private lemma finite_of_fg_isCoxeterGroup_comm {W : Type} [Group W]
    (hfg : Group.FG W) (hcox : IsCoxeterGroup W) (hcomm : IsMulCommutative W) :
    Finite W := by
  classical
  have hsq : ∀ w : W, w * w = 1 := by
    rcases hcox.nonempty_system with ⟨B, M, ⟨cs⟩⟩
    intro w
    refine cs.simple_induction (p := fun x => x * x = 1) w
      (fun i => cs.simple_mul_simple_self i) (mul_one 1) ?_
    intro u v hu hv
    calc (u * v) * (u * v)
        = u * (v * u) * v := by simp only [mul_assoc]
      _ = u * (u * v) * v := by rw [hcomm.is_comm.comm v u]
      _ = (u * u) * (v * v) := by simp only [mul_assoc]
      _ = 1 := by rw [hu, hv, mul_one]
  let _ : CommGroup W := { ‹Group W› with mul_comm := hcomm.is_comm.comm }
  rcases hfg with ⟨S, hS⟩
  have hprod_mul : ∀ T₁ T₂ : Finset W,
      (∏ x ∈ T₁, x) * (∏ x ∈ T₂, x) = ∏ x ∈ symmDiff T₁ T₂, x := by
    intro T₁ T₂
    have hdisj1 : Disjoint (T₁ \ T₂) (T₁ ∩ T₂) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    have hdisj2 : Disjoint (T₁ ∩ T₂) (T₂ \ T₁) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
    have hdisj3 : Disjoint (T₁ \ T₂) (T₂ \ T₁) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    have hp1 : ∏ x ∈ T₁, x = (∏ x ∈ T₁ \ T₂, x) * (∏ x ∈ T₁ ∩ T₂, x) := by
      rw [← Finset.prod_union hdisj1, Finset.sdiff_union_inter]
    have hp2 : ∏ x ∈ T₂, x = (∏ x ∈ T₁ ∩ T₂, x) * (∏ x ∈ T₂ \ T₁, x) := by
      rw [← Finset.prod_union hdisj2, Finset.inter_comm, Finset.union_comm, Finset.sdiff_union_inter]
    have h3 : symmDiff T₁ T₂ = (T₁ \ T₂) ∪ (T₂ \ T₁) := rfl
    rw [h3, Finset.prod_union hdisj3, hp1, hp2]
    calc ((∏ x ∈ T₁ \ T₂, x) * (∏ x ∈ T₁ ∩ T₂, x)) *
            ((∏ x ∈ T₁ ∩ T₂, x) * (∏ x ∈ T₂ \ T₁, x))
        = (∏ x ∈ T₁ \ T₂, x) * ((∏ x ∈ T₁ ∩ T₂, x) * (∏ x ∈ T₁ ∩ T₂, x)) *
            (∏ x ∈ T₂ \ T₁, x) := by simp only [mul_assoc]
      _ = (∏ x ∈ T₁ \ T₂, x) * 1 * (∏ x ∈ T₂ \ T₁, x) := by rw [hsq]
      _ = (∏ x ∈ T₁ \ T₂, x) * (∏ x ∈ T₂ \ T₁, x) := by rw [mul_one]
  let P : Finset W := S.powerset.image (fun T => ∏ x ∈ T, x)
  have hmem : ∀ w : W, w ∈ P := by
    intro w
    have hw : w ∈ Subgroup.closure (S : Set W) := hS.symm ▸ Subgroup.mem_top w
    refine Subgroup.closure_induction (p := fun x _ => x ∈ P) ?_ ?_ ?_ ?_ hw
    · intro x hx
      refine Finset.mem_image.mpr ⟨{x}, ?_, by simp⟩
      exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx)
    · exact Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset S, by simp⟩
    · intro x y _ _ hx hy
      rcases Finset.mem_image.mp hx with ⟨T₁, hT₁, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨T₂, hT₂, rfl⟩
      refine Finset.mem_image.mpr ⟨symmDiff T₁ T₂, ?_, (hprod_mul T₁ T₂).symm⟩
      rw [Finset.mem_powerset] at hT₁ hT₂ ⊢
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · exact hT₁ (Finset.mem_sdiff.mp hz1).1
      · exact hT₂ (Finset.mem_sdiff.mp hz2).1
    · intro x _ hx
      have hinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (hsq x)
      rwa [hinv]
  have huniv : (Set.univ : Set W) ⊆ (P : Set W) := fun w _ => hmem w
  exact Set.finite_univ_iff.mp (P.finite_toSet.subset huniv)

def H1 : Prop :=
  ∀ (W G : Type) [Group W] [Group G],
    Nonempty (W ≃* DihedralGroup 0) →
    OMA.S_arxiv_2407_01164.FinitelyTorsionGenerated G →
    @FirstOrder.Language.ElementarilyEquivalent
      OMA.S_arxiv_2407_01164.groupLanguage W G
      (OMA.S_arxiv_2407_01164.groupStructure W)
      (OMA.S_arxiv_2407_01164.groupStructure G) →
    IsCoxeterGroup G

def H2 : Prop :=
  ∀ (W G : Type) [Group W] [Group G],
    Infinite W →
    IsEmpty (W ≃* DihedralGroup 0) →
    ¬ IsMulCommutative W →
    Group.FG W →
    IsCoxeterGroup W →
    OMA.S_arxiv_2407_01164.FinitelyTorsionGenerated G →
    @FirstOrder.Language.ElementarilyEquivalent
      OMA.S_arxiv_2407_01164.groupLanguage W G
      (OMA.S_arxiv_2407_01164.groupStructure W)
      (OMA.S_arxiv_2407_01164.groupStructure G) →
    IsCoxeterGroup G

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2407_01164.main := by
  intro hH1 hH2 W G _ _ hfg hcox hftg heq
  by_cases hfin : Finite W
  · exact case_finite hfin hcox heq
  · have hinf : Infinite W := not_finite_iff_infinite.mp hfin
    have hnc : ¬ IsMulCommutative W :=
      fun hcomm => hfin (finite_of_fg_isCoxeterGroup_comm hfg hcox hcomm)
    by_cases hdih : Nonempty (W ≃* DihedralGroup 0)
    · exact hH1 W G hdih hftg heq
    · exact hH2 W G hinf (not_nonempty_iff.mp hdih) hnc hfg hcox hftg heq

end OMA.R_arxiv_2407_01164_R1
