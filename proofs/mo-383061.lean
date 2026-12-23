import OMAStatements.S_mo_383061

namespace OMA.W383061

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open scoped TensorProduct

instance algInst : Algebra (ZMod 4) (ZMod 2) :=
  (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)).toAlgebra

theorem two_smul_zero (r : ZMod 4) (x : ZMod 2) (h : 2 * r = 0) : r • x = 0 := by
  revert r x; decide

noncomputable abbrev AA : ModuleCat.{0} (ZMod 4) := ModuleCat.of (ZMod 4) (AlgCat.of (ZMod 4) (ZMod 2))

noncomputable abbrev alg : MonObj AA :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of (ZMod 4) (ZMod 2))

def pl : ZMod 2 →ₗ[ZMod 4] ZMod 4 where
  toFun x := if x = 0 then 0 else 2
  map_add' := by decide
  map_smul' := by decide

noncomputable abbrev pp : AA ⟶ 𝟙_ (ModuleCat.{0} (ZMod 4)) := ModuleCat.ofHom pl

theorem comm : (β_ AA AA).hom ≫ alg.mul = alg.mul := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a b
  change ZMod 2 at a
  change ZMod 2 at b
  show b * a = a * b
  exact mul_comm b a

theorem iso : IsIso (MonoidalClosed.curry (alg.mul ≫ pp)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b h
    have h1 := congrArg (fun g : (AA ⟶ 𝟙_ (ModuleCat.{0} (ZMod 4))) => g.hom (1 : ZMod 2)) h
    change pl ((1 : ZMod 2) * (a : ZMod 2)) = pl ((1 : ZMod 2) * (b : ZMod 2)) at h1
    change (a : ZMod 2) = (b : ZMod 2)
    generalize (a : ZMod 2) = a' at h1 ⊢
    generalize (b : ZMod 2) = b' at h1 ⊢
    revert a' b'; decide
  · intro g
    change (AA ⟶ 𝟙_ (ModuleCat.{0} (ZMod 4))) at g
    have hg : 2 * (g.hom (1 : ZMod 2) : ZMod 4) = 0 := by
      have := g.hom.map_smul (2 : ZMod 4) (1 : ZMod 2)
      have h0 : ((2 : ZMod 4) • (1 : ZMod 2)) = 0 := by decide
      rw [h0, map_zero] at this
      exact this.symm
    have key : ∀ r : ZMod 4, 2 * r = 0 → ∃ a : ZMod 2, pl a = r := by decide
    obtain ⟨a, ha⟩ := key _ hg
    refine ⟨(a : ZMod 2), ?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ZMod 2 at x
    rw [ModuleCat.monoidalClosed_curry]
    change pl (x * a) = g.hom x
    have hx : ∀ x : ZMod 2, g.hom x = pl (x * a) := by
      intro x
      have : x = 0 ∨ x = 1 := by revert x; decide
      rcases this with rfl | rfl
      · simp
      · rw [one_mul, ha]
    exact (hx x).symm

theorem nocomon (d : ComonObj AA) : False := by
  have h0 : (d.counit ▷ AA) ≫ (λ_ AA).hom = 0 := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    change ZMod 2 at a
    change ZMod 2 at b
    have hg : 2 * (d.counit.hom a : ZMod 4) = 0 := by
      have := d.counit.hom.map_smul (2 : ZMod 4) a
      have h0 : ((2 : ZMod 4) • a) = 0 := two_smul_zero 2 a (by decide)
      rw [h0, map_zero] at this
      exact this.symm
    have := two_smul_zero _ b hg
    exact this
  have h1 : d.comul ≫ (d.counit ▷ AA) ≫ (λ_ AA).hom = 𝟙 AA := by
    rw [← Category.assoc, ComonObj.counit_comul]; simp
  rw [h0, Limits.comp_zero] at h1
  have h2 := congrArg (fun g : AA ⟶ AA => g.hom (1 : ZMod 2)) h1
  have h3 : ((0 : ZMod 2)) = 1 := h2
  exact absurd h3 (by decide)

end OMA.W383061

theorem OMA.solution : type_of% @OMA.S_mo_383061.main := by
  intro h
  obtain ⟨d, -⟩ := h (ModuleCat.{0} (ZMod 4)) OMA.W383061.AA OMA.W383061.alg OMA.W383061.pp
    OMA.W383061.comm OMA.W383061.iso
  exact OMA.W383061.nocomon d
