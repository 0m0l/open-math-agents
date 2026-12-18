import OMAStatements.S_mo_444845
import Mathlib

-- Problem: mo-444845
-- Upstream: https://mathoverflow.net/questions/444845
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_444845.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C D _ _ I T X Y u v hu hv
    obtain ⟨f, hf⟩ := (hu Y).2 v
    obtain ⟨g, hg⟩ := (hv X).2 u
    change u ≫ I.map f = v at hf
    change v ≫ I.map g = u at hg
    refine ⟨⟨f, g, ?_, ?_⟩, hf, hg⟩
    · apply (hu X).1
      dsimp only
      rw [Functor.map_comp, ← Category.assoc, hf, hg, I.map_id, Category.comp_id]
    · apply (hv Y).1
      dsimp only
      rw [Functor.map_comp, ← Category.assoc, hg, hf, I.map_id, Category.comp_id]
  · intro C D _ _ I _ _ X A
    simp only [Category.id_comp]
    exact ⟨I.map_injective, I.map_surjective⟩
  · intro C D _ _ L I adj T A
    exact (adj.homEquiv T A).bijective
  · intro C D _ _ I X Y P j l hp U V Q k m hq u v hu hv
    obtain ⟨w, ⟨hw, hw'⟩, _⟩ := hp (u ≫ I.map k) (v ≫ I.map m)
    refine ⟨w, hw, hw', ?_⟩
    intro A
    constructor
    · intro f g e
      change w ≫ I.map f = w ≫ I.map g at e
      apply (hq (k ≫ f) (m ≫ f)).unique
      · exact ⟨rfl, rfl⟩
      constructor
      · apply (hu A).1
        simp only [Functor.map_comp, ← Category.assoc, ← hw]
        rw [Category.assoc, Category.assoc, e]
      · apply (hv A).1
        simp only [Functor.map_comp, ← Category.assoc, ← hw']
        rw [Category.assoc, Category.assoc, e]
    · intro a
      obtain ⟨b, hb⟩ := (hu A).2 (j ≫ a)
      obtain ⟨c, hc⟩ := (hv A).2 (l ≫ a)
      obtain ⟨f, ⟨hf, hf'⟩, _⟩ := hq b c
      refine ⟨f, (hp (j ≫ a) (l ≫ a)).unique ?_ ⟨rfl, rfl⟩⟩
      constructor
      · rw [← Category.assoc, hw, Category.assoc, ← Functor.map_comp, hf]
        exact hb
      · rw [← Category.assoc, hw', Category.assoc, ← Functor.map_comp, hf']
        exact hc
  · intro C D _ _ I T X u
    constructor
    · intro h A
      constructor
      · intro f g e
        exact congrArg Quiver.Hom.op ((h A.unop).1 (a₁ := f.unop) (a₂ := g.unop)
          (congrArg Quiver.Hom.unop e))
      · intro a
        obtain ⟨f, hf⟩ := (h A.unop).2 a.unop
        exact ⟨f.op, congrArg Quiver.Hom.op hf⟩
    · intro h A
      constructor
      · intro f g e
        exact congrArg Quiver.Hom.unop ((h (Opposite.op A)).1 (a₁ := f.op) (a₂ := g.op)
          (congrArg Quiver.Hom.op e))
      · intro a
        obtain ⟨f, hf⟩ := (h (Opposite.op A)).2 a.op
        exact ⟨f.unop, congrArg Quiver.Hom.unop hf⟩
  · intro C D _ _ I T A z t Z s hz ht hs a ha hta hex
    obtain ⟨X, u, hu⟩ := hex
    obtain ⟨f, hf⟩ := (hu A).2 a
    change u ≫ I.map f = a at hf
    have eq : f = Z X := by
      apply hs
      apply (hu A).1
      exact (ht X u f).trans ((congrArg t hf).trans (hta.trans (hz X u).symm))
    exact ha (hf.symm.trans (eq ▸ hz X u))
