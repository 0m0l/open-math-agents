import OMAStatements.S_mo_477612
import Mathlib

-- Problem: mo-477612
-- Upstream: https://mathoverflow.net/questions/477612
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory OMA.S_mo_477612

namespace OMA.Aux_mo_477612

abbrev B := InducedCategory Bool (ULift.down : ULift.{1} Bool → Bool)
abbrev U := InducedCategory Unit (ULift.down : ULift.{1} Unit → Unit)
def low : B := ULift.up false
def pt : U := ULift.up ()
def incl : U ⥤ B := (Functor.const U).obj low
def ret : B ⥤ U := (Functor.const B).obj pt

local instance (x y : B) : Subsingleton (x ⟶ y) := ⟨by intro f g; ext; all_goals exact Subsingleton.elim _ _⟩
local instance (x y : U) : Subsingleton (x ⟶ y) := ⟨by intro f g; ext; all_goals exact Subsingleton.elim _ _⟩

instance : incl.Full where
  map_surjective := by
    intro X Y g
    exact ⟨InducedCategory.homMk (homOfLE (by trivial)), Subsingleton.elim _ _⟩

instance : incl.Faithful where
  map_injective := by intro X Y a b _; exact Subsingleton.elim _ _

def adj : incl ⊣ ret := Adjunction.mkOfUnitCounit {
  unit := { app := fun _ => InducedCategory.homMk (homOfLE (by trivial))
            naturality := by intros; exact Subsingleton.elim _ _ }
  counit := { app := fun _ => InducedCategory.homMk (homOfLE (by exact bot_le))
              naturality := by intros; exact Subsingleton.elim _ _ }
  left_triangle := by ext; all_goals exact Subsingleton.elim _ _
  right_triangle := by ext; all_goals exact Subsingleton.elim _ _
}

lemma unique {C : Type*} [Category C] {P A B Z W : C}
    {a : P ⟶ A} {b : P ⟶ B} {c : A ⟶ Z} {d : B ⟶ Z}
    (h : IsPullbackSquare a b c d) {x y : W ⟶ P}
    (ha : x ≫ a = y ≫ a) (hb : x ≫ b = y ≫ b) : x = y :=
  (h.2 (y ≫ a) (y ≫ b) (by simp only [Category.assoc, h.1])).unique
    ⟨ha, hb⟩ ⟨rfl, rfl⟩

end OMA.Aux_mo_477612

open OMA.Aux_mo_477612

theorem OMA.solution : type_of% @OMA.S_mo_477612.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X A Y B _ _ _ _ i j Q _ _ a L R b K e
    exact ⟨(a.comp b).restrictFullyFaithful (Functor.FullyFaithful.id B)
      (Functor.FullyFaithful.ofFullyFaithful i) e (Iso.refl _)⟩
  · intro X A Y B _ _ _ _ i P _ _ a j Q _ _ b L R K e θ h F hf
    let M := R.obj (i.obj F)
    let N := j.obj (Q.obj M)
    let f : N ⟶ M := b.counit.app M
    let t (Z : Y) := i.map (θ.app Z) ≫ e.inv.app (Q.obj Z)
    have ht (Z : Y) : t Z ≫ L.map (b.counit.app Z) = a.counit.app (L.obj Z) := by
      rw [show t Z = _ from rfl, Category.assoc, h]
    have hm : IsIso (t M ≫ L.map f) := by
      rw [show t M ≫ L.map f = _ from ht M]
      exact a.isIso_counit_app_iff_mem_essImage.mpr hf
    have hn : IsIso (t N ≫ L.map (b.counit.app N)) := by
      rw [ht]
      exact a.isIso_counit_app_of_iso (e.app (Q.obj M))
    have hc : IsIso (b.counit.app N) :=
      b.isIso_counit_app_iff_mem_essImage.mpr (j.obj_mem_essImage _)
    have hi := IsIso.of_isIso_comp_right (t N) (L.map (b.counit.app N))
    have hq : IsIso (Q.map f) :=
      isIso_of_hom_comp_eq_id _ (b.right_triangle_components M)
    have nat : i.map (P.map (L.map f)) ≫ t M = t N ≫ L.map (j.map (Q.map f)) := by
      dsimp [t]
      rw [← Category.assoc, ← i.map_comp]
      have r := θ.naturality f
      simp only [Functor.comp_map] at r
      rw [r, i.map_comp, Category.assoc, Category.assoc (i.map (θ.app N)) (e.inv.app _)]
      exact congrArg (i.map (θ.app N) ≫ ·) (e.inv.naturality (Q.map f))
    have he : IsIso (i.map (P.map (L.map f)) ≫ t M) := by rw [nat]; infer_instance
    have := epi_of_epi (i.map (P.map (L.map f))) (t M)
    have := mono_of_mono (t M) (L.map f)
    have hs : IsSplitMono (t M) := by
      exact ⟨⟨L.map f ≫ inv (t M ≫ L.map f), by rw [← Category.assoc]; simp⟩⟩
    have := isIso_of_epi_of_isSplitMono (t M)
    exact IsIso.of_isIso_comp_left (t M) (L.map f)
  · intro X A Y B _ _ _ _ i j Q _ _ b L R F h
    have := b.isIso_counit_app_iff_mem_essImage.mpr h
    exact ⟨this, by infer_instance⟩
  · refine ⟨B, B, B, U, inferInstance, inferInstance, inferInstance, inferInstance,
      𝟭 B, 𝟭 B, inferInstance, inferInstance, Adjunction.id,
      incl, ret, inferInstance, inferInstance, adj, 𝟭 B, 𝟭 B, Adjunction.id,
      incl, Iso.refl _, ULift.up true, (𝟭 B).obj_mem_essImage _, ?_⟩
    intro h
    change IsIso ((𝟭 B).map (adj.counit.app (ULift.up true))) at h
    let g := inv ((𝟭 B).map (adj.counit.app (ULift.up true)))
    have hh : true ≤ false := leOfHom g.hom
    exact absurd hh (by decide)
  · intro C _ X Y S A B D px py f a b c d r s k i q u v w qc qs ha hb hd
      kc kd ia ib hq ua ub vc vd wr ws stable cancel hv hu hw
    subst q
    have square : IsPullbackSquare (r ≫ f) i v k := by
      constructor
      · apply unique hb
        · rw [Category.assoc, vc, Category.comp_id, Category.assoc, kc, ← Category.assoc, ia]
        · rw [Category.assoc, vd, Category.comp_id, Category.assoc, kd, ← Category.assoc, ib, hd.1]
      intro W l m eq
      have h₁ : (m ≫ a) ≫ f = l := by
        rw [Category.assoc, ← kc, ← Category.assoc, ← eq, Category.assoc, vc, Category.comp_id]
      have h₂ : (m ≫ b) ≫ f = l := by
        rw [Category.assoc, ← kd, ← Category.assoc, ← eq, Category.assoc, vd, Category.comp_id]
      obtain ⟨z, ⟨zr, zs⟩, hz⟩ := hd.2 _ _ (h₁.trans h₂.symm)
      refine ⟨z, ⟨by rw [← Category.assoc, zr, h₁], unique ha
        (by rw [Category.assoc, ia, zr]) (by rw [Category.assoc, ib, zs])⟩, ?_⟩
      intro y hy
      exact hz y ⟨by rw [← ia, ← Category.assoc, hy.2], by rw [← ib, ← Category.assoc, hy.2]⟩
    have eq : w ≫ i = u := unique ha (by rw [Category.assoc, ia, wr, ua])
      (by rw [Category.assoc, ib, ws, ub])
    exact ⟨square, eq, cancel w i (eq.symm ▸ hu) (stable square hv), hw⟩
