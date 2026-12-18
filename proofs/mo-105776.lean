import OMAStatements.S_mo_105776

open OMA.S_mo_105776
open CategoryTheory MonoidalCategory MonoidalClosed

namespace OMA.P_mo_105776

abbrev U : ZSet := 𝟙_ ZSet

def k : G2 := Multiplicative.ofAdd (1 : ZMod 2)

def reg : ZSet where
  obj _ := G2
  map f := TypeCat.ofHom (fun x => (show G2 from f) * x)
  map_id _ := by
    ext x
    change (1 : G2) * x = x
    exact one_mul x
  map_comp f g := by
    ext x
    change ((show G2 from g) * (show G2 from f)) * x = (show G2 from g) * ((show G2 from f) * x)
    exact mul_assoc _ _ _

def tau (F : ZSet) : F ⟶ F where
  app x := F.map (k : x ⟶ x)
  naturality x y f := by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg (fun a : x ⟶ y => F.map a)
      (show k * (show G2 from f) = (show G2 from f) * k from mul_comm _ _)

lemma tau_comm {F G : ZSet} (f : F ⟶ G) :
    tau F ≫ f = f ≫ tau G := by
  apply NatTrans.ext
  funext x
  exact f.naturality (k : x ⟶ x)

lemma tau_ne : tau reg ≠ 𝟙 reg := by
  intro h
  have h' := congrArg (fun t : reg ⟶ reg => t.app (SingleObj.star G2) (1 : G2)) h
  change k * 1 = (1 : G2) at h'
  rw [mul_one] at h'
  have h'' := congrArg Multiplicative.toAdd h'
  change (1 : ZMod 2) = 0 at h''
  exact (by decide : (1 : ZMod 2) ≠ 0) h''

lemma unit_end (f : U ⟶ U) : f = 𝟙 U := by
  apply NatTrans.ext
  funext x
  ext y
  haveI : Subsingleton (U.obj x) := by
    change Subsingleton PUnit
    infer_instance
  exact Subsingleton.elim _ _

lemma unit_map_eq_id {X : ZSet} (g : X ⟶ X)
    (h : (ihom U).map g = 𝟙 _) : g = 𝟙 X := by
  have q := uncurry_natural_right (curry (λ_ X).hom) g
  rw [h, Category.comp_id, uncurry_curry] at q
  apply (cancel_epi (λ_ X).hom).mp
  simpa only [Category.comp_id] using q.symm

end OMA.P_mo_105776

open OMA.P_mo_105776

theorem OMA.solution : type_of% @OMA.S_mo_105776.main := by
  constructor
  · refine ⟨reg, reg, fun A => (pre (tau A)).app reg, ?_, ?_⟩
    · intro A A' f
      have hh := congrArg (fun g : A ⟶ A' => pre g) (tau_comm f)
      rw [pre_map, pre_map] at hh
      exact congrArg (fun t : ihom A' ⟶ ihom A => t.app reg) hh
    · rintro ⟨g, hg⟩
      have h := hg U
      change (pre (tau U)).app reg = (ihom U).map g at h
      rw [unit_end (tau U), pre_id] at h
      have hgid := unit_map_eq_id g h.symm
      have hreg := hg reg
      change (pre (tau reg)).app reg = (ihom reg).map g at hreg
      rw [hgid, (ihom reg).map_id] at hreg
      have q := congrArg
        (fun t : (ihom reg).obj reg ⟶ (ihom reg).obj reg =>
          uncurry (curry (ρ_ reg).hom ≫ t)) hreg
      rw [uncurry_pre_app, uncurry_curry, Category.comp_id, uncurry_curry,
        rightUnitor_naturality] at q
      apply tau_ne
      apply (cancel_epi (ρ_ reg).hom).mp
      simpa only [Category.comp_id] using q
  · let θ : ihom U ⟶ ihom U :=
      { app X := (ihom U).map (tau X)
        naturality X Y f := by
          rw [← (ihom U).map_comp, ← (ihom U).map_comp, tau_comm] }
    refine ⟨U, U, θ, ?_⟩
    rintro ⟨f, hf⟩
    rw [unit_end f, pre_id] at hf
    have q := congrArg (fun t : ihom U ⟶ ihom U => t.app reg) hf
    apply tau_ne
    exact unit_map_eq_id (tau reg) q
