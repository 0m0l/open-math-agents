import OMAStatements.S_mo_265295
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Tactic

open OMA.S_mo_265295

namespace OMA.P_mo_265295

universe u

open Algebra

lemma stable (M : SymMonoidalCat)
    (hc : ∀ y, M.cat.comp (M.braid (M.tensorObj y y) y) (M.assocInv y y y) =
      M.cat.id (M.tensorObj (M.tensorObj y y) y))
    (y : M.cat.Obj) (a b : M.cat.Hom y y) :
    ∃ p : M.cat.Obj,
      M.cat.comp (M.tensorHom (M.cat.id p) a) (M.tensorHom (M.cat.id p) b) =
        M.cat.comp (M.tensorHom (M.cat.id p) b) (M.tensorHom (M.cat.id p) a) := by
  let i := M.cat.id y
  have rotate : M.tensorHom (M.tensorHom i i) a = M.tensorHom (M.tensorHom a i) i := by
    calc
      _ = M.cat.comp (M.tensorHom (M.tensorHom i i) a)
          (M.cat.comp (M.braid (M.tensorObj y y) y) (M.assocInv y y y)) := by
            rw [hc, M.cat.comp_id]
      _ = M.cat.comp (M.cat.comp (M.braid (M.tensorObj y y) y)
          (M.tensorHom a (M.tensorHom i i))) (M.assocInv y y y) := by
            rw [← M.cat.assoc, M.braid_nat]
      _ = _ := by rw [M.cat.assoc, ← M.assocInv_nat, ← M.cat.assoc, hc, M.cat.id_comp]
  refine ⟨M.tensorObj y y, ?_⟩
  rw [← M.tensor_id, rotate]
  simp [M.tensor_comp, i, M.cat.id_comp, M.cat.comp_id]

def telTo {M G : Type u} [AddCommMonoid M] [AddCommGroup G] (e : M)
    (f : M →+ G) : Telescope M e → G :=
  Quot.lift (fun p => f p.1 - f (p.2 • e)) (by
    intro p q h
    obtain ⟨k, hk⟩ := h
    have h := congrArg f hk
    simp only [add_nsmul, map_add] at h
    exact (sub_eq_sub_iff_add_eq_add).2 (add_right_cancel (by simpa only [← add_assoc] using h)))

lemma fraction {M : Type u} [AddCommMonoid M] (x y : M) :
    GrothendieckAddGroup.of x - GrothendieckAddGroup.of y =
      AddLocalization.mk x (⟨y, AddSubmonoid.mem_top y⟩ : (⊤ : AddSubmonoid M)) := by
  change AddLocalization.mk x (0 : (⊤ : AddSubmonoid M)) -
    AddLocalization.mk y (0 : (⊤ : AddSubmonoid M)) = _
  simp

lemma standard {M : Type u} [AddCommMonoid M] (e : M) (he : IsCofinal e) :
    Function.Bijective (telTo e GrothendieckAddGroup.of) := by
  constructor
  · intro s t
    induction s using Quot.inductionOn with
    | _ p =>
      induction t using Quot.inductionOn with
      | _ q =>
        change GrothendieckAddGroup.of p.1 - GrothendieckAddGroup.of (p.2 • e) =
          GrothendieckAddGroup.of q.1 - GrothendieckAddGroup.of (q.2 • e) → _
        rw [fraction, fraction, AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists]
        rintro ⟨c, hc⟩
        obtain ⟨z, k, hk⟩ := he (c : M)
        apply Quot.sound
        refine ⟨k, ?_⟩
        change (c : M) + (q.2 • e + p.1) = (c : M) + (p.2 • e + q.1) at hc
        rw [add_nsmul, add_nsmul, ← hk]
        calc
          _ = (c : M) + (q.2 • e + p.1) + z := by ac_rfl
          _ = (c : M) + (p.2 • e + q.1) + z := by rw [hc]
          _ = _ := by ac_rfl
  · intro g
    induction g using AddLocalization.ind with
    | _ pair =>
      obtain ⟨x, y⟩ := pair
      obtain ⟨z, n, hn⟩ := he (y : M)
      refine ⟨Quot.mk _ (x + z, n), ?_⟩
      change GrothendieckAddGroup.of (x + z) - GrothendieckAddGroup.of (n • e) = _
      rw [fraction, AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists]
      refine ⟨0, ?_⟩
      change 0 + ((y : M) + (x + z)) = 0 + (n • e + x)
      rw [← hn]
      ac_rfl

lemma standardGC (M : Type u) [AddCommMonoid M] :
    IsGroupCompletion M (GrothendieckAddGroup M) GrothendieckAddGroup.of := by
  intro H _ f
  let L := GrothendieckAddGroup.lift (M := M) (G := H)
  exact ⟨L f, L.symm_apply_apply f, fun g hg => L.symm.injective (hg.trans (L.symm_apply_apply f).symm)⟩

lemma completion (M : Type u) [AddCommMonoid M] (e : M) (he : IsCofinal e) :
    ∃ (inst : AddCommGroup (Telescope M e))
      (ι : @AddMonoidHom M (Telescope M e) _ inst.toAddZeroClass.toAddZero),
      (∀ x, ι x = telescopeOf e x) ∧ @IsGroupCompletion M _ (Telescope M e) inst ι := by
  classical
  let E := Equiv.ofBijective _ (standard e he)
  letI := E.addCommGroup
  let A : Telescope M e ≃+ GrothendieckAddGroup M := E.addEquiv
  let ι := A.symm.toAddMonoidHom.comp GrothendieckAddGroup.of
  have hι : ∀ x, A (telescopeOf e x) = GrothendieckAddGroup.of x := by
    intro x
    change GrothendieckAddGroup.of x - GrothendieckAddGroup.of (0 • e) = _
    simp
  refine ⟨inferInstance, ι, ?_, ?_⟩
  · intro x
    apply A.injective
    change A (A.symm (GrothendieckAddGroup.of x)) = A (telescopeOf e x)
    rw [A.apply_symm_apply, hι]
  intro H _ f
  obtain ⟨g, hg, hu⟩ := standardGC M H f
  refine ⟨g.comp A.toAddMonoidHom, ?_, ?_⟩
  · ext x
    simpa [ι] using DFunLike.congr_fun hg x
  · intro h hh
    have h' : h.comp A.symm.toAddMonoidHom = g := hu _ (by simpa [ι, AddMonoidHom.comp_assoc] using hh)
    ext t
    simpa using DFunLike.congr_fun h' (A t)

lemma bijectiveTel {M G : Type u} [AddCommMonoid M] [AddCommGroup G]
    (e : M) (he : IsCofinal e) (i : M →+ G) (hi : IsGroupCompletion M G i) :
    Function.Bijective (telTo e i) := by
  obtain ⟨f, hf, uf⟩ := standardGC M G i
  obtain ⟨g, hg, _⟩ := hi (GrothendieckAddGroup M) GrothendieckAddGroup.of
  have hfg : f.comp g = AddMonoidHom.id G :=
    (hi G i).unique (by simp [AddMonoidHom.comp_assoc, hg, hf]) (by simp)
  have hgf : g.comp f = AddMonoidHom.id (GrothendieckAddGroup M) :=
    (standardGC M _ GrothendieckAddGroup.of).unique
      (by simp [AddMonoidHom.comp_assoc, hf, hg]) (by simp)
  have ff : Function.Bijective f :=
    ⟨(show Function.LeftInverse g f from DFunLike.congr_fun hgf).injective,
      (show Function.RightInverse g f from DFunLike.congr_fun hfg).surjective⟩
  convert ff.comp (standard e he) using 1
  funext t
  induction t using Quot.inductionOn with
  | _ p =>
    change i p.1 - i (p.2 • e) = f (GrothendieckAddGroup.of p.1 - GrothendieckAddGroup.of (p.2 • e))
    rw [map_sub]
    exact congrArg₂ (· - ·) (DFunLike.congr_fun hf p.1).symm (DFunLike.congr_fun hf (p.2 • e)).symm

lemma represented {C : SmallCat.{u}} (P : CofinalMonoidPresheaf C) (T K : C.Obj)
    (S : RepresentsTelescope P T) (R : RepresentsGroupCompletion P K) : AreIso C T K := by
  classical
  let F (X : C.Obj) := @telTo (P.obj X) (R.grp X) (P.addCommMonoid X) (R.addCommGroup X)
    (P.cofinalElem X) (R.ι X)
  let E (X : C.Obj) : C.Hom X T ≃ C.Hom X K :=
    (Equiv.mk (S.toTel X) (S.fromTel X) (S.left_inv X) (S.right_inv X)).trans
      ((Equiv.ofBijective (F X) (@bijectiveTel _ _ (P.addCommMonoid X) (R.addCommGroup X)
        _ (P.cofinal_spec X) _ (R.isGC X))).trans
        (Equiv.mk (R.fromGrp X) (R.toGrp X) (R.right_inv X) (R.left_inv X)))
  have nat {X Y : C.Obj} (f : C.Hom X Y) (t : C.Hom Y T) :
      E X (C.comp f t) = C.comp f (E Y t) := by
    apply (show Function.Injective (R.toGrp X) from (show Function.LeftInverse (R.fromGrp X) (R.toGrp X) from R.left_inv X).injective)
    change R.toGrp X (R.fromGrp X (F X (S.toTel X (C.comp f t)))) = _
    rw [R.right_inv, S.nat, R.nat]
    change F X (telescopeMap P f (S.toTel Y t)) = R.grpMap f (R.toGrp Y (R.fromGrp Y (F Y (S.toTel Y t))))
    rw [R.right_inv]
    generalize S.toTel Y t = p
    induction p using Quot.inductionOn with
    | _ p =>
      letI := P.addCommMonoid X
      letI := P.addCommMonoid Y
      letI := R.addCommGroup X
      letI := R.addCommGroup Y
      change R.ι X (P.map f p.1) - R.ι X (p.2 • P.cofinalElem X) =
        R.grpMap f (R.ι Y p.1 - R.ι Y (p.2 • P.cofinalElem Y))
      simp only [map_sub, R.grpMap_ι, map_nsmul, P.map_cofinal]
  let f := E T (C.id T)
  let g := (E K).symm (C.id K)
  have hg : E K g = C.id K := (E K).apply_symm_apply _
  refine ⟨f, g, (E T).injective ?_, ?_⟩
  · rw [nat, hg, C.comp_id]
  · simpa only [C.comp_id, hg] using (nat g (C.id T)).symm

def model : SmallCat.{0} where
  Obj := Bool
  Hom X Y := Fin (Bool.rec 1 2 X) → Fin (Bool.rec 1 2 Y)
  id _ := id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma nonunital :
    ∃ (C : SmallCat.{0}) (T K : C.Obj),
      (∀ X, Nonempty (C.Hom X T) ∧ ∀ f g : C.Hom X T, f = g) ∧
      (∃ (X : C.Obj) (k₁ k₂ : C.Hom X K), k₁ ≠ k₂) ∧
      ¬ AreIso C T K := by
  refine ⟨model, false, true, ?_, ?_, ?_⟩
  · intro X
    exact ⟨⟨fun _ => 0⟩, fun f g => funext fun x => (Subsingleton.elim (α := Fin 1) (f x) (g x))⟩
  · refine ⟨true, fun _ => 0, fun _ => 1, ?_⟩
    intro h
    have h' : (0 : Fin 2) = 1 := congrFun h 0
    exact (by decide : (0 : Fin 2) ≠ 1) h'
  · rintro ⟨f, g, _, h⟩
    have h' : (0 : Fin 2) = 1 := calc
      0 = f (g 0) := (congrFun h 0).symm
      _ = f (g 1) := congrArg f (Subsingleton.elim (α := Fin 1) (g 0) (g 1))
      _ = 1 := congrFun h 1
    exact (by decide : (0 : Fin 2) ≠ 1) h'

end OMA.P_mo_265295

open OMA.P_mo_265295

theorem OMA.solution : type_of% @OMA.S_mo_265295.main := by
  exact ⟨stable, completion, fun _ => represented, nonunital⟩
