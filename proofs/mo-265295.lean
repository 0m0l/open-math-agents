import OMAStatements.S_mo_265295
import Mathlib.Algebra.Group.Basic

universe u

namespace OMA.Mo265295Proof

open OMA.S_mo_265295

private theorem commute (M : SymMonoidalCat.{u})
    (h : ∀ y, M.cat.comp (M.braid (M.tensorObj y y) y) (M.assocInv y y y) =
      M.cat.id (M.tensorObj (M.tensorObj y y) y))
    (y : M.cat.Obj) (a b : M.cat.Hom y y) :
    ∃ p : M.cat.Obj,
      M.cat.comp (M.tensorHom (M.cat.id p) a) (M.tensorHom (M.cat.id p) b) =
        M.cat.comp (M.tensorHom (M.cat.id p) b) (M.tensorHom (M.cat.id p) a) := by
  let i := M.cat.id y
  have rotate (f : M.cat.Hom y y) :
      M.tensorHom (M.tensorHom i i) f = M.tensorHom (M.tensorHom f i) i := by
    symm
    calc
      _ = M.cat.comp (M.cat.comp (M.braid (M.tensorObj y y) y) (M.assocInv y y y))
          (M.tensorHom (M.tensorHom f i) i) := by rw [h, M.cat.id_comp]
      _ = M.cat.comp (M.cat.comp (M.braid (M.tensorObj y y) y)
          (M.tensorHom f (M.tensorHom i i))) (M.assocInv y y y) := by
        rw [M.cat.assoc, M.assocInv_nat, ← M.cat.assoc]
      _ = M.cat.comp (M.tensorHom (M.tensorHom i i) f)
          (M.cat.comp (M.braid (M.tensorObj y y) y) (M.assocInv y y y)) := by
        rw [M.braid_nat, M.cat.assoc]
      _ = _ := by rw [h, M.cat.comp_id]
  refine ⟨M.tensorObj y y, ?_⟩
  rw [← M.tensor_id y y, rotate b]
  simp only [M.tensor_comp]
  change M.tensorHom _ (M.cat.comp a (M.cat.id y)) = M.tensorHom _ (M.cat.comp (M.cat.id y) a)
  simp only [M.cat.comp_id, M.cat.id_comp]

variable {A : Type u} [AddCommMonoid A] (e : A)

private def mk (x : A) (n : ℕ) : Telescope A e := Quot.mk (TelRel e) (x, n)

private theorem addRel {p q : A × ℕ} (h : TelRel e p q) (r : A × ℕ) :
    TelRel e (p.1 + r.1, p.2 + r.2) (q.1 + r.1, q.2 + r.2) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  change p.1 + r.1 + (q.2 + r.2 + k) • e = q.1 + r.1 + (p.2 + r.2 + k) • e
  rw [show q.2 + r.2 + k = q.2 + k + r.2 by ac_rfl,
      show p.2 + r.2 + k = p.2 + k + r.2 by ac_rfl]
  simp only [add_nsmul]
  calc
    _ = (p.1 + q.2 • e + k • e) + (r.1 + r.2 • e) := by ac_rfl
    _ = (q.1 + p.2 • e + k • e) + (r.1 + r.2 • e) := by
      simpa only [add_nsmul, add_assoc] using congrArg (fun x => x + (r.1 + r.2 • e)) hk
    _ = _ := by ac_rfl

private def telAdd (p q : Telescope A e) : Telescope A e :=
  Quot.liftOn p
    (fun r => Quot.liftOn q (fun s => mk e (r.1 + s.1) (r.2 + s.2))
      (fun s t h => Quot.sound (by
        simpa only [add_comm r.1 s.1, add_comm r.1 t.1, Nat.add_comm r.2 s.2, Nat.add_comm r.2 t.2]
          using addRel e h r)))
    (fun r s h => Quot.inductionOn q (fun t => Quot.sound (addRel e h t)))

private instance telMonoid : AddCommMonoid (Telescope A e) where
  zero := mk e 0 0
  add := telAdd e
  nsmul := @nsmulRec _ ⟨mk e 0 0⟩ ⟨telAdd e⟩
  add_assoc := by
    intro x y z
    induction x using Quot.ind with | mk x =>
    induction y using Quot.ind with | mk y =>
    induction z using Quot.ind with | mk z =>
    change mk e (x.1 + y.1 + z.1) (x.2 + y.2 + z.2) =
      mk e (x.1 + (y.1 + z.1)) (x.2 + (y.2 + z.2))
    simp only [add_assoc, Nat.add_assoc]
  zero_add := by
    intro x
    induction x using Quot.ind with | mk x =>
    change mk e (0 + x.1) (0 + x.2) = mk e x.1 x.2
    simp
  add_zero := by
    intro x
    induction x using Quot.ind with | mk x =>
    change mk e (x.1 + 0) (x.2 + 0) = mk e x.1 x.2
    simp
  add_comm := by
    intro x y
    induction x using Quot.ind with | mk x =>
    induction y using Quot.ind with | mk y =>
    change mk e (x.1 + y.1) (x.2 + y.2) = mk e (y.1 + x.1) (y.2 + x.2)
    rw [add_comm x.1, Nat.add_comm x.2]

private theorem mk_add (x y : A) (n m : ℕ) :
    mk e x n + mk e y m = mk e (x + y) (n + m) := rfl

private theorem exists_inverse (he : IsCofinal e) (q : Telescope A e) :
    ∃ r : Telescope A e, r + q = 0 := by
  induction q using Quot.ind with | mk p =>
  rcases p with ⟨x, n⟩
  obtain ⟨y, k, hk⟩ := he x
  refine ⟨mk e (y + n • e) k, ?_⟩
  change mk e (y + n • e) k + mk e x n = mk e 0 0
  rw [mk_add]
  apply Quot.sound
  refine ⟨0, ?_⟩
  change y + n • e + x + (0 + 0 : ℕ) • e = 0 + (k + n + 0) • e
  simp only [zero_add, zero_nsmul, add_zero, add_nsmul]
  calc
    _ = (x + y) + n • e := by ac_rfl
    _ = _ := by rw [hk]

private noncomputable def telGroup (he : IsCofinal e) : AddCommGroup (Telescope A e) :=
  { telMonoid e with
    neg := fun q => (exists_inverse e he q).choose
    neg_add_cancel := fun q => (exists_inverse e he q).choose_spec
    zsmul := @zsmulRec _ inferInstance inferInstance ⟨fun q => (exists_inverse e he q).choose⟩
      (telMonoid e).nsmul }

private def inclusion : A →+ Telescope A e where
  toFun := telescopeOf e
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem add_stage (x : A) (n : ℕ) :
    mk e x n + inclusion e (n • e) = inclusion e x := by
  change mk e x n + mk e (n • e) 0 = mk e x 0
  rw [mk_add, Nat.add_zero]
  apply Quot.sound
  refine ⟨0, ?_⟩
  change x + n • e + (0 + 0 : ℕ) • e = x + (n + 0) • e
  simp

private def extend {H : Type u} [AddCommGroup H] (f : A →+ H) :
    Telescope A e →+ H where
  toFun := Quot.lift (fun p => f p.1 - p.2 • f e) (by
    rintro ⟨x, n⟩ ⟨y, m⟩ ⟨k, hk⟩
    change x + (m + k) • e = y + (n + k) • e at hk
    apply sub_eq_sub_iff_add_eq_add.mpr
    apply add_right_cancel (b := k • f e)
    simpa only [map_add, map_nsmul, add_nsmul, add_assoc] using congrArg f hk)
  map_zero' := by change f 0 - (0 : ℕ) • f e = 0; simp
  map_add' := by
    intro x y
    induction x using Quot.ind with | mk x =>
    induction y using Quot.ind with | mk y =>
    change f (x.1 + y.1) - (x.2 + y.2) • f e =
      (f x.1 - x.2 • f e) + (f y.1 - y.2 • f e)
    rw [map_add, add_nsmul, add_sub_add_comm]

private theorem extend_comp {H : Type u} [AddCommGroup H] (f : A →+ H) :
    (extend e f).comp (inclusion e) = f := by
  ext x
  change f x - (0 : ℕ) • f e = f x
  simp

private theorem tel_hom_ext {H : Type u} [AddCommGroup H] (g h : Telescope A e →+ H)
    (hh : g.comp (inclusion e) = h.comp (inclusion e)) : g = h := by
  have same (x : A) : g (inclusion e x) = h (inclusion e x) := DFunLike.congr_fun hh x
  ext q
  induction q using Quot.ind with | mk p =>
  rcases p with ⟨x, n⟩
  change g (mk e x n) = h (mk e x n)
  apply add_right_cancel (b := h (inclusion e (n • e)))
  rw [← same (n • e), ← map_add, add_stage, same x, same (n • e), ← map_add, add_stage]

private theorem tel_gc (he : IsCofinal e) :
    @IsGroupCompletion A _ (Telescope A e) (telGroup e he) (inclusion e) := by
  intro H _ f
  refine ⟨extend e f, extend_comp e f, ?_⟩
  intro g hg
  exact tel_hom_ext e g (extend e f) (hg.trans (extend_comp e f).symm)

private theorem gc_hom_ext {G H : Type u} [AddCommGroup G] [AddCommGroup H] {i : A →+ G}
    (hi : IsGroupCompletion A G i) {f g : G →+ H} (h : f.comp i = g.comp i) : f = g := by
  obtain ⟨k, _, hk⟩ := hi H (g.comp i)
  exact (hk f h).trans (hk g rfl).symm

private theorem represent {C : SmallCat.{u}} (P : CofinalMonoidPresheaf C) (T K : C.Obj)
    (R : RepresentsTelescope P T) (S : RepresentsGroupCompletion P K) : AreIso C T K := by
  letI (X : C.Obj) := P.addCommMonoid X
  letI (X : C.Obj) := S.addCommGroup X
  letI (X : C.Obj) := telGroup (P.cofinalElem X) (P.cofinal_spec X)
  let E (X : C.Obj) := extend (P.cofinalElem X) (S.ι X)
  let F (X : C.Obj) := (S.isGC X (Telescope (P.obj X) (P.cofinalElem X))
    (inclusion (P.cofinalElem X))).choose
  have Fe (X : C.Obj) : (F X).comp (S.ι X) = inclusion (P.cofinalElem X) :=
    (S.isGC X (Telescope (P.obj X) (P.cofinalElem X)) (inclusion (P.cofinalElem X))).choose_spec.1
  have EF (X : C.Obj) (v : S.grp X) : E X (F X v) = v := by
    have hh : (E X).comp (F X) = AddMonoidHom.id (S.grp X) := by
      apply gc_hom_ext (S.isGC X)
      ext x
      change E X (F X (S.ι X x)) = S.ι X x
      rw [show F X (S.ι X x) = inclusion (P.cofinalElem X) x from DFunLike.congr_fun (Fe X) x]
      exact DFunLike.congr_fun (extend_comp _ _) x
    exact DFunLike.congr_fun hh v
  have FE (X : C.Obj) (v : Telescope (P.obj X) (P.cofinalElem X)) : F X (E X v) = v := by
    have hh : (F X).comp (E X) = AddMonoidHom.id _ := by
      apply tel_hom_ext (P.cofinalElem X)
      ext x
      change F X (E X (inclusion (P.cofinalElem X) x)) = inclusion (P.cofinalElem X) x
      rw [show E X (inclusion (P.cofinalElem X) x) = S.ι X x from
        DFunLike.congr_fun (extend_comp _ _) x]
      exact DFunLike.congr_fun (Fe X) x
    exact DFunLike.congr_fun hh v
  have Enat {X Y : C.Obj} (f : C.Hom X Y) (v : Telescope (P.obj Y) (P.cofinalElem Y)) :
      E X (telescopeMap P f v) = S.grpMap f (E Y v) := by
    induction v using Quot.ind with | mk p =>
    change S.ι X (P.map f p.1) - p.2 • S.ι X (P.cofinalElem X) =
      S.grpMap f (S.ι Y p.1 - p.2 • S.ι Y (P.cofinalElem Y))
    rw [map_sub, map_nsmul, S.grpMap_ι, S.grpMap_ι, P.map_cofinal]
  have Fnat {X Y : C.Obj} (f : C.Hom X Y) (v : S.grp Y) :
      F X (S.grpMap f v) = telescopeMap P f (F Y v) := by
    have hh := congrArg (F X) (Enat f (F Y v))
    rw [FE, EF] at hh
    exact hh.symm
  let f := S.fromGrp T (E T (R.toTel T (C.id T)))
  let g := R.fromTel K (F K (S.toGrp K (C.id K)))
  have hf (X : C.Obj) (a : C.Hom X T) : S.toGrp X (C.comp a f) = E X (R.toTel X a) := by
    rw [S.nat, show S.toGrp T f = _ from S.right_inv _ _, ← Enat, ← R.nat, C.comp_id]
  have hg (X : C.Obj) (a : C.Hom X K) : R.toTel X (C.comp a g) = F X (S.toGrp X a) := by
    rw [R.nat, show R.toTel K g = _ from R.right_inv _ _, ← Fnat, ← S.nat, C.comp_id]
  refine ⟨f, g, ?_, ?_⟩
  · have hh := hg T f
    have hft : S.toGrp T f = E T (R.toTel T (C.id T)) := by
      simpa only [C.id_comp] using hf T (C.id T)
    rw [hft, FE] at hh
    simpa only [R.left_inv] using congrArg (R.fromTel T) hh
  · have hh := hf K g
    have hgk : R.toTel K g = F K (S.toGrp K (C.id K)) := by
      simpa only [C.id_comp] using hg K (C.id K)
    rw [hgk, EF] at hh
    simpa only [S.left_inv] using congrArg (S.fromGrp K) hh

private def carrier : Bool → Type
  | false => Unit
  | true => Bool

private def exampleCat : SmallCat where
  Obj := Bool
  Hom X Y := carrier X → carrier Y
  id _ := id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private theorem failure :
    ∃ (C : SmallCat.{0}) (T K : C.Obj),
      (∀ X, Nonempty (C.Hom X T) ∧ ∀ f g : C.Hom X T, f = g) ∧
      (∃ (X : C.Obj) (k₁ k₂ : C.Hom X K), k₁ ≠ k₂) ∧ ¬ AreIso C T K := by
  refine ⟨exampleCat, false, true, ?_, ?_, ?_⟩
  · intro X
    exact ⟨⟨fun _ => ()⟩, fun f g => funext (fun x => (Subsingleton.elim (α := Unit) (f x) (g x)))⟩
  · exact ⟨true, (fun _ => false), (fun _ => true), fun h => Bool.noConfusion (congrFun h false)⟩
  · rintro ⟨f, g, _, h⟩
    have hh (b : Bool) : f (g b) = b := congrFun h b
    exact Bool.noConfusion ((hh false).symm.trans
      ((congrArg f (Subsingleton.elim (α := Unit) (g false) (g true))).trans (hh true)))

end OMA.Mo265295Proof

open OMA.Mo265295Proof in
theorem OMA.solution : type_of% @OMA.S_mo_265295.main := by
  refine ⟨commute, ?_, @represent, failure⟩
  intro M _ e he
  exact ⟨telGroup e he, inclusion e, fun _ => rfl, tel_gc e he⟩
