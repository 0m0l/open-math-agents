import OMAStatements.S_mo_148611
import Mathlib

/-!
The stabilizer at one is SL and the determinant is onto. Lift a simplex by
transporting the given unit along its arrows from zero. Localization then
inverts the stabilizer comparison by the stated hypothesis.
-/

open CategoryTheory OMA.S_mo_148611 in
theorem OMA.solution : type_of% @OMA.S_mo_148611.main := by
  constructor
  · intro R _ r
    have eh {x y : Transport (det R r)} (e : x = y) :
        (eqToHom e : x ⟶ y).val = 1 := by
      subst y
      rfl
    refine ⟨?_, rfl, ?_, ?_, ?_, fun _ => rfl⟩
    · refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
      · intro x y a b h
        exact Matrix.SpecialLinearGroup.toGL_injective
          (congrArg (fun f : (includeSL R r).obj x ⟶ (includeSL R r).obj y => f.val) h)
      · intro x y f
        have h : det R r f.val * 1 = 1 := f.property
        rw [mul_one] at h
        let g : Matrix.SpecialLinearGroup (Fin (r + 1)) R := ⟨f.val.val, congrArg Units.val h⟩
        exact ⟨g, Subtype.ext (Units.ext rfl)⟩
      · intro y
        obtain ⟨g, hg⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin (r + 1)) y.unit
        let x := SingleObj.star (Matrix.SpecialLinearGroup (Fin (r + 1)) R)
        let f : (includeSL R r).obj x ⟶ y := ⟨g, (mul_one _).trans hg⟩
        exact ⟨x, ⟨asIso f⟩⟩
    · intro n
      let z (i : Fin (n+1)) : (0 : Fin (n+1)) ⟶ i := homOfLE (Fin.zero_le i)
      let G := Matrix.GeneralLinearGroup (Fin (r+1)) R
      constructor
      · intro s t h
        have h0 : (s.obj 0).unit = (t.obj 0).unit := congrArg Prod.fst h
        have hm {i j : Fin (n+1)} (f : i ⟶ j) : (s.map f).val = (t.map f).val :=
          congrArg (fun F : Fin (n+1) ⥤ SingleObj G => (F.map f : G)) (congrArg Prod.snd h)
        have ho (i) : s.obj i = t.obj i := by
          have hu := (s.map (z i)).property
          rw [hm, h0, (t.map (z i)).property] at hu
          exact congrArg Transport.mk hu.symm
        refine CategoryTheory.Functor.ext ho (fun i j f => ?_)
        apply Subtype.ext
        change (s.map f).val = ((eqToHom (ho j).symm).val * (t.map f).val) * (eqToHom (ho i)).val
        rw [eh, eh, one_mul, mul_one, hm]
      · rintro ⟨a, F⟩
        let s : Fin (n+1) ⥤ Transport (det R r) :=
          { obj := fun i => ⟨det R r (F.map (z i)) * a⟩
            map := fun {i j} f => ⟨F.map f, by
              have hc : (F.map (z j) : G) = @HMul.hMul G G G inferInstance (F.map f) (F.map (z i)) := by
                exact (congrArg F.map (show z j = z i ≫ f from Subsingleton.elim _ _)).trans (F.map_comp _ _)
              change det R r (F.map f) * (det R r (F.map (z i)) * a) = det R r (F.map (z j)) * a
              rw [hc, map_mul, mul_assoc]⟩
            map_id := fun i => Subtype.ext (F.map_id i)
            map_comp := fun f g => Subtype.ext (F.map_comp f g) }
        refine ⟨s, Prod.ext ?_ ?_⟩
        · change det R r (F.map (z 0)) * a = a
          rw [show z 0 = 𝟙 _ from Subsingleton.elim _ _, F.map_id]
          exact (congrArg (· * a) (map_one (det R r))).trans (one_mul _)
        · change s ⋙ Transport.project (det R r) = F
          refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => ?_)
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          rfl
    · refine CategoryTheory.Functor.ext (fun x => congrArg Transport.mk (mul_one x.unit))
        (fun x y f => ?_)
      apply Subtype.ext
      change f.val = ((eqToHom (congrArg (Transport.mk (d := det R r)) (mul_one y.unit)).symm).val * f.val) * (eqToHom (congrArg (Transport.mk (d := det R r)) (mul_one x.unit))).val
      rw [eh, eh, one_mul, mul_one]
    · intro a b
      refine CategoryTheory.Functor.ext (fun x => congrArg Transport.mk (mul_assoc x.unit a b))
        (fun x y f => ?_)
      apply Subtype.ext
      change f.val = ((eqToHom (congrArg (Transport.mk (d := det R r)) (mul_assoc y.unit a b)).symm).val * f.val) * (eqToHom (congrArg (Transport.mk (d := det R r)) (mul_assoc x.unit a b))).val
      rw [eh, eh, one_mul, mul_one]
  · intro r
    constructor
    · intro R S f a
      have eh {x y : Transport (det S r)} (e : x = y) :
          (eqToHom e : x ⟶ y).val = 1 := by
        subst y
        rfl
      let b := Units.map f.hom.toMonoidHom
      refine CategoryTheory.Functor.ext (fun x => congrArg Transport.mk (map_mul b x.unit a))
        (fun x y g => ?_)
      apply Subtype.ext
      let m := Matrix.GeneralLinearGroup.map (n := Fin (r+1)) f.hom
      change m g.val = ((eqToHom (congrArg (Transport.mk (d := det S r)) (map_mul b y.unit a)).symm).val * m g.val) * (eqToHom (congrArg (Transport.mk (d := det S r)) (map_mul b x.unit a))).val
      rw [eh, eh, one_mul, mul_one]
    · intro C _ A D _ L h
      have he (R : CommRingCat.{0}) : (includeSL R r).IsEquivalence := by
        refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
        · intro x y a b h
          exact Matrix.SpecialLinearGroup.toGL_injective
            (congrArg (fun f : (includeSL R r).obj x ⟶ (includeSL R r).obj y => f.val) h)
        · intro x y f
          have h : det R r f.val * 1 = 1 := f.property
          rw [mul_one] at h
          let g : Matrix.SpecialLinearGroup (Fin (r + 1)) R := ⟨f.val.val, congrArg Units.val h⟩
          exact ⟨g, Subtype.ext (Units.ext rfl)⟩
        · intro y
          obtain ⟨g, hg⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin (r + 1)) y.unit
          let x := SingleObj.star (Matrix.SpecialLinearGroup (Fin (r + 1)) R)
          let f : (includeSL R r).obj x ⟶ y := ⟨g, (mul_one _).trans hg⟩
          exact ⟨x, ⟨asIso f⟩⟩
      have hi := h (affineCompare r) (fun c => he (A.obj c))
      refine ⟨asIso (L.map ((testNerve A).map (affineCompare r))), ?_⟩
      rw [asIso_hom, ← L.map_comp, ← (testNerve A).map_comp]
      rfl
