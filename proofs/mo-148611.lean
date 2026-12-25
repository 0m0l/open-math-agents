import OMAStatements.S_mo_148611

open CategoryTheory OMA.S_mo_148611 Matrix

namespace OMA_Helpers

universe u

theorem eq_conj {G Q : Type u} [Group G] [CommGroup Q] {d : G →* Q} {x y x' y' : Transport d}
    (f : x ⟶ y) (g : x' ⟶ y') (e1 : x = x') (e2 : y' = y) (h : f.val = g.val) :
    f = eqToHom e1 ≫ g ≫ eqToHom e2 := by
  subst e1 e2
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Subtype.ext h

theorem T_ext {G Q : Type u} [Group G] [CommGroup Q] {d : G →* Q} {x y : Transport d}
    (h : x.unit = y.unit) : x = y := by
  cases x; cases y; simp_all

def lift {G Q : Type u} [Group G] [CommGroup Q] (d : G →* Q) (n : ℕ) (u : Q)
    (F : Fin (n+1) ⥤ SingleObj G) : Fin (n+1) ⥤ Transport d where
  obj i := ⟨d (F.map (homOfLE (Fin.zero_le i))) * u⟩
  map {i j} f := ⟨F.map f, by
    have h1 : F.map (homOfLE (Fin.zero_le j)) =
        F.map (homOfLE (Fin.zero_le i) ≫ f) := congrArg F.map (Subsingleton.elim _ _)
    rw [h1, F.map_comp, SingleObj.comp_as_mul, map_mul, mul_assoc]⟩
  map_id i := Subtype.ext (F.map_id i)
  map_comp f g := Subtype.ext (F.map_comp f g)

theorem bij {G Q : Type u} [Group G] [CommGroup Q] (d : G →* Q) (n : ℕ) :
    Function.Bijective
        (fun s : ComposableArrows (Transport d) n =>
          ((s.obj 0).unit, s ⋙ Transport.project d)) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨fun p => lift d n p.1 p.2, ?_, ?_⟩
  · intro s
    refine CategoryTheory.Functor.ext (fun i => T_ext (s.map _).property) (fun i j f => ?_)
    exact eq_conj _ _ _ _ rfl
  · rintro ⟨u, F⟩
    refine Prod.ext ?_ ?_
    · change d (F.map (homOfLE (Fin.zero_le 0))) * u = u
      have : (homOfLE (Fin.zero_le (0 : Fin (n+1)))) = 𝟙 _ := Subsingleton.elim _ _
      rw [this, F.map_id, SingleObj.id_as_one, map_one, one_mul]
    · refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
      simp
      rfl

theorem isEq (R : Type u) [CommRing R] (r : ℕ) : (includeSL R r).IsEquivalence := by
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro X Y f g h
    have h2 := congrArg (fun z => (z.val : Matrix.GeneralLinearGroup _ R).val) h
    exact Subtype.ext h2
  · intro X Y g
    refine ⟨⟨g.val.val, ?_⟩, ?_⟩
    · have := g.property
      change _ * 1 = 1 at this
      have h3 := congrArg Units.val this
      simpa using h3
    · apply Subtype.ext
      apply Units.ext
      rfl
  · intro Y
    obtain ⟨M, hM⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin (r + 1)) Y.unit
    let f : (includeSL R r).obj (SingleObj.star _) ⟶ Y := ⟨M, by
      change GeneralLinearGroup.det M * 1 = _
      simpa using hM⟩
    exact ⟨SingleObj.star _, ⟨asIso f⟩⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_148611.main := by
  refine ⟨fun R _ r => ⟨OMA_Helpers.isEq R r, rfl, fun n => OMA_Helpers.bij _ n, ?_, ?_, ?_⟩,
    fun r => ⟨?_, ?_⟩⟩
  · refine CategoryTheory.Functor.ext (fun x => by cases x; simp [Transport.translate])
      (fun x y f => ?_)
    exact OMA_Helpers.eq_conj _ _ _ _ rfl
  · intro a b
    refine CategoryTheory.Functor.ext (fun x => by simp [Transport.translate, mul_assoc])
      (fun x y f => ?_)
    exact OMA_Helpers.eq_conj _ _ _ _ rfl
  · intro a; rfl
  · intro R S f a
    refine CategoryTheory.Functor.ext
      (fun x => by simp [Transport.translate, changeRing, Transport.change]) (fun x y g => ?_)
    exact OMA_Helpers.eq_conj _ _ _ _ rfl
  · intro C _ A D _ L hL
    have hi := hL (affineCompare r) (fun c => OMA_Helpers.isEq _ r)
    refine ⟨asIso (L.map ((testNerve A).map (affineCompare r))), ?_⟩
    rw [asIso_hom, ← L.map_comp, ← Functor.map_comp]
    rfl
