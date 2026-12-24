import OMAStatements.S_mo_49475

open CategoryTheory CategoryTheory.Limits OMA.S_mo_49475

universe u

private abbrev A := PUnit.{u+1}
private abbrev B := ULift.{u} Bool

private def inc (b : B.{u}) : A.{u} ⥤ B.{u} :=
  (Functor.const A.{u}).obj b

private def ret : B.{u} ⥤ A.{u} :=
  (Functor.const B.{u}).obj PUnit.unit

private def topAdj : ret.{u} ⊣ inc (⊤ : B.{u}) :=
  Adjunction.mkOfUnitCounit {
    unit := { app := fun x => homOfLE (le_top : x ≤ ⊤)
              naturality := fun _ _ _ => Subsingleton.elim _ _ }
    counit := { app := fun x => homOfLE (by exact le_of_eq (Subsingleton.elim _ _))
                naturality := fun _ _ _ => Subsingleton.elim _ _ }
    left_triangle := by ext; apply Subsingleton.elim
    right_triangle := by ext; apply Subsingleton.elim }

private def botAdj : inc (⊥ : B.{u}) ⊣ ret.{u} :=
  Adjunction.mkOfUnitCounit {
    unit := { app := fun x => homOfLE (by exact le_of_eq (Subsingleton.elim _ _))
              naturality := fun _ _ _ => Subsingleton.elim _ _ }
    counit := { app := fun x => homOfLE (bot_le : ⊥ ≤ x)
                naturality := fun _ _ _ => Subsingleton.elim _ _ }
    left_triangle := by ext; apply Subsingleton.elim
    right_triangle := by ext; apply Subsingleton.elim }

private theorem topMonadic :
    Nonempty (MonadicRightAdjoint (inc (⊤ : B.{u}))) := by
  letI : Reflective (inc (⊤ : B.{u})) :=
    { map_surjective := fun f => ⟨homOfLE (le_of_eq (Subsingleton.elim _ _)),
                                  Subsingleton.elim _ _⟩
      map_injective := fun h => Subsingleton.elim _ _
      L := ret
      adj := topAdj }
  exact ⟨inferInstance⟩

private theorem noCover (P : MorphismProperty Cat.{u,u})
    (a b : B.{u}) (hab : a ≠ b) (ha : P (inc a).toCatHom)
    (hn : ∀ (Y : Cat.{u,u}) (f : Y ⟶ Cat.of A.{u}), P f → Nonempty Y) :
    ¬ FormsSingletonPretopology P := by
  rintro ⟨J, hJ⟩
  let f : Cat.of A.{u} ⟶ Cat.of B.{u} := (inc a).toCatHom
  let g : Cat.of A.{u} ⟶ Cat.of B.{u} := (inc b).toCatHom
  have hc : Presieve.singleton f ∈ J (Cat.of B.{u}) :=
    (hJ _ _).2 ⟨_, f, rfl, ha⟩
  have hp := J.pullbacks g _ hc
  rw [Presieve.pullback_singleton] at hp
  obtain ⟨Y, k, hk, hPk⟩ := (hJ _ _).1 hp
  have hm : Presieve.singleton (pullback.snd f g) k := by
    rw [hk]
    exact Presieve.singleton.mk
  have hnY := hn Y k hPk
  cases hm
  obtain ⟨x⟩ := hnY
  have he := Functor.congr_obj
    (congrArg Cat.Hom.toFunctor (pullback.condition (f := f) (g := g))) x
  exact hab he

private theorem nonemptyOfLeft {Y : Cat.{u,u}} (f : Y ⟶ Cat.of A.{u})
    (h : f.toFunctor.IsLeftAdjoint) : Nonempty Y := by
  obtain ⟨R, _⟩ := h.exists_rightAdjoint
  exact ⟨R.obj PUnit.unit⟩

private theorem nonemptyOfRight {Y : Cat.{u,u}} (f : Y ⟶ Cat.of A.{u})
    (h : f.toFunctor.IsRightAdjoint) : Nonempty Y := by
  obtain ⟨L, _⟩ := h.exists_leftAdjoint
  exact ⟨L.obj PUnit.unit⟩

private theorem allFalse :
    ¬ (FormsSingletonPretopology admitsLeftAdjoint.{u} ∨
       FormsSingletonPretopology admitsRightAdjoint.{u} ∨
       FormsSingletonPretopology (admitsLeftAdjoint.{u} ⊔ admitsRightAdjoint.{u}) ∨
       FormsSingletonPretopology isMonadic.{u}) := by
  have hne : (⊤ : B.{u}) ≠ ⊥ := by
    intro h
    have hh := congrArg ULift.down h
    change true = false at hh
    contradiction
  have ht : (inc (⊤ : B.{u})).IsRightAdjoint := ⟨_, ⟨topAdj⟩⟩
  have hb : (inc (⊥ : B.{u})).IsLeftAdjoint := ⟨_, ⟨botAdj⟩⟩
  rintro (h | h | h | h)
  · exact noCover admitsLeftAdjoint ⊤ ⊥ hne ht (fun Y f hf => nonemptyOfRight f hf) h
  · exact noCover admitsRightAdjoint ⊥ ⊤ (Ne.symm hne) hb (fun Y f hf => nonemptyOfLeft f hf) h
  · apply noCover (admitsLeftAdjoint ⊔ admitsRightAdjoint) ⊤ ⊥ hne
      (Or.inl ht) _ h
    intro Y f hf
    rcases hf with hf | hf
    · exact nonemptyOfRight f hf
    · exact nonemptyOfLeft f hf
  · apply noCover isMonadic ⊤ ⊥ hne topMonadic _ h
    intro Y f hf
    obtain ⟨m⟩ := hf
    letI : MonadicRightAdjoint f.toFunctor := m
    exact nonemptyOfRight f inferInstance

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_49475.main) := allFalse
