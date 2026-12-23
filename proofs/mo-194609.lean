-- Credit: @zhibuzhibu
import OMAStatements.S_mo_194609

namespace OMA.Work

open CategoryTheory OMA.S_mo_194609

universe u

def B : Type (u + 1) := ULift.{u + 1} (Fin 3)

instance categoryB : Category.{u} B.{u} where
  Hom a b := ULift.{u} (PLift (a.down ≤ b.down))
  id a := ⟨⟨le_rfl⟩⟩
  comp f g := ⟨⟨le_trans f.down.down g.down.down⟩⟩
  id_comp := by
    intros
    apply Subsingleton.elim
  comp_id := by
    intros
    apply Subsingleton.elim
  assoc := by
    intros
    apply Subsingleton.elim

instance homSubsingleton (a b : B.{u}) : Subsingleton (a ⟶ b) := by
  change Subsingleton (ULift.{u} (PLift (a.down ≤ b.down)))
  infer_instance

def X : Type (u + 1) := ULift.{u + 1} Unit

instance categoryX : Category.{u} X.{u} where
  Hom _ _ := PUnit.{u + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp := by
    intros
    apply Subsingleton.elim
  comp_id := by
    intros
    apply Subsingleton.elim
  assoc := by
    intros
    apply Subsingleton.elim

def V : B.{u} ⥤ X.{u} where
  obj _ := ⟨()⟩
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

instance faithfulV : (V.{u}).Faithful where
  map_injective := by
    intro a b f g hfg
    exact Subsingleton.elim f g

def point (n : Fin 3) : B.{u} := ⟨n⟩

def P : ObjectProperty B.{u} :=
  fun a => a.down = (2 : Fin 3)

def toTop (b : B.{u}) : b ⟶ point 2 := by
  refine ⟨⟨?_⟩⟩
  change b.down.val ≤ 2
  have hb : b.down.val < 3 := b.down.isLt
  omega

theorem reflective : ConcretelyReflective V.{u} P := by
  intro b
  refine ⟨point 2, toTop b, ?_, ?_⟩
  · refine ⟨rfl, ?_⟩
    intro a ha f
    have ha' : a = point 2 := by
      apply ULift.ext
      exact ha
    subst a
    refine ⟨𝟙 (point 2), ?_, ?_⟩
    · exact Subsingleton.elim _ _
    · intro g hg
      exact Subsingleton.elim _ _
  · exact ⟨rfl, rfl⟩

theorem notFinallyDense : ¬ FinallyDense V.{u} P := by
  intro hdense
  rcases hdense (point 1) with ⟨ι, a, f, ha, hf⟩
  have noIndex : ∀ i : ι, False := by
    intro i
    have hle : (a i).down ≤ (1 : Fin 3) := (f i).down.down
    have htop : (a i).down = (2 : Fin 3) := ha i
    rw [htop] at hle
    exact (by decide +kernel : ¬ ((2 : Fin 3) ≤ (1 : Fin 3))) hle
  rcases hf (point 0) PUnit.unit
      (fun i => False.elim (noIndex i)) with ⟨h, _⟩
  have hle : (1 : Fin 3) ≤ (0 : Fin 3) := h.down.down
  exact (by decide +kernel : ¬ ((1 : Fin 3) ≤ (0 : Fin 3))) hle

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194609.main) := by
  intro h
  exact OMA.Work.notFinallyDense
    (h OMA.Work.B OMA.Work.X OMA.Work.V OMA.Work.P OMA.Work.reflective)
