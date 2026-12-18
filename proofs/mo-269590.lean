import OMAStatements.S_mo_269590
import Mathlib.Logic.Function.Basic

open OMA.S_mo_269590 in
def W41bigSSet (T : Type) : SSet where
  obj _ := T
  res _ x := x
  id_res _ _ := rfl
  comp_res _ _ _ := rfl

open OMA.S_mo_269590 in
theorem W41part1 : ∀ (I : Type) (X : I → SSet), ∃ Y : SSet,
    ∀ i, ¬ ∃ f : Y.obj 0 → (X i).obj 0, ∀ a b, f a = f b → a = b := by
  intro I X
  refine ⟨W41bigSSet (Set (Σ i, (X i).obj 0)), fun i ⟨f, hf⟩ => ?_⟩
  apply Function.cantor_injective (fun s => (⟨i, f s⟩ : Σ i, (X i).obj 0))
  intro a b h
  apply hf
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
  exact h

open OMA.S_mo_269590 in
def W41rel (w : WeakMaps) : Relative where
  Obj := SSet
  Hom := MapS
  ident := idS
  mul := compS
  left := fun _ => rfl
  right := fun _ => rfl
  assoc := fun _ _ _ => rfl
  W := w.mem
  ids := w.ids
  closed := w.comp

theorem OMA.solution : type_of% @OMA.S_mo_269590.main := by
  refine ⟨W41part1, ?_, ?_⟩
  · intro J obj hobj I p hp
    obtain ⟨Y, hY⟩ := W41part1 I (fun i => obj (p i))
    obtain ⟨j, hj⟩ := hobj Y
    obtain ⟨i, hi⟩ := hp j
    have h := hY i
    subst hj; subst hi
    exact h ⟨id, fun _ _ h => h⟩
  · intro w
    refine ⟨W41rel w, rfl, fun _ _ => rfl, ?_⟩
    intro X Y f
    exact Iff.rfl
