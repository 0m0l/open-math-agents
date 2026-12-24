import OMAStatements.S_mo_93517
import Mathlib
namespace OMA_H_O
open OMA.S_mo_93517
theorem castcast {T : Type} (F : T → Type) {a b : T} (h : a = b) (x : F b) :
    (h ▸ (h.symm ▸ x : F a) : F b) = x := by subst h; rfl
theorem trcast {L T : Type} {p : L → T} (D : Action p) (s : T → L) (i : L) (x : D.E i)
    {t t' : T} (h : t = t') (a : p i = p (s t)) (b : p i = p (s t')) :
    D.tr i (s t') b x = (Eq.rec (motive := fun r _ => D.E (s r)) (D.tr i (s t) a x) h) := by
  subst h; rfl
theorem constcast {T : Type} {a b : T} (h : a = b) (x : Bool) :
    (Eq.rec (motive := fun _ _ => Bool) x h) = x := by subst h; rfl
end OMA_H_O
theorem OMA.solution : type_of% @OMA.S_mo_93517.main := by
  intro X Y f
  constructor
  · rintro ⟨-, H⟩ t
    by_contra hn
    obtain ⟨v, hv, huv⟩ := H (fun _ => Unit) (fun _ => Bool) (fun _ _ => true)
      (fun i j h x => (OMA_H_O.constcast h true).symm)
    classical
    have h1 := huv (fun _ _ => true) (fun i => rfl)
    have h2 := huv (fun r _ => if r = t then false else true) (fun i => by
      funext x
      have : f i ≠ t := fun h => hn ⟨i, h⟩
      simp [this])
    have h3 := congrFun (congrFun (h1.trans h2.symm) t) ()
    simp at h3
  · intro hf
    choose s hs using hf
    constructor
    · intro D
      refine ⟨fun t => D.E (s t), fun i =>
        ⟨D.tr i (s (f i)) (hs (f i)).symm, D.tr (s (f i)) i (hs (f i)), ?_, ?_⟩, ?_⟩
      · intro x
        rw [D.comp]; exact D.unit _ _
      · intro x
        rw [D.comp]; exact D.unit _ _
      · intro i j h x
        change D.tr j (s (f j)) _ (D.tr i j h x) = _
        rw [D.comp]
        exact OMA_H_O.trcast D s i x h _ _
    · intro F G u hu
      have key : ∀ i, (fun x => (hs (f i)) ▸ u (s (f i)) ((hs (f i)).symm ▸ x)) = u i := by
        intro i
        funext x
        exact (hu _ i (hs (f i)) ((hs (f i)).symm ▸ x)).symm.trans
          (congrArg (u i) (OMA_H_O.castcast F (hs (f i)) x))
      refine ⟨fun t x => (hs t) ▸ u (s t) ((hs t).symm ▸ x), key, ?_⟩
      intro w hw
      funext t
      obtain ⟨i, rfl⟩ : ∃ i, f i = t := ⟨s t, hs t⟩
      exact (hw i).trans (key i).symm
