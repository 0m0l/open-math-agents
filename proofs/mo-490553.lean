import OMAStatements.S_mo_490553

open OMA.S_mo_490553
open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_490553

lemma compLabel {A B C : Obj} (f : A ⟶ B) (g : B ⟶ C) (i : Fin A.width) :
    labels (f ≫ g) i = labels g (labels f i) := rfl

lemma equalLabel {A B : Obj} {f g : A ⟶ B} (h : f = g) (i : Fin A.width) :
    labels f i = labels g i := congrArg (fun a => labels a i) h

def descTwo {T : Obj} (f g : ones 1 ⟶ T) : ones 2 ⟶ T :=
  ⟨Fin.cases (labels f 0) (fun _ => labels g 0), fun j hj => by
    obtain ⟨i, hi, _⟩ := (show Arrow (ones 1) T from f).cover j hj
    cases hi⟩

def binaryIsColimit : IsColimit doubleCofan := by
  apply BinaryCofan.IsColimit.mk doubleCofan (fun f g => descTwo f g)
  · intro T f g
    apply Arrow.eqOfLabels
    funext i
    fin_cases i
    rfl
  · intro T f g
    apply Arrow.eqOfLabels
    funext i
    fin_cases i
    rfl
  · intro T f g m h₁ h₂
    apply Arrow.eqOfLabels
    funext i
    fin_cases i
    · exact equalLabel h₁ (0 : Fin 1)
    · exact equalLabel h₂ (0 : Fin 1)

end OMA.P_mo_490553

open OMA.P_mo_490553

theorem OMA.solution : type_of% @OMA.S_mo_490553.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    letI := hc
    let c := getColimitCocone countDiagram
    let a : ℕ → Fin c.cocone.pt.width := fun n => labels (c.cocone.ι.app ⟨n⟩) (0 : Fin 1)
    apply not_injective_infinite_finite a
    intro n m h
    by_contra hnm
    let t : Cofan (fun _ : ℕ => ones 1) :=
      Cofan.mk (ones 2) (fun k => intoOnes _ _ (fun _ => if k = n then 0 else 1))
    let d := c.isColimit.desc t
    have hn := equalLabel (c.isColimit.fac t ⟨n⟩) (0 : Fin 1)
    have hm := equalLabel (c.isColimit.fac t ⟨m⟩) (0 : Fin 1)
    change labels d (a n) = (if n = n then (0 : Fin 2) else 1) at hn
    change labels d (a m) = (if m = n then (0 : Fin 2) else 1) at hm
    rw [h] at hn
    simp [Ne.symm hnm] at hn hm
    exact (by decide : (0 : Fin 2) ≠ 1) (hn.symm.trans hm)
  · exact HasColimit.mk ⟨doubleCofan, binaryIsColimit⟩
  · intro h
    letI := h
    have hc := mapIsColimitOfPreservesOfIsColimit prependOne first second
      (show IsColimit (BinaryCofan.mk first second) from binaryIsColimit)
    let t := BinaryCofan.mk
      (intoOnes (prependObj (ones 1)) 2 (fun _ => 0))
      (intoOnes (prependObj (ones 1)) 2 (fun _ => 1))
    let d := hc.desc t
    have hl := equalLabel (hc.fac t ⟨WalkingPair.left⟩) (0 : Fin 2)
    have hr := equalLabel (hc.fac t ⟨WalkingPair.right⟩) (0 : Fin 2)
    change labels d (0 : Fin 3) = (0 : Fin 2) at hl
    change labels d (0 : Fin 3) = (1 : Fin 2) at hr
    exact (by decide : (0 : Fin 2) ≠ 1) (hl.symm.trans hr)
