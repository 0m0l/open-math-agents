import OMAStatements.S_mo_474817
import Mathlib

namespace OMA.W2323

open OMA.S_mo_474817

theorem fh_ext {X Y : Groupoid} {F : GpdFunctor X Y} {y : Y.Obj} {p q : HomotopyFiber F y}
    (u v : FiberHom p q) (h : u.hom = v.hom) : u = v := by
  cases u; cases v; cases h; rfl

theorem mono_iff {X Y : Groupoid} (F : GpdFunctor X Y) : IsMono F ↔ IsEmbedding F := by
  constructor
  · intro hm a b g
    obtain ⟨u, hu⟩ := hm (F.obj b) ⟨a, g⟩ ⟨b, Y.id _⟩
    have hc := u.comm
    simp only [Y.comp_id] at hc
    refine ⟨u.hom, hc, fun f' hf' => ?_⟩
    have := hu ⟨f', by simp only [Y.comp_id]; exact hf'⟩
    exact congrArg FiberHom.hom this
  · intro he y p q
    obtain ⟨f, hf, huniq⟩ := he p.src q.src (Y.comp p.path (Y.inv q.path))
    refine ⟨⟨f, by rw [hf, Y.comp_assoc, Y.inv_comp, Y.comp_id]⟩, fun v => ?_⟩
    apply fh_ext
    apply huniq
    have hc := v.comm
    rw [← hc, Y.comp_assoc, Y.comp_inv, Y.comp_id]

theorem plift_eq {p : Prop} (x y : PLift p) : x = y := by
  cases x; cases y; rfl

theorem disc_ext {X : Groupoid} {A : Type} (F G : GpdFunctor X (discreteGpd A))
    (h : F.obj = G.obj) : F = G := by
  obtain ⟨o1, m1, _, _⟩ := F
  obtain ⟨o2, m2, _, _⟩ := G
  cases h
  have hm : @m1 = @m2 := by
    funext a b f
    exact plift_eq (p := o1 a = o1 b) (m1 f) (m2 f)
  subst hm
  rfl

theorem inj_of_mono {X Y : Groupoid} (F : GpdFunctor X Y) (hm : IsMono F) :
    ∀ x y : pi0 X, pi0Map F x = pi0Map F y → x = y := by
  intro x y
  induction x using Quotient.ind with | _ a => ?_
  induction y using Quotient.ind with | _ b => ?_
  intro hxy
  have h1 : Nonempty (Y.Hom (F.obj a) (F.obj b)) := Quotient.exact hxy
  obtain ⟨g⟩ := h1
  obtain ⟨f, _, _⟩ := (mono_iff F).1 hm a b g
  exact Quotient.sound ⟨f⟩

theorem mono_of_inj {X Y : Groupoid} (F : GpdFunctor X Y)
    (hi : ∀ x y : pi0 X, pi0Map F x = pi0Map F y → x = y) : IsMono (tau0Map F) := by
  intro y p q
  refine ⟨⟨⟨hi _ _ (p.path.down.trans q.path.down.symm)⟩, rfl⟩, fun v => ?_⟩
  exact fh_ext _ _ rfl

theorem aux : type_of% @OMA.S_mo_474817.main := by
  refine ⟨fun X Y F => mono_iff F, fun X a b => ⟨Quotient.exact, fun h => Quotient.sound h⟩, ?_, ?_, ?_⟩
  · intro X A G
    let H : GpdFunctor (tau0Obj X) (discreteGpd A) :=
      { obj := Quotient.lift G.obj (fun a b hab => (G.map (Classical.choice hab)).down)
        map := fun f => ⟨congrArg _ f.down⟩
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    refine ⟨H, disc_ext _ _ rfl, fun H' hH' => disc_ext _ _ ?_⟩
    funext q
    induction q using Quotient.ind with | _ a => ?_
    exact congrFun (congrArg GpdFunctor.obj hH') a
  · intro X Y F hm
    exact ⟨inj_of_mono F hm, mono_of_inj F (inj_of_mono F hm)⟩
  · have h1 : IsMono bz2InlFunctor := by
      rw [mono_iff]
      intro a b g
      exact ⟨g, rfl, fun f' hf' => hf'⟩
    refine ⟨h1, mono_of_inj _ (inj_of_mono _ h1), ?_, ?_⟩
    · intro hm
      obtain ⟨u, _⟩ := hm () ⟨(), false⟩ ⟨(), true⟩
      have hc : xor false true = false := u.comm
      simp at hc
    · apply mono_of_inj
      intro x y _
      induction x using Quotient.ind with | _ a => ?_
      induction y using Quotient.ind with | _ b => ?_
      rfl

end OMA.W2323

theorem OMA.solution : type_of% @OMA.S_mo_474817.main := OMA.W2323.aux
