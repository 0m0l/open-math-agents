import OMAStatements.S_mo_489966
import Mathlib

open CategoryTheory OMA.S_mo_489966

/-- Surjectivity: choose a representative of every class and, by compatibility of the classes,
an isomorphism between the image of the next representative and the current one. Injectivity
when the transition functors are full: an isomorphism at level `0` lifts step by step, because
fullness lets us realize the required composite at level `n` as the image of a morphism at
level `n + 1`, and every morphism of a groupoid is an isomorphism. -/
theorem OMA.solution : type_of% @OMA.S_mo_489966.main := by
  intro G _ F
  have hsurj : Function.Surjective (compare G F) := by
    rintro ⟨c, hc⟩
    have hiso : ∀ n, Nonempty ((F n).obj (c (n + 1)).out ≅ (c n).out) := by
      intro n
      have h1 : pi0Map (F n) (Quotient.mk (isoSetoid (G (n + 1))) (c (n + 1)).out) =
          Quotient.mk (isoSetoid (G n)) (c n).out := by
        rw [Quotient.out_eq (c (n + 1)), Quotient.out_eq (c n)]
        exact hc n
      exact Quotient.exact h1
    refine ⟨Quotient.mk (twoLimSetoid G F) ⟨fun n => (c n).out, fun n => (hiso n).some⟩, ?_⟩
    apply Subtype.ext
    funext n
    exact Quotient.out_eq (c n)
  refine ⟨hsurj, fun hfull => ⟨?_, hsurj⟩⟩
  intro a b hab
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  have h0 : Quotient.mk (isoSetoid (G 0)) (x.obj 0) = Quotient.mk (isoSetoid (G 0)) (y.obj 0) :=
    congrArg (fun z : LimPi0 G F => Subtype.val z 0) hab
  have e0n : Nonempty (x.obj 0 ≅ y.obj 0) := Quotient.exact h0
  obtain ⟨e0⟩ := e0n
  have step : ∀ n (e : x.obj n ≅ y.obj n), ∃ e' : x.obj (n + 1) ≅ y.obj (n + 1),
      (F n).map e'.hom ≫ (y.trans n).hom = (x.trans n).hom ≫ e.hom := by
    intro n e
    haveI := hfull n
    refine ⟨(Groupoid.isoEquivHom _ _).symm
      ((F n).preimage ((x.trans n).hom ≫ e.hom ≫ (y.trans n).inv)), ?_⟩
    show (F n).map ((F n).preimage ((x.trans n).hom ≫ e.hom ≫ (y.trans n).inv)) ≫
      (y.trans n).hom = (x.trans n).hom ≫ e.hom
    rw [Functor.map_preimage]
    simp
  choose next hnext using step
  let hom : ∀ n, x.obj n ≅ y.obj n := fun n =>
    Nat.rec (motive := fun n => x.obj n ≅ y.obj n) e0 (fun k ek => next k ek) n
  exact Quotient.sound (show Nonempty (TwoLimIso x y) from ⟨⟨hom, fun n => hnext n (hom n)⟩⟩)
