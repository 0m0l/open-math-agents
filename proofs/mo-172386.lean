import OMAStatements.S_mo_172386
import Mathlib
-- Credit: @pankajarm

open CategoryTheory Limits

namespace OMA.X216w1G
open OMA.S_mo_172386

lemma part1 {C : Type} [Category C] [HasBinaryProducts C] [HasPullbacks C]
    {X Y : C} (f : X ⟶ Y) : relDiag f ≫ pbToProd f = absDiag X := by
  apply prod.hom_ext <;> simp [relDiag, pbToProd, absDiag, prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc, prod.lift_snd_assoc, pullback.lift_fst, pullback.lift_snd]

lemma key {C : Type} [Category C] [HasBinaryProducts C] {X Y T : C} (f : X ⟶ Y)
    (a : T ⟶ X ⨯ X) (b : T ⟶ Y) (h : a ≫ prod.map f f = b ≫ absDiag Y) :
    (a ≫ prod.fst) ≫ f = b ∧ (a ≫ prod.snd) ≫ f = b := by
  constructor
  · have := congrArg (· ≫ prod.fst) h
    simpa [absDiag, prod.lift_fst, prod.lift_snd] using this
  · have := congrArg (· ≫ prod.snd) h
    simpa [absDiag, prod.lift_fst, prod.lift_snd] using this

lemma part2 {C : Type} [Category C] [HasBinaryProducts C] [HasPullbacks C]
    {X Y : C} (f : X ⟶ Y) :
    IsPullback (pbToProd f) (pullback.fst f f ≫ f) (prod.map f f) (absDiag Y) := by
  have w : pbToProd f ≫ prod.map f f = (pullback.fst f f ≫ f) ≫ absDiag Y := by
    apply prod.hom_ext
    · simp [pbToProd, absDiag, prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc, prod.lift_snd_assoc, pullback.lift_fst, pullback.lift_snd]
    · simp [pbToProd, absDiag, pullback.condition, prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc, prod.lift_snd_assoc, pullback.lift_fst, pullback.lift_snd]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun s => pullback.lift (s.fst ≫ prod.fst) (s.fst ≫ prod.snd)
      (by rw [(key f s.fst s.snd s.condition).1, (key f s.fst s.snd s.condition).2]))
    ?_ ?_ ?_)
  · intro s
    apply prod.hom_ext <;> simp [pbToProd, prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc, prod.lift_snd_assoc, pullback.lift_fst, pullback.lift_snd]
  · intro s
    rw [← Category.assoc, pullback.lift_fst]
    exact (key f s.fst s.snd s.condition).1
  · intro s m h1 _
    apply pullback.hom_ext
    · rw [pullback.lift_fst, ← h1]
      simp [pbToProd, prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc, prod.lift_snd_assoc, pullback.lift_fst, pullback.lift_snd]
    · rw [pullback.lift_snd, ← h1]
      simp [pbToProd, prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc, prod.lift_snd_assoc, pullback.lift_fst, pullback.lift_snd]

end OMA.X216w1G

open OMA.S_mo_172386 OMA.X216w1G in
theorem OMA.solution : type_of% @OMA.S_mo_172386.main := by
  intro C _ _ _ X Y f
  refine ⟨part1 f, part2 f, ?_⟩
  intro P hcomp hpb hY hrel
  rw [← part1 f]
  exact hcomp _ _ hrel (hpb (part2 f) hY)
