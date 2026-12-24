import OMAStatements.S_mo_207603

open OMA.S_mo_207603

namespace Diagonal

variable {A Y : Type*} [CommGroup A] (G : Subgroup A) [MulAction G Y]

private def orbits : Setoid (A × Y) where
  r := DiagRel G
  iseqv := by
    constructor
    · intro p
      exact ⟨1, by simp⟩
    · rintro p _ ⟨g, rfl⟩
      exact ⟨g⁻¹, by simp⟩
    · rintro p _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, by simp [mul_assoc, mul_smul]⟩

private def translate (a : A) : Quot (DiagRel G (Y := Y)) → Quot (DiagRel G (Y := Y)) :=
  Quot.lift (fun p : A × Y => Quot.mk (DiagRel G) (a * p.1, p.2)) (by
    rintro p _ ⟨g, rfl⟩
    exact Quot.sound ⟨g, by simp [mul_left_comm]⟩)

end Diagonal

open Diagonal

theorem OMA.solution : type_of% @OMA.S_mo_207603.main := by
  intro A Y _ G _ free
  refine ⟨fun g p h => free g p.2 (congrArg Prod.snd h), translate G, fun _ _ _ => rfl, ?_, ?_⟩
  · intro a x
    refine Quot.inductionOn x ?_
    rintro ⟨b, y⟩ h
    have hr : DiagRel G (a * b, y) (b, y) :=
      Quotient.exact (s := orbits G (Y := Y)) h
    obtain ⟨g, hg⟩ := hr
    have eg : g = 1 := free g y (congrArg Prod.snd hg)
    subst g
    have e : (1 : G).val * (a * b) = b := congrArg Prod.fst hg
    apply mul_right_cancel (b := b)
    simpa using e
  · rintro ⟨g, hg⟩ ⟨y⟩ φ equiv ⟨c, hc⟩
    have he : translate G g.val (Quot.mk (DiagRel G) (1, y)) =
        Quot.mk (DiagRel G) (1, g⁻¹ • y) := by
      apply Eq.symm
      exact Quot.sound ⟨g, by simp⟩
    have e := equiv g.val (Quot.mk (DiagRel G) (1, y))
    rw [he, hc, hc] at e
    apply hg
    apply Subtype.ext
    exact mul_right_cancel (e.symm.trans (one_mul c).symm)
