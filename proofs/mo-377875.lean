import OMAStatements.S_mo_377875
import Mathlib

theorem OMA.aux.{u, v} {A : Type v} (cls : Type u → A)
    (hcls : ∀ X Y : Type u, [Finite X] → [Finite Y] → Nat.card X ≠ Nat.card Y →
      cls X ≠ cls Y) (Q : A → A)
    (hQ : OMA.S_mo_377875.RespectsFiniteQuotients cls
      (ULift.{u} (Multiplicative (ZMod 2))) Q) : False := by
  let G := ULift.{u} (Multiplicative (ZMod 2))
  let triv : MulAction G G :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have h1 := @hQ G _ (Monoid.toMulAction G)
  have h2 := @hQ G _ triv
  have f1 : Finite (@MulAction.orbitRel.Quotient G G _ (Monoid.toMulAction G)) :=
    Quotient.finite _
  have f2 : Finite (@MulAction.orbitRel.Quotient G G _ triv) := Quotient.finite _
  refine hcls _ _ ?_ (h1.symm.trans h2)
  have c1 : Nat.card (@MulAction.orbitRel.Quotient G G _ (Monoid.toMulAction G)) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, inferInstance⟩
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    apply Quotient.sound
    exact MulAction.exists_smul_eq _ _ _
  rw [c1]
  intro h
  have hs := (Nat.card_eq_one_iff_unique.mp h.symm).1
  have e : (Quotient.mk _ (ULift.up (Multiplicative.ofAdd (0 : ZMod 2))) :
      @MulAction.orbitRel.Quotient G G _ triv) =
      Quotient.mk _ (ULift.up (Multiplicative.ofAdd (1 : ZMod 2))) := Subsingleton.elim _ _
  obtain ⟨g, hg⟩ := Quotient.exact e
  have : (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) : G) =
      ULift.up (Multiplicative.ofAdd (0 : ZMod 2)) := hg
  exact absurd (congrArg (fun z : G => Multiplicative.toAdd z.down) this) (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_377875.main := by
  intro A cls hcls ⟨Q, hQ⟩
  exact OMA.aux cls hcls Q hQ
