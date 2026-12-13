import OMAStatements.S_mo_218808
import Mathlib


open OMA.S_mo_218808

theorem OMA.solution : type_of% @OMA.S_mo_218808.main := by
  intro G _ H V _ _ hext
  let f : AssociatedBundle G H V → RightCoset G H × V :=
    Quotient.lift (fun p : G × V =>
      (Quotient.mk (rightCosetSetoid G H) p.1, p.1 • p.2)) (by
      intro p q hpq
      rcases p with ⟨g, v⟩
      rcases q with ⟨g', v'⟩
      rcases hpq with ⟨h, hq1, hq2⟩
      change g' = g * (h : G) at hq1
      change v' = (h⁻¹ : H) • v at hq2
      subst g'
      subst v'
      apply Prod.ext
      · apply Quotient.sound
        exact ⟨h, rfl⟩
      · rw [mul_smul]
        have hsm : (↑h : G) • ((h⁻¹ : H) • v) = v := by
          rw [← hext (h⁻¹) v, Subgroup.coe_inv, ← mul_smul, mul_inv_cancel, one_smul]
        rw [hsm])
  let bCoset : RightCoset G H → V → AssociatedBundle G H V :=
    Quotient.lift (fun g : G => fun v : V =>
      Quotient.mk (assocSetoid G H V) (g, g⁻¹ • v)) (by
      intro g g' hgg'
      rcases hgg' with ⟨h, hg'⟩
      subst g'
      funext v
      apply Quotient.sound
      refine ⟨h, ?_, ?_⟩
      · simp
      · rw [mul_inv_rev, mul_smul, ← Subgroup.coe_inv, hext (h⁻¹) (g⁻¹ • v)])
  let b : RightCoset G H × V → AssociatedBundle G H V := fun p => bCoset p.1 p.2
  have left_inv : Function.LeftInverse b f := by
    intro x
    refine Quotient.inductionOn x ?_
    rintro ⟨g, v⟩
    dsimp [f, b, bCoset]
    change Quotient.mk (assocSetoid G H V) (g, g⁻¹ • (g • v)) =
      Quotient.mk (assocSetoid G H V) (g, v)
    apply Quotient.sound
    refine ⟨1, ?_, ?_⟩
    · simp
    · simp only [inv_one, one_smul]
      rw [← mul_smul, inv_mul_cancel, one_smul]
  have right_inv : Function.RightInverse b f := by
    intro y
    rcases y with ⟨c, v⟩
    refine Quotient.inductionOn c ?_
    intro g
    dsimp [f, b, bCoset]
    change (Quotient.mk (rightCosetSetoid G H) g, g • (g⁻¹ • v)) =
      (Quotient.mk (rightCosetSetoid G H) g, v)
    apply Prod.ext
    · rfl
    · rw [← mul_smul, mul_inv_cancel, one_smul]
  exact ⟨{ toFun := f, invFun := b, left_inv := left_inv, right_inv := right_inv }⟩
