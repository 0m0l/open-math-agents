import OMAStatements.S_mo_377875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_377875.main := by
  intro A cls hcls ⟨Q, hQ⟩
  let G := ULift (Multiplicative (ZMod 2))
  let I1 : MulAction G G := Monoid.toMulAction G
  let I2 : MulAction G G := MulAction.compHom G (1 : G →* G)
  have h1 := @hQ G _ I1
  have h2 := @hQ G _ I2
  have hG : Nat.card G = 2 := by simp [G, Nat.card_eq_fintype_card]
  have hreg : Nat.card (@MulAction.orbitRel.Quotient G G _ I1) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨Quotient.mk'' 1⟩⟩
    intro a b
    induction a using Quotient.inductionOn'
    induction b using Quotient.inductionOn'
    apply Quotient.sound'
    rename_i a b
    exact ⟨a * b⁻¹, by simp [I1, smul_eq_mul]; exact inv_mul_cancel_right a b⟩
  have htriv : Nat.card (@MulAction.orbitRel.Quotient G G _ I2) = 2 := by
    refine (Nat.card_congr (Equiv.ofBijective (fun x => (Quotient.mk'' x : @MulAction.orbitRel.Quotient G G _ I2)) ⟨?_, ?_⟩)).symm.trans hG
    · intro a b h
      obtain ⟨g, hg⟩ := Quotient.exact' h
      rw [← hg]
      change ((1 : G →* G) g) • b = b
      simp
    · intro q
      induction q using Quotient.inductionOn'
      exact ⟨_, rfl⟩
  exact @hcls _ _ (Quotient.finite _) (Quotient.finite _) (by rw [hreg, htriv]; decide) (h1.symm.trans h2)
