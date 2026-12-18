import OMAStatements.S_mo_294648
import Mathlib

open OMA.S_mo_294648

def nn (a : L) : ℕ :=
  if a.card = 4 then 4 else if a.card = 3 then 2 else
    if a.card = 2 then (if a = {2, 3} then 0 else 1) else 0

theorem nn_mono : Monotone nn := by
  intro a b hab
  revert a b
  decide +kernel

theorem nn_super : ∀ a b : L, nn a + nn b ≤ nn (a ⊔ b) + nn (a ⊓ b) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_294648.main := by
  intro K _
  refine ⟨nn, nn_mono, nn_super, ?_⟩
  intro E _ _ ⟨V, hfin, hdim, hmeet⟩
  have hU : ∀ a b : L, V (a ⊓ b) = V a ⊓ V b := hmeet
  set U0 := V {1, 2, 3}
  set U1 := V {0, 2, 3}
  set U2 := V {0, 1, 3}
  set U3 := V {0, 1, 2}
  have d : ∀ a, Module.finrank K (V a) = nn a := hdim
  have dU0 : Module.finrank K U0 = 2 := by rw [d]; decide
  have dU1 : Module.finrank K U1 = 2 := by rw [d]; decide
  have dU2 : Module.finrank K U2 = 2 := by rw [d]; decide
  have dU3 : Module.finrank K U3 = 2 := by rw [d]; decide
  have i01 : U0 ⊓ U1 = V {2, 3} := (hU _ _).symm
  have i02 : U0 ⊓ U2 = V {1, 3} := (hU _ _).symm
  have i03 : U0 ⊓ U3 = V {1, 2} := (hU _ _).symm
  have i12 : U1 ⊓ U2 = V {0, 3} := (hU _ _).symm
  have i13 : U1 ⊓ U3 = V {0, 2} := (hU _ _).symm
  have i23 : U2 ⊓ U3 = V {0, 1} := (hU _ _).symm
  have i023 : V {1, 3} ⊓ V {1, 2} = V {1} := (hU _ _).symm
  have i123 : V {0, 3} ⊓ V {0, 2} = V {0} := (hU _ _).symm
  have hfi : ∀ a, FiniteDimensional K (V a) := hfin
  -- dimension of W = U2 ⊔ U3 is 3
  have dW : Module.finrank K (U2 ⊔ U3 : Submodule K E) = 3 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq U2 U3
    rw [i23, d, dU2, dU3] at this
    have h1 : nn {0, 1} = 1 := by decide
    omega
  -- U0 ≤ W
  have key : ∀ (A P Q : Submodule K E) [FiniteDimensional K A] [FiniteDimensional K P]
      [FiniteDimensional K Q], P ≤ A → Q ≤ A → Module.finrank K A = 2 →
      Module.finrank K P = 1 → Module.finrank K Q = 1 → Module.finrank K (P ⊓ Q : Submodule K E) = 0 →
      A = P ⊔ Q := by
    intro A P Q _ _ _ hP hQ hA hP1 hQ1 hPQ
    have := Submodule.finrank_sup_add_finrank_inf_eq P Q
    refine (Submodule.eq_of_le_of_finrank_eq (sup_le hP hQ) ?_).symm
    omega
  have hU0 : U0 ≤ U2 ⊔ U3 := by
    rw [key U0 (U0 ⊓ U2) (U0 ⊓ U3) inf_le_left inf_le_left dU0]
    · exact sup_le_sup inf_le_right inf_le_right
    · rw [i02, d]; decide
    · rw [i03, d]; decide
    · rw [i02, i03, i023, d]; decide
  have hU1 : U1 ≤ U2 ⊔ U3 := by
    rw [key U1 (U1 ⊓ U2) (U1 ⊓ U3) inf_le_left inf_le_left dU1]
    · exact sup_le_sup inf_le_right inf_le_right
    · rw [i12, d]; decide
    · rw [i13, d]; decide
    · rw [i12, i13, i123, d]; decide
  have h01 := Submodule.finrank_sup_add_finrank_inf_eq U0 U1
  rw [i01, d, dU0, dU1] at h01
  have h0 : nn {2, 3} = 0 := by decide
  have hle := Submodule.finrank_mono (sup_le hU0 hU1)
  omega
