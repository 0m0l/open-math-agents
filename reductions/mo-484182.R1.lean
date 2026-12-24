import OMAStatements.S_mo_484182

-- Credit: @bigdegenenergy
namespace OMA.R_mo_484182_R1

open OMA.S_mo_484182 (realZeroSet IsSmoothHomogSurface)

/-- A projective plane is connected. A smooth real quadric is empty in the definite
case. In the indefinite case its real locus is the quotient of a product of two
spheres by the simultaneous antipodal action. If one sphere is zero-dimensional,
every orbit meets the slice where that coordinate is positive; the other sphere
is then connected. Preconnectedness includes the empty case. -/
def H1 : Prop :=
  ∀ (d : ℕ) (P : MvPolynomial (Fin 4) ℝ),
    (d = 1 ∨ d = 2) → IsSmoothHomogSurface d P → IsPreconnected (realZeroSet P)

/-- The higher-degree remainder: the component bound from Smith–Thom and
Comessatti, together with finiteness. -/
def H2 : Prop :=
  ∀ (d : ℕ) (P : MvPolynomial (Fin 4) ℝ),
    3 ≤ d → IsSmoothHomogSurface d P →
      Finite (ConnectedComponents (realZeroSet P)) ∧
      12 * (Nat.card (ConnectedComponents (realZeroSet P)) : ℤ) ≤
        5 * (d : ℤ) ^ 3 - 18 * (d : ℤ) ^ 2 + 25 * (d : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_484182.main := by
  intro hlow hhigh d P hd hP
  by_cases h₃ : 3 ≤ d
  · exact hhigh d P h₃ hP
  · have hsmall : d = 1 ∨ d = 2 := by omega
    let : PreconnectedSpace (realZeroSet P) := Subtype.preconnectedSpace (hlow d P hsmall hP)
    let : Subsingleton (ConnectedComponents (realZeroSet P)) :=
      ConnectedComponents.subsingleton
    let : Finite (ConnectedComponents (realZeroSet P)) := Finite.of_subsingleton
    have hn : Nat.card (ConnectedComponents (realZeroSet P)) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr inferInstance
    have hz : (Nat.card (ConnectedComponents (realZeroSet P)) : ℤ) ≤ 1 := by
      exact_mod_cast hn
    refine ⟨inferInstance, ?_⟩
    rcases hsmall with rfl | rfl <;> norm_num <;> omega

end OMA.R_mo_484182_R1
