import OMAStatements.S_mo_88286

-- Credit: @bigdegenenergy
namespace OMA.R_mo_88286_R1

open CategoryTheory AlgebraicGeometry OMA.S_mo_88286
open scoped MonoidalCategory

/-- The underlying elliptic curve has its own group variety as Jacobian. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] (A : CommGrp (Space F)),
    IsAbelianVariety A → topologicalKrullDim A.X.left = 1 → IsJacobian A

/-- Finite Jacobian resolutions outside the elliptic-curve case. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] (A : CommGrp (Space F)),
    IsAbelianVariety A → topologicalKrullDim A.X.left ≠ 1 →
    ∃ (n : ℕ) (K : Fin (n + 1) → CommGrp (Space F)),
      K 0 = A ∧ (∀ i, IsAbelianVariety (K i)) ∧ IsJacobian (K (Fin.last n)) ∧
      ∀ i : Fin n, ∃ J : CommGrp (Space F),
        IsJacobian J ∧ ShortExact (K i.succ) J (K i.castSucc)

theorem main : H1 → H2 → type_of% @OMA.S_mo_88286.main := by
  intro h₁ h₂ F _ A hA
  by_cases hd : topologicalKrullDim A.X.left = 1
  · exact ⟨0, fun _ => A, rfl, fun _ => hA, h₁ F A hA hd, fun i => i.elim0⟩
  · exact h₂ F A hA hd

end OMA.R_mo_88286_R1
