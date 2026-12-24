import OMAReductions.R_mo_88286_R1

/-!
Split `mo-88286.R1.H2` (`dim ≠ 1`) into:
- `H1`: zero-dimensional abelian varieties (`topologicalKrullDim = 0`).
- `H2`: all other dimensions outside `{0, 1}`.
-/

namespace OMA.R_mo_88286_R1_H2_R1

open CategoryTheory AlgebraicGeometry OMA.S_mo_88286
open scoped MonoidalCategory

/-- Zero-dimensional abelian varieties. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] (A : CommGrp (Space F)),
    IsAbelianVariety A → topologicalKrullDim A.X.left = 0 →
    ∃ (n : ℕ) (K : Fin (n + 1) → CommGrp (Space F)),
      K 0 = A ∧ (∀ i, IsAbelianVariety (K i)) ∧ IsJacobian (K (Fin.last n)) ∧
      ∀ i : Fin n, ∃ J : CommGrp (Space F),
        IsJacobian J ∧ ShortExact (K i.succ) J (K i.castSucc)

/-- Abelian varieties of dimension other than `0` and `1`. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] (A : CommGrp (Space F)),
    IsAbelianVariety A → topologicalKrullDim A.X.left ≠ 0 →
    topologicalKrullDim A.X.left ≠ 1 →
    ∃ (n : ℕ) (K : Fin (n + 1) → CommGrp (Space F)),
      K 0 = A ∧ (∀ i, IsAbelianVariety (K i)) ∧ IsJacobian (K (Fin.last n)) ∧
      ∀ i : Fin n, ∃ J : CommGrp (Space F),
        IsJacobian J ∧ ShortExact (K i.succ) J (K i.castSucc)

theorem main : H1 → H2 → OMA.R_mo_88286_R1.H2 := by
  intro h1 h2 F _ A hA hd1
  by_cases hd0 : topologicalKrullDim A.X.left = 0
  · exact h1 F A hA hd0
  · exact h2 F A hA hd0 hd1

end OMA.R_mo_88286_R1_H2_R1
