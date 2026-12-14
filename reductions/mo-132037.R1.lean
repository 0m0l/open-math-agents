import OMAStatements.S_mo_132037

/-!
# Splitting the hierarchy inclusion from strictness

`H1` is the initial inclusion of finite groups into `K1`.  It upgrades every
finite stabilizer in a `K1` action to `K1`, so the same action witnesses `K2`.
`H2` is the remaining strictness witness.
-/

namespace OMA.R_mo_132037_R1

open OMA.S_mo_132037

/-- Every finite group belongs to the first cocompact contractible-action class. -/
def H1 : Prop := ∀ (G : Type) [Group G], IsK 0 G → IsK 1 G

/-- A group separating the second class from the first. -/
def H2 : Prop := ∃ (G : Type) (_ : Group G), IsK 2 G ∧ ¬ IsK 1 G

theorem main : H1 → H2 → type_of% @OMA.S_mo_132037.main := by
  intro hFinite hStrict
  refine ⟨?_, hStrict⟩
  intro G hGroup hG
  rcases hG with ⟨V, hAction, S, hComplex, hContractible, hStabilizers⟩
  letI : MulAction G V := hAction
  refine ⟨V, hAction, S, hComplex, hContractible, ?_⟩
  intro σ hσ
  exact hFinite (pstab G V σ) (hStabilizers σ hσ)

end OMA.R_mo_132037_R1
