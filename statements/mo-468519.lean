import Mathlib

/-! Reconstruction of a matroid from its two single-element minors. -/

open Set
open scoped Matroid
namespace OMA.S_mo_468519

/-- The independence oracle for a matroid at a nonloop, expressed using its deletion
and contraction oracles. Applying one such query per subset reconstructs all independent
sets and hence the matroid. See https://mathoverflow.net/questions/468519. -/
theorem main :
    ∀ (α : Type) (M : Matroid α) (e : α), M.IsNonloop e →
      ∀ A : Set α, M.Indep A ↔
        (e ∉ A ∧ (M ＼ {e}).Indep A) ∨ (e ∈ A ∧ (M ／ {e}).Indep (A \ {e})) := by
  sorry

end OMA.S_mo_468519
