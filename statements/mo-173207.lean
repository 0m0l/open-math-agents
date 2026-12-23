import Mathlib

/-!
# Relative isotopy of simple curves in a disk
Source: https://mathoverflow.net/questions/173207
We use the closed square as a model of the topological disk. The curves are
simple arcs; only their endpoints are required to lie on the boundary.
-/
namespace OMA.S_mo_173207

abbrev I := ↥unitInterval
abbrev Disk := I × I

def OnBoundary (p : Disk) : Prop := p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1

theorem main : ∀ (A B : Disk), A ≠ B → OnBoundary A → OnBoundary B →
    ∀ (f g : C(I, Disk)), Function.Injective f → Function.Injective g →
    f 0 = A → f 1 = B → g 0 = A → g 1 = B →
    ∃ H : I → Disk ≃ₜ Disk, Continuous (fun z : I × Disk => H z.1 z.2) ∧
      (∀ x, H 0 x = x) ∧ (∀ t x, OnBoundary x → H t x = x) ∧
      H 1 '' Set.range f = Set.range g := by
  sorry

end OMA.S_mo_173207
