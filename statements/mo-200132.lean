import Mathlib

namespace OMA.S_mo_200132

universe u v

variable {S : ℕ → Type u} {H : ℕ → Type v}
  [∀ r, Fintype (S r)] [∀ r, Group (H r)] [∀ r, Fintype (H r)]
  [∀ r, MulAction (H r) (S r)]
  [∀ r, TopologicalSpace (S r)] [∀ r, DiscreteTopology (S r)]
  [∀ r, TopologicalSpace (H r)] [∀ r, DiscreteTopology (H r)]

/-- The inverse limit of the finite sets `S r` along the transition maps `π r`. -/
abbrev Sinf (π : ∀ r, S (r+1) → S r) : Type u :=
  {s : ∀ r, S r // ∀ r, π r (s (r+1)) = s r}

/-- The inverse limit of the finite groups `H r` along the homomorphisms `φ r`. -/
abbrev Hinf (φ : ∀ r, H (r+1) →* H r) : Subgroup (∀ r, H r) where
  carrier := {h | ∀ r, φ r (h (r+1)) = h r}
  mul_mem' := by
    intro a b ha hb r
    simp [map_mul, ha r, hb r]
  one_mem' := by
    intro r
    simp
  inv_mem' := by
    intro a ha r
    simp [map_inv, ha r]

/-- Coordinatewise action of the inverse limit group on the inverse limit set,
using the compatibility of the transition maps. -/
def smulInf (π : ∀ r, S (r+1) → S r) (φ : ∀ r, H (r+1) →* H r)
    (heq : ∀ r (h : H (r+1)) (s : S (r+1)),
      π r (h • s) = (φ r h) • (π r s))
    (h : Hinf φ) (s : Sinf π) : Sinf π :=
  ⟨fun r => h.1 r • s.1 r, by
    intro r
    rw [heq r (h.1 (r+1)) (s.1 (r+1)), h.2 r, s.2 r]
  ⟩

/-- Abstract inverse-limit lemma: the inverse limit of finite principal homogeneous
`H r`-sets with surjective compatible transition maps is a nonempty profinite
principal homogeneous `Hinf φ`-set, with continuous action. -/
theorem main :
    ∀ (hreg : ∀ r, ∀ x y : S r, ∃! h : H r, h • x = y)
      (π : ∀ r, S (r+1) → S r) (hπ : ∀ r, Function.Surjective (π r))
      (φ : ∀ r, H (r+1) →* H r)
      (heq : ∀ r (h : H (r+1)) (s : S (r+1)),
        π r (h • s) = (φ r h) • (π r s))
      (hS0 : Nonempty (S 0)),
    Nonempty (Sinf π) ∧
    (∀ s t : Sinf π, ∃! h : Hinf φ, smulInf π φ heq h s = t) ∧
    CompactSpace (Sinf π) ∧
    TotallyDisconnectedSpace (Sinf π) ∧
    T2Space (Sinf π) ∧
    Continuous (fun p : Hinf φ × Sinf π => smulInf π φ heq p.1 p.2) := by
  sorry

end OMA.S_mo_200132
