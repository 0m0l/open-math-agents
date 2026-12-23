import Mathlib

/-!
# Conditions for a semidirect product to be a complete group

Source: https://mathoverflow.net/questions/159973
Credit: @bufoproover

Let A, B, and H be arbitrary groups. Let θ₁ : H → Aut(A) be an injective
homomorphism and θ₂ : H → Aut(B) be a homomorphism. The coordinatewise
embedding of Aut(A) × Aut(B) into Aut(A × B) gives the action θ defined by
θ(h)(a, b) = (θ₁(h)(a), θ₂(h)(b)). Assume Q = A ⋊[θ₁] H is complete.
Find necessary and sufficient conditions for G = (A × B) ⋊[θ] H to be
complete.

A group is complete if its center is trivial and every automorphism is
inner, or equivalently if its conjugation homomorphism is bijective.
The semidirect products use left actions, with the normal factor first.

The criterion formalized here uses the action ρ of Q on B given by
ρ(a, h) = θ₂(h). It requires that the only element of the center of B
fixed by every h in H is 1, that the copy of B embedded by
b ↦ ((1, b), 1) is characteristic in G, and that every compatible pair
(α, d) comes from conjugation by an element of B. Here α ranges over all
automorphisms of B and d over all functions Q → B. Compatibility means
d(qr) = d(q) ρ(q)(d(r)) and α ρ(q) = conj(d(q)) ρ(q) α for all q, r in Q,
where automorphisms are multiplied by composition. Coming from conjugation
by b means α = conj(b) and d(q) = b ρ(q)(b⁻¹) for every q in Q.
Characteristicity is part of the criterion, not an extra hypothesis.
-/

namespace OMA.S_mo_159973

def IsCompleteGroup (G : Type*) [Group G] : Prop :=
  Function.Bijective (MulAut.conj : G →* MulAut G)

def diagonalAction {A : Type*} {B : Type*} {H : Type*}
    [Group A] [Group B] [Group H]
    (θ₁ : H →* MulAut A) (θ₂ : H →* MulAut B) : H →* MulAut (A × B) where
  toFun h := MulEquiv.prodCongr (θ₁ h) (θ₂ h)
  map_one' := by
    apply MulEquiv.ext
    rintro ⟨a, b⟩
    change (θ₁ 1 a, θ₂ 1 b) = (a, b)
    simp only [map_one] <;> rfl
  map_mul' := by
    intro g h
    apply MulEquiv.ext
    rintro ⟨a, b⟩
    change (θ₁ (g * h) a, θ₂ (g * h) b) =
      (θ₁ g (θ₁ h a), θ₂ g (θ₂ h b))
    simp only [map_mul] <;> rfl

theorem main :
    ∀ {A : Type*} {B : Type*} {H : Type*} [Group A] [Group B] [Group H]
      (θ₁ : H →* MulAut A) (θ₂ : H →* MulAut B),
      Function.Injective θ₁ →
      IsCompleteGroup (SemidirectProduct A H θ₁) →
      let θ := diagonalAction θ₁ θ₂
      let Q := SemidirectProduct A H θ₁
      let G := SemidirectProduct (A × B) H θ
      let ρ : Q → MulAut B := fun q => θ₂ q.right
      let ι : B →* G := (SemidirectProduct.inl (φ := θ)).comp (MonoidHom.inr A B)
      IsCompleteGroup G ↔
        (∀ b : B, b ∈ Subgroup.center B → (∀ h : H, θ₂ h b = b) → b = 1) ∧
        ι.range.Characteristic ∧
        (∀ (α : MulAut B) (d : Q → B),
          (∀ q r : Q, d (q * r) = d q * ρ q (d r)) →
          (∀ q : Q, α * ρ q = MulAut.conj (d q) * ρ q * α) →
          ∃ b : B, α = MulAut.conj b ∧ ∀ q : Q, d q = b * ρ q (b⁻¹)) := by
  sorry

end OMA.S_mo_159973
