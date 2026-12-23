import Mathlib

namespace OMA.S_mo_234616

/-- Descent criterion for a `G`-equivariant vector (or line) bundle over a `G`-set `X` to the
quotient `X / G`: the bundle descends to `X / G` if and only if for every point `x : X`,
the stabilizer of `x` acts trivially on the fiber `F x`. -/
theorem main :
    ∀ (G X k : Type) [Group G] [MulAction G X] [Field k]
      (F : X → Type) [∀ x, AddCommGroup (F x)] [∀ x, Module k (F x)]
      (act : ∀ (g : G) (x y : X), g • x = y → (F x →ₗ[k] F y)),
      (∀ x v, act 1 x x (one_smul G x) v = v) →
      (∀ (g h : G) (x y z : X) (h1 : h • x = y) (h2 : g • y = z),
        act (g * h) x z (by rw [mul_smul, h1, h2]) = (act g y z h2).comp (act h x y h1)) →
      ((∃ (Q : MulAction.orbitRel.Quotient G X → Type)
          (_ : ∀ q, AddCommGroup (Q q))
          (_ : ∀ q, Module k (Q q))
          (e : ∀ x : X, F x ≃ₗ[k] Q (Quotient.mk (MulAction.orbitRel G X) x)),
          ∀ (g : G) (x y : X) (h : g • x = y) (v : F x),
            HEq (e y (act g x y h v)) (e x v)) ↔
        ∀ (x : X) (g : G) (h : g • x = x) (v : F x), act g x x h v = v) := by
  sorry

end OMA.S_mo_234616
