import Mathlib

/-!
# Wedderburn decomposition of the group algebra of `C_p ≀ C_p` over `F_q`

Source: https://mathoverflow.net/questions/401301
Credit: @kent234535

Let `p` be a prime and let `F` be a finite field of order `q` with `gcd p q = 1`. Consider the
wreath product `G = C_p ≀ C_p = (C_p)^p ⋊ C_p` where `C_p` acts by cyclic shift of coordinates.
Let `d` be the multiplicative order of `q` modulo `p`, and let `E` be the degree-`d` extension
field of `F` (of cardinality `q^d`). Then the group algebra `F[G]` decomposes as an `F`-algebra as
`F × E^((p^2 - 1) / d) × M_p(E)^((p^(p - 1) - 1) / d)`.
-/

namespace OMA.S_mo_401301

/-- Elements of the wreath product `C_p ≀ C_p`, modeled as pairs `(base, top)` with
`base : ZMod p → ZMod p` and `top : ZMod p`, where `top` acts on `base` by cyclic shift. -/
structure WreathCyclic (p : ℕ) where
  base : ZMod p → ZMod p
  top : ZMod p

instance (p : ℕ) [NeZero p] : Fintype (WreathCyclic p) :=
  Fintype.ofEquiv ((ZMod p → ZMod p) × ZMod p)
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => (x.base, x.top)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance (p : ℕ) : Mul (WreathCyclic p) :=
  ⟨fun x y => ⟨x.base + fun i => y.base (i - x.top), x.top + y.top⟩⟩

instance (p : ℕ) : One (WreathCyclic p) :=
  ⟨⟨0, 0⟩⟩

instance (p : ℕ) : Inv (WreathCyclic p) :=
  ⟨fun x => ⟨fun i => -x.base (i + x.top), -x.top⟩⟩

instance (p : ℕ) : Group (WreathCyclic p) where
  mul_assoc x y z := by
    refine congrArg₂ WreathCyclic.mk (funext fun i => ?_) (add_assoc _ _ _)
    change x.base i + y.base (i - x.top) + z.base (i - (x.top + y.top)) =
      x.base i + (y.base (i - x.top) + z.base (i - x.top - y.top))
    rw [sub_sub, add_assoc]
  one_mul x := by
    refine congrArg₂ WreathCyclic.mk (funext fun i => ?_) (zero_add _)
    change (0 : ZMod p) + x.base (i - 0) = x.base i
    simp
  mul_one x := by
    refine congrArg₂ WreathCyclic.mk (funext fun i => ?_) (add_zero _)
    change x.base i + (0 : ZMod p) = x.base i
    simp
  inv_mul_cancel x := by
    refine congrArg₂ WreathCyclic.mk (funext fun i => ?_) (neg_add_cancel _)
    change -x.base (i + x.top) + x.base (i - -x.top) = 0
    simp [sub_neg_eq_add]

/-- Wedderburn decomposition of `F[C_p ≀ C_p]` over a finite field `F` of order `q` coprime to `p`:
it is isomorphic as an `F`-algebra to `F × E^((p^2 - 1)/d) × M_p(E)^((p^(p-1) - 1)/d)`,
where `d = ord_p(q)` and `E / F` is the extension of degree `d`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F],
      Nat.Coprime p (Fintype.card F) →
      let d := orderOf ((Fintype.card F : ℕ) : ZMod p)
      ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
        Fintype.card E = (Fintype.card F) ^ d ∧
        Nonempty (MonoidAlgebra F (WreathCyclic p) ≃ₐ[F]
          F × (Fin ((p ^ 2 - 1) / d) → E) ×
            (Fin ((p ^ (p - 1) - 1) / d) → Matrix (Fin p) (Fin p) E)) := by
  sorry

end OMA.S_mo_401301
