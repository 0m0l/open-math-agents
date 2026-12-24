import Mathlib

/-!
# Torsors from epimorphisms of finite bisets

John D. Berman, *Categorified algebra and equivariant homotopy theory*, Lemma 4.1.1.6.
https://arxiv.org/abs/1805.08745

An epimorphism from the regular finite H-G biset is a torsor under a subgroup of
Hᵐᵒᵖ × G. The biset structure is expressed as a right action of Hᵐᵒᵖ × G.
The subgroup acts by left multiplication, and the unique transporter between
any two points of a fiber expresses the pullback condition of Definition 4.1.1.1.
-/

namespace OMA.S_arxiv_1805_08745

theorem main :
    ∀ {H G O : Type*} [Group H] [Group G] [Finite H] [Finite G] [Finite O]
      [MulAction (Hᵐᵒᵖ × G)ᵐᵒᵖ O] (f : Hᵐᵒᵖ × G → O),
      Function.Surjective f → (∀ x y, f (x * y) = MulOpposite.op y • f x) →
    ∃ K : Subgroup (Hᵐᵒᵖ × G),
      (∀ (k : K) x, f (k.val * x) = f x) ∧
      (∀ x y, f x = f y → ∃! k : K, k.val * x = y) := by
  sorry

end OMA.S_arxiv_1805_08745
