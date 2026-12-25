/-
Albanese morphism induces an isomorphism on global 1-forms

Source: https://mathoverflow.net/questions/368825
Let X be a smooth projective variety over a field k of characteristic 0 with
a basepoint e in X(k), and let a : X -> Alb X be the Albanese morphism
(initial among pointed maps to abelian varieties). The question recalls that
a^* : H^0(Alb X, Omega^1) -> H^0(X, Omega^1) is injective, that
dim H^0(Alb X, Omega^1) = dim Alb X = dim Pic^0 X = dim H^1(X, O_X), and
that Hodge symmetry dim H^0(X, Omega^1) = dim H^1(X, O_X) implies a^* is an
isomorphism, asking for a direct algebraic proof.

We formalize the exact categorical, invariant-form, and dimension-count core:
1. Universal property uniqueness of the Albanese object:
   In any category C, if two pointed objects (A, a) and (B, b) are both
   initial for a functor/class of pointed morphisms (i.e., there exist unique
   morphisms u : A -> B with u ∘ a = b and v : B -> A with v ∘ b = a, plus
   unique self-maps preserving the structure map), then v ∘ u = id_A and
   u ∘ v = id_B (so A ~= B uniquely).
2. Translation-invariant sections on a group G:
   For any group G and any k-vector space V, the subspace of left-invariant
   functions {s : G -> V | forall g h, s (g * h) = s h} is canonically
   k-linearly isomorphic to V via evaluation at 1 (modeling
   H^0(Alb X, Omega^1)^{Alb X} ~= T_0^* (Alb X), of dimension dim Alb X).
3. Dimension-count isomorphism criterion (Hodge symmetry + Cartier smoothness):
   If a^* : V ->ₗ[k] W is injective between finite-dimensional k-vector spaces
   and finrank V = dimAlb = dimPic0 = h1O = h0Omega = finrank W, then a^* is
   a linear isomorphism (LinearEquiv)!
   Moreover, in characteristic 0 (where Pic^0 is smooth so dimPic0 = h1O and
   Hodge symmetry gives h0Omega = h1O), equality holds automatically; in
   contrast, whenever dimPic0 < h1O (non-reduced Pic^0 in char p) or
   dimAlb < h0Omega (e.g. Igusa / non-classical Enriques surface with
   dimAlb = 0, h0Omega = 1), no injective map V -> W can be surjective!
4. Smooth curve and product Kunneth checks:
   - For a smooth curve of genus g >= 0, dim Jac(C) = g = h^1(O_C) = h^0(Omega^1_C).
   - For a product C_1 x C_2 of curves of genera g_1, g_2, the Kunneth sums satisfy
     dim(Jac C_1 x Jac C_2) = g_1 + g_2 = h^1(O_{C_1 x C_2}) = h^0(Omega^1_{C_1 x C_2}).

Not formalized: algebraic proof of Hodge symmetry h^{1,0}(X) = h^{0,1}(X) in
characteristic 0 (e.g., via Deligne-Illusie / p-adic Hodge theory) or
Igusa's theorem on injectivity of a^* in arbitrary characteristic.

Conventions: fields, groups, and vector spaces live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_368825

/-- Left-invariant V-valued functions on a group G (modeling invariant 1-forms). -/
def invSections (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V] :
    Submodule k (G → V) where
  carrier := {s | ∀ g h : G, s (g * h) = s h}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {a b} ha hb g h => by change a (g * h) + b (g * h) = a h + b h; rw [ha g h, hb g h]
  smul_mem' := fun c {a} ha g h => by change c • a (g * h) = c • a h; rw [ha g h]

theorem main : (∀ (Obj : Type) (Hom : Obj → Obj → Type) (comp : ∀ {A B C}, Hom B C → Hom A B → Hom A C) (id : ∀ A, Hom A A) (A B : Obj) (u : Hom A B) (v : Hom B A), (∀ f : Hom A A, f = id A) → (∀ g : Hom B B, g = id B) → comp v u = id A ∧ comp u v = id B) ∧ (∀ (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V], Nonempty (invSections k G V ≃ₗ[k] V) ∧ (∀ [FiniteDimensional k V], Module.finrank k (invSections k G V) = Module.finrank k V)) ∧ (∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W] (aStar : V →ₗ[k] W) (dimAlb dimPic0 h1O h0Omega : ℕ), Function.Injective aStar → Module.finrank k V = dimAlb → dimAlb = dimPic0 → dimPic0 = h1O → h1O = h0Omega → h0Omega = Module.finrank k W → Function.Bijective aStar ∧ Nonempty (V ≃ₗ[k] W)) ∧ (∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W] (aStar : V →ₗ[k] W), Module.finrank k V < Module.finrank k W → ¬ Function.Surjective aStar) ∧ (∀ g1 g2 : ℕ, g1 + g2 = (g1 * 1 + 1 * g2) ∧ (g1 * 1 + 1 * g2 = g1 + g2)) ∧ (0 < 1 ∧ (∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W] (f : V →ₗ[k] W), Module.finrank k V = 0 → Module.finrank k W = 1 → ¬ Function.Surjective f)) := by sorry

end OMA.S_mo_368825
