import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Why the coinvariant dimension can be taken to be nine

Source: Xiao-jie Kang, https://mathoverflow.net/questions/66327
Credit: @yuanli19960805
S. Natale, https://arxiv.org/abs/math/0305038, Theorem 12.2.1.

One must choose the pair. An arbitrary nontrivial pair does not by itself
justify the numerical step. We formalize the missing argument after the
following reductions in the paper, not the classification theorem.

* Lemma 12.1.7 identifies A with k^Γ for Γ nonabelian of order 18,
  and G(H) ⊆ A. The projection q on A is restriction of functions
  along the powers of h = η|A ∈ Γ. Thus (id ⊗ q)Δf = f ⊗ 1 says
  exactly that f(x h^j) = f(x) for all x and j.
* By Lemma 2.3.2 there is a degree-two simple of D(H). Its group of
  one-dimensional stabilizers has order dividing four. If trivial,
  Remark 2.2.2(i) gives a degree-three simple with stabilizer of order
  three, since every simple dimension divides 54 (§1.4). Let S be
  the resulting nontrivial stabilizer.
* In the simple case both projections g and η are injective by Lemma
  1.6.1, since a kernel would give a central group-like. Write E = G(H*)
  and r for restriction E → Γ. The kernel spans a Hopf subalgebra of
  the three-dimensional coinvariants of H* → A*. Its order divides
  three (§1.3). Equality would make the entire coinvariant space a
  normal Hopf subalgebra, excluded by simplicity.
* Only in the order-three case do we need the Yetter–Drinfeld relation
  on k^Γ and the stabilizing isomorphism T : V ≃ X ⊗ V, where X is
  the corresponding invertible object. On X ⊗ V the double braiding
  with X and V acts by a nonzero scalar a by Schur's lemma. The
  hexagon identities give double braiding of X with X ⊗ V by the
  scalar η(g)^2 a, since braiding X with itself gives η(g) (compare
  the pairing in (A.2.6)). Naturality with respect to id ⊗ T now
  gives precisely the displayed scalar identity, identifying the
  one-dimensional underlying vector space of X with k.
-/

namespace OMA.S_mo_66327

variable (K : Type) [Field K] {Γ : Type} [Group Γ]

/-- Coinvariants on the function Hopf algebra for the given restriction. -/
def fixed (h : Γ) : Submodule K (Γ → K) where
  carrier := {f | ∀ x : Γ, ∀ j : ℤ, f (x * h ^ j) = f x}
  zero_mem' := by intro x j; rfl
  add_mem' := by
    intro f g hf hg x j
    exact congrArg₂ (· + ·) (hf x j) (hg x j)
  smul_mem' := by
    intro c f hf x j
    exact congrArg (c • ·) (hf x j)

variable {E : Type} [Group E]

/-- The transpose of the inclusion of k⟨η⟩, restricted to A = k^Γ.
The map r restricts group-like elements of H* to A. -/
def qA (r : E →* Γ) (η : E) : (Γ → K) →ₗ[K] (Subgroup.zpowers η → K) where
  toFun f y := f (r y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- (id ⊗ q) Δ f = f ⊗ 1 in coordinates since Δ f(x,y) = f(xy). -/
def coinvariants (r : E →* Γ) (η : E) : Submodule K (Γ → K) where
  carrier := {f | ∀ x : Γ, qA K r η (fun y => f (x * y)) = fun _ => f x}
  zero_mem' := by intro x; rfl
  add_mem' := by
    intro f g hf hg x
    funext y
    exact congrArg₂ (· + ·) (congrFun (hf x) y) (congrFun (hg x) y)
  smul_mem' := by
    intro c f hf x
    funext y
    exact congrArg (c • ·) (congrFun (hf x) y)

/-- The two tests for an order-three stabilizing pair, in coordinates. -/
def Stabilizes (g : Γ →* Kˣ) (h : Γ) : Prop :=
  (∀ (f : Γ → K) (x : Γ), f (x * h) * (g x : K) = (g x : K) * f (h * x)) ∧
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : Nontrivial V)
    (T : V ≃ₗ[K] V) (a : Kˣ), ∀ v, T ((a : K) • v) = ((g h : K) ^ 2 * (a : K)) • T v

/-- The general formula, and a choice of η for which the numerical
step in Theorem 12.2.1 is valid. -/
theorem main :
    ∀ (k : Type) [Field k] (G : Type) [Group G] [Finite G],
      (∀ (E : Type) [Group E] (r : E →* G) (y : E),
        coinvariants k r y = fixed k (r y) ∧
        Module.finrank k (coinvariants k r y) * orderOf (r y) = Nat.card G) ∧
      (Nat.card G = 18 → ¬ IsMulCommutative G →
        ∀ (E S : Type) [Group E] [Finite E] [Group S] [Finite S]
          (r : E →* G) (η : S →* E) (g : S →* (G →* kˣ)),
          Nat.card r.ker ∣ 3 → Nat.card r.ker ≠ 3 →
          Function.Injective η → Function.Injective g →
          (Nat.card S = 2 ∨ Nat.card S = 3 ∨ Nat.card S = 4) →
          (∀ x : S, orderOf x = 3 → Stabilizes k (g x) (r (η x))) →
          ∃ x : S, orderOf x = 2 ∧ orderOf (η x) = 2 ∧ orderOf (r (η x)) = 2 ∧
            Function.Surjective (qA k r (η x)) ∧
            Module.finrank k (coinvariants k r (η x)) = 9) := by
  sorry

end OMA.S_mo_66327
