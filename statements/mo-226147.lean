import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Monotone.Basic

/-!
Source: https://mathoverflow.net/questions/226147
Credit: @Kay0k1

Equivariant flow categories in the thin discrete case. X is the preorder
of objects with an arrow for reachability; G acts by order automorphisms.
The action category has arrows x to y labelled by g with g x ≤ y.
Its nerve is compared to the homogeneous Borel model EG times_G N(X).

For every ordinal of vertices I (take Fin (n+1)), a Borel representative
is an arbitrary tuple of group elements and a chain in X. We use the
right action (u,x).g = (u g,g inverse x). The comparison is onto, has
precisely these orbits as fibers, and commutes with every simplicial
operator. This identifies the simplicial sets before realization.
It does not model nontrivial trajectory spaces or establish a Morse
reconstruction theorem for manifolds with continuous group actions.
-/

namespace OMA.S_mo_226147

variable (G X I : Type) [Group G] [Preorder X] [MulAction G X] [LinearOrder I]

structure Bar where
  u : I → G
  x : I → X
  chain : Monotone x

structure Nerve where
  y : I → X
  g : I → I → G
  ident : ∀ i, g i i = 1
  comp : ∀ i j k, i ≤ j → j ≤ k → g j k * g i j = g i k
  arrow : ∀ i j, i ≤ j → g i j • y i ≤ y j
  back : ∀ i j, j < i → g i j = (g j i)⁻¹

variable {G X I}

def Presents (b : Bar G X I) (a : Nerve G X I) : Prop :=
  (∀ i, a.y i = b.u i • b.x i) ∧
  ∀ i j, i ≤ j → a.g i j = b.u j * (b.u i)⁻¹

def Orbit (b c : Bar G X I) : Prop :=
  ∃ t : G, (∀ i, c.u i = b.u i * t) ∧ ∀ i, c.x i = t⁻¹ • b.x i

def pullBar {J : Type} [LinearOrder J] (b : Bar G X I) (f : J → I) (h : Monotone f) :
    Bar G X J := ⟨b.u ∘ f, b.x ∘ f, b.chain.comp h⟩

def pullNerve {J : Type} [LinearOrder J] (a : Nerve G X I) (f : J → I) (h : Monotone f) :
    Nerve G X J :=
  ⟨a.y ∘ f, fun i j => a.g (f i) (f j), fun i => a.ident _,
    fun _ _ _ e d => a.comp _ _ _ (h e) (h d), fun _ _ e => a.arrow _ _ (h e),
    fun i j e => by
      rcases (h e.le).eq_or_lt with d | d
      · rw [d,a.ident,inv_one]
      · exact a.back _ _ d⟩

theorem main :
    ∀ (G X : Type) [Group G] [Preorder X] [MulAction G X],
    (∀ g : G, Monotone (fun x : X => g • x)) →
    ∀ (I : Type) [LinearOrder I] (o : I), (∀ i, o ≤ i) →
    (∀ b : Bar G X I, ∃ a : Nerve G X I, Presents b a) ∧
    (∀ a : Nerve G X I, ∃ b : Bar G X I, Presents b a) ∧
    (∀ (a : Nerve G X I) (b c : Bar G X I), Presents b a →
      (Presents c a ↔ Orbit b c)) ∧
    ∀ (a : Nerve G X I) (b : Bar G X I), Presents b a →
      ∀ (J : Type) [LinearOrder J] (f : J → I) (h : Monotone f),
        Presents (pullBar b f h) (pullNerve a f h) := by
  sorry

end OMA.S_mo_226147
