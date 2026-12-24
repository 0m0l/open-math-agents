import Mathlib

/-!
# 4-to-3 face coloring correspondence for plane trivalent graphs

Source: https://arxiv.org/abs/2412.18558, Theorem (label `theorem:4-to-3-face-coloring`)
(Scott Baldridge and Ben McCarty, "A new way to prove configuration reducibility using gauge theory")

Claim: Let `Γ` be a plane graph of a connected trivalent planar graph `G(V, E)`. Then
`#{4-face colorings of Γ} = 4 · ∑_{α ∈ {0,1}^{|E|}} #{3-face colorings of Γ_α}`.
In particular, every 4-face coloring of `Γ` corresponds in a 4-to-1 way to a 3-face coloring of
some state graph `Γ_α` of `Γ`.

Conventions:
- A finite trivalent ribbon graph `Γ` is modeled combinatorially as a rotation system on finite
  types of vertices `V` (nonempty) and edges `E`, via a bijection `rot : V × Fin 3 ≃ E × Bool`
  listing the three incident half-edges at each vertex in cyclic order. Here `(e, false)` and
  `(e, true)` are the two half-edges of edge `e`.
- Each half-edge `h` has two sides (`false` = left, `true` = right when looking out from its
  vertex). Corners around a vertex pair `(h, false)` with `(next h, true)` and `(h, true)` with
  `(prev h, false)`.
- For a state `α : E → Bool`, `α e = true` inserts a half-twist into the ribbon of edge `e`
  (pairing `((e, false), s)` with `((e, true), s)`), while `α e = false` leaves it untwisted
  (pairing `((e, false), s)` with `((e, true), !s)`).
- Faces `Face rot α` are equivalence classes of flags `(E × Bool) × Bool` under corner and ribbon
  pairings. A proper `n`-face coloring assigns `Fin n` to faces so that the two sides of every
  edge receive distinct colors.
- Connectedness is connectedness of the underlying vertex-edge graph. Planarity (genus zero) of
  the untwisted ribbon graph `Γ_0` is encoded by Euler's formula `|V| + |F(Γ_0)| = |E| + 2`.
- Cardinalities are expressed using `Nat.card`. The theorem states both the exact counting
  identity and the existence of a 4-to-1 map from 4-face colorings of `Γ` to the disjoint union
  of 3-face colorings over all state graphs `Γ_α`.

Not stated here: filtered `n`-color homology, the Penrose polynomial, configuration reducibility,
Birkhoff diamond results, and gluing theorems from the paper.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2412_18558

/-- The vertex to which a half-edge is attached. -/
def src {V E : Type} (rot : V × Fin 3 ≃ E × Bool) (h : E × Bool) : V :=
  (rot.symm h).1

/-- The next half-edge in cyclic order around the same vertex. -/
def next {V E : Type} (rot : V × Fin 3 ≃ E × Bool) (h : E × Bool) : E × Bool :=
  rot ((rot.symm h).1, (rot.symm h).2 + 1)

/-- The previous half-edge in cyclic order around the same vertex. -/
def prev {V E : Type} (rot : V × Fin 3 ≃ E × Bool) (h : E × Bool) : E × Bool :=
  rot ((rot.symm h).1, (rot.symm h).2 - 1)

/-- Corner pairing on flags `(half-edge, side)` (`false` = left, `true` = right). -/
def corner {V E : Type} (rot : V × Fin 3 ≃ E × Bool) (x : (E × Bool) × Bool) :
    (E × Bool) × Bool :=
  if x.2 then (prev rot x.1, false) else (next rot x.1, true)

/-- Ribbon-edge pairing for state `α : E → Bool` (`true` = half-twist on edge `e`). -/
def edgeStep {E : Type} (α : E → Bool) (x : (E × Bool) × Bool) : (E × Bool) × Bool :=
  ((x.1.1, !x.1.2), if α x.1.1 then x.2 else !x.2)

/-- Generating relation for face boundary components of the state graph `Γ_α`. -/
def faceRel {V E : Type} (rot : V × Fin 3 ≃ E × Bool) (α : E → Bool)
    (x y : (E × Bool) × Bool) : Prop :=
  y = corner rot x ∨ y = edgeStep α x

/-- The type of faces (boundary circles) of the state graph `Γ_α`. -/
def Face {V E : Type} (rot : V × Fin 3 ≃ E × Bool) (α : E → Bool) : Type :=
  Quot (faceRel rot α)

/-- A proper `n`-face coloring of the state graph `Γ_α`. -/
def FaceColor {V E : Type} (rot : V × Fin 3 ≃ E × Bool) (α : E → Bool) (n : ℕ) : Type :=
  { c : Face rot α → Fin n //
    ∀ e : E, c (Quot.mk _ ((e, false), false)) ≠ c (Quot.mk _ ((e, false), true)) }

/-- Vertex adjacency in the underlying graph. -/
def Adj {V E : Type} (rot : V × Fin 3 ≃ E × Bool) (u v : V) : Prop :=
  ∃ e : E,
    (src rot (e, false) = u ∧ src rot (e, true) = v) ∨
    (src rot (e, false) = v ∧ src rot (e, true) = u)

/-- Connectedness of the underlying graph. -/
def IsConnected {V E : Type} (rot : V × Fin 3 ≃ E × Bool) : Prop :=
  ∀ u v : V, Relation.ReflTransGen (Adj rot) u v

/-- Planarity (genus zero) of the untwisted ribbon graph via Euler's formula. -/
def IsPlanar {V E : Type} [Fintype V] [Fintype E] (rot : V × Fin 3 ≃ E × Bool) : Prop :=
  Fintype.card V + Nat.card (Face rot (fun _ => false)) = Fintype.card E + 2

/-- For every connected plane trivalent ribbon graph `rot`, the number of proper 4-face colorings
of the untwisted graph equals 4 times the sum over all states `α : E → Bool` of the number of
proper 3-face colorings of the state graph `Γ_α`, and there is a 4-to-1 map realizing this
correspondence. -/
theorem main :
    ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [Nonempty V]
      (rot : V × Fin 3 ≃ E × Bool), IsConnected rot → IsPlanar rot →
      Nat.card (FaceColor rot (fun _ => false) 4) =
        4 * ∑ α : E → Bool, Nat.card (FaceColor rot α 3) ∧
      ∃ π : FaceColor rot (fun _ => false) 4 → (Σ α : E → Bool, FaceColor rot α 3),
        ∀ p, Nat.card { c : FaceColor rot (fun _ => false) 4 // π c = p } = 4 := by
  sorry

end OMA.S_arxiv_2412_18558
