import Mathlib

/-!
# Directed galleries of the building of type $\widetilde{A}_{n}$

Source: https://mathoverflow.net/questions/331319
Credit: @bufoproover

Let p be prime and n positive, and let X be the reduced affine building of
GL_n over the p-adic numbers. Its vertices are homothety classes of full
lattices in the n-dimensional p-adic vector space. A full lattice is a
finitely generated submodule over the p-adic integers whose p-adic field
span is the whole vector space. Two lattices are homothetic if one is a
nonzero scalar multiple of the other. A chamber consists of the classes
of a strict chain L₀ ⊋ ⋯ ⊋ L_{n-1} ⊋ pL₀. An apartment is specified by
a basis of the p-adic vector space. Its vertices are the classes of the
lattices spanned over the p-adic integers by the basis vectors scaled
individually by integer powers of p.

An oriented chamber is an ordering (s₁, …, sₙ) of the vertices of a chamber.
It is directly linked to (t₁, …, tₙ) if tᵢ = s_{i+1} for 1 ≤ i ≤ n − 1.
In Lean the vertex positions start at zero. For a natural number m, a sequence
of oriented chambers indexed by 0, …, m is a directed gallery if, for every
1 ≤ i ≤ m − 1, its i-th chamber is directly linked to its (i+1)-st chamber
and the two ordered tuples are unequal. As in the source, no link condition
is imposed at i = 0.

The claim is that forgetting the order in a directed gallery gives a
non-stuttering minimal gallery and that all its chambers lie in one apartment.
In a non-stuttering gallery, each consecutive pair consists of distinct
chambers sharing a panel, meaning exactly n − 1 vertices. Minimality means
that the length m equals the chamber-graph distance between the endpoints.
Non-stuttering is part of the claim, not an extra hypothesis.
-/

namespace OMA.S_mo_331319

open scoped Pointwise

abbrev Lattice (p n : ℕ) [Fact (Nat.Prime p)] :=
  { L : Submodule (PadicInt p) (Fin n → Padic p) //
    L.FG ∧ Submodule.span (Padic p) (L : Set (Fin n → Padic p)) = ⊤ }

def Homothetic {p n : ℕ} [Fact (Nat.Prime p)] (L M : Lattice p n) : Prop :=
  ∃ a : Padic p, a ≠ 0 ∧
    a • (L.val : Set (Fin n → Padic p)) = (M.val : Set (Fin n → Padic p))

abbrev Vertex (p n : ℕ) [Fact (Nat.Prime p)] :=
  Quot (Homothetic (p := p) (n := n))

def vertexOf {p n : ℕ} [Fact (Nat.Prime p)] (L : Lattice p n) : Vertex p n :=
  Quot.mk (Homothetic (p := p) (n := n)) L

def IsChamber {p n : ℕ} [Fact (Nat.Prime p)] (C : Set (Vertex p n)) : Prop :=
  ∃ (hn : 0 < n) (L : Fin n → Lattice p n),
    StrictAnti (fun i => (L i).val) ∧
    ((p : Padic p) • ((L ⟨0, hn⟩).val : Set (Fin n → Padic p))) ⊂
      ((L (Fin.rev ⟨0, hn⟩)).val : Set (Fin n → Padic p)) ∧
    C = Set.range (fun i => vertexOf (L i))

abbrev Chamber (p n : ℕ) [Fact (Nat.Prime p)] :=
  { C : Set (Vertex p n) // IsChamber C }

abbrev OrientedChamber (p n : ℕ) [Fact (Nat.Prime p)] :=
  { s : Fin n → Vertex p n // IsChamber (Set.range s) }

def underlyingChamber {p n : ℕ} [Fact (Nat.Prime p)]
    (s : OrientedChamber p n) : Chamber p n :=
  ⟨Set.range s.val, s.property⟩

noncomputable def chamberGraph (p n : ℕ) [Fact (Nat.Prime p)] :
    SimpleGraph (Chamber p n) :=
  SimpleGraph.fromRel (fun A B : Chamber p n => (A.val ∩ B.val).ncard = n - 1)

def apartment {p n : ℕ} [Fact (Nat.Prime p)]
    (b : Module.Basis (Fin n) (Padic p) (Fin n → Padic p)) : Set (Vertex p n) :=
  { v | ∃ (k : Fin n → ℤ) (L : Lattice p n),
    vertexOf L = v ∧
      L.val = Submodule.span (PadicInt p)
        (Set.range (fun j : Fin n => (p : Padic p) ^ (k j) • b j)) }

theorem main :
    ∀ (p n m : ℕ) [Fact (Nat.Prime p)], 0 < n →
    ∀ g : Fin (m + 1) → OrientedChamber p n,
    (∀ i : Fin m, 0 < i.val →
      (∀ (j : Fin n) (hj : j.val + 1 < n),
        (g i.succ).val j = (g i.castSucc).val ⟨j.val + 1, hj⟩) ∧
      g i.castSucc ≠ g i.succ) →
    (∀ i : Fin m, (chamberGraph p n).Adj
      (underlyingChamber (g i.castSucc)) (underlyingChamber (g i.succ))) ∧
    (chamberGraph p n).dist
      (underlyingChamber (g 0)) (underlyingChamber (g (Fin.last m))) = m ∧
    ∃ b : Module.Basis (Fin n) (Padic p) (Fin n → Padic p),
      ∀ i : Fin (m + 1), (underlyingChamber (g i)).val ⊆ apartment b := by
  sorry

end OMA.S_mo_331319
