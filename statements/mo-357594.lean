import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_357594

/-!
# Attacking a network at minimum cost (`mo-357594`)

Formalizes the expander-based minimum-cost vertex-attack lower bound and discrete Cheeger
inequality answering MathOverflow 357594, together with both a positive 3-regular Ramanujan
witness (`K₄`) and an explicit infinite family of connected 3-regular graphs demonstrating that
without an expansion hypothesis, `o(|V|)`-cost attacks can fragment the graph into `o(|V|)`-sized
components (refuting an unconditional `1/4` lower bound for arbitrary connected 3-regular kernels).
-/

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Cardinality of a vertex subset `P : Fin n → Bool`. -/
def countVerts {n : Nat} (P : Fin n → Bool) : Nat :=
  ((List.finRange n).filter P).length

/-- Degree of a vertex `u` in `G`. -/
def deg {n : Nat} (G : FinGraph n) (u : Fin n) : Nat :=
  countVerts (fun v => G.adj u v)

/-- Maximum degree upper bound `Δ(G) ≤ d`. -/
def MaxDeg {n : Nat} (G : FinGraph n) (d : Nat) : Prop :=
  ∀ u : Fin n, deg G u ≤ d

/-- `d`-regularity of `G`. -/
def IsRegular {n : Nat} (G : FinGraph n) (d : Nat) : Prop :=
  ∀ u : Fin n, deg G u = d

/-- Size of the edge boundary `|∂_E(A)| = |{{u, v} ∈ E : u ∈ A, v ∉ A}|`. -/
def edgeBoundary {n : Nat} (G : FinGraph n) (A : Fin n → Bool) : Nat :=
  ((List.finRange n).map (fun u =>
    if A u then countVerts (fun v => !A v && G.adj u v) else 0)).sum

/-- Edge expansion (Cheeger constant) lower bound `h(G) ≥ p / q`:
for every `A ⊆ V` with `2 |A| ≤ n`, `p · |A| ≤ q · |∂_E(A)|`. -/
def HasEdgeExpansion {n : Nat} (G : FinGraph n) (p q : Nat) : Prop :=
  ∀ A : Fin n → Bool, 2 * countVerts A ≤ n → p * countVerts A ≤ q * edgeBoundary G A

/-- Reachability in the induced subgraph `G[V \ S]` (after disabling vertices in `S`). -/
inductive ReachableIn {n : Nat} (G : FinGraph n) (S : Fin n → Bool) : Fin n → Fin n → Prop where
  | refl (u : Fin n) (hu : S u = false) : ReachableIn G S u u
  | step {u v w : Fin n} (huv : ReachableIn G S u v) (hw : S w = false)
      (hadj : G.adj v w = true) : ReachableIn G S u w

/-- Connectedness of `G` (reachability with empty disabled set). -/
def IsConnected {n : Nat} (G : FinGraph n) : Prop :=
  ∀ u v : Fin n, ReachableIn G (fun _ => false) u v

/-- Computable `k`-step reachability in `G[V \ S]`. -/
def reachK {n : Nat} (G : FinGraph n) (S : Fin n → Bool) : Nat → Fin n → Fin n → Bool
  | 0, u, v => !S u && (u == v)
  | k + 1, u, v =>
    reachK G S k u v ||
    (!S v && (List.finRange n).any (fun w => reachK G S k u w && G.adj w v))

/-- The connected component of `u` in `G[V \ S]` (every simple path has length `< n`). -/
def compOf {n : Nat} (G : FinGraph n) (S : Fin n → Bool) (u : Fin n) : Fin n → Bool :=
  reachK G S n u

/-- Every connected component of the surviving subgraph `G[V \ S]` has size at most `m`. -/
def AllComponentsLe {n : Nat} (G : FinGraph n) (S : Fin n → Bool) (m : Nat) : Prop :=
  ∀ u : Fin n, S u = false → countVerts (compOf G S u) ≤ m

/-- Sum of an integer-valued vector over `Fin n`. -/
def sumInt {n : Nat} (f : Fin n → Int) : Int :=
  ((List.finRange n).map f).sum

/-- Squared Euclidean norm `⟨x, x⟩` of `x : Fin n → Int`. -/
def quadNorm {n : Nat} (x : Fin n → Int) : Int :=
  sumInt (fun u => x u * x u)

/-- Adjacency quadratic form `⟨x, A_G x⟩ = ∑_{u, v} A_{u,v} x_u x_v`. -/
def adjQuad {n : Nat} (G : FinGraph n) (x : Fin n → Int) : Int :=
  sumInt (fun u => sumInt (fun v => if G.adj u v then x u * x v else 0))

/-- Spectral expansion bound `λ(G) ≤ lamN / lamD` on vectors orthogonal to the constant vector:
for every `x : Fin n → Int` with `∑ x_v = 0`, `lamD · ⟨x, A_G x⟩ ≤ lamN · ⟨x, x⟩`. -/
def HasSpectralBound {n : Nat} (G : FinGraph n) (lamN lamD : Int) : Prop :=
  0 < lamD ∧
  ∀ x : Fin n → Int, sumInt x = 0 → lamD * adjQuad G x ≤ lamN * quadNorm x

/-- Main theorem for `mo-357594` (*Attacking a network at minimum cost*):
1. **Expander minimum-cost attack bound**: In any finite simple graph `G` of maximum degree `≤ d`
   and edge expansion `h(G) ≥ p / q`, any attack `S` leaving all connected components of `G[V \ S]`
   of size `≤ m` satisfies `p · n ≤ (2 · q · d + p) · |S| + p · m`.
2. **Discrete Cheeger inequality and spectral attack bound**: In any `d`-regular graph `G` with
   nontrivial spectral bound `λ ≤ lamN / lamD` (`lamN ≤ lamD · d`):
   - `G` has edge expansion `h(G) ≥ (lamD · d - lamN) / (2 · lamD)` (i.e. `h(G) ≥ (d - λ)/2`);
   - every attack `S` leaving all surviving components of size `≤ m` satisfies
     `(lamD · d - lamN) · (n - |S| - m) ≤ 4 · lamD · d · |S|`
     (matching `|S| ≥ ((1/4) - λ/(4d)) · (n - |S| - m)` for `d`-regular Ramanujan graphs).
3. **Positive 3-regular Ramanujan witness**: There exists a connected 3-regular graph `G` on
   `4` vertices (`K₄`) with `HasSpectralBound G (-1) 1` and `HasEdgeExpansion G 2 1`.
4. **Negative witness family (necessity of expansion for connected 3-regular kernels)**:
   For every `r ≥ 2`, there exists a connected 3-regular simple graph `G` on `n = 4 r²` vertices
   and an attack `S` disabling only `|S| = r = n / (4r)` vertices (`4 · r · |S| = n`) whose
   surviving connected components all have size `≤ 4r = n / r`. -/
theorem main :
    (∀ {n d p q m : Nat} (G : FinGraph n) (S : Fin n → Bool),
      MaxDeg G d →
      HasEdgeExpansion G p q →
      AllComponentsLe G S m →
      p * n ≤ (2 * q * d + p) * countVerts S + p * m)
    ∧
    (∀ {n d m : Nat} {lamN lamD : Int} (G : FinGraph n) (S : Fin n → Bool),
      IsRegular G d →
      HasSpectralBound G lamN lamD →
      lamN ≤ lamD * (d : Int) →
      AllComponentsLe G S m →
      HasEdgeExpansion G (lamD * (d : Int) - lamN).toNat (2 * lamD.toNat) ∧
      (lamD * (d : Int) - lamN) * ((n : Int) - (countVerts S : Int) - (m : Int)) ≤
        4 * lamD * (d : Int) * (countVerts S : Int))
    ∧
    (∃ G : FinGraph 4,
      IsConnected G ∧ IsRegular G 3 ∧ HasSpectralBound G (-1) 1 ∧ HasEdgeExpansion G 2 1)
    ∧
    (∀ r : Nat, 2 ≤ r →
      ∃ (n : Nat) (G : FinGraph n) (S : Fin n → Bool),
        n = 4 * r * r ∧
        IsConnected G ∧
        IsRegular G 3 ∧
        4 * r * countVerts S = n ∧
        AllComponentsLe G S (4 * r)) := by
  sorry

end OMA.S_mo_357594
