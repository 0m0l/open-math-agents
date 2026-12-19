import Mathlib

/-!
# Class of groups closed under "line supgroup"ing

Source: https://mathoverflow.net/questions/325858
Credit: @lwcfr

The question. Given a finitely generated group `H`, call `G` a "line supgroup" of `H` if
`H < G` (not necessarily normal), `G` is finitely generated, and for some set of generators of
`G` the Schreier coset graph of `G/H` is (i) finite, (ii) an infinite line, or (iii) a half-line.
Consider the groups `Γ` with a finite chain `{1} = G₀ < G₁ < ⋯ < Gₙ = Γ` in which each term is a
line supgroup of the previous one. Finite groups and polycyclic groups are in this class. The
asker asks: are there groups in this class which are not finite and polycyclic groups (or
extensions of such)?

Reading choices.
* The chain condition in the source reads "`G_{i+1}` is a line supgroup of `G_{i-1}`"; from the
  examples given (finite groups, polycyclic groups via `G_{i-1} ⊲ G_i` with cyclic quotient) it
  is meant step by step: `G_{i+1}` is a line supgroup of `G_i`. All `G_i` are subgroups of `Γ`.
* "A set of generators" is read as a finite generating set `S` of `G` (the graph is then locally
  finite, as the source's "line" and "half-line" require). The Schreier coset graph has vertex set
  `G ⧸ H` (left cosets `gH`, on which `G` acts on the left) and an edge between `x ≠ y` when
  `y = s • x` or `x = s • y` for some `s ∈ S`. Loops and multiple edges are dropped: they do not
  change whether the graph is finite, a line or a half-line.
* "An (infinite) line" is the graph on `ℤ` with `n ~ n + 1`; "a half-line" is the graph on `ℕ`
  with `n ~ n + 1`. "Finite" means finitely many vertices, i.e. `H` has finite index in `G`.
* "Finite and polycyclic groups (or extensions of such)": the groups obtained from finite groups
  and cyclic groups by finitely many extensions, i.e. the groups with a subnormal series
  `{1} = N₀ ⊲ N₁ ⊲ ⋯ ⊲ N_k = Γ` whose factors are each finite or cyclic (the polycyclic-by-finite,
  i.e. virtually polycyclic, groups). The question is read as: is there a group in the class
  that is not of this kind?
-/

namespace OMA.S_mo_325858

/-- The Schreier coset graph of `K ⧸ H` for a set `S ⊆ K`: vertices are left cosets, and two
distinct cosets are adjacent when one is the image of the other under some `s ∈ S`. -/
def schreierGraph {K : Type*} [Group K] (H : Subgroup K) (S : Set K) : SimpleGraph (K ⧸ H) :=
  SimpleGraph.fromRel fun x y => ∃ s ∈ S, y = s • x

/-- The infinite line: the graph on `ℤ` with `n ~ n + 1`. -/
def lineGraph : SimpleGraph ℤ := SimpleGraph.fromRel fun a b => b = a + 1

/-- The half-line: the graph on `ℕ` with `n ~ n + 1`. -/
def halfLineGraph : SimpleGraph ℕ := SimpleGraph.fromRel fun a b => b = a + 1

/-- For subgroups `H, K` of `Γ`, `K` is a "line supgroup" of `H`: `H < K`, both are finitely
generated, and for some finite generating set `S` of `K` the Schreier coset graph of
`K ⧸ H` is finite, an infinite line or a half-line. -/
def IsLineSupgroup {Γ : Type*} [Group Γ] (H K : Subgroup Γ) : Prop :=
  H < K ∧ Group.FG H ∧ Group.FG K ∧
    ∃ S : Set K, S.Finite ∧ Subgroup.closure S = ⊤ ∧
      (Finite (K ⧸ H.subgroupOf K) ∨
        Nonempty (schreierGraph (H.subgroupOf K) S ≃g lineGraph) ∨
        Nonempty (schreierGraph (H.subgroupOf K) S ≃g halfLineGraph))

/-- `Γ` is in the class: there is a finite chain `{1} = G₀ < G₁ < ⋯ < Gₙ = Γ` of subgroups of
`Γ` in which each `G_{i+1}` is a line supgroup of `G_i`. -/
def InLineClass (Γ : Type*) [Group Γ] : Prop :=
  ∃ n : ℕ, ∃ G : Fin (n + 1) → Subgroup Γ,
    G 0 = ⊥ ∧ G (Fin.last n) = ⊤ ∧ ∀ i : Fin n, IsLineSupgroup (G i.castSucc) (G i.succ)

/-- `Γ` is obtained from finite and cyclic groups by finitely many extensions: it has a subnormal
series `{1} = N₀ ⊲ N₁ ⊲ ⋯ ⊲ N_k = Γ` in which every factor `N_{i+1} / N_i` is finite or
cyclic. -/
def IsPolycyclicByFinite (Γ : Type*) [Group Γ] : Prop :=
  ∃ k : ℕ, ∃ N : Fin (k + 1) → Subgroup Γ,
    N 0 = ⊥ ∧ N (Fin.last k) = ⊤ ∧
    ∀ i : Fin k, N i.castSucc ≤ N i.succ ∧
      ((N i.castSucc).subgroupOf (N i.succ)).Normal ∧
      (Finite (N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) ∨
        ∃ g : N i.succ, ∀ x : N i.succ, ∃ m : ℤ,
          (QuotientGroup.mk (g ^ m) : N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) =
            QuotientGroup.mk x)

/-- There is a group in the class that is not obtained from finite and polycyclic groups by
extensions. -/
theorem main : ∃ (Γ : Type) (_ : Group Γ), InLineClass Γ ∧ ¬ IsPolycyclicByFinite Γ := by
  sorry

end OMA.S_mo_325858
