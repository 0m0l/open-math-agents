import Mathlib

/-!
# Unbounded barriers for the disjoint box partition number

Source: https://doi.org/10.5281/zenodo.25002513 (Yuriy Aronov, MDF-002-C, version 1.1).
Full question by the author: https://lefttosolve.com/p/mdf-002-c-rank-barriers-binary-tensors

For each positive integer K, do there exist two binary n × n × n tables of the same
disjoint box partition number, connected by cube switches, such that every switch path
between them passes through a table whose number is at least K larger?

Tables are their supports in ℕ³, restricted by Inside to coordinates 0,...,n-1.
An r-box partition is an indexed family of r nonempty Cartesian products, pairwise
disjoint with union the support. Thus the empty table has rank 0. For a finite table
a partition always exists (take singletons). The sides of a box are arbitrary subsets.

The first two coordinate pairs are put in increasing order. The order of the third
pair selects which of the two parity classes is occupied before the move. Every chosen
coordinate occurs among the four occupied cells, so switches keep tables inside [n]³.
ReflTransGen means a finite sequence of zero or more moves. As K is positive and the
endpoints have equal rank, the starting rank is below the threshold. Thus forbidding
a path all of whose moves land below the threshold says exactly that the minimum of
the path maxima, minus the common endpoint rank, is at least K.

Credit: @EugeneDraitsev
-/

namespace OMA.S_mdf_002_c_rank_barriers_binary_tensors

abbrev Cell := ℕ × ℕ × ℕ
abbrev Table := Set Cell

def Inside (n : ℕ) (S : Table) : Prop :=
  ∀ p ∈ S, p.1 < n ∧ p.2.1 < n ∧ p.2.2 < n

def IsBox (B : Table) : Prop :=
  B.Nonempty ∧ ∃ X Y Z : Set ℕ, B = X ×ˢ (Y ×ˢ Z)

def Partition (S : Table) (r : ℕ) : Prop :=
  ∃ P : Fin r → Table, (∀ i, IsBox (P i)) ∧
    Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = S

noncomputable def boxRank (S : Table) : ℕ := sInf {r | Partition S r}

def parity (a b c d z w : ℕ) : Table :=
  {(a,c,z), (a,d,w), (b,c,w), (b,d,z)}

def Switch (S T : Table) : Prop :=
  ∃ a b c d z w : ℕ, a < b ∧ c < d ∧ z ≠ w ∧
    parity a b c d z w ⊆ S ∧ Disjoint S (parity a b c d w z) ∧
    T = (S \ parity a b c d z w) ∪ parity a b c d w z

theorem main : ∀ K : ℕ, 0 < K → ∃ n : ℕ, 2 ≤ n ∧ ∃ S T : Table,
    Inside n S ∧ Inside n T ∧ boxRank S = boxRank T ∧
    Relation.ReflTransGen Switch S T ∧
    ¬ Relation.ReflTransGen (fun U V => Switch U V ∧ boxRank V < boxRank S + K) S T := by
  sorry

end OMA.S_mdf_002_c_rank_barriers_binary_tensors
