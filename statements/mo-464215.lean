import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 464215: Proof of McKay correspondence without classifications

For a nontrivial finite subgroup `G ⊂ SU(2)` with faithful defining representation `V = ℂ²`,
the extended McKay quiver `Q̃(G)` has vertices indexed by the irreducible representations
`V_0, V_1, ..., V_r` of `G` (with `V_0 = 1` trivial, `d_i = dim V_i > 0`, `d_0 = 1`), and
adjacency matrix `a_{ij} = dim Hom_G(V_i, V ⊗ V_j)` satisfying:
- symmetry `a_{ij} = a_{ji}` (since `V ≅ V*` for `G ⊂ SU(2)`),
- no self-loops `a_{ii} = 0` (since `-I ∈ Z(G)` acts by `-1` on `V` when `|G|` is even, and
  `V = L ⊕ L*` with nontrivial `L` when `|G|` is odd),
- dimension eigenvector equation `∑_j a_{ij} d_j = 2 d_i` (from `dim(V ⊗ V_j) = 2 d_j`),
- connectedness of `Q̃(G)` (from faithfulness of `V` via Burnside-Brauer).

Deleting the trivial representation `V_0` gives the McKay quiver `Q(G)` on nontrivial irreps
`{V_1, ..., V_r}`. Without using the classification of Dynkin quivers or the classification of
finite subgroups of `SU(2)`, we prove:
1. The extended Tits quadratic form `2 q_{Q̃}(x) = 2 ∑ x_i² - ∑ a_{ij} x_i x_j` is positive
   semidefinite on `ℤ^{r+1}` with 1-dimensional radical spanned by the dimension vector `d`
   (in particular `Q̃(G)` is never positive definite, so deleting `V_0` is essential).
2. The restricted McKay quiver `Q(G)` on nontrivial irreps is a Dynkin quiver:
   - its Tits quadratic form is strictly positive definite on `ℤ^r`;
   - `Q(G)` is connected;
   - `Q(G)` is simply-laced (`a_{ij} ≤ 1`, `a_{ii} = 0`), acyclic (a tree), has maximum
     degree `≤ 3`, and has at most one branch vertex (no simple path between two vertices
     of degree `≥ 3`).
3. Concrete non-degenerate witnesses realizing `C_3 ⊂ SU(2)` (type `A_2`), `Q_8 ⊂ SU(2)`
   (type `D_4`, showing degree 3 is sharp), and `2T = SL_2(𝔽_3) ⊂ SU(2)` (type `E_6`,
   order `∑ d_i² = 24`).
-/

namespace OMA.S_mo_464215

/-- Finite sum of natural numbers indexed by `Fin n`. -/
def finSumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSumNat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Finite sum of integers indexed by `Fin n`. -/
def finSumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Reachability in a graph with nonnegative integer adjacency matrix `adj`. -/
inductive Reachable {n : Nat} (adj : Fin n → Fin n → Nat) : Fin n → Fin n → Prop where
  | refl (i : Fin n) : Reachable adj i i
  | step {i j k : Fin n} : 0 < adj i j → Reachable adj j k → Reachable adj i k

/-- Connectedness of a graph with adjacency matrix `adj`. -/
def IsConnected {n : Nat} (adj : Fin n → Fin n → Nat) : Prop :=
  ∀ i j : Fin n, Reachable adj i j

/-- Extended McKay quiver datum of a nontrivial finite subgroup `G ⊂ SU(2)` with `r`
    nontrivial irreducible representations (vertex `0` is the trivial representation). -/
structure McKayDatum (r : Nat) where
  dim : Fin (r + 1) → Nat
  adj : Fin (r + 1) → Fin (r + 1) → Nat
  dim_zero : dim ⟨0, Nat.zero_lt_succ r⟩ = 1
  dim_pos : ∀ i, 0 < dim i
  adj_symm : ∀ i j, adj i j = adj j i
  adj_diag : ∀ i, adj i i = 0
  dim_eigen : ∀ i, finSumNat (r + 1) (fun j => adj i j * dim j) = 2 * dim i
  connected : IsConnected adj

/-- Restricted adjacency matrix on the `r` nontrivial irreducible representations
    (deleting the trivial representation `0`). -/
def restrAdj {r : Nat} (adj : Fin (r + 1) → Fin (r + 1) → Nat) : Fin r → Fin r → Nat :=
  fun i j => adj i.succ j.succ

/-- Twice the Tits quadratic form `2 q(x) = 2 ∑_i x_i² - ∑_{i,j} adj(i, j) x_i x_j`. -/
def twoTits {n : Nat} (adj : Fin n → Fin n → Nat) (x : Fin n → Int) : Int :=
  finSumInt n (fun i => 2 * (x i * x i)) -
  finSumInt n (fun i => finSumInt n (fun j => (adj i j : Int) * x i * x j))

/-- Strict positive definiteness of the Tits quadratic form on `ℤ^n`. -/
def IsPosDef {n : Nat} (adj : Fin n → Fin n → Nat) : Prop :=
  ∀ x : Fin n → Int, (∃ i, x i ≠ 0) → 0 < twoTits adj x

/-- Simply-lacedness: no self-loops and no multiple edges (`adj i j ≤ 1`). -/
def IsSimplyLaced {n : Nat} (adj : Fin n → Fin n → Nat) : Prop :=
  (∀ i, adj i i = 0) ∧ (∀ i j, adj i j ≤ 1)

/-- Existence of a simple cycle of length `k ≥ 3`. -/
def HasSimpleCycle {n : Nat} (adj : Fin n → Fin n → Nat) (k : Nat) : Prop :=
  ∃ (hk : 3 ≤ k) (v : Fin k → Fin n),
    (∀ a b, v a = v b → a = b) ∧
    (∀ m : Fin k, 0 < adj (v m) (v ⟨(m.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hk)⟩))

/-- Existence of a vertex with at least 4 distinct neighbors. -/
def HasDegreeGeFour {n : Nat} (adj : Fin n → Fin n → Nat) : Prop :=
  ∃ (u : Fin n) (nb : Fin 4 → Fin n),
    (∀ a b, nb a = nb b → a = b) ∧
    (∀ a, 0 < adj u (nb a))

/-- Existence of a simple path of `k ≥ 2` vertices whose endpoints each have at least
    two additional distinct neighbors outside the path (two distinct branch vertices). -/
def HasTwoBranchPath {n : Nat} (adj : Fin n → Fin n → Nat) (k : Nat) : Prop :=
  ∃ (hk : 2 ≤ k) (p : Fin k → Fin n) (a b c d : Fin n),
    (∀ i j, p i = p j → i = j) ∧
    (∀ m (hm : m + 1 < k), 0 < adj (p ⟨m, Nat.lt_trans (Nat.lt_succ_self m) hm⟩) (p ⟨m + 1, hm⟩)) ∧
    (∀ i, p i ≠ a ∧ p i ≠ b ∧ p i ≠ c ∧ p i ≠ d) ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    0 < adj (p ⟨0, Nat.lt_of_lt_of_le (by decide) hk⟩) a ∧
    0 < adj (p ⟨0, Nat.lt_of_lt_of_le (by decide) hk⟩) b ∧
    0 < adj (p ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hk) (by decide)⟩) c ∧
    0 < adj (p ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hk) (by decide)⟩) d

/-- Classification-free McKay correspondence: for every extended McKay datum `M`,
    1. The extended Tits form is positive semidefinite with radical spanned by `M.dim`,
       and is never strictly positive definite.
    2. Deleting the trivial irrep yields a connected, simply-laced, acyclic Dynkin quiver
       with strictly positive definite Tits form, maximum degree `≤ 3`, and at most one
       branch vertex.
    3. Non-degenerate witnesses exist for `C_3` (`A_2`), `Q_8` (`D_4`, sharp degree 3),
       and `2T` (`E_6`, order 24). -/
theorem main :
    (∀ (r : Nat) (M : McKayDatum r),
      (∀ x : Fin (r + 1) → Int, 0 ≤ twoTits M.adj x) ∧
      (∀ x : Fin (r + 1) → Int,
        twoTits M.adj x = 0 ↔ ∀ i j, x i * (M.dim j : Int) = x j * (M.dim i : Int)) ∧
      ¬ IsPosDef M.adj ∧
      IsPosDef (restrAdj M.adj) ∧
      IsConnected (restrAdj M.adj) ∧
      IsSimplyLaced (restrAdj M.adj) ∧
      (∀ k, 3 ≤ k → ¬ HasSimpleCycle (restrAdj M.adj) k) ∧
      ¬ HasDegreeGeFour (restrAdj M.adj) ∧
      (∀ k, 2 ≤ k → ¬ HasTwoBranchPath (restrAdj M.adj) k)) ∧
    (∃ M : McKayDatum 2,
      (∀ i, M.dim i = 1) ∧
      restrAdj M.adj ⟨0, by decide⟩ ⟨1, by decide⟩ = 1) ∧
    (∃ M : McKayDatum 4,
      M.dim ⟨4, by decide⟩ = 2 ∧
      ∃ (u : Fin 4) (nb : Fin 3 → Fin 4),
        (∀ a b, nb a = nb b → a = b) ∧
        (∀ a, restrAdj M.adj u (nb a) = 1)) ∧
    (∃ M : McKayDatum 6,
      M.dim ⟨6, by decide⟩ = 3 ∧
      finSumNat 7 (fun i => M.dim i * M.dim i) = 24) := by
  sorry

end OMA.S_mo_464215
