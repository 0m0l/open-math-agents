import OMAStatements.S_bicyclic_graph_maximal_energy
import Mathlib

/-!
The graph `P_n^{6,6}` has the largest energy among connected bicyclic graphs, for `n = 14` and `n >= 16`.

Everything is a pointwise statement about `W G K x = det (x + i A)`, `x > 0`, for the adjacency matrix `A` of `G` on `K`.
1. `Bic.Ana`: a pointwise inequality for `|W|^2`, possibly after multiplying by one of four explicit rational weights,
   gives the inequality for the energies.
2. `Bic.Hom`, `Bic.Grow`: a connected graph with `n + 1` edges is a figure-eight, a dumbbell or a theta graph with trees.
3. `Bic.BicVal`, `Bic.Core`: closed forms of `W` for these cores, and what is left after deleting a vertex.
4. `Bic.BicLeaf`: attaching trees keeps `W` below comparators that satisfy the recursion of paths.
5. `Bic.BicEven`, `Bic.BicOdd`, `Bic.BicTh`: the comparators are below the value of `P_n^{6,6}`.
-/

section

/-! Definitions and interface Props for the proof that `P_n^{6,6}` has maximal energy among bicyclic graphs.
Everything is pointwise in a real number `x > 0`; there are no polynomials and no matching numbers. -/

namespace Bic
open Finset

/-! ## The statement's definitions (verbatim) -/
noncomputable def energy {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact ((G.adjMatrix ℝ).charpoly.roots.map fun x => |x|).sum

def rel (n : ℕ) (i j : Fin n) : Prop :=
  (i.val < 6 ∧ j.val = (i.val + 1) % 6) ∨
  (6 ≤ i.val ∧ i.val < 12 ∧ j.val = (i.val - 6 + 1) % 6 + 6) ∨
  (12 ≤ i.val ∧ j.val = i.val + 1) ∨ (i.val = 0 ∧ j.val = 12) ∨ (i.val = 6 ∧ j.val = n - 1)

def P (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.fromRel (rel n)

/-! ## Path values, the determinant W, peeling -/

/-- `S x (m+2)` is the matching polynomial of the path with `m` vertices at `x`. -/
def S (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | (j + 2) => x * S x (j + 1) + S x j

/-- `W G K x = det (x + i A)` for the adjacency matrix `A` of the subgraph induced on `K`; it is `phi(G[K], ix) / i^|K|`. -/
noncomputable def W {V : Type} [DecidableEq V] (G : SimpleGraph V) (K : Finset V) (x : ℝ) : ℂ := by
  classical
  exact Matrix.det (Matrix.of fun i j : K => if i = j then (x : ℂ) else if G.Adj i j then Complex.I else 0)

/-- `Peel G K T`: `T` arises from `K` by adding vertices one at a time, each with at most one neighbour so far. -/
inductive Peel {V : Type} [DecidableEq V] (G : SimpleGraph V) (K : Finset V) : Finset V → Prop
  | base : Peel G K K
  | add {T : Finset V} (w : V) : Peel G K T → w ∉ T → (∀ a ∈ T, ∀ b ∈ T, G.Adj w a → G.Adj w b → a = b) →
      Peel G K (insert w T)

/-! ## Model cores: branch vertices `B`, chains `i : ι` with `k i` interior vertices from `s i` to `t i` -/

def chainRel {B ι : Type} (k : ι → ℕ) (s t : ι → B) : (B ⊕ Σ i, Fin (k i)) → (B ⊕ Σ i, Fin (k i)) → Prop
  | .inl a, .inl b => ∃ i, k i = 0 ∧ s i = a ∧ t i = b
  | .inl a, .inr p => (s p.1 = a ∧ p.2.val = 0) ∨ (t p.1 = a ∧ p.2.val + 1 = k p.1)
  | .inr p, .inr q => p.1 = q.1 ∧ q.2.val = p.2.val + 1
  | .inr _, .inl _ => False

def Chain {B ι : Type} (k : ι → ℕ) (s t : ι → B) : SimpleGraph (B ⊕ Σ i, Fin (k i)) := SimpleGraph.fromRel (chainRel k s t)

/-- cycle of length `l`, one branch vertex -/
abbrev cyc1 (l : ℕ) := Chain (B := Fin 1) (ι := Fin 1) (fun _ => l - 1) (fun _ => 0) (fun _ => 0)
/-- cycle of length `a + b`, two branch vertices -/
abbrev cyc2 (a b : ℕ) := Chain (B := Fin 2) (ι := Fin 2) ![a - 1, b - 1] (fun _ => 0) (fun _ => 1)
/-- two cycles of lengths `r`, `s` sharing one vertex -/
abbrev fig8 (r s : ℕ) := Chain (B := Fin 1) (ι := Fin 2) ![r - 1, s - 1] (fun _ => 0) (fun _ => 0)
/-- cycles of lengths `r`, `s` joined by a path of length `d` -/
abbrev dumb (r s d : ℕ) := Chain (B := Fin 2) (ι := Fin 3) ![r - 1, s - 1, d - 1] ![0, 1, 0] ![0, 1, 1]
/-- three paths of lengths `a`, `b`, `c` between two vertices -/
abbrev theta (a b c : ℕ) := Chain (B := Fin 2) (ι := Fin 3) ![a - 1, b - 1, c - 1] (fun _ => 0) (fun _ => 1)

/-- vertex set of an embedded model -/
abbrev rng {U V : Type} [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V} (φ : H ↪g G) : Finset V := univ.map φ.toEmbedding

/-! ## Abstract cores in a graph -/

/-- `om r = - i^(-r)`, half the contribution of a cycle of length `r` -/
noncomputable def om (r : ℕ) : ℂ := -(-Complex.I) ^ r
noncomputable def zc (x : ℝ) (r : ℕ) : ℂ := (S x r : ℂ) + 2 * om r

section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

/-- `C` induces a cycle of length `l` -/
def IsCyc (C : Finset V) (l : ℕ) : Prop :=
  3 ≤ l ∧ C.card = l ∧ (∀ x : ℝ, 0 < x → W G C x = S x (l + 2) + zc x l) ∧ ∀ z ∈ C, Peel G ∅ (C.erase z)

/-- closed form for a dumbbell or figure-eight, `N` = number of vertices + 2 -/
noncomputable def twoW (r s N : ℕ) (x : ℝ) : ℂ :=
  S x N + zc x r * S x (N - r) + zc x s * S x (N - s) + zc x r * zc x s * S x (N - r - s)

/-- `K` induces two cycles of lengths `r`, `s` sharing one vertex or joined by a path -/
def IsTwo (K : Finset V) (r s : ℕ) : Prop :=
  3 ≤ r ∧ 3 ≤ s ∧ r + s ≤ K.card + 1 ∧ (∀ x : ℝ, 0 < x → W G K x = twoW r s (K.card + 2) x) ∧
  ∀ z ∈ K, Peel G ∅ (K.erase z) ∨ (∃ C, IsCyc G C r ∧ Peel G C (K.erase z)) ∨ (∃ C, IsCyc G C s ∧ Peel G C (K.erase z)) ∨
    ∃ C D, IsCyc G C r ∧ IsCyc G D s ∧ Disjoint C D ∧ (∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) ∧ Peel G (C ∪ D) (K.erase z)

/-- closed form for a theta graph (`N = a + b + c + 1`) -/
noncomputable def thetaW (a b c : ℕ) (x : ℝ) : ℂ :=
  S x (a + b + c + 1) + S x (a + b) * S x (c + 1) + S x (a + b + c - 1) - S x (c - 1) * S x a * S x b
    + 2 * om (a + b) * S x (c + 1) + 2 * om (a + c) * S x (b + 1) + 2 * om (b + c) * S x (a + 1)

/-- `K` induces a theta graph with paths of lengths `a ≤ b ≤ c` -/
def IsTheta (K : Finset V) (a b c : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ 2 ≤ b ∧ K.card + 1 = a + b + c ∧ (∀ x : ℝ, 0 < x → W G K x = thetaW a b c x) ∧
  ∀ z ∈ K, Peel G ∅ (K.erase z) ∨
    ∃ C l, (l = a + b ∨ l = a + c ∨ l = b + c) ∧ IsCyc G C l ∧ Peel G C (K.erase z)
end

/-! ## Comparators -/

/-- 2 if `r = 2 mod 4`, else 0 -/
def f2 (r : ℕ) : ℝ := if r % 4 = 2 then 2 else 0
/-- 2 if `r` is odd, else 0 -/
def g2 (r : ℕ) : ℝ := if r % 2 = 1 then 2 else 0
def zp (x : ℝ) (r : ℕ) : ℝ := S x r + f2 r

/-- bounds for |Re W| and |Im W|: class with two cycles, `n` vertices in total -/
def twA (r s n : ℕ) (x : ℝ) : ℝ :=
  S x (n + 2) + zp x r * S x (n + 2 - r) + zp x s * S x (n + 2 - s) + (zp x r * zp x s + g2 r * g2 s) * S x (n + 2 - r - s)
def twB (r s n : ℕ) (x : ℝ) : ℝ :=
  g2 r * S x (n + 2 - r) + g2 s * S x (n + 2 - s) + (g2 r * zp x s + g2 s * zp x r) * S x (n + 2 - r - s)

/-- `F n x` is the value of `P_n^{6,6}` -/
def F (n : ℕ) (x : ℝ) : ℝ := S x (n + 2) + 2 * (S x 6 + 2) * S x (n - 4) + (S x 6 + 2) ^ 2 * S x (n - 10)

/-- theta class, `a + b` the shortest cycle -/
def thA (a b c n : ℕ) (x : ℝ) : ℝ :=
  S x (n + 2) + S x (a + b) * S x (n + 2 - (a + b)) + S x n
    + f2 (a + b) * S x (n + 2 - (a + b)) + f2 (a + c) * S x (n + 2 - (a + c)) + f2 (b + c) * S x (n + 2 - (b + c))
def thB (a b c n : ℕ) (x : ℝ) : ℝ :=
  g2 (a + b) * S x (n + 2 - (a + b)) + g2 (a + c) * S x (n + 2 - (a + c)) + g2 (b + c) * S x (n + 2 - (b + c))

/-- the solution of `v (j+2) = x v (j+1) + v j` with `v (-1) = u`, `v 0 = v` -/
def fibc (x u v : ℝ) (j : ℕ) : ℝ := v * S x (j + 2) + u * S x (j + 1)

/-- comparators for the five small thetas; `n` = number of vertices in total -/
def exA : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 1, 2, 2, n, x => fibc x (x ^ 3 + 3 * x) (x ^ 4 + 5 * x ^ 2 + 2) (n - 4)
  | 1, 5, 5, n, x => fibc x (x ^ 9 + 9 * x ^ 7 + 26 * x ^ 5 + 29 * x ^ 3 + 11 * x)
      (x ^ 10 + 11 * x ^ 8 + 41 * x ^ 6 + 65 * x ^ 4 + 43 * x ^ 2 + 9) (n - 10)
  | 2, 2, 4, n, x => fibc x (x ^ 6 + 6 * x ^ 4 + 9 * x ^ 2 + 4) (x ^ 7 + 8 * x ^ 5 + 15 * x ^ 3 + 8 * x) (n - 7)
  | 2, 4, 4, n, x => fibc x (x ^ 8 + 8 * x ^ 6 + 20 * x ^ 4 + 16 * x ^ 2 + 4)
      (x ^ 9 + 10 * x ^ 7 + 32 * x ^ 5 + 40 * x ^ 3 + 16 * x) (n - 9)
  | 3, 3, 3, n, x => fibc x (x ^ 7 + 7 * x ^ 5 + 13 * x ^ 3 + 7 * x) (x ^ 8 + 9 * x ^ 6 + 24 * x ^ 4 + 25 * x ^ 2 + 9) (n - 8)
  | _, _, _, _, _ => 0
def exB : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 1, 2, 2, n, x => fibc x 2 (4 * x) (n - 4)
  | _, _, _, _, _ => 0

def Exc (a b c : ℕ) : Prop :=
  (a = 1 ∧ b = 2 ∧ c = 2) ∨ (a = 1 ∧ b = 5 ∧ c = 5) ∨ (a = 2 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 4 ∧ c = 4) ∨ (a = 3 ∧ b = 3 ∧ c = 3)

/-- two triangles: bounds for x <= 2 and for x >= 2 -/
def ttM (n : ℕ) (x : ℝ) : ℝ := S x (n + 2) + 2 * x * S x (n - 1)
def ttD (n : ℕ) (x : ℝ) : ℝ := S x (n + 2) + 2 * x * S x (n - 1) + (x ^ 2 - 4) * S x (n - 4)

/-! ## The four weights: `wn k / wd k`, with sum of the `a` smaller than the sum of the `b` -/
def wn : Fin 4 → ℝ → ℝ
  | 0, x => (40000 * x ^ 2 + 48 ^ 2) * (40000 * x ^ 2 + 62 ^ 2) * (40000 * x ^ 2 + 356 ^ 2) * (40000 * x ^ 2 + 356 ^ 2)
  | 1, x => (40000 * x ^ 2 + 36 ^ 2) * (40000 * x ^ 2 + 53 ^ 2) * (40000 * x ^ 2 + 163 ^ 2) * (40000 * x ^ 2 + 319 ^ 2)
  | 2, x => (40000 * x ^ 2 + 23 ^ 2) * (40000 * x ^ 2 + 49 ^ 2) * (40000 * x ^ 2 + 246 ^ 2) * (40000 * x ^ 2 + 246 ^ 2)
  | 3, x => (1000000 * x ^ 2 + 191 ^ 2) * (1000000 * x ^ 2 + 361 ^ 2) * (1000000 * x ^ 2 + 1803 ^ 2) * (1000000 * x ^ 2 + 1792 ^ 2)
def wd : Fin 4 → ℝ → ℝ
  | 0, x => 40000 * x ^ 2 * (40000 * x ^ 2 + 149 ^ 2) * (40000 * x ^ 2 + 273 ^ 2) * (40000 * x ^ 2 + 401 ^ 2)
  | 1, x => 40000 * x ^ 2 * (40000 * x ^ 2 + 125 ^ 2) * (40000 * x ^ 2 + 135 ^ 2) * (40000 * x ^ 2 + 312 ^ 2)
  | 2, x => 40000 * x ^ 2 * (40000 * x ^ 2 + 142 ^ 2) * (40000 * x ^ 2 + 142 ^ 2) * (40000 * x ^ 2 + 286 ^ 2)
  | 3, x => 1000000 * x ^ 2 * (1000000 * x ^ 2 + 678 ^ 2) * (1000000 * x ^ 2 + 1469 ^ 2) * (1000000 * x ^ 2 + 2001 ^ 2)

/-! ## Interfaces -/

/-- Package Ana -/
def Coulson1 : Prop := ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
  (∀ x : ℝ, 0 < x → Complex.normSq (W G univ x) < Complex.normSq (W H univ x)) → energy G < energy H
def Coulson2 : Prop := ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (k : Fin 4),
  (∀ x : ℝ, 0 < x → wd k x * Complex.normSq (W G univ x) ≤ wn k x * Complex.normSq (W H univ x)) → energy G < energy H

/-- Package W -/
def WLeaf : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (T : Finset V) (w z : V) (x : ℝ),
  w ∉ T → z ∈ T → G.Adj w z → (∀ a ∈ T, G.Adj w a → a = z) → W G (insert w T) x = x * W G T x + W G (T.erase z) x
def WIsol : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (T : Finset V) (w : V) (x : ℝ),
  w ∉ T → (∀ a ∈ T, ¬ G.Adj w a) → W G (insert w T) x = x * W G T x
def WDisj : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (C D : Finset V) (x : ℝ),
  Disjoint C D → (∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) → W G (C ∪ D) x = W G C x * W G D x
def WEmb : Prop := ∀ (U V : Type) [DecidableEq U] [DecidableEq V] [Fintype U] (H : SimpleGraph U) (G : SimpleGraph V)
  (φ : H ↪g G) (T : Finset U) (x : ℝ), W G (T.map φ.toEmbedding) x = W H T x
def PeelSub : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (K T U : Finset V),
  Peel G K T → U ⊆ T → Peel G (K ∩ U) U
def PeelTrans : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (J K T : Finset V),
  Peel G J K → Peel G K T → Peel G J T
/-- the 2-core exists -/
def PeelCore : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (T : Finset V),
  ∃ K ⊆ T, Peel G K T ∧ ∀ v ∈ K, ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ G.Adj v a ∧ G.Adj v b

/-- Package Val: determinants of the models -/
def ValCyc : Prop := ∀ x : ℝ, 0 < x → (∀ l, 3 ≤ l → W (cyc1 l) univ x = S x (l + 2) + zc x l) ∧
  ∀ a b, 1 ≤ a → 1 ≤ b → 3 ≤ a + b → W (cyc2 a b) univ x = S x (a + b + 2) + zc x (a + b)
def ValTwo : Prop := ∀ x : ℝ, 0 < x → ∀ r s, 3 ≤ r → 3 ≤ s → W (fig8 r s) univ x = twoW r s (r + s + 1) x ∧
  ∀ d, 1 ≤ d → W (dumb r s d) univ x = twoW r s (r + s + d + 1) x
def ValTheta : Prop := ∀ x : ℝ, 0 < x → ∀ a b c, 1 ≤ a → 2 ≤ b → 2 ≤ c → W (theta a b c) univ x = thetaW a b c x

/-- Package Core: embedded models satisfy the abstract definitions -/
def CoreTwo : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (r s : ℕ), 3 ≤ r → 3 ≤ s →
  (∀ φ : fig8 r s ↪g G, IsTwo G (rng φ) r s) ∧ ∀ d, 1 ≤ d → ∀ φ : dumb r s d ↪g G, IsTwo G (rng φ) r s
def CoreTheta : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (a b c : ℕ), 1 ≤ a → a ≤ b → b ≤ c → 2 ≤ b →
  ∀ φ : theta a b c ↪g G, IsTheta G (rng φ) a b c

/-- Package Hom: two cycles in a connected graph with n+1 edges give an injective homomorphism from a model -/
def StructHom : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → G.edgeSet.ncard = n + 1 →
  (∃ r s, 3 ≤ r ∧ r ≤ s ∧ ∃ φ : fig8 r s →g G, Function.Injective φ) ∨
  (∃ r s d, 3 ≤ r ∧ r ≤ s ∧ 1 ≤ d ∧ ∃ φ : dumb r s d →g G, Function.Injective φ) ∨
  (∃ a b c, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ 2 ≤ b ∧ ∃ φ : theta a b c →g G, Function.Injective φ)

/-- Package Grow: such a homomorphism is induced and the rest of the graph is trees; edge counts; the graph P n -/
def Grow : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → G.edgeSet.ncard = n + 1 →
  ∀ (U : Type) [Fintype U] (H : SimpleGraph U), H.edgeSet.ncard = Fintype.card U + 1 → ∀ φ : H →g G, Function.Injective φ →
  ∃ ψ : H ↪g G, Peel G (rng ψ) univ
def ModelEdges : Prop :=
  (∀ r s, 3 ≤ r → 3 ≤ s → (fig8 r s).edgeSet.ncard = Fintype.card (Fin 1 ⊕ Σ i, Fin ((![r - 1, s - 1] : Fin 2 → ℕ) i)) + 1) ∧
  (∀ r s d, 3 ≤ r → 3 ≤ s → 1 ≤ d →
    (dumb r s d).edgeSet.ncard = Fintype.card (Fin 2 ⊕ Σ i, Fin ((![r - 1, s - 1, d - 1] : Fin 3 → ℕ) i)) + 1) ∧
  (∀ a b c, 1 ≤ a → 2 ≤ b → 2 ≤ c →
    (theta a b c).edgeSet.ncard = Fintype.card (Fin 2 ⊕ Σ i, Fin ((![a - 1, b - 1, c - 1] : Fin 3 → ℕ) i)) + 1)
def PIso : Prop := ∀ n, 13 ≤ n → Nonempty (dumb 6 6 (n - 11) ≃g P n)

/-- Package Leaf: bounds for a core with trees -/
def LTwo : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (K T : Finset V) (r s : ℕ), IsTwo G K r s → Peel G K T →
  ∀ x : ℝ, 0 < x → |(W G T x).re| ≤ twA r s T.card x ∧ |(W G T x).im| ≤ twB r s T.card x
def L33 : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (K T : Finset V), IsTwo G K 3 3 → Peel G K T →
  ∀ x : ℝ, 0 < x → (x ≤ 2 → (W G T x).re ≤ ttM T.card x) ∧ (2 ≤ x → (W G T x).re ≤ ttD T.card x) ∧
    -(4 * S x (T.card - 4)) ≤ (W G T x).re
def L66 : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (K T : Finset V), IsTwo G K 6 6 → Peel G K T → K ≠ T →
  ∀ x : ℝ, 0 < x → |(W G T x).re| < twA 6 6 T.card x
def LTheta : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (K T : Finset V) (a b c : ℕ), IsTheta G K a b c →
  Peel G K T → ∀ x : ℝ, 0 < x → |(W G T x).re| ≤ thA a b c T.card x ∧ |(W G T x).im| ≤ thB a b c T.card x
def LThetaX : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (K T : Finset V) (a b c : ℕ), IsTheta G K a b c →
  Exc a b c → Peel G K T → ∀ x : ℝ, 0 < x → |(W G T x).re| ≤ exA a b c T.card x ∧ |(W G T x).im| ≤ exB a b c T.card x

/-- `(A, B)` beats `F n` for all `x > 0`, strictly pointwise (n even) or with one of the weights (n odd) -/
def Beat (n : ℕ) (A B : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → A x ^ 2 + B x ^ 2 < F n x ^ 2) ∨
  ∃ k : Fin 4, ∀ x : ℝ, 0 < x → wd k x * (A x ^ 2 + B x ^ 2) ≤ wn k x * F n x ^ 2

/-- Package EvenTwo -/
def ITwoEE : Prop := ∀ n r s, 14 ≤ n → 3 ≤ r → r ≤ s → r + s ≤ n + 1 → r % 2 = 0 → s % 2 = 0 → ¬(r = 6 ∧ s = 6) →
  ∀ x : ℝ, 0 < x → twA r s n x < F n x
def ITwoN : Prop := ∀ n r s, 14 ≤ n → n % 2 = 0 → 3 ≤ r → r ≤ s → r + s ≤ n + 1 → (r % 2 = 1 ∨ s % 2 = 1) → ¬(r = 3 ∧ s = 3) →
  ∀ x : ℝ, 0 < x → twA r s n x ^ 2 + twB r s n x ^ 2 < F n x ^ 2
/-- Package OddTwo -/
def ITwoO : Prop := ∀ n r s, 17 ≤ n → n % 2 = 1 → 3 ≤ r → r ≤ s → r + s ≤ n + 1 → (r % 2 = 1 ∨ s % 2 = 1) → ¬(r = 3 ∧ s = 3) →
  ∃ k : Fin 4, ∀ x : ℝ, 0 < x → wd k x * (twA r s n x ^ 2 + twB r s n x ^ 2) ≤ wn k x * F n x ^ 2
/-- Package Theta -/
def ITT : Prop := ∀ n, 14 ≤ n → n ≠ 15 → ∀ x : ℝ, 0 < x →
  (n % 2 = 0 → ttM n x ^ 2 + (4 * S x (n - 4)) ^ 2 + twB 3 3 n x ^ 2 < F n x ^ 2 ∧
    (2 ≤ x → ttD n x ^ 2 + twB 3 3 n x ^ 2 < F n x ^ 2)) ∧
  (n % 2 = 1 → wd 2 x * (ttM n x ^ 2 + (4 * S x (n - 4)) ^ 2 + twB 3 3 n x ^ 2) ≤ wn 2 x * F n x ^ 2 ∧
    (2 ≤ x → wd 2 x * (ttD n x ^ 2 + twB 3 3 n x ^ 2) ≤ wn 2 x * F n x ^ 2)) ∧
  (2 ≤ x → 4 * S x (n - 4) ≤ ttD n x)
def ITheta : Prop := ∀ n a b c, 14 ≤ n → n ≠ 15 → 1 ≤ a → a ≤ b → b ≤ c → 2 ≤ b → a + b + c ≤ n + 1 → ¬ Exc a b c →
  Beat n (thA a b c n) (thB a b c n)
def IThetaX : Prop := ∀ n a b c, 14 ≤ n → n ≠ 15 → Exc a b c → Beat n (exA a b c n) (exB a b c n)

end Bic

end

section

/-! Small proved lemmas for everybody. -/

namespace Bic

theorem S_two (x : ℝ) : S x 2 = 1 := by simp [S]
theorem S_three (x : ℝ) : S x 3 = x := by simp [S]
theorem S_rec (x : ℝ) (j : ℕ) : S x (j + 2) = x * S x (j + 1) + S x j := rfl

theorem S_nn {x : ℝ} (hx : 0 < x) : ∀ j, 0 ≤ S x j
  | 0 => by simp [S]
  | 1 => by simp [S]
  | (j + 2) => by have := S_nn hx j; have := S_nn hx (j + 1); rw [S_rec]; positivity

theorem S_pos {x : ℝ} (hx : 0 < x) : ∀ j, 0 < S x (j + 2)
  | 0 => by simp [S]
  | (j + 1) => by
    rw [S_rec]
    have h1 := S_pos hx j
    have h2 := S_nn hx (j + 1)
    positivity

/-- `P_{a+b} = P_a P_b + P_{a-1} P_{b-1}` -/
theorem S_add (x : ℝ) (a b : ℕ) : S x (a + b + 2) = S x (a + 2) * S x (b + 2) + S x (a + 1) * S x (b + 1) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    match b with
    | 0 => simp [S]
    | 1 => simp [S]; ring
    | (c + 2) =>
      have h1 := ih (c + 1) (by omega)
      have h2 := ih c (by omega)
      rw [show a + (c + 2) + 2 = (a + c + 2) + 2 by ring, S_rec, show a + c + 2 + 1 = a + (c + 1) + 2 by ring, h1, h2,
        S_rec x (c + 2), show c + 2 + 1 = (c + 1) + 2 by ring, S_rec x (c + 1), S_rec x c]
      ring

/-- one-parameter linear inequalities: two bases suffice (superrecursion is enough) -/
theorem fib_nn {x : ℝ} (hx : 0 < x) {f : ℕ → ℝ} {m : ℕ} (h : ∀ j, m ≤ j → x * f (j + 1) + f j ≤ f (j + 2))
    (h0 : 0 ≤ f m) (h1 : 0 ≤ f (m + 1)) : ∀ n, m ≤ n → 0 ≤ f n := by
  have key : ∀ j, 0 ≤ f (m + j) ∧ 0 ≤ f (m + j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨h0, h1⟩
    | succ j ih =>
      refine ⟨ih.2, le_trans ?_ (h (m + j) (by omega))⟩
      have := ih.1; have := ih.2; positivity
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (key j).1

theorem fib_pos {x : ℝ} (hx : 0 < x) {f : ℕ → ℝ} {m : ℕ} (h : ∀ j, m ≤ j → x * f (j + 1) + f j ≤ f (j + 2))
    (h0 : 0 < f m) (h1 : 0 < f (m + 1)) : ∀ n, m ≤ n → 0 < f n := by
  have key : ∀ j, 0 < f (m + j) ∧ 0 < f (m + j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨h0, h1⟩
    | succ j ih =>
      refine ⟨ih.2, lt_of_lt_of_le ?_ (h (m + j) (by omega))⟩
      have := ih.1; have := ih.2; positivity
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (key j).1

/-- `f` obeys the recursion from index `m` on -/
def Rec (x : ℝ) (m : ℕ) (f : ℕ → ℝ) : Prop := ∀ j, m ≤ j → f (j + 2) = x * f (j + 1) + f j

/-- the quadratic form `p f f' - q (a a' + b b' + c c')` at two indices -/
def Dq (p q : ℝ) (f a b c : ℕ → ℝ) (i j : ℕ) : ℝ := p * (f i * f j) - q * (a i * a j + b i * b j + c i * c j)

/-- Cone lemma: three inequalities at the base `(m+1, m)` give all indices `m+1+2j`. -/
theorem cone {x p q : ℝ} (hx : 0 < x) {m : ℕ} {f a b c : ℕ → ℝ} (hf : Rec x m f) (ha : Rec x m a) (hb : Rec x m b)
    (hc : Rec x m c) (h0 : 0 ≤ Dq p q f a b c (m + 1) (m + 1)) (h1 : 0 ≤ Dq p q f a b c (m + 1) m)
    (h2 : 0 ≤ Dq p q f a b c (m + 1) (m + 1) + Dq p q f a b c m m) (j : ℕ) :
    0 ≤ Dq p q f a b c (m + 1 + 2 * j) (m + 1 + 2 * j) ∧
      (0 < Dq p q f a b c (m + 1) (m + 1) → 0 < Dq p q f a b c (m + 1 + 2 * j) (m + 1 + 2 * j)) := by
  have step : ∀ k, m ≤ k →
      Dq p q f a b c (k + 3) (k + 3) = (x ^ 2 + 1) ^ 2 * Dq p q f a b c (k + 1) (k + 1)
        + 2 * x * (x ^ 2 + 1) * Dq p q f a b c (k + 1) k + x ^ 2 * Dq p q f a b c k k ∧
      Dq p q f a b c (k + 3) (k + 2) = x * (x ^ 2 + 1) * Dq p q f a b c (k + 1) (k + 1)
        + (2 * x ^ 2 + 1) * Dq p q f a b c (k + 1) k + x * Dq p q f a b c k k ∧
      Dq p q f a b c (k + 2) (k + 2) = x ^ 2 * Dq p q f a b c (k + 1) (k + 1)
        + 2 * x * Dq p q f a b c (k + 1) k + Dq p q f a b c k k := by
    intro k hk
    have e : ∀ g : ℕ → ℝ, Rec x m g → g (k + 2) = x * g (k + 1) + g k ∧ g (k + 3) = x * (x * g (k + 1) + g k) + g (k + 1) :=
      fun g hg => ⟨hg k hk, by rw [hg (k + 1) (by omega), hg k hk]⟩
    simp only [Dq, (e f hf).1, (e f hf).2, (e a ha).1, (e a ha).2, (e b hb).1, (e b hb).2, (e c hc).1, (e c hc).2]
    refine ⟨by ring, by ring, by ring⟩
  have key : ∀ j, 0 ≤ Dq p q f a b c (m + 2 * j + 1) (m + 2 * j + 1) ∧ 0 ≤ Dq p q f a b c (m + 2 * j + 1) (m + 2 * j) ∧
      0 ≤ Dq p q f a b c (m + 2 * j + 1) (m + 2 * j + 1) + Dq p q f a b c (m + 2 * j) (m + 2 * j) ∧
      (0 < Dq p q f a b c (m + 1) (m + 1) → 0 < Dq p q f a b c (m + 2 * j + 1) (m + 2 * j + 1)) := by
    intro j
    induction j with
    | zero => exact ⟨h0, h1, h2, id⟩
    | succ j ih =>
      obtain ⟨i0, i1, i2, i3⟩ := ih
      obtain ⟨s0, s1, s2⟩ := step (m + 2 * j) (by omega)
      rw [show m + 2 * (j + 1) + 1 = m + 2 * j + 3 by ring, show m + 2 * (j + 1) = m + 2 * j + 2 by ring, s0, s1, s2]
      generalize Dq p q f a b c (m + 2 * j + 1) (m + 2 * j + 1) = u at *
      generalize Dq p q f a b c (m + 2 * j + 1) (m + 2 * j) = v at *
      generalize Dq p q f a b c (m + 2 * j) (m + 2 * j) = w at *
      have e0 : (x ^ 2 + 1) ^ 2 * u + 2 * x * (x ^ 2 + 1) * v + x ^ 2 * w
          = (x ^ 4 + x ^ 2 + 1) * u + 2 * x * (x ^ 2 + 1) * v + x ^ 2 * (u + w) := by ring
      have e1 : x * (x ^ 2 + 1) * u + (2 * x ^ 2 + 1) * v + x * w = x ^ 3 * u + (2 * x ^ 2 + 1) * v + x * (u + w) := by ring
      have e2 : (x ^ 2 + 1) ^ 2 * u + 2 * x * (x ^ 2 + 1) * v + x ^ 2 * w + (x ^ 2 * u + 2 * x * v + w)
          = (x ^ 4 + 2 * x ^ 2) * u + (2 * x * (x ^ 2 + 1) + 2 * x) * v + (x ^ 2 + 1) * (u + w) := by ring
      refine ⟨by rw [e0]; positivity, by rw [e1]; positivity, by rw [e2]; positivity, fun hp => ?_⟩
      have := i3 hp
      rw [e0]; positivity
  have := key j
  rw [show m + 1 + 2 * j = m + 2 * j + 1 by ring]
  exact ⟨this.1, this.2.2.2⟩

/-- Cone lemma in the form needed for the comparators: all `n ≥ m + 1` of the parity of `m + 1`. -/
theorem cone_le {x p q : ℝ} (hx : 0 < x) {m : ℕ} {f a b c : ℕ → ℝ} (hf : Rec x m f) (ha : Rec x m a) (hb : Rec x m b)
    (hc : Rec x m c) (h0 : 0 ≤ Dq p q f a b c (m + 1) (m + 1)) (h1 : 0 ≤ Dq p q f a b c (m + 1) m)
    (h2 : 0 ≤ Dq p q f a b c (m + 1) (m + 1) + Dq p q f a b c m m) (n : ℕ) (hn : m + 1 ≤ n) (hp : n % 2 = (m + 1) % 2) :
    q * (a n ^ 2 + b n ^ 2 + c n ^ 2) ≤ p * f n ^ 2 ∧
      (0 < Dq p q f a b c (m + 1) (m + 1) → q * (a n ^ 2 + b n ^ 2 + c n ^ 2) < p * f n ^ 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = m + 1 + 2 * j := ⟨(n - (m + 1)) / 2, by omega⟩
  have h := cone hx hf ha hb hc h0 h1 h2 j
  generalize m + 1 + 2 * j = k at h
  have e : Dq p q f a b c k k = p * f k ^ 2 - q * (a k ^ 2 + b k ^ 2 + c k ^ 2) := by simp only [Dq]; ring
  rw [e] at h
  exact ⟨by linarith [h.1], fun hp => by linarith [h.2 hp]⟩

/-- recursion for `S` with a shift that stays inside the natural numbers -/
theorem Rec_S (x : ℝ) {m k : ℕ} (h : k ≤ m) : Rec x m (fun n => S x (n - k)) := by
  intro j hj
  simp only
  rw [show j + 2 - k = (j - k) + 2 by omega, show j + 1 - k = (j - k) + 1 by omega, S_rec]
theorem Rec_S' (x : ℝ) (m i : ℕ) : Rec x m (fun n => S x (n + i)) := by
  intro j _
  simp only
  rw [show j + 2 + i = (j + i) + 2 by ring, show j + 1 + i = (j + i) + 1 by ring, S_rec]
theorem Rec.add {x : ℝ} {m : ℕ} {f g : ℕ → ℝ} (hf : Rec x m f) (hg : Rec x m g) : Rec x m (fun n => f n + g n) :=
  fun j hj => by simp only [hf j hj, hg j hj]; ring
theorem Rec.mul {x : ℝ} {m : ℕ} {f : ℕ → ℝ} (c : ℝ) (hf : Rec x m f) : Rec x m (fun n => c * f n) :=
  fun j hj => by simp only [hf j hj]; ring
theorem Rec_zero (x : ℝ) (m : ℕ) : Rec x m (fun _ => 0) := fun j _ => by simp
theorem Rec_F (x : ℝ) {m : ℕ} (h : 10 ≤ m) : Rec x m (fun n => F n x) := by
  unfold F
  exact ((Rec_S' x m 2).add ((Rec_S x (by omega : 4 ≤ m)).mul _)).add ((Rec_S x h).mul _)

end Bic

end

section

namespace Bic.BicW
open Bic Finset

section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

noncomputable def M (x : ℝ) (a b : V) : ℂ := by
  classical
  exact if a = b then (x : ℂ) else if G.Adj a b then Complex.I else 0

theorem M_self (x : ℝ) (a : V) : M G x a a = x := by simp [M]

theorem M_adj {x : ℝ} {a b : V} (h : G.Adj a b) : M G x a b = Complex.I := by
  simp [M, h.ne, h]

theorem M_zero {x : ℝ} {a b : V} (h : a ≠ b) (h' : ¬ G.Adj a b) : M G x a b = 0 := by
  simp [M, h, h']

/-- `W` computed with any enumeration of the vertex set -/
theorem W_eq {α : Type} [Fintype α] [DecidableEq α] (K : Finset V) (x : ℝ) (f : α → V)
    (hf : Function.Injective f) (hK : ∀ v, v ∈ K ↔ ∃ a, f a = v) :
    W G K x = Matrix.det (Matrix.of fun a b : α => M G x (f a) (f b)) := by
  classical
  have hmem : ∀ a, f a ∈ K := fun a => (hK _).2 ⟨a, rfl⟩
  let g : α → K := fun a => ⟨f a, hmem a⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      exact hf (congrArg Subtype.val h)
    · rintro ⟨v, hv⟩
      obtain ⟨a, ha⟩ := (hK v).1 hv
      exact ⟨a, Subtype.ext ha⟩
  unfold W
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective g hg)]
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.ofBijective_apply, M, g, Subtype.mk.injEq]

theorem W_sub (K : Finset V) (x : ℝ) :
    W G K x = Matrix.det (Matrix.of fun a b : K => M G x a.1 b.1) :=
  W_eq G K x (fun a : K => a.1) Subtype.val_injective (fun v => by simp)

theorem disj (C D : Finset V) (x : ℝ) (hd : Disjoint C D) (h : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) :
    W G (C ∪ D) x = W G C x * W G D x := by
  have hne : ∀ a ∈ C, ∀ b ∈ D, a ≠ b := by
    intro a ha b hb e
    subst e
    exact Finset.disjoint_left.1 hd ha hb
  have hf : Function.Injective (Sum.elim (fun a : C => a.1) (fun b : D => b.1)) := by
    rintro (a | a) (b | b) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact absurd e (hne _ a.2 _ b.2)
    · exact absurd e.symm (hne _ b.2 _ a.2)
    · exact congrArg Sum.inr (Subtype.ext e)
  rw [W_eq G (C ∪ D) x _ hf (fun v => by simp), W_sub G C, W_sub G D,
    ← Matrix.det_fromBlocks_zero₂₁ _ (0 : Matrix C D ℂ)]
  congr 1
  ext (a | a) (b | b)
  · rfl
  · exact M_zero G (hne _ a.2 _ b.2) (h _ a.2 _ b.2)
  · exact M_zero G (hne _ b.2 _ a.2).symm (fun e => h _ b.2 _ a.2 e.symm)
  · rfl

theorem isol (T : Finset V) (w : V) (x : ℝ) (hw : w ∉ T) (h : ∀ a ∈ T, ¬ G.Adj w a) :
    W G (insert w T) x = x * W G T x := by
  rw [Finset.insert_eq, disj G {w} T x (by simpa using hw) (by simpa using h)]
  congr 1
  rw [W_eq G {w} x (fun _ : Unit => w) (fun _ _ _ => rfl) (fun v => by simp [eq_comm])]
  simp [M_self]

theorem leaf (T : Finset V) (w z : V) (x : ℝ) (hw : w ∉ T) (hz : z ∈ T) (hwz : G.Adj w z)
    (huniq : ∀ a ∈ T, G.Adj w a → a = z) :
    W G (insert w T) x = x * W G T x + W G (T.erase z) x := by
  obtain ⟨m, ⟨e⟩⟩ : ∃ m, Nonempty (Fin m ≃ (T.erase z : Finset V)) :=
    ⟨_, ⟨(T.erase z).equivFin.symm⟩⟩
  let g : Fin m → V := fun i => (e i).1
  have hg : Function.Injective g := fun a b h => e.injective (Subtype.ext h)
  have hgT : ∀ i, g i ∈ T ∧ g i ≠ z := fun i =>
    ⟨Finset.mem_of_mem_erase (e i).2, Finset.ne_of_mem_erase (e i).2⟩
  have hgr : ∀ v, v ∈ T.erase z ↔ ∃ i, g i = v := by
    intro v
    constructor
    · intro hv
      exact ⟨e.symm ⟨v, hv⟩, by simp [g]⟩
    · rintro ⟨i, rfl⟩
      exact (e i).2
  let f1 : Fin (m + 1) → V := Fin.cons z g
  have hf1 : Function.Injective f1 := by
    refine Fin.cons_injective_iff.2 ⟨?_, hg⟩
    rintro ⟨i, hi⟩
    exact (hgT i).2 hi
  have hf1r : ∀ v, v ∈ T ↔ ∃ a, f1 a = v := by
    intro v
    rw [Fin.exists_fin_succ]
    simp only [f1, Fin.cons_zero, Fin.cons_succ]
    rw [← hgr, Finset.mem_erase]
    constructor
    · intro hv
      by_cases h : v = z
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, hv⟩
    · rintro (rfl | h)
      · exact hz
      · exact h.2
  let f : Fin (m + 2) → V := Fin.cons w f1
  have hf : Function.Injective f := by
    refine Fin.cons_injective_iff.2 ⟨?_, hf1⟩
    rintro ⟨i, hi⟩
    exact hw ((hf1r w).2 ⟨i, hi⟩)
  have hfr : ∀ v, v ∈ insert w T ↔ ∃ a, f a = v := by
    intro v
    rw [Fin.exists_fin_succ, Finset.mem_insert, hf1r]
    simp only [f, Fin.cons_zero, Fin.cons_succ, eq_comm]
  have f0 : f 0 = w := rfl
  have fs : ∀ i, f i.succ = f1 i := fun i => rfl
  have f10 : f1 0 = z := rfl
  have f1s : ∀ i, f1 i.succ = g i := fun i => rfl
  rw [W_eq G _ x f hf hfr, W_eq G T x f1 hf1 hf1r, W_eq G _ x g hg hgr,
    Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∀ i : Fin m, M G x w (g i) = 0 := fun i =>
    M_zero G (fun h => hw (by rw [h]; exact (hgT i).1)) (fun h => (hgT i).2 (huniq _ (hgT i).1 h))
  have hsum : ∀ h : Fin m → ℂ,
      (∑ i : Fin m, (-1) ^ ((i.succ.succ : Fin (m + 2)) : ℕ) *
        (Matrix.of fun a b => M G x (f a) (f b)) 0 i.succ.succ * h i) = 0 := by
    intro h
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Matrix.of_apply, f0, fs, f1s, hrest]
  rw [hsum, add_zero]
  have h00 : (Matrix.of fun a b => M G x (f a) (f b)).submatrix Fin.succ (Fin.succAbove 0)
      = Matrix.of fun a b => M G x (f1 a) (f1 b) := by
    ext a b
    simp [fs]
  have h01 : Matrix.det ((Matrix.of fun a b => M G x (f a) (f b)).submatrix Fin.succ
        (Fin.succAbove (Fin.succ 0)))
      = Complex.I * Matrix.det (Matrix.of fun a b => M G x (g a) (g b)) := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hc : ∀ i : Fin m, M G x (g i) w = 0 := fun i =>
      M_zero G (fun h => hw (by rw [← h]; exact (hgT i).1))
        (fun h => (hgT i).2 (huniq _ (hgT i).1 h.symm))
    have e0 : (Fin.succ (0 : Fin (m + 1))).succAbove 0 = 0 :=
      Fin.succ_succAbove_zero 0
    rw [Finset.sum_eq_zero, add_zero]
    · have hsub : ((Matrix.of fun a b => M G x (f a) (f b)).submatrix Fin.succ
            (Fin.succAbove (Fin.succ 0))).submatrix (Fin.succAbove 0) Fin.succ
          = Matrix.of fun a b => M G x (g a) (g b) := by
        ext a b
        simp [fs, f1s]
      rw [hsub]
      have f11 : f 1 = z := rfl
      simp [f0, f11, M_adj G hwz.symm]
    · intro i _
      simp [f0, fs, f1s, hc]
  rw [h00, h01]
  simp only [Matrix.of_apply, f0, fs, f10, M_self, M_adj G hwz, Fin.val_zero, Fin.val_succ]
  linear_combination
    (-(Matrix.det (Matrix.of fun a b => M G x (g a) (g b)))) * Complex.I_sq

theorem peel_le {K T : Finset V} (h : Peel G K T) : K ⊆ T := by
  induction h with
  | base => exact Finset.Subset.refl _
  | add w _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

theorem peelSub {K T : Finset V} (h : Peel G K T) : ∀ U ⊆ T, Peel G (K ∩ U) U := by
  induction h with
  | base =>
    intro U hU
    rw [Finset.inter_eq_right.2 hU]
    exact Peel.base
  | @add T w hP hw hn ih =>
    intro U hU
    have hsub : U.erase w ⊆ T := Finset.subset_insert_iff.1 hU
    by_cases hwU : w ∈ U
    · have hwK : w ∉ K := fun hk => hw (peel_le G hP hk)
      have e : K ∩ U.erase w = K ∩ U := by
        rw [Finset.inter_erase, Finset.erase_eq_of_notMem]
        exact fun h => hwK (Finset.mem_inter.1 h).1
      have := Peel.add (G := G) w (ih _ hsub) (Finset.notMem_erase w U)
        (fun a ha b hb => hn a (hsub ha) b (hsub hb))
      rwa [Finset.insert_erase hwU, e] at this
    · rw [Finset.erase_eq_of_notMem hwU] at hsub
      exact ih U hsub

theorem peelTrans {J K T : Finset V} (h1 : Peel G J K) (h2 : Peel G K T) : Peel G J T := by
  induction h2 with
  | base => exact h1
  | add w _ hw hn ih => exact Peel.add w ih hw hn

theorem peelCore (T : Finset V) :
    ∃ K ⊆ T, Peel G K T ∧ ∀ v ∈ K, ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  induction T using Finset.strongInduction with
  | _ T ih =>
    by_cases h : ∀ v ∈ T, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ G.Adj v a ∧ G.Adj v b
    · exact ⟨T, Finset.Subset.refl _, Peel.base, h⟩
    · push Not at h
      obtain ⟨v, hv, hn⟩ := h
      obtain ⟨K, hK, hP, hdeg⟩ := ih _ (Finset.erase_ssubset hv)
      refine ⟨K, hK.trans (Finset.erase_subset _ _), ?_, hdeg⟩
      have := Peel.add (G := G) v hP (Finset.notMem_erase v T) (fun a ha b hb h1 h2 => by
        by_contra hab
        exact hn a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab h1 h2)
      rwa [Finset.insert_erase hv] at this

end

theorem wLeaf : WLeaf := fun _ _ G T w z x hw hz hwz hu => leaf G T w z x hw hz hwz hu

theorem wIsol : WIsol := fun _ _ G T w x hw h => isol G T w x hw h

theorem wDisj : WDisj := fun _ _ G C D x hd h => disj G C D x hd h

theorem wEmb : WEmb := by
  intro U V _ _ _ H G φ T x
  rw [W_sub H T x]
  rw [W_eq G (T.map φ.toEmbedding) x (fun a : T => φ a.1)
    (fun a b h => Subtype.ext (φ.injective h))
    (fun v => by
      rw [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, ha⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a.1, a.2, rfl⟩)]
  congr 1
  ext a b
  simp only [Matrix.of_apply, M, φ.injective.eq_iff]
  split_ifs with h1 h2 h3 h3
  · rfl
  · rfl
  · exact absurd (φ.map_adj_iff.1 h2) h3
  · exact absurd (φ.map_adj_iff.2 h3) h2
  · rfl

theorem peelSubI : PeelSub := fun _ _ G _ _ U h hU => peelSub G h U hU

theorem peelTransI : PeelTrans := fun _ _ G _ _ _ h1 h2 => peelTrans G h1 h2

theorem peelCoreI : PeelCore := fun _ _ G T => peelCore G T

end Bic.BicW

end

section

namespace Bic.BicVal
open Bic Finset Matrix Complex

/-! ### The path matrix -/

noncomputable def N (x : ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => if i = j then (x : ℂ) else if j.val = i.val + 1 ∨ i.val = j.val + 1 then I else 0

theorem N_sub (x : ℝ) (k : ℕ) : (N x (k + 1)).submatrix Fin.succ Fin.succ = N x k := by
  ext i j
  simp [N, Fin.succ_inj]

theorem det_N (x : ℝ) : ∀ k, (N x k).det = (S x (k + 2) : ℂ)
  | 0 => by simp [S]
  | 1 => by simp [N, S]
  | (k + 2) => by
    have h1 := det_N x (k + 1)
    have h2 := det_N x k
    have hm : ((N x (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).det = I * (N x k).det := by
      rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
      · have e : ((N x (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix (Fin.succAbove 0) Fin.succ = N x k := by
          ext i j
          simp [N, Fin.succ_inj]
        rw [e]
        simp [N, Fin.ext_iff]
      · intro i _
        simp [N, Fin.ext_iff]
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
    · have e0 : (N x (k + 2)).submatrix Fin.succ (Fin.succAbove 0) = N x (k + 1) := by
        rw [Fin.succAbove_zero, N_sub]
      have a0 : N x (k + 2) 0 0 = x := by simp [N]
      have a1 : N x (k + 2) 0 (Fin.succ 0) = I := by simp [N, Fin.ext_iff]
      have s1 : (Fin.succ 0 : Fin (k + 2)) = 1 := rfl
      rw [e0, a0, a1, s1, hm, h1, h2, S_rec x (k + 2)]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
      push_cast
      linear_combination (-(S x (k + 2) : ℂ)) * I_mul_I
    · intro i _
      have : N x (k + 2) 0 i.succ.succ = 0 := by simp [N, Fin.ext_iff]
      rw [this]; ring

noncomputable def g (x : ℝ) (k m : ℕ) : ℂ := (-I) ^ m * (S x (k - m + 1) : ℂ) / (S x (k + 2) : ℂ)

theorem sum_up (k j : ℕ) (hj : j < k) (f : ℕ → ℂ) (hf : f k = 0) :
    (∑ l : Fin k, if l.val = j + 1 then f l.val else 0) = f (j + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l = j + 1 then f l else 0), Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have : j + 1 = k := by simp at h; omega
    rw [this, hf]

theorem sum_down (k j : ℕ) (hj : j < k) (f : ℕ → ℂ) :
    (∑ l : Fin k, if j = l.val + 1 then f l.val else 0) = if j = 0 then 0 else f (j - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if j = l + 1 then f l else 0)]
  split_ifs with h
  · subst h; simp
  · rw [Finset.sum_eq_single (j - 1)]
    · rw [if_pos (by omega)]
    · intro b _ hb; rw [if_neg (by omega)]
    · intro hb; exact absurd (Finset.mem_range.2 (by omega)) hb

theorem N_g {x : ℝ} (hx : 0 < x) (k : ℕ) (j : Fin k) :
    ∑ l, N x k j l * g x k l.val = if j.val = 0 then 1 else 0 := by
  have hP : (S x (k + 2) : ℂ) ≠ 0 := by exact_mod_cast (S_pos hx k).ne'
  have hk : g x k k = 0 := by simp [g, S]
  have e : ∀ l : Fin k, N x k j l * g x k l.val = (if j = l then (x : ℂ) * g x k l.val else 0)
      + I * (if l.val = j.val + 1 then g x k l.val else 0) + I * (if j.val = l.val + 1 then g x k l.val else 0) := by
    intro l
    by_cases h : j = l
    · subst h; simp [N]
    · have h' : j.val ≠ l.val := fun c => h (Fin.ext c)
      simp only [N, of_apply, if_neg h]
      by_cases h1 : l.val = j.val + 1
      · rw [if_pos (Or.inl h1), if_pos h1, if_neg (by omega)]; ring
      · by_cases h2 : j.val = l.val + 1
        · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]; ring
        · rw [if_neg (by omega), if_neg h1, if_neg h2]; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [sum_up k j.val j.isLt (g x k) hk, sum_down k j.val j.isLt (g x k)]
  obtain ⟨j, hj⟩ := j
  simp only
  obtain ⟨m, rfl⟩ : ∃ m, k = j + m + 1 := ⟨k - j - 1, by omega⟩
  have a1 : j + m + 1 - (j + 1) + 1 = m + 1 := by omega
  cases j with
  | zero =>
    simp only [if_true, mul_zero, add_zero, g, a1, pow_zero, one_mul]
    have b1 : 0 + m + 1 - 0 + 1 = m + 2 := by omega
    have b2 : 0 + m + 1 + 2 = (m + 1) + 2 := by omega
    rw [b2] at hP ⊢
    simp only [pow_one, Nat.zero_add]
    rw [S_rec x (m + 1)] at hP ⊢
    push_cast at hP ⊢
    field_simp
    linear_combination (-(S x (m + 1) : ℂ)) * I_sq
  | succ i =>
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, g, a1]
    have b1 : i + 1 + m + 1 - (i + 1) + 1 = m + 2 := by omega
    have b2 : i + 1 + m + 1 - i + 1 = m + 3 := by omega
    have b3 : S x (m + 3) = x * S x (m + 2) + S x (m + 1) := S_rec x (m + 1)
    rw [b1, b2, b3]
    push_cast
    simp only [pow_succ]
    linear_combination ((-I) ^ i * (S x (m + 1) : ℂ) * I / (S x (i + 1 + m + 1 + 2) : ℂ)) * I_sq
theorem N_rev (x : ℝ) (k : ℕ) (i j : Fin k) : N x k i.rev j.rev = N x k i j := by
  have h : (j.rev.val = i.rev.val + 1 ∨ i.rev.val = j.rev.val + 1) ↔ (j.val = i.val + 1 ∨ i.val = j.val + 1) := by
    simp only [Fin.val_rev]; omega
  simp only [N, of_apply, Fin.rev_inj, h]

theorem N_g' {x : ℝ} (hx : 0 < x) (k : ℕ) (j : Fin k) :
    ∑ l, N x k j l * g x k l.rev.val = if j.val + 1 = k then 1 else 0 := by
  have h := N_g hx k j.rev
  rw [← Equiv.sum_comp Fin.revPerm] at h
  simp only [Fin.revPerm_apply, N_rev] at h
  rw [h]
  have : j.rev.val = 0 ↔ j.val + 1 = k := by simp only [Fin.val_rev]; omega
  simp only [this]

theorem det_blocks {n : ℕ} (k : Fin n → ℕ) (d : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℂ) :
    (blockDiagonal' d).det = ∏ i, (d i).det := by
  rw [(blockTriangular_blockDiagonal' d).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  let e : Fin (k i) ≃ {p : Σ i, Fin (k i) // p.1 = i} :=
    { toFun := fun j => ⟨⟨i, j⟩, rfl⟩
      invFun := fun p => Fin.cast (congrArg k p.2) p.1.2
      left_inv := fun j => rfl
      right_inv := fun p => by
        obtain ⟨⟨a, b⟩, h⟩ := p
        subst h
        rfl }
  rw [← det_submatrix_equiv_self e]
  congr 1
  ext a b
  simp [e, toSquareBlock_def, blockDiagonal'_apply_eq]

/-! ### The general chain determinant -/

noncomputable def al (x : ℝ) (k : ℕ) : ℂ := (S x (k + 1) : ℂ) / (S x (k + 2) : ℂ)
noncomputable def be (x : ℝ) (k : ℕ) : ℂ := I * (-I) ^ k / (S x (k + 2) : ℂ)

def d1 {B : Type} [DecidableEq B] (a b : B) : ℂ := if a = b then 1 else 0

noncomputable def T {B : Type} [DecidableEq B] (x : ℝ) (k : ℕ) (s t a b : B) : ℂ :=
  (d1 s a * d1 s b + d1 t a * d1 t b) * al x k + (d1 s a * d1 t b + d1 t a * d1 s b) * be x k

theorem chain_det {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} (k : Fin n → ℕ) (s t : Fin n → B)
    (h1 : ∀ i, s i = t i → 2 ≤ k i)
    (h2 : ∀ i j, k i = 0 → k j = 0 → (s i = s j ∧ t i = t j) ∨ (s i = t j ∧ t i = s j) → i = j)
    {x : ℝ} (hx : 0 < x) :
    W (Chain k s t) univ x = (∏ i, (S x (k i + 2) : ℂ)) *
      (Matrix.of fun a b : B => (if a = b then (x : ℂ) else 0) + ∑ i, T x (k i) (s i) (t i) a b).det := by
  classical
  let M : Matrix (B ⊕ Σ i, Fin (k i)) (B ⊕ Σ i, Fin (k i)) ℂ :=
    Matrix.of fun u v => if u = v then (x : ℂ) else if (Chain k s t).Adj u v then I else 0
  have hW : W (Chain k s t) univ x = M.det := by
    unfold W
    convert det_submatrix_equiv_self (Equiv.subtypeUnivEquiv (fun v => Finset.mem_univ v)) M using 2
    ext ⟨i, hi⟩ ⟨j, hj⟩
    by_cases h : i = j
    · subst h; simp [M]
    · have h' : (⟨i, hi⟩ : (univ : Finset (B ⊕ Σ i, Fin (k i)))) ≠ ⟨j, hj⟩ := fun c => h (congrArg Subtype.val c)
      rw [of_apply, if_neg h', submatrix_apply]
      exact (if_neg h).symm
  let Y : Matrix (Σ i, Fin (k i)) B ℂ :=
    Matrix.of fun p b => I * (d1 (s p.1) b * g x (k p.1) p.2.val + d1 (t p.1) b * g x (k p.1) p.2.rev.val)
  have hD : M.toBlocks₂₂ = blockDiagonal' (fun i => N x (k i)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases h : i = j
    · subst h
      rw [blockDiagonal'_apply_eq]
      by_cases hab : a = b
      · subst hab; simp [toBlocks₂₂, M, N]
      · have hv : a.val ≠ b.val := fun c => hab (Fin.ext c)
        simp [toBlocks₂₂, M, N, Chain, chainRel, hab]
    · rw [blockDiagonal'_apply_ne _ _ _ h]
      have h' : ¬ j = i := fun c => h c.symm
      simp [toBlocks₂₂, M, Chain, chainRel, h, h']
  have hB : ∀ a (p : Σ i, Fin (k i)), M.toBlocks₁₂ a p
      = I * (d1 (s p.1) a * (if p.2.val = 0 then 1 else 0) + d1 (t p.1) a * (if p.2.val + 1 = k p.1 then 1 else 0)) := by
    intro a p
    have hex : ¬ ((s p.1 = a ∧ p.2.val = 0) ∧ (t p.1 = a ∧ p.2.val + 1 = k p.1)) := by
      rintro ⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩
      have := h1 p.1 (u1.trans u3.symm)
      omega
    have hm : M.toBlocks₁₂ a p = if (s p.1 = a ∧ p.2.val = 0) ∨ (t p.1 = a ∧ p.2.val + 1 = k p.1) then I else 0 := by
      simp [toBlocks₁₂, M, Chain, chainRel]
    rw [hm]
    unfold d1
    by_cases u : s p.1 = a ∧ p.2.val = 0
    · have v : ¬ (t p.1 = a ∧ p.2.val + 1 = k p.1) := fun v => hex ⟨u, v⟩
      rw [if_pos (Or.inl u), if_pos u.1, if_pos u.2]
      by_cases w : t p.1 = a
      · rw [if_neg (fun c => v ⟨w, c⟩)]; ring
      · rw [if_neg w]; ring
    · have z : (if s p.1 = a then (1 : ℂ) else 0) * (if p.2.val = 0 then 1 else 0) = 0 := by
        split_ifs <;> first | exact absurd ⟨by assumption, by assumption⟩ u | ring
      rw [z, zero_add]
      by_cases v : t p.1 = a ∧ p.2.val + 1 = k p.1
      · rw [if_pos (Or.inr v), if_pos v.1, if_pos v.2]; ring
      · rw [if_neg (not_or.2 ⟨u, v⟩)]
        split_ifs <;> first | exact absurd ⟨by assumption, by assumption⟩ v | ring
  have hC : M.toBlocks₂₁ = blockDiagonal' (fun i => N x (k i)) * Y := by
    ext ⟨i, j⟩ b
    have hs : M.toBlocks₂₁ ⟨i, j⟩ b = M.toBlocks₁₂ b ⟨i, j⟩ := by
      simp [toBlocks₂₁, toBlocks₁₂, M, SimpleGraph.adj_comm]
    have hr : (blockDiagonal' (fun i => N x (k i)) * Y) ⟨i, j⟩ b = ∑ l : Fin (k i), N x (k i) j l * Y ⟨i, l⟩ b := by
      rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
      · simp [blockDiagonal'_apply_eq]
      · intro c _ hc
        exact Finset.sum_eq_zero fun l _ => by rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hc), zero_mul]
      · simp
    have e : ∀ l : Fin (k i), N x (k i) j l * Y ⟨i, l⟩ b
        = I * d1 (s i) b * (N x (k i) j l * g x (k i) l.val) + I * d1 (t i) b * (N x (k i) j l * g x (k i) l.rev.val) := by
      intro l; simp only [Y, of_apply]; ring
    rw [hs, hB, hr]
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, N_g hx, N_g' hx]
    ring
  have hsch : M.det = (M.toBlocks₁₁ - M.toBlocks₁₂ * Y).det * (blockDiagonal' (fun i => N x (k i))).det := by
    have e : M = fromBlocks (M.toBlocks₁₁ - M.toBlocks₁₂ * Y) M.toBlocks₁₂ 0 (blockDiagonal' (fun i => N x (k i)))
        * fromBlocks 1 0 Y 1 := by
      rw [fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, sub_add_cancel]
      rw [← hC, ← hD, fromBlocks_toBlocks]
    conv_lhs => rw [e]
    rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, det_one, mul_one, mul_one]
  rw [hW, hsch, det_blocks, mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => det_N x (k i)
  congr 1
  ext a b
  have hA : M.toBlocks₁₁ a b = (if a = b then (x : ℂ) else 0)
      + ∑ i, (if k i = 0 then I * (d1 (s i) a * d1 (t i) b + d1 (t i) a * d1 (s i) b) else 0) := by
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_zero, add_zero]
      · simp [toBlocks₁₁, M]
      intro i _
      split_ifs with hk
      · have : ¬ (s i = a ∧ t i = a) := fun c => by
          have := h1 i (c.1.trans c.2.symm); omega
        unfold d1
        split_ifs with c1 c2 <;> first | (exact absurd ⟨by assumption, by assumption⟩ this) | ring
      · rfl
    · have hm : M.toBlocks₁₁ a b = if (∃ i, k i = 0 ∧ s i = a ∧ t i = b) ∨ (∃ i, k i = 0 ∧ s i = b ∧ t i = a)
          then I else 0 := by
        simp [toBlocks₁₁, M, Chain, chainRel, hab]
      rw [hm, if_neg hab, zero_add]
      by_cases hex : (∃ i, k i = 0 ∧ s i = a ∧ t i = b) ∨ (∃ i, k i = 0 ∧ s i = b ∧ t i = a)
      · rw [if_pos hex]
        obtain ⟨i, hk, hi⟩ : ∃ i, k i = 0 ∧ ((s i = a ∧ t i = b) ∨ (s i = b ∧ t i = a)) := by
          rcases hex with ⟨i, hk, hi⟩ | ⟨i, hk, hi⟩
          · exact ⟨i, hk, Or.inl hi⟩
          · exact ⟨i, hk, Or.inr hi⟩
        rw [Finset.sum_eq_single i]
        · rcases hi with ⟨u, v⟩ | ⟨u, v⟩ <;> simp [hk, d1, u, v, hab, Ne.symm hab]
        · intro j _ hj
          split_ifs with hkj
          · have n1 : ¬ (s j = a ∧ t j = b) := fun c => hj <| h2 j i hkj hk <| by
              rcases hi with ⟨u, v⟩ | ⟨u, v⟩
              · exact Or.inl ⟨c.1.trans u.symm, c.2.trans v.symm⟩
              · exact Or.inr ⟨c.1.trans v.symm, c.2.trans u.symm⟩
            have n2 : ¬ (t j = a ∧ s j = b) := fun c => hj <| h2 j i hkj hk <| by
              rcases hi with ⟨u, v⟩ | ⟨u, v⟩
              · exact Or.inr ⟨c.2.trans v.symm, c.1.trans u.symm⟩
              · exact Or.inl ⟨c.2.trans u.symm, c.1.trans v.symm⟩
            unfold d1
            split_ifs <;> first
              | (exact absurd ⟨by assumption, by assumption⟩ n1)
              | (exact absurd ⟨by assumption, by assumption⟩ n2)
              | ring
          · rfl
        · simp
      · rw [if_neg hex, Finset.sum_eq_zero]
        intro i _
        split_ifs with hk
        · have n1 : ¬ (s i = a ∧ t i = b) := fun c => hex (Or.inl ⟨i, hk, c⟩)
          have n2 : ¬ (t i = a ∧ s i = b) := fun c => hex (Or.inr ⟨i, hk, c.2, c.1⟩)
          unfold d1
          split_ifs <;> first
            | (exact absurd ⟨by assumption, by assumption⟩ n1)
            | (exact absurd ⟨by assumption, by assumption⟩ n2)
            | ring
        · rfl
  have hBY : (M.toBlocks₁₂ * Y) a b = ∑ i, ∑ j : Fin (k i), M.toBlocks₁₂ a ⟨i, j⟩ * Y ⟨i, j⟩ b := by
    rw [mul_apply, Fintype.sum_sigma]
  rw [Matrix.sub_apply, hA, hBY, of_apply, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hB, Y, of_apply, T]
  rcases Nat.eq_zero_or_pos (k i) with hk | hk
  · have : IsEmpty (Fin (k i)) := by rw [hk]; infer_instance
    rw [if_pos hk]
    simp [hk, al, be, S]
    ring
  · obtain ⟨m, hm⟩ : ∃ m, k i = m + 1 := ⟨k i - 1, by omega⟩
    rw [if_neg (by omega), zero_sub]
    have key : ∀ m, m = k i → ∀ f : Fin m → ℂ, ∀ h0 : 0 < m,
        (∑ j : Fin m, (if j.val = 0 then f j else 0)) = f ⟨0, h0⟩ ∧
        (∑ j : Fin m, (if j.val + 1 = m then f j else 0)) = f ⟨m - 1, by omega⟩ := by
      intro m _ f h0
      constructor
      · rw [Finset.sum_eq_single ⟨0, h0⟩]
        · simp
        · intro c _ hc; rw [if_neg (fun e => hc (Fin.ext e))]
        · simp
      · rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
        · rw [if_pos (by simp only; omega)]
        · intro c _ hc; rw [if_neg (fun e => hc (Fin.ext (by simp only; omega)))]
        · simp
    set f : Fin (k i) → ℂ := fun j => d1 (s i) b * g x (k i) j.val + d1 (t i) b * g x (k i) j.rev.val with hf
    have e : ∀ j : Fin (k i), I * (d1 (s i) a * (if j.val = 0 then 1 else 0)
          + d1 (t i) a * (if j.val + 1 = k i then 1 else 0))
          * (I * (d1 (s i) b * g x (k i) j.val + d1 (t i) b * g x (k i) j.rev.val))
        = -(d1 (s i) a * (if j.val = 0 then f j else 0)) - d1 (t i) a * (if j.val + 1 = k i then f j else 0) := by
      intro j
      have q : ∀ (c : Prop) [Decidable c], (if c then f j else 0) = (if c then 1 else 0) * f j := by
        intro c _; split_ifs <;> simp
      rw [q, q]
      simp only [hf]
      linear_combination ((d1 (s i) a * (if j.val = 0 then 1 else 0) + d1 (t i) a * (if j.val + 1 = k i then 1 else 0))
          * (d1 (s i) b * g x (k i) j.val + d1 (t i) b * g x (k i) j.rev.val)) * I_mul_I
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, (key _ rfl f hk).1, (key _ rfl f hk).2]
    have g0 : g x (k i) 0 = al x (k i) := by simp [g, al]
    have g1 : g x (k i) (k i - 1) = be x (k i) := by
      have u1 : k i - (k i - 1) + 1 = 2 := by omega
      have u2 : I * (-I) ^ (k i) = (-I) ^ (k i - 1) := by
        have u3 : k i - 1 = m := by omega
        rw [u3, hm, pow_succ]
        linear_combination (-(-I) ^ m) * I_mul_I
      simp only [g, be, u1, u2, S_two, ofReal_one, mul_one]
    have r0 : k i - (0 + 1) = k i - 1 := by omega
    have r1 : k i - (k i - 1 + 1) = 0 := by omega
    simp only [hf, Fin.val_rev, r0, r1, g0, g1]
    ring

/-! ### Identities for S -/

theorem cass (x : ℝ) : ∀ a, S x (a + 2) ^ 2 - x * S x (a + 2) * S x (a + 1) - S x (a + 1) ^ 2 = (-1) ^ a
  | 0 => by simp [S]
  | (a + 1) => by
    have h := cass x a
    rw [show a + 1 + 2 = (a + 1) + 2 from rfl, S_rec x (a + 1), pow_succ]
    linear_combination (-1) * h

theorem om_sq (a : ℕ) : om a ^ 2 = (-1) ^ a := by
  unfold om
  rw [neg_sq, ← pow_mul, mul_comm, pow_mul, neg_sq, I_sq]

theorem om_mul (a b : ℕ) : om a * om b = -om (a + b) := by
  unfold om; rw [pow_add]; ring

theorem om_cass (x : ℝ) (a : ℕ) : om a ^ 2
    = (S x (a + 2) : ℂ) ^ 2 - x * S x (a + 2) * S x (a + 1) - (S x (a + 1) : ℂ) ^ 2 := by
  rw [om_sq]; exact_mod_cast (cass x a).symm

/-- `F_{a+b}` in terms of the values at `a`, `b` -/
theorem S_add1 (x : ℝ) (a b : ℕ) : S x (a + b + 1)
    = S x (a + 1) * S x (b + 2) + S x (a + 2) * S x (b + 1) - x * S x (a + 1) * S x (b + 1) := by
  cases b with
  | zero => simp [S]
  | succ c =>
    have h := S_add x a c
    rw [show a + (c + 1) + 1 = a + c + 2 by ring, h, show c + 1 + 2 = (c + 1) + 2 from rfl, S_rec x (c + 1)]
    ring

theorem S_c (x : ℝ) (a : ℕ) : (S x a : ℂ) = S x (a + 2) - x * S x (a + 1) := by
  rw [S_rec]; push_cast; ring

theorem be_om (x : ℝ) {a : ℕ} (ha : 1 ≤ a) : be x (a - 1) = om a / (S x (a + 1) : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  have : I * (-I) ^ m = om (m + 1) := by unfold om; rw [pow_succ]; ring
  simp only [be, Nat.add_sub_cancel, this]

theorem al_S (x : ℝ) {a : ℕ} (ha : 1 ≤ a) : al x (a - 1) = (S x a : ℂ) / (S x (a + 1) : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  simp only [al, Nat.add_sub_cancel]

theorem S_ne {x : ℝ} (hx : 0 < x) {a : ℕ} (ha : 1 ≤ a) : (S x (a + 1) : ℂ) ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  exact_mod_cast (S_pos hx m).ne'

theorem pred2 {a : ℕ} (ha : 1 ≤ a) : a - 1 + 2 = a + 1 := by omega

/-! ### The interfaces -/

theorem valCyc : ValCyc := by
  intro x hx
  constructor
  · intro l hl
    have h := chain_det (B := Fin 1) (fun _ : Fin 1 => l - 1) (fun _ => 0) (fun _ => 0)
      (fun _ _ => by omega) (fun i j _ _ _ => Subsingleton.elim i j) hx
    rw [cyc1, h]
    have hl1 : 1 ≤ l := by omega
    have p := S_ne hx hl1
    simp only [det_fin_one, of_apply, Fin.sum_univ_one, Fin.prod_univ_one, T, d1, if_true, pred2 hl1,
      al_S x hl1, be_om x hl1]
    have q : S x (l + 2) = x * S x (l + 1) + S x l := S_rec x l
    rw [zc, q]
    push_cast
    field_simp
    ring
  · intro a b ha hb hab
    have h := chain_det (B := Fin 2) ![a - 1, b - 1] (fun _ => 0) (fun _ => 1)
      (fun _ h => absurd h (by decide)) (fun i j hi hj _ => by
        fin_cases i <;> fin_cases j <;> simp_all <;> omega) hx
    rw [cyc2, h]
    have p1 := S_ne hx ha
    have p2 := S_ne hx hb
    have n10 : (1 : Fin 2) ≠ 0 := by decide
    have n01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [det_fin_two, of_apply, Fin.sum_univ_two, Fin.prod_univ_two, T, d1, if_true, n10, n01, if_false,
      cons_val_zero, cons_val_one, pred2 ha, pred2 hb, al_S x ha, al_S x hb, be_om x ha, be_om x hb]
    have e1 : S x (a + b + 2) = S x (a + 2) * S x (b + 2) + S x (a + 1) * S x (b + 1) := S_add x a b
    have e2 := S_add1 x a b
    have e3 : S x (a + b) = S x (a + b + 2) - x * S x (a + b + 1) := by rw [S_rec]; ring
    have m := om_mul a b
    have o : om (a + b) = -(om a * om b) := by rw [m]; ring
    rw [zc, o, e3, e1, e2]
    push_cast
    rw [S_c x a, S_c x b]
    simp only [mul_zero, add_zero, zero_add, mul_one, one_mul, zero_mul]
    field_simp
    linear_combination (-(S x (b + 1) : ℂ) ^ 2) * om_cass x a + (-(S x (a + 1) : ℂ) ^ 2) * om_cass x b

theorem valTheta : ValTheta := by
  intro x hx a b c ha hb hc
  have hb1 : 1 ≤ b := by omega
  have hc1 : 1 ≤ c := by omega
  have h := chain_det (B := Fin 2) ![a - 1, b - 1, c - 1] (fun _ => 0) (fun _ => 1)
    (fun _ h => absurd h (by decide)) (fun i j hi hj _ => by
      fin_cases i <;> fin_cases j <;> simp_all <;> omega) hx
  rw [theta, h]
  have p1 := S_ne hx ha
  have p2 := S_ne hx hb1
  have p3 := S_ne hx hc1
  have n10 : (1 : Fin 2) ≠ 0 := by decide
  have n01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [det_fin_two, of_apply, Fin.sum_univ_three, Fin.prod_univ_three, T, d1, if_true, n10, n01, if_false,
    cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, pred2 ha, pred2 hb1, pred2 hc1,
    al_S x ha, al_S x hb1, al_S x hc1, be_om x ha, be_om x hb1, be_om x hc1]
  have e1 : S x (a + b + 2) = S x (a + 2) * S x (b + 2) + S x (a + 1) * S x (b + 1) := S_add x a b
  have e2 := S_add1 x a b
  have e3 : S x (a + b) = S x (a + b + 2) - x * S x (a + b + 1) := by rw [S_rec]; ring
  have f1 : S x (a + b + c + 1) = S x (a + b + 2) * S x (c + 1) + S x (a + b + 1) * S x c := by
    obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
    exact S_add x (a + b) m
  have f2 : S x (a + b + c) = S x (a + b + 1) * S x (c + 1) + S x (a + b) * S x c := by
    obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, a + b = j + 1 := ⟨a + b - 1, by omega⟩
    rw [hj, show j + 1 + (m + 1) = j + m + 2 by ring]
    exact S_add x j m
  have f3 : S x (a + b + c - 1) = S x (a + b + c + 1) - x * S x (a + b + c) := by
    have := S_rec x (a + b + c - 1)
    rw [show a + b + c - 1 + 2 = a + b + c + 1 by omega, show a + b + c - 1 + 1 = a + b + c by omega] at this
    rw [this]; ring
  have f4 : S x (c - 1) = S x (c + 1) - x * S x c := by
    have := S_rec x (c - 1)
    rw [show c - 1 + 2 = c + 1 by omega, show c - 1 + 1 = c by omega] at this
    rw [this]; ring
  have oab : om (a + b) = -(om a * om b) := by rw [om_mul]; ring
  have oac : om (a + c) = -(om a * om c) := by rw [om_mul]; ring
  have obc : om (b + c) = -(om b * om c) := by rw [om_mul]; ring
  rw [thetaW, oab, oac, obc, f3, f4, f1, f2, e3, e1, e2]
  push_cast
  rw [S_c x a, S_c x b, S_c x c]
  simp only [mul_zero, add_zero, zero_add, mul_one, one_mul, zero_mul]
  field_simp
  linear_combination (-((S x (b + 1) : ℂ) * S x (c + 1)) ^ 2) * om_cass x a
    + (-((S x (a + 1) : ℂ) * S x (c + 1)) ^ 2) * om_cass x b + (-((S x (a + 1) : ℂ) * S x (b + 1)) ^ 2) * om_cass x c

theorem valTwo : ValTwo := by
  intro x hx r s hr hs
  have hr1 : 1 ≤ r := by omega
  have hs1 : 1 ≤ s := by omega
  have p1 := S_ne hx hr1
  have p2 := S_ne hx hs1
  have e1 : S x (r + s + 2) = S x (r + 2) * S x (s + 2) + S x (r + 1) * S x (s + 1) := S_add x r s
  have e2 := S_add1 x r s
  constructor
  · have h := chain_det (B := Fin 1) ![r - 1, s - 1] (fun _ => 0) (fun _ => 0)
      (fun i _ => by fin_cases i <;> simp <;> omega) (fun i j hi hj _ => by
        fin_cases i <;> fin_cases j <;> simp_all <;> omega) hx
    rw [fig8, h]
    simp only [det_fin_one, of_apply, Fin.sum_univ_two, Fin.prod_univ_two, T, d1, if_true,
      cons_val_zero, cons_val_one, pred2 hr1, pred2 hs1, al_S x hr1, al_S x hs1, be_om x hr1, be_om x hs1]
    have u1 : r + s + 1 - r = s + 1 := by omega
    have u2 : r + s + 1 - s = r + 1 := by omega
    have u3 : r + s + 1 - r - s = 1 := by omega
    have s1 : S x 1 = 0 := by simp [S]
    rw [twoW, u3, u1, u2, s1, zc, zc, e2]
    push_cast
    rw [S_c x r, S_c x s]
    field_simp
    ring
  · intro d hd
    have h := chain_det (B := Fin 2) ![r - 1, s - 1, d - 1] ![0, 1, 0] ![0, 1, 1]
      (fun i hi => by
        fin_cases i
        · simp; omega
        · simp; omega
        · exact absurd hi (by decide)) (fun i j hi hj _ => by
        fin_cases i <;> fin_cases j <;> simp_all <;> omega) hx
    rw [dumb, h]
    have p3 := S_ne hx hd
    have n10 : (1 : Fin 2) ≠ 0 := by decide
    have n01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [det_fin_two, of_apply, Fin.sum_univ_three, Fin.prod_univ_three, T, d1, if_true, n10, n01, if_false,
      cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, pred2 hr1, pred2 hs1, pred2 hd,
      al_S x hr1, al_S x hs1, al_S x hd, be_om x hr1, be_om x hs1, be_om x hd]
    have f1 : S x (r + s + d + 1) = S x (r + s + 2) * S x (d + 1) + S x (r + s + 1) * S x d := by
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      exact S_add x (r + s) m
    have u1 : r + s + d + 1 - r = s + d + 1 := by omega
    have u2 : r + s + d + 1 - s = r + d + 1 := by omega
    have u3 : r + s + d + 1 - r - s = d + 1 := by omega
    rw [twoW, u3, u1, u2, f1, e1, e2, S_add1 x s d, S_add1 x r d, zc, zc]
    push_cast
    rw [S_c x r, S_c x s, S_c x d]
    simp only [mul_zero, add_zero, zero_add, mul_one, one_mul, zero_mul]
    field_simp
    linear_combination (-((S x (r + 1) : ℂ) * S x (s + 1))) * om_cass x d

end Bic.BicVal

end

section

/-! Package P3: embedded models satisfy the abstract definitions `IsCyc`, `IsTwo`, `IsTheta`. -/

namespace Bic.Core
open Bic Finset

section
variable {B ι : Type} {k : ι → ℕ} {s t : ι → B}

/-- position `m` along chain `i`: `0` is the start, `1 .. k i` the interior, then the end -/
def node (k : ι → ℕ) (s t : ι → B) (i : ι) (m : ℕ) : B ⊕ Σ i, Fin (k i) :=
  if m = 0 then .inl (s i) else if h : m - 1 < k i then .inr ⟨i, ⟨m - 1, h⟩⟩ else .inl (t i)

theorem node_zero (i : ι) : node k s t i 0 = .inl (s i) := by simp [node]
theorem node_last (i : ι) : node k s t i (k i + 1) = .inl (t i) := by simp [node]
theorem node_int (i : ι) (j : Fin (k i)) : node k s t i (j.val + 1) = .inr ⟨i, j⟩ := by simp [node]

theorem adj_int {i : ι} {j : Fin (k i)} {u : B ⊕ Σ i, Fin (k i)} (h : (Chain k s t).Adj (.inr ⟨i, j⟩) u) :
    u = node k s t i j.val ∨ u = node k s t i (j.val + 2) := by
  obtain ⟨-, h | h⟩ := h
  · rcases u with b | ⟨i', j'⟩
    · exact h.elim
    · obtain ⟨h1, h2⟩ := h
      dsimp at h1 h2
      subst h1
      right
      rw [show j.val + 2 = j'.val + 1 by omega, node_int]
  · rcases u with b | ⟨i', j'⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp at h1 h2
        left; rw [h2, node_zero, h1]
      · dsimp at h1 h2
        right; rw [show j.val + 2 = k i + 1 by omega, node_last, h1]
    · obtain ⟨h1, h2⟩ := h
      dsimp at h1 h2
      subst h1
      left
      rw [h2, node_int]

/-- chain `i` lies entirely in `K` -/
def Live (k : ι → ℕ) (s t : ι → B) (K : Finset (B ⊕ Σ i, Fin (k i))) (i : ι) : Prop := ∀ m, m ≤ k i + 1 → node k s t i m ∈ K

/-- vertex set of the union of the chains in `L` -/
noncomputable def vset [Fintype B] [Fintype ι] (k : ι → ℕ) (s t : ι → B) (L : Finset ι) : Finset (B ⊕ Σ i, Fin (k i)) := by
  classical
  exact univ.filter (Sum.elim (fun b => ∃ i ∈ L, s i = b ∨ t i = b) (fun p => p.1 ∈ L))

theorem mem_inl [Fintype B] [Fintype ι] {L : Finset ι} {b : B} :
    (Sum.inl b : B ⊕ Σ i, Fin (k i)) ∈ vset k s t L ↔ ∃ i ∈ L, s i = b ∨ t i = b := by
  classical
  simp [vset]
theorem mem_inr [Fintype B] [Fintype ι] {L : Finset ι} {p : Σ i, Fin (k i)} :
    (Sum.inr p : B ⊕ Σ i, Fin (k i)) ∈ vset k s t L ↔ p.1 ∈ L := by
  classical
  simp [vset]

/-- every end of a chain of `L` carries a loop of `L` or two chains of `L` -/
def Closed (s t : ι → B) (L : Finset ι) : Prop := ∀ i ∈ L, ∀ b, s i = b ∨ t i = b →
  (∃ j ∈ L, s j = b ∧ t j = b) ∨ (∃ j ∈ L, ∃ j' ∈ L, j ≠ j' ∧ (s j = b ∨ t j = b) ∧ (s j' = b ∨ t j' = b))

/-- The 2-core lemma: a set of minimum degree two in `Chain k s t` is a closed union of whole chains. -/
theorem two_core [Fintype B] [Fintype ι] (K : Finset (B ⊕ Σ i, Fin (k i)))
    (hK : ∀ v ∈ K, ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ (Chain k s t).Adj v a ∧ (Chain k s t).Adj v b) :
    ∃ L : Finset ι, K = vset k s t L ∧ Closed s t L ∧
      ∀ i, k i = 0 → Sum.inl (s i) ∈ K → Sum.inl (t i) ∈ K → i ∈ L := by
  classical
  have step : ∀ i m, 1 ≤ m → m ≤ k i → node k s t i m ∈ K → node k s t i (m - 1) ∈ K ∧ node k s t i (m + 1) ∈ K := by
    intro i m h1 h2 hm
    obtain ⟨j, rfl⟩ : ∃ j : Fin (k i), m = j.val + 1 := ⟨⟨m - 1, by omega⟩, by dsimp; omega⟩
    rw [node_int] at hm
    obtain ⟨a, ha, b, hb, hab, va, vb⟩ := hK _ hm
    rw [show j.val + 1 - 1 = j.val by omega, show j.val + 1 + 1 = j.val + 2 by ring]
    rcases adj_int va with rfl | rfl <;> rcases adj_int vb with rfl | rfl
    · exact (hab rfl).elim
    · exact ⟨ha, hb⟩
    · exact ⟨hb, ha⟩
    · exact (hab rfl).elim
  have live : ∀ i (j : Fin (k i)), (Sum.inr ⟨i, j⟩ : B ⊕ Σ i, Fin (k i)) ∈ K → Live k s t K i := by
    intro i j hj
    have hj' : node k s t i (j.val + 1) ∈ K := by rwa [node_int]
    have down : ∀ d, d ≤ j.val + 1 → node k s t i (j.val + 1 - d) ∈ K := by
      intro d
      induction d with
      | zero => intro _; exact hj'
      | succ d ih =>
        intro hd
        have := (step i (j.val + 1 - d) (by omega) (by omega) (ih (by omega))).1
        rwa [show j.val + 1 - (d + 1) = j.val + 1 - d - 1 by omega]
    have up : ∀ d, j.val + 1 + d ≤ k i + 1 → node k s t i (j.val + 1 + d) ∈ K := by
      intro d
      induction d with
      | zero => intro _; exact hj'
      | succ d ih =>
        intro hd
        exact (step i (j.val + 1 + d) (by omega) (by omega) (ih (by omega))).2
    intro m hm
    rcases le_total m (j.val + 1) with h | h
    · have := down (j.val + 1 - m) (by omega)
      rwa [show j.val + 1 - (j.val + 1 - m) = m by omega] at this
    · have := up (m - (j.val + 1)) (by omega)
      rwa [show j.val + 1 + (m - (j.val + 1)) = m by omega] at this
  have live0 : ∀ i, k i = 0 → Sum.inl (s i) ∈ K → Sum.inl (t i) ∈ K → Live k s t K i := by
    intro i h0 hs ht m hm
    rcases (show m = 0 ∨ m = k i + 1 by omega) with rfl | rfl
    · rwa [node_zero]
    · rwa [node_last]
  have nbr : ∀ b, Sum.inl b ∈ K → ∀ a ∈ K, (Chain k s t).Adj (.inl b) a →
      ∃ i, Live k s t K i ∧ ((s i = b ∧ a = node k s t i 1) ∨ (t i = b ∧ a = node k s t i (k i))) := by
    intro b hb a ha hadj
    rcases a with c | ⟨i, j⟩
    · have one : ∀ i, k i = 0 → node k s t i 1 = .inl (t i) ∧ node k s t i (k i) = .inl (s i) := by
        intro i h0
        refine ⟨?_, by rw [h0, node_zero]⟩
        rw [show 1 = k i + 1 by omega, node_last]
      obtain ⟨-, h | h⟩ := hadj
      · obtain ⟨i, h0, rfl, rfl⟩ := h
        exact ⟨i, live0 i h0 hb ha, Or.inl ⟨rfl, (one i h0).1.symm⟩⟩
      · obtain ⟨i, h0, rfl, rfl⟩ := h
        exact ⟨i, live0 i h0 ha hb, Or.inr ⟨rfl, (one i h0).2.symm⟩⟩
    · refine ⟨i, live i j ha, ?_⟩
      obtain ⟨-, h | h⟩ := hadj
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp at h1 h2
          refine Or.inl ⟨h1, ?_⟩
          rw [show 1 = j.val + 1 by omega, node_int]
        · dsimp at h1 h2
          refine Or.inr ⟨h1, ?_⟩
          rw [← h2, node_int]
      · exact h.elim
  have ends : ∀ i, Live k s t K i → ∀ b, s i = b ∨ t i = b → Sum.inl b ∈ K := by
    intro i hi b hb
    rcases hb with rfl | rfl
    · rw [← node_zero (k := k) (t := t)]; exact hi 0 (by omega)
    · rw [← node_last (k := k) (s := s)]; exact hi _ le_rfl
  let L : Finset ι := univ.filter (Live k s t K)
  have hL : ∀ i, i ∈ L ↔ Live k s t K i := fun i => by simp [L]
  have atb : ∀ b, Sum.inl b ∈ K → ∃ i ∈ L, (s i = b ∨ t i = b) ∧
      ((s i = b ∧ t i = b) ∨ ∃ j ∈ L, i ≠ j ∧ (s j = b ∨ t j = b)) := by
    intro b hb
    obtain ⟨a, ha, c, hc, hac, va, vc⟩ := hK _ hb
    obtain ⟨i, hi, hia⟩ := nbr b hb a ha va
    obtain ⟨j, hj, hjc⟩ := nbr b hb c hc vc
    have inc : s i = b ∨ t i = b := hia.imp And.left And.left
    refine ⟨i, (hL i).2 hi, inc, ?_⟩
    by_cases h : i = j
    · subst h
      left
      rcases hia with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hjc with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact (hac (h2.trans h4.symm)).elim
      · exact ⟨h1, h3⟩
      · exact ⟨h3, h1⟩
      · exact (hac (h2.trans h4.symm)).elim
    · exact Or.inr ⟨j, (hL j).2 hj, h, hjc.imp And.left And.left⟩
  refine ⟨L, ?_, ?_, ?_⟩
  · ext u
    rcases u with b | ⟨i, j⟩
    · rw [mem_inl]
      constructor
      · intro hb
        obtain ⟨i, hi, h, -⟩ := atb b hb
        exact ⟨i, hi, h⟩
      · rintro ⟨i, hi, h⟩
        exact ends i ((hL i).1 hi) b h
    · rw [mem_inr, hL]
      constructor
      · exact live i j
      · intro h
        have := h (j.val + 1) (by have := j.isLt; dsimp only; omega)
        rwa [node_int] at this
  · intro i hi b hb
    obtain ⟨j, hj, hjb, h | ⟨j', hj', hne, hj'b⟩⟩ := atb b (ends i ((hL i).1 hi) b hb)
    · exact Or.inl ⟨j, hj, h⟩
    · exact Or.inr ⟨j, hj, j', hj', hne, hjb, hj'b⟩
  · intro i h0 hs ht
    exact (hL i).2 (live0 i h0 hs ht)
end

/-- a choice of chains of a model is again an induced model -/
theorem sub {B ι B' ι' : Type} [Fintype B] [Fintype ι] [Fintype B'] [Fintype ι']
    (k : ι → ℕ) (s t : ι → B) (k' : ι' → ℕ) (s' t' : ι' → B') (f : B' → B) (e : ι' → ι)
    (hf : Function.Injective f) (he : Function.Injective e) (hk : ∀ i, k' i = k (e i))
    (hs : ∀ i, s (e i) = f (s' i)) (ht : ∀ i, t (e i) = f (t' i))
    (h0 : ∀ i a b, a ≠ b → k i = 0 → s i = f a → t i = f b → ∃ i', e i' = i)
    (hB : ∀ b, ∃ i, s' i = b ∨ t' i = b) (L : Finset ι) (hL : ∀ i, i ∈ L ↔ ∃ i', e i' = i) :
    ∃ ψ : Chain k' s' t' ↪g Chain k s t, rng ψ = vset k s t L := by
  classical
  let g : (B' ⊕ Σ i, Fin (k' i)) → (B ⊕ Σ i, Fin (k i)) :=
    Sum.map f (fun p => ⟨e p.1, Fin.cast (hk p.1) p.2⟩)
  have ginj : Function.Injective g := by
    refine Function.Injective.sumMap hf ?_
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := he h1
    have h3 := congrArg Fin.val (eq_of_heq h2)
    simp only [Fin.val_cast] at h3
    rw [Fin.ext h3]
  have grel : ∀ u v, u ≠ v → (chainRel k s t (g u) (g v) ↔ chainRel k' s' t' u v) := by
    intro u v huv
    rcases u with a | ⟨i, x⟩ <;> rcases v with b | ⟨j, y⟩ <;> simp only [g, Sum.map_inl, Sum.map_inr, chainRel]
    · constructor
      · rintro ⟨i, hi, hsi, hti⟩
        obtain ⟨i', rfl⟩ := h0 i a b (fun h => huv (congrArg _ h)) hi hsi hti
        exact ⟨i', by rw [hk, hi], hf (by rw [← hs, hsi]), hf (by rw [← ht, hti])⟩
      · rintro ⟨i, hi, hsi, hti⟩
        exact ⟨e i, by rw [← hk, hi], by rw [hs, hsi], by rw [ht, hti]⟩
    · rw [hs, ht, hf.eq_iff, hf.eq_iff, Fin.val_cast, ← hk]
    · simp only [Fin.val_cast, he.eq_iff]
  let ψ : Chain k' s' t' ↪g Chain k s t :=
    { toFun := g
      inj' := ginj
      map_rel_iff' := by
        intro u v
        simp only [Chain, SimpleGraph.fromRel_adj, Function.Embedding.coeFn_mk]
        rw [ginj.ne_iff]
        exact and_congr_right fun h => or_congr (grel u v h) (grel v u h.symm) }
  refine ⟨ψ, ?_⟩
  ext u
  simp only [rng, mem_map, mem_univ, true_and]
  change (∃ v, g v = u) ↔ _
  constructor
  · rintro ⟨v, rfl⟩
    rcases v with b | ⟨i, x⟩
    · simp only [g, Sum.map_inl]
      obtain ⟨i, hi⟩ := hB b
      refine mem_inl.2 ⟨e i, (hL _).2 ⟨i, rfl⟩, ?_⟩
      rw [hs, ht]
      exact hi.imp (congrArg f) (congrArg f)
    · exact mem_inr.2 ((hL _).2 ⟨i, rfl⟩)
  · intro hu
    rcases u with b | ⟨i, x⟩
    · obtain ⟨i, hi, h⟩ := mem_inl.1 hu
      obtain ⟨i', rfl⟩ := (hL i).1 hi
      rw [hs, ht] at h
      rcases h with h | h
      · exact ⟨.inl (s' i'), by simp only [g, Sum.map_inl, h]⟩
      · exact ⟨.inl (t' i'), by simp only [g, Sum.map_inl, h]⟩
    · obtain ⟨i', rfl⟩ := (hL i).1 (mem_inr.1 hu)
      exact ⟨.inr ⟨i', Fin.cast (hk i').symm x⟩, by simp [g]⟩

section
variable {V : Type} (G : SimpleGraph V)

theorem rng_card {U : Type} [Fintype U] {H : SimpleGraph U} (φ : H ↪g G) : (rng φ).card = Fintype.card U := by
  simp [rng]

theorem card_chain {B ι : Type} [Fintype B] [Fintype ι] (k : ι → ℕ) :
    Fintype.card (B ⊕ Σ i, Fin (k i)) = Fintype.card B + ∑ i, k i := by
  simp [Fintype.card_sum, Fintype.card_sigma]

theorem rng_comp {U U' : Type} [Fintype U] [Fintype U'] {H : SimpleGraph U} {H' : SimpleGraph U'} (ψ : H' ↪g H) (φ : H ↪g G) :
    rng (ψ.trans φ) = (rng ψ).map φ.toEmbedding := by
  unfold rng
  rw [map_map]
  rfl

variable [DecidableEq V]

/-- deleting a vertex of an embedded model leaves a closed union of chains, up to peeling -/
theorem del (hP : PeelCore) {B ι : Type} [Fintype B] [Fintype ι] {k : ι → ℕ} {s t : ι → B}
    (φ : Chain k s t ↪g G) (z : V) (hz : z ∈ rng φ) :
    ∃ z0, ∃ L : Finset ι, z0 ∉ vset k s t L ∧ Closed s t L ∧
      (∀ i, k i = 0 → Sum.inl (s i) ∈ vset k s t L → Sum.inl (t i) ∈ vset k s t L → i ∈ L) ∧
      Peel G ((vset k s t L).map φ.toEmbedding) ((rng φ).erase z) := by
  classical
  obtain ⟨z0, -, hz0⟩ := mem_map.1 hz
  obtain ⟨K0, hsub, hpeel, hdeg⟩ := hP V G ((rng φ).erase z)
  let K1 := univ.filter (fun u => φ u ∈ K0)
  have back : ∀ a ∈ K0, ∃ u ∈ K1, φ u = a := by
    intro a ha
    obtain ⟨u, -, hu⟩ := mem_map.1 (mem_of_mem_erase (hsub ha))
    have hu' : φ u = a := hu
    exact ⟨u, mem_filter.2 ⟨mem_univ _, by rw [hu']; exact ha⟩, hu'⟩
  have hmap : K1.map φ.toEmbedding = K0 := by
    ext a
    rw [mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (mem_filter.1 hu).2
    · intro ha
      exact back a ha
  obtain ⟨L, hL, hc, h0⟩ := two_core (k := k) (s := s) (t := t) K1 (by
    intro v hv
    obtain ⟨a, ha, b, hb, hab, va, vb⟩ := hdeg _ (mem_filter.1 hv).2
    obtain ⟨a', ha', rfl⟩ := back a ha
    obtain ⟨b', hb', rfl⟩ := back b hb
    exact ⟨a', ha', b', hb', fun h => hab (by rw [h]), φ.map_adj_iff.1 va, φ.map_adj_iff.1 vb⟩)
  refine ⟨z0, L, ?_, hc, ?_, ?_⟩
  · rw [← hL]
    intro h
    have h' : φ z0 ∈ K0 := (mem_filter.1 h).2
    have e : φ z0 = z := hz0
    rw [e] at h'
    exact (mem_erase.1 (hsub h')).1 rfl
  · rw [← hL]; exact h0
  · rw [← hL, hmap]; exact hpeel

/-- if the surviving chains are all chains, nothing was deleted -/
theorem not_all {B ι : Type} [Fintype B] [Fintype ι] {k : ι → ℕ} {s t : ι → B} (L : Finset ι) (z0 : B ⊕ Σ i, Fin (k i))
    (hz : z0 ∉ vset k s t L) (hB : ∀ b, ∃ i, s i = b ∨ t i = b) (h : ∀ i, i ∈ L) : False := by
  apply hz
  rcases z0 with b | p
  · obtain ⟨i, hi⟩ := hB b
    exact mem_inl.2 ⟨i, h i, hi⟩
  · exact mem_inr.2 (h _)

theorem vset_empty {B ι : Type} [Fintype B] [Fintype ι] (k : ι → ℕ) (s t : ι → B) : vset k s t ∅ = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro (b | p) h
  · obtain ⟨i, hi, -⟩ := mem_inl.1 h
    simp at hi
  · exact notMem_empty _ (mem_inr.1 h)

theorem cyc1_isCyc (hW : WEmb) (hP : PeelCore) (hV : ValCyc) (l : ℕ) (hl : 3 ≤ l) (φ : cyc1 l ↪g G) :
    IsCyc G (rng φ) l := by
  have hcard : (rng φ).card = l := by
    rw [rng_card, card_chain]; simp; omega
  refine ⟨hl, hcard, fun x hx => ?_, fun z hz => ?_⟩
  · rw [show rng φ = univ.map φ.toEmbedding from rfl, hW _ _ _ G φ univ x]
    exact (hV x hx).1 l hl
  · obtain ⟨z0, L, hz0, -, -, hp⟩ := del G hP φ z hz
    have : L = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro i hi
      refine not_all L z0 hz0 (fun b => ⟨0, Or.inl (Subsingleton.elim _ _)⟩) (fun j => ?_)
      rwa [Subsingleton.elim j i]
    rw [this, vset_empty] at hp
    simpa using hp

/-- a closed set of chains without loops which is not empty has at least two chains -/
theorem two_of_closed {B ι : Type} {s t : ι → B} {L : Finset ι} (hc : Closed s t L) (hl : ∀ i, s i ≠ t i)
    (i : ι) (hi : i ∈ L) : ∃ j ∈ L, j ≠ i := by
  rcases hc i hi (s i) (Or.inl rfl) with ⟨j, -, h1, h2⟩ | ⟨j, hj, j', hj', hne, -⟩
  · exact (hl j (h1.trans h2.symm)).elim
  · by_cases h : j = i
    · exact ⟨j', hj', fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨j, hj, h⟩

theorem cyc2_isCyc (hW : WEmb) (hP : PeelCore) (hV : ValCyc) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hl : 3 ≤ a + b)
    (φ : cyc2 a b ↪g G) : IsCyc G (rng φ) (a + b) := by
  have hcard : (rng φ).card = a + b := by
    rw [rng_card, card_chain]; simp; omega
  refine ⟨hl, hcard, fun x hx => ?_, fun z hz => ?_⟩
  · rw [show rng φ = univ.map φ.toEmbedding from rfl, hW _ _ _ G φ univ x]
    exact (hV x hx).2 a b ha hb hl
  · obtain ⟨z0, L, hz0, hc, -, hp⟩ := del G hP φ z hz
    have : L = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨j, hj, hji⟩ := two_of_closed hc (by intro _; exact Fin.zero_ne_one) i hi
      refine not_all L z0 hz0 (fun v => ⟨0, ?_⟩) (fun m => ?_)
      · revert v; decide
      · rcases (show m = i ∨ m = j by omega) with rfl | rfl
        exacts [hi, hj]
    rw [this, vset_empty] at hp
    simpa using hp

/-- a loop chain of a model induces a cycle -/
theorem loop_isCyc (hW : WEmb) (hP : PeelCore) (hV : ValCyc) {B ι : Type} [Fintype B] [Fintype ι]
    {k : ι → ℕ} {s t : ι → B} (φ : Chain k s t ↪g G) (i : ι) (l : ℕ) (hl : 3 ≤ l) (hk : k i = l - 1) (hi : t i = s i) :
    IsCyc G ((vset k s t {i}).map φ.toEmbedding) l := by
  obtain ⟨ψ, hψ⟩ := sub k s t (fun _ : Fin 1 => l - 1) (fun _ => (0 : Fin 1)) (fun _ => 0) (fun _ => s i) (fun _ => i)
    (fun a b _ => Subsingleton.elim a b) (fun a b _ => Subsingleton.elim a b) (fun _ => hk.symm) (fun _ => rfl)
    (fun _ => hi) (fun _ a b hab _ _ _ => (hab (Subsingleton.elim a b)).elim)
    (fun b => ⟨0, Or.inl (Subsingleton.elim _ _)⟩) {i} (fun j => by simp [eq_comm])
  have := cyc1_isCyc G hW hP hV l hl (ψ.trans φ)
  rwa [rng_comp, hψ] at this
end

/-- package `CoreTwo`, figure-eights -/
theorem fig8_isTwo (hW : WEmb) (hP : PeelCore) (hC : ValCyc) (hT : ValTwo) (V : Type) [DecidableEq V] (G : SimpleGraph V)
    (r s : ℕ) (hr : 3 ≤ r) (hs : 3 ≤ s) (φ : fig8 r s ↪g G) : IsTwo G (rng φ) r s := by
  have hcard : (rng φ).card + 2 = r + s + 1 := by
    rw [rng_card, card_chain]; simp [Fin.sum_univ_two]; omega
  refine ⟨hr, hs, by omega, fun x hx => ?_, fun z hz => ?_⟩
  · rw [hcard, show rng φ = univ.map φ.toEmbedding from rfl, hW _ _ _ G φ univ x]
    exact (hT x hx r s hr hs).1
  · obtain ⟨z0, L, hz0, -, -, hp⟩ := del G hP φ z hz
    have hB : ∀ b : Fin 1, ∃ i : Fin 2, (fun _ => (0 : Fin 1)) i = b ∨ (fun _ => (0 : Fin 1)) i = b :=
      fun b => ⟨0, Or.inl (Subsingleton.elim _ _)⟩
    by_cases h0 : (0 : Fin 2) ∈ L
    · by_cases h1 : (1 : Fin 2) ∈ L
      · exact (not_all L z0 hz0 hB (fun i => by fin_cases i <;> assumption)).elim
      · have : L = {0} := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [this] at hp
        exact Or.inr (Or.inl ⟨_, loop_isCyc G hW hP hC φ 0 r hr rfl rfl, hp⟩)
    · by_cases h1 : (1 : Fin 2) ∈ L
      · have : L = {1} := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [this] at hp
        exact Or.inr (Or.inr (Or.inl ⟨_, loop_isCyc G hW hP hC φ 1 s hs rfl rfl, hp⟩))
      · have : L = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro i; fin_cases i <;> assumption
        rw [this, vset_empty] at hp
        exact Or.inl (by simpa using hp)

/-- package `CoreTwo`, dumbbells -/
theorem dumb_isTwo (hW : WEmb) (hP : PeelCore) (hC : ValCyc) (hT : ValTwo) (V : Type) [DecidableEq V] (G : SimpleGraph V)
    (r s d : ℕ) (hr : 3 ≤ r) (hs : 3 ≤ s) (hd : 1 ≤ d) (φ : dumb r s d ↪g G) : IsTwo G (rng φ) r s := by
  have hcard : (rng φ).card + 2 = r + s + d + 1 := by
    rw [rng_card, card_chain]; simp [Fin.sum_univ_three]; omega
  refine ⟨hr, hs, by omega, fun x hx => ?_, fun z hz => ?_⟩
  · rw [hcard, show rng φ = univ.map φ.toEmbedding from rfl, hW _ _ _ G φ univ x]
    exact (hT x hx r s hr hs).2 d hd
  · obtain ⟨z0, L, hz0, hc, hdir, hp⟩ := del G hP φ z hz
    have hB : ∀ b : Fin 2, ∃ i : Fin 3, (![0, 1, 0] : Fin 3 → Fin 2) i = b ∨ (![0, 1, 1] : Fin 3 → Fin 2) i = b := by
      intro b
      fin_cases b
      exacts [⟨0, Or.inl rfl⟩, ⟨1, Or.inl rfl⟩]
    have h2 : (2 : Fin 3) ∉ L := by
      intro h2
      have h0 : (0 : Fin 3) ∈ L := by
        rcases hc 2 h2 0 (Or.inl rfl) with ⟨j, hj, a, b⟩ | ⟨j, hj, j', hj', hne, a, b⟩
        · fin_cases j
          exacts [hj, absurd a (by simp), absurd b (by simp)]
        · fin_cases j
          · exact hj
          · simp at a
          · fin_cases j'
            exacts [hj', absurd b (by simp), absurd rfl hne]
      have h1 : (1 : Fin 3) ∈ L := by
        rcases hc 2 h2 1 (Or.inr rfl) with ⟨j, hj, a, b⟩ | ⟨j, hj, j', hj', hne, a, b⟩
        · fin_cases j
          exacts [absurd a (by simp), hj, absurd a (by simp)]
        · fin_cases j
          · simp at a
          · exact hj
          · fin_cases j'
            exacts [absurd b (by simp), hj', absurd rfl hne]
      exact not_all L z0 hz0 hB (fun i => by fin_cases i <;> assumption)
    have c0 := loop_isCyc G hW hP hC φ 0 r hr rfl rfl
    have c1 := loop_isCyc G hW hP hC φ 1 s hs rfl rfl
    by_cases h0 : (0 : Fin 3) ∈ L
    · by_cases h1 : (1 : Fin 3) ∈ L
      · have hLe : L = {0} ∪ {1} := by
          ext i; fin_cases i <;> simp [h0, h1, h2]
        have hU : vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) (![0, 1, 0] : Fin 3 → Fin 2) ![0, 1, 1] L
            = vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) (![0, 1, 0] : Fin 3 → Fin 2) ![0, 1, 1] {0}
              ∪ vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) (![0, 1, 0] : Fin 3 → Fin 2) ![0, 1, 1] {1} := by
          rw [hLe]
          ext u
          rcases u with b | p
          · simp only [mem_union, mem_inl]
            simp only [mem_singleton, or_and_right, exists_or]
          · simp only [mem_union, mem_inr]
        rw [hU, map_union] at hp
        refine Or.inr (Or.inr (Or.inr ⟨_, _, c0, c1, ?_, ?_, hp⟩))
        · rw [disjoint_map, disjoint_left]
          rintro (b | ⟨i, x⟩) hu hv
          · obtain ⟨i, hi, hib⟩ := mem_inl.1 hu
            obtain ⟨j, hj, hjb⟩ := mem_inl.1 hv
            rw [mem_singleton] at hi hj
            subst hi hj
            simp at hib hjb
            rw [← hib] at hjb
            exact one_ne_zero hjb
          · have e0 := mem_singleton.1 (mem_inr.1 hu)
            have e1 := mem_singleton.1 (mem_inr.1 hv)
            exact absurd (e0.symm.trans e1) (by simp)
        · intro a ha b hb hab
          obtain ⟨u, hu, rfl⟩ := mem_map.1 ha
          obtain ⟨v, hv, rfl⟩ := mem_map.1 hb
          have hab' : (dumb r s d).Adj u v := φ.map_adj_iff.1 hab
          obtain ⟨-, h⟩ := hab'
          have inl0 : ∀ a : Fin 2, Sum.inl a ∈ vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) ![0, 1, 0] ![0, 1, 1] {0} → a = 0 := by
            intro a h
            obtain ⟨i, hi, h⟩ := mem_inl.1 h
            rw [mem_singleton] at hi
            subst hi
            simpa [eq_comm] using h
          have inl1 : ∀ a : Fin 2, Sum.inl a ∈ vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) ![0, 1, 0] ![0, 1, 1] {1} → a = 1 := by
            intro a h
            obtain ⟨i, hi, h⟩ := mem_inl.1 h
            rw [mem_singleton] at hi
            subst hi
            simpa [eq_comm] using h
          have inr0 : ∀ p, Sum.inr p ∈ vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) (![0, 1, 0] : Fin 3 → Fin 2) ![0, 1, 1] {0} → p.1 = 0 :=
            fun p h => mem_singleton.1 (mem_inr.1 h)
          have inr1 : ∀ p, Sum.inr p ∈ vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) (![0, 1, 0] : Fin 3 → Fin 2) ![0, 1, 1] {1} → p.1 = 1 :=
            fun p h => mem_singleton.1 (mem_inr.1 h)
          rcases u with a | p <;> rcases v with b | q
          · obtain rfl := inl0 a hu
            obtain rfl := inl1 b hv
            rcases h with ⟨i, hk, hsi, hti⟩ | ⟨i, hk, hsi, hti⟩
            · have i2 : i = 2 := by
                fin_cases i
                exacts [absurd hti (by simp), absurd hsi (by simp), rfl]
              subst i2
              refine h2 (hdir 2 hk ?_ ?_)
              · exact mem_inl.2 ⟨0, h0, Or.inl rfl⟩
              · exact mem_inl.2 ⟨1, h1, Or.inl rfl⟩
            · fin_cases i
              exacts [absurd hsi (by simp), absurd hti (by simp), absurd hsi (by simp)]
          · obtain rfl := inl0 a hu
            have q1 := inr1 q hv
            obtain ⟨i, x⟩ := q
            dsimp at q1
            subst q1
            rcases h with h | h
            · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h
            · exact h
          · obtain rfl := inl1 b hv
            have p0 := inr0 p hu
            obtain ⟨i, x⟩ := p
            dsimp at p0
            subst p0
            rcases h with h | h
            · exact h
            · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h
          · have p0 := inr0 p hu
            have q1 := inr1 q hv
            rcases h with ⟨h, -⟩ | ⟨h, -⟩
            · rw [p0, q1] at h; exact absurd h (by simp)
            · rw [p0, q1] at h; exact absurd h (by simp)
      · have : L = {0} := by
          ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [this] at hp
        exact Or.inr (Or.inl ⟨_, c0, hp⟩)
    · by_cases h1 : (1 : Fin 3) ∈ L
      · have : L = {1} := by
          ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [this] at hp
        exact Or.inr (Or.inr (Or.inl ⟨_, c1, hp⟩))
      · have : L = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro i; fin_cases i <;> assumption
        rw [this, vset_empty] at hp
        exact Or.inl (by simpa using hp)

theorem coreTwo (hW : WEmb) (hP : PeelCore) (hC : ValCyc) (hT : ValTwo) : CoreTwo := by
  intro V _ G r s hr hs
  exact ⟨fun φ => fig8_isTwo hW hP hC hT V G r s hr hs φ,
    fun d hd φ => dumb_isTwo hW hP hC hT V G r s d hr hs hd φ⟩

theorem coreTheta (hW : WEmb) (hP : PeelCore) (hC : ValCyc) (hT : ValTheta) : CoreTheta := by
  intro V _ G a b c ha hab hbc hb φ
  have hcard : (rng φ).card + 1 = a + b + c := by
    rw [rng_card, card_chain]; simp [Fin.sum_univ_three]; omega
  refine ⟨ha, hab, hbc, hb, hcard, fun x hx => ?_, fun z hz => ?_⟩
  · rw [show rng φ = univ.map φ.toEmbedding from rfl, hW _ _ _ G φ univ x]
    exact hT x hx a b c ha hb (by omega)
  obtain ⟨z0, L, hz0, hcl, hdir, hp⟩ := del G hP φ z hz
  have hB : ∀ v : Fin 2, ∃ i : Fin 3, (fun _ => (0 : Fin 2)) i = v ∨ (fun _ => (1 : Fin 2)) i = v := by
    intro v
    refine ⟨0, ?_⟩
    revert v; decide
  have pair : ∀ (i j : Fin 3) (p q : ℕ), i ≠ j → 1 ≤ p → 1 ≤ q → 3 ≤ p + q →
      (![a - 1, b - 1, c - 1] : Fin 3 → ℕ) i = p - 1 → (![a - 1, b - 1, c - 1] : Fin 3 → ℕ) j = q - 1 →
      (∀ m : Fin 3, (![a - 1, b - 1, c - 1] : Fin 3 → ℕ) m = 0 → m = i ∨ m = j) → L = {i, j} →
      ∃ C, IsCyc G C (p + q) ∧ Peel G C ((rng φ).erase z) := by
    intro i j p q hij hp1 hq1 hpq ki kj h0 hL
    obtain ⟨ψ, hψ⟩ := sub (![a - 1, b - 1, c - 1] : Fin 3 → ℕ) (fun _ => (0 : Fin 2)) (fun _ => 1)
      (![p - 1, q - 1] : Fin 2 → ℕ) (fun _ => (0 : Fin 2)) (fun _ => 1) id ![i, j]
      Function.injective_id
      (by
        intro u v h
        fin_cases u <;> fin_cases v <;> simp_all [eq_comm])
      (by
        intro u
        fin_cases u
        exacts [ki.symm, kj.symm])
      (fun _ => rfl) (fun _ => rfl)
      (fun m _ _ _ hm _ _ => by
        rcases h0 m hm with h | h
        exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩])
      (fun v => ⟨0, by revert v; decide⟩) L
      (fun m => by simp [hL, Fin.exists_fin_two, eq_comm])
    have := cyc2_isCyc G hW hP hC p q hp1 hq1 hpq (ψ.trans φ)
    rw [rng_comp, hψ] at this
    exact ⟨_, this, hp⟩
  have no3 : ¬ ((0 : Fin 3) ∈ L ∧ (1 : Fin 3) ∈ L ∧ (2 : Fin 3) ∈ L) := by
    rintro ⟨h0, h1, h2⟩
    exact not_all L z0 hz0 hB (fun i => by fin_cases i <;> assumption)
  have two : ∀ i ∈ L, ∃ j ∈ L, j ≠ i := two_of_closed hcl (by intro _; exact Fin.zero_ne_one)
  have hz0' : ∀ m : Fin 3, (![a - 1, b - 1, c - 1] : Fin 3 → ℕ) m = 0 → m = 0 := by
    intro m
    fin_cases m <;> simp <;> omega
  by_cases h0 : (0 : Fin 3) ∈ L
  · obtain ⟨j, hj, hne⟩ := two 0 h0
    by_cases h1 : (1 : Fin 3) ∈ L
    · have h2 : (2 : Fin 3) ∉ L := fun h2 => no3 ⟨h0, h1, h2⟩
      have hL : L = {0, 1} := by
        ext i; fin_cases i <;> simp [h0, h1, h2]
      obtain ⟨C, hC1, hC2⟩ := pair 0 1 a b (by decide) ha (by omega) (by omega) rfl rfl
        (fun m hm => Or.inl (hz0' m hm)) hL
      exact Or.inr ⟨C, a + b, Or.inl rfl, hC1, hC2⟩
    · have h2 : (2 : Fin 3) ∈ L := by
        fin_cases j
        exacts [absurd rfl hne, absurd hj h1, hj]
      have hL : L = {0, 2} := by
        ext i; fin_cases i <;> simp [h0, h1, h2]
      obtain ⟨C, hC1, hC2⟩ := pair 0 2 a c (by decide) ha (by omega) (by omega) rfl rfl
        (fun m hm => Or.inl (hz0' m hm)) hL
      exact Or.inr ⟨C, a + c, Or.inr (Or.inl rfl), hC1, hC2⟩
  · by_cases h1 : (1 : Fin 3) ∈ L
    · obtain ⟨j, hj, hne⟩ := two 1 h1
      have h2 : (2 : Fin 3) ∈ L := by
        fin_cases j
        exacts [absurd hj h0, absurd rfl hne, hj]
      have hL : L = {1, 2} := by
        ext i; fin_cases i <;> simp [h0, h1, h2]
      have ha0 : (![a - 1, b - 1, c - 1] : Fin 3 → ℕ) 0 ≠ 0 := fun h =>
        h0 (hdir 0 h (mem_inl.2 ⟨1, h1, Or.inl rfl⟩) (mem_inl.2 ⟨1, h1, Or.inr rfl⟩))
      obtain ⟨C, hC1, hC2⟩ := pair 1 2 b c (by decide) (by omega) (by omega) (by omega) rfl rfl
        (fun m hm => by
          obtain rfl := hz0' m hm
          exact absurd hm ha0) hL
      exact Or.inr ⟨C, b + c, Or.inr (Or.inr rfl), hC1, hC2⟩
    · have h2 : (2 : Fin 3) ∉ L := by
        intro h2
        obtain ⟨j, hj, hne⟩ := two 2 h2
        fin_cases j
        exacts [h0 hj, h1 hj, hne rfl]
      have : L = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro i; fin_cases i <;> assumption
      rw [this, vset_empty] at hp
      exact Or.inl (by simpa using hp)

end Bic.Core

end

section

namespace Bic.Hom
open Bic List

variable {V : Type}

/-- a homomorphism from a chain model, given by the lists of interior vertices -/
theorem chainHom {B ι : Type} (k : ι → ℕ) (s t : ι → B) (G : SimpleGraph V) (f : B → V) (l : ι → List V)
    (hlen : ∀ i, (l i).length = k i) (hf : Function.Injective f) (hl : ∀ i, (l i).Nodup)
    (hd : ∀ i j x, x ∈ l i → x ∈ l j → i = j) (hfl : ∀ b i, f b ∉ l i)
    (hc : ∀ i, IsChain G.Adj (f (s i) :: l i ++ [f (t i)])) :
    ∃ φ : Chain k s t →g G, Function.Injective φ := by
  let g : (B ⊕ Σ i, Fin (k i)) → V := fun
    | .inl b => f b
    | .inr p => (l p.1)[p.2.val]'(by rw [hlen]; exact p.2.isLt)
  have key : ∀ x y, chainRel k s t x y → G.Adj (g x) (g y) := by
    rintro (a | ⟨i, p⟩) (b | ⟨j, q⟩) h
    · obtain ⟨i, h0, rfl, rfl⟩ := h
      have e : l i = [] := length_eq_zero_iff.1 (by rw [hlen]; exact h0)
      have := hc i
      rw [e] at this
      simpa [g] using this
    · have hj := hlen j
      have hq := q.isLt
      have hch := isChain_iff_getElem.1 (hc j)
      rcases h with ⟨rfl, h0⟩ | ⟨rfl, h1⟩
      · have := hch 0 (by simp)
        simp only at h0
        simpa [g, h0, getElem_append_left (show 0 < (l j).length by omega)] using this
      · have := hch (q.val + 1) (by simp; omega)
        simp only at h1
        simp only [cons_append, getElem_cons_succ] at this
        rw [getElem_append_left (show q.val < (l j).length by omega),
          getElem_append_right (show (l j).length ≤ q.val + 1 by omega)] at this
        simpa [g] using this.symm
    · exact h.elim
    · obtain ⟨h1, h2⟩ := h
      simp only at h1 h2
      subst h1
      have hi := hlen i
      have hp := p.isLt
      have hq := q.isLt
      have := isChain_iff_getElem.1 (hc i) (p.val + 1) (by simp; omega)
      simp only [cons_append, getElem_cons_succ] at this
      rw [getElem_append_left (show p.val < (l i).length by omega),
        getElem_append_left (show p.val + 1 < (l i).length by omega)] at this
      simpa [g, h2] using this
  have hg : Function.Injective g := by
    rintro (a | ⟨i, p⟩) (b | ⟨j, q⟩) h
    · exact congrArg _ (hf h)
    · change f a = (l j)[q.val]'_ at h
      exact (hfl a j (h ▸ getElem_mem _)).elim
    · change (l i)[p.val]'_ = f b at h
      exact (hfl b i (h ▸ getElem_mem _)).elim
    · change (l i)[p.val]'_ = (l j)[q.val]'_ at h
      have : i = j := hd i j _ (getElem_mem _) (by rw [h]; exact getElem_mem _)
      subst this
      have : p = q := Fin.ext ((hl i).getElem_inj_iff.1 h)
      subst this
      rfl
  refine ⟨⟨g, ?_⟩, hg⟩
  intro x y h
  rcases h.2 with h | h
  · exact key _ _ h
  · exact (key _ _ h).symm

theorem fig8Hom (G : SimpleGraph V) (w : V) (X Y : List V) (nd : (w :: (X ++ Y)).Nodup)
    (hX : IsChain G.Adj (w :: X ++ [w])) (hY : IsChain G.Adj (w :: Y ++ [w])) :
    ∃ φ : fig8 (X.length + 1) (Y.length + 1) →g G, Function.Injective φ := by
  rw [nodup_cons, mem_append, nodup_append] at nd
  obtain ⟨hw, ndX, ndY, hXY⟩ := nd
  rw [not_or] at hw
  refine chainHom _ _ _ G (fun _ => w) ![X, Y] ?_ (fun a b _ => Subsingleton.elim a b) ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> assumption
  · intro i j x hi hj
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd rfl (hXY x hi x hj)
      | exact absurd rfl (hXY x hj x hi)
  · intro b i; fin_cases i
    exacts [hw.1, hw.2]
  · intro i; fin_cases i
    exacts [hX, hY]

theorem dumbHom (G : SimpleGraph V) (a b : V) (X Y Z : List V) (nd : (a :: b :: (X ++ Y ++ Z)).Nodup)
    (hX : IsChain G.Adj (a :: X ++ [a])) (hY : IsChain G.Adj (b :: Y ++ [b])) (hZ : IsChain G.Adj (a :: Z ++ [b])) :
    ∃ φ : dumb (X.length + 1) (Y.length + 1) (Z.length + 1) →g G, Function.Injective φ := by
  simp only [nodup_cons, mem_cons, mem_append, nodup_append, not_or] at nd
  obtain ⟨⟨hab, ⟨haX, haY⟩, haZ⟩, ⟨⟨hbX, hbY⟩, hbZ⟩, ⟨ndX, ndY, hXY⟩, ndZ, h3⟩ := nd
  have hXZ : ∀ x, x ∈ X → x ∈ Z → False := fun x h h' => h3 x (Or.inl h) x h' rfl
  have hYZ : ∀ x, x ∈ Y → x ∈ Z → False := fun x h h' => h3 x (Or.inr h) x h' rfl
  have hXY' : ∀ x, x ∈ X → x ∈ Y → False := fun x h h' => hXY x h x h' rfl
  refine chainHom _ _ _ G ![a, b] ![X, Y, Z] ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h hab
      | exact absurd h.symm hab
  · intro i; fin_cases i <;> assumption
  · intro i j x hi hj
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hXY' x hi hj).elim
      | exact (hXY' x hj hi).elim
      | exact (hXZ x hi hj).elim
      | exact (hXZ x hj hi).elim
      | exact (hYZ x hi hj).elim
      | exact (hYZ x hj hi).elim
  · intro c i; fin_cases c <;> fin_cases i <;> assumption
  · intro i; fin_cases i
    exacts [hX, hY, hZ]

theorem thetaHom (G : SimpleGraph V) (a b : V) (X Y Z : List V) (nd : (a :: b :: (X ++ Y ++ Z)).Nodup)
    (hX : IsChain G.Adj (a :: X ++ [b])) (hY : IsChain G.Adj (a :: Y ++ [b])) (hZ : IsChain G.Adj (a :: Z ++ [b])) :
    ∃ φ : theta (X.length + 1) (Y.length + 1) (Z.length + 1) →g G, Function.Injective φ := by
  simp only [nodup_cons, mem_cons, mem_append, nodup_append, not_or] at nd
  obtain ⟨⟨hab, ⟨haX, haY⟩, haZ⟩, ⟨⟨hbX, hbY⟩, hbZ⟩, ⟨ndX, ndY, hXY⟩, ndZ, h3⟩ := nd
  have hXZ : ∀ x, x ∈ X → x ∈ Z → False := fun x h h' => h3 x (Or.inl h) x h' rfl
  have hYZ : ∀ x, x ∈ Y → x ∈ Z → False := fun x h h' => h3 x (Or.inr h) x h' rfl
  have hXY' : ∀ x, x ∈ X → x ∈ Y → False := fun x h h' => hXY x h x h' rfl
  refine chainHom _ _ _ G ![a, b] ![X, Y, Z] ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h hab
      | exact absurd h.symm hab
  · intro i; fin_cases i <;> assumption
  · intro i j x hi hj
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hXY' x hi hj).elim
      | exact (hXY' x hj hi).elim
      | exact (hXZ x hi hj).elim
      | exact (hXZ x hj hi).elim
      | exact (hYZ x hi hj).elim
      | exact (hYZ x hj hi).elim
  · intro c i; fin_cases c <;> fin_cases i <;> assumption
  · intro i; fin_cases i
    exacts [hX, hY, hZ]

/-- the three conclusions of `StructHom` -/
def Concl (G : SimpleGraph V) : Prop :=
  (∃ r s, 3 ≤ r ∧ r ≤ s ∧ ∃ φ : fig8 r s →g G, Function.Injective φ) ∨
  (∃ r s d, 3 ≤ r ∧ r ≤ s ∧ 1 ≤ d ∧ ∃ φ : dumb r s d →g G, Function.Injective φ) ∨
  (∃ a b c, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ 2 ≤ b ∧ ∃ φ : theta a b c →g G, Function.Injective φ)

theorem thetaSorted (G : SimpleGraph V) (a b : V) (X Y Z : List V) (nd : (a :: b :: (X ++ Y ++ Z)).Nodup)
    (hX : IsChain G.Adj (a :: X ++ [b])) (hY : IsChain G.Adj (a :: Y ++ [b])) (hZ : IsChain G.Adj (a :: Z ++ [b]))
    (h1 : X ≠ [] ∨ Y ≠ []) (h2 : X ≠ [] ∨ Z ≠ []) (h3 : Y ≠ [] ∨ Z ≠ []) : Concl G := by
  simp only [← length_pos_iff] at h1 h2 h3
  have key : ∀ X Y Z : List V, (a :: b :: (X ++ Y ++ Z)).Perm (a :: b :: (X ++ Y ++ Z)) → (a :: b :: (X ++ Y ++ Z)).Nodup →
      IsChain G.Adj (a :: X ++ [b]) → IsChain G.Adj (a :: Y ++ [b]) → IsChain G.Adj (a :: Z ++ [b]) →
      X.length ≤ Y.length → Y.length ≤ Z.length → 0 < Y.length → Concl G := by
    intro X Y Z _ nd hX hY hZ l1 l2 l3
    exact Or.inr (Or.inr ⟨X.length + 1, Y.length + 1, Z.length + 1, by omega, by omega, by omega, by omega,
      thetaHom G a b X Y Z nd hX hY hZ⟩)
  have perm : ∀ L : List V, L.Perm (X ++ Y ++ Z) → (a :: b :: L).Nodup := fun L h =>
    (((h.cons b).cons a).nodup_iff).2 nd
  have pXZY : (X ++ Z ++ Y).Perm (X ++ Y ++ Z) := by
    simp only [append_assoc]; exact perm_append_comm.append_left X
  have pYXZ : (Y ++ X ++ Z).Perm (X ++ Y ++ Z) := perm_append_comm.append_right Z
  have pYZX : (Y ++ Z ++ X).Perm (X ++ Y ++ Z) := by
    rw [append_assoc X]; exact perm_append_comm
  have pZXY : (Z ++ X ++ Y).Perm (X ++ Y ++ Z) := by
    rw [append_assoc Z]; exact perm_append_comm
  have pZYX : (Z ++ Y ++ X).Perm (X ++ Y ++ Z) :=
    (perm_append_comm.append_right X).trans pYZX
  rcases le_total X.length Y.length with a1 | a1 <;> rcases le_total Y.length Z.length with a2 | a2 <;>
    rcases le_total X.length Z.length with a3 | a3
  all_goals first
    | exact key X Y Z (Perm.refl _) nd hX hY hZ (by omega) (by omega) (by omega)
    | exact key X Z Y (Perm.refl _) (perm _ pXZY) hX hZ hY (by omega) (by omega) (by omega)
    | exact key Y X Z (Perm.refl _) (perm _ pYXZ) hY hX hZ (by omega) (by omega) (by omega)
    | exact key Y Z X (Perm.refl _) (perm _ pYZX) hY hZ hX (by omega) (by omega) (by omega)
    | exact key Z X Y (Perm.refl _) (perm _ pZXY) hZ hX hY (by omega) (by omega) (by omega)
    | exact key Z Y X (Perm.refl _) (perm _ pZYX) hZ hY hX (by omega) (by omega) (by omega)

/-- `L` lists the vertices of a cycle in order -/
def Cyc (G : SimpleGraph V) (L : List V) : Prop := L.Nodup ∧ 3 ≤ L.length ∧ Cycle.Chain G.Adj (L : Cycle V)

theorem Cyc.rot {G : SimpleGraph V} {L L' : List V} (h : Cyc G L) (r : L ~r L') : Cyc G L' :=
  ⟨r.perm.nodup_iff.1 h.1, r.perm.length_eq ▸ h.2.1, (Cycle.coe_eq_coe.2 r) ▸ h.2.2⟩

theorem Cyc.chain {G : SimpleGraph V} {a : V} {T : List V} (h : Cyc G (a :: T)) : IsChain G.Adj (a :: T ++ [a]) :=
  (Cycle.chain_coe_cons _ _ _).1 h.2.2

theorem rotTo {L : List V} {x : V} (h : x ∈ L) : ∃ T, L ~r (x :: T) := by
  obtain ⟨s, t, rfl⟩ := mem_iff_append.1 h
  exact ⟨t ++ s, isRotated_append⟩

theorem firstSplit (p : V → Prop) : ∀ L : List V, (∃ x ∈ L, p x) →
    ∃ A b C, L = A ++ b :: C ∧ p b ∧ ∀ x ∈ A, ¬ p x
  | [], h => by simp at h
  | y :: L, h => by
    by_cases hy : p y
    · exact ⟨[], y, L, rfl, hy, by simp⟩
    · have : ∃ x ∈ L, p x := by
        obtain ⟨x, hx, px⟩ := h
        rcases mem_cons.1 hx with rfl | hx
        exacts [absurd px hy, ⟨x, hx, px⟩]
      obtain ⟨A, b, C, rfl, pb, hA⟩ := firstSplit p L this
      refine ⟨y :: A, b, C, rfl, pb, fun x hx => ?_⟩
      rcases mem_cons.1 hx with rfl | hx
      exacts [hy, hA x hx]

theorem twoCycles (G : SimpleGraph V) (hG : G.Connected) (u v : V) (R M : List V)
    (hL : Cyc G (u :: v :: R)) (hM : Cyc (G.deleteEdges {s(u, v)}) M) : Concl G := by
  classical
  have hMG : ∀ (a : V) (T : List V), M ~r (a :: T) → Cyc G (a :: T) ∧
      IsChain (G.deleteEdges {s(u, v)}).Adj (a :: T ++ [a]) := by
    intro a T r
    have h := hM.rot r
    exact ⟨⟨h.1, h.2.1, (Cycle.chain_coe_cons _ _ _).2
      (h.chain.imp fun _ _ e => (SimpleGraph.deleteEdges_adj.1 e).1)⟩, h.chain.imp fun _ _ e => (SimpleGraph.deleteEdges_adj.1 e).1 |> fun _ => e⟩
  by_cases h2 : ∃ x ∈ u :: v :: R, ∃ y ∈ u :: v :: R, x ∈ M ∧ y ∈ M ∧ x ≠ y
  · -- theta
    have r1 : (u :: v :: R) ~r (v :: R ++ [u]) := by
      have := isRotated_append (l := [u]) (l' := v :: R)
      simpa using this
    obtain ⟨x, hx, y, hy, xM, yM, hxy⟩ := h2
    have hx' := r1.mem_iff.1 hx
    have hy' := r1.mem_iff.1 hy
    obtain ⟨A, b, rest, e1, bM, hA⟩ := firstSplit (· ∈ M) (v :: R ++ [u]) ⟨x, hx', xM⟩
    have hrest : ∃ z ∈ rest.reverse, z ∈ M := by
      have : ∀ z, z ∈ v :: R ++ [u] → z ∈ M → z ≠ b → z ∈ rest.reverse := by
        intro z hz zM zb
        rw [e1, mem_append, mem_cons] at hz
        rcases hz with hz | hz | hz
        exacts [absurd zM (hA z hz), absurd hz zb, mem_reverse.2 hz]
      by_cases xb : x = b
      · exact ⟨y, this y hy' yM (fun h => hxy (xb.trans h.symm)), yM⟩
      · exact ⟨x, this x hx' xM xb, xM⟩
    obtain ⟨B, a, C, e2, aM, hB⟩ := firstSplit (· ∈ M) rest.reverse hrest
    have e3 : rest = C.reverse ++ a :: B.reverse := by
      have := congrArg List.reverse e2
      simpa using this
    have e4 : v :: R ++ [u] = (A ++ b :: C.reverse) ++ (a :: B.reverse) := by
      rw [e1, e3]; simp
    have r2 : (u :: v :: R) ~r (a :: (B.reverse ++ A) ++ b :: C.reverse) := by
      refine r1.trans ?_
      rw [e4]
      have := isRotated_append (l := A ++ b :: C.reverse) (l' := a :: B.reverse)
      simpa using this
    have hL' := hL.rot r2
    have hab : a ≠ b := by
      intro h
      have := hL'.1
      rw [h] at this
      simp at this
    have hQchain : IsChain G.Adj (a :: (B.reverse ++ A) ++ [b]) := by
      have h := hL'.chain
      have h' : IsChain G.Adj (a :: (B.reverse ++ A) ++ b :: (C.reverse ++ [a])) := by simpa using h
      exact (isChain_split.1 h').1
    have hQM : ∀ z ∈ B.reverse ++ A, z ∉ M := by
      intro z hz
      rcases mem_append.1 hz with hz | hz
      exacts [hB z (mem_reverse.1 hz), hA z hz]
    have hQnd : (B.reverse ++ A).Nodup := by
      have := hL'.1
      rw [cons_append, nodup_cons] at this
      exact this.2.sublist (sublist_append_left _ _)
    obtain ⟨T, rT⟩ := rotTo aM
    have bT : b ∈ T := by
      rcases mem_cons.1 (rT.mem_iff.1 bM) with h | h
      exacts [absurd h.symm hab, h]
    obtain ⟨X, Y, rfl⟩ := mem_iff_append.1 bT
    obtain ⟨hMc, hMH⟩ := hMG a _ rT
    have hc : IsChain G.Adj (a :: X ++ b :: (Y ++ [a])) := by
      have := hMc.chain
      simpa using this
    obtain ⟨hcX, hcY⟩ := isChain_split.1 hc
    have hcY' : IsChain G.Adj (a :: Y.reverse ++ [b]) := by
      have : IsChain G.Adj (b :: Y ++ [a]).reverse := by
        rw [isChain_reverse]
        exact IsChain.imp (fun _ _ h => h.symm) hcY
      simpa using this
    have hne : B.reverse ++ A = [] → X ≠ [] ∧ Y ≠ [] := by
      intro hq
      obtain ⟨hB0, hA0⟩ := append_eq_nil_iff.1 hq
      rw [reverse_eq_nil_iff] at hB0
      subst hB0 hA0
      have hbv : v = b := by
        have := congrArg List.head? e1
        simpa using this
      have hau : u = a := by
        have : (v :: R) ++ [u] = (b :: C.reverse) ++ [a] := by simpa using e4
        simpa using (append_inj' this rfl).2
      subst hbv hau
      have no : ¬ (G.deleteEdges {s(u, v)}).Adj u v := by simp [SimpleGraph.deleteEdges_adj]
      constructor
      · rintro rfl
        simp only [nil_append, cons_append, isChain_cons_cons] at hMH
        exact no hMH.1
      · rintro rfl
        have h : IsChain (G.deleteEdges {s(u, v)}).Adj (u :: X ++ v :: [u]) := by simpa using hMH
        have := (isChain_split.1 h).2
        simp only [isChain_cons_cons] at this
        exact no this.1.symm
    have ndM := hMc.1
    have aQ : a ∉ B.reverse ++ A := fun h => hQM a h aM
    have bQ : b ∉ B.reverse ++ A := fun h => hQM b h bM
    have ndAll : (a :: b :: (X ++ Y.reverse ++ (B.reverse ++ A))).Nodup := by
      have p1 : (a :: b :: (X ++ Y.reverse ++ (B.reverse ++ A))).Perm ((a :: (X ++ b :: Y)) ++ (B.reverse ++ A)) := by
        rw [cons_append]
        refine Perm.cons a ?_
        rw [← cons_append]
        refine Perm.append_right _ ?_
        exact (((reverse_perm Y).append_left X).cons b).trans perm_middle.symm
      refine p1.nodup_iff.2 (nodup_append.2 ⟨ndM, hQnd, ?_⟩)
      intro z hz w hw h
      subst h
      exact hQM z hw (rT.mem_iff.2 hz)
    refine thetaSorted G a b X Y.reverse (B.reverse ++ A) ndAll hcX hcY' hQchain ?_ ?_ ?_
    · by_contra h
      rw [not_or, not_not, not_not, reverse_eq_nil_iff] at h
      have := hMc.2.1
      rw [h.1, h.2] at this
      simp at this
    · by_cases hq : B.reverse ++ A = []
      · exact Or.inl (hne hq).1
      · exact Or.inr hq
    · by_cases hq : B.reverse ++ A = []
      · exact Or.inl (by simpa using (hne hq).2)
      · exact Or.inr hq
  by_cases h1 : ∃ w ∈ u :: v :: R, w ∈ M
  · -- figure-eight
    obtain ⟨w, wL, wM⟩ := h1
    obtain ⟨X, rX⟩ := rotTo wL
    obtain ⟨Y, rY⟩ := rotTo wM
    have hX := hL.rot rX
    obtain ⟨hY, -⟩ := hMG w Y rY
    have ndX := nodup_cons.1 hX.1
    have ndY := nodup_cons.1 hY.1
    have nd : (w :: (X ++ Y)).Nodup := by
      refine nodup_cons.2 ⟨by rw [mem_append, not_or]; exact ⟨ndX.1, ndY.1⟩, nodup_append.2 ⟨ndX.2, ndY.2, ?_⟩⟩
      intro z hz z' hz' h
      subst h
      refine h2 ⟨w, wL, z, rX.mem_iff.2 (mem_cons_of_mem _ hz), wM, rY.mem_iff.2 (mem_cons_of_mem _ hz'), ?_⟩
      rintro rfl
      exact ndX.1 hz
    have lX := hX.2.1
    have lY := hY.2.1
    simp only [length_cons] at lX lY
    rcases le_total X.length Y.length with h | h
    · exact Or.inl ⟨_, _, by omega, by omega, fig8Hom G w X Y nd hX.chain hY.chain⟩
    · have nd' : (w :: (Y ++ X)).Nodup := (perm_append_comm.cons w).nodup_iff.1 nd
      exact Or.inl ⟨_, _, by omega, by omega, fig8Hom G w Y X nd' hY.chain hX.chain⟩
  -- dumbbell
  have dis : ∀ z, z ∈ u :: v :: R → z ∈ M → False := fun z h h' => h1 ⟨z, h, h'⟩
  let Q : ℕ → Prop := fun n => ∃ a ∈ u :: v :: R, ∃ b ∈ M, ∃ Z : List V, Z.length = n ∧
    IsChain G.Adj (a :: Z ++ [b]) ∧ (a :: Z ++ [b]).Nodup
  have ex : ∃ n, Q n := by
    have hM0 : M ≠ [] := by
      intro h
      have := hM.2.1
      simp [h] at this
    obtain ⟨y, yM⟩ := exists_mem_of_ne_nil M hM0
    obtain ⟨p, hp⟩ := (hG.preconnected u y).exists_isPath
    have huy : u ≠ y := fun h => dis u mem_cons_self (h ▸ yM)
    obtain ⟨T, hT⟩ : ∃ T, p.support = u :: T := by
      cases p with
      | nil => exact ⟨_, rfl⟩
      | cons h q => exact ⟨_, rfl⟩
    have hlast : p.support.getLast? = some y := by
      rw [getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
    have hdl : ∃ W, p.support = u :: W ++ [y] := by
      rcases eq_nil_or_concat T with rfl | ⟨W, z, rfl⟩
      · rw [hT] at hlast
        simp at hlast
        exact (huy hlast).elim
      · rw [concat_eq_append, ← cons_append] at hT
        rw [hT, getLast?_concat, Option.some.injEq] at hlast
        exact ⟨W, hlast ▸ hT⟩
    obtain ⟨W, hW⟩ := hdl
    exact ⟨_, u, mem_cons_self, y, yM, W, rfl, hW ▸ p.isChain_adj_support, hW ▸ hp.support_nodup⟩
  obtain ⟨a, aL, b, bM, Z, hZ, hZc, hZn⟩ := Nat.find_spec ex
  have mini : ∀ n, n < Z.length → ¬ Q n := fun n h => Nat.find_min ex (hZ ▸ h)
  have ZL : ∀ z ∈ Z, z ∉ u :: v :: R := by
    intro z hz zL
    obtain ⟨s, t, rfl⟩ := mem_iff_append.1 hz
    have suf : (z :: t ++ [b]) <:+ (a :: (s ++ z :: t) ++ [b]) := ⟨a :: s, by simp⟩
    exact mini t.length (by simp; omega)
      ⟨z, zL, b, bM, t, rfl, hZc.suffix suf, hZn.sublist suf.sublist⟩
  have ZM : ∀ z ∈ Z, z ∉ M := by
    intro z hz zM
    obtain ⟨s, t, rfl⟩ := mem_iff_append.1 hz
    have pre : (a :: s ++ [z]) <+: (a :: (s ++ z :: t) ++ [b]) := ⟨t ++ [b], by simp⟩
    exact mini s.length (by simp)
      ⟨a, aL, z, zM, s, rfl, (by obtain ⟨r, hr⟩ := pre; rw [← hr] at hZc; exact hZc.left_of_append), hZn.sublist pre.sublist⟩
  obtain ⟨X, rX⟩ := rotTo aL
  obtain ⟨Y, rY⟩ := rotTo bM
  have hX := hL.rot rX
  obtain ⟨hY, -⟩ := hMG b Y rY
  have ndZ : Z.Nodup := hZn.sublist ((sublist_append_left Z [b]).trans (sublist_cons_self a _))
  have nd : ((a :: X) ++ (b :: Y) ++ Z).Nodup := by
    refine nodup_append.2 ⟨nodup_append.2 ⟨hX.1, hY.1, ?_⟩, ndZ, ?_⟩
    · intro z hz w hw h
      subst h
      exact dis z (rX.mem_iff.2 hz) (rY.mem_iff.2 hw)
    · intro z hz w hw h
      subst h
      rcases mem_append.1 hz with hz | hz
      exacts [ZL z hw (rX.mem_iff.2 hz), ZM z hw (rY.mem_iff.2 hz)]
  have nd' : (a :: b :: (X ++ Y ++ Z)).Nodup := by
    refine Perm.nodup_iff ?_ |>.1 nd
    simp only [cons_append, append_assoc]
    exact perm_middle.cons a
  have lX := hX.2.1
  have lY := hY.2.1
  simp only [length_cons] at lX lY
  rcases le_total X.length Y.length with h | h
  · exact Or.inr (Or.inl ⟨_, _, _, by omega, by omega, by omega, dumbHom G a b X Y Z nd' hX.chain hY.chain hZc⟩)
  · have nd'' : (b :: a :: (Y ++ X ++ Z.reverse)).Nodup := by
      refine Perm.nodup_iff ?_ |>.1 nd'
      refine (Perm.swap _ _ _).trans ((((perm_append_comm.append (reverse_perm Z).symm).cons a).cons b))
    have hZr : IsChain G.Adj (b :: Z.reverse ++ [a]) := by
      have : IsChain G.Adj (a :: Z ++ [b]).reverse := by
        rw [isChain_reverse]
        exact IsChain.imp (fun _ _ h => h.symm) hZc
      simpa using this
    exact Or.inr (Or.inl ⟨_, _, _, by omega, by omega, by omega,
      dumbHom G b a Y X Z.reverse nd'' hY.chain hX.chain hZr⟩)

/-- a connected graph with at least as many edges as vertices has a cycle -/
theorem hasCycle {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (h : n ≤ G.edgeSet.ncard) :
    ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle := by
  by_contra hc
  have ht : G.IsTree := ⟨hG, fun v c hcy => hc ⟨v, c, hcy⟩⟩
  have := (SimpleGraph.isTree_iff_connected_and_card.1 ht).2
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

theorem cycList {G : SimpleGraph V} {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    ∃ w R, Cyc G (v :: w :: R) ∧ s(v, w) ∈ c.edges := by
  have h3 := hc.three_le_length
  have hnd := hc.support_nodup
  have hch := c.isChain_adj_support
  have hs : c.support = v :: c.support.tail := c.cons_tail_support.symm
  have hlen : c.support.tail.length = c.length := by simp
  have ht : c.support.tail ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  have hlast : c.support.tail.getLast ht = v := by rw [getLast_tail]; exact c.getLast_support
  obtain ⟨T, hT⟩ : ∃ T, c.support.tail = T ++ [v] :=
    ⟨c.support.tail.dropLast, by
      conv_lhs => rw [← dropLast_concat_getLast ht, hlast]⟩
  rw [hT] at hnd hlen
  rw [hs, hT] at hch
  have hed : ∀ w R, T = w :: R → s(v, w) ∈ c.edges := by
    intro w R e
    cases c with
    | nil => simp at h3
    | cons h p =>
      rw [e] at hT
      simp only [SimpleGraph.Walk.support_cons, tail_cons] at hT
      rw [p.cons_tail_support.symm, cons_append] at hT
      obtain ⟨rfl, -⟩ := cons.inj hT
      simp
  match T, hnd, hlen, hch, hed with
  | [], _, hlen, _, _ => simp at hlen; omega
  | w :: R, hnd, hlen, hch, hed =>
    refine ⟨w, R, ⟨?_, ?_, (Cycle.chain_coe_cons _ _ _).2 hch⟩, hed w R rfl⟩
    · exact (perm_append_singleton v (w :: R)).nodup_iff.1 hnd
    · simp at hlen ⊢; omega

theorem structHom : StructHom := by
  intro n G hG hE
  obtain ⟨v, c, hc⟩ := hasCycle G hG (by omega)
  obtain ⟨w, R, hL, he⟩ := cycList hc
  have heG : s(v, w) ∈ G.edgeSet := c.edges_subset_edgeSet he
  have hbr : ¬ G.IsBridge s(v, w) := fun h => h.notMem_edges_of_isCycle hc he
  have hH := hG.connected_delete_edge_of_not_isBridge hbr
  have hEH : n ≤ (G.deleteEdges {s(v, w)}).edgeSet.ncard := by
    rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem heG]
    omega
  obtain ⟨v', c', hc'⟩ := hasCycle _ hH hEH
  obtain ⟨w', R', hM, -⟩ := cycList hc'
  exact twoCycles G hG v w R _ hL hM

end Bic.Hom

end

section

/-! Package P5: `Grow`, `ModelEdges`, `PIso`. -/

namespace Bic.Grow
open Bic Finset

/-! ## Grow -/

theorem peel_trans {V : Type} [DecidableEq V] {G : SimpleGraph V} {J K T : Finset V}
    (h1 : Peel G J K) (h2 : Peel G K T) : Peel G J T := by
  induction h2 with
  | base => exact h1
  | add w _ hw ha ih => exact Peel.add w ih hw ha

section
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- edges with both ends in `T` -/
def eT (T : Finset (Fin n)) : Finset (Sym2 (Fin n)) := G.edgeFinset.filter (fun e => e ∈ T.sym2)

theorem eT_insert (T : Finset (Fin n)) (w : Fin n) (hw : w ∉ T) :
    (eT G (insert w T)).card = (eT G T).card + (T.filter (G.Adj w)).card := by
  have h : eT G (insert w T) = eT G T ∪ (T.filter (G.Adj w)).image (fun a => s(w, a)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [eT, mem_union, mem_filter, mem_image, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        mk_mem_sym2_iff, mem_insert]
      constructor
      · rintro ⟨hab, ha | ha, hb | hb⟩
        · exact absurd (ha.trans hb.symm) hab.ne
        · subst ha
          exact Or.inr ⟨b, ⟨hb, hab⟩, rfl⟩
        · subst hb
          exact Or.inr ⟨a, ⟨ha, hab.symm⟩, Sym2.eq_swap⟩
        · exact Or.inl ⟨hab, ha, hb⟩
      · rintro (⟨hab, ha, hb⟩ | ⟨c, ⟨hc, hwc⟩, he⟩)
        · exact ⟨hab, Or.inr ha, Or.inr hb⟩
        · rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · subst h1 h2
            exact ⟨hwc, Or.inl rfl, Or.inr hc⟩
          · subst h1 h2
            exact ⟨hwc.symm, Or.inr hc, Or.inl rfl⟩
  rw [h, card_union_of_disjoint, card_image_of_injective]
  · intro a b hab
    exact Sym2.congr_right.1 hab
  · rw [disjoint_left]
    intro e he he'
    obtain ⟨a, _, rfl⟩ := mem_image.1 he'
    exact hw (mk_mem_sym2_iff.1 (mem_filter.1 he).2).1

theorem grow_aux (hc : G.Connected) (T : Finset (Fin n)) (hT : T.Nonempty) :
    (eT G T).card + (n - T.card) ≤ (eT G univ).card ∧
      ((eT G univ).card ≤ (eT G T).card + (n - T.card) → Peel G T univ) := by
  induction hm : n - T.card using Nat.strong_induction_on generalizing T with
  | _ m ih =>
    by_cases hu : T = univ
    · subst hu
      have : m = 0 := by simp at hm; omega
      subst this
      exact ⟨le_rfl, fun _ => Peel.base⟩
    · obtain ⟨v, hv⟩ : ∃ v, v ∉ T := by
        by_contra h
        push Not at h
        exact hu (eq_univ_of_forall h)
      obtain ⟨u, hu'⟩ := hT
      obtain ⟨p⟩ := hc.preconnected u v
      obtain ⟨d, _, hd1, hd2⟩ := p.exists_boundary_dart (T : Set (Fin n)) (by simpa using hu') (by simpa using hv)
      have hw : d.snd ∉ T := by simpa using hd2
      have hnb : 0 < (T.filter (G.Adj d.snd)).card :=
        card_pos.2 ⟨d.fst, mem_filter.2 ⟨by simpa using hd1, d.adj.symm⟩⟩
      have hcard : (insert d.snd T).card = T.card + 1 := card_insert_of_notMem hw
      have hle : (insert d.snd T).card ≤ n := by simpa using card_le_univ (insert d.snd T)
      have h := ih (n - (insert d.snd T).card) (by omega) (insert d.snd T) (insert_nonempty _ _) rfl
      rw [eT_insert G T _ hw] at h
      refine ⟨by omega, fun hle' => ?_⟩
      have h1 : (T.filter (G.Adj d.snd)).card ≤ 1 := by omega
      have hp : Peel G T (insert d.snd T) :=
        Peel.add _ Peel.base hw (fun a ha b hb haa hab =>
          card_le_one.1 h1 a (mem_filter.2 ⟨ha, haa⟩) b (mem_filter.2 ⟨hb, hab⟩))
      exact peel_trans hp (h.2 (by omega))

end

theorem grow : Bic.Grow := by
  intro n G hc hE U _ H hH φ hφ
  classical
  set K : Finset (Fin n) := univ.image φ with hK
  have hKc : K.card = Fintype.card U := by rw [hK, card_image_of_injective _ hφ, card_univ]
  have hHc : H.edgeFinset.card = Fintype.card U + 1 := by
    rw [← hH, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hsub : H.edgeFinset.image (Sym2.map φ) ⊆ eT G K := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := mem_image.1 he
    induction d using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hd
      rw [Sym2.map_mk, eT, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mk_mem_sym2_iff]
      exact ⟨φ.map_adj hd, mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
  have himc : (H.edgeFinset.image (Sym2.map φ)).card = K.card + 1 := by
    rw [card_image_of_injective _ (Sym2.map.injective hφ), hHc, hKc]
  have hne : K.Nonempty := by
    have h0 : 0 < (H.edgeFinset.image (Sym2.map φ)).card := by omega
    obtain ⟨e, he⟩ := card_pos.1 h0
    have := (mem_filter.1 (hsub he)).2
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, (mk_mem_sym2_iff.1 this).1⟩
  have htot : (eT G univ).card = n + 1 := by
    have : eT G univ = G.edgeFinset := by
      rw [eT, sym2_univ]
      exact filter_true_of_mem (fun _ _ => mem_univ _)
    rw [this, ← hE, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hKn : K.card ≤ n := by simpa using card_le_univ K
  have h := grow_aux G hc K hne
  have hle := card_le_card hsub
  have hpeel : Peel G K univ := h.2 (by omega)
  have heq : H.edgeFinset.image (Sym2.map φ) = eT G K := eq_of_subset_of_card_le hsub (by omega)
  have hind : ∀ a b, G.Adj (φ a) (φ b) → H.Adj a b := by
    intro a b hab
    have : s(φ a, φ b) ∈ eT G K := by
      rw [eT, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mk_mem_sym2_iff]
      exact ⟨hab, mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
    rw [← heq] at this
    obtain ⟨d, hd, he⟩ := mem_image.1 this
    rw [← Sym2.map_mk] at he
    rw [Sym2.map.injective hφ he, SimpleGraph.mem_edgeFinset] at hd
    exact hd
  let ψ : H ↪g G := ⟨⟨φ, hφ⟩, fun {a b} => ⟨hind a b, fun h => φ.map_adj h⟩⟩
  refine ⟨ψ, ?_⟩
  have : rng ψ = K := by
    rw [hK, rng, map_eq_image]
    rfl
  rw [this]
  exact hpeel

/-! ## ModelEdges -/

section
variable {B ι : Type} (k : ι → ℕ) (s t : ι → B)

/-- the `m`-th vertex along chain `i` -/
def pv (i : ι) (m : ℕ) : B ⊕ Σ i, Fin (k i) :=
  if m = 0 then .inl (s i) else if h : m - 1 < k i then .inr ⟨i, ⟨m - 1, h⟩⟩ else .inl (t i)

theorem pv_zero (i : ι) : pv k s t i 0 = .inl (s i) := if_pos rfl

theorem pv_mid (i : ι) (m : ℕ) (h : m < k i) : pv k s t i (m + 1) = .inr ⟨i, ⟨m, h⟩⟩ := by
  unfold pv
  rw [if_neg (by omega), dif_pos (show m + 1 - 1 < k i by omega)]
  rfl

theorem pv_end (i : ι) (m : ℕ) (h : m = k i + 1) : pv k s t i m = .inl (t i) := by
  unfold pv
  rw [if_neg (by omega), dif_neg (by omega)]

theorem pv_cases (i : ι) (m : ℕ) (hm : m ≤ k i + 1) :
    (m = 0 ∧ pv k s t i m = .inl (s i)) ∨ (m = k i + 1 ∧ pv k s t i m = .inl (t i)) ∨
      ∃ (h : m - 1 < k i), 0 < m ∧ pv k s t i m = .inr ⟨i, ⟨m - 1, h⟩⟩ := by
  by_cases h0 : m = 0
  · subst h0
    exact Or.inl ⟨rfl, pv_zero k s t i⟩
  by_cases h : m - 1 < k i
  · refine Or.inr (Or.inr ⟨h, by omega, ?_⟩)
    unfold pv
    rw [if_neg h0, dif_pos h]
  · exact Or.inr (Or.inl ⟨by omega, pv_end k s t i m (by omega)⟩)

theorem inr_inj' {i j : ι} {a : Fin (k i)} {b : Fin (k j)}
    (h : (Sum.inr ⟨i, a⟩ : B ⊕ Σ i, Fin (k i)) = Sum.inr ⟨j, b⟩) : i = j ∧ a.val = b.val := by
  have h' := Sum.inr.inj h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h'
  subst h1
  exact ⟨rfl, congrArg Fin.val (eq_of_heq h2)⟩

theorem pv_inj (i : ι) (a b : ℕ) (ha : a ≤ k i + 1) (hb : b ≤ k i + 1) (h : pv k s t i a = pv k s t i b) :
    a = b ∨ (s i = t i ∧ ((a = 0 ∧ b = k i + 1) ∨ (a = k i + 1 ∧ b = 0))) := by
  rcases pv_cases k s t i a ha with ⟨a0, ea⟩ | ⟨a0, ea⟩ | ⟨ha', a0, ea⟩ <;>
  rcases pv_cases k s t i b hb with ⟨b0, eb⟩ | ⟨b0, eb⟩ | ⟨hb', b0, eb⟩ <;>
  rw [ea, eb] at h
  · left; omega
  · exact Or.inr ⟨Sum.inl.inj h, Or.inl ⟨a0, b0⟩⟩
  · exact absurd h (by simp)
  · exact Or.inr ⟨(Sum.inl.inj h).symm, Or.inr ⟨a0, b0⟩⟩
  · left; omega
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · have := (inr_inj' k h).2
    simp only at this
    left; omega

/-- the `j`-th edge of chain `i` -/
def ed (x : Σ i, Fin (k i + 1)) : Sym2 (B ⊕ Σ i, Fin (k i)) := s(pv k s t x.1 x.2.val, pv k s t x.1 (x.2.val + 1))

theorem ed_adj (h1 : ∀ i, s i = t i → 2 ≤ k i) (i : ι) (j : ℕ) (hj : j ≤ k i) :
    (Chain k s t).Adj (pv k s t i j) (pv k s t i (j + 1)) := by
  rw [Chain, SimpleGraph.fromRel_adj]
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    rw [pv_zero]
    rcases Nat.eq_zero_or_pos (k i) with hk | hk
    · rw [pv_end k s t i (0 + 1) (by omega)]
      refine ⟨fun h => ?_, Or.inl ⟨i, hk, rfl, rfl⟩⟩
      have := h1 i (Sum.inl.inj h)
      omega
    · rw [pv_mid k s t i 0 hk]
      exact ⟨by simp, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hm : m < k i := by omega
    rw [pv_mid k s t i m hm]
    rcases Nat.lt_or_ge (m + 1) (k i) with h | h
    · rw [pv_mid k s t i (m + 1) h]
      refine ⟨fun e => ?_, Or.inl ⟨rfl, rfl⟩⟩
      have := (inr_inj' k e).2
      simp only at this
      omega
    · rw [pv_end k s t i (m + 1 + 1) (by omega)]
      exact ⟨by simp, Or.inr (Or.inr ⟨rfl, show m + 1 = k i by omega⟩)⟩

theorem chain_edges [Fintype ι] [Fintype B] (h1 : ∀ i, s i = t i → 2 ≤ k i) (h2 : ∀ i j, k i = 0 → k j = 0 → i = j) :
    (Chain k s t).edgeSet.ncard = ∑ i, (k i + 1) := by
  have himg : (Chain k s t).edgeSet = Set.range (ed k s t) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      constructor
      · intro hab
        have key : ∀ a b, chainRel k s t a b → s(a, b) ∈ Set.range (ed k s t) := by
          rintro (a | ⟨i, p⟩) (b | ⟨j, q⟩) h
          · obtain ⟨i, hk, rfl, rfl⟩ := h
            refine ⟨⟨i, ⟨0, by omega⟩⟩, ?_⟩
            simp only [ed]
            rw [pv_zero, pv_end k s t i (0 + 1) (by omega)]
          · rcases h with ⟨hs, h0⟩ | ⟨ht, hl⟩
            · simp only at hs h0
              refine ⟨⟨j, ⟨0, by omega⟩⟩, ?_⟩
              have := q.isLt
              simp only [ed]
              rw [pv_zero, pv_mid k s t j 0 (by omega), hs]
              have e : (⟨0, by omega⟩ : Fin (k j)) = q := Fin.ext h0.symm
              rw [e]
            · simp only at ht hl
              have := q.isLt
              refine ⟨⟨j, ⟨q.val + 1, by omega⟩⟩, ?_⟩
              simp only [ed]
              rw [pv_mid k s t j q.val q.isLt, pv_end k s t j (q.val + 1 + 1) (by omega), ht]
              exact Sym2.eq_swap
          · exact h.elim
          · obtain ⟨hij, hpq⟩ := h
            simp only at hij hpq
            subst hij
            have := q.isLt
            refine ⟨⟨i, ⟨p.val + 1, by omega⟩⟩, ?_⟩
            simp only [ed]
            rw [pv_mid k s t i p.val p.isLt, pv_mid k s t i (p.val + 1) (by omega)]
            have : (⟨p.val + 1, by omega⟩ : Fin (k i)) = q := Fin.ext hpq.symm
            rw [this]
        rw [SimpleGraph.mem_edgeSet, Chain, SimpleGraph.fromRel_adj] at hab
        rcases hab.2 with h | h
        · exact key a b h
        · rw [Sym2.eq_swap]
          exact key b a h
      · rintro ⟨⟨i, j⟩, h⟩
        rw [← h]
        exact ed_adj k s t h1 i j.val (by have := j.isLt; omega)
  have hinj : Function.Injective (ed k s t) := by
    rintro ⟨i, ⟨j, hj⟩⟩ ⟨i', ⟨j', hj'⟩⟩ h
    simp only [ed] at h
    have hii : i = i' := by
      rcases Nat.eq_zero_or_pos (k i) with hk | hk
      · have j0 : j = 0 := by omega
        subst j0
        rw [pv_zero, pv_end k s t i (0 + 1) (by omega)] at h
        refine h2 i i' hk ?_
        by_contra hk'
        have hm : pv k s t i' j' = .inl (s i) ∨ pv k s t i' j' = .inl (t i) := by
          rcases Sym2.eq_iff.1 h with ⟨x, _⟩ | ⟨_, x⟩
          · exact Or.inl x.symm
          · exact Or.inr x.symm
        have hm' : pv k s t i' (j' + 1) = .inl (s i) ∨ pv k s t i' (j' + 1) = .inl (t i) := by
          rcases Sym2.eq_iff.1 h with ⟨_, x⟩ | ⟨x, _⟩
          · exact Or.inr x.symm
          · exact Or.inl x.symm
        rcases Nat.eq_zero_or_pos j' with h0 | h0
        · subst h0
          rw [pv_mid k s t i' 0 (by omega)] at hm'
          rcases hm' with x | x <;> exact absurd x (by simp)
        · obtain ⟨m, rfl⟩ : ∃ m, j' = m + 1 := ⟨j' - 1, by omega⟩
          rw [pv_mid k s t i' m (by omega)] at hm
          rcases hm with x | x <;> exact absurd x (by simp)
      · have key : ∀ m (hm : m < k i), pv k s t i' j' = .inr ⟨i, ⟨m, hm⟩⟩ ∨ pv k s t i' (j' + 1) = .inr ⟨i, ⟨m, hm⟩⟩ → i = i' := by
          intro m hm hx
          have : ∀ a, a ≤ k i' + 1 → pv k s t i' a = .inr ⟨i, ⟨m, hm⟩⟩ → i = i' := by
            intro a ha e
            rcases pv_cases k s t i' a ha with ⟨_, ea⟩ | ⟨_, ea⟩ | ⟨_, _, ea⟩ <;> rw [ea] at e
            · exact absurd e (by simp)
            · exact absurd e (by simp)
            · exact (inr_inj' k e).1.symm
          rcases hx with x | x
          · exact this j' (by omega) x
          · exact this (j' + 1) (by omega) x
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          rw [pv_mid k s t i 0 hk] at h
          rcases Sym2.eq_iff.1 h with ⟨_, x⟩ | ⟨_, x⟩
          · exact key 0 hk (Or.inr x.symm)
          · exact key 0 hk (Or.inl x.symm)
        · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
          have hm : m < k i := by omega
          rw [pv_mid k s t i m hm] at h
          rcases Sym2.eq_iff.1 h with ⟨x, _⟩ | ⟨x, _⟩
          · exact key m hm (Or.inl x.symm)
          · exact key m hm (Or.inr x.symm)
    subst hii
    have hjj : j = j' := by
      rcases Sym2.eq_iff.1 h with ⟨x, _⟩ | ⟨x, y⟩
      · rcases pv_inj k s t i j j' (by omega) (by omega) x with e | ⟨_, e⟩ <;> omega
      · rcases Nat.eq_zero_or_pos (k i) with hk | hk
        · omega
        rcases pv_inj k s t i j (j' + 1) (by omega) (by omega) x with e | ⟨e1, e⟩ <;>
        rcases pv_inj k s t i (j + 1) j' (by omega) (by omega) y with f | ⟨f1, f⟩
        · omega
        · have := h1 i f1; omega
        · have := h1 i e1; omega
        · have := h1 i e1; omega
    subst hjj
    rfl
  rw [himg, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp

end

theorem modelEdges : Bic.ModelEdges := by
  refine ⟨fun r s hr hs => ?_, fun r s d hr hs hd => ?_, fun a b c ha hb hc => ?_⟩
  · rw [chain_edges]
    · simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      omega
    · intro i _
      fin_cases i <;> simp <;> omega
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> omega
  · rw [chain_edges]
    · simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      omega
    · intro i hi
      fin_cases i <;> simp at hi ⊢ <;> omega
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> omega
  · rw [chain_edges]
    · simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      omega
    · intro i hi
      fin_cases i <;> simp at hi
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> omega

/-! ## PIso -/

set_option maxHeartbeats 1000000 in
theorem pIso_aux (n : ℕ) (hn : 13 ≤ n) (k : Fin 3 → ℕ) (k0 : k 0 = 5) (k1 : k 1 = 5) (k2 : k 2 = n - 12) :
    Nonempty (Chain (B := Fin 2) k ![0, 1, 0] ![0, 1, 1] ≃g P n) := by
  let off : Fin 3 → ℕ := ![1, 7, 12]
  have o0 : off 0 = 1 := rfl
  have o1 : off 1 = 7 := rfl
  have o2 : off 2 = 12 := rfl
  have hlt : ∀ (i : Fin 3) (j : Fin (k i)), off i + j.val < n := by
    intro i j
    have := j.isLt
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> omega
  obtain ⟨f, fl, fr⟩ : ∃ f : (Fin 2 ⊕ Σ i, Fin (k i)) → Fin n,
      (∀ b : Fin 2, (f (.inl b)).val = 6 * b.val) ∧ ∀ (i : Fin 3) (j : Fin (k i)), (f (.inr ⟨i, j⟩)).val = off i + j.val :=
    ⟨Sum.elim (fun b => ⟨6 * b.val, by have := b.isLt; omega⟩) (fun p => ⟨off p.1 + p.2.val, hlt p.1 p.2⟩),
      fun _ => rfl, fun _ _ => rfl⟩
  have hinj : Function.Injective f := by
    rintro (a | ⟨i, p⟩) (b | ⟨j, q⟩) h <;> replace h := congrArg Fin.val h <;> simp only [fl, fr] at h
    · congr 1; exact Fin.ext (by omega)
    · exfalso
      have := a.isLt; have := q.isLt
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> omega
    · exfalso
      have := b.isLt; have := p.isLt
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> omega
    · have hp := p.isLt
      have hq := q.isLt
      have hij : i = j := by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> omega
      subst hij
      have : p = q := Fin.ext (by omega)
      subst this
      rfl
  have hcard : Fintype.card (Fin 2 ⊕ Σ i, Fin (k i)) = Fintype.card (Fin n) := by
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_three, k0, k1, k2]
    omega
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩
  let s : Fin 3 → Fin 2 := ![0, 1, 0]
  let t : Fin 3 → Fin 2 := ![0, 1, 1]
  have fwd : ∀ a b, chainRel k s t a b → rel n (f a) (f b) ∨ rel n (f b) (f a) := by
    rintro (a | ⟨i, p⟩) (b | ⟨j, q⟩) h
    · obtain ⟨i, hi, rfl, rfl⟩ := h
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · omega
      · omega
      · have e0 : (f (.inl (s 2))).val = 0 := by rw [fl]; rfl
        have e1 : (f (.inl (t 2))).val = 6 := by rw [fl]; rfl
        have en : n = 12 := by omega
        omega
    · have hq := q.isLt
      have B := fr j q
      rcases h with ⟨hs, h0⟩ | ⟨ht, hl⟩
      · simp only at hs h0
        subst hs
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · have A : (f (.inl (s 0))).val = 0 := by rw [fl]; rfl
          exact Or.inl (Or.inl ⟨by omega, by omega⟩)
        · have A : (f (.inl (s 1))).val = 6 := by rw [fl]; rfl
          exact Or.inl (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
        · have A : (f (.inl (s 2))).val = 0 := by rw [fl]; rfl
          exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      · simp only at ht hl
        subst ht
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · have A : (f (.inl (t 0))).val = 0 := by rw [fl]; rfl
          exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · have A : (f (.inl (t 1))).val = 6 := by rw [fl]; rfl
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
        · have A : (f (.inl (t 2))).val = 6 := by rw [fl]; rfl
          exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
    · exact h.elim
    · obtain ⟨hij, hpq⟩ := h
      simp only at hij hpq
      subst hij
      have hp := p.isLt
      have hq := q.isLt
      have A := fr i p
      have B := fr i q
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have bwd : ∀ x y : Fin n, rel n x y → ∃ a b, f a = x ∧ f b = y ∧ (chainRel k s t a b ∨ chainRel k s t b a) := by
    intro x y h
    have hx := x.isLt
    have hy := y.isLt
    have mk : ∀ a b, (f a).val = x.val → (f b).val = y.val → (chainRel k s t a b ∨ chainRel k s t b a) →
        ∃ a b, f a = x ∧ f b = y ∧ (chainRel k s t a b ∨ chainRel k s t b a) :=
      fun a b h1 h2 h3 => ⟨a, b, Fin.ext h1, Fin.ext h2, h3⟩
    unfold rel at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h1', h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases c0 : x.val = 0
      · refine mk (.inl 0) (.inr ⟨0, ⟨0, by omega⟩⟩) ?_ ?_ (Or.inl (Or.inl ⟨rfl, rfl⟩))
        · rw [fl, Fin.val_zero]; omega
        · rw [fr, o0]; dsimp only; omega
      by_cases c5 : x.val = 5
      · refine mk (.inr ⟨0, ⟨4, by omega⟩⟩) (.inl 0) ?_ ?_ (Or.inr (Or.inr ⟨rfl, show 4 + 1 = k 0 by omega⟩))
        · rw [fr, o0]; dsimp only; omega
        · rw [fl, Fin.val_zero]; omega
      · refine mk (.inr ⟨0, ⟨x.val - 1, by omega⟩⟩) (.inr ⟨0, ⟨x.val, by omega⟩⟩) ?_ ?_
          (Or.inl ⟨rfl, show x.val = x.val - 1 + 1 by omega⟩)
        · rw [fr, o0]; dsimp only; omega
        · rw [fr, o0]; dsimp only; omega
    · by_cases c0 : x.val = 6
      · refine mk (.inl 1) (.inr ⟨1, ⟨0, by omega⟩⟩) ?_ ?_ (Or.inl (Or.inl ⟨rfl, rfl⟩))
        · rw [fl, Fin.val_one]; omega
        · rw [fr, o1]; dsimp only; omega
      by_cases c5 : x.val = 11
      · refine mk (.inr ⟨1, ⟨4, by omega⟩⟩) (.inl 1) ?_ ?_ (Or.inr (Or.inr ⟨rfl, show 4 + 1 = k 1 by omega⟩))
        · rw [fr, o1]; dsimp only; omega
        · rw [fl, Fin.val_one]; omega
      · refine mk (.inr ⟨1, ⟨x.val - 7, by omega⟩⟩) (.inr ⟨1, ⟨x.val - 6, by omega⟩⟩) ?_ ?_
          (Or.inl ⟨rfl, show x.val - 6 = x.val - 7 + 1 by omega⟩)
        · rw [fr, o1]; dsimp only; omega
        · rw [fr, o1]; dsimp only; omega
    · refine mk (.inr ⟨2, ⟨x.val - 12, by omega⟩⟩) (.inr ⟨2, ⟨x.val - 11, by omega⟩⟩) ?_ ?_
        (Or.inl ⟨rfl, show x.val - 11 = x.val - 12 + 1 by omega⟩)
      · rw [fr, o2]; dsimp only; omega
      · rw [fr, o2]; dsimp only; omega
    · refine mk (.inl 0) (.inr ⟨2, ⟨0, by omega⟩⟩) ?_ ?_ (Or.inl (Or.inl ⟨rfl, rfl⟩))
      · rw [fl, Fin.val_zero]; omega
      · rw [fr, o2]; dsimp only; omega
    · by_cases c : n = 12
      · omega
      refine mk (.inl 1) (.inr ⟨2, ⟨n - 13, by omega⟩⟩) ?_ ?_
        (Or.inl (Or.inr ⟨rfl, show n - 13 + 1 = k 2 by omega⟩))
      · rw [fl, Fin.val_one]; omega
      · rw [fr, o2]; dsimp only; omega
  refine ⟨⟨Equiv.ofBijective f hbij, fun {a b} => ?_⟩⟩
  change (P n).Adj (f a) (f b) ↔ (Chain k s t).Adj a b
  rw [P, Chain, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, hinj.ne_iff]
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · rintro (h | h)
    · obtain ⟨a', b', ha, hb, h'⟩ := bwd _ _ h
      rw [hinj ha, hinj hb] at h'
      exact h'
    · obtain ⟨b', a', hb, ha, h'⟩ := bwd _ _ h
      rw [hinj ha, hinj hb] at h'
      exact h'.symm
  · rintro (h | h)
    · exact fwd a b h
    · exact (fwd b a h).symm

theorem pIso : Bic.PIso := fun n hn =>
  pIso_aux n hn _ rfl rfl (show n - 11 - 1 = n - 12 by omega)

end Bic.Grow

end

section

namespace Bic.BicLeaf
open Bic Finset

/-! ### Facts on `S` -/

theorem xS {x : ℝ} (hx : 0 < x) {j : ℕ} (h : 1 ≤ j) : x * S x j ≤ S x (j + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [S_rec]
  linarith [S_nn hx i]

theorem S_pos2 {x : ℝ} (hx : 0 < x) {j : ℕ} (h : 2 ≤ j) : 0 < S x j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  exact S_pos hx i

theorem xS_lt {x : ℝ} (hx : 0 < x) {j : ℕ} (h : 3 ≤ j) : x * S x j < S x (j + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [S_rec]
  linarith [S_pos2 hx (show 2 ≤ i by omega)]

theorem S_mul {x : ℝ} (hx : 0 < x) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : S x i * S x j ≤ S x (i + j - 2) := by
  have h1 : S x 1 = 0 := by simp [S]
  by_cases hi1 : i = 1
  · rw [hi1, h1, zero_mul]; exact S_nn hx _
  by_cases hj1 : j = 1
  · rw [hj1, h1, mul_zero]; exact S_nn hx _
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 2 := ⟨i - 2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, j = q + 2 := ⟨j - 2, by omega⟩
  rw [show p + 2 + (q + 2) - 2 = p + q + 2 by omega, S_add]
  have := mul_nonneg (S_nn hx (p + 1)) (S_nn hx (q + 1))
  linarith

theorem S_even {x : ℝ} (hx : 0 < x) (k : ℕ) : 1 ≤ S x (2 * k) := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, S_rec]
    have := mul_nonneg hx.le (S_nn hx (2 * k + 1))
    linarith

/-! ### Recursion classes -/

/-- the recursion from `c - 1` on and monotonicity from `c` on -/
def Good (x : ℝ) (c : ℕ) (A : ℕ → ℝ) : Prop :=
  (∀ n, c ≤ n + 1 → A (n + 2) = x * A (n + 1) + A n) ∧ (∀ n, c ≤ n → x * A n ≤ A (n + 1))

theorem good_S {x : ℝ} (hx : 0 < x) {c : ℕ} (i k : ℕ) (h : k + 1 ≤ c + i) : Good x c (fun n => S x (n + i - k)) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · simp only
    rw [show n + 2 + i - k = (n + i - k) + 2 by omega, show n + 1 + i - k = (n + i - k) + 1 by omega, S_rec]
  · simp only
    rw [show n + 1 + i - k = (n + i - k) + 1 by omega]
    exact xS hx (by omega)

theorem Good.add {x : ℝ} {c : ℕ} {A B : ℕ → ℝ} (hA : Good x c A) (hB : Good x c B) : Good x c (fun n => A n + B n) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · simp only [hA.1 n hn, hB.1 n hn]; ring
  · simp only [mul_add]; exact add_le_add (hA.2 n hn) (hB.2 n hn)

theorem Good.mul {x : ℝ} {c : ℕ} {A : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hA : Good x c A) : Good x c (fun n => a * A n) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · simp only [hA.1 n hn]; ring
  · simp only
    have := mul_le_mul_of_nonneg_left (hA.2 n hn) ha
    linarith

theorem good_zero (x : ℝ) (c : ℕ) : Good x c (fun _ => 0) := ⟨fun _ _ => by simp, fun _ _ => by simp⟩

/-! ### The abstract induction -/

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

theorem peel_sub {K T : Finset V} (h : Peel G K T) : K ⊆ T := by
  induction h with
  | base => exact subset_rfl
  | add w _ _ _ ih => exact ih.trans (subset_insert _ _)

theorem lin (f : ℂ →ₗ[ℝ] ℝ) (x : ℝ) (a b : ℂ) : f ((x : ℂ) * a + b) = x * f a + f b := by
  rw [← Complex.real_smul, map_add, map_smul, smul_eq_mul]

theorem inter_erase {K T : Finset V} (h : K ⊆ T) (z : V) : K ∩ T.erase z = K.erase z := by
  ext a
  simp only [mem_inter, mem_erase]
  exact ⟨fun ha => ⟨ha.2.1, ha.1⟩, fun ha => ⟨ha.2, ha.1, h ha.2⟩⟩

theorem core (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (K : Finset V) (x : ℝ) (hx : 0 < x) (f : ℂ →ₗ[ℝ] ℝ)
    (A : ℕ → ℝ) (hA : Good x K.card A) (hK : f (W G K x) ≤ A K.card)
    (hdel : ∀ z ∈ K, ∀ U, Peel G (K.erase z) U → f (W G U x) ≤ A U.card) :
    ∀ T, Peel G K T → f (W G T x) ≤ A T.card := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro h
    cases h with
    | base => exact hK
    | @add T' w h' hw huniq =>
      have hT' : T' ⊂ insert w T' := ssubset_insert hw
      have hKT := peel_sub h'
      have hcard := card_le_card hKT
      rw [card_insert_of_notMem hw]
      by_cases hz : ∃ z ∈ T', G.Adj w z
      · obtain ⟨z, hz, hadj⟩ := hz
        rw [hL V G T' w z x hw hz hadj (fun a ha haw => huniq a ha z hz haw hadj), lin]
        have hU : T'.erase z ⊂ insert w T' := (erase_subset _ _).trans_ssubset hT'
        have hP := hS V G K T' (T'.erase z) h' (erase_subset _ _)
        rw [inter_erase hKT] at hP
        have h2 : f (W G (T'.erase z) x) ≤ A (T'.erase z).card := by
          by_cases hzK : z ∈ K
          · exact hdel z hzK _ hP
          · rw [erase_eq_of_notMem hzK] at hP
            exact ih _ hU hP
        have h1 := ih _ hT' h'
        have hm : (T'.erase z).card + 1 = T'.card := card_erase_add_one hz
        rw [← hm] at h1 hcard ⊢
        rw [hA.1 _ hcard]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hx.le) h2
      · rw [hI V G T' w x hw (fun a ha haw => hz ⟨a, ha, haw⟩), ← add_zero ((x : ℂ) * W G T' x), lin,
          map_zero, add_zero]
        exact (mul_le_mul_of_nonneg_left (ih _ hT' h') hx.le).trans (hA.2 _ hcard)

theorem core_lt (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (K : Finset V) (x : ℝ) (hx : 0 < x) (f : ℂ →ₗ[ℝ] ℝ)
    (A : ℕ → ℝ) (hA : Good x K.card A) (hlt : ∀ n, K.card ≤ n → x * A n < A (n + 1)) (hK : f (W G K x) ≤ A K.card)
    (hdel : ∀ z ∈ K, ∀ U, Peel G (K.erase z) U → f (W G U x) < A U.card) :
    ∀ T, Peel G K T → T ≠ K → f (W G T x) < A T.card := by
  have le := core hL hI hS K x hx f A hA hK (fun z hz U hU => (hdel z hz U hU).le)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro h hne
    cases h with
    | base => exact absurd rfl hne
    | @add T' w h' hw huniq =>
      have hT' : T' ⊂ insert w T' := ssubset_insert hw
      have hKT := peel_sub h'
      have hcard := card_le_card hKT
      rw [card_insert_of_notMem hw]
      by_cases hz : ∃ z ∈ T', G.Adj w z
      · obtain ⟨z, hz, hadj⟩ := hz
        rw [hL V G T' w z x hw hz hadj (fun a ha haw => huniq a ha z hz haw hadj), lin]
        have hU : T'.erase z ⊂ insert w T' := (erase_subset _ _).trans_ssubset hT'
        have hP := hS V G K T' (T'.erase z) h' (erase_subset _ _)
        rw [inter_erase hKT] at hP
        have hm : (T'.erase z).card + 1 = T'.card := card_erase_add_one hz
        have goal : x * f (W G T' x) + f (W G (T'.erase z) x) < x * A T'.card + A (T'.erase z).card := by
          by_cases hzK : z ∈ K
          · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (le _ h') hx.le) (hdel z hzK _ hP)
          · rw [erase_eq_of_notMem hzK] at hP
            have hne' : T' ≠ K := fun e => hzK (e ▸ hz)
            exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (ih _ hT' h' hne') hx) (le _ hP)
        rw [← hm] at goal hcard ⊢
        rw [hA.1 _ hcard]
        exact goal
      · rw [hI V G T' w x hw (fun a ha haw => hz ⟨a, ha, haw⟩), ← add_zero ((x : ℂ) * W G T' x), lin,
          map_zero, add_zero]
        exact (mul_le_mul_of_nonneg_left (le _ h') hx.le).trans_lt (hlt _ hcard)

theorem core_abs (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (K : Finset V) (x : ℝ) (hx : 0 < x) (f : ℂ →ₗ[ℝ] ℝ)
    (A : ℕ → ℝ) (hA : Good x K.card A) (hK : |f (W G K x)| ≤ A K.card)
    (hdel : ∀ z ∈ K, ∀ U, Peel G (K.erase z) U → |f (W G U x)| ≤ A U.card) :
    ∀ T, Peel G K T → |f (W G T x)| ≤ A T.card := by
  intro T hT
  rw [abs_le]
  have h1 := core hL hI hS K x hx f A hA (abs_le.1 hK).2 (fun z hz U hU => (abs_le.1 (hdel z hz U hU)).2) T hT
  have h2 := core hL hI hS K x hx (-f) A hA (by have := (abs_le.1 hK).1; simp only [LinearMap.neg_apply]; linarith)
    (fun z hz U hU => by have := (abs_le.1 (hdel z hz U hU)).1; simp only [LinearMap.neg_apply]; linarith) T hT
  simp only [LinearMap.neg_apply] at h2
  exact ⟨by linarith, h1⟩

/-! ### Forests -/

theorem W_empty (x : ℝ) : W G ∅ x = 1 := by
  unfold W
  exact Matrix.det_isEmpty

theorem forest (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (x : ℝ) (hx : 0 < x) (U : Finset V) (h : Peel G ∅ U) :
    0 ≤ (W G U x).re ∧ (W G U x).re ≤ S x (U.card + 2) ∧ (W G U x).im = 0 := by
  have key : ∀ (f : ℂ →ₗ[ℝ] ℝ) (A : ℕ → ℝ), Good x 0 A → f 1 ≤ A 0 → f (W G U x) ≤ A U.card := by
    intro f A hA h1
    refine core hL hI hS ∅ x hx f A (by simpa using hA) (by simpa [W_empty] using h1) ?_ U h
    intro z hz
    simp at hz
  have a := key Complex.reLm (fun n => S x (n + 2 - 0)) (good_S hx 2 0 (by omega)) (by simp [S])
  have b := key (-Complex.reLm) (fun _ => 0) (good_zero x 0) (by simp)
  have c := key Complex.imLm (fun _ => 0) (good_zero x 0) (by simp)
  have d := key (-Complex.imLm) (fun _ => 0) (good_zero x 0) (by simp)
  simp only [LinearMap.neg_apply, Complex.reLm_coe, Complex.imLm_coe, Nat.sub_zero] at a b c d
  exact ⟨by linarith, a, by linarith⟩

theorem peel_append {D F : Finset V} (h : Peel G ∅ F) (hd : Disjoint D F) (hn : ∀ a ∈ D, ∀ b ∈ F, ¬ G.Adj a b) :
    Peel G D (D ∪ F) := by
  induction h with
  | base => rw [union_empty]; exact Peel.base
  | @add T w _ hw huniq ih =>
    have h1 := ih (hd.mono_right (subset_insert _ _)) (fun a ha b hb => hn a ha b (mem_insert_of_mem hb))
    have hwD : w ∉ D := fun hwD => disjoint_left.1 hd hwD (mem_insert_self _ _)
    rw [union_insert]
    refine Peel.add w h1 (by simp [hw, hwD]) ?_
    intro a ha b hb haw hbw
    have mem : ∀ c ∈ D ∪ T, G.Adj w c → c ∈ T := by
      intro c hc hcw
      rcases mem_union.1 hc with hc | hc
      · exact absurd hcw.symm (hn c hc w (mem_insert_self _ _))
      · exact hc
    exact huniq a (mem a ha haw) b (mem b hb hbw) haw hbw

end

/-! ### The cycle weights -/

theorem om_cases (r : ℕ) : om r = if r % 4 = 0 then -1 else if r % 4 = 1 then Complex.I
    else if r % 4 = 2 then 1 else -Complex.I := by
  have h4 : (-Complex.I) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num
  have e : (-Complex.I) ^ r = (-Complex.I) ^ (r % 4) := by
    conv_lhs => rw [← Nat.div_add_mod r 4, pow_add, pow_mul, h4, one_pow, one_mul]
  have : r % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold om
  rw [e]
  generalize r % 4 = m at this ⊢
  interval_cases m <;> simp [pow_succ]

def h0 (r : ℕ) : ℝ := if r % 4 = 0 then 2 else 0

theorem om_re (r : ℕ) : (om r).re = (f2 r - h0 r) / 2 := by
  have : r % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [om_cases]
  unfold f2 h0
  generalize r % 4 = m at this ⊢
  interval_cases m <;> simp

theorem om_im (r : ℕ) : |(om r).im| = g2 r / 2 := by
  have : r % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have e : r % 2 = r % 4 % 2 := by omega
  rw [om_cases]
  unfold g2
  rw [e]
  generalize r % 4 = m at this ⊢
  interval_cases m <;> simp

theorem f2_nn (r : ℕ) : 0 ≤ f2 r := by unfold f2; split_ifs <;> norm_num
theorem g2_nn (r : ℕ) : 0 ≤ g2 r := by unfold g2; split_ifs <;> norm_num
theorem h0_nn (r : ℕ) : 0 ≤ h0 r := by unfold h0; split_ifs <;> norm_num
theorem zp_nn {x : ℝ} (hx : 0 < x) (r : ℕ) : 0 ≤ zp x r := add_nonneg (S_nn hx r) (f2_nn r)
theorem zp_pos {x : ℝ} (hx : 0 < x) {r : ℕ} (hr : 2 ≤ r) : 0 < zp x r := add_pos_of_pos_of_nonneg (S_pos2 hx hr) (f2_nn r)

theorem zc_re (x : ℝ) (r : ℕ) : (zc x r).re = S x r + f2 r - h0 r := by
  simp [zc, Complex.mul_re, om_re]; ring

theorem zc_im (x : ℝ) (r : ℕ) : |(zc x r).im| = g2 r := by
  have e : (zc x r).im = 2 * (om r).im := by simp [zc, Complex.mul_im]
  rw [e, abs_mul, om_im, abs_two]; ring

theorem zc_abs {x : ℝ} (hx : 0 < x) (r : ℕ) : |(zc x r).re| ≤ zp x r := by
  rw [zc_re, abs_le]
  unfold zp
  have hS := S_nn hx r
  have hf := f2_nn r
  by_cases h : r % 4 = 0
  · have h1 := S_even hx (r / 2)
    rw [show 2 * (r / 2) = r by omega] at h1
    have e : h0 r = 2 := if_pos h
    have e' : f2 r = 0 := if_neg (by omega)
    rw [e, e']
    constructor <;> linarith
  · have e : h0 r = 0 := if_neg h
    rw [e]
    constructor <;> linarith

theorem cyc_low {x : ℝ} (hx : 0 < x) (r : ℕ) : 0 ≤ S x (r + 2) + (zc x r).re := by
  rw [zc_re]
  have hS := S_nn hx r
  have hS2 := S_nn hx (r + 2)
  have hf := f2_nn r
  by_cases h : r % 4 = 0
  · have h1 := S_even hx (r / 2)
    have h2 := S_even hx (r / 2 + 1)
    rw [show 2 * (r / 2) = r by omega] at h1
    rw [show 2 * (r / 2 + 1) = r + 2 by omega] at h2
    have e : h0 r = 2 := if_pos h
    linarith
  · have e : h0 r = 0 := if_neg h
    rw [e]
    linarith

theorem bil_re {a b c d A B C D P Q R T : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    |T + a * P + c * Q + (a * c - b * d) * R| ≤ T + A * P + C * Q + (A * C + B * D) * R := by
  have m : ∀ {u U v : ℝ}, |u| ≤ U → 0 ≤ v → |u * v| ≤ U * v := fun h hv => by
    rw [abs_mul, abs_of_nonneg hv]; exact mul_le_mul_of_nonneg_right h hv
  have p : ∀ {u U v V : ℝ}, |u| ≤ U → |v| ≤ V → |u * v| ≤ U * V := fun h h' => by
    rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
  have h3 : |a * c - b * d| ≤ A * C + B * D := (abs_sub _ _).trans (add_le_add (p ha hc) (p hb hd))
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_of_nonneg hT).le (m ha hP))) (m hc hQ))) (m h3 hR))

theorem bil_im {a b c d A B C D P Q R : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) :
    |b * P + d * Q + (b * C' + d * A') * 0 + (a * d + b * c) * R| ≤ B * P + D * Q + (B * C + D * A) * R := by
  have m : ∀ {u U v : ℝ}, |u| ≤ U → 0 ≤ v → |u * v| ≤ U * v := fun h hv => by
    rw [abs_mul, abs_of_nonneg hv]; exact mul_le_mul_of_nonneg_right h hv
  have p : ∀ {u U v V : ℝ}, |u| ≤ U → |v| ≤ V → |u * v| ≤ U * V := fun h h' => by
    rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
  have h3 : |a * d + b * c| ≤ B * C + D * A := by
    refine (abs_add_le _ _).trans ?_
    have := add_le_add (p ha hd) (p hb hc)
    linarith
  rw [mul_zero, add_zero]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (m hb hP) (m hd hQ))) (m h3 hR))

/-! ### Comparators of the two-cycle class -/

theorem good_twA {x : ℝ} (hx : 0 < x) {r s c : ℕ} (h : r + s ≤ c + 1) (hs : 1 ≤ s) (hr : 1 ≤ r) :
    Good x c (fun n => twA r s n x) := by
  unfold twA
  simp only [Nat.sub_sub]
  exact (((good_S hx 2 0 (by omega)).add ((good_S hx 2 r (by omega)).mul (zp_nn hx r))).add
    ((good_S hx 2 s (by omega)).mul (zp_nn hx s))).add
    ((good_S hx 2 (r + s) (by omega)).mul (add_nonneg (mul_nonneg (zp_nn hx r) (zp_nn hx s))
      (mul_nonneg (g2_nn r) (g2_nn s))))

theorem good_twB {x : ℝ} (hx : 0 < x) {r s c : ℕ} (h : r + s ≤ c + 1) (hs : 1 ≤ s) (hr : 1 ≤ r) :
    Good x c (fun n => twB r s n x) := by
  unfold twB
  simp only [Nat.sub_sub]
  exact (((good_S hx 2 r (by omega)).mul (g2_nn r)).add ((good_S hx 2 s (by omega)).mul (g2_nn s))).add
    ((good_S hx 2 (r + s) (by omega)).mul (add_nonneg (mul_nonneg (g2_nn r) (zp_nn hx s))
      (mul_nonneg (g2_nn s) (zp_nn hx r))))

theorem twA_strict {x : ℝ} (hx : 0 < x) {r s c : ℕ} (h : r + s ≤ c + 1) (hs : 3 ≤ s) (hr : 3 ≤ r) (n : ℕ)
    (hn : c ≤ n) : x * twA r s n x < twA r s (n + 1) x := by
  have g := (((good_S hx (c := c) 2 r (by omega)).mul (zp_nn hx r)).add
    ((good_S hx 2 s (by omega)).mul (zp_nn hx s))).add
    ((good_S hx 2 (r + s) (by omega)).mul (add_nonneg (mul_nonneg (zp_nn hx r) (zp_nn hx s))
      (mul_nonneg (g2_nn r) (g2_nn s))))
  have a := g.2 n hn
  have b := xS_lt hx (show 3 ≤ n + 2 by omega)
  simp only at a
  unfold twA
  simp only [Nat.sub_sub]
  rw [show n + 1 + 2 = n + 2 + 1 by omega] at a ⊢
  linarith

/-- forests and one-cycle classes lie below `twA` -/
theorem twA_forest {x : ℝ} (hx : 0 < x) {r s n : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) (hn : r + s ≤ n + 2) :
    S x (n + 2) < twA r s n x := by
  unfold twA
  have a := mul_pos (zp_pos hx (show 2 ≤ r by omega)) (S_pos2 hx (show 2 ≤ n + 2 - r by omega))
  have b := mul_nonneg (zp_nn hx s) (S_nn hx (n + 2 - s))
  have c := mul_nonneg (add_nonneg (mul_nonneg (zp_nn hx r) (zp_nn hx s)) (mul_nonneg (g2_nn r) (g2_nn s)))
    (S_nn hx (n + 2 - r - s))
  linarith

theorem twA_cyc {x : ℝ} (hx : 0 < x) {r s n l : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) (hn : r + s ≤ n + 2) (hl : l = r ∨ l = s) :
    S x (n + 2) + zp x l * S x (n + 2 - l) < twA r s n x := by
  unfold twA
  have a := mul_pos (zp_pos hx (show 2 ≤ r by omega)) (S_pos2 hx (show 2 ≤ n + 2 - r by omega))
  have b := mul_pos (zp_pos hx (show 2 ≤ s by omega)) (S_pos2 hx (show 2 ≤ n + 2 - s by omega))
  have c := mul_nonneg (add_nonneg (mul_nonneg (zp_nn hx r) (zp_nn hx s)) (mul_nonneg (g2_nn r) (g2_nn s)))
    (S_nn hx (n + 2 - r - s))
  rcases hl with rfl | rfl <;> linarith

theorem twB_cyc {x : ℝ} (hx : 0 < x) {r s n l : ℕ} (hl : l = r ∨ l = s) :
    g2 l * S x (n + 2 - l) ≤ twB r s n x := by
  unfold twB
  have a := mul_nonneg (g2_nn r) (S_nn hx (n + 2 - r))
  have b := mul_nonneg (g2_nn s) (S_nn hx (n + 2 - s))
  have c := mul_nonneg (add_nonneg (mul_nonneg (g2_nn r) (zp_nn hx s)) (mul_nonneg (g2_nn s) (zp_nn hx r)))
    (S_nn hx (n + 2 - r - s))
  rcases hl with rfl | rfl <;> linarith

theorem twB_nn {x : ℝ} (hx : 0 < x) (r s n : ℕ) : 0 ≤ twB r s n x :=
  add_nonneg (add_nonneg (mul_nonneg (g2_nn r) (S_nn hx _)) (mul_nonneg (g2_nn s) (S_nn hx _)))
    (mul_nonneg (add_nonneg (mul_nonneg (g2_nn r) (zp_nn hx s)) (mul_nonneg (g2_nn s) (zp_nn hx r))) (S_nn hx _))

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/-! ### One cycle -/

theorem cycle (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (hT : PeelTrans) (x : ℝ) (hx : 0 < x) (C : Finset V) (l : ℕ)
    (hC : IsCyc G C l) (U : Finset V) (h : Peel G C U) :
    0 ≤ (W G U x).re ∧ (W G U x).re ≤ S x (U.card + 2) + zp x l * S x (U.card + 2 - l) ∧
      |(W G U x).im| ≤ g2 l * S x (U.card + 2 - l) := by
  obtain ⟨hl, hcard, hW, hdel⟩ := hC
  have hW' := hW x hx
  have F : ∀ z ∈ C, ∀ U, Peel G (C.erase z) U →
      0 ≤ (W G U x).re ∧ (W G U x).re ≤ S x (U.card + 2) ∧ (W G U x).im = 0 :=
    fun z hz U hU => forest hL hI hS x hx U (hT V G _ _ _ (hdel z hz) hU)
  have e2 : S x (l + 2 - l) = 1 := by rw [show l + 2 - l = 2 by omega, S_two]
  have hre : (W G C x).re = S x (l + 2) + (zc x l).re := by rw [hW']; simp
  have him : (W G C x).im = (zc x l).im := by rw [hW']; simp
  have hg : Good x C.card (fun n => g2 l * S x (n + 2 - l)) := (good_S hx 2 l (by omega)).mul (g2_nn l)
  have a := core hL hI hS C x hx Complex.reLm (fun n => S x (n + 2 - 0) + zp x l * S x (n + 2 - l))
    ((good_S hx 2 0 (by omega)).add ((good_S hx 2 l (by omega)).mul (zp_nn hx l)))
    (by
      simp only [Complex.reLm_coe, Nat.sub_zero]
      rw [hre, hcard, e2, mul_one]
      have := (abs_le.1 (zc_abs hx l)).2
      linarith)
    (fun z hz U hU => by
      simp only [Complex.reLm_coe, Nat.sub_zero]
      have := (F z hz U hU).2.1
      have := mul_nonneg (zp_nn hx l) (S_nn hx (U.card + 2 - l))
      linarith) U h
  have b := core hL hI hS C x hx (-Complex.reLm) (fun _ => 0) (good_zero _ _)
    (by
      simp only [LinearMap.neg_apply, Complex.reLm_coe]
      rw [hre]
      have := cyc_low hx l
      linarith)
    (fun z hz U hU => by
      simp only [LinearMap.neg_apply, Complex.reLm_coe]
      linarith [(F z hz U hU).1]) U h
  have c := core_abs hL hI hS C x hx Complex.imLm _ hg
    (by
      simp only [Complex.imLm_coe]
      rw [him, hcard, e2, mul_one, zc_im])
    (fun z hz U hU => by
      simp only [Complex.imLm_coe]
      rw [(F z hz U hU).2.2, abs_zero]
      exact mul_nonneg (g2_nn l) (S_nn hx _)) U h
  simp only [LinearMap.neg_apply, Complex.reLm_coe, Complex.imLm_coe, Nat.sub_zero] at a b c
  exact ⟨by linarith, a, c⟩

theorem cycle_abs (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (hT : PeelTrans) (x : ℝ) (hx : 0 < x) (C : Finset V) (l : ℕ)
    (hC : IsCyc G C l) (U : Finset V) (h : Peel G C U) :
    |(W G U x).re| ≤ S x (U.card + 2) + zp x l * S x (U.card + 2 - l) := by
  have := cycle hL hI hS hT x hx C l hC U h
  rw [abs_of_nonneg this.1]
  exact this.2.1

/-! ### Two disjoint cycles -/

theorem union_erase_del (hT : PeelTrans) {C D : Finset V} {l : ℕ} (hC : IsCyc G C l) (hd : Disjoint C D)
    (hn : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) {z : V} (hz : z ∈ C) {U : Finset V} (h : Peel G ((C ∪ D).erase z) U) :
    Peel G D U := by
  have e : (C ∪ D).erase z = D ∪ C.erase z := by
    rw [union_comm, erase_union_distrib, erase_eq_of_notMem (disjoint_left.1 hd hz)]
  rw [e] at h
  refine hT V G _ _ _ (peel_append (hC.2.2.2 z hz) (hd.symm.mono_right (erase_subset _ _)) ?_) h
  exact fun a ha b hb hab => hn b (mem_of_mem_erase hb) a ha hab.symm

/-- induction over the union of two cycles -/
theorem dbl (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (hT : PeelTrans) (x : ℝ) (hx : 0 < x) {C D : Finset V} {r s : ℕ}
    (hC : IsCyc G C r) (hD : IsCyc G D s) (hd : Disjoint C D) (hn : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b)
    (f : ℂ →ₗ[ℝ] ℝ) (A : ℕ → ℝ) (hA : Good x (r + s) A) (hK : f (W G (C ∪ D) x) ≤ A (r + s))
    (hr : ∀ U, Peel G C U → r + s ≤ U.card + 1 → f (W G U x) ≤ A U.card)
    (hs : ∀ U, Peel G D U → r + s ≤ U.card + 1 → f (W G U x) ≤ A U.card)
    (U : Finset V) (h : Peel G (C ∪ D) U) : f (W G U x) ≤ A U.card := by
  have hc : (C ∪ D).card = r + s := by rw [card_union_of_disjoint hd, hC.2.1, hD.2.1]
  refine core hL hI hS (C ∪ D) x hx f A (by rwa [hc]) (by rwa [hc]) ?_ U h
  intro z hz U hU
  have hcard : r + s ≤ U.card + 1 := by
    have := card_le_card (peel_sub hU)
    rw [card_erase_of_mem hz] at this
    omega
  rcases mem_union.1 hz with hz | hz
  · exact hs U (union_erase_del hT hC hd hn hz hU) hcard
  · rw [union_comm] at hU
    exact hr U (union_erase_del hT hD hd.symm (fun a ha b hb hab => hn b hb a ha hab.symm) hz hU) hcard

theorem dbl_base (x : ℝ) (hx : 0 < x) (hW : WDisj) {C D : Finset V} {r s : ℕ}
    (hC : IsCyc G C r) (hD : IsCyc G D s) (hd : Disjoint C D) (hn : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) :
    W G (C ∪ D) x = ((S x (r + 2) : ℂ) + zc x r) * ((S x (s + 2) : ℂ) + zc x s) := by
  rw [hW V G C D x hd hn, hC.2.2.1 x hx, hD.2.2.1 x hx]

theorem dbl_bounds (hL : WLeaf) (hI : WIsol) (hW : WDisj) (hS : PeelSub) (hT : PeelTrans) (x : ℝ) (hx : 0 < x)
    {C D : Finset V} {r s : ℕ} (hC : IsCyc G C r) (hD : IsCyc G D s) (hd : Disjoint C D)
    (hn : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) (U : Finset V) (h : Peel G (C ∪ D) U) :
    |(W G U x).re| < twA r s U.card x ∧ |(W G U x).im| ≤ twB r s U.card x := by
  have hr := hC.1
  have hs := hD.1
  have hc : (C ∪ D).card = r + s := by rw [card_union_of_disjoint hd, hC.2.1, hD.2.1]
  have hbase := dbl_base x hx hW hC hD hd hn
  have e1 : r + s + 2 - r = s + 2 := by omega
  have e2 : r + s + 2 - s = r + 2 := by omega
  have e3 : r + s + 2 - r - s = 2 := by omega
  have hre : (W G (C ∪ D) x).re = S x (r + 2) * S x (s + 2) + (zc x r).re * S x (s + 2) + (zc x s).re * S x (r + 2)
      + ((zc x r).re * (zc x s).re - (zc x r).im * (zc x s).im) * 1 := by
    rw [hbase]; simp [Complex.mul_re]; ring
  have him : (W G (C ∪ D) x).im = (zc x r).im * S x (s + 2) + (zc x s).im * S x (r + 2)
      + ((zc x r).im * 0 + (zc x s).im * 0) * 0 + ((zc x r).re * (zc x s).im + (zc x r).im * (zc x s).re) * 1 := by
    rw [hbase]; simp [Complex.mul_im]; ring
  have kre : |(W G (C ∪ D) x).re| < twA r s (r + s) x := by
    have a := bil_re (zc_abs hx r) (zc_im x r).le (zc_abs hx s) (zc_im x s).le (S_nn hx (s + 2)) (S_nn hx (r + 2))
      zero_le_one (mul_nonneg (S_nn hx (r + 2)) (S_nn hx (s + 2)))
    rw [hre]
    refine a.trans_lt ?_
    unfold twA
    rw [e3, e1, e2, S_two, S_add x r s]
    have := mul_pos (S_pos2 hx (show 2 ≤ r + 1 by omega)) (S_pos2 hx (show 2 ≤ s + 1 by omega))
    linarith
  have kim : |(W G (C ∪ D) x).im| ≤ twB r s (r + s) x := by
    have a := bil_im (C' := 0) (A' := 0) (zc_abs hx r) (zc_im x r).le (zc_abs hx s) (zc_im x s).le
      (S_nn hx (s + 2)) (S_nn hx (r + 2)) zero_le_one
    rw [him]
    unfold twB
    rw [e3, e1, e2, S_two]
    exact a
  have hcyc : ∀ (E : Finset V) (l : ℕ), (l = r ∨ l = s) → IsCyc G E l → ∀ U, Peel G E U → r + s ≤ U.card + 1 →
      |(W G U x).re| < twA r s U.card x ∧ |(W G U x).im| ≤ twB r s U.card x := by
    intro E l hl hE U hU hcard
    exact ⟨(cycle_abs hL hI hS hT x hx E l hE U hU).trans_lt (twA_cyc hx hr hs (by omega) hl),
      (cycle hL hI hS hT x hx E l hE U hU).2.2.trans (twB_cyc hx hl)⟩
  have gA : Good x (r + s) (fun n => twA r s n x) := good_twA hx (by omega) (by omega) (by omega)
  have gB : Good x (r + s) (fun n => twB r s n x) := good_twB hx (by omega) (by omega) (by omega)
  constructor
  · by_cases e : U = C ∪ D
    · rw [e, hc]; exact kre
    have main : ∀ f : ℂ →ₗ[ℝ] ℝ, (∀ w, |f w| = |w.re|) → f (W G U x) < twA r s U.card x := by
      intro f hf
      have bnd : ∀ w, |w.re| < twA r s (r + s) x → f w ≤ twA r s (r + s) x :=
        fun w hw => (le_abs_self _).trans (by rw [hf]; exact hw.le)
      refine core_lt hL hI hS (C ∪ D) x hx f (fun n => twA r s n x) (by rwa [hc])
        (fun n hn' => twA_strict hx (c := r + s) (by omega) hs hr n (by omega))
        (by rw [hc]; exact bnd _ kre) ?_ U h e
      intro z hz U' hU
      have hcard : r + s ≤ U'.card + 1 := by
        have := card_le_card (peel_sub hU)
        rw [card_erase_of_mem hz] at this
        omega
      refine (le_abs_self _).trans_lt ?_
      rw [hf]
      rcases mem_union.1 hz with hz | hz
      · exact (hcyc D s (Or.inr rfl) hD U' (union_erase_del hT hC hd hn hz hU) hcard).1
      · rw [union_comm] at hU
        exact (hcyc C r (Or.inl rfl) hC U'
          (union_erase_del hT hD hd.symm (fun a ha b hb hab => hn b hb a ha hab.symm) hz hU) hcard).1
    rw [abs_lt]
    have p := main Complex.reLm (fun w => rfl)
    have m := main (-Complex.reLm) (fun w => by simp)
    simp only [LinearMap.neg_apply, Complex.reLm_coe] at p m
    exact ⟨by linarith, p⟩
  · have main : ∀ f : ℂ →ₗ[ℝ] ℝ, (∀ w, |f w| = |w.im|) → f (W G U x) ≤ twB r s U.card x := by
      intro f hf
      have bnd : ∀ (w : ℂ) (n : ℕ), |w.im| ≤ twB r s n x → f w ≤ twB r s n x :=
        fun w n hw => (le_abs_self _).trans (by rw [hf]; exact hw)
      exact dbl hL hI hS hT x hx hC hD hd hn f (fun n => twB r s n x) gB (bnd _ _ kim)
        (fun U hU hcard => bnd _ _ (hcyc C r (Or.inl rfl) hC U hU hcard).2)
        (fun U hU hcard => bnd _ _ (hcyc D s (Or.inr rfl) hD U hU hcard).2) U h
    rw [abs_le]
    have p := main Complex.imLm (fun w => rfl)
    have m := main (-Complex.imLm) (fun w => by simp)
    simp only [LinearMap.neg_apply, Complex.imLm_coe] at p m
    exact ⟨by linarith, p⟩

/-! ### Two cycles sharing a vertex or joined by a path -/

theorem two_del (hT : PeelTrans) {K : Finset V} {r s : ℕ} (hK : IsTwo G K r s) (P : Finset V → Prop)
    (hf : ∀ U, Peel G ∅ U → K.card ≤ U.card + 1 → P U)
    (hc : ∀ C l, (l = r ∨ l = s) → IsCyc G C l → ∀ U, Peel G C U → K.card ≤ U.card + 1 → P U)
    (hd : ∀ C D, IsCyc G C r → IsCyc G D s → Disjoint C D → (∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) →
      ∀ U, Peel G (C ∪ D) U → K.card ≤ U.card + 1 → P U) :
    ∀ z ∈ K, ∀ U, Peel G (K.erase z) U → P U := by
  intro z hz U hU
  have hcard : K.card ≤ U.card + 1 := by
    have := card_le_card (peel_sub hU)
    rw [card_erase_of_mem hz] at this
    omega
  rcases hK.2.2.2.2 z hz with h | ⟨C, hC, h⟩ | ⟨C, hC, h⟩ | ⟨C, D, hC, hD, hdj, hn, h⟩
  · exact hf U (hT V G _ _ _ h hU) hcard
  · exact hc C r (Or.inl rfl) hC U (hT V G _ _ _ h hU) hcard
  · exact hc C s (Or.inr rfl) hC U (hT V G _ _ _ h hU) hcard
  · exact hd C D hC hD hdj hn U (hT V G _ _ _ h hU) hcard

theorem two_base {x : ℝ} (hx : 0 < x) {K : Finset V} {r s : ℕ} (hK : IsTwo G K r s) :
    |(W G K x).re| ≤ twA r s K.card x ∧ |(W G K x).im| ≤ twB r s K.card x := by
  have h := hK.2.2.2.1 x hx
  constructor
  · have e : (W G K x).re = S x (K.card + 2) + (zc x r).re * S x (K.card + 2 - r) + (zc x s).re * S x (K.card + 2 - s)
        + ((zc x r).re * (zc x s).re - (zc x r).im * (zc x s).im) * S x (K.card + 2 - r - s) := by
      rw [h]; simp [twoW, Complex.mul_re, Complex.mul_im]
    rw [e]
    exact bil_re (zc_abs hx r) (zc_im x r).le (zc_abs hx s) (zc_im x s).le (S_nn hx _) (S_nn hx _) (S_nn hx _)
      (S_nn hx _)
  · have e : (W G K x).im = (zc x r).im * S x (K.card + 2 - r) + (zc x s).im * S x (K.card + 2 - s)
        + ((zc x r).im * 0 + (zc x s).im * 0) * 0
        + ((zc x r).re * (zc x s).im + (zc x r).im * (zc x s).re) * S x (K.card + 2 - r - s) := by
      rw [h]; simp [twoW, Complex.mul_re, Complex.mul_im]
    rw [e]
    exact bil_im (C' := 0) (A' := 0) (zc_abs hx r) (zc_im x r).le (zc_abs hx s) (zc_im x s).le
      (S_nn hx _) (S_nn hx _) (S_nn hx _)

end

theorem lTwo (hL : WLeaf) (hI : WIsol) (hW : WDisj) (hS : PeelSub) (hT : PeelTrans) : LTwo := by
  intro V _ G K T r s hK hP x hx
  have hr := hK.1
  have hs := hK.2.1
  have hrs := hK.2.2.1
  have base := two_base hx hK
  have del : ∀ z ∈ K, ∀ U, Peel G (K.erase z) U →
      |(W G U x).re| ≤ twA r s U.card x ∧ |(W G U x).im| ≤ twB r s U.card x := by
    refine two_del hT hK _ ?_ ?_ ?_
    · intro U hU hcard
      have F := forest hL hI hS x hx U hU
      refine ⟨?_, ?_⟩
      · rw [abs_of_nonneg F.1]
        exact F.2.1.trans (twA_forest hx hr hs (by omega)).le
      · rw [F.2.2, abs_zero]; exact twB_nn hx _ _ _
    · intro C l hl hC U hU hcard
      exact ⟨(cycle_abs hL hI hS hT x hx C l hC U hU).trans (twA_cyc hx hr hs (by omega) hl).le,
        (cycle hL hI hS hT x hx C l hC U hU).2.2.trans (twB_cyc hx hl)⟩
    · intro C D hC hD hd hn U hU _
      have := dbl_bounds hL hI hW hS hT x hx hC hD hd hn U hU
      exact ⟨this.1.le, this.2⟩
  exact ⟨core_abs hL hI hS K x hx Complex.reLm (fun n => twA r s n x) (good_twA hx hrs (by omega) (by omega))
      base.1 (fun z hz U hU => (del z hz U hU).1) T hP,
    core_abs hL hI hS K x hx Complex.imLm (fun n => twB r s n x) (good_twB hx hrs (by omega) (by omega))
      base.2 (fun z hz U hU => (del z hz U hU).2) T hP⟩

theorem l66 (hL : WLeaf) (hI : WIsol) (hW : WDisj) (hS : PeelSub) (hT : PeelTrans) : L66 := by
  intro V _ G K T hK hP hne x hx
  have hrs := hK.2.2.1
  have base := (two_base hx hK).1
  have del : ∀ z ∈ K, ∀ U, Peel G (K.erase z) U → |(W G U x).re| < twA 6 6 U.card x := by
    refine two_del hT hK _ ?_ ?_ ?_
    · intro U hU hcard
      have F := forest hL hI hS x hx U hU
      rw [abs_of_nonneg F.1]
      exact F.2.1.trans_lt (twA_forest hx (by omega) (by omega) (by omega))
    · intro C l hl hC U hU hcard
      exact (cycle_abs hL hI hS hT x hx C l hC U hU).trans_lt (twA_cyc hx (by omega) (by omega) (by omega) hl)
    · intro C D hC hD hd hn U hU _
      exact (dbl_bounds hL hI hW hS hT x hx hC hD hd hn U hU).1
  have main : ∀ f : ℂ →ₗ[ℝ] ℝ, (∀ w, |f w| = |w.re|) → f (W G T x) < twA 6 6 T.card x := by
    intro f hf
    refine core_lt hL hI hS K x hx f (fun n => twA 6 6 n x) (good_twA hx hrs (by omega) (by omega))
      (fun n hn => twA_strict hx hrs (by omega) (by omega) n hn)
      ((le_abs_self _).trans (by rw [hf]; exact base))
      (fun z hz U hU => (le_abs_self _).trans_lt (by rw [hf]; exact del z hz U hU)) T hP (Ne.symm hne)
  rw [abs_lt]
  have p := main Complex.reLm (fun w => rfl)
  have m := main (-Complex.reLm) (fun w => by simp)
  simp only [LinearMap.neg_apply, Complex.reLm_coe] at p m
  exact ⟨by linarith, p⟩

/-! ### Two triangles -/

theorem s4 (x : ℝ) : S x 4 = x ^ 2 + 1 := by rw [S_rec x 2, S_three, S_two]; ring
theorem s5 (x : ℝ) : S x 5 = x ^ 3 + 2 * x := by rw [S_rec x 3, s4, S_three]; ring

theorem zc_three (x : ℝ) : zc x 3 = (x : ℂ) - 2 * Complex.I := by
  rw [zc, om_cases, S_three]; simp; ring

theorem l33 (hL : WLeaf) (hI : WIsol) (hW : WDisj) (hS : PeelSub) (hT : PeelTrans) : L33 := by
  intro V _ G K T hK hP x hx
  have hrs := hK.2.2.1
  have hzp : zp x 3 = x := by simp [zp, f2, S_three]
  have hbase : (W G K x).re = S x (K.card + 2) + 2 * x * S x (K.card - 1) + (x ^ 2 - 4) * S x (K.card - 4) := by
    rw [hK.2.2.2.1 x hx]
    simp only [twoW, zc_three]
    rw [show K.card + 2 - 3 = K.card - 1 by omega, show K.card - 1 - 3 = K.card - 4 by omega]
    simp [Complex.mul_re, Complex.mul_im]; ring
  have hdre : ∀ C D : Finset V, IsCyc G C 3 → IsCyc G D 3 → Disjoint C D → (∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) →
      (W G (C ∪ D) x).re = (S x 5 + x) ^ 2 - 4 := by
    intro C D hC hD hd hn
    rw [dbl_base x hx hW hC hD hd hn, zc_three]
    simp [Complex.mul_re, Complex.mul_im]; ring
  have upper : ∀ e : ℝ, 0 ≤ e → x ^ 2 - 4 ≤ e →
      (W G T x).re ≤ S x (T.card + 2) + 2 * x * S x (T.card - 1) + e * S x (T.card - 4) := by
    intro e he he4
    let A : ℕ → ℝ := fun n => S x (n + 2 - 0) + 2 * x * S x (n + 0 - 1) + e * S x (n + 0 - 4)
    have gA : ∀ c, 5 ≤ c → Good x c A := fun c hc =>
      ((good_S hx 2 0 (by omega)).add ((good_S hx 0 1 (by omega)).mul (by positivity))).add
        ((good_S hx 0 4 (by omega)).mul he)
    have low : ∀ n, S x (n + 2) + x * S x (n - 1) ≤ A n := by
      intro n
      have a := mul_nonneg hx.le (S_nn hx (n - 1))
      have b := mul_nonneg he (S_nn hx (n - 4))
      simp only [A, Nat.sub_zero, Nat.add_zero]
      linarith
    have low' : ∀ n, S x (n + 2) ≤ A n := fun n => by
      have := low n
      have := mul_nonneg hx.le (S_nn hx (n - 1))
      linarith
    have cyc : ∀ (E : Finset V), IsCyc G E 3 → ∀ U, Peel G E U → Complex.reLm (W G U x) ≤ A U.card := by
      intro E hE U hU
      have := (cycle hL hI hS hT x hx E 3 hE U hU).2.1
      rw [hzp, show U.card + 2 - 3 = U.card - 1 by omega] at this
      exact this.trans (low _)
    have r := core hL hI hS K x hx Complex.reLm A (gA _ (by omega)) (by
        simp only [Complex.reLm_coe, A, Nat.sub_zero, Nat.add_zero]
        rw [hbase]
        have := mul_le_mul_of_nonneg_right he4 (S_nn hx (K.card - 4))
        linarith) (by
        refine two_del hT hK _ ?_ ?_ ?_
        · intro U hU _
          exact (forest hL hI hS x hx U hU).2.1.trans (low' _)
        · intro C l hl hC U hU _
          obtain rfl : l = 3 := by omega
          exact cyc C hC U hU
        · intro C D hC hD hd hn U hU _
          refine dbl hL hI hS hT x hx hC hD hd hn _ A (gA _ (by omega)) ?_
            (fun U hU _ => cyc C hC U hU) (fun U hU _ => cyc D hD U hU) U hU
          simp only [Complex.reLm_coe, A, Nat.sub_zero, Nat.add_zero]
          rw [hdre C D hC hD hd hn, show 3 + 3 + 2 = 3 + 3 + 2 from rfl, S_add x 3 3,
            show 3 + 3 - 1 = 5 from rfl, show 3 + 3 - 4 = 2 from rfl, S_two]
          have := sq_nonneg (S x (3 + 1))
          linarith [show S x (3 + 2) = S x 5 from rfl]) T hP
    simpa [A] using r
  have lower : -(4 * S x (T.card - 4)) ≤ (W G T x).re := by
    let A : ℕ → ℝ := fun n => 4 * S x (n + 0 - 4)
    have gA : ∀ c, 5 ≤ c → Good x c A := fun c hc => (good_S hx 0 4 (by omega)).mul (by norm_num)
    have nn : ∀ n, 0 ≤ A n := fun n => mul_nonneg (by norm_num) (S_nn hx _)
    have cyc : ∀ (E : Finset V), IsCyc G E 3 → ∀ U, Peel G E U → (-Complex.reLm) (W G U x) ≤ A U.card := by
      intro E hE U hU
      have := (cycle hL hI hS hT x hx E 3 hE U hU).1
      have := nn U.card
      simp only [LinearMap.neg_apply, Complex.reLm_coe]
      linarith
    have r := core hL hI hS K x hx (-Complex.reLm) A (gA _ (by omega)) (by
        simp only [LinearMap.neg_apply, Complex.reLm_coe, A, Nat.add_zero]
        rw [hbase]
        have a := S_nn hx (K.card + 2)
        have b := mul_nonneg hx.le (S_nn hx (K.card - 1))
        have c := mul_nonneg (sq_nonneg x) (S_nn hx (K.card - 4))
        linarith) (by
        refine two_del hT hK _ ?_ ?_ ?_
        · intro U hU _
          have := (forest hL hI hS x hx U hU).1
          have := nn U.card
          simp only [LinearMap.neg_apply, Complex.reLm_coe]
          linarith
        · intro C l hl hC U hU _
          obtain rfl : l = 3 := by omega
          exact cyc C hC U hU
        · intro C D hC hD hd hn U hU _
          refine dbl hL hI hS hT x hx hC hD hd hn _ A (gA _ (by omega)) ?_
            (fun U hU _ => cyc C hC U hU) (fun U hU _ => cyc D hD U hU) U hU
          simp only [LinearMap.neg_apply, Complex.reLm_coe, A, Nat.add_zero]
          rw [hdre C D hC hD hd hn, show 3 + 3 - 4 = 2 from rfl, S_two]
          have := sq_nonneg (S x 5 + x)
          linarith) T hP
    simp only [LinearMap.neg_apply, Complex.reLm_coe, A, Nat.add_zero] at r
    linarith
  refine ⟨fun h2 => ?_, fun h2 => ?_, lower⟩
  · have : x ^ 2 - 4 ≤ 0 := by nlinarith
    have := upper 0 le_rfl this
    unfold ttM
    linarith
  · have : 0 ≤ x ^ 2 - 4 := by nlinarith
    have := upper (x ^ 2 - 4) this le_rfl
    unfold ttD
    linarith

/-! ### Theta graphs -/

theorem theta_re (a b c : ℕ) (x : ℝ) : (thetaW a b c x).re =
    S x (a + b + c + 1) + S x (a + b) * S x (c + 1) + S x (a + b + c - 1) - S x (c - 1) * S x a * S x b
    + (f2 (a + b) - h0 (a + b)) * S x (c + 1) + (f2 (a + c) - h0 (a + c)) * S x (b + 1)
    + (f2 (b + c) - h0 (b + c)) * S x (a + 1) := by
  simp [thetaW, Complex.mul_re, om_re]; ring

theorem theta_im (a b c : ℕ) (x : ℝ) : (thetaW a b c x).im =
    2 * (om (a + b)).im * S x (c + 1) + 2 * (om (a + c)).im * S x (b + 1) + 2 * (om (b + c)).im * S x (a + 1) := by
  simp [thetaW, Complex.mul_im, Complex.mul_re]

theorem two_om_le {x : ℝ} (hx : 0 < x) (l j : ℕ) : |2 * (om l).im * S x j| ≤ g2 l * S x j := by
  rw [abs_mul, abs_mul, abs_two, om_im, abs_of_nonneg (S_nn hx j)]
  exact le_of_eq (by ring)

theorem lTheta (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (hT : PeelTrans) : LTheta := by
  intro V _ G K T a b c hK hP x hx
  obtain ⟨ha, hab, hbc, hb, hcard, hW, hdel⟩ := hK
  have e1 : K.card + 2 = a + b + c + 1 := by omega
  have e2 : K.card + 2 - (a + b) = c + 1 := by omega
  have e3 : K.card + 2 - (a + c) = b + 1 := by omega
  have e4 : K.card + 2 - (b + c) = a + 1 := by omega
  have e5 : K.card = a + b + c - 1 := by omega
  have gA : Good x K.card (fun n => thA a b c n x) := by
    unfold thA
    exact (((((good_S hx 2 0 (by omega)).add ((good_S hx 2 (a + b) (by omega)).mul (S_nn hx _))).add
      (good_S hx 0 0 (by omega))).add ((good_S hx 2 (a + b) (by omega)).mul (f2_nn _))).add
      ((good_S hx 2 (a + c) (by omega)).mul (f2_nn _))).add ((good_S hx 2 (b + c) (by omega)).mul (f2_nn _))
  have gB : Good x K.card (fun n => thB a b c n x) := by
    unfold thB
    exact (((good_S hx 2 (a + b) (by omega)).mul (g2_nn _)).add ((good_S hx 2 (a + c) (by omega)).mul (g2_nn _))).add
      ((good_S hx 2 (b + c) (by omega)).mul (g2_nn _))
  have nA : ∀ n, S x (n + 2) ≤ thA a b c n x ∧ ∀ l, (l = a + b ∨ l = a + c ∨ l = b + c) → a + b + c ≤ n + 2 →
      S x (n + 2) + zp x l * S x (n + 2 - l) ≤ thA a b c n x := by
    intro n
    have p1 := mul_nonneg (S_nn hx (a + b)) (S_nn hx (n + 2 - (a + b)))
    have p2 := S_nn hx n
    have q1 := mul_nonneg (f2_nn (a + b)) (S_nn hx (n + 2 - (a + b)))
    have q2 := mul_nonneg (f2_nn (a + c)) (S_nn hx (n + 2 - (a + c)))
    have q3 := mul_nonneg (f2_nn (b + c)) (S_nn hx (n + 2 - (b + c)))
    unfold thA
    refine ⟨by linarith, fun l hl hn => ?_⟩
    have m := S_mul hx (show 1 ≤ l by omega) (show 1 ≤ n + 2 - l by omega)
    rw [show l + (n + 2 - l) - 2 = n by omega] at m
    unfold zp
    rcases hl with rfl | rfl | rfl <;> linarith
  have nB : ∀ n, 0 ≤ thB a b c n x ∧ ∀ l, (l = a + b ∨ l = a + c ∨ l = b + c) →
      g2 l * S x (n + 2 - l) ≤ thB a b c n x := by
    intro n
    have q1 := mul_nonneg (g2_nn (a + b)) (S_nn hx (n + 2 - (a + b)))
    have q2 := mul_nonneg (g2_nn (a + c)) (S_nn hx (n + 2 - (a + c)))
    have q3 := mul_nonneg (g2_nn (b + c)) (S_nn hx (n + 2 - (b + c)))
    unfold thB
    refine ⟨by linarith, fun l hl => ?_⟩
    rcases hl with rfl | rfl | rfl <;> linarith
  have base_re : |(W G K x).re| ≤ thA a b c K.card x := by
    rw [hW x hx, theta_re]
    unfold thA
    rw [e2, e3, e4, e1, ← e5]
    have prod0 : 0 ≤ S x (c - 1) * S x a * S x b := mul_nonneg (mul_nonneg (S_nn hx _) (S_nn hx _)) (S_nn hx _)
    have p1 := mul_nonneg (S_nn hx (a + b)) (S_nn hx (c + 1))
    have p2 := S_nn hx K.card
    have nN : S x K.card ≤ S x (a + b + c + 1) := by
      rw [← e1, S_rec]
      have := mul_nonneg hx.le (S_nn hx (K.card + 1))
      linarith
    have hh : ∀ l, h0 l = 0 ∨ (h0 l = 2 ∧ (l % 2 = 0 → 1 ≤ S x l) ∧ l % 2 = 0) := by
      intro l
      unfold h0
      split_ifs with h
      · refine Or.inr ⟨rfl, fun he => ?_, by omega⟩
        have := S_even hx (l / 2)
        rwa [show 2 * (l / 2) = l by omega] at this
      · exact Or.inl rfl
    have tm : ∀ l j, l + j = a + b + c + 1 → 1 ≤ l → 1 ≤ j → h0 l * S x j ≤ 2 * S x K.card := by
      intro l j hlj hl hj
      rcases hh l with h | ⟨h, hs, he⟩
      · rw [h, zero_mul]; linarith
      have m := S_mul hx hl hj
      rw [show l + j - 2 = K.card by omega] at m
      have := le_mul_of_one_le_left (S_nn hx j) (hs he)
      rw [h]; linarith
    have mid : h0 (a + c) * S x (b + 1) + S x (c - 1) * S x a * S x b ≤ 2 * S x K.card := by
      have split : S x K.card = S x (a + c) * S x (b + 1) + S x (a + c - 1) * S x b := by
        have := S_add x (a + c - 2) (b - 1)
        rwa [show a + c - 2 + (b - 1) + 2 = K.card by omega, show a + c - 2 + 2 = a + c by omega,
          show b - 1 + 2 = b + 1 by omega, show a + c - 2 + 1 = a + c - 1 by omega,
          show b - 1 + 1 = b by omega] at this
      have low : S x (c - 1) * S x a * S x b ≤ S x (a + c - 1) * S x b := by
        refine mul_le_mul_of_nonneg_right ?_ (S_nn hx b)
        by_cases hc2 : c = 2
        · rw [hc2, show S x (2 - 1) = 0 by simp [S], zero_mul]; exact S_nn hx _
        by_cases hc1 : c = 1
        · omega
        have := S_add x (c - 3) a
        rw [show c - 3 + a + 2 = a + c - 1 by omega, show c - 3 + 2 = c - 1 by omega,
          show c - 3 + 1 = c - 2 by omega] at this
        have m := mul_nonneg (S_nn hx (c - 2)) (S_nn hx (a + 1))
        have up : S x a ≤ S x (a + 2) := by
          rw [S_rec]
          have := mul_nonneg hx.le (S_nn hx (a + 1))
          linarith
        have := mul_le_mul_of_nonneg_left up (S_nn hx (c - 1))
        linarith
      have q := mul_nonneg (S_nn hx (a + c)) (S_nn hx (b + 1))
      have q' := mul_nonneg (S_nn hx (a + c - 1)) (S_nn hx b)
      rcases hh (a + c) with h | ⟨h, hs, he⟩
      · rw [h, zero_mul]; linarith
      have := le_mul_of_one_le_left (S_nn hx (b + 1)) (hs he)
      rw [h]; linarith
    have t1 : h0 (a + b) * S x (c + 1) ≤ 2 * (S x (a + b) * S x (c + 1)) := by
      rcases hh (a + b) with h | ⟨h, hs, he⟩
      · rw [h, zero_mul]; linarith
      have := le_mul_of_one_le_left (S_nn hx (c + 1)) (hs he)
      rw [h]; linarith
    have t3 := tm (b + c) (a + 1) (by omega) (by omega) (by omega)
    have q : ∀ l j, 0 ≤ f2 l * S x j ∧ 0 ≤ h0 l * S x j :=
      fun l j => ⟨mul_nonneg (f2_nn l) (S_nn hx j), mul_nonneg (h0_nn l) (S_nn hx j)⟩
    have q1 := q (a + b) (c + 1)
    have q2 := q (a + c) (b + 1)
    have q3 := q (b + c) (a + 1)
    rw [abs_le]
    simp only [sub_mul]
    constructor
    · linarith [q1.1, q2.1, q3.1]
    · linarith [q1.2, q2.2, q3.2]
  have base_im : |(W G K x).im| ≤ thB a b c K.card x := by
    rw [hW x hx, theta_im]
    unfold thB
    rw [e2, e3, e4]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (two_om_le hx _ _) (two_om_le hx _ _))) (two_om_le hx _ _))
  have del : ∀ z ∈ K, ∀ U, Peel G (K.erase z) U →
      |(W G U x).re| ≤ thA a b c U.card x ∧ |(W G U x).im| ≤ thB a b c U.card x := by
    intro z hz U hU
    have hc : a + b + c ≤ U.card + 2 := by
      have := card_le_card (peel_sub hU)
      rw [card_erase_of_mem hz] at this
      omega
    rcases hdel z hz with h | ⟨C, l, hl, hC, h⟩
    · have F := forest hL hI hS x hx U (hT V G _ _ _ h hU)
      refine ⟨?_, ?_⟩
      · rw [abs_of_nonneg F.1]; exact F.2.1.trans (nA _).1
      · rw [F.2.2, abs_zero]; exact (nB _).1
    · have h' := hT V G _ _ _ h hU
      exact ⟨(cycle_abs hL hI hS hT x hx C l hC U h').trans ((nA _).2 l hl hc),
        (cycle hL hI hS hT x hx C l hC U h').2.2.trans ((nB _).2 l hl)⟩
  exact ⟨core_abs hL hI hS K x hx Complex.reLm _ gA base_re (fun z hz U hU => (del z hz U hU).1) T hP,
    core_abs hL hI hS K x hx Complex.imLm _ gB base_im (fun z hz U hU => (del z hz U hU).2) T hP⟩

/-! ### The five exceptional thetas -/

theorem s6 (x : ℝ) : S x 6 = x ^ 4 + 3 * x ^ 2 + 1 := by rw [S_rec x 4, s5, s4]; ring
theorem s7 (x : ℝ) : S x 7 = x ^ 5 + 4 * x ^ 3 + 3 * x := by rw [S_rec x 5, s6, s5]; ring
theorem s8 (x : ℝ) : S x 8 = x ^ 6 + 5 * x ^ 4 + 6 * x ^ 2 + 1 := by rw [S_rec x 6, s7, s6]; ring
theorem s9 (x : ℝ) : S x 9 = x ^ 7 + 6 * x ^ 5 + 10 * x ^ 3 + 4 * x := by rw [S_rec x 7, s8, s7]; ring
theorem s10 (x : ℝ) : S x 10 = x ^ 8 + 7 * x ^ 6 + 15 * x ^ 4 + 10 * x ^ 2 + 1 := by rw [S_rec x 8, s9, s8]; ring
theorem s11 (x : ℝ) : S x 11 = x ^ 9 + 8 * x ^ 7 + 21 * x ^ 5 + 20 * x ^ 3 + 5 * x := by rw [S_rec x 9, s10, s9]; ring
theorem s12 (x : ℝ) : S x 12 = x ^ 10 + 9 * x ^ 8 + 28 * x ^ 6 + 35 * x ^ 4 + 15 * x ^ 2 + 1 := by
  rw [S_rec x 10, s11, s10]; ring

/-- comparator with value `u` at `n0 - 1` vertices and `v` at `n0` -/
def cmp (x u v : ℝ) (n0 n : ℕ) : ℝ := v * S x (n + 2 - n0) + u * S x (n + 1 - n0)

theorem good_cmp {x u v : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hv : 0 ≤ v) (n0 : ℕ) : Good x n0 (cmp x u v n0) :=
  ((good_S hx 2 n0 (by omega)).mul hv).add ((good_S hx 1 n0 (by omega)).mul hu)

theorem cmp_dom {x u v : ℝ} (hx : 0 < x) {n0 : ℕ} (h4 : 1 ≤ n0) (hu : 0 ≤ u) (hv : 0 ≤ v) (i k l : ℕ) (c : ℝ)
    (d : ℝ) (j : ℕ) (hj : j + 1 ≤ n0 + i) (hl : l + 1 ≤ n0 + k)
    (b0 : c * S x (n0 - 1 + i - j) + d * S x (n0 - 1 + k - l) ≤ u)
    (b1 : c * S x (n0 + i - j) + d * S x (n0 + k - l) ≤ v) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∀ n, n0 ≤ n + 1 → c * S x (n + i - j) + d * S x (n + k - l) ≤ cmp x u v n0 n := by
  intro n hn
  have g := good_cmp hx hu hv n0
  have g' : Good x n0 (fun n => c * S x (n + i - j) + d * S x (n + k - l)) :=
    ((good_S hx i j hj).mul hc).add ((good_S hx k l hl).mul hd)
  have key := fib_nn hx (f := fun n => cmp x u v n0 n - (c * S x (n + i - j) + d * S x (n + k - l))) (m := n0 - 1)
    (fun m hm => by
      have a := g.1 m (by omega)
      have b := g'.1 m (by omega)
      simp only at b ⊢
      rw [a, b]
      linarith)
    (by
      have e : cmp x u v n0 (n0 - 1) = u := by
        unfold cmp
        rw [show n0 - 1 + 2 - n0 = 1 by omega, show n0 - 1 + 1 - n0 = 0 by omega]
        simp [S]
      rw [e]; linarith)
    (by
      have e : cmp x u v n0 (n0 - 1 + 1) = v := by
        unfold cmp
        rw [show n0 - 1 + 1 + 2 - n0 = 2 by omega, show n0 - 1 + 1 + 1 - n0 = 1 by omega]
        simp [S]
      rw [e, show n0 - 1 + 1 = n0 by omega]; linarith) n (by omega)
  linarith

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

theorem exc (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (hT : PeelTrans) {x : ℝ} (hx : 0 < x) {K T : Finset V}
    {a b c n0 : ℕ} {u v uB vB : ℝ} (hK : IsTheta G K a b c) (hn0 : a + b + c = n0 + 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huB : 0 ≤ uB) (hvB : 0 ≤ vB)
    (kre : |(thetaW a b c x).re| ≤ v) (kim : |(thetaW a b c x).im| ≤ vB)
    (cyc : ∀ l, (l = a + b ∨ l = a + c ∨ l = b + c) →
      S x (n0 + 1) + zp x l * S x (n0 + 1 - l) ≤ u ∧ S x (n0 + 2) + zp x l * S x (n0 + 2 - l) ≤ v ∧
      g2 l * S x (n0 + 1 - l) ≤ uB ∧ g2 l * S x (n0 + 2 - l) ≤ vB)
    (hP : Peel G K T) : |(W G T x).re| ≤ cmp x u v n0 T.card ∧ |(W G T x).im| ≤ cmp x uB vB n0 T.card := by
  obtain ⟨ha, hab, hbc, hb, hcard, hW, hdel⟩ := hK
  have e : K.card = n0 := by omega
  have h1 : 1 ≤ n0 := by omega
  have dA : ∀ l, (l = a + b ∨ l = a + c ∨ l = b + c) → ∀ n, n0 ≤ n + 1 →
      S x (n + 2) + zp x l * S x (n + 2 - l) ≤ cmp x u v n0 n := by
    intro l hl n hn
    have c' := cyc l hl
    have := cmp_dom hx h1 hu hv 2 2 l 1 (zp x l) 0 (by omega) (by omega)
      (by rw [one_mul, show n0 - 1 + 2 - 0 = n0 + 1 by omega, show n0 - 1 + 2 - l = n0 + 1 - l by omega]; exact c'.1)
      (by rw [one_mul, Nat.sub_zero]; exact c'.2.1) zero_le_one (zp_nn hx l) n hn
    rwa [one_mul, Nat.sub_zero] at this
  have dB : ∀ l, (l = a + b ∨ l = a + c ∨ l = b + c) → ∀ n, n0 ≤ n + 1 →
      g2 l * S x (n + 2 - l) ≤ cmp x uB vB n0 n := by
    intro l hl n hn
    have c' := cyc l hl
    have := cmp_dom hx h1 huB hvB 2 2 l 0 (g2 l) 0 (by omega) (by omega)
      (by rw [zero_mul, zero_add, show n0 - 1 + 2 - l = n0 + 1 - l by omega]; exact c'.2.2.1)
      (by rw [zero_mul, zero_add]; exact c'.2.2.2) le_rfl (g2_nn l) n hn
    rwa [zero_mul, zero_add] at this
  have del : ∀ z ∈ K, ∀ U, Peel G (K.erase z) U →
      |(W G U x).re| ≤ cmp x u v n0 U.card ∧ |(W G U x).im| ≤ cmp x uB vB n0 U.card := by
    intro z hz U hU
    have hc : n0 ≤ U.card + 1 := by
      have := card_le_card (peel_sub hU)
      rw [card_erase_of_mem hz] at this
      omega
    rcases hdel z hz with h | ⟨C, l, hl, hC, h⟩
    · have F := forest hL hI hS x hx U (hT V G _ _ _ h hU)
      refine ⟨?_, ?_⟩
      · rw [abs_of_nonneg F.1]
        refine F.2.1.trans (le_trans ?_ (dA (a + b) (Or.inl rfl) _ hc))
        have := mul_nonneg (zp_nn hx (a + b)) (S_nn hx (U.card + 2 - (a + b)))
        linarith
      · rw [F.2.2, abs_zero]
        exact (mul_nonneg (g2_nn (a + b)) (S_nn hx _)).trans (dB (a + b) (Or.inl rfl) _ hc)
    · have h' := hT V G _ _ _ h hU
      exact ⟨(cycle_abs hL hI hS hT x hx C l hC U h').trans (dA l hl _ hc),
        (cycle hL hI hS hT x hx C l hC U h').2.2.trans (dB l hl _ hc)⟩
  have bre : |Complex.reLm (W G K x)| ≤ cmp x u v n0 K.card := by
    have E : cmp x u v n0 n0 = v := by
      unfold cmp
      rw [show n0 + 2 - n0 = 2 by omega, show n0 + 1 - n0 = 1 by omega]; simp [S]
    rw [e, E, Complex.reLm_coe, hW x hx]; exact kre
  have bim : |Complex.imLm (W G K x)| ≤ cmp x uB vB n0 K.card := by
    have E : cmp x uB vB n0 n0 = vB := by
      unfold cmp
      rw [show n0 + 2 - n0 = 2 by omega, show n0 + 1 - n0 = 1 by omega]; simp [S]
    rw [e, E, Complex.imLm_coe, hW x hx]; exact kim
  exact ⟨core_abs hL hI hS K x hx Complex.reLm _ (e ▸ good_cmp hx hu hv n0) bre (fun z hz U hU => (del z hz U hU).1) T hP,
    core_abs hL hI hS K x hx Complex.imLm _ (e ▸ good_cmp hx huB hvB n0) bim (fun z hz U hU => (del z hz U hU).2) T hP⟩

end

theorem fibc_cmp {x u v : ℝ} {n0 n : ℕ} (h : n0 ≤ n) : cmp x u v n0 n = fibc x u v (n - n0) := by
  unfold cmp fibc
  rw [show n + 2 - n0 = n - n0 + 2 by omega, show n + 1 - n0 = n - n0 + 1 by omega]

theorem lThetaX (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (hT : PeelTrans) : LThetaX := by
  intro V _ G K T a b c hK hE hP x hx
  have p : ∀ k : ℕ, 0 ≤ x ^ k := fun k => pow_nonneg hx.le k
  have p1 := p 1
  have p2 := p 2
  have p3 := p 3
  have p4 := p 4
  have p5 := p 5
  have p6 := p 6
  have p7 := p 7
  have p8 := p 8
  have p9 := p 9
  have p10 := p 10
  rw [pow_one] at p1
  have s0 : S x 0 = 1 := by simp [S]
  have s1 : S x 1 = 0 := by simp [S]
  have hn : a + b + c - 1 ≤ T.card := by
    have h1 := card_le_card (peel_sub hP)
    have h2 := hK.2.2.2.2.1
    omega
  rcases hE with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have key := exc hL hI hS hT hx (n0 := 4) (u := x ^ 3 + 3 * x) (v := x ^ 4 + 5 * x ^ 2 + 2) (uB := 2)
      (vB := 4 * x) hK rfl (by positivity) (by positivity) (by positivity) (by positivity)
      (by
        rw [theta_re, abs_le]
        norm_num [f2, h0, s0, s1, S_two, S_three, s4, s5, s6]
        constructor <;> linarith)
      (by
        rw [theta_im, abs_le]
        norm_num [om_cases, S_two, S_three]
        constructor <;> linarith)
      (by
        intro l hl
        have hl' : l = 3 ∨ l = 4 := by omega
        rcases hl' with rfl | rfl <;>
          norm_num [zp, f2, g2, s0, s1, S_two, S_three, s4, s5, s6] <;>
          (repeat' apply And.intro) <;> linarith) hP
    rw [fibc_cmp (by omega), fibc_cmp (by omega)] at key
    simpa only [exA, exB] using key
  · have key := exc hL hI hS hT hx (n0 := 10) (u := x ^ 9 + 9 * x ^ 7 + 26 * x ^ 5 + 29 * x ^ 3 + 11 * x)
      (v := x ^ 10 + 11 * x ^ 8 + 41 * x ^ 6 + 65 * x ^ 4 + 43 * x ^ 2 + 9) (uB := 0) (vB := 0) hK rfl
      (by positivity) (by positivity) le_rfl le_rfl
      (by
        rw [theta_re, abs_le]
        norm_num [f2, h0, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9, s10, s11, s12]
        constructor <;> linarith)
      (by
        rw [theta_im]
        norm_num [om_cases])
      (by
        intro l hl
        have hl' : l = 6 ∨ l = 10 := by omega
        rcases hl' with rfl | rfl <;>
          norm_num [zp, f2, g2, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9, s10, s11, s12] <;>
          (repeat' apply And.intro) <;> linarith) hP
    rw [fibc_cmp (by omega), show cmp x 0 0 10 T.card = 0 by simp [cmp]] at key
    simpa only [exA, exB] using key
  · have key := exc hL hI hS hT hx (n0 := 7) (u := x ^ 6 + 6 * x ^ 4 + 9 * x ^ 2 + 4)
      (v := x ^ 7 + 8 * x ^ 5 + 15 * x ^ 3 + 8 * x) (uB := 0) (vB := 0) hK rfl
      (by positivity) (by positivity) le_rfl le_rfl
      (by
        rw [theta_re, abs_le]
        norm_num [f2, h0, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9]
        constructor <;> linarith)
      (by
        rw [theta_im]
        norm_num [om_cases])
      (by
        intro l hl
        have hl' : l = 4 ∨ l = 6 := by omega
        rcases hl' with rfl | rfl <;>
          norm_num [zp, f2, g2, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9] <;>
          (repeat' apply And.intro) <;> linarith) hP
    rw [fibc_cmp (by omega), show cmp x 0 0 7 T.card = 0 by simp [cmp]] at key
    simpa only [exA, exB] using key
  · have key := exc hL hI hS hT hx (n0 := 9) (u := x ^ 8 + 8 * x ^ 6 + 20 * x ^ 4 + 16 * x ^ 2 + 4)
      (v := x ^ 9 + 10 * x ^ 7 + 32 * x ^ 5 + 40 * x ^ 3 + 16 * x) (uB := 0) (vB := 0) hK rfl
      (by positivity) (by positivity) le_rfl le_rfl
      (by
        rw [theta_re, abs_le]
        norm_num [f2, h0, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9, s10, s11]
        constructor <;> linarith)
      (by
        rw [theta_im]
        norm_num [om_cases])
      (by
        intro l hl
        have hl' : l = 6 ∨ l = 8 := by omega
        rcases hl' with rfl | rfl <;>
          norm_num [zp, f2, g2, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9, s10, s11] <;>
          (repeat' apply And.intro) <;> linarith) hP
    rw [fibc_cmp (by omega), show cmp x 0 0 9 T.card = 0 by simp [cmp]] at key
    simpa only [exA, exB] using key
  · have key := exc hL hI hS hT hx (n0 := 8) (u := x ^ 7 + 7 * x ^ 5 + 13 * x ^ 3 + 7 * x)
      (v := x ^ 8 + 9 * x ^ 6 + 24 * x ^ 4 + 25 * x ^ 2 + 9) (uB := 0) (vB := 0) hK rfl
      (by positivity) (by positivity) le_rfl le_rfl
      (by
        rw [theta_re, abs_le]
        norm_num [f2, h0, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9, s10]
        constructor <;> linarith)
      (by
        rw [theta_im]
        norm_num [om_cases])
      (by
        intro l hl
        have hl' : l = 6 := by omega
        subst hl'
        norm_num [zp, f2, g2, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9, s10]
        (repeat' apply And.intro) <;> linarith) hP
    rw [fibc_cmp (by omega), show cmp x 0 0 8 T.card = 0 by simp [cmp]] at key
    simpa only [exA, exB] using key

end Bic.BicLeaf

end

section

/-! Package P7: `ITwoEE` and `ITwoN`. Generated by BicEven_gen.py from BicEven_head.txt and BicEven_tail.txt. -/

namespace Bic.BicEven
open Bic

theorem mono {x : ℝ} (hx : 0 < x) (j k : ℕ) : S x j ≤ S x (j + 2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine le_trans ih ?_
    rw [show j + 2 * (k + 1) = (j + 2 * k) + 2 by ring, S_rec]
    have := mul_nonneg hx.le (S_nn hx (j + 2 * k + 1))
    linarith

theorem mono' {x : ℝ} (hx : 0 < x) {i j : ℕ} (h : i ≤ j) (hp : (j - i) % 2 = 0) : S x i ≤ S x j := by
  have := mono hx i ((j - i) / 2)
  rwa [show i + 2 * ((j - i) / 2) = j by omega] at this

theorem smono {x : ℝ} (hx : 0 < x) {i j : ℕ} (h : i + 2 ≤ j) (hi : 1 ≤ i) (hp : (j - i) % 2 = 0) : S x i < S x j := by
  refine lt_of_lt_of_le ?_ (mono' hx h (by omega))
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [S_rec]
  have := mul_pos hx (S_pos hx k)
  linarith

theorem one_le {x : ℝ} (hx : 0 < x) {j : ℕ} (h : 2 ≤ j) (hp : j % 2 = 0) : 1 ≤ S x j := by
  rw [← S_two x]; exact mono' hx h (by omega)

theorem red (x : ℝ) (a b : ℕ) :
    S x (a + 3) * S x (b + 3) + S x (a + b + 2) = S x (a + b + 4) + S x (a + 1) * S x (b + 1) := by
  have h1 := S_add x (a + 1) (b + 1)
  have h2 := S_add x a b
  rw [show a + 1 + (b + 1) + 2 = a + b + 4 by ring, show a + 1 + 2 = a + 3 by ring, show b + 1 + 2 = b + 3 by ring,
    show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring] at h1
  linarith

theorem xS {x : ℝ} (hx : 0 < x) (j : ℕ) : x * S x (j + 1) ≤ S x (j + 2) := by
  rw [S_rec]; linarith [S_nn hx j]

theorem prod_le {x : ℝ} (hx : 0 < x) (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : S x a * S x b ≤ S x (a + b - 2) := by
  obtain ⟨p, rfl⟩ : ∃ p, a = p + 2 := ⟨a - 2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, b = q + 2 := ⟨b - 2, by omega⟩
  rw [show p + 2 + (q + 2) - 2 = p + q + 2 by omega, S_add]
  have := mul_nonneg (S_nn hx (p + 1)) (S_nn hx (q + 1))
  linarith

theorem S4_eq (x : ℝ) : S x 4 = x ^ 2 + 1 := by
  rw [S_rec, S_three, S_two]; ring

theorem three_le {x : ℝ} (hx : 0 < x) (j : ℕ) (hj : 3 ≤ j) : S x 3 * S x j ≤ S x 4 * S x (j - 1) := by
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 3 := ⟨j - 3, by omega⟩
  rw [show p + 3 - 1 = p + 2 by omega, S_three, S4_eq, show p + 3 = (p + 1) + 2 by ring, S_rec]
  have := mul_le_mul_of_nonneg_left (xS hx p) (le_refl (1 : ℝ) |>.trans' zero_le_one)
  nlinarith [xS hx p]

/-- `Q_k <= Q_4` -/
theorem Q4le {x : ℝ} (hx : 0 < x) (k j M : ℕ) (hk : 3 ≤ k) (hj : 3 ≤ j) (hM : M + 4 = k + j) :
    S x k * S x j ≤ S x 4 * S x M := by
  by_cases h3 : k = 3
  · subst h3
    rw [show M = j - 1 by omega]; exact three_le hx j hj
  by_cases h3' : j = 3
  · subst h3'
    rw [show M = k - 1 by omega, mul_comm]; exact three_le hx k hk
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 4 := ⟨k - 4, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, j = q + 4 := ⟨j - 4, by omega⟩
  obtain rfl : M = p + q + 4 := by omega
  have h1 := red x (p + 1) (q + 1)
  have h2 := red x 1 (p + q + 1)
  have h3 := S_add x p q
  have := mul_nonneg (S_nn hx (p + 1)) (S_nn hx (q + 1))
  rw [show p + 1 + 3 = p + 4 by ring, show q + 1 + 3 = q + 4 by ring,
    show p + 1 + (q + 1) + 2 = p + q + 4 by ring, show p + 1 + (q + 1) + 4 = p + q + 6 by ring,
    show p + 1 + 1 = p + 2 by ring, show q + 1 + 1 = q + 2 by ring] at h1
  rw [show 1 + 3 = 4 by rfl, show p + q + 1 + 3 = p + q + 4 by ring, show 1 + (p + q + 1) + 2 = p + q + 4 by ring,
    show 1 + (p + q + 1) + 4 = p + q + 6 by ring, show 1 + 1 = 2 by rfl,
    show p + q + 1 + 1 = p + q + 2 by ring, S_two] at h2
  linarith

/-- `Q_r <= Q_6` for `r >= 8` -/
theorem Q6le {x : ℝ} (hx : 0 < x) (p t : ℕ) : S x (p + 8) * S x (t + 5) ≤ S x 6 * S x (p + t + 7) := by
  have h1 := red x (p + 5) (t + 2)
  have h2 := red x (p + 3) t
  have h3 := red x 3 (p + t + 4)
  have h4 := red x 1 (p + t + 2)
  have key : S x (p + 4) * S x (t + 1) ≤ S x (p + t + 3) := by
    cases t with
    | zero => simpa [S] using S_nn hx (p + 3)
    | succ t =>
      have h := S_add x (p + 2) t
      rw [show p + 2 + t + 2 = p + (t + 1) + 3 by ring, show p + 2 + 2 = p + 4 by ring,
        show p + 2 + 1 = p + 3 by ring] at h
      rw [show t + 1 + 1 = t + 2 by ring]
      have := mul_nonneg (S_nn hx (p + 3)) (S_nn hx (t + 1))
      linarith
  rw [show p + 5 + 3 = p + 8 by ring, show t + 2 + 3 = t + 5 by ring, show p + 5 + (t + 2) + 2 = p + t + 9 by ring,
    show p + 5 + (t + 2) + 4 = p + t + 11 by ring, show p + 5 + 1 = p + 6 by ring, show t + 2 + 1 = t + 3 by ring] at h1
  rw [show p + 3 + 3 = p + 6 by ring, show p + 3 + t + 2 = p + t + 5 by ring, show p + 3 + t + 4 = p + t + 7 by ring,
    show p + 3 + 1 = p + 4 by ring] at h2
  rw [show 3 + 3 = 6 by rfl, show p + t + 4 + 3 = p + t + 7 by ring, show 3 + (p + t + 4) + 2 = p + t + 9 by ring,
    show 3 + (p + t + 4) + 4 = p + t + 11 by ring, show 3 + 1 = 4 by rfl,
    show p + t + 4 + 1 = p + t + 5 by ring] at h3
  rw [show 1 + 3 = 4 by rfl, show p + t + 2 + 3 = p + t + 5 by ring, show 1 + (p + t + 2) + 2 = p + t + 5 by ring,
    show 1 + (p + t + 2) + 4 = p + t + 7 by ring, show 1 + 1 = 2 by rfl,
    show p + t + 2 + 1 = p + t + 3 by ring, S_two] at h4
  linarith

theorem zp_le {x : ℝ} (r : ℕ) : zp x r ≤ S x r + 2 := by
  unfold zp f2; split <;> linarith

theorem zp_nn {x : ℝ} (hx : 0 < x) (r : ℕ) : 0 ≤ zp x r := by
  have := S_nn hx r
  unfold zp f2; split <;> linarith

theorem zp_four (x : ℝ) : zp x 4 = S x 4 := by simp [zp, f2]
theorem zp_six (x : ℝ) : zp x 6 = S x 6 + 2 := by simp [zp, f2]

/-- (E), strict unless `r = 6` -/
theorem E_strict {x : ℝ} (hx : 0 < x) (r M : ℕ) (hr : r % 2 = 0) (hr4 : 4 ≤ r) (hr6 : r ≠ 6) (hM : 9 ≤ M)
    (h : r + 1 = M ∨ r + 3 ≤ M) : zp x r * S x (M - r) < (S x 6 + 2) * S x (M - 6) := by
  have hz : 0 < S x 6 + 2 := by have := S_nn hx 6; linarith
  have hpos : ∀ j, 2 ≤ j → 0 < S x j := by
    intro j hj
    have := S_pos hx (j - 2)
    rwa [show j - 2 + 2 = j by omega] at this
  rcases h with h | h
  · rw [show M - r = 1 by omega, show S x 1 = 0 by simp [S], mul_zero]
    exact mul_pos hz (hpos _ (by omega))
  by_cases h4 : r = 4
  · subst h4
    obtain ⟨t, rfl⟩ : ∃ t, M = t + 9 := ⟨M - 9, by omega⟩
    rw [zp_four, show t + 9 - 4 = t + 5 by omega, show t + 9 - 6 = t + 3 by omega]
    have h1 := red x 1 (t + 2)
    have h2 := red x 3 t
    rw [show 1 + 3 = 4 by rfl, show t + 2 + 3 = t + 5 by ring, show 1 + (t + 2) + 2 = t + 5 by ring,
      show 1 + (t + 2) + 4 = t + 7 by ring, show 1 + 1 = 2 by rfl, show t + 2 + 1 = t + 3 by ring, S_two] at h1
    rw [show 3 + 3 = 6 by rfl, show 3 + t + 2 = t + 5 by ring, show 3 + t + 4 = t + 7 by ring,
      show 3 + 1 = 4 by rfl] at h2
    have p1 := hpos (t + 3) (by omega)
    have p2 := mul_nonneg (S_nn hx 4) (S_nn hx (t + 1))
    linarith
  obtain ⟨p, rfl⟩ : ∃ p, r = p + 8 := ⟨r - 8, by omega⟩
  have hlt : S x (M - (p + 8)) < S x (M - 6) := smono hx (by omega) (by omega) (by omega)
  have hQ : S x (p + 8) * S x (M - (p + 8)) + 2 * S x (M - (p + 8)) < (S x 6 + 2) * S x (M - 6)
      ∨ S x (p + 8) * S x (M - (p + 8)) ≤ S x 6 * S x (M - 6) := by
    by_cases c3 : M = p + 11
    · right
      subst c3
      rw [show p + 11 - (p + 8) = 3 by omega, show p + 11 - 6 = p + 5 by omega]
      have h1 := red x (p + 5) 0
      have h2 := red x 3 (p + 2)
      rw [show p + 5 + 3 = p + 8 by ring, show 0 + 3 = 3 by rfl, show p + 5 + 0 + 2 = p + 7 by ring,
        show p + 5 + 0 + 4 = p + 9 by ring, show 0 + 1 = 1 by rfl, show S x 1 = 0 by simp [S], mul_zero] at h1
      rw [show 3 + 3 = 6 by rfl, show p + 2 + 3 = p + 5 by ring, show 3 + (p + 2) + 2 = p + 7 by ring,
        show 3 + (p + 2) + 4 = p + 9 by ring, show 3 + 1 = 4 by rfl, show p + 2 + 1 = p + 3 by ring] at h2
      have := mul_nonneg (S_nn hx 4) (S_nn hx (p + 3))
      linarith
    by_cases c4 : M = p + 12
    · left
      subst c4
      rw [show p + 12 - (p + 8) = 4 by omega, show p + 12 - 6 = p + 6 by omega]
      have h1 := red x 1 (p + 5)
      have h2 := red x 3 (p + 3)
      rw [show 1 + 3 = 4 by rfl, show p + 5 + 3 = p + 8 by ring, show 1 + (p + 5) + 2 = p + 8 by ring,
        show 1 + (p + 5) + 4 = p + 10 by ring, show 1 + 1 = 2 by rfl, show p + 5 + 1 = p + 6 by ring, S_two] at h1
      rw [show 3 + 3 = 6 by rfl, show p + 3 + 3 = p + 6 by ring, show 3 + (p + 3) + 2 = p + 8 by ring,
        show 3 + (p + 3) + 4 = p + 10 by ring, show 3 + 1 = 4 by rfl, show p + 3 + 1 = p + 4 by ring] at h2
      have q1 : S x 4 ≤ S x (p + 4) := mono' hx (by omega) (by omega)
      have q2 : 1 ≤ S x 4 := one_le hx (by omega) (by omega)
      have q3 : S x 4 < S x (p + 6) := smono hx (by omega) (by omega) (by omega)
      have q4 : S x 4 ≤ S x 4 * S x (p + 4) :=
        le_mul_of_one_le_right (S_nn hx 4) (q2.trans q1)
      linarith
    right
    obtain ⟨t, rfl⟩ : ∃ t, M = p + t + 13 := ⟨M - p - 13, by omega⟩
    rw [show p + t + 13 - (p + 8) = t + 5 by omega, show p + t + 13 - 6 = p + t + 7 by omega]
    exact Q6le hx p t
  rcases hQ with hQ | hQ
  · refine lt_of_le_of_lt ?_ hQ
    have := mul_le_mul_of_nonneg_right (zp_le (x := x) (p + 8)) (S_nn hx (M - (p + 8)))
    linarith
  · have := mul_le_mul_of_nonneg_right (zp_le (x := x) (p + 8)) (S_nn hx (M - (p + 8)))
    linarith

theorem E_le {x : ℝ} (hx : 0 < x) (r M : ℕ) (hr : r % 2 = 0) (hr4 : 4 ≤ r) (hM : 9 ≤ M)
    (h : r + 1 = M ∨ r + 3 ≤ M) : zp x r * S x (M - r) ≤ (S x 6 + 2) * S x (M - 6) := by
  by_cases h6 : r = 6
  · subst h6; rw [zp_six]
  exact (E_strict hx r M hr hr4 h6 hM h).le

/-- both even, path length at least 1 beyond the exceptional case -/
theorem EE_gen {x : ℝ} (hx : 0 < x) (n r s : ℕ) (hn : 14 ≤ n) (hr : 3 ≤ r) (hrs : r ≤ s) (hsum : r + s ≤ n + 1)
    (er : r % 2 = 0) (es : s % 2 = 0) (h66 : ¬(r = 6 ∧ s = 6)) (he : r + s ≠ n) : twA r s n x < F n x := by
  have gr : g2 r = 0 := by simp [g2, er]
  have h3 := E_le hx s (n + 2 - r) es (by omega) (by omega) (by omega)
  have h4 := E_le hx r (n - 4) er (by omega) (by omega) (by omega)
  rw [show n + 2 - r - s = n + 2 - r - s from rfl, show n + 2 - r - 6 = n - 4 - r by omega] at h3
  rw [show n - 4 - 6 = n - 10 by omega] at h4
  have m3 := mul_le_mul_of_nonneg_left h3 (zp_nn hx r)
  have hz : 0 ≤ S x 6 + 2 := by have := S_nn hx 6; linarith
  have m4 := mul_le_mul_of_nonneg_left h4 hz
  have key : zp x r * S x (n + 2 - r) + zp x s * S x (n + 2 - s)
      < (S x 6 + 2) * S x (n - 4) + (S x 6 + 2) * S x (n - 4) := by
    have a := E_le hx r (n + 2) er (by omega) (by omega) (by omega)
    have b := E_le hx s (n + 2) es (by omega) (by omega) (by omega)
    rw [show n + 2 - 6 = n - 4 by omega] at a b
    by_cases h6 : r = 6
    · have b' := E_strict hx s (n + 2) es (by omega) (by omega) (by omega) (by omega)
      rw [show n + 2 - 6 = n - 4 by omega] at b'
      linarith
    · have a' := E_strict hx r (n + 2) er (by omega) h6 (by omega) (by omega)
      rw [show n + 2 - 6 = n - 4 by omega] at a'
      linarith
  unfold twA F
  rw [gr]
  nlinarith [m3, m4, key]

/-- expansion of `S (v + 4 + k)` in `S (v + 4)` and `S (v + 3)` -/
theorem shift (x : ℝ) (v k : ℕ) : S x (v + k + 4) = S x (v + 4) * S x (k + 2) + S x (v + 3) * S x (k + 1) := by
  have h := S_add x (v + 2) k
  rw [show v + 2 + k + 2 = v + k + 4 by ring, show v + 2 + 2 = v + 4 by ring, show v + 2 + 1 = v + 3 by ring] at h
  exact h

/-- both even, `r + s = n` -/
theorem EE_one {x : ℝ} (hx : 0 < x) (v r s : ℕ) (hv : v % 2 = 0) (hr : 3 ≤ r) (hrs : r ≤ s) (hsum : r + s = v + 14)
    (er : r % 2 = 0) (es : s % 2 = 0) : twA r s (v + 14) x < F (v + 14) x := by
  have gr : g2 r = 0 := by simp [g2, er]
  have e2 : S x 2 = 1 := S_two x
  have e3 : S x 3 = x := S_three x
  have e4 : S x 4 = x ^ 2 + 1 := S4_eq x
  have e5 : S x 5 = x ^ 3 + 2 * x := by rw [S_rec, e4, e3]; ring
  have e6 : S x 6 = x ^ 4 + 3 * x ^ 2 + 1 := by rw [S_rec, e5, e4]; ring
  have e7 : S x 7 = x ^ 5 + 4 * x ^ 3 + 3 * x := by rw [S_rec, e6, e5]; ring
  have e8 : S x 8 = x ^ 6 + 5 * x ^ 4 + 6 * x ^ 2 + 1 := by rw [S_rec, e7, e6]; ring
  have e9 : S x 9 = x ^ 7 + 6 * x ^ 5 + 10 * x ^ 3 + 4 * x := by rw [S_rec, e8, e7]; ring
  have e10 : S x 10 = x ^ 8 + 7 * x ^ 6 + 15 * x ^ 4 + 10 * x ^ 2 + 1 := by rw [S_rec, e9, e8]; ring
  have t2 : S x (v + 6) = S x (v + 4) * S x 4 + S x (v + 3) * S x 3 := shift x v 2
  have t4 : S x (v + 8) = S x (v + 4) * S x 6 + S x (v + 3) * S x 5 := shift x v 4
  have t6 : S x (v + 10) = S x (v + 4) * S x 8 + S x (v + 3) * S x 7 := shift x v 6
  have t8 : S x (v + 12) = S x (v + 4) * S x 10 + S x (v + 3) * S x 9 := shift x v 8
  have hw : 1 ≤ S x (v + 2) := one_le hx (by omega) (by omega)
  have hab : S x (v + 4) = x * S x (v + 3) + S x (v + 2) := S_rec x (v + 2)
  have hb : 0 < S x (v + 3) := S_pos hx (v + 1)
  have ha1 : 1 < S x (v + 4) := by have := mul_pos hx hb; linarith
  have hw' : 0 ≤ S x (v + 4) - 1 - x * S x (v + 3) := by linarith
  have ha0 : 0 < S x (v + 4) - 1 := by linarith
  unfold twA F
  rw [gr, show v + 14 - 4 = v + 10 by omega, show v + 14 - 10 = v + 4 by omega,
    show v + 14 + 2 - r - s = 2 by omega, show v + 14 + 2 - r = s + 2 by omega,
    show v + 14 + 2 - s = r + 2 by omega, e2]
  by_cases h4 : r = 4
  · subst h4
    obtain rfl : s = v + 10 := by omega
    have z1 := mul_le_mul_of_nonneg_right (zp_le (x := x) (v + 10)) (S_nn hx 6)
    have z2 := mul_le_mul_of_nonneg_left (zp_le (x := x) (v + 10)) (S_nn hx 4)
    rw [show v + 10 + 2 = v + 12 by ring, show 4 + 2 = 6 by rfl, zp_four]
    have main : S x 4 * S x (v + 12) + (S x (v + 10) + 2) * S x 6 + S x 4 * (S x (v + 10) + 2)
        < 2 * (S x 6 + 2) * S x (v + 10) + (S x 6 + 2) ^ 2 * S x (v + 4) := by
      have id : 2 * (S x 6 + 2) * S x (v + 10) + (S x 6 + 2) ^ 2 * S x (v + 4)
          - (S x 4 * S x (v + 12) + (S x (v + 10) + 2) * S x 6 + S x 4 * (S x (v + 10) + 2))
          = (12 + 33 * x ^ 2 + 22 * x ^ 4 + 3 * x ^ 6) * (S x (v + 4) - 1)
            + (8 + 25 * x ^ 2 + 21 * x ^ 4 + 4 * x ^ 6) + (8 * x + 8 * x ^ 3) * S x (v + 3)
            + (x ^ 4 + x ^ 6) * (S x (v + 4) - 1 - x * S x (v + 3)) := by
        rw [t6, t8, e10, e9, e8, e7, e6, e4]; ring
      have : 0 < 2 * (S x 6 + 2) * S x (v + 10) + (S x 6 + 2) ^ 2 * S x (v + 4)
          - (S x 4 * S x (v + 12) + (S x (v + 10) + 2) * S x 6 + S x 4 * (S x (v + 10) + 2)) := by
        rw [id]; positivity
      linarith
    linarith
  by_cases h6 : r = 6
  · subst h6
    obtain rfl : s = v + 8 := by omega
    have z1 := mul_le_mul_of_nonneg_right (zp_le (x := x) (v + 8)) (S_nn hx 8)
    have hz : 0 ≤ S x 6 + 2 := by have := S_nn hx 6; linarith
    have z2 := mul_le_mul_of_nonneg_left (zp_le (x := x) (v + 8)) hz
    rw [show v + 8 + 2 = v + 10 by ring, show 6 + 2 = 8 by rfl, zp_six]
    have main : (S x (v + 8) + 2) * S x 8 + (S x 6 + 2) * (S x (v + 8) + 2)
        < (S x 6 + 2) * S x (v + 10) + (S x 6 + 2) ^ 2 * S x (v + 4) := by
      have id : (S x 6 + 2) * S x (v + 10) + (S x 6 + 2) ^ 2 * S x (v + 4)
          - ((S x (v + 8) + 2) * S x 8 + (S x 6 + 2) * (S x (v + 8) + 2))
          = (8 + 17 * x ^ 2 + 9 * x ^ 4 + x ^ 6) * (S x (v + 4) - 1) + x * S x (v + 3)
            + (x ^ 2 + 3 * x ^ 4 + x ^ 6) * (S x (v + 4) - 1 - x * S x (v + 3)) := by
        rw [t4, t6, e8, e7, e6, e5]; ring
      have : 0 < (S x 6 + 2) * S x (v + 10) + (S x 6 + 2) ^ 2 * S x (v + 4)
          - ((S x (v + 8) + 2) * S x 8 + (S x 6 + 2) * (S x (v + 8) + 2)) := by
        rw [id]; positivity
      linarith
    linarith
  obtain ⟨p, rfl⟩ : ∃ p, r = p + 8 := ⟨r - 8, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, s = q + 8 := ⟨s - 8, by omega⟩
  have hv' : v = p + q + 2 := by omega
  have q1 : S x (p + 8) * S x (q + 10) ≤ S x 6 * S x (v + 10) := by
    have h := Q6le hx p (q + 5)
    rwa [show q + 5 + 5 = q + 10 by ring, show p + (q + 5) + 7 = v + 10 by omega] at h
  have q2 : S x (q + 8) * S x (p + 10) ≤ S x 6 * S x (v + 10) := by
    have h := Q6le hx q (p + 5)
    rwa [show p + 5 + 5 = p + 10 by ring, show q + (p + 5) + 7 = v + 10 by omega] at h
  have q3 : S x (p + 8) * S x (q + 8) ≤ S x (v + 12) := by
    have h := prod_le hx (p + 8) (q + 8) (by omega) (by omega)
    rwa [show p + 8 + (q + 8) - 2 = v + 12 by omega] at h
  have m1 : S x (q + 10) ≤ S x (v + 8) := mono' hx (by omega) (by omega)
  have m2 : S x (p + 10) ≤ S x (v + 8) := mono' hx (by omega) (by omega)
  have m3 : S x (p + 8) ≤ S x (v + 6) := mono' hx (by omega) (by omega)
  have m4 : S x (q + 8) ≤ S x (v + 6) := mono' hx (by omega) (by omega)
  have z1 := mul_le_mul_of_nonneg_right (zp_le (x := x) (p + 8)) (S_nn hx (q + 10))
  have z2 := mul_le_mul_of_nonneg_right (zp_le (x := x) (q + 8)) (S_nn hx (p + 10))
  have z3 := mul_le_mul (zp_le (x := x) (p + 8)) (zp_le (x := x) (q + 8)) (zp_nn hx _)
    (by have := S_nn hx (p + 8); linarith)
  rw [show q + 8 + 2 = q + 10 by ring, show p + 8 + 2 = p + 10 by ring]
  have main : 2 * (S x 6 * S x (v + 10)) + 4 * S x (v + 8) + S x (v + 12) + 4 * S x (v + 6) + 4
      < 2 * (S x 6 + 2) * S x (v + 10) + (S x 6 + 2) ^ 2 * S x (v + 4) := by
    have id : 2 * (S x 6 + 2) * S x (v + 10) + (S x 6 + 2) ^ 2 * S x (v + 4)
        - (2 * (S x 6 * S x (v + 10)) + 4 * S x (v + 8) + S x (v + 12) + 4 * S x (v + 6) + 4)
        = (16 * x ^ 2 + 14 * x ^ 4 + 2 * x ^ 6) * (S x (v + 4) - 1)
          + (16 * x ^ 2 + 16 * x ^ 4 + 3 * x ^ 6) + (2 * x ^ 3) * S x (v + 3)
          + (4 + 2 * x ^ 4 + x ^ 6) * (S x (v + 4) - 1 - x * S x (v + 3)) := by
      rw [t2, t4, t6, t8, e10, e9, e8, e7, e6, e5, e4, e3]; ring
    have : 0 < 2 * (S x 6 + 2) * S x (v + 10) + (S x 6 + 2) ^ 2 * S x (v + 4)
        - (2 * (S x 6 * S x (v + 10)) + 4 * S x (v + 8) + S x (v + 12) + 4 * S x (v + 6) + 4) := by
      rw [id]; positivity
    linarith
  linarith

theorem ee : ITwoEE := by
  intro n r s hn hr hrs hsum er es h66 x hx
  by_cases he : r + s = n
  · obtain ⟨v, rfl⟩ : ∃ v, n = v + 14 := ⟨n - 14, by omega⟩
    exact EE_one hx v r s (by omega) hr hrs he er es
  exact EE_gen hx n r s hn hr hrs hsum er es h66 he

noncomputable def AOE (x : ℝ) (n : ℕ) : ℝ := S x (n + 2) + S x 4 * S x (n - 2) + (S x 6 + 2) * S x (n - 4) + (S x 6 + 2) * S x 4 * S x (n - 8)
noncomputable def BOE (x : ℝ) (n : ℕ) : ℝ := 2 * S x (n - 1) + 2 * (S x 6 + 2) * S x (n - 7)

set_option maxHeartbeats 1000000 in
theorem certOE (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) :
    AOE x n ^ 2 + BOE x n ^ 2 < F n x ^ 2 := by
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have rA : Rec x 13 (fun n => AOE x n) := by
    unfold AOE
    exact Rec.add (Rec.add (Rec.add (Rec_S' x 13 2) ((Rec_S x (m := 13) (k := 2) (by omega)).mul (S x 4))) ((Rec_S x (m := 13) (k := 4) (by omega)).mul ((S x 6 + 2)))) ((Rec_S x (m := 13) (k := 8) (by omega)).mul ((S x 6 + 2) * S x 4))
  have rB : Rec x 13 (fun n => BOE x n) := by
    unfold BOE
    exact Rec.add ((Rec_S x (m := 13) (k := 1) (by omega)).mul (2)) ((Rec_S x (m := 13) (k := 7) (by omega)).mul (2 * (S x 6 + 2)))
  have a14 : AOE x 14 = 8 + 92 * x ^ 2 + 277 * x ^ 4 + 368 * x ^ 6 + 248 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [AOE, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have a13 : AOE x 13 = 30 * x ^ 1 + 138 * x ^ 3 + 233 * x ^ 5 + 186 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [AOE, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b14 : BOE x 14 = 30 * x ^ 1 + 112 * x ^ 3 + 148 * x ^ 5 + 86 * x ^ 7 + 22 * x ^ 9 + 2 * x ^ 11 := by
    simp only [BOE, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b13 : BOE x 13 = 8 + 54 * x ^ 2 + 96 * x ^ 4 + 68 * x ^ 6 + 20 * x ^ 8 + 2 * x ^ 10 := by
    simp only [BOE, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f14 : F 14 x = 16 + 121 * x ^ 2 + 311 * x ^ 4 + 383 * x ^ 6 + 250 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f13 : F 13 x = 40 * x ^ 1 + 158 * x ^ 3 + 245 * x ^ 5 + 188 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have e0 : Dq 1 1 (fun n => F n x) (fun n => AOE x n) (fun n => BOE x n) (fun _ => 0) (13 + 1) (13 + 1)
      = 192 + 1500 * x ^ 2 + 4977 * x ^ 4 + 9238 * x ^ 6 + 10686 * x ^ 8 + 8126 * x ^ 10 + 4155 * x ^ 12 + 1418 * x ^ 14 + 308 * x ^ 16 + 38 * x ^ 18 + 2 * x ^ 20 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14]; ring
  have e1 : Dq 1 1 (fun n => F n x) (fun n => AOE x n) (fun n => BOE x n) (fun _ => 0) (13 + 1) 13
      = 160 * x ^ 1 + 988 * x ^ 3 + 2496 * x ^ 5 + 3449 * x ^ 7 + 2928 * x ^ 9 + 1617 * x ^ 11 + 590 * x ^ 13 + 137 * x ^ 15 + 18 * x ^ 17 + 1 * x ^ 19 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have e2 : Dq 1 1 (fun n => F n x) (fun n => AOE x n) (fun n => BOE x n) (fun _ => 0) (13 + 1) (13 + 1)
      + Dq 1 1 (fun n => F n x) (fun n => AOE x n) (fun n => BOE x n) (fun _ => 0) 13 13
      = 128 + 1336 * x ^ 2 + 4885 * x ^ 4 + 9322 * x ^ 6 + 10798 * x ^ 8 + 8166 * x ^ 10 + 4159 * x ^ 12 + 1418 * x ^ 14 + 308 * x ^ 16 + 38 * x ^ 18 + 2 * x ^ 20 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have h := (cone_le (p := 1) (q := 1) hx (Rec_F x (by omega : 10 ≤ 13)) rA rB (Rec_zero x 13)
    (by rw [e0]; positivity) (by rw [e1]; positivity) (by rw [e2]; positivity) n (by omega) (by omega)).2
    (by rw [e0]; positivity)
  simpa using h

noncomputable def AOOt (x : ℝ) (n : ℕ) : ℝ := S x (n + 2) + x * S x (n - 1) + S x 4 * S x (n - 2) + x * S x 4 * S x (n - 5) + 4 * S x (n - 6)
noncomputable def BOOt (x : ℝ) (n : ℕ) : ℝ := 2 * S x (n - 1) + 2 * S x (n - 3) + 2 * S x 4 * S x (n - 5) + 2 * x * S x (n - 6)

set_option maxHeartbeats 1000000 in
theorem certOOt (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) :
    AOOt x n ^ 2 + BOOt x n ^ 2 < F n x ^ 2 := by
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have rA : Rec x 13 (fun n => AOOt x n) := by
    unfold AOOt
    exact Rec.add (Rec.add (Rec.add (Rec.add (Rec_S' x 13 2) ((Rec_S x (m := 13) (k := 1) (by omega)).mul (x))) ((Rec_S x (m := 13) (k := 2) (by omega)).mul (S x 4))) ((Rec_S x (m := 13) (k := 5) (by omega)).mul (x * S x 4))) ((Rec_S x (m := 13) (k := 6) (by omega)).mul (4))
  have rB : Rec x 13 (fun n => BOOt x n) := by
    unfold BOOt
    exact Rec.add (Rec.add (Rec.add ((Rec_S x (m := 13) (k := 1) (by omega)).mul (2)) ((Rec_S x (m := 13) (k := 3) (by omega)).mul (2))) ((Rec_S x (m := 13) (k := 5) (by omega)).mul (2 * S x 4))) ((Rec_S x (m := 13) (k := 6) (by omega)).mul (2 * x))
  have a14 : AOOt x 14 = 6 + 78 * x ^ 2 + 245 * x ^ 4 + 349 * x ^ 6 + 245 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [AOOt, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have a13 : AOOt x 13 = 26 * x ^ 1 + 119 * x ^ 3 + 217 * x ^ 5 + 183 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [AOOt, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b14 : BOOt x 14 = 32 * x ^ 1 + 150 * x ^ 3 + 196 * x ^ 5 + 104 * x ^ 7 + 24 * x ^ 9 + 2 * x ^ 11 := by
    simp only [BOOt, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b13 : BOOt x 13 = 6 + 70 * x ^ 2 + 130 * x ^ 4 + 84 * x ^ 6 + 22 * x ^ 8 + 2 * x ^ 10 := by
    simp only [BOOt, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f14 : F 14 x = 16 + 121 * x ^ 2 + 311 * x ^ 4 + 383 * x ^ 6 + 250 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f13 : F 13 x = 40 * x ^ 1 + 158 * x ^ 3 + 245 * x ^ 5 + 188 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have e0 : Dq 1 1 (fun n => F n x) (fun n => AOOt x n) (fun n => BOOt x n) (fun _ => 0) (13 + 1) (13 + 1)
      = 220 + 1912 * x ^ 2 + 5969 * x ^ 4 + 10066 * x ^ 6 + 14542 * x ^ 8 + 20084 * x ^ 10 + 20024 * x ^ 12 + 12460 * x ^ 14 + 4681 * x ^ 16 + 1030 * x ^ 18 + 122 * x ^ 20 + 6 * x ^ 22 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14]; ring
  have e1 : Dq 1 1 (fun n => F n x) (fun n => AOOt x n) (fun n => BOOt x n) (fun _ => 0) (13 + 1) 13
      = 292 * x ^ 1 + 1486 * x ^ 3 + 2688 * x ^ 5 + 4326 * x ^ 7 + 8649 * x ^ 9 + 11580 * x ^ 11 + 8713 * x ^ 13 + 3727 * x ^ 15 + 902 * x ^ 17 + 115 * x ^ 19 + 6 * x ^ 21 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have e2 : Dq 1 1 (fun n => F n x) (fun n => AOOt x n) (fun n => BOOt x n) (fun _ => 0) (13 + 1) (13 + 1)
      + Dq 1 1 (fun n => F n x) (fun n => AOOt x n) (fun n => BOOt x n) (fun _ => 0) 13 13
      = 184 + 1996 * x ^ 2 + 5961 * x ^ 4 + 9977 * x ^ 6 + 16916 * x ^ 8 + 26002 * x ^ 10 + 25830 * x ^ 12 + 15363 * x ^ 14 + 5463 * x ^ 16 + 1138 * x ^ 18 + 128 * x ^ 20 + 6 * x ^ 22 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have h := (cone_le (p := 1) (q := 1) hx (Rec_F x (by omega : 10 ≤ 13)) rA rB (Rec_zero x 13)
    (by rw [e0]; positivity) (by rw [e1]; positivity) (by rw [e2]; positivity) n (by omega) (by omega)).2
    (by rw [e0]; positivity)
  simpa using h

noncomputable def AOOf (x : ℝ) (n : ℕ) : ℝ := S x (n + 2) + 2 * S x 4 * S x (n - 2) + S x 4 * S x 4 * S x (n - 6) + 4 * S x (n - 8)
noncomputable def BOOf (x : ℝ) (n : ℕ) : ℝ := 4 * S x (n - 3) + 4 * S x 4 * S x (n - 7)

set_option maxHeartbeats 1000000 in
theorem certOOf (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) :
    AOOf x n ^ 2 + BOOf x n ^ 2 < F n x ^ 2 := by
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have rA : Rec x 13 (fun n => AOOf x n) := by
    unfold AOOf
    exact Rec.add (Rec.add (Rec.add (Rec_S' x 13 2) ((Rec_S x (m := 13) (k := 2) (by omega)).mul (2 * S x 4))) ((Rec_S x (m := 13) (k := 6) (by omega)).mul (S x 4 * S x 4))) ((Rec_S x (m := 13) (k := 8) (by omega)).mul (4))
  have rB : Rec x 13 (fun n => BOOf x n) := by
    unfold BOOf
    exact Rec.add ((Rec_S x (m := 13) (k := 3) (by omega)).mul (4)) ((Rec_S x (m := 13) (k := 7) (by omega)).mul (4 * S x 4))
  have a14 : AOOf x 14 = 8 + 80 * x ^ 2 + 248 * x ^ 4 + 353 * x ^ 6 + 246 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [AOOf, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have a13 : AOOf x 13 = 28 * x ^ 1 + 120 * x ^ 3 + 220 * x ^ 5 + 184 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [AOOf, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b14 : BOOf x 14 = 32 * x ^ 1 + 108 * x ^ 3 + 104 * x ^ 5 + 36 * x ^ 7 + 4 * x ^ 9 := by
    simp only [BOOf, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b13 : BOOf x 13 = 8 + 56 * x ^ 2 + 76 * x ^ 4 + 32 * x ^ 6 + 4 * x ^ 8 := by
    simp only [BOOf, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f14 : F 14 x = 16 + 121 * x ^ 2 + 311 * x ^ 4 + 383 * x ^ 6 + 250 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f13 : F 13 x = 40 * x ^ 1 + 158 * x ^ 3 + 245 * x ^ 5 + 188 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have e0 : Dq 1 1 (fun n => F n x) (fun n => AOOf x n) (fun n => BOOf x n) (fun _ => 0) (13 + 1) (13 + 1)
      = 192 + 1568 * x ^ 2 + 7313 * x ^ 4 + 23870 * x ^ 6 + 50719 * x ^ 8 + 66822 * x ^ 10 + 54586 * x ^ 12 + 27904 * x ^ 14 + 8888 * x ^ 16 + 1706 * x ^ 18 + 180 * x ^ 20 + 8 * x ^ 22 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14]; ring
  have e1 : Dq 1 1 (fun n => F n x) (fun n => AOOf x n) (fun n => BOOf x n) (fun _ => 0) (13 + 1) 13
      = 160 * x ^ 1 + 1512 * x ^ 3 + 7862 * x ^ 5 + 23051 * x ^ 7 + 37985 * x ^ 9 + 36461 * x ^ 11 + 21040 * x ^ 13 + 7364 * x ^ 15 + 1524 * x ^ 17 + 171 * x ^ 19 + 8 * x ^ 21 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have e2 : Dq 1 1 (fun n => F n x) (fun n => AOOf x n) (fun n => BOOf x n) (fun _ => 0) (13 + 1) (13 + 1)
      + Dq 1 1 (fun n => F n x) (fun n => AOOf x n) (fun n => BOOf x n) (fun _ => 0) 13 13
      = 128 + 1488 * x ^ 2 + 8881 * x ^ 4 + 32690 * x ^ 6 + 70651 * x ^ 8 + 90159 * x ^ 10 + 70074 * x ^ 12 + 33924 * x ^ 14 + 10240 * x ^ 16 + 1868 * x ^ 18 + 188 * x ^ 20 + 8 * x ^ 22 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have h := (cone_le (p := 1) (q := 1) hx (Rec_F x (by omega : 10 ≤ 13)) rA rB (Rec_zero x 13)
    (by rw [e0]; positivity) (by rw [e1]; positivity) (by rw [e2]; positivity) n (by omega) (by omega)).2
    (by rw [e0]; positivity)
  simpa using h

noncomputable def AOOte (x : ℝ) (n : ℕ) : ℝ := S x (n + 2) + x * S x (n - 1) + S x 5 * S x (n - 3) + x * S x (n - 3) + 4 * S x (n - 12)
noncomputable def BOOte (x : ℝ) (n : ℕ) : ℝ := 2 * S x (n - 1) + 2 * S x (n - 3) + 2 * S x 5 * S x (n - 12) + 2 * x * S x (n - 12)

set_option maxHeartbeats 1000000 in
theorem certOOte (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) :
    AOOte x n ^ 2 + BOOte x n ^ 2 < F n x ^ 2 := by
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have rA : Rec x 13 (fun n => AOOte x n) := by
    unfold AOOte
    exact Rec.add (Rec.add (Rec.add (Rec.add (Rec_S' x 13 2) ((Rec_S x (m := 13) (k := 1) (by omega)).mul (x))) ((Rec_S x (m := 13) (k := 3) (by omega)).mul (S x 5))) ((Rec_S x (m := 13) (k := 3) (by omega)).mul (x))) ((Rec_S x (m := 13) (k := 12) (by omega)).mul (4))
  have rB : Rec x 13 (fun n => BOOte x n) := by
    unfold BOOte
    exact Rec.add (Rec.add (Rec.add ((Rec_S x (m := 13) (k := 1) (by omega)).mul (2)) ((Rec_S x (m := 13) (k := 3) (by omega)).mul (2))) ((Rec_S x (m := 13) (k := 12) (by omega)).mul (2 * S x 5))) ((Rec_S x (m := 13) (k := 12) (by omega)).mul (2 * x))
  have a14 : AOOte x 14 = 5 + 49 * x ^ 2 + 226 * x ^ 4 + 349 * x ^ 6 + 246 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [AOOte, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have a13 : AOOte x 13 = 11 * x ^ 1 + 102 * x ^ 3 + 216 * x ^ 5 + 184 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [AOOte, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b14 : BOOte x 14 = 28 * x ^ 1 + 112 * x ^ 3 + 154 * x ^ 5 + 88 * x ^ 7 + 22 * x ^ 9 + 2 * x ^ 11 := by
    simp only [BOOte, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b13 : BOOte x 13 = 4 + 50 * x ^ 2 + 100 * x ^ 4 + 70 * x ^ 6 + 20 * x ^ 8 + 2 * x ^ 10 := by
    simp only [BOOte, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f14 : F 14 x = 16 + 121 * x ^ 2 + 311 * x ^ 4 + 383 * x ^ 6 + 250 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f13 : F 13 x = 40 * x ^ 1 + 158 * x ^ 3 + 245 * x ^ 5 + 188 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have e0 : Dq 1 1 (fun n => F n x) (fun n => AOOte x n) (fun n => BOOte x n) (fun _ => 0) (13 + 1) (13 + 1)
      = 231 + 2598 * x ^ 2 + 13660 * x ^ 4 + 40712 * x ^ 6 + 70245 * x ^ 8 + 74124 * x ^ 10 + 49910 * x ^ 12 + 21796 * x ^ 14 + 6106 * x ^ 16 + 1050 * x ^ 18 + 100 * x ^ 20 + 4 * x ^ 22 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14]; ring
  have e1 : Dq 1 1 (fun n => F n x) (fun n => AOOte x n) (fun n => BOOte x n) (fun _ => 0) (13 + 1) 13
      = 473 * x ^ 1 + 4471 * x ^ 3 + 17898 * x ^ 5 + 37504 * x ^ 7 + 45847 * x ^ 9 + 34764 * x ^ 11 + 16754 * x ^ 13 + 5098 * x ^ 15 + 940 * x ^ 17 + 95 * x ^ 19 + 4 * x ^ 21 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have e2 : Dq 1 1 (fun n => F n x) (fun n => AOOte x n) (fun n => BOOte x n) (fun _ => 0) (13 + 1) (13 + 1)
      + Dq 1 1 (fun n => F n x) (fun n => AOOte x n) (fun n => BOOte x n) (fun _ => 0) 13 13
      = 215 + 3677 * x ^ 2 + 20756 * x ^ 4 + 59560 * x ^ 6 + 97433 * x ^ 8 + 97641 * x ^ 10 + 62542 * x ^ 12 + 26002 * x ^ 14 + 6942 * x ^ 16 + 1140 * x ^ 18 + 104 * x ^ 20 + 4 * x ^ 22 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have h := (cone_le (p := 1) (q := 1) hx (Rec_F x (by omega : 10 ≤ 13)) rA rB (Rec_zero x 13)
    (by rw [e0]; positivity) (by rw [e1]; positivity) (by rw [e2]; positivity) n (by omega) (by omega)).2
    (by rw [e0]; positivity)
  simpa using h

noncomputable def AOOfe (x : ℝ) (n : ℕ) : ℝ := S x (n + 2) + 2 * S x 4 * S x (n - 2) + S x (n - 2) + 4 * S x (n - 12)
noncomputable def BOOfe (x : ℝ) (n : ℕ) : ℝ := 2 * S x (n - 3) + 4 * S x (n - 5) + 2 * S x (n - 7)

set_option maxHeartbeats 1000000 in
theorem certOOfe (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) :
    AOOfe x n ^ 2 + BOOfe x n ^ 2 < F n x ^ 2 := by
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have rA : Rec x 13 (fun n => AOOfe x n) := by
    unfold AOOfe
    exact Rec.add (Rec.add (Rec.add (Rec_S' x 13 2) ((Rec_S x (m := 13) (k := 2) (by omega)).mul (2 * S x 4))) (Rec_S x (m := 13) (k := 2) (by omega))) ((Rec_S x (m := 13) (k := 12) (by omega)).mul (4))
  have rB : Rec x 13 (fun n => BOOfe x n) := by
    unfold BOOfe
    exact Rec.add (Rec.add ((Rec_S x (m := 13) (k := 3) (by omega)).mul (2)) ((Rec_S x (m := 13) (k := 5) (by omega)).mul (4))) ((Rec_S x (m := 13) (k := 7) (by omega)).mul (2))
  have a14 : AOOfe x 14 = 8 + 75 * x ^ 2 + 261 * x ^ 4 + 364 * x ^ 6 + 248 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [AOOfe, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have a13 : AOOfe x 13 = 22 * x ^ 1 + 126 * x ^ 3 + 229 * x ^ 5 + 186 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [AOOfe, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b14 : BOOfe x 14 = 32 * x ^ 1 + 88 * x ^ 3 + 68 * x ^ 5 + 20 * x ^ 7 + 2 * x ^ 9 := by
    simp only [BOOfe, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b13 : BOOfe x 13 = 8 + 50 * x ^ 2 + 52 * x ^ 4 + 18 * x ^ 6 + 2 * x ^ 8 := by
    simp only [BOOfe, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f14 : F 14 x = 16 + 121 * x ^ 2 + 311 * x ^ 4 + 383 * x ^ 6 + 250 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f13 : F 13 x = 40 * x ^ 1 + 158 * x ^ 3 + 245 * x ^ 5 + 188 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have e0 : Dq 1 1 (fun n => F n x) (fun n => AOOfe x n) (fun n => BOOfe x n) (fun _ => 0) (13 + 1) (13 + 1)
      = 192 + 1648 * x ^ 2 + 9160 * x ^ 4 + 30448 * x ^ 6 + 57470 * x ^ 8 + 64638 * x ^ 10 + 45409 * x ^ 12 + 20380 * x ^ 14 + 5814 * x ^ 16 + 1014 * x ^ 18 + 98 * x ^ 20 + 4 * x ^ 22 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14]; ring
  have e1 : Dq 1 1 (fun n => F n x) (fun n => AOOfe x n) (fun n => BOOfe x n) (fun _ => 0) (13 + 1) 13
      = 208 * x ^ 1 + 2406 * x ^ 3 + 11846 * x ^ 5 + 28842 * x ^ 7 + 38810 * x ^ 9 + 31195 * x ^ 11 + 15564 * x ^ 13 + 4838 * x ^ 15 + 906 * x ^ 17 + 93 * x ^ 19 + 4 * x ^ 21 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have e2 : Dq 1 1 (fun n => F n x) (fun n => AOOfe x n) (fun n => BOOfe x n) (fun _ => 0) (13 + 1) (13 + 1)
      + Dq 1 1 (fun n => F n x) (fun n => AOOfe x n) (fun n => BOOfe x n) (fun _ => 0) 13 13
      = 128 + 1964 * x ^ 2 + 12924 * x ^ 4 + 43572 * x ^ 6 + 79502 * x ^ 8 + 85350 * x ^ 10 + 57049 * x ^ 12 + 24356 * x ^ 14 + 6618 * x ^ 16 + 1102 * x ^ 18 + 102 * x ^ 20 + 4 * x ^ 22 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have h := (cone_le (p := 1) (q := 1) hx (Rec_F x (by omega : 10 ≤ 13)) rA rB (Rec_zero x 13)
    (by rw [e0]; positivity) (by rw [e1]; positivity) (by rw [e2]; positivity) n (by omega) (by omega)).2
    (by rw [e0]; positivity)
  simpa using h

theorem twA_comm (r s n : ℕ) (x : ℝ) : twA r s n x = twA s r n x := by
  unfold twA
  rw [show n + 2 - r - s = n + 2 - s - r by omega]; ring

theorem twB_comm (r s n : ℕ) (x : ℝ) : twB r s n x = twB s r n x := by
  unfold twB
  rw [show n + 2 - r - s = n + 2 - s - r by omega]; ring

theorem twA_nn {x : ℝ} (hx : 0 < x) (r s n : ℕ) : 0 ≤ twA r s n x := by
  have h1 := zp_nn hx r
  have h2 := zp_nn hx s
  have h3 : 0 ≤ g2 r := by unfold g2; split <;> norm_num
  have h4 : 0 ≤ g2 s := by unfold g2; split <;> norm_num
  have := S_nn hx (n + 2)
  have := S_nn hx (n + 2 - r)
  have := S_nn hx (n + 2 - s)
  have := S_nn hx (n + 2 - r - s)
  unfold twA; positivity

theorem twB_nn {x : ℝ} (hx : 0 < x) (r s n : ℕ) : 0 ≤ twB r s n x := by
  have h1 := zp_nn hx r
  have h2 := zp_nn hx s
  have h3 : 0 ≤ g2 r := by unfold g2; split <;> norm_num
  have h4 : 0 ≤ g2 s := by unfold g2; split <;> norm_num
  have := S_nn hx (n + 2 - r)
  have := S_nn hx (n + 2 - s)
  have := S_nn hx (n + 2 - r - s)
  unfold twB; positivity

theorem odd_vals (x : ℝ) {a : ℕ} (ha : a % 2 = 1) : zp x a = S x a ∧ g2 a = 2 := by
  have : a % 4 ≠ 2 := by omega
  simp [zp, f2, g2, this, ha]

theorem even_g {s : ℕ} (hs : s % 2 = 0) : g2 s = 0 := by simp [g2, hs]

theorem domOE {x : ℝ} (hx : 0 < x) (n a s : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) (ha : 3 ≤ a) (hs : 3 ≤ s)
    (hsum : a + s ≤ n + 1) (oa : a % 2 = 1) (es : s % 2 = 0) :
    twA a s n x ≤ AOE x n ∧ twB a s n x ≤ BOE x n := by
  obtain ⟨za, ga⟩ := odd_vals x oa
  have gs := even_g es
  have hz : 0 ≤ S x 6 + 2 := by have := S_nn hx 6; linarith
  have E1 : zp x s * S x (n + 2 - s) ≤ (S x 6 + 2) * S x (n - 4) := by
    have h := E_le hx s (n + 2) es (by omega) (by omega) (by omega)
    rwa [show n + 2 - 6 = n - 4 by omega] at h
  have E2 : zp x s * S x (n - 1 - s) ≤ (S x 6 + 2) * S x (n - 7) := by
    have h := E_le hx s (n - 1) es (by omega) (by omega) (by omega)
    rwa [show n - 1 - 6 = n - 7 by omega] at h
  have Q1 : S x a * S x (n + 2 - a) ≤ S x 4 * S x (n - 2) := Q4le hx _ _ _ ha (by omega) (by omega)
  have T : S x a * zp x s * S x (n + 2 - a - s) ≤ (S x 6 + 2) * S x 4 * S x (n - 8) := by
    have hz8 : 0 ≤ (S x 6 + 2) * S x 4 * S x (n - 8) := mul_nonneg (mul_nonneg hz (S_nn hx _)) (S_nn hx _)
    by_cases a3 : a = 3
    · subst a3
      rw [show n + 2 - 3 - s = n - 1 - s by omega]
      have m1 := mul_le_mul_of_nonneg_left E2 (S_nn hx 3)
      have m2 := mul_le_mul_of_nonneg_left (Q4le hx 3 (n - 7) (n - 8) (by omega) (by omega) (by omega)) hz
      nlinarith [m1, m2]
    by_cases c : n + 2 - a - s = 1
    · rw [c, show S x 1 = 0 by simp [S], mul_zero]; exact hz8
    have q := Q4le hx a (n + 2 - a - s) (n - 2 - s) ha (by omega) (by omega)
    have h := E_le hx s (n - 2) es (by omega) (by omega) (by omega)
    rw [show n - 2 - 6 = n - 8 by omega] at h
    have m1 := mul_le_mul_of_nonneg_left q (zp_nn hx s)
    have m2 := mul_le_mul_of_nonneg_left h (S_nn hx 4)
    nlinarith [m1, m2]
  constructor
  · unfold twA AOE
    rw [za, gs, mul_zero, add_zero]
    linarith
  · unfold twB BOE
    rw [ga, gs]
    have m1 : S x (n + 2 - a) ≤ S x (n - 1) := mono' hx (by omega) (by omega)
    have m2 : S x (n + 2 - a - s) ≤ S x (n - 1 - s) := mono' hx (by omega) (by omega)
    have m3 := mul_le_mul_of_nonneg_left m2 (zp_nn hx s)
    linarith

theorem domOOt {x : ℝ} (hx : 0 < x) (n b : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) (hb : 5 ≤ b) (hsum : b + 5 ≤ n)
    (ob : b % 2 = 1) : twA 3 b n x ≤ AOOt x n ∧ twB 3 b n x ≤ BOOt x n := by
  obtain ⟨za, ga⟩ := odd_vals x (a := 3) (by omega)
  obtain ⟨zb, gb⟩ := odd_vals x ob
  have Q1 : S x b * S x (n + 2 - b) ≤ S x 4 * S x (n - 2) := Q4le hx _ _ _ (by omega) (by omega) (by omega)
  have Q2 : S x b * S x (n - 1 - b) ≤ S x 4 * S x (n - 5) := Q4le hx _ _ _ (by omega) (by omega) (by omega)
  have m1 : S x (n - 1 - b) ≤ S x (n - 6) := mono' hx (by omega) (by omega)
  have m2 : S x (n + 2 - b) ≤ S x (n - 3) := mono' hx (by omega) (by omega)
  have m3 := mul_le_mul_of_nonneg_left Q2 hx.le
  have m4 := mul_le_mul_of_nonneg_left m1 hx.le
  constructor
  · unfold twA AOOt
    rw [za, zb, ga, gb, show n + 2 - 3 - b = n - 1 - b by omega, show n + 2 - 3 = n - 1 by omega, S_three]
    nlinarith [Q1, m1, m3]
  · unfold twB BOOt
    rw [za, zb, ga, gb, show n + 2 - 3 - b = n - 1 - b by omega, show n + 2 - 3 = n - 1 by omega, S_three]
    nlinarith [Q2, m2, m4]

theorem domOOf {x : ℝ} (hx : 0 < x) (n a b : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) (ha : 5 ≤ a) (hab : a ≤ b)
    (hsum : a + b + 2 ≤ n) (oa : a % 2 = 1) (ob : b % 2 = 1) : twA a b n x ≤ AOOf x n ∧ twB a b n x ≤ BOOf x n := by
  obtain ⟨za, ga⟩ := odd_vals x oa
  obtain ⟨zb, gb⟩ := odd_vals x ob
  have Q1 : S x a * S x (n + 2 - a) ≤ S x 4 * S x (n - 2) := Q4le hx _ _ _ (by omega) (by omega) (by omega)
  have Q2 : S x b * S x (n + 2 - b) ≤ S x 4 * S x (n - 2) := Q4le hx _ _ _ (by omega) (by omega) (by omega)
  have T : S x a * S x b * S x (n + 2 - a - b) ≤ S x 4 * S x 4 * S x (n - 6) := by
    have q1 := Q4le hx b (n + 2 - a - b) (n - 2 - a) (by omega) (by omega) (by omega)
    have q2 := Q4le hx a (n - 2 - a) (n - 6) (by omega) (by omega) (by omega)
    have m1 := mul_le_mul_of_nonneg_left q1 (S_nn hx a)
    have m2 := mul_le_mul_of_nonneg_left q2 (S_nn hx 4)
    nlinarith [m1, m2]
  have m1 : S x (n + 2 - a - b) ≤ S x (n - 8) := mono' hx (by omega) (by omega)
  have m2 : S x (n + 2 - a) ≤ S x (n - 3) := mono' hx (by omega) (by omega)
  have m3 : S x (n + 2 - b) ≤ S x (n - 3) := mono' hx (by omega) (by omega)
  have m4 : S x b * S x (n + 2 - a - b) ≤ S x 4 * S x (n - 7) := by
    have m : S x (n + 2 - a - b) ≤ S x (n - 3 - b) := mono' hx (by omega) (by omega)
    exact (mul_le_mul_of_nonneg_left m (S_nn hx b)).trans (Q4le hx _ _ _ (by omega) (by omega) (by omega))
  have m5 : S x a * S x (n + 2 - a - b) ≤ S x 4 * S x (n - 7) := by
    have m : S x (n + 2 - a - b) ≤ S x (n - 3 - a) := mono' hx (by omega) (by omega)
    exact (mul_le_mul_of_nonneg_left m (S_nn hx a)).trans (Q4le hx _ _ _ (by omega) (by omega) (by omega))
  constructor
  · unfold twA AOOf
    rw [za, zb, ga, gb]
    nlinarith [Q1, Q2, T, m1]
  · unfold twB BOOf
    rw [za, zb, ga, gb]
    nlinarith [m2, m3, m4, m5]

theorem domOOte {x : ℝ} (hx : 0 < x) (n b : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) (hsum : 3 + b = n) :
    twA 3 b n x ≤ AOOte x n ∧ twB 3 b n x ≤ BOOte x n := by
  obtain ⟨za, ga⟩ := odd_vals x (a := 3) (by omega)
  obtain ⟨zb, gb⟩ := odd_vals x (a := b) (by omega)
  have h1 : 1 ≤ S x (n - 12) := one_le hx (by omega) (by omega)
  have m1 := mul_le_mul_of_nonneg_left h1 (S_nn hx 5)
  have m2 := mul_le_mul_of_nonneg_left h1 hx.le
  constructor
  · unfold twA AOOte
    rw [za, zb, ga, gb, show n + 2 - 3 - b = 2 by omega, show n + 2 - 3 = n - 1 by omega,
      show n + 2 - b = 5 by omega, show b = n - 3 by omega, S_three, S_two]
    nlinarith [h1]
  · unfold twB BOOte
    rw [za, zb, ga, gb, show n + 2 - 3 - b = 2 by omega, show n + 2 - 3 = n - 1 by omega,
      show n + 2 - b = 5 by omega, show b = n - 3 by omega, S_three, S_two]
    nlinarith [m1, m2]

theorem domOOfe {x : ℝ} (hx : 0 < x) (n a b : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) (ha : 5 ≤ a) (hab : a ≤ b)
    (hsum : a + b = n) (oa : a % 2 = 1) : twA a b n x ≤ AOOfe x n ∧ twB a b n x ≤ BOOfe x n := by
  have ob : b % 2 = 1 := by omega
  obtain ⟨za, ga⟩ := odd_vals x oa
  obtain ⟨zb, gb⟩ := odd_vals x ob
  have Q1 : S x a * S x (n + 2 - a) ≤ S x 4 * S x (n - 2) := Q4le hx _ _ _ (by omega) (by omega) (by omega)
  have Q2 : S x b * S x (n + 2 - b) ≤ S x 4 * S x (n - 2) := Q4le hx _ _ _ (by omega) (by omega) (by omega)
  have P : S x a * S x b ≤ S x (n - 2) := by
    have h := prod_le hx a b (by omega) (by omega)
    rwa [show a + b - 2 = n - 2 by omega] at h
  have h1 : 1 ≤ S x (n - 12) := one_le hx (by omega) (by omega)
  have m2 : S x (n + 2 - a) ≤ S x (n - 3) := mono' hx (by omega) (by omega)
  have m3 : S x (n + 2 - b) ≤ S x (n - 5) := mono' hx (by omega) (by omega)
  have m4 : S x b ≤ S x (n - 5) := mono' hx (by omega) (by omega)
  have m5 : S x a ≤ S x (n - 7) := mono' hx (by omega) (by omega)
  constructor
  · unfold twA AOOfe
    rw [za, zb, ga, gb, show n + 2 - a - b = 2 by omega, S_two]
    nlinarith [Q1, Q2, P, h1]
  · unfold twB BOOfe
    rw [za, zb, ga, gb, show n + 2 - a - b = 2 by omega, S_two]
    nlinarith [m2, m3, m4, m5]

theorem sq_lt {a b A B C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ A) (h2 : b ≤ B) (h : A ^ 2 + B ^ 2 < C) :
    a ^ 2 + b ^ 2 < C :=
  lt_of_le_of_lt (add_le_add (pow_le_pow_left₀ ha h1 2) (pow_le_pow_left₀ hb h2 2)) h

theorem nn : ITwoN := by
  intro n r s hn he hr hrs hsum hodd h33 x hx
  have fin : ∀ {a b : ℕ} {A B : ℝ}, twA a b n x ≤ A ∧ twB a b n x ≤ B → A ^ 2 + B ^ 2 < F n x ^ 2 →
      twA a b n x ^ 2 + twB a b n x ^ 2 < F n x ^ 2 :=
    fun h c => sq_lt (twA_nn hx _ _ _) (twB_nn hx _ _ _) h.1 h.2 c
  by_cases or : r % 2 = 1
  · by_cases os : s % 2 = 1
    · by_cases r3 : r = 3
      · subst r3
        by_cases e : 3 + s = n
        · exact fin (domOOte hx n s hn he e) (certOOte x hx n hn he)
        exact fin (domOOt hx n s hn he (by omega) (by omega) os) (certOOt x hx n hn he)
      by_cases e : r + s = n
      · exact fin (domOOfe hx n r s hn he (by omega) hrs e or) (certOOfe x hx n hn he)
      exact fin (domOOf hx n r s hn he (by omega) hrs (by omega) or os) (certOOf x hx n hn he)
    exact fin (domOE hx n r s hn he hr (by omega) hsum or (by omega)) (certOE x hx n hn he)
  have os : s % 2 = 1 := by omega
  rw [twA_comm, twB_comm]
  exact fin (domOE hx n s r hn he (by omega) hr (by omega) os (by omega)) (certOE x hx n hn he)

end Bic.BicEven

end

section

namespace Bic.BicOdd
open Bic

theorem Rec_SN (x : ℝ) {m k : ℕ} (h : k ≤ m + 2) : Rec x m (fun n => S x (n + 2 - k)) := by
  intro j hj
  simp only
  rw [show j + 2 + 2 - k = (j + 2 - k) + 2 by omega, show j + 1 + 2 - k = (j + 2 - k) + 1 by omega, S_rec]

theorem vals (x : ℝ) : F 17 x = 72 * x ^ 1 + 456 * x ^ 3 + 1146 * x ^ 5 + 1510 * x ^ 7 + 1145 * x ^ 9 + 512 * x ^ 11 + 132 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 ∧ F 16 x = 16 + 177 * x ^ 2 + 590 * x ^ 4 + 939 * x ^ 6 + 821 * x ^ 8 + 411 * x ^ 10 + 116 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
  have s0 : S x 0 = 1 := by simp [S]
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have s17 : S x 17 = 8 * x ^ 1 + 84 * x ^ 3 + 252 * x ^ 5 + 330 * x ^ 7 + 220 * x ^ 9 + 78 * x ^ 11 + 14 * x ^ 13 + 1 * x ^ 15 := by rw [S_rec, s16, s15]; ring
  have s18 : S x 18 = 1 + 36 * x ^ 2 + 210 * x ^ 4 + 462 * x ^ 6 + 495 * x ^ 8 + 286 * x ^ 10 + 91 * x ^ 12 + 15 * x ^ 14 + 1 * x ^ 16 := by rw [S_rec, s17, s16]; ring
  have s19 : S x 19 = 9 * x ^ 1 + 120 * x ^ 3 + 462 * x ^ 5 + 792 * x ^ 7 + 715 * x ^ 9 + 364 * x ^ 11 + 105 * x ^ 13 + 16 * x ^ 15 + 1 * x ^ 17 := by rw [S_rec, s18, s17]; ring
  constructor
  · simp only [F, Nat.reduceAdd, Nat.reduceSub, s6, s7, s13, s19]; ring
  · simp only [F, Nat.reduceAdd, Nat.reduceSub, s6, s12, s18]; ring

noncomputable def A_o3 (x : ℝ) (N : ℕ) : ℝ := 1 * S x (N - 0) + x * S x (N - 3) + (S x 6 + 2) * S x (N - 6) + (x * (S x 6 + 2)) * S x (N - 9)

noncomputable def B_o3 (x : ℝ) (N : ℕ) : ℝ := 2 * S x (N - 3) + (2 * (S x 6 + 2)) * S x (N - 9)

set_option maxHeartbeats 1000000 in
theorem cert_o3 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 17 ≤ n) (ho : n % 2 = 1) :
    wd 3 x * (A_o3 x (n + 2) ^ 2 + B_o3 x (n + 2) ^ 2) ≤ wn 3 x * F n x ^ 2 := by
  have s0 : S x 0 = 1 := by simp [S]
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have s17 : S x 17 = 8 * x ^ 1 + 84 * x ^ 3 + 252 * x ^ 5 + 330 * x ^ 7 + 220 * x ^ 9 + 78 * x ^ 11 + 14 * x ^ 13 + 1 * x ^ 15 := by rw [S_rec, s16, s15]; ring
  have s18 : S x 18 = 1 + 36 * x ^ 2 + 210 * x ^ 4 + 462 * x ^ 6 + 495 * x ^ 8 + 286 * x ^ 10 + 91 * x ^ 12 + 15 * x ^ 14 + 1 * x ^ 16 := by rw [S_rec, s17, s16]; ring
  have s19 : S x 19 = 9 * x ^ 1 + 120 * x ^ 3 + 462 * x ^ 5 + 792 * x ^ 7 + 715 * x ^ 9 + 364 * x ^ 11 + 105 * x ^ 13 + 16 * x ^ 15 + 1 * x ^ 17 := by rw [S_rec, s18, s17]; ring
  have rA : Rec x 16 (fun n => A_o3 x (n + 2)) := by
    unfold A_o3
    exact ((((Rec_SN x (m := 16) (k := 0) (by omega)).mul (1)).add ((Rec_SN x (m := 16) (k := 3) (by omega)).mul (x))).add ((Rec_SN x (m := 16) (k := 6) (by omega)).mul ((S x 6 + 2)))).add ((Rec_SN x (m := 16) (k := 9) (by omega)).mul ((x * (S x 6 + 2))))
  have rB : Rec x 16 (fun n => B_o3 x (n + 2)) := by
    unfold B_o3
    exact ((Rec_SN x (m := 16) (k := 3) (by omega)).mul (2)).add ((Rec_SN x (m := 16) (k := 9) (by omega)).mul ((2 * (S x 6 + 2))))
  have a17 : A_o3 x 19 = 31 * x ^ 1 + 304 * x ^ 3 + 943 * x ^ 5 + 1389 * x ^ 7 + 1113 * x ^ 9 + 509 * x ^ 11 + 132 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
    simp only [A_o3, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b17 : B_o3 x 19 = 8 + 122 * x ^ 2 + 404 * x ^ 4 + 572 * x ^ 6 + 408 * x ^ 8 + 152 * x ^ 10 + 28 * x ^ 12 + 2 * x ^ 14 := by
    simp only [B_o3, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have a16 : A_o3 x 18 = 4 + 103 * x ^ 2 + 459 * x ^ 4 + 844 * x ^ 6 + 792 * x ^ 8 + 408 * x ^ 10 + 116 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
    simp only [A_o3, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b16 : B_o3 x 18 = 38 * x ^ 1 + 196 * x ^ 3 + 356 * x ^ 5 + 302 * x ^ 7 + 128 * x ^ 9 + 26 * x ^ 11 + 2 * x ^ 13 := by
    simp only [B_o3, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
  obtain ⟨f17, f16⟩ := vals x
  have h := (cone_le (p := wn 3 x) (q := wd 3 x) hx (Rec_F x (by omega : 10 ≤ 16)) rA rB (Rec_zero x 16) ?_ ?_ ?_ n (by omega) (by omega)).1
  · simpa using h
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_o3 x (n + 2)) (fun n => B_o3 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        = 3083556157736833524547584 * x ^ 2 + 140610430939831608554936064 * x ^ 4 + 1097425445942029424418728960 * x ^ 6 + 6790578105522630124040033792 * x ^ 8 + 32696490819858909872066300416 * x ^ 10 + 103672193475811384662562610688 * x ^ 12 + 216915844997417785566968366592 * x ^ 14 + 314242650915005947686729434880 * x ^ 16 + 330440564118687517949640294144 * x ^ 18 + 262609894887861500056885985088 * x ^ 20 + 163030143354473465065886002176 * x ^ 22 + 80882199631351575659443358208 * x ^ 24 + 32322246147849985307221802496 * x ^ 26 + 10311046288473279836010869376 * x ^ 28 + 2564529824785537770015589888 * x ^ 30 + 480202353006424633942587136 * x ^ 32 + 64554045887303351329182976 * x ^ 34 + 5808051599250872901000000 * x ^ 36 + 309057511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_o3 x (n + 2)) (fun n => B_o3 x (n + 2)) (fun _ => 0) (16 + 1) 16
        = 57174329668523780946788352 * x ^ 1 + 1335973487682103315914839040 * x ^ 3 + 8744084345365644208788227328 * x ^ 5 + 29569133542604344828684422400 * x ^ 7 + 66796340472619727763032981376 * x ^ 9 + 118997662983723647783019913344 * x ^ 11 + 180034366858486024953191482560 * x ^ 13 + 227684919130047772774260331648 * x ^ 15 + 231547463997571923861843176640 * x ^ 17 + 186264542005820268910850271040 * x ^ 19 + 119133358057787367209609653632 * x ^ 21 + 61284216156841637516467879936 * x ^ 23 + 25461389444694496098295738880 * x ^ 25 + 8454437475168318797848538880 * x ^ 27 + 2188418492719221474226368704 * x ^ 29 + 425820328759853028415404160 * x ^ 31 + 59327964311160478428182976 * x ^ 33 + 5513452087696872901000000 * x ^ 35 + 301828511554000000000000 * x ^ 37 + 7229000000000000000000 * x ^ 39 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_o3 x (n + 2)) (fun n => B_o3 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        + Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_o3 x (n + 2)) (fun n => B_o3 x (n + 2)) (fun _ => 0) 16 16
        = 12705406593005284654841856 + 674273129519363896928923648 * x ^ 2 + 6426909968310292439946978048 * x ^ 4 + 26867156820907114001654159168 * x ^ 6 + 69309918772532907436345445120 * x ^ 8 + 139430813639390710071460915072 * x ^ 10 + 248802102462162102221017998720 * x ^ 12 + 384419810612414133930677682368 * x ^ 14 + 478023700291037195827050009984 * x ^ 16 + 462550028381192145450001071168 * x ^ 18 + 349225887258666397394314882112 * x ^ 20 + 209144304090903183235387350720 * x ^ 22 + 100796282452715036802418836480 * x ^ 24 + 39209731726005474516147866112 * x ^ 26 + 12168655101778240874173199872 * x ^ 28 + 2940641156851854065804811072 * x ^ 30 + 534584377252996239469770112 * x ^ 32 + 69780127463446224230182976 * x ^ 34 + 6102651110804872901000000 * x ^ 36 + 316286511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity

noncomputable def A_o5 (x : ℝ) (N : ℕ) : ℝ := 1 * S x (N - 0) + S x 5 * S x (N - 5) + (S x 6 + 2) * S x (N - 6) + (S x 5 * (S x 6 + 2)) * S x (N - 11)

noncomputable def B_o5 (x : ℝ) (N : ℕ) : ℝ := 2 * S x (N - 5) + (2 * (S x 6 + 2)) * S x (N - 11)

set_option maxHeartbeats 1000000 in
theorem cert_o5 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 17 ≤ n) (ho : n % 2 = 1) :
    wd 3 x * (A_o5 x (n + 2) ^ 2 + B_o5 x (n + 2) ^ 2) ≤ wn 3 x * F n x ^ 2 := by
  have s0 : S x 0 = 1 := by simp [S]
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have s17 : S x 17 = 8 * x ^ 1 + 84 * x ^ 3 + 252 * x ^ 5 + 330 * x ^ 7 + 220 * x ^ 9 + 78 * x ^ 11 + 14 * x ^ 13 + 1 * x ^ 15 := by rw [S_rec, s16, s15]; ring
  have s18 : S x 18 = 1 + 36 * x ^ 2 + 210 * x ^ 4 + 462 * x ^ 6 + 495 * x ^ 8 + 286 * x ^ 10 + 91 * x ^ 12 + 15 * x ^ 14 + 1 * x ^ 16 := by rw [S_rec, s17, s16]; ring
  have s19 : S x 19 = 9 * x ^ 1 + 120 * x ^ 3 + 462 * x ^ 5 + 792 * x ^ 7 + 715 * x ^ 9 + 364 * x ^ 11 + 105 * x ^ 13 + 16 * x ^ 15 + 1 * x ^ 17 := by rw [S_rec, s18, s17]; ring
  have rA : Rec x 16 (fun n => A_o5 x (n + 2)) := by
    unfold A_o5
    exact ((((Rec_SN x (m := 16) (k := 0) (by omega)).mul (1)).add ((Rec_SN x (m := 16) (k := 5) (by omega)).mul (S x 5))).add ((Rec_SN x (m := 16) (k := 6) (by omega)).mul ((S x 6 + 2)))).add ((Rec_SN x (m := 16) (k := 11) (by omega)).mul ((S x 5 * (S x 6 + 2))))
  have rB : Rec x 16 (fun n => B_o5 x (n + 2)) := by
    unfold B_o5
    exact ((Rec_SN x (m := 16) (k := 5) (by omega)).mul (2)).add ((Rec_SN x (m := 16) (k := 11) (by omega)).mul ((2 * (S x 6 + 2))))
  have a17 : A_o5 x 19 = 35 * x ^ 1 + 331 * x ^ 3 + 991 * x ^ 5 + 1423 * x ^ 7 + 1123 * x ^ 9 + 510 * x ^ 11 + 132 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
    simp only [A_o5, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b17 : B_o5 x 19 = 8 + 84 * x ^ 2 + 208 * x ^ 4 + 216 * x ^ 6 + 106 * x ^ 8 + 24 * x ^ 10 + 2 * x ^ 12 := by
    simp only [B_o5, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have a16 : A_o5 x 18 = 4 + 114 * x ^ 2 + 488 * x ^ 4 + 870 * x ^ 6 + 801 * x ^ 8 + 409 * x ^ 10 + 116 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
    simp only [A_o5, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b16 : B_o5 x 18 = 30 * x ^ 1 + 112 * x ^ 3 + 148 * x ^ 5 + 86 * x ^ 7 + 22 * x ^ 9 + 2 * x ^ 11 := by
    simp only [B_o5, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
  obtain ⟨f17, f16⟩ := vals x
  have h := (cone_le (p := wn 3 x) (q := wd 3 x) hx (Rec_F x (by omega : 10 ≤ 16)) rA rB (Rec_zero x 16) ?_ ?_ ?_ n (by omega) (by omega)).1
  · simpa using h
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_o5 x (n + 2)) (fun n => B_o5 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        = 3083556157736833524547584 * x ^ 2 + 1506940415449415080010936064 * x ^ 4 + 31425438907185916056426728960 * x ^ 6 + 249227938038540891258436033792 * x ^ 8 + 1074405761459929850159242300416 * x ^ 10 + 2914091073148468270939050610688 * x ^ 12 + 5373041496313093293509896366592 * x ^ 14 + 7052404985048530518870889434880 * x ^ 16 + 6782226793068153590909824294144 * x ^ 18 + 4864998531635242286932477985088 * x ^ 20 + 2628999729034197827500030002176 * x ^ 22 + 1073973770197824928661799358208 * x ^ 24 + 330791803419228840772725802496 * x ^ 26 + 76139826879915496494154869376 * x ^ 28 + 12892629086915508650663589888 * x ^ 30 + 1569960595690362633942587136 * x ^ 32 + 133797337887303351329182976 * x ^ 34 + 7808051599250872901000000 * x ^ 36 + 309057511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_o5 x (n + 2)) (fun n => B_o5 x (n + 2)) (fun _ => 0) (16 + 1) 16
        = 57174329668523780946788352 * x ^ 1 + 1526624183195068451466839040 * x ^ 3 + 16773857855174184338880227328 * x ^ 5 + 114306126615564130552744422400 * x ^ 7 + 505478949332199481445644981376 * x ^ 9 + 1484221194918511186749535913344 * x ^ 11 + 2993217108079417839179463482560 * x ^ 13 + 4280729356337661073931228331648 * x ^ 15 + 4450657653994619231968671176640 * x ^ 17 + 3422580614493502551696614271040 * x ^ 19 + 1967133662147021169610757653632 * x ^ 21 + 848558313103745845966367879936 * x ^ 23 + 274195979523471386666951738880 * x ^ 25 + 65816418829848440575344538880 * x ^ 27 + 11555246096165254354874368704 * x ^ 29 + 1450335279443791028415404160 * x ^ 31 + 126571256311160478428182976 * x ^ 33 + 7513452087696872901000000 * x ^ 35 + 301828511554000000000000 * x ^ 37 + 7229000000000000000000 * x ^ 39 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_o5 x (n + 2)) (fun n => B_o5 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        + Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_o5 x (n + 2)) (fun n => B_o5 x (n + 2)) (fun _ => 0) 16 16
        = 12705406593005284654841856 + 674273129519363896928923648 * x ^ 2 + 9604421560193044699146978048 * x ^ 4 + 84498663381204432514130159168 * x ^ 6 + 486279757422596737560861445120 * x ^ 8 + 1816271483146394727578800915072 * x ^ 10 + 4543188352347789641027057998720 * x ^ 12 + 7914737897925204048365221682368 * x ^ 14 + 9918506634116776658041818009984 * x ^ 16 + 9153491865601718191189373071168 * x ^ 18 + 6319324875319390983800058882112 * x ^ 20 + 3293347834022460074702527350720 * x ^ 22 + 1299729948284757534357230836480 * x ^ 24 + 387415256189986294878499866112 * x ^ 26 + 86464234929982552412965199872 * x ^ 28 + 14230012077665762946452811072 * x ^ 30 + 1689585911936934239469770112 * x ^ 32 + 141023419463446224230182976 * x ^ 34 + 8102651110804872901000000 * x ^ 36 + 316286511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity

noncomputable def A_o7 (x : ℝ) (N : ℕ) : ℝ := 1 * S x (N - 0) + S x 6 * S x (N - 6) + (S x 6 + 2) * S x (N - 6) + ((S x 6 + 2) * S x 4) * S x (N - 10)

noncomputable def B_o7 (x : ℝ) (N : ℕ) : ℝ := 2 * S x (N - 7) + (2 * (S x 6 + 2)) * S x (N - 13)

set_option maxHeartbeats 1000000 in
theorem cert_o7 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 17 ≤ n) (ho : n % 2 = 1) :
    wd 3 x * (A_o7 x (n + 2) ^ 2 + B_o7 x (n + 2) ^ 2) ≤ wn 3 x * F n x ^ 2 := by
  have s0 : S x 0 = 1 := by simp [S]
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have s17 : S x 17 = 8 * x ^ 1 + 84 * x ^ 3 + 252 * x ^ 5 + 330 * x ^ 7 + 220 * x ^ 9 + 78 * x ^ 11 + 14 * x ^ 13 + 1 * x ^ 15 := by rw [S_rec, s16, s15]; ring
  have s18 : S x 18 = 1 + 36 * x ^ 2 + 210 * x ^ 4 + 462 * x ^ 6 + 495 * x ^ 8 + 286 * x ^ 10 + 91 * x ^ 12 + 15 * x ^ 14 + 1 * x ^ 16 := by rw [S_rec, s17, s16]; ring
  have s19 : S x 19 = 9 * x ^ 1 + 120 * x ^ 3 + 462 * x ^ 5 + 792 * x ^ 7 + 715 * x ^ 9 + 364 * x ^ 11 + 105 * x ^ 13 + 16 * x ^ 15 + 1 * x ^ 17 := by rw [S_rec, s18, s17]; ring
  have rA : Rec x 16 (fun n => A_o7 x (n + 2)) := by
    unfold A_o7
    exact ((((Rec_SN x (m := 16) (k := 0) (by omega)).mul (1)).add ((Rec_SN x (m := 16) (k := 6) (by omega)).mul (S x 6))).add ((Rec_SN x (m := 16) (k := 6) (by omega)).mul ((S x 6 + 2)))).add ((Rec_SN x (m := 16) (k := 10) (by omega)).mul (((S x 6 + 2) * S x 4)))
  have rB : Rec x 16 (fun n => B_o7 x (n + 2)) := by
    unfold B_o7
    exact ((Rec_SN x (m := 16) (k := 7) (by omega)).mul (2)).add ((Rec_SN x (m := 16) (k := 13) (by omega)).mul ((2 * (S x 6 + 2))))
  have a17 : A_o7 x 19 = 45 * x ^ 1 + 350 * x ^ 3 + 1002 * x ^ 5 + 1425 * x ^ 7 + 1123 * x ^ 9 + 510 * x ^ 11 + 132 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
    simp only [A_o7, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b17 : B_o7 x 19 = 8 + 54 * x ^ 2 + 96 * x ^ 4 + 68 * x ^ 6 + 20 * x ^ 8 + 2 * x ^ 10 := by
    simp only [B_o7, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have a16 : A_o7 x 18 = 8 + 126 * x ^ 2 + 497 * x ^ 4 + 872 * x ^ 6 + 801 * x ^ 8 + 409 * x ^ 10 + 116 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
    simp only [A_o7, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b16 : B_o7 x 18 = 22 * x ^ 1 + 58 * x ^ 3 + 52 * x ^ 5 + 18 * x ^ 7 + 2 * x ^ 9 := by
    simp only [B_o7, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
  obtain ⟨f17, f16⟩ := vals x
  have h := (cone_le (p := wn 3 x) (q := wd 3 x) hx (Rec_F x (by omega : 10 ≤ 16)) rA rB (Rec_zero x 16) ?_ ?_ ?_ n (by omega) (by omega)).1
  · simpa using h
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_o7 x (n + 2)) (fun n => B_o7 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        = 3083556157736833524547584 * x ^ 2 + 235935778696314176330936064 * x ^ 4 + 18229477241087286159474728960 * x ^ 6 + 192567969386046567853616033792 * x ^ 8 + 941883766672542174839122300416 * x ^ 10 + 2728117836905411072572582610688 * x ^ 12 + 5213354531805638800965048366592 * x ^ 14 + 6974830892049864246900753434880 * x ^ 16 + 6770990370309688350568848294144 * x ^ 18 + 4875472289976140501565053985088 * x ^ 20 + 2636766965441453900471046002176 * x ^ 22 + 1076531045814431581542447358208 * x ^ 24 + 331263885449912778772725802496 * x ^ 26 + 76187070171915496494154869376 * x ^ 28 + 12894629086915508650663589888 * x ^ 30 + 1569960595690362633942587136 * x ^ 32 + 133797337887303351329182976 * x ^ 34 + 7808051599250872901000000 * x ^ 36 + 309057511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_o7 x (n + 2)) (fun n => B_o7 x (n + 2)) (fun _ => 0) (16 + 1) 16
        = 57174329668523780946788352 * x ^ 1 + 907009422777931760922839040 * x ^ 3 + 9455194483951031407872227328 * x ^ 5 + 79306056149017344444700422400 * x ^ 7 + 415055016740990466154612981376 * x ^ 9 + 1344026662026438628963239913344 * x ^ 11 + 2858689816427744836221127482560 * x ^ 13 + 4204115301379565241642656331648 * x ^ 15 + 4431158944003287971048403176640 * x ^ 17 + 3427181694264634982679146271040 * x ^ 19 + 1972836529523696496701125653632 * x ^ 21 + 850704371627668560847015879936 * x ^ 23 + 274623818262155324666951738880 * x ^ 25 + 65861662121848440575344538880 * x ^ 27 + 11557246096165254354874368704 * x ^ 29 + 1450335279443791028415404160 * x ^ 31 + 126571256311160478428182976 * x ^ 33 + 7513452087696872901000000 * x ^ 35 + 301828511554000000000000 * x ^ 37 + 7229000000000000000000 * x ^ 39 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_o7 x (n + 2)) (fun n => B_o7 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        + Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_o7 x (n + 2)) (fun n => B_o7 x (n + 2)) (fun _ => 0) 16 16
        = 12705406593005284654841856 + 483622434006398761376923648 * x ^ 2 + 5050051354006264852554978048 * x ^ 4 + 52129000775835635322938159168 * x ^ 6 + 372696698951030084471241445120 * x ^ 8 + 1584595275247715819223924915072 * x ^ 10 + 4250645735813826356998925998720 * x ^ 12 + 7685550947874012225500669682368 * x ^ 14 + 9817491179307556474901194009984 * x ^ 16 + 9142619793073174437061533071168 * x ^ 18 + 6333791484161067717642354882112 * x ^ 20 + 3302891155152954924554191350720 * x ^ 22 + 1302672819348048125237878836480 * x ^ 24 + 387930581512670232878499866112 * x ^ 26 + 86513478221982552412965199872 * x ^ 28 + 14232012077665762946452811072 * x ^ 30 + 1689585911936934239469770112 * x ^ 32 + 141023419463446224230182976 * x ^ 34 + 8102651110804872901000000 * x ^ 36 + 316286511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity

noncomputable def A_e3 (x : ℝ) (N : ℕ) : ℝ := 1 * S x (N - 0) + S x 3 * S x (N - 3) + S x 5 * S x (N - 5) + (2 * S x 5) * S x (N - 17) + x * S x (N - 5) + (2 * x) * S x (N - 17)

noncomputable def B_e3 (x : ℝ) (N : ℕ) : ℝ := 2 * S x (N - 3) + 2 * S x (N - 5) + 4 * S x (N - 17)

set_option maxHeartbeats 1000000 in
theorem cert_e3 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 17 ≤ n) (ho : n % 2 = 1) :
    wd 3 x * (A_e3 x (n + 2) ^ 2 + B_e3 x (n + 2) ^ 2) ≤ wn 3 x * F n x ^ 2 := by
  have s0 : S x 0 = 1 := by simp [S]
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have s17 : S x 17 = 8 * x ^ 1 + 84 * x ^ 3 + 252 * x ^ 5 + 330 * x ^ 7 + 220 * x ^ 9 + 78 * x ^ 11 + 14 * x ^ 13 + 1 * x ^ 15 := by rw [S_rec, s16, s15]; ring
  have s18 : S x 18 = 1 + 36 * x ^ 2 + 210 * x ^ 4 + 462 * x ^ 6 + 495 * x ^ 8 + 286 * x ^ 10 + 91 * x ^ 12 + 15 * x ^ 14 + 1 * x ^ 16 := by rw [S_rec, s17, s16]; ring
  have s19 : S x 19 = 9 * x ^ 1 + 120 * x ^ 3 + 462 * x ^ 5 + 792 * x ^ 7 + 715 * x ^ 9 + 364 * x ^ 11 + 105 * x ^ 13 + 16 * x ^ 15 + 1 * x ^ 17 := by rw [S_rec, s18, s17]; ring
  have rA : Rec x 16 (fun n => A_e3 x (n + 2)) := by
    unfold A_e3
    exact ((((((Rec_SN x (m := 16) (k := 0) (by omega)).mul (1)).add ((Rec_SN x (m := 16) (k := 3) (by omega)).mul (S x 3))).add ((Rec_SN x (m := 16) (k := 5) (by omega)).mul (S x 5))).add ((Rec_SN x (m := 16) (k := 17) (by omega)).mul ((2 * S x 5)))).add ((Rec_SN x (m := 16) (k := 5) (by omega)).mul (x))).add ((Rec_SN x (m := 16) (k := 17) (by omega)).mul ((2 * x)))
  have rB : Rec x 16 (fun n => B_e3 x (n + 2)) := by
    unfold B_e3
    exact (((Rec_SN x (m := 16) (k := 3) (by omega)).mul (2)).add ((Rec_SN x (m := 16) (k := 5) (by omega)).mul (2))).add ((Rec_SN x (m := 16) (k := 17) (by omega)).mul (4))
  have a17 : A_e3 x 19 = 19 * x ^ 1 + 214 * x ^ 3 + 819 * x ^ 5 + 1324 * x ^ 7 + 1099 * x ^ 9 + 508 * x ^ 11 + 132 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
    simp only [A_e3, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b17 : B_e3 x 19 = 8 + 98 * x ^ 2 + 392 * x ^ 4 + 588 * x ^ 6 + 420 * x ^ 8 + 154 * x ^ 10 + 28 * x ^ 12 + 2 * x ^ 14 := by
    simp only [B_e3, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have a16 : A_e3 x 18 = 1 + 61 * x ^ 2 + 377 * x ^ 4 + 791 * x ^ 6 + 779 * x ^ 8 + 407 * x ^ 10 + 116 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
    simp only [A_e3, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b16 : B_e3 x 18 = 26 * x ^ 1 + 182 * x ^ 3 + 364 * x ^ 5 + 312 * x ^ 7 + 130 * x ^ 9 + 26 * x ^ 11 + 2 * x ^ 13 := by
    simp only [B_e3, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
  obtain ⟨f17, f16⟩ := vals x
  have h := (cone_le (p := wn 3 x) (q := wd 3 x) hx (Rec_F x (by omega : 10 ≤ 16)) rA rB (Rec_zero x 16) ?_ ?_ ?_ n (by omega) (by omega)).1
  · simpa using h
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_e3 x (n + 2)) (fun n => B_e3 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        = 3083556157736833524547584 * x ^ 2 + 4048949688955616887370936064 * x ^ 4 + 76683837316187017389330728960 * x ^ 6 + 578156537094807387930488033792 * x ^ 8 + 2396971028930664797696618300416 * x ^ 10 + 6258043587621677250896306610688 * x ^ 12 + 11080261073418535363481912366592 * x ^ 14 + 13919096398077787137961181434880 * x ^ 16 + 12765116232642179651400200294144 * x ^ 18 + 8698199444100405260450525985088 * x ^ 20 + 4445384854559606623663430002176 * x ^ 22 + 1708340769057102907013127358208 * x ^ 24 + 491774626164820176195581802496 * x ^ 26 + 104967420976176310016746869376 * x ^ 28 + 16341012677651260650663589888 * x ^ 30 + 1816933763690362633942587136 * x ^ 32 + 141797337887303351329182976 * x ^ 34 + 7808051599250872901000000 * x ^ 36 + 309057511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_e3 x (n + 2)) (fun n => B_e3 x (n + 2)) (fun _ => 0) (16 + 1) 16
        = 57174329668523780946788352 * x ^ 1 + 2134323275142644821038839040 * x ^ 3 + 31846977415974026745252227328 * x ^ 5 + 247659955452382396170160422400 * x ^ 7 + 1123689964169813573932644981376 * x ^ 9 + 3237122048423883090670743913344 * x ^ 11 + 6291496092530708582897715482560 * x ^ 13 + 8602850746153410204068836331648 * x ^ 15 + 8513133589000329402505311176640 * x ^ 17 + 6208030664227456240128562271040 * x ^ 19 + 3369914036544647616536229653632 * x ^ 21 + 1366076574068959293940023879936 * x ^ 23 + 412177352806273412567215738880 * x ^ 25 + 91651575671373502097936538880 * x ^ 27 + 14772656518901006354874368704 * x ^ 29 + 1689308447443791028415404160 * x ^ 31 + 134571256311160478428182976 * x ^ 33 + 7513452087696872901000000 * x ^ 35 + 301828511554000000000000 * x ^ 37 + 7229000000000000000000 * x ^ 39 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_e3 x (n + 2)) (fun n => B_e3 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        + Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_e3 x (n + 2)) (fun n => B_e3 x (n + 2)) (fun _ => 0) 16 16
        = 12705406593005284654841856 + 733851471867165501788923648 * x ^ 2 + 16346022276540169995042978048 * x ^ 4 + 179941904440233255623678159168 * x ^ 6 + 1091963158690399804999393445120 * x ^ 8 + 4029770678144549398626236915072 * x ^ 10 + 9746902875172279716807745998720 * x ^ 12 + 16287463750933543040073793682368 * x ^ 14 + 19497359033281608926485990009984 * x ^ 16 + 17132736854875839341240493071168 * x ^ 18 + 11224107108267878788338138882112 * x ^ 20 + 5528413680120335593984503350720 * x ^ 22 + 2051645361882783981086230836480 * x ^ 24 + 571455771690366939823947866112 * x ^ 26 + 118286266280979117935557199872 * x ^ 28 + 17909368836401514946452811072 * x ^ 30 + 1944559079936934239469770112 * x ^ 32 + 149023419463446224230182976 * x ^ 34 + 8102651110804872901000000 * x ^ 36 + 316286511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity

noncomputable def A_e4 (x : ℝ) (N : ℕ) : ℝ := 1 * S x (N - 0) + S x 6 * S x (N - 6) + S x 4 * S x (N - 4) + S x 4 * S x (N - 6)

noncomputable def B_e4 (x : ℝ) (N : ℕ) : ℝ := (2 * S x 6) * S x (N - 17) + (2 * S x 4) * S x (N - 17)

set_option maxHeartbeats 1000000 in
theorem cert_e4 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 17 ≤ n) (ho : n % 2 = 1) :
    wd 3 x * (A_e4 x (n + 2) ^ 2 + B_e4 x (n + 2) ^ 2) ≤ wn 3 x * F n x ^ 2 := by
  have s0 : S x 0 = 1 := by simp [S]
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have s17 : S x 17 = 8 * x ^ 1 + 84 * x ^ 3 + 252 * x ^ 5 + 330 * x ^ 7 + 220 * x ^ 9 + 78 * x ^ 11 + 14 * x ^ 13 + 1 * x ^ 15 := by rw [S_rec, s16, s15]; ring
  have s18 : S x 18 = 1 + 36 * x ^ 2 + 210 * x ^ 4 + 462 * x ^ 6 + 495 * x ^ 8 + 286 * x ^ 10 + 91 * x ^ 12 + 15 * x ^ 14 + 1 * x ^ 16 := by rw [S_rec, s17, s16]; ring
  have s19 : S x 19 = 9 * x ^ 1 + 120 * x ^ 3 + 462 * x ^ 5 + 792 * x ^ 7 + 715 * x ^ 9 + 364 * x ^ 11 + 105 * x ^ 13 + 16 * x ^ 15 + 1 * x ^ 17 := by rw [S_rec, s18, s17]; ring
  have rA : Rec x 16 (fun n => A_e4 x (n + 2)) := by
    unfold A_e4
    exact ((((Rec_SN x (m := 16) (k := 0) (by omega)).mul (1)).add ((Rec_SN x (m := 16) (k := 6) (by omega)).mul (S x 6))).add ((Rec_SN x (m := 16) (k := 4) (by omega)).mul (S x 4))).add ((Rec_SN x (m := 16) (k := 6) (by omega)).mul (S x 4))
  have rB : Rec x 16 (fun n => B_e4 x (n + 2)) := by
    unfold B_e4
    exact ((Rec_SN x (m := 16) (k := 17) (by omega)).mul ((2 * S x 6))).add ((Rec_SN x (m := 16) (k := 17) (by omega)).mul ((2 * S x 4)))
  have a17 : A_e4 x 19 = 28 * x ^ 1 + 277 * x ^ 3 + 902 * x ^ 5 + 1369 * x ^ 7 + 1110 * x ^ 9 + 509 * x ^ 11 + 132 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
    simp only [A_e4, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b17 : B_e4 x 19 = 4 + 8 * x ^ 2 + 2 * x ^ 4 := by
    simp only [B_e4, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have a16 : A_e4 x 18 = 4 + 92 * x ^ 2 + 432 * x ^ 4 + 827 * x ^ 6 + 789 * x ^ 8 + 408 * x ^ 10 + 116 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
    simp only [A_e4, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b16 : B_e4 x 18 = 0 := by
    simp only [B_e4, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
  obtain ⟨f17, f16⟩ := vals x
  have h := (cone_le (p := wn 3 x) (q := wd 3 x) hx (Rec_F x (by omega : 10 ≤ 16)) rA rB (Rec_zero x 16) ?_ ?_ ?_ n (by omega) (by omega)).1
  · simpa using h
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_e4 x (n + 2)) (fun n => B_e4 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        = 193734251670701969076547584 * x ^ 2 + 8893267827901697877614936064 * x ^ 4 + 122831447313462060156114728960 * x ^ 6 + 824450839370209197957228033792 * x ^ 8 + 3263075741077551739129018300416 * x ^ 10 + 8410289040626503349349350610688 * x ^ 12 + 14964452010384707812341288366592 * x ^ 14 + 19073980969435090744408281434880 * x ^ 16 + 17840418547812135072345368294144 * x ^ 18 + 12431269694186854579566449985088 * x ^ 20 + 6505142378448587920651582002176 * x ^ 22 + 2560531644871018034182555358208 * x ^ 24 + 754364540514256405406181802496 * x ^ 26 + 164277081342908245794242869376 * x ^ 28 + 25869570157097293531311589888 * x ^ 30 + 2847448714374300633942587136 * x ^ 32 + 209040629887303351329182976 * x ^ 34 + 9808051599250872901000000 * x ^ 36 + 309057511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_e4 x (n + 2)) (fun n => B_e4 x (n + 2)) (fun _ => 0) (16 + 1) 16
        = 57174329668523780946788352 * x ^ 1 + 2591090566475790458298839040 * x ^ 3 + 39890785156622336213784227328 * x ^ 5 + 310694034006874827385472422400 * x ^ 7 + 1419687737774938013457884981376 * x ^ 9 + 4155203264344838881603375913344 * x ^ 11 + 8253349022765764326829219482560 * x ^ 13 + 11568352693264501154808296331648 * x ^ 15 + 11748597058398335315934607176640 * x ^ 17 + 8794805475181555122826958271040 * x ^ 19 + 4900052007935787163337097653632 * x ^ 21 + 2037899248008563093050603879936 * x ^ 23 + 630166309790450081761615738880 * x ^ 25 + 143183492000027280994784538880 * x ^ 27 + 23395185631663101235522368704 * x ^ 29 + 2656580106127729028415404160 * x ^ 31 + 199814548311160478428182976 * x ^ 33 + 9513452087696872901000000 * x ^ 35 + 301828511554000000000000 * x ^ 37 + 7229000000000000000000 * x ^ 39 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_e4 x (n + 2)) (fun n => B_e4 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        + Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_e4 x (n + 2)) (fun n => B_e4 x (n + 2)) (fun _ => 0) 16 16
        = 12705406593005284654841856 + 864923825032329032480923648 * x ^ 2 + 21264502063727629285374978048 * x ^ 4 + 234720762694724472404618159168 * x ^ 6 + 1415532890796014952967909445120 * x ^ 8 + 5238456415585255049451456915072 * x ^ 10 + 12819474202911802086548317998720 * x ^ 12 + 21803162354735500417438753682368 * x ^ 14 + 26655894237160475987795794009984 * x ^ 16 + 23965272225289981893168693071168 * x ^ 18 + 16077983931034917702497334882112 * x ^ 20 + 8112449124401132298279291350720 * x ^ 22 + 3083480141080326498314506836480 * x ^ 24 + 878589400113062729050747866112 * x ^ 26 + 185371670685789210593701199872 * x ^ 28 + 28343954682531485827100811072 * x ^ 30 + 3038317322620872239469770112 * x ^ 32 + 218266711463446224230182976 * x ^ 34 + 10102651110804872901000000 * x ^ 36 + 316286511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity

noncomputable def A_e6 (x : ℝ) (N : ℕ) : ℝ := 1 * S x (N - 0) + S x 8 * S x (N - 8) + (S x 6 + 2) * S x (N - 6) + (S x 6 + 2) * S x (N - 8)

noncomputable def B_e6 (x : ℝ) (N : ℕ) : ℝ := (2 * S x 8) * S x (N - 17) + (2 * (S x 6 + 2)) * S x (N - 17)

set_option maxHeartbeats 1000000 in
theorem cert_e6 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 17 ≤ n) (ho : n % 2 = 1) :
    wd 3 x * (A_e6 x (n + 2) ^ 2 + B_e6 x (n + 2) ^ 2) ≤ wn 3 x * F n x ^ 2 := by
  have s0 : S x 0 = 1 := by simp [S]
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have s17 : S x 17 = 8 * x ^ 1 + 84 * x ^ 3 + 252 * x ^ 5 + 330 * x ^ 7 + 220 * x ^ 9 + 78 * x ^ 11 + 14 * x ^ 13 + 1 * x ^ 15 := by rw [S_rec, s16, s15]; ring
  have s18 : S x 18 = 1 + 36 * x ^ 2 + 210 * x ^ 4 + 462 * x ^ 6 + 495 * x ^ 8 + 286 * x ^ 10 + 91 * x ^ 12 + 15 * x ^ 14 + 1 * x ^ 16 := by rw [S_rec, s17, s16]; ring
  have s19 : S x 19 = 9 * x ^ 1 + 120 * x ^ 3 + 462 * x ^ 5 + 792 * x ^ 7 + 715 * x ^ 9 + 364 * x ^ 11 + 105 * x ^ 13 + 16 * x ^ 15 + 1 * x ^ 17 := by rw [S_rec, s18, s17]; ring
  have rA : Rec x 16 (fun n => A_e6 x (n + 2)) := by
    unfold A_e6
    exact ((((Rec_SN x (m := 16) (k := 0) (by omega)).mul (1)).add ((Rec_SN x (m := 16) (k := 8) (by omega)).mul (S x 8))).add ((Rec_SN x (m := 16) (k := 6) (by omega)).mul ((S x 6 + 2)))).add ((Rec_SN x (m := 16) (k := 8) (by omega)).mul ((S x 6 + 2)))
  have rB : Rec x 16 (fun n => B_e6 x (n + 2)) := by
    unfold B_e6
    exact ((Rec_SN x (m := 16) (k := 17) (by omega)).mul ((2 * S x 8))).add ((Rec_SN x (m := 16) (k := 17) (by omega)).mul ((2 * (S x 6 + 2))))
  have a17 : A_e6 x 19 = 47 * x ^ 1 + 368 * x ^ 3 + 1035 * x ^ 5 + 1449 * x ^ 7 + 1131 * x ^ 9 + 511 * x ^ 11 + 132 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
    simp only [A_e6, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b17 : B_e6 x 19 = 8 + 18 * x ^ 2 + 12 * x ^ 4 + 2 * x ^ 6 := by
    simp only [B_e6, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have a16 : A_e6 x 18 = 8 + 133 * x ^ 2 + 517 * x ^ 4 + 890 * x ^ 6 + 808 * x ^ 8 + 410 * x ^ 10 + 116 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
    simp only [A_e6, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b16 : B_e6 x 18 = 0 := by
    simp only [B_e6, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
  obtain ⟨f17, f16⟩ := vals x
  have h := (cone_le (p := wn 3 x) (q := wd 3 x) hx (Rec_F x (by omega : 10 ≤ 16)) rA rB (Rec_zero x 16) ?_ ?_ ?_ n (by omega) (by omega)).1
  · simpa using h
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_e6 x (n + 2)) (fun n => B_e6 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        = 3083556157736833524547584 * x ^ 2 + 1792916458718862783338936064 * x ^ 4 + 26079181040575437792930728960 * x ^ 6 + 168933069991413596444008033792 * x ^ 8 + 638969232488548577223874300416 * x ^ 10 + 1575116157179318365914386610688 * x ^ 12 + 2685204137944168186749752366592 * x ^ 14 + 3282243969745744875260377434880 * x ^ 16 + 2943820753109484829870568294144 * x ^ 18 + 1966167193803982506484197985088 * x ^ 20 + 987146317967216264326174002176 * x ^ 22 + 374996759071238371506035358208 * x ^ 24 + 108527865499580667578325802496 * x ^ 26 + 24214964215261717597306869376 * x ^ 28 + 4254099974153413770015589888 * x ^ 30 + 602688937006424633942587136 * x ^ 32 + 68554045887303351329182976 * x ^ 34 + 5808051599250872901000000 * x ^ 36 + 309057511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_e6 x (n + 2)) (fun n => B_e6 x (n + 2)) (fun _ => 0) (16 + 1) 16
        = 57174329668523780946788352 * x ^ 1 + 1542511741154482212762839040 * x ^ 3 + 14972821375760210588220227328 * x ^ 5 + 85511870142045152916932422400 * x ^ 7 + 324173113199640117520712981376 * x ^ 9 + 845821418428725269796283913344 * x ^ 11 + 1553873720056043746857407482560 * x ^ 13 + 2050999925140995847056508331648 * x ^ 15 + 1977883916999290708464099176640 * x ^ 17 + 1411016578927905993073682271040 * x ^ 19 + 751062167863312810359033653632 * x ^ 21 + 300099953527735246614547879936 * x ^ 23 + 90585798248372492608103738880 * x ^ 25 + 20893758420588880559144538880 * x ^ 27 + 3763502058087097474226368704 * x ^ 29 + 544306912759853028415404160 * x ^ 31 + 63327964311160478428182976 * x ^ 33 + 5513452087696872901000000 * x ^ 35 + 301828511554000000000000 * x ^ 37 + 7229000000000000000000 * x ^ 39 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_e6 x (n + 2)) (fun n => B_e6 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        + Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_e6 x (n + 2)) (fun n => B_e6 x (n + 2)) (fun _ => 0) 16 16
        = 12705406593005284654841856 + 483622434006398761376923648 * x ^ 2 + 8084574924254293260090978048 * x ^ 4 + 65910894674784846452150159168 * x ^ 6 + 328870608905835437661497445120 * x ^ 8 + 1084105827843468005545940915072 * x ^ 10 + 2456537735497876452588633998720 * x ^ 12 + 3942747487556481116943605682368 * x ^ 14 + 4589187032023696075811450009984 * x ^ 16 + 3942646844498384046689601071168 * x ^ 18 + 2531549204876822686086106882112 * x ^ 20 + 1225445843510863338606539350720 * x ^ 22 + 450209663961595019397522836480 * x ^ 24 + 126496561625788842548547866112 * x ^ 26 + 27537170009934554635469199872 * x ^ 28 + 4744697890219730065804811072 * x ^ 30 + 661070961252996239469770112 * x ^ 32 + 73780127463446224230182976 * x ^ 34 + 6102651110804872901000000 * x ^ 36 + 316286511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity

noncomputable def A_e8 (x : ℝ) (N : ℕ) : ℝ := 1 * S x (N - 0) + S x 6 * S x (N - 6) + S x 8 * S x (N - 8) + 2 * S x (N - 10) + S x 6 * S x (N - 8) + 2 * S x (N - 10)

noncomputable def B_e8 (x : ℝ) (N : ℕ) : ℝ := 2 * S x (N - 5) + 2 * S x (N - 7) + 4 * S x (N - 17)

set_option maxHeartbeats 1000000 in
theorem cert_e8 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 17 ≤ n) (ho : n % 2 = 1) :
    wd 3 x * (A_e8 x (n + 2) ^ 2 + B_e8 x (n + 2) ^ 2) ≤ wn 3 x * F n x ^ 2 := by
  have s0 : S x 0 = 1 := by simp [S]
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have s17 : S x 17 = 8 * x ^ 1 + 84 * x ^ 3 + 252 * x ^ 5 + 330 * x ^ 7 + 220 * x ^ 9 + 78 * x ^ 11 + 14 * x ^ 13 + 1 * x ^ 15 := by rw [S_rec, s16, s15]; ring
  have s18 : S x 18 = 1 + 36 * x ^ 2 + 210 * x ^ 4 + 462 * x ^ 6 + 495 * x ^ 8 + 286 * x ^ 10 + 91 * x ^ 12 + 15 * x ^ 14 + 1 * x ^ 16 := by rw [S_rec, s17, s16]; ring
  have s19 : S x 19 = 9 * x ^ 1 + 120 * x ^ 3 + 462 * x ^ 5 + 792 * x ^ 7 + 715 * x ^ 9 + 364 * x ^ 11 + 105 * x ^ 13 + 16 * x ^ 15 + 1 * x ^ 17 := by rw [S_rec, s18, s17]; ring
  have rA : Rec x 16 (fun n => A_e8 x (n + 2)) := by
    unfold A_e8
    exact ((((((Rec_SN x (m := 16) (k := 0) (by omega)).mul (1)).add ((Rec_SN x (m := 16) (k := 6) (by omega)).mul (S x 6))).add ((Rec_SN x (m := 16) (k := 8) (by omega)).mul (S x 8))).add ((Rec_SN x (m := 16) (k := 10) (by omega)).mul (2))).add ((Rec_SN x (m := 16) (k := 8) (by omega)).mul (S x 6))).add ((Rec_SN x (m := 16) (k := 10) (by omega)).mul (2))
  have rB : Rec x 16 (fun n => B_e8 x (n + 2)) := by
    unfold B_e8
    exact (((Rec_SN x (m := 16) (k := 5) (by omega)).mul (2)).add ((Rec_SN x (m := 16) (k := 7) (by omega)).mul (2))).add ((Rec_SN x (m := 16) (k := 17) (by omega)).mul (4))
  have a17 : A_e8 x 19 = 41 * x ^ 1 + 298 * x ^ 3 + 905 * x ^ 5 + 1365 * x ^ 7 + 1109 * x ^ 9 + 509 * x ^ 11 + 132 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
    simp only [A_e8, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b17 : B_e8 x 19 = 8 + 72 * x ^ 2 + 210 * x ^ 4 + 224 * x ^ 6 + 108 * x ^ 8 + 24 * x ^ 10 + 2 * x ^ 12 := by
    simp only [B_e8, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have a16 : A_e8 x 18 = 8 + 107 * x ^ 2 + 437 * x ^ 4 + 824 * x ^ 6 + 788 * x ^ 8 + 408 * x ^ 10 + 116 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
    simp only [A_e8, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b16 : B_e8 x 18 = 22 * x ^ 1 + 110 * x ^ 3 + 154 * x ^ 5 + 88 * x ^ 7 + 22 * x ^ 9 + 2 * x ^ 11 := by
    simp only [B_e8, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
  obtain ⟨f17, f16⟩ := vals x
  have h := (cone_le (p := wn 3 x) (q := wd 3 x) hx (Rec_F x (by omega : 10 ≤ 16)) rA rB (Rec_zero x 16) ?_ ?_ ?_ n (by omega) (by omega)).1
  · simpa using h
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_e8 x (n + 2)) (fun n => B_e8 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        = 3083556157736833524547584 * x ^ 2 + 458361590128106834474936064 * x ^ 4 + 30676422672081974802402728960 * x ^ 6 + 335461275948397649818168033792 * x ^ 8 + 1740061410037084522631186300416 * x ^ 10 + 5384972860592094501006754610688 * x ^ 12 + 10962200487139269519102344366592 * x ^ 14 + 15466201385876590537866057434880 * x ^ 16 + 15615402186119900372354680294144 * x ^ 18 + 11515951896737322412404837985088 * x ^ 20 + 6278519352824189924988366002176 * x ^ 22 + 2542519038098156790921699358208 * x ^ 24 + 762736592032493057019141802496 * x ^ 26 + 167686170131566712674890869376 * x ^ 28 + 26463382063781231531311589888 * x ^ 30 + 2900692006374300633942587136 * x ^ 32 + 211040629887303351329182976 * x ^ 34 + 9808051599250872901000000 * x ^ 36 + 309057511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_e8 x (n + 2)) (fun n => B_e8 x (n + 2)) (fun _ => 0) (16 + 1) 16
        = 57174329668523780946788352 * x ^ 1 + 1034109886453241851290839040 * x ^ 3 + 13345397528394040975260227328 * x ^ 5 + 126736370777717031906324422400 * x ^ 7 + 723664836523741925239064981376 * x ^ 9 + 2543918075351703012298267913344 * x ^ 11 + 5836884306687885584100895482560 * x ^ 13 + 9146052072101131077658524331648 * x ^ 15 + 10108103065407738368677603176640 * x ^ 17 + 8057169868078008347071122271040 * x ^ 19 + 4697480396607006511757417653632 * x ^ 21 + 2016025113849362441938083879936 * x ^ 23 + 636078679873396142493927738880 * x ^ 25 + 146095255466001809875432538880 * x ^ 27 + 23939754246347039235522368704 * x ^ 29 + 2707823398127729028415404160 * x ^ 31 + 201814548311160478428182976 * x ^ 33 + 9513452087696872901000000 * x ^ 35 + 301828511554000000000000 * x ^ 37 + 7229000000000000000000 * x ^ 39 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_e8 x (n + 2)) (fun n => B_e8 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        + Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_e8 x (n + 2)) (fun n => B_e8 x (n + 2)) (fun _ => 0) 16 16
        = 12705406593005284654841856 + 483622434006398761376923648 * x ^ 2 + 6479931570353503369194978048 * x ^ 4 + 80372633871844711529942159168 * x ^ 6 + 629696226693618892479273445120 * x ^ 8 + 2897662772924648043603860915072 * x ^ 10 + 8385419376648099547168233998720 * x ^ 12 + 16216562739398583746166597682368 * x ^ 14 + 21862691935050620046420794009984 * x ^ 16 + 21155669048694767471444321071168 * x ^ 18 + 14984969321593400143929946882112 * x ^ 20 + 7861773684481116958532539350720 * x ^ 22 + 3069329061693804662905314836480 * x ^ 24 + 889421133066589971544355866112 * x ^ 26 + 189278084797131615474349199872 * x ^ 28 + 28987009881215423827100811072 * x ^ 30 + 3093560614620872239469770112 * x ^ 32 + 220266711463446224230182976 * x ^ 34 + 10102651110804872901000000 * x ^ 36 + 316286511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity

noncomputable def A_p35 (x : ℝ) (N : ℕ) : ℝ := 1 * S x (N - 0) + S x 3 * S x (N - 3) + S x 5 * S x (N - 5) + ((S x 3 * S x 5) + 4) * S x (N - 8)

noncomputable def B_p35 (x : ℝ) (N : ℕ) : ℝ := 2 * S x (N - 3) + 2 * S x (N - 5) + (2 * (S x 3 + S x 5)) * S x (N - 8)

set_option maxHeartbeats 1000000 in
theorem cert_p35 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 17 ≤ n) (ho : n % 2 = 1) :
    wd 1 x * (A_p35 x (n + 2) ^ 2 + B_p35 x (n + 2) ^ 2) ≤ wn 1 x * F n x ^ 2 := by
  have s0 : S x 0 = 1 := by simp [S]
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have s17 : S x 17 = 8 * x ^ 1 + 84 * x ^ 3 + 252 * x ^ 5 + 330 * x ^ 7 + 220 * x ^ 9 + 78 * x ^ 11 + 14 * x ^ 13 + 1 * x ^ 15 := by rw [S_rec, s16, s15]; ring
  have s18 : S x 18 = 1 + 36 * x ^ 2 + 210 * x ^ 4 + 462 * x ^ 6 + 495 * x ^ 8 + 286 * x ^ 10 + 91 * x ^ 12 + 15 * x ^ 14 + 1 * x ^ 16 := by rw [S_rec, s17, s16]; ring
  have s19 : S x 19 = 9 * x ^ 1 + 120 * x ^ 3 + 462 * x ^ 5 + 792 * x ^ 7 + 715 * x ^ 9 + 364 * x ^ 11 + 105 * x ^ 13 + 16 * x ^ 15 + 1 * x ^ 17 := by rw [S_rec, s18, s17]; ring
  have rA : Rec x 16 (fun n => A_p35 x (n + 2)) := by
    unfold A_p35
    exact ((((Rec_SN x (m := 16) (k := 0) (by omega)).mul (1)).add ((Rec_SN x (m := 16) (k := 3) (by omega)).mul (S x 3))).add ((Rec_SN x (m := 16) (k := 5) (by omega)).mul (S x 5))).add ((Rec_SN x (m := 16) (k := 8) (by omega)).mul (((S x 3 * S x 5) + 4)))
  have rB : Rec x 16 (fun n => B_p35 x (n + 2)) := by
    unfold B_p35
    exact (((Rec_SN x (m := 16) (k := 3) (by omega)).mul (2)).add ((Rec_SN x (m := 16) (k := 5) (by omega)).mul (2))).add ((Rec_SN x (m := 16) (k := 8) (by omega)).mul ((2 * (S x 3 + S x 5))))
  have a17 : A_p35 x 19 = 32 * x ^ 1 + 281 * x ^ 3 + 878 * x ^ 5 + 1334 * x ^ 7 + 1095 * x ^ 9 + 507 * x ^ 11 + 132 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
    simp only [A_p35, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b17 : B_p35 x 19 = 4 + 128 * x ^ 2 + 522 * x ^ 4 + 754 * x ^ 6 + 510 * x ^ 8 + 176 * x ^ 10 + 30 * x ^ 12 + 2 * x ^ 14 := by
    simp only [B_p35, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have a16 : A_p35 x 18 = 5 + 97 * x ^ 2 + 423 * x ^ 4 + 803 * x ^ 6 + 776 * x ^ 8 + 406 * x ^ 10 + 116 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
    simp only [A_p35, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b16 : B_p35 x 18 = 32 * x ^ 1 + 244 * x ^ 3 + 474 * x ^ 5 + 384 * x ^ 7 + 150 * x ^ 9 + 28 * x ^ 11 + 2 * x ^ 13 := by
    simp only [B_p35, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
  obtain ⟨f17, f16⟩ := vals x
  have h := (cone_le (p := wn 1 x) (q := wd 1 x) hx (Rec_F x (by omega : 10 ≤ 16)) rA rB (Rec_zero x 16) ?_ ?_ ?_ n (by omega) (by omega)).1
  · simpa using h
  · have e : Dq (wn 1 x) (wd 1 x) (fun n => F n x) (fun n => A_p35 x (n + 2)) (fun n => B_p35 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        = 33283503230956176384 * x ^ 2 + 682112856060843300864 * x ^ 4 + 6271594495762260200960 * x ^ 6 + 25966526160540355848192 * x ^ 8 + 46526803573041804471616 * x ^ 10 + 34627795054813223932288 * x ^ 12 + 134123993015129423940992 * x ^ 14 + 721492290510364518450880 * x ^ 16 + 1769268247240394057564944 * x ^ 18 + 2486903822689665942186688 * x ^ 20 + 2250533931040202477805376 * x ^ 22 + 1385674770648351903543808 * x ^ 24 + 595611327000888298929696 * x ^ 26 + 180177263417880501512576 * x ^ 28 + 38200329087562727351488 * x ^ 30 + 5614821698074872662336 * x ^ 32 + 570209742109037596176 * x ^ 34 + 41500690245682600000 * x ^ 36 + 2306084956800000000 * x ^ 38 + 79424000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 1 x) (wd 1 x) (fun n => F n x) (fun n => A_p35 x (n + 2)) (fun n => B_p35 x (n + 2)) (fun _ => 0) (16 + 1) 16
        = 11338766051323594752 * x ^ 1 + 410863279051238567040 * x ^ 3 + 4352213195744554796928 * x ^ 5 + 21836935298636057402400 * x ^ 7 + 55698788936568812924576 * x ^ 9 + 72244352570034090724144 * x ^ 11 + 90266479784385382974560 * x ^ 13 + 331002241733577872275248 * x ^ 15 + 932392027803637425074640 * x ^ 17 + 1503769452009541980699040 * x ^ 19 + 1517352296352920605556032 * x ^ 21 + 1019188396352839312315136 * x ^ 23 + 470325406825264345954880 * x ^ 25 + 150852727079176287904880 * x ^ 27 + 33547372803872716881504 * x ^ 29 + 5117194847673200266160 * x ^ 31 + 532924101776954996176 * x ^ 33 + 39353453288882600000 * x ^ 35 + 2226660956800000000 * x ^ 37 + 79424000000000000 * x ^ 39 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 1 x) (wd 1 x) (fun n => F n x) (fun n => A_p35 x (n + 2)) (fun n => B_p35 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        + Dq (wn 1 x) (wd 1 x) (fun n => F n x) (fun n => A_p35 x (n + 2)) (fun n => B_p35 x (n + 2)) (fun _ => 0) 16 16
        = 2519725789183021056 + 179746208342576117248 * x ^ 2 + 2767193387523073701648 * x ^ 4 + 19260848828431522016768 * x ^ 6 + 68005406178069245929120 * x ^ 8 + 118716230489441452525472 * x ^ 10 + 112786950852708800652720 * x ^ 12 + 292337003820431776479968 * x ^ 14 + 1192583009861379086368784 * x ^ 16 + 2647032705741778977178768 * x ^ 18 + 3484841815511936019670512 * x ^ 20 + 2987438004780221232654720 * x ^ 22 + 1752776156340861294772480 * x ^ 24 + 720956923016512251904512 * x ^ 26 + 209504359756584715120272 * x ^ 28 + 42853285371252737821472 * x ^ 30 + 6112448548476545058512 * x ^ 32 + 607495382441120196176 * x ^ 34 + 43647927202482600000 * x ^ 36 + 2385508956800000000 * x ^ 38 + 79424000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity

noncomputable def A_p3 (x : ℝ) (N : ℕ) : ℝ := 1 * S x (N - 0) + S x 3 * S x (N - 3) + S x 4 * S x (N - 4) + (x * S x 6) * S x (N - 9) + 4 * S x (N - 10)

noncomputable def B_p3 (x : ℝ) (N : ℕ) : ℝ := 2 * S x (N - 3) + 2 * S x (N - 7) + (2 * x) * S x (N - 10) + (2 * S x 4) * S x (N - 7)

set_option maxHeartbeats 1000000 in
theorem cert_p3 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 17 ≤ n) (ho : n % 2 = 1) :
    wd 3 x * (A_p3 x (n + 2) ^ 2 + B_p3 x (n + 2) ^ 2) ≤ wn 3 x * F n x ^ 2 := by
  have s0 : S x 0 = 1 := by simp [S]
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have s17 : S x 17 = 8 * x ^ 1 + 84 * x ^ 3 + 252 * x ^ 5 + 330 * x ^ 7 + 220 * x ^ 9 + 78 * x ^ 11 + 14 * x ^ 13 + 1 * x ^ 15 := by rw [S_rec, s16, s15]; ring
  have s18 : S x 18 = 1 + 36 * x ^ 2 + 210 * x ^ 4 + 462 * x ^ 6 + 495 * x ^ 8 + 286 * x ^ 10 + 91 * x ^ 12 + 15 * x ^ 14 + 1 * x ^ 16 := by rw [S_rec, s17, s16]; ring
  have s19 : S x 19 = 9 * x ^ 1 + 120 * x ^ 3 + 462 * x ^ 5 + 792 * x ^ 7 + 715 * x ^ 9 + 364 * x ^ 11 + 105 * x ^ 13 + 16 * x ^ 15 + 1 * x ^ 17 := by rw [S_rec, s18, s17]; ring
  have rA : Rec x 16 (fun n => A_p3 x (n + 2)) := by
    unfold A_p3
    exact (((((Rec_SN x (m := 16) (k := 0) (by omega)).mul (1)).add ((Rec_SN x (m := 16) (k := 3) (by omega)).mul (S x 3))).add ((Rec_SN x (m := 16) (k := 4) (by omega)).mul (S x 4))).add ((Rec_SN x (m := 16) (k := 9) (by omega)).mul ((x * S x 6)))).add ((Rec_SN x (m := 16) (k := 10) (by omega)).mul (4))
  have rB : Rec x 16 (fun n => B_p3 x (n + 2)) := by
    unfold B_p3
    exact ((((Rec_SN x (m := 16) (k := 3) (by omega)).mul (2)).add ((Rec_SN x (m := 16) (k := 7) (by omega)).mul (2))).add ((Rec_SN x (m := 16) (k := 10) (by omega)).mul ((2 * x)))).add ((Rec_SN x (m := 16) (k := 7) (by omega)).mul ((2 * S x 4)))
  have a17 : A_p3 x 19 = 34 * x ^ 1 + 264 * x ^ 3 + 840 * x ^ 5 + 1314 * x ^ 7 + 1092 * x ^ 9 + 507 * x ^ 11 + 132 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
    simp only [A_p3, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b17 : B_p3 x 19 = 6 + 126 * x ^ 2 + 442 * x ^ 4 + 614 * x ^ 6 + 424 * x ^ 8 + 154 * x ^ 10 + 28 * x ^ 12 + 2 * x ^ 14 := by
    simp only [B_p3, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have a16 : A_p3 x 18 = 6 + 93 * x ^ 2 + 399 * x ^ 4 + 786 * x ^ 6 + 773 * x ^ 8 + 406 * x ^ 10 + 116 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
    simp only [A_p3, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b16 : B_p3 x 18 = 36 * x ^ 1 + 214 * x ^ 3 + 386 * x ^ 5 + 316 * x ^ 7 + 130 * x ^ 9 + 26 * x ^ 11 + 2 * x ^ 13 := by
    simp only [B_p3, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
  obtain ⟨f17, f16⟩ := vals x
  have h := (cone_le (p := wn 3 x) (q := wd 3 x) hx (Rec_F x (by omega : 10 ≤ 16)) rA rB (Rec_zero x 16) ?_ ?_ ?_ n (by omega) (by omega)).1
  · simpa using h
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_p3 x (n + 2)) (fun n => B_p3 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        = 114296461873633162596547584 * x ^ 2 + 1434968289529056487934936064 * x ^ 4 + 8319815119928494929154728960 * x ^ 6 + 72449571578046214829648033792 * x ^ 8 + 510237086409768017705994300416 * x ^ 10 + 2077652579911223847088030610688 * x ^ 12 + 5178214895236700037985096366592 * x ^ 14 + 8482724501780018898349493434880 * x ^ 16 + 9594695183488692703989816294144 * x ^ 18 + 7738085740675812060958137985088 * x ^ 20 + 4538627442806103061027078002176 * x ^ 22 + 1955236316283339733638587358208 * x ^ 24 + 619274647250713505209245802496 * x ^ 26 + 143025070911964366032946869376 * x ^ 28 + 23636810379729417531311589888 * x ^ 30 + 2706962130374300633942587136 * x ^ 32 + 205040629887303351329182976 * x ^ 34 + 9808051599250872901000000 * x ^ 36 + 309057511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_p3 x (n + 2)) (fun n => B_p3 x (n + 2)) (fun _ => 0) (16 + 1) 16
        = 57174329668523780946788352 * x ^ 1 + 1367748603600930838506839040 * x ^ 3 + 9022547418124507904016227328 * x ^ 5 + 42374899458976216824984422400 * x ^ 7 + 221015614975647398039292981376 * x ^ 9 + 939705359770500640675595913344 * x ^ 11 + 2633248731441690476850191482560 * x ^ 13 + 4840335139394336695615968331648 * x ^ 15 + 6050794738358181933875527176640 * x ^ 17 + 5312433423629591839081750271040 * x ^ 19 + 3349027466153463938669169653632 * x ^ 21 + 1534554778533379313180979879936 * x ^ 23 + 512509340323115309325975738880 * x ^ 25 + 123903268178451277233488538880 * x ^ 27 + 21294912438295225235522368704 * x ^ 29 + 2520093522127729028415404160 * x ^ 31 + 195814548311160478428182976 * x ^ 33 + 9513452087696872901000000 * x ^ 35 + 301828511554000000000000 * x ^ 37 + 7229000000000000000000 * x ^ 39 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_p3 x (n + 2)) (fun n => B_p3 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        + Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_p3 x (n + 2)) (fun n => B_p3 x (n + 2)) (fun _ => 0) 16 16
        = 12705406593005284654841856 + 706048245438191419520923648 * x ^ 2 + 6919855073521241912670978048 * x ^ 4 + 33623664084281385693958159168 * x ^ 6 + 175712155581751434594209445120 * x ^ 8 + 930105761306093757229036915072 * x ^ 10 + 3371328806781894608216461998720 * x ^ 12 + 7852582016377696465869933682368 * x ^ 14 + 12202172586942774174310870009984 * x ^ 16 + 13171802992760592507516669071168 * x ^ 18 + 10174008697210795949025918882112 * x ^ 20 + 5730444794898485803698211350720 * x ^ 22 + 2376233953380153677096194836480 * x ^ 24 + 726066583053311701092515866112 * x ^ 26 + 162147873645477454832405199872 * x ^ 28 + 25978708321163609827100811072 * x ^ 30 + 2893830738620872239469770112 * x ^ 32 + 214266711463446224230182976 * x ^ 34 + 10102651110804872901000000 * x ^ 36 + 316286511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity

noncomputable def A_p55 (x : ℝ) (N : ℕ) : ℝ := 1 * S x (N - 0) + S x 5 * S x (N - 5) + S x 5 * S x (N - 5) + ((S x 5 * S x 5) + 4) * S x (N - 10)

noncomputable def B_p55 (x : ℝ) (N : ℕ) : ℝ := 2 * S x (N - 5) + 2 * S x (N - 5) + (2 * (S x 5 + S x 5)) * S x (N - 10)

set_option maxHeartbeats 1000000 in
theorem cert_p55 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 17 ≤ n) (ho : n % 2 = 1) :
    wd 3 x * (A_p55 x (n + 2) ^ 2 + B_p55 x (n + 2) ^ 2) ≤ wn 3 x * F n x ^ 2 := by
  have s0 : S x 0 = 1 := by simp [S]
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have s17 : S x 17 = 8 * x ^ 1 + 84 * x ^ 3 + 252 * x ^ 5 + 330 * x ^ 7 + 220 * x ^ 9 + 78 * x ^ 11 + 14 * x ^ 13 + 1 * x ^ 15 := by rw [S_rec, s16, s15]; ring
  have s18 : S x 18 = 1 + 36 * x ^ 2 + 210 * x ^ 4 + 462 * x ^ 6 + 495 * x ^ 8 + 286 * x ^ 10 + 91 * x ^ 12 + 15 * x ^ 14 + 1 * x ^ 16 := by rw [S_rec, s17, s16]; ring
  have s19 : S x 19 = 9 * x ^ 1 + 120 * x ^ 3 + 462 * x ^ 5 + 792 * x ^ 7 + 715 * x ^ 9 + 364 * x ^ 11 + 105 * x ^ 13 + 16 * x ^ 15 + 1 * x ^ 17 := by rw [S_rec, s18, s17]; ring
  have rA : Rec x 16 (fun n => A_p55 x (n + 2)) := by
    unfold A_p55
    exact ((((Rec_SN x (m := 16) (k := 0) (by omega)).mul (1)).add ((Rec_SN x (m := 16) (k := 5) (by omega)).mul (S x 5))).add ((Rec_SN x (m := 16) (k := 5) (by omega)).mul (S x 5))).add ((Rec_SN x (m := 16) (k := 10) (by omega)).mul (((S x 5 * S x 5) + 4)))
  have rB : Rec x 16 (fun n => B_p55 x (n + 2)) := by
    unfold B_p55
    exact (((Rec_SN x (m := 16) (k := 5) (by omega)).mul (2)).add ((Rec_SN x (m := 16) (k := 5) (by omega)).mul (2))).add ((Rec_SN x (m := 16) (k := 10) (by omega)).mul ((2 * (S x 5 + S x 5))))
  have a17 : A_p55 x 19 = 29 * x ^ 1 + 262 * x ^ 3 + 864 * x ^ 5 + 1340 * x ^ 7 + 1101 * x ^ 9 + 508 * x ^ 11 + 132 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
    simp only [A_p55, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b17 : B_p55 x 19 = 4 + 116 * x ^ 2 + 376 * x ^ 4 + 424 * x ^ 6 + 212 * x ^ 8 + 48 * x ^ 10 + 4 * x ^ 12 := by
    simp only [B_p55, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have a16 : A_p55 x 18 = 5 + 88 * x ^ 2 + 410 * x ^ 4 + 805 * x ^ 6 + 781 * x ^ 8 + 407 * x ^ 10 + 116 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
    simp only [A_p55, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b16 : B_p55 x 18 = 32 * x ^ 1 + 192 * x ^ 3 + 288 * x ^ 5 + 172 * x ^ 7 + 44 * x ^ 9 + 4 * x ^ 11 := by
    simp only [B_p55, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
  obtain ⟨f17, f16⟩ := vals x
  have h := (cone_le (p := wn 3 x) (q := wd 3 x) hx (Rec_F x (by omega : 10 ≤ 16)) rA rB (Rec_zero x 16) ?_ ?_ ?_ n (by omega) (by omega)).1
  · simpa using h
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_p55 x (n + 2)) (fun n => B_p55 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        = 193734251670701969076547584 * x ^ 2 + 5235157607746679339210936064 * x ^ 4 + 48444463282543532030082728960 * x ^ 6 + 307883673322054881274560033792 * x ^ 8 + 1437157951484358403980538300416 * x ^ 10 + 4627306060756286603805590610688 * x ^ 12 + 10124674494020162604134744366592 * x ^ 14 + 15328086776120483701342053434880 * x ^ 16 + 16453731193600992772859688294144 * x ^ 18 + 12782652385544569871058797985088 * x ^ 20 + 7286710949275828966891014002176 * x ^ 22 + 3067236651825069931280351358208 * x ^ 24 + 951880169589854073810301802496 * x ^ 26 + 215478350714800801571738869376 * x ^ 28 + 34797694716543326411959589888 * x ^ 30 + 3857963665058238633942587136 * x ^ 32 + 276283921887303351329182976 * x ^ 34 + 11808051599250872901000000 * x ^ 36 + 309057511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_p55 x (n + 2)) (fun n => B_p55 x (n + 2)) (fun _ => 0) (16 + 1) 16
        = 57174329668523780946788352 * x ^ 1 + 1951616358609386566134839040 * x ^ 3 + 19542565544828002184592227328 * x ^ 5 + 122993217541237957560456422400 * x ^ 7 + 598523734719539353266232981376 * x ^ 9 + 2135374413949579708902059913344 * x ^ 11 + 5256924927338649894160491482560 * x ^ 13 + 8879746436074539254078332331648 * x ^ 15 + 10485465209263769865754523176640 * x ^ 17 + 8839508429096845067152594271040 * x ^ 19 + 5404490091902227934728565653632 * x ^ 21 + 2416436532879147400896031879936 * x ^ 23 + 790141749947627570149535738880 * x ^ 25 + 187169450253841679891632538880 * x ^ 27 + 31437281824425196116170368704 * x ^ 29 + 3603851764811667028415404160 * x ^ 31 + 265057840311160478428182976 * x ^ 33 + 11513452087696872901000000 * x ^ 35 + 301828511554000000000000 * x ^ 37 + 7229000000000000000000 * x ^ 39 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_p55 x (n + 2)) (fun n => B_p55 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        + Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_p55 x (n + 2)) (fun n => B_p55 x (n + 2)) (fun _ => 0) 16 16
        = 12705406593005284654841856 + 829176819623648069564923648 * x ^ 2 + 12863967619346071448538978048 * x ^ 4 + 98368966456295939041898159168 * x ^ 6 + 554894674469995549398993445120 * x ^ 8 + 2390017097337758389979112915072 * x ^ 10 + 7258383897748008674653573998720 * x ^ 12 + 15110722586741999767781345682368 * x ^ 14 + 21848621056678505309348118009984 * x ^ 16 + 22453831417687301386937093071168 * x ^ 18 + 16735826940465716372156394882112 * x ^ 20 + 9171125560443173619366687350720 * x ^ 22 + 3718351870117845984664670836480 * x ^ 24 + 1113645218107080577471067866112 * x ^ 26 + 243788251175759923251845199872 * x ^ 28 + 38158107608661456707748811072 * x ^ 30 + 4112075565304810239469770112 * x ^ 32 + 287510003463446224230182976 * x ^ 34 + 12102651110804872901000000 * x ^ 36 + 316286511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity

noncomputable def A_p5 (x : ℝ) (N : ℕ) : ℝ := 1 * S x (N - 0) + S x 5 * S x (N - 5) + S x 4 * S x (N - 4) + (S x 5 * S x 4) * S x (N - 9) + 4 * S x (N - 12)

noncomputable def B_p5 (x : ℝ) (N : ℕ) : ℝ := 2 * S x (N - 5) + 2 * S x (N - 7) + (2 * S x 5) * S x (N - 12) + (2 * S x 4) * S x (N - 9)

set_option maxHeartbeats 1000000 in
theorem cert_p5 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 17 ≤ n) (ho : n % 2 = 1) :
    wd 3 x * (A_p5 x (n + 2) ^ 2 + B_p5 x (n + 2) ^ 2) ≤ wn 3 x * F n x ^ 2 := by
  have s0 : S x 0 = 1 := by simp [S]
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have s17 : S x 17 = 8 * x ^ 1 + 84 * x ^ 3 + 252 * x ^ 5 + 330 * x ^ 7 + 220 * x ^ 9 + 78 * x ^ 11 + 14 * x ^ 13 + 1 * x ^ 15 := by rw [S_rec, s16, s15]; ring
  have s18 : S x 18 = 1 + 36 * x ^ 2 + 210 * x ^ 4 + 462 * x ^ 6 + 495 * x ^ 8 + 286 * x ^ 10 + 91 * x ^ 12 + 15 * x ^ 14 + 1 * x ^ 16 := by rw [S_rec, s17, s16]; ring
  have s19 : S x 19 = 9 * x ^ 1 + 120 * x ^ 3 + 462 * x ^ 5 + 792 * x ^ 7 + 715 * x ^ 9 + 364 * x ^ 11 + 105 * x ^ 13 + 16 * x ^ 15 + 1 * x ^ 17 := by rw [S_rec, s18, s17]; ring
  have rA : Rec x 16 (fun n => A_p5 x (n + 2)) := by
    unfold A_p5
    exact (((((Rec_SN x (m := 16) (k := 0) (by omega)).mul (1)).add ((Rec_SN x (m := 16) (k := 5) (by omega)).mul (S x 5))).add ((Rec_SN x (m := 16) (k := 4) (by omega)).mul (S x 4))).add ((Rec_SN x (m := 16) (k := 9) (by omega)).mul ((S x 5 * S x 4)))).add ((Rec_SN x (m := 16) (k := 12) (by omega)).mul (4))
  have rB : Rec x 16 (fun n => B_p5 x (n + 2)) := by
    unfold B_p5
    exact ((((Rec_SN x (m := 16) (k := 5) (by omega)).mul (2)).add ((Rec_SN x (m := 16) (k := 7) (by omega)).mul (2))).add ((Rec_SN x (m := 16) (k := 12) (by omega)).mul ((2 * S x 5)))).add ((Rec_SN x (m := 16) (k := 9) (by omega)).mul ((2 * S x 4)))
  have a17 : A_p5 x 19 = 32 * x ^ 1 + 265 * x ^ 3 + 870 * x ^ 5 + 1345 * x ^ 7 + 1102 * x ^ 9 + 508 * x ^ 11 + 132 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
    simp only [A_p5, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b17 : B_p5 x 19 = 6 + 106 * x ^ 2 + 282 * x ^ 4 + 280 * x ^ 6 + 126 * x ^ 8 + 26 * x ^ 10 + 2 * x ^ 12 := by
    simp only [B_p5, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have a16 : A_p5 x 18 = 6 + 90 * x ^ 2 + 413 * x ^ 4 + 809 * x ^ 6 + 782 * x ^ 8 + 407 * x ^ 10 + 116 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
    simp only [A_p5, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b16 : B_p5 x 18 = 34 * x ^ 1 + 152 * x ^ 3 + 196 * x ^ 5 + 104 * x ^ 7 + 24 * x ^ 9 + 2 * x ^ 11 := by
    simp only [B_p5, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
  obtain ⟨f17, f16⟩ := vals x
  have h := (cone_le (p := wn 3 x) (q := wd 3 x) hx (Rec_F x (by omega : 10 ≤ 16)) rA rB (Rec_zero x 16) ?_ ?_ ?_ n (by omega) (by omega)).1
  · simpa using h
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_p5 x (n + 2)) (fun n => B_p5 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        = 114296461873633162596547584 * x ^ 2 + 2912511179754536288462936064 * x ^ 4 + 42583492950514144256002728960 * x ^ 6 + 386044393765622696501804033792 * x ^ 8 + 2005328645824372231100218300416 * x ^ 10 + 6347871885663212169774982610688 * x ^ 12 + 13126892722081922897865640366592 * x ^ 14 + 18676729358352329295796993434880 * x ^ 16 + 18951223142145401601891992294144 * x ^ 18 + 14043906122441424340396281985088 * x ^ 20 + 7709043291566072747255902002176 * x ^ 22 + 3152893625796451603783327358208 * x ^ 24 + 958551742731012512839285802496 * x ^ 26 + 214176914106194148691090869376 * x ^ 28 + 34373612685859388411959589888 * x ^ 30 + 3810720373058238633942587136 * x ^ 32 + 274283921887303351329182976 * x ^ 34 + 11808051599250872901000000 * x ^ 36 + 309057511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_p5 x (n + 2)) (fun n => B_p5 x (n + 2)) (fun _ => 0) (16 + 1) 16
        = 57174329668523780946788352 * x ^ 1 + 1463073951357413406282839040 * x ^ 3 + 15573485612300199615936227328 * x ^ 5 + 136873827174595049761896422400 * x ^ 7 + 808326027499677364574816981376 * x ^ 9 + 2956174226888486135948167913344 * x ^ 11 + 6947054395997248492408171482560 * x ^ 13 + 11015656284199559451535156331648 * x ^ 15 + 12248515427043940563497555176640 * x ^ 17 + 9810793921888001130657150271040 * x ^ 19 + 5756820481026865053051685653632 * x ^ 21 + 2494363064557577018608727879936 * x ^ 23 + 797474812096024786059167738880 * x ^ 25 + 186207609091918965010984538880 * x ^ 27 + 31056443085741258116170368704 * x ^ 29 + 3558608472811667028415404160 * x ^ 31 + 263057840311160478428182976 * x ^ 33 + 11513452087696872901000000 * x ^ 35 + 301828511554000000000000 * x ^ 37 + 7229000000000000000000 * x ^ 39 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_p5 x (n + 2)) (fun n => B_p5 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        + Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_p5 x (n + 2)) (fun n => B_p5 x (n + 2)) (fun _ => 0) 16 16
        = 12705406593005284654841856 + 706048245438191419520923648 * x ^ 2 + 9096450513960927210222978048 * x ^ 4 + 91565309171224389107578159168 * x ^ 6 + 699017664589158218934661445120 * x ^ 8 + 3321673511047205822154156915072 * x ^ 10 + 9887631215468270220099973998720 * x ^ 12 + 19433113635054816461311745682368 * x ^ 14 + 26414180072618804337286682009984 * x ^ 16 + 25687056734804251673698993071168 * x ^ 18 + 18287284962483611216326806882112 * x ^ 20 + 9663483477545024061773343350720 * x ^ 22 + 3811740286382179711957926836480 * x ^ 24 + 1119655302241000239619403866112 * x ^ 26 + 242147219120469332371197199872 * x ^ 28 + 37690782285977518707748811072 * x ^ 30 + 4062832273304810239469770112 * x ^ 32 + 285510003463446224230182976 * x ^ 34 + 12102651110804872901000000 * x ^ 36 + 316286511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity

noncomputable def A_p7 (x : ℝ) (N : ℕ) : ℝ := 1 * S x (N - 0) + S x 4 * S x (N - 4) + S x 4 * S x (N - 4) + (S x 4 * S x 4) * S x (N - 8) + 4 * S x (N - 14)

noncomputable def B_p7 (x : ℝ) (N : ℕ) : ℝ := 4 * S x (N - 7) + (4 * S x 4) * S x (N - 11)

set_option maxHeartbeats 1000000 in
theorem cert_p7 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 17 ≤ n) (ho : n % 2 = 1) :
    wd 3 x * (A_p7 x (n + 2) ^ 2 + B_p7 x (n + 2) ^ 2) ≤ wn 3 x * F n x ^ 2 := by
  have s0 : S x 0 = 1 := by simp [S]
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have s17 : S x 17 = 8 * x ^ 1 + 84 * x ^ 3 + 252 * x ^ 5 + 330 * x ^ 7 + 220 * x ^ 9 + 78 * x ^ 11 + 14 * x ^ 13 + 1 * x ^ 15 := by rw [S_rec, s16, s15]; ring
  have s18 : S x 18 = 1 + 36 * x ^ 2 + 210 * x ^ 4 + 462 * x ^ 6 + 495 * x ^ 8 + 286 * x ^ 10 + 91 * x ^ 12 + 15 * x ^ 14 + 1 * x ^ 16 := by rw [S_rec, s17, s16]; ring
  have s19 : S x 19 = 9 * x ^ 1 + 120 * x ^ 3 + 462 * x ^ 5 + 792 * x ^ 7 + 715 * x ^ 9 + 364 * x ^ 11 + 105 * x ^ 13 + 16 * x ^ 15 + 1 * x ^ 17 := by rw [S_rec, s18, s17]; ring
  have rA : Rec x 16 (fun n => A_p7 x (n + 2)) := by
    unfold A_p7
    exact (((((Rec_SN x (m := 16) (k := 0) (by omega)).mul (1)).add ((Rec_SN x (m := 16) (k := 4) (by omega)).mul (S x 4))).add ((Rec_SN x (m := 16) (k := 4) (by omega)).mul (S x 4))).add ((Rec_SN x (m := 16) (k := 8) (by omega)).mul ((S x 4 * S x 4)))).add ((Rec_SN x (m := 16) (k := 14) (by omega)).mul (4))
  have rB : Rec x 16 (fun n => B_p7 x (n + 2)) := by
    unfold B_p7
    exact ((Rec_SN x (m := 16) (k := 7) (by omega)).mul (4)).add ((Rec_SN x (m := 16) (k := 11) (by omega)).mul ((4 * S x 4)))
  have a17 : A_p7 x 19 = 36 * x ^ 1 + 280 * x ^ 3 + 892 * x ^ 5 + 1354 * x ^ 7 + 1103 * x ^ 9 + 508 * x ^ 11 + 132 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
    simp only [A_p7, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b17 : B_p7 x 19 = 8 + 88 * x ^ 2 + 184 * x ^ 4 + 136 * x ^ 6 + 40 * x ^ 8 + 4 * x ^ 10 := by
    simp only [B_p7, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have a16 : A_p7 x 18 = 8 + 96 * x ^ 2 + 428 * x ^ 4 + 817 * x ^ 6 + 783 * x ^ 8 + 407 * x ^ 10 + 116 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
    simp only [A_p7, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring

  have b16 : B_p7 x 18 = 32 * x ^ 1 + 108 * x ^ 3 + 104 * x ^ 5 + 36 * x ^ 7 + 4 * x ^ 9 := by
    simp only [B_p7, Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
  obtain ⟨f17, f16⟩ := vals x
  have h := (cone_le (p := wn 3 x) (q := wd 3 x) hx (Rec_F x (by omega : 10 ≤ 16)) rA rB (Rec_zero x 16) ?_ ?_ ?_ n (by omega) (by omega)).1
  · simpa using h
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_p7 x (n + 2)) (fun n => B_p7 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        = 3083556157736833524547584 * x ^ 2 + 970735334319200636270936064 * x ^ 4 + 40624512365563510573170728960 * x ^ 6 + 438839491401055073946064033792 * x ^ 8 + 2273535871944764574352282300416 * x ^ 10 + 6933890274703135005033982610688 * x ^ 12 + 13782649464808549720909480366592 * x ^ 14 + 18962829213812500363386581434880 * x ^ 16 + 18758574584826589421811816294144 * x ^ 18 + 13663765858881187516721909985088 * x ^ 20 + 7427331710328614697267702002176 * x ^ 22 + 3027125815414803537292255358208 * x ^ 24 + 921746366351960208823085802496 * x ^ 26 + 207049089572115991810442869376 * x ^ 28 + 33491584319175450411959589888 * x ^ 30 + 3747477081058238633942587136 * x ^ 32 + 272283921887303351329182976 * x ^ 34 + 11808051599250872901000000 * x ^ 36 + 309057511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_p7 x (n + 2)) (fun n => B_p7 x (n + 2)) (fun _ => 0) (16 + 1) 16
        = 57174329668523780946788352 * x ^ 1 + 875234306859104238330839040 * x ^ 3 + 12326439776645945889576227328 * x ^ 5 + 145376560230572129060432422400 * x ^ 7 + 909887048736425793873484981376 * x ^ 9 + 3258494993625298448428763913344 * x ^ 11 + 7373943502069838973902687482560 * x ^ 13 + 11281123509934898581155412331648 * x ^ 15 + 12192565239552250111331127176640 * x ^ 17 + 9574523925846818943740762271040 * x ^ 19 + 5552943901213766113925397653632 * x ^ 21 + 2394753717232244632372559879936 * x ^ 23 + 766321419977682762923615738880 * x ^ 25 + 179845326340524746130336538880 * x ^ 27 + 30233658011057320116170368704 * x ^ 29 + 3497365180811667028415404160 * x ^ 31 + 261057840311160478428182976 * x ^ 33 + 11513452087696872901000000 * x ^ 35 + 301828511554000000000000 * x ^ 37 + 7229000000000000000000 * x ^ 39 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity
  · have e : Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_p7 x (n + 2)) (fun n => B_p7 x (n + 2)) (fun _ => 0) (16 + 1) (16 + 1)
        + Dq (wn 3 x) (wd 3 x) (fun n => F n x) (fun n => A_p7 x (n + 2)) (fun n => B_p7 x (n + 2)) (fun _ => 0) 16 16
        = 12705406593005284654841856 + 483622434006398761376923648 * x ^ 2 + 5546537540237944893054978048 * x ^ 4 + 87355965723254830599530159168 * x ^ 6 + 781865830944716679898409445120 * x ^ 8 + 3730734523419756352628960915072 * x ^ 10 + 10732291531261923623119029998720 * x ^ 12 + 20303526974462719854880609682368 * x ^ 14 + 26716060778013710400643982009984 * x ^ 16 + 25356728819041607920705069071168 * x ^ 18 + 17763166323174319755894450882112 * x ^ 20 + 9303931894883206900923231350720 * x ^ 22 + 3659814012944215965211950836480 * x ^ 24 + 1077197941601237654722555866112 * x ^ 26 + 234253852803707237490549199872 * x ^ 28 + 36749510627293580707748811072 * x ^ 30 + 3997588981304810239469770112 * x ^ 32 + 283510003463446224230182976 * x ^ 34 + 12102651110804872901000000 * x ^ 36 + 316286511554000000000000 * x ^ 38 + 7229000000000000000000 * x ^ 40 := by
      simp only [Dq, Nat.reduceAdd, a17, b17, f17, a16, b16, f16, wn, wd]; ring
    rw [e]; positivity

end Bic.BicOdd

end

section

namespace Bic.BicOdd
open Bic

theorem mono {x : ℝ} (hx : 0 < x) (m n : ℕ) (h : m ≤ n) (hp : (n - m) % 2 = 0) : S x m ≤ S x n := by
  have key : ∀ k, S x m ≤ S x (m + 2 * k) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      refine le_trans ih ?_
      rw [show m + 2 * (k + 1) = (m + 2 * k) + 2 by ring, S_rec]
      have := mul_nonneg hx.le (S_nn hx (m + 2 * k + 1))
      linarith
  have := key ((n - m) / 2)
  rwa [show m + 2 * ((n - m) / 2) = n by omega] at this

/-- even minimum is the largest product -/
theorem qe {x : ℝ} (hx : 0 < x) (c d : ℕ) : ∀ j,
    S x (c + 2 * j + 2) * S x (d + 2 * j + 2) ≤ S x (2 * j + 2) * S x (c + d + 2 * j + 2)
  | 0 => by
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    rw [S_two, one_mul, S_add]
    have := mul_nonneg (S_nn hx (c + 1)) (S_nn hx (d + 1))
    linarith
  | (j + 1) => by
    have ih := qe hx c d j
    have h1 := S_add x (c + 2 * j + 2) (d + 2 * j + 2)
    have h2 := S_add x (c + 2 * j + 1) (d + 2 * j + 1)
    have h3 := S_add x (2 * j + 2) (c + d + 2 * j + 2)
    have h4 := S_add x (2 * j + 1) (c + d + 2 * j + 1)
    ring_nf at ih h1 h2 h3 h4 ⊢
    linarith

/-- odd minimum is the smallest product -/
theorem qo {x : ℝ} (hx : 0 < x) (c d : ℕ) : ∀ j,
    S x (2 * j + 3) * S x (c + d + 2 * j + 3) ≤ S x (c + 2 * j + 3) * S x (d + 2 * j + 3)
  | 0 => by
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    have h1 := S_add x (c + 1) (d + 1)
    have h2 := S_add x c d
    have h3 := S_rec x (c + d + 2)
    have h4 : S x (c + d + 2) ≥ S x (c + 2) * S x (d + 2) := by
      have := mul_nonneg (S_nn hx (c + 1)) (S_nn hx (d + 1))
      linarith
    rw [S_three]
    ring_nf at h1 h3 h4 ⊢
    linarith
  | (j + 1) => by
    have ih := qo hx c d j
    have h1 := S_add x (c + 2 * j + 3) (d + 2 * j + 3)
    have h2 := S_add x (c + 2 * j + 2) (d + 2 * j + 2)
    have h3 := S_add x (2 * j + 3) (c + d + 2 * j + 3)
    have h4 := S_add x (2 * j + 2) (c + d + 2 * j + 2)
    ring_nf at ih h1 h2 h3 h4 ⊢
    linarith

theorem q4 {x : ℝ} (hx : 0 < x) (a b m : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hm : m + 4 = a + b) :
    S x a * S x b ≤ S x 4 * S x m := by
  have key : ∀ a b m : ℕ, 3 ≤ a → a ≤ b → m + 4 = a + b → S x a * S x b ≤ S x 4 * S x m := by
    intro a b m ha hab hm
    by_cases h : 4 ≤ a
    · have := qe hx (a - 4) (b - 4) 1
      rwa [show a - 4 + 2 * 1 + 2 = a by omega, show b - 4 + 2 * 1 + 2 = b by omega,
        show a - 4 + (b - 4) + 2 * 1 + 2 = m by omega] at this
    · obtain rfl : a = 3 := by omega
      by_cases h4 : 4 ≤ b
      · have := qo hx 1 (b - 4) 0
        rw [show 1 + (b - 4) + 2 * 0 + 3 = b by omega, show 1 + 2 * 0 + 3 = 4 by omega,
          show b - 4 + 2 * 0 + 3 = m by omega, show 2 * 0 + 3 = 3 by omega] at this
        exact this
      · obtain rfl : b = 3 := by omega
        obtain rfl : m = 2 := by omega
        have e : S x 4 = x * x + 1 := by rw [S_rec, S_three, S_two]
        rw [e, S_two, S_three]
        linarith
  rcases Nat.le_total a b with h | h
  · exact key a b m ha h hm
  · rw [mul_comm]
    exact key b a m hb h (by omega)

theorem q6 {x : ℝ} (hx : 0 < x) (a b m : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (ha4 : a ≠ 4) (hb4 : b ≠ 4)
    (hm : m + 6 = a + b) (h12 : 12 ≤ a + b) : S x a * S x b ≤ S x 6 * S x m := by
  have key : ∀ a b m : ℕ, 3 ≤ a → a ≤ b → a ≠ 4 → m + 6 = a + b → 12 ≤ a + b → S x a * S x b ≤ S x 6 * S x m := by
    intro a b m ha hab ha4 hm h12
    by_cases h : 6 ≤ a
    · have := qe hx (a - 6) (b - 6) 2
      rwa [show a - 6 + 2 * 2 + 2 = a by omega, show b - 6 + 2 * 2 + 2 = b by omega,
        show a - 6 + (b - 6) + 2 * 2 + 2 = m by omega] at this
    · have h35 : a = 3 ∨ a = 5 := by omega
      rcases h35 with rfl | rfl
      · have := qo hx 3 (b - 6) 0
        rw [show 3 + (b - 6) + 2 * 0 + 3 = b by omega, show 3 + 2 * 0 + 3 = 6 by omega,
          show b - 6 + 2 * 0 + 3 = m by omega, show 2 * 0 + 3 = 3 by omega] at this
        exact this
      · have := qo hx 1 (b - 6) 1
        rw [show 1 + (b - 6) + 2 * 1 + 3 = b by omega, show 1 + 2 * 1 + 3 = 6 by omega,
          show b - 6 + 2 * 1 + 3 = m by omega, show 2 * 1 + 3 = 5 by omega] at this
        exact this
  rcases Nat.le_total a b with h | h
  · exact key a b m ha h ha4 hm h12
  · rw [mul_comm]
    exact key b a m hb h hb4 (by omega) (by omega)

/-- `q4` allowing the second factor to vanish -/
theorem q4z {x : ℝ} (hx : 0 < x) (a b m : ℕ) (ha : 3 ≤ a) (hb : b = 1 ∨ 3 ≤ b) (hm : b = 1 ∨ m + 4 = a + b) :
    S x a * S x b ≤ S x 4 * S x m := by
  rcases Nat.lt_or_ge b 3 with h | h
  · obtain rfl : b = 1 := by omega
    have e : S x 1 = 0 := by simp [S]
    rw [e, mul_zero]
    exact mul_nonneg (S_nn hx 4) (S_nn hx m)
  · exact q4 hx a b m ha h (by omega)

theorem zpe {x : ℝ} (hx : 0 < x) (r : ℕ) (hr : r % 2 = 0) : zp x r ≤ S x r + 2 ∧ 0 ≤ zp x r ∧ g2 r = 0 := by
  have := S_nn hx r
  have hg : g2 r = 0 := by
    unfold g2
    rw [if_neg (by omega)]
  refine ⟨?_, ?_, hg⟩
  · unfold zp f2
    split <;> linarith
  · unfold zp f2
    split <;> linarith

theorem zpo (x : ℝ) (r : ℕ) (hr : r % 2 = 1) : zp x r = S x r ∧ g2 r = 2 := by
  constructor
  · unfold zp f2
    rw [if_neg (by omega), add_zero]
  · unfold g2
    rw [if_pos hr]

theorem E {x : ℝ} (hx : 0 < x) (s m k : ℕ) (hs : 4 ≤ s) (he : s % 2 = 0) (hm : 4 ≤ m) (hk : k + 6 = s + m) :
    zp x s * S x m ≤ (S x 6 + 2) * S x k := by
  have hz := (zpe hx s he).1
  have e4 : zp x 4 = S x 4 := by simp [zp, f2]
  have e6 : zp x 6 = S x 6 + 2 := by simp [zp, f2]
  have h4 : ∀ m k : ℕ, 4 ≤ m → k + 2 = m → S x 4 * S x m + (x * x + 2) * S x (m - 4) ≤ (S x 6 + 2) * S x k := by
    intro m k hm hk
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 4 := ⟨m - 4, by omega⟩
    obtain rfl : k = j + 2 := by omega
    rw [show j + 4 - 4 = j by omega]
    have a4 : S x 4 = x * x + 1 := by rw [S_rec, S_three, S_two]
    have a5 : S x 5 = x * (x * x + 1) + x := by rw [S_rec, a4, S_three]
    have a6 : S x 6 = x * (x * (x * x + 1) + x) + (x * x + 1) := by rw [S_rec, a5, a4]
    have d : (S x 6 + 2) * S x (j + 2) - S x 4 * S x (j + 4) = x * S x (j + 1) + (x * x + 2) * S x j := by
      rw [show j + 4 = (j + 2) + 2 by ring, S_rec x (j + 2), show j + 2 + 1 = (j + 1) + 2 by ring, S_rec x (j + 1),
        show j + 1 + 1 = j + 2 by ring, S_rec x j, a6, a4]
      ring
    have p1 := mul_nonneg hx.le (S_nn hx (j + 1))
    linarith
  rcases (by omega : s = 4 ∨ s = 6 ∨ 8 ≤ s) with rfl | rfl | h8
  · rw [e4]
    have a := h4 m k hm (by omega)
    have p : 0 ≤ (x * x + 2) * S x (m - 4) := mul_nonneg (by positivity) (S_nn hx _)
    linarith
  · rw [e6]
    obtain rfl : k = m := by omega
    exact le_rfl
  · have h1 : zp x s * S x m ≤ (S x s + 2) * S x m := mul_le_mul_of_nonneg_right hz (S_nn hx m)
    refine le_trans h1 ?_
    by_cases hm4 : m = 4
    · subst hm4
      obtain rfl : s = k + 2 := by omega
      have a := h4 (k + 2) k (by omega) rfl
      have b : S x 4 ≤ S x (k + 2 - 4) := mono hx _ _ (by omega) (by omega)
      have c : 2 * S x 4 ≤ (x * x + 2) * S x (k + 2 - 4) :=
        mul_le_mul (by nlinarith) b (S_nn hx 4) (by positivity)
      nlinarith
    · have a := q6 hx s m k (by omega) (by omega) (by omega) hm4 (by omega) (by omega)
      have b : S x m ≤ S x k := mono hx m k (by omega) (by omega)
      nlinarith

theorem twA_symm (r s n : ℕ) (x : ℝ) : twA r s n x = twA s r n x := by
  unfold twA
  rw [show n + 2 - r - s = n + 2 - s - r by omega]
  ring

theorem twB_symm (r s n : ℕ) (x : ℝ) : twB r s n x = twB s r n x := by
  unfold twB
  rw [show n + 2 - r - s = n + 2 - s - r by omega]
  ring

/-- what has to be shown for one member of the class -/
def Goal (n r s : ℕ) : Prop :=
  ∃ k : Fin 4, ∀ x : ℝ, 0 < x → wd k x * (twA r s n x ^ 2 + twB r s n x ^ 2) ≤ wn k x * F n x ^ 2

theorem finish (n r s : ℕ) (k : Fin 4) (A B : ℝ → ℕ → ℝ)
    (cert : ∀ x : ℝ, 0 < x → wd k x * (A x (n + 2) ^ 2 + B x (n + 2) ^ 2) ≤ wn k x * F n x ^ 2)
    (dom : ∀ x : ℝ, 0 < x → (0 ≤ twA r s n x ∧ twA r s n x ≤ A x (n + 2)) ∧ (0 ≤ twB r s n x ∧ twB r s n x ≤ B x (n + 2))) :
    Goal n r s := by
  refine ⟨k, fun x hx => le_trans ?_ (cert x hx)⟩
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := dom x hx
  have hw : 0 ≤ wd k x := by
    fin_cases k <;> simp only [wd] <;> positivity
  exact mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ a0 a1 2) (pow_le_pow_left₀ b0 b1 2)) hw

theorem tw_nn {x : ℝ} (hx : 0 < x) (r s n : ℕ) : 0 ≤ twA r s n x ∧ 0 ≤ twB r s n x := by
  have z : ∀ r, 0 ≤ zp x r := by
    intro r
    have := S_nn hx r
    unfold zp f2
    split <;> linarith
  have g : ∀ r, 0 ≤ g2 r := by
    intro r
    unfold g2
    split <;> norm_num
  have := z r
  have := z s
  have := g r
  have := g s
  have := S_nn hx (n + 2)
  have := S_nn hx (n + 2 - r)
  have := S_nn hx (n + 2 - s)
  have := S_nn hx (n + 2 - r - s)
  unfold twA twB
  constructor <;> positivity

theorem mixed (n r s : ℕ) (hn : 17 ≤ n) (ho : n % 2 = 1) (hr : 3 ≤ r) (hs : 3 ≤ s) (hrs : r + s ≤ n + 1)
    (hro : r % 2 = 1) (hse : s % 2 = 0) : Goal n r s := by
  have hs4 : 4 ≤ s := by omega
  obtain ⟨N, hN⟩ : ∃ N, N = n + 2 := ⟨_, rfl⟩
  have tA : ∀ x : ℝ, twA r s n x = S x N + S x r * S x (N - r) + zp x s * S x (N - s) + S x r * (zp x s * S x (N - r - s)) := by
    intro x
    unfold twA
    rw [(zpo x r hro).1, (zpo x r hro).2, show g2 s = 0 by unfold g2; rw [if_neg (by omega)], ← hN]
    ring
  have tB : ∀ x : ℝ, twB r s n x = 2 * S x (N - r) + 2 * (zp x s * S x (N - r - s)) := by
    intro x
    unfold twB
    rw [(zpo x r hro).2, show g2 s = 0 by unfold g2; rw [if_neg (by omega)], ← hN]
    ring
  have fin : ∀ (k : Fin 4) (A B : ℝ → ℕ → ℝ),
      (∀ x : ℝ, 0 < x → wd k x * (A x (n + 2) ^ 2 + B x (n + 2) ^ 2) ≤ wn k x * F n x ^ 2) →
      (∀ x : ℝ, 0 < x → S x N + S x r * S x (N - r) + zp x s * S x (N - s) + S x r * (zp x s * S x (N - r - s)) ≤ A x N) →
      (∀ x : ℝ, 0 < x → 2 * S x (N - r) + 2 * (zp x s * S x (N - r - s)) ≤ B x N) → Goal n r s := by
    intro k A B cert hA hB
    refine finish n r s k A B cert (fun x hx => ?_)
    rw [← hN]
    exact ⟨⟨(tw_nn hx r s n).1, (tA x).le.trans (hA x hx)⟩, ⟨(tw_nn hx r s n).2, (tB x).le.trans (hB x hx)⟩⟩
  by_cases he : r + s = n
  · have h2 : N - r - s = 2 := by omega
    have hNr : N - r = s + 2 := by omega
    have hNs : N - s = r + 2 := by omega
    have c17 : ∀ x : ℝ, 0 < x → 1 ≤ S x (N - 17) := by
      intro x hx
      have := mono hx 2 (N - 17) (by omega) (by omega)
      rwa [S_two] at this
    by_cases h3 : r = 3
    · subst h3
      refine fin 3 A_e3 B_e3 (fun x hx => cert_e3 x hx n hn ho) (fun x hx => ?_) (fun x hx => ?_)
      all_goals
        have hz := (zpe hx s hse).1
        have z0 := (zpe hx s hse).2.1
        have c := c17 x hx
        have es : S x s = S x (N - 5) := by rw [show s = N - 5 by omega]
        have hz' : zp x s ≤ S x (N - 5) + 2 * S x (N - 17) := by rw [← es]; linarith
        rw [h2, S_two, mul_one]
      · unfold A_e3
        rw [hNs, show N - 0 = N by omega, show (3 : ℕ) + 2 = 5 by rfl, S_three]
        have p1 := mul_le_mul_of_nonneg_right hz' (S_nn hx 5)
        have p2 := mul_le_mul_of_nonneg_left hz' hx.le
        nlinarith
      · unfold B_e3
        linarith
    by_cases h4 : s = 4
    · subst h4
      refine fin 3 A_e4 B_e4 (fun x hx => cert_e4 x hx n hn ho) (fun x hx => ?_) (fun x hx => ?_)
      all_goals
        have c := c17 x hx
        have e4 : zp x 4 = S x 4 := by simp [zp, f2]
        have er : S x r = S x (N - 6) := by rw [show r = N - 6 by omega]
        rw [h2, S_two, mul_one, hNr, e4]
      · unfold A_e4
        rw [er]
        rw [show N - 0 = N by omega, show (4 : ℕ) + 2 = 6 by rfl]
        exact le_of_eq (by ring)
      · unfold B_e4
        have p1 := mul_le_mul_of_nonneg_left c (S_nn hx 6)
        have p2 := mul_le_mul_of_nonneg_left c (S_nn hx 4)
        rw [show (4 : ℕ) + 2 = 6 by rfl]
        nlinarith
    by_cases h6 : s = 6
    · subst h6
      refine fin 3 A_e6 B_e6 (fun x hx => cert_e6 x hx n hn ho) (fun x hx => ?_) (fun x hx => ?_)
      all_goals
        have c := c17 x hx
        have e6 : zp x 6 = S x 6 + 2 := by simp [zp, f2]
        have er : S x r = S x (N - 8) := by rw [show r = N - 8 by omega]
        rw [h2, S_two, mul_one, hNr, e6]
      · unfold A_e6
        rw [er]
        rw [show N - 0 = N by omega, show (6 : ℕ) + 2 = 8 by rfl]
        exact le_of_eq (by ring)
      · unfold B_e6
        have p1 := mul_le_mul_of_nonneg_left c (S_nn hx 8)
        have p2 := mul_le_mul_of_nonneg_left c (add_nonneg (S_nn hx 6) (by norm_num : (0 : ℝ) ≤ 2))
        rw [show (6 : ℕ) + 2 = 8 by rfl]
        nlinarith
    have hs8 : 8 ≤ s := by omega
    have hr5 : 5 ≤ r := by omega
    refine fin 3 A_e8 B_e8 (fun x hx => cert_e8 x hx n hn ho) (fun x hx => ?_) (fun x hx => ?_)
    all_goals
      have hz := (zpe hx s hse).1
      have z0 := (zpe hx s hse).2.1
      have c := c17 x hx
      have hf : zp x s = S x s ∨ (zp x s = S x s + 2 ∧ 10 ≤ s ∧ s % 4 = 2) := by
        unfold zp f2
        split
        · exact Or.inr ⟨rfl, by omega, by omega⟩
        · exact Or.inl (add_zero _)
      rw [h2, S_two, mul_one]
    · unfold A_e8
      rw [show N - 0 = N by omega]
      have p1 : S x r * S x (N - r) ≤ S x 6 * S x (N - 6) :=
        q6 hx r (N - r) (N - 6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have p2 : S x s * S x (N - s) ≤ S x 8 * S x (N - 8) := by
        rw [hNs]
        by_cases h5 : r = 5
        · have a := qo hx 1 (s - 8) 2
          rw [show 1 + (s - 8) + 2 * 2 + 3 = s by omega, show 1 + 2 * 2 + 3 = 8 by omega,
            show s - 8 + 2 * 2 + 3 = N - 8 by omega, show 2 * 2 + 3 = 7 by omega] at a
          rw [h5, show (5 : ℕ) + 2 = 7 by rfl, mul_comm]
          exact a
        · have a := qe hx (s - 8) (r - 6) 3
          rwa [show s - 8 + 2 * 3 + 2 = s by omega, show r - 6 + 2 * 3 + 2 = r + 2 by omega,
            show s - 8 + (r - 6) + 2 * 3 + 2 = N - 8 by omega, show 2 * 3 + 2 = 8 by omega] at a
      have p3 : S x r * S x s ≤ S x 6 * S x (N - 8) := by
        by_cases h5 : r = 5
        · have a := qo hx 1 (s - 6) 1
          rw [show 1 + (s - 6) + 2 * 1 + 3 = s by omega, show 1 + 2 * 1 + 3 = 6 by omega,
            show s - 6 + 2 * 1 + 3 = N - 8 by omega, show 2 * 1 + 3 = 5 by omega] at a
          rw [h5]
          exact a
        · have a := qe hx (r - 6) (s - 6) 2
          rwa [show r - 6 + 2 * 2 + 2 = r by omega, show s - 6 + 2 * 2 + 2 = s by omega,
            show r - 6 + (s - 6) + 2 * 2 + 2 = N - 8 by omega, show 2 * 2 + 2 = 6 by omega] at a
      have p10 := S_nn hx (N - 10)
      rcases hf with hf | ⟨hf, h10, _⟩
      · rw [hf]
        nlinarith
      · rw [hf]
        have a : S x (N - s) ≤ S x (N - 10) := mono hx _ _ (by omega) (by omega)
        have b : S x r ≤ S x (N - 10) := mono hx _ _ (by omega) (by omega)
        nlinarith
    · unfold B_e8
      have a : S x (N - r) ≤ S x (N - 5) := mono hx _ _ (by omega) (by omega)
      have b : S x s ≤ S x (N - 7) := mono hx _ _ (by omega) (by omega)
      linarith
  · have h4 : 4 ≤ N - r - s := by omega
    by_cases h3 : r = 3
    · subst h3
      refine fin 3 A_o3 B_o3 (fun x hx => cert_o3 x hx n hn ho) (fun x hx => ?_) (fun x hx => ?_)
      all_goals
        have p1 := E hx s (N - s) (N - 6) hs4 hse (by omega) (by omega)
        have p2 := E hx s (N - 3 - s) (N - 9) hs4 hse (by omega) (by omega)
      · unfold A_o3
        have p3 := mul_le_mul_of_nonneg_left p2 hx.le
        rw [show N - 0 = N by omega, S_three]
        nlinarith
      · unfold B_o3
        nlinarith
    by_cases h5 : r = 5
    · subst h5
      refine fin 3 A_o5 B_o5 (fun x hx => cert_o5 x hx n hn ho) (fun x hx => ?_) (fun x hx => ?_)
      all_goals
        have p1 := E hx s (N - s) (N - 6) hs4 hse (by omega) (by omega)
        have p2 := E hx s (N - 5 - s) (N - 11) hs4 hse (by omega) (by omega)
      · unfold A_o5
        have p3 := mul_le_mul_of_nonneg_left p2 (S_nn hx 5)
        rw [show N - 0 = N by omega]
        nlinarith
      · unfold B_o5
        nlinarith
    have hr7 : 7 ≤ r := by omega
    refine fin 3 A_o7 B_o7 (fun x hx => cert_o7 x hx n hn ho) (fun x hx => ?_) (fun x hx => ?_)
    all_goals
      have p1 := E hx s (N - s) (N - 6) hs4 hse (by omega) (by omega)
      have p2 := E hx s (N - r - s) (N - r - 6) hs4 hse h4 (by omega)
    · unfold A_o7
      rw [show N - 0 = N by omega]
      have p3 : S x r * S x (N - r) ≤ S x 6 * S x (N - 6) :=
        q6 hx r (N - r) (N - 6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have p4 : S x r * (zp x s * S x (N - r - s)) ≤ (S x 6 + 2) * S x 4 * S x (N - 10) := by
        have z6 : 0 ≤ S x 6 + 2 := add_nonneg (S_nn hx 6) (by norm_num)
        by_cases h : s = 4
        · have e4 : zp x 4 = S x 4 := by simp [zp, f2]
          rw [h, e4]
          have a : S x r * S x (N - r - 4) ≤ S x 4 * S x (N - 8) :=
            q4 hx r (N - r - 4) (N - 8) (by omega) (by omega) (by omega)
          have b := E hx 4 (N - 8) (N - 10) (by omega) (by omega) (by omega) (by omega)
          rw [e4] at b
          have c := mul_le_mul_of_nonneg_left a (S_nn hx 4)
          have d := mul_le_mul_of_nonneg_left b (S_nn hx 4)
          nlinarith
        · have a : S x r * S x (N - r - 6) ≤ S x 4 * S x (N - 10) :=
            q4 hx r (N - r - 6) (N - 10) (by omega) (by omega) (by omega)
          have b := mul_le_mul_of_nonneg_left p2 (S_nn hx r)
          have c := mul_le_mul_of_nonneg_left a z6
          nlinarith
      nlinarith
    · unfold B_o7
      have a : S x (N - r) ≤ S x (N - 7) := mono hx _ _ (by omega) (by omega)
      have b : S x (N - r - 6) ≤ S x (N - 13) := mono hx _ _ (by omega) (by omega)
      have c := mul_le_mul_of_nonneg_left b (add_nonneg (S_nn hx 6) (by norm_num : (0 : ℝ) ≤ 2))
      nlinarith

theorem both (n r s : ℕ) (hn : 17 ≤ n) (ho : n % 2 = 1) (hr : 3 ≤ r) (hrs' : r ≤ s) (hrs : r + s ≤ n + 1)
    (hro : r % 2 = 1) (hso : s % 2 = 1) (h33 : ¬(r = 3 ∧ s = 3)) : Goal n r s := by
  obtain ⟨N, hN⟩ : ∃ N, N = n + 2 := ⟨_, rfl⟩
  have tA : ∀ x : ℝ, twA r s n x = S x N + S x r * S x (N - r) + S x s * S x (N - s) + S x r * (S x s * S x (N - r - s))
      + 4 * S x (N - r - s) := by
    intro x
    unfold twA
    rw [(zpo x r hro).1, (zpo x r hro).2, (zpo x s hso).1, (zpo x s hso).2, ← hN]
    ring
  have tB : ∀ x : ℝ, twB r s n x = 2 * S x (N - r) + 2 * S x (N - s) + 2 * (S x r * S x (N - r - s))
      + 2 * (S x s * S x (N - r - s)) := by
    intro x
    unfold twB
    rw [(zpo x r hro).1, (zpo x r hro).2, (zpo x s hso).1, (zpo x s hso).2, ← hN]
    ring
  have fin : ∀ (k : Fin 4) (A B : ℝ → ℕ → ℝ),
      (∀ x : ℝ, 0 < x → wd k x * (A x (n + 2) ^ 2 + B x (n + 2) ^ 2) ≤ wn k x * F n x ^ 2) →
      (∀ x : ℝ, 0 < x → S x N + S x r * S x (N - r) + S x s * S x (N - s) + S x r * (S x s * S x (N - r - s))
        + 4 * S x (N - r - s) ≤ A x N) →
      (∀ x : ℝ, 0 < x → 2 * S x (N - r) + 2 * S x (N - s) + 2 * (S x r * S x (N - r - s))
        + 2 * (S x s * S x (N - r - s)) ≤ B x N) → Goal n r s := by
    intro k A B cert hA hB
    refine finish n r s k A B cert (fun x hx => ?_)
    rw [← hN]
    exact ⟨⟨(tw_nn hx r s n).1, (tA x).le.trans (hA x hx)⟩, ⟨(tw_nn hx r s n).2, (tB x).le.trans (hB x hx)⟩⟩
  by_cases h35 : r = 3 ∧ s = 5
  · obtain ⟨rfl, rfl⟩ := h35
    refine fin 1 A_p35 B_p35 (fun x hx => cert_p35 x hx n hn ho) (fun x hx => ?_) (fun x hx => ?_)
    · unfold A_p35
      rw [show N - 0 = N by omega, show N - 3 - 5 = N - (3 + 5) by omega]
      exact le_of_eq (by ring)
    · unfold B_p35
      rw [show N - 3 - 5 = N - (3 + 5) by omega]
      exact le_of_eq (by ring)
  by_cases h55 : r = 5 ∧ s = 5
  · obtain ⟨rfl, rfl⟩ := h55
    refine fin 3 A_p55 B_p55 (fun x hx => cert_p55 x hx n hn ho) (fun x hx => ?_) (fun x hx => ?_)
    · unfold A_p55
      rw [show N - 0 = N by omega, show N - 5 - 5 = N - (5 + 5) by omega]
      exact le_of_eq (by ring)
    · unfold B_p55
      rw [show N - 5 - 5 = N - (5 + 5) by omega]
      exact le_of_eq (by ring)
  by_cases h3 : r = 3
  · subst h3
    have hs7 : 7 ≤ s := by omega
    refine fin 3 A_p3 B_p3 (fun x hx => cert_p3 x hx n hn ho) (fun x hx => ?_) (fun x hx => ?_)
    · unfold A_p3
      rw [show N - 0 = N by omega, S_three]
      have p1 : S x s * S x (N - s) ≤ S x 4 * S x (N - 4) :=
        q4 hx s (N - s) (N - 4) (by omega) (by omega) (by omega)
      have p2 : S x s * S x (N - 3 - s) ≤ S x 6 * S x (N - 9) := by
        by_cases h : N - 3 - s = 1
        · have e : S x 1 = 0 := by simp [S]
          rw [h, e, mul_zero]
          exact mul_nonneg (S_nn hx 6) (S_nn hx _)
        · exact q6 hx s (N - 3 - s) (N - 9) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have p3 : S x (N - 3 - s) ≤ S x (N - 10) := mono hx _ _ (by omega) (by omega)
      have p4 := mul_le_mul_of_nonneg_left p2 hx.le
      nlinarith
    · unfold B_p3
      rw [S_three]
      have p1 : S x (N - s) ≤ S x (N - 7) := mono hx _ _ (by omega) (by omega)
      have p2 : S x (N - 3 - s) ≤ S x (N - 10) := mono hx _ _ (by omega) (by omega)
      have p3 : S x s * S x (N - 3 - s) ≤ S x 4 * S x (N - 7) :=
        q4z hx s (N - 3 - s) (N - 7) (by omega) (by omega) (by omega)
      have p4 := mul_le_mul_of_nonneg_left p2 hx.le
      nlinarith
  by_cases h5 : r = 5
  · subst h5
    have hs7 : 7 ≤ s := by omega
    refine fin 3 A_p5 B_p5 (fun x hx => cert_p5 x hx n hn ho) (fun x hx => ?_) (fun x hx => ?_)
    all_goals
      have p1 : S x s * S x (N - s) ≤ S x 4 * S x (N - 4) :=
        q4 hx s (N - s) (N - 4) (by omega) (by omega) (by omega)
      have p2 : S x (N - 5 - s) ≤ S x (N - 12) := mono hx _ _ (by omega) (by omega)
      have p3 : S x s * S x (N - 5 - s) ≤ S x 4 * S x (N - 9) :=
        q4z hx s (N - 5 - s) (N - 9) (by omega) (by omega) (by omega)
    · unfold A_p5
      rw [show N - 0 = N by omega]
      have p4 := mul_le_mul_of_nonneg_left p3 (S_nn hx 5)
      nlinarith
    · unfold B_p5
      have p4 : S x (N - s) ≤ S x (N - 7) := mono hx _ _ (by omega) (by omega)
      have p5 := mul_le_mul_of_nonneg_left p2 (S_nn hx 5)
      nlinarith
  have hr7 : 7 ≤ r := by omega
  refine fin 3 A_p7 B_p7 (fun x hx => cert_p7 x hx n hn ho) (fun x hx => ?_) (fun x hx => ?_)
  all_goals
    have p1 : S x r * S x (N - r) ≤ S x 4 * S x (N - 4) :=
      q4 hx r (N - r) (N - 4) (by omega) (by omega) (by omega)
    have p2 : S x s * S x (N - s) ≤ S x 4 * S x (N - 4) :=
      q4 hx s (N - s) (N - 4) (by omega) (by omega) (by omega)
    have p3 : S x s * S x (N - r - s) ≤ S x 4 * S x (N - r - 4) :=
      q4z hx s (N - r - s) (N - r - 4) (by omega) (by omega) (by omega)
  · unfold A_p7
    rw [show N - 0 = N by omega]
    have p4 : S x r * S x (N - r - 4) ≤ S x 4 * S x (N - 8) :=
      q4 hx r (N - r - 4) (N - 8) (by omega) (by omega) (by omega)
    have p5 : S x (N - r - s) ≤ S x (N - 14) := mono hx _ _ (by omega) (by omega)
    have p6 := mul_le_mul_of_nonneg_left p3 (S_nn hx r)
    have p7 := mul_le_mul_of_nonneg_left p4 (S_nn hx 4)
    nlinarith
  · unfold B_p7
    have p4 : S x (N - r) ≤ S x (N - 7) := mono hx _ _ (by omega) (by omega)
    have p5 : S x (N - s) ≤ S x (N - 7) := mono hx _ _ (by omega) (by omega)
    have p6 : S x r * S x (N - r - s) ≤ S x 4 * S x (N - s - 4) := by
      rw [show N - r - s = N - s - r by omega]
      exact q4z hx r (N - s - r) (N - s - 4) (by omega) (by omega) (by omega)
    have p7 : S x (N - r - 4) ≤ S x (N - 11) := mono hx _ _ (by omega) (by omega)
    have p8 : S x (N - s - 4) ≤ S x (N - 11) := mono hx _ _ (by omega) (by omega)
    have p9 := mul_le_mul_of_nonneg_left p7 (S_nn hx 4)
    have p10 := mul_le_mul_of_nonneg_left p8 (S_nn hx 4)
    nlinarith

theorem two_odd : ITwoO := by
  intro n r s hn ho hr hrs hsum hpar h33
  by_cases hro : r % 2 = 1
  · by_cases hso : s % 2 = 1
    · exact both n r s hn ho hr hrs hsum hro hso h33
    · exact mixed n r s hn ho hr (by omega) hsum hro (by omega)
  · have hso : s % 2 = 1 := by omega
    obtain ⟨k, hk⟩ := mixed n s r hn ho (by omega) hr (by omega) hso (by omega)
    refine ⟨k, fun x hx => ?_⟩
    rw [twA_symm, twB_symm]
    exact hk x hx

end Bic.BicOdd

end

section

namespace Bic.BicTh
open Bic

theorem s2 (x : ℝ) : S x 2 = 1 := S_two x
theorem s3 (x : ℝ) : S x 3 = x := S_three x
theorem s4 (x : ℝ) : S x 4 = 1 + 1 * x ^ 2 := by
  rw [S_rec, s3, s2]; ring
theorem s5 (x : ℝ) : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by
  rw [S_rec, s4, s3]; ring
theorem s6 (x : ℝ) : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by
  rw [S_rec, s5, s4]; ring
theorem s7 (x : ℝ) : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by
  rw [S_rec, s6, s5]; ring
theorem s8 (x : ℝ) : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by
  rw [S_rec, s7, s6]; ring
theorem s9 (x : ℝ) : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by
  rw [S_rec, s8, s7]; ring
theorem s10 (x : ℝ) : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by
  rw [S_rec, s9, s8]; ring
theorem s11 (x : ℝ) : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by
  rw [S_rec, s10, s9]; ring
theorem s12 (x : ℝ) : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by
  rw [S_rec, s11, s10]; ring
theorem s13 (x : ℝ) : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by
  rw [S_rec, s12, s11]; ring
theorem s14 (x : ℝ) : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by
  rw [S_rec, s13, s12]; ring
theorem s15 (x : ℝ) : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by
  rw [S_rec, s14, s13]; ring
theorem s16 (x : ℝ) : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by
  rw [S_rec, s15, s14]; ring
theorem s17 (x : ℝ) : S x 17 = 8 * x ^ 1 + 84 * x ^ 3 + 252 * x ^ 5 + 330 * x ^ 7 + 220 * x ^ 9 + 78 * x ^ 11 + 14 * x ^ 13 + 1 * x ^ 15 := by
  rw [S_rec, s16, s15]; ring
theorem s18 (x : ℝ) : S x 18 = 1 + 36 * x ^ 2 + 210 * x ^ 4 + 462 * x ^ 6 + 495 * x ^ 8 + 286 * x ^ 10 + 91 * x ^ 12 + 15 * x ^ 14 + 1 * x ^ 16 := by
  rw [S_rec, s17, s16]; ring
theorem s19 (x : ℝ) : S x 19 = 9 * x ^ 1 + 120 * x ^ 3 + 462 * x ^ 5 + 792 * x ^ 7 + 715 * x ^ 9 + 364 * x ^ 11 + 105 * x ^ 13 + 16 * x ^ 15 + 1 * x ^ 17 := by
  rw [S_rec, s18, s17]; ring

theorem Rec_fibc (x u v : ℝ) {m k : ℕ} (h : k ≤ m) : Rec x m (fun n => fibc x u v (n - k)) := by
  intro j hj
  simp only [fibc]
  rw [show j + 2 - k = (j - k) + 2 by omega, show j + 1 - k = (j - k) + 1 by omega,
    S_rec x (j - k + 2), S_rec x (j - k + 1)]
  ring

noncomputable def n3a (x : ℝ) (n : ℕ) : ℝ := S x (n + 2) + S x 3 * S x (n - 1) + S x n + 2 * S x (n - 4)
theorem R_n3a (x : ℝ) {m : ℕ} (h : 10 ≤ m) : Rec x m (n3a x) := by
  unfold n3a
  exact ((((Rec_S' x m 2).add ((Rec_S x (k := 1) (by omega : 1 ≤ m)).mul (S x 3))).add (Rec_S' x m 0)).add ((Rec_S x (k := 4) (by omega : 4 ≤ m)).mul 2))
noncomputable def n3b (x : ℝ) (n : ℕ) : ℝ := 2 * S x (n - 1) + 2 * S x (n - 3)
theorem R_n3b (x : ℝ) {m : ℕ} (h : 10 ≤ m) : Rec x m (n3b x) := by
  unfold n3b
  exact (((Rec_S x (k := 1) (by omega : 1 ≤ m)).mul 2).add ((Rec_S x (k := 3) (by omega : 3 ≤ m)).mul 2))
noncomputable def n5a (x : ℝ) (n : ℕ) : ℝ := S x (n + 2) + S x 4 * S x (n - 2) + S x n + 2 * S x (n - 4)
theorem R_n5a (x : ℝ) {m : ℕ} (h : 10 ≤ m) : Rec x m (n5a x) := by
  unfold n5a
  exact ((((Rec_S' x m 2).add ((Rec_S x (k := 2) (by omega : 2 ≤ m)).mul (S x 4))).add (Rec_S' x m 0)).add ((Rec_S x (k := 4) (by omega : 4 ≤ m)).mul 2))
noncomputable def n5b (x : ℝ) (n : ℕ) : ℝ := 4 * S x (n - 3)
theorem R_n5b (x : ℝ) {m : ℕ} (h : 10 ≤ m) : Rec x m (n5b x) := by
  unfold n5b
  exact ((Rec_S x (k := 3) (by omega : 3 ≤ m)).mul 4)
noncomputable def b6a (x : ℝ) (n : ℕ) : ℝ := S x (n + 2) + (S x 6 + 2) * S x (n - 4) + S x n + 4 * S x (n - 8)
theorem R_b6a (x : ℝ) {m : ℕ} (h : 10 ≤ m) : Rec x m (b6a x) := by
  unfold b6a
  exact ((((Rec_S' x m 2).add ((Rec_S x (k := 4) (by omega : 4 ≤ m)).mul (S x 6 + 2))).add (Rec_S' x m 0)).add ((Rec_S x (k := 8) (by omega : 8 ≤ m)).mul 4))
noncomputable def ma (x : ℝ) (n : ℕ) : ℝ := S x (n + 2) + 2 * x * S x (n - 1)
theorem R_ma (x : ℝ) {m : ℕ} (h : 10 ≤ m) : Rec x m (ma x) := by
  unfold ma
  exact ((Rec_S' x m 2).add ((Rec_S x (k := 1) (by omega : 1 ≤ m)).mul (2 * x)))
noncomputable def mb (x : ℝ) (n : ℕ) : ℝ := 4 * S x (n - 4)
theorem R_mb (x : ℝ) {m : ℕ} (h : 10 ≤ m) : Rec x m (mb x) := by
  unfold mb
  exact ((Rec_S x (k := 4) (by omega : 4 ≤ m)).mul 4)
noncomputable def da (x : ℝ) (n : ℕ) : ℝ := S x (n + 2) + 2 * x * S x (n - 1) + (x ^ 2 - 4) * S x (n - 4)
theorem R_da (x : ℝ) {m : ℕ} (h : 10 ≤ m) : Rec x m (da x) := by
  unfold da
  exact (((Rec_S' x m 2).add ((Rec_S x (k := 1) (by omega : 1 ≤ m)).mul (2 * x))).add ((Rec_S x (k := 4) (by omega : 4 ≤ m)).mul (x ^ 2 - 4)))
noncomputable def tb (x : ℝ) (n : ℕ) : ℝ := 4 * S x (n - 1) + 4 * x * S x (n - 4)
theorem R_tb (x : ℝ) {m : ℕ} (h : 10 ≤ m) : Rec x m (tb x) := by
  unfold tb
  exact (((Rec_S x (k := 1) (by omega : 1 ≤ m)).mul 4).add ((Rec_S x (k := 4) (by omega : 4 ≤ m)).mul (4 * x)))
noncomputable def e122a (x : ℝ) (n : ℕ) : ℝ := exA 1 2 2 n x
theorem R_e122a (x : ℝ) {m : ℕ} (h : 10 ≤ m) : Rec x m (e122a x) := by
  unfold e122a exA
  exact (Rec_fibc x _ _ (by omega : 4 ≤ m))
noncomputable def e122b (x : ℝ) (n : ℕ) : ℝ := exB 1 2 2 n x
theorem R_e122b (x : ℝ) {m : ℕ} (h : 10 ≤ m) : Rec x m (e122b x) := by
  unfold e122b exB
  exact (Rec_fibc x _ _ (by omega : 4 ≤ m))
noncomputable def e155a (x : ℝ) (n : ℕ) : ℝ := exA 1 5 5 n x
theorem R_e155a (x : ℝ) {m : ℕ} (h : 10 ≤ m) : Rec x m (e155a x) := by
  unfold e155a exA
  exact (Rec_fibc x _ _ (by omega : 10 ≤ m))
noncomputable def e224a (x : ℝ) (n : ℕ) : ℝ := exA 2 2 4 n x
theorem R_e224a (x : ℝ) {m : ℕ} (h : 10 ≤ m) : Rec x m (e224a x) := by
  unfold e224a exA
  exact (Rec_fibc x _ _ (by omega : 7 ≤ m))
noncomputable def e244a (x : ℝ) (n : ℕ) : ℝ := exA 2 4 4 n x
theorem R_e244a (x : ℝ) {m : ℕ} (h : 10 ≤ m) : Rec x m (e244a x) := by
  unfold e244a exA
  exact (Rec_fibc x _ _ (by omega : 9 ≤ m))
noncomputable def e333a (x : ℝ) (n : ℕ) : ℝ := exA 3 3 3 n x
theorem R_e333a (x : ℝ) {m : ℕ} (h : 10 ≤ m) : Rec x m (e333a x) := by
  unfold e333a exA
  exact (Rec_fibc x _ _ (by omega : 8 ≤ m))
theorem F_13 (x : ℝ) : F 13 x = 40 * x ^ 1 + 158 * x ^ 3 + 245 * x ^ 5 + 188 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
  simp only [F, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem n3a_13 (x : ℝ) : n3a x 13 = 22 * x ^ 1 + 126 * x ^ 3 + 229 * x ^ 5 + 186 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
  simp only [n3a, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem n3b_13 (x : ℝ) : n3b x 13 = 4 + 50 * x ^ 2 + 100 * x ^ 4 + 70 * x ^ 6 + 20 * x ^ 8 + 2 * x ^ 10 := by
  simp only [n3b, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem F_14 (x : ℝ) : F 14 x = 16 + 121 * x ^ 2 + 311 * x ^ 4 + 383 * x ^ 6 + 250 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
  simp only [F, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem n3a_14 (x : ℝ) : n3a x 14 = 4 + 75 * x ^ 2 + 261 * x ^ 4 + 364 * x ^ 6 + 248 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
  simp only [n3a, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem n3b_14 (x : ℝ) : n3b x 14 = 22 * x ^ 1 + 110 * x ^ 3 + 154 * x ^ 5 + 88 * x ^ 7 + 22 * x ^ 9 + 2 * x ^ 11 := by
  simp only [n3b, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
set_option maxHeartbeats 1000000 in
theorem qN3e (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) (hp : n % 2 = 0) :
    n3a x n ^ 2 + n3b x n ^ 2 + (0 : ℝ) ^ 2 < F n x ^ 2 := by
  have e0 : Dq 1 1 (fun n => F n x) (n3a x) (n3b x) (fun _ => 0) 14 14
      = 240 + 2788 * x ^ 2 + 12040 * x ^ 4 + 26580 * x ^ 6 + 34950 * x ^ 8 + 29562 * x ^ 10 + 16569 * x ^ 12 + 6100 * x ^ 14 + 1406 * x ^ 16 + 182 * x ^ 18 + 10 * x ^ 20 := by
    simp only [Dq, F_14, F_14, n3a_14, n3b_14]; ring
  have e1 : Dq 1 1 (fun n => F n x) (n3a x) (n3b x) (fun _ => 0) 14 13
      = 464 * x ^ 1 + 3674 * x ^ 3 + 11054 * x ^ 5 + 17706 * x ^ 7 + 17278 * x ^ 9 + 10859 * x ^ 11 + 4408 * x ^ 13 + 1106 * x ^ 15 + 154 * x ^ 17 + 9 * x ^ 19 := by
    simp only [Dq, F_14, F_13, n3a_13, n3a_14, n3b_13, n3b_14]; ring
  have e2 : Dq 1 1 (fun n => F n x) (n3a x) (n3b x) (fun _ => 0) 14 14
      + Dq 1 1 (fun n => F n x) (n3a x) (n3b x) (fun _ => 0) 13 13
      = 224 + 3504 * x ^ 2 + 15836 * x ^ 4 + 34632 * x ^ 6 + 44358 * x ^ 8 + 36330 * x ^ 10 + 19641 * x ^ 12 + 6948 * x ^ 14 + 1534 * x ^ 16 + 190 * x ^ 18 + 10 * x ^ 20 := by
    simp only [Dq, F_14, F_13, n3a_13, n3a_14, n3b_13, n3b_14]; ring
  have h := cone_le (p := 1) (q := 1) (m := 13) hx (Rec_F x (by omega : 10 ≤ 13))
    (R_n3a x (by omega : 10 ≤ 13)) (R_n3b x (by omega : 10 ≤ 13)) ((Rec_zero x 13))
    (by simp only [Nat.reduceAdd]; rw [e0]; positivity) (by simp only [Nat.reduceAdd]; rw [e1]; positivity)
    (by simp only [Nat.reduceAdd]; rw [e2]; positivity) n (by omega) (by omega)
  have h' := h.2 (by simp only [Nat.reduceAdd]; rw [e0]; positivity)
  simpa only [one_mul] using h'

theorem F_16 (x : ℝ) : F 16 x = 16 + 177 * x ^ 2 + 590 * x ^ 4 + 939 * x ^ 6 + 821 * x ^ 8 + 411 * x ^ 10 + 116 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
  simp only [F, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem n3a_16 (x : ℝ) : n3a x 16 = 4 + 101 * x ^ 2 + 462 * x ^ 4 + 854 * x ^ 6 + 798 * x ^ 8 + 409 * x ^ 10 + 116 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
  simp only [n3a, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem n3b_16 (x : ℝ) : n3b x 16 = 26 * x ^ 1 + 182 * x ^ 3 + 364 * x ^ 5 + 312 * x ^ 7 + 130 * x ^ 9 + 26 * x ^ 11 + 2 * x ^ 13 := by
  simp only [n3b, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem F_17 (x : ℝ) : F 17 x = 72 * x ^ 1 + 456 * x ^ 3 + 1146 * x ^ 5 + 1510 * x ^ 7 + 1145 * x ^ 9 + 512 * x ^ 11 + 132 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
  simp only [F, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem n3a_17 (x : ℝ) : n3a x 17 = 30 * x ^ 1 + 302 * x ^ 3 + 952 * x ^ 5 + 1404 * x ^ 7 + 1120 * x ^ 9 + 510 * x ^ 11 + 132 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
  simp only [n3a, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem n3b_17 (x : ℝ) : n3b x 17 = 4 + 98 * x ^ 2 + 392 * x ^ 4 + 588 * x ^ 6 + 420 * x ^ 8 + 154 * x ^ 10 + 28 * x ^ 12 + 2 * x ^ 14 := by
  simp only [n3b, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
set_option maxHeartbeats 1000000 in
theorem qN3o (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 17 ≤ n) (hp : n % 2 = 1) :
    wd 2 x * (n3a x n ^ 2 + n3b x n ^ 2 + (0 : ℝ) ^ 2) ≤ wn 2 x * F n x ^ 2 := by
  have e0 : Dq (wn 2 x) (wd 2 x) (fun n => F n x) (n3a x) (n3b x) (fun _ => 0) 17 17
      = 2828515128751932416 * x ^ 2 + 227266565468603303936 * x ^ 4 + 12488506905705728151040 * x ^ 6 + 129586945562468332126208 * x ^ 8 + 647509649935772244619584 * x ^ 10 + 1962948230360649258589312 * x ^ 12 + 4015453367003445399233408 * x ^ 14 + 5887314596951517959165120 * x ^ 16 + 6418327198612608359235856 * x ^ 18 + 5319640987327787128694912 * x ^ 20 + 3393810668041513548437824 * x ^ 22 + 1676420890190463869121792 * x ^ 24 + 642155955993812813417504 * x ^ 26 + 190430273061626840890624 * x ^ 28 + 43478274731531954130112 * x ^ 30 + 7544694016057989132864 * x ^ 32 + 967134574460475627024 * x ^ 34 + 86291357683119680000 * x ^ 36 + 4735270657600000000 * x ^ 38 + 117632000000000000 * x ^ 40 := by
    simp only [Dq, F_17, F_17, n3a_17, n3b_17, wn, wd]; ring
  have e1 : Dq (wn 2 x) (wd 2 x) (fun n => F n x) (n3a x) (n3b x) (fun _ => 0) 17 16
      = 5358469210153371648 * x ^ 1 + 296762274650715640960 * x ^ 3 + 5465253180418195852672 * x ^ 5 + 52613259488629162477600 * x ^ 7 + 284843989809954342638624 * x ^ 9 + 956935756122582778036656 * x ^ 11 + 2157492718986624557057440 * x ^ 13 + 3449518472831721760018352 * x ^ 15 + 4059580389355952238713360 * x ^ 17 + 3601061278112784291268960 * x ^ 19 + 2440958292186100684306368 * x ^ 21 + 1272769925774010236120064 * x ^ 23 + 511503014501518767341120 * x ^ 25 + 158232998553852962411120 * x ^ 27 + 37497746321185717851296 * x ^ 29 + 6728112651675752865840 * x ^ 31 + 889725598092555947024 * x ^ 33 + 81791351025519680000 * x ^ 35 + 4617638657600000000 * x ^ 37 + 117632000000000000 * x ^ 39 := by
    simp only [Dq, F_17, F_16, n3a_16, n3a_17, n3b_16, n3b_17, wn, wd]; ring
  have e2 : Dq (wn 2 x) (wd 2 x) (fun n => F n x) (n3a x) (n3b x) (fun _ => 0) 17 17
      + Dq (wn 2 x) (wd 2 x) (fun n => F n x) (n3a x) (n3b x) (fun _ => 0) 16 16
      = 1190770935589638144 + 119341189269784356352 * x ^ 2 + 2503479562581270951952 * x ^ 4 + 33903416132983269200832 * x ^ 6 + 252652221148236968894880 * x ^ 8 + 1102037887978192845104928 * x ^ 10 + 3092746409995818086111280 * x ^ 12 + 5991329260321774621657632 * x ^ 14 + 8406260196428305609680016 * x ^ 16 + 8817624710162096293738832 * x ^ 18 + 7052784395387729499667888 * x ^ 20 + 4350317271514845740889280 * x ^ 22 + 2080677274895149502123520 * x ^ 24 + 772868031054106859493888 * x ^ 26 + 222630107569400719370128 * x ^ 28 + 49458803141878190408928 * x ^ 30 + 8361275380440225399888 * x ^ 32 + 1044543550828395307024 * x ^ 34 + 90791364340719680000 * x ^ 36 + 4852902657600000000 * x ^ 38 + 117632000000000000 * x ^ 40 := by
    simp only [Dq, F_17, F_16, n3a_16, n3a_17, n3b_16, n3b_17, wn, wd]; ring
  have h := cone_le (p := (wn 2 x)) (q := (wd 2 x)) (m := 16) hx (Rec_F x (by omega : 10 ≤ 16))
    (R_n3a x (by omega : 10 ≤ 16)) (R_n3b x (by omega : 10 ≤ 16)) ((Rec_zero x 16))
    (by simp only [Nat.reduceAdd]; rw [e0]; positivity) (by simp only [Nat.reduceAdd]; rw [e1]; positivity)
    (by simp only [Nat.reduceAdd]; rw [e2]; positivity) n (by omega) (by omega)
  exact h.1

theorem n5a_13 (x : ℝ) : n5a x 13 = 26 * x ^ 1 + 136 * x ^ 3 + 235 * x ^ 5 + 187 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
  simp only [n5a, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem n5b_13 (x : ℝ) : n5b x 13 = 4 + 40 * x ^ 2 + 60 * x ^ 4 + 28 * x ^ 6 + 4 * x ^ 8 := by
  simp only [n5b, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem n5a_14 (x : ℝ) : n5a x 14 = 5 + 85 * x ^ 2 + 276 * x ^ 4 + 371 * x ^ 6 + 249 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
  simp only [n5a, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem n5b_14 (x : ℝ) : n5b x 14 = 20 * x ^ 1 + 80 * x ^ 3 + 84 * x ^ 5 + 32 * x ^ 7 + 4 * x ^ 9 := by
  simp only [n5b, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
set_option maxHeartbeats 1000000 in
theorem qN5e (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) (hp : n % 2 = 0) :
    n5a x n ^ 2 + n5b x n ^ 2 + (0 : ℝ) ^ 2 < F n x ^ 2 := by
  have e0 : Dq 1 1 (fun n => F n x) (n5a x) (n5b x) (fun _ => 0) 14 14
      = 231 + 2622 * x ^ 2 + 11408 * x ^ 4 + 27128 * x ^ 6 + 40951 * x ^ 8 + 41182 * x ^ 10 + 27678 * x ^ 12 + 12238 * x ^ 14 + 3453 * x ^ 16 + 588 * x ^ 18 + 54 * x ^ 20 + 2 * x ^ 22 := by
    simp only [Dq, F_14, F_14, n5a_14, n5b_14]; ring
  have e1 : Dq 1 1 (fun n => F n x) (n5a x) (n5b x) (fun _ => 0) 14 13
      = 430 * x ^ 1 + 3358 * x ^ 3 + 10831 * x ^ 5 + 20171 * x ^ 7 + 23930 * x ^ 9 + 18426 * x ^ 11 + 9119 * x ^ 13 + 2825 * x ^ 15 + 520 * x ^ 17 + 51 * x ^ 19 + 2 * x ^ 21 := by
    simp only [Dq, F_14, F_13, n5a_13, n5a_14, n5b_13, n5b_14]; ring
  have e2 : Dq 1 1 (fun n => F n x) (n5a x) (n5b x) (fun _ => 0) 14 14
      + Dq 1 1 (fun n => F n x) (n5a x) (n5b x) (fun _ => 0) 13 13
      = 215 + 3226 * x ^ 2 + 14896 * x ^ 4 + 35952 * x ^ 6 + 53895 * x ^ 8 + 52918 * x ^ 10 + 34292 * x ^ 12 + 14513 * x ^ 14 + 3909 * x ^ 16 + 636 * x ^ 18 + 56 * x ^ 20 + 2 * x ^ 22 := by
    simp only [Dq, F_14, F_13, n5a_13, n5a_14, n5b_13, n5b_14]; ring
  have h := cone_le (p := 1) (q := 1) (m := 13) hx (Rec_F x (by omega : 10 ≤ 13))
    (R_n5a x (by omega : 10 ≤ 13)) (R_n5b x (by omega : 10 ≤ 13)) ((Rec_zero x 13))
    (by simp only [Nat.reduceAdd]; rw [e0]; positivity) (by simp only [Nat.reduceAdd]; rw [e1]; positivity)
    (by simp only [Nat.reduceAdd]; rw [e2]; positivity) n (by omega) (by omega)
  have h' := h.2 (by simp only [Nat.reduceAdd]; rw [e0]; positivity)
  simpa only [one_mul] using h'

theorem n5a_16 (x : ℝ) : n5a x 16 = 5 + 116 * x ^ 2 + 497 * x ^ 4 + 882 * x ^ 6 + 807 * x ^ 8 + 410 * x ^ 10 + 116 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
  simp only [n5a, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem n5b_16 (x : ℝ) : n5b x 16 = 24 * x ^ 1 + 140 * x ^ 3 + 224 * x ^ 5 + 144 * x ^ 7 + 40 * x ^ 9 + 4 * x ^ 11 := by
  simp only [n5b, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem n5a_17 (x : ℝ) : n5a x 17 = 36 * x ^ 1 + 337 * x ^ 3 + 1008 * x ^ 5 + 1440 * x ^ 7 + 1130 * x ^ 9 + 511 * x ^ 11 + 132 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
  simp only [n5a, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem n5b_17 (x : ℝ) : n5b x 17 = 4 + 84 * x ^ 2 + 280 * x ^ 4 + 336 * x ^ 6 + 180 * x ^ 8 + 44 * x ^ 10 + 4 * x ^ 12 := by
  simp only [n5b, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
set_option maxHeartbeats 1000000 in
theorem qN5o (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 17 ≤ n) (hp : n % 2 = 1) :
    wd 0 x * (n5a x n ^ 2 + n5b x n ^ 2 + (0 : ℝ) ^ 2) ≤ wn 0 x * F n x ^ 2 := by
  have e0 : Dq (wn 0 x) (wd 0 x) (fun n => F n x) (n5a x) (n5b x) (fun _ => 0) 17 17
      = 567165902510692260864 * x ^ 2 + 8898015610617517650944 * x ^ 4 + 52930408658360422812160 * x ^ 6 + 157762193249052603690432 * x ^ 8 + 293957578615472064987136 * x ^ 10 + 540674617309473161755648 * x ^ 12 + 1270720718553171196159232 * x ^ 14 + 2598124264438199497444480 * x ^ 16 + 3753556177683383014362624 * x ^ 18 + 3806679024351712333698048 * x ^ 20 + 2792954423853010509268096 * x ^ 22 + 1523192961996559238021568 * x ^ 24 + 628952630663988373922816 * x ^ 26 + 198406304680310102839296 * x ^ 28 + 47732385178645996318848 * x ^ 30 + 8625601018689635456256 * x ^ 32 + 1132027633091437104896 * x ^ 34 + 101340706066934040000 * x ^ 36 + 5485563310400000000 * x ^ 38 + 133696000000000000 * x ^ 40 := by
    simp only [Dq, F_17, F_17, n5a_17, n5b_17, wn, wd]; ring
  have e1 : Dq (wn 0 x) (wd 0 x) (fun n => F n x) (n5a x) (n5b x) (fun _ => 0) 17 16
      = 163877120653437960192 * x ^ 1 + 4567240032763354755840 * x ^ 3 + 36193248608088310481088 * x ^ 5 + 133165493943429560230400 * x ^ 7 + 279195323568877688591296 * x ^ 9 + 433746169603378551245824 * x ^ 11 + 756788790096856986917760 * x ^ 13 + 1460927646786546949719808 * x ^ 15 + 2252386220224193233205440 * x ^ 17 + 2479870814907000789907840 * x ^ 19 + 1959100884776839554083072 * x ^ 21 + 1137499689278254119445056 * x ^ 23 + 495204602908963776228480 * x ^ 25 + 163473567471486468468480 * x ^ 27 + 40935318550150164872384 * x ^ 29 + 7670698725180066431360 * x ^ 31 + 1040989573645303064896 * x ^ 33 + 96122534756534040000 * x ^ 35 + 5351867310400000000 * x ^ 37 + 133696000000000000 * x ^ 39 := by
    simp only [Dq, F_17, F_16, n5a_16, n5a_17, n5b_16, n5b_17, wn, wd]; ring
  have e2 : Dq (wn 0 x) (wd 0 x) (fun n => F n x) (n5a x) (n5b x) (fun _ => 0) 17 17
      + Dq (wn 0 x) (wd 0 x) (fun n => F n x) (n5a x) (n5b x) (fun _ => 0) 16 16
      = 36417137922986213376 + 2141010936500404431808 * x ^ 2 + 26978771850700439454208 * x ^ 4 + 137935790570528927225728 * x ^ 6 + 369361507047991784995520 * x ^ 8 + 631820232973333172149312 * x ^ 10 + 1027137840286305267461120 * x ^ 12 + 2100349371255216588172928 * x ^ 14 + 3924876558814426000331264 * x ^ 16 + 5337183437311860203217728 * x ^ 18 + 5159196645572682393153152 * x ^ 20 + 3632394674571446859653120 * x ^ 22 + 1909687075060669156598080 * x ^ 24 + 762768474099012971617152 * x ^ 26 + 233341601889133737210112 * x ^ 28 + 54529451807141827765312 * x ^ 30 + 9580503312199204481152 * x ^ 32 + 1223065692537571144896 * x ^ 34 + 106558877377334040000 * x ^ 36 + 5619259310400000000 * x ^ 38 + 133696000000000000 * x ^ 40 := by
    simp only [Dq, F_17, F_16, n5a_16, n5a_17, n5b_16, n5b_17, wn, wd]; ring
  have h := cone_le (p := (wn 0 x)) (q := (wd 0 x)) (m := 16) hx (Rec_F x (by omega : 10 ≤ 16))
    (R_n5a x (by omega : 10 ≤ 16)) (R_n5b x (by omega : 10 ≤ 16)) ((Rec_zero x 16))
    (by simp only [Nat.reduceAdd]; rw [e0]; positivity) (by simp only [Nat.reduceAdd]; rw [e1]; positivity)
    (by simp only [Nat.reduceAdd]; rw [e2]; positivity) n (by omega) (by omega)
  exact h.1

theorem e122a_13 (x : ℝ) : e122a x 13 = 13 * x ^ 1 + 96 * x ^ 3 + 202 * x ^ 5 + 177 * x ^ 7 + 73 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
  simp only [e122a, exA, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem e122b_13 (x : ℝ) : e122b x 13 = 2 + 40 * x ^ 2 + 110 * x ^ 4 + 98 * x ^ 6 + 34 * x ^ 8 + 4 * x ^ 10 := by
  simp only [e122b, exB, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem e122a_14 (x : ℝ) : e122a x 14 = 2 + 50 * x ^ 2 + 211 * x ^ 4 + 329 * x ^ 6 + 238 * x ^ 8 + 86 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
  simp only [e122a, exA, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem e122b_14 (x : ℝ) : e122b x 14 = 14 * x ^ 1 + 100 * x ^ 3 + 182 * x ^ 5 + 128 * x ^ 7 + 38 * x ^ 9 + 4 * x ^ 11 := by
  simp only [e122b, exB, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
set_option maxHeartbeats 1000000 in
theorem q122e (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) (hp : n % 2 = 0) :
    e122a x n ^ 2 + e122b x n ^ 2 + (0 : ℝ) ^ 2 < F n x ^ 2 := by
  have e0 : Dq 1 1 (fun n => F n x) (e122a x) (e122b x) (fun _ => 0) 14 14
      = 252 + 3476 * x ^ 2 + 18449 * x ^ 4 + 50006 * x ^ 6 + 79050 * x ^ 8 + 78740 * x ^ 10 + 52082 * x ^ 12 + 23860 * x ^ 14 + 7868 * x ^ 16 + 1916 * x ^ 18 + 337 * x ^ 20 + 38 * x ^ 22 + 2 * x ^ 24 := by
    simp only [Dq, F_14, F_14, e122a_14, e122b_14]; ring
  have e1 : Dq 1 1 (fun n => F n x) (e122a x) (e122b x) (fun _ => 0) 14 13
      = 586 * x ^ 1 + 5766 * x ^ 3 + 21627 * x ^ 5 + 42216 * x ^ 7 + 48853 * x ^ 9 + 36112 * x ^ 11 + 17987 * x ^ 13 + 6326 * x ^ 15 + 1627 * x ^ 17 + 302 * x ^ 19 + 36 * x ^ 21 + 2 * x ^ 23 := by
    simp only [Dq, F_14, F_13, e122a_13, e122a_14, e122b_13, e122b_14]; ring
  have e2 : Dq 1 1 (fun n => F n x) (e122a x) (e122b x) (fun _ => 0) 14 14
      + Dq 1 1 (fun n => F n x) (e122a x) (e122b x) (fun _ => 0) 13 13
      = 248 + 4747 * x ^ 2 + 26553 * x ^ 4 + 70910 * x ^ 6 + 108048 * x ^ 8 + 103111 * x ^ 10 + 65414 * x ^ 12 + 28889 * x ^ 14 + 9238 * x ^ 16 + 2185 * x ^ 18 + 371 * x ^ 20 + 40 * x ^ 22 + 2 * x ^ 24 := by
    simp only [Dq, F_14, F_13, e122a_13, e122a_14, e122b_13, e122b_14]; ring
  have h := cone_le (p := 1) (q := 1) (m := 13) hx (Rec_F x (by omega : 10 ≤ 13))
    (R_e122a x (by omega : 10 ≤ 13)) (R_e122b x (by omega : 10 ≤ 13)) ((Rec_zero x 13))
    (by simp only [Nat.reduceAdd]; rw [e0]; positivity) (by simp only [Nat.reduceAdd]; rw [e1]; positivity)
    (by simp only [Nat.reduceAdd]; rw [e2]; positivity) n (by omega) (by omega)
  have h' := h.2 (by simp only [Nat.reduceAdd]; rw [e0]; positivity)
  simpa only [one_mul] using h'

theorem e122a_16 (x : ℝ) : e122a x 16 = 2 + 65 * x ^ 2 + 357 * x ^ 4 + 742 * x ^ 6 + 744 * x ^ 8 + 397 * x ^ 10 + 115 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
  simp only [e122a, exA, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem e122b_16 (x : ℝ) : e122b x 16 = 16 * x ^ 1 + 154 * x ^ 3 + 392 * x ^ 5 + 408 * x ^ 7 + 200 * x ^ 9 + 46 * x ^ 11 + 4 * x ^ 13 := by
  simp only [e122b, exB, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem e122a_17 (x : ℝ) : e122a x 17 = 17 * x ^ 1 + 211 * x ^ 3 + 770 * x ^ 5 + 1248 * x ^ 7 + 1055 * x ^ 9 + 497 * x ^ 11 + 131 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
  simp only [e122a, exA, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem e122b_17 (x : ℝ) : e122b x 17 = 2 + 70 * x ^ 2 + 364 * x ^ 4 + 672 * x ^ 6 + 570 * x ^ 8 + 242 * x ^ 10 + 50 * x ^ 12 + 4 * x ^ 14 := by
  simp only [e122b, exB, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
set_option maxHeartbeats 1000000 in
theorem q122o (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 17 ≤ n) (hp : n % 2 = 1) :
    wd 0 x * (e122a x n ^ 2 + e122b x n ^ 2 + (0 : ℝ) ^ 2) ≤ wn 0 x * F n x ^ 2 := by
  have e0 : Dq (wn 0 x) (wd 0 x) (fun n => F n x) (e122a x) (e122b x) (fun _ => 0) 17 17
      = 694876757833026180864 * x ^ 2 + 24117383688879080490944 * x ^ 4 + 304819294795555057612160 * x ^ 6 + 1919264124988548611530432 * x ^ 8 + 7137356913819638018107136 * x ^ 10 + 17301233718653301459915648 * x ^ 12 + 29126871638484016783359232 * x ^ 14 + 35629083191344627856404480 * x ^ 16 + 32807686404000262342122624 * x ^ 18 + 23424307509524820602698048 * x ^ 20 + 13288298371872451040068096 * x ^ 22 + 6088422336863502360341568 * x ^ 24 + 2261703310539569504562816 * x ^ 26 + 673133873908664922559296 * x ^ 28 + 156164124237540131998848 * x ^ 30 + 27075955336974557776256 * x ^ 32 + 3301751342080237104896 * x ^ 34 + 257184674066934040000 * x ^ 36 + 10605563310400000000 * x ^ 38 + 133696000000000000 * x ^ 40 := by
    simp only [Dq, F_17, F_17, e122a_17, e122b_17, wn, wd]; ring
  have e1 : Dq (wn 0 x) (wd 0 x) (fun n => F n x) (e122a x) (e122b x) (fun _ => 0) 17 16
      = 163877120653437960192 * x ^ 1 + 6802180000904198355840 * x ^ 3 + 100318014431665189601088 * x ^ 5 + 741879488676379558310400 * x ^ 7 + 3189469288127675718431296 * x ^ 9 + 8753925445750084925565824 * x ^ 11 + 16360269514407745906597760 * x ^ 13 + 21832180321437051404439808 * x ^ 15 + 21602155198407141377165440 * x ^ 17 + 16363512364237477443307840 * x ^ 19 + 9751076504309797887323072 * x ^ 21 + 4662826315886314384645056 * x ^ 23 + 1802345945352396946908480 * x ^ 25 + 557788263284572997148480 * x ^ 27 + 134548610868736978232384 * x ^ 29 + 24237417270476188751360 * x ^ 31 + 3065109314634103064896 * x ^ 33 + 246846502756534040000 * x ^ 35 + 10471867310400000000 * x ^ 37 + 133696000000000000 * x ^ 39 := by
    simp only [Dq, F_17, F_16, e122a_16, e122a_17, e122b_16, e122b_17, wn, wd]; ring
  have e2 : Dq (wn 0 x) (wd 0 x) (fun n => F n x) (e122a x) (e122b x) (fun _ => 0) 17 17
      + Dq (wn 0 x) (wd 0 x) (fun n => F n x) (e122a x) (e122b x) (fun _ => 0) 16 16
      = 36417137922986213376 + 2492215788636822711808 * x ^ 2 + 55760295895115017494208 * x ^ 4 + 578771619982374357425728 * x ^ 6 + 3284674724494992324915520 * x ^ 8 + 11408759561027855848549312 * x ^ 10 + 26228153250795255489461120 * x ^ 12 + 42209175606806018842892928 * x ^ 14 + 49615541737976778263531264 * x ^ 16 + 44095674911762670714777728 * x ^ 18 + 30510812066588422277753152 * x ^ 20 + 16831106951077369588013120 * x ^ 22 + 7514819198186495136038080 * x ^ 24 + 2721128491406742062217152 * x ^ 26 + 788482044532756847970112 * x ^ 28 + 177779637606343285765312 * x ^ 30 + 29914493403472926801152 * x ^ 32 + 3538393369526371144896 * x ^ 34 + 267522845377334040000 * x ^ 36 + 10739259310400000000 * x ^ 38 + 133696000000000000 * x ^ 40 := by
    simp only [Dq, F_17, F_16, e122a_16, e122a_17, e122b_16, e122b_17, wn, wd]; ring
  have h := cone_le (p := (wn 0 x)) (q := (wd 0 x)) (m := 16) hx (Rec_F x (by omega : 10 ≤ 16))
    (R_e122a x (by omega : 10 ≤ 16)) (R_e122b x (by omega : 10 ≤ 16)) ((Rec_zero x 16))
    (by simp only [Nat.reduceAdd]; rw [e0]; positivity) (by simp only [Nat.reduceAdd]; rw [e1]; positivity)
    (by simp only [Nat.reduceAdd]; rw [e2]; positivity) n (by omega) (by omega)
  exact h.1

theorem ma_13 (x : ℝ) : ma x 13 = 9 * x ^ 1 + 86 * x ^ 3 + 196 * x ^ 5 + 176 * x ^ 7 + 73 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
  simp only [ma, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem mb_13 (x : ℝ) : mb x 13 = 16 * x ^ 1 + 40 * x ^ 3 + 24 * x ^ 5 + 4 * x ^ 7 := by
  simp only [mb, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem tb_13 (x : ℝ) : tb x 13 = 4 + 76 * x ^ 2 + 180 * x ^ 4 + 136 * x ^ 6 + 40 * x ^ 8 + 4 * x ^ 10 := by
  simp only [tb, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem ma_14 (x : ℝ) : ma x 14 = 1 + 40 * x ^ 2 + 196 * x ^ 4 + 322 * x ^ 6 + 237 * x ^ 8 + 86 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
  simp only [ma, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem mb_14 (x : ℝ) : mb x 14 = 4 + 40 * x ^ 2 + 60 * x ^ 4 + 28 * x ^ 6 + 4 * x ^ 8 := by
  simp only [mb, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem tb_14 (x : ℝ) : tb x 14 = 28 * x ^ 1 + 180 * x ^ 3 + 284 * x ^ 5 + 172 * x ^ 7 + 44 * x ^ 9 + 4 * x ^ 11 := by
  simp only [tb, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
set_option maxHeartbeats 1000000 in
theorem qMe (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) (hp : n % 2 = 0) :
    ma x n ^ 2 + mb x n ^ 2 + tb x n ^ 2 < F n x ^ 2 := by
  have e0 : Dq 1 1 (fun n => F n x) (ma x) (mb x) (tb x) 14 14
      = 239 + 2688 * x ^ 2 + 10441 * x ^ 4 + 17866 * x ^ 6 + 15013 * x ^ 8 + 7434 * x ^ 10 + 5201 * x ^ 12 + 5494 * x ^ 14 + 3777 * x ^ 16 + 1484 * x ^ 18 + 333 * x ^ 20 + 40 * x ^ 22 + 2 * x ^ 24 := by
    simp only [Dq, F_14, F_14, ma_14, mb_14, tb_14]; ring
  have e1 : Dq 1 1 (fun n => F n x) (ma x) (mb x) (tb x) 14 13
      = 455 * x ^ 1 + 3274 * x ^ 3 + 7566 * x ^ 5 + 7037 * x ^ 7 + 2535 * x ^ 9 + 1435 * x ^ 11 + 2896 * x ^ 13 + 2649 * x ^ 15 + 1203 * x ^ 17 + 296 * x ^ 19 + 38 * x ^ 21 + 2 * x ^ 23 := by
    simp only [Dq, F_14, F_13, ma_13, ma_14, mb_13, mb_14, tb_13, tb_14]; ring
  have e2 : Dq 1 1 (fun n => F n x) (ma x) (mb x) (tb x) 14 14
      + Dq 1 1 (fun n => F n x) (ma x) (mb x) (tb x) 13 13
      = 223 + 3343 * x ^ 2 + 13037 * x ^ 4 + 20690 * x ^ 6 + 15153 * x ^ 8 + 6817 * x ^ 10 + 6329 * x ^ 12 + 7248 * x ^ 14 + 4733 * x ^ 16 + 1745 * x ^ 18 + 369 * x ^ 20 + 42 * x ^ 22 + 2 * x ^ 24 := by
    simp only [Dq, F_14, F_13, ma_13, ma_14, mb_13, mb_14, tb_13, tb_14]; ring
  have h := cone_le (p := 1) (q := 1) (m := 13) hx (Rec_F x (by omega : 10 ≤ 13))
    (R_ma x (by omega : 10 ≤ 13)) (R_mb x (by omega : 10 ≤ 13)) (R_tb x (by omega : 10 ≤ 13))
    (by simp only [Nat.reduceAdd]; rw [e0]; positivity) (by simp only [Nat.reduceAdd]; rw [e1]; positivity)
    (by simp only [Nat.reduceAdd]; rw [e2]; positivity) n (by omega) (by omega)
  have h' := h.2 (by simp only [Nat.reduceAdd]; rw [e0]; positivity)
  simpa only [one_mul] using h'

theorem ma_16 (x : ℝ) : ma x 16 = 1 + 50 * x ^ 2 + 322 * x ^ 4 + 714 * x ^ 6 + 735 * x ^ 8 + 396 * x ^ 10 + 115 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
  simp only [ma, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem mb_16 (x : ℝ) : mb x 16 = 4 + 60 * x ^ 2 + 140 * x ^ 4 + 112 * x ^ 6 + 36 * x ^ 8 + 4 * x ^ 10 := by
  simp only [mb, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem tb_16 (x : ℝ) : tb x 16 = 32 * x ^ 1 + 284 * x ^ 3 + 644 * x ^ 5 + 592 * x ^ 7 + 256 * x ^ 9 + 52 * x ^ 11 + 4 * x ^ 13 := by
  simp only [tb, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem ma_17 (x : ℝ) : ma x 17 = 11 * x ^ 1 + 176 * x ^ 3 + 714 * x ^ 5 + 1212 * x ^ 7 + 1045 * x ^ 9 + 496 * x ^ 11 + 131 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
  simp only [ma, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem mb_17 (x : ℝ) : mb x 17 = 24 * x ^ 1 + 140 * x ^ 3 + 224 * x ^ 5 + 144 * x ^ 7 + 40 * x ^ 9 + 4 * x ^ 11 := by
  simp only [mb, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem tb_17 (x : ℝ) : tb x 17 = 4 + 136 * x ^ 2 + 644 * x ^ 4 + 1064 * x ^ 6 + 804 * x ^ 8 + 304 * x ^ 10 + 56 * x ^ 12 + 4 * x ^ 14 := by
  simp only [tb, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
set_option maxHeartbeats 1000000 in
theorem qMo (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 17 ≤ n) (hp : n % 2 = 1) :
    wd 2 x * (ma x n ^ 2 + mb x n ^ 2 + tb x n ^ 2) ≤ wn 2 x * F n x ^ 2 := by
  have e0 : Dq (wn 2 x) (wd 2 x) (fun n => F n x) (ma x) (mb x) (tb x) 17 17
      = 2828515128751932416 * x ^ 2 + 92907551217930663936 * x ^ 4 + 7393366566738124951040 * x ^ 6 + 67712167667780936286208 * x ^ 8 + 269385429088727329419584 * x ^ 10 + 593208700319944065629312 * x ^ 12 + 836111748678385528513408 * x ^ 14 + 976905616306424956925120 * x ^ 16 + 1328324326948886262595856 * x ^ 18 + 1890706805684012544374912 * x ^ 20 + 2113217901690634050197824 * x ^ 22 + 1684681027947053257921792 * x ^ 24 + 950995466433051151977504 * x ^ 26 + 382024075191523260730624 * x ^ 28 + 108875688976288403410112 * x ^ 30 + 21622930704466406412864 * x ^ 32 + 2872780065609275627024 * x ^ 34 + 235043229683119680000 * x ^ 36 + 9855270657600000000 * x ^ 38 + 117632000000000000 * x ^ 40 := by
    simp only [Dq, F_17, F_17, ma_17, mb_17, tb_17, wn, wd]; ring
  have e1 : Dq (wn 2 x) (wd 2 x) (fun n => F n x) (ma x) (mb x) (tb x) 17 16
      = 5358469210153371648 * x ^ 1 + 282129114682820600960 * x ^ 3 + 4468839586233747852672 * x ^ 5 + 35252783286617120237600 * x ^ 7 + 148788003194310679278624 * x ^ 9 + 361971004512452566196656 * x ^ 11 + 548711268666158145537440 * x ^ 13 + 617563701177822188818352 * x ^ 15 + 753571046204410184313360 * x ^ 17 + 1089291481802731178948960 * x ^ 19 + 1331145508564704739346368 * x ^ 21 + 1162888056240840121560064 * x ^ 23 + 710259666110414698221120 * x ^ 25 + 304925118568065767531120 * x ^ 27 + 91956135499831349851296 * x ^ 29 + 19172607592935370145840 * x ^ 31 + 2656859217241355947024 * x ^ 33 + 225423223025519680000 * x ^ 35 + 9737638657600000000 * x ^ 37 + 117632000000000000 * x ^ 39 := by
    simp only [Dq, F_17, F_16, ma_16, ma_17, mb_16, mb_17, tb_16, tb_17, wn, wd]; ring
  have e2 : Dq (wn 2 x) (wd 2 x) (fun n => F n x) (ma x) (mb x) (tb x) 17 17
      + Dq (wn 2 x) (wd 2 x) (fun n => F n x) (ma x) (mb x) (tb x) 16 16
      = 1190770935589638144 + 118010901999975716352 * x ^ 2 + 2203557666379161511952 * x ^ 4 + 24525211113270319440832 * x ^ 6 + 146034692464988236734880 * x ^ 8 + 481788305654895478064928 * x ^ 10 + 948250293396537912031280 * x ^ 12 + 1241432593992121291737632 * x ^ 14 + 1417397006792019176400016 * x ^ 16 + 1943628309986194154858832 * x ^ 18 + 2706685828410233443347888 * x ^ 20 + 2898944522434482689369280 * x ^ 22 + 2207079419941498394283520 * x ^ 24 + 1191790400323687605733888 * x ^ 26 + 459125591814980753930128 * x ^ 28 + 125795242452745456968928 * x ^ 30 + 24073253815997442679888 * x ^ 32 + 3088700913977195307024 * x ^ 34 + 244663236340719680000 * x ^ 36 + 9972902657600000000 * x ^ 38 + 117632000000000000 * x ^ 40 := by
    simp only [Dq, F_17, F_16, ma_16, ma_17, mb_16, mb_17, tb_16, tb_17, wn, wd]; ring
  have h := cone_le (p := (wn 2 x)) (q := (wd 2 x)) (m := 16) hx (Rec_F x (by omega : 10 ≤ 16))
    (R_ma x (by omega : 10 ≤ 16)) (R_mb x (by omega : 10 ≤ 16)) (R_tb x (by omega : 10 ≤ 16))
    (by simp only [Nat.reduceAdd]; rw [e0]; positivity) (by simp only [Nat.reduceAdd]; rw [e1]; positivity)
    (by simp only [Nat.reduceAdd]; rw [e2]; positivity) n (by omega) (by omega)
  exact h.1

theorem da_13 (x : ℝ) : da x 13 = -7 * x ^ 1 + 50 * x ^ 3 + 182 * x ^ 5 + 178 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
  simp only [da, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem da_14 (x : ℝ) : da x 14 = -3 + 1 * x ^ 2 + 146 * x ^ 4 + 309 * x ^ 6 + 240 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
  simp only [da, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
set_option maxHeartbeats 1000000 in
theorem qDe (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) (hp : n % 2 = 0) :
    da x n ^ 2 + tb x n ^ 2 + (0 : ℝ) ^ 2 < F n x ^ 2 := by
  have e0 : Dq 1 1 (fun n => F n x) (da x) (tb x) (fun _ => 0) 14 14
      = 247 + 3094 * x ^ 2 + 15388 * x ^ 4 + 40776 * x ^ 6 + 65041 * x ^ 8 + 66284 * x ^ 10 + 44318 * x ^ 12 + 19512 * x ^ 14 + 5558 * x ^ 16 + 978 * x ^ 18 + 96 * x ^ 20 + 4 * x ^ 22 := by
    simp only [Dq, F_14, F_14, da_14, tb_14]; ring
  have e1 : Dq 1 1 (fun n => F n x) (da x) (tb x) (fun _ => 0) 14 13
      = 507 * x ^ 1 + 4677 * x ^ 3 + 17140 * x ^ 5 + 33846 * x ^ 7 + 40375 * x ^ 9 + 30556 * x ^ 11 + 14886 * x ^ 13 + 4614 * x ^ 15 + 872 * x ^ 17 + 91 * x ^ 19 + 4 * x ^ 21 := by
    simp only [Dq, F_14, F_13, da_13, da_14, tb_13, tb_14]; ring
  have e2 : Dq 1 1 (fun n => F n x) (da x) (tb x) (fun _ => 0) 14 14
      + Dq 1 1 (fun n => F n x) (da x) (tb x) (fun _ => 0) 13 13
      = 231 + 4037 * x ^ 2 + 21512 * x ^ 4 + 56940 * x ^ 6 + 88401 * x ^ 8 + 86677 * x ^ 10 + 55442 * x ^ 12 + 23294 * x ^ 14 + 6330 * x ^ 16 + 1064 * x ^ 18 + 100 * x ^ 20 + 4 * x ^ 22 := by
    simp only [Dq, F_14, F_13, da_13, da_14, tb_13, tb_14]; ring
  have h := cone_le (p := 1) (q := 1) (m := 13) hx (Rec_F x (by omega : 10 ≤ 13))
    (R_da x (by omega : 10 ≤ 13)) (R_tb x (by omega : 10 ≤ 13)) ((Rec_zero x 13))
    (by simp only [Nat.reduceAdd]; rw [e0]; positivity) (by simp only [Nat.reduceAdd]; rw [e1]; positivity)
    (by simp only [Nat.reduceAdd]; rw [e2]; positivity) n (by omega) (by omega)
  have h' := h.2 (by simp only [Nat.reduceAdd]; rw [e0]; positivity)
  simpa only [one_mul] using h'

theorem da_16 (x : ℝ) : da x 16 = -3 + -9 * x ^ 2 + 197 * x ^ 4 + 637 * x ^ 6 + 727 * x ^ 8 + 401 * x ^ 10 + 116 * x ^ 12 + 17 * x ^ 14 + 1 * x ^ 16 := by
  simp only [da, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem da_17 (x : ℝ) : da x 17 = -13 * x ^ 1 + 42 * x ^ 3 + 525 * x ^ 5 + 1124 * x ^ 7 + 1041 * x ^ 9 + 502 * x ^ 11 + 132 * x ^ 13 + 18 * x ^ 15 + 1 * x ^ 17 := by
  simp only [da, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
set_option maxHeartbeats 1000000 in
theorem qDo (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 17 ≤ n) (hp : n % 2 = 1) :
    wd 2 x * (da x n ^ 2 + tb x n ^ 2 + (0 : ℝ) ^ 2) ≤ wn 2 x * F n x ^ 2 := by
  have e0 : Dq (wn 2 x) (wd 2 x) (fun n => F n x) (da x) (tb x) (fun _ => 0) 17 17
      = 2828515128751932416 * x ^ 2 + 795299229676892583936 * x ^ 4 + 26066643282465474711040 * x ^ 6 + 259398323948994422366208 * x ^ 8 + 1331874969941809472139584 * x ^ 10 + 4233770291865519538269312 * x ^ 12 + 9105079586767282040513408 * x ^ 14 + 13929241553836894199805120 * x ^ 16 + 15624842509409808374595856 * x ^ 18 + 13089114953166958172534912 * x ^ 20 + 8272672916014742450837824 * x ^ 22 + 3960879877163409763521792 * x ^ 24 + 1435173037960938860137504 * x ^ 26 + 391350439327596991290624 * x ^ 28 + 79529202661795188690112 * x ^ 30 + 11879040614355589132864 * x ^ 32 + 1279998318460475627024 * x ^ 34 + 96531357683119680000 * x ^ 36 + 4735270657600000000 * x ^ 38 + 117632000000000000 * x ^ 40 := by
    simp only [Dq, F_17, F_17, da_17, tb_17, wn, wd]; ring
  have e1 : Dq (wn 2 x) (wd 2 x) (fun n => F n x) (da x) (tb x) (fun _ => 0) 17 16
      = 5358469210153371648 * x ^ 1 + 372588649029808120960 * x ^ 3 + 8510307120219578252672 * x ^ 5 + 92207730137837072877600 * x ^ 7 + 543547853102635988718624 * x ^ 9 + 1968067106263317393076656 * x ^ 11 + 4743267052226044704257440 * x ^ 13 + 8009849642996744346898352 * x ^ 15 + 9792539529809804442233360 * x ^ 17 + 8846807319540797441988960 * x ^ 19 + 5976370373893971117586368 * x ^ 21 + 3034689778788620611800064 * x ^ 23 + 1157980065487713132781120 * x ^ 25 + 330349971366155078251120 * x ^ 27 + 69788855141151352411296 * x ^ 29 + 10770075505973352865840 * x ^ 31 + 1192349342092555947024 * x ^ 33 + 92031351025519680000 * x ^ 35 + 4617638657600000000 * x ^ 37 + 117632000000000000 * x ^ 39 := by
    simp only [Dq, F_17, F_16, da_16, da_17, tb_16, tb_17, wn, wd]; ring
  have e2 : Dq (wn 2 x) (wd 2 x) (fun n => F n x) (da x) (tb x) (fun _ => 0) 17 17
      + Dq (wn 2 x) (wd 2 x) (fun n => F n x) (da x) (tb x) (fun _ => 0) 16 16
      = 1190770935589638144 + 128653200158444836352 * x ^ 2 + 3653107725352668071952 * x ^ 4 + 58305384126966526800832 * x ^ 6 + 473077923356306421694880 * x ^ 8 + 2212276508503167045424928 * x ^ 10 + 6623281142583249630431280 * x ^ 12 + 13584794430674027757017632 * x ^ 14 + 19929780380034035504080016 * x ^ 16 + 21497696191302644120938832 * x ^ 18 + 17345986285638058436627888 * x ^ 20 + 10572629685753433112409280 * x ^ 22 + 4887675395826430915243520 * x ^ 24 + 1712425144002164587493888 * x ^ 26 + 452353467289038904330128 * x ^ 28 + 89269550182439024968928 * x ^ 30 + 12988005722737825399888 * x ^ 32 + 1367647294828395307024 * x ^ 34 + 101031364340719680000 * x ^ 36 + 4852902657600000000 * x ^ 38 + 117632000000000000 * x ^ 40 := by
    simp only [Dq, F_17, F_16, da_16, da_17, tb_16, tb_17, wn, wd]; ring
  have h := cone_le (p := (wn 2 x)) (q := (wd 2 x)) (m := 16) hx (Rec_F x (by omega : 10 ≤ 16))
    (R_da x (by omega : 10 ≤ 16)) (R_tb x (by omega : 10 ≤ 16)) ((Rec_zero x 16))
    (by simp only [Nat.reduceAdd]; rw [e0]; positivity) (by simp only [Nat.reduceAdd]; rw [e1]; positivity)
    (by simp only [Nat.reduceAdd]; rw [e2]; positivity) n (by omega) (by omega)
  exact h.1

theorem F_15 (x : ℝ) : F 15 x = 56 * x ^ 1 + 279 * x ^ 3 + 556 * x ^ 5 + 571 * x ^ 7 + 324 * x ^ 9 + 101 * x ^ 11 + 16 * x ^ 13 + 1 * x ^ 15 := by
  simp only [F, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem n5a_15 (x : ℝ) : n5a x 15 = 31 * x ^ 1 + 221 * x ^ 3 + 511 * x ^ 5 + 558 * x ^ 7 + 323 * x ^ 9 + 101 * x ^ 11 + 16 * x ^ 13 + 1 * x ^ 15 := by
  simp only [n5a, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem lB4 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) : n5a x n < F n x := by
  have key := fib_pos (x := x) hx (f := fun n => F n x + (-1) * n5a x n) (m := 14)
    (fun j hj => le_of_eq (((Rec_F x (by omega : 10 ≤ 14)).add ((R_n5a x (by omega : 10 ≤ 14)).mul (-1))) j hj).symm)
    (by
      have e : F 14 x + (-1) * n5a x 14 = 11 + 36 * x ^ 2 + 35 * x ^ 4 + 12 * x ^ 6 + 1 * x ^ 8 := by
        rw [F_14, n5a_14]; ring
      (try simp only [Nat.reduceAdd]); rw [e]; positivity)
    (by
      have e : F 15 x + (-1) * n5a x 15 = 25 * x ^ 1 + 58 * x ^ 3 + 45 * x ^ 5 + 13 * x ^ 7 + 1 * x ^ 9 := by
        rw [F_15, n5a_15]; ring
      (try simp only [Nat.reduceAdd]); rw [e]; positivity)
  have := key n hn
  linarith

theorem b6a_14 (x : ℝ) : b6a x 14 = 9 + 94 * x ^ 2 + 276 * x ^ 4 + 370 * x ^ 6 + 249 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
  simp only [b6a, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem b6a_15 (x : ℝ) : b6a x 15 = 42 * x ^ 1 + 231 * x ^ 3 + 510 * x ^ 5 + 557 * x ^ 7 + 323 * x ^ 9 + 101 * x ^ 11 + 16 * x ^ 13 + 1 * x ^ 15 := by
  simp only [b6a, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem lB6 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) : b6a x n < F n x := by
  have key := fib_pos (x := x) hx (f := fun n => F n x + (-1) * b6a x n) (m := 14)
    (fun j hj => le_of_eq (((Rec_F x (by omega : 10 ≤ 14)).add ((R_b6a x (by omega : 10 ≤ 14)).mul (-1))) j hj).symm)
    (by
      have e : F 14 x + (-1) * b6a x 14 = 7 + 27 * x ^ 2 + 35 * x ^ 4 + 13 * x ^ 6 + 1 * x ^ 8 := by
        rw [F_14, b6a_14]; ring
      (try simp only [Nat.reduceAdd]); rw [e]; positivity)
    (by
      have e : F 15 x + (-1) * b6a x 15 = 14 * x ^ 1 + 48 * x ^ 3 + 46 * x ^ 5 + 14 * x ^ 7 + 1 * x ^ 9 := by
        rw [F_15, b6a_15]; ring
      (try simp only [Nat.reduceAdd]); rw [e]; positivity)
  have := key n hn
  linarith

theorem e155a_14 (x : ℝ) : e155a x 14 = 9 + 92 * x ^ 2 + 272 * x ^ 4 + 360 * x ^ 6 + 243 * x ^ 8 + 86 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
  simp only [e155a, exA, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem e155a_15 (x : ℝ) : e155a x 15 = 38 * x ^ 1 + 227 * x ^ 3 + 500 * x ^ 5 + 542 * x ^ 7 + 316 * x ^ 9 + 100 * x ^ 11 + 16 * x ^ 13 + 1 * x ^ 15 := by
  simp only [e155a, exA, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem l155 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) : e155a x n < F n x := by
  have key := fib_pos (x := x) hx (f := fun n => F n x + (-1) * e155a x n) (m := 14)
    (fun j hj => le_of_eq (((Rec_F x (by omega : 10 ≤ 14)).add ((R_e155a x (by omega : 10 ≤ 14)).mul (-1))) j hj).symm)
    (by
      have e : F 14 x + (-1) * e155a x 14 = 7 + 29 * x ^ 2 + 39 * x ^ 4 + 23 * x ^ 6 + 7 * x ^ 8 + 1 * x ^ 10 := by
        rw [F_14, e155a_14]; ring
      (try simp only [Nat.reduceAdd]); rw [e]; positivity)
    (by
      have e : F 15 x + (-1) * e155a x 15 = 18 * x ^ 1 + 52 * x ^ 3 + 56 * x ^ 5 + 29 * x ^ 7 + 8 * x ^ 9 + 1 * x ^ 11 := by
        rw [F_15, e155a_15]; ring
      (try simp only [Nat.reduceAdd]); rw [e]; positivity)
  have := key n hn
  linarith

theorem e224a_14 (x : ℝ) : e224a x 14 = 4 + 65 * x ^ 2 + 220 * x ^ 4 + 316 * x ^ 6 + 227 * x ^ 8 + 84 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
  simp only [e224a, exA, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem e224a_15 (x : ℝ) : e224a x 15 = 24 * x ^ 1 + 171 * x ^ 3 + 416 * x ^ 5 + 484 * x ^ 7 + 298 * x ^ 9 + 98 * x ^ 11 + 16 * x ^ 13 + 1 * x ^ 15 := by
  simp only [e224a, exA, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem l224 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) : e224a x n < F n x := by
  have key := fib_pos (x := x) hx (f := fun n => F n x + (-1) * e224a x n) (m := 14)
    (fun j hj => le_of_eq (((Rec_F x (by omega : 10 ≤ 14)).add ((R_e224a x (by omega : 10 ≤ 14)).mul (-1))) j hj).symm)
    (by
      have e : F 14 x + (-1) * e224a x 14 = 12 + 56 * x ^ 2 + 91 * x ^ 4 + 67 * x ^ 6 + 23 * x ^ 8 + 3 * x ^ 10 := by
        rw [F_14, e224a_14]; ring
      (try simp only [Nat.reduceAdd]); rw [e]; positivity)
    (by
      have e : F 15 x + (-1) * e224a x 15 = 32 * x ^ 1 + 108 * x ^ 3 + 140 * x ^ 5 + 87 * x ^ 7 + 26 * x ^ 9 + 3 * x ^ 11 := by
        rw [F_15, e224a_15]; ring
      (try simp only [Nat.reduceAdd]); rw [e]; positivity)
  have := key n hn
  linarith

theorem e244a_14 (x : ℝ) : e244a x 14 = 4 + 76 * x ^ 2 + 256 * x ^ 4 + 356 * x ^ 6 + 243 * x ^ 8 + 86 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
  simp only [e244a, exA, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem e244a_15 (x : ℝ) : e244a x 15 = 28 * x ^ 1 + 200 * x ^ 3 + 480 * x ^ 5 + 538 * x ^ 7 + 316 * x ^ 9 + 100 * x ^ 11 + 16 * x ^ 13 + 1 * x ^ 15 := by
  simp only [e244a, exA, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem l244 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) : e244a x n < F n x := by
  have key := fib_pos (x := x) hx (f := fun n => F n x + (-1) * e244a x n) (m := 14)
    (fun j hj => le_of_eq (((Rec_F x (by omega : 10 ≤ 14)).add ((R_e244a x (by omega : 10 ≤ 14)).mul (-1))) j hj).symm)
    (by
      have e : F 14 x + (-1) * e244a x 14 = 12 + 45 * x ^ 2 + 55 * x ^ 4 + 27 * x ^ 6 + 7 * x ^ 8 + 1 * x ^ 10 := by
        rw [F_14, e244a_14]; ring
      (try simp only [Nat.reduceAdd]); rw [e]; positivity)
    (by
      have e : F 15 x + (-1) * e244a x 15 = 28 * x ^ 1 + 79 * x ^ 3 + 76 * x ^ 5 + 33 * x ^ 7 + 8 * x ^ 9 + 1 * x ^ 11 := by
        rw [F_15, e244a_15]; ring
      (try simp only [Nat.reduceAdd]); rw [e]; positivity)
  have := key n hn
  linarith

theorem e333a_14 (x : ℝ) : e333a x 14 = 9 + 100 * x ^ 2 + 286 * x ^ 4 + 367 * x ^ 6 + 244 * x ^ 8 + 86 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
  simp only [e333a, exA, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem e333a_15 (x : ℝ) : e333a x 15 = 43 * x ^ 1 + 245 * x ^ 3 + 520 * x ^ 5 + 550 * x ^ 7 + 317 * x ^ 9 + 100 * x ^ 11 + 16 * x ^ 13 + 1 * x ^ 15 := by
  simp only [e333a, exA, fibc, Nat.reduceAdd, Nat.reduceSub, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]; ring
theorem l333 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) : e333a x n < F n x := by
  have key := fib_pos (x := x) hx (f := fun n => F n x + (-1) * e333a x n) (m := 14)
    (fun j hj => le_of_eq (((Rec_F x (by omega : 10 ≤ 14)).add ((R_e333a x (by omega : 10 ≤ 14)).mul (-1))) j hj).symm)
    (by
      have e : F 14 x + (-1) * e333a x 14 = 7 + 21 * x ^ 2 + 25 * x ^ 4 + 16 * x ^ 6 + 6 * x ^ 8 + 1 * x ^ 10 := by
        rw [F_14, e333a_14]; ring
      (try simp only [Nat.reduceAdd]); rw [e]; positivity)
    (by
      have e : F 15 x + (-1) * e333a x 15 = 13 * x ^ 1 + 34 * x ^ 3 + 36 * x ^ 5 + 21 * x ^ 7 + 7 * x ^ 9 + 1 * x ^ 11 := by
        rw [F_15, e333a_15]; ring
      (try simp only [Nat.reduceAdd]); rw [e]; positivity)
  have := key n hn
  linarith


/-! ### Dominations -/

theorem S_mono {x : ℝ} (hx : 0 < x) {m n : ℕ} (h : m ≤ n) (hp : m % 2 = n % 2) : S x m ≤ S x n := by
  have key : ∀ k, S x m ≤ S x (m + 2 * k) := by
    intro k
    induction k with
    | zero => exact le_refl _
    | succ k ih =>
      refine le_trans ih ?_
      rw [show m + 2 * (k + 1) = (m + 2 * k) + 2 by ring, S_rec]
      have := mul_nonneg hx.le (S_nn hx (m + 2 * k + 1))
      linarith
  have := key ((n - m) / 2)
  rwa [show m + 2 * ((n - m) / 2) = n by omega] at this

theorem g_step (x : ℝ) (i j : ℕ) : S x (i + 3) * S x (j + 3) = S x (i + j + 4) - S x (i + 2) * S x (j + 2) := by
  have h := S_add x (i + 1) (j + 1)
  rw [show i + 1 + (j + 1) + 2 = i + j + 4 by ring] at h
  rw [h]
  ring

theorem g_le {x : ℝ} (hx : 0 < x) (i j : ℕ) : S x (i + 2) * S x (j + 2) ≤ S x (i + j + 2) := by
  rw [S_add]
  have := mul_nonneg (S_nn hx (i + 1)) (S_nn hx (j + 1))
  linarith

theorem g_at (x : ℝ) (i j m : ℕ) (h : i + j = m) :
    S x (i + 3) * S x (j + 3) = S x (m + 4) - S x (i + 2) * S x (j + 2) := h ▸ g_step x i j

theorem Q4 {x : ℝ} (hx : 0 < x) (p q : ℕ) : S x (p + 4) * S x (q + 4) ≤ S x 4 * S x (p + q + 4) := by
  have a := g_at x (p + 1) (q + 1) (p + q + 2) (by omega)
  have b := g_at x p q (p + q) rfl
  have c := g_at x 1 (p + q + 1) (p + q + 2) (by omega)
  have d := g_at x 0 (p + q) (p + q) (by omega)
  have e := g_le hx p q
  simp only [add_assoc, Nat.reduceAdd, zero_add, s2, one_mul] at a b c d e ⊢
  linarith

theorem Q6 {x : ℝ} (hx : 0 < x) (p q : ℕ) : S x (p + 6) * S x (q + 6) ≤ S x 6 * S x (p + q + 6) := by
  have h : ∀ i j, S x (i + 4) * S x (j + 4) = S x (i + j + 6) - S x (i + j + 4) + S x (i + 2) * S x (j + 2) := by
    intro i j
    have a := g_step x (i + 1) (j + 1)
    have b := g_step x i j
    rw [show i + 1 + (j + 1) + 4 = i + j + 6 by ring, show i + 1 + 3 = i + 4 by ring,
      show j + 1 + 3 = j + 4 by ring, show i + 1 + 2 = i + 3 by ring, show j + 1 + 2 = j + 3 by ring] at a
    rw [a, b]
    ring
  have a := h (p + 2) (q + 2)
  have b := h p q
  have c := h 2 (p + q + 2)
  have d := h 0 (p + q)
  have e := g_le hx p q
  rw [show p + 2 + 4 = p + 6 by ring, show q + 2 + 4 = q + 6 by ring, show p + 2 + (q + 2) + 6 = p + q + 10 by ring,
    show p + 2 + (q + 2) + 4 = p + q + 8 by ring, show p + 2 + 2 = p + 4 by ring, show q + 2 + 2 = q + 4 by ring] at a
  rw [show 2 + 4 = 6 by rfl, show p + q + 2 + 4 = p + q + 6 by ring, show 2 + (p + q + 2) + 6 = p + q + 10 by ring,
    show 2 + (p + q + 2) + 4 = p + q + 8 by ring, show 2 + 2 = 4 by rfl, show p + q + 2 + 2 = p + q + 4 by ring] at c
  rw [show 0 + 4 = 4 by rfl, show 0 + (p + q) + 6 = p + q + 6 by ring, show 0 + (p + q) + 4 = p + q + 4 by ring,
    show 0 + 2 = 2 by rfl, s2, one_mul] at d
  linarith

theorem f2_nn (l : ℕ) : 0 ≤ f2 l := by unfold f2; split <;> norm_num
theorem g2_nn (l : ℕ) : 0 ≤ g2 l := by unfold g2; split <;> norm_num

theorem f2_le {x : ℝ} (hx : 0 < x) {n l k : ℕ} (hk : k % 2 = 0) (h : l % 4 = 2 → k ≤ l ∧ l ≤ n + 2) :
    f2 l * S x (n + 2 - l) ≤ f2 l * S x (n + 2 - k) := by
  by_cases hl : l % 4 = 2
  · have := h hl
    exact mul_le_mul_of_nonneg_left (S_mono hx (by omega) (by omega)) (f2_nn l)
  · simp [f2, hl]

theorem g2_le {x : ℝ} (hx : 0 < x) {n l k : ℕ} (hk : k % 2 = 1) (h : l % 2 = 1 → k ≤ l ∧ l ≤ n + 2) :
    g2 l * S x (n + 2 - l) ≤ g2 l * S x (n + 2 - k) := by
  by_cases hl : l % 2 = 1
  · have := h hl
    exact mul_le_mul_of_nonneg_left (S_mono hx (by omega) (by omega)) (g2_nn l)
  · simp [g2, hl]

theorem wd_nn (k : Fin 4) (x : ℝ) : 0 ≤ wd k x := by
  fin_cases k <;> simp only [wd] <;> positivity

theorem beat_mono {n : ℕ} {A B U V : ℝ → ℝ} (h : Beat n U V) (hA : ∀ x, 0 < x → 0 ≤ A x ∧ A x ≤ U x)
    (hB : ∀ x, 0 < x → 0 ≤ B x ∧ B x ≤ V x) : Beat n A B := by
  have key : ∀ x, 0 < x → A x ^ 2 + B x ^ 2 ≤ U x ^ 2 + V x ^ 2 := by
    intro x hx
    exact add_le_add (pow_le_pow_left₀ (hA x hx).1 (hA x hx).2 2) (pow_le_pow_left₀ (hB x hx).1 (hB x hx).2 2)
  rcases h with h | ⟨k, h⟩
  · exact Or.inl fun x hx => lt_of_le_of_lt (key x hx) (h x hx)
  · exact Or.inr ⟨k, fun x hx => le_trans (mul_le_mul_of_nonneg_left (key x hx) (wd_nn k x)) (h x hx)⟩

theorem beat_quad {n : ℕ} (A B : ℝ → ℝ) (k : Fin 4)
    (he : n % 2 = 0 → ∀ x, 0 < x → A x ^ 2 + B x ^ 2 + (0 : ℝ) ^ 2 < F n x ^ 2)
    (ho : n % 2 = 1 → ∀ x, 0 < x → wd k x * (A x ^ 2 + B x ^ 2 + (0 : ℝ) ^ 2) ≤ wn k x * F n x ^ 2) :
    Beat n A B := by
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · exact Or.inl fun x hx => by simpa using he hp x hx
  · exact Or.inr ⟨k, fun x hx => by simpa using ho hp x hx⟩

theorem beat_lin {n : ℕ} (A : ℝ → ℝ) (h : ∀ x, 0 < x → 0 ≤ A x ∧ A x < F n x) : Beat n A (fun _ => 0) := by
  refine Or.inl fun x hx => ?_
  have := pow_lt_pow_left₀ (h x hx).2 (h x hx).1 (two_ne_zero)
  simpa using this

theorem beatN3 (n : ℕ) (hn : 14 ≤ n) (h15 : n ≠ 15) : Beat n (fun x => n3a x n) (fun x => n3b x n) :=
  beat_quad _ _ 2 (fun hp x hx => qN3e x hx n (by omega) (by omega))
    (fun hp x hx => qN3o x hx n (by omega) (by omega))

theorem beatN5 (n : ℕ) (hn : 14 ≤ n) (h15 : n ≠ 15) : Beat n (fun x => n5a x n) (fun x => n5b x n) :=
  beat_quad _ _ 0 (fun hp x hx => qN5e x hx n (by omega) (by omega))
    (fun hp x hx => qN5o x hx n (by omega) (by omega))

theorem thA_nn {x : ℝ} (hx : 0 < x) (a b c n : ℕ) : 0 ≤ thA a b c n x := by
  unfold thA
  have h := S_nn hx
  have := f2_nn (a + b); have := f2_nn (a + c); have := f2_nn (b + c)
  have := h (n + 2); have := h (a + b); have := h (n + 2 - (a + b)); have := h n
  have := h (n + 2 - (a + c)); have := h (n + 2 - (b + c))
  positivity

theorem thB_nn {x : ℝ} (hx : 0 < x) (a b c n : ℕ) : 0 ≤ thB a b c n x := by
  unfold thB
  have h := S_nn hx
  have := g2_nn (a + b); have := g2_nn (a + c); have := g2_nn (b + c)
  have := h (n + 2 - (a + b)); have := h (n + 2 - (a + c)); have := h (n + 2 - (b + c))
  positivity

theorem itheta : ITheta := by
  intro n a b c hn h15 ha hab hbc hb hsum hex
  have hl : a + b + 4 ≤ n := by omega
  have hl3 : b + c ≤ n := by omega
  by_cases hbip : a % 2 = b % 2 ∧ b % 2 = c % 2
  · have hB : (fun x => thB a b c n x) = fun _ => (0 : ℝ) := by
      funext x
      have e1 : ¬ (a + b) % 2 = 1 := by omega
      have e2 : ¬ (a + c) % 2 = 1 := by omega
      have e3 : ¬ (b + c) % 2 = 1 := by omega
      simp [thB, g2, e1, e2, e3]
    change Beat n (thA a b c n) (fun x => thB a b c n x)
    rw [hB]
    refine beat_lin _ fun x hx => ⟨thA_nn hx a b c n, ?_⟩
    have nn := S_nn hx
    by_cases h13 : a = 1 ∧ b = 3
    · obtain ⟨rfl, rfl⟩ := h13
      refine lt_of_le_of_lt ?_ (lB4 x hx n hn)
      have t1 : f2 (1 + 3) = 0 := by simp [f2]
      have t2 : f2 (1 + c) * S x (n + 2 - (1 + c)) ≤ f2 (1 + c) * S x (n + 2 - 6) :=
        f2_le hx (by omega) (by omega)
      have t3 : f2 (3 + c) * S x (n + 2 - (3 + c)) ≤ f2 (3 + c) * S x (n + 2 - 6) :=
        f2_le hx (by omega) (by omega)
      have t4 : f2 (1 + c) + f2 (3 + c) ≤ 2 := by
        unfold f2; split <;> split <;> first | (exfalso; omega) | norm_num
      have t5 := mul_le_mul_of_nonneg_right t4 (nn (n + 2 - 6))
      unfold thA n5a
      rw [t1, show n + 2 - (1 + 3) = n - 2 by omega]
      rw [show n + 2 - 6 = n - 4 by omega] at t2 t3 t5
      rw [show (1 : ℕ) + 3 = 4 by rfl]
      linarith
    · refine lt_of_le_of_lt ?_ (lB6 x hx n hn)
      by_cases h4 : a + b = 4
      · have ha2 : a = 2 := by omega
        have hb2 : b = 2 := by omega
        subst ha2 hb2
        have t1 : f2 (2 + 2) = 0 := by simp [f2]
        have t2 : f2 (2 + c) * S x (n + 2 - (2 + c)) ≤ f2 (2 + c) * S x (n + 2 - 10) := by
          refine f2_le hx (by omega) (fun h => ?_)
          have : c ≠ 4 := fun hc => hex (by unfold Exc; omega)
          omega
        have t4 : f2 (2 + c) ≤ 2 := by unfold f2; split <;> norm_num
        have t5 := mul_le_mul_of_nonneg_right t4 (nn (n + 2 - 10))
        have t6 : S x 4 * S x (n - 2) ≤ (S x 6 + 2) * S x (n - 4) := by
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 14 := ⟨n - 14, by omega⟩
          rw [show k + 14 - 2 = k + 12 by omega, show k + 14 - 4 = k + 10 by omega]
          have c1 := g_at x 1 (k + 9) (k + 10) (by omega)
          have c2 := g_at x 0 (k + 8) (k + 8) (by omega)
          have d1 := g_at x 3 (k + 7) (k + 10) (by omega)
          have d2 := g_at x 2 (k + 6) (k + 8) (by omega)
          have d3 := g_at x 1 (k + 5) (k + 6) (by omega)
          have d4 := g_at x 0 (k + 4) (k + 4) (by omega)
          simp only [add_assoc, Nat.reduceAdd, zero_add, s2, one_mul] at c1 c2 d1 d2 d3 d4
          have m1 : x * S x (k + 7) ≤ x * S x (k + 9) :=
            mul_le_mul_of_nonneg_left (S_mono hx (by omega) (by omega)) hx.le
          have r1 := S_rec x (k + 8)
          have r2 := S_rec x (k + 6)
          simp only [add_assoc, Nat.reduceAdd] at r1 r2
          have := nn (k + 8)
          have := nn (k + 10)
          nlinarith
        unfold thA b6a
        rw [t1, show n + 2 - (2 + 2) = n - 2 by omega, show (2 : ℕ) + 2 = 4 by rfl]
        rw [show n + 2 - 10 = n - 8 by omega] at t2 t5
        have := nn (n - 4)
        have := nn (n - 8)
        linarith
      · have h6 : 6 ≤ a + b := by omega
        have h8 : (a + c) % 4 = 2 → 10 ≤ a + c := by
          intro h
          have : ¬ (a + b = 6 ∧ c = b) := by
            rintro ⟨h1, h2⟩
            apply hex
            unfold Exc
            omega
          omega
        have t1 : S x (a + b) * S x (n + 2 - (a + b)) ≤ S x 6 * S x (n - 4) := by
          have h := Q6 hx (a + b - 6) (n - 4 - (a + b))
          rwa [show a + b - 6 + 6 = a + b by omega, show n - 4 - (a + b) + 6 = n + 2 - (a + b) by omega,
            show a + b - 6 + (n - 4 - (a + b)) + 6 = n - 4 by omega] at h
        have t0 : f2 (a + b) * S x (n + 2 - (a + b)) ≤ f2 (a + b) * S x (n + 2 - 6) :=
          f2_le hx (by omega) (by omega)
        have t0' : f2 (a + b) ≤ 2 := by unfold f2; split <;> norm_num
        have t0'' := mul_le_mul_of_nonneg_right t0' (nn (n + 2 - 6))
        have t2 : f2 (a + c) * S x (n + 2 - (a + c)) ≤ f2 (a + c) * S x (n + 2 - 10) :=
          f2_le hx (by omega) (fun h => ⟨h8 h, by omega⟩)
        have t3 : f2 (b + c) * S x (n + 2 - (b + c)) ≤ f2 (b + c) * S x (n + 2 - 10) :=
          f2_le hx (by omega) (by omega)
        have t4 : f2 (a + c) + f2 (b + c) ≤ 4 := by
          unfold f2; split <;> split <;> norm_num
        have t5 := mul_le_mul_of_nonneg_right t4 (nn (n + 2 - 10))
        unfold thA b6a
        rw [show n + 2 - 6 = n - 4 by omega] at t0 t0''
        rw [show n + 2 - 10 = n - 8 by omega] at t2 t3 t5
        linarith
  · have nn : ∀ x : ℝ, 0 < x → ∀ j, 0 ≤ S x j := fun x hx => S_nn hx
    by_cases h3 : a + b = 3
    · have ha1 : a = 1 := by omega
      have hb1 : b = 2 := by omega
      subst ha1 hb1
      have hc : 3 ≤ c := by
        have : c ≠ 2 := fun hc => hex (by unfold Exc; omega)
        omega
      refine beat_mono (beatN3 n hn h15) (fun x hx => ⟨thA_nn hx _ _ _ _, ?_⟩)
        (fun x hx => ⟨thB_nn hx _ _ _ _, ?_⟩)
      · have t1 : f2 (1 + 2) = 0 := by simp [f2]
        have t2 : f2 (1 + c) * S x (n + 2 - (1 + c)) ≤ f2 (1 + c) * S x (n + 2 - 6) :=
          f2_le hx (by omega) (by omega)
        have t3 : f2 (2 + c) * S x (n + 2 - (2 + c)) ≤ f2 (2 + c) * S x (n + 2 - 6) :=
          f2_le hx (by omega) (by omega)
        have t4 : f2 (1 + c) + f2 (2 + c) ≤ 2 := by
          unfold f2; split <;> split <;> first | (exfalso; omega) | norm_num
        have t5 := mul_le_mul_of_nonneg_right t4 (nn x hx (n + 2 - 6))
        unfold thA n3a
        rw [t1, show n + 2 - (1 + 2) = n - 1 by omega, show (1 : ℕ) + 2 = 3 by rfl]
        rw [show n + 2 - 6 = n - 4 by omega] at t2 t3 t5
        linarith
      · have t1 : g2 (1 + 2) = 2 := by simp [g2]
        have t2 : g2 (1 + c) * S x (n + 2 - (1 + c)) ≤ g2 (1 + c) * S x (n + 2 - 5) :=
          g2_le hx (by omega) (by omega)
        have t3 : g2 (2 + c) * S x (n + 2 - (2 + c)) ≤ g2 (2 + c) * S x (n + 2 - 5) :=
          g2_le hx (by omega) (by omega)
        have t4 : g2 (1 + c) + g2 (2 + c) ≤ 2 := by
          unfold g2; split <;> split <;> first | (exfalso; omega) | norm_num
        have t5 := mul_le_mul_of_nonneg_right t4 (nn x hx (n + 2 - 5))
        unfold thB n3b
        rw [t1, show n + 2 - (1 + 2) = n - 1 by omega]
        rw [show n + 2 - 5 = n - 3 by omega] at t2 t3 t5
        linarith
    · have h4 : 4 ≤ a + b := by omega
      refine beat_mono (beatN5 n hn h15) (fun x hx => ⟨thA_nn hx _ _ _ _, ?_⟩)
        (fun x hx => ⟨thB_nn hx _ _ _ _, ?_⟩)
      · have t1 : S x (a + b) * S x (n + 2 - (a + b)) ≤ S x 4 * S x (n - 2) := by
          have h := Q4 hx (a + b - 4) (n - 2 - (a + b))
          rwa [show a + b - 4 + 4 = a + b by omega, show n - 2 - (a + b) + 4 = n + 2 - (a + b) by omega,
            show a + b - 4 + (n - 2 - (a + b)) + 4 = n - 2 by omega] at h
        have u : ∀ l, 4 ≤ l → l ≤ n → f2 l * S x (n + 2 - l) ≤ f2 l * S x (n + 2 - 6) := fun l h1 h2 =>
          f2_le hx (by omega) (by omega)
        have t2 := u (a + b) (by omega) (by omega)
        have t3 := u (a + c) (by omega) (by omega)
        have t4 := u (b + c) (by omega) (by omega)
        have t5 : f2 (a + b) + f2 (a + c) + f2 (b + c) ≤ 2 := by
          unfold f2; split <;> split <;> split <;> first | (exfalso; omega) | norm_num
        have t6 := mul_le_mul_of_nonneg_right t5 (nn x hx (n + 2 - 6))
        unfold thA n5a
        rw [show n + 2 - 6 = n - 4 by omega] at t2 t3 t4 t6
        linarith
      · have u : ∀ l, 4 ≤ l → l ≤ n → g2 l * S x (n + 2 - l) ≤ g2 l * S x (n + 2 - 5) := fun l h1 h2 =>
          g2_le hx (by omega) (by omega)
        have t2 := u (a + b) (by omega) (by omega)
        have t3 := u (a + c) (by omega) (by omega)
        have t4 := u (b + c) (by omega) (by omega)
        have t5 : g2 (a + b) + g2 (a + c) + g2 (b + c) ≤ 4 := by
          unfold g2; split <;> split <;> split <;> first | (exfalso; omega) | norm_num
        have t6 := mul_le_mul_of_nonneg_right t5 (nn x hx (n + 2 - 5))
        unfold thB n5b
        rw [show n + 2 - 5 = n - 3 by omega] at t2 t3 t4 t6
        linarith

theorem fibc_nn {x : ℝ} (hx : 0 < x) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (j : ℕ) : 0 ≤ fibc x u v j := by
  unfold fibc
  exact add_nonneg (mul_nonneg hv (S_nn hx _)) (mul_nonneg hu (S_nn hx _))

theorem ithetaX : IThetaX := by
  intro n a b c hn h15 hex
  rcases hex with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [show exA 1 2 2 n = (fun x => e122a x n) from funext fun _ => rfl, show exB 1 2 2 n = (fun x => e122b x n) from funext fun _ => rfl]
    exact beat_quad _ _ 0 (fun hp x hx => q122e x hx n (by omega) (by omega))
      (fun hp x hx => q122o x hx n (by omega) (by omega))
  · rw [show exA 1 5 5 n = (fun x => e155a x n) from funext fun _ => rfl, show exB 1 5 5 n = (fun _ => (0 : ℝ)) from funext fun _ => rfl]
    exact beat_lin _ fun x hx => ⟨fibc_nn hx (by positivity) (by positivity) _, l155 x hx n hn⟩
  · rw [show exA 2 2 4 n = (fun x => e224a x n) from funext fun _ => rfl, show exB 2 2 4 n = (fun _ => (0 : ℝ)) from funext fun _ => rfl]
    exact beat_lin _ fun x hx => ⟨fibc_nn hx (by positivity) (by positivity) _, l224 x hx n hn⟩
  · rw [show exA 2 4 4 n = (fun x => e244a x n) from funext fun _ => rfl, show exB 2 4 4 n = (fun _ => (0 : ℝ)) from funext fun _ => rfl]
    exact beat_lin _ fun x hx => ⟨fibc_nn hx (by positivity) (by positivity) _, l244 x hx n hn⟩
  · rw [show exA 3 3 3 n = (fun x => e333a x n) from funext fun _ => rfl, show exB 3 3 3 n = (fun _ => (0 : ℝ)) from funext fun _ => rfl]
    exact beat_lin _ fun x hx => ⟨fibc_nn hx (by positivity) (by positivity) _, l333 x hx n hn⟩

theorem twB33 (x : ℝ) (n : ℕ) : twB 3 3 n x = tb x n := by
  unfold twB tb
  have h3 : zp x 3 = x := by simp [zp, f2, s3]
  have g3 : g2 3 = 2 := by simp [g2]
  rw [h3, g3, show n + 2 - 3 = n - 1 by omega, show n - 1 - 3 = n - 4 by omega]
  ring

theorem itt : ITT := by
  intro n hn h15 x hx
  have eM : ttM n x = ma x n := rfl
  have eD : ttD n x = da x n := rfl
  have e4 : 4 * S x (n - 4) = mb x n := rfl
  refine ⟨fun hp => ?_, fun hp => ?_, fun h2 => ?_⟩
  · rw [twB33, eM, eD, e4]
    refine ⟨qMe x hx n (by omega) (by omega), fun _ => ?_⟩
    simpa using qDe x hx n (by omega) (by omega)
  · rw [twB33, eM, eD, e4]
    refine ⟨qMo x hx n (by omega) (by omega), fun _ => ?_⟩
    simpa using qDo x hx n (by omega) (by omega)
  · have up : ∀ j, x * S x (j + 1) ≤ S x (j + 2) := by
      intro j
      rw [S_rec]
      have := S_nn hx j
      linarith
    have up2 : ∀ j, x ^ 2 * S x (j + 1) ≤ S x (j + 3) := by
      intro j
      calc x ^ 2 * S x (j + 1) = x * (x * S x (j + 1)) := by ring
        _ ≤ x * S x (j + 2) := mul_le_mul_of_nonneg_left (up j) hx.le
        _ ≤ S x (j + 3) := up (j + 1)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    unfold ttD
    rw [show k + 5 - 4 = k + 1 by omega, show k + 5 - 1 = k + 4 by omega, show k + 5 + 2 = k + 7 by ring]
    have nn := S_nn hx
    have a1 := up2 k
    have a2 := up2 (k + 2)
    have a3 := up2 (k + 4)
    simp only [add_assoc, Nat.reduceAdd] at a2 a3
    have h4 : (4 : ℝ) ≤ x ^ 2 := by nlinarith
    have b1 : 4 * S x (k + 1) ≤ S x (k + 3) := le_trans (mul_le_mul_of_nonneg_right h4 (nn _)) a1
    have b2 : 4 * S x (k + 3) ≤ S x (k + 5) := le_trans (mul_le_mul_of_nonneg_right h4 (nn _)) a2
    have b3 : 4 * S x (k + 5) ≤ S x (k + 7) := le_trans (mul_le_mul_of_nonneg_right h4 (nn _)) a3
    have c1 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx.le) (nn (k + 4))
    have c2 := mul_nonneg (by linarith : (0:ℝ) ≤ x ^ 2 - 4) (nn (k + 1))
    have := nn (k + 1)
    linarith

end Bic.BicTh

end

section

/-! Package Ana: comparison of energies without improper integrals.
`hh a X = X log (X^2 + a^2) + 2 |a| arctan (X / |a|) - 2 X` has derivative `log (X^2 + a^2)` and `hh a 0 = 0`. -/

namespace Bic.Ana
open Filter Topology Finset

noncomputable def hh (a X : ℝ) : ℝ := X * Real.log (X ^ 2 + a ^ 2) + 2 * |a| * Real.arctan (X / |a|) - 2 * X

theorem hh_zero (a : ℝ) : hh a 0 = 0 := by simp [hh]

theorem hh_deriv (a : ℝ) {X : ℝ} (hX : 0 < X) : HasDerivAt (hh a) (Real.log (X ^ 2 + a ^ 2)) X := by
  have hp : 0 < X ^ 2 + a ^ 2 := by positivity
  have h1 : HasDerivAt (fun X : ℝ => X ^ 2 + a ^ 2) (2 * X) X := by simpa using (hasDerivAt_pow 2 X).add_const (a ^ 2)
  have h2 := (hasDerivAt_id X).mul (h1.log hp.ne')
  have h3 := (((hasDerivAt_id X).div_const |a|).arctan).const_mul (2 * |a|)
  have h4 := (h2.add h3).sub ((hasDerivAt_id X).const_mul 2)
  refine h4.congr_deriv ?_
  rcases eq_or_ne a 0 with rfl | ha
  · simp; field_simp; ring
  · have ha' : |a| ≠ 0 := abs_ne_zero.2 ha
    have e : (1 : ℝ) + (X / |a|) ^ 2 = (X ^ 2 + a ^ 2) / a ^ 2 := by
      rw [div_pow, sq_abs]; field_simp; ring
    simp only [id, e]
    field_simp
    ring

theorem hh_cont (a : ℝ) : ContinuousOn (hh a) (Set.Ici 0) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have : hh 0 = fun X => 2 * (X * Real.log X) - 2 * X := by
      funext X; simp [hh, Real.log_pow]; ring
    rw [this]
    exact ((Real.continuous_mul_log.const_mul 2).sub (continuous_const.mul continuous_id)).continuousOn
  · have hp : ∀ X : ℝ, X ^ 2 + a ^ 2 ≠ 0 := fun X => by positivity
    unfold hh
    refine Continuous.continuousOn ?_
    exact ((continuous_id.mul (Continuous.log (by fun_prop) hp)).add
      (continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const _)))).sub (by fun_prop)

/-- the part of `hh` that converges at infinity -/
noncomputable def kk (a X : ℝ) : ℝ := X * Real.log (1 + a ^ 2 / X ^ 2) + 2 * |a| * Real.arctan (X / |a|)

theorem hh_eq (a : ℝ) {X : ℝ} (hX : 0 < X) : hh a X = kk a X + (X * Real.log (X ^ 2) - 2 * X) := by
  have : X ^ 2 + a ^ 2 = X ^ 2 * (1 + a ^ 2 / X ^ 2) := by field_simp
  rw [hh, kk, this, Real.log_mul (by positivity) (by positivity)]; ring

theorem kk_lim (a : ℝ) : Tendsto (kk a) atTop (𝓝 (Real.pi * |a|)) := by
  have h1 : Tendsto (fun X : ℝ => X * Real.log (1 + a ^ 2 / X ^ 2)) atTop (𝓝 0) := by
    have hu : Tendsto (fun X : ℝ => a ^ 2 / X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with X hX
      exact mul_nonneg hX.le (Real.log_nonneg (by have : 0 ≤ a ^ 2 / X ^ 2 := by positivity
                                                  linarith))
    · filter_upwards [eventually_gt_atTop 0] with X hX
      have : Real.log (1 + a ^ 2 / X ^ 2) ≤ a ^ 2 / X ^ 2 := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + a ^ 2 / X ^ 2 by positivity); linarith
      calc X * Real.log (1 + a ^ 2 / X ^ 2) ≤ X * (a ^ 2 / X ^ 2) := mul_le_mul_of_nonneg_left this hX.le
        _ = a ^ 2 / X := by field_simp
  have h2 : Tendsto (fun X : ℝ => 2 * |a| * Real.arctan (X / |a|)) atTop (𝓝 (Real.pi * |a|)) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have h : Tendsto (fun X : ℝ => Real.arctan (X / |a|)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const (abs_pos.2 ha))
      have := h.const_mul (2 * |a|)
      rwa [show 2 * |a| * (Real.pi / 2) = Real.pi * |a| by ring] at this
  have := h1.add h2
  rw [zero_add] at this
  exact this

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- comparison of absolute sums from the pointwise comparison of products -/
theorem compare (s : ι → ℝ) (r : κ → ℝ) (hc : Fintype.card ι = Fintype.card κ)
    (h : ∀ x : ℝ, 0 < x → ∏ i, (x ^ 2 + s i ^ 2) ≤ ∏ i, (x ^ 2 + r i ^ 2)) :
    ∑ i, |s i| ≤ ∑ i, |r i| ∧
      ((∀ x : ℝ, 0 < x → ∏ i, (x ^ 2 + s i ^ 2) < ∏ i, (x ^ 2 + r i ^ 2)) → ∑ i, |s i| < ∑ i, |r i|) := by
  set g : ℝ → ℝ := fun X => ∑ i, hh (r i) X - ∑ i, hh (s i) X with hg
  have gd : ∀ X, 0 < X → HasDerivAt g (∑ i, Real.log (X ^ 2 + r i ^ 2) - ∑ i, Real.log (X ^ 2 + s i ^ 2)) X := fun X hX =>
    (HasDerivAt.fun_sum fun i _ => hh_deriv (r i) hX).sub (HasDerivAt.fun_sum fun i _ => hh_deriv (s i) hX)
  have gl : ∀ X, 0 < X → ∑ i, Real.log (X ^ 2 + r i ^ 2) - ∑ i, Real.log (X ^ 2 + s i ^ 2)
      = Real.log (∏ i, (X ^ 2 + r i ^ 2)) - Real.log (∏ i, (X ^ 2 + s i ^ 2)) := fun X hX => by
    rw [Real.log_prod (fun i _ => by positivity), Real.log_prod (fun i _ => by positivity)]
  have gc : ContinuousOn g (Set.Ici 0) :=
    (continuousOn_finsetSum _ fun i _ => hh_cont (r i)).sub (continuousOn_finsetSum _ fun i _ => hh_cont (s i))
  have g0 : g 0 = 0 := by simp [hg, hh_zero]
  have glim : Tendsto g atTop (𝓝 (Real.pi * ∑ i, |r i| - Real.pi * ∑ i, |s i|)) := by
    have : Tendsto (fun X => ∑ i, kk (r i) X - ∑ i, kk (s i) X) atTop
        (𝓝 (∑ i, Real.pi * |r i| - ∑ i, Real.pi * |s i|)) :=
      (tendsto_finsetSum _ fun i _ => kk_lim (r i)).sub (tendsto_finsetSum _ fun i _ => kk_lim (s i))
    rw [← mul_sum, ← mul_sum] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with X hX
    simp only [hg, hh_eq _ hX, sum_add_distrib, sum_const, card_univ, hc]
    ring
  have hpos : ∀ X, 0 < X → 0 < ∏ i, (X ^ 2 + s i ^ 2) := fun X hX => prod_pos fun i _ => by positivity
  constructor
  · have mono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) gc ?_ ?_
      · rw [interior_Ici]; exact fun X hX => (gd X hX).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]; intro X hX
        rw [(gd X hX).deriv, gl X hX, sub_nonneg]
        exact Real.log_le_log (hpos X hX) (h X hX)
    have : 0 ≤ Real.pi * ∑ i, |r i| - Real.pi * ∑ i, |s i| := by
      refine ge_of_tendsto glim ?_
      filter_upwards [eventually_ge_atTop 0] with X hX
      rw [← g0]; exact mono (Set.self_mem_Ici) hX hX
    rw [← mul_sub] at this
    linarith [nonneg_of_mul_nonneg_right this Real.pi_pos]
  · intro hs
    have mono : StrictMonoOn g (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) gc ?_
      rw [interior_Ici]; intro X hX
      rw [(gd X hX).deriv, gl X hX, sub_pos]
      exact Real.log_lt_log (hpos X hX) (hs X hX)
    have h1 : 0 < g 1 := by rw [← g0]; exact mono Set.self_mem_Ici (Set.mem_Ici.2 zero_le_one) zero_lt_one
    have : g 1 ≤ Real.pi * ∑ i, |r i| - Real.pi * ∑ i, |s i| := by
      refine ge_of_tendsto glim ?_
      filter_upwards [eventually_ge_atTop 1] with X hX
      exact mono.monotoneOn (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 (zero_le_one.trans hX)) hX
    have h2 : 0 < Real.pi * (∑ i, |r i| - ∑ i, |s i|) := by rw [mul_sub]; linarith
    linarith [(mul_pos_iff_of_pos_left Real.pi_pos).1 h2]

/-! ## Matrices -/

/-- `det (x + i A)` has square modulus `prod (x^2 + eig^2)` -/
theorem det_eig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (x : ℝ) :
    Complex.normSq (Matrix.det ((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • A.map (algebraMap ℝ ℂ)))
      = ∏ i, (x ^ 2 + hA.eigenvalues i ^ 2) := by
  have hc : (A.map (algebraMap ℝ ℂ)).charpoly = ∏ i, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) := by
    rw [Matrix.charpoly_map, hA.charpoly_eq, Polynomial.map_prod]
    simp
  have h1 : (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • A.map (algebraMap ℝ ℂ)
      = (-Complex.I) • (Matrix.scalar (Fin n) (Complex.I * x) - A.map (algebraMap ℝ ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, smul_eq_mul]
      linear_combination (x : ℂ) * Complex.I_mul_I
    · simp [h, Matrix.diagonal]
  rw [h1, Matrix.det_smul, ← Matrix.eval_charpoly, hc, Polynomial.eval_prod, map_mul, map_pow, map_prod]
  simp only [Complex.normSq_neg, Complex.normSq_I, one_pow, one_mul]
  refine prod_congr rfl fun i _ => ?_
  simp [Complex.normSq_apply]; ring

theorem energy_eig {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hA : (G.adjMatrix ℝ).IsHermitian) :
    energy G = ∑ i, |hA.eigenvalues i| := by
  unfold energy
  have : (G.adjMatrix ℝ).charpoly.roots = univ.val.map hA.eigenvalues := by
    simpa using hA.roots_charpoly_eq_eigenvalues
  convert congrArg (fun m : Multiset ℝ => (m.map fun x => |x|).sum) this using 1
  · congr!
  · rw [Multiset.map_map]; rfl

theorem W_eig {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hA : (G.adjMatrix ℝ).IsHermitian) (x : ℝ) :
    Complex.normSq (W G univ x) = ∏ i, (x ^ 2 + hA.eigenvalues i ^ 2) := by
  rw [← det_eig _ hA x]
  congr 1
  unfold W
  refine Eq.trans ?_ (Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv (fun i : Fin n => mem_univ i)) _)
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.submatrix_apply, Equiv.subtypeUnivEquiv_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, SimpleGraph.adjMatrix_apply, Matrix.one_apply, smul_eq_mul, Subtype.ext_iff]
  by_cases h : (i : Fin n) = j
  · have h' : ¬ G.Adj (i : Fin n) j := h ▸ G.irrefl
    rw [if_pos h, if_pos h, if_neg h', map_zero, mul_one, mul_zero, add_zero]
  · by_cases h' : G.Adj (i : Fin n) j
    · rw [if_neg h, if_neg h, if_pos h', if_pos h', map_one, mul_one, mul_zero, zero_add]
    · rw [if_neg h, if_neg h, if_neg h', if_neg h', map_zero, mul_zero, mul_zero, add_zero]

theorem coulson1 : Coulson1 := by
  classical
  intro n G H h
  have hG : (G.adjMatrix ℝ).IsHermitian := G.isSymm_adjMatrix
  have hH : (H.adjMatrix ℝ).IsHermitian := H.isSymm_adjMatrix
  rw [energy_eig G hG, energy_eig H hH]
  have h' : ∀ x : ℝ, 0 < x → ∏ i, (x ^ 2 + hG.eigenvalues i ^ 2) < ∏ i, (x ^ 2 + hH.eigenvalues i ^ 2) := fun x hx => by
    rw [← W_eig G hG, ← W_eig H hH]; exact h x hx
  exact (compare _ _ rfl fun x hx => (h' x hx).le).2 h'

/-- the numbers `a` (four) and `b` (three, and 0) of the weights -/
noncomputable def wa : Fin 4 → Fin 4 → ℝ
  | 0 => ![48 / 200, 62 / 200, 356 / 200, 356 / 200]
  | 1 => ![36 / 200, 53 / 200, 163 / 200, 319 / 200]
  | 2 => ![23 / 200, 49 / 200, 246 / 200, 246 / 200]
  | 3 => ![191 / 1000, 361 / 1000, 1803 / 1000, 1792 / 1000]
noncomputable def wb : Fin 4 → Fin 4 → ℝ
  | 0 => ![0, 149 / 200, 273 / 200, 401 / 200]
  | 1 => ![0, 125 / 200, 135 / 200, 312 / 200]
  | 2 => ![0, 142 / 200, 142 / 200, 286 / 200]
  | 3 => ![0, 678 / 1000, 1469 / 1000, 2001 / 1000]

theorem weight (k : Fin 4) : ∑ i, |wa k i| < ∑ i, |wb k i| ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x, wn k x = C * ∏ i, (x ^ 2 + wa k i ^ 2) ∧ wd k x = C * ∏ i, (x ^ 2 + wb k i ^ 2) := by
  fin_cases k
  · refine ⟨by simp [Fin.sum_univ_four, wa, wb, abs_of_pos]; norm_num [abs_of_pos], 40000 ^ 4, by norm_num, fun x => ?_⟩
    constructor <;> simp [Fin.prod_univ_four, wa, wb, wn, wd] <;> ring
  · refine ⟨by simp [Fin.sum_univ_four, wa, wb, abs_of_pos]; norm_num [abs_of_pos], 40000 ^ 4, by norm_num, fun x => ?_⟩
    constructor <;> simp [Fin.prod_univ_four, wa, wb, wn, wd] <;> ring
  · refine ⟨by simp [Fin.sum_univ_four, wa, wb, abs_of_pos]; norm_num [abs_of_pos], 40000 ^ 4, by norm_num, fun x => ?_⟩
    constructor <;> simp [Fin.prod_univ_four, wa, wb, wn, wd] <;> ring
  · refine ⟨by simp [Fin.sum_univ_four, wa, wb, abs_of_pos]; norm_num [abs_of_pos], 1000000 ^ 4, by norm_num, fun x => ?_⟩
    constructor <;> simp [Fin.prod_univ_four, wa, wb, wn, wd] <;> ring

theorem coulson2 : Coulson2 := by
  classical
  intro n G H k h
  have hG : (G.adjMatrix ℝ).IsHermitian := G.isSymm_adjMatrix
  have hH : (H.adjMatrix ℝ).IsHermitian := H.isSymm_adjMatrix
  rw [energy_eig G hG, energy_eig H hH]
  obtain ⟨hw, C, hC, hx⟩ := weight k
  have := (compare (Sum.elim hG.eigenvalues (wb k)) (Sum.elim hH.eigenvalues (wa k)) rfl fun x h0 => by
    have h1 := h x h0
    rw [W_eig G hG, W_eig H hH, (hx x).1, (hx x).2, mul_assoc, mul_assoc] at h1
    have h2 := le_of_mul_le_mul_left h1 hC
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
    linarith).1
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at this
  linarith

end Bic.Ana

end

section

/-! The theorem from the interfaces. -/

namespace Bic
open Finset

/-- all interfaces used here -/
structure All : Prop where
  c1 : Coulson1
  c2 : Coulson2
  core2 : CoreTwo
  coreT : CoreTheta
  hom : StructHom
  grow : Grow
  edges : ModelEdges
  piso : PIso
  l2 : LTwo
  l33 : L33
  l66 : L66
  lt : LTheta
  ltx : LThetaX
  i1 : ITwoEE
  i2 : ITwoN
  i3 : ITwoO
  i4 : ITT
  i5 : ITheta
  i6 : IThetaX

theorem sq_le_of_abs {a A : ℝ} (h : |a| ≤ A) : a ^ 2 ≤ A ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2

theorem nsq (z : ℂ) : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by rw [Complex.normSq_apply]; ring

theorem S_nonneg {x : ℝ} (hx : 0 < x) : ∀ j, 0 ≤ S x j
  | 0 => by simp [S]
  | 1 => by simp [S]
  | (j + 2) => by have := S_nonneg hx j; have := S_nonneg hx (j + 1); simp only [S]; positivity

theorem wd_nonneg (k : Fin 4) (x : ℝ) : 0 ≤ wd k x := by fin_cases k <;> simp only [wd] <;> positivity

theorem om6 : om 6 = 1 := by
  have h : (-Complex.I) ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num
  rw [om, h, neg_neg]

theorem F_nonneg {n : ℕ} {x : ℝ} (hx : 0 < x) : 0 ≤ F n x := by
  have := S_nonneg hx (n + 2); have := S_nonneg hx 6; have := S_nonneg hx (n - 4); have := S_nonneg hx (n - 10)
  simp only [F]; positivity

theorem twoW66 (n : ℕ) (x : ℝ) : twoW 6 6 (n + 2) x = (F n x : ℂ) := by
  simp only [twoW, zc, om6, F, show n + 2 - 6 = n - 4 by omega, show n - 4 - 6 = n - 10 by omega]
  push_cast; ring

theorem twA66 (n : ℕ) (x : ℝ) : twA 6 6 n x = F n x := by
  simp only [twA, zp, f2, g2, F, show n + 2 - 6 = n - 4 by omega, show n - 4 - 6 = n - 10 by omega]
  norm_num; ring

theorem twB_even {r s n : ℕ} (hr : r % 2 = 0) (hs : s % 2 = 0) (x : ℝ) : twB r s n x = 0 := by
  simp [twB, g2, hr, hs]

theorem energy_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) : energy G = energy H := by
  classical
  have : (G.adjMatrix ℝ) = (H.adjMatrix ℝ).submatrix e.toEquiv e.toEquiv := by
    ext i j
    have h := e.map_rel_iff (a := i) (b := j)
    simp only [Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
    exact if_congr h.symm rfl rfl
  unfold energy
  rw [show (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly by
    rw [this]; exact Matrix.charpoly_reindex e.toEquiv.symm (H.adjMatrix ℝ)]

section
variable (A : All)
include A

/-- the value of `P n` -/
theorem W_P {n : ℕ} (hn : 13 ≤ n) {x : ℝ} (hx : 0 < x) : W (P n) univ x = (F n x : ℂ) := by
  obtain ⟨e⟩ := A.piso n hn
  have h := (A.core2 (Fin n) (P n) 6 6 (by norm_num) (by norm_num)).2 (n - 11) (by omega) e.toEmbedding
  have hu : rng e.toEmbedding = (univ : Finset (Fin n)) := by
    ext v; simp only [mem_map, mem_univ, true_and, iff_true]; exact ⟨e.symm v, by simp⟩
  rw [hu] at h
  rw [h.2.2.2.1 x hx, card_univ, Fintype.card_fin, twoW66]

theorem win_lt {n : ℕ} (hn : 13 ≤ n) {G : SimpleGraph (Fin n)}
    (h : ∀ x : ℝ, 0 < x → (W G univ x).re ^ 2 + (W G univ x).im ^ 2 < F n x ^ 2) : energy G < energy (P n) := by
  refine A.c1 n G (P n) fun x hx => ?_
  rw [nsq, W_P A hn hx, Complex.normSq_ofReal, ← sq]; exact h x hx

theorem win_wt {n : ℕ} (hn : 13 ≤ n) {G : SimpleGraph (Fin n)} (k : Fin 4)
    (h : ∀ x : ℝ, 0 < x → wd k x * ((W G univ x).re ^ 2 + (W G univ x).im ^ 2) ≤ wn k x * F n x ^ 2) :
    energy G < energy (P n) := by
  refine A.c2 n G (P n) k fun x hx => ?_
  rw [nsq, W_P A hn hx, Complex.normSq_ofReal, ← sq]; exact h x hx

theorem win_beat {n : ℕ} (hn : 13 ≤ n) {G : SimpleGraph (Fin n)} {a b : ℝ → ℝ} (hb : Beat n a b)
    (h : ∀ x : ℝ, 0 < x → |(W G univ x).re| ≤ a x ∧ |(W G univ x).im| ≤ b x) : energy G < energy (P n) := by
  have key : ∀ x : ℝ, 0 < x → (W G univ x).re ^ 2 + (W G univ x).im ^ 2 ≤ a x ^ 2 + b x ^ 2 := fun x hx =>
    add_le_add (sq_le_of_abs (h x hx).1) (sq_le_of_abs (h x hx).2)
  rcases hb with hb | ⟨k, hb⟩
  · exact win_lt A hn fun x hx => (key x hx).trans_lt (hb x hx)
  · exact win_wt A hn k fun x hx => (mul_le_mul_of_nonneg_left (key x hx) (wd_nonneg k x)).trans (hb x hx)

/-- two cycles, with trees -/
theorem two_case {n : ℕ} (hn : n = 14 ∨ 16 ≤ n) {G : SimpleGraph (Fin n)} {K : Finset (Fin n)} {r s : ℕ} (hrs : r ≤ s)
    (hK : IsTwo G K r s) (hP : Peel G K univ) (hne : r = 6 → s = 6 → K ≠ univ) : energy G < energy (P n) := by
  have h13 : 13 ≤ n := by omega
  have hc : K.card ≤ n := by simpa using card_le_univ K
  obtain ⟨h3r, h3s, hle, -, -⟩ := id hK
  have hle' : r + s ≤ n + 1 := by omega
  have L := A.l2 (Fin n) G K univ r s hK hP
  simp only [card_univ, Fintype.card_fin] at L
  by_cases h66 : r = 6 ∧ s = 6
  · obtain ⟨rfl, rfl⟩ := h66
    refine win_lt A h13 fun x hx => ?_
    have h1 := A.l66 (Fin n) G K univ hK hP (hne rfl rfl) x hx
    have h2 := (L x hx).2
    simp only [card_univ, Fintype.card_fin] at h1
    rw [twA66] at h1
    rw [twB_even rfl rfl] at h2
    rw [abs_nonpos_iff.1 h2]
    have := sq_lt_sq' (abs_lt.1 h1).1 (abs_lt.1 h1).2
    simpa using this
  by_cases h33 : r = 3 ∧ s = 3
  · obtain ⟨rfl, rfl⟩ := h33
    have L3 := A.l33 (Fin n) G K univ hK hP
    simp only [card_univ, Fintype.card_fin] at L3
    have hi : ∀ x : ℝ, 0 < x → (W G univ x).im ^ 2 ≤ twB 3 3 n x ^ 2 := fun x hx => sq_le_of_abs (L x hx).2
    -- squares of the real part
    have hre : ∀ x : ℝ, 0 < x → (W G univ x).re ^ 2 ≤ ttM n x ^ 2 + (4 * S x (n - 4)) ^ 2 ∨
        (2 ≤ x ∧ (W G univ x).re ^ 2 ≤ ttD n x ^ 2) := by
      intro x hx
      obtain ⟨a, b, c⟩ := L3 x hx
      rcases le_total x 2 with h2 | h2
      · left
        rcases le_total 0 (W G univ x).re with h0 | h0
        · nlinarith [a h2, sq_nonneg (4 * S x (n - 4))]
        · nlinarith [sq_nonneg (ttM n x), S_nonneg hx (n - 4)]
      · right
        refine ⟨h2, ?_⟩
        have := (A.i4 n (by omega) (by omega) x hx).2.2 h2
        exact sq_le_sq' (by linarith) (b h2)
    rcases Nat.mod_two_eq_zero_or_one n with he | he
    · refine win_lt A h13 fun x hx => ?_
      have I := (A.i4 n (by omega) (by omega) x hx).1 he
      rcases hre x hx with h | ⟨h2, h⟩
      · linarith [hi x hx, I.1]
      · linarith [hi x hx, I.2 h2]
    · refine win_wt A h13 2 fun x hx => ?_
      have I := (A.i4 n (by omega) (by omega) x hx).2.1 he
      rcases hre x hx with h | ⟨h2, h⟩
      · exact (mul_le_mul_of_nonneg_left (by linarith [hi x hx]) (wd_nonneg 2 x)).trans I.1
      · exact (mul_le_mul_of_nonneg_left (by linarith [hi x hx]) (wd_nonneg 2 x)).trans (I.2 h2)
  refine win_beat A h13 ?_ L
  by_cases hee : r % 2 = 0 ∧ s % 2 = 0
  · left
    intro x hx
    have h1 := A.i1 n r s (by omega) h3r hrs hle' hee.1 hee.2 h66 x hx
    have h0 : 0 ≤ twA r s n x := (abs_nonneg _).trans (L x hx).1
    show twA r s n x ^ 2 + twB r s n x ^ 2 < F n x ^ 2
    rw [twB_even hee.1 hee.2]
    nlinarith
  have ho : r % 2 = 1 ∨ s % 2 = 1 := by omega
  rcases Nat.mod_two_eq_zero_or_one n with he | he
  · exact Or.inl (A.i2 n r s (by omega) he h3r hrs hle' ho h33)
  · exact Or.inr (A.i3 n r s (by omega) he h3r hrs hle' ho h33)

theorem theta_case {n : ℕ} (hn : n = 14 ∨ 16 ≤ n) {G : SimpleGraph (Fin n)} {K : Finset (Fin n)} {a b c : ℕ}
    (hK : IsTheta G K a b c) (hP : Peel G K univ) : energy G < energy (P n) := by
  have hc : K.card ≤ n := by simpa using card_le_univ K
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := id hK
  by_cases hx : Exc a b c
  · have L := A.ltx (Fin n) G K univ a b c hK hx hP
    simp only [card_univ, Fintype.card_fin] at L
    exact win_beat A (by omega) (A.i6 n a b c (by omega) (by omega) hx) L
  · have L := A.lt (Fin n) G K univ a b c hK hP
    simp only [card_univ, Fintype.card_fin] at L
    exact win_beat A (by omega) (A.i5 n a b c (by omega) (by omega) h1 h2 h3 h4 (by omega) hx) L

theorem strict {n : ℕ} (hn : n = 14 ∨ 16 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected) (hE : G.edgeSet.ncard = n + 1) :
    energy G < energy (P n) ∨ Nonempty (G ≃g P n) := by
  rcases A.hom n G hG hE with ⟨r, s, h3, hrs, φ, hφ⟩ | ⟨r, s, d, h3, hrs, hd, φ, hφ⟩ | ⟨a, b, c, h1, h2, h3, h4, φ, hφ⟩
  · obtain ⟨ψ, hψ⟩ := A.grow n G hG hE _ _ (A.edges.1 r s h3 (h3.trans hrs)) φ hφ
    left
    refine two_case A hn hrs ((A.core2 _ G r s h3 (h3.trans hrs)).1 ψ) hψ ?_
    rintro rfl rfl hu
    have := congrArg card hu
    simp [Fin.sum_univ_two] at this
    omega
  · obtain ⟨ψ, hψ⟩ := A.grow n G hG hE _ _ (A.edges.2.1 r s d h3 (h3.trans hrs) hd) φ hφ
    by_cases hx : r = 6 ∧ s = 6 ∧ rng ψ = univ
    · obtain ⟨rfl, rfl, hu⟩ := hx
      right
      have hs : Function.Surjective ψ := fun v => by
        have : v ∈ rng ψ := hu ▸ mem_univ v
        simpa using this
      have hcard := congrArg card hu
      simp [Fin.sum_univ_three] at hcard
      obtain rfl : d = n - 11 := by omega
      obtain ⟨e⟩ := A.piso n (by omega)
      exact ⟨(RelIso.ofSurjective ψ hs).symm.trans e⟩
    · left
      exact two_case A hn hrs ((A.core2 _ G r s h3 (h3.trans hrs)).2 d hd ψ) hψ fun h6 h6' hu => hx ⟨h6, h6', hu⟩
  · obtain ⟨ψ, hψ⟩ := A.grow n G hG hE _ _ (A.edges.2.2 a b c h1 h4 (h4.trans h3)) φ hφ
    left
    exact theta_case A hn (A.coreT _ G a b c h1 h2 h3 h4 ψ) hψ

/-- the statement -/
theorem final : ∀ n : ℕ, (n = 14 ∨ 16 ≤ n) → ∀ G : SimpleGraph (Fin n), G.Connected →
    G.edgeSet.ncard = n + 1 → energy G ≤ energy (P n) ∧ (energy G = energy (P n) → Nonempty (G ≃g P n)) := by
  intro n hn G hG hE
  rcases strict A hn G hG hE with h | ⟨⟨e⟩⟩
  · exact ⟨h.le, fun h' => absurd h' h.ne⟩
  · exact ⟨(energy_iso e).le, fun _ => ⟨e⟩⟩
end

end Bic

end

theorem OMA.solution : type_of% @OMA.S_bicyclic_graph_maximal_energy.main :=
  Bic.final (Bic.All.mk
    Bic.Ana.coulson1
    Bic.Ana.coulson2
    (Bic.Core.coreTwo Bic.BicW.wEmb Bic.BicW.peelCoreI Bic.BicVal.valCyc Bic.BicVal.valTwo)
    (Bic.Core.coreTheta Bic.BicW.wEmb Bic.BicW.peelCoreI Bic.BicVal.valCyc Bic.BicVal.valTheta)
    Bic.Hom.structHom
    Bic.Grow.grow
    Bic.Grow.modelEdges
    Bic.Grow.pIso
    (Bic.BicLeaf.lTwo Bic.BicW.wLeaf Bic.BicW.wIsol Bic.BicW.wDisj Bic.BicW.peelSubI Bic.BicW.peelTransI)
    (Bic.BicLeaf.l33 Bic.BicW.wLeaf Bic.BicW.wIsol Bic.BicW.wDisj Bic.BicW.peelSubI Bic.BicW.peelTransI)
    (Bic.BicLeaf.l66 Bic.BicW.wLeaf Bic.BicW.wIsol Bic.BicW.wDisj Bic.BicW.peelSubI Bic.BicW.peelTransI)
    (Bic.BicLeaf.lTheta Bic.BicW.wLeaf Bic.BicW.wIsol Bic.BicW.peelSubI Bic.BicW.peelTransI)
    (Bic.BicLeaf.lThetaX Bic.BicW.wLeaf Bic.BicW.wIsol Bic.BicW.peelSubI Bic.BicW.peelTransI)
    Bic.BicEven.ee
    Bic.BicEven.nn
    Bic.BicOdd.two_odd
    Bic.BicTh.itt
    Bic.BicTh.itheta
    Bic.BicTh.ithetaX)
