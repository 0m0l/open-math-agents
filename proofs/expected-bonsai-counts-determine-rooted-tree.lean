import OMAStatements.S_expected_bonsai_counts_determine_rooted_tree

-- Source: https://github.com/SohaibAli9/math-research (MIT License, Copyright (c) 2026 Sohaib Ali)
-- Adapted from lean/Bonsai69/{Spec,Poly,TreeDef,PermCount,Combinatorics,Embed,Main}.lean
-- Disproves Conjecture 6.9 of Lillo and Rosas (arXiv:2612.18870v1) using the explicit 134-vertex
-- unrooted tree with two adjacent choices of root having identical expected bonsai counts for all m.

open scoped BigOperators
open Polynomial

namespace Bonsai69Disproof

open scoped BigOperators

/-- A finite rooted tree on `Fin n` (with `n ≥ 1`), specified by a designated root and a
parent map fixing the root such that iterating `parent` reaches the root from every vertex. -/
structure RootedTree (n : ℕ) where
  root : Fin n
  parent : Fin n → Fin n
  parent_root : parent root = root
  reaches_root : ∀ v : Fin n, parent^[n] v = root

/-- Two rooted trees on `Fin n` are isomorphic if there is a bijection preserving roots
and parent relations. -/
def RootedIso {n : ℕ} (T₁ T₂ : RootedTree n) : Prop :=
  ∃ φ : Equiv.Perm (Fin n), φ T₁.root = T₂.root ∧ ∀ v : Fin n, φ (T₁.parent v) = T₂.parent (φ v)

/-- `u` is a strict ancestor of `v` in `T` if `u ≠ v` and `u` lies on the path from `v` to
the root of `T`. -/
def IsStrictAncestor {n : ℕ} (T : RootedTree n) (u v : Fin n) : Prop :=
  u ≠ v ∧ ∃ k : ℕ, k ≤ n ∧ T.parent^[k] v = u

instance instDecidableIsStrictAncestor {n : ℕ} (T : RootedTree n) (u v : Fin n) :
    Decidable (IsStrictAncestor T u v) := by
  unfold IsStrictAncestor
  infer_instance

/-- Under a bijective labeling `L : Equiv.Perm (Fin n)` (assigning each vertex a distinct
label in `0, ..., n - 1`, order-isomorphic to `1, ..., n`), vertex `v` is a *record* if its
label strictly exceeds the label of every strict ancestor of `v`. Every root is vacuously a
record. -/
def IsRecord {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n)) (v : Fin n) : Prop :=
  ∀ u : Fin n, IsStrictAncestor T u v → L u < L v

instance instDecidableIsRecord {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n)) (v : Fin n) :
    Decidable (IsRecord T L v) := by
  unfold IsRecord
  infer_instance

/-- Cutting the edge between each non-root record and its parent produces a forest where
each record becomes its own component root and every non-record retains its parent. -/
def cutParent {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n)) (v : Fin n) : Fin n :=
  if IsRecord T L v then v else T.parent v

/-- The unique record at the root of the bonsai tree containing `w`. -/
def bonsaiRoot {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n)) (w : Fin n) : Fin n :=
  (cutParent T L)^[n] w

/-- The bonsai tree (connected component after cutting above all non-root records) rooted at `v`. -/
def bonsaiComponent {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n)) (v : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun w => bonsaiRoot T L w = v)

/-- The number of bonsai trees of order `m` in the labeled rooted tree `(T, L)`. -/
def bonsaiCount {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n)) (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => IsRecord T L v ∧ (bonsaiComponent T L v).card = m)).card

/-- The expected number `E_m(T)` of bonsai trees of order `m` under a uniformly random
bijective labeling of `T`. -/
def expectedBonsaiCount {n : ℕ} (T : RootedTree n) (m : ℕ) : ℚ :=
  (∑ L : Equiv.Perm (Fin n), (bonsaiCount T L m : ℚ)) / (Nat.factorial n : ℚ)

/-- Two rooted trees share the same underlying unrooted tree with adjacent roots if their
undirected edge sets coincide and their roots are adjacent. -/
def SameUnrootedAdjacentRoots {n : ℕ} (T₁ T₂ : RootedTree n) : Prop :=
  T₁.root ≠ T₂.root ∧
  T₁.parent T₂.root = T₁.root ∧
  T₂.parent T₁.root = T₂.root ∧
  ∀ v : Fin n, v ≠ T₁.root → v ≠ T₂.root → T₁.parent v = T₂.parent v

/-- **Conjecture 6.9 of Lillo and Rosas (arXiv:2612.18870v1, p. 20):**
the sequence `m ↦ expectedBonsaiCount T m` is a complete invariant of rooted trees. -/
def LilloRosasConjecture6_9 : Prop :=
  ∀ {n : ℕ} (T₁ T₂ : RootedTree n),
    (∀ m : ℕ, expectedBonsaiCount T₁ m = expectedBonsaiCount T₂ m) → RootedIso T₁ T₂



open Polynomial

/-- Univariate polynomials in `z` over `ℚ`. -/
abbrev ZPoly := Polynomial ℚ

/-- Bivariate polynomials in `(p, z)` represented as `(ℚ[z])[p]`. -/
abbrev PZPoly := Polynomial ZPoly

/-- The indeterminate `p`. -/
noncomputable def pVar : PZPoly := Polynomial.X

/-- The boundary indeterminate `y = 1 - p`. -/
noncomputable def yVar : PZPoly := 1 - Polynomial.X

/-- The size indeterminate `z` embedded into `(ℚ[z])[p]`. -/
noncomputable def zVar : PZPoly := Polynomial.C Polynomial.X

/-- The inclusion indeterminate `x = z * p`. -/
noncomputable def xVar : PZPoly := zVar * pVar

/-- Inductive finite rooted trees (a root with a list of child subtrees). -/
inductive RTree : Type where
  | node (children : List RTree) : RTree

/- Number of vertices in a rooted tree and a rooted forest. -/
mutual
  def RTree.size : RTree → ℕ
    | .node cs => 1 + RForest.size cs

  def RForest.size : List RTree → ℕ
    | [] => 0
    | t :: ts => t.size + RForest.size ts
end

lemma RForest.size_append (f g : List RTree) :
    RForest.size (f ++ g) = RForest.size f + RForest.size g := by
  induction f with
  | nil => simp [RForest.size]
  | cons t ts ih => simp [RForest.size, ih, Nat.add_assoc]

/- Root-percolation polynomial `P_F(z*p, 1-p)` and scaled record polynomial `D'_F = D_F(z*p, 1-p)/p`. -/
mutual
  noncomputable def P_tree : RTree → PZPoly
    | .node cs => yVar + xVar * P_forest cs

  noncomputable def P_forest : List RTree → PZPoly
    | [] => 1
    | t :: ts => P_tree t * P_forest ts
end

mutual
  noncomputable def D'_tree : RTree → PZPoly
    | .node cs => zVar * P_forest cs + pVar * D'_forest cs

  noncomputable def D'_forest : List RTree → PZPoly
    | [] => 0
    | t :: ts => D'_tree t + D'_forest ts
end

lemma P_forest_append (f g : List RTree) :
    P_forest (f ++ g) = P_forest f * P_forest g := by
  induction f with
  | nil => simp [P_forest]
  | cons t ts ih => simp [P_forest, ih, mul_assoc]

lemma D'_forest_append (f g : List RTree) :
    D'_forest (f ++ g) = D'_forest f + D'_forest g := by
  induction f with
  | nil => simp [D'_forest]
  | cons t ts ih => simp [D'_forest, ih, add_assoc]

/-! ### Purely rational Beta linear functional -/

/-- Rational integration on `[0, 1]` with respect to `p`: sends `∑ k, c_k p^k` to
`∑ k, (1 / (k + 1)) • c_k`. -/
noncomputable def betaInt (f : PZPoly) : ZPoly :=
  f.sum fun k c => ((1 : ℚ) / ((k + 1 : ℕ) : ℚ)) • c

lemma betaInt_zero : betaInt 0 = 0 := by
  simp [betaInt]

lemma betaInt_add (f g : PZPoly) : betaInt (f + g) = betaInt f + betaInt g := by
  unfold betaInt
  refine Polynomial.sum_add_index _ _ _ (fun k => ?_) (fun k a b => ?_)
  · simp
  · rw [smul_add]

lemma betaInt_neg (f : PZPoly) : betaInt (-f) = -betaInt f := by
  have h := betaInt_add f (-f)
  rw [add_neg_cancel, betaInt_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma betaInt_sub (f g : PZPoly) : betaInt (f - g) = betaInt f - betaInt g := by
  rw [sub_eq_add_neg, betaInt_add, betaInt_neg, ← sub_eq_add_neg]

lemma betaInt_C_mul (q : ZPoly) (f : PZPoly) : betaInt (Polynomial.C q * f) = q * betaInt f := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [mul_add, betaInt_add, ih₁, ih₂, betaInt_add, mul_add]
  | monomial n c =>
    rw [Polynomial.C_mul_monomial]
    simp only [betaInt]
    by_cases hq : q * c = 0
    · rw [hq, Polynomial.monomial_zero_right, Polynomial.sum_zero_index]
      by_cases hc : c = 0
      · simp [hc]
      · rw [Polynomial.sum_monomial_index _ _ (by simp)]
        rw [mul_smul_comm, hq, smul_zero]
    · have hc : c ≠ 0 := by intro h; apply hq; simp [h]
      rw [Polynomial.sum_monomial_index _ _ (by simp)]
      rw [Polynomial.sum_monomial_index _ _ (by simp)]
      rw [mul_smul_comm]

lemma betaInt_monomial (k : ℕ) (c : ZPoly) :
    betaInt (Polynomial.monomial k c) = ((1 : ℚ) / ((k + 1 : ℕ) : ℚ)) • c := by
  unfold betaInt
  exact Polynomial.sum_monomial_index _ _ (by simp)

lemma betaInt_X_pow (a : ℕ) :
    betaInt ((Polynomial.X : PZPoly) ^ a) = Polynomial.C ((1 : ℚ) / ((a + 1 : ℕ) : ℚ)) := by
  rw [Polynomial.X_pow_eq_monomial, betaInt_monomial]
  simp [Polynomial.smul_eq_C_mul]

/-- Exact Beta formula for `betaInt`: `∫_0^1 p^a (1 - p)^b dp = a! b! / (a + b + 1)!`. -/
theorem betaInt_pow_mul_one_sub_pow (a b : ℕ) :
    betaInt ((Polynomial.X : PZPoly) ^ a * (1 - Polynomial.X) ^ b) =
      Polynomial.C (((Nat.factorial a : ℚ) * (Nat.factorial b : ℚ)) /
        (Nat.factorial (a + b + 1) : ℚ)) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [betaInt_X_pow]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have ha : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : ((a : ℚ) + 1) ≠ 0 := by positivity
    field_simp
  | succ b ih =>
    have hsplit :
        (Polynomial.X : PZPoly) ^ a * (1 - Polynomial.X) ^ (b + 1) =
        (Polynomial.X : PZPoly) ^ a * (1 - Polynomial.X) ^ b -
        (Polynomial.X : PZPoly) ^ (a + 1) * (1 - Polynomial.X) ^ b := by
      ring
    rw [hsplit, betaInt_sub, ih a, ih (a + 1), ← map_sub]
    congr 1
    have h1 : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
    have h2 : a + 1 + b + 1 = (a + b + 1) + 1 := by omega
    rw [h1, h2, Nat.factorial_succ (a + b + 1), Nat.factorial_succ b, Nat.factorial_succ a]
    push_cast
    have hfa : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hfb : (Nat.factorial b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hfab : (Nat.factorial (a + b + 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b + 1))
    have hpos : ((a + b + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- The symmetry cancellation `∫_0^1 p^a (1 - p)^a (1 - 2p) dp = 0`. -/
theorem betaInt_symm_zero (a : ℕ) :
    betaInt ((Polynomial.X : PZPoly) ^ a * (1 - Polynomial.X) ^ a * (1 - 2 * Polynomial.X)) = 0 := by
  have hsplit :
      (Polynomial.X : PZPoly) ^ a * (1 - Polynomial.X) ^ a * (1 - 2 * Polynomial.X) =
      (Polynomial.X : PZPoly) ^ a * (1 - Polynomial.X) ^ (a + 1) -
      (Polynomial.X : PZPoly) ^ (a + 1) * (1 - Polynomial.X) ^ a := by
    ring
  rw [hsplit, betaInt_sub, betaInt_pow_mul_one_sub_pow, betaInt_pow_mul_one_sub_pow]
  have hidx : a + (a + 1) + 1 = a + 1 + a + 1 := by omega
  rw [hidx, mul_comm (Nat.factorial a : ℚ) (Nat.factorial (a + 1) : ℚ), sub_self]

/-! ### Sections 2, 3, and 4 of `PROOF.md`: explicit counterexample family -/

/-- A leaf `L = B(∅)`. -/
def leafT : RTree := .node []

/-- A two-vertex path `Q = B(L)`. -/
def path2T : RTree := .node [leafT]

/-- Input forests `H, S, T` parameterized by an arbitrary forest `K`. -/
def forestH (K : List RTree) : List RTree :=
  [leafT, .node (path2T :: K)]

def forestS (K : List RTree) : List RTree :=
  [leafT, leafT, .node (path2T :: K)]

def forestT (K : List RTree) : List RTree :=
  [path2T, .node (leafT :: leafT :: K)]

/-- The three seed forests `F₁, F₂, F₃` of order `6 + |K|`. -/
def seedF1 (K : List RTree) : List RTree := [.node (forestS K)]
def seedF2 (K : List RTree) : List RTree := [leafT, .node (forestH K)]
def seedF3 (K : List RTree) : List RTree := [.node (forestT K)]

lemma seedF1_size (K : List RTree) : RForest.size (seedF1 K) = 6 + RForest.size K := by
  simp [seedF1, forestS, leafT, path2T, RTree.size, RForest.size]; omega

lemma seedF2_size (K : List RTree) : RForest.size (seedF2 K) = 6 + RForest.size K := by
  simp [seedF2, forestH, leafT, path2T, RTree.size, RForest.size]; omega

lemma seedF3_size (K : List RTree) : RForest.size (seedF3 K) = 6 + RForest.size K := by
  simp [seedF3, forestT, leafT, path2T, RTree.size, RForest.size]; omega

/-- Cell `(i, j)` of the 3x3 forest array `G` parameterized by `C, E, K`.
For the primary family (`134 + 18k`), `C = [leafT]` and `E = []`. -/
def cellG (C E K : List RTree) (i j : Fin 3) : List RTree :=
  let Fj := match j with
    | ⟨0, _⟩ => seedF1 K
    | ⟨1, _⟩ => seedF2 K
    | ⟨2, _⟩ => seedF3 K
  match i with
  | ⟨0, _⟩ => Fj
  | ⟨1, _⟩ => [.node (C ++ Fj)]
  | ⟨2, _⟩ => [.node (E ++ Fj)]

/-- Branch `R_σ = B(G_{0,j0} ++ G_{1,j1} ++ G_{2,j2})`. -/
def branchR (C E K : List RTree) (j0 j1 j2 : Fin 3) : RTree :=
  .node (cellG C E K 0 j0 ++ cellG C E K 1 j1 ++ cellG C E K 2 j2)

/-- Even-parity forest `V_+` (permutations `012, 120, 201`). -/
def forestVPlus (C E K : List RTree) : List RTree :=
  [branchR C E K 0 1 2, branchR C E K 1 2 0, branchR C E K 2 0 1]

/-- Odd-parity forest `V_-` (permutations `021, 102, 210`). -/
def forestVMinus (C E K : List RTree) : List RTree :=
  [branchR C E K 0 2 1, branchR C E K 1 0 2, branchR C E K 2 1 0]

/-- The two halves `U_+ = B(V_+)` and `U_- = B(V_-)`. -/
def treeUPlus (C E K : List RTree) : RTree := .node (forestVPlus C E K)
def treeUMinus (C E K : List RTree) : RTree := .node (forestVMinus C E K)

/-- The two adjacent rootings `W_+ = B(U_- :: V_+)` and `W_- = B(U_+ :: V_-)` of the
same unrooted tree. -/
def treeWPlus (C E K : List RTree) : RTree := .node (treeUMinus C E K :: forestVPlus C E K)
def treeWMinus (C E K : List RTree) : RTree := .node (treeUPlus C E K :: forestVMinus C E K)

/-- Primary family (`134 + 18k`): `C = [leafT]`, `E = []`. -/
def WPlus (K : List RTree) : RTree := treeWPlus [leafT] [] K
def WMinus (K : List RTree) : RTree := treeWMinus [leafT] [] K

/-- Size of `treeWPlus C E K` and `treeWMinus C E K`. -/
lemma treeWPlus_size (C E K : List RTree) :
    (treeWPlus C E K).size = 134 + 18 * RForest.size K + 6 * (RForest.size C + RForest.size E) - 6 := by
  simp only [treeWPlus, treeUMinus, forestVPlus, forestVMinus, branchR, cellG,
    RTree.size, RForest.size, RForest.size_append, seedF1_size, seedF2_size, seedF3_size]
  omega

lemma treeWMinus_size (C E K : List RTree) :
    (treeWMinus C E K).size = 134 + 18 * RForest.size K + 6 * (RForest.size C + RForest.size E) - 6 := by
  simp only [treeWMinus, treeUPlus, forestVPlus, forestVMinus, branchR, cellG,
    RTree.size, RForest.size, RForest.size_append, seedF1_size, seedF2_size, seedF3_size]
  omega

lemma WPlus_size (K : List RTree) : (WPlus K).size = 134 + 18 * RForest.size K := by
  have h := treeWPlus_size [leafT] [] K
  simp only [RForest.size, leafT, RTree.size] at h
  exact h

lemma WMinus_size (K : List RTree) : (WMinus K).size = 134 + 18 * RForest.size K := by
  have h := treeWMinus_size [leafT] [] K
  simp only [RForest.size, leafT, RTree.size] at h
  exact h

/-- Purely algebraic core identity (Section 3 of `PROOF.md`) over any commutative ring `R`:
avoiding nested tree expansion lets `ring` close this in milliseconds. -/
private lemma generic_V_diff {R : Type*} [CommRing R] (x y pC pE a1 a2 a3 : R) :
    let u012 := a1 * (y + x * pC * a2) * (y + x * pE * a3)
    let u120 := a2 * (y + x * pC * a3) * (y + x * pE * a1)
    let u201 := a3 * (y + x * pC * a1) * (y + x * pE * a2)
    let u021 := a1 * (y + x * pC * a3) * (y + x * pE * a2)
    let u102 := a2 * (y + x * pC * a1) * (y + x * pE * a3)
    let u210 := a3 * (y + x * pC * a2) * (y + x * pE * a1)
    (y + x * u012) * (y + x * u120) * (y + x * u201) -
      (y + x * u021) * (y + x * u102) * (y + x * u210) =
    x ^ 3 * y ^ 4 * (pC - pE) * (a2 - a1) * (a3 - a1) * (a3 - a2) := by
  intro u012 u120 u201 u021 u102 u210
  have he1 : (u012 + u120 + u201) - (u021 + u102 + u210) = 0 := by
    dsimp only [u012, u120, u201, u021, u102, u210]; ring
  have he3 : u012 * u120 * u201 - u021 * u102 * u210 = 0 := by
    dsimp only [u012, u120, u201, u021, u102, u210]; ring
  have he2 :
      (u012 * u120 + u120 * u201 + u201 * u012) -
        (u021 * u102 + u102 * u210 + u210 * u021) =
      x * y ^ 3 * (pC - pE) * (a2 - a1) * (a3 - a1) * (a3 - a2) := by
    dsimp only [u012, u120, u201, u021, u102, u210]; ring
  have hexp :
      (y + x * u012) * (y + x * u120) * (y + x * u201) -
        (y + x * u021) * (y + x * u102) * (y + x * u210) =
      x * y ^ 2 * ((u012 + u120 + u201) - (u021 + u102 + u210)) +
      x ^ 2 * y * ((u012 * u120 + u120 * u201 + u201 * u012) -
        (u021 * u102 + u102 * u210 + u210 * u021)) +
      x ^ 3 * (u012 * u120 * u201 - u021 * u102 * u210) := by ring
  rw [hexp, he1, he2, he3]
  ring

private lemma seed_diffs (K : List RTree) :
    P_forest (seedF2 K) - P_forest (seedF1 K) = yVar * (xVar + yVar - 1) ∧
    P_forest (seedF3 K) - P_forest (seedF1 K) = -xVar * yVar ^ 2 * (xVar + yVar - 1) ∧
    P_forest (seedF3 K) - P_forest (seedF2 K) = -yVar * (xVar + yVar - 1) * (1 + xVar * yVar) := by
  simp only [seedF1, seedF2, seedF3, forestS, forestH, forestT, path2T, leafT, P_tree, P_forest]
  refine ⟨by ring, by ring, by ring⟩

private lemma P_forestV_diff (C E K : List RTree) :
    P_forest (forestVPlus C E K) - P_forest (forestVMinus C E K) =
      xVar ^ 4 * yVar ^ 8 * (xVar + yVar - 1) ^ 3 * (P_forest C - P_forest E) * (1 + xVar * yVar) := by
  have hV :
      P_forest (forestVPlus C E K) - P_forest (forestVMinus C E K) =
        xVar ^ 3 * yVar ^ 4 * (P_forest C - P_forest E) *
          (P_forest (seedF2 K) - P_forest (seedF1 K)) *
          (P_forest (seedF3 K) - P_forest (seedF1 K)) *
          (P_forest (seedF3 K) - P_forest (seedF2 K)) := by
    have hg := generic_V_diff xVar yVar (P_forest C) (P_forest E)
      (P_forest (seedF1 K)) (P_forest (seedF2 K)) (P_forest (seedF3 K))
    simpa only [forestVPlus, forestVMinus, branchR, cellG, P_tree, P_forest, P_forest_append,
      mul_one, mul_assoc] using hg
  rcases seed_diffs K with ⟨h21, h31, h32⟩
  rw [hV, h21, h31, h32]
  ring

/-- Key algebraic lemma for Sections 2–4: closed form of `P_tree (treeWPlus C E K) - P_tree (treeWMinus C E K)`. -/
theorem P_diff_treeW (C E K : List RTree) :
    P_tree (treeWPlus C E K) - P_tree (treeWMinus C E K) =
      xVar ^ 5 * yVar ^ 8 * (xVar + yVar - 1) ^ 3 * (P_forest C - P_forest E) * (1 + xVar * yVar) * yVar := by
  have hstep :
      P_tree (treeWPlus C E K) - P_tree (treeWMinus C E K) =
        xVar * yVar * (P_forest (forestVPlus C E K) - P_forest (forestVMinus C E K)) := by
    simp only [treeWPlus, treeWMinus, treeUPlus, treeUMinus, P_tree, P_forest]
    ring
  rw [hstep, P_forestV_diff]
  ring

/-- Key algebraic lemma: `D'_forest (forestVPlus C E K) = D'_forest (forestVMinus C E K)`. -/
theorem D'_forestV_eq (C E K : List RTree) :
    D'_forest (forestVPlus C E K) = D'_forest (forestVMinus C E K) := by
  simp only [forestVPlus, forestVMinus, branchR, cellG,
    D'_tree, D'_forest, D'_forest_append, P_tree, P_forest, P_forest_append]
  set pC := P_forest C
  set pE := P_forest E
  set a1 := P_forest (seedF1 K)
  set a2 := P_forest (seedF2 K)
  set a3 := P_forest (seedF3 K)
  set d1 := D'_forest (seedF1 K)
  set d2 := D'_forest (seedF2 K)
  set d3 := D'_forest (seedF3 K)
  set dC := D'_forest C
  set dE := D'_forest E
  ring

/-- Key algebraic lemma for Sections 2–4: closed form of `D'_tree (treeWPlus C E K) - D'_tree (treeWMinus C E K)`. -/
theorem D'_diff_treeW (C E K : List RTree) :
    D'_tree (treeWPlus C E K) - D'_tree (treeWMinus C E K) =
      (yVar - pVar) * zVar ^ 5 * pVar ^ 4 * yVar ^ 8 *
        (xVar + yVar - 1) ^ 3 * (P_forest C - P_forest E) * (1 + xVar * yVar) := by
  have hD : D'_forest (forestVPlus C E K) = D'_forest (forestVMinus C E K) := D'_forestV_eq C E K
  have hW :
      D'_tree (treeWPlus C E K) - D'_tree (treeWMinus C E K) =
        (yVar - pVar) * zVar * (P_forest (forestVPlus C E K) - P_forest (forestVMinus C E K)) := by
    simp only [treeWPlus, treeWMinus, treeUPlus, treeUMinus, D'_tree, D'_forest, P_tree, P_forest]
    rw [hD]
    ring
  rw [hW, P_forestV_diff]
  simp only [xVar]
  ring

/-- Specialized `D'` difference for the primary family `(WPlus K, WMinus K)`. -/
theorem D'_diff_W (K : List RTree) :
    D'_tree (WPlus K) - D'_tree (WMinus K) =
      zVar ^ 5 * (zVar - 1) ^ 4 *
        (pVar ^ 8 * (1 - pVar) ^ 8 * (1 - 2 * pVar) +
         zVar * (pVar ^ 9 * (1 - pVar) ^ 9 * (1 - 2 * pVar))) := by
  unfold WPlus WMinus
  rw [D'_diff_treeW]
  simp only [P_forest, P_tree, leafT, xVar, yVar, pVar, zVar]
  ring

/-- **Main algebraic equality:** for every forest `K`, `betaInt (D'_tree (WPlus K)) = betaInt (D'_tree (WMinus K))`. -/
theorem betaInt_D'_W_eq (K : List RTree) :
    betaInt (D'_tree (WPlus K)) = betaInt (D'_tree (WMinus K)) := by
  apply sub_eq_zero.mp
  rw [← betaInt_sub, D'_diff_W]
  have hfactor :
      zVar ^ 5 * (zVar - 1) ^ 4 *
        (pVar ^ 8 * (1 - pVar) ^ 8 * (1 - 2 * pVar) +
         zVar * (pVar ^ 9 * (1 - pVar) ^ 9 * (1 - 2 * pVar))) =
      Polynomial.C (Polynomial.X ^ 5 * (Polynomial.X - 1) ^ 4) *
        (Polynomial.X ^ 8 * (1 - Polynomial.X) ^ 8 * (1 - 2 * Polynomial.X)) +
      Polynomial.C (Polynomial.X ^ 6 * (Polynomial.X - 1) ^ 4) *
        (Polynomial.X ^ 9 * (1 - Polynomial.X) ^ 9 * (1 - 2 * Polynomial.X)) := by
    simp only [zVar, pVar, map_mul, map_pow, map_sub, map_one]
    ring
  rw [hfactor, betaInt_add, betaInt_C_mul, betaInt_C_mul,
    betaInt_symm_zero 8, betaInt_symm_zero 9]
  simp

/-- **Main algebraic non-equality:** for every forest `K`, `P_tree (WPlus K) ≠ P_tree (WMinus K)`. -/
theorem P_tree_W_ne (K : List RTree) : P_tree (WPlus K) ≠ P_tree (WMinus K) := by
  intro heq
  have hdiff : P_tree (WPlus K) - P_tree (WMinus K) = 0 := sub_eq_zero.mpr heq
  unfold WPlus WMinus at hdiff
  rw [P_diff_treeW] at hdiff
  have heval := congrArg (fun f : PZPoly => (f.eval (Polynomial.C (1 / 2 : ℚ))).eval (2 : ℚ)) hdiff
  simp only [P_forest, P_tree, leafT, xVar, yVar, pVar, zVar,
    eval_zero, eval_one, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at heval
  norm_num at heval


open scoped BigOperators

section BasicTree

variable {n : ℕ} (T : RootedTree n)

/-- Iterating `T.parent` past `n` stays at `T.root`. -/
lemma parent_iterate_root (k : ℕ) : T.parent^[k] T.root = T.root := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, T.parent_root]

/-- Once `T.parent^[k] v = T.root`, all larger iterates equal `T.root`. -/
lemma parent_iterate_eq_root_of_le {v : Fin n} {k m : ℕ} (hkm : k ≤ m)
    (hk : T.parent^[k] v = T.root) : T.parent^[m] v = T.root := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [add_comm, Function.iterate_add_apply, hk, parent_iterate_root]

/-- No non-root vertex can lie in a cycle under `T.parent`. -/
lemma parent_iterate_ne_self {v : Fin n} (hv : v ≠ T.root) {k : ℕ} (hk : 0 < k) :
    T.parent^[k] v ≠ v := by
  intro hfix
  have hmul : ∀ m : ℕ, T.parent^[m * k] v = v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hfix]
  have hge : n ≤ n * k := Nat.le_mul_of_pos_right n hk
  have h1 := parent_iterate_eq_root_of_le T hge (T.reaches_root v)
  rw [hmul n] at h1
  exact hv h1

/-- If `T.parent v = v`, then `v = T.root`. -/
lemma eq_root_of_parent_eq_self {v : Fin n} (h : T.parent v = v) : v = T.root := by
  by_contra hv
  exact parent_iterate_ne_self T hv Nat.one_pos (by simpa using h)

/-- Any iterate `T.parent^[k] v` equals `T.parent^[min k n] v`. -/
lemma parent_iterate_min (v : Fin n) (k : ℕ) :
    T.parent^[k] v = T.parent^[min k n] v := by
  by_cases h : k ≤ n
  · simp [Nat.min_eq_left h]
  · have hle : n ≤ k := Nat.le_of_not_ge h
    rw [Nat.min_eq_right hle, parent_iterate_eq_root_of_le T hle (T.reaches_root v),
      T.reaches_root v]

/-- Equivalent characterization of `IsStrictAncestor` without the `k ≤ n` cap. -/
lemma isStrictAncestor_iff_exists {u v : Fin n} :
    IsStrictAncestor T u v ↔ u ≠ v ∧ ∃ k : ℕ, T.parent^[k] v = u := by
  constructor
  · rintro ⟨hne, k, -, hk⟩
    exact ⟨hne, k, hk⟩
  · rintro ⟨hne, k, hk⟩
    refine ⟨hne, min k n, Nat.min_le_right k n, ?_⟩
    rw [← parent_iterate_min T v k, hk]

/-- Transitivity of `IsStrictAncestor`. -/
lemma IsStrictAncestor.trans {u v w : Fin n}
    (h1 : IsStrictAncestor T u v) (h2 : IsStrictAncestor T v w) :
    IsStrictAncestor T u w := by
  rw [isStrictAncestor_iff_exists] at h1 h2 ⊢
  rcases h1 with ⟨hne1, k1, hk1⟩
  rcases h2 with ⟨hne2, k2, hk2⟩
  have hk1_pos : 0 < k1 := by
    by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; subst h0; exact hne1 hk1.symm
  have hk2_pos : 0 < k2 := by
    by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; subst h0; exact hne2 hk2.symm
  have hw_ne_root : w ≠ T.root := by
    intro hr; subst hr; rw [parent_iterate_root] at hk2; exact hne2 hk2.symm
  refine ⟨?_, k1 + k2, ?_⟩
  · intro heq; subst heq
    have hcyc : T.parent^[k1 + k2] u = u := by
      rw [Function.iterate_add_apply, hk2, hk1]
    exact parent_iterate_ne_self T hw_ne_root (by omega) hcyc
  · rw [Function.iterate_add_apply, hk2, hk1]

/-- Finite set of strict ancestors of `v`. -/
def strictAncestors (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => IsStrictAncestor T u v)

/-- Depth of `v` (number of strict ancestors; 0 at the root). -/
def depth (v : Fin n) : ℕ := (strictAncestors T v).card

/-- Children of `v` in `T`. -/
def children (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun c => c ≠ T.root ∧ T.parent c = v)

lemma not_mem_strictAncestors_self (v : Fin n) : v ∉ strictAncestors T v := by
  intro h
  rw [strictAncestors, Finset.mem_filter] at h
  exact h.2.1 rfl

lemma depth_lt_n (v : Fin n) : depth T v < n := by
  have hsub : strictAncestors T v ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, ?_⟩
    intro heq
    have : v ∈ strictAncestors T v := by rw [heq]; exact Finset.mem_univ v
    exact not_mem_strictAncestors_self T v this
  simpa [depth] using Finset.card_lt_card hsub

lemma strictAncestors_root : strictAncestors T T.root = ∅ := by
  ext u
  simp only [strictAncestors, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  rw [isStrictAncestor_iff_exists]
  rintro ⟨hne, k, hk⟩
  rw [parent_iterate_root] at hk
  exact hne hk.symm

lemma strictAncestors_child {v c : Fin n} (hc : c ∈ children T v) :
    strictAncestors T c = insert v (strictAncestors T v) := by
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  rcases hc with ⟨hc_root, hc_par⟩
  have hvc : v ≠ c := by
    intro h; subst h; exact hc_root (eq_root_of_parent_eq_self T hc_par)
  ext u
  simp only [strictAncestors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  rw [isStrictAncestor_iff_exists, isStrictAncestor_iff_exists]
  constructor
  · rintro ⟨huc, k, hk⟩
    cases k with
    | zero => exact absurd hk.symm huc
    | succ k =>
      rw [Function.iterate_succ_apply, hc_par] at hk
      by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr ⟨huv, k, hk⟩
  · rintro (rfl | ⟨huv, k, hk⟩)
    · exact ⟨hvc, 1, by simpa using hc_par⟩
    · refine ⟨?_, k + 1, ?_⟩
      · intro huc; subst huc
        have hcyc : T.parent^[k + 1] u = u := by
          rw [Function.iterate_succ_apply, hc_par, hk]
        exact parent_iterate_ne_self T hc_root (Nat.succ_pos k) hcyc
      · rw [Function.iterate_succ_apply, hc_par, hk]

lemma depth_child {v c : Fin n} (hc : c ∈ children T v) :
    depth T c = depth T v + 1 := by
  unfold depth
  rw [strictAncestors_child T hc, Finset.card_insert_of_notMem (not_mem_strictAncestors_self T v)]

lemma depth_sub_child_lt {v c : Fin n} (hc : c ∈ children T v) :
    n - depth T c < n - depth T v := by
  have h1 := depth_child T hc
  have h2 := depth_lt_n T c
  omega

/-- Root-percolation polynomial `P_node T v` at any node `v` of `T : RootedTree n`. -/
noncomputable def P_node (v : Fin n) : PZPoly :=
  yVar + xVar * ∏ c ∈ (children T v).attach, P_node c.1
termination_by n - depth T v
decreasing_by
  exact depth_sub_child_lt T c.2

lemma P_node_eq (v : Fin n) :
    P_node T v = yVar + xVar * ∏ c ∈ children T v, P_node T c := by
  rw [P_node]
  simp [Finset.prod_attach]

/-- Scaled record polynomial `D'_node T` directly on `RootedTree n`. -/
noncomputable def D'_node : PZPoly :=
  ∑ v : Fin n, pVar ^ depth T v * zVar * ∏ c ∈ children T v, P_node T c

/-- A subset `S` of vertices is a `v`-anchored subtree if `v ∈ S` and every other vertex in `S`
has its parent in `S` (and is not the root of `T`). -/
def IsAnchoredSubtree (v : Fin n) (S : Finset (Fin n)) : Prop :=
  v ∈ S ∧ ∀ w ∈ S, w = v ∨ (w ≠ T.root ∧ T.parent w ∈ S)

instance instDecidableIsAnchoredSubtree (v : Fin n) (S : Finset (Fin n)) :
    Decidable (IsAnchoredSubtree T v S) := by
  unfold IsAnchoredSubtree
  infer_instance

/-- The Finset of all `v`-anchored subtrees of `T`. -/
def anchoredSubtrees (v : Fin n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => IsAnchoredSubtree T v S)

/-- The boundary children of `S`: non-root vertices outside `S` whose parent is in `S`. -/
def boundary (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun w => w ∉ S ∧ w ≠ T.root ∧ T.parent w ∈ S)

end BasicTree

/-! ### Invariance of `P_node` under `RootedIso` -/

lemma P_node_iso_vertex {n : ℕ} {T₁ T₂ : RootedTree n} (φ : Equiv.Perm (Fin n))
    (hroot : φ T₁.root = T₂.root) (hpar : ∀ v, φ (T₁.parent v) = T₂.parent (φ v)) :
    ∀ k (v : Fin n), n - depth T₁ v ≤ k → P_node T₁ v = P_node T₂ (φ v) := by
  intro k
  induction k with
  | zero =>
    intro v hv
    have := depth_lt_n T₁ v
    omega
  | succ k ih =>
    intro v hv
    rw [P_node_eq, P_node_eq]
    congr 2
    have hch : children T₂ (φ v) = (children T₁ v).map φ.toEmbedding := by
      ext w
      simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨hw_root, hw_par⟩
        refine ⟨φ.symm w, ⟨?_, ?_⟩, φ.apply_symm_apply w⟩
        · intro heq
          apply hw_root
          rw [← φ.apply_symm_apply w, heq, hroot]
        · apply φ.injective
          rw [hpar, φ.apply_symm_apply, hw_par]
      · rintro ⟨c, ⟨hc_root, hc_par⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · intro heq; apply hc_root; apply φ.injective; rw [heq, hroot]
        · rw [← hpar, hc_par]
    rw [hch, Finset.prod_map]
    refine Finset.prod_congr rfl fun c hc => ?_
    have hlt := depth_sub_child_lt T₁ hc
    exact ih c (by omega)

theorem P_node_iso {n : ℕ} {T₁ T₂ : RootedTree n} (h : RootedIso T₁ T₂) :
    P_node T₁ T₁.root = P_node T₂ T₂.root := by
  rcases h with ⟨φ, hroot, hpar⟩
  rw [← hroot]
  exact P_node_iso_vertex φ hroot hpar n T₁.root (Nat.sub_le _ _)



open scoped BigOperators

private lemma card_equiv_fin {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : Fintype.card α = m) :
    Fintype.card (α ≃ Fin m) = Nat.factorial m := by
  let e : α ≃ Fin m := Fintype.equivFinOfCardEq hm
  have h : (α ≃ Fin m) ≃ Equiv.Perm (Fin m) :=
    { toFun := fun f => e.symm.trans f
      invFun := fun g => e.trans g
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext x; simp }
  rw [Fintype.card_congr h, Fintype.card_perm, Fintype.card_fin]

private lemma card_fin_lt {k : ℕ} (c : Fin k) :
    (Finset.univ.filter (fun i : Fin k => i < c)).card = c.val := by
  have h : {i : Fin k // i < c} ≃ Fin c.val :=
    { toFun := fun i => ⟨i.1.val, i.2⟩
      invFun := fun j => ⟨⟨j.val, Nat.lt_trans j.isLt c.isLt⟩, j.isLt⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun j => by ext; rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr h, Fintype.card_fin]

private lemma card_fin_gt {k : ℕ} (c : Fin k) :
    (Finset.univ.filter (fun i : Fin k => c < i)).card = k - 1 - c.val := by
  have h : {i : Fin k // c < i} ≃ Fin (k - 1 - c.val) :=
    { toFun := fun i => ⟨i.1.val - (c.val + 1), by
        have h1 : c.val < i.1.val := i.2
        have h2 : i.1.val < k := i.1.isLt
        omega⟩
      invFun := fun j => ⟨⟨c.val + 1 + j.val, by
        have h1 : j.val < k - 1 - c.val := j.isLt
        have h2 : c.val < k := c.isLt
        omega⟩, by
        change c.val < c.val + 1 + j.val
        omega⟩
      left_inv := fun i => by
        ext
        have h1 : c.val < i.1.val := i.2
        change c.val + 1 + (i.1.val - (c.val + 1)) = i.1.val
        omega
      right_inv := fun j => by
        ext
        change c.val + 1 + j.val - (c.val + 1) = j.val
        omega }
  rw [← Fintype.card_subtype, Fintype.card_congr h, Fintype.card_fin]

private lemma card_equiv_split {n : ℕ} (v : Fin n) (A B : Finset (Fin n))
    (hvA : v ∉ A) (hvB : v ∉ B) (hAB : Disjoint A B) :
    let U : Finset (Fin n) := insert v (A ∪ B)
    let k : ℕ := A.card + B.card + 1
    (Finset.univ.filter (fun ψ : {x : Fin n // x ∈ U} ≃ Fin k =>
      (∀ a : Fin n, (ha : a ∈ A) →
        ψ ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_left B ha)⟩ <
        ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩) ∧
      (∀ b : Fin n, (hb : b ∈ B) →
        ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩ <
        ψ ⟨b, Finset.mem_insert_of_mem (Finset.mem_union_right A hb)⟩))).card
    = Nat.factorial A.card * Nat.factorial B.card := by
  intro U k
  have hvU : v ∉ A ∪ B := by
    simp [hvA, hvB]
  have hUcard : U.card = k := by
    dsimp [U, k]
    rw [Finset.card_insert_of_notMem hvU, Finset.card_union_of_disjoint hAB]
  have hval : ∀ (ψ : {x : Fin n // x ∈ U} ≃ Fin k),
      (∀ a : Fin n, (ha : a ∈ A) →
        ψ ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_left B ha)⟩ <
        ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩) →
      (∀ b : Fin n, (hb : b ∈ B) →
        ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩ <
        ψ ⟨b, Finset.mem_insert_of_mem (Finset.mem_union_right A hb)⟩) →
      (ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩).val = A.card := by
    intro ψ hA hB
    set c : Fin k := ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩
    have hA_le : A.card ≤ c.val := by
      have hsub : (A.attach.image (fun a =>
          ψ ⟨a.1, Finset.mem_insert_of_mem (Finset.mem_union_left B a.2)⟩)) ⊆
          Finset.univ.filter (fun i : Fin k => i < c) := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA a.1 a.2⟩
      have hinj : Set.InjOn (fun a : {x // x ∈ A} =>
          ψ ⟨a.1, Finset.mem_insert_of_mem (Finset.mem_union_left B a.2)⟩)
          (A.attach : Set {x // x ∈ A}) := by
        intro a₁ _ a₂ _ heq
        have := ψ.injective heq
        exact Subtype.ext (Subtype.mk.inj this)
      calc A.card = A.attach.card := (Finset.card_attach).symm
        _ = (A.attach.image (fun a =>
              ψ ⟨a.1, Finset.mem_insert_of_mem (Finset.mem_union_left B a.2)⟩)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ.filter (fun i : Fin k => i < c)).card := Finset.card_le_card hsub
        _ = c.val := card_fin_lt c
    have hB_le : B.card ≤ k - 1 - c.val := by
      have hsub : (B.attach.image (fun b =>
          ψ ⟨b.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b.2)⟩)) ⊆
          Finset.univ.filter (fun i : Fin k => c < i) := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨b, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB b.1 b.2⟩
      have hinj : Set.InjOn (fun b : {x // x ∈ B} =>
          ψ ⟨b.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b.2)⟩)
          (B.attach : Set {x // x ∈ B}) := by
        intro b₁ _ b₂ _ heq
        have := ψ.injective heq
        exact Subtype.ext (Subtype.mk.inj this)
      calc B.card = B.attach.card := (Finset.card_attach).symm
        _ = (B.attach.image (fun b =>
              ψ ⟨b.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b.2)⟩)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ.filter (fun i : Fin k => c < i)).card := Finset.card_le_card hsub
        _ = k - 1 - c.val := card_fin_gt c
    have hc_lt : c.val < k := c.isLt
    dsimp [k] at hB_le hc_lt
    omega
  let GoodSub := {ψ : {x : Fin n // x ∈ U} ≃ Fin k //
    (∀ a : Fin n, (ha : a ∈ A) →
      ψ ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_left B ha)⟩ <
      ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩) ∧
    (∀ b : Fin n, (hb : b ∈ B) →
      ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩ <
      ψ ⟨b, Finset.mem_insert_of_mem (Finset.mem_union_right A hb)⟩)}
  have hGoodEquiv : GoodSub ≃ ({x : Fin n // x ∈ A} ≃ Fin A.card) × ({x : Fin n // x ∈ B} ≃ Fin B.card) :=
    { toFun := fun ⟨ψ, hA, hB⟩ =>
        have hv_eq : (ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩).val = A.card := hval ψ hA hB
        let fA : {x : Fin n // x ∈ A} → Fin A.card := fun a =>
          ⟨(ψ ⟨a.1, Finset.mem_insert_of_mem (Finset.mem_union_left B a.2)⟩).val, by
            have hlt : (ψ ⟨a.1, Finset.mem_insert_of_mem (Finset.mem_union_left B a.2)⟩).val <
                (ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩).val := hA a.1 a.2
            omega⟩
        have hfA_inj : Function.Injective fA := by
          intro a₁ a₂ heq
          have h1 : (ψ ⟨a₁.1, Finset.mem_insert_of_mem (Finset.mem_union_left B a₁.2)⟩).val =
              (ψ ⟨a₂.1, Finset.mem_insert_of_mem (Finset.mem_union_left B a₂.2)⟩).val :=
            congrArg (fun x : Fin A.card => x.val) heq
          have h2 := ψ.injective (Fin.ext h1)
          exact Subtype.ext (Subtype.mk.inj h2)
        have hfA_bij : Function.Bijective fA :=
          (Fintype.bijective_iff_injective_and_card fA).2 ⟨hfA_inj, by simp⟩
        let fB : {x : Fin n // x ∈ B} → Fin B.card := fun b =>
          ⟨(ψ ⟨b.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b.2)⟩).val - (A.card + 1), by
            have hgt : (ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩).val <
                (ψ ⟨b.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b.2)⟩).val := hB b.1 b.2
            have hlt := (ψ ⟨b.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b.2)⟩).isLt
            dsimp [k] at hlt
            omega⟩
        have hfB_inj : Function.Injective fB := by
          intro b₁ b₂ heq
          have h1 : (ψ ⟨b₁.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b₁.2)⟩).val - (A.card + 1) =
              (ψ ⟨b₂.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b₂.2)⟩).val - (A.card + 1) :=
            congrArg Fin.val heq
          have hgt₁ : (ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩).val <
              (ψ ⟨b₁.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b₁.2)⟩).val := hB b₁.1 b₁.2
          have hgt₂ : (ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩).val <
              (ψ ⟨b₂.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b₂.2)⟩).val := hB b₂.1 b₂.2
          have hval_eq : (ψ ⟨b₁.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b₁.2)⟩).val =
              (ψ ⟨b₂.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b₂.2)⟩).val := by omega
          have h2 := ψ.injective (Fin.ext hval_eq)
          exact Subtype.ext (Subtype.mk.inj h2)
        have hfB_bij : Function.Bijective fB :=
          (Fintype.bijective_iff_injective_and_card fB).2 ⟨hfB_inj, by simp⟩
        (Equiv.ofBijective fA hfA_bij, Equiv.ofBijective fB hfB_bij)
      invFun := fun ⟨ψA, ψB⟩ =>
        let f : {x : Fin n // x ∈ U} → Fin k := fun u =>
          if ha : u.1 ∈ A then
            ⟨(ψA ⟨u.1, ha⟩).val, by
              have := (ψA ⟨u.1, ha⟩).isLt
              dsimp [k]; omega⟩
          else if hb : u.1 ∈ B then
            ⟨A.card + 1 + (ψB ⟨u.1, hb⟩).val, by
              have := (ψB ⟨u.1, hb⟩).isLt
              dsimp [k]; omega⟩
          else
            ⟨A.card, by dsimp [k]; omega⟩
        have hf_inj : Function.Injective f := by
          intro u₁ u₂ heq
          have hval_eq : (f u₁).val = (f u₂).val := congrArg Fin.val heq
          dsimp [f] at hval_eq
          by_cases ha₁ : u₁.1 ∈ A <;> by_cases ha₂ : u₂.1 ∈ A
          · simp only [ha₁, ha₂, ↓reduceDIte] at hval_eq
            have := ψA.injective (Fin.ext hval_eq)
            exact Subtype.ext (Subtype.mk.inj this)
          · simp only [ha₁, ha₂, ↓reduceDIte] at hval_eq
            by_cases hb₂ : u₂.1 ∈ B
            · simp only [hb₂, ↓reduceDIte] at hval_eq
              have := (ψA ⟨u₁.1, ha₁⟩).isLt
              omega
            · simp only [hb₂, ↓reduceDIte] at hval_eq
              have := (ψA ⟨u₁.1, ha₁⟩).isLt
              omega
          · simp only [ha₁, ha₂, ↓reduceDIte] at hval_eq
            by_cases hb₁ : u₁.1 ∈ B
            · simp only [hb₁, ↓reduceDIte] at hval_eq
              have := (ψA ⟨u₂.1, ha₂⟩).isLt
              omega
            · simp only [hb₁, ↓reduceDIte] at hval_eq
              have := (ψA ⟨u₂.1, ha₂⟩).isLt
              omega
          · simp only [ha₁, ha₂, ↓reduceDIte] at hval_eq
            by_cases hb₁ : u₁.1 ∈ B <;> by_cases hb₂ : u₂.1 ∈ B
            · simp only [hb₁, hb₂, ↓reduceDIte] at hval_eq
              have hB_eq : (ψB ⟨u₁.1, hb₁⟩).val = (ψB ⟨u₂.1, hb₂⟩).val := by omega
              have := ψB.injective (Fin.ext hB_eq)
              exact Subtype.ext (Subtype.mk.inj this)
            · simp only [hb₁, hb₂, ↓reduceDIte] at hval_eq
              omega
            · simp only [hb₁, hb₂, ↓reduceDIte] at hval_eq
              omega
            · have hu₁ : u₁.1 = v := by
                have hmem := Finset.mem_insert.mp u₁.2
                rcases hmem with h | hAB₁
                · exact h
                · rcases Finset.mem_union.mp hAB₁ with hA₁ | hB₁
                  · exact absurd hA₁ ha₁
                  · exact absurd hB₁ hb₁
              have hu₂ : u₂.1 = v := by
                have hmem := Finset.mem_insert.mp u₂.2
                rcases hmem with h | hAB₂
                · exact h
                · rcases Finset.mem_union.mp hAB₂ with hA₂ | hB₂
                  · exact absurd hA₂ ha₂
                  · exact absurd hB₂ hb₂
              exact Subtype.ext (hu₁.trans hu₂.symm)
        have hf_bij : Function.Bijective f :=
          (Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, by
            rw [Fintype.card_coe, hUcard, Fintype.card_fin]⟩
        ⟨Equiv.ofBijective f hf_bij, by
          constructor
          · intro a ha
            change f ⟨a, _⟩ < f ⟨v, _⟩
            dsimp [f]
            simp only [ha, hvA, hvB, ↓reduceDIte]
            exact (ψA ⟨a, ha⟩).isLt
          · intro b hb
            have hbA : b ∉ A := Finset.disjoint_right.mp hAB hb
            change f ⟨v, _⟩ < f ⟨b, _⟩
            dsimp [f]
            simp only [hvA, hvB, hbA, hb, ↓reduceDIte]
            change A.card < A.card + 1 + (ψB ⟨b, hb⟩).val
            omega⟩
      left_inv := fun ⟨ψ, hA, hB⟩ => by
        apply Subtype.ext
        ext u
        have hv_eq : (ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩).val = A.card := hval ψ hA hB
        dsimp only
        rw [Equiv.ofBijective_apply]
        by_cases ha : u.1 ∈ A
        · simp only [ha, ↓reduceDIte, Equiv.ofBijective_apply]
        · by_cases hb : u.1 ∈ B
          · simp only [ha, hb, ↓reduceDIte, Equiv.ofBijective_apply]
            have hgt : (ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩).val <
                (ψ ⟨u.1, Finset.mem_insert_of_mem (Finset.mem_union_right A hb)⟩).val := hB u.1 hb
            have hu_eq : (⟨u.1, Finset.mem_insert_of_mem (Finset.mem_union_right A hb)⟩ :
                {x : Fin n // x ∈ U}) = u := Subtype.ext rfl
            rw [hu_eq] at hgt ⊢
            omega
          · simp only [ha, hb, ↓reduceDIte]
            have hu_v : u = ⟨v, Finset.mem_insert_self v (A ∪ B)⟩ := by
              apply Subtype.ext
              rcases Finset.mem_insert.mp u.2 with h | hABu
              · exact h
              · rcases Finset.mem_union.mp hABu with hAu | hBu
                · exact absurd hAu ha
                · exact absurd hBu hb
            rw [hu_v, hv_eq]
      right_inv := fun ⟨ψA, ψB⟩ => by
        apply Prod.ext
        · ext a
          dsimp only
          simp only [Equiv.ofBijective_apply, a.2, ↓reduceDIte]
        · ext b
          have hbA : b.1 ∉ A := Finset.disjoint_right.mp hAB b.2
          dsimp only
          simp only [Equiv.ofBijective_apply, hbA, b.2, ↓reduceDIte, Subtype.eta]
          omega }
  rw [← Fintype.card_subtype]
  change Fintype.card GoodSub = Nat.factorial A.card * Nat.factorial B.card
  rw [Fintype.card_congr hGoodEquiv, Fintype.card_prod,
      card_equiv_fin (Fintype.card_coe A), card_equiv_fin (Fintype.card_coe B)]

theorem card_perm_lt_and_gt {n : ℕ} (v : Fin n) (A B : Finset (Fin n))
    (hvA : v ∉ A) (hvB : v ∉ B) (hAB : Disjoint A B) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun L => (∀ a ∈ A, L a < L v) ∧ (∀ b ∈ B, L v < L b))).card *
      Nat.factorial (A.card + B.card + 1)
    = Nat.factorial n * Nat.factorial A.card * Nat.factorial B.card := by
  let U : Finset (Fin n) := insert v (A ∪ B)
  let k : ℕ := A.card + B.card + 1
  let P : Equiv.Perm (Fin n) → Prop :=
    fun L => (∀ a ∈ A, L a < L v) ∧ (∀ b ∈ B, L v < L b)
  have hvU : v ∉ A ∪ B := by simp [hvA, hvB]
  have hUcard : U.card = k := by
    dsimp [U, k]
    rw [Finset.card_insert_of_notMem hvU, Finset.card_union_of_disjoint hAB]
  have hcard_perm_U : Fintype.card (Equiv.Perm {x : Fin n // x ∈ U}) = Nat.factorial k := by
    rw [Fintype.card_perm, Fintype.card_coe, hUcard]
  have hLHS :
      (∑ L : Equiv.Perm (Fin n),
        ∑ σ : Equiv.Perm {x : Fin n // x ∈ U},
          if P (L * Equiv.Perm.ofSubtype σ) then (1 : ℕ) else 0) =
      (Finset.univ.filter P).card * Nat.factorial k := by
    rw [Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm {x : Fin n // x ∈ U},
        (∑ L : Equiv.Perm (Fin n),
          if P (L * Equiv.Perm.ofSubtype σ) then (1 : ℕ) else 0) =
        (Finset.univ.filter P).card := by
      intro σ
      have heq : (∑ L : Equiv.Perm (Fin n),
          if P (L * Equiv.Perm.ofSubtype σ) then (1 : ℕ) else 0) =
          (∑ L : Equiv.Perm (Fin n), if P L then (1 : ℕ) else 0) :=
        Fintype.sum_equiv (Equiv.mulRight (Equiv.Perm.ofSubtype σ)) _ _ (fun _ => rfl)
      rw [heq, ← Finset.card_filter]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_perm_U, mul_comm]
  have hRHS :
      (∑ L : Equiv.Perm (Fin n),
        ∑ σ : Equiv.Perm {x : Fin n // x ∈ U},
          if P (L * Equiv.Perm.ofSubtype σ) then (1 : ℕ) else 0) =
      Nat.factorial n * (Nat.factorial A.card * Nat.factorial B.card) := by
    have hinner : ∀ L : Equiv.Perm (Fin n),
        (∑ σ : Equiv.Perm {x : Fin n // x ∈ U},
          if P (L * Equiv.Perm.ofSubtype σ) then (1 : ℕ) else 0) =
        Nat.factorial A.card * Nat.factorial B.card := by
      intro L
      let S : Finset (Fin n) := U.image L
      have hScard : S.card = k := by
        dsimp [S]
        rw [Finset.card_image_of_injective U L.injective, hUcard]
      let eS : Fin k ≃o {y : Fin n // y ∈ S} := S.orderIsoOfFin hScard
      let fL : {x : Fin n // x ∈ U} → {y : Fin n // y ∈ S} :=
        fun u => ⟨L u.1, Finset.mem_image_of_mem L u.2⟩
      have hfL_bij : Function.Bijective fL :=
        (Fintype.bijective_iff_injective_and_card fL).2
          ⟨fun u₁ u₂ h => Subtype.ext (L.injective (congrArg Subtype.val h)),
           by rw [Fintype.card_coe, Fintype.card_coe, hUcard, hScard]⟩
      let g : {x : Fin n // x ∈ U} ≃ Fin k :=
        (Equiv.ofBijective fL hfL_bij).trans eS.symm.toEquiv
      have hg_lt : ∀ u₁ u₂ : {x : Fin n // x ∈ U}, L u₁.1 < L u₂.1 ↔ g u₁ < g u₂ := by
        intro u₁ u₂
        have h1 : g u₁ < g u₂ ↔ eS (g u₁) < eS (g u₂) := eS.lt_iff_lt.symm
        rw [h1]
        have h2 : eS (g u₁) = fL u₁ := eS.apply_symm_apply _
        have h3 : eS (g u₂) = fL u₂ := eS.apply_symm_apply _
        rw [h2, h3]
        rfl
      let Φ : Equiv.Perm {x : Fin n // x ∈ U} ≃ ({x : Fin n // x ∈ U} ≃ Fin k) :=
        { toFun := fun σ => σ.trans g
          invFun := fun ψ => ψ.trans g.symm
          left_inv := fun σ => by ext u; simp
          right_inv := fun ψ => by ext u; simp }
      have hP_iff : ∀ σ : Equiv.Perm {x : Fin n // x ∈ U},
          P (L * Equiv.Perm.ofSubtype σ) ↔
          ((∀ a : Fin n, (ha : a ∈ A) →
            Φ σ ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_left B ha)⟩ <
            Φ σ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩) ∧
          (∀ b : Fin n, (hb : b ∈ B) →
            Φ σ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩ <
            Φ σ ⟨b, Finset.mem_insert_of_mem (Finset.mem_union_right A hb)⟩)) := by
        intro σ
        dsimp [P, Φ]
        constructor
        · rintro ⟨hA, hB⟩
          refine ⟨fun a ha => ?_, fun b hb => ?_⟩
          · have := hA a ha
            rw [Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_insert_of_mem (Finset.mem_union_left B ha)),
                Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_insert_self v (A ∪ B))] at this
            exact (hg_lt _ _).mp this
          · have := hB b hb
            rw [Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_insert_self v (A ∪ B)),
                Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_insert_of_mem (Finset.mem_union_right A hb))] at this
            exact (hg_lt _ _).mp this
        · rintro ⟨hA, hB⟩
          refine ⟨fun a ha => ?_, fun b hb => ?_⟩
          · rw [Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_insert_of_mem (Finset.mem_union_left B ha)),
                Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_insert_self v (A ∪ B))]
            exact (hg_lt _ _).mpr (hA a ha)
          · rw [Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_insert_self v (A ∪ B)),
                Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_insert_of_mem (Finset.mem_union_right A hb))]
            exact (hg_lt _ _).mpr (hB b hb)
      have hsum :
          (∑ σ : Equiv.Perm {x : Fin n // x ∈ U},
            if P (L * Equiv.Perm.ofSubtype σ) then (1 : ℕ) else 0) =
          (∑ ψ : {x : Fin n // x ∈ U} ≃ Fin k,
            if ((∀ a : Fin n, (ha : a ∈ A) →
                  ψ ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_left B ha)⟩ <
                  ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩) ∧
                (∀ b : Fin n, (hb : b ∈ B) →
                  ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩ <
                  ψ ⟨b, Finset.mem_insert_of_mem (Finset.mem_union_right A hb)⟩))
            then (1 : ℕ) else 0) :=
        Fintype.sum_equiv Φ _ _ (fun σ => by simp [hP_iff σ])
      rw [hsum, ← Finset.card_filter]
      exact card_equiv_split v A B hvA hvB hAB
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_perm, Fintype.card_fin]
  have hEq := hLHS.symm.trans hRHS
  simpa [P, k, mul_assoc] using hEq

theorem prob_perm_lt_and_gt {n : ℕ} (v : Fin n) (A B : Finset (Fin n))
    (hvA : v ∉ A) (hvB : v ∉ B) (hAB : Disjoint A B) :
    (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun L => (∀ a ∈ A, L a < L v) ∧ (∀ b ∈ B, L v < L b))).card : ℚ) /
      (Nat.factorial n : ℚ)
    = ((Nat.factorial A.card : ℚ) * (Nat.factorial B.card : ℚ)) /
      (Nat.factorial (A.card + B.card + 1) : ℚ) := by
  have hn : (Nat.factorial n : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk : (Nat.factorial (A.card + B.card + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (A.card + B.card + 1))
  rw [div_eq_div_iff hn hk]
  have hnat := card_perm_lt_and_gt v A B hvA hvB hAB
  have hq : (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun L => (∀ a ∈ A, L a < L v) ∧ (∀ b ∈ B, L v < L b))).card : ℚ) *
      (Nat.factorial (A.card + B.card + 1) : ℚ) =
      (Nat.factorial n : ℚ) * (Nat.factorial A.card : ℚ) * (Nat.factorial B.card : ℚ) := by
    exact_mod_cast hnat
  rw [hq]
  ring



open scoped BigOperators

section AncestorHelpers

variable {n : ℕ} (T : RootedTree n)

private lemma isStrictAncestor_irrefl (v : Fin n) : ¬ IsStrictAncestor T v v :=
  fun h => h.1 rfl

private lemma isStrictAncestor_asymm {u v : Fin n}
    (h1 : IsStrictAncestor T u v) (h2 : IsStrictAncestor T v u) : False :=
  isStrictAncestor_irrefl T u (h1.trans T h2)

private lemma isStrictAncestor_parent {w : Fin n} (hw : w ≠ T.root) :
    IsStrictAncestor T (T.parent w) w := by
  rw [isStrictAncestor_iff_exists]
  refine ⟨?_, 1, by simp⟩
  intro h
  exact hw (eq_root_of_parent_eq_self T h)

private lemma mem_children_parent' {w : Fin n} (hw : w ≠ T.root) :
    w ∈ children T (T.parent w) := by
  simp [children, hw]

private lemma depth_parent_lt {w : Fin n} (hw : w ≠ T.root) :
    depth T (T.parent w) < depth T w := by
  have h := depth_child T (mem_children_parent' T hw)
  omega

private lemma ne_root_of_isStrictAncestor {u w : Fin n} (h : IsStrictAncestor T u w) :
    w ≠ T.root := by
  intro hr
  subst hr
  have hmem : u ∈ strictAncestors T T.root := by
    simp only [strictAncestors, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h
  rw [strictAncestors_root] at hmem
  exact Finset.notMem_empty u hmem

private lemma strictAncestors_ssubset_of_isStrictAncestor {u v : Fin n}
    (h : IsStrictAncestor T u v) :
    strictAncestors T u ⊂ strictAncestors T v := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [strictAncestors, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans T h
  · intro heq
    have hmem : u ∈ strictAncestors T v := by
      simp only [strictAncestors, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h
    rw [← heq] at hmem
    exact not_mem_strictAncestors_self T u hmem

private lemma depth_lt_of_isStrictAncestor {u v : Fin n}
    (h : IsStrictAncestor T u v) :
    depth T u < depth T v :=
  Finset.card_lt_card (strictAncestors_ssubset_of_isStrictAncestor T h)

private lemma isStrictAncestor_of_mem_anchoredSubtree {v : Fin n} {S : Finset (Fin n)}
    (hS : IsAnchoredSubtree T v S) :
    ∀ w ∈ S, w = v ∨ IsStrictAncestor T v w := by
  intro w
  induction hd : depth T w using Nat.strong_induction_on generalizing w with
  | _ d ih =>
    intro hw
    rcases hS.2 w hw with rfl | ⟨hw_root, hw_par⟩
    · exact Or.inl rfl
    · right
      have hlt : depth T (T.parent w) < d := by
        rw [← hd]
        exact depth_parent_lt T hw_root
      have hpar := ih (depth T (T.parent w)) hlt (T.parent w) rfl hw_par
      have hstep := isStrictAncestor_parent T hw_root
      rcases hpar with heq | hanc
      · rwa [← heq]
      · exact hanc.trans T hstep

private lemma isStrictAncestor_of_mem_boundary {v : Fin n} {S : Finset (Fin n)}
    (hS : IsAnchoredSubtree T v S) {b : Fin n} (hb : b ∈ boundary T S) :
    IsStrictAncestor T v b := by
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  rcases hb with ⟨_, hb_root, hb_par⟩
  have hstep := isStrictAncestor_parent T hb_root
  rcases isStrictAncestor_of_mem_anchoredSubtree T hS (T.parent b) hb_par with heq | hanc
  · rwa [← heq]
  · exact hanc.trans T hstep

private lemma strictAncestors_subset_of_mem_anchoredSubtree {v : Fin n} {S : Finset (Fin n)}
    (hS : IsAnchoredSubtree T v S) :
    ∀ x ∈ S, strictAncestors T x ⊆ strictAncestors T v ∪ S := by
  intro x
  induction hd : depth T x using Nat.strong_induction_on generalizing x with
  | _ d ih =>
    intro hx
    rcases hS.2 x hx with rfl | ⟨hx_root, hx_par⟩
    · exact Finset.subset_union_left
    · have hch := mem_children_parent' T hx_root
      rw [strictAncestors_child T hch]
      intro u hu
      rw [Finset.mem_insert] at hu
      rcases hu with rfl | hu'
      · exact Finset.mem_union_right _ hx_par
      · have hlt : depth T (T.parent x) < d := by
          rw [← hd]
          exact depth_parent_lt T hx_root
        exact ih (depth T (T.parent x)) hlt (T.parent x) rfl hx_par hu'

end AncestorHelpers

/-! ### Theorem 1: Disjointness and cardinality for anchored subtrees -/

theorem anchoredSubtree_disjoint {n : ℕ} (T : RootedTree n) (v : Fin n) (S : Finset (Fin n))
    (hS : IsAnchoredSubtree T v S) :
    v ∉ strictAncestors T v ∪ S.erase v ∧
    v ∉ boundary T S ∧
    Disjoint (strictAncestors T v ∪ S.erase v) (boundary T S) ∧
    (strictAncestors T v ∪ S.erase v).card = depth T v + (S.card - 1) := by
  have hv_not_left : v ∉ strictAncestors T v ∪ S.erase v := by
    rw [Finset.mem_union]
    rintro (h | h)
    · exact not_mem_strictAncestors_self T v h
    · exact Finset.notMem_erase v S h
  have hv_not_bd : v ∉ boundary T S := by
    simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    exact h.1 hS.1
  have hdisj_bd : Disjoint (strictAncestors T v ∪ S.erase v) (boundary T S) := by
    rw [Finset.disjoint_left]
    intro x hx hxb
    rw [Finset.mem_union] at hx
    rcases hx with hx_anc | hx_er
    · have hxv : IsStrictAncestor T x v := by
        simpa [strictAncestors] using hx_anc
      have hvx : IsStrictAncestor T v x := isStrictAncestor_of_mem_boundary T hS hxb
      exact isStrictAncestor_asymm T hxv hvx
    · simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hxb
      exact hxb.1 (Finset.mem_of_mem_erase hx_er)
  have hdisj_anc : Disjoint (strictAncestors T v) (S.erase v) := by
    rw [Finset.disjoint_left]
    intro x hx_anc hx_er
    have hxv : IsStrictAncestor T x v := by
      simpa [strictAncestors] using hx_anc
    have hne : x ≠ v := Finset.ne_of_mem_erase hx_er
    have hxS : x ∈ S := Finset.mem_of_mem_erase hx_er
    rcases isStrictAncestor_of_mem_anchoredSubtree T hS x hxS with rfl | hvx
    · exact hne rfl
    · exact isStrictAncestor_asymm T hxv hvx
  have hcard : (strictAncestors T v ∪ S.erase v).card = depth T v + (S.card - 1) := by
    rw [Finset.card_union_of_disjoint hdisj_anc, Finset.card_erase_of_mem hS.1]
    rfl
  exact ⟨hv_not_left, hv_not_bd, hdisj_bd, hcard⟩

/-! ### Theorem 2: Exact characterization of bonsai components -/

section BonsaiHelpers

variable {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n))

private lemma isRecord_iff_forall_mem (v : Fin n) :
    IsRecord T L v ↔ ∀ u ∈ strictAncestors T v, L u < L v := by
  simp only [IsRecord, strictAncestors, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma isRecord_root : IsRecord T L T.root := by
  rw [isRecord_iff_forall_mem, strictAncestors_root]
  intro u hu
  exact absurd hu (Finset.notMem_empty u)

private lemma cutParent_of_isRecord {v : Fin n} (hv : IsRecord T L v) :
    cutParent T L v = v := by
  simp [cutParent, hv]

private lemma cutParent_of_not_isRecord {v : Fin n} (hv : ¬ IsRecord T L v) :
    cutParent T L v = T.parent v := by
  simp [cutParent, hv]

private lemma cutParent_iterate_of_isRecord {v : Fin n} (hv : IsRecord T L v) (k : ℕ) :
    (cutParent T L)^[k] v = v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, cutParent_of_isRecord T L hv]

private lemma isRecord_cutParent_iterate_of_depth_le :
    ∀ (d : ℕ) (w : Fin n), depth T w ≤ d → IsRecord T L ((cutParent T L)^[d] w) := by
  intro d
  induction d with
  | zero =>
    intro w hw
    have hempty : strictAncestors T w = ∅ := by
      rw [← Finset.card_eq_zero]
      exact Nat.eq_zero_of_le_zero hw
    rw [Function.iterate_zero_apply, isRecord_iff_forall_mem, hempty]
    intro u hu
    exact absurd hu (Finset.notMem_empty u)
  | succ d ih =>
    intro w hw
    by_cases hrec : IsRecord T L w
    · rw [cutParent_iterate_of_isRecord T L hrec]
      exact hrec
    · have hw_root : w ≠ T.root := fun hr => hrec (hr ▸ isRecord_root T L)
      have hpar_d : depth T (T.parent w) ≤ d := by
        have hlt := depth_parent_lt T hw_root
        omega
      rw [Function.iterate_succ_apply, cutParent_of_not_isRecord T L hrec]
      exact ih (T.parent w) hpar_d

private lemma isRecord_bonsaiRoot (w : Fin n) : IsRecord T L (bonsaiRoot T L w) := by
  unfold bonsaiRoot
  exact isRecord_cutParent_iterate_of_depth_le T L n w (Nat.le_of_lt (depth_lt_n T w))

private lemma bonsaiRoot_of_isRecord {v : Fin n} (hv : IsRecord T L v) :
    bonsaiRoot T L v = v :=
  cutParent_iterate_of_isRecord T L hv n

private lemma bonsaiRoot_of_not_isRecord {w : Fin n} (hw : ¬ IsRecord T L w) :
    bonsaiRoot T L w = bonsaiRoot T L (T.parent w) := by
  have hrec := isRecord_bonsaiRoot T L w
  have h1 : (cutParent T L)^[n + 1] w = bonsaiRoot T L w := by
    rw [Function.iterate_succ_apply']
    exact cutParent_of_isRecord T L hrec
  have h2 : (cutParent T L)^[n + 1] w = bonsaiRoot T L (T.parent w) := by
    rw [Function.iterate_succ_apply, cutParent_of_not_isRecord T L hw]
    rfl
  exact h1.symm.trans h2

end BonsaiHelpers

theorem bonsaiComponent_iff_anchored {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n))
    (v : Fin n) (S : Finset (Fin n)) :
    (IsRecord T L v ∧ bonsaiComponent T L v = S) ↔
      IsAnchoredSubtree T v S ∧
      (∀ a ∈ strictAncestors T v ∪ S.erase v, L a < L v) ∧
      (∀ b ∈ boundary T S, L v < L b) := by
  constructor
  · rintro ⟨hv, rfl⟩
    have hS : IsAnchoredSubtree T v (bonsaiComponent T L v) := by
      refine ⟨?_, ?_⟩
      · simp only [bonsaiComponent, Finset.mem_filter, Finset.mem_univ, true_and]
        exact bonsaiRoot_of_isRecord T L hv
      · intro w hw
        simp only [bonsaiComponent, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        by_cases hwv : w = v
        · exact Or.inl hwv
        · right
          have hnotrec : ¬ IsRecord T L w := by
            intro hrec
            rw [bonsaiRoot_of_isRecord T L hrec] at hw
            exact hwv hw
          refine ⟨fun hr => hnotrec (hr ▸ isRecord_root T L), ?_⟩
          rw [← bonsaiRoot_of_not_isRecord T L hnotrec]
          exact hw
    have hless_er : ∀ w ∈ (bonsaiComponent T L v).erase v, L w < L v := by
      intro w
      induction hd : depth T w using Nat.strong_induction_on generalizing w with
      | _ d ih =>
        intro hw_er
        have hw_ne : w ≠ v := Finset.ne_of_mem_erase hw_er
        have hw_mem : w ∈ bonsaiComponent T L v := Finset.mem_of_mem_erase hw_er
        by_contra hnotlt
        have hgt : L v < L w := by
          have hle : L v ≤ L w := le_of_not_gt hnotlt
          exact lt_of_le_of_ne hle (fun heq => hw_ne (L.injective heq.symm))
        have hrec_w : IsRecord T L w := by
          rw [isRecord_iff_forall_mem]
          intro u hu
          have hu_sub := strictAncestors_subset_of_mem_anchoredSubtree T hS w hw_mem hu
          rw [Finset.mem_union] at hu_sub
          rcases hu_sub with hu_anc | hu_comp
          · have hlt_v : L u < L v := by
              rw [isRecord_iff_forall_mem] at hv
              exact hv u hu_anc
            exact lt_trans hlt_v hgt
          · by_cases huv : u = v
            · rwa [huv]
            · have hu_er : u ∈ (bonsaiComponent T L v).erase v := Finset.mem_erase.mpr ⟨huv, hu_comp⟩
              have hu_anc_w : IsStrictAncestor T u w := by
                simpa [strictAncestors] using hu
              have hlt_d : depth T u < d := by
                rw [← hd]
                exact depth_lt_of_isStrictAncestor T hu_anc_w
              exact lt_trans (ih (depth T u) hlt_d u rfl hu_er) hgt
        simp only [bonsaiComponent, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
        rw [bonsaiRoot_of_isRecord T L hrec_w] at hw_mem
        exact hw_ne hw_mem
    have hless : ∀ a ∈ strictAncestors T v ∪ (bonsaiComponent T L v).erase v, L a < L v := by
      intro a ha
      rw [Finset.mem_union] at ha
      rcases ha with ha_anc | ha_er
      · rw [isRecord_iff_forall_mem] at hv
        exact hv a ha_anc
      · exact hless_er a ha_er
    have hgt_bd : ∀ b ∈ boundary T (bonsaiComponent T L v), L v < L b := by
      intro b hb
      have hv_anc_b : IsStrictAncestor T v b := isStrictAncestor_of_mem_boundary T hS hb
      simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rcases hb with ⟨hb_not, _, hb_par⟩
      have hrec_b : IsRecord T L b := by
        by_contra hnotrec
        apply hb_not
        simp only [bonsaiComponent, Finset.mem_filter, Finset.mem_univ, true_and] at hb_par ⊢
        rw [bonsaiRoot_of_not_isRecord T L hnotrec]
        exact hb_par
      exact hrec_b v hv_anc_b
    exact ⟨hS, hless, hgt_bd⟩
  · rintro ⟨hS, hless, hgt_bd⟩
    have hv : IsRecord T L v := by
      rw [isRecord_iff_forall_mem]
      intro u hu
      exact hless u (Finset.mem_union_left _ hu)
    refine ⟨hv, ?_⟩
    ext w
    simp only [bonsaiComponent, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · -- bonsaiRoot T L w = v → w ∈ S
      intro hw_root_eq
      by_contra hw_not
      revert hw_root_eq hw_not
      induction hd : depth T w using Nat.strong_induction_on generalizing w with
      | _ d ih =>
        intro hw_root_eq hw_not
        by_cases hrec : IsRecord T L w
        · rw [bonsaiRoot_of_isRecord T L hrec] at hw_root_eq
          subst hw_root_eq
          exact hw_not hS.1
        · have hw_ne_root : w ≠ T.root := fun hr => hrec (hr ▸ isRecord_root T L)
          rw [bonsaiRoot_of_not_isRecord T L hrec] at hw_root_eq
          by_cases hpar_mem : T.parent w ∈ S
          · have hbd : w ∈ boundary T S := by
              simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hw_not, hw_ne_root, hpar_mem⟩
            have hlt_w : L v < L w := hgt_bd w hbd
            apply hrec
            rw [isRecord_iff_forall_mem]
            intro u hu
            have hch := mem_children_parent' T hw_ne_root
            rw [strictAncestors_child T hch, Finset.mem_insert] at hu
            have hu_in : u ∈ strictAncestors T v ∪ S := by
              rcases hu with rfl | hu'
              · exact Finset.mem_union_right _ hpar_mem
              · exact strictAncestors_subset_of_mem_anchoredSubtree T hS (T.parent w) hpar_mem hu'
            by_cases huv : u = v
            · rwa [huv]
            · have hu_in' : u ∈ strictAncestors T v ∪ S.erase v := by
                rw [Finset.mem_union] at hu_in ⊢
                rcases hu_in with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (Finset.mem_erase.mpr ⟨huv, h2⟩)
              exact lt_trans (hless u hu_in') hlt_w
          · have hlt_d : depth T (T.parent w) < d := by
              rw [← hd]
              exact depth_parent_lt T hw_ne_root
            exact ih (depth T (T.parent w)) hlt_d (T.parent w) rfl hw_root_eq hpar_mem
    · -- w ∈ S → bonsaiRoot T L w = v
      intro hw_mem
      revert hw_mem
      induction hd : depth T w using Nat.strong_induction_on generalizing w with
      | _ d ih =>
        intro hw_mem
        by_cases hwv : w = v
        · subst hwv
          exact bonsaiRoot_of_isRecord T L hv
        · have hanc : IsStrictAncestor T v w := by
            rcases isStrictAncestor_of_mem_anchoredSubtree T hS w hw_mem with rfl | h
            · exact absurd rfl hwv
            · exact h
          have hlt_v : L w < L v :=
            hless w (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwv, hw_mem⟩))
          have hnotrec : ¬ IsRecord T L w := by
            intro hrec
            exact lt_asymm hlt_v (hrec v hanc)
          rw [bonsaiRoot_of_not_isRecord T L hnotrec]
          rcases hS.2 w hw_mem with rfl | ⟨hw_root, hpar_mem⟩
          · exact absurd rfl hwv
          · have hlt_d : depth T (T.parent w) < d := by
              rw [← hd]
              exact depth_parent_lt T hw_root
            exact ih (depth T (T.parent w)) hlt_d (T.parent w) rfl hpar_mem

/-! ### Theorem 3: Product expansion of `P_node` as a sum over anchored subtrees -/

section SubtreeExpansion

variable {n : ℕ} (T : RootedTree n)

/-- The full subtree of `T` rooted at `u`: `u` together with all strict descendants of `u`. -/
private def subtree (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => w = u ∨ IsStrictAncestor T u w)

private lemma mem_subtree {u w : Fin n} :
    w ∈ subtree T u ↔ w = u ∨ IsStrictAncestor T u w := by
  simp [subtree]

private lemma self_mem_subtree (u : Fin n) : u ∈ subtree T u :=
  mem_subtree T |>.mpr (Or.inl rfl)

private lemma anchoredSubtree_subset_subtree {u : Fin n} {S : Finset (Fin n)}
    (hS : IsAnchoredSubtree T u S) :
    S ⊆ subtree T u := by
  intro w hw
  rw [mem_subtree]
  exact isStrictAncestor_of_mem_anchoredSubtree T hS w hw

private lemma boundary_subset_subtree {u : Fin n} {S : Finset (Fin n)}
    (hS : IsAnchoredSubtree T u S) :
    boundary T S ⊆ subtree T u := by
  intro b hb
  rw [mem_subtree]
  exact Or.inr (isStrictAncestor_of_mem_boundary T hS hb)

private lemma not_mem_subtree_of_child {v c : Fin n} (hc : c ∈ children T v) :
    v ∉ subtree T c := by
  rw [mem_subtree]
  have hd := depth_child T hc
  rintro (rfl | hanc)
  · omega
  · have hlt := depth_lt_of_isStrictAncestor T hanc
    omega

private lemma parent_mem_subtree_of_mem_subtree_ne {u w : Fin n}
    (hw : w ∈ subtree T u) (hne : w ≠ u) :
    w ≠ T.root ∧ T.parent w ∈ subtree T u := by
  rw [mem_subtree] at hw ⊢
  rcases hw with rfl | hanc
  · exact absurd rfl hne
  · have hw_root := ne_root_of_isStrictAncestor T hanc
    refine ⟨hw_root, ?_⟩
    have hu_mem : u ∈ strictAncestors T w := by
      simpa [strictAncestors] using hanc
    rw [strictAncestors_child T (mem_children_parent' T hw_root), Finset.mem_insert] at hu_mem
    rcases hu_mem with rfl | hu'
    · exact Or.inl rfl
    · exact Or.inr (by simpa [strictAncestors] using hu')

private lemma mem_subtree_of_parent_mem_subtree {u w : Fin n}
    (hw_root : w ≠ T.root) (hpar : T.parent w ∈ subtree T u) :
    w ∈ subtree T u := by
  rw [mem_subtree] at hpar ⊢
  right
  have hstep := isStrictAncestor_parent T hw_root
  rcases hpar with heq | hanc
  · rwa [← heq]
  · exact hanc.trans T hstep

private lemma mem_subtree_child_unique {v c₁ c₂ w : Fin n}
    (hc₁ : c₁ ∈ children T v) (hc₂ : c₂ ∈ children T v)
    (hw₁ : w ∈ subtree T c₁) (hw₂ : w ∈ subtree T c₂) :
    c₁ = c₂ := by
  have haux : ∀ (d : ℕ) (w : Fin n), depth T w = d →
      w ∈ subtree T c₁ → w ∈ subtree T c₂ → c₁ = c₂ := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro w hd hw₁ hw₂
      have hd₁ := depth_child T hc₁
      have hd₂ := depth_child T hc₂
      by_cases h1 : w = c₁
      · subst h1
        rw [mem_subtree] at hw₂
        rcases hw₂ with rfl | hanc
        · rfl
        · have := depth_lt_of_isStrictAncestor T hanc
          omega
      · by_cases h2 : w = c₂
        · subst h2
          rw [mem_subtree] at hw₁
          rcases hw₁ with rfl | hanc
          · rfl
          · have := depth_lt_of_isStrictAncestor T hanc
            omega
        · obtain ⟨hw_root, hpar₁⟩ := parent_mem_subtree_of_mem_subtree_ne T hw₁ h1
          obtain ⟨_, hpar₂⟩ := parent_mem_subtree_of_mem_subtree_ne T hw₂ h2
          have hlt : depth T (T.parent w) < d := by
            rw [← hd]
            exact depth_parent_lt T hw_root
          exact ih (depth T (T.parent w)) hlt (T.parent w) rfl hpar₁ hpar₂
  exact haux (depth T w) w rfl hw₁ hw₂

private lemma disjoint_subtree_of_children {v c₁ c₂ : Fin n}
    (hc₁ : c₁ ∈ children T v) (hc₂ : c₂ ∈ children T v) (hne : c₁ ≠ c₂) :
    Disjoint (subtree T c₁) (subtree T c₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  exact hne (mem_subtree_child_unique T hc₁ hc₂ hw₁ hw₂)

private lemma exists_child_of_isStrictAncestor {v w : Fin n}
    (h : IsStrictAncestor T v w) :
    ∃ c ∈ children T v, w ∈ subtree T c := by
  have haux : ∀ (d : ℕ) (w : Fin n), depth T w = d → IsStrictAncestor T v w →
      ∃ c ∈ children T v, w ∈ subtree T c := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro w hd h
      have hw_root := ne_root_of_isStrictAncestor T h
      have hv_mem : v ∈ strictAncestors T w := by
        simpa [strictAncestors] using h
      rw [strictAncestors_child T (mem_children_parent' T hw_root), Finset.mem_insert] at hv_mem
      rcases hv_mem with hv_eq | hv'
      · refine ⟨w, ?_, self_mem_subtree T w⟩
        simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hw_root, hv_eq.symm⟩
      · have hv_anc : IsStrictAncestor T v (T.parent w) := by
          simpa [strictAncestors] using hv'
        have hlt : depth T (T.parent w) < d := by
          rw [← hd]
          exact depth_parent_lt T hw_root
        obtain ⟨c, hc, hpar_mem⟩ := ih (depth T (T.parent w)) hlt (T.parent w) rfl hv_anc
        exact ⟨c, hc, mem_subtree_of_parent_mem_subtree T hw_root hpar_mem⟩
  exact haux (depth T w) w rfl h

private lemma disjoint_of_not_mem_anchored {v c : Fin n} {S : Finset (Fin n)}
    (hS : IsAnchoredSubtree T v S) (hc : c ∈ children T v) (hc_not : c ∉ S) :
    Disjoint S (subtree T c) := by
  rw [Finset.disjoint_left]
  have haux : ∀ (d : ℕ) (w : Fin n), depth T w = d → w ∈ S → w ∉ subtree T c := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro w hd hw hw_sub
      have hw_ne_c : w ≠ c := fun h => hc_not (h ▸ hw)
      have hw_ne_v : w ≠ v := fun h => not_mem_subtree_of_child T hc (h ▸ hw_sub)
      obtain ⟨hw_root, hpar_sub⟩ := parent_mem_subtree_of_mem_subtree_ne T hw_sub hw_ne_c
      rcases hS.2 w hw with rfl | ⟨_, hpar_S⟩
      · exact hw_ne_v rfl
      · have hlt : depth T (T.parent w) < d := by
          rw [← hd]
          exact depth_parent_lt T hw_root
        exact ih (depth T (T.parent w)) hlt (T.parent w) rfl hpar_S hpar_sub
  intro w hw
  exact haux (depth T w) w rfl hw

/-- Union of subtrees rooted at a subset `C` of children of `v`. -/
private def subtreesOf (C : Finset (Fin n)) : Finset (Fin n) :=
  C.biUnion (subtree T)

/-- `v`-anchored subtrees whose vertices outside `{v}` all lie in `subtreesOf T C`. -/
private def anchoredIn (v : Fin n) (C : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (anchoredSubtrees T v).filter (fun S => S ⊆ insert v (subtreesOf T C))

/-- Boundary vertices of `S` lying inside `subtreesOf T C`. -/
private def boundaryIn (C : Finset (Fin n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  (boundary T S).filter (fun b => b ∈ subtreesOf T C)

private lemma disjoint_insert_subtreesOf_subtree {v c : Fin n} {C : Finset (Fin n)}
    (hc : c ∈ children T v) (hC : C ⊆ children T v) (hc_not : c ∉ C) :
    Disjoint (insert v (subtreesOf T C)) (subtree T c) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rw [Finset.mem_insert] at hw₁
  rcases hw₁ with rfl | hw_bi
  · exact not_mem_subtree_of_child T hc hw₂
  · rw [subtreesOf, Finset.mem_biUnion] at hw_bi
    rcases hw_bi with ⟨d, hdC, hwd⟩
    have hne : d ≠ c := fun h => hc_not (h ▸ hdC)
    exact Finset.disjoint_left.mp (disjoint_subtree_of_children T (hC hdC) hc hne) hwd hw₂

private lemma anchoredIn_empty (v : Fin n) : anchoredIn T v ∅ = {{v}} := by
  ext S
  simp only [anchoredIn, anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  simp only [subtreesOf, Finset.biUnion_empty]
  constructor
  · rintro ⟨hS, hsub⟩
    ext w
    simp only [Finset.mem_singleton]
    constructor
    · intro hw
      simpa using hsub hw
    · rintro rfl
      exact hS.1
  · rintro rfl
    refine ⟨⟨Finset.mem_singleton_self v, ?_⟩, Finset.Subset.refl _⟩
    intro w hw
    exact Or.inl (Finset.mem_singleton.mp hw)

private lemma boundaryIn_empty (S : Finset (Fin n)) : boundaryIn T ∅ S = ∅ := by
  simp [boundaryIn, subtreesOf]

private lemma anchoredIn_children (v : Fin n) :
    anchoredIn T v (children T v) = anchoredSubtrees T v := by
  ext S
  simp only [anchoredIn, Finset.mem_filter, and_iff_left_iff_imp]
  intro hS w hw
  simp only [anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  rw [Finset.mem_insert]
  rcases isStrictAncestor_of_mem_anchoredSubtree T hS w hw with rfl | hanc
  · exact Or.inl rfl
  · right
    rw [subtreesOf, Finset.mem_biUnion]
    exact exists_child_of_isStrictAncestor T hanc

private lemma boundaryIn_children {v : Fin n} {S : Finset (Fin n)}
    (hS : IsAnchoredSubtree T v S) :
    boundaryIn T (children T v) S = boundary T S := by
  ext b
  simp only [boundaryIn, Finset.mem_filter, and_iff_left_iff_imp]
  intro hb
  rw [subtreesOf, Finset.mem_biUnion]
  exact exists_child_of_isStrictAncestor T (isStrictAncestor_of_mem_boundary T hS hb)

private lemma anchoredIn_insert_filter_not_mem {v c : Fin n} {C : Finset (Fin n)}
    (hc : c ∈ children T v) (hC : C ⊆ children T v) (hc_not : c ∉ C) :
    (anchoredIn T v (insert c C)).filter (fun S => c ∉ S) = anchoredIn T v C := by
  have hdisj := disjoint_insert_subtreesOf_subtree T hc hC hc_not
  ext S
  simp only [anchoredIn, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hS, hsub⟩, hc_not_S⟩
    refine ⟨hS, ?_⟩
    simp only [anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hdisj_S := disjoint_of_not_mem_anchored T hS hc hc_not_S
    intro w hw
    have hw' := hsub hw
    simp only [subtreesOf, Finset.biUnion_insert, Finset.mem_insert, Finset.mem_union] at hw' ⊢
    rcases hw' with rfl | hwc | hwC
    · exact Or.inl rfl
    · exact absurd hwc (Finset.disjoint_left.mp hdisj_S hw)
    · exact Or.inr hwC
  · rintro ⟨hS, hsub⟩
    refine ⟨⟨hS, ?_⟩, ?_⟩
    · intro w hw
      have hw' := hsub hw
      simp only [subtreesOf, Finset.biUnion_insert, Finset.mem_insert, Finset.mem_union] at hw' ⊢
      rcases hw' with rfl | hwC
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hwC)
    · intro hcS
      exact Finset.disjoint_left.mp hdisj (hsub hcS) (self_mem_subtree T c)

private lemma boundaryIn_insert_of_mem_anchoredIn {v c : Fin n} {C : Finset (Fin n)}
    {S₁ : Finset (Fin n)} (hc : c ∈ children T v) (hC : C ⊆ children T v) (hc_not : c ∉ C)
    (hS₁ : S₁ ∈ anchoredIn T v C) :
    boundaryIn T (insert c C) S₁ = insert c (boundaryIn T C S₁) ∧ c ∉ boundaryIn T C S₁ := by
  have hdisj := disjoint_insert_subtreesOf_subtree T hc hC hc_not
  simp only [anchoredIn, anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁
  rcases hS₁ with ⟨hS₁_anc, hS₁_sub⟩
  have hc_not_S₁ : c ∉ S₁ := fun h =>
    Finset.disjoint_left.mp hdisj (hS₁_sub h) (self_mem_subtree T c)
  have hc_not_bd : c ∉ boundaryIn T C S₁ := by
    simp only [boundaryIn, Finset.mem_filter]
    intro h
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem h.2) (self_mem_subtree T c)
  refine ⟨?_, hc_not_bd⟩
  ext b
  simp only [Finset.mem_insert, boundaryIn, Finset.mem_filter]
  simp only [subtreesOf, Finset.biUnion_insert, Finset.mem_union]
  constructor
  · rintro ⟨hb_bd, hbc | hbC⟩
    · by_cases heq : b = c
      · exact Or.inl heq
      · exfalso
        obtain ⟨_, hpar_sub⟩ := parent_mem_subtree_of_mem_subtree_ne T hbc heq
        simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hb_bd
        exact Finset.disjoint_left.mp hdisj (hS₁_sub hb_bd.2.2) hpar_sub
    · exact Or.inr ⟨hb_bd, hbC⟩
  · rintro (hb_eq | ⟨hb_bd, hbC⟩)
    · rw [hb_eq]
      refine ⟨?_, Or.inl (self_mem_subtree T c)⟩
      simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact ⟨hc_not_S₁, hc.1, hc.2.symm ▸ hS₁_anc.1⟩
    · exact ⟨hb_bd, Or.inr hbC⟩

private lemma boundaryIn_insert_union {v c : Fin n} {C : Finset (Fin n)}
    {S₁ S_c : Finset (Fin n)} (hc : c ∈ children T v) (hC : C ⊆ children T v) (hc_not : c ∉ C)
    (hS₁ : S₁ ∈ anchoredIn T v C) (hSc : S_c ∈ anchoredSubtrees T c) :
    boundaryIn T (insert c C) (S₁ ∪ S_c) = boundaryIn T C S₁ ∪ boundary T S_c ∧
    Disjoint (boundaryIn T C S₁) (boundary T S_c) := by
  have hdisj := disjoint_insert_subtreesOf_subtree T hc hC hc_not
  simp only [anchoredIn, anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hSc
  rcases hS₁ with ⟨hS₁_anc, hS₁_sub⟩
  have hSc_sub : S_c ⊆ subtree T c := anchoredSubtree_subset_subtree T hSc
  have hbd_c_sub : boundary T S_c ⊆ subtree T c := boundary_subset_subtree T hSc
  have hdisj_bd : Disjoint (boundaryIn T C S₁) (boundary T S_c) := by
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    simp only [boundaryIn, Finset.mem_filter] at hb₁
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hb₁.2) (hbd_c_sub hb₂)
  refine ⟨?_, hdisj_bd⟩
  ext b
  simp only [Finset.mem_union, boundaryIn, boundary, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [subtreesOf, Finset.biUnion_insert, Finset.mem_union, not_or]
  constructor
  · rintro ⟨⟨⟨hb₁, hb₂⟩, hb_root, hpar₁ | hpar₂⟩, hbc | hbC⟩
    · -- b ∈ subtree T c and T.parent b ∈ S₁: impossible since b ≠ c
      have hb_ne_c : b ≠ c := fun h => hb₂ (h ▸ hSc.1)
      obtain ⟨_, hpar_sub⟩ := parent_mem_subtree_of_mem_subtree_ne T hbc hb_ne_c
      exact absurd hpar_sub (Finset.disjoint_left.mp hdisj (hS₁_sub hpar₁))
    · exact Or.inl ⟨⟨hb₁, hb_root, hpar₁⟩, hbC⟩
    · exact Or.inr ⟨hb₂, hb_root, hpar₂⟩
    · -- b ∈ subtreesOf T C and T.parent b ∈ S_c: impossible since then b ∈ subtree T c
      have hb_in_c : b ∈ subtree T c :=
        mem_subtree_of_parent_mem_subtree T hb_root (hSc_sub hpar₂)
      exact absurd hb_in_c (Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hbC))
  · rintro (⟨⟨hb₁, hb_root, hpar₁⟩, hbC⟩ | ⟨hb₂, hb_root, hpar₂⟩)
    · have hb₂ : b ∉ S_c := fun h =>
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hbC) (hSc_sub h)
      exact ⟨⟨⟨hb₁, hb₂⟩, hb_root, Or.inl hpar₁⟩, Or.inr hbC⟩
    · have hb_in_c : b ∈ subtree T c :=
        mem_subtree_of_parent_mem_subtree T hb_root (hSc_sub hpar₂)
      have hb₁ : b ∉ S₁ := fun h =>
        Finset.disjoint_left.mp hdisj (hS₁_sub h) hb_in_c
      exact ⟨⟨⟨hb₁, hb₂⟩, hb_root, Or.inr hpar₂⟩, Or.inl hb_in_c⟩

private lemma P_node_prod_children_subset {v : Fin n}
    (hchild : ∀ c ∈ children T v,
      zVar * ∏ d ∈ children T c, P_node T d =
        ∑ S ∈ anchoredSubtrees T c,
          zVar ^ S.card * pVar ^ (S.card - 1) * (1 - pVar) ^ (boundary T S).card) :
    ∀ C : Finset (Fin n), C ⊆ children T v →
      zVar * ∏ c ∈ C, P_node T c =
        ∑ S ∈ anchoredIn T v C,
          zVar ^ S.card * pVar ^ (S.card - 1) * (1 - pVar) ^ (boundaryIn T C S).card := by
  intro C
  induction C using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty, mul_one, anchoredIn_empty, Finset.sum_singleton, boundaryIn_empty]
    simp
  | @insert c C hc_not ih =>
    intro hsub
    have hc : c ∈ children T v := hsub (Finset.mem_insert_self c C)
    have hC : C ⊆ children T v := fun d hd => hsub (Finset.mem_insert_of_mem hd)
    have hdisj := disjoint_insert_subtreesOf_subtree T hc hC hc_not
    have hPc : P_node T c =
        (1 - pVar) +
          ∑ S_c ∈ anchoredSubtrees T c,
            zVar ^ S_c.card * pVar ^ S_c.card * (1 - pVar) ^ (boundary T S_c).card := by
      rw [P_node_eq T c]
      have hx : xVar * ∏ d ∈ children T c, P_node T d =
          pVar * (zVar * ∏ d ∈ children T c, P_node T d) := by
        simp only [xVar]
        ring
      have hy : yVar = 1 - pVar := rfl
      rw [hy, hx, hchild c hc, Finset.mul_sum]
      refine congrArg ((1 - pVar) + ·) ?_
      refine Finset.sum_congr rfl fun S_c hSc => ?_
      simp only [anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hSc
      have hpos : 1 ≤ S_c.card := Finset.one_le_card.mpr ⟨c, hSc.1⟩
      have hpow : pVar * pVar ^ (S_c.card - 1) = pVar ^ S_c.card := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      calc
        pVar * (zVar ^ S_c.card * pVar ^ (S_c.card - 1) * (1 - pVar) ^ (boundary T S_c).card)
            = zVar ^ S_c.card * (pVar * pVar ^ (S_c.card - 1)) *
                (1 - pVar) ^ (boundary T S_c).card := by ring
        _ = zVar ^ S_c.card * pVar ^ S_c.card * (1 - pVar) ^ (boundary T S_c).card := by
            rw [hpow]
    have hLHS :
        zVar * ∏ d ∈ insert c C, P_node T d =
          (∑ S₁ ∈ anchoredIn T v C,
            zVar ^ S₁.card * pVar ^ (S₁.card - 1) * (1 - pVar) ^ (boundaryIn T C S₁).card) *
          P_node T c := by
      calc
        zVar * ∏ d ∈ insert c C, P_node T d
            = zVar * (P_node T c * ∏ d ∈ C, P_node T d) := by rw [Finset.prod_insert hc_not]
        _ = (zVar * ∏ d ∈ C, P_node T d) * P_node T c := by ring
        _ = (∑ S₁ ∈ anchoredIn T v C,
              zVar ^ S₁.card * pVar ^ (S₁.card - 1) * (1 - pVar) ^ (boundaryIn T C S₁).card) *
            P_node T c := by rw [ih hC]
    rw [hLHS, hPc, mul_add]
    -- Split RHS by whether c ∈ S
    have hsplit :
        ∑ S ∈ anchoredIn T v (insert c C),
          zVar ^ S.card * pVar ^ (S.card - 1) *
            (1 - pVar) ^ (boundaryIn T (insert c C) S).card =
        (∑ S ∈ (anchoredIn T v (insert c C)).filter (fun S => c ∉ S),
          zVar ^ S.card * pVar ^ (S.card - 1) *
            (1 - pVar) ^ (boundaryIn T (insert c C) S).card) +
        (∑ S ∈ (anchoredIn T v (insert c C)).filter (fun S => c ∈ S),
          zVar ^ S.card * pVar ^ (S.card - 1) *
            (1 - pVar) ^ (boundaryIn T (insert c C) S).card) := by
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not (anchoredIn T v (insert c C))
        (fun S => c ∈ S)
        (fun S => zVar ^ S.card * pVar ^ (S.card - 1) *
          (1 - pVar) ^ (boundaryIn T (insert c C) S).card)).symm
    rw [hsplit]
    refine congrArg₂ (· + ·) ?_ ?_
    · -- Part A: c ∉ S
      rw [Finset.sum_mul, anchoredIn_insert_filter_not_mem T hc hC hc_not]
      refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
      obtain ⟨hbd_eq, hc_not_bd⟩ := boundaryIn_insert_of_mem_anchoredIn T hc hC hc_not hS₁
      rw [hbd_eq, Finset.card_insert_of_notMem hc_not_bd, pow_succ]
      ring
    · -- Part B: c ∈ S
      rw [Finset.sum_mul]
      have hprod :
          (∑ S₁ ∈ anchoredIn T v C,
            (zVar ^ S₁.card * pVar ^ (S₁.card - 1) * (1 - pVar) ^ (boundaryIn T C S₁).card) *
              ∑ S_c ∈ anchoredSubtrees T c,
                zVar ^ S_c.card * pVar ^ S_c.card * (1 - pVar) ^ (boundary T S_c).card) =
          ∑ p ∈ anchoredIn T v C ×ˢ anchoredSubtrees T c,
            (zVar ^ p.1.card * pVar ^ (p.1.card - 1) * (1 - pVar) ^ (boundaryIn T C p.1).card) *
              (zVar ^ p.2.card * pVar ^ p.2.card * (1 - pVar) ^ (boundary T p.2).card) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun S₁ _ => ?_
        rw [Finset.mul_sum]
      rw [hprod]
      refine Finset.sum_nbij' (fun p => p.1 ∪ p.2)
        (fun S => (S \ subtree T c, S ∩ subtree T c)) ?_ ?_ ?_ ?_ ?_
      · -- Maps domain into codomain
        rintro ⟨S₁, S_c⟩ hp
        rw [Finset.mem_product] at hp
        rcases hp with ⟨hS₁, hSc⟩
        simp only [anchoredIn, anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hSc ⊢
        rcases hS₁ with ⟨hS₁_anc, hS₁_sub⟩
        have hSc_sub := anchoredSubtree_subset_subtree T hSc
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Finset.mem_union_right _ hSc.1⟩
        · exact Finset.mem_union_left _ hS₁_anc.1
        · intro w hw
          rw [Finset.mem_union] at hw
          rcases hw with hw₁ | hw₂
          · rcases hS₁_anc.2 w hw₁ with rfl | ⟨hw_root, hpar⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hw_root, Finset.mem_union_left _ hpar⟩
          · rcases hSc.2 w hw₂ with rfl | ⟨hw_root, hpar⟩
            · right
              simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hc
              exact ⟨hc.1, hc.2.symm ▸ Finset.mem_union_left _ hS₁_anc.1⟩
            · exact Or.inr ⟨hw_root, Finset.mem_union_right _ hpar⟩
        · intro w hw
          rw [Finset.mem_union] at hw
          simp only [subtreesOf, Finset.biUnion_insert, Finset.mem_insert, Finset.mem_union]
          rcases hw with hw₁ | hw₂
          · have hw₁' := hS₁_sub hw₁
            rw [Finset.mem_insert] at hw₁'
            rcases hw₁' with rfl | hwC
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hwC)
          · exact Or.inr (Or.inl (hSc_sub hw₂))
      · -- Maps codomain into domain
        intro S hS
        simp only [anchoredIn, anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        rcases hS with ⟨⟨hS_anc, hS_sub⟩, hcS⟩
        rw [Finset.mem_product]
        simp only [anchoredIn, anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩
        · exact Finset.mem_sdiff.mpr ⟨hS_anc.1, not_mem_subtree_of_child T hc⟩
        · intro w hw
          rw [Finset.mem_sdiff] at hw
          rcases hS_anc.2 w hw.1 with rfl | ⟨hw_root, hpar⟩
          · exact Or.inl rfl
          · right
            refine ⟨hw_root, Finset.mem_sdiff.mpr ⟨hpar, ?_⟩⟩
            intro hpar_sub
            exact hw.2 (mem_subtree_of_parent_mem_subtree T hw_root hpar_sub)
        · intro w hw
          rw [Finset.mem_sdiff] at hw
          have hw' := hS_sub hw.1
          simp only [subtreesOf, Finset.biUnion_insert, Finset.mem_insert, Finset.mem_union] at hw' ⊢
          rcases hw' with rfl | hwc | hwC
          · exact Or.inl rfl
          · exact absurd hwc hw.2
          · exact Or.inr hwC
        · exact Finset.mem_inter.mpr ⟨hcS, self_mem_subtree T c⟩
        · intro w hw
          rw [Finset.mem_inter] at hw
          by_cases hwc : w = c
          · exact Or.inl hwc
          · right
            obtain ⟨hw_root, hpar_sub⟩ := parent_mem_subtree_of_mem_subtree_ne T hw.2 hwc
            have hw_ne_v : w ≠ v := fun h => not_mem_subtree_of_child T hc (h ▸ hw.2)
            rcases hS_anc.2 w hw.1 with rfl | ⟨_, hpar_S⟩
            · exact absurd rfl hw_ne_v
            · exact ⟨hw_root, Finset.mem_inter.mpr ⟨hpar_S, hpar_sub⟩⟩
      · -- left_inv
        rintro ⟨S₁, S_c⟩ hp
        rw [Finset.mem_product] at hp
        rcases hp with ⟨hS₁, hSc⟩
        simp only [anchoredIn, anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hSc
        have hSc_sub := anchoredSubtree_subset_subtree T hSc
        have hdisj₁ : Disjoint S₁ (subtree T c) :=
          Finset.disjoint_of_subset_left hS₁.2 hdisj
        ext w <;> simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
        · constructor
          · rintro ⟨h1 | h2, hnot⟩
            · exact h1
            · exact absurd (hSc_sub h2) hnot
          · intro h1
            exact ⟨Or.inl h1, Finset.disjoint_left.mp hdisj₁ h1⟩
        · constructor
          · rintro ⟨h1 | h2, hsub_c⟩
            · exact absurd hsub_c (Finset.disjoint_left.mp hdisj₁ h1)
            · exact h2
          · intro h2
            exact ⟨Or.inr h2, hSc_sub h2⟩
      · -- right_inv
        intro S _
        exact Finset.sdiff_union_inter S (subtree T c)
      · -- Term equality
        rintro ⟨S₁, S_c⟩ hp
        rw [Finset.mem_product] at hp
        rcases hp with ⟨hS₁, hSc⟩
        obtain ⟨hbd_eq, hbd_disj⟩ := boundaryIn_insert_union T hc hC hc_not hS₁ hSc
        simp only [anchoredIn, anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hSc
        have hSc_sub := anchoredSubtree_subset_subtree T hSc
        have hS_disj : Disjoint S₁ S_c :=
          hdisj.mono hS₁.2 hSc_sub
        have hcard_union : (S₁ ∪ S_c).card = S₁.card + S_c.card :=
          Finset.card_union_of_disjoint hS_disj
        have hpos₁ : 1 ≤ S₁.card := Finset.one_le_card.mpr ⟨v, hS₁.1.1⟩
        have hcard_sub : S₁.card + S_c.card - 1 = (S₁.card - 1) + S_c.card := by omega
        rw [hbd_eq, Finset.card_union_of_disjoint hbd_disj, hcard_union, hcard_sub,
          pow_add, pow_add, pow_add]
        ring

private lemma P_node_eq_sum_anchored_aux {n : ℕ} (T : RootedTree n) :
    ∀ (k : ℕ) (v : Fin n), n - depth T v ≤ k →
      zVar * ∏ c ∈ children T v, P_node T c =
        ∑ S ∈ anchoredSubtrees T v,
          zVar ^ S.card * pVar ^ (S.card - 1) * (1 - pVar) ^ (boundary T S).card := by
  intro k
  induction k with
  | zero =>
    intro v hv
    have := depth_lt_n T v
    omega
  | succ k ih =>
    intro v hv
    have hchild : ∀ c ∈ children T v,
        zVar * ∏ d ∈ children T c, P_node T d =
          ∑ S ∈ anchoredSubtrees T c,
            zVar ^ S.card * pVar ^ (S.card - 1) * (1 - pVar) ^ (boundary T S).card := by
      intro c hc
      have hlt := depth_sub_child_lt T hc
      exact ih c (by omega)
    have hmain := P_node_prod_children_subset T hchild (children T v) (Finset.Subset.refl _)
    rw [hmain, anchoredIn_children T v]
    refine Finset.sum_congr rfl fun S hS => ?_
    simp only [anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [boundaryIn_children T hS]

end SubtreeExpansion

theorem P_node_eq_sum_anchored {n : ℕ} (T : RootedTree n) (v : Fin n) :
    zVar * ∏ c ∈ children T v, P_node T c =
      ∑ S ∈ anchoredSubtrees T v,
        zVar ^ S.card * pVar ^ (S.card - 1) * (1 - pVar) ^ (boundary T S).card :=
  P_node_eq_sum_anchored_aux T n v (Nat.sub_le _ _)



open scoped BigOperators

/-! ### Helper lemmas on `depth`, `children`, `cast`, and `reindex` -/

lemma depth_root {n : ℕ} (T : RootedTree n) : depth T T.root = 0 := by
  simp [depth, strictAncestors_root]

lemma mem_children_parent {n : ℕ} (T : RootedTree n) {v : Fin n} (hv : v ≠ T.root) :
    v ∈ children T (T.parent v) := by
  simp [children, hv]

lemma iterate_eq_of_fix {α : Type*} {f : α → α} {r : α} (hfix : f r = r)
    {v : α} {k m : ℕ} (hkm : k ≤ m) (hk : f^[k] v = r) : f^[m] v = r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [add_comm, Function.iterate_add_apply, hk]
  clear hk hkm v
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, hfix]

/-- Cast a `RootedTree n` along an equality `n = m`. -/
def RootedTree.cast {n m : ℕ} (h : n = m) (T : RootedTree n) : RootedTree m :=
  h ▸ T

lemma P_node_cast {n m : ℕ} (h : n = m) (T : RootedTree n) :
    P_node (T.cast h) (T.cast h).root = P_node T T.root := by
  subst h
  rfl

lemma D'_node_cast {n m : ℕ} (h : n = m) (T : RootedTree n) :
    D'_node (T.cast h) = D'_node T := by
  subst h
  rfl

lemma sameUnrootedAdjacentRoots_cast {n m : ℕ} (h : n = m) {T₁ T₂ : RootedTree n}
    (hadj : SameUnrootedAdjacentRoots T₁ T₂) :
    SameUnrootedAdjacentRoots (T₁.cast h) (T₂.cast h) := by
  subst h
  exact hadj

/-- Transport a `RootedTree n` along an equivalence `Fin n ≃ Fin m`. -/
def RootedTree.reindex {n m : ℕ} (e : Fin n ≃ Fin m) (T : RootedTree n) : RootedTree m where
  root := e T.root
  parent v := e (T.parent (e.symm v))
  parent_root := by simp [T.parent_root]
  reaches_root v := by
    have hiter : ∀ k w, (fun u => e (T.parent (e.symm u)))^[k] w = e (T.parent^[k] (e.symm w)) := by
      intro k
      induction k with
      | zero => intro w; simp
      | succ k ih =>
        intro w
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Equiv.symm_apply_apply]
    have hnm : n = m := by simpa using Fintype.card_congr e
    rw [hiter]
    exact congrArg e (parent_iterate_eq_root_of_le T (Nat.le_of_eq hnm) (T.reaches_root (e.symm v)))

lemma children_iso_vertex {n : ℕ} {T₁ T₂ : RootedTree n} (φ : Equiv.Perm (Fin n))
    (hroot : φ T₁.root = T₂.root) (hpar : ∀ v, φ (T₁.parent v) = T₂.parent (φ v)) (v : Fin n) :
    children T₂ (φ v) = (children T₁ v).map φ.toEmbedding := by
  ext w
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨hw_root, hw_par⟩
    refine ⟨φ.symm w, ⟨?_, ?_⟩, φ.apply_symm_apply w⟩
    · intro heq
      apply hw_root
      rw [← φ.apply_symm_apply w, heq, hroot]
    · apply φ.injective
      rw [hpar, φ.apply_symm_apply, hw_par]
  · rintro ⟨c, ⟨hc_root, hc_par⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · intro heq
      apply hc_root
      apply φ.injective
      rw [heq, hroot]
    · rw [← hpar, hc_par]

lemma depth_iso_vertex {n : ℕ} {T₁ T₂ : RootedTree n} (φ : Equiv.Perm (Fin n))
    (hroot : φ T₁.root = T₂.root) (hpar : ∀ v, φ (T₁.parent v) = T₂.parent (φ v)) :
    ∀ k (v : Fin n), T₁.parent^[k] v = T₁.root → depth T₂ (φ v) = depth T₁ v := by
  intro k
  induction k with
  | zero =>
    intro v hv
    simp only [Function.iterate_zero, id_eq] at hv
    rw [hv, hroot, depth_root, depth_root]
  | succ k ih =>
    intro v hv
    by_cases hvr : v = T₁.root
    · rw [hvr, hroot, depth_root, depth_root]
    · have hc1 : v ∈ children T₁ (T₁.parent v) := mem_children_parent T₁ hvr
      have hφr : φ v ≠ T₂.root := by
        intro heq
        apply hvr
        apply φ.injective
        rw [heq, hroot]
      have hc2 : φ v ∈ children T₂ (φ (T₁.parent v)) := by
        simp [children, hφr, hpar v]
      rw [depth_child T₂ hc2, depth_child T₁ hc1]
      congr 1
      apply ih (T₁.parent v)
      rwa [Function.iterate_succ_apply] at hv

theorem D'_node_iso {n : ℕ} {T₁ T₂ : RootedTree n} (h : RootedIso T₁ T₂) :
    D'_node T₁ = D'_node T₂ := by
  rcases h with ⟨φ, hroot, hpar⟩
  unfold D'_node
  refine Fintype.sum_equiv φ _ _ fun v => ?_
  have hd : depth T₂ (φ v) = depth T₁ v := depth_iso_vertex φ hroot hpar n v (T₁.reaches_root v)
  have hch := children_iso_vertex φ hroot hpar v
  rw [hd, hch, Finset.prod_map]
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  exact P_node_iso_vertex φ hroot hpar n c (Nat.sub_le _ _)

lemma P_node_reindex {n m : ℕ} (e : Fin n ≃ Fin m) (T : RootedTree n) :
    P_node (T.reindex e) (T.reindex e).root = P_node T T.root := by
  have hnm : n = m := by simpa using Fintype.card_congr e
  subst hnm
  exact (P_node_iso ⟨e, rfl, fun v => by simp [RootedTree.reindex]⟩).symm

lemma D'_node_reindex {n m : ℕ} (e : Fin n ≃ Fin m) (T : RootedTree n) :
    D'_node (T.reindex e) = D'_node T := by
  have hnm : n = m := by simpa using Fintype.card_congr e
  subst hnm
  exact (D'_node_iso ⟨e, rfl, fun v => by simp [RootedTree.reindex]⟩).symm

/-! ### Decomposition of `P_node` and `D'_node` at the root -/

/-- Product of `P_node` over the children of the root of `T`. -/
noncomputable def rootProd {n : ℕ} (T : RootedTree n) : PZPoly :=
  ∏ c ∈ children T T.root, P_node T c

/-- Sum of `D'_node` terms over all non-root vertices of `T`. -/
noncomputable def nonRootD' {n : ℕ} (T : RootedTree n) : PZPoly :=
  ∑ v ∈ Finset.univ.erase T.root, pVar ^ depth T v * zVar * ∏ c ∈ children T v, P_node T c

lemma P_node_root_eq {n : ℕ} (T : RootedTree n) :
    P_node T T.root = yVar + xVar * rootProd T :=
  P_node_eq T T.root

lemma D'_node_eq_root_add_nonRoot {n : ℕ} (T : RootedTree n) :
    D'_node T = zVar * rootProd T + nonRootD' T := by
  unfold D'_node rootProd nonRootD'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T.root)]
  simp [depth_root]

lemma rootProd_cast {n m : ℕ} (h : n = m) (T : RootedTree n) :
    rootProd (T.cast h) = rootProd T := by
  subst h
  rfl

lemma nonRootD'_cast {n m : ℕ} (h : n = m) (T : RootedTree n) :
    nonRootD' (T.cast h) = nonRootD' T := by
  subst h
  rfl

/-! ### Elementary tree constructors: `singleRootTree` and `attachSubtree` -/

/-- The unique 1-vertex rooted tree on `Fin 1`. -/
def singleRootTree : RootedTree 1 where
  root := 0
  parent _ := 0
  parent_root := rfl
  reaches_root v := by
    have hv : v = 0 := Fin.eq_zero v
    simp [hv]

lemma children_singleRootTree : children singleRootTree singleRootTree.root = ∅ := by
  ext c
  have hc : c = singleRootTree.root := Fin.eq_zero c
  simp [children, hc]

lemma rootProd_singleRootTree : rootProd singleRootTree = 1 := by
  simp [rootProd, children_singleRootTree]

lemma nonRootD'_singleRootTree : nonRootD' singleRootTree = 0 := by
  have he : (Finset.univ.erase singleRootTree.root : Finset (Fin 1)) = ∅ := by
    ext v
    have hv : v = singleRootTree.root := Fin.eq_zero v
    simp [hv]
  unfold nonRootD'
  rw [he]
  simp

/-- Helper embedding `Fin n ↪ Fin (n + m)` via `Fin.castAdd m`. -/
def castAddEmb (n m : ℕ) : Fin n ↪ Fin (n + m) :=
  ⟨Fin.castAdd m, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Helper embedding `Fin m ↪ Fin (n + m)` via `Fin.natAdd n`. -/
def natAddEmb (n m : ℕ) : Fin m ↪ Fin (n + m) :=
  ⟨Fin.natAdd n, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩

lemma castAddEmb_apply (n m : ℕ) (i : Fin n) :
    castAddEmb n m i = Fin.castAdd m i := rfl

lemma natAddEmb_apply (n m : ℕ) (j : Fin m) :
    natAddEmb n m j = Fin.natAdd n j := rfl

lemma castAdd_ne_natAdd {n m : ℕ} (i : Fin n) (j : Fin m) :
    Fin.castAdd m i ≠ Fin.natAdd n j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

/-- Raw parent function for `attachSubtree T S`. -/
def attachParent {n m : ℕ} (T : RootedTree n) (S : RootedTree m) (v : Fin (n + m)) :
    Fin (n + m) :=
  if h : v.1 < n then
    Fin.castAdd m (T.parent ⟨v.1, h⟩)
  else
    let j : Fin m := ⟨v.1 - n, by omega⟩
    if j = S.root then Fin.castAdd m T.root else Fin.natAdd n (S.parent j)

lemma attachParent_left {n m : ℕ} (T : RootedTree n) (S : RootedTree m) (i : Fin n) :
    attachParent T S (Fin.castAdd m i) = Fin.castAdd m (T.parent i) := by
  unfold attachParent
  simp [i.2]

lemma attachParent_right_root {n m : ℕ} (T : RootedTree n) (S : RootedTree m) :
    attachParent T S (Fin.natAdd n S.root) = Fin.castAdd m T.root := by
  unfold attachParent
  have hnot : ¬ (n + S.root.1 < n) := by omega
  simp [hnot]

lemma attachParent_right_ne {n m : ℕ} (T : RootedTree n) (S : RootedTree m)
    {j : Fin m} (hj : j ≠ S.root) :
    attachParent T S (Fin.natAdd n j) = Fin.natAdd n (S.parent j) := by
  unfold attachParent
  have hnot : ¬ (n + j.1 < n) := by omega
  simp [hnot, hj]

/-- Attach `S` as a new child subtree of `T.root` on `Fin (n + m)`. -/
def attachSubtree {n m : ℕ} (T : RootedTree n) (S : RootedTree m) : RootedTree (n + m) where
  root := Fin.castAdd m T.root
  parent := attachParent T S
  parent_root := by
    rw [attachParent_left, T.parent_root]
  reaches_root v := by
    have hfix : attachParent T S (Fin.castAdd m T.root) = Fin.castAdd m T.root := by
      rw [attachParent_left, T.parent_root]
    by_cases hv : v.1 < n
    · set i : Fin n := ⟨v.1, hv⟩
      have hveq : v = Fin.castAdd m i := by ext; rfl
      rw [hveq]
      have hiter : ∀ k (x : Fin n),
          (attachParent T S)^[k] (Fin.castAdd m x) = Fin.castAdd m (T.parent^[k] x) := by
        intro k
        induction k with
        | zero => intro x; rfl
        | succ k ih =>
          intro x
          rw [Function.iterate_succ_apply, attachParent_left, ih, Function.iterate_succ_apply]
      rw [hiter (n + m) i, parent_iterate_eq_root_of_le T (Nat.le_add_right n m) (T.reaches_root i)]
    · set j : Fin m := ⟨v.1 - n, by omega⟩
      have hveq : v = Fin.natAdd n j := by ext; simp [j]; omega
      rw [hveq]
      have hreach : ∀ k (x : Fin m), S.parent^[k] x = S.root →
          (attachParent T S)^[k + 1] (Fin.natAdd n x) = Fin.castAdd m T.root := by
        intro k
        induction k with
        | zero =>
          intro x hx
          simp only [Function.iterate_zero, id_eq] at hx
          rw [hx, Function.iterate_one, attachParent_right_root]
        | succ k ih =>
          intro x hx
          by_cases hxr : x = S.root
          · rw [hxr]
            exact iterate_eq_of_fix hfix (by omega : 1 ≤ k + 2)
              (by rw [Function.iterate_one, attachParent_right_root])
          · rw [Function.iterate_succ_apply, attachParent_right_ne T S hxr]
            apply ih (S.parent x)
            rwa [Function.iterate_succ_apply] at hx
      have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) T.root.2
      exact iterate_eq_of_fix hfix (by omega : m + 1 ≤ n + m) (hreach m j (S.reaches_root j))

lemma attachSubtree_root {n m : ℕ} (T : RootedTree n) (S : RootedTree m) :
    (attachSubtree T S).root = Fin.castAdd m T.root := rfl

lemma attachSubtree_parent_left {n m : ℕ} (T : RootedTree n) (S : RootedTree m) (i : Fin n) :
    (attachSubtree T S).parent (Fin.castAdd m i) = Fin.castAdd m (T.parent i) :=
  attachParent_left T S i

lemma attachSubtree_parent_right_root {n m : ℕ} (T : RootedTree n) (S : RootedTree m) :
    (attachSubtree T S).parent (Fin.natAdd n S.root) = Fin.castAdd m T.root :=
  attachParent_right_root T S

lemma attachSubtree_parent_right_ne {n m : ℕ} (T : RootedTree n) (S : RootedTree m)
    {j : Fin m} (hj : j ≠ S.root) :
    (attachSubtree T S).parent (Fin.natAdd n j) = Fin.natAdd n (S.parent j) :=
  attachParent_right_ne T S hj

lemma fin_add_cases {n m : ℕ} (v : Fin (n + m)) :
    (∃ i : Fin n, v = Fin.castAdd m i) ∨ (∃ j : Fin m, v = Fin.natAdd n j) := by
  by_cases h : v.1 < n
  · exact Or.inl ⟨⟨v.1, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨v.1 - n, by omega⟩, Fin.ext (by simp; omega)⟩

/-! ### `children`, `depth`, `P_node`, `rootProd`, and `nonRootD'` of `attachSubtree` -/

lemma children_attachSubtree_left_ne {n m : ℕ} (T : RootedTree n) (S : RootedTree m)
    {i : Fin n} (hi : i ≠ T.root) :
    children (attachSubtree T S) (Fin.castAdd m i) = (children T i).map (castAddEmb n m) := by
  ext c
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    castAddEmb_apply]
  rw [attachSubtree_root]
  constructor
  · rintro ⟨hc_root, hc_par⟩
    rcases fin_add_cases c with ⟨i', rfl⟩ | ⟨j, rfl⟩
    · rw [attachSubtree_parent_left] at hc_par
      refine ⟨i', ⟨?_, (castAddEmb n m).injective hc_par⟩, rfl⟩
      intro heq
      apply hc_root
      rw [heq]
    · exfalso
      by_cases hj : j = S.root
      · rw [hj, attachSubtree_parent_right_root] at hc_par
        exact hi ((castAddEmb n m).injective hc_par).symm
      · rw [attachSubtree_parent_right_ne T S hj] at hc_par
        exact castAdd_ne_natAdd i (S.parent j) hc_par.symm
  · rintro ⟨i', ⟨hi'_root, hi'_par⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · intro heq
      exact hi'_root ((castAddEmb n m).injective heq)
    · rw [attachSubtree_parent_left, hi'_par]

lemma children_attachSubtree_root {n m : ℕ} (T : RootedTree n) (S : RootedTree m) :
    children (attachSubtree T S) (attachSubtree T S).root =
      insert (Fin.natAdd n S.root) ((children T T.root).map (castAddEmb n m)) := by
  ext c
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_map, castAddEmb_apply]
  rw [attachSubtree_root]
  constructor
  · rintro ⟨hc_root, hc_par⟩
    rcases fin_add_cases c with ⟨i', rfl⟩ | ⟨j, rfl⟩
    · rw [attachSubtree_parent_left] at hc_par
      refine Or.inr ⟨i', ⟨?_, (castAddEmb n m).injective hc_par⟩, rfl⟩
      intro heq
      exact hc_root (by rw [heq])
    · by_cases hj : j = S.root
      · exact Or.inl (by rw [hj])
      · exfalso
        rw [attachSubtree_parent_right_ne T S hj] at hc_par
        exact castAdd_ne_natAdd T.root (S.parent j) hc_par.symm
  · rintro (rfl | ⟨i', ⟨hi'_root, hi'_par⟩, rfl⟩)
    · exact ⟨(castAdd_ne_natAdd T.root S.root).symm, attachSubtree_parent_right_root T S⟩
    · refine ⟨?_, ?_⟩
      · intro heq
        exact hi'_root ((castAddEmb n m).injective heq)
      · rw [attachSubtree_parent_left, hi'_par]

lemma children_attachSubtree_right {n m : ℕ} (T : RootedTree n) (S : RootedTree m) (j : Fin m) :
    children (attachSubtree T S) (Fin.natAdd n j) = (children S j).map (natAddEmb n m) := by
  ext c
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    natAddEmb_apply]
  rw [attachSubtree_root]
  constructor
  · rintro ⟨_, hc_par⟩
    rcases fin_add_cases c with ⟨i, rfl⟩ | ⟨j', rfl⟩
    · rw [attachSubtree_parent_left] at hc_par
      exact absurd hc_par (castAdd_ne_natAdd (T.parent i) j)
    · by_cases hj' : j' = S.root
      · rw [hj', attachSubtree_parent_right_root] at hc_par
        exact absurd hc_par (castAdd_ne_natAdd T.root j)
      · rw [attachSubtree_parent_right_ne T S hj'] at hc_par
        exact ⟨j', ⟨hj', (natAddEmb n m).injective hc_par⟩, rfl⟩
  · rintro ⟨j', ⟨hj'_root, hj'_par⟩, rfl⟩
    exact ⟨(castAdd_ne_natAdd T.root j').symm, by rw [attachSubtree_parent_right_ne T S hj'_root, hj'_par]⟩

lemma depth_attachSubtree_left {n m : ℕ} (T : RootedTree n) (S : RootedTree m) (i : Fin n) :
    depth (attachSubtree T S) (Fin.castAdd m i) = depth T i := by
  have haux : ∀ k (x : Fin n), T.parent^[k] x = T.root →
      depth (attachSubtree T S) (Fin.castAdd m x) = depth T x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [Function.iterate_zero, id_eq] at hx
      rw [hx, ← attachSubtree_root T S, depth_root, depth_root]
    | succ k ih =>
      intro x hx
      by_cases hxr : x = T.root
      · rw [hxr, ← attachSubtree_root T S, depth_root, depth_root]
      · have hcT : x ∈ children T (T.parent x) := mem_children_parent T hxr
        have hcA : Fin.castAdd m x ∈ children (attachSubtree T S) (Fin.castAdd m (T.parent x)) := by
          simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [attachSubtree_root, attachSubtree_parent_left]
          exact ⟨fun heq => hxr ((castAddEmb n m).injective heq), rfl⟩
        rw [depth_child (attachSubtree T S) hcA, depth_child T hcT]
        congr 1
        apply ih (T.parent x)
        rwa [Function.iterate_succ_apply] at hx
  exact haux n i (T.reaches_root i)

lemma depth_attachSubtree_right {n m : ℕ} (T : RootedTree n) (S : RootedTree m) (j : Fin m) :
    depth (attachSubtree T S) (Fin.natAdd n j) = depth S j + 1 := by
  have haux : ∀ k (x : Fin m), S.parent^[k] x = S.root →
      depth (attachSubtree T S) (Fin.natAdd n x) = depth S x + 1 := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [Function.iterate_zero, id_eq] at hx
      rw [hx]
      have hcA : Fin.natAdd n S.root ∈ children (attachSubtree T S) (attachSubtree T S).root := by
        rw [children_attachSubtree_root]
        exact Finset.mem_insert_self _ _
      rw [depth_child (attachSubtree T S) hcA, depth_root, depth_root]
    | succ k ih =>
      intro x hx
      by_cases hxr : x = S.root
      · rw [hxr]
        have hcA : Fin.natAdd n S.root ∈ children (attachSubtree T S) (attachSubtree T S).root := by
          rw [children_attachSubtree_root]
          exact Finset.mem_insert_self _ _
        rw [depth_child (attachSubtree T S) hcA, depth_root, depth_root]
      · have hcS : x ∈ children S (S.parent x) := mem_children_parent S hxr
        have hcA : Fin.natAdd n x ∈ children (attachSubtree T S) (Fin.natAdd n (S.parent x)) := by
          simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [attachSubtree_root, attachSubtree_parent_right_ne T S hxr]
          exact ⟨(castAdd_ne_natAdd T.root x).symm, rfl⟩
        rw [depth_child (attachSubtree T S) hcA, depth_child S hcS]
        congr 1
        apply ih (S.parent x)
        rwa [Function.iterate_succ_apply] at hx
  exact haux m j (S.reaches_root j)

lemma P_node_attachSubtree_right {n m : ℕ} (T : RootedTree n) (S : RootedTree m) (j : Fin m) :
    P_node (attachSubtree T S) (Fin.natAdd n j) = P_node S j := by
  have haux : ∀ k (x : Fin m), m - depth S x ≤ k →
      P_node (attachSubtree T S) (Fin.natAdd n x) = P_node S x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have := depth_lt_n S x
      omega
    | succ k ih =>
      intro x hx
      rw [P_node_eq, P_node_eq, children_attachSubtree_right, Finset.prod_map]
      congr 2
      refine Finset.prod_congr rfl fun c hc => ?_
      have hlt := depth_sub_child_lt S hc
      exact ih c (by omega)
  exact haux m j (Nat.sub_le _ _)

lemma P_node_attachSubtree_left_ne {n m : ℕ} (T : RootedTree n) (S : RootedTree m)
    {i : Fin n} (hi : i ≠ T.root) :
    P_node (attachSubtree T S) (Fin.castAdd m i) = P_node T i := by
  have haux : ∀ k (x : Fin n), x ≠ T.root → n - depth T x ≤ k →
      P_node (attachSubtree T S) (Fin.castAdd m x) = P_node T x := by
    intro k
    induction k with
    | zero =>
      intro x _ hx
      have := depth_lt_n T x
      omega
    | succ k ih =>
      intro x hxr hx
      rw [P_node_eq, P_node_eq, children_attachSubtree_left_ne T S hxr, Finset.prod_map]
      congr 2
      refine Finset.prod_congr rfl fun c hc => ?_
      have hc_ne : c ≠ T.root := (Finset.mem_filter.mp hc).2.1
      have hlt := depth_sub_child_lt T hc
      exact ih c hc_ne (by omega)
  exact haux n i hi (Nat.sub_le _ _)

lemma rootProd_attachSubtree {n m : ℕ} (T : RootedTree n) (S : RootedTree m) :
    rootProd (attachSubtree T S) = P_node S S.root * rootProd T := by
  unfold rootProd
  rw [children_attachSubtree_root]
  have hnotmem : Fin.natAdd n S.root ∉ (children T T.root).map (castAddEmb n m) := by
    simp only [Finset.mem_map, castAddEmb_apply, not_exists, not_and]
    intro c _ heq
    exact castAdd_ne_natAdd c S.root heq
  rw [Finset.prod_insert hnotmem, Finset.prod_map, P_node_attachSubtree_right]
  congr 1
  refine Finset.prod_congr rfl fun c hc => ?_
  have hc_ne : c ≠ T.root := (Finset.mem_filter.mp hc).2.1
  exact P_node_attachSubtree_left_ne T S hc_ne

lemma erase_attachSubtree_root {n m : ℕ} (T : RootedTree n) (S : RootedTree m) :
    (Finset.univ.erase (attachSubtree T S).root : Finset (Fin (n + m))) =
      ((Finset.univ.erase T.root).map (castAddEmb n m)) ∪
      (Finset.univ.map (natAddEmb n m)) := by
  ext v
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
    Finset.mem_map, castAddEmb_apply, natAddEmb_apply, attachSubtree_root]
  constructor
  · intro hv
    rcases fin_add_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · refine Or.inl ⟨i, ?_, rfl⟩
      intro heq
      exact hv (by rw [heq])
    · exact Or.inr ⟨j, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, rfl⟩)
    · intro heq
      exact hi ((castAddEmb n m).injective heq)
    · exact (castAdd_ne_natAdd T.root j).symm

lemma disjoint_castAdd_natAdd {n m : ℕ} (T : RootedTree n) :
    Disjoint ((Finset.univ.erase T.root).map (castAddEmb n m))
      (Finset.univ.map (natAddEmb n m)) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [Finset.mem_map, castAddEmb_apply, natAddEmb_apply] at hv1 hv2
  rcases hv1 with ⟨i, _, rfl⟩
  rcases hv2 with ⟨j, _, heq⟩
  exact castAdd_ne_natAdd i j heq.symm

lemma nonRootD'_attachSubtree {n m : ℕ} (T : RootedTree n) (S : RootedTree m) :
    nonRootD' (attachSubtree T S) = nonRootD' T + pVar * D'_node S := by
  unfold nonRootD' D'_node
  rw [erase_attachSubtree_root T S, Finset.sum_union (disjoint_castAdd_natAdd T),
    Finset.sum_map, Finset.sum_map]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi_ne : i ≠ T.root := (Finset.mem_erase.mp hi).1
    rw [castAddEmb_apply, depth_attachSubtree_left, children_attachSubtree_left_ne T S hi_ne,
      Finset.prod_map]
    refine congrArg (pVar ^ depth T i * zVar * ·) ?_
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [castAddEmb_apply]
    exact P_node_attachSubtree_left_ne T S (Finset.mem_filter.mp hc).2.1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [natAddEmb_apply, depth_attachSubtree_right, children_attachSubtree_right, Finset.prod_map]
    have hprod :
        (∏ c ∈ children S j, P_node (attachSubtree T S) (natAddEmb n m c)) =
        ∏ c ∈ children S j, P_node S c := by
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [natAddEmb_apply]
      exact P_node_attachSubtree_right T S c
    rw [hprod, pow_succ', mul_assoc, mul_assoc, mul_assoc]

/-! ### Converting inductive `RTree` to `RootedTree t.size` -/

mutual
  /-- Convert an inductive rooted tree `t : RTree` into a `RootedTree t.size`. -/
  def toRootedTree : (t : RTree) → RootedTree t.size
    | .node cs => attachForest cs

  /-- Build a rooted tree whose root has the forest `cs` attached as child subtrees. -/
  def attachForest : (cs : List RTree) → RootedTree (1 + RForest.size cs)
    | [] => singleRootTree
    | t :: ts =>
      (attachSubtree (attachForest ts) (toRootedTree t)).cast (by
        simp only [RForest.size]
        omega)
end

lemma mem_size_le_forest_size {u : RTree} {cs : List RTree} (hu : u ∈ cs) :
    u.size ≤ RForest.size cs := by
  induction cs with
  | nil => cases hu
  | cons t ts ih =>
    simp only [RForest.size]
    rcases List.mem_cons.mp hu with rfl | hmem
    · omega
    · have := ih hmem; omega

lemma attachForest_props (cs : List RTree)
    (ih : ∀ u ∈ cs,
      P_node (toRootedTree u) (toRootedTree u).root = P_tree u ∧
      D'_node (toRootedTree u) = D'_tree u) :
    rootProd (attachForest cs) = P_forest cs ∧
    nonRootD' (attachForest cs) = pVar * D'_forest cs := by
  induction cs with
  | nil =>
    simp only [attachForest, P_forest, D'_forest, mul_zero]
    exact ⟨rootProd_singleRootTree, nonRootD'_singleRootTree⟩
  | cons t ts ihts =>
    have ht := ih t (List.mem_cons_self ..)
    have hts := ihts fun u hu => ih u (List.mem_cons_of_mem t hu)
    constructor
    · simp only [attachForest, rootProd_cast, rootProd_attachSubtree, P_forest]
      rw [ht.1, hts.1]
    · simp only [attachForest, nonRootD'_cast, nonRootD'_attachSubtree, D'_forest]
      rw [ht.2, hts.2]
      ring

lemma toRootedTree_props (t : RTree) :
    P_node (toRootedTree t) (toRootedTree t).root = P_tree t ∧
    D'_node (toRootedTree t) = D'_tree t := by
  match t with
  | .node cs =>
    have hcs : ∀ u ∈ cs,
        P_node (toRootedTree u) (toRootedTree u).root = P_tree u ∧
        D'_node (toRootedTree u) = D'_tree u := by
      intro u hu
      have hlt : u.size < (RTree.node cs).size := by
        have hle := mem_size_le_forest_size hu
        simp only [RTree.size]
        omega
      exact toRootedTree_props u
    have hf := attachForest_props cs hcs
    constructor
    · change P_node (attachForest cs) (attachForest cs).root = P_tree (.node cs)
      rw [P_node_root_eq, hf.1, P_tree]
    · change D'_node (attachForest cs) = D'_tree (.node cs)
      rw [D'_node_eq_root_add_nonRoot, hf.1, hf.2, D'_tree]
termination_by t.size

/-- `P_node` at the root of `toRootedTree t` equals the inductive polynomial `P_tree t`. -/
theorem P_node_toRootedTree (t : RTree) :
    P_node (toRootedTree t) (toRootedTree t).root = P_tree t :=
  (toRootedTree_props t).1

/-- `D'_node` of `toRootedTree t` equals the inductive polynomial `D'_tree t`. -/
theorem D'_node_toRootedTree (t : RTree) :
    D'_node (toRootedTree t) = D'_tree t :=
  (toRootedTree_props t).2

/-! ### Adjacent rootings (`SameUnrootedAdjacentRoots`) for two forests -/

/-- Swap equivalence `Fin (m + n) ≃ Fin (n + m)` exchanging the left `Fin m` and right `Fin n`
blocks. -/
def finAddComm (m n : ℕ) : Fin (m + n) ≃ Fin (n + m) where
  toFun v :=
    if h : v.1 < m then Fin.natAdd n ⟨v.1, h⟩
    else Fin.castAdd m ⟨v.1 - m, by omega⟩
  invFun v :=
    if h : v.1 < n then Fin.natAdd m ⟨v.1, h⟩
    else Fin.castAdd n ⟨v.1 - n, by omega⟩
  left_inv v := by
    ext
    by_cases h : v.1 < m
    · have hnot : ¬ (n + v.1 < n) := by omega
      simp [h, hnot]
    · have hlt : v.1 - m < n := by omega
      simp [h, hlt]
      omega
  right_inv v := by
    ext
    by_cases h : v.1 < n
    · have hnot : ¬ (m + v.1 < m) := by omega
      simp [h, hnot]
    · have hlt : v.1 - n < m := by omega
      simp [h, hlt]
      omega

lemma finAddComm_castAdd {m n : ℕ} (j : Fin m) :
    finAddComm m n (Fin.castAdd n j) = Fin.natAdd n j := by
  ext
  simp [finAddComm, j.2]

lemma finAddComm_natAdd {m n : ℕ} (i : Fin n) :
    finAddComm m n (Fin.natAdd m i) = Fin.castAdd m i := by
  ext
  have hnot : ¬ (m + i.1 < m) := by omega
  simp [finAddComm, hnot]

lemma finAddComm_symm_castAdd {m n : ℕ} (i : Fin n) :
    (finAddComm m n).symm (Fin.castAdd m i) = Fin.natAdd m i := by
  ext
  simp [finAddComm, i.2]

lemma finAddComm_symm_natAdd {m n : ℕ} (j : Fin m) :
    (finAddComm m n).symm (Fin.natAdd n j) = Fin.castAdd n j := by
  ext
  have hnot : ¬ (n + j.1 < n) := by omega
  simp [finAddComm, hnot]

lemma sameUnrootedAdjacentRoots_attachSubtree {n m : ℕ}
    (T : RootedTree n) (S : RootedTree m) :
    SameUnrootedAdjacentRoots (attachSubtree T S)
      ((attachSubtree S T).reindex (finAddComm m n)) := by
  have hroot2 : ((attachSubtree S T).reindex (finAddComm m n)).root = Fin.natAdd n S.root := by
    simp [RootedTree.reindex, attachSubtree_root, finAddComm_castAdd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [attachSubtree_root, hroot2]
    exact castAdd_ne_natAdd T.root S.root
  · rw [attachSubtree_root, hroot2, attachSubtree_parent_right_root]
  · rw [attachSubtree_root, hroot2]
    simp [RootedTree.reindex, finAddComm_symm_castAdd, attachSubtree_parent_right_root,
      finAddComm_castAdd]
  · intro v hv1 hv2
    rw [attachSubtree_root] at hv1
    rw [hroot2] at hv2
    rcases fin_add_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · have hi : i ≠ T.root := fun heq => hv1 (by rw [heq])
      rw [attachSubtree_parent_left]
      simp [RootedTree.reindex, finAddComm_symm_castAdd, attachSubtree_parent_right_ne S T hi,
        finAddComm_natAdd]
    · have hj : j ≠ S.root := fun heq => hv2 (by rw [heq])
      rw [attachSubtree_parent_right_ne T S hj]
      simp [RootedTree.reindex, finAddComm_symm_natAdd, attachSubtree_parent_left,
        finAddComm_castAdd]

/-- For any two forests `f₁, f₂ : List RTree`, the trees `B(B(f₂) :: f₁)` and `B(B(f₁) :: f₂)`
are realized as adjacent rootings of the same underlying unrooted tree. -/
theorem exists_adjacent_rootings (f₁ f₂ : List RTree) :
    ∃ (T₁ T₂ : RootedTree (RTree.node (RTree.node f₂ :: f₁)).size),
      SameUnrootedAdjacentRoots T₁ T₂ ∧
      P_node T₁ T₁.root = P_tree (.node (.node f₂ :: f₁)) ∧
      P_node T₂ T₂.root = P_tree (.node (.node f₁ :: f₂)) ∧
      D'_node T₁ = D'_tree (.node (.node f₂ :: f₁)) ∧
      D'_node T₂ = D'_tree (.node (.node f₁ :: f₂)) := by
  let U₁ : RootedTree (1 + RForest.size f₁) := attachForest f₁
  let U₂ : RootedTree (1 + RForest.size f₂) := attachForest f₂
  have h1 : (1 + RForest.size f₁) + (1 + RForest.size f₂) =
      (RTree.node (RTree.node f₂ :: f₁)).size := by
    simp only [RTree.size, RForest.size]
    omega
  have h2 : (1 + RForest.size f₂) + (1 + RForest.size f₁) =
      (RTree.node (RTree.node f₁ :: f₂)).size := by
    simp only [RTree.size, RForest.size]
    omega
  let A₁ : RootedTree ((1 + RForest.size f₁) + (1 + RForest.size f₂)) := attachSubtree U₁ U₂
  let A₂ : RootedTree ((1 + RForest.size f₁) + (1 + RForest.size f₂)) :=
    (attachSubtree U₂ U₁).reindex (finAddComm (1 + RForest.size f₂) (1 + RForest.size f₁))
  refine ⟨A₁.cast h1, A₂.cast h1, ?_, ?_, ?_, ?_, ?_⟩
  · exact sameUnrootedAdjacentRoots_cast h1 (sameUnrootedAdjacentRoots_attachSubtree U₁ U₂)
  · have hEq : A₁.cast h1 = toRootedTree (.node (.node f₂ :: f₁)) := rfl
    rw [hEq, P_node_toRootedTree]
  · rw [P_node_cast, P_node_reindex]
    have hEq : (attachSubtree U₂ U₁).cast h2 = toRootedTree (.node (.node f₁ :: f₂)) := rfl
    rw [← P_node_cast h2 (attachSubtree U₂ U₁), hEq, P_node_toRootedTree]
  · have hEq : A₁.cast h1 = toRootedTree (.node (.node f₂ :: f₁)) := rfl
    rw [hEq, D'_node_toRootedTree]
  · rw [D'_node_cast, D'_node_reindex]
    have hEq : (attachSubtree U₂ U₁).cast h2 = toRootedTree (.node (.node f₁ :: f₂)) := rfl
    rw [← D'_node_cast h2 (attachSubtree U₂ U₁), hEq, D'_node_toRootedTree]



open scoped BigOperators
open Polynomial

/-- Linearity of `betaInt` over a finite sum. -/
private lemma betaInt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → PZPoly) :
    betaInt (∑ i ∈ s, f i) = ∑ i ∈ s, betaInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [betaInt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, betaInt_add, ih, Finset.sum_insert ha]

/-- Exact value of `betaInt` on a single anchored-subtree monomial `z^|S| p^(d + |S| - 1) (1 - p)^b`. -/
private lemma betaInt_anchored_term (d m b : ℕ) :
    betaInt (zVar ^ m * pVar ^ d * (1 - pVar) ^ b) =
      Polynomial.C (((Nat.factorial d : ℚ) * (Nat.factorial b : ℚ)) /
        (Nat.factorial (d + b + 1) : ℚ)) * (Polynomial.X : ZPoly) ^ m := by
  have h1 :
      zVar ^ m * pVar ^ d * (1 - pVar) ^ b =
        Polynomial.C ((Polynomial.X : ZPoly) ^ m) * ((Polynomial.X : PZPoly) ^ d * (1 - Polynomial.X) ^ b) := by
    simp only [zVar, pVar, map_pow]
    ring
  rw [h1, betaInt_C_mul, betaInt_pow_mul_one_sub_pow, mul_comm]

/-- For every rooted tree `T` on `Fin n` and every order `m`, the expected number of bonsai
trees of order `m` equals the `z^m`-coefficient of `betaInt (D'_node T)`. -/
theorem expectedBonsaiCount_eq_betaInt {n : ℕ} (T : RootedTree n) (m : ℕ) :
    expectedBonsaiCount T m = (betaInt (D'_node T)).coeff m := by
  classical
  have hLHS :
      expectedBonsaiCount T m =
        ∑ v : Fin n,
          ∑ S ∈ (anchoredSubtrees T v).filter (fun S => S.card = m),
            ((Nat.factorial (depth T v + (S.card - 1)) : ℚ) * (Nat.factorial (boundary T S).card : ℚ)) /
              (Nat.factorial (depth T v + (S.card - 1) + (boundary T S).card + 1) : ℚ) := by
    unfold expectedBonsaiCount bonsaiCount
    have hsum_cast :
        (∑ L : Equiv.Perm (Fin n),
            (((Finset.univ.filter (fun v => IsRecord T L v ∧ (bonsaiComponent T L v).card = m)).card : ℕ) : ℚ)) =
          ∑ v : Fin n,
            ((Finset.univ.filter (fun L : Equiv.Perm (Fin n) =>
              IsRecord T L v ∧ (bonsaiComponent T L v).card = m)).card : ℚ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
    rw [hsum_cast, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hpart :
        (Finset.univ.filter (fun L : Equiv.Perm (Fin n) =>
            IsRecord T L v ∧ (bonsaiComponent T L v).card = m)).card =
          ∑ S ∈ (anchoredSubtrees T v).filter (fun S => S.card = m),
            (Finset.univ.filter (fun L : Equiv.Perm (Fin n) =>
              (∀ a ∈ strictAncestors T v ∪ S.erase v, L a < L v) ∧
              (∀ b ∈ boundary T S, L v < L b))).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext L
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          anchoredSubtrees]
        constructor
        · rintro ⟨hrec, hcard⟩
          refine ⟨bonsaiComponent T L v, ⟨?_, hcard⟩, ?_⟩
          · exact ((bonsaiComponent_iff_anchored T L v (bonsaiComponent T L v)).mp ⟨hrec, rfl⟩).1
          · exact ((bonsaiComponent_iff_anchored T L v (bonsaiComponent T L v)).mp ⟨hrec, rfl⟩).2
        · rintro ⟨S, ⟨hanch, hcard⟩, hlt, hgt⟩
          have hpair := (bonsaiComponent_iff_anchored T L v S).mpr ⟨hanch, hlt, hgt⟩
          exact ⟨hpair.1, hpair.2.symm ▸ hcard⟩
      · intro S₁ hS₁ S₂ hS₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro L hL₁ hL₂
        rw [Finset.mem_coe] at hS₁ hS₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, anchoredSubtrees] at hS₁ hS₂ hL₁ hL₂
        have h1 := ((bonsaiComponent_iff_anchored T L v S₁).mpr ⟨hS₁.1, hL₁.1, hL₁.2⟩).2
        have h2 := ((bonsaiComponent_iff_anchored T L v S₂).mpr ⟨hS₂.1, hL₂.1, hL₂.2⟩).2
        exact hne (h1.symm.trans h2)
    rw [hpart, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun S hS => ?_
    simp only [Finset.mem_filter, anchoredSubtrees, Finset.mem_univ, true_and] at hS
    rcases anchoredSubtree_disjoint T v S hS.1 with ⟨hvA, hvB, hAB, hcardA⟩
    rw [prob_perm_lt_and_gt v (strictAncestors T v ∪ S.erase v) (boundary T S) hvA hvB hAB, hcardA]
  have hRHS :
      (betaInt (D'_node T)).coeff m =
        ∑ v : Fin n,
          ∑ S ∈ (anchoredSubtrees T v).filter (fun S => S.card = m),
            ((Nat.factorial (depth T v + (S.card - 1)) : ℚ) * (Nat.factorial (boundary T S).card : ℚ)) /
              (Nat.factorial (depth T v + (S.card - 1) + (boundary T S).card + 1) : ℚ) := by
    unfold D'_node
    rw [betaInt_finset_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hmul :
        pVar ^ depth T v * zVar * ∏ c ∈ children T v, P_node T c =
          ∑ S ∈ anchoredSubtrees T v,
            zVar ^ S.card * pVar ^ (depth T v + (S.card - 1)) * (1 - pVar) ^ (boundary T S).card := by
      rw [mul_assoc, P_node_eq_sum_anchored T v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [pow_add]
      ring
    rw [hmul, betaInt_finset_sum, Polynomial.finsetSum_coeff]
    have hterm :
        ∀ S ∈ anchoredSubtrees T v,
          (betaInt (zVar ^ S.card * pVar ^ (depth T v + (S.card - 1)) *
              (1 - pVar) ^ (boundary T S).card)).coeff m =
            if S.card = m then
              ((Nat.factorial (depth T v + (S.card - 1)) : ℚ) * (Nat.factorial (boundary T S).card : ℚ)) /
                (Nat.factorial (depth T v + (S.card - 1) + (boundary T S).card + 1) : ℚ)
            else 0 := by
      intro S _
      rw [betaInt_anchored_term, Polynomial.coeff_C_mul_X_pow]
      by_cases h : m = S.card
      · simp [h]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_filter]
  rw [hLHS, hRHS]

/-- Generic transport from any two forests `(f₁, f₂)` whose joined rootings differ in `P_tree`
and agree in `betaInt ∘ D'_tree`. Keeps `whnf` completely O(1) without expanding tree sizes. -/
private theorem pair_from_forests {f₁ f₂ : List RTree} {N : ℕ}
    (hsize : (RTree.node (RTree.node f₂ :: f₁)).size = N)
    (hPne : P_tree (.node (.node f₂ :: f₁)) ≠ P_tree (.node (.node f₁ :: f₂)))
    (hDeq : betaInt (D'_tree (.node (.node f₂ :: f₁))) = betaInt (D'_tree (.node (.node f₁ :: f₂)))) :
    ∃ (T₁ T₂ : RootedTree N),
      SameUnrootedAdjacentRoots T₁ T₂ ∧
      ¬ RootedIso T₁ T₂ ∧
      ∀ m : ℕ, expectedBonsaiCount T₁ m = expectedBonsaiCount T₂ m := by
  subst hsize
  obtain ⟨T₁, T₂, hadj, hP1, hP2, hD1, hD2⟩ := exists_adjacent_rootings f₁ f₂
  refine ⟨T₁, T₂, hadj, ?_, ?_⟩
  · intro hiso
    have hPeq := P_node_iso hiso
    rw [hP1, hP2] at hPeq
    exact hPne hPeq
  · intro m
    rw [expectedBonsaiCount_eq_betaInt, expectedBonsaiCount_eq_betaInt, hD1, hD2, hDeq]

/-- Forest of `k` leaves, of total order `k`. -/
def leafForest (k : ℕ) : List RTree := List.replicate k leafT

lemma leafForest_size (k : ℕ) : RForest.size (leafForest k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [leafForest, List.replicate_succ, RForest.size, leafT, RTree.size] at ih ⊢
    omega

/-- **Main Theorem (first infinite family):** For every `k : ℕ`, there exist two adjacent,
non-isomorphic rootings of the same unrooted tree of order `134 + 18 * k` with identical
expected bonsai counts at every order `m`. -/
theorem counterexample_family_134_plus_18k (k : ℕ) :
    ∃ (T₁ T₂ : RootedTree (134 + 18 * k)),
      SameUnrootedAdjacentRoots T₁ T₂ ∧
      ¬ RootedIso T₁ T₂ ∧
      ∀ m : ℕ, expectedBonsaiCount T₁ m = expectedBonsaiCount T₂ m := by
  let K := leafForest k
  have hsize : (WPlus K).size = 134 + 18 * k := by
    rw [WPlus_size, leafForest_size]
  exact pair_from_forests hsize (P_tree_W_ne K) (betaInt_D'_W_eq K)

/-- Explicit 134-vertex counterexample (`k = 0`). -/
theorem counterexample_order_134 :
    ∃ (T₁ T₂ : RootedTree 134),
      SameUnrootedAdjacentRoots T₁ T₂ ∧
      ¬ RootedIso T₁ T₂ ∧
      ∀ m : ℕ, expectedBonsaiCount T₁ m = expectedBonsaiCount T₂ m :=
  counterexample_family_134_plus_18k 0

/-! ### Bridge from `Bonsai69Disproof.RootedTree` to `SimpleGraph (Fin n)` -/

section GraphBridge

/-- Undirected `SimpleGraph (Fin n)` underlying a `RootedTree n`. -/
def toSimpleGraph {n : ℕ} (T : RootedTree n) : SimpleGraph (Fin n) where
  Adj u v := (u ≠ T.root ∧ T.parent u = v) ∨ (v ≠ T.root ∧ T.parent v = u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by
    rcases h with ⟨hv, hp⟩ | ⟨hv, hp⟩ <;> exact hv (eq_root_of_parent_eq_self T hp)⟩

private lemma adj_parent {n : ℕ} (T : RootedTree n) {v : Fin n} (hv : v ≠ T.root) :
    (toSimpleGraph T).Adj v (T.parent v) :=
  Or.inl ⟨hv, rfl⟩

private lemma reachable_root_of_iter {n : ℕ} (T : RootedTree n) :
    ∀ k (v : Fin n), T.parent^[k] v = T.root → (toSimpleGraph T).Reachable v T.root := by
  intro k
  induction k with
  | zero =>
    intro v hv
    simp only [Function.iterate_zero, id_eq] at hv
    rw [hv]
  | succ k ih =>
    intro v hv
    by_cases hvr : v = T.root
    · rw [hvr]
    · have hstep : (toSimpleGraph T).Reachable v (T.parent v) :=
        SimpleGraph.Adj.reachable (adj_parent T hvr)
      have hrest : (toSimpleGraph T).Reachable (T.parent v) T.root :=
        ih (T.parent v) (by rwa [Function.iterate_succ_apply] at hv)
      exact hstep.trans hrest

private lemma toSimpleGraph_connected {n : ℕ} (T : RootedTree n) :
    (toSimpleGraph T).Connected := by
  have : Nonempty (Fin n) := ⟨T.root⟩
  refine ⟨fun u v => ?_⟩
  have hu := reachable_root_of_iter T n u (T.reaches_root u)
  have hv := reachable_root_of_iter T n v (T.reaches_root v)
  exact hu.trans hv.symm

private lemma toSimpleGraph_card_edgeSet {n : ℕ} (T : RootedTree n) :
    Nat.card (toSimpleGraph T).edgeSet + 1 = Nat.card (Fin n) := by
  classical
  have hbij : Function.Bijective
      (fun v : {x : Fin n // x ≠ T.root} =>
        (⟨s(v.1, T.parent v.1), by
          change (toSimpleGraph T).Adj v.1 (T.parent v.1)
          exact adj_parent T v.2⟩ : (toSimpleGraph T).edgeSet)) := by
    constructor
    · rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
      apply Subtype.ext
      have hs : s(u, T.parent u) = s(v, T.parent v) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exfalso
        have hcyc : T.parent^[2] u = u := by
          rw [Function.iterate_succ_apply', Function.iterate_one, h2, h1]
        exact parent_iterate_ne_self T hu (by omega) hcyc
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        change (toSimpleGraph T).Adj u v at he
        rcases he with ⟨hu, hp⟩ | ⟨hv, hp⟩
        · exact ⟨⟨u, hu⟩, Subtype.ext (by simp [hp])⟩
        · exact ⟨⟨v, hv⟩, Subtype.ext (by dsimp only; rw [hp, Sym2.eq_swap])⟩
  have hcard_e : Nat.card (toSimpleGraph T).edgeSet = Nat.card {x : Fin n // x ≠ T.root} :=
    (Nat.card_eq_of_bijective _ hbij).symm
  rw [hcard_e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsub : Fintype.card {x : Fin n // x ≠ T.root} = (Finset.univ.erase T.root).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ T.root), Finset.card_fin]
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) T.root.2
  omega

private lemma toSimpleGraph_isTree {n : ℕ} (T : RootedTree n) :
    (toSimpleGraph T).IsTree :=
  SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨toSimpleGraph_connected T, toSimpleGraph_card_edgeSet T⟩

/-- Canonical parent walk from `v` to `T.root` of length `depth T v`. -/
private def depthPath {n : ℕ} (T : RootedTree n) (v : Fin n) :
    (toSimpleGraph T).Walk v T.root :=
  if hv : v = T.root then
    hv ▸ SimpleGraph.Walk.nil
  else
    have _ : depth T (T.parent v) < depth T v := depth_parent_lt T hv
    SimpleGraph.Walk.cons (adj_parent T hv) (depthPath T (T.parent v))
termination_by depth T v

private lemma mem_depthPath_support {n : ℕ} (T : RootedTree n) (v w : Fin n) :
    w ∈ (depthPath T v).support ↔ w = v ∨ IsStrictAncestor T w v := by
  unfold depthPath
  by_cases hv : v = T.root
  · subst hv
    simp only [↓reduceDIte, SimpleGraph.Walk.support_nil, List.mem_singleton]
    constructor
    · exact Or.inl
    · rintro (rfl | hanc)
      · rfl
      · exact absurd rfl (ne_root_of_isStrictAncestor T hanc)
  · simp only [hv, ↓reduceDIte, SimpleGraph.Walk.support_cons, List.mem_cons]
    have hlt : depth T (T.parent v) < depth T v := depth_parent_lt T hv
    rw [mem_depthPath_support T (T.parent v) w]
    have hch := mem_children_parent T hv
    have hmem : IsStrictAncestor T w v ↔ w = T.parent v ∨ IsStrictAncestor T w (T.parent v) := by
      have := Finset.ext_iff.mp (strictAncestors_child T hch) w
      simpa only [strictAncestors, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert] using this
    rw [hmem]
termination_by depth T v

private lemma depthPath_isPath {n : ℕ} (T : RootedTree n) (v : Fin n) :
    (depthPath T v).IsPath := by
  unfold depthPath
  by_cases hv : v = T.root
  · subst hv
    simp only [↓reduceDIte]
    exact SimpleGraph.Walk.IsPath.nil
  · simp only [hv, ↓reduceDIte]
    have hlt : depth T (T.parent v) < depth T v := depth_parent_lt T hv
    refine SimpleGraph.Walk.IsPath.cons (depthPath_isPath T (T.parent v)) ?_
    rw [mem_depthPath_support]
    rintro (heq | hanc)
    · have := congrArg (depth T) heq
      omega
    · have hlt2 := depth_lt_of_isStrictAncestor T hanc
      omega
termination_by depth T v

private lemma isAncestor_iff {n : ℕ} (T : RootedTree n) (u v : Fin n) :
    OMA.S_expected_bonsai_counts_determine_rooted_tree.IsAncestor (toSimpleGraph T) T.root u v ↔
      IsStrictAncestor T u v := by
  unfold OMA.S_expected_bonsai_counts_determine_rooted_tree.IsAncestor
  constructor
  · rintro ⟨hne, p, hp, hu⟩
    have huniq := (toSimpleGraph_isTree T).existsUnique_path v T.root
    have hp_eq : p = depthPath T v := huniq.unique hp (depthPath_isPath T v)
    rw [hp_eq, mem_depthPath_support] at hu
    rcases hu with rfl | hanc
    · exact absurd rfl hne
    · exact hanc
  · intro hanc
    refine ⟨hanc.1, depthPath T v, depthPath_isPath T v, ?_⟩
    rw [mem_depthPath_support]
    exact Or.inr hanc

private lemma isParent_iff {n : ℕ} (T : RootedTree n) (w v : Fin n) :
    OMA.S_expected_bonsai_counts_determine_rooted_tree.IsParent (toSimpleGraph T) T.root w v ↔
      v ≠ T.root ∧ T.parent v = w := by
  unfold OMA.S_expected_bonsai_counts_determine_rooted_tree.IsParent
  rw [isAncestor_iff]
  constructor
  · rintro ⟨hadj, hanc⟩
    rcases hadj with ⟨hv, hp⟩ | ⟨hw, hp⟩
    · exact ⟨hv, hp⟩
    · exfalso
      exact isStrictAncestor_asymm T hanc (hp ▸ isStrictAncestor_parent T hw)
  · rintro ⟨hv, rfl⟩
    exact ⟨adj_parent T hv, isStrictAncestor_parent T hv⟩

private lemma isRecord_iff {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n)) (v : Fin n) :
    OMA.S_expected_bonsai_counts_determine_rooted_tree.IsRecord (toSimpleGraph T) T.root L v ↔
      IsRecord T L v := by
  unfold OMA.S_expected_bonsai_counts_determine_rooted_tree.IsRecord IsRecord
  simp_rw [isAncestor_iff]

private lemma bonsaiGraph_adj_iff {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n))
    (u v : Fin n) :
    (OMA.S_expected_bonsai_counts_determine_rooted_tree.bonsaiGraph
        (toSimpleGraph T) T.root L).Adj u v ↔
      (¬ IsRecord T L u ∧ u ≠ T.root ∧ T.parent u = v) ∨
      (¬ IsRecord T L v ∧ v ≠ T.root ∧ T.parent v = u) := by
  unfold OMA.S_expected_bonsai_counts_determine_rooted_tree.bonsaiGraph
  rw [SimpleGraph.deleteEdges_adj]
  simp only [Set.mem_ofPred_eq, isRecord_iff, isParent_iff]
  constructor
  · rintro ⟨hadj, hnot⟩
    rcases hadj with ⟨hu, hp⟩ | ⟨hv, hp⟩
    · left
      refine ⟨fun hrec => hnot ⟨u, v, rfl, hu, hrec, hu, hp⟩, hu, hp⟩
    · right
      refine ⟨fun hrec => hnot ⟨v, u, Sym2.eq_swap, hv, hrec, hv, hp⟩, hv, hp⟩
  · rintro (⟨hrec, hu, hp⟩ | ⟨hrec, hv, hp⟩)
    · refine ⟨Or.inl ⟨hu, hp⟩, ?_⟩
      rintro ⟨a, b, hs, ha, harec, _, hab⟩
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hrec harec
      · have hcyc : T.parent^[2] v = v := by
          rw [Function.iterate_succ_apply', Function.iterate_one, hab, hp]
        exact parent_iterate_ne_self T ha (by omega) hcyc
    · refine ⟨Or.inr ⟨hv, hp⟩, ?_⟩
      rintro ⟨a, b, hs, ha, harec, _, hab⟩
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hcyc : T.parent^[2] v = v := by
          rw [Function.iterate_succ_apply', Function.iterate_one, hp, hab]
        exact parent_iterate_ne_self T hv (by omega) hcyc
      · exact hrec harec

private lemma bonsaiGraph_reachable_bonsaiRoot {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n))
    (w : Fin n) :
    (OMA.S_expected_bonsai_counts_determine_rooted_tree.bonsaiGraph
      (toSimpleGraph T) T.root L).Reachable w (bonsaiRoot T L w) := by
  induction hd : depth T w using Nat.strong_induction_on generalizing w with
  | _ d ih =>
    by_cases hrec : IsRecord T L w
    · rw [bonsaiRoot_of_isRecord T L hrec]
    · have hw_root : w ≠ T.root := fun hr => hrec (hr ▸ isRecord_root T L)
      have hadj : (OMA.S_expected_bonsai_counts_determine_rooted_tree.bonsaiGraph
          (toSimpleGraph T) T.root L).Adj w (T.parent w) :=
        (bonsaiGraph_adj_iff T L w (T.parent w)).mpr (Or.inl ⟨hrec, hw_root, rfl⟩)
      rw [bonsaiRoot_of_not_isRecord T L hrec]
      have hlt : depth T (T.parent w) < d := by rw [← hd]; exact depth_parent_lt T hw_root
      exact hadj.reachable.trans (ih (depth T (T.parent w)) hlt (T.parent w) rfl)

private lemma bonsaiRoot_eq_of_reachable {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n))
    {u v : Fin n}
    (h : (OMA.S_expected_bonsai_counts_determine_rooted_tree.bonsaiGraph
      (toSimpleGraph T) T.root L).Reachable u v) :
    bonsaiRoot T L u = bonsaiRoot T L v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    rw [← ih]
    rw [bonsaiGraph_adj_iff] at hab
    rcases hab with ⟨ha, _, hp⟩ | ⟨hb, _, hp⟩
    · rw [← hp, bonsaiRoot_of_not_isRecord T L ha]
    · rw [← hp, ← bonsaiRoot_of_not_isRecord T L hb]

private lemma bonsaiGraph_reachable_iff {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n))
    (u v : Fin n) :
    (OMA.S_expected_bonsai_counts_determine_rooted_tree.bonsaiGraph
      (toSimpleGraph T) T.root L).Reachable u v ↔
      bonsaiRoot T L u = bonsaiRoot T L v := by
  constructor
  · exact bonsaiRoot_eq_of_reachable T L
  · intro h
    have hu := bonsaiGraph_reachable_bonsaiRoot T L u
    have hv := bonsaiGraph_reachable_bonsaiRoot T L v
    rw [h] at hu
    exact hu.trans hv.symm

private lemma bonsaiCount_eq {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n)) (m : ℕ) :
    OMA.S_expected_bonsai_counts_determine_rooted_tree.bonsaiCount
      (toSimpleGraph T) T.root L m = bonsaiCount T L m := by
  classical
  let G := OMA.S_expected_bonsai_counts_determine_rooted_tree.bonsaiGraph
    (toSimpleGraph T) T.root L
  unfold OMA.S_expected_bonsai_counts_determine_rooted_tree.bonsaiCount bonsaiCount
  have hsupp_eq : ∀ v : Fin n, IsRecord T L v →
      (G.connectedComponentMk v).supp = (bonsaiComponent T L v : Set (Fin n)) := by
    intro v hv
    ext w
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      bonsaiComponent, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [bonsaiGraph_reachable_iff, bonsaiRoot_of_isRecord T L hv]
  have hcard_eq : ∀ v : Fin n, IsRecord T L v →
      Nat.card (G.connectedComponentMk v).supp = (bonsaiComponent T L v).card := by
    intro v hv
    rw [hsupp_eq v hv, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  let A := {v : Fin n // v ∈ Finset.univ.filter (fun v => IsRecord T L v ∧ (bonsaiComponent T L v).card = m)}
  let B := {c : G.ConnectedComponent // Nat.card c.supp = m}
  have heq : A ≃ B :=
    { toFun := fun v =>
        ⟨G.connectedComponentMk v.1, by
          have hv := (Finset.mem_filter.mp v.2).2
          rw [hcard_eq v.1 hv.1]
          exact hv.2⟩
      invFun := fun c =>
        ⟨bonsaiRoot T L c.1.out, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hrec := isRecord_bonsaiRoot T L c.1.out
          have hcmk : G.connectedComponentMk (bonsaiRoot T L c.1.out) = c.1 := by
            have h1 : G.connectedComponentMk (bonsaiRoot T L c.1.out) = G.connectedComponentMk c.1.out :=
              SimpleGraph.ConnectedComponent.eq.mpr (bonsaiGraph_reachable_bonsaiRoot T L c.1.out).symm
            exact h1.trans (Quot.out_eq c.1)
          refine ⟨hrec, ?_⟩
          rw [← hcard_eq _ hrec, hcmk]
          exact c.2⟩
      left_inv := fun v => by
        apply Subtype.ext
        have hv := (Finset.mem_filter.mp v.2).2.1
        have hreach : G.Reachable (G.connectedComponentMk v.1).out v.1 :=
          SimpleGraph.ConnectedComponent.eq.mp (Quot.out_eq _)
        dsimp only
        rw [bonsaiRoot_eq_of_reachable T L hreach, bonsaiRoot_of_isRecord T L hv]
      right_inv := fun c => by
        apply Subtype.ext
        have h1 : G.connectedComponentMk (bonsaiRoot T L c.1.out) = G.connectedComponentMk c.1.out :=
          SimpleGraph.ConnectedComponent.eq.mpr (bonsaiGraph_reachable_bonsaiRoot T L c.1.out).symm
        exact h1.trans (Quot.out_eq c.1) }
  rw [show Nat.card B = Nat.card A from (Nat.card_congr heq).symm,
      Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma expectedBonsaiCount_eq {n : ℕ} (T : RootedTree n) (m : ℕ) :
    OMA.S_expected_bonsai_counts_determine_rooted_tree.expectedBonsaiCount
      (toSimpleGraph T) T.root m = expectedBonsaiCount T m := by
  unfold OMA.S_expected_bonsai_counts_determine_rooted_tree.expectedBonsaiCount
    expectedBonsaiCount
  congr 1
  refine Finset.sum_congr rfl fun L _ => ?_
  exact_mod_cast bonsaiCount_eq T L m

private lemma rootedIso_of_graphIso {n : ℕ} {T₁ T₂ : RootedTree n}
    (e : toSimpleGraph T₁ ≃g toSimpleGraph T₂) (hroot : e T₁.root = T₂.root) :
    RootedIso T₁ T₂ := by
  refine ⟨e.toEquiv, hroot, ?_⟩
  intro v
  by_cases hv : v = T₁.root
  · subst hv
    change e (T₁.parent T₁.root) = T₂.parent (e T₁.root)
    rw [T₁.parent_root, hroot, T₂.parent_root]
  · have hp1 : OMA.S_expected_bonsai_counts_determine_rooted_tree.IsParent
        (toSimpleGraph T₁) T₁.root (T₁.parent v) v :=
      (isParent_iff T₁ (T₁.parent v) v).mpr ⟨hv, rfl⟩
    have hp2 : OMA.S_expected_bonsai_counts_determine_rooted_tree.IsParent
        (toSimpleGraph T₂) T₂.root (e (T₁.parent v)) (e v) := by
      rcases hp1 with ⟨hadj, hne, p, hpath, hu⟩
      refine ⟨e.map_rel_iff.mpr hadj, fun h => hne (e.injective h), ?_⟩
      refine ⟨(p.map e.toHom).copy rfl hroot, ?_, ?_⟩
      · exact (SimpleGraph.Walk.isPath_copy _ rfl hroot).mpr (hpath.map e.injective)
      · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]
        exact List.mem_map_of_mem hu
    have h2 := (isParent_iff T₂ (e (T₁.parent v)) (e v)).mp hp2
    exact h2.2.symm

end GraphBridge

end Bonsai69Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_expected_bonsai_counts_determine_rooted_tree.main) := by
  intro hmain
  obtain ⟨T₁, T₂, -, hnotiso, heq⟩ := Bonsai69Disproof.counterexample_order_134
  have htree1 := Bonsai69Disproof.toSimpleGraph_isTree T₁
  have htree2 := Bonsai69Disproof.toSimpleGraph_isTree T₂
  have hcount : ∀ m : ℕ, 1 ≤ m → m ≤ 134 →
      OMA.S_expected_bonsai_counts_determine_rooted_tree.expectedBonsaiCount
        (Bonsai69Disproof.toSimpleGraph T₁) T₁.root m =
      OMA.S_expected_bonsai_counts_determine_rooted_tree.expectedBonsaiCount
        (Bonsai69Disproof.toSimpleGraph T₂) T₂.root m := by
    intro m _ _
    rw [Bonsai69Disproof.expectedBonsaiCount_eq, Bonsai69Disproof.expectedBonsaiCount_eq]
    exact heq m
  obtain ⟨e, he⟩ := hmain 134 (Bonsai69Disproof.toSimpleGraph T₁) (Bonsai69Disproof.toSimpleGraph T₂)
    T₁.root T₂.root htree1 htree2 hcount
  exact hnotiso (Bonsai69Disproof.rootedIso_of_graphIso e he)
