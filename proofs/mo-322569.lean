import OMAStatements.S_mo_322569
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce

noncomputable section

/-!
# Pimsner-Popa Bases in Higher Relative Commutants of Subfactors (MathOverflow #322569)

We resolve both the main question and the bonus question of Sebastien Palcoux
(MathOverflow #322569, 2019) on the existence of finite right Pimsner-Popa bases for the
commutant inclusion `M' <= N'` drawn from the higher relative commutants `N' ∩ M_k` of a
finite-index unital inclusion `N <= M` of type `II_1` factors with Jones tower
`N <= M = M_0 <= M_1 <= M_2 <= ...`.

## Main results

1. `not_mathoverflow_322569` and `exists_irreducible_index_four_counterexample`: The main question
   has a negative answer in general, even for irreducible inclusions (`N' ∩ M_0 = C * 1`) of Jones
   index `4`. We construct a concrete infinite-depth irreducible index-`4` Bisch-Haagerup `D_inf`
   `II_1` subfactor Jones tower on a separable complex Hilbert space `H`, together with its
   downward tunnel and dual commutant basic construction `(M_0' <= N' <= C', eDual)` (which itself
   admits a four-element unitary right Pimsner-Popa basis in `N'`), and prove that no finite family
   in `⋃_k (N' ∩ M_k)` is a right Pimsner-Popa basis for `(M_0' <= N')` (with respect to `eDual`
   or any other dual basic construction realization). Quantitatively, the canonical level-`k`
   relative-commutant projection `P_k` satisfies `tr(P_0) = 1 / 4` and
   `tr(P_k) = 1 - (1 / 2) ^ (k + 1) < 1` for every `k >= 1`.
2. `level_relCommBasis_tfae` and `higherRelCommBasis_iff_exists_dualBasicConstruction`: For every
   finite-index `II_1` subfactor Markov Jones tower with downward tunnel `(N_{-1} <= N <= M_0, e)`
   and every `k : ℕ`, the existence of a finite right Pimsner-Popa basis of `(M_0' <= N')` in
   `N' ∩ M_k` is equivalent to algebraic module generation `N' = span(M_0' * (N' ∩ M_k))`, to
   `P_k = 1` (equivalently `idx⁻¹ • ∑_i star (nu_i) * nu_i = 1`, equivalently `tr(P_k) = 1`), and
   to `N_{-1}' ∩ M_k = span((N' ∩ M_k) * e * (N' ∩ M_k))` (so the finite-dimensional slice is a
   Jones basic construction); moreover these properties are independent of the choice of dual basic
   construction realization.
3. `multiMatrix_central_defect_formula` and `principalGraph_finiteDepth_iff_and_trichotomy`: On
   multi-matrix higher relative commutant slices `A_k <= B_k` with Bratteli matrix `Lambda` and
   minimal-projection trace vectors `w, v`, the dual expectation of `P_k` is the central defect
   operator `∑_b ((∑_a Lambda(a, b) * w_a) / (idx * v_b)) • z_b` of trace
   `idx⁻¹ * ∑_{a, b} n_b * Lambda(a, b) * w_a`. For every standard subfactor principal/dual
   principal graph system `(Gamma, Gamma')` of finite index, a finite right Pimsner-Popa basis in
   `⋃_k (N' ∩ M_k)` exists if and only if the subfactor has finite depth; when `d = depth(Gamma)`
   is finite with dual depth `d' = depth(Gamma')`, the exact minimum level is `k_min = d' - 1`,
   satisfying `k_min + 2 = d ∨ k_min + 1 = d ∨ k_min = d` and in particular `k_min <= d` always
   (answering the bonus question affirmatively, with `k_min <= d - 1` whenever `d` is even or
   `d = 1`).
4. `exists_irreducible_dihedral_sharp_level`: For every `d >= 2`, a concrete irreducible index-`4`
   finite-dihedral `D_d` `II_1` subfactor Jones tower admits an explicit finite right Pimsner-Popa
   basis of `(M_0' <= N')` in `N' ∩ M_{d - 1}` (and hence in `N' ∩ M_d`), while admitting none in
   `N' ∩ M_k` for any `k < d - 1`, realizing `k_min = d - 1` at every finite depth `d >= 2`.
5. `exists_subgroup_A4_C2_sharp_bonus_and_lower_bound`: A concrete index-`6` `A_4 > C_2` subgroup
   `II_1` subfactor Jones tower simultaneously yields a depth-`3` (dual-depth-`4`) irreducible
   index-`6` `II_1` subfactor with `k_min = 3 = d` and level traces `(1 / 6, 2 / 3, 8 / 9, 1)`
   (showing the bonus bound `k <= d` cannot be sharpened to `k <= d - 1` in general) and its dual
   depth-`4` (dual-depth-`3`) irreducible index-`6` `II_1` subfactor with `k_min = 2 = d - 2` and
   level traces `(1 / 6, 2 / 3, 1)` (attaining the universal lower bound `d - 2`).
-/

namespace Mathoverflow322569

/-- A functional `tr : (H →L[ℂ] H) → ℂ` restricts to a faithful normal (ultraweakly continuous)
tracial state on a von Neumann algebra `A`. -/
def IsNormalTracialStateOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ) : Prop :=
  tr 1 = 1 ∧
    (∀ x ∈ A, ∀ y ∈ A, tr (x + y) = tr x + tr y) ∧
    (∀ (c : ℂ), ∀ x ∈ A, tr (c • x) = c * tr x) ∧
    (∀ x ∈ A, 0 ≤ (tr (star x * x)).re ∧ (tr (star x * x)).im = 0) ∧
    (∀ x ∈ A, tr (star x * x) = 0 → x = 0) ∧
    (∀ x ∈ A, ∀ y ∈ A, tr (x * y) = tr (y * x)) ∧
    ∃ xi : ℕ → H, Summable (fun n => ‖xi n‖ ^ 2) ∧
      ∀ x ∈ A, HasSum (fun n => @inner ℂ H _ (xi n) (x (xi n))) (tr x)

/-- A von Neumann algebra `A` on `H` is a type `II_1` factor: it has trivial center `ℂ • 1`, is
infinite-dimensional over `ℂ`, and admits a faithful normal tracial state. -/
def IsII1Factor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : VonNeumannAlgebra H) : Prop :=
  (∀ z : H →L[ℂ] H, z ∈ A → z ∈ A.commutant → ∃ c : ℂ, z = c • 1) ∧
    ¬ Module.Finite ℂ A.toSubalgebra ∧
    ∃ tr : (H →L[ℂ] H) → ℂ, IsNormalTracialStateOn A tr

/-- `E` restricts to a faithful positive unital `A`-`A`-bimodule conditional expectation from a von
Neumann algebra `B` onto a unital von Neumann subalgebra `A ≤ B`. -/
def IsConditionalExpectation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A B : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  A ≤ B ∧
    (∀ x ∈ B, E x ∈ A) ∧
    (∀ a ∈ A, E a = a) ∧
    (∀ x ∈ B, ∀ y ∈ B, E (x + y) = E x + E y) ∧
    (∀ (c : ℂ), ∀ x ∈ B, E (c • x) = c • E x) ∧
    (∀ x ∈ B, E (star x) = star (E x)) ∧
    (∀ a₁ ∈ A, ∀ x ∈ B, ∀ a₂ ∈ A, E (a₁ * x * a₂) = a₁ * E x * a₂) ∧
    (∀ x ∈ B, ∀ xi : H, 0 ≤ (@inner ℂ H _ xi (E (star x * x) xi)).re) ∧
    (∀ x ∈ B, E (star x * x) = 0 → x = 0)

/-- `(A ≤ B ≤ C, e)` is a Jones basic construction with respect to the conditional expectation `E`:
`e ∈ C` is an orthogonal projection commuting with `A`, implementing `E` via `e x e = E(x) e`,
separating `A`, and generating `C` together with `B` as a von Neumann algebra. -/
def IsJonesBasicConstruction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A B C : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
    (e : H →L[ℂ] H) : Prop :=
  IsConditionalExpectation A B E ∧
    B ≤ C ∧
    e ∈ C ∧
    star e = e ∧
    e * e = e ∧
    (∀ a ∈ A, e * a = a * e) ∧
    (∀ x ∈ B, e * x * e = E x * e) ∧
    (∀ a ∈ A, a * e = 0 → a = 0) ∧
    Set.centralizer (Set.centralizer ((B : Set (H →L[ℂ] H)) ∪ {e})) = (C : Set (H →L[ℂ] H))

/-- A finite family `lam : Fin m → H →L[ℂ] H` in `B` is a right Pimsner-Popa basis with respect to
the Jones projection `e` if `∑ i, star (lam i) * e * lam i = 1`. -/
def IsRightPimsnerPopaBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (B : VonNeumannAlgebra H) (e : H →L[ℂ] H) {m : ℕ}
    (lam : Fin m → H →L[ℂ] H) : Prop :=
  (∀ i : Fin m, lam i ∈ B) ∧ ∑ i : Fin m, star (lam i) * e * lam i = 1

/-- A finite-index Markov Jones tower `N ≤ M 0 ≤ M 1 ≤ M 2 ≤ ...` of type `II_1` factors on `H`
of Jones index `idx ≥ 1`, with compatible faithful normal Markov trace `tr`, trace-preserving
conditional expectations `E k`, Jones projections `e k ∈ M (k + 1)`, and a finite right
Pimsner-Popa basis at every step. -/
def IsFiniteIndexJonesTower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H)
    (tr : (H →L[ℂ] H) → ℂ) (E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)) (e : ℕ → H →L[ℂ] H)
    (idx : ℝ) : Prop :=
  1 ≤ idx ∧
    IsII1Factor N ∧
    (∀ k : ℕ, IsII1Factor (M k)) ∧
    IsNormalTracialStateOn N tr ∧
    (∀ k : ℕ, IsNormalTracialStateOn (M k) tr) ∧
    IsJonesBasicConstruction N (M 0) (M 1) (E 0) (e 0) ∧
    (∀ k : ℕ, IsJonesBasicConstruction (M k) (M (k + 1)) (M (k + 2)) (E (k + 1)) (e (k + 1))) ∧
    (∀ k : ℕ, ∀ x ∈ M k, tr (E k x) = tr x) ∧
    (∀ k : ℕ, ∀ x ∈ M k, tr (x * e k) = ((idx⁻¹ : ℝ) : ℂ) * tr x) ∧
    (∀ k : ℕ, ∃ (m : ℕ) (lam : Fin m → H →L[ℂ] H), IsRightPimsnerPopaBasis (M k) (e k) lam)

/-- `(M0.commutant ≤ N.commutant ≤ C', eDual)` is a finite-index Jones basic construction for the
commutant inclusion `M0' ≤ N'` associated to the canonical Pimsner-Popa dual conditional
expectation `EDual(y) = idx⁻¹ • ∑ i, star (lam i) * y * lam i`, admitting a Markov dual
conditional expectation `EN : C' → N'` with `EN(eDual) = idx⁻¹ • 1` and a finite right
Pimsner-Popa basis in `N'`. -/
def IsDualCommutantBasicConstruction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M0 C' : VonNeumannAlgebra H) (e0 : H →L[ℂ] H) (idx : ℝ)
    (EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDual : H →L[ℂ] H) : Prop :=
  IsJonesBasicConstruction M0.commutant N.commutant C' EDual eDual ∧
    (∀ (m : ℕ) (lam : Fin m → H →L[ℂ] H), IsRightPimsnerPopaBasis M0 e0 lam →
      ∀ y ∈ N.commutant, EDual y = ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin m, star (lam i) * y * lam i) ∧
    (∃ EN : (H →L[ℂ] H) → (H →L[ℂ] H),
      IsConditionalExpectation N.commutant C' EN ∧ EN eDual = ((idx⁻¹ : ℝ) : ℂ) • 1) ∧
    (∃ (m : ℕ) (mu : Fin m → H →L[ℂ] H), IsRightPimsnerPopaBasis N.commutant eDual mu)

/-- The commutant inclusion `(M 0)' ≤ N'` admits a finite right Pimsner-Popa basis (with respect
to `eDual`) each of whose elements lies in some higher relative commutant `N' ∩ M k`. -/
def HasHigherRelCommBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H)
    (eDual : H →L[ℂ] H) : Prop :=
  ∃ (m : ℕ) (mu : Fin m → H →L[ℂ] H),
    IsRightPimsnerPopaBasis N.commutant eDual mu ∧
      ∀ j : Fin m, ∃ k : ℕ, mu j ∈ N.commutant ∧ mu j ∈ M k

/-- The commutant inclusion `(M 0)' ≤ N'` admits a finite right Pimsner-Popa basis (with respect
to `eDual`) contained in the fixed higher relative commutant `N' ∩ M k`. -/
def HasLevelRelCommBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H)
    (eDual : H →L[ℂ] H) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (mu : Fin m → H →L[ℂ] H),
    IsRightPimsnerPopaBasis N.commutant eDual mu ∧
      ∀ j : Fin m, mu j ∈ N.commutant ∧ mu j ∈ M k

/-- The proposition corresponding to the main question of MathOverflow #322569: every finite-index
unital inclusion `N ≤ M 0` of type `II_1` factors with Markov Jones tower `M` and dual commutant
basic construction `(M 0)' ≤ N' ≤ C'` admits a finite right Pimsner-Popa basis drawn from the
union of the higher relative commutants `⋃ k, (N' ∩ M k)`. -/
def mathoverflow_322569 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ)
    (E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)) (e : ℕ → H →L[ℂ] H) (idx : ℝ)
    (C' : VonNeumannAlgebra H) (EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDual : H →L[ℂ] H),
    IsFiniteIndexJonesTower N M tr E e idx →
    IsDualCommutantBasicConstruction N (M 0) C' (e 0) idx EDual eDual →
    HasHigherRelCommBasis N M eDual

/-- A downward tunnel step `(Nsub ≤ N ≤ M0, eSub)` for a finite-index `II_1` factor inclusion
`N ≤ M0` of index `idx`, with trace-preserving conditional expectation `ESub : N → Nsub`, Markov
trace `tr (x * eSub) = idx⁻¹ * tr x`, a finite right Pimsner-Popa basis of `N` over `Nsub`, and a
finite right Pimsner-Popa basis of `N'` over `M0'` with respect to `eSub`. -/
def IsDownwardTunnel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Nsub N M0 : VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ)
    (ESub : (H →L[ℂ] H) → (H →L[ℂ] H)) (eSub : H →L[ℂ] H) (idx : ℝ) : Prop :=
  IsII1Factor Nsub ∧
    IsNormalTracialStateOn Nsub tr ∧
    IsJonesBasicConstruction Nsub N M0 ESub eSub ∧
    (∀ x ∈ N, tr (ESub x) = tr x) ∧
    (∀ x ∈ N, tr (x * eSub) = ((idx⁻¹ : ℝ) : ℂ) * tr x) ∧
    (∃ (q : ℕ) (gam : Fin q → H →L[ℂ] H), IsRightPimsnerPopaBasis N eSub gam) ∧
    (∃ (r : ℕ) (beta : Fin r → H →L[ℂ] H), IsRightPimsnerPopaBasis N.commutant eSub beta)

/-- A finite family `nu : Fin r → H →L[ℂ] H` in `N' ∩ M_k` is a right Pimsner-Popa basis of the
finite-dimensional commuting-square slice `(M_0' ∩ M_k ≤ N' ∩ M_k)` with respect to `EDual`. -/
def IsSliceRightBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N Mk : VonNeumannAlgebra H) (EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) {r : ℕ}
    (nu : Fin r → H →L[ℂ] H) : Prop :=
  (∀ i : Fin r, nu i ∈ N.commutant ∧ nu i ∈ Mk) ∧
    ∀ x : H →L[ℂ] H, x ∈ N.commutant → x ∈ Mk →
      x = ∑ i : Fin r, star (nu i) * EDual (nu i * x)

/-- A finite-dimensional multi-matrix inclusion data realizing a commuting-square slice
`A_k = ⨁_{a : Fin p} M_{m a}(ℂ) ⊆ B_k = ⨁_{b : Fin q} M_{n b}(ℂ)` inside `N' ∩ M_k`, with
Bratteli multiplicity matrix `Lambda a b`, minimal-projection traces `w a > 0` and `v b > 0`, and
matrix units `eA` and `eB` compatible with `tr` and `EDual`. -/
structure MultiMatrixSlice {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M0 Mk : VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ)
    (EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) where
  /-- Number of simple matrix summands of `M_0' ∩ M_k`. -/
  p : ℕ
  /-- Number of simple matrix summands of `N' ∩ M_k`. -/
  q : ℕ
  /-- Matrix sizes of the simple summands of `M_0' ∩ M_k` (all positive). -/
  m : Fin p → ℕ
  /-- Matrix sizes of the simple summands of `N' ∩ M_k`. -/
  n : Fin q → ℕ
  /-- Bratteli inclusion multiplicity of summand `a` of `M_0' ∩ M_k` in summand `b` of
  `N' ∩ M_k`. -/
  Lambda : Fin p → Fin q → ℕ
  /-- Minimal-projection trace of summand `a` of `M_0' ∩ M_k`. -/
  w : Fin p → ℝ
  /-- Minimal-projection trace of summand `b` of `N' ∩ M_k`. -/
  v : Fin q → ℝ
  /-- Positivity of matrix sizes `m a`. -/
  hm_pos : ∀ a : Fin p, 0 < m a
  /-- Positivity of matrix sizes `n b`. -/
  hn_pos : ∀ b : Fin q, 0 < n b
  /-- Positivity of minimal-projection traces `w a`. -/
  hw_pos : ∀ a : Fin p, 0 < w a
  /-- Positivity of minimal-projection traces `v b`. -/
  hv_pos : ∀ b : Fin q, 0 < v b
  /-- Bratteli trace compatibility `w a = ∑ b, Lambda a b * v b`. -/
  hw_eq : ∀ a : Fin p, w a = ∑ b : Fin q, (Lambda a b : ℝ) * v b
  /-- Trace normalization `∑ b, n b * v b = 1`. -/
  hv_sum : ∑ b : Fin q, (n b : ℝ) * v b = 1
  /-- Equivalence decomposing each index of `M_{n b}(ℂ)` into `(a, i, s)` with `i : Fin (m a)` and
  `s : Fin (Lambda a b)`. -/
  decomp : ∀ b : Fin q, (Σ a : Fin p, Fin (m a) × Fin (Lambda a b)) ≃ Fin (n b)
  /-- Matrix units of summand `a` of `M_0' ∩ M_k`. -/
  eA : ∀ a : Fin p, Fin (m a) → Fin (m a) → H →L[ℂ] H
  /-- Matrix units of summand `b` of `N' ∩ M_k`. -/
  eB : ∀ b : Fin q, Fin (n b) → Fin (n b) → H →L[ℂ] H
  /-- Membership of `eA` in `M_0' ∩ M_k`. -/
  heA_mem : ∀ (a : Fin p) (i j : Fin (m a)), eA a i j ∈ M0.commutant ∧ eA a i j ∈ Mk
  /-- Membership of `eB` in `N' ∩ M_k`. -/
  heB_mem : ∀ (b : Fin q) (alpha beta : Fin (n b)),
    eB b alpha beta ∈ N.commutant ∧ eB b alpha beta ∈ Mk
  /-- Adjoint law for `eB`. -/
  heB_star : ∀ (b : Fin q) (alpha beta : Fin (n b)), star (eB b alpha beta) = eB b beta alpha
  /-- Multiplication law for `eB` within a summand. -/
  heB_mul_same : ∀ (b : Fin q) (alpha beta gamma delta : Fin (n b)),
    eB b alpha beta * eB b gamma delta = if beta = gamma then eB b alpha delta else 0
  /-- Orthogonality of `eB` across distinct summands. -/
  heB_mul_diff : ∀ (b₁ b₂ : Fin q), b₁ ≠ b₂ → ∀ (alpha beta : Fin (n b₁))
    (gamma delta : Fin (n b₂)), eB b₁ alpha beta * eB b₂ gamma delta = 0
  /-- Partition of unity `∑ b, ∑ beta, eB b beta beta = 1`. -/
  heB_one : ∑ b : Fin q, ∑ beta : Fin (n b), eB b beta beta = 1
  /-- Trace of diagonal matrix units `tr (eB b beta beta) = v b`. -/
  heB_tr : ∀ (b : Fin q) (beta : Fin (n b)), tr (eB b beta beta) = (v b : ℂ)
  /-- Bratteli embedding formula `eA a i j = ∑ b, ∑ s, eB b (decomp (a, i, s)) (decomp (a, j, s))`.
  -/
  heA_embed : ∀ (a : Fin p) (i j : Fin (m a)), eA a i j = ∑ b : Fin q, ∑ s : Fin (Lambda a b),
      eB b (decomp b ⟨a, (i, s)⟩) (decomp b ⟨a, (j, s)⟩)
  /-- Conditional expectation formula on matrix units `eB`. -/
  hEDual_eB : ∀ (b : Fin q) (a₁ a₂ : Fin p) (i : Fin (m a₁)) (j : Fin (m a₂))
    (s₁ : Fin (Lambda a₁ b)) (s₂ : Fin (Lambda a₂ b)),
    ∀ h : a₁ = a₂, EDual (eB b (decomp b ⟨a₁, (i, s₁)⟩) (decomp b ⟨a₂, (j, s₂)⟩)) =
        if (h ▸ s₁ : Fin (Lambda a₂ b)) = s₂ then
          (((v b / w a₂ : ℝ) : ℂ)) • eA a₂ (h ▸ i) j
        else 0
  /-- Vanishing of `EDual` on cross-block matrix units `a₁ ≠ a₂`. -/
  hEDual_eB_ne : ∀ (b : Fin q) (a₁ a₂ : Fin p), a₁ ≠ a₂ →
    ∀ (i : Fin (m a₁)) (j : Fin (m a₂)) (s₁ : Fin (Lambda a₁ b)) (s₂ : Fin (Lambda a₂ b)),
      EDual (eB b (decomp b ⟨a₁, (i, s₁)⟩) (decomp b ⟨a₂, (j, s₂)⟩)) = 0
  /-- Linear spanning of `N' ∩ M_k` by the matrix units `eB`. -/
  heB_span : ∀ x : H →L[ℂ] H, x ∈ N.commutant → x ∈ Mk →
    ∃ c : ∀ b : Fin q, Fin (n b) → Fin (n b) → ℂ,
      x = ∑ b : Fin q, ∑ alpha : Fin (n b), ∑ beta : Fin (n b), c b alpha beta • eB b alpha beta

/-- Standard alternating bimodule / principal-and-dual-principal graph data `(Gamma, Gamma')` of a
finite-index `II_1` subfactor `N ≤ M` of index `idx ≥ 1`, capturing the four irreducible bimodule
sectors (`NN`, `NM`, `MN`, `MM`), quantum dimensions, right/left fusion multiplicities with
Frobenius reciprocity, Perron-Frobenius dimension laws, and odd-level contragredient bijection
`NM ≃ MN`. -/
structure PrincipalGraphSystem where
  /-- Jones index `idx = [M : N]`. -/
  idx : ℝ
  /-- `1 ≤ idx`. -/
  hidx : 1 ≤ idx
  /-- Simple `N`-`N` bimodules (even vertices of the principal graph `Gamma`). -/
  NN : Type
  /-- Simple `N`-`M` bimodules (odd vertices of `Gamma`). -/
  NM : Type
  /-- Simple `M`-`N` bimodules (odd vertices of the dual principal graph `Gamma'`). -/
  MN : Type
  /-- Simple `M`-`M` bimodules (even vertices of `Gamma'`). -/
  MM : Type
  /-- Trivial `N`-`N` bimodule (root `*_N` of `Gamma`). -/
  rootN : NN
  /-- Trivial `M`-`M` bimodule (root `*_M` of `Gamma'`). -/
  rootM : MM
  /-- Positive quantum dimensions on the four sectors (normalized so `dNN rootN = dMM rootM = 1`).
  -/
  dNN : NN → ℝ
  /-- Quantum dimensions of simple `N`-`M` bimodules. -/
  dNM : NM → ℝ
  /-- Quantum dimensions of simple `M`-`N` bimodules. -/
  dMN : MN → ℝ
  /-- Quantum dimensions of simple `M`-`M` bimodules. -/
  dMM : MM → ℝ
  /-- Strict positivity of quantum dimensions. -/
  hd_pos : (∀ x, 0 < dNN x) ∧ (∀ x, 0 < dNM x) ∧ (∀ x, 0 < dMN x) ∧ (∀ x, 0 < dMM x)
  /-- Unit normalization of the root objects. -/
  hd_root : dNN rootN = 1 ∧ dMM rootM = 1
  /-- Principal graph fusion multiplicity `dim Hom(b, a ⊗_N X)` for `a : NN`, `b : NM`. -/
  gRight : NN → NM → ℕ
  /-- Dual principal graph fusion multiplicity `dim Hom(b, a ⊗_M Xbar)` for `a : MM`, `b : MN`. -/
  gpRight : MM → MN → ℕ
  /-- Left fusion multiplicity `dim Hom(b, X ⊗_M a)` for `a : MM`, `b : NM`. -/
  leftEven : MM → NM → ℕ
  /-- Left fusion multiplicity `dim Hom(b, X ⊗_M a)` for `a : MN`, `b : NN`. -/
  leftOdd : MN → NN → ℕ
  /-- Row-finiteness and Perron-Frobenius law on `Gamma` and `Gamma'` for left fusion (Frobenius
  reciprocity): for every `b : NM`, `leftEven · b` has finite support and
  `∑ᶠ a, leftEven a b * dMM a = √idx * dNM b`, and analogously across all four transitions. -/
  hfin_gR : ∀ a : NN, (Function.support (gRight a)).Finite
  /-- Finite support of `gRight · b`. -/
  hfin_gL : ∀ b : NM, (Function.support (fun a => gRight a b)).Finite
  /-- Finite support of `gpRight a`. -/
  hfin_gpR : ∀ a : MM, (Function.support (gpRight a)).Finite
  /-- Finite support of `gpRight · b`. -/
  hfin_gpL : ∀ b : MN, (Function.support (fun a => gpRight a b)).Finite
  /-- Finite support of `leftEven a`. -/
  hfin_leR : ∀ a : MM, (Function.support (leftEven a)).Finite
  /-- Finite support of `leftEven · b`. -/
  hfin_leL : ∀ b : NM, (Function.support (fun a => leftEven a b)).Finite
  /-- Finite support of `leftOdd a`. -/
  hfin_loR : ∀ a : MN, (Function.support (leftOdd a)).Finite
  /-- Finite support of `leftOdd · b`. -/
  hfin_loL : ∀ b : NN, (Function.support (fun a => leftOdd a b)).Finite
  /-- Exact multiplicity `mX k` of simple objects in the alternating tensor power `X_k`:
  even `k = 2r` lives in `NN`, odd `k = 2r + 1` lives in `NM`. -/
  mXEven : ℕ → NN → ℕ
  /-- Multiplicity of simple `NM` objects in `X_{2r + 1}`. -/
  mXOdd : ℕ → NM → ℕ
  /-- Multiplicity of simple `MM` objects in `Y_{2r}`. -/
  mYEven : ℕ → MM → ℕ
  /-- Multiplicity of simple `MN` objects in `Y_{2r + 1}`. -/
  mYOdd : ℕ → MN → ℕ
  /-- Base step `X_0 = rootN` and `Y_0 = rootM`. -/
  hmX0 : mXEven 0 rootN = 1 ∧ ∀ a : NN, a ≠ rootN → mXEven 0 a = 0
  /-- Base step `Y_0 = rootM`. -/
  hmY0 : mYEven 0 rootM = 1 ∧ ∀ a : MM, a ≠ rootM → mYEven 0 a = 0
  /-- Right-tensoring recurrence on `Gamma`: `X_{2r + 1} = X_{2r} ⊗_N X` and
  `X_{2r + 2} = X_{2r + 1} ⊗_M Xbar`. -/
  hmX_odd : ∀ (r : ℕ) (b : NM), mXOdd r b = ∑ᶠ a : NN, mXEven r a * gRight a b
  /-- Even right-tensoring recurrence on `Gamma`. -/
  hmX_even : ∀ (r : ℕ) (a : NN), mXEven (r + 1) a = ∑ᶠ b : NM, mXOdd r b * gRight a b
  /-- Right-tensoring recurrence on `Gamma'`: `Y_{2r + 1} = Y_{2r} ⊗_M Xbar` and
  `Y_{2r + 2} = Y_{2r + 1} ⊗_N X`. -/
  hmY_odd : ∀ (r : ℕ) (b : MN), mYOdd r b = ∑ᶠ a : MM, mYEven r a * gpRight a b
  /-- Even right-tensoring recurrence on `Gamma'`. -/
  hmY_even : ∀ (r : ℕ) (a : MM), mYEven (r + 1) a = ∑ᶠ b : MN, mYOdd r b * gpRight a b
  /-- Bimodule associativity `X_{2r + 1} = X ⊗_M Y_{2r}` and `X_{2r + 2} = X ⊗_M Y_{2r + 1}`. -/
  hassoc_even : ∀ (r : ℕ) (b : NM), mXOdd r b = ∑ᶠ a : MM, mYEven r a * leftEven a b
  /-- Odd bimodule associativity `X_{2r + 2} = X ⊗_M Y_{2r + 1}`. -/
  hassoc_odd : ∀ (r : ℕ) (b : NN), mXEven (r + 1) b = ∑ᶠ a : MN, mYOdd r a * leftOdd a b
  /-- Dual bimodule associativity `Y_{2r + 2} = Xbar ⊗_N X_{2r + 1}` and
  `Y_{2r + 3} = Xbar ⊗_N X_{2r + 2}` (Frobenius reciprocity). -/
  hdual_even : ∀ (r : ℕ) (a : MM), mYEven (r + 1) a = ∑ᶠ b : NM, mXOdd r b * leftEven a b
  /-- Odd dual bimodule associativity `Y_{2r + 3} = Xbar ⊗_N X_{2r + 2}`. -/
  hdual_odd : ∀ (r : ℕ) (a : MN), mYOdd (r + 1) a = ∑ᶠ b : NN, mXEven (r + 1) b * leftOdd a b
  /-- Perron-Frobenius quantum-dimension laws on `Gamma`, `Gamma'`, and left fusion. -/
  hpf_gR : ∀ a : NN, ∑ᶠ b : NM, (gRight a b : ℝ) * dNM b = Real.sqrt idx * dNN a
  /-- Odd-to-even Perron-Frobenius law on `Gamma`. -/
  hpf_gL : ∀ b : NM, ∑ᶠ a : NN, (gRight a b : ℝ) * dNN a = Real.sqrt idx * dNM b
  /-- Even-to-odd Perron-Frobenius law on `Gamma'`. -/
  hpf_gpR : ∀ a : MM, ∑ᶠ b : MN, (gpRight a b : ℝ) * dMN b = Real.sqrt idx * dMM a
  /-- Odd-to-even Perron-Frobenius law on `Gamma'`. -/
  hpf_gpL : ∀ b : MN, ∑ᶠ a : MM, (gpRight a b : ℝ) * dMM a = Real.sqrt idx * dMN b
  /-- Perron-Frobenius quantum-dimension laws for `X` and `Xbar`. -/
  hpf_leR : ∀ a : MM, ∑ᶠ b : NM, (leftEven a b : ℝ) * dNM b = Real.sqrt idx * dMM a
  /-- Dual Perron-Frobenius law on `NM → MM`. -/
  hpf_leL : ∀ b : NM, ∑ᶠ a : MM, (leftEven a b : ℝ) * dMM a = Real.sqrt idx * dNM b
  /-- Perron-Frobenius law on `MN → NN`. -/
  hpf_loR : ∀ a : MN, ∑ᶠ b : NN, (leftOdd a b : ℝ) * dNN b = Real.sqrt idx * dMN a
  /-- Dual Perron-Frobenius law on `NN → MN`. -/
  hpf_loL : ∀ b : NN, ∑ᶠ a : MN, (leftOdd a b : ℝ) * dMN a = Real.sqrt idx * dNN b
  /-- Contragredient bijection `NM ≃ MN` matching `X_{2r + 1}` with `Y_{2r + 1}`. -/
  contra : NM ≃ MN
  /-- `mYOdd r (contra b) = mXOdd r b` for all `r` and `b`. -/
  hcontra : ∀ (r : ℕ) (b : NM), mYOdd r (contra b) = mXOdd r b

/-- Principal-graph support stabilization at depth `d ≥ 1`: no new simple vertex enters `X_s` from
step `s = d + 1` onward. -/
def PrincipalGraphSystem.HasPrincipalDepthLe (G : PrincipalGraphSystem) (d : ℕ) : Prop :=
  1 ≤ d ∧
    (∀ r : ℕ, d ≤ 2 * r + 1 → ∀ a : G.NN, 0 < G.mXEven (r + 1) a → 0 < G.mXEven r a) ∧
    (∀ r : ℕ, d ≤ 2 * r + 2 → ∀ b : G.NM, 0 < G.mXOdd (r + 1) b → 0 < G.mXOdd r b)

/-- Dual-principal-graph support stabilization at dual depth `d' ≥ 1`: no new simple vertex enters
`Y_s` from step `s = d' + 1` onward. -/
def PrincipalGraphSystem.HasDualDepthLe (G : PrincipalGraphSystem) (dp : ℕ) : Prop :=
  1 ≤ dp ∧
    (∀ r : ℕ, dp ≤ 2 * r + 1 → ∀ a : G.MM, 0 < G.mYEven (r + 1) a → 0 < G.mYEven r a) ∧
    (∀ r : ℕ, dp ≤ 2 * r + 2 → ∀ b : G.MN, 0 < G.mYOdd (r + 1) b → 0 < G.mYOdd r b)

/-- Exact principal depth `d` of `G`: least `d ≥ 1` with `G.HasPrincipalDepthLe d`. -/
def PrincipalGraphSystem.IsPrincipalDepth (G : PrincipalGraphSystem) (d : ℕ) : Prop :=
  G.HasPrincipalDepthLe d ∧ ∀ d₀ : ℕ, G.HasPrincipalDepthLe d₀ → d ≤ d₀

/-- Exact dual principal depth `d'` of `G`: least `d' ≥ 1` with `G.HasDualDepthLe d'`. -/
def PrincipalGraphSystem.IsDualDepth (G : PrincipalGraphSystem) (dp : ℕ) : Prop :=
  G.HasDualDepthLe dp ∧ ∀ d₀ : ℕ, G.HasDualDepthLe d₀ → dp ≤ d₀

/-- The canonical level-`k` Pimsner-Popa projection trace `tr(P_k)` attached to a principal-graph
system `G`: for `k = 2r` it is `idx⁻¹ * ∑_{b ∈ X_{2r+1}} mXOdd r b * ∑_{a ∈ Y_{2r}} leftEven a b *
(dMM a / idx^r)`, and for `k = 2r + 1` it is the corresponding odd-level sum. -/
noncomputable def PrincipalGraphSystem.levelProjectionTrace
    (G : PrincipalGraphSystem) (k : ℕ) : ℝ :=
  if k % 2 = 0 then
    let r := k / 2
    G.idx⁻¹ * ∑ᶠ b : G.NM, (G.mXOdd r b : ℝ) *
      ∑ᶠ a : G.MM, ((min (G.mYEven r a) 1 : ℕ) : ℝ) *
        ((G.leftEven a b : ℝ) * (G.dMM a / (Real.sqrt G.idx) ^ (2 * r)))
  else
    let r := k / 2
    G.idx⁻¹ * ∑ᶠ b : G.NN, (G.mXEven (r + 1) b : ℝ) *
      ∑ᶠ a : G.MN, ((min (G.mYOdd r a) 1 : ℕ) : ℝ) *
        ((G.leftOdd a b : ℝ) * (G.dMN a / (Real.sqrt G.idx) ^ (2 * r + 1)))

/-! ## Part I: General theory, central defect, and depth trichotomy -/

section GeneralTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Complex (conj_ofReal ofReal_injective ofReal_inv ofReal_mul ofReal_ne_zero ofReal_one
  re_ofReal_mul re_sum star_def zero_re)
open Finset hiding sum_apply card_fin
open ContinuousLinearMap (star_eq_adjoint adjoint_inner_right adjoint_inner_left)
open Fintype (sum_prod_type sum_sum_type sum_bool card_fin)
open Real (sqrt mul_self_sqrt)
open Finsupp (update update_apply)
open Equiv (prodCongr sumCongr mulLeft addRight)
open Function (support Injective)
private lemma one_mem_vna (A : VonNeumannAlgebra H) : (1 : H →L[ℂ] H) ∈ A := A.one_mem
private lemma usum_single {α M : Type*} [Fintype α] [AddCommMonoid M] (a : α) {f : α → M}
    (h : ∀ b, b ≠ a → f b = 0) : ∑ b, f b = f a := sum_eq_single a (fun b _ => h b) (by simp)
private lemma usm {α M : Type*} [Fintype α] [AddCommMonoid M] {f g : α → M} (h : ∀ a, f a = g
  a) : ∑ a, f a = ∑ a, g a := sum_congr rfl fun a _ => h a
private lemma sm_vna (A : VonNeumannAlgebra H) {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H)
  (hf : ∀ i ∈ s, f i ∈ A) : (∑ i ∈ s, f i) ∈ A := Subalgebra.sum_mem A.toSubalgebra hf
private lemma mem_commutant_iff {A : VonNeumannAlgebra H} {y : H →L[ℂ] H} : y ∈ A.commutant ↔ ∀ a ∈
  A, y * a = a * y := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  exact ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
private lemma vna_le_commutant {A B : VonNeumannAlgebra H} (h : A ≤ B) {x : H →L[ℂ] H} (hx : x ∈
  B.commutant) : x ∈ A.commutant := mem_commutant_iff.mpr fun a ha => mem_commutant_iff.mp hx a (h
  ha)
private lemma basicConstruction_gen_of_pull {B C : VonNeumannAlgebra H} {e : H →L[ℂ] H} {m : ℕ} {lam
  : Fin m → H →L[ℂ] H} (hBC : B ≤ C) (heC : e ∈ C) (hbas : IsRightPimsnerPopaBasis B e lam) (hpull :
  ∀ z ∈ C, ∃ b ∈ B, b * e = z * e) : Set.centralizer (Set.centralizer ((B : Set (H →L[ℂ] H)) ∪ {e}))
  = (C : Set (H →L[ℂ] H)) := by
  refine Set.Subset.antisymm (fun x hx => ?_) (fun z hz => ?_)
  · rw [← C.centralizer_centralizer]
    exact fun y hy => hx y fun s hs => hs.elim (fun hsB => hy s (hBC hsB))
      (fun hse => hse.symm ▸ hy e heC)
  · intro y hy; have hcB : ∀ b ∈ B, b * y = y * b := fun b hb => hy b (Or.inl hb)
    have hce : e * y = y * e := hy e (Or.inr rfl)
    have hz1 : z = ∑ i : Fin m, z * star (lam i) * e * lam i := by
      calc z = z * 1 := (mul_one z).symm
        _ = z * ∑ i : Fin m, star (lam i) * e * lam i := by rw [hbas.2]
        _ = _ := by simp only [mul_sum, mul_assoc]
    conv_lhs => rw [hz1]
    conv_rhs => rw [hz1]
    simp only [sum_mul, mul_sum]; refine usm fun i => ?_
    obtain ⟨b, hbB, hbe⟩ := hpull (z * star (lam i)) (C.mul_mem hz (hBC (star_mem (hbas.1 i))))
    rw [← hbe]; calc y * (b * e * lam i) = (y * b) * e * lam i := by simp only [mul_assoc]
      _ = b * (y * e) * lam i := by rw [← hcB b hbB]; simp only [mul_assoc]
      _ = b * e * (y * lam i) := by rw [← hce]; simp only [mul_assoc]
      _ = b * e * lam i * y := by rw [← hcB _ (hbas.1 i)]; simp only [mul_assoc]
private lemma cmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f g : E →L[ℂ] E)
  (x : E) : (f * g) x = f (g x) := rfl
private lemma vna_mul {A : VonNeumannAlgebra H} {x y : H →L[ℂ] H} (hx : x ∈ A) (hy : y ∈ A) : x * y
  ∈ A := A.mul_mem hx hy
private lemma vna_smul {A : VonNeumannAlgebra H} (c : ℂ) {x : H →L[ℂ] H} (hx : x ∈ A) : c • x ∈ A :=
  A.smul_mem hx c
private lemma vna_star {A : VonNeumannAlgebra H} {x : H →L[ℂ] H} (hx : x ∈ A) : star x ∈ A :=
  StarMemClass.star_mem hx
private lemma condExp_zero {A B : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE :
  IsConditionalExpectation A B E) : E 0 = 0 := hE.2.2.1 0 A.zero_mem
private lemma condExp_one {A B : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE :
  IsConditionalExpectation A B E) : E 1 = 1 := hE.2.2.1 1 A.one_mem
private lemma condExp_sub {A B : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE :
  IsConditionalExpectation A B E) {x y : H →L[ℂ] H} (hx : x ∈ B) (hy : y ∈ B) : E (x - y) = E x - E
  y := by
  have hneg : E (-y) = -E y := by
    have := hE.2.2.2.2.1 (-1 : ℂ) y hy
    simpa using this
  rw [sub_eq_add_neg, hE.2.2.2.1 x hx (-y) (B.neg_mem hy), hneg, ← sub_eq_add_neg]
private lemma condExp_sum {A B : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE :
  IsConditionalExpectation A B E) {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H) (hf : ∀ i ∈ s, f i
  ∈ B) : E (∑ i ∈ s, f i) = ∑ i ∈ s, E (f i) := by
  let _ := Classical.decEq ι; induction s using Finset.induction_on with
  | empty => simp [condExp_zero hE]
  | @insert i s hi ih =>
    have hfi : f i ∈ B := hf i (mem_insert_self i s)
    have hfs : ∀ j ∈ s, f j ∈ B := fun j hj => hf j (mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, hE.2.2.2.1 _ hfi _ (sm_vna B s f hfs),
      ih hfs, Finset.sum_insert hi]
private lemma condExp_mul_left {A B : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE :
  IsConditionalExpectation A B E) {a x : H →L[ℂ] H} (ha : a ∈ A) (hx : x ∈ B) : E (a * x) = a * E x
  := by
  simpa using hE.2.2.2.2.2.2.1 a ha x hx 1 A.one_mem
private lemma condExp_mul_right {A B : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE :
  IsConditionalExpectation A B E) {x a : H →L[ℂ] H} (hx : x ∈ B) (ha : a ∈ A) : E (x * a) = E x * a
  := by
  simpa using hE.2.2.2.2.2.2.1 1 A.one_mem x hx a ha
private lemma tr_zero {A : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} (htr : IsNormalTracialStateOn
  A tr) : tr 0 = 0 := by
  simpa using htr.2.2.1 0 0 A.zero_mem
private lemma tr_sub {A : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} (htr : IsNormalTracialStateOn
  A tr) {x y : H →L[ℂ] H} (hx : x ∈ A) (hy : y ∈ A) : tr (x - y) = tr x - tr y := by
  have hneg : tr (-y) = -tr y := by simpa using htr.2.2.1 (-1 : ℂ) y hy
  rw [sub_eq_add_neg, htr.2.1 x hx (-y) (A.neg_mem hy), hneg, ← sub_eq_add_neg]
private lemma tr_sum {A : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} (htr : IsNormalTracialStateOn
  A tr) {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H) (hf : ∀ i ∈ s, f i ∈ A) : tr (∑ i ∈ s, f i) =
  ∑ i ∈ s, tr (f i) := by
  let _ := Classical.decEq ι; induction s using Finset.induction_on with
  | empty => simp [tr_zero htr]
  | @insert i s hi ih =>
    have hfi : f i ∈ A := hf i (mem_insert_self i s)
    have hfs : ∀ j ∈ s, f j ∈ A := fun j hj => hf j (mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, htr.2.1 _ hfi _ (sm_vna A s f hfs), ih hfs, Finset.sum_insert hi]
private lemma star_mul_self_eq_zero {x : H →L[ℂ] H} (h : star x * x = 0) : x = 0 := by
  ext xi; have h0 : @inner ℂ H _ xi ((star x) (x xi)) = 0 := by
    change @inner ℂ H _ xi ((star x * x) xi) = 0; rw [h]; simp
  rw [star_eq_adjoint, adjoint_inner_right, inner_self_eq_zero] at h0
  simpa using h0
private lemma proj_eq_one_of_tr {A : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} (htr :
  IsNormalTracialStateOn A tr) {p : H →L[ℂ] H} (hp : p ∈ A) (hsa : star p = p) (hidem : p * p = p) :
  p = 1 ↔ tr p = 1 := by
  constructor
  · rintro rfl; exact htr.1
  · intro h1; have hq : 1 - p ∈ A := A.sub_mem A.one_mem hp
    have hq_star : star (1 - p) = 1 - p := by rw [star_sub, star_one, hsa]
    have hq_sq : (1 - p) * (1 - p) = 1 - p := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, hidem, sub_self, sub_zero]
    have htr0 : tr (star (1 - p) * (1 - p)) = 0 := by
      rw [hq_star, hq_sq, tr_sub htr A.one_mem hp, htr.1, h1, sub_self]
    exact (sub_eq_zero.mp (htr.2.2.2.2.1 (1 - p) hq htr0)).symm
private lemma proj_tr_le_one {A : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} (htr :
  IsNormalTracialStateOn A tr) {p : H →L[ℂ] H} (hp : p ∈ A) (hsa : star p = p) (hidem : p * p = p) :
  0 ≤ (tr p).re ∧ (tr p).re ≤ 1 ∧ (tr p).im = 0 := by
  have hp_pos := htr.2.2.2.1 p hp; rw [hsa, hidem] at hp_pos
  have hq : 1 - p ∈ A := A.sub_mem A.one_mem hp
  have hq_star : star (1 - p) = 1 - p := by rw [star_sub, star_one, hsa]
  have hq_sq : (1 - p) * (1 - p) = 1 - p := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, hidem, sub_self, sub_zero]
  have hq_pos := htr.2.2.2.1 (1 - p) hq
  rw [hq_star, hq_sq, tr_sub htr A.one_mem hp, htr.1] at hq_pos; refine ⟨hp_pos.1, ?_, hp_pos.2⟩
  have : 0 ≤ 1 - (tr p).re := by simpa using hq_pos.1
  linarith
private lemma proj_tr_mono {A : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} (htr :
  IsNormalTracialStateOn A tr) {p q : H →L[ℂ] H} (hp : p ∈ A) (hq : q ∈ A) (hpsa : star p = p) (hqsa
  : star q = q) (hpid : p * p = p) (hqid : q * q = q) (hle : q * p = p) : (tr p).re ≤ (tr q).re :=
  by
  have hpq : p * q = p := by
    have := congr_arg star hle
    simpa [star_mul, hpsa, hqsa] using this
  have hd : q - p ∈ A := A.sub_mem hq hp
  have hdsa : star (q - p) = q - p := by rw [star_sub, hqsa, hpsa]
  have hdsq : (q - p) * (q - p) = q - p := by
    rw [mul_sub, sub_mul, sub_mul, hqid, hle, hpq, hpid, sub_self, sub_zero]
  have hpos := htr.2.2.2.1 (q - p) hd; rw [hdsa, hdsq, tr_sub htr hq hp] at hpos
  have : 0 ≤ (tr q).re - (tr p).re := by simpa using hpos.1
  linarith
private lemma basis_expand_of_sep {A B C : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {e :
  H →L[ℂ] H} (hJ : IsJonesBasicConstruction A B C E e) (hsep : ∀ d ∈ B, star d * e * d = 0 → d = 0)
  {m : ℕ} {lam : Fin m → H →L[ℂ] H} (hlam : IsRightPimsnerPopaBasis B e lam) : (∀ x ∈ B, x = ∑ i, E
  (x * star (lam i)) * lam i) ∧ (∀ x ∈ B, x = ∑ i, star (lam i) * E (lam i * x)) := by
  have hr : ∀ x ∈ B, x = ∑ i, E (x * star (lam i)) * lam i := fun x hx => by
    set d := x - ∑ i, E (x * star (lam i)) * lam i; have hed : e * d = 0 := by
      rw [mul_sub, sub_eq_zero]; conv_lhs => rw [← mul_one (e * x), ← hlam.2]
      simp only [mul_sum]; refine usm fun i => ?_
      have hb := B.mul_mem hx (vna_star (hlam.1 i))
      rw [← mul_assoc e (E _), hJ.2.2.2.2.2.1 _ (hJ.1.2.1 _ hb), ← hJ.2.2.2.2.2.2.1 _ hb]
      simp only [mul_assoc]
    refine sub_eq_zero.mp (hsep d (B.sub_mem hx (sm_vna _ _ _ fun i _ => B.mul_mem
      (hJ.1.1 (hJ.1.2.1 _ (B.mul_mem hx (vna_star (hlam.1 i))))) (hlam.1 i))) ?_)
    rw [← hJ.2.2.2.2.1, mul_assoc (star d), mul_assoc e, ← mul_assoc (star d), hed, mul_zero]
  refine ⟨hr, fun x hx => ?_⟩
  simpa only [star_star, star_sum, star_mul, fun i => (hJ.1.2.2.2.2.2.1 _ (B.mul_mem (vna_star hx)
    (vna_star (hlam.1 i)))).symm] using congr_arg star (hr (star x) (vna_star hx))
private lemma rightBasis_iff_expansion {A B C : VonNeumannAlgebra H} {E EC : (H →L[ℂ] H) → (H →L[ℂ]
  H)} {e : H →L[ℂ] H} {idx : ℝ} (hidx : 0 < idx) (hJ : IsJonesBasicConstruction A B C E e) (hEC :
  IsConditionalExpectation B C EC) (hECe : EC e = ((idx⁻¹ : ℝ) : ℂ) • 1) (hhas : ∃ (r : ℕ) (beta :
  Fin r → H →L[ℂ] H), IsRightPimsnerPopaBasis B e beta) {m : ℕ} {lam : Fin m → H →L[ℂ] H} (hlam : ∀
  i, lam i ∈ B) : IsRightPimsnerPopaBasis B e lam ↔ ∀ x ∈ B, x = ∑ i, E (x * star (lam i)) * lam i
  := by
  refine ⟨fun hb => (basis_expand_of_sep hJ (fun d hd h0 => star_mul_self_eq_zero ((smul_eq_zero.mp
    (by simpa [hEC.2.2.2.2.2.2.1 _ (vna_star hd) e hJ.2.2.1 d hd, hECe, mul_smul_comm,
    smul_mul_assoc] using (congr_arg EC h0).trans (condExp_zero hEC))).resolve_left
    (ofReal_ne_zero.mpr (inv_ne_zero hidx.ne')))) hb).1, fun hexp => ⟨hlam, ?_⟩⟩
  rcases hhas with ⟨r, beta, hbm, hbs⟩
  conv_lhs => rw [← mul_one (∑ i, _), ← hbs, mul_sum]
  refine (usm fun l => ?_).trans hbs
  have hb := vna_star (hbm l)
  have hl : star (beta l) = ∑ i, star (lam i) * E (lam i * star (beta l)) := by
    simpa only [star_star, star_sum, star_mul, fun i => (hJ.1.2.2.2.2.2.1 _ (B.mul_mem (hbm l)
      (vna_star (hlam i)))).symm] using congr_arg star (hexp (beta l) (hbm l))
  rw [← mul_assoc]; congr 1; (conv_rhs => rw [hl]); simp only [sum_mul, mul_assoc]
  exact usm fun i => by
    rw [← mul_assoc (lam i), ← mul_assoc e, hJ.2.2.2.2.2.2.1 _ (B.mul_mem (hlam i) hb)]
private lemma dualBasis_iff_of_realizations {N M0 C₁' C₂' : VonNeumannAlgebra H} {e0 : H →L[ℂ] H}
  {idx : ℝ} {ED₁ ED₂ : (H →L[ℂ] H) → (H →L[ℂ] H)} {e₁ e₂ : H →L[ℂ] H} (hidx : 0 < idx) (h0 : ∃ (n :
  ℕ) (lam : Fin n → H →L[ℂ] H), IsRightPimsnerPopaBasis M0 e0 lam) (hD₁ :
  IsDualCommutantBasicConstruction N M0 C₁' e0 idx ED₁ e₁) (hD₂ : IsDualCommutantBasicConstruction N
  M0 C₂' e0 idx ED₂ e₂) {m : ℕ} (mu : Fin m → H →L[ℂ] H) : IsRightPimsnerPopaBasis N.commutant e₁ mu
  ↔ IsRightPimsnerPopaBasis N.commutant e₂ mu := by
  rcases h0 with ⟨n, lam, hl⟩; rcases hD₁.2.2.1 with ⟨_, hN₁, he₁⟩
  rcases hD₂.2.2.1 with ⟨_, hN₂, he₂⟩
  by_cases hm : ∀ j, mu j ∈ N.commutant; swap; · exact ⟨fun h => (hm h.1).elim, fun h => (hm
    h.1).elim⟩
  rw [rightBasis_iff_expansion hidx hD₁.1 hN₁ he₁ hD₁.2.2.2 hm,
    rightBasis_iff_expansion hidx hD₂.1 hN₂ he₂ hD₂.2.2.2 hm]
  exact forall₂_congr fun y hy => by
    refine eq_iff_eq_cancel_left.mpr (usm fun j => congr_arg (· * _) ?_)
    have hz := N.commutant.mul_mem hy (vna_star (hm j))
    rw [hD₁.2.1 n lam hl _ hz, hD₂.2.1 n lam hl _ hz]
private lemma tracial_rightBasis_expand {A B C : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} {E : (H
  →L[ℂ] H) → (H →L[ℂ] H)} {e : H →L[ℂ] H} {idx : ℝ} (hidx : 0 < idx) (htrB : IsNormalTracialStateOn
  B tr) (htrC : IsNormalTracialStateOn C tr) (hJ : IsJonesBasicConstruction A B C E e) (hmarkov : ∀
  x ∈ B, tr (x * e) = ((idx⁻¹ : ℝ) : ℂ) * tr x) {m : ℕ} {lam : Fin m → H →L[ℂ] H} (hlam :
  IsRightPimsnerPopaBasis B e lam) : (∀ x ∈ B, x = ∑ i, E (x * star (lam i)) * lam i) ∧ (∀ x ∈ B, x
  = ∑ i, star (lam i) * E (lam i * x)) := basis_expand_of_sep hJ (fun d hd h0 => htrB.2.2.2.2.1 d hd
  (by
    rw [htrB.2.2.2.2.2.1 _ (vna_star hd) d hd]; refine (mul_eq_zero.mp ?_).resolve_left
      (ofReal_ne_zero.mpr (inv_ne_zero hidx.ne')); rw [← hmarkov _ (B.mul_mem hd (vna_star hd)),
  mul_assoc, ← htrC.2.2.2.2.2.1 _ (C.mul_mem (hJ.2.1 (vna_star hd)) hJ.2.2.1) d (hJ.2.1 hd), h0,
  tr_zero htrC])) hlam
private lemma kraus_condExp_of_sep {A B : VonNeumannAlgebra H} {ι : Type*} [Fintype ι] (hAB : A ≤ B)
  (K : ι → H →L[ℂ] H) (c : ℝ) (hc : 0 < c) (hone : ((c : ℝ) : ℂ) • (∑ j : ι, star (K j) * K j) = 1)
  (hmap : ∀ x ∈ B, ((c : ℝ) : ℂ) • (∑ j : ι, star (K j) * x * K j) ∈ A) (hcomm : ∀ a ∈ A, ∀ j : ι, K
  j * a = a * K j) (hsep : ∀ x ∈ B, (∀ j : ι, x * K j = 0) → x = 0) : IsConditionalExpectation A B
  (fun x => ((c : ℝ) : ℂ) • ∑ j : ι, star (K j) * x * K j) := by
  have hcs : ∀ a ∈ A, ∀ j, a * star (K j) = star (K j) * a := fun a ha j => by
    simpa only [star_mul, star_star] using congr_arg star (hcomm (star a) (vna_star ha) j)
  have hsq : ∀ (T : H →L[ℂ] H) (ξ : H), (@inner ℂ H _ ξ ((star T * T) ξ)).re = ‖T ξ‖ ^ 2 := fun T ξ
    => by
    change (@inner ℂ H _ ξ ((star T) (T ξ))).re = _
    rw [star_eq_adjoint, adjoint_inner_right]; exact (norm_sq_eq_re_inner (𝕜 := ℂ) (T ξ)).symm
  refine ⟨hAB, hmap, fun a ha => ?_,
    fun _ _ _ _ => by simp only [mul_add, add_mul, sum_add_distrib, smul_add],
    fun z _ _ => by simp only [mul_smul_comm, smul_mul_assoc, ← smul_sum, smul_comm z],
    fun _ _ => by simp only [star_smul, star_sum, star_mul, star_star, mul_assoc,
      star_def, conj_ofReal],
    fun a ha x _ b hb => ?_, fun x _ ξ => ?_, fun x hx h0 => hsep x hx fun j => ?_⟩
  · dsimp only
    rw [show (∑ j, star (K j) * a * K j) = a * ∑ j, star (K j) * K j by
      rw [mul_sum]; exact usm fun j => by
        rw [← mul_assoc, hcs a ha j, mul_assoc], ← mul_smul_comm, hone, mul_one]
  · simp only [mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
    exact congr_arg _ (usm fun j => by
      rw [← mul_assoc (star (K j)), ← mul_assoc (star (K j)), ← hcs a ha j]
      simp only [mul_assoc, hcomm b hb j])
  · simp only [smul_apply, sum_apply, inner_smul_right, inner_sum, re_ofReal_mul, re_sum]
    exact mul_nonneg (hc.le) (sum_nonneg fun j _ => by
      rw [show star (K j) * (star x * x) * K j = star (x * K j) * (x * K j) by
        simp only [star_mul, mul_assoc], hsq]; exact sq_nonneg _)
  · have hs := (smul_eq_zero.mp h0).resolve_left (ofReal_ne_zero.mpr (hc.ne')); ext ξ
    have hr : ∑ l : ι, ‖(x * K l) ξ‖ ^ 2 = 0 := by
      have h1 := congr_arg (fun S : H →L[ℂ] H => (@inner ℂ H _ ξ (S ξ)).re) hs
      simpa only [sum_apply, inner_sum, re_sum, zero_apply, inner_zero_right, zero_re, show ∀ l,
        star (K l) * (star x * x) * K l = star (x * K l) * (x * K l) from fun _ => by simp only
        [star_mul, mul_assoc], hsq] using h1
    simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hr j (mem_univ j)))
private lemma pimsnerPopa_dualExpectation {A B C : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} {E :
  (H →L[ℂ] H) → (H →L[ℂ] H)} {e : H →L[ℂ] H} {idx : ℝ} (hidx : 0 < idx) (hfacB : IsII1Factor B)
  (htrB : IsNormalTracialStateOn B tr) (htrC : IsNormalTracialStateOn C tr) (hJ :
  IsJonesBasicConstruction A B C E e) (hmarkov : ∀ x ∈ B, tr (x * e) = ((idx⁻¹ : ℝ) : ℂ) * tr x) {m
  : ℕ} {lam : Fin m → H →L[ℂ] H} (hlam : IsRightPimsnerPopaBasis B e lam) :
    let ED : (H →L[ℂ] H) → H →L[ℂ] H :=
      fun y => ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin m, star (lam i) * y * lam i
    (∑ i : Fin m,
  star (lam i) * lam i = (idx : ℂ) • 1) ∧ IsConditionalExpectation B.commutant A.commutant ED ∧ (∀
  (m' : ℕ) (lam' : Fin m' → H →L[ℂ] H), IsRightPimsnerPopaBasis B e lam' → ∀ y ∈ A.commutant, ED y =
  ((idx⁻¹ : ℝ) : ℂ) • ∑ j : Fin m', star (lam' j) * y * lam' j) := by
  have hexp := tracial_rightBasis_expand hidx htrB htrC hJ hmarkov hlam
  have hidx_ne : (idx : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hidx.ne')
  have hswap : ∀ {m' : ℕ} {lam' : Fin m' → H →L[ℂ] H}, IsRightPimsnerPopaBasis B e lam' → ∀ {y : H
    →L[ℂ] H}, y ∈ A.commutant → ∀ {b : H →L[ℂ] H}, b ∈ B → (∑ i, star (lam i) * y * lam i) * b = b *
    ∑ j, star (lam' j) * y * lam' j := by
      intro m' lam' h' y hy b hb
      have hexp' := tracial_rightBasis_expand hidx htrB htrC hJ hmarkov h'
      have hyc := mem_commutant_iff.mp hy; rw [sum_mul, usm fun i => by
        rw [mul_assoc, show lam i * b = _ from hexp'.1 (lam i * b) (B.mul_mem (hlam.1 i) hb),
          mul_sum],
        sum_comm, mul_sum]
      refine usm fun j => ?_
      rw [← mul_assoc b, ← mul_assoc b, hexp.2 (b * star (lam' j))
        (B.mul_mem hb (vna_star (h'.1 j))), sum_mul, sum_mul]
      refine usm fun i => ?_
      have hEij := hJ.1.2.1 _ (B.mul_mem (B.mul_mem (hlam.1 i) hb) (vna_star (h'.1 j)))
      rw [← mul_assoc _ _ (lam' j), mul_assoc (star (lam i)) y, hyc _ hEij]; simp only [mul_assoc]
  have hsum_idx : ∑ i, star (lam i) * lam i = (idx : ℂ) • 1 := by
    set S := ∑ i, star (lam i) * lam i
    have hSB : S ∈ B := sm_vna B _ _ fun i _ => B.mul_mem (vna_star (hlam.1 i)) (hlam.1 i)
    rcases hfacB.1 S hSB (mem_commutant_iff.mpr fun b hb => by
      simpa [S] using hswap hlam A.commutant.one_mem hb) with ⟨c, hc⟩
    have h1 : (1 : ℂ) = ((idx⁻¹ : ℝ) : ℂ) * tr S := by
      rw [← htrC.1, ← hlam.2, tr_sum htrC _ _ fun i _ =>
        C.mul_mem (C.mul_mem (hJ.2.1 (vna_star (hlam.1 i))) hJ.2.2.1) (hJ.2.1 (hlam.1 i)),
        tr_sum htrB _ _ fun i _ => B.mul_mem (vna_star (hlam.1 i)) (hlam.1 i), mul_sum]
      refine usm fun i => ?_
      rw [htrC.2.2.2.2.2.1 _ (C.mul_mem (hJ.2.1 (vna_star (hlam.1 i))) hJ.2.2.1) _ (hJ.2.1 (hlam.1
        i)), ← mul_assoc, hmarkov _ (B.mul_mem (hlam.1 i) (vna_star (hlam.1 i))), htrB.2.2.2.2.2.1 _
        (hlam.1 i) _ (vna_star (hlam.1 i))]
    have htrS : tr S = (idx : ℂ) := by
      simpa [← mul_assoc, ofReal_inv, mul_inv_cancel₀ hidx_ne] using
        (congr_arg ((idx : ℂ) * ·) h1).symm
    rw [hc] at htrS ⊢; rw [htrB.2.2.1 c 1 B.one_mem, htrB.1, mul_one] at htrS; rw [htrS]
  refine ⟨hsum_idx, kraus_condExp_of_sep (fun y hy => mem_commutant_iff.mpr fun a ha =>
    mem_commutant_iff.mp hy a (hJ.1.1 ha)) lam idx⁻¹ (inv_pos.mpr hidx) (by rw [hsum_idx, smul_smul,
    ofReal_inv, inv_mul_cancel₀ hidx_ne, one_smul]) (fun y hy => B.commutant.smul_mem
    (mem_commutant_iff.mpr fun b hb => hswap hlam hy hb) _) (fun a ha i => (mem_commutant_iff.mp ha
    _ (hlam.1 i)).symm) (fun x hx hxi => ?_), fun m' lam' hlam' y hy => congr_arg _ (by
      simpa using hswap hlam' hy B.one_mem)⟩
  rw [← mul_one x, hexp.1 1 B.one_mem, mul_sum]; refine sum_eq_zero fun i _ => ?_
  rw [← mul_assoc, mem_commutant_iff.mp hx _
    (hJ.1.2.1 _ (B.mul_mem B.one_mem (vna_star (hlam.1 i)))), mul_assoc, hxi i, mul_zero]
private lemma tower_mono {N : VonNeumannAlgebra H} {M : ℕ → VonNeumannAlgebra H} {tr : (H →L[ℂ] H) →
  ℂ} {E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)} {e : ℕ → H →L[ℂ] H} {idx : ℝ} (hT : IsFiniteIndexJonesTower
  N M tr E e idx) {j k : ℕ} (hjk : j ≤ k) : M j ≤ M k := by
  induction hjk with
  | refl => exact le_rfl
  | @step t _ ih =>
    exact ih.trans (match t with | 0 => hT.2.2.2.2.2.1.2.1 | t + 1 => (hT.2.2.2.2.2.2.1 t).2.1)
private lemma tunnel_induces_dualBasicConstruction {Nsub N : VonNeumannAlgebra H} {M : ℕ →
  VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} {E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)} {e : ℕ → H →L[ℂ]
  H} {ESub : (H →L[ℂ] H) → (H →L[ℂ] H)} {eSub : H →L[ℂ] H} {idx : ℝ} (hT : IsFiniteIndexJonesTower N
  M tr E e idx) (hTun : IsDownwardTunnel Nsub N (M 0) tr ESub eSub idx) : ∃ (EDual EN : (H →L[ℂ] H)
  → (H →L[ℂ] H)), IsDualCommutantBasicConstruction N (M 0) Nsub.commutant (e 0) idx EDual eSub ∧
  IsConditionalExpectation N.commutant Nsub.commutant EN ∧ EN eSub = ((idx⁻¹ : ℝ) : ℂ) • 1 ∧ (∀ z ∈
  Nsub.commutant, ((idx : ℂ) • EN (z * eSub)) * eSub = z * eSub) ∧ (∀ k : ℕ, ∀ y ∈ N.commutant, y ∈
  M k → EDual y ∈ (M 0).commutant ∧ EDual y ∈ M k) ∧ (∀ k : ℕ, ∀ w ∈ Nsub.commutant, w ∈ M k → EN w
  ∈ N.commutant ∧ EN w ∈ M k) := by
  have hidx_pos : 0 < idx := zero_lt_one.trans_le hT.1
  have hidx_ne : (idx : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hidx_pos.ne')
  have hsq_c : (sqrt idx : ℂ) * (sqrt idx : ℂ) = (idx : ℂ) := by
    rw [← ofReal_mul, mul_self_sqrt (hidx_pos.le)]
  rcases hTun with ⟨_, _, hJSub, _, hmarkSub, ⟨q, gam, hgam⟩, ⟨r, beta, hbeta⟩⟩
  rcases hT.2.2.2.2.2.2.2.2.2 0 with ⟨m0, lam0, hlam0⟩
  have hJ0 := hT.2.2.2.2.2.1; have htrN := hT.2.2.2.1
  have htrM0 := hT.2.2.2.2.1 0; have htrM1 := hT.2.2.2.2.1 1
  have hdualM := pimsnerPopa_dualExpectation hidx_pos (hT.2.2.1 0) htrM0 htrM1 hJ0
    (hT.2.2.2.2.2.2.2.2.1 0) hlam0
  have hdualN := pimsnerPopa_dualExpectation hidx_pos hT.2.1 htrN htrM0 hJSub hmarkSub hgam
  have hgam_exp := tracial_rightBasis_expand hidx_pos htrN htrM0 hJSub hmarkSub hgam
  set EDual := fun y => ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin m0, star (lam0 i) * y * lam0 i
  set EN := fun w => ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin q, star (gam i) * w * gam i
  have hEN0_eSub : E 0 eSub = ((idx⁻¹ : ℝ) : ℂ) • 1 := by
    set z := E 0 eSub - ((idx⁻¹ : ℝ) : ℂ) • 1
    have hzN : z ∈ N := N.sub_mem (hJ0.1.2.1 eSub hJSub.2.2.1) (N.smul_mem N.one_mem _)
    refine sub_eq_zero.mp (htrN.2.2.2.2.1 z hzN ?_)
    rw [htrN.2.2.2.2.2.1 (star z) (vna_star hzN) z hzN, sub_mul, tr_sub htrN (N.mul_mem (hJ0.1.2.1
      eSub hJSub.2.2.1) (vna_star hzN)) (N.mul_mem (N.smul_mem N.one_mem _) (vna_star hzN)), ←
      condExp_mul_right hJ0.1 hJSub.2.2.1 (vna_star hzN), hT.2.2.2.2.2.2.2.1 0 _ ((M 0).mul_mem
      hJSub.2.2.1 (hJSub.2.1 (vna_star hzN))), htrM0.2.2.2.2.2.1 eSub hJSub.2.2.1 _ (hJSub.2.1
      (vna_star hzN)), hmarkSub _ (vna_star hzN), smul_mul_assoc, one_mul, htrN.2.2.1 _ _ (vna_star
      hzN), sub_self]
  let lamL : Fin q → H →L[ℂ] H := fun i => (sqrt idx : ℂ) • (eSub * gam i)
  have hlm : ∀ i, lamL i ∈ M 0 := fun i =>
    (M 0).smul_mem ((M 0).mul_mem hJSub.2.2.1 (hJSub.2.1 (hgam.1 i))) _
  have hlamL : IsRightPimsnerPopaBasis (M 0) (e 0) lamL := by
    refine ⟨hlm, ?_⟩
    have hcr : ∀ i j, E 0 (lamL i * star (lamL j)) = ESub (gam i * star (gam j)) := fun i j => by
      have ha : ESub (gam i * star (gam j)) ∈ N :=
        hJSub.1.1 (hJSub.1.2.1 _ (N.mul_mem (hgam.1 i) (vna_star (hgam.1 j))))
      have hp : lamL i * star (lamL j) = (idx : ℂ) • (ESub (gam i * star (gam j)) * eSub) := by
        simp only [lamL, star_smul, star_mul, hJSub.2.2.2.1, star_def, conj_ofReal,
          mul_smul_comm, smul_mul_assoc, smul_smul, hsq_c]
        rw [mul_assoc eSub, ← mul_assoc (gam i),
          ← mul_assoc eSub, hJSub.2.2.2.2.2.2.1 _ (N.mul_mem (hgam.1 i) (vna_star (hgam.1 j)))]
      rw [hp, hJ0.1.2.2.2.2.1 _ _ ((M 0).mul_mem (hJSub.2.1 ha) hJSub.2.2.1),
        condExp_mul_left hJ0.1 ha hJSub.2.2.1, hEN0_eSub, mul_smul_comm, mul_one,
        smul_smul, ofReal_inv, mul_inv_cancel₀ hidx_ne, one_smul]
    set Q := ∑ i, star (lamL i) * e 0 * lamL i
    refine (proj_eq_one_of_tr htrM1 (sm_vna _ _ _ fun i _ => (M 1).mul_mem ((M 1).mul_mem
      (hJ0.2.1 (vna_star (hlm i))) hJ0.2.2.1) (hJ0.2.1 (hlm i))) (by simp only [star_sum, star_mul,
      star_star, hJ0.2.2.2.1, mul_assoc]) ?_).mpr ?_
    · rw [sum_mul]; simp_rw [mul_sum]; rw [sum_comm]; refine usm fun j => ?_
      have hs : ∀ i, star (lamL i) * e 0 * lamL i * (star (lamL j) * e 0 * lamL j) = (sqrt idx : ℂ)
        • (star (gam i) * ESub (gam i * star (gam j))) * eSub * e 0 * lamL j := fun i => by
        rw [show star (lamL i) * e 0 * lamL i * (star (lamL j) * e 0 * lamL j) = star (lamL i) * (e
          0 * (lamL i * star (lamL j)) * e 0) * lamL j by simp only [mul_assoc], hJ0.2.2.2.2.2.2.1 _
          ((M 0).mul_mem (hlm i) (vna_star (hlm j))), hcr i j, ← mul_assoc (star (lamL i))]
        congr 2; simp only [lamL, star_smul, star_mul, hJSub.2.2.2.1, star_def, conj_ofReal,
          smul_mul_assoc, mul_assoc,
          hJSub.2.2.2.2.2.1 _ (hJSub.1.2.1 _ (N.mul_mem (hgam.1 i) (vna_star (hgam.1 j))))]
      simp_rw [hs, ← sum_mul, ← smul_sum, ← hgam_exp.2 (star (gam j)) (vna_star (hgam.1 j))]
      simp only [lamL, star_smul, star_mul, hJSub.2.2.2.1, star_def, conj_ofReal, smul_mul_assoc]
    · rw [tr_sum htrM1 _ _ fun i _ => (M 1).mul_mem ((M 1).mul_mem (hJ0.2.1 (vna_star (hlm i)))
        hJ0.2.2.1) (hJ0.2.1 (hlm i)), ← htrM0.1, ← hgam.2, tr_sum htrM0 _ _ fun i _ => (M 0).mul_mem
        ((M 0).mul_mem (hJSub.2.1 (vna_star (hgam.1 i))) hJSub.2.2.1) (hJSub.2.1 (hgam.1 i))]
      refine usm fun i => ?_
      have hgi := hJSub.2.1 (hgam.1 i); have heS := hJSub.2.2.1
      rw [htrM1.2.2.2.2.2.1 _ ((M 1).mul_mem (hJ0.2.1 (vna_star (hlm i))) hJ0.2.2.1) _ (hJ0.2.1 (hlm
        i)), ← mul_assoc, hT.2.2.2.2.2.2.2.2.1 0 _ ((M 0).mul_mem (hlm i) (vna_star (hlm i))), show
        lamL i * star (lamL i) = (idx : ℂ) • ((eSub * gam i) * (star (gam i) * eSub)) by
          simp only [lamL, star_smul, star_mul, hJSub.2.2.2.1, star_def,
            conj_ofReal, mul_smul_comm, smul_mul_assoc, smul_smul, hsq_c, mul_assoc],
        htrM0.2.2.1 _ _ ((M 0).mul_mem ((M 0).mul_mem heS hgi) ((M 0).mul_mem (vna_star hgi) heS)),
        ← mul_assoc, ofReal_inv, inv_mul_cancel₀ hidx_ne, one_mul,
        htrM0.2.2.2.2.2.1 _ ((M 0).mul_mem heS hgi) _ ((M 0).mul_mem (vna_star hgi) heS),
        ← mul_assoc, mul_assoc (star (gam i)), hJSub.2.2.2.2.1]
  have heSub' : eSub ∈ Nsub.commutant := mem_commutant_iff.mpr hJSub.2.2.2.2.2.1
  have hle' : N.commutant ≤ Nsub.commutant := fun _ h => vna_le_commutant hJSub.1.1 h
  have he_comm : ∀ a ∈ (M 0).commutant, eSub * a = a * eSub :=
    fun a ha => (mem_commutant_iff.mp ha eSub hJSub.2.2.1).symm
  have he_cov : ∀ y ∈ N.commutant, eSub * y * eSub = EDual y * eSub := fun y hy => by
    symm; rw [← he_comm _ (hdualM.2.1.2.1 y hy), hdualM.2.2 q lamL hlamL y hy]
    simp only [lamL, star_smul, star_mul, hJSub.2.2.2.1, star_def, conj_ofReal,
      mul_smul_comm, smul_mul_assoc, smul_smul, hsq_c, ← smul_sum,
      ofReal_inv, inv_mul_cancel₀ hidx_ne, one_smul, mul_sum]
    trans (eSub * y * eSub) * ∑ i, ESub (1 * star (gam i)) * gam i
    · rw [mul_sum]; refine usm fun i => ?_; have hEi := hJSub.1.2.1 _ (vna_star (hgam.1 i))
      simp only [← mul_assoc, hJSub.2.2.2.2.2.2.1 _ (vna_star (hgam.1 i)), one_mul]
      rw [← hJSub.2.2.2.2.2.1 _ hEi, mul_assoc eSub _ y,
        ← mem_commutant_iff.mp hy _ (hJSub.1.1 hEi), ← mul_assoc eSub y,
        mul_assoc (eSub * y), ← hJSub.2.2.2.2.2.1 _ hEi]; simp only [mul_assoc]
    · rw [← hgam_exp.1 1 N.one_mem, mul_one]
  have hkey : ∀ z ∈ Nsub.commutant, ((idx : ℂ) • EN (z * eSub)) * eSub = z * eSub := fun z hz => by
    simp only [EN, smul_smul, ofReal_inv, mul_inv_cancel₀ hidx_ne, one_smul, sum_mul]
    trans (∑ i, star (gam i) * ESub (gam i * 1)) * (z * eSub)
    · rw [sum_mul]; refine usm fun i => ?_
      rw [← mul_assoc (star (gam i)) z, mul_assoc (star (gam i) * z), mul_assoc (star (gam i) * z),
        hJSub.2.2.2.2.2.2.1 _ (hgam.1 i), mul_one, ← mul_assoc _ _ eSub, mul_assoc (star (gam i)),
        mem_commutant_iff.mp hz _ (hJSub.1.2.1 _ (hgam.1 i))]; simp only [mul_assoc]
    · rw [← hgam_exp.2 1 N.one_mem, one_mul]
  have hJD : IsJonesBasicConstruction (M 0).commutant N.commutant Nsub.commutant EDual eSub :=
    ⟨hdualM.2.1, hle', heSub', hJSub.2.2.2.1, hJSub.2.2.2.2.1, he_comm, he_cov, fun a ha h0 => by
        rw [← mul_one a, ← hgam.2, mul_sum]; refine sum_eq_zero fun i _ => ?_
        rw [← mul_assoc a, ← mul_assoc a, mem_commutant_iff.mp ha _ (hJSub.2.1 (vna_star (hgam.1
          i))), mul_assoc (star (gam i)), h0, mul_zero, zero_mul],
      basicConstruction_gen_of_pull hle' heSub' hbeta fun z hz => ⟨(idx : ℂ) • EN (z * eSub),
        N.commutant.smul_mem (hdualN.2.1.2.1 _ (Nsub.commutant.mul_mem hz heSub')) _, hkey z hz⟩⟩
  have hENe : EN eSub = ((idx⁻¹ : ℝ) : ℂ) • 1 := by simp only [EN, hgam.2]
  have hmk : ∀ {s} (f : Fin s → H →L[ℂ] H), (∀ i, f i ∈ M 0) → ∀ k x, x ∈ M k → ((idx⁻¹ : ℝ) : ℂ) •
    (∑ i, star (f i) * x * f i) ∈ M k := fun f hf k x hx => (M k).smul_mem (sm_vna _ _ _ fun i
    _ => (M k).mul_mem ((M k).mul_mem (vna_star (tower_mono hT (k.zero_le) (hf i))) hx) (tower_mono
    hT (k.zero_le) (hf i))) _
  exact ⟨EDual, EN, ⟨hJD, hdualM.2.2, ⟨EN, hdualN.2.1, hENe⟩, ⟨r, beta, hbeta⟩⟩, hdualN.2.1,
    hENe, hkey, fun k y hy hyk => ⟨hdualM.2.1.2.1 y hy, hmk lam0 hlam0.1 k y hyk⟩,
    fun k w hw hwk => ⟨hdualN.2.1.2.1 w hw, hmk gam (fun i => hJSub.2.1 (hgam.1 i)) k w hwk⟩⟩
private lemma sliceProjection_props {Nsub N : VonNeumannAlgebra H} {M : ℕ → VonNeumannAlgebra H} {tr
  : (H →L[ℂ] H) → ℂ} {E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)} {e : ℕ → H →L[ℂ] H} {ESub EDual : (H →L[ℂ]
  H) → (H →L[ℂ] H)} {eSub : H →L[ℂ] H} {idx : ℝ} (hT : IsFiniteIndexJonesTower N M tr E e idx) (hTun
  : IsDownwardTunnel Nsub N (M 0) tr ESub eSub idx) (hJD : IsJonesBasicConstruction (M 0).commutant
  N.commutant Nsub.commutant EDual eSub) {k r : ℕ} {nu : Fin r → H →L[ℂ] H} (hnu : IsSliceRightBasis
  N (M k) EDual nu) : let Pk : H →L[ℂ] H := ∑ i : Fin r, star (nu i) * eSub * nu i; Pk ∈
  Nsub.commutant ∧ Pk ∈ M k ∧ star Pk = Pk ∧ Pk * Pk = Pk ∧ (∀ x ∈ N.commutant, x ∈ M k → Pk * (x *
  eSub) = x * eSub) ∧ (∀ {m : ℕ} (mu : Fin m → H →L[ℂ] H), (∀ j, mu j ∈ N.commutant ∧ mu j ∈ M k) →
  Pk * (∑ j, star (mu j) * eSub * mu j) = ∑ j, star (mu j) * eSub * mu j) := by
  have heMk : eSub ∈ M k := tower_mono hT (k.zero_le) hTun.2.2.1.2.2.1
  have hact : ∀ x ∈ N.commutant, x ∈ M k → (∑ i, star (nu i) * eSub * nu i) * (x * eSub) = x * eSub
    := fun x hxN hxM => by
    conv_rhs => rw [hnu.2 x hxN hxM]
    rw [sum_mul, sum_mul]; exact usm fun i => by
      simp only [mul_assoc]; rw [← mul_assoc (nu i), ← mul_assoc eSub,
        hJD.2.2.2.2.2.2.1 _ (N.commutant.mul_mem (hnu.1 i).1 hxN)]
  have hdom : ∀ {m : ℕ} (mu : Fin m → H →L[ℂ] H), (∀ j, mu j ∈ N.commutant ∧ mu j ∈ M k) → (∑ i,
    star (nu i) * eSub * nu i) * (∑ j, star (mu j) * eSub * mu j) = ∑ j, star (mu j) * eSub * mu j
    := fun mu hmu => by
    rw [mul_sum]; exact usm fun j => by
      rw [← mul_assoc, hact _ (vna_star (hmu j).1) (vna_star (hmu j).2)]
  exact ⟨sm_vna _ _ _ fun i _ => Nsub.commutant.mul_mem (Nsub.commutant.mul_mem (hJD.2.1
    (vna_star (hnu.1 i).1)) hJD.2.2.1) (hJD.2.1 (hnu.1 i).1), sm_vna _ _ _ fun i _ => (M
    k).mul_mem ((M k).mul_mem (vna_star (hnu.1 i).2) heMk) (hnu.1 i).2,
    by simp only [star_sum, star_mul, star_star, hJD.2.2.2.1, mul_assoc],
    hdom nu hnu.1, hact, hdom⟩

/-- **Theorem 1 (Four-way TFAE, monotonicity, and realization invariance for level-`k`
Pimsner-Popa bases in higher relative commutants).**
For every finite-index `II_1` subfactor Markov Jones tower `N ≤ M 0 ≤ M 1 ≤ ...` of index `idx ≥ 1`
with downward tunnel `(Nsub ≤ N ≤ M 0, eSub)` and any slice basis `nu` of
`(M_0' ∩ M_k ≤ N' ∩ M_k)` defining the canonical orthogonal projection
`Pk = ∑ i, star (nu i) * eSub * nu i ∈ Nsub' ∩ M_k`:
1. `HasLevelRelCommBasis N M eSub k` holds iff `N'` is algebraically generated over `(M 0)'` by
   `N' ∩ M_k`, iff `Pk = 1`, iff `idx⁻¹ • ∑ i, star (nu i) * nu i = 1`, iff `tr Pk = 1`, iff
   `Nsub' ∩ M_k` is algebraically spanned by `(N' ∩ M_k) * eSub * (N' ∩ M_k)`.
2. `0 ≤ (tr Pk).re ≤ 1`, `(tr Pk).im = 0`, and if `nu'` is a slice basis at any `k' ≥ k` with
   projection `Pk'`, then `Pk' * Pk = Pk` and `(tr Pk).re ≤ (tr Pk').re`.
3. For every dual commutant basic construction realization `(C', ED', eDual')` of `N ≤ M 0`,
   `HasLevelRelCommBasis N M eDual' k ↔ HasLevelRelCommBasis N M eSub k` and
   `HasHigherRelCommBasis N M eDual' ↔ HasHigherRelCommBasis N M eSub`. -/
theorem level_relCommBasis_tfae {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Nsub N : VonNeumannAlgebra H} {M : ℕ → VonNeumannAlgebra H}
    {tr : (H →L[ℂ] H) → ℂ} {E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)} {e : ℕ → H →L[ℂ] H}
    {ESub : (H →L[ℂ] H) → (H →L[ℂ] H)} {eSub : H →L[ℂ] H} {idx : ℝ}
    (hT : IsFiniteIndexJonesTower N M tr E e idx)
    (hTun : IsDownwardTunnel Nsub N (M 0) tr ESub eSub idx)
    {EDual : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hED : ∀ (m : ℕ) (lam : Fin m → H →L[ℂ] H), IsRightPimsnerPopaBasis (M 0) (e 0) lam →
      ∀ y ∈ N.commutant, EDual y = ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin m, star (lam i) * y * lam i)
    {k r : ℕ} {nu : Fin r → H →L[ℂ] H} (hnu : IsSliceRightBasis N (M k) EDual nu) :
    let Pk : H →L[ℂ] H := ∑ i : Fin r, star (nu i) * eSub * nu i
    (HasLevelRelCommBasis N M eSub k ↔
        ∀ y ∈ N.commutant, ∃ (s : ℕ) (a x : Fin s → H →L[ℂ] H),
          (∀ l, a l ∈ (M 0).commutant) ∧ (∀ l, x l ∈ N.commutant ∧ x l ∈ M k) ∧
          y = ∑ l : Fin s, a l * x l) ∧
      (HasLevelRelCommBasis N M eSub k ↔ Pk = 1) ∧
      (Pk = 1 ↔ ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin r, star (nu i) * nu i = 1) ∧
      (Pk = 1 ↔ tr Pk = 1) ∧
      (Pk = 1 ↔ ∀ w : H →L[ℂ] H, w ∈ Nsub.commutant → w ∈ M k →
        ∃ (s : ℕ) (u v : Fin s → H →L[ℂ] H),
          (∀ l, u l ∈ N.commutant ∧ u l ∈ M k) ∧ (∀ l, v l ∈ N.commutant ∧ v l ∈ M k) ∧
          w = ∑ l : Fin s, u l * eSub * v l) ∧
      (0 ≤ (tr Pk).re ∧ (tr Pk).re ≤ 1 ∧ (tr Pk).im = 0) ∧
      (∀ {k' r' : ℕ} (_ : k ≤ k') (nu' : Fin r' → H →L[ℂ] H),
        IsSliceRightBasis N (M k') EDual nu' →
          (∑ j : Fin r', star (nu' j) * eSub * nu' j) * Pk = Pk ∧
            (tr Pk).re ≤ (tr (∑ j : Fin r', star (nu' j) * eSub * nu' j)).re) ∧
      (∀ (C' : VonNeumannAlgebra H) (ED' : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDual' : H →L[ℂ] H),
        IsDualCommutantBasicConstruction N (M 0) C' (e 0) idx ED' eDual' →
          (HasLevelRelCommBasis N M eDual' k ↔ HasLevelRelCommBasis N M eSub k) ∧
            (HasHigherRelCommBasis N M eDual' ↔ HasHigherRelCommBasis N M eSub)) := by
  have hidx_pos : 0 < idx := zero_lt_one.trans_le hT.1
  rcases tunnel_induces_dualBasicConstruction hT hTun with
    ⟨ED₀, EN, hD₀, hEN, hENe, hkey, _, hEN_Mk⟩
  rcases hT.2.2.2.2.2.2.2.2.2 0 with ⟨m0, lam0, hlam0⟩
  have hED_eq : ∀ y ∈ N.commutant, EDual y = ED₀ y := fun y hy => by
    rw [hED m0 lam0 hlam0 y hy, hD₀.2.1 m0 lam0 hlam0 y hy]
  have to₀ : ∀ {k' r'} {f : Fin r' → H →L[ℂ] H}, IsSliceRightBasis N (M k') EDual f →
      IsSliceRightBasis N (M k') ED₀ f := fun hf => ⟨hf.1, fun x hN hM =>
    (hf.2 x hN hM).trans (sum_congr rfl fun i _ => by
      rw [hED_eq _ (N.commutant.mul_mem (hf.1 i).1 hN)])⟩
  rcases sliceProjection_props hT hTun hD₀.1 (to₀ hnu) with
    ⟨hPk_sub, hPk_Mk, hPk_star, hPk_sq, hPk_act, hPk_dom⟩
  intro Pk
  have hLP : HasLevelRelCommBasis N M eSub k ↔ Pk = 1 :=
    ⟨fun ⟨_, mu, ⟨_, hs⟩, hm⟩ => by simpa [hs] using hPk_dom mu hm,
      fun h1 => ⟨r, nu, ⟨fun i => (hnu.1 i).1, h1⟩, hnu.1⟩⟩
  have hLM : HasLevelRelCommBasis N M eSub k ↔ ∀ y ∈ N.commutant,
      ∃ (s : ℕ) (a x : Fin s → H →L[ℂ] H), (∀ l, a l ∈ (M 0).commutant) ∧
        (∀ l, x l ∈ N.commutant ∧ x l ∈ M k) ∧ y = ∑ l, a l * x l := by
    refine ⟨fun ⟨m, mu, hb, hm⟩ y hy => ⟨m, fun j => ED₀ (y * star (mu j)), mu,
      fun j => hD₀.1.1.2.1 _ (N.commutant.mul_mem hy (vna_star (hb.1 j))), hm,
      (rightBasis_iff_expansion hidx_pos hD₀.1 hEN hENe hD₀.2.2.2 hb.1).mp hb y hy⟩, fun hmod => ?_⟩
    rw [hLP]; rcases hD₀.2.2.2 with ⟨t, beta, hbm, hbs⟩
    conv_lhs => rw [← mul_one Pk, ← hbs, mul_sum]
    refine (sum_congr rfl fun l _ => ?_).trans hbs
    rcases hmod _ (hbm l) with ⟨s, a, x, ha, hx, he⟩
    rw [← mul_assoc]; congr 1
    rw [he]; simp only [star_sum, star_mul, sum_mul, mul_sum]; refine sum_congr rfl fun j _ => ?_
    have hc := (hD₀.1.2.2.2.2.2.1 _ (vna_star (ha j))).symm
    rw [mul_assoc (star (x j)), hc, ← mul_assoc (star (x j)), ← mul_assoc Pk,
      hPk_act _ (vna_star (hx j).1) (vna_star (hx j).2), mul_assoc, ← hc, ← mul_assoc]
  have hEN_Pk : EN Pk = ((idx⁻¹ : ℝ) : ℂ) • ∑ i, star (nu i) * nu i := by
    rw [condExp_sum hEN _ _ fun i _ => Nsub.commutant.mul_mem
      (Nsub.commutant.mul_mem (hD₀.1.2.1 (vna_star (hnu.1 i).1)) hD₀.1.2.2.1)
      (hD₀.1.2.1 (hnu.1 i).1), smul_sum]
    exact sum_congr rfl fun i _ => by
      rw [hEN.2.2.2.2.2.2.1 _ (vna_star (hnu.1 i).1) eSub hD₀.1.2.2.1 _ (hnu.1 i).1,
        hENe, mul_smul_comm, smul_mul_assoc, mul_one]
  have hPE : Pk = 1 ↔ ((idx⁻¹ : ℝ) : ℂ) • ∑ i, star (nu i) * nu i = 1 := by
    rw [← hEN_Pk]; refine ⟨fun h => h ▸ condExp_one hEN, fun h1 => ?_⟩
    have hq := Nsub.commutant.sub_mem Nsub.commutant.one_mem hPk_sub
    refine (sub_eq_zero.mp (hEN.2.2.2.2.2.2.2.2 (1 - Pk) hq ?_)).symm
    rw [star_sub, star_one, hPk_star, show (1 - Pk) * (1 - Pk) = 1 - Pk by
      rw [mul_sub, mul_one, sub_mul, one_mul, hPk_sq, sub_self, sub_zero],
      condExp_sub hEN Nsub.commutant.one_mem hPk_sub, condExp_one hEN, h1, sub_self]
  have heMk : eSub ∈ M k := tower_mono hT (k.zero_le) hTun.2.2.1.2.2.1
  have hPB : Pk = 1 ↔ ∀ w ∈ Nsub.commutant, w ∈ M k →
      ∃ (s : ℕ) (u v : Fin s → H →L[ℂ] H), (∀ l, u l ∈ N.commutant ∧ u l ∈ M k) ∧
        (∀ l, v l ∈ N.commutant ∧ v l ∈ M k) ∧ w = ∑ l, u l * eSub * v l := by
    refine ⟨fun h1 w hwS hwM => ?_, fun hbc => ?_⟩
    · refine ⟨r, fun i => (idx : ℂ) • EN (w * star (nu i) * eSub), nu, fun i => ?_, hnu.1, ?_⟩
      · rcases hEN_Mk k _ (Nsub.commutant.mul_mem (Nsub.commutant.mul_mem hwS
          (hD₀.1.2.1 (vna_star (hnu.1 i).1))) hD₀.1.2.2.1)
          ((M k).mul_mem ((M k).mul_mem hwM (vna_star (hnu.1 i).2)) heMk) with ⟨h1', h2'⟩
        exact ⟨N.commutant.smul_mem h1' _, (M k).smul_mem h2' _⟩
      · conv_lhs => rw [← mul_one w, ← h1]; simp only [Pk, mul_sum, ← mul_assoc]
        exact sum_congr rfl fun i _ => by
          rw [hkey _ (Nsub.commutant.mul_mem hwS (hD₀.1.2.1 (vna_star (hnu.1 i).1)))]
    · rcases hbc 1 Nsub.commutant.one_mem (M k).one_mem with ⟨s, u, v, hu, _, h1⟩
      conv_lhs => rw [← mul_one Pk, h1, mul_sum]
      exact (sum_congr rfl fun l _ => by
        rw [← mul_assoc, hPk_act _ (hu l).1 (hu l).2]).trans h1.symm
  refine ⟨hLM, hLP, hPE, proj_eq_one_of_tr (hT.2.2.2.2.1 k) hPk_Mk hPk_star hPk_sq, hPB,
    proj_tr_le_one (hT.2.2.2.2.1 k) hPk_Mk hPk_star hPk_sq, fun hk nu' hnu' => ?_,
    fun C' ED' e' hD' => ?_⟩
  · rcases sliceProjection_props hT hTun hD₀.1 (to₀ hnu') with ⟨_, hM', hS', hQ', _, hD'⟩
    have hm := hD' nu fun i => ⟨(hnu.1 i).1, tower_mono hT hk (hnu.1 i).2⟩
    exact ⟨hm, proj_tr_mono (hT.2.2.2.2.1 _) (tower_mono hT hk hPk_Mk) hM' hPk_star hS'
      hPk_sq hQ' hm⟩
  · have hi : ∀ {m} (f : Fin m → H →L[ℂ] H), _ := fun f =>
      dualBasis_iff_of_realizations hidx_pos ⟨m0, lam0, hlam0⟩ hD' hD₀ f
    exact ⟨⟨fun ⟨m, f, b, h⟩ => ⟨m, f, (hi f).mp b, h⟩, fun ⟨m, f, b, h⟩ => ⟨m, f, (hi f).mpr b,
        h⟩⟩,
      ⟨fun ⟨m, f, b, h⟩ => ⟨m, f, (hi f).mp b, h⟩, fun ⟨m, f, b, h⟩ => ⟨m, f, (hi f).mpr b, h⟩⟩⟩

/-- **Theorem 2 (Reduction of Palcoux's main question to finite-level stabilization and dual
finite-dimensional basic construction).**
Because the higher relative commutants `N' ∩ M_k` form an ascending chain, a finite right
Pimsner-Popa basis of `((M 0)' ≤ N')` lies in `⋃ k, (N' ∩ M_k)` if and only if it lies in a single
`N' ∩ M_k`, and (in the presence of a downward tunnel and slice bases) if and only if some
finite-dimensional triple `(M_0' ∩ M_k ≤ N' ∩ M_k ≤ Nsub' ∩ M_k, eSub)` is an algebraic basic
construction. -/
theorem higherRelCommBasis_iff_exists_dualBasicConstruction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Nsub N : VonNeumannAlgebra H}
    {M : ℕ → VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ}
    {E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)} {e : ℕ → H →L[ℂ] H}
    {ESub EDual : (H →L[ℂ] H) → (H →L[ℂ] H)} {eSub : H →L[ℂ] H} {idx : ℝ}
    (hT : IsFiniteIndexJonesTower N M tr E e idx)
    (hTun : IsDownwardTunnel Nsub N (M 0) tr ESub eSub idx)
    (hED : ∀ (m : ℕ) (lam : Fin m → H →L[ℂ] H), IsRightPimsnerPopaBasis (M 0) (e 0) lam →
      ∀ y ∈ N.commutant, EDual y = ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin m, star (lam i) * y * lam i)
    (hslice : ∀ k : ℕ, ∃ (r : ℕ) (nu : Fin r → H →L[ℂ] H),
      IsSliceRightBasis N (M k) EDual nu) :
    (HasHigherRelCommBasis N M eSub ↔ ∃ k : ℕ, HasLevelRelCommBasis N M eSub k) ∧
      (HasHigherRelCommBasis N M eSub ↔
        ∃ k : ℕ, ∀ w : H →L[ℂ] H, w ∈ Nsub.commutant → w ∈ M k →
          ∃ (s : ℕ) (u v : Fin s → H →L[ℂ] H),
            (∀ l, u l ∈ N.commutant ∧ u l ∈ M k) ∧ (∀ l, v l ∈ N.commutant ∧ v l ∈ M k) ∧
            w = ∑ l : Fin s, u l * eSub * v l) := by
  have h1 : HasHigherRelCommBasis N M eSub ↔ ∃ k : ℕ, HasLevelRelCommBasis N M eSub k := by
    constructor
    · rintro ⟨m, mu, hbasis, hmem⟩
      choose kf hkf using hmem
      let K : ℕ := univ.sup kf; refine ⟨K, m, mu, hbasis, fun j => ⟨(hkf j).1, ?_⟩⟩
      exact tower_mono hT (le_sup (f := kf) (mem_univ j)) (hkf j).2
    · rintro ⟨k, m, mu, hbasis, hmem⟩
      exact ⟨m, mu, hbasis, fun j => ⟨k, hmem j⟩⟩
  refine ⟨h1, h1.trans ?_⟩
  refine ⟨fun ⟨k, hk⟩ => ⟨k, ?_⟩, fun ⟨k, hk⟩ => ⟨k, ?_⟩⟩
  · rcases hslice k with ⟨r, nu, hnu⟩
    have htfae := level_relCommBasis_tfae hT hTun hED hnu
    exact htfae.2.2.2.2.1.mp (htfae.2.1.mp hk)
  · rcases hslice k with ⟨r, nu, hnu⟩
    have htfae := level_relCommBasis_tfae hT hTun hED hnu
    exact htfae.2.1.mpr (htfae.2.2.2.2.1.mpr hk)

/-- **Theorem 3 (Explicit multi-matrix Pimsner-Popa basis, central defect operator, and exact
Markov trace criterion).**
Given a multi-matrix commuting-square slice `S : MultiMatrixSlice N (M 0) (M k) tr EDual` of a
finite-index `II_1` subfactor tower with downward tunnel `(Nsub ≤ N ≤ M 0, eSub)` of index `idx`:
1. `S` admits an explicit finite matrix-unit slice basis `nu` of `(M_0' ∩ M_k ≤ N' ∩ M_k)`.
2. Its canonical projection `Pk = ∑ i, star (nu i) * eSub * nu i ∈ Nsub' ∩ M_k` has central defect
   `idx⁻¹ • ∑ i, star (nu i) * nu i = ∑ b, ((∑ a, Lambda a b * w a) / (idx * v b)) • z_b`,
   where `z_b = ∑ beta, eB b beta beta` are the minimal central projections of `N' ∩ M_k`.
3. Under the dual Markov trace `tr (z * eSub) = idx⁻¹ * tr z` on `N' ∩ M_k` (automatic via `EN`),
   `tr Pk = ((idx⁻¹ * ∑ b, n b * ∑ a, Lambda a b * w a : ℝ) : ℂ)`,
   and `HasLevelRelCommBasis N M eSub k` holds if and only if every simple summand `b : Fin S.q`
   saturates the central-defect identity
   `∑ a : Fin S.p, (S.Lambda a b : ℝ) * S.w a = idx * S.v b`. -/
theorem multiMatrix_central_defect_formula {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Nsub N : VonNeumannAlgebra H}
    {M : ℕ → VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ}
    {E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)} {e : ℕ → H →L[ℂ] H}
    {ESub EDual : (H →L[ℂ] H) → (H →L[ℂ] H)} {eSub : H →L[ℂ] H} {idx : ℝ}
    (hT : IsFiniteIndexJonesTower N M tr E e idx)
    (hTun : IsDownwardTunnel Nsub N (M 0) tr ESub eSub idx)
    (hED : ∀ (m : ℕ) (lam : Fin m → H →L[ℂ] H), IsRightPimsnerPopaBasis (M 0) (e 0) lam →
      ∀ y ∈ N.commutant, EDual y = ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin m, star (lam i) * y * lam i)
    {k : ℕ} (S : MultiMatrixSlice N (M 0) (M k) tr EDual) :
    ∃ (r : ℕ) (nu : Fin r → H →L[ℂ] H),
      IsSliceRightBasis N (M k) EDual nu ∧
      (((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin r, star (nu i) * nu i =
        ∑ b : Fin S.q,
          ((((∑ a : Fin S.p, (S.Lambda a b : ℝ) * S.w a) / (idx * S.v b) : ℝ) : ℂ)) •
            (∑ beta : Fin (S.n b), S.eB b beta beta)) ∧
      ((∀ z : H →L[ℂ] H, z ∈ N.commutant → z ∈ M k →
          tr (z * eSub) = ((idx⁻¹ : ℝ) : ℂ) * tr z) →
        tr (∑ i : Fin r, star (nu i) * eSub * nu i) =
          (((idx⁻¹ * ∑ b : Fin S.q, (S.n b : ℝ) *
            ∑ a : Fin S.p, (S.Lambda a b : ℝ) * S.w a : ℝ) : ℂ))) ∧
      (HasLevelRelCommBasis N M eSub k ↔
        ∀ b : Fin S.q, ∑ a : Fin S.p, (S.Lambda a b : ℝ) * S.w a = idx * S.v b) := by
  have hidx_pos : 0 < idx := zero_lt_one.trans_le hT.1
  rcases tunnel_induces_dualBasicConstruction hT hTun with ⟨ED₀, _, hD₀, _, _, _, _, _⟩
  rcases hT.2.2.2.2.2.2.2.2.2 0 with ⟨m0, lam0, hlam0⟩
  have heq : ∀ y ∈ N.commutant, EDual y = ED₀ y := fun y hy => by
    rw [hED m0 lam0 hlam0 y hy, hD₀.2.1 m0 lam0 hlam0 y hy]
  have h0 := hD₀.1.1
  have hED_sm : ∀ c x, x ∈ N.commutant → EDual (c • x) = c • EDual x := fun c x hx => by
    rw [heq _ (N.commutant.smul_mem hx c), heq x hx, h0.2.2.2.2.1 c x hx]
  have hED_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → H →L[ℂ] H),
      (∀ i ∈ s, f i ∈ N.commutant) → EDual (∑ i ∈ s, f i) = ∑ i ∈ s, EDual (f i) :=
    fun s f hf => by
      rw [heq _ (sm_vna _ s f hf), condExp_sum h0 s f hf]
      exact sum_congr rfl fun i hi => (heq _ (hf i hi)).symm
  have hED0 : EDual 0 = 0 := (heq 0 N.commutant.zero_mem).trans (condExp_zero h0)
  let Idx := Σ b : Fin S.q, Σ a : Fin S.p, Fin (S.Lambda a b) × Fin (S.n b)
  let i0 : ∀ a, Fin (S.m a) := fun a => ⟨0, S.hm_pos a⟩
  let nuI : Idx → H →L[ℂ] H := fun ⟨b, a, s, bt⟩ =>
    ((sqrt (S.w a / S.v b) : ℝ) : ℂ) • S.eB b (S.decomp b ⟨a, (i0 a, s)⟩) bt
  have hnuI_m : ∀ t, nuI t ∈ N.commutant ∧ nuI t ∈ M k := fun ⟨b, a, s, bt⟩ =>
    ⟨N.commutant.smul_mem (S.heB_mem _ _ _).1 _, (M k).smul_mem (S.heB_mem _ _ _).2 _⟩
  have hunit : ∀ b₀ bt₀ gm₀,
      ∑ t : Idx, star (nuI t) * EDual (nuI t * S.eB b₀ bt₀ gm₀) = S.eB b₀ bt₀ gm₀ := by
    intro b₀ bt₀ gm₀; obtain ⟨⟨a₀, j₀, s₀⟩, rfl⟩ := (S.decomp b₀).surjective gm₀
    have htm : ∀ t : Idx, star (nuI t) * EDual (nuI t * S.eB b₀ bt₀ (S.decomp b₀ ⟨a₀, (j₀, s₀)⟩)) =
        if t = ⟨b₀, a₀, (s₀, bt₀)⟩ then S.eB b₀ bt₀ (S.decomp b₀ ⟨a₀, (j₀, s₀)⟩) else 0 := by
      rintro ⟨b, a, s, bt⟩
      by_cases hb : b = b₀; swap
      · rw [if_neg fun e => hb (congr_arg Sigma.fst e)]
        simp [nuI, S.heB_mul_diff b b₀ hb, hED0]
      subst hb
      by_cases hbt : bt = bt₀; swap
      · rw [if_neg fun e => hbt (by cases e; rfl)]
        simp [nuI, S.heB_mul_same, hbt, hED0]
      subst hbt
      simp only [nuI, smul_mul_assoc, S.heB_mul_same, ↓reduceIte, hED_sm _ _ (S.heB_mem _ _ _).1]
      by_cases ha : a = a₀; swap
      · rw [if_neg fun e => ha (by cases e; rfl)]
        simp [S.hEDual_eB_ne b a a₀ ha]
      subst ha; rw [S.hEDual_eB b a a (i0 a) j₀ s s₀ rfl]
      by_cases hs : s = s₀; swap
      · rw [if_neg hs, smul_zero, mul_zero, if_neg fun e => hs (by cases e; rfl)]
      subst hs
      have hc : ((sqrt (S.w a / S.v b) : ℝ) : ℂ) *
          ((S.v b / S.w a : ℝ) : ℂ) * ((sqrt (S.w a / S.v b) : ℝ) : ℂ) = 1 := by
        rw [mul_right_comm, ← ofReal_mul, ← ofReal_mul,
          mul_self_sqrt (div_nonneg (S.hw_pos a).le (S.hv_pos b).le),
          div_mul_div_cancel₀ (S.hv_pos b).ne', div_self (S.hw_pos a).ne', ofReal_one]
      simp only [↓reduceIte, star_smul, S.heB_star, star_def, conj_ofReal,
        mul_smul_comm, smul_mul_assoc, smul_smul, S.heA_embed, hc, one_smul]
      rw [mul_sum, usum_single b (fun b' h => by
          rw [mul_sum]; exact sum_eq_zero fun _ _ => S.heB_mul_diff b b' h.symm _ _ _ _),
        mul_sum, usum_single s (fun s' h => by
          rw [S.heB_mul_same, if_neg fun e => h (by
            have := (S.decomp b).injective e
            simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at this
            exact this.2.2.symm)]),
        S.heB_mul_same, if_pos rfl]
    simp_rw [htm]; simp
  let r := Fintype.card Idx
  let eqv : Fin r ≃ Idx := (Fintype.equivFin Idx).symm
  let nu : Fin r → H →L[ℂ] H := fun i => nuI (eqv i)
  have hnu : IsSliceRightBasis N (M k) EDual nu := ⟨fun i => hnuI_m (eqv i), fun x hN hM => by
    rw [eqv.sum_comp fun t => star (nuI t) * EDual (nuI t * x)]
    rcases S.heB_span x hN hM with ⟨c, rfl⟩
    have hp : ∀ t, EDual (nuI t * ∑ b, ∑ al, ∑ bt, c b al bt • S.eB b al bt) =
        ∑ b, ∑ al, ∑ bt, c b al bt • EDual (nuI t * S.eB b al bt) := fun t => by
      have hm := (hnuI_m t).1
      rw [mul_sum (a := nuI t), hED_sum _ _ fun b _ => N.commutant.mul_mem hm (sm_vna _ _ _
        fun al _ => sm_vna _ _ _ fun bt _ => N.commutant.smul_mem (S.heB_mem b al bt).1 _)]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum, hED_sum _ _ fun al _ => N.commutant.mul_mem hm
        (sm_vna _ _ _ fun bt _ => N.commutant.smul_mem (S.heB_mem b al bt).1 _)]
      refine sum_congr rfl fun al _ => ?_
      rw [mul_sum, hED_sum _ _ fun bt _ =>
        N.commutant.mul_mem hm (N.commutant.smul_mem (S.heB_mem b al bt).1 _)]
      exact sum_congr rfl fun bt _ => by
        rw [mul_smul_comm, hED_sm _ _ (N.commutant.mul_mem hm (S.heB_mem b al bt).1)]
    simp_rw [hp, mul_sum, mul_smul_comm]; rw [sum_comm]; symm; refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun al _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun bt _ => by rw [← smul_sum, hunit]⟩
  have hdef : ((idx⁻¹ : ℝ) : ℂ) • ∑ i, star (nu i) * nu i =
      ∑ b, (((∑ a, (S.Lambda a b : ℝ) * S.w a) / (idx * S.v b) : ℝ) : ℂ) •
        ∑ bt, S.eB b bt bt := by
    rw [eqv.sum_comp fun t => star (nuI t) * nuI t, Fintype.sum_sigma, smul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [Fintype.sum_sigma, sum_prod_type, nuI, star_smul, S.heB_star,
      star_def, conj_ofReal, mul_smul_comm, smul_mul_assoc, smul_smul, S.heB_mul_same, ↓reduceIte]
    have ha : ∀ a : Fin S.p, ((sqrt (S.w a / S.v b) : ℝ) : ℂ) *
        ((sqrt (S.w a / S.v b) : ℝ) : ℂ) = ((S.w a / S.v b : ℝ) : ℂ) := fun a => by
      rw [← ofReal_mul, mul_self_sqrt (div_nonneg (S.hw_pos a).le (S.hv_pos b).le)]
    simp_rw [ha, ← smul_sum, sum_const, card_univ, card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← sum_smul, smul_smul]
    refine congr_arg₂ _ ?_ rfl; push_cast
    rw [mul_sum, sum_div]; refine sum_congr rfl fun a _ => ?_
    have := (S.hv_pos b).ne'; have := hidx_pos.ne'; field_simp
  have htrMk := hT.2.2.2.2.1 k
  have htrPk : (∀ z ∈ N.commutant, z ∈ M k → tr (z * eSub) = ((idx⁻¹ : ℝ) : ℂ) * tr z) →
      tr (∑ i, star (nu i) * eSub * nu i) =
        ((idx⁻¹ * ∑ b, (S.n b : ℝ) * ∑ a, (S.Lambda a b : ℝ) * S.w a : ℝ) : ℂ) := fun hmk => by
    have heMk := tower_mono hT (k.zero_le) hTun.2.2.1.2.2.1
    have hsm : ∀ i, star (nu i) * nu i ∈ M k :=
      fun i => (M k).mul_mem (vna_star (hnu.1 i).2) (hnu.1 i).2
    trans tr (((idx⁻¹ : ℝ) : ℂ) • ∑ i, star (nu i) * nu i)
    · rw [tr_sum htrMk _ _ fun i _ =>
          (M k).mul_mem ((M k).mul_mem (vna_star (hnu.1 i).2) heMk) (hnu.1 i).2,
        htrMk.2.2.1 _ _ (sm_vna _ _ _ fun i _ => hsm i),
        tr_sum htrMk _ _ fun i _ => hsm i, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [htrMk.2.2.2.2.2.1 _ ((M k).mul_mem (vna_star (hnu.1 i).2) heMk) _ (hnu.1 i).2,
        ← mul_assoc, hmk _ (N.commutant.mul_mem (hnu.1 i).1 (vna_star (hnu.1 i).1))
          ((M k).mul_mem (hnu.1 i).2 (vna_star (hnu.1 i).2)),
        htrMk.2.2.2.2.2.1 _ (hnu.1 i).2 _ (vna_star (hnu.1 i).2)]
    · rw [hdef, tr_sum htrMk _ _ fun b _ =>
        (M k).smul_mem (sm_vna _ _ _ fun bt _ => (S.heB_mem b bt bt).2) _]
      push_cast; rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
      rw [htrMk.2.2.1 _ _ (sm_vna _ _ _ fun bt _ => (S.heB_mem b bt bt).2),
        tr_sum htrMk _ _ fun bt _ => (S.heB_mem b bt bt).2]
      simp_rw [S.heB_tr, sum_const, card_univ, card_fin, nsmul_eq_mul]
      have := ofReal_ne_zero.mpr (S.hv_pos b).ne'
      have := ofReal_ne_zero.mpr hidx_pos.ne'; field_simp
  have ht := level_relCommBasis_tfae hT hTun hED hnu
  refine ⟨r, nu, hnu, hdef, htrPk, ht.2.1.trans (ht.2.2.1.trans ?_)⟩
  rw [hdef]; refine ⟨fun h1 b => ?_, fun hall => ?_⟩
  · let bt0 : Fin (S.n b) := ⟨0, S.hn_pos b⟩
    have hm := congr_arg (fun z => tr (z * S.eB b bt0 bt0)) h1
    simp only [one_mul, sum_mul, smul_mul_assoc] at hm
    rw [usum_single b (fun b' h => by simp [S.heB_mul_diff b' b h]),
      usum_single bt0 (fun bt h => by simp [S.heB_mul_same, h])] at hm
    simp only [S.heB_mul_same, ↓reduceIte, htrMk.2.2.1 _ _ (S.heB_mem b bt0 bt0).2, S.heB_tr] at hm
    exact (div_eq_one_iff_eq (mul_pos hidx_pos (S.hv_pos b)).ne').mp (ofReal_injective
      (mul_right_cancel₀ (ofReal_ne_zero.mpr (S.hv_pos b).ne') (by simpa using hm)))
  · simp only [fun b => (div_eq_one_iff_eq (mul_pos hidx_pos (S.hv_pos b)).ne').mpr (hall b),
      ofReal_one, one_smul, S.heB_one]
private lemma finsupp_nat_pos_iff {α : Type*} {f : α → ℕ} (hf : (support f).Finite) : 0 < ∑ᶠ a : α,
  f a ↔ ∃ a : α, 0 < f a := by
  rw [finsum_eq_sum f hf]; constructor
  · intro h; rcases exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h) with ⟨a, _, ha⟩
    exact ⟨a, Nat.pos_of_ne_zero ha⟩
  · rintro ⟨a, ha⟩; have hmem : a ∈ hf.toFinset := hf.mem_toFinset.mpr (Nat.ne_of_gt ha)
    exact ha.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) hmem)
private lemma mul_supp_finite {α : Type*} (f g : α → ℕ) (hg : (support g).Finite) : (support (fun a
  => f a * g a)).Finite := hg.subset fun _ ha => right_ne_zero_of_mul ha
private lemma pg_support_finite (G : PrincipalGraphSystem) : ∀ r : ℕ, (support (G.mXEven r)).Finite
  ∧ (support (G.mXOdd r)).Finite ∧ (support (G.mYEven r)).Finite ∧ (support (G.mYOdd r)).Finite :=
  by
  have hstep : ∀ {α β : Type} (m : α → ℕ) (adj : α → β → ℕ) (next : β → ℕ), (support m).Finite → (∀
    a, (support (adj a)).Finite) → (∀ b, (support (fun a => adj a b)).Finite) → (∀ b, next b = ∑ᶠ a,
    m a * adj a b) → (support next).Finite := by
    intro α β m adj next hm hadjR hadjL hnext; refine (hm.biUnion fun a _ => hadjR a).subset ?_
    intro b hb; rw [Function.mem_support, hnext b] at hb
    rcases (finsupp_nat_pos_iff (mul_supp_finite m _ (hadjL b))).mp (Nat.pos_of_ne_zero hb) with
      ⟨a, ha⟩
    exact Set.mem_biUnion (left_ne_zero_of_mul (Nat.ne_of_gt ha))
      (right_ne_zero_of_mul (Nat.ne_of_gt ha))
  intro r; induction r with
  | zero =>
    have hX0 : (support (G.mXEven 0)).Finite := (Set.finite_singleton G.rootN).subset fun a ha => by
        by_contra h
        exact ha (G.hmX0.2 a h)
    have hY0 : (support (G.mYEven 0)).Finite := (Set.finite_singleton G.rootM).subset fun a ha => by
        by_contra h
        exact ha (G.hmY0.2 a h)
    exact ⟨hX0, hstep _ _ _ hX0 G.hfin_gR G.hfin_gL (G.hmX_odd 0),
      hY0, hstep _ _ _ hY0 G.hfin_gpR G.hfin_gpL (G.hmY_odd 0)⟩
  | succ r ih =>
    have hX1 := hstep _ (fun b a => G.gRight a b) _ ih.2.1 G.hfin_gL G.hfin_gR (G.hmX_even r)
    have hY1 := hstep _ (fun b a => G.gpRight a b) _ ih.2.2.2 G.hfin_gpL G.hfin_gpR (G.hmY_even r)
    exact ⟨hX1, hstep _ _ _ hX1 G.hfin_gR G.hfin_gL (G.hmX_odd (r + 1)),
      hY1, hstep _ _ _ hY1 G.hfin_gpR G.hfin_gpL (G.hmY_odd (r + 1))⟩
private lemma pg_dim_sum (G : PrincipalGraphSystem) : ∀ r : ℕ, (∑ᶠ a : G.NN, (G.mXEven r a : ℝ) *
  G.dNN a = (sqrt G.idx) ^ (2 * r)) ∧ (∑ᶠ b : G.NM, (G.mXOdd r b : ℝ) * G.dNM b = (sqrt G.idx) ^ (2
  * r + 1)) := by
  have hpush : ∀ {α β : Type} (m : α → ℕ) (adj : α → β → ℕ) (next : β → ℕ) (dA : α → ℝ) (dB : β → ℝ)
    (hm : (support m).Finite) (hnext_f : (support next).Finite) (hadjR : ∀ a, (support (adj
    a)).Finite) (hadjL : ∀ b, (support (fun a => adj a b)).Finite) (hnext : ∀ b, next b = ∑ᶠ a, m a
    * adj a b) (hpf : ∀ a, ∑ᶠ b, (adj a b : ℝ) * dB b = sqrt G.idx * dA a), ∑ᶠ b, (next b : ℝ) * dB
    b = sqrt G.idx * ∑ᶠ a, (m a : ℝ) * dA a := by
    intro α β m adj next dA dB hm hnext_f hadjR hadjL hnext hpf; let _ := Classical.decEq α
    let _ := Classical.decEq β; let sA : Finset α := hm.toFinset
    let sB : Finset β := hnext_f.toFinset ∪ sA.biUnion fun a => (hadjR a).toFinset
    have h1 : ∑ᶠ b, (next b : ℝ) * dB b = ∑ b ∈ sB, (next b : ℝ) * dB b := by
      refine finsum_eq_sum_of_support_subset _ fun b hb => mem_coe.mpr
        (mem_union_left _ (hnext_f.mem_toFinset.mpr ?_))
      exact fun h0 => hb (by simp [h0])
    have h2 : ∀ b : β, (next b : ℝ) = ∑ a ∈ sA, (m a : ℝ) * (adj a b : ℝ) := by
      intro b; rw [hnext b, finsum_eq_sum_of_support_subset _ (s := sA) fun a ha =>
        mem_coe.mpr (hm.mem_toFinset.mpr (left_ne_zero_of_mul ha))]
      push_cast; rfl
    have h3 : ∀ a ∈ sA, ∑ b ∈ sB, (adj a b : ℝ) * dB b = sqrt G.idx * dA a := by
      intro a ha; rw [← hpf a, finsum_eq_sum_of_support_subset _ (s := sB) fun b hb => mem_coe.mpr
        (mem_union_right _ (mem_biUnion.mpr ⟨a, ha, (hadjR a).mem_toFinset.mpr fun h0 => hb (by simp
        [h0])⟩))]
    have h4 : ∑ᶠ a, (m a : ℝ) * dA a = ∑ a ∈ sA, (m a : ℝ) * dA a := finsum_eq_sum_of_support_subset
      _ fun a ha => mem_coe.mpr (hm.mem_toFinset.mpr fun h0 => ha (by simp [h0]))
    have _ := hadjL; rw [h1, h4]; simp_rw [h2, sum_mul]; rw [sum_comm, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have hpull : ∑ b ∈ sB, (m a : ℝ) * (adj a b : ℝ) * dB b = (m a : ℝ) * ∑ b ∈ sB, (adj a b : ℝ) *
      dB b := by
      rw [mul_sum]; refine sum_congr rfl fun b _ => ?_; ring
    rw [hpull, h3 a ha]; ring
  intro r; induction r with
  | zero =>
    have hev : ∑ᶠ a : G.NN, (G.mXEven 0 a : ℝ) * G.dNN a = 1 := by
      rw [finsum_eq_single _ G.rootN fun a ha => by simp [G.hmX0.2 a ha]]
      simp [G.hmX0.1, G.hd_root.1]
    refine ⟨by simpa using hev, ?_⟩
    have sf := pg_support_finite G 0
    rw [hpush _ _ _ _ _ sf.1 sf.2.1 G.hfin_gR G.hfin_gL (G.hmX_odd 0) G.hpf_gR, hev]
    simp
  | succ r ih =>
    have sf0 := pg_support_finite G r; have sf1 := pg_support_finite G (r + 1)
    have hev : ∑ᶠ a : G.NN, (G.mXEven (r + 1) a : ℝ) * G.dNN a = (sqrt G.idx) ^ (2 * (r + 1)) := by
      rw [hpush _ (fun b a => G.gRight a b) _ _ _ sf0.2.1 sf1.1 G.hfin_gL G.hfin_gR
        (G.hmX_even r) G.hpf_gL, ih.2]
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, pow_succ', pow_succ', pow_succ']
    refine ⟨hev, ?_⟩
    rw [hpush _ _ _ _ _ sf1.1 sf1.2.1 G.hfin_gR G.hfin_gL (G.hmX_odd (r + 1)) G.hpf_gR, hev]
    rw [pow_succ']
private lemma fsum_sub {α : Type*} [AddCommMonoid α] {ι : Type*} (f : ι → α) (s : Finset ι) (h : ∀
  i, f i ≠ 0 → i ∈ s) : ∑ᶠ i, f i = ∑ i ∈ s, f i := finsum_eq_sum_of_support_subset f fun i hi =>
  mem_coe.mpr (h i hi)
private lemma pg_step {α β : Type} {m1 m0 : α → ℕ} {n1 n0 : β → ℕ} {adj : α → β → ℕ} (hf : ∀ b,
  (support fun a => adj a b).Finite) (hn1 : ∀ b, n1 b = ∑ᶠ a, m1 a * adj a b) (hn0 : ∀ b, n0 b = ∑ᶠ
  a, m0 a * adj a b) (h : ∀ a, 0 < m1 a → 0 < m0 a) : ∀ b, 0 < n1 b → 0 < n0 b := fun b hb => by
  rw [hn1 b, finsupp_nat_pos_iff (mul_supp_finite _ _ (hf b))] at hb; rcases hb with ⟨a, ha⟩
  rw [hn0 b, finsupp_nat_pos_iff (mul_supp_finite _ _ (hf b))]
  exact ⟨a, Nat.mul_pos (h a (Nat.pos_of_ne_zero (left_ne_zero_of_mul ha.ne')))
    (Nat.pos_of_ne_zero (right_ne_zero_of_mul ha.ne'))⟩
private lemma pg_levelTrace_le_one_and_eq_iff (G : PrincipalGraphSystem) (k : ℕ) : (0 <
  G.levelProjectionTrace k ∧ G.levelProjectionTrace k ≤ 1) ∧ (G.levelProjectionTrace k = 1 ↔
  G.HasDualDepthLe (k + 1)) := by
  have hidx_pos : 0 < G.idx := zero_lt_one.trans_le G.hidx
  have hsidx_pos : 0 < sqrt G.idx := Real.sqrt_pos.mpr hidx_pos
  have heo : ∀ r, (∀ a, 0 < G.mYEven (r + 1) a → 0 < G.mYEven r a) → ∀ b, 0 < G.mYOdd (r + 1) b → 0
    < G.mYOdd r b := fun r => pg_step G.hfin_gpL (G.hmY_odd (r + 1)) (G.hmY_odd r)
  have hoe : ∀ r, (∀ b, 0 < G.mYOdd (r + 1) b → 0 < G.mYOdd r b) → ∀ a, 0 < G.mYEven (r + 2) a → 0 <
    G.mYEven (r + 1) a := fun r => pg_step (adj := fun b a => G.gpRight a b) G.hfin_gpR (G.hmY_even
    (r + 1)) (G.hmY_even r)
  have hdev : ∀ r, G.HasDualDepthLe (2 * r + 1) ↔ ∀ a, 0 < G.mYEven (r + 1) a → 0 < G.mYEven r a :=
    fun r => by
    refine ⟨fun h => h.2.1 r le_rfl, fun h0 => ?_⟩
    have hall : ∀ t a, 0 < G.mYEven (r + t + 1) a → 0 < G.mYEven (r + t) a := fun t => by
      induction t with
      | zero => simpa using h0
      | succ t ih => simpa [Nat.add_assoc] using hoe (r + t) (heo (r + t) ih)
    exact ⟨by omega, fun r' hr' => by
        simpa [Nat.add_sub_of_le (by omega : r ≤ r')] using hall (r' - r),
      fun r' hr' => by simpa [Nat.add_sub_of_le (by omega : r ≤ r')] using heo _ (hall (r' - r))⟩
  have hdod : ∀ r, G.HasDualDepthLe (2 * r + 2) ↔ ∀ b, 0 < G.mYOdd (r + 1) b → 0 < G.mYOdd r b :=
    fun r => by
    refine ⟨fun h => h.2.2 r le_rfl, fun h0 => ?_⟩
    have hall : ∀ t b, 0 < G.mYOdd (r + t + 1) b → 0 < G.mYOdd (r + t) b := fun t => by
      induction t with
      | zero => simpa using h0
      | succ t ih => simpa [Nat.add_assoc] using heo (r + t + 1) (hoe (r + t) ih)
    refine ⟨by omega, fun r' hr' => ?_,
      fun r' hr' => by simpa [Nat.add_sub_of_le (by omega : r ≤ r')] using hall (r' - r)⟩
    have := hoe (r + (r' - r - 1)) (hall (r' - r - 1))
    rwa [show r + (r' - r - 1) + 1 = r' by omega,
      show r + (r' - r - 1) + 2 = r' + 1 by omega] at this
  have hcore : ∀ {A B : Type} (mA : A → ℕ) (mB : B → ℕ) (mA1 : A → ℕ) (L : A → B → ℕ) (dA : A → ℝ)
    (dB : B → ℝ) (s : ℕ), (∀ a, 0 < dA a) → (∀ b, 0 < dB b) → (support mB).Finite → (∀ b, (support
    fun a => L a b).Finite) → (∀ b, mB b = ∑ᶠ a, mA a * L a b) → (∀ a, mA1 a = ∑ᶠ b, mB b * L a b) →
    (∀ b, ∑ᶠ a, (L a b : ℝ) * dA a = sqrt G.idx * dB b) → (∑ᶠ b, (mB b : ℝ) * dB b = (sqrt G.idx) ^
    (s + 1)) →
    let val := G.idx⁻¹ * ∑ᶠ b, (mB b : ℝ) * ∑ᶠ a, ((min (mA a) 1 : ℕ) : ℝ) * ((L a b : ℝ)
    * (dA a / (sqrt G.idx) ^ s))
    (0 < val ∧ val ≤ 1) ∧ (val = 1 ↔ ∀ a, 0 < mA1 a → 0 < mA a) := by
    intro A B mA mB mA1 L dA dB s hdA _ hfmB hfL hassoc hdual hpf hdimB val
    let _ := Classical.decEq A; let _ := Classical.decEq B
    have hp : 0 < (sqrt G.idx) ^ s := pow_pos hsidx_pos s
    let g : A → B → ℝ := fun a b => (L a b : ℝ) * (dA a / (sqrt G.idx) ^ s)
    let fP : B → ℝ := fun b => ∑ a ∈ (hfL b).toFinset, ((min (mA a) 1 : ℕ) : ℝ) * g a b
    let fF : B → ℝ := fun b => sqrt G.idx * dB b / (sqrt G.idx) ^ s
    have hgn : ∀ a b, 0 ≤ g a b := fun a b => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hdA a).le
      hp.le)
    have htl : ∀ a b, ((min (mA a) 1 : ℕ) : ℝ) * g a b ≤ g a b := fun a b =>
      mul_le_of_le_one_left (hgn a b) (by exact_mod_cast Nat.min_le_right (mA a) 1)
    have hfPe : ∀ b, (∑ᶠ a, ((min (mA a) 1 : ℕ) : ℝ) * g a b) = fP b := fun b =>
      fsum_sub _ _ fun a ha => (hfL b).mem_toFinset.mpr fun h0 => ha (by simp [g, h0])
    have hfFe : ∀ b, fF b = ∑ a ∈ (hfL b).toFinset, g a b := fun b => by
      dsimp only [fF, g]; simp_rw [← mul_div_assoc]; rw [← sum_div, ← fsum_sub _ _ fun a ha => (hfL
        b).mem_toFinset.mpr fun h0 => ha (by dsimp only at h0; rw [h0, Nat.cast_zero, zero_mul]),
        hpf b]
    have hple : ∀ b, 0 ≤ fP b ∧ fP b ≤ fF b ∧ (fP b = fF b ↔ ∀ a, 0 < L a b → 0 < mA a) := fun b =>
      by
      refine ⟨sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (hgn a b),
        (hfFe b).symm ▸ sum_le_sum fun a _ => htl a b, ?_⟩
      rw [hfFe b, eq_comm, ← sub_eq_zero, ← sum_sub_distrib,
        sum_eq_zero_iff_of_nonneg fun a _ => sub_nonneg.mpr (htl a b)]
      refine ⟨fun h a hL => Nat.pos_of_ne_zero fun hm => ?_, fun h a _ => ?_⟩
      · have h0 := h a ((hfL b).mem_toFinset.mpr hL.ne')
        simp only [hm, Nat.zero_min, Nat.cast_zero, zero_mul, sub_zero] at h0
        linarith [mul_pos (Nat.cast_pos.mpr hL) (div_pos (hdA a) hp)]
      · by_cases hL : L a b = 0
        · simp [g, hL]
        · simp [Nat.min_eq_right (h a (Nat.pos_of_ne_zero hL))]
    let sB := hfmB.toFinset
    have hve : val = G.idx⁻¹ * ∑ b ∈ sB, (mB b : ℝ) * fP b := congr_arg (G.idx⁻¹ * ·) (by
      dsimp only [g] at hfPe; simp_rw [hfPe]
      exact fsum_sub _ _ fun b hb => hfmB.mem_toFinset.mpr fun h0 => hb (by rw [h0]; simp))
    have hsb : ∑ b ∈ sB, (mB b : ℝ) * dB b = (sqrt G.idx) ^ (s + 1) := by
      rw [← hdimB, fsum_sub _ _ fun b hb => hfmB.mem_toFinset.mpr fun h0 => hb (by rw [h0]; simp)]
    have h1e : (1 : ℝ) = G.idx⁻¹ * ∑ b ∈ sB, (mB b : ℝ) * fF b := by
      rw [show ∑ b ∈ sB, (mB b : ℝ) * fF b = sqrt G.idx * (∑ b ∈ sB, (mB b : ℝ) * dB b) / (sqrt
        G.idx) ^ s by
        simp only [fF, mul_sum, sum_div]; exact sum_congr rfl fun _ _ => by ring,
        hsb, pow_succ, mul_comm ((sqrt G.idx) ^ s), ← mul_assoc,
        mul_self_sqrt hidx_pos.le, mul_div_cancel_right₀ _ hp.ne', inv_mul_cancel₀ hidx_pos.ne']
    have hvpos : 0 < val := by
      rcases exists_ne_zero_of_sum_ne_zero (hsb.symm ▸ (pow_pos hsidx_pos _).ne') with
        ⟨b₀, hb₀, hne⟩
      have hmb : 0 < mB b₀ := Nat.pos_of_ne_zero fun h0 => hne (by simp [h0])
      rcases (finsupp_nat_pos_iff (mul_supp_finite _ _ (hfL b₀))).mp (hassoc b₀ ▸ hmb) with ⟨a₀,
          ha₀⟩
      have hL : 0 < L a₀ b₀ := Nat.pos_of_ne_zero (right_ne_zero_of_mul ha₀.ne')
      have hfp : 0 < fP b₀ := lt_of_lt_of_le (by
        rw [Nat.min_eq_right (Nat.pos_of_ne_zero (left_ne_zero_of_mul ha₀.ne'))]
        simpa [g] using mul_pos (Nat.cast_pos.mpr hL) (div_pos (hdA a₀) hp))
        (single_le_sum (fun a _ => mul_nonneg (Nat.cast_nonneg _) (hgn a b₀)) ((hfL
        b₀).mem_toFinset.mpr hL.ne'))
      rw [hve]; exact mul_pos (inv_pos.mpr hidx_pos) (lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hmb)
        hfp) (single_le_sum (fun b _ => mul_nonneg (Nat.cast_nonneg _) (hple b).1) hb₀))
    have hvle : val ≤ 1 := by
      rw [hve, h1e]; exact mul_le_mul_of_nonneg_left (sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (hple b).2.1 (Nat.cast_nonneg _)) (inv_nonneg.mpr hidx_pos.le)
    refine ⟨⟨hvpos, hvle⟩, ?_⟩
    have heq : val = 1 ↔ ∀ b ∈ sB, fP b = fF b := by
      rw [hve, h1e]; refine ⟨fun h b hb => ?_, fun h => congr_arg _
        (sum_congr rfl fun b hb => by rw [h b hb])⟩
      have hs : ∑ b' ∈ sB, (mB b' : ℝ) * (fF b' - fP b') = 0 := by
        simp_rw [mul_sub, sum_sub_distrib, sub_eq_zero]
        exact (mul_left_cancel₀ (inv_ne_zero hidx_pos.ne') h).symm
      have h0 := (sum_eq_zero_iff_of_nonneg fun b' _ => mul_nonneg (Nat.cast_nonneg _)
        (sub_nonneg.mpr (hple b').2.1)).mp hs b hb
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
        (Nat.cast_ne_zero.mpr (hfmB.mem_toFinset.mp hb)))).symm
    have hfs : ∀ a, (support fun b => mB b * L a b).Finite :=
      fun _ => hfmB.subset fun _ h => left_ne_zero_of_mul h
    rw [heq]; refine ⟨fun h a ha => ?_, fun h b hb => (hple b).2.2.mpr fun a hL => h a ?_⟩
    · rcases (finsupp_nat_pos_iff (hfs a)).mp (hdual a ▸ ha) with ⟨b, hb⟩
      exact ((hple b).2.2.mp (h b (hfmB.mem_toFinset.mpr (left_ne_zero_of_mul hb.ne')))) a
        (Nat.pos_of_ne_zero (right_ne_zero_of_mul hb.ne'))
    · rw [hdual a, finsupp_nat_pos_iff (hfs a)]
      exact ⟨b, Nat.mul_pos (Nat.pos_of_ne_zero (hfmB.mem_toFinset.mp hb)) hL⟩
  set r := k / 2; by_cases hk : k % 2 = 0
  · rw [show G.levelProjectionTrace k = _ from if_pos hk, show k + 1 = 2 * r + 1 by omega, hdev r]
    exact hcore _ _ _ _ _ _ (2 * r) G.hd_pos.2.2.2 G.hd_pos.2.1 (pg_support_finite G r).2.1
      G.hfin_leL (G.hassoc_even r) (G.hdual_even r) G.hpf_leL (pg_dim_sum G r).2
  · rw [show G.levelProjectionTrace k = _ from if_neg hk, show k + 1 = 2 * r + 2 by omega, hdod r]
    exact hcore _ _ _ _ _ _ (2 * r + 1) G.hd_pos.2.2.1 G.hd_pos.1 (pg_support_finite G (r + 1)).1
      G.hfin_loL (G.hassoc_odd r) (G.hdual_odd r) G.hpf_loL
      (by simpa [show 2 * (r + 1) = (2 * r + 1) + 1 by omega] using (pg_dim_sum G (r + 1)).1)

/-- **Theorem 4 (Finite-depth equivalence, affirmative resolution of Palcoux's bonus question, and
exact minimum-level trichotomy `k_min = d' - 1 ∈ {d - 2, d - 1, d}`).**
For every standard subfactor principal-graph system `G : PrincipalGraphSystem`:
1. `0 < G.levelProjectionTrace k ≤ 1` and `G.levelProjectionTrace k = 1 ↔ G.HasDualDepthLe (k + 1)`
   for every `k : ℕ`.
2. **Main Question iff Finite Depth**: `(∃ k, G.levelProjectionTrace k = 1)` iff `G` has finite
   dual depth `(∃ d', G.HasDualDepthLe d')`, iff `G` has finite principal depth
   `(∃ d, G.HasPrincipalDepthLe d)`.
3. **Exact Minimum Level, Trichotomy, and Bonus Question**: Whenever `G` has finite principal depth
   `d` (`G.IsPrincipalDepth d`) and dual depth `d'` (`G.IsDualDepth d'`), one has:
   - `G.levelProjectionTrace k = 1 ↔ d' - 1 ≤ k` (so `k_min = d' - 1`);
   - `(d + 1) / 2 = (d' + 1) / 2` and `d' + 1 = d ∨ d' = d ∨ d' = d + 1`;
   - exact trichotomy `(d' - 1) + 2 = d ∨ (d' - 1) + 1 = d ∨ d' - 1 = d`;
   - in particular `d' - 1 ≤ d` and `G.levelProjectionTrace d = 1` always (resolving Palcoux's
     bonus question affirmatively), and whenever `Even d`, `d' - 1 ≤ d - 1` and
     `G.levelProjectionTrace (d - 1) = 1`. -/
theorem principalGraph_finiteDepth_iff_and_trichotomy (G : PrincipalGraphSystem) :
    (∀ k : ℕ, 0 < G.levelProjectionTrace k ∧ G.levelProjectionTrace k ≤ 1 ∧
      (G.levelProjectionTrace k = 1 ↔ G.HasDualDepthLe (k + 1))) ∧
    (((∃ k : ℕ, G.levelProjectionTrace k = 1) ↔ ∃ dp : ℕ, G.HasDualDepthLe dp) ∧
      ((∃ k : ℕ, G.levelProjectionTrace k = 1) ↔ ∃ d : ℕ, G.HasPrincipalDepthLe d)) ∧
    (∀ d : ℕ, (∃ d₀ : ℕ, G.HasPrincipalDepthLe d₀) →
      (∃ d₁ dp₁ : ℕ, G.IsPrincipalDepth d₁ ∧ G.IsDualDepth dp₁) ∧
      ∀ dp : ℕ, G.IsPrincipalDepth d → G.IsDualDepth dp →
        (∀ k : ℕ, G.levelProjectionTrace k = 1 ↔ dp - 1 ≤ k) ∧
        (d + 1) / 2 = (dp + 1) / 2 ∧
        (dp + 1 = d ∨ dp = d ∨ dp = d + 1) ∧
        ((dp - 1) + 2 = d ∨ (dp - 1) + 1 = d ∨ dp - 1 = d) ∧
        dp - 1 ≤ d ∧
        G.levelProjectionTrace d = 1 ∧
        (Even d → dp - 1 ≤ d - 1 ∧ G.levelProjectionTrace (d - 1) = 1)) := by
  have hbasic := pg_levelTrace_le_one_and_eq_iff G
  have hP_mono : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → G.HasPrincipalDepthLe d₁ → G.HasPrincipalDepthLe d₂ :=
    fun hle h => ⟨h.1.trans hle, fun r hr => h.2.1 r (hle.trans hr),
      fun r hr => h.2.2 r (hle.trans hr)⟩
  have hD_mono : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → G.HasDualDepthLe d₁ → G.HasDualDepthLe d₂ :=
    fun hle h => ⟨h.1.trans hle, fun r hr => h.2.1 r (hle.trans hr),
      fun r hr => h.2.2 r (hle.trans hr)⟩
  have heven_iff : ∀ r : ℕ, G.HasPrincipalDepthLe (2 * r + 2) ↔ G.HasDualDepthLe (2 * r + 2) := by
    intro r
    have hX_od_to_ev : ∀ t : ℕ, (∀ b : G.NM, 0 < G.mXOdd (t + 1) b → 0 < G.mXOdd t b) →
        (∀ a : G.NN, 0 < G.mXEven (t + 2) a → 0 < G.mXEven (t + 1) a) := by
      intro t h a ha
      rw [G.hmX_even (t + 1) a, finsupp_nat_pos_iff (mul_supp_finite _ _ (G.hfin_gR a))] at ha
      rcases ha with ⟨b, hb⟩
      rw [G.hmX_even t a, finsupp_nat_pos_iff (mul_supp_finite _ _ (G.hfin_gR a))]
      exact ⟨b, Nat.mul_pos (h b (Nat.pos_of_ne_zero (left_ne_zero_of_mul (Nat.ne_of_gt hb))))
        (Nat.pos_of_ne_zero (right_ne_zero_of_mul (Nat.ne_of_gt hb)))⟩
    have hX_ev_to_od : ∀ t : ℕ, (∀ a : G.NN, 0 < G.mXEven (t + 1) a → 0 < G.mXEven t a) →
        (∀ b : G.NM, 0 < G.mXOdd (t + 1) b → 0 < G.mXOdd t b) := by
      intro t h b hb
      rw [G.hmX_odd (t + 1) b, finsupp_nat_pos_iff (mul_supp_finite _ _ (G.hfin_gL b))] at hb
      rcases hb with ⟨a, ha⟩
      rw [G.hmX_odd t b, finsupp_nat_pos_iff (mul_supp_finite _ _ (G.hfin_gL b))]
      exact ⟨a, Nat.mul_pos (h a (Nat.pos_of_ne_zero (left_ne_zero_of_mul (Nat.ne_of_gt ha))))
        (Nat.pos_of_ne_zero (right_ne_zero_of_mul (Nat.ne_of_gt ha)))⟩
    constructor
    · intro hP
      refine ⟨by omega, fun r' hr' a ha => ?_, fun r' hr' b hb => ?_⟩
      · rw [G.hmY_even r' a, finsupp_nat_pos_iff (mul_supp_finite _ _ (G.hfin_gpR a))] at ha
        rcases ha with ⟨b, hb⟩
        obtain ⟨b₀, rfl⟩ := G.contra.surjective b
        have hb1 : 0 < G.mXOdd r' b₀ := by
          rw [← G.hcontra r' b₀]; exact Nat.pos_of_ne_zero (left_ne_zero_of_mul (Nat.ne_of_gt hb))
        have hb0 : 0 < G.mXOdd (r' - 1) b₀ := by
          have := hP.2.2 (r' - 1) (by omega) b₀
          exact this (by rwa [show r' - 1 + 1 = r' by omega])
        have hprev : 0 < G.mYEven (r' - 1 + 1) a := by
          rw [G.hmY_even (r' - 1) a, finsupp_nat_pos_iff (mul_supp_finite _ _ (G.hfin_gpR a))]
          refine ⟨G.contra b₀, Nat.mul_pos ?_
            (Nat.pos_of_ne_zero (right_ne_zero_of_mul (Nat.ne_of_gt hb)))⟩
          rwa [G.hcontra]
        rwa [show r' - 1 + 1 = r' by omega] at hprev
      · obtain ⟨b₀, rfl⟩ := G.contra.surjective b
        rw [G.hcontra (r' + 1) b₀] at hb; rw [G.hcontra r' b₀]; exact hP.2.2 r' hr' b₀ hb
    · intro hD
      have hall : ∀ t : ℕ, ∀ b : G.NM, 0 < G.mXOdd (r + t + 1) b → 0 < G.mXOdd (r + t) b := by
        intro t b hb
        have h1 : 0 < G.mYOdd (r + t + 1) (G.contra b) := by rwa [G.hcontra]
        have h2 := hD.2.2 (r + t) (by omega) (G.contra b) h1
        rwa [G.hcontra] at h2
      refine ⟨by omega, fun r' hr' => ?_, fun r' hr' => ?_⟩
      · have := hX_od_to_ev (r + (r' - r - 1)) (hall (r' - r - 1))
        rwa [show r + (r' - r - 1) + 1 = r' by omega,
          show r + (r' - r - 1) + 2 = r' + 1 by omega] at this
      · have := hall (r' - r)
        rwa [show r + (r' - r) = r' by omega] at this
  have hiff_dual : (∃ k : ℕ, G.levelProjectionTrace k = 1) ↔ ∃ dp : ℕ, G.HasDualDepthLe dp := by
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k + 1, (hbasic k).2.mp hk⟩
    · rintro ⟨dp, hdp⟩
      refine ⟨dp - 1, (hbasic (dp - 1)).2.mpr ?_⟩
      rwa [Nat.sub_add_cancel hdp.1]
  have hPD : (∃ d : ℕ, G.HasPrincipalDepthLe d) ↔ ∃ dp : ℕ, G.HasDualDepthLe dp := by
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨2 * d + 2, (heven_iff d).mp (hP_mono (by omega) hd)⟩
    · rintro ⟨dp, hdp⟩
      exact ⟨2 * dp + 2, (heven_iff dp).mpr (hD_mono (by omega) hdp)⟩
  refine ⟨fun k => ⟨(hbasic k).1.1, (hbasic k).1.2, (hbasic k).2⟩,
    ⟨hiff_dual, hiff_dual.trans hPD.symm⟩, ?_⟩
  intro d hexP
  let _ := Classical.decPred G.HasPrincipalDepthLe
  let _ := Classical.decPred G.HasDualDepthLe
  have hexD : ∃ dp₀ : ℕ, G.HasDualDepthLe dp₀ := hPD.mp hexP
  have hmin : (∃ d₁ dp₁ : ℕ, G.IsPrincipalDepth d₁ ∧ G.IsDualDepth dp₁) :=
    ⟨Nat.find hexP, Nat.find hexD, ⟨Nat.find_spec hexP, fun _ h => Nat.find_min' hexP h⟩,
      ⟨Nat.find_spec hexD, fun _ h => Nat.find_min' hexD h⟩⟩
  refine ⟨hmin, fun dp hd hdp => ?_⟩
  have := hd.1.1; have := hdp.1.1
  have hk_iff : ∀ k, G.levelProjectionTrace k = 1 ↔ dp - 1 ≤ k := fun k => (hbasic k).2.trans
    ⟨fun h => by have := hdp.2 (k + 1) h; omega, fun h => hD_mono (by omega) hdp.1⟩
  let r := (d - 1) / 2
  have := hdp.2 (2 * r + 2) ((heven_iff r).mp (hP_mono (by omega) hd.1))
  have : 2 * r + 1 ≤ dp := by
    by_cases hr0 : r = 0; · omega
    by_contra hlt
    have := hd.2 (2 * (r - 1) + 2) ((heven_iff (r - 1)).mpr (hD_mono (by omega) hdp.1)); omega
  refine ⟨hk_iff, by omega, by omega, by omega, by omega, (hk_iff d).mpr (by omega), ?_⟩
  rintro ⟨m, rfl⟩
  have hle_ev : dp - 1 ≤ m + m - 1 := by omega
  exact ⟨hle_ev, (hk_iff (m + m - 1)).mpr hle_ev⟩

end GeneralTheory

/-! ## Part II: GNS infrastructure and dihedral `II_1` subfactor towers -/

section GNSInfrastructure
open Complex (star_def)
open Finset hiding sum_apply card_fin
open ContinuousLinearMap (star_eq_adjoint adjoint_inner_right adjoint_inner_left)
open Fintype (sum_prod_type sum_sum_type sum_bool card_fin)
open Real (sqrt mul_self_sqrt)
open Finsupp (update update_apply)
open Equiv (prodCongr sumCongr mulLeft addRight)
open Function (support Injective)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private abbrev FGrp (α : Type) : Type := FreeGroup α
private def fgen {α : Type} : α → FGrp α := FreeGroup.of
private def fmap {α : Type} (σ : Equiv.Perm α) : FGrp α →* FGrp α := FreeGroup.map σ
private def fmapEquiv {α : Type} (σ : Equiv.Perm α) : Equiv.Perm (FGrp α) :=
  (FreeGroup.freeGroupCongr σ).toEquiv
private def fchi {α : Type} (c : α → Bool) : FGrp α →* ℂ :=
  (Units.coeHom ℂ).comp (FreeGroup.lift fun a => if c a then (-1 : ℂˣ) else 1)
private lemma fchi_pm {α : Type} (c : α → Bool) (w : FGrp α) : fchi c w = 1 ∨ fchi c w = -1 := by
  have h1 : ∀ u : ℂˣ, u = 1 ∨ u = -1 → ∀ v : ℂˣ, v = 1 ∨ v = -1 →
      u * v = 1 ∨ u * v = -1 := by rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp
  set g := FreeGroup.lift fun a : α => if c a then (-1 : ℂˣ) else 1
  have hu : g w = 1 ∨ g w = -1 := by
    let _ := Classical.decEq α; rw [← FreeGroup.mk_toWord (x := w), FreeGroup.lift_mk]
    induction w.toWord with
    | nil => left; rfl
    | cons p l ih =>
      simp only [List.map_cons, List.prod_cons]; refine h1 _ ?_ _ ih
      cases p.2 <;> cases c p.1 <;> simp
  rcases hu with h | h <;> [left; right] <;> simp [fchi, g, h]
private lemma fchi_mul_self {α : Type} (c : α → Bool) (w : FGrp α) : fchi c w * fchi c w = 1 := by
  rcases fchi_pm c w with h | h <;> simp [h]
private lemma fchi_star {α : Type} (c : α → Bool) (w : FGrp α) : star (fchi c w) = fchi c w := by
  rcases fchi_pm c w with h | h <;> simp [h]
private lemma fchi_norm {α : Type} (c : α → Bool) (w : FGrp α) : ‖fchi c w‖ = 1 := by
  rcases fchi_pm c w with h | h <;> simp [h]
private lemma fchi_fmap {α : Type} (c : α → Bool) (σ : Equiv.Perm α) (hc : ∀ a, c (σ a) = c a) (w :
  FGrp α) : fchi c (fmap σ w) = fchi c w := by
  have he : (FreeGroup.lift fun a => if c a then (-1 : ℂˣ) else 1).comp (FreeGroup.map σ) =
    FreeGroup.lift fun a => if c a then (-1 : ℂˣ) else 1 :=
    FreeGroup.ext_hom _ _ fun a => by simp [FreeGroup.map.of, hc]
  exact congr_arg (Units.val : ℂˣ → ℂ) (DFunLike.congr_fun he w)
private abbrev OrbAlpha (G : Type) : Type := Option (ℕ × G)
private def orbPerm {G : Type} [Group G] (g : G) : Equiv.Perm (OrbAlpha G) where
  toFun := Option.map fun p => (p.1, g * p.2)
  invFun := Option.map fun p => (p.1, g⁻¹ * p.2)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
private def orbAct {G : Type} [Group G] (g : G) : FGrp (OrbAlpha G) →* FGrp (OrbAlpha G) :=
  fmap (orbPerm g)
private lemma orbAct_one {G : Type} [Group G] (w : FGrp (OrbAlpha G)) : orbAct 1 w = w := by
  have : orbAct (1 : G) = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun x => by cases x <;> simp [orbAct, fmap, orbPerm, FreeGroup.map.of]
  exact DFunLike.congr_fun this w
private lemma orbAct_mul {G : Type} [Group G] (g₁ g₂ : G) (w : FGrp (OrbAlpha G)) : orbAct (g₁ * g₂)
  w = orbAct g₁ (orbAct g₂ w) := by
  have : orbAct (g₁ * g₂) = (orbAct g₁).comp (orbAct g₂) := FreeGroup.ext_hom _ _ fun x => by
    cases x <;> simp [orbAct, fmap, orbPerm, FreeGroup.map.of, mul_assoc]
  exact DFunLike.congr_fun this w
private def orbGen {G : Type} (n : ℕ) (g : G) : FGrp (OrbAlpha G) := FreeGroup.of (some (n, g))
private lemma orbAct_orbGen {G : Type} [Group G] (g h : G) (n : ℕ) : orbAct g (orbGen n h) = orbGen
  n (g * h) := FreeGroup.map.of
private lemma orbGen_inj {G : Type} {n₁ n₂ : ℕ} {g₁ g₂ : G} (h : orbGen n₁ g₁ = orbGen n₂ g₂) : (n₁,
  g₁) = (n₂, g₂) := Option.some.inj (FreeGroup.of_injective h)
private lemma fg_red_app {α : Type} [DecidableEq α] : ∀ {l r : List (α × Bool)}, FreeGroup.reduce l
  = l → FreeGroup.reduce r = r → (∀ a ∈ l, ∀ b ∈ r, a.1 ≠ b.1) → FreeGroup.reduce (l ++ r) = l ++ r
  | [], _, _, hr, _ => hr
  | [x], [], _, _, _ => rfl
  | [x], b :: t, _, hr, hd => by
    simp only [List.singleton_append, FreeGroup.reduce.cons, hr]
    exact if_neg fun h => hd x (by simp) b (by simp) h.1
  | x :: y :: l, r, hl, hr, hd => by
    have hyl : FreeGroup.reduce (y :: l) = y :: l := by
      have h0 := hl; rw [FreeGroup.reduce.cons] at h0
      rcases e : FreeGroup.reduce (y :: l) with _ | ⟨u, v⟩
      · simp [e] at h0
      · simp only [e] at h0; split_ifs at h0
        · have := congr_arg List.length h0
          have hle := (FreeGroup.reduce.red (L := y :: l)).sublist.length_le
          rw [e] at hle; simp at this hle; omega
        · exact (List.cons.inj h0).2
    have hxy : ¬(x.1 = y.1 ∧ x.2 = !y.2) := fun h => by
      rw [FreeGroup.reduce.cons, hyl] at hl; dsimp only at hl
      rw [if_pos h] at hl; have := congr_arg List.length hl; simp at this; omega
    have ih := fg_red_app hyl hr fun a ha => hd a (List.mem_cons_of_mem _ ha)
    rw [List.cons_append, FreeGroup.reduce.cons,
      show FreeGroup.reduce ((y :: l) ++ r) = y :: (l ++ r) from ih]; exact if_neg hxy
private lemma orb_fresh_inj {G : Type} [Group G] {w : FGrp (OrbAlpha G)} (hw : w ≠ 1) : ∃ N : ℕ, (∀
  g₁ g₂ : G, Injective fun k => (orbGen (N + k) g₁)⁻¹ * w * orbGen (N + k) g₂) ∧ (∀ g₁ g₂ : G, g₁ ≠
  g₂ → Injective fun k => w * orbGen (N + k) g₁ * (orbGen (N + k) g₂)⁻¹) := by
  let _ := Classical.decEq G
  let bd : OrbAlpha G × Bool → ℕ := fun p => match p.1 with | some (n, _) => n + 1 | none => 0
  have hfl : ∀ {x : ℕ} {l : List ℕ}, x ∈ l → x ≤ l.foldr max 0 := by
    intro x l hx; induction l with
    | nil => cases hx
    | cons a t ih =>
      rcases List.mem_cons.mp hx with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  let N := (w.toWord.map bd).foldr max 0
  have hlt : ∀ p ∈ w.toWord, bd p ≤ N := fun p hp => hfl (List.mem_map_of_mem hp)
  have hne : ∀ k g p, p ∈ w.toWord → p.1 ≠ some (N + k, g) := fun k g p hp he => by
    have := hlt p hp; simp only [bd, he] at this; omega
  have hwn : w.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hw
  refine ⟨N, fun g₁ g₂ k₁ k₂ he => ?_, fun g₁ g₂ hg k₁ k₂ he => ?_⟩
  · have hgl : ∀ k, (((orbGen (N + k) g₁)⁻¹ * w * orbGen (N + k) g₂).toWord).getLast? = some (some
      (N + k, g₂), true) := fun k => by
      have h1 : (w * orbGen (N + k) g₂).toWord = w.toWord ++ [(some (N + k, g₂), true)] := by
        rw [FreeGroup.toWord_mul, orbGen, FreeGroup.toWord_of]
        exact fg_red_app (FreeGroup.reduce_toWord w) rfl fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact hne k g₂ a ha
      rcases hw0 : w.toWord with _ | ⟨hd, tl⟩
      · exact (hwn hw0).elim
      · have hhd : (some (N + k, g₁), false).1 ≠ hd.1 :=
          (hne k g₁ hd (hw0 ▸ List.mem_cons_self)).symm
        have hr1 : FreeGroup.reduce (hd :: (tl ++ [(some (N + k, g₂), true)])) = hd :: (tl ++ [(some
          (N + k, g₂), true)]) := by
          have := FreeGroup.reduce_toWord (w * orbGen (N + k) g₂)
          rwa [h1, hw0, List.cons_append] at this
        have h2 : ((orbGen (N + k) g₁)⁻¹ * (w * orbGen (N + k) g₂)).toWord = (some (N + k, g₁),
          false) :: hd :: (tl ++ [(some (N + k, g₂), true)]) := by
          rw [FreeGroup.toWord_mul, h1, hw0, List.cons_append, orbGen, FreeGroup.toWord_inv,
            FreeGroup.toWord_of]
          change FreeGroup.reduce ((some (N + k, g₁), false) :: hd :: _) = _
          rw [FreeGroup.reduce.cons, hr1]; exact if_neg fun h => hhd h.1
        rw [mul_assoc, h2, ← List.cons_append, ← List.cons_append,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    have hv := (hgl k₁).symm.trans ((congr_arg (fun u => u.toWord.getLast?) he).trans (hgl k₂))
    have : N + k₁ = N + k₂ := (Prod.mk.inj (Option.some.inj (Prod.mk.inj (Option.some.inj hv)).1)).1
    omega
  · have hgl : ∀ k, ((w * orbGen (N + k) g₁ * (orbGen (N + k) g₂)⁻¹).toWord).getLast? = some (some
      (N + k, g₂), false) := fun k => by
      have hp : (orbGen (N + k) g₁ * (orbGen (N + k) g₂)⁻¹).toWord = [(some (N + k, g₁), true),
        (some (N + k, g₂), false)] := by
        rw [FreeGroup.toWord_mul, orbGen, orbGen, FreeGroup.toWord_of, FreeGroup.toWord_inv,
          FreeGroup.toWord_of]
        exact if_neg fun h => hg (Prod.mk.inj (Option.some.inj h.1)).2
      rw [mul_assoc, FreeGroup.toWord_mul, hp, fg_red_app (FreeGroup.reduce_toWord w)
        (hp ▸ FreeGroup.reduce_toWord _) fun a ha b hb => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> exact hne k _ a ha,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    have hv := (hgl k₁).symm.trans ((congr_arg (fun u => u.toWord.getLast?) he).trans (hgl k₂))
    have : N + k₁ = N + k₂ := (Prod.mk.inj (Option.some.inj (Prod.mk.inj (Option.some.inj hv)).1)).1
    omega
private lemma sq_sum_le_card_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) : (∑ i ∈ s, f i) ^ 2 ≤
  (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) = 2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s,
    f i) ^ 2) := by
    have h1 : ∀ i : ι, (∑ j ∈ s, (f i - f j) ^ 2) = (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f
      j) + ∑ j ∈ s, f j ^ 2 := fun i => by
      have : ∀ j : ι, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * (f j) + f j ^ 2 := fun _ => by ring
      simp_rw [this, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul]
    have h2 : (∑ x ∈ s, 2 * f x) = 2 * ∑ x ∈ s, f x := (mul_sum ..).symm; rw [h2]; ring
  linarith
private lemma sq_summable_zero_of_inj_sum {α : Type} {f : α → ℂ} (hf : Summable fun u => ‖f u‖ ^ 2)
  {w : α} {m : ℕ} (z : Fin m → ℕ → α) (hinj : ∀ i : Fin m, Injective (z i)) (hle : ∀ k : ℕ, ‖f w‖ ≤
  ∑ i : Fin m, ‖f (z i k)‖) : f w = 0 := by
  by_contra hfw
  have hpos : 0 < ‖f w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hfw)
  have hsum : Summable fun k : ℕ => (m : ℝ) * ∑ i : Fin m, ‖f (z i k)‖ ^ 2 :=
    (summable_sum fun i _ => hf.comp_injective (hinj i)).mul_left (m : ℝ)
  have hmaj : ∀ k : ℕ, ‖f w‖ ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, ‖f (z i k)‖ ^ 2 := fun k => le_trans
    (pow_le_pow_left₀ (norm_nonneg _) (hle k) 2) (by
      simpa using sq_sum_le_card_sq (univ : Finset (Fin m)) fun i => ‖f (z i k)‖)
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ => sq_nonneg _).mpr (by
    simp only [sum_const, card_range, nsmul_eq_mul]
    exact Filter.Tendsto.atTop_mul_const hpos tendsto_natCast_atTop_atTop)
    (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hmaj hsum)
private abbrev L2Raw (I : Type) : Type := lp (fun _ : I => ℂ) 2
private def L2 (I : Type) : Type := L2Raw I
private noncomputable instance instL2NACG (I : Type) : NormedAddCommGroup (L2 I) :=
  lp.normedAddCommGroup (E := fun _ : I => ℂ) (p := 2)
private noncomputable instance instL2IPS (I : Type) : InnerProductSpace ℂ (L2 I) :=
  lp.instInnerProductSpace (𝕜 := ℂ) (G := fun _ : I => ℂ)
private instance instL2Comp (I : Type) : CompleteSpace (L2 I) :=
  lp.completeSpace (E := fun _ : I => ℂ) (p := 2)
private instance instL2Fun (I : Type) : CoeFun (L2 I) (fun _ => I → ℂ) :=
  ⟨fun ξ : L2Raw I => (ξ : I → ℂ)⟩
private lemma l2_adj_r {I : Type} (T : L2 I →L[ℂ] L2 I) (x y : L2 I) :
    @inner ℂ (L2 I) _ x ((star T) y) = @inner ℂ (L2 I) _ (T x) y := by
  rw [star_eq_adjoint]; exact adjoint_inner_right T x y
private lemma l2_adj_l {I : Type} (T : L2 I →L[ℂ] L2 I) (x y : L2 I) :
    @inner ℂ (L2 I) _ ((star T) x) y = @inner ℂ (L2 I) _ x (T y) := by
  rw [star_eq_adjoint]; exact adjoint_inner_left T y x
private lemma l2_ext {I : Type} {ξ η : L2 I} (h : ∀ i, ξ i = η i) : ξ = η :=
  lp.ext (p := 2) (funext h)
private lemma l2_add {I : Type} (ξ η : L2 I) (i : I) : (ξ + η) i = ξ i + η i := rfl
private lemma l2_sub {I : Type} (ξ η : L2 I) (i : I) : (ξ - η) i = ξ i - η i := rfl
private lemma l2_zero {I : Type} (i : I) : (0 : L2 I) i = 0 := rfl
private lemma l2_smul {I : Type} (c : ℂ) (ξ : L2 I) (i : I) : (c • ξ) i = c * ξ i := rfl
private lemma l2_sum {I α : Type} (s : Finset α) (f : α → L2 I) (i : I) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i :=
  Finset.cons_induction (by simp [l2_zero])
    (fun _ _ h ih => by rw [sum_cons h, sum_cons h, l2_add, ih]) s
private lemma l2_norm_sq {I : Type} (x : L2 I) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (x : L2Raw I)
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h; exact h
private noncomputable def l2e {I : Type} (i : I) : L2 I :=
  @lp.single I (fun _ => ℂ) _ (Classical.decEq I) 2 i 1
private lemma l2e_eq_zero {I : Type} {i j : I} (h : j ≠ i) : l2e i j = 0 := by
  simp [l2e, lp.single_apply, h]
private lemma l2e_self {I : Type} (i : I) : l2e i i = 1 := by simp [l2e, lp.single_apply]
private lemma l2_memℓp_two {I : Type} {f : I → ℂ} (hf : Summable fun i => ‖f i‖ ^ 2) : Memℓp f 2 :=
  (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mpr (by simpa using hf)
private lemma l2_summable_sq {I : Type} (ξ : L2 I) : Summable fun i => ‖ξ i‖ ^ 2 := by
  simpa using (lp.memℓp (ξ : L2Raw I)).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
private lemma l2_inner_l2e {I : Type} (i : I) (ξ : L2 I) : @inner ℂ (L2 I) _ (l2e i) ξ = ξ i := by
  refine (lp.inner_eq_tsum (l2e i : L2Raw I) (ξ : L2Raw I)).trans ((tsum_eq_single i ?_).trans ?_)
  · intro j hj; simp [l2e_eq_zero hj]
  · simp [l2e_self]
private lemma l2_norm_l2e {I : Type} (i : I) : ‖(l2e i : L2 I)‖ = 1 := by
  let _ := Classical.decEq I; change ‖(lp.single 2 i (1 : ℂ) : L2Raw I)‖ = 1; simp
private lemma l2_ext_inner {I : Type} {ξ η : L2 I} (h : ∀ i : I, @inner ℂ (L2 I) _ (l2e i) ξ =
  @inner ℂ (L2 I) _ (l2e i) η) : ξ = η := l2_ext fun i => by simpa only [l2_inner_l2e] using h i
private lemma l2_op_ext {I : Type} {S T : L2 I →L[ℂ] L2 I} (h : ∀ i : I, S (l2e i) = T (l2e i)) : S
  = T := by
  ext1 ξ; refine l2_ext fun j => ?_; rw [← l2_inner_l2e, ← l2_inner_l2e]
  have hadj : (star S) (l2e j) = (star T) (l2e j) := l2_ext_inner fun i => by
    rw [l2_adj_r, l2_adj_r, h i]
  have h1 : @inner ℂ (L2 I) _ ((star S) (l2e j)) ξ = @inner ℂ (L2 I) _ ((star T) (l2e j)) ξ := by
    rw [hadj]
  rwa [l2_adj_l, l2_adj_l] at h1
private noncomputable def pOp {I : Type} (σ : Equiv.Perm I) (c : I → ℂ) (hc : ∀ i, ‖c i‖ = 1) :
  L2 I →L[ℂ] L2 I := LinearMap.mkContinuous
  { toFun := fun ξ => (⟨fun i => c (σ.symm i) * ξ (σ.symm i), l2_memℓp_two (by
      simpa only [Function.comp_def, norm_mul, hc, one_mul] using
        σ.symm.summable_iff.mpr (l2_summable_sq ξ))⟩ : L2Raw I)
    map_add' := fun _ _ => l2_ext fun _ => mul_add _ _ _
    map_smul' := fun r x => l2_ext fun i => by
      change c _ * (r • x) _ = r * (c _ * x _); rw [l2_smul, mul_left_comm] } 1
  fun ξ => by
      rw [one_mul]
      let η : L2 I := (⟨fun i => c (σ.symm i) * ξ (σ.symm i), l2_memℓp_two (by
        simpa only [Function.comp_def, norm_mul, hc, one_mul] using
          σ.symm.summable_iff.mpr (l2_summable_sq ξ))⟩ : L2Raw I)
      have heq : ‖η‖ ^ 2 = ‖ξ‖ ^ 2 := by
        rw [l2_norm_sq, l2_norm_sq]; change ∑' i, ‖c (σ.symm i) * ξ (σ.symm i)‖ ^ 2 = _
        simp only [norm_mul, hc, one_mul]; exact Equiv.tsum_eq σ.symm fun i => ‖ξ i‖ ^ 2
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg η) (norm_nonneg ξ)).mp heq)
private lemma permOp_coeff {I : Type} (σ : Equiv.Perm I) (c : I → ℂ) (hc : ∀ i, ‖c i‖ = 1) (ξ : L2
  I) (i : I) : (pOp σ c hc ξ) i = c (σ.symm i) * ξ (σ.symm i) := rfl
private lemma permOp_l2e {I : Type} (σ : Equiv.Perm I) (c : I → ℂ) (hc : ∀ i, ‖c i‖ = 1) (i : I) :
  pOp σ c hc (l2e i) = c i • l2e (σ i) := by
  refine l2_ext fun j => ?_; rw [permOp_coeff, l2_smul]; by_cases h : σ.symm j = i
  · rw [h, l2e_self, show j = σ i by rw [← h, σ.apply_symm_apply], l2e_self]
  · rw [l2e_eq_zero h, l2e_eq_zero fun he => h (by rw [he, σ.symm_apply_apply]), mul_zero,
      mul_zero]
private lemma permOp_star {I : Type} (σ : Equiv.Perm I) (c : I → ℂ) (hc : ∀ i, ‖c i‖ = 1) : star
  (pOp σ c hc) =
      pOp σ.symm (fun i => star (c (σ.symm i))) (fun i => by simp [hc]) := by
  let _ := Classical.decEq I; refine l2_op_ext fun j => l2_ext_inner fun i => ?_
  rw [l2_adj_r,
    permOp_l2e, permOp_l2e, inner_smul_left, inner_smul_right, l2_inner_l2e, l2_inner_l2e]
  have he : ∀ a b : I, l2e a b = if b = a then 1 else 0 := fun a b =>
    if h : b = a then by rw [h, l2e_self, if_pos rfl] else by rw [l2e_eq_zero h, if_neg h]
  simp only [he]; by_cases h : i = σ.symm j
  · rw [if_pos (show σ i = j by rw [h, σ.apply_symm_apply]), if_pos h, mul_one, mul_one, h]; rfl
  · rw [if_neg (show σ i ≠ j from fun he => h (by rw [← he, σ.symm_apply_apply])), if_neg h,
      mul_zero, mul_zero]
private noncomputable def fOp {I A F : Type} [Fintype F] (sp : I ≃ A × F) (K : F → F → ℂ) : L2 I
  →L[ℂ] L2 I := by
  let B : ℝ := ∑ u, ∑ v, ‖K u v‖; let N : ℝ := Fintype.card F
  have hB : 0 ≤ B := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  have hKl : ∀ u v, ‖K u v‖ ≤ B := fun u v => (single_le_sum (fun _ _ => norm_nonneg _) (mem_univ
    v)).trans (single_le_sum (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ u))
  have hpt : ∀ (ξ : L2 I) i, ‖∑ v, K (sp i).2 v * ξ (sp.symm ((sp i).1, v))‖ ^ 2 ≤ N * B ^ 2 * ∑ v,
    ‖ξ (sp.symm ((sp i).1, v))‖ ^ 2 := fun ξ i => by
    have h1 : ‖∑ v, K (sp i).2 v * ξ (sp.symm ((sp i).1, v))‖ ≤ B * ∑ v, ‖ξ (sp.symm ((sp i).1, v))‖
      := (norm_sum_le _ _).trans ((sum_le_sum fun v _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hKl _ v) (norm_nonneg _)).trans
        (mul_sum ..).symm.le)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2; rw [mul_pow] at h2
    have hcs : (∑ v, ‖ξ (sp.symm ((sp i).1, v))‖) ^ 2 ≤ N * ∑ v, ‖ξ (sp.symm ((sp i).1, v))‖ ^ 2 :=
      by
      simpa [N] using sq_sum_le_card_sq univ fun v => ‖ξ (sp.symm ((sp i).1, v))‖
    linarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg B)]
  have hmaj : ∀ ξ : L2 I, Summable (fun i => ∑ v, ‖ξ (sp.symm ((sp i).1, v))‖ ^ 2) ∧ (∑' i, ∑ v, ‖ξ
    (sp.symm ((sp i).1, v))‖ ^ 2) = N * ∑' i, ‖ξ i‖ ^ 2 := fun ξ => by
    have hpa := sp.symm.summable_iff.mpr (l2_summable_sq ξ)
    have hsm : Summable fun i => ∑ v, ‖ξ (sp.symm ((sp i).1, v))‖ ^ 2 := summable_sum fun v _ => by
      rw [← sp.symm.summable_iff]; simpa [Function.comp_def] using (summable_prod_of_nonneg (f :=
        fun p : A × F => ‖ξ (sp.symm (p.1, v))‖ ^ 2) fun _ => sq_nonneg _).mpr ⟨fun _ =>
        (hasSum_fintype _).summable, by
          simpa [tsum_fintype, N] using
            (hpa.comp_injective fun _ _ h => congr_arg Prod.fst h).mul_left N⟩
    refine ⟨hsm, ?_⟩
    have hpb : Summable fun p : A × F => ∑ v, ‖ξ (sp.symm (p.1, v))‖ ^ 2 := by
      simpa [Function.comp_def] using sp.symm.summable_iff.mpr hsm
    rw [← sp.symm.tsum_eq]; simp only [Equiv.apply_symm_apply]
    rw [hpb.tsum_prod' fun _ => (hasSum_fintype _).summable]
    simp only [tsum_fintype, sum_const, card_univ, nsmul_eq_mul, tsum_mul_left, N]
    congr 1; simp_rw [← tsum_fintype (L := SummationFilter.unconditional F)]
    exact (hpa.tsum_prod' fun _ => (hasSum_fintype _).summable).symm.trans
      (sp.symm.tsum_eq fun i => ‖ξ i‖ ^ 2)
  have hm : ∀ ξ : L2 I, Memℓp (fun i => ∑ v, K (sp i).2 v * ξ (sp.symm ((sp i).1, v))) 2 :=
    fun ξ => l2_memℓp_two (.of_nonneg_of_le (fun _ => sq_nonneg _) (hpt ξ) ((hmaj ξ).1.mul_left _))
  refine LinearMap.mkContinuous
    { toFun := fun ξ => (⟨_, hm ξ⟩ : L2Raw I)
      map_add' := fun x y => l2_ext fun i => by
        change (∑ v, K _ v * (x + y) _) = (∑ v, _) + ∑ v, _
        simp only [l2_add, mul_add, sum_add_distrib]
      map_smul' := fun c x => l2_ext fun i => by
        change (∑ v, K _ v * (c • x) _) = c * ∑ v, _
        simp only [l2_smul, mul_sum]; exact usm fun _ => mul_left_comm .. }
    (N * B) fun ξ => ?_
  let η : L2 I := (⟨_, hm ξ⟩ : L2Raw I); refine (sq_le_sq₀ (norm_nonneg η) (by positivity)).mp ?_
  calc ‖η‖ ^ 2 ≤ ∑' i, N * B ^ 2 * ∑ v, ‖ξ (sp.symm ((sp i).1, v))‖ ^ 2 :=
        (l2_norm_sq η).trans_le
          (Summable.tsum_le_tsum (hpt ξ) (l2_summable_sq η) ((hmaj ξ).1.mul_left _))
    _ = (N * B * ‖ξ‖) ^ 2 := by rw [tsum_mul_left, (hmaj ξ).2, ← l2_norm_sq ξ]; ring
private lemma fiberOp_coeff {I A F : Type} [Fintype F] (sp : I ≃ A × F) (K : F → F → ℂ) (ξ : L2 I)
  (i : I) : (fOp sp K ξ) i = ∑ v : F, K (sp i).2 v * ξ (sp.symm ((sp i).1, v)) := rfl
private lemma fiberOp_l2e {I A F : Type} [Fintype F] (sp : I ≃ A × F) (K : F → F → ℂ) (a : A) (v :
  F) : fOp sp K (l2e (sp.symm (a, v))) = ∑ u : F, K u v • l2e (sp.symm (a, u)) := by
  let _ := Classical.decEq I; refine l2_ext fun i => ?_
  have hse : ∀ x y : I, (l2e x : L2 I) y = if y = x then 1 else 0 := fun x y =>
    if h : y = x then by rw [h, l2e_self, if_pos rfl] else by rw [l2e_eq_zero h, if_neg h]
  rw [fiberOp_coeff, ← l2_inner_l2e]
  simp only [inner_sum, inner_smul_right]; simp_rw [l2_inner_l2e, hse]; by_cases ha : (sp i).1 = a
  · rw [sum_eq_single v, sum_eq_single (sp i).2]
    · have hi : i = sp.symm (a, (sp i).2) := by rw [← ha, Prod.mk.eta, sp.symm_apply_apply]
      rw [ha, if_pos rfl, if_pos hi]
    · intro u _ hu
      rw [if_neg (show i ≠ sp.symm (a, u) from fun he => hu (by rw [he]; simp)), mul_zero]
    · intro h; exact False.elim (h (mem_univ _))
    · intro v' _ hv'; rw [if_neg (show sp.symm ((sp i).1, v') ≠ sp.symm (a, v) from fun he =>
        hv' (congr_arg Prod.snd (sp.symm.injective he))), mul_zero]
    · intro h; exact False.elim (h (mem_univ _))
  · rw [sum_eq_zero, sum_eq_zero]
    · intro u _
      rw [if_neg (show i ≠ sp.symm (a, u) from fun he => ha (by rw [he]; simp)), mul_zero]
    · intro v' _; rw [if_neg (show sp.symm ((sp i).1, v') ≠ sp.symm (a, v) from fun he =>
        ha (congr_arg Prod.fst (sp.symm.injective he))), mul_zero]
private lemma fiberOp_star {I A F : Type} [Fintype F] (sp : I ≃ A × F) (K : F → F → ℂ) : star
  (fOp sp K) = fOp sp (fun u v => star (K v u)) := by
  let _ := Classical.decEq I; refine l2_op_ext fun i => l2_ext_inner fun j => ?_
  have hi : i = sp.symm ((sp i).1, (sp i).2) := by simp
  have hj : j = sp.symm ((sp j).1, (sp j).2) := by simp
  rw [l2_adj_r]
  conv_lhs => rw [hj, fiberOp_l2e]
  conv_rhs => rw [hi, fiberOp_l2e]
  have hsw : ∀ x y : I, @inner ℂ (L2 I) _ (l2e x) (l2e y) = if y = x then 1 else 0 := fun x y => by
      rw [l2_inner_l2e]; by_cases h : y = x
      · rw [h, l2e_self, if_pos rfl]
      · rw [l2e_eq_zero (Ne.symm h), if_neg h]
  simp only [inner_sum, inner_smul_right, sum_inner, inner_smul_left]; simp_rw [hsw]
  by_cases ha : (sp i).1 = (sp j).1
  · rw [sum_eq_single (sp i).2, sum_eq_single (sp j).2]
    · rw [if_pos (show i = sp.symm ((sp j).1, (sp i).2) by rw [← ha]; simp),
        if_pos (show sp.symm ((sp i).1, (sp j).2) = j by rw [ha]; simp), mul_one, mul_one]; rfl
    · intro u _ hu; rw [if_neg (show sp.symm ((sp i).1, u) ≠ j from fun he =>
        hu (by simpa using congr_arg (fun x => (sp x).2) he)), mul_zero]
    · intro h; exact False.elim (h (mem_univ _))
    · intro u _ hu; rw [if_neg (show i ≠ sp.symm ((sp j).1, u) from fun he =>
        hu (by simpa using (congr_arg (fun x => (sp x).2) he).symm)), mul_zero]
    · intro h; exact False.elim (h (mem_univ _))
  · rw [sum_eq_zero, sum_eq_zero]
    · intro u _; rw [if_neg (show sp.symm ((sp i).1, u) ≠ j from fun he =>
        ha (by simpa using congr_arg (fun x => (sp x).1) he)), mul_zero]
    · intro u _; rw [if_neg (show i ≠ sp.symm ((sp j).1, u) from fun he =>
        ha (by simpa using congr_arg (fun x => (sp x).1) he)), mul_zero]
private lemma fiberOp_mul {I A F : Type} [Fintype F] (sp : I ≃ A × F) (K₁ K₂ : F → F → ℂ) : fOp
  sp K₁ * fOp sp K₂ = fOp sp (fun u w => ∑ v : F, K₁ u v * K₂ v w) := by
  let _ := Classical.decEq I; refine l2_op_ext fun i => ?_
  have hi : i = sp.symm ((sp i).1, (sp i).2) := by simp
  rw [hi]; change fOp sp K₁ (fOp sp K₂ (l2e (sp.symm ((sp i).1, (sp i).2)))) = _
  simp only [fiberOp_l2e, map_sum, map_smul, smul_sum, smul_smul, sum_smul]; rw [sum_comm]
  exact usm fun _ => usm fun _ => by rw [mul_comm]
private lemma fiberOp_add {I A F : Type} [Fintype F] (sp : I ≃ A × F) (K₁ K₂ : F → F → ℂ) : fOp
  sp K₁ + fOp sp K₂ = fOp sp (fun u v => K₁ u v + K₂ u v) := by
  ext1 ξ; refine l2_ext fun i => ?_; simp only [add_apply, l2_add, fiberOp_coeff, add_mul,
    sum_add_distrib]
private lemma fiberOp_sum {I A F ι : Type} [Fintype F] (sp : I ≃ A × F) (S : Finset ι) (K : ι → F →
  F → ℂ) : ∑ a ∈ S, fOp sp (K a) = fOp sp (fun u v => ∑ a ∈ S, K a u v) := by
  ext1 ξ; refine l2_ext (fun i => ?_)
  simp only [sum_apply, l2_sum, fiberOp_coeff, sum_mul]; exact sum_comm
private lemma fiberOp_one {I A F : Type} [DecidableEq F] [Fintype F] (sp : I ≃ A × F) : fOp sp
  (fun u v : F => if u = v then (1 : ℂ) else 0) = 1 := by
  let _ := Classical.decEq I; refine l2_op_ext fun i => ?_
  have hi : i = sp.symm ((sp i).1, (sp i).2) := by simp
  conv_lhs => rw [hi, fiberOp_l2e]
  simp [← hi]
private lemma fiberOp_zero {I A F : Type} [Fintype F] (sp : I ≃ A × F) : fOp sp (fun _ _ : F =>
  (0 : ℂ)) = 0 := by
  ext1 ξ; refine l2_ext fun i => ?_; simp only [zero_apply, l2_zero, fiberOp_coeff, zero_mul,
    sum_const_zero]
private noncomputable def antiInv {I : Type} (τ : Equiv.Perm I) (ξ : L2 I) : L2 I :=
  (⟨fun i => star (ξ (τ i)), l2_memℓp_two (by
    simpa only [Function.comp_def, norm_star] using τ.summable_iff.mpr (l2_summable_sq ξ))⟩ :
    L2Raw I)
private lemma antiInv_invol {I : Type} (τ : Equiv.Perm I) (hτ : ∀ i, τ (τ i) = i) (ξ : L2 I) :
  antiInv τ (antiInv τ ξ) = ξ :=
  l2_ext (fun i => by change star (star (ξ (τ (τ i)))) = ξ i; rw [star_star, hτ i])
private lemma antiInv_inner {I : Type} (τ : Equiv.Perm I) (ξ η : L2 I) : @inner ℂ (L2 I) _ (antiInv
  τ ξ) (antiInv τ η) = @inner ℂ (L2 I) _ η ξ := by
  refine (lp.inner_eq_tsum (antiInv τ ξ : L2Raw I) (antiInv τ η : L2Raw I)).trans
    (Eq.trans ?_ (lp.inner_eq_tsum (η : L2Raw I) (ξ : L2Raw I)).symm)
  have h : ∀ i : I, @inner ℂ ℂ _ ((antiInv τ ξ) i) ((antiInv τ η) i) = @inner ℂ ℂ _ (η (τ i)) (ξ (τ
    i)) := fun i => by
    simp only [RCLike.inner_apply, antiInv, star_def, RingHomCompTriple.comp_apply,
      RingHom.id_apply, mul_comm]
  simp_rw [h]; exact Equiv.tsum_eq τ fun i => @inner ℂ ℂ _ (η i) (ξ i)
private lemma antiInv_l2e {I : Type} (τ : Equiv.Perm I) (hτ : ∀ i, τ (τ i) = i) (i : I) : antiInv τ
  (l2e i) = l2e (τ i) := l2_ext (fun j => by
    change star ((l2e i : L2 I) (τ j)) = (l2e (τ i) : L2 I) j
    by_cases h : τ j = i
    · rw [h, l2e_self, show j = τ i by rw [← h, hτ j], l2e_self, star_one]
    · rw [l2e_eq_zero h, l2e_eq_zero fun he => h (by rw [he, hτ i]), star_zero])
private def vnaOfComm (S : Set (H →L[ℂ] H)) (hS : ∀ s ∈ S, star s ∈ S) : VonNeumannAlgebra H where
  carrier := S.centralizer
  mul_mem' {a b} ha hb s hs := by rw [← mul_assoc, ha s hs, mul_assoc, hb s hs, ← mul_assoc]
  one_mem' _ _ := by rw [mul_one, one_mul]
  add_mem' {a b} ha hb s hs := by rw [mul_add, add_mul, ha s hs, hb s hs]
  zero_mem' _ _ := by rw [mul_zero, zero_mul]
  algebraMap_mem' _ _ _ := by simp [Algebra.algebraMap_eq_smul_one]
  star_mem' {a} ha s hs := by
    simpa only [star_mul, star_star] using (congr_arg star (ha (star s) (hS s hs))).symm
  centralizer_centralizer' := Set.Subset.antisymm (fun _ hx s hs => hx s fun _ hy => (hy s hs).symm)
    (fun _ hx _ hy => (hy _ hx).symm)
private lemma vnaOfComm_anti {S₁ S₂ : Set (H →L[ℂ] H)} {h₁ : ∀ s ∈ S₁, star s ∈ S₁} {h₂ : ∀ s ∈ S₂,
  star s ∈ S₂} (hsub : S₁ ⊆ S₂) : vnaOfComm S₂ h₂ ≤ vnaOfComm S₁ h₁ := fun _ hT s hs => hT s (hsub
  hs)
private lemma subset_commutant_vnaOfComm {S : Set (H →L[ℂ] H)} {hS : ∀ s ∈ S, star s ∈ S} {s : H
  →L[ℂ] H} (hs : s ∈ S) : s ∈ (vnaOfComm S hS).commutant := mem_commutant_iff.mpr fun _ hT => hT s
  hs
private lemma gns_tracial_and_sep {I : Type} (i₀ : I) (τ : Equiv.Perm I) (hτ : ∀ i, τ (τ i) = i)
  (Rset : Set (L2 I →L[ℂ] L2 I)) (hRs : ∀ r ∈ Rset, star r ∈ Rset) (hreach : ∀ i : I, ∃ R ∈ Rset, R
  (l2e i₀) = l2e (τ i) ∧ (star R) (l2e i₀) = l2e i) :
    let MInf := vnaOfComm Rset hRs; let tr : (L2 I
  →L[ℂ] L2 I) → ℂ := fun T => @inner ℂ (L2 I) _ (l2e i₀) (T (l2e i₀))
    (∀ T ∈ MInf, antiInv τ (T (l2e
  i₀)) = (star T) (l2e i₀)) ∧ (∀ T ∈ MInf, T (l2e i₀) = 0 → T = 0) ∧ (∀ A : VonNeumannAlgebra (L2
  I), A ≤ MInf → IsNormalTracialStateOn A tr) := by
  intro MInf tr; have hJ : ∀ T ∈ MInf, antiInv τ (T (l2e i₀)) = (star T) (l2e i₀) := by
    intro T hT; refine l2_ext_inner fun i => ?_; apply (starRingEnd ℂ).injective
    simp only [inner_conj_symm]; rcases hreach i with ⟨R, hR, hR1, hR2⟩
    have hcomm' : (star R) (T (l2e i₀)) = T ((star R) (l2e i₀)) :=
      congr_arg (· (l2e i₀)) (hT (star R) (hRs R hR))
    calc @inner ℂ (L2 I) _ (antiInv τ (T (l2e i₀))) (l2e i)
        = @inner ℂ (L2 I) _ (antiInv τ (l2e i)) (T (l2e i₀)) := by
          simpa only [antiInv_invol τ hτ] using antiInv_inner τ (T (l2e i₀)) (antiInv τ (l2e i))
      _ = @inner ℂ (L2 I) _ (R (l2e i₀)) (T (l2e i₀)) := by rw [antiInv_l2e τ hτ, hR1]
      _ = @inner ℂ (L2 I) _ (l2e i₀) ((star R) (T (l2e i₀))) := by
          rw [l2_adj_r]
      _ = @inner ℂ (L2 I) _ (l2e i₀) (T (l2e i)) := by rw [hcomm', hR2]
      _ = @inner ℂ (L2 I) _ ((star T) (l2e i₀)) (l2e i) := by
          rw [l2_adj_l]
  have hsep : ∀ T ∈ MInf, T (l2e i₀) = 0 → T = 0 := by
    intro T hT h0; refine l2_op_ext fun i => ?_; rcases hreach i with ⟨R, hR, _, hR2⟩
    have hcomm' : (star R) (T (l2e i₀)) = T ((star R) (l2e i₀)) :=
      congr_arg (· (l2e i₀)) (hT (star R) (hRs R hR))
    rw [← hR2, ← hcomm', h0, map_zero, zero_apply]
  refine ⟨hJ, hsep, fun A hA => ⟨?_, fun _ _ _ _ => inner_add_right _ _ _,
    fun _ _ _ => inner_smul_right _ _ _, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only [tr]; rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, l2_norm_l2e]; norm_num
  · intro x _; change 0 ≤ (@inner ℂ (L2 I) _ (l2e i₀) ((star x) (x (l2e i₀)))).re ∧
      (@inner ℂ (L2 I) _ (l2e i₀) ((star x) (x (l2e i₀)))).im = 0
    rw [l2_adj_r]; refine ⟨?_, by
      have hc := congr_arg Complex.im (inner_conj_symm (x (l2e i₀)) (x (l2e i₀)))
      simp only [Complex.conj_im] at hc; linarith⟩
    have hsq : ‖x (l2e i₀)‖ ^ 2 = (@inner ℂ (L2 I) _ (x (l2e i₀)) (x (l2e i₀))).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) (x (l2e i₀))
    linarith [sq_nonneg ‖x (l2e i₀)‖]
  · intro x hx h0; change @inner ℂ (L2 I) _ (l2e i₀) ((star x) (x (l2e i₀))) = 0 at h0
    rw [l2_adj_r, inner_self_eq_zero] at h0; exact hsep x (hA hx) h0
  · intro x hx y hy; dsimp only [tr]
    calc @inner ℂ (L2 I) _ (l2e i₀) ((x * y) (l2e i₀))
        = @inner ℂ (L2 I) _ ((star x) (l2e i₀)) (y (l2e i₀)) := by
          change @inner ℂ (L2 I) _ (l2e i₀) (x (y (l2e i₀))) = _
          rw [l2_adj_l]
      _ = @inner ℂ (L2 I) _ (antiInv τ (x (l2e i₀))) (y (l2e i₀)) := by rw [hJ x (hA hx)]
      _ = @inner ℂ (L2 I) _ (antiInv τ (y (l2e i₀))) (x (l2e i₀)) := by
          simpa only [antiInv_invol τ hτ] using
            antiInv_inner τ (x (l2e i₀)) (antiInv τ (y (l2e i₀)))
      _ = @inner ℂ (L2 I) _ ((star y) (l2e i₀)) (x (l2e i₀)) := by rw [hJ y (hA hy)]
      _ = @inner ℂ (L2 I) _ (l2e i₀) ((y * x) (l2e i₀)) := by
          change _ = @inner ℂ (L2 I) _ (l2e i₀) (y (x (l2e i₀)))
          rw [l2_adj_l]
  · refine ⟨fun n => if n = 0 then l2e i₀ else 0, summable_of_ne_finset_zero (s := {0})
      (fun n hn => by simp [show n ≠ 0 from fun h => hn (Finset.mem_singleton.mpr h)]),
      fun x _ => ?_⟩
    have hf : (fun n : ℕ => @inner ℂ (L2 I) _ (if n = 0 then l2e i₀ else 0) (x (if n = 0 then l2e i₀
      else 0))) = fun n => if n = 0 then tr x else 0 :=
      funext fun n => by by_cases h : n = 0 <;> simp [h, tr]
    rw [hf]; exact hasSum_ite_eq (0 : ℕ) (tr x)
private lemma gns_finsupp_prod {α β : Type*} [Zero β] (M : VonNeumannAlgebra H) (sw : β → β) (hsw0 :
  sw 0 = 0) (hswi : ∀ b, sw (sw b) = b) (R : ℕ → β → H →L[ℂ] H) (hRm : ∀ j s, R j s ∈ M) (hRs : ∀ j
  s, star (R j s) = R j (sw s)) (hRc : ∀ {j₁ j₂}, j₁ ≠ j₂ → ∀ s₁ s₂, R j₁ s₁ * R j₂ s₂ = R j₂ s₂ * R
  j₁ s₁) (e : α → (ℕ →₀ β) → H) (hRa : ∀ j a (p : ℕ →₀ β) s, p j = 0 → R j s (e a p) = e a (update p
  j s)) (p : ℕ →₀ β) : ∃ Q ∈ M, (∀ C : H →L[ℂ] H, (∀ j s, R j s * C = C * R j s) → Q * C = C * Q) ∧
  ∀ a, Q (e a 0) = e a (p.mapRange sw hsw0) ∧ (star Q) (e a 0) = e a p := by
  let _ := Classical.decEq β
  suffices ∀ (S : Finset ℕ) (q : ℕ →₀ β), q.support ⊆ S → ∃ Q ∈ M, (∀ C : H →L[ℂ] H, (∀ j ∈ S, ∀ s,
    R j s * C = C * R j s) → Q * C = C * Q) ∧ ∀ a, Q (e a 0) = e a (q.mapRange sw hsw0) ∧ (star Q)
    (e a 0) = e a q from let ⟨Q, hQ, hc, ha⟩ := this p.support p Subset.rfl; ⟨Q, hQ, fun C hC => hc
      C
    fun j _ s => hC j s, ha⟩
  intro S; induction S using Finset.induction_on with
  | empty =>
    intro q hq; rw [Finsupp.support_eq_empty.mp (subset_empty.mp hq)]
    exact ⟨1, M.one_mem, fun _ _ => by simp, fun _ => by simp⟩
  | @insert j S hj ih =>
    intro q hq; let q' := update q j 0; rcases ih q' (fun m hm => by
      have hmj : m ≠ j := fun e => by subst e; simp [q'] at hm
      exact mem_of_mem_insert_of_ne (hq (by simpa [q', update_apply, hmj] using hm))
        hmj) with ⟨Q', hQ', hc', ha'⟩
    refine ⟨R j (sw (q j)) * Q', M.mul_mem (hRm j _) hQ', fun C hC => by
      rw [mul_assoc, hc' C fun m hm => hC m (mem_insert_of_mem hm), ← mul_assoc,
        hC j (mem_insert_self j S), mul_assoc], fun a => ⟨?_, ?_⟩⟩
    · change R j (sw (q j)) (Q' (e a 0)) = _; rw [(ha' a).1, hRa j a _ _ (by simp [q', hsw0])]
      exact congr_arg (e a) (Finsupp.ext fun m => by by_cases h : m = j <;> simp [q', h])
    · have hsc : star Q' * R j (q j) = R j (q j) * star Q' := by
        simpa [star_mul, hRs, hswi] using (congr_arg star (hc' (R j (sw (q j)))
          fun m hm s => hRc (fun e => hj (by rwa [e] at hm)) s _)).symm
      rw [star_mul, hRs, hswi, hsc]; change R j (q j) ((star Q') (e a 0)) = _
      rw [(ha' a).2, hRa j a q' _ (by simp [q'])]
      exact congr_arg (e a) (Finsupp.ext fun m => by by_cases h : m = j <;> simp [q', h])
private lemma gns_isII1Factor (A : VonNeumannAlgebra H) (Ω : H) (htr : ∃ tr, IsNormalTracialStateOn
  A tr) (hsep : ∀ T ∈ A, T Ω = 0 → T = 0) (hcenter : ∀ T ∈ A, T ∈ A.commutant → ∃ c : ℂ, T Ω = c •
  Ω) (hortho : ∃ b : ℕ → H →L[ℂ] H, (∀ n, b n ∈ A ∧ b n Ω ≠ 0) ∧ ∀ m n, m ≠ n → @inner ℂ H _ (b m Ω)
  (b n Ω) = 0) : IsII1Factor A := by
  refine ⟨fun T hTA hTA' => ?_, fun hfin => ?_, htr⟩
  · rcases hcenter T hTA hTA' with ⟨c, hc⟩; exact ⟨c, sub_eq_zero.mp (hsep (T - c • 1)
      (A.sub_mem hTA (A.smul_mem A.one_mem c)) (by simp [hc]))⟩
  · rcases hortho with ⟨b, hb, hor⟩; let ba : ℕ → A.toSubalgebra := fun n => ⟨b n, (hb n).1⟩
    have hli : LinearIndependent ℂ ba := by
      rw [linearIndependent_iff']; intro s g hsum i hi; have happ : ∑ j ∈ s, g j • (b j Ω) = 0 := by
        have h1 := congr_arg (fun z : A.toSubalgebra => (z : H →L[ℂ] H) Ω) hsum
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, sum_apply, smul_apply,
          ZeroMemClass.coe_zero, zero_apply] using h1
      have hip : @inner ℂ H _ (b i Ω) (∑ j ∈ s, g j • (b j Ω)) = 0 := by rw [happ, inner_zero_right]
      rw [inner_sum, sum_eq_single i] at hip
      · rw [inner_smul_right] at hip
        exact (mul_eq_zero.mp hip).resolve_right (inner_self_ne_zero.mpr (hb i).2)
      · intro j _ hji; rw [inner_smul_right, hor i j hji.symm, mul_zero]
      · intro hni; exact (hni hi).elim
    have _ : Module.Finite ℂ A.toSubalgebra := hfin
    have _ : Finite ℕ := hli.finite; exact not_finite ℕ
private lemma kraus_isCondExp {A B : VonNeumannAlgebra H} {ι : Type*} [Fintype ι] (hAB : A ≤ B) (K :
  ι → H →L[ℂ] H) (c : ℝ) (hc : 0 < c) (hone : ((c : ℝ) : ℂ) • (∑ j, star (K j) * K j) = 1) (hone' :
  ((c : ℝ) : ℂ) • (∑ j, K j * star (K j)) = 1) (hmap : ∀ x ∈ B, ((c : ℝ) : ℂ) • (∑ j, star (K j) * x
  * K j) ∈ A) (hcomm : ∀ a ∈ A, ∀ j, K j * a = a * K j) : IsConditionalExpectation A B (fun x => ((c
  : ℝ) : ℂ) • ∑ j, star (K j) * x * K j) := kraus_condExp_of_sep hAB K c hc hone hmap hcomm fun x _
  hx => by rw [← mul_one x, ← hone', mul_smul_comm, mul_sum]; simp [← mul_assoc, hx]
private lemma mat_expand {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype α]
  [DecidableEq α] (E : α → α → H →L[ℂ] H) (hm : ∀ a b c d, E a b * E c d = if b = c then E a d else
  0) (hid : ∑ a, E a a = 1) (x : H →L[ℂ] H) (c : α → α → ℂ) (hc : ∀ p q, (∑ a, ∑ b, E b a * (E q p *
  x) * E a b) = c p q • 1) : x = ∑ p, ∑ q, c p q • E p q := by
  have h1 : ∀ p q, c p q • E p q = E p p * x * E q q := fun p q => by
    have h := congr_arg (· * E p q) (hc p q)
    simp only [smul_mul_assoc, one_mul, sum_mul, mul_assoc, hm, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte] at h
    rw [← h, usum_single q (fun a ha => by rw [← mul_assoc, hm, if_neg ha, zero_mul]), ← mul_assoc,
      hm, if_pos rfl, ← mul_assoc]
  simp_rw [h1, ← mul_sum, ← sum_mul, hid, one_mul, mul_one]
private noncomputable def finsuppSplitAt {α : Type} [Zero α] [DecidableEq α] (j : ℕ) : (ℕ →₀ α) ≃ {
  p : ℕ →₀ α // p j = 0 } × α where
  toFun p := (⟨update p j 0, by simp⟩, p j)
  invFun q := update q.1.1 j q.2
  left_inv p := by ext m; by_cases h : m = j <;> simp [h]
  right_inv := fun ⟨⟨p, hp⟩, _⟩ => Prod.ext
    (Subtype.ext (by ext m; by_cases h : m = j <;> simp [update_apply, h, hp])) (by simp)

/-- Canonical level-`k` slice projection predicate: a self-adjoint idempotent `Pk` of the form
`∑ i, star (nu i) * eDual * nu i` with `nu i ∈ N' ∩ M k` that absorbs `x * eDual` on the left for
every `x ∈ N' ∩ M k`. -/
def IsCanonicalLevelProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N Mk : VonNeumannAlgebra H) (eDual Pk : H →L[ℂ] H) : Prop :=
  star Pk = Pk ∧ Pk * Pk = Pk ∧
    (∃ (r : ℕ) (nu : Fin r → H →L[ℂ] H),
      (∀ i : Fin r, nu i ∈ N.commutant ∧ nu i ∈ Mk) ∧
      Pk = ∑ i : Fin r, star (nu i) * eDual * nu i) ∧
    ∀ x : H →L[ℂ] H, x ∈ N.commutant → x ∈ Mk → Pk * (x * eDual) = x * eDual
private lemma canonical_proj_noBasis {N : VonNeumannAlgebra H} {M : ℕ → VonNeumannAlgebra H} {tr :
  (H →L[ℂ] H) → ℂ} {eSub Pk : H →L[ℂ] H} {k : ℕ} (htr1 : tr 1 = 1) (hPk_act : ∀ x ∈ N.commutant, x ∈
  M k → Pk * (x * eSub) = x * eSub) (htr_ne : tr Pk ≠ 1) : ¬ HasLevelRelCommBasis N M eSub k := by
  rintro ⟨m, mu, ⟨_, hsum⟩, hmu⟩
  have hfix : Pk * (∑ j : Fin m, star (mu j) * eSub * mu j) = ∑ j : Fin m, star (mu j) * eSub * mu j
    := by
    rw [mul_sum]; exact usm fun j => by
      rw [← mul_assoc, hPk_act (star (mu j)) (vna_star (hmu j).1) (vna_star (hmu j).2)]
  rw [hsum, mul_one] at hfix; exact htr_ne (hfix ▸ htr1)

end GNSInfrastructure

section DihedralTower
open Complex (conj_ofReal ofReal_mul ofReal_ne_zero star_def)
open Finset hiding sum_apply card_fin
open Fintype (sum_prod_type sum_sum_type sum_bool card_fin)
open Real (sqrt mul_self_sqrt)
open Finsupp (update update_apply)
open Equiv (prodCongr sumCongr mulLeft addRight)
open Function (support Injective)
variable {Rot : Type} [AddCommGroup Rot]
private abbrev Dih (Rot : Type) : Type := Rot × Bool
private instance dihGroup {Rot : Type} [AddCommGroup Rot] : Group (Dih Rot) where
  one := (0, false)
  mul g₁ g₂ := (if g₁.2 then g₁.1 - g₂.1 else g₁.1 + g₂.1, xor g₁.2 g₂.2)
  inv g := (if g.2 then g.1 else -g.1, g.2)
  one_mul := fun ⟨r, s⟩ => Prod.ext (zero_add r) (Bool.false_xor s)
  mul_one := fun ⟨r, s⟩ => Prod.ext (by cases s; exacts [add_zero r, sub_zero r]) (Bool.xor_false s)
  mul_assoc := fun ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ ⟨r₃, s₃⟩ => Prod.ext (by change (if xor s₁ s₂ then (if s₁ then
    r₁ - r₂ else r₁ + r₂) - r₃ else (if s₁ then r₁ - r₂ else r₁ + r₂) + r₃) = if s₁ then r₁ - (if s₂
    then r₂ - r₃ else r₂ + r₃) else r₁ + (if s₂ then r₂ - r₃ else r₂ + r₃); cases s₁ <;> cases s₂
      <;>
    cases s₃ <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.xor_true, Bool.xor_false,
    Bool.not_true, Bool.not_false] <;> abel) (Bool.xor_assoc s₁ s₂ s₃)
  inv_mul_cancel := fun ⟨r, s⟩ => Prod.ext
    (by cases s; exacts [neg_add_cancel r, sub_self r]) (Bool.xor_self s)
private def dihA {Rot : Type} [AddCommGroup Rot] : Dih Rot := (0, true)
private def dihTh {Rot : Type} (r : Rot) : Dih Rot := (r, false)
private lemma dihA_mul_dihA {Rot : Type} [AddCommGroup Rot] :
    (dihA : Dih Rot) * dihA = 1 := by change ((0 : Rot) - 0, false) = (0, false); simp
private lemma dihTh_zero {Rot : Type} [AddCommGroup Rot] : dihTh (0 : Rot) = 1 := rfl
private lemma dihTh_add {Rot : Type} [AddCommGroup Rot] (r₁ r₂ : Rot) : dihTh (r₁ + r₂) = dihTh r₁ *
  dihTh r₂ := rfl
private lemma dihA_mul_dihTh {Rot : Type} [AddCommGroup Rot] (r : Rot) : (dihA : Dih Rot) * dihTh r
  = dihTh (-r) * dihA := by
  change ((0 : Rot) - r, true) = (-r + 0, true); simp
private abbrev DGamma (Rot : Type) : Type := FGrp (OrbAlpha (Dih Rot))
private def dg0 {Rot : Type} : DGamma Rot := fgen none
private def dchi : DGamma Rot →* ℂ := fchi fun x => match x with | none => true | some _ => false
private lemma dchi_act (g : Dih Rot) (w : DGamma Rot) : dchi (orbAct g w) = dchi w :=
  fchi_fmap _ (orbPerm g) (fun x => by cases x <;> rfl) w
omit [AddCommGroup Rot] in
private lemma dchi_dg0 : dchi (dg0 : DGamma Rot) = -1 := mul_one (-1)
private lemma orbAct_dg0 (g : Dih Rot) : orbAct g (dg0 : DGamma Rot) = dg0 := rfl
private noncomputable def qbMat : Fin 4 → Bool → Bool → ℂ
  | 0, u, v => if u = v then 1 else 0
  | 1, u, v => if u = v then (if u then -1 else 1) else 0
  | 2, u, v => if (!u) && v then (sqrt 2 : ℂ) else 0
  | 3, u, v => if u && (!v) then (sqrt 2 : ℂ) else 0
private noncomputable def qbIP (X Y : Bool → Bool → ℂ) : ℂ :=
  (2⁻¹ : ℂ) * ∑ u : Bool, ∑ v : Bool, star (X u v) * Y u v
private lemma qbMat_conj (r : Fin 4) (u v : Bool) : (starRingEnd ℂ) (qbMat r u v) = qbMat r u v :=
  by
  fin_cases r <;> cases u <;> cases v <;> simp [qbMat]
private lemma qbMat_real (r : Fin 4) (u v : Bool) : star (qbMat r u v) = qbMat r u v := by
  fin_cases r <;> cases u <;> cases v <;> simp [qbMat]
private lemma csqrt2_sq : (sqrt 2 : ℂ) * (sqrt 2 : ℂ) = 2 := by
  rw [← ofReal_mul, mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
private lemma csqrt2_ne : (sqrt 2 : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
private lemma qbMat_orthonorm (r s : Fin 4) : qbIP (qbMat r) (qbMat s) = if r = s then 1 else 0 :=
  by
  rw [qbIP]; simp_rw [qbMat_real]
  fin_cases r <;> fin_cases s <;> simp only [sum_bool, qbMat] <;> norm_num [csqrt2_sq]
private lemma qbMat_parseval (X Y : Bool → Bool → ℂ) : ∑ r : Fin 4, star (qbIP (qbMat r) X) * qbIP
  (qbMat r) Y = qbIP X Y := by
  have hre : star (sqrt 2 : ℂ) = (sqrt 2 : ℂ) := by simp
  simp only [Fin.sum_univ_four, qbIP, sum_bool, qbMat, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false,
    Bool.false_and, star_mul, star_add, star_one, star_neg, star_zero, star_star, star_inv₀, hre]
  have h2 : star (2 : ℂ) = 2 := by simp
  rw [h2]
  linear_combination ((4⁻¹ : ℂ) * (star (X false true) * Y false true + star (X true false) * Y true
    false)) * csqrt2_sq
private def qbDf : Fin 4 → ℤ | 0 => 0 | 1 => 0 | 2 => 1 | 3 => -1
private def qbSw : Equiv.Perm (Fin 4) where
  toFun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
  invFun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
  left_inv r := by fin_cases r <;> rfl
  right_inv r := by fin_cases r <;> rfl
private lemma qbSw_invol (r : Fin 4) : qbSw (qbSw r) = r := qbSw.left_inv r
private lemma qbDf_sw (r : Fin 4) : qbDf (qbSw r) = -qbDf r := by fin_cases r <;> rfl
private def qbPhiSg : Fin 4 → ℂ | 0 => 1 | 1 => -1 | 2 => 1 | 3 => 1
private lemma qbMat_adj (r : Fin 4) (u v : Bool) : qbMat r v u = qbMat (qbSw r) u v := by
  fin_cases r <;> cases u <;> cases v <;> rfl
private noncomputable def qbLM (u v : Bool) (r s : Fin 4) : ℂ :=
  qbIP (qbMat r) fun a b => if a = u then qbMat s v b else 0
private noncomputable def qbRM (u v : Bool) (r s : Fin 4) : ℂ :=
  qbIP (qbMat r) fun a b => if b = v then qbMat s a u else 0
private def bval (u : Bool) : ℤ := if u then 1 else 0
private lemma qbLM_df {u v : Bool} {r s : Fin 4} (h : qbLM u v r s ≠ 0) : qbDf r = qbDf s + (bval v
  - bval u) := by
  have hm : ∀ (q : Fin 4) a b, qbMat q a b ≠ 0 → qbDf q = bval b - bval a := fun q a b hq => by
    fin_cases q <;> cases a <;> cases b <;> first | rfl | exact (hq rfl).elim
  have ⟨b, hb⟩ : ∃ b, qbMat r u b * qbMat s v b ≠ 0 := by
    by_contra c
    have hz : ∀ b, qbMat r u b * qbMat s v b = 0 := fun b => not_not.mp fun k => c ⟨b, k⟩
    exact h (by cases u <;> simp only [qbLM, qbIP, qbMat_real, sum_bool, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, mul_zero, add_zero, hz])
  have := hm r u b (left_ne_zero_of_mul hb); have := hm s v b (right_ne_zero_of_mul hb); omega
private lemma qbLM_star (u v : Bool) (r s : Fin 4) : star (qbLM u v s r) = qbLM v u r s := by
  cases u <;> cases v <;> simp [qbLM, qbIP, qbMat_real] <;> ring
private lemma qbRM_star (u v : Bool) (r s : Fin 4) : star (qbRM u v s r) = qbRM v u r s := by
  cases u <;> cases v <;> simp [qbRM, qbIP, qbMat_real] <;> ring
private lemma qbLM_mul (u₁ v₁ u₂ v₂ : Bool) (r t : Fin 4) : ∑ s : Fin 4, qbLM u₁ v₁ r s * qbLM u₂ v₂
  s t = if v₁ = u₂ then qbLM u₁ v₂ r t else 0 := by
  have h1 : ∀ s, qbLM u₁ v₁ r s = star (qbIP (qbMat s) fun a b => if a = v₁ then qbMat r u₁ b else
    0) := fun s => (qbLM_star v₁ u₁ r s).symm
  rw [show (∑ s, qbLM u₁ v₁ r s * qbLM u₂ v₂ s t) = _ by
    simp_rw [h1, qbLM]; exact qbMat_parseval _ _]
  by_cases h : v₁ = u₂
  · subst h; rw [if_pos rfl, qbLM, qbIP, qbIP]; congr 1
    have hL := sum_eq_single v₁ (s := univ) (f := fun a => ∑ b,
      star (if a = v₁ then qbMat r u₁ b else 0) * if a = v₁ then qbMat t v₂ b else 0)
      (fun a _ ha => sum_eq_zero fun _ _ => by rw [if_neg ha, star_zero, zero_mul])
      (fun k => (k (mem_univ _)).elim)
    have hR := sum_eq_single u₁ (s := univ) (f := fun a => ∑ b,
      star (qbMat r a b) * if a = u₁ then qbMat t v₂ b else 0)
      (fun a _ ha => sum_eq_zero fun _ _ => by rw [if_neg ha, mul_zero])
      (fun k => (k (mem_univ _)).elim)
    rw [hL, hR]; exact usm fun _ => by simp only [↓reduceIte]
  · rw [if_neg h, qbIP, sum_eq_zero fun a _ => sum_eq_zero fun b _ => by
      by_cases ha : a = v₁
      · rw [ha, if_neg h, mul_zero]
      · rw [if_neg ha, star_zero, zero_mul], mul_zero]
private lemma qbLM_id (r s : Fin 4) : qbLM false false r s + qbLM true true r s = if r = s then 1
  else 0 := by
  rw [← qbMat_orthonorm r s]
  simp only [qbLM, qbIP, sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    mul_zero, add_zero, zero_add]; ring
private lemma qbLM_RM_comm (u₁ v₁ u₂ v₂ : Bool) (r t : Fin 4) : ∑ s : Fin 4, qbLM u₁ v₁ r s * qbRM
  u₂ v₂ s t = ∑ s : Fin 4, qbRM u₂ v₂ r s * qbLM u₁ v₁ s t := by
  have h1 : ∀ s, qbLM u₁ v₁ r s = star (qbIP (qbMat s) fun a b => if a = v₁ then qbMat r u₁ b else
    0) := fun s => (qbLM_star v₁ u₁ r s).symm
  have h2 : ∀ s, qbRM u₂ v₂ r s = star (qbIP (qbMat s) fun a b => if b = u₂ then qbMat r a v₂ else
    0) := fun s => (qbRM_star v₂ u₂ r s).symm
  rw [show (∑ s, qbLM u₁ v₁ r s * qbRM u₂ v₂ s t) = _ by
      simp_rw [h1, qbRM]; exact qbMat_parseval _ _,
    show (∑ s, qbRM u₂ v₂ r s * qbLM u₁ v₁ s t) = _ by simp_rw [h2, qbLM]; exact qbMat_parseval _ _]
  have hL : (∑ a, ∑ b, star (if a = v₁ then qbMat r u₁ b else 0) *
      if b = v₂ then qbMat t a u₂ else 0) = star (qbMat r u₁ v₂) * qbMat t v₁ u₂ := by
    refine (sum_eq_single v₁ (fun a _ ha => sum_eq_zero fun _ _ => by
      rw [if_neg ha, star_zero, zero_mul]) (fun k => (k (mem_univ _)).elim)).trans ?_
    simp only [↓reduceIte, mul_ite, mul_zero, sum_ite_eq', mem_univ]
  have hR : (∑ a, ∑ b, star (if b = u₂ then qbMat r a v₂ else 0) *
      if a = u₁ then qbMat t v₁ b else 0) = star (qbMat r u₁ v₂) * qbMat t v₁ u₂ := by
    refine (sum_eq_single u₁ (fun a _ ha => sum_eq_zero fun _ _ => by
      rw [if_neg ha, mul_zero]) (fun k => (k (mem_univ _)).elim)).trans ?_
    simp only [↓reduceIte, apply_ite star, star_zero, ite_mul, zero_mul, sum_ite_eq',
      mem_univ]
  rw [qbIP, qbIP, hL, hR]
private lemma qbLM_flip (u v : Bool) (r s : Fin 4) :
    qbPhiSg r * qbPhiSg s * qbLM u v (qbSw r) (qbSw s) = qbLM (!u) (!v) r s := by
  have hsw : ∀ (q : Fin 4) a b, qbMat (qbSw q) a b = qbPhiSg q * qbMat q (!a) (!b) :=
    fun q a b => by fin_cases q <;> cases a <;> cases b <;> simp [qbMat, qbSw, qbPhiSg]
  have hsq : ∀ q : Fin 4, qbPhiSg q * qbPhiSg q = 1 := fun q => by fin_cases q <;> simp [qbPhiSg]
  have hcj : ∀ q : Fin 4, star (qbPhiSg q) = qbPhiSg q := fun q => by fin_cases q <;> simp [qbPhiSg]
  have hpull : qbLM u v (qbSw r) (qbSw s) = qbPhiSg r * qbPhiSg s * qbLM (!u) (!v) r s := by
    cases u <;> cases v <;> simp only [qbLM, qbIP, hsw, star_mul, hcj, sum_bool, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, mul_zero, add_zero,
      zero_add] <;> ring
  rw [hpull, show qbPhiSg r * qbPhiSg s * (qbPhiSg r * qbPhiSg s * qbLM (!u) (!v) r s) =
    (qbPhiSg r * qbPhiSg r) * (qbPhiSg s * qbPhiSg s) * qbLM (!u) (!v) r s by ring,
    hsq r, hsq s, one_mul, one_mul]
private lemma qbLM_RM_zero (u v : Bool) (r : Fin 4) : qbLM u v r 0 = qbRM u v r 0 := by
  have h0 : ∀ a b, qbMat 0 a b = if a = b then 1 else 0 := fun _ _ => rfl
  cases u <;> cases v <;> simp only [qbLM, qbRM, qbIP, h0, sum_bool, ↓reduceIte,
    Bool.false_eq_true, Bool.true_eq_false, mul_one, mul_zero, add_zero, zero_add]
private lemma qbRM_gen (s : Fin 4) : ∑ u : Bool, ∑ v : Bool, qbMat s u v * qbRM u v s 0 = 1 ∧ ∀ r :
  Fin 4, r ≠ s → ∑ u : Bool, ∑ v : Bool, qbMat s u v * qbRM u v r 0 = 0 := by
  have h : ∀ r, ∑ u, ∑ v, qbMat s u v * qbRM u v r 0 = qbIP (qbMat r) (qbMat s) := fun r => by
    have h0 : ∀ u v, qbRM u v r 0 = 2⁻¹ * star (qbMat r u v) := fun u v => by
      cases u <;> cases v <;> simp [qbRM, qbIP, qbMat]
    simp only [h0, qbIP, mul_sum]; exact usm fun _ => usm fun _ => by ring
  exact ⟨by rw [h, qbMat_orthonorm, if_pos rfl], fun r hr => by rw [h, qbMat_orthonorm, if_neg hr]⟩
private abbrev DIdx (Rot : Type) : Type := DGamma Rot × (ℕ →₀ Fin 4)
private abbrev DOp (Rot : Type) : Type := L2 (DIdx Rot) →L[ℂ] L2 (DIdx Rot)
private def sgnPow (j : ℕ) : ℤ := if j % 2 = 0 then -1 else 1
private lemma sgnPow_succ_add (j : ℕ) : sgnPow j + sgnPow (j + 1) = 0 := by
  dsimp only [sgnPow]; by_cases h : j % 2 = 0
  · simp [h, show (j + 1) % 2 ≠ 0 by omega]
  · simp [h, show (j + 1) % 2 = 0 by omega]
private def dqOf {Rot : Type} [AddCommGroup Rot] (step : Rot) (p : ℕ →₀ Fin 4) : Rot :=
  p.sum fun j r => (sgnPow j * qbDf r) • step
private lemma dqOf_zero {Rot : Type} [AddCommGroup Rot] (step : Rot) : dqOf step 0 = 0 := by
  simp [dqOf]
private lemma dqOf_update {Rot : Type} [AddCommGroup Rot] (step : Rot) (p : ℕ →₀ Fin 4) (j : ℕ) (r :
  Fin 4) : dqOf step (update p j r) = dqOf step p + (sgnPow j * (qbDf r - qbDf (p j))) • step := by
  let f : ℕ → Fin 4 → Rot := fun m a => (sgnPow m * qbDf a) • step
  have hf0 : ∀ m, f m 0 = 0 := fun _ => by simp [f, qbDf]
  let S : Finset ℕ := insert j p.support; have h1 : dqOf step p = ∑ m ∈ S, f m (p m) :=
    Finsupp.sum_of_support_subset p (Finset.subset_insert j _) f fun m _ => hf0 m
  have h2 : dqOf step (update p j r) = ∑ m ∈ S, f m (update p j r m) :=
    Finsupp.sum_of_support_subset _ (fun m hm => by
      by_cases hmj : m = j
      · exact hmj ▸ mem_insert_self j _
      · exact mem_insert_of_mem (Finsupp.mem_support_iff.mpr
          (by simpa [update_apply, hmj] using Finsupp.mem_support_iff.mp hm)))
      f fun m _ => hf0 m
  rw [h1, h2, ← Finset.sum_erase_add _ _ (mem_insert_self j p.support), ← Finset.sum_erase_add S
    (fun m => f m (p m)) (mem_insert_self j p.support), show ∑ m ∈ S.erase j, f m (update p j r m) =
    ∑ m ∈ S.erase j, f m (p m) from sum_congr rfl fun m hm => by simp [update_apply,
    Finset.ne_of_mem_erase hm], show update p j r j = r by simp, add_assoc]
  congr 1; simp only [f, mul_sub, sub_smul]; abel
private noncomputable def pSw (p : ℕ →₀ Fin 4) : ℕ →₀ Fin 4 := p.mapRange qbSw rfl
private lemma pSw_apply (p : ℕ →₀ Fin 4) (j : ℕ) : pSw p j = qbSw (p j) := rfl
private lemma pSw_invol (p : ℕ →₀ Fin 4) : pSw (pSw p) = p := Finsupp.ext fun j => qbSw_invol (p j)
private lemma pSw_zero : pSw 0 = 0 := Finsupp.ext fun _ => rfl
private lemma pSw_support (p : ℕ →₀ Fin 4) : (pSw p).support ⊆ p.support := fun j hj =>
  Finsupp.mem_support_iff.mpr fun h0 => Finsupp.mem_support_iff.mp hj (by rw [pSw_apply, h0]; rfl)
private lemma dqOf_pSw {Rot : Type} [AddCommGroup Rot] (step : Rot) (p : ℕ →₀ Fin 4) : dqOf step
  (pSw p) = -dqOf step p := by
  rw [dqOf, Finsupp.sum_of_support_subset _ (pSw_support p) _ fun _ _ => by simp [qbDf]]
  simp only [pSw_apply, qbDf_sw, mul_neg, neg_smul, Finset.sum_neg_distrib]; rfl
private def pPhiSg (p : ℕ →₀ Fin 4) : ℂ := p.prod fun _ r => qbPhiSg r
private lemma pPhiSg_vals (p : ℕ →₀ Fin 4) : pPhiSg p = 1 ∨ pPhiSg p = -1 := by
  dsimp only [pPhiSg, Finsupp.prod]; induction p.support using Finset.induction_on with
  | empty => exact Or.inl rfl
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]; have hq : ∀ r : Fin 4, qbPhiSg r = 1 ∨ qbPhiSg r = -1 := fun r => by
      fin_cases r <;> simp [qbPhiSg]
    replace hq := hq (p j)
    rcases ih with h1 | h1 <;> rcases hq with h2 | h2 <;> rw [h1, h2] <;> norm_num
private lemma pPhiSg_norm (p : ℕ →₀ Fin 4) : ‖pPhiSg p‖ = 1 := by
  rcases pPhiSg_vals p with h | h <;> rw [h] <;> simp
private lemma pPhiSg_star (p : ℕ →₀ Fin 4) : star (pPhiSg p) = pPhiSg p := by
  rcases pPhiSg_vals p with h | h <;> rw [h] <;> simp
private lemma pPhiSg_pSw (p : ℕ →₀ Fin 4) : pPhiSg (pSw p) = pPhiSg p := by
  have hq : ∀ q : Fin 4, qbPhiSg (qbSw q) = qbPhiSg q := fun q => by fin_cases q <;> rfl
  rw [pPhiSg, Finsupp.prod_of_support_subset _ (pSw_support p) _ fun _ _ => rfl]
  simp_rw [pSw_apply, hq]; rfl
private lemma pPhiSg_update (p : ℕ →₀ Fin 4) (j : ℕ) (r : Fin 4) : pPhiSg (update p j r) = pPhiSg p
  * qbPhiSg (p j) * qbPhiSg r := by
  let S : Finset ℕ := insert j p.support; have h1 : pPhiSg p = ∏ m ∈ S, qbPhiSg (p m) :=
    Finsupp.prod_of_support_subset p (Finset.subset_insert j _) _ fun _ _ => rfl
  have h2 : pPhiSg (update p j r) = ∏ m ∈ S, qbPhiSg (update p j r m) :=
    Finsupp.prod_of_support_subset _ (fun m hm => by
      by_cases hmj : m = j
      · exact hmj ▸ mem_insert_self j _
      · exact mem_insert_of_mem (Finsupp.mem_support_iff.mpr
          (by simpa [update_apply, hmj] using Finsupp.mem_support_iff.mp hm)))
      _ fun _ _ => rfl
  rw [h1, h2, ← Finset.prod_erase_mul _ _ (mem_insert_self j p.support), ← Finset.prod_erase_mul S
    (fun m => qbPhiSg (p m)) (mem_insert_self j p.support), show ∏ m ∈ S.erase j, qbPhiSg (update p
    j r m) = ∏ m ∈ S.erase j, qbPhiSg (p m) from prod_congr rfl fun m hm => by simp [update_apply,
    Finset.ne_of_mem_erase hm], show update p j r j = r by simp, mul_assoc (∏ m ∈ S.erase j, _),
    show qbPhiSg (p j) * qbPhiSg (p j) = 1 from (show ∀ q : Fin 4, qbPhiSg q * qbPhiSg q = 1 from
    fun q => by fin_cases q <;> simp [qbPhiSg]) (p j), mul_one]
private noncomputable def dOmega : L2 (DIdx Rot) := l2e (1, 0)
private noncomputable def dTau (step : Rot) : Equiv.Perm (DIdx Rot) where
  toFun x := (orbAct (dihTh (-dqOf step x.2)) x.1⁻¹, pSw x.2)
  invFun x := (orbAct (dihTh (-dqOf step x.2)) x.1⁻¹, pSw x.2)
  left_inv := fun ⟨w, p⟩ => Prod.ext (by dsimp only; rw [dqOf_pSw, neg_neg, map_inv, ← orbAct_mul, ←
    dihTh_add, add_neg_cancel, dihTh_zero, orbAct_one, inv_inv]) (pSw_invol p)
  right_inv := fun ⟨w, p⟩ => Prod.ext (by dsimp only; rw [dqOf_pSw, neg_neg, map_inv, ← orbAct_mul,
    ←
    dihTh_add, add_neg_cancel, dihTh_zero, orbAct_one, inv_inv]) (pSw_invol p)
private noncomputable def dPhiPerm : Equiv.Perm (DIdx Rot) where
  toFun x := (orbAct dihA x.1, pSw x.2)
  invFun x := (orbAct dihA x.1, pSw x.2)
  left_inv := fun ⟨w, p⟩ =>
    Prod.ext (by dsimp only; rw [← orbAct_mul, dihA_mul_dihA, orbAct_one]) (pSw_invol p)
  right_inv := fun ⟨w, p⟩ =>
    Prod.ext (by dsimp only; rw [← orbAct_mul, dihA_mul_dihA, orbAct_one]) (pSw_invol p)
private noncomputable def dPhi : DOp Rot := pOp dPhiPerm (fun x => dchi x.1 * pPhiSg x.2)
    (fun x => by rw [norm_mul, show ‖dchi x.1‖ = 1 from fchi_norm _ x.1, pPhiSg_norm, one_mul])
private lemma dPhi_star : star (dPhi : DOp Rot) = dPhi := by
  dsimp only [dPhi]; rw [permOp_star]; refine l2_op_ext fun x => ?_; simp only [permOp_l2e]; congr 1
  change star (dchi (orbAct dihA x.1) * pPhiSg (pSw x.2)) = dchi x.1 * pPhiSg x.2
  rw [dchi_act, pPhiSg_pSw, star_mul, show star (dchi x.1) = dchi x.1 from fchi_star _ x.1,
    pPhiSg_star, mul_comm]
private lemma dPhi_omega : (dPhi : DOp Rot) dOmega = dOmega := by
  dsimp only [dPhi, dOmega]; rw [permOp_l2e]; simp [dPhiPerm, pSw_zero, pPhiSg]
private noncomputable def dL0 (w : DGamma Rot) : DOp Rot :=
  pOp (prodCongr (mulLeft w) (Equiv.refl _)) (fun _ => 1) (fun _ => norm_one)
private noncomputable def dLTh (r : Rot) : DOp Rot := pOp (prodCongr (fmapEquiv (orbPerm (dihTh
  r))) (Equiv.refl _)) (fun _ => 1) (fun _ => norm_one)
private noncomputable def dR0 (step : Rot) (w : DGamma Rot) : DOp Rot := pOp
  { toFun := fun x => (x.1 * orbAct (dihTh (dqOf step x.2)) w, x.2)
    invFun := fun x => (x.1 * orbAct (dihTh (dqOf step x.2)) w⁻¹, x.2)
    left_inv := fun _ => by simp, right_inv := fun _ => by simp }
    (fun _ => 1) (fun _ => norm_one)
omit [AddCommGroup Rot] in
private lemma dL0_star (w : DGamma Rot) : star (dL0 w) = dL0 w⁻¹ := by
  dsimp only [dL0]; rw [permOp_star]; exact l2_op_ext fun _ => by simp [permOp_l2e]
private lemma dLTh_star (r : Rot) : star (dLTh r) = dLTh (-r) := by
  dsimp only [dLTh]; rw [permOp_star]; refine l2_op_ext fun x => ?_
  simp only [permOp_l2e, star_one, one_smul]; have hinv : (dihTh r)⁻¹ = dihTh (-r) := rfl
  have hp : (orbPerm (dihTh r)).symm = orbPerm (dihTh (-r)) := by
    ext y; cases y with | none => rfl | some _ => simp [orbPerm, hinv]
  exact congr_arg l2e (Prod.ext (by change fmap (orbPerm (dihTh r)).symm x.1 = _; rw [hp]; rfl) rfl)
private lemma dR0_star (step : Rot) (w : DGamma Rot) : star (dR0 step w) = dR0 step w⁻¹ := by
  dsimp only [dR0]; rw [permOp_star]; exact l2_op_ext fun _ => by simp [permOp_l2e]
private noncomputable def dSplit1 {Rot : Type} (j : ℕ) : DIdx Rot ≃ (DGamma Rot × { p : ℕ →₀ Fin 4
  // p j = 0 }) × Fin 4 := (prodCongr (Equiv.refl _) (finsuppSplitAt j)).trans (Equiv.prodAssoc _ _
  _).symm
private noncomputable def dM (j : ℕ) (u v : Bool) : DOp Rot := fOp (dSplit1 j) (qbLM u v)
private noncomputable def dK (step : Rot) (j : ℕ) (u v : Bool) : DOp Rot :=
  dLTh ((sgnPow j * (bval v - bval u)) • step) * dM j u v
private noncomputable def dRQ (j : ℕ) (u v : Bool) : DOp Rot := fOp (dSplit1 j) (qbRM u v)
omit [AddCommGroup Rot] in
private lemma dM_l2e (j : ℕ) (u v : Bool) (w : DGamma Rot) (p : ℕ →₀ Fin 4) : dM j u v (l2e (w, p))
  = ∑ r : Fin 4, qbLM u v r (p j) • l2e (w, update p j r) := by
  let a : DGamma Rot × { q : ℕ →₀ Fin 4 // q j = 0 } := (w, ⟨update p j 0, by simp⟩)
  have hs : ∀ r, (dSplit1 j).symm (a, r) = (w, update p j r) := fun r => Prod.ext rfl (by
    ext m; by_cases h : m = j <;> simp [dSplit1, finsuppSplitAt, a, update_apply, h])
  have h0 : (w, p) = (dSplit1 j).symm (a, p j) := by
    rw [hs]; exact Prod.ext rfl (by ext m; by_cases hm : m = j <;> simp [hm])
  conv_lhs => rw [h0]
  dsimp only [dM]; rw [fiberOp_l2e]; simp_rw [hs]
omit [AddCommGroup Rot] in
private lemma dRQ_l2e (j : ℕ) (u v : Bool) (w : DGamma Rot) (p : ℕ →₀ Fin 4) : dRQ j u v (l2e (w,
  p)) = ∑ r : Fin 4, qbRM u v r (p j) • l2e (w, update p j r) := by
  let a : DGamma Rot × { q : ℕ →₀ Fin 4 // q j = 0 } := (w, ⟨update p j 0, by simp⟩)
  have hs : ∀ r, (dSplit1 j).symm (a, r) = (w, update p j r) := fun r => Prod.ext rfl (by
    ext m; by_cases h : m = j <;> simp [dSplit1, finsuppSplitAt, a, update_apply, h])
  have h0 : (w, p) = (dSplit1 j).symm (a, p j) := by
    rw [hs]; exact Prod.ext rfl (by ext m; by_cases hm : m = j <;> simp [hm])
  conv_lhs => rw [h0]
  dsimp only [dRQ]; rw [fiberOp_l2e]; simp_rw [hs]
omit [AddCommGroup Rot] in
private lemma dM_star (j : ℕ) (u v : Bool) : star (dM (Rot := Rot) j u v) = dM j v u := by
  simp only [dM, fiberOp_star]; apply congr_arg; funext r s; exact qbLM_star u v r s
omit [AddCommGroup Rot] in
private lemma dRQ_star (j : ℕ) (u v : Bool) : star (dRQ (Rot := Rot) j u v) = dRQ j v u := by
  simp only [dRQ, fiberOp_star]; apply congr_arg; funext r s; exact qbRM_star u v r s
omit [AddCommGroup Rot] in
private lemma dM_mul_same (j : ℕ) (u₁ v₁ u₂ v₂ : Bool) : dM (Rot := Rot) j u₁ v₁ * dM j u₂ v₂ = if
  v₁ = u₂ then dM j u₁ v₂ else 0 := by
  simp only [dM, fiberOp_mul]
  split_ifs with h
  · apply congr_arg; funext r t; simp [qbLM_mul, h]
  · rw [← fiberOp_zero (dSplit1 j)]; apply congr_arg; funext r t; simp [qbLM_mul, h]
omit [AddCommGroup Rot] in
private lemma dM_id (j : ℕ) : dM (Rot := Rot) j false false + dM j true true = 1 := by
  simp only [dM, fiberOp_add, ← fiberOp_one (dSplit1 j)]; apply congr_arg; funext r s
  exact qbLM_id r s
omit [AddCommGroup Rot] in
private lemma dM_comm_ne {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) (u₁ v₁ u₂ v₂ : Bool) : dM (Rot := Rot) j₁ u₁ v₁
  * dM j₂ u₂ v₂ = dM j₂ u₂ v₂ * dM j₁ u₁ v₁ := l2_op_ext fun ⟨w, p⟩ => by
    change dM j₁ u₁ v₁ (dM j₂ u₂ v₂ (l2e (w, p))) = dM j₂ u₂ v₂ (dM j₁ u₁ v₁ (l2e (w, p)))
    simp only [dM_l2e, map_sum, map_smul, update_apply, hne, hne.symm, ↓reduceIte,
      smul_sum, smul_smul]
    rw [sum_comm]; exact usm fun _ => usm fun _ => by
      refine congr_arg₂ (· • ·) (mul_comm _ _)
        (congr_arg l2e (Prod.ext rfl (Finsupp.ext fun m => ?_)))
      by_cases h1 : m = j₁
      · subst h1; simp [Finsupp.coe_update, hne]
      · by_cases h2 : m = j₂
        · subst h2; simp [Finsupp.coe_update, hne.symm]
        · simp [Finsupp.coe_update, h1, h2]
omit [AddCommGroup Rot] in
private lemma dM_dRQ_comm (j₁ j₂ : ℕ) (u₁ v₁ u₂ v₂ : Bool) : dM (Rot := Rot) j₁ u₁ v₁ * dRQ j₂ u₂ v₂
  = dRQ j₂ u₂ v₂ * dM j₁ u₁ v₁ := by
  by_cases h : j₁ = j₂
  · subst h; simp only [dM, dRQ, fiberOp_mul]; apply congr_arg; funext r t
    exact qbLM_RM_comm u₁ v₁ u₂ v₂ r t
  · refine l2_op_ext fun ⟨w, p⟩ => ?_
    change dM j₁ u₁ v₁ (dRQ j₂ u₂ v₂ (l2e (w, p))) = dRQ j₂ u₂ v₂ (dM j₁ u₁ v₁ (l2e (w, p)))
    simp only [dM_l2e, dRQ_l2e, map_sum, map_smul, update_apply, h, Ne.symm h, ↓reduceIte,
      smul_sum, smul_smul]
    rw [sum_comm]; exact usm fun _ => usm fun _ => by
      refine congr_arg₂ (· • ·) (mul_comm _ _)
        (congr_arg l2e (Prod.ext rfl (Finsupp.ext fun m => ?_)))
      by_cases h1 : m = j₁
      · subst h1; simp [Finsupp.coe_update, h]
      · by_cases h2 : m = j₂
        · subst h2; simp [Finsupp.coe_update, Ne.symm h]
        · simp [Finsupp.coe_update, h1, h2]
omit [AddCommGroup Rot] in
private lemma dM_dL0_comm (j : ℕ) (u v : Bool) (w₀ : DGamma Rot) : dM j u v * dL0 w₀ = dL0 w₀ * dM j
  u v := l2_op_ext fun ⟨w, p⟩ => by
    change dM j u v (dL0 w₀ (l2e (w, p))) = dL0 w₀ (dM j u v (l2e (w, p)))
    simp [dL0, permOp_l2e, dM_l2e, map_sum, map_smul]
private lemma dM_dLTh_comm (j : ℕ) (u v : Bool) (r : Rot) : dM j u v * dLTh r = dLTh r * dM j u v :=
  l2_op_ext fun ⟨w, p⟩ => by
    change dM j u v (dLTh r (l2e (w, p))) = dLTh r (dM j u v (l2e (w, p)))
    simp [dLTh, permOp_l2e, dM_l2e, map_sum, map_smul]
private lemma dLTh_dRQ_comm (r : Rot) (j : ℕ) (u v : Bool) : dLTh r * dRQ j u v = dRQ j u v * dLTh r
  := l2_op_ext fun ⟨w, p⟩ => by
    change dLTh r (dRQ j u v (l2e (w, p))) = dRQ j u v (dLTh r (l2e (w, p)))
    simp [dLTh, permOp_l2e, dRQ_l2e, map_sum, map_smul]
omit [AddCommGroup Rot] in
private lemma dL0_dRQ_comm (w₀ : DGamma Rot) (j : ℕ) (u v : Bool) : dL0 w₀ * dRQ j u v = dRQ j u v *
  dL0 w₀ := l2_op_ext fun ⟨w, p⟩ => by
    change dL0 w₀ (dRQ j u v (l2e (w, p))) = dRQ j u v (dL0 w₀ (l2e (w, p)))
    simp [dL0, permOp_l2e, dRQ_l2e, map_sum, map_smul]
private lemma dL0_dR0_comm (step : Rot) (w₀ w₁ : DGamma Rot) : dL0 w₀ * dR0 step w₁ = dR0 step w₁ *
  dL0 w₀ := l2_op_ext fun ⟨w, p⟩ => by
    change dL0 w₀ (dR0 step w₁ (l2e (w, p))) = dR0 step w₁ (dL0 w₀ (l2e (w, p)))
    simp [dL0, dR0, permOp_l2e, mul_assoc]
private lemma dM_dR0_conj (step : Rot) (j : ℕ) (u v : Bool) (w₁ : DGamma Rot) : dM j u v * dR0 step
  w₁ = dR0 step (orbAct (dihTh (-((sgnPow j * (bval v - bval u)) • step))) w₁) * dM j u v :=
  l2_op_ext fun ⟨w, p⟩ => by
    change dM j u v (dR0 step w₁ (l2e (w, p))) = dR0 step _ (dM j u v (l2e (w, p)))
    rw [dR0, permOp_l2e, one_smul, dM_l2e, dM_l2e, map_sum]; refine usm fun r => ?_
    rw [map_smul, dR0]; by_cases h : qbLM u v r (p j) = 0
    · simp [h]
    · rw [permOp_l2e, one_smul]; dsimp only [Equiv.coe_fn_mk]
      rw [dqOf_update, qbLM_df h, add_sub_cancel_left, ← orbAct_mul, ← dihTh_add,
        add_neg_cancel_right]
private lemma dLTh_dR0_conj (step r : Rot) (w₁ : DGamma Rot) : dLTh r * dR0 step w₁ = dR0 step
  (orbAct (dihTh r) w₁) * dLTh r := l2_op_ext fun ⟨w, p⟩ => by
    change dLTh r (dR0 step w₁ (l2e (w, p))) = dR0 step _ (dLTh r (l2e (w, p)))
    simp only [dLTh, dR0, permOp_l2e, one_smul, fmapEquiv]
    exact congr_arg l2e (Prod.ext (by
      change orbAct (dihTh r) (w * _) = orbAct (dihTh r) w * _; dsimp only
      rw [map_mul, ← orbAct_mul, ← orbAct_mul, ← dihTh_add, ← dihTh_add]
      exact congr_arg _ (congr_arg (fun z => orbAct (dihTh z) w₁) (add_comm _ _))) rfl)
private lemma dK_dR0_comm (step : Rot) (j : ℕ) (u v : Bool) (w₁ : DGamma Rot) : dK step j u v * dR0
  step w₁ = dR0 step w₁ * dK step j u v := by
  dsimp only [dK]
  rw [mul_assoc, dM_dR0_conj, ← mul_assoc, dLTh_dR0_conj, ← orbAct_mul, ← dihTh_add,
    add_neg_cancel, dihTh_zero, orbAct_one, mul_assoc]
private lemma dK_star (step : Rot) (j : ℕ) (u v : Bool) : star (dK step j u v) = dK step j v u := by
  dsimp only [dK]; rw [star_mul, dM_star, dLTh_star, dM_dLTh_comm]
  congr 2; rw [← neg_smul]; congr 1; ring
private lemma dPhi_dL0_conj (w₀ : DGamma Rot) : dPhi * dL0 w₀ = (dchi w₀ • dL0 (orbAct dihA w₀)) *
  dPhi := l2_op_ext fun ⟨w, p⟩ => by
    change dPhi (dL0 w₀ (l2e (w, p))) = dchi w₀ • dL0 (orbAct dihA w₀) (dPhi (l2e (w, p)))
    simp only [dPhi, dL0, permOp_l2e, one_smul, map_smul, smul_smul]
    change (dchi (w₀ * w) * pPhiSg p) • l2e (orbAct dihA (w₀ * w), pSw p) = _
    rw [map_mul, map_mul, mul_assoc]; rfl
private lemma dPhi_dLTh_conj (r : Rot) : dPhi * dLTh r = dLTh (-r) * dPhi :=
  l2_op_ext fun ⟨w, p⟩ => by
    change dPhi (dLTh r (l2e (w, p))) = dLTh (-r) (dPhi (l2e (w, p)))
    simp only [dPhi, dLTh, permOp_l2e, one_smul, map_smul, fmapEquiv]
    change (dchi (orbAct (dihTh r) w) * pPhiSg p) • l2e (orbAct dihA (orbAct (dihTh r) w), pSw p) =
      (dchi w * pPhiSg p) • l2e (orbAct (dihTh (-r)) (orbAct dihA w), pSw p)
    rw [dchi_act, ← orbAct_mul, ← orbAct_mul, dihA_mul_dihTh]
private lemma dPhi_dM_conj (j : ℕ) (u v : Bool) : (dPhi : DOp Rot) * dM j u v = dM j (!u) (!v) *
  dPhi := l2_op_ext fun ⟨w, p⟩ => by
    change dPhi (dM j u v (l2e (w, p))) = dM j (!u) (!v) (dPhi (l2e (w, p)))
    simp only [dPhi, dM_l2e, permOp_l2e, map_sum, map_smul, smul_sum, smul_smul, dPhiPerm,
      Equiv.coe_fn_mk]
    rw [← Equiv.sum_comp qbSw]; refine usm fun r => ?_
    have hp : pSw (update p j (qbSw r)) = update (pSw p) j r :=
      Finsupp.ext fun m => by by_cases hm : m = j <;> simp [pSw_apply, hm, qbSw_invol]
    rw [hp, pPhiSg_update, ← qbLM_flip]
    refine congr_arg (· • l2e (orbAct dihA w, update (pSw p) j r)) ?_
    have hsw : ∀ q : Fin 4, qbPhiSg (qbSw q) = qbPhiSg q := fun q => by
      fin_cases q <;> simp [qbSw, qbPhiSg]
    simp only [pSw_apply, qbSw_invol, hsw]
    have hpm : ∀ q : Fin 4, qbPhiSg q = 1 ∨ qbPhiSg q = -1 := fun q => by
      fin_cases q <;> simp [qbPhiSg]
    rcases hpm (p j) with hq | hq <;> rw [hq] <;> ring
private lemma dPhi_dK_conj (step : Rot) (j : ℕ) (u v : Bool) : dPhi * dK step j u v = dK step j (!u)
  (!v) * dPhi := by
  dsimp only [dK]; rw [← mul_assoc, dPhi_dLTh_conj, mul_assoc, dPhi_dM_conj, ← mul_assoc]
  congr 2; rw [← neg_smul]; congr 1; cases u <;> cases v <;> simp [bval]
private def dRightSet (step : Rot) : Set (DOp Rot) :=
  { T | (∃ w : DGamma Rot, T = dR0 step w) ∨ (∃ (j : ℕ) (u v : Bool), T = dRQ j u v) }
private lemma dRightSet_star (step : Rot) : ∀ s ∈ dRightSet step, star s ∈ dRightSet step := by
  rintro s (⟨w, rfl⟩ | ⟨j, u, v, rfl⟩)
  · exact Or.inl ⟨w⁻¹, dR0_star step w⟩
  · exact Or.inr ⟨j, v, u, dRQ_star j u v⟩
private def dCommSet (step : Rot) (t : ℕ) : Set (DOp Rot) :=
  { T | T ∈ dRightSet step ∨ T = dPhi ∨ ∃ (j : ℕ) (u v : Bool), t ≤ j ∧ T = dM j u v }
private lemma dCommSet_star (step : Rot) (t : ℕ) : ∀ s ∈ dCommSet step t, star s ∈ dCommSet step t
  := by
  rintro s (hs | rfl | ⟨j, u, v, hj, rfl⟩)
  · exact Or.inl (dRightSet_star step s hs)
  · exact Or.inr (Or.inl dPhi_star)
  · exact Or.inr (Or.inr ⟨j, v, u, hj, dM_star j u v⟩)
private noncomputable def dQ (step : Rot) (t : ℕ) : VonNeumannAlgebra (L2 (DIdx Rot)) :=
  vnaOfComm (dCommSet step t) (dCommSet_star step t)
private noncomputable def dMInf (step : Rot) : VonNeumannAlgebra (L2 (DIdx Rot)) :=
  vnaOfComm (dRightSet step) (dRightSet_star step)
private lemma dQ_mono (step : Rot) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : dQ step t₁ ≤ dQ step t₂ :=
  vnaOfComm_anti fun _ hs => by
    rcases hs with hs | rfl | ⟨j, u, v, hj, rfl⟩
    · exact Or.inl hs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨j, u, v, h.trans hj, rfl⟩)
private lemma dQ_le_MInf (step : Rot) (t : ℕ) : dQ step t ≤ dMInf step := vnaOfComm_anti fun _ hs =>
  Or.inl hs
private noncomputable def dTr (T : DOp Rot) : ℂ := @inner ℂ (L2 (DIdx Rot)) _ dOmega (T dOmega)
private lemma dGNS (step : Rot) : (∀ T ∈ dMInf step, T dOmega = 0 → T = 0) ∧ (∀ t : ℕ,
  IsNormalTracialStateOn (dQ step t) dTr) := by
  have hRs : ∀ r ∈ (dMInf step).commutant, star r ∈ (dMInf step).commutant :=
    fun _ hr => vna_star hr
  have hsub : ∀ r ∈ dRightSet step, r ∈ (dMInf step).commutant :=
    fun _ hr => subset_commutant_vnaOfComm hr
  let Rqb : ℕ → Fin 4 → DOp Rot := fun j s => ∑ u : Bool, ∑ v : Bool, qbMat s u v • dRQ j u v
  have hRqb_mem : ∀ j s, Rqb j s ∈ (dMInf step).commutant := fun j s => sm_vna _ _ _ fun u _ =>
    sm_vna _ _ _ fun v _ => (dMInf step).commutant.smul_mem (hsub _ (Or.inr ⟨j, u, v, rfl⟩)) _
  have hRqb_star : ∀ j s, star (Rqb j s) = Rqb j (qbSw s) := fun j s => by
    simp only [Rqb, star_sum, star_smul, qbMat_real, dRQ_star]; rw [sum_comm]
    exact usm fun _ => usm fun _ => by rw [qbMat_adj]
  have hRqb_act : ∀ j s w (p : ℕ →₀ Fin 4), p j = 0 → Rqb j s (l2e (w, p)) = l2e (w, update p j s)
    := fun j s w p hpj => by
    simp only [Rqb, sum_apply, smul_apply, dRQ_l2e, hpj, smul_sum, smul_smul]
    have hsw : (∑ u : Bool, ∑ v : Bool, ∑ r : Fin 4, (qbMat s u v * qbRM u v r 0) • l2e (w, update p
      j r)) = ∑ r : Fin 4, (∑ u : Bool, ∑ v : Bool, qbMat s u v * qbRM u v r 0) • l2e (w, update p j
      r) := by
      simp only [sum_bool, add_smul, sum_add_distrib]
    rw [hsw, sum_eq_single s]
    · rw [(qbRM_gen s).1, one_smul]
    · intro r _ hrs; rw [(qbRM_gen s).2 r hrs, zero_smul]
    · intro h; exact False.elim (h (mem_univ s))
  have hRqb_comm : ∀ j₁ j₂ s₁ s₂, j₁ ≠ j₂ → Rqb j₁ s₁ * Rqb j₂ s₂ = Rqb j₂ s₂ * Rqb j₁ s₁ := fun j₁
    j₂ s₁ s₂ hne => by
    have hd : ∀ u₁ v₁ u₂ v₂ : Bool, (qbMat s₁ u₁ v₁ • dRQ (Rot := Rot) j₁ u₁ v₁) * (qbMat s₂ u₂ v₂ •
      dRQ j₂ u₂ v₂) = (qbMat s₂ u₂ v₂ • dRQ j₂ u₂ v₂) * (qbMat s₁ u₁ v₁ • dRQ j₁ u₁ v₁) := by
      intro u₁ v₁ u₂ v₂; rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_smul, mul_comm (qbMat s₁ u₁ v₁)]
      refine congr_arg _ (l2_op_ext fun ⟨w₁, p₁⟩ => ?_)
      change dRQ j₁ u₁ v₁ (dRQ j₂ u₂ v₂ (l2e (w₁, p₁))) = dRQ j₂ u₂ v₂ (dRQ j₁ u₁ v₁ (l2e (w₁, p₁)))
      simp only [dRQ_l2e, map_sum, map_smul, update_apply, hne, hne.symm, ↓reduceIte,
        smul_sum, smul_smul]
      rw [sum_comm]; exact usm fun _ => usm fun _ => by
        refine congr_arg₂ (· • ·) (mul_comm _ _)
          (congr_arg l2e (Prod.ext rfl (Finsupp.ext fun m => ?_)))
        by_cases h1 : m = j₁
        · subst h1; simp [Finsupp.coe_update, hne]
        · by_cases h2 : m = j₂
          · subst h2; simp [Finsupp.coe_update, hne.symm]
          · simp [Finsupp.coe_update, h1, h2]
    dsimp only [Rqb]; simp only [sum_bool, add_mul, mul_add, hd]; abel
  have hreach : ∀ x : DIdx Rot, ∃ R ∈ (dMInf step).commutant, R dOmega = l2e (dTau step x) ∧ (star
    R) dOmega = l2e x := fun ⟨w, p⟩ => by
    obtain ⟨Q, hQ, _, hQw⟩ := gns_finsupp_prod (dMInf step).commutant qbSw rfl qbSw_invol Rqb
      hRqb_mem hRqb_star (fun h s₁ s₂ => hRqb_comm _ _ s₁ s₂ h) (fun w q => l2e (w, q))
      (fun j w q s h => hRqb_act j s w q h) p
    refine ⟨dR0 step w⁻¹ * Q, (dMInf step).commutant.mul_mem (hsub _ (Or.inl ⟨w⁻¹, rfl⟩)) hQ,
      ?_, ?_⟩
    · change dR0 step w⁻¹ (Q dOmega) = _; rw [dOmega, (hQw 1).1, dR0, permOp_l2e, one_smul]
      exact congr_arg l2e (Prod.ext (by
        change 1 * orbAct (dihTh (dqOf step (pSw p))) w⁻¹ = _; rw [one_mul, dqOf_pSw]; rfl) rfl)
    · rw [star_mul, dR0_star, inv_inv]; change (star Q) (dR0 step w dOmega) = _
      rw [show dR0 step w dOmega = l2e (w, 0) by
        simp [dOmega, dR0, permOp_l2e, dqOf_zero, dihTh_zero, orbAct_one], (hQw w).2]
  have hMge : dMInf step ≤ vnaOfComm (↑(dMInf step).commutant : Set _) hRs :=
    fun T hT _ hr => (mem_commutant_iff.mp hr) T hT
  have hgns := gns_tracial_and_sep ((1, 0) : DIdx Rot) (dTau step) (dTau step).left_inv
    (↑(dMInf step).commutant) hRs hreach
  exact ⟨fun T hT => hgns.2.1 T (hMge hT),
    fun t => hgns.2.2 (dQ step t) fun T hT => hMge (dQ_le_MInf step t hT)⟩
private noncomputable def dSymL (w : DGamma Rot) : DOp Rot := dL0 w + dchi w • dL0 (orbAct dihA w)
private lemma dSymL_mem (step : Rot) (w : DGamma Rot) : dSymL w ∈ dQ step 0 := by
  rintro s ((⟨w₁, rfl⟩ | ⟨j, u, v, rfl⟩) | rfl | ⟨j, u, v, _, rfl⟩)
  · simp [dSymL, mul_add, add_mul, dL0_dR0_comm]
  · simp [dSymL, mul_add, add_mul, dL0_dRQ_comm]
  · simp only [dSymL, mul_add, add_mul, mul_smul_comm, dPhi_dL0_conj, dchi_act,
      ← orbAct_mul, dihA_mul_dihA, orbAct_one, smul_smul,
      show dchi w * dchi w = 1 from fchi_mul_self _ w, one_smul, smul_mul_assoc]
    exact add_comm _ _
  · simp [dSymL, mul_add, add_mul, dM_dL0_comm]
private noncomputable def dLam (step : Rot) (t : ℕ) : Fin 4 → DOp Rot
  | 0 => 1
  | 1 => dL0 dg0 * (dM t false false - dM t true true)
  | 2 => dK step t false true + dK step t true false
  | 3 => dL0 dg0 * (dK step t false true - dK step t true false)
private lemma dLam_mem (step : Rot) (t : ℕ) (i : Fin 4) : dLam step t i ∈ dQ step (t + 1) := by
  have hdK_R : ∀ u v : Bool, ∀ s ∈ dRightSet step, s * dK step t u v = dK step t u v * s := by
    rintro u v s (⟨w₁, rfl⟩ | ⟨j, u', v', rfl⟩)
    · exact (dK_dR0_comm step t u v w₁).symm
    · dsimp only [dK]; rw [← mul_assoc, ← dLTh_dRQ_comm, mul_assoc, ← dM_dRQ_comm, ← mul_assoc]
  have hdK_M : ∀ u v u' v' : Bool, ∀ j, t + 1 ≤ j → dM j u' v' * dK step t u v = dK step t u v * dM
    j u' v' := fun u v u' v' j hj => by
    dsimp only [dK]; rw [← mul_assoc, dM_dLTh_comm, mul_assoc, dM_comm_ne (by omega), ← mul_assoc]
  have hdM_R0 : ∀ u : Bool, ∀ w₁, dR0 step w₁ * dM t u u = dM t u u * dR0 step w₁ :=
    fun u w₁ => by simpa [dihTh_zero, orbAct_one] using (dM_dR0_conj step t u u w₁).symm
  have hPg0 : dPhi * dL0 (dg0 : DGamma Rot) = -(dL0 dg0 * dPhi) := by
    rw [dPhi_dL0_conj, dchi_dg0, orbAct_dg0, neg_one_smul, neg_mul]
  fin_cases i
  · exact (dQ step (t + 1)).one_mem
  · have hbr : ∀ s : DOp Rot, (s * dL0 dg0 = dL0 dg0 * s) → (∀ u, s * dM t u u = dM t u u * s) → s *
      dLam step t 1 = dLam step t 1 * s := fun s h1 h2 => by
      dsimp only [dLam]; rw [← mul_assoc, h1, mul_assoc, mul_sub, h2, h2, ← sub_mul, ← mul_assoc]
    rintro s ((⟨w₁, rfl⟩ | ⟨j, u', v', rfl⟩) | rfl | ⟨j, u', v', hj, rfl⟩)
    · exact hbr _ (dL0_dR0_comm step dg0 w₁).symm fun u => hdM_R0 u w₁
    · exact hbr _ (dL0_dRQ_comm dg0 j u' v').symm fun u =>
        (dM_dRQ_comm (Rot := Rot) t j u u u' v').symm
    · dsimp only [dLam]
      rw [← mul_assoc, hPg0, neg_mul, mul_assoc, mul_sub, dPhi_dM_conj, dPhi_dM_conj,
        Bool.not_false, Bool.not_true, ← sub_mul, ← mul_assoc, neg_eq_iff_add_eq_zero,
        ← add_mul, ← mul_add, sub_add_sub_cancel', sub_self, mul_zero, zero_mul]
    · have hne : j ≠ t := Nat.ne_of_gt hj
      exact hbr _ (dM_dL0_comm j u' v' dg0) fun u => dM_comm_ne hne u' v' u u
  · rintro s (hs | rfl | ⟨j, u', v', hj, rfl⟩)
    · simp only [dLam, mul_add, add_mul, hdK_R _ _ s hs]
    · simp only [dLam, mul_add, add_mul, dPhi_dK_conj, Bool.not_false, Bool.not_true, add_comm]
    · simp only [dLam, mul_add, add_mul, hdK_M _ _ u' v' j hj]
  · rintro s (hs | rfl | ⟨j, u', v', hj, rfl⟩)
    · have hg0 : s * dL0 dg0 = dL0 dg0 * s := by
        rcases hs with ⟨w₁, rfl⟩ | ⟨j, u', v', rfl⟩
        · exact (dL0_dR0_comm step dg0 w₁).symm
        · exact (dL0_dRQ_comm dg0 j u' v').symm
      dsimp only [dLam]; rw [← mul_assoc, hg0, mul_assoc, mul_sub, hdK_R _ _ s hs, hdK_R _ _ s hs,
        ← sub_mul, ← mul_assoc]
    · dsimp only [dLam]
      rw [← mul_assoc, hPg0, neg_mul, mul_assoc, mul_sub, dPhi_dK_conj, dPhi_dK_conj,
        Bool.not_false, Bool.not_true, ← sub_mul, ← mul_assoc, neg_eq_iff_add_eq_zero,
        ← add_mul, ← mul_add, sub_add_sub_cancel', sub_self, mul_zero, zero_mul]
    · dsimp only [dLam]; rw [← mul_assoc, dM_dL0_comm, mul_assoc, mul_sub, hdK_M _ _ u' v' j hj,
        hdK_M _ _ u' v' j hj, ← sub_mul, ← mul_assoc]
private noncomputable def dE (t : ℕ) (T : DOp Rot) : DOp Rot :=
  ((2⁻¹ : ℝ) : ℂ) • ∑ p : Bool × Bool, star (dM t p.1 p.2) * T * dM t p.1 p.2
private lemma dE_tr (step : Rot) (t : ℕ) {T : DOp Rot} (hT : T ∈ dQ step (t + 1)) : dTr (dE t T) =
  dTr T := by
  have hMR : ∀ u v, dM (Rot := Rot) t u v dOmega = dRQ t u v dOmega := fun u v => by
    simp [dOmega, dM_l2e, dRQ_l2e, qbLM_RM_zero]
  have hRs : ∑ u, ∑ v, dRQ (Rot := Rot) t v u * dRQ t u v = (2 : ℂ) • 1 := by
    have hm : ∀ u v, dRQ (Rot := Rot) t v u * dRQ t u v = dRQ t u u := fun u v => by
      simp only [dRQ, fiberOp_mul]; apply congr_arg; funext r s
      simp_rw [← qbRM_star u v r, qbRM, qbMat_parseval]
      cases u <;> cases v <;> simp [qbIP, qbMat_conj]
    have hid : dRQ (Rot := Rot) t false false + dRQ t true true = 1 := by
      simp only [dRQ, fiberOp_add, ← fiberOp_one (dSplit1 t)]; apply congr_arg; funext r s
      rw [← qbMat_orthonorm r s]; simp only [qbRM, qbIP, sum_bool, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, mul_zero, add_zero, zero_add]; ring
    simp only [sum_bool, hm, two_smul, ← hid]; abel
  have htm : ∀ u v, @inner ℂ (L2 (DIdx Rot)) _ dOmega (dM t v u (T (dM t u v dOmega))) = @inner ℂ _
    _ dOmega (T (dRQ t v u (dRQ t u v dOmega))) := fun u v => by
    rw [← dM_star, l2_adj_r, hMR, ← l2_adj_r,
      dRQ_star, ← cmul _ T, hT _ (Or.inl (Or.inr ⟨t, v, u, rfl⟩))]
    rfl
  have hd : dTr (dE t T) = ((2⁻¹ : ℝ) : ℂ) * ∑ u, ∑ v, @inner ℂ _ _ dOmega (dM t v u (T (dM t u v
    dOmega))) := by
    simp only [dTr, dE, sum_prod_type, dM_star, smul_apply, sum_apply, cmul,
      inner_smul_right, inner_sum]
  rw [hd]; simp only [htm, ← inner_sum]
  have hts : (∑ u, ∑ v, T (dRQ t v u (dRQ t u v dOmega))) = T (((∑ u, ∑ v, dRQ t v u * dRQ t u v) :
    DOp Rot) dOmega) := by
    simp only [sum_bool, add_apply, map_add, cmul]
  rw [hts, hRs, smul_apply, one_apply_eq_self,
    map_smul, inner_smul_right]; change ((2⁻¹ : ℝ) : ℂ) * ((2 : ℂ) * dTr T) = dTr T
  push_cast; ring
private lemma dE_condExp (step : Rot) (t : ℕ) : IsConditionalExpectation (dQ step t) (dQ step (t +
  1)) (dE t) ∧ ∀ T ∈ dQ step (t + 1), dTr (dE t T) = dTr T := by
  have h1 : ((2⁻¹ : ℝ) : ℂ) • ∑ p : Bool × Bool, star (dM (Rot := Rot) t p.1 p.2) * dM t p.1 p.2 = 1
    := by
    simp only [dM_star, sum_prod_type, sum_bool, dM_mul_same, ↓reduceIte,
      add_comm (dM t true true), dM_id, ← two_smul ℂ, smul_smul]; push_cast; norm_num
  have h1' : ((2⁻¹ : ℝ) : ℂ) • ∑ p : Bool × Bool, dM (Rot := Rot) t p.1 p.2 * star (dM t p.1 p.2) =
    1 := by
    simp only [dM_star, sum_prod_type, sum_bool, dM_mul_same, ↓reduceIte, ← two_smul ℂ, ← smul_add,
      add_comm (dM t true true), dM_id, smul_smul]; push_cast; norm_num
  have hmap : ∀ T ∈ dQ step (t + 1), dE t T ∈ dQ step t := fun T hT s hs => by
    simp only [dE, dM_star, sum_prod_type, mul_smul_comm, smul_mul_assoc,
      mul_sum, sum_mul]; refine congr_arg _ ?_
    rcases hs with (⟨w₁, rfl⟩ | ⟨j, u', v', rfl⟩) | rfl | ⟨j, u', v', hj, rfl⟩
    · refine usm fun u => usm fun v => ?_
      have h1' := dM_dR0_conj step t v u (orbAct (dihTh (-((sgnPow t * (bval v - bval u)) • step)))
        w₁)
      rw [show -((sgnPow t * (bval u - bval v)) • step) = (sgnPow t * (bval v - bval u)) • step by
        rw [← neg_smul]; congr 1; ring, ← orbAct_mul, ← dihTh_add, add_neg_cancel, dihTh_zero,
        orbAct_one] at h1'
      rw [← mul_assoc, ← mul_assoc, ← h1', mul_assoc (dM t v u), hT _ (Or.inl (Or.inl ⟨_, rfl⟩)),
        mul_assoc (dM t v u), mul_assoc T, ← dM_dR0_conj]; simp only [mul_assoc]
    · exact usm fun u => usm fun v => by
        rw [← mul_assoc, ← mul_assoc, ← dM_dRQ_comm, mul_assoc (dM t v u), hT _ (Or.inl (Or.inr ⟨j,
          u', v', rfl⟩)), mul_assoc (dM t v u), mul_assoc T, ← dM_dRQ_comm]; simp only [mul_assoc]
    · have ht : ∀ u v, dPhi * (dM t v u * T * dM t u v) = dM t (!v) (!u) * T * dM t (!u) (!v) * dPhi
        := fun u v => by
        rw [← mul_assoc, ← mul_assoc, dPhi_dM_conj, mul_assoc (dM t (!v) (!u)),
          hT _ (Or.inr (Or.inl rfl)), mul_assoc (dM t (!v) (!u)), mul_assoc T, dPhi_dM_conj]
        simp only [mul_assoc]
      simp only [ht, sum_bool, Bool.not_false, Bool.not_true]; abel
    · by_cases hjt : j = t
      · subst hjt; trans ∑ u, dM j u' u * T * dM j u v'
        · exact usm fun u => by
            rw [usum_single v' (fun v h => by
              rw [← mul_assoc, ← mul_assoc, dM_mul_same, if_neg h.symm, zero_mul, zero_mul]), ←
                mul_assoc, ← mul_assoc, dM_mul_same, if_pos rfl]
        · symm; exact usm fun u => by
            rw [usum_single u' (fun v h => by
              rw [mul_assoc, dM_mul_same, if_neg h, mul_zero]),
              mul_assoc, dM_mul_same, if_pos rfl]
      · exact usm fun u => usm fun v => by
          rw [← mul_assoc, ← mul_assoc, dM_comm_ne hjt, mul_assoc (dM t v u),
            hT _ (Or.inr (Or.inr ⟨j, u', v', by omega, rfl⟩)), mul_assoc (dM t v u), mul_assoc T,
            dM_comm_ne hjt]; simp only [mul_assoc]
  exact ⟨kraus_isCondExp (dQ_mono step t.le_succ) (fun p : Bool × Bool => dM t p.1 p.2) 2⁻¹
    (by norm_num) h1 h1' hmap (fun a ha p => ha _ (Or.inr (Or.inr ⟨t, p.1, p.2, le_rfl, rfl⟩))),
    fun _ hT => dE_tr step t hT⟩
private noncomputable def dEj (t : ℕ) : DOp Rot :=
  ((2⁻¹ : ℝ) : ℂ) • ∑ u : Bool, ∑ v : Bool, dM t u v * dM (t + 1) u v
private lemma dQ_vec_support (step : Rot) {T : DOp Rot} (hR : T ∈ dMInf step) (j : ℕ) (hM : ∀ u v,
  dM j u v * T = T * dM j u v) (w : DGamma Rot) (p : ℕ →₀ Fin 4) (hpj : p j ≠ 0) : (T dOmega) (w, p)
  = 0 := by
  have hcoeff : ∀ (u v : Bool) (r : Fin 4), ∑ s : Fin 4, qbLM u v r s * (T dOmega) (w, update p j s)
    = ∑ s : Fin 4, qbRM u v r s * (T dOmega) (w, update p j s) := fun u v r => by
    have h1 := congr_arg (· dOmega) (hM u v)
    have h2 := congr_arg (· dOmega) (hR _ (Or.inr ⟨j, u, v, rfl⟩))
    have h3 : dM (Rot := Rot) j u v dOmega = dRQ j u v dOmega := by
      simp only [dOmega, dM_l2e, dRQ_l2e, Finsupp.coe_zero, Pi.zero_apply, qbLM_RM_zero]
    have hcm : dM j u v (T dOmega) = dRQ j u v (T dOmega) := by
      change (dM (Rot := Rot) j u v * T) dOmega = (dRQ (Rot := Rot) j u v * T) dOmega
      rw [h1, h2]; exact congr_arg T h3
    have hc := congr_arg (fun ξ : L2 (DIdx Rot) => ξ (w, update p j r)) hcm
    have hsp : (dSplit1 j (w, update p j r)).2 = r := by simp [dSplit1, finsuppSplitAt]
    have hsy : ∀ s, (dSplit1 j).symm ((dSplit1 j (w, update p j r)).1, s) = (w, update p j s) := fun
      s => Prod.ext rfl (by ext m; by_cases hm : m = j <;> simp [dSplit1, finsuppSplitAt,
      update_apply, hm])
    simpa only [dM, dRQ, fiberOp_coeff, hsp, hsy] using hc
  have h1 : (T dOmega) (w, update p j 1) = 0 := by
    have h := hcoeff false true 2
    simp only [Fin.sum_univ_four, qbLM, qbRM, qbIP, sum_bool, qbMat] at h; norm_num at h
    exact (mul_eq_zero.mp (show (sqrt 2 : ℂ) * _ = 0 by
      linear_combination -h)).resolve_left csqrt2_ne
  have h2 : (T dOmega) (w, update p j 2) = 0 := by
    have h := hcoeff false false 2
    simp only [Fin.sum_univ_four, qbLM, qbRM, qbIP, sum_bool, qbMat] at h
    norm_num [← mul_assoc, csqrt2_sq] at h; linear_combination h
  have h3 : (T dOmega) (w, update p j 3) = 0 := by
    have h := hcoeff false false 3
    simp only [Fin.sum_univ_four, qbLM, qbRM, qbIP, sum_bool, qbMat] at h
    norm_num [← mul_assoc, csqrt2_sq] at h; linear_combination -h
  have hself : update p j (p j) = p := by ext m; by_cases hm : m = j <;> simp [hm]
  conv_lhs => rw [← hself]
  rcases h : p j with ⟨_ | _ | _ | _ | _, hn⟩
  · exact (hpj h).elim
  · exact h1
  · exact h2
  · exact h3
  · omega
private lemma dK_dEj_dK (step : Rot) (t : ℕ) (a : Bool) : dK step t (!a) a * dEj t * dK step t a
  (!a) = ((2⁻¹ : ℝ) : ℂ) • (dM (Rot := Rot) t (!a) (!a) * dM (t + 1) a a) := by
  have hne : t ≠ t + 1 := Nat.ne_of_lt (t.lt_succ_self)
  have hLTh_inv : ∀ r : Rot, dLTh (-r) * dLTh r = 1 := fun r => l2_op_ext fun ⟨w, p⟩ => by
    change dLTh (-r) (dLTh r (l2e (w, p))) = l2e (w, p)
    simp only [dLTh, permOp_l2e, one_smul, Equiv.prodCongr_apply]
    exact congr_arg (fun u => l2e (u, p)) ((orbAct_mul (dihTh (-r)) (dihTh r) w).symm.trans
      (by rw [← dihTh_add, neg_add_cancel, dihTh_zero, orbAct_one]))
  set r0 : Rot := (sgnPow t * (bval (!a) - bval a)) • step
  have hr : (sgnPow t * (bval a - bval (!a))) • step = -r0 := by
    dsimp only [r0]; rw [← neg_smul]; congr 1; ring
  have htm : ∀ u v : Bool, dLTh (-r0) * dM t (!a) a * (dM t u v * dM (t + 1) u v) * (dLTh r0 * dM t
    a (!a)) = if u = a ∧ v = a then dM (Rot := Rot) t (!a) (!a) * dM (t + 1) a a else 0 := fun u v
    => by
    have h1 : dM (Rot := Rot) t u v * (dM (t + 1) u v * dLTh r0) = dLTh r0 * (dM t u v * dM (t + 1)
      u v) := by
      rw [dM_dLTh_comm, ← mul_assoc, dM_dLTh_comm, mul_assoc]
    have hp : dM (Rot := Rot) t (!a) a * (dM t u v * dM (t + 1) u v) * dLTh r0 = dLTh r0 * (dM t
      (!a) a * (dM t u v * dM (t + 1) u v)) := by
      rw [mul_assoc (dM t (!a) a), mul_assoc (dM t u v), h1,
        ← mul_assoc (dM t (!a) a), dM_dLTh_comm, mul_assoc]
    have h2 : dLTh (-r0) * dM t (!a) a * (dM t u v * dM (t + 1) u v) * (dLTh r0 * dM t a (!a)) = (dM
      t (!a) a * dM t u v * dM t a (!a)) * dM (t + 1) u v := by
      rw [← mul_assoc _ (dLTh r0), mul_assoc (dLTh (-r0)), mul_assoc (dLTh (-r0)), hp,
        ← mul_assoc (dLTh (-r0)), hLTh_inv, one_mul, mul_assoc (dM t (!a) a),
        mul_assoc (dM t u v), dM_comm_ne hne.symm]
      simp only [mul_assoc]
    rw [h2, dM_mul_same]; cases a <;> cases u <;> cases v <;> simp [dM_mul_same]
  simp only [dK, dEj, hr, mul_smul_comm, smul_mul_assoc]; refine congr_arg (((2⁻¹ : ℝ) : ℂ) • ·) ?_
  simp only [mul_sum, sum_mul]
  have hrw : (∑ u : Bool, ∑ v : Bool, dLTh (-r0) * dM t (!a) a * (dM t u v * dM (t + 1) u v) * (dLTh
    r0 * dM t a (!a))) = ∑ u : Bool, ∑ v : Bool, if u = a ∧ v = a then dM (Rot := Rot) t (!a) (!a) *
    dM (t + 1) a a else 0 := usm fun u => usm fun v => htm u v
  rw [hrw]; cases a <;> simp
omit [AddCommGroup Rot] in
private lemma dStep_pull (t : ℕ) (z : DOp Rot) : ((4 : ℂ) • dE (t + 1) (z * dEj t)) * dEj t = z *
  dEj t := by
  have hc : ∀ p q r s : Bool, dM (Rot := Rot) (t + 1) p q * dM t r s = dM t r s * dM (t + 1) p q :=
    fun p q r s => dM_comm_ne (by omega) p q r s
  have ht : ∀ a b u₁ v₁ u₂ v₂ : Bool, dM (t + 1) b a * (z * (dM t u₁ v₁ * dM (t + 1) u₁ v₁)) * dM (t
    + 1) a b * (dM t u₂ v₂ * dM (t + 1) u₂ v₂) = if a = v₁ ∧ b = v₁ ∧ u₂ = v₁ then dM (t + 1) v₁ v₁
    * z * (dM t u₁ v₂ * dM (t + 1) u₁ v₂) else 0 := fun a b u₁ v₁ u₂ v₂ => by
    have hr : dM (t + 1) b a * (z * (dM t u₁ v₁ * dM (t + 1) u₁ v₁)) * dM (t + 1) a b * (dM t u₂ v₂
      * dM (t + 1) u₂ v₂) = dM (t + 1) b a * z * ((dM t u₁ v₁ * dM t u₂ v₂) * (dM (t + 1) u₁ v₁ * dM
      (t + 1) a b * dM (t + 1) u₂ v₂)) := by
      have h1 : (dM (Rot := Rot) (t + 1) u₁ v₁ * dM (t + 1) a b) * dM t u₂ v₂ = dM t u₂ v₂ * (dM (t
        + 1) u₁ v₁ * dM (t + 1) a b) := by
        rw [mul_assoc, hc, ← mul_assoc, hc, mul_assoc]
      calc dM (Rot := Rot) (t + 1) b a * (z * (dM t u₁ v₁ * dM (t + 1) u₁ v₁)) * dM (t + 1) a b *
            (dM t u₂ v₂ * dM (t + 1) u₂ v₂)
          = dM (t + 1) b a * z * (dM t u₁ v₁ * (((dM (t + 1) u₁ v₁ * dM (t + 1) a b) *
              dM t u₂ v₂) * dM (t + 1) u₂ v₂)) := by simp only [mul_assoc]
        _ = _ := by rw [h1]; simp only [mul_assoc]
    rw [hr]; simp only [dM_mul_same]
    cases a <;> cases b <;> cases v₁ <;> cases u₂ <;> simp [dM_mul_same, mul_assoc]
  simp only [dE, dEj, sum_prod_type, dM_star, smul_mul_assoc, mul_smul_comm, ← smul_sum, smul_smul]
  rw [show ((2⁻¹ : ℝ) : ℂ) * ((4 : ℂ) * (((2⁻¹ : ℝ) : ℂ) * ((2⁻¹ : ℝ) : ℂ))) =
    ((2⁻¹ : ℝ) : ℂ) by push_cast; norm_num]; congr 1
  trans (∑ a : Bool, dM (Rot := Rot) (t + 1) a a) * (z * ∑ u : Bool, ∑ v : Bool, dM t u v * dM (t +
    1) u v)
  · simp only [sum_bool, mul_add, add_mul, ht]
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
      add_zero, zero_add, mul_assoc]; abel
  · rw [sum_bool, add_comm, dM_id, one_mul]
omit [AddCommGroup Rot] in
private lemma dStep_E1e (t : ℕ) : dE (t + 1) (dEj (Rot := Rot) t) = ((4⁻¹ : ℝ) : ℂ) • 1 := by
  simp only [dE, dEj, sum_prod_type, dM_star, mul_smul_comm, smul_mul_assoc, ← smul_sum, smul_smul]
  have htm : ∀ a b u v : Bool, dM (Rot := Rot) (t + 1) b a * (dM t u v * dM (t + 1) u v) * dM (t +
    1) a b = if a = u ∧ v = a then dM t u v * dM (t + 1) b b else 0 := fun a b u v => by
    rw [← mul_assoc, dM_comm_ne (by omega : t + 1 ≠ t), mul_assoc (dM t u v), dM_mul_same]
    cases a <;> cases b <;> cases u <;> cases v <;> simp [mul_assoc, dM_mul_same]
  have hs : (∑ a : Bool, ∑ b : Bool, (dM (Rot := Rot) (t + 1) b a * ∑ u : Bool, ∑ v : Bool, dM t u v
    * dM (t + 1) u v) * dM (t + 1) a b) = 1 := by
    trans (dM (Rot := Rot) t false false + dM t true true) * (dM (t + 1) false false + dM (t + 1)
      true true)
    · simp only [sum_bool, mul_add, add_mul, htm, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, and_self, and_false, false_and, add_zero, zero_add]; abel
    · rw [dM_id, dM_id, mul_one]
  rw [hs]; congr 1; push_cast; norm_num
private lemma dLam_isBasis (step : Rot) (t : ℕ) : IsRightPimsnerPopaBasis (dQ step (t + 1)) (dEj t)
  (dLam step t) := by
  have hne : t ≠ t + 1 := by omega
  refine ⟨dLam_mem step t, ?_⟩
  have hg0_inv : dL0 (dg0 : DGamma Rot)⁻¹ * dL0 dg0 = 1 := l2_op_ext fun ⟨w, p⟩ => by
    change dL0 dg0⁻¹ (dL0 dg0 (l2e (w, p))) = l2e (w, p); simp [dL0, permOp_l2e]
  have hg0_e : star (dL0 (dg0 : DGamma Rot)) * dEj t * dL0 dg0 = dEj t := by
    have hc : dEj t * dL0 (dg0 : DGamma Rot) = dL0 dg0 * dEj t := by
      simp only [dEj, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum]
      exact congr_arg _ (usm fun _ => usm fun _ => by
        rw [mul_assoc, dM_dL0_comm, ← mul_assoc, dM_dL0_comm, mul_assoc])
    rw [dL0_star, mul_assoc, hc, ← mul_assoc, hg0_inv, one_mul]
  have h01 : star (dLam step t 0) * dEj t * dLam step t 0 + star (dLam step t 1) * dEj t * dLam step
    t 1 = dM t false false * dM (t + 1) false false + dM t true true * dM (t + 1) true true := by
    have h1 : star (dLam step t 1) * dEj t * dLam step t 1 = (dM t false false - dM t true true) *
      dEj t * (dM t false false - dM t true true) := by
      dsimp only [dLam]; rw [star_mul, star_sub, dM_star, dM_star]
      simp only [mul_assoc]; rw [← mul_assoc (dEj t), ← mul_assoc (star (dL0 dg0)),
        ← mul_assoc (star (dL0 dg0)), hg0_e]
    rw [show star (dLam step t 0) * dEj t * dLam step t 0 = dEj t by simp [dLam], h1]
    have hmt : ∀ a u v b : Bool, dM (Rot := Rot) t a a * (dM t u v * dM (t + 1) u v) * dM t b b = if
      a = u ∧ v = b then dM t u v * dM (t + 1) u v else 0 := fun a u v b => by
      rw [← mul_assoc, dM_mul_same, mul_assoc, dM_comm_ne hne.symm]; by_cases h1' : a = u
      · subst h1'; simp only [↓reduceIte, ← mul_assoc, dM_mul_same]
        by_cases h2' : v = b <;> simp [h2', dM_comm_ne hne]
      · simp [h1']
    dsimp only [dEj]; simp only [mul_smul_comm, smul_mul_assoc, ← smul_add]
    refine (congr_arg (((2⁻¹ : ℝ) : ℂ) • ·) (show _ = (2 : ℂ) • (dM (Rot := Rot) t false false * dM
      (t + 1) false false + dM t true true * dM (t + 1) true true) by
      simp only [sum_bool, sub_mul, mul_sub, add_mul, mul_add, hmt, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, two_smul]
      abel)).trans ?_
    rw [smul_smul, show ((2⁻¹ : ℝ) : ℂ) * 2 = 1 by push_cast; norm_num, one_smul]
  have h23 : star (dLam step t 2) * dEj t * dLam step t 2 + star (dLam step t 3) * dEj t * dLam step
    t 3 = dM t false false * dM (t + 1) true true + dM t true true * dM (t + 1) false false := by
    have h3 : star (dLam step t 3) * dEj t * dLam step t 3 = (dK step t true false - dK step t false
      true) * dEj t * (dK step t false true - dK step t true false) := by
      dsimp only [dLam]; rw [star_mul, star_sub, dK_star, dK_star]
      simp only [mul_assoc]; rw [← mul_assoc (dEj t), ← mul_assoc (star (dL0 dg0)),
        ← mul_assoc (star (dL0 dg0)), hg0_e]
    have h2 : star (dLam step t 2) * dEj t * dLam step t 2 = (dK step t true false + dK step t false
      true) * dEj t * (dK step t false true + dK step t true false) := by
      dsimp only [dLam]; rw [star_add, dK_star, dK_star]
    have hKe : ∀ a : Bool, dK step t (!a) a * dEj t * dK step t a (!a) = ((2⁻¹ : ℝ) : ℂ) • (dM (Rot
      := Rot) t (!a) (!a) * dM (t + 1) a a) := dK_dEj_dK step t
    rw [h2, h3, show (dK step t true false + dK step t false true) * dEj t * (dK step t false true +
      dK step t true false) + (dK step t true false - dK step t false true) * dEj t * (dK step t
      false true - dK step t true false) = (2 : ℂ) • (dK step t true false * dEj t * dK step t false
      true + dK step t false true * dEj t * dK step t true false) by
        simp only [add_mul, mul_add, sub_mul, mul_sub, two_smul]; abel,
      show dK step t true false * dEj t * dK step t false true =
        ((2⁻¹ : ℝ) : ℂ) • (dM t true true * dM (t + 1) false false) from hKe false,
      show dK step t false true * dEj t * dK step t true false =
        ((2⁻¹ : ℝ) : ℂ) • (dM t false false * dM (t + 1) true true) from hKe true]
    simp only [← smul_add, smul_smul]
    rw [show (2 : ℂ) * ((2⁻¹ : ℝ) : ℂ) = 1 by push_cast; norm_num, one_smul, add_comm]
  rw [Fin.sum_univ_four, show ∀ a b c d : DOp Rot,
    a + b + c + d = (a + b) + (c + d) by intros; abel, h01, h23]
  trans (dM (Rot := Rot) t false false + dM t true true) * (dM (t + 1) false false + dM (t + 1) true
    true)
  · simp only [add_mul, mul_add]; abel
  · rw [dM_id, dM_id, mul_one]
private lemma dStep_jones (step : Rot) (t : ℕ) : IsJonesBasicConstruction (dQ step t) (dQ step (t +
  1)) (dQ step (t + 2)) (dE t) (dEj t) ∧ (∀ x ∈ dQ step (t + 1), dTr (x * dEj t) = ((4⁻¹ : ℝ) : ℂ) *
  dTr x) ∧ IsRightPimsnerPopaBasis (dQ step (t + 1)) (dEj t) (dLam step t) := by
  have hne : t ≠ t + 1 := by omega
  have he_mem : dEj t ∈ dQ step (t + 2) := by
    rintro s ((⟨w₁, rfl⟩ | ⟨j, u', v', rfl⟩) | rfl | ⟨j, u', v', hj, rfl⟩)
    · simp only [dEj, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
      refine congr_arg _ (usm fun u => usm fun v => ?_)
      symm; rw [mul_assoc, dM_dR0_conj, ← mul_assoc, dM_dR0_conj, ← orbAct_mul, ← dihTh_add,
        ← neg_add, ← add_smul, ← add_mul, sgnPow_succ_add, zero_mul, zero_smul, neg_zero,
        dihTh_zero, orbAct_one, mul_assoc]
    · simp only [dEj, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
      exact congr_arg _ (usm fun _ => usm fun _ => by
        rw [← mul_assoc, ← dM_dRQ_comm, mul_assoc, ← dM_dRQ_comm, ← mul_assoc])
    · simp only [dEj, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
      have ht : ∀ u v : Bool, dPhi * (dM (Rot := Rot) t u v * dM (t + 1) u v) = dM t (!u) (!v) * dM
        (t + 1) (!u) (!v) * dPhi := fun u v => by
        rw [← mul_assoc, dPhi_dM_conj, mul_assoc, dPhi_dM_conj, ← mul_assoc]
      refine congr_arg _ ?_
      simp only [ht, sum_bool, Bool.not_false, Bool.not_true]; abel
    · simp only [dEj, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
      exact congr_arg _ (usm fun _ => usm fun _ => by
        rw [← mul_assoc, dM_comm_ne (by omega), mul_assoc, dM_comm_ne (by omega), ← mul_assoc])
  have hpair_mul : ∀ u₁ v₁ u₂ v₂ : Bool, (dM (Rot := Rot) t u₁ v₁ * dM (t + 1) u₁ v₁) * (dM t u₂ v₂
    * dM (t + 1) u₂ v₂) = if v₁ = u₂ then dM t u₁ v₂ * dM (t + 1) u₁ v₂ else 0 := fun u₁ v₁ u₂ v₂ =>
    by
    calc _ = (dM (Rot := Rot) t u₁ v₁ * dM t u₂ v₂) * (dM (t + 1) u₁ v₁ * dM (t + 1) u₂ v₂) := by
          rw [mul_assoc (dM t u₁ v₁), ← mul_assoc (dM (t + 1) u₁ v₁), dM_comm_ne hne.symm]
          simp only [mul_assoc]
      _ = _ := by simp only [dM_mul_same]; split_ifs <;> simp
  have he_star : star (dEj (Rot := Rot) t) = dEj t := by
    simp only [dEj, star_smul, star_sum, star_mul, dM_star, star_def, conj_ofReal,
      dM_comm_ne hne.symm]
    exact congr_arg _ sum_comm
  have he_sq : dEj (Rot := Rot) t * dEj t = dEj t := by
    dsimp only [dEj]; rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hs : (∑ a : Bool, ∑ b : Bool, dM (Rot := Rot) t a b * dM (t + 1) a b) * (∑ c : Bool, ∑ d :
      Bool, dM t c d * dM (t + 1) c d) = (2 : ℂ) • ∑ u : Bool, ∑ v : Bool, dM t u v * dM (t + 1) u v
      := by
      simp only [sum_bool, add_mul, mul_add, hpair_mul, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, add_zero, zero_add, two_smul]; abel
    rw [hs, smul_smul]; congr 1; push_cast; norm_num
  have he_comm : ∀ a ∈ dQ step t, dEj t * a = a * dEj t := fun a ha => by
    simp only [dEj, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum]
    exact congr_arg _ (usm fun u => usm fun v => by
      rw [mul_assoc, ha _ (Or.inr (Or.inr ⟨t + 1, u, v, by omega, rfl⟩)), ← mul_assoc,
        ha _ (Or.inr (Or.inr ⟨t, u, v, le_rfl, rfl⟩)), mul_assoc])
  have he_cov : ∀ x ∈ dQ step (t + 1), dEj t * x * dEj t = dE t x * dEj t := fun x hx => by
    have hx1 : ∀ u v, dM (t + 1) u v * x = x * dM (t + 1) u v := fun u v =>
      hx _ (Or.inr (Or.inr ⟨t + 1, u, v, le_rfl, rfl⟩))
    simp only [dEj, dE, sum_prod_type, dM_star, smul_mul_assoc, mul_smul_comm, smul_smul]
    refine congr_arg _ ?_
    have htL : ∀ u₁ v₁ u₂ v₂ : Bool, dM t u₁ v₁ * dM (t + 1) u₁ v₁ * x * (dM t u₂ v₂ * dM (t + 1) u₂
      v₂) = if v₁ = u₂ then (dM t u₁ v₁ * x * dM t v₁ v₂) * dM (t + 1) u₁ v₂ else 0 := fun u₁ v₁ u₂
      v₂ => by
        calc _ = dM t u₁ v₁ * x * dM t u₂ v₂ * (dM (t + 1) u₁ v₁ * dM (t + 1) u₂ v₂) := by
              rw [mul_assoc (dM t u₁ v₁), hx1, ← mul_assoc (dM t u₁ v₁), mul_assoc (dM t u₁ v₁ * x),
                ← mul_assoc (dM (t + 1) u₁ v₁), dM_comm_ne hne.symm]; simp only [mul_assoc]
          _ = _ := by rw [dM_mul_same]; split_ifs with h <;> simp [h]
    have htR : ∀ u v u₁ u₂ : Bool, (dM t v u * x * dM t u v) * (dM t u₁ u₂ * dM (t + 1) u₁ u₂) = if
      v = u₁ then (dM t u₁ u * x * dM t u u₂) * dM (t + 1) u₁ u₂ else 0 := fun u v u₁ u₂ => by
        rw [← mul_assoc, mul_assoc (dM t v u * x), dM_mul_same]; split_ifs with h <;> simp [h]
    simp only [sum_bool, add_mul, mul_add, htL, htR, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, add_zero, zero_add]; abel
  have hmark : ∀ x ∈ dQ step (t + 1), dTr (x * dEj t) = ((4⁻¹ : ℝ) : ℂ) * dTr x := fun x hx => by
      have hE1 := dE_condExp step (t + 1)
      rw [← hE1.2 _ ((dQ step (t + 2)).mul_mem (dQ_mono step (Nat.le_succ _) hx) he_mem),
        condExp_mul_left hE1.1 hx he_mem, dStep_E1e t, mul_smul_comm, mul_one,
        ((dGNS step).2 (t + 1)).2.2.1 _ _ hx]
  have he_sep : ∀ a ∈ dQ step t, a * dEj t = 0 → a = 0 := fun a ha h0 => by
    have hm := hmark _ (dQ_mono step (t.le_succ) ((dQ step t).mul_mem (vna_star ha) ha))
    rw [mul_assoc, h0, mul_zero, show dTr (Rot := Rot) 0 = 0 by simp [dTr]] at hm
    exact ((dGNS step).2 t).2.2.2.2.1 a ha ((mul_eq_zero.mp hm.symm).resolve_left (by norm_num))
  have hbasis := dLam_isBasis step t
  have hgen := basicConstruction_gen_of_pull (dQ_mono step (Nat.le_succ _)) he_mem hbasis fun z hz
    => ⟨(4 : ℂ) • dE (t + 1) (z * dEj t), (dQ step (t + 1)).smul_mem ((dE_condExp step (t +
    1)).1.2.1 _ ((dQ step (t + 2)).mul_mem hz he_mem)) _, dStep_pull t z⟩
  exact ⟨⟨(dE_condExp step t).1, dQ_mono step (Nat.le_succ _), he_mem, he_star, he_sq, he_comm,
    he_cov, he_sep, hgen⟩, hmark, hbasis⟩
private lemma dQ_comm_vanish (step θ : Rot) {T : DOp Rot} (hR : T ∈ dMInf step) (hL : ∀ n : ℕ, dL0
  (orbGen n (dihTh θ)) (T dOmega) + dL0 (orbGen n (dihTh θ * dihA)) (T dOmega) = dR0 step (orbGen n
  1) (T dOmega) + dR0 step (orbGen n dihA) (T dOmega)) : (∀ (w : DGamma Rot) (p : ℕ →₀ Fin 4), w ≠ 1
  → (T dOmega) (w, p) = 0) ∧ (∀ p : ℕ →₀ Fin 4, dqOf step p ≠ θ → (T dOmega) (1, p) = 0) := by
  have _ := hR
  have hw0 : ∀ (w : DGamma Rot) (p : ℕ →₀ Fin 4), w ≠ 1 → (T dOmega) (w, p) = 0 := fun w p hw => by
    let f : DGamma Rot → ℂ := fun u => (T dOmega) (u, p); set r := dqOf step p
    obtain ⟨N0, hi1, hi2⟩ := orb_fresh_inj hw; let z : Fin 3 → ℕ → DGamma Rot
      | 0, k => (orbGen (N0 + k) (dihTh θ))⁻¹ * w * orbGen (N0 + k) (dihTh r)
      | 1, k => (orbGen (N0 + k) (dihTh θ * dihA))⁻¹ * w * orbGen (N0 + k) (dihTh r)
      | 2, k => w * orbGen (N0 + k) (dihTh r) * (orbGen (N0 + k) (dihTh r * dihA))⁻¹
    have hf : Summable fun u => ‖T dOmega (u, p)‖ ^ 2 :=
      (l2_summable_sq (T dOmega)).comp_injective fun _ _ h => congr_arg Prod.fst h
    refine sq_summable_zero_of_inj_sum hf z (fun i => by
        fin_cases i
        exacts [hi1 _ _, hi1 _ _, hi2 _ _ fun h => Bool.noConfusion
          (congr_arg Prod.snd (mul_left_cancel (a := dihTh r) (by simpa using h)))]) fun k => ?_
    have hc := congr_arg (fun ξ : L2 (DIdx Rot) => ξ (w * orbGen (N0 + k) (dihTh r), p)) (hL (N0 +
      k))
    simp only [l2_add, dL0, dR0, permOp_coeff, one_mul] at hc
    change f ((orbGen (N0 + k) (dihTh θ))⁻¹ * (w * orbGen (N0 + k) (dihTh r))) + f ((orbGen (N0 + k)
      (dihTh θ * dihA))⁻¹ * (w * orbGen (N0 + k) (dihTh r))) = f (w * orbGen (N0 + k) (dihTh r) *
      orbAct (dihTh r) (orbGen (N0 + k) 1)⁻¹) + f (w * orbGen (N0 + k) (dihTh r) * orbAct (dihTh r)
      (orbGen (N0 + k) dihA)⁻¹) at hc
    simp only [← mul_assoc, map_inv, orbAct_orbGen, mul_one, mul_inv_cancel_right] at hc
    rw [Fin.sum_univ_three, show (T dOmega) (w, p) = f (z 0 k) + f (z 1 k) - f (z 2 k) by
      dsimp only [z]; linear_combination -hc]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine ⟨hw0, fun p hp => ?_⟩
  have hc := congr_arg (fun ξ : L2 (DIdx Rot) => ξ (orbGen 0 (dihTh θ), p)) (hL 0)
  simp only [l2_add, dL0, dR0, permOp_coeff, one_mul] at hc
  change (T dOmega) ((orbGen 0 (dihTh θ))⁻¹ * orbGen 0 (dihTh θ), p) + (T dOmega) ((orbGen 0 (dihTh
    θ * dihA))⁻¹ * orbGen 0 (dihTh θ), p) = (T dOmega) (orbGen 0 (dihTh θ) * orbAct (dihTh (dqOf
    step p)) (orbGen 0 1)⁻¹, p) + (T dOmega) (orbGen 0 (dihTh θ) * orbAct (dihTh (dqOf step p))
    (orbGen 0 dihA)⁻¹, p) at hc
  simp only [inv_mul_cancel, map_inv, orbAct_orbGen, mul_one] at hc
  have hfalse : ∀ g₁ g₂ : Dih Rot, g₁.2 ≠ g₂.2 → (T dOmega) (orbGen 0 g₁ * (orbGen 0 g₂)⁻¹, p) = 0
    := fun g₁ g₂ h => hw0 _ p fun e => h (congr_arg (fun x : ℕ × Dih Rot => x.2.2) (orbGen_inj
    (mul_inv_eq_one.mp e)))
  have h1 : (T dOmega) ((orbGen 0 (dihTh θ * dihA))⁻¹ * orbGen 0 (dihTh θ), p) = 0 := hw0 _ p fun e
    => Bool.noConfusion (congr_arg (fun x : ℕ × Dih Rot => x.2.2) (orbGen_inj (inv_mul_eq_one.mp
    e)))
  have h2 : (T dOmega) (orbGen 0 (dihTh θ) * (orbGen 0 (dihTh (dqOf step p)))⁻¹, p) = 0 := hw0 _ p
    fun e => hp (congr_arg (fun x : ℕ × Dih Rot => x.2.1) (orbGen_inj (mul_inv_eq_one.mp e))).symm
  rw [h1, h2, hfalse _ _ Bool.false_ne_true, add_zero, add_zero] at hc; exact hc
private lemma dSym_act (step : Rot) {z : DOp Rot} (hz0 : z ∈ (dQ step 0).commutant) (hzR : ∀ w, z *
  dR0 step w = dR0 step w * z) (n : ℕ) : dL0 (orbGen n (dihTh 0)) (z dOmega) + dL0 (orbGen n (dihTh
  0 * dihA)) (z dOmega) = dR0 step (orbGen n 1) (z dOmega) + dR0 step (orbGen n dihA) (z dOmega) :=
  by
  have hm : dL0 (orbGen n 1) + dL0 (orbGen n dihA) ∈ dQ step 0 := by
    simpa only [dSymL, show dchi (orbGen n (1 : Dih Rot)) = 1 from mul_one 1, one_smul,
      orbAct_orbGen, mul_one] using dSymL_mem step (orbGen n (1 : Dih Rot))
  have hc := (congr_arg (· dOmega) (mem_commutant_iff.mp hz0 _ hm)).symm
  have h0 : dL0 (Rot := Rot) (orbGen n 1) dOmega + dL0 (orbGen n dihA) dOmega = dR0 step (orbGen n
    1) dOmega + dR0 step (orbGen n dihA) dOmega := by
    simp [dOmega, dL0, dR0, permOp_l2e, dqOf_zero, dihTh_zero, orbAct_one]
  rw [dihTh_zero, one_mul]
  exact hc.trans (by rw [cmul, add_apply, h0, map_add, ← cmul z, hzR, ← cmul z, hzR]; rfl)
private lemma qbZ_coeff (c : Fin 4 → ℂ) : ((∑ s, (qbLM false false 2 s - qbLM true true 2 s) * c s)
  = (∑ s, (qbRM false false 2 s - qbRM true true 2 s) * c s) → c 2 = 0) ∧ ((∑ s, (qbLM false false 3
  s - qbLM true true 3 s) * c s) = (∑ s, (qbRM false false 3 s - qbRM true true 3 s) * c s) → c 3 =
  0) ∧ ((∑ s, (qbLM false true 2 s + qbLM true false 2 s) * c s) = (∑ s, (qbRM false true 2 s + qbRM
  true false 2 s) * c s) → c 1 = 0) := by
  have ev : ∀ u v r s, qbLM u v r s = 2⁻¹ * ∑ b, qbMat r u b * qbMat s v b := fun u v r s => by
    cases u <;> simp only [qbLM, qbIP, qbMat_real, sum_bool, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, mul_zero, add_zero, zero_add]
  have er : ∀ u v r s, qbRM u v r s = 2⁻¹ * ∑ a, qbMat r a v * qbMat s a u := fun u v r s => by
    cases v <;> simp only [qbRM, qbIP, qbMat_real, sum_bool, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, mul_zero, add_zero, zero_add]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp only [Fin.sum_univ_four, Fin.isValue, ev, er, sum_bool, qbMat, Bool.false_eq_true,
      Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false,
      Bool.false_and, ↓reduceIte, mul_zero, zero_mul, mul_one, mul_neg, add_zero,
      zero_add, csqrt2_sq] at h
  · linear_combination h / 2
  · linear_combination -h / 2
  · exact (mul_eq_zero.mp (show (sqrt 2 : ℂ) * c 1 = 0 by
      linear_combination -h)).resolve_left csqrt2_ne
private lemma dQ_comm_qubit_zero (step : Rot) (j : ℕ) {T : DOp Rot} (hT : T ∈ dMInf step) (hcomm : ∀
  i : Fin 4, T * dLam step j i = dLam step j i * T) (p : ℕ →₀ Fin 4) (hpj : p j ≠ 0) : (T dOmega)
  (1, p) = 0 := by
  let MZ : DOp Rot := dM j false false - dM j true true
  let RZ : DOp Rot := dRQ j false false - dRQ j true true
  let MX : DOp Rot := dM j false true + dM j true false
  let RX : DOp Rot := dRQ j false true + dRQ j true false
  have hZ : ∀ r : Fin 4, (MZ (T dOmega)) (1, update p j r) = (RZ (T dOmega)) (1, update p j r) :=
    fun r => by
    have h1 := congr_arg (fun S => (dL0 dg0⁻¹ (S dOmega)) (1, update p j r)) (hcomm 1)
    have hLR : dLam step j 1 dOmega = dR0 step dg0 (RZ dOmega) := by
      change dL0 dg0 (MZ dOmega) = dR0 step dg0 (RZ dOmega); have hmz : MZ dOmega = RZ dOmega := by
        simp only [MZ, RZ, sub_apply, dOmega, dM_l2e, dRQ_l2e, Finsupp.coe_zero,
          Pi.zero_apply, qbLM_RM_zero]
      rw [hmz]; simp only [RZ, sub_apply, dOmega, dRQ_l2e, map_sub, map_sum, map_smul,
        dL0, dR0, permOp_l2e, one_smul, orbAct_dg0]
      have h0 : ∀ (a : Bool) (r : Fin 4), qbRM a a r 0 • l2e ((dg0 : DGamma Rot) * 1, update (0 : ℕ
        →₀ Fin 4) j r) = qbRM a a r 0 • l2e (1 * (dg0 : DGamma Rot), update 0 j r) := fun _ _ => by
        rw [mul_one, one_mul]
      exact congr_arg₂ (· - ·) (usm fun r => h0 _ r) (usm fun r => h0 _ r)
    have hR : T (dR0 step dg0 (RZ dOmega)) = dR0 step dg0 (RZ (T dOmega)) := by
      change (T * (dR0 step dg0 * RZ)) dOmega = _; dsimp only [RZ]
      rw [← mul_assoc, ← hT _ (Or.inl ⟨dg0, rfl⟩), mul_assoc, mul_sub, ← hT _ (Or.inr ⟨j, false,
        false, rfl⟩), ← hT _ (Or.inr ⟨j, true, true, rfl⟩), ← sub_mul]; rfl
    have hl : (dL0 dg0⁻¹ ((T * dLam step j 1) dOmega)) (1, update p j r) = (RZ (T dOmega)) (1,
      update p j r) := by
      change (dL0 dg0⁻¹ (T (dLam step j 1 dOmega))) _ = _
      have hg1 : ∀ (ξ : L2 (DIdx Rot)) (q : ℕ →₀ Fin 4), (dL0 dg0⁻¹ (dR0 step dg0 ξ)) (1, q) = ξ (1,
        q) := fun ξ q => by
        dsimp only [dL0, dR0]; simp only [permOp_coeff, one_mul]
        exact congr_arg (fun g => ξ (g, q)) (by change (dg0 (Rot := Rot))⁻¹⁻¹ * (1 * orbAct (dihTh
          (dqOf step q)) (dg0 (Rot := Rot))⁻¹) = 1; rw [inv_inv, map_inv, orbAct_dg0, one_mul,
          mul_inv_cancel])
      rw [hLR, hR, hg1]
    have hr : (dL0 dg0⁻¹ ((dLam step j 1 * T) dOmega)) (1, update p j r) = (MZ (T dOmega)) (1,
      update p j r) := by
      have hd : dL0 (Rot := Rot) dg0⁻¹ * dL0 dg0 = 1 := by
        rw [← dL0_star]; exact l2_op_ext fun ⟨x, q⟩ => by rw [dL0_star]; simp [dL0, permOp_l2e]
      change ((dL0 dg0⁻¹ * dL0 dg0 : L2 (DIdx Rot) →L[ℂ] L2 (DIdx Rot)) (MZ (T dOmega))) _ = _
      rw [hd]; rfl
    rw [hl, hr] at h1; exact h1.symm
  have hX : (MX (T dOmega)) (1, update p j 2) = (RX (T dOmega)) (1, update p j 2) := by
    have h1 := congr_arg (fun S => (S dOmega) (1, update p j 2)) (hcomm 2)
    have hLR : dLam step j 2 dOmega = RX dOmega := by
      have h1k : ∀ a : Bool, dK step j a (!a) dOmega = dRQ j a (!a) dOmega := fun a => by
        change dLTh _ (dM j a (!a) dOmega) = dRQ j a (!a) dOmega
        rw [dOmega, dM_l2e, dRQ_l2e, map_sum]; refine usm fun r => ?_
        simp only [Finsupp.coe_zero, Pi.zero_apply, qbLM_RM_zero, map_smul, dLTh, permOp_l2e,
          one_smul, fmapEquiv]
        exact congr_arg _ (congr_arg l2e (Prod.ext (by change orbAct _ 1 = 1; exact map_one _) rfl))
      change ((dK step j false true + dK step j true false : L2 (DIdx Rot) →L[ℂ] _) dOmega) =
        ((dRQ j false true + dRQ j true false : L2 (DIdx Rot) →L[ℂ] _) dOmega)
      have hF := h1k false; have hT' := h1k true
      simp only [Bool.not_false, Bool.not_true] at hF hT'
      rw [add_apply, add_apply, hF, hT']
    have hR : T (RX dOmega) = RX (T dOmega) := by
      change (T * RX) dOmega = _; dsimp only [RX]
      rw [mul_add, ← hT _ (Or.inr ⟨j, false, true, rfl⟩),
        ← hT _ (Or.inr ⟨j, true, false, rfl⟩), ← add_mul]; rfl
    have hL1 : ∀ (r0 : Rot) (ξ : L2 (DIdx Rot)) q, (dLTh r0 ξ) (1, q) = ξ (1, q) := fun r0 ξ q => by
        simp only [dLTh, permOp_coeff, one_mul, fmapEquiv]
        change ξ (fmap (orbPerm (dihTh r0)).symm 1, q) = ξ (1, q); rw [map_one]
    change (T (dLam step j 2 dOmega)) _ = (dLam step j 2 (T dOmega)) _ at h1; rw [hLR, hR] at h1
    have hL2 : (dLam step j 2 (T dOmega)) (1, update p j 2) = (MX (T dOmega)) (1, update p j 2) :=
      by
      dsimp only [dLam, dK, MX]; simp only [add_apply, l2_add]
      rw [cmul, cmul, hL1, hL1]
    rw [hL2] at h1; exact h1.symm
  have hsp : ∀ r, (dSplit1 (Rot := Rot) j (1, update p j r)).2 = r :=
    fun _ => by simp [dSplit1, finsuppSplitAt]
  have hsy : ∀ r s, (dSplit1 (Rot := Rot) j).symm ((dSplit1 j (1, update p j r)).1, s) = (1, update
    p j s) := fun _ _ => Prod.ext rfl (by ext m; by_cases hm : m = j <;> simp [dSplit1,
    finsuppSplitAt, update_apply, hm])
  have hzc := qbZ_coeff fun s => (T dOmega) (1, update p j s)
  conv_lhs => rw [← show update p j (p j) = p by ext m; by_cases hm : m = j <;> simp [hm]]
  rcases h : p j with ⟨_ | _ | _ | _ | _, _⟩
  · exact (hpj h).elim
  · exact hzc.2.2 (by simpa only [MX, RX, add_apply, l2_add, dM, dRQ,
      fiberOp_coeff, hsp, hsy, ← sum_add_distrib, add_mul] using hX)
  · exact hzc.1 (by simpa only [MZ, RZ, sub_apply, l2_sub, dM, dRQ,
      fiberOp_coeff, hsp, hsy, ← sum_sub_distrib, sub_mul] using hZ 2)
  · exact hzc.2.1 (by simpa only [MZ, RZ, sub_apply, l2_sub, dM, dRQ,
      fiberOp_coeff, hsp, hsy, ← sum_sub_distrib, sub_mul] using hZ 3)
  · omega
private lemma dQ_isII1Factor (step : Rot) (t : ℕ) : IsII1Factor (dQ step t) := by
  refine gns_isII1Factor (dQ step t) dOmega ⟨dTr, (dGNS step).2 t⟩
    (fun T hT => (dGNS step).1 T (dQ_le_MInf step t hT)) ?_ ?_
  · intro T hT hT'
    have hvan := dQ_comm_vanish step 0 (dQ_le_MInf step t hT) (dSym_act step (vna_le_commutant
      (dQ_mono step (t.zero_le)) hT') fun w => (hT _ (Or.inl (Or.inl ⟨w, rfl⟩))).symm)
    refine ⟨(T dOmega) (1, 0), l2_ext (fun ⟨w, p⟩ => ?_)⟩
    rw [l2_smul]; by_cases hw : w = 1
    · subst hw; by_cases hp : p = 0
      · subst hp; rw [dOmega, l2e_self, mul_one]
      · have ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
          by_contra hall; exact hp (Finsupp.ext fun j => not_not.mp fun h => hall ⟨j, h⟩)
        have hz : (T dOmega) (1, p) = 0 := if hjt : t ≤ j then dQ_vec_support step (dQ_le_MInf step
          t hT) j (fun u v => hT _ (Or.inr (Or.inr ⟨j, u, v, hjt, rfl⟩))) 1 p hj else
          dQ_comm_qubit_zero step j (dQ_le_MInf step t hT) (fun i => (mem_commutant_iff.mp hT') _
          (dQ_mono step (by omega) (dLam_mem step j i))) p hj
        rw [hz, dOmega, l2e_eq_zero (show ((1, p) : DIdx Rot) ≠ (1, 0) from fun e =>
          hp (congr_arg Prod.snd e)), mul_zero]
    · rw [hvan.1 w p hw, dOmega, l2e_eq_zero (show ((w, p) : DIdx Rot) ≠ (1, 0) from fun e =>
        hw (congr_arg Prod.fst e)), mul_zero]
  · have hbv : ∀ n, dSymL (orbGen n (1 : Dih Rot)) dOmega = l2e (orbGen n 1, 0) + l2e (orbGen n
      dihA, 0) := fun n => by
      have hc : dchi (orbGen n (1 : Dih Rot)) = 1 := by exact mul_one 1
      simp [dSymL, dOmega, hc, dL0, permOp_l2e, orbAct_orbGen, mul_one]
    refine ⟨fun n => dSymL (orbGen n (1 : Dih Rot)),
      fun n => ⟨dQ_mono step (t.zero_le) (dSymL_mem step _), ?_⟩, fun m n hmn => ?_⟩
    · rw [hbv n]; intro h0; have hc := congr_arg (fun ξ : L2 (DIdx Rot) => ξ (orbGen n 1, 0)) h0
      have hne : ((orbGen n (1 : Dih Rot), (0 : ℕ →₀ Fin 4)) : DIdx Rot) ≠ (orbGen n dihA, 0) := fun
        he => by
        exact Bool.noConfusion (congr_arg (fun x : ℕ × Dih Rot => x.2.2)
          (orbGen_inj (congr_arg Prod.fst he)))
      rw [l2_add, l2e_self, l2e_eq_zero hne, l2_zero, add_zero] at hc; exact one_ne_zero hc
    · rw [hbv m, hbv n]
      have hne : ∀ g₁ g₂ : Dih Rot, ((orbGen m g₁, (0 : ℕ →₀ Fin 4)) : DIdx Rot) ≠ (orbGen n g₂, 0)
        := fun g₁ g₂ he => by
        exact hmn (congr_arg Prod.fst (orbGen_inj (congr_arg Prod.fst he)))
      simp only [inner_add_left, inner_add_right]; simp_rw [l2_inner_l2e]
      simp [fun g₁ g₂ => l2e_eq_zero (hne g₁ g₂)]
private def dChg {Rot : Type} [AddCommGroup Rot] (step : Rot) (n : ℕ) (e : Fin n → Bool) : Rot :=
  ∑ m : Fin n, (sgnPow (m.1 + 1) * bval (e m)) • step
private def dChgZ (n : ℕ) (e : Fin n → Bool) : ℤ := ∑ m : Fin n, sgnPow (m.1 + 1) * bval (e m)
private def dSubChgZ (k : ℕ) (g : Fin k → Bool) : ℤ := ∑ j : Fin k, sgnPow (j.1 + 2) * bval (g j)
private lemma dChg_eq_zsmul {Rot : Type} [AddCommGroup Rot] (step : Rot) (n : ℕ) (e : Fin n → Bool)
  : dChg step n e = dChgZ n e • step := by
  simp [dChg, dChgZ, sum_smul]
private def dCons {k : ℕ} (c : Bool) (g : Fin k → Bool) : Fin (k + 1) → Bool := Fin.cases c g
private def dBar {n : ℕ} (e : Fin n → Bool) : Fin n → Bool := fun m => !(e m)
private lemma dChgZ_cons {k : ℕ} (c : Bool) (g : Fin k → Bool) : dChgZ (k + 1) (dCons c g) = bval c
  + dSubChgZ k g := by
  simp only [dChgZ, Fin.sum_univ_succ, dCons, Fin.cases_zero, Fin.cases_succ, Fin.val_zero,
    Fin.val_succ, dSubChgZ]
  change (1 : ℤ) * bval c + _ = _; rw [one_mul]
private lemma dChgZ_bar (n : ℕ) (e : Fin n → Bool) : dChgZ n (dBar e) = (∑ m : Fin n, sgnPow (m.1 +
  1)) - dChgZ n e := by
  have hb : ∀ u : Bool, bval (!u) = 1 - bval u := fun u => by cases u <;> rfl
  simp only [dChgZ, dBar, hb, mul_sub, mul_one, sum_sub_distrib]
private lemma dSubChgZ_bounds (k : ℕ) (g : Fin k → Bool) : -(((k + 1) / 2 : ℕ) : ℤ) ≤ dSubChgZ k g ∧
  dSubChgZ k g ≤ ((k / 2 : ℕ) : ℤ) := by
  induction k with
  | zero => simp [dSubChgZ]
  | succ k ih =>
    rcases ih (fun j => g j.castSucc) with ⟨hlo, hhi⟩
    simp only [dSubChgZ, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    set sm : ℤ := dSubChgZ k fun j => g j.castSucc
    change -(((k + 2) / 2 : ℕ) : ℤ) ≤ sm + sgnPow (k + 2) * bval (g (Fin.last k)) ∧
      sm + sgnPow (k + 2) * bval (g (Fin.last k)) ≤ (((k + 1) / 2 : ℕ) : ℤ)
    by_cases hk : k % 2 = 0
    · rw [show sgnPow (k + 2) = -1 from if_pos (by omega)]
      cases g (Fin.last k) <;> (dsimp only [bval]; omega)
    · rw [show sgnPow (k + 2) = 1 from if_neg (by omega)]
      cases g (Fin.last k) <;> (dsimp only [bval]; omega)
private lemma dSubChgZ_surj (k : ℕ) (z : ℤ) (hlo : -(((k + 1) / 2 : ℕ) : ℤ) ≤ z) (hhi : z ≤ ((k / 2
  : ℕ) : ℤ)) : ∃ g : Fin k → Bool, dSubChgZ k g = z := by
  induction k generalizing z with
  | zero => exact ⟨Fin.elim0, by simp [dSubChgZ] at hlo hhi ⊢; omega⟩
  | succ k ih =>
    have hsn : ∀ (g' : Fin k → Bool) (b : Bool), dSubChgZ (k + 1) (Fin.snoc g' b) = dSubChgZ k g' +
      sgnPow (k + 2) * bval b :=
      fun g' b => by simp [dSubChgZ, Fin.sum_univ_castSucc]
    by_cases hk : k % 2 = 0
    · have hs : sgnPow (k + 2) = -1 := if_pos (by omega)
      by_cases hm : z = -(((k + 2) / 2 : ℕ) : ℤ)
      · rcases ih (z + 1) (by omega) (by omega) with ⟨g', hg'⟩
        exact ⟨Fin.snoc g' true, by rw [hsn, hg', hs]; simp [bval]⟩
      · rcases ih z (by omega) (by omega) with ⟨g', hg'⟩
        exact ⟨Fin.snoc g' false, by rw [hsn, hg', hs]; simp [bval]⟩
    · have hs : sgnPow (k + 2) = 1 := if_neg (by omega)
      by_cases hm : z = (((k + 1) / 2 : ℕ) : ℤ)
      · rcases ih (z - 1) (by omega) (by omega) with ⟨g', hg'⟩
        exact ⟨Fin.snoc g' true, by rw [hsn, hg', hs]; simp [bval]⟩
      · rcases ih z (by omega) (by omega) with ⟨g', hg'⟩
        exact ⟨Fin.snoc g' false, by rw [hsn, hg', hs]; simp [bval]⟩
private def dGMax (k : ℕ) : Fin k → Bool := fun j => j.1 % 2 == 1
private lemma dSubChgZ_eq_max_iff (k : ℕ) (g : Fin k → Bool) : dSubChgZ k g = ((k / 2 : ℕ) : ℤ) ↔ g
  = dGMax k := by
  have htm : ∀ j : Fin k, sgnPow (j.1 + 2) * bval (g j) ≤ sgnPow (j.1 + 2) * bval (dGMax k j) ∧
    (sgnPow (j.1 + 2) * bval (g j) = sgnPow (j.1 + 2) * bval (dGMax k j) ↔ g j = dGMax k j) := fun j
    => by
      by_cases hj : j.1 % 2 = 0
      · have hs : sgnPow (j.1 + 2) = -1 := by simp [sgnPow, show (j.1 + 2) % 2 = 0 by omega]
        have hd : dGMax k j = false := by simp [dGMax, show j.1 % 2 ≠ 1 by omega]
        rw [hs, hd]; cases g j <;> simp [bval]
      · have hs : sgnPow (j.1 + 2) = 1 := if_neg (by omega)
        have hd : dGMax k j = true := by simp [dGMax, show j.1 % 2 = 1 by omega]
        rw [hs, hd]; cases g j <;> simp [bval]
  have hmax : ∀ n, dSubChgZ n (dGMax n) = ((n / 2 : ℕ) : ℤ) := fun n => by
    induction n with
    | zero => simp [dSubChgZ]
    | succ n ih =>
      simp only [dSubChgZ, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      change dSubChgZ n (dGMax n) + sgnPow (n + 2) * bval (n % 2 == 1) = _; rw [ih]
      by_cases hn : n % 2 = 0
      · rw [show sgnPow (n + 2) = -1 from if_pos (by omega), show (n % 2 == 1) = false by simp [show
          n % 2 ≠ 1 by omega], show (n + 1) / 2 = n / 2 by omega]; simp [bval]
      · rw [show sgnPow (n + 2) = 1 from if_neg (by omega), show (n % 2 == 1) = true by simp [show n
          % 2 = 1 by omega], show (n + 1) / 2 = n / 2 + 1 by omega]; simp [bval]
  rw [← hmax k]; refine ⟨fun heq => funext fun j => (htm j).2.mp ?_, fun heq => by rw [heq]⟩
  have hsub : ∑ i : Fin k, (sgnPow (i.1 + 2) * bval (dGMax k i) - sgnPow (i.1 + 2) * bval (g i)) = 0
    := by
    rw [sum_sub_distrib]; dsimp only [dSubChgZ] at heq; omega
  have hj0 := (sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (htm i).1).mp hsub j (mem_univ j)
  omega
private noncomputable def dMU : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool) → DOp Rot
  | 0, _, _ => 1
  | n + 1, e, f =>
      dMU n (fun m => e m.castSucc) (fun m => f m.castSucc) *
        dM (n + 1) (e (Fin.last n)) (f (Fin.last n))
omit [AddCommGroup Rot] in
private lemma dMatU_comm_gt (n : ℕ) (e f : Fin n → Bool) {j : ℕ} (hj : n + 1 ≤ j) (u v : Bool) : dM
  (Rot := Rot) j u v * dMU n e f = dMU n e f * dM j u v := by
  induction n with
  | zero => simp [dMU]
  | succ n ih =>
    dsimp only [dMU]
    rw [← mul_assoc, ih _ _ (by omega), mul_assoc, dM_comm_ne (by omega), ← mul_assoc]
omit [AddCommGroup Rot] in
private lemma dMatU_comm_zero (n : ℕ) (e f : Fin n → Bool) (u v : Bool) : dM (Rot := Rot) 0 u v *
  dMU n e f = dMU n e f * dM 0 u v := by
  induction n with
  | zero => simp [dMU]
  | succ n ih =>
    dsimp only [dMU]; rw [← mul_assoc, ih, mul_assoc, dM_comm_ne (by omega), ← mul_assoc]
omit [AddCommGroup Rot] in
private lemma dMatU_star (n : ℕ) (e f : Fin n → Bool) : star (dMU (Rot := Rot) n e f) = dMU n f
  e := by
  induction n with
  | zero => simp [dMU]
  | succ n ih => dsimp only [dMU]; rw [star_mul, dM_star, ih, dMatU_comm_gt n _ _ le_rfl]
omit [AddCommGroup Rot] in
private lemma dMatU_mul (n : ℕ) (e₁ f₁ e₂ f₂ : Fin n → Bool) : dMU (Rot := Rot) n e₁ f₁ * dMU n
  e₂ f₂ = if f₁ = e₂ then dMU n e₁ f₂ else 0 := by
  induction n with
  | zero => simp [dMU, Subsingleton.elim f₁ e₂]
  | succ n ih =>
    dsimp only [dMU]
    calc _ = (dMU (Rot := Rot) n (fun m => e₁ m.castSucc) (fun m => f₁ m.castSucc) *
            dMU n (fun m => e₂ m.castSucc) (fun m => f₂ m.castSucc)) *
          (dM (n + 1) (e₁ (Fin.last n)) (f₁ (Fin.last n)) *
            dM (n + 1) (e₂ (Fin.last n)) (f₂ (Fin.last n))) := by
          rw [mul_assoc (dMU n _ _), ← mul_assoc (dM (n + 1) _ _),
            dMatU_comm_gt n _ _ le_rfl]; simp only [mul_assoc]
      _ = _ := by
          rw [ih, dM_mul_same]
          have hiff : f₁ = e₂ ↔ ((fun m : Fin n => f₁ m.castSucc) = fun m => e₂ m.castSucc) ∧ f₁
            (Fin.last n) = e₂ (Fin.last n) :=
            ⟨fun h => ⟨by rw [h], by rw [h]⟩, fun ⟨h1, h2⟩ => funext fun m =>
              Fin.lastCases h2 (fun i => congr_fun h1 i) m⟩
          by_cases h : f₁ = e₂
          · simp [h]
          · by_cases h1 : (fun m : Fin n => f₁ m.castSucc) = fun m => e₂ m.castSucc
            · simp [h, h1, show f₁ (Fin.last n) ≠ e₂ (Fin.last n) from
                fun h2 => h (hiff.mpr ⟨h1, h2⟩)]
            · simp [h, h1]
omit [AddCommGroup Rot] in
private lemma dMatU_sum_diag (n : ℕ) : ∑ e : Fin n → Bool, dMU (Rot := Rot) n e e = 1 := by
  induction n with
  | zero => simp [dMU]
  | succ n ih =>
    rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => Bool).sum_comp, sum_prod_type]
    have hsn : ∀ (b : Bool) (g : Fin n → Bool), dMU (Rot := Rot) (n + 1) (Fin.snoc g b) (Fin.snoc
      g b) = dMU n g g * dM (n + 1) b b := fun b g => by
      simp only [dMU, Fin.snoc_castSucc, Fin.snoc_last]
    have hstep : ∀ b : Bool, (∑ g : Fin n → Bool, dMU (Rot := Rot) (n + 1) ((Fin.snocEquiv fun _
      => Bool) (b, g)) ((Fin.snocEquiv fun _ => Bool) (b, g))) = dM (Rot := Rot) (n + 1) b b := fun
      b => by
      change (∑ g : Fin n → Bool, dMU (n + 1) (Fin.snoc g b) (Fin.snoc g b)) = _
      simp only [hsn b, ← sum_mul, ih, one_mul]
    rw [sum_bool, hstep true, hstep false, add_comm, dM_id]
omit [AddCommGroup Rot] in
private lemma dMatU_dEj0_dMatU {k : ℕ} (u₁ v₁ u₂ v₂ : Bool) (g₁ h₁ g₂ h₂ : Fin k → Bool) : dMU
  (Rot := Rot) (k + 1) (dCons v₁ h₁) (dCons u₁ g₁) * dEj 0 * dMU (k + 1) (dCons u₂ g₂) (dCons v₂
  h₂) = if g₁ = g₂ then ((2⁻¹ : ℝ) : ℂ) • (dM 0 u₁ u₂ * dMU (k + 1) (dCons v₁ h₁) (dCons v₂ h₂))
  else 0 := by
  induction k with
  | zero =>
    rw [if_pos (Subsingleton.elim g₁ g₂)]
    change dM 1 v₁ u₁ * dEj 0 * dM 1 u₂ v₂ = ((2⁻¹ : ℝ) : ℂ) • (dM 0 u₁ u₂ * dM 1 v₁ v₂)
    simp only [dEj, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]; refine congr_arg _ ?_
    have htm : ∀ a b : Bool, dM (Rot := Rot) 1 v₁ u₁ * (dM 0 a b * dM 1 a b) * dM 1 u₂ v₂ = if u₁ =
      a ∧ b = u₂ then dM 0 u₁ u₂ * dM 1 v₁ v₂ else 0 := fun a b => by
      rw [← mul_assoc, dM_comm_ne (by omega), mul_assoc (dM 0 a b), dM_mul_same]
      cases a <;> cases b <;> cases u₁ <;> cases u₂ <;> simp [mul_assoc, dM_mul_same]
    simp only [sum_bool, htm]; cases u₁ <;> cases u₂ <;> simp
  | succ k ih =>
    have hcd : ∀ (c : Bool) (f : Fin (k + 1) → Bool), (fun m : Fin (k + 1) => dCons c f m.castSucc)
      = dCons c (fun j : Fin k => f j.castSucc) ∧ dCons c f (Fin.last (k + 1)) = f (Fin.last k) :=
      fun _ _ =>
      ⟨funext fun m => by cases m using Fin.cases <;> rfl, rfl⟩
    have hec : ∀ a b : Bool, dM (Rot := Rot) (k + 2) a b * dEj 0 = dEj 0 * dM (k + 2) a b :=
      fun a b => by
        simp only [dEj, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
        exact congr_arg _ (usm fun _ => usm fun _ => by
          rw [← mul_assoc, dM_comm_ne (by omega), mul_assoc, dM_comm_ne (by omega), ← mul_assoc])
    change dMU (k + 1) _ _ * dM (k + 2) _ _ * dEj 0 * (dMU (k + 1) _ _ * dM (k + 2) _ _) = _
    simp only [(hcd _ _).1, (hcd _ _).2]
    set A := dMU (Rot := Rot) (k + 1) (dCons v₁ fun j => h₁ j.castSucc)
      (dCons u₁ fun j => g₁ j.castSucc)
    set B := dMU (Rot := Rot) (k + 1) (dCons u₂ fun j => g₂ j.castSucc)
      (dCons v₂ fun j => h₂ j.castSucc)
    rw [show A * dM (k + 2) (h₁ (Fin.last k)) (g₁ (Fin.last k)) * dEj 0 * (B * dM (k + 2) (g₂
      (Fin.last k)) (h₂ (Fin.last k))) = (A * dEj 0 * B) * (dM (k + 2) (h₁ (Fin.last k)) (g₁
      (Fin.last k)) * dM (k + 2) (g₂ (Fin.last k)) (h₂ (Fin.last k))) by
        have hcm : dM (Rot := Rot) (k + 2) (h₁ (Fin.last k)) (g₁ (Fin.last k)) * B = B * dM (k + 2)
          (h₁ (Fin.last k)) (g₁ (Fin.last k)) := dMatU_comm_gt (k + 1) _ _ le_rfl _ _
        rw [mul_assoc A, hec, ← mul_assoc A, mul_assoc (A * dEj 0),
          ← mul_assoc _ B, hcm]; simp only [mul_assoc],
      ih, dM_mul_same]
    have hiff : g₁ = g₂ ↔ ((fun j : Fin k => g₁ j.castSucc) = fun j => g₂ j.castSucc) ∧ g₁ (Fin.last
      k) = g₂ (Fin.last k) :=
      ⟨fun h => ⟨by rw [h], by rw [h]⟩, fun ⟨h1, h2⟩ => funext fun j =>
        Fin.lastCases h2 (fun i => congr_fun h1 i) j⟩
    by_cases hg : g₁ = g₂
    · rw [if_pos (hiff.mp hg).1, if_pos (hiff.mp hg).2, if_pos hg, smul_mul_assoc, mul_assoc]
      exact congr_arg _ (congr_arg _ (by change _ = dMU (k + 1) _ _ * dM (k + 2) _ _; simp only
        [(hcd _ _).1, (hcd _ _).2]))
    · by_cases h1 : (fun j : Fin k => g₁ j.castSucc) = fun j => g₂ j.castSucc
      · simp [hg, h1, show g₁ (Fin.last k) ≠ g₂ (Fin.last k) from fun h2 => hg (hiff.mpr ⟨h1, h2⟩)]
      · simp [hg, h1]
private lemma dMatU_dPhi_conj (n : ℕ) (e f : Fin n → Bool) : (dPhi : DOp Rot) * dMU n e f = dMU
  n (dBar e) (dBar f) * dPhi := by
  induction n with
  | zero => simp [dMU]
  | succ n ih => dsimp only [dMU]; rw [← mul_assoc, ih, mul_assoc, dPhi_dM_conj, ← mul_assoc]; rfl
private lemma dMatU_dR0_conj (step : Rot) (n : ℕ) (e f : Fin n → Bool) (w₁ : DGamma Rot) : dMU n e
  f * dR0 step w₁ = dR0 step (orbAct (dihTh (-(dChg step n f - dChg step n e))) w₁) * dMU n e f :=
  by
  induction n generalizing w₁ with
  | zero => simp [dMU, dChg, dihTh_zero, orbAct_one]
  | succ n ih =>
    dsimp only [dMU]
    rw [mul_assoc, dM_dR0_conj, ← mul_assoc, ih, ← orbAct_mul, ← dihTh_add, mul_assoc]
    refine congr_arg (· * _) (congr_arg (dR0 step) (congr_arg (fun r => orbAct (dihTh r) w₁) ?_))
    simp only [dChg, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, mul_sub, sub_smul]; abel
omit [AddCommGroup Rot] in
private lemma dMatU_dRQ_comm (n : ℕ) (e f : Fin n → Bool) (j : ℕ) (u v : Bool) : dRQ (Rot := Rot) j
  u v * dMU n e f = dMU n e f * dRQ j u v := by
  induction n with
  | zero => simp [dMU]
  | succ n ih =>
    dsimp only [dMU]; rw [← mul_assoc, ih, mul_assoc, ← dM_dRQ_comm, ← mul_assoc]
private lemma dMatU_mem_Ncomm (step : Rot) (n : ℕ) (e f : Fin n → Bool) : dMU n e f ∈ (dQ step
  1).commutant := by
  induction n with
  | zero => exact (dQ step 1).commutant.one_mem
  | succ n ih =>
    exact (dQ step 1).commutant.mul_mem (ih _ _)
      (subset_commutant_vnaOfComm (Or.inr (Or.inr ⟨n + 1, _, _, by omega, rfl⟩)))
private lemma dPair_mem_relComm (step : Rot) {n : ℕ} (e f : Fin n → Bool) (hchg : dChg step n e =
  dChg step n f) : dMU n e f + dMU n (dBar e) (dBar f) ∈ (dQ step 1).commutant ∧ dMU n e f +
  dMU n (dBar e) (dBar f) ∈ dQ step (n + 1) := by
  have hcb : dChg step n (dBar e) = dChg step n (dBar f) := by
    simp only [dChg_eq_zsmul, dChgZ_bar, sub_smul] at hchg ⊢; rw [hchg]
  have hdR0 : ∀ a b, dChg step n a = dChg step n b → ∀ w₁, dR0 step w₁ * dMU n a b = dMU n a b *
    dR0 step w₁ := fun a b hc w₁ => by
    simpa [hc, dihTh_zero, orbAct_one] using (dMatU_dR0_conj step n a b w₁).symm
  refine ⟨(dQ step 1).commutant.add_mem (dMatU_mem_Ncomm step n e f)
    (dMatU_mem_Ncomm step n _ _), ?_⟩
  rintro s ((⟨w₁, rfl⟩ | ⟨j, u, v, rfl⟩) | rfl | ⟨j, u, v, hj, rfl⟩)
  · rw [mul_add, add_mul, hdR0 e f hchg, hdR0 _ _ hcb]
  · rw [mul_add, add_mul, dMatU_dRQ_comm, dMatU_dRQ_comm]
  · have hbb : ∀ a : Fin n → Bool, dBar (dBar a) = a := fun _ => funext fun _ => Bool.not_not _
    rw [mul_add, add_mul, dMatU_dPhi_conj, dMatU_dPhi_conj, hbb, hbb, add_comm]
  · rw [mul_add, add_mul, dMatU_comm_gt n e f hj, dMatU_comm_gt n _ _ hj]
omit [AddCommGroup Rot] in
private lemma dTr_diag (a : Bool) : ∀ (n : ℕ) (e : Fin n → Bool), dTr (dM (Rot := Rot) 0 a a * dMU
  n e e) = (2⁻¹ : ℂ) ^ (n + 1) := by
  have htr_M : ∀ (j : ℕ) (X : DOp Rot) (u : Bool), (∀ b c, dM j b c * X = X * dM j b c) → (∀ b c,
    dRQ j b c * X = X * dRQ j b c) → dTr (X * dM j u u) = (2⁻¹ : ℂ) * dTr X := fun j X u hMX hRX =>
    by
    have hMR : ∀ b c : Bool, dM (Rot := Rot) j b c dOmega = dRQ j b c dOmega := fun b c => by
      simp only [dOmega, dM_l2e, dRQ_l2e, Finsupp.coe_zero, Pi.zero_apply, qbLM_RM_zero]
    have hRQ_m : dRQ (Rot := Rot) j (!u) u * dRQ j u (!u) = dRQ j u u := by
      simp only [dRQ, fiberOp_mul]; apply congr_arg; funext r s
      have h2 : ∀ t, qbRM (!u) u r t = star (qbIP (qbMat t) fun x y => if y = !u then qbMat r x u
        else 0) := fun t => (qbRM_star u (!u) r t).symm
      rw [show (∑ t, qbRM (!u) u r t * qbRM u (!u) t s) = _ by
        simp_rw [h2, qbRM]; exact qbMat_parseval _ _]
      cases u <;> simp [qbRM, qbIP, qbMat_conj]
    have hsym : dTr (X * dM j (!u) (!u)) = dTr (X * dM j u u) := by
      dsimp only [dTr]
      calc @inner ℂ (L2 (DIdx Rot)) _ dOmega (X (dM j (!u) (!u) dOmega))
          = @inner ℂ (L2 (DIdx Rot)) _ (dRQ j u (!u) dOmega) (X (dRQ j u (!u) dOmega)) := by
            change @inner ℂ _ _ dOmega ((X * dM (Rot := Rot) j (!u) (!u)) dOmega) = _
            rw [show dM (Rot := Rot) j (!u) (!u) = dM j (!u) u * dM j u (!u) by
              rw [dM_mul_same, if_pos rfl], ← mul_assoc, ← hMX (!u) u, mul_assoc]
            change @inner ℂ (L2 (DIdx Rot)) _ dOmega (dM j (!u) u (X (dM j u (!u) dOmega))) = _
            rw [← dM_star j u (!u), l2_adj_r, hMR u (!u)]
        _ = @inner ℂ (L2 (DIdx Rot)) _ dOmega (dRQ j (!u) u (X (dRQ j u (!u) dOmega))) := by
            rw [← dRQ_star j u (!u), l2_adj_r]
        _ = @inner ℂ (L2 (DIdx Rot)) _ dOmega (X (dM j u u dOmega)) := by
            have hv : (dRQ (Rot := Rot) j (!u) u * X) (dRQ j u (!u) dOmega) = X (dM j u u dOmega) :=
              by
              rw [hRX (!u) u]
              change X ((dRQ j (!u) u * dRQ j u (!u) : L2 (DIdx Rot) →L[ℂ] _) dOmega) = _
              rw [hRQ_m, ← hMR u u]
            exact congr_arg _ hv
    have hsum : dTr (X * dM j u u) + dTr (X * dM j (!u) (!u)) = dTr X := by
      dsimp only [dTr]
      rw [← inner_add_right, ← add_apply, ← mul_add, show dM (Rot := Rot) j u u + dM j (!u) (!u) = 1
        by cases u <;> simp [dM_id, add_comm], mul_one]
    rw [hsym] at hsum; linear_combination hsum / 2
  intro n; induction n with
  | zero =>
    intro _; simp only [dMU, mul_one, zero_add, pow_one]
    have h := htr_M 0 1 a (fun _ _ => by simp) (fun _ _ => by simp)
    have h1 : dTr (Rot := Rot) 1 = 1 := by
      exact (l2_inner_l2e _ _).trans (l2e_self _)
    rwa [one_mul, h1, mul_one] at h
  | succ n ih =>
    intro e; dsimp only [dMU]
    rw [← mul_assoc, htr_M (n + 1) _ (e (Fin.last n)) (fun _ _ => by rw [← mul_assoc, dM_comm_ne (by
      omega), mul_assoc, dMatU_comm_gt n _ _ le_rfl, ← mul_assoc]) (fun _ _ => by rw [← mul_assoc, ←
      dM_dRQ_comm, mul_assoc, dMatU_dRQ_comm, ← mul_assoc]), ih]; ring
private lemma dRelComm_eq_mat (step : Rot) (n : ℕ) {x : DOp Rot} (hxN' : x ∈ (dQ step 1).commutant)
  (hxM : x ∈ dQ step (n + 1)) : ∃ S : (Fin n → Bool) → (Fin n → Bool) → ℂ, (∀ e f, dChg step n e ≠
  dChg step n f → S e f = 0) ∧ (∀ e f, S (dBar e) (dBar f) = S e f) ∧ x = ∑ e : Fin n → Bool, ∑ f :
  Fin n → Bool, S e f • dMU n e f := by
  let Z : (Fin n → Bool) → (Fin n → Bool) → DOp Rot := fun e f =>
    ∑ a, ∑ b, dMU n b a * (dMU n f e * x) * dMU n a b
  have hfe : ∀ (r : Rot) (w : DGamma Rot), fmapEquiv (orbPerm (dihTh r)) w = orbAct (dihTh r) w :=
    fun _ _ => rfl
  have hL0 : dLTh (Rot := Rot) 0 = 1 := l2_op_ext fun ⟨w, p⟩ => by
    rw [dLTh, permOp_l2e, one_smul]; exact congr_arg l2e (Prod.ext
      (by change orbAct (dihTh 0) w = w; rw [dihTh_zero, orbAct_one]) rfl)
  have hLL : ∀ r₁ r₂ : Rot, dLTh (Rot := Rot) r₁ * dLTh r₂ = dLTh (r₁ + r₂) := fun r₁ r₂ =>
    l2_op_ext fun ⟨u, p⟩ => by simp [dLTh, permOp_l2e, hfe, ← orbAct_mul, ← dihTh_add]
  have hLL0 : ∀ (r : Rot) (g : DGamma Rot), dLTh r * dL0 g = dL0 (orbAct (dihTh r) g) * dLTh r :=
    fun r g => l2_op_ext fun ⟨u, p⟩ => by simp [dLTh, dL0, permOp_l2e, hfe]
  have hLR0 : ∀ r w, dLTh r * dR0 step w = dR0 step (orbAct (dihTh r) w) * dLTh r := fun r w =>
    dLTh_dR0_conj step r w
  have hdm : ∀ (k : ℕ) (i : Fin k) (u v : Bool), dM (Rot := Rot) (i.1 + 1) u v = ∑ c : Fin k → Bool,
    if c i = u then dMU k c (Function.update c i v) else 0 := by
    intro k; induction k with
    | zero => intro i; exact Fin.elim0 i
    | succ k ih =>
      intro i u v
      let eS : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) := ⟨fun p => Fin.snoc p.1 p.2, fun c =>
        (fun l => c l.castSucc, c (Fin.last k)), fun ⟨p, b⟩ => Prod.ext (funext fun l =>
        Fin.snoc_castSucc (α := fun _ => Bool) b p l) (Fin.snoc_last (α := fun _ => Bool) b p), fun
        c => funext fun l => Fin.lastCases (Fin.snoc_last _ _) (fun j => Fin.snoc_castSucc _ _ j) l⟩
      rw [← eS.sum_comp, sum_prod_type]; simp only [eS, Equiv.coe_fn_mk]
      refine Fin.lastCases ?_ (fun i₀ => ?_) i
      · have hu : ∀ p b, (fun l : Fin k => Function.update (Fin.snoc (α := fun _ => Bool) p b)
          (Fin.last k) v l.castSucc) = p := fun p b => funext fun l => by
          rw [Function.update_of_ne (Fin.castSucc_ne_last l), Fin.snoc_castSucc]
        have hs : ∀ p : Fin k → Bool, (∑ b : Bool, if b = u then dMU (Rot := Rot) k p p * dM (k +
          1) b v else 0) = dMU k p p * dM (k + 1) u v := fun p => by
          cases u <;> simp
        simp only [Fin.val_last, Fin.snoc_last, dMU, Fin.snoc_castSucc, Function.update_self, hu,
          hs, ← sum_mul, dMatU_sum_diag, one_mul]
      · have hu : ∀ p b, (fun l : Fin k => Function.update (Fin.snoc (α := fun _ => Bool) p b)
          i₀.castSucc v l.castSucc) = Function.update p i₀ v := fun p b => funext fun l => by
          by_cases h : l = i₀
          · subst h; simp
          · rw [Function.update_of_ne (Fin.castSucc_inj.not.mpr h), Fin.snoc_castSucc,
              Function.update_of_ne h]
        have hl : ∀ p b, Function.update (Fin.snoc (α := fun _ => Bool) p b) i₀.castSucc v (Fin.last
          k) = b := fun p b => by
          rw [Function.update_of_ne (Fin.castSucc_ne_last i₀).symm, Fin.snoc_last]
        have hs : ∀ p : Fin k → Bool, (∑ b : Bool, if p i₀ = u then dMU (Rot := Rot) k p
          (Function.update p i₀ v) * dM (k + 1) b b else 0) = if p i₀ = u then dMU k p
          (Function.update p i₀ v) else 0 := fun p => by
          by_cases hp : p i₀ = u <;> simp [hp, ← mul_add, add_comm (dM _ true true), dM_id]
        simp only [Fin.val_castSucc, Fin.snoc_castSucc, dMU, Fin.snoc_last, hu, hl, ih i₀ u v, hs]
  let _ := Classical.decEq Rot
  have hZ : ∀ e f, Z e f = (if dChg step n e = dChg step n f then dTr (Z e f) else 0) • 1 := by
    intro e f; set θ := dChg step n e - dChg step n f; let z := Z e f
    have hzN : z ∈ (dQ step 1).commutant := sm_vna _ _ _ fun a _ => sm_vna _ _ _ fun b _
      => (dQ step 1).commutant.mul_mem ((dQ step 1).commutant.mul_mem (dMatU_mem_Ncomm step n b a)
      ((dQ step 1).commutant.mul_mem (dMatU_mem_Ncomm step n f e) hxN')) (dMatU_mem_Ncomm step n a
      b)
    have hzR0 : ∀ w, z * dR0 step w = dR0 step (orbAct (dihTh (-θ)) w) * z := fun w => by
      dsimp only [z, Z]; simp only [sum_mul, mul_sum]
      refine usm fun a => usm fun b => ?_
      rw [mul_assoc _ _ (dR0 step w), dMatU_dR0_conj, mul_assoc (dMU n b a),
        ← mul_assoc (dMU n f e * x), mul_assoc (dMU n f e),
        ← hxM _ (Or.inl (Or.inl ⟨_, rfl⟩)), ← mul_assoc (dMU n f e), dMatU_dR0_conj]
      simp only [mul_assoc]; rw [← mul_assoc (dMU n b a), dMatU_dR0_conj]
      simp only [← orbAct_mul, ← dihTh_add, mul_assoc]; exact congr_arg₂ (· * ·)
        (congr_arg (fun t => dR0 step (orbAct (dihTh t) w)) (by dsimp only [θ]; abel)) rfl
    set T := dLTh θ * z; have hTR : T ∈ dMInf step := by
      rintro s (⟨w, rfl⟩ | ⟨j, u, v, rfl⟩)
      · symm; rw [mul_assoc, hzR0, ← mul_assoc, hLR0, ← orbAct_mul, ← dihTh_add, add_neg_cancel,
          dihTh_zero, orbAct_one, mul_assoc]
      · have hRQ_th : dRQ (Rot := Rot) j u v * dLTh θ = dLTh θ * dRQ j u v :=
          l2_op_ext fun ⟨w, p⟩ => by simp [dLTh, permOp_l2e, dRQ_l2e, map_sum, map_smul]
        dsimp only [T]; rw [← mul_assoc, hRQ_th, mul_assoc, mul_assoc]
        refine congr_arg (dLTh θ * ·) ?_
        dsimp only [z, Z]; simp only [mul_sum, sum_mul]; refine usm fun a =>
          usm fun b => by
            simp only [mul_assoc]; rw [← mul_assoc (dRQ j u v), dMatU_dRQ_comm,
              mul_assoc (dMU n b a), ← mul_assoc (dRQ j u v), dMatU_dRQ_comm,
              mul_assoc (dMU n f e), ← mul_assoc (dRQ j u v),
              hxM _ (Or.inl (Or.inr ⟨j, u, v, rfl⟩)), mul_assoc x, dMatU_dRQ_comm]
    have hTM : ∀ j ≥ 1, ∀ u v, dM j u v * T = T * dM j u v := fun j hj u v => by
      dsimp only [T]; rw [← mul_assoc, dM_dLTh_comm, mul_assoc, mul_assoc]
      refine congr_arg (dLTh θ * ·) ?_
      by_cases hjn : j ≤ n
      · have hzc : ∀ c d, dMU n c d * z = z * dMU n c d := fun c d => by
          have hL : ∀ a b, dMU n c d * (dMU n b a * (dMU n f e * x) * dMU n a b) = if b = d
            then dMU n c a * (dMU n f e * x) * dMU n a d else 0 := fun a b => by
            rw [← mul_assoc, ← mul_assoc, dMatU_mul]; by_cases h : d = b
            · subst h; simp only [↓reduceIte, mul_assoc]
            · rw [if_neg h, if_neg (Ne.symm h), zero_mul, zero_mul]
          have hR : ∀ a b, dMU n b a * (dMU n f e * x) * dMU n a b * dMU n c d = if b = c
            then dMU n c a * (dMU n f e * x) * dMU n a d else 0 := fun a b => by
            rw [mul_assoc, dMatU_mul]; by_cases h : b = c <;> simp [h]
          dsimp only [z, Z]; simp only [mul_sum, sum_mul, hL, hR, sum_ite_eq', mem_univ, ↓reduceIte]
        conv_lhs => rw [show j = (⟨j - 1, by omega⟩ : Fin n).1 + 1 by dsimp; omega, hdm]
        conv_rhs => rw [show j = (⟨j - 1, by omega⟩ : Fin n).1 + 1 by dsimp; omega, hdm]
        rw [sum_mul, mul_sum]; exact usm fun c => by split_ifs <;> simp [hzc]
      · have hmc : ∀ c d, dM (Rot := Rot) j u v * dMU n c d = dMU n c d * dM j u v :=
          fun c d => dMatU_comm_gt n c d (by omega) u v
        dsimp only [z, Z]; simp only [mul_sum, sum_mul]; refine usm fun a =>
          usm fun b => by
            simp only [← mul_assoc, hmc]; simp only [mul_assoc, hmc]
            rw [← mul_assoc (dM j u v), hxM _ (Or.inr (Or.inr ⟨j, u, v, by omega, rfl⟩)),
              mul_assoc, hmc]
    have hvan := dQ_comm_vanish step θ hTR fun m => by
      have hm : dL0 (orbGen m 1) + dL0 (orbGen m dihA) ∈ dQ step 0 := by
        simpa only [dSymL, show dchi (orbGen m (1 : Dih Rot)) = 1 from mul_one 1, one_smul,
          orbAct_orbGen, mul_one] using dSymL_mem step (orbGen m (1 : Dih Rot))
      have h1 := congr_arg (fun S => (dLTh θ * S) dOmega)
        ((mem_commutant_iff.mp (vna_le_commutant (dQ_mono step (by omega)) hzN)) _ hm).symm
      have h0 : dL0 (Rot := Rot) (orbGen m 1) dOmega + dL0 (orbGen m dihA) dOmega = dR0 step (orbGen
        m 1) dOmega + dR0 step (orbGen m dihA) dOmega := by
        simp [dOmega, dL0, dR0, permOp_l2e, dqOf_zero, dihTh_zero, orbAct_one]
      have hl : ((dLTh θ * ((dL0 (orbGen m 1) + dL0 (orbGen m dihA)) * z)) : DOp Rot) dOmega = dL0
        (orbGen m (dihTh θ)) (T dOmega) + dL0 (orbGen m (dihTh θ * dihA)) (T dOmega) := by
        dsimp only [T]
        simp only [mul_add, add_mul, ← mul_assoc, hLL0, orbAct_orbGen, mul_one, add_apply,
          cmul]
      rw [← hl, h1, ← mul_assoc, cmul T, add_apply, h0, map_add, ← cmul T,
        ← hTR _ (Or.inl ⟨_, rfl⟩), ← cmul T, ← hTR _ (Or.inl ⟨_, rfl⟩)]
      simp only [cmul]
    have hT0 : ∀ i, T * dLam step 0 i = dLam step 0 i * T := fun i => by
      have hg : dLTh (Rot := Rot) θ * dL0 dg0 = dL0 dg0 * dLTh θ := by rw [hLL0, orbAct_dg0]
      have hk : ∀ a b, dLTh θ * dK step 0 a b = dK step 0 a b * dLTh θ := fun a b => by
        dsimp only [dK]; rw [← mul_assoc, hLL, add_comm θ, ← hLL, mul_assoc, ← dM_dLTh_comm,
          ← mul_assoc]
      rw [mul_assoc, mem_commutant_iff.mp hzN _ (dLam_mem step 0 i), ← mul_assoc,
        show dLTh θ * dLam step 0 i = dLam step 0 i * dLTh θ by
          fin_cases i
          · exact (mul_one _).trans (one_mul _).symm
          · dsimp only [Fin.isValue, dLam]; simp only [mul_sub, sub_mul, ← mul_assoc, hg]
            simp only [mul_assoc, ← dM_dLTh_comm]
          · dsimp only [Fin.isValue, dLam]; simp only [mul_add, add_mul, hk]
          · dsimp only [Fin.isValue, dLam]; simp only [mul_sub, sub_mul, ← mul_assoc, hg]
            simp only [mul_assoc, hk],
        mul_assoc]
    have hTc : T = (T dOmega) (1, 0) • 1 := eq_of_sub_eq_zero ((dGNS step).1 _ ((dMInf step).sub_mem
      hTR ((dMInf step).smul_mem (dMInf step).one_mem _)) (l2_ext (fun ⟨w, p⟩ => by
          simp only [sub_apply, smul_apply, one_apply_eq_self, l2_sub, l2_smul, l2_zero]
          by_cases h : w = 1 ∧ p = 0
          · rcases h with ⟨rfl, rfl⟩; rw [dOmega, l2e_self, mul_one, sub_self]
          · have hz0 : (T dOmega) (w, p) = 0 := if hw : w = 1 then by
              subst hw; have ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
                by_contra ha; exact h ⟨rfl, Finsupp.ext fun j => not_not.mp fun m => ha ⟨j, m⟩⟩
              exact if hj0 : j = 0 then dQ_comm_qubit_zero step 0 hTR hT0 p (hj0 ▸ hj)
                else dQ_vec_support step hTR j (hTM j (by omega)) 1 p hj
            else hvan.1 w p hw
            rw [hz0, dOmega, l2e_eq_zero (show ((w, p) : DIdx Rot) ≠ (1, 0) from fun e =>
              h ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2⟩), mul_zero, sub_zero])))
    by_cases hce : dChg step n e = dChg step n f
    · have hTz : T = Z e f := by simp [T, z, θ, sub_eq_zero.mpr hce, hL0]
      rw [if_pos hce, ← hTz]; conv_lhs => rw [hTc]
      congr 1; simp [dTr, dOmega, l2_inner_l2e]
    · rw [if_neg hce, zero_smul, ← show dLTh (-θ) * T = Z e f by
        dsimp only [T, z]; rw [← mul_assoc, hLL, neg_add_cancel, hL0, one_mul], hTc,
        hvan.2 0 (by rw [dqOf_zero]; exact (sub_ne_zero.mpr hce).symm), zero_smul, mul_zero]
  let S : (Fin n → Bool) → (Fin n → Bool) → ℂ := fun e f =>
    if dChg step n e = dChg step n f then dTr (Z e f) else 0
  refine ⟨S, fun e f h => if_neg h, fun e f => ?_,
    mat_expand (dMU n) (dMatU_mul n) (dMatU_sum_diag n) x S hZ⟩
  have hcb : dChg step n (dBar e) = dChg step n (dBar f) ↔ dChg step n e = dChg step n f := by
    simp only [dChg_eq_zsmul, dChgZ_bar, sub_smul, sub_right_inj]
  by_cases hc : dChg step n e = dChg step n f; swap
  · simp [S, hc, hcb.not.mpr hc]
  simp only [S, if_pos hc, if_pos (hcb.mpr hc)]
  have hP : ∀ (k : ℕ) (a b : Fin k → Bool), dPhi * dMU (Rot := Rot) k a b = dMU k (dBar a) (dBar
    b) * dPhi := by
    intro k; induction k with
    | zero => intros; simp [dMU]
    | succ k ih =>
      intros; simp only [dMU, ← mul_assoc, ih]; simp only [mul_assoc, dPhi_dM_conj]; rfl
  let bE : Equiv.Perm (Fin n → Bool) :=
    ⟨dBar, dBar, fun _ => funext fun _ => Bool.not_not _, fun _ => funext fun _ => Bool.not_not _⟩
  have hPZ : dPhi * Z e f = Z (dBar e) (dBar f) * dPhi := by
    simp only [Z, mul_sum, sum_mul, ← mul_assoc, hP]
    simp only [mul_assoc, hP, hxM dPhi (Or.inr (Or.inl rfl))]
    refine (Equiv.sum_comp bE fun a => ∑ b, dMU n (dBar b) a * (dMU n (dBar f) (dBar e) * (x *
      (dMU n a (dBar b) * dPhi)))).trans (usm fun a => Equiv.sum_comp bE fun b => dMU n b
      a * (dMU n (dBar f) (dBar e) * (x * (dMU n a b * dPhi))))
  dsimp only [dTr]; rw [← dPhi_omega, ← cmul _ dPhi, ← hPZ, cmul,
    ← l2_adj_l, dPhi_star, dPhi_omega, dPhi_omega]
omit [AddCommGroup Rot] in
private lemma dM1_mul_dMatU (m : ℕ) (a b : Fin (m + 1) → Bool) : dM (Rot := Rot) 1 (a 0) (a 0) *
  dMU (m + 1) a b = dMU (m + 1) a b := by
  induction m with
  | zero =>
    have ha : a = fun _ => a 0 := funext fun i => by fin_cases i; rfl
    conv_lhs => rw [ha]
    conv_rhs => rw [ha]
    simp [dMU, dM_mul_same]
  | succ m ih =>
    have h1 : dM (Rot := Rot) 1 (a 0) (a 0) * dMU (m + 1) (fun i => a i.castSucc) (fun i => b
      i.castSucc) = dMU (m + 1) (fun i => a i.castSucc) (fun i => b i.castSucc) := ih (fun i => a
      i.castSucc) (fun i => b i.castSucc)
    exact (mul_assoc (dM (Rot := Rot) 1 (a 0) (a 0)) (dMU (m + 1) (fun i => a i.castSucc) (fun i
      => b i.castSucc)) _).symm.trans (congr_arg (· * _) h1)
omit [AddCommGroup Rot] in
private lemma dEj0_dM0_dM1 (a : Bool) : dEj (Rot := Rot) 0 * dM 0 a a * dM 1 a a = dEj 0 * dM 1 a a
  := by
  have ht : ∀ u v : Bool, dM (Rot := Rot) 0 u v * dM 1 u v * dM 0 a a * dM 1 a a = dM 0 u v * dM 1 u
    v * dM 1 a a := fun u v => by
    have hc : dM (Rot := Rot) 1 u v * dM 0 a a = dM 0 a a * dM 1 u v :=
      dM_comm_ne (by omega) u v a a
    rw [mul_assoc (dM 0 u v), hc, ← mul_assoc (dM 0 u v), dM_mul_same,
      mul_assoc (dM 0 u v), dM_mul_same]
    by_cases hv : v = a
    · subst hv; simp [mul_assoc, dM_mul_same]
    · simp [hv]
  simp only [dEj, smul_mul_assoc, sum_mul]
  exact congr_arg _ (usm fun u => usm fun v => ht u v)
private lemma dMonomial_slice (step : Rot) (k : ℕ) (hk : 1 ≤ k) :
    let N := dQ step 1; let Mk := dQ step (k + 2)
    let Reach : Bool × (Fin k → Bool) → Prop := fun cb =>
      ∃ g, dChg step (k + 1) (dCons false g) = dChg step (k + 1) (dCons cb.1 cb.2)
    let _ : DecidablePred Reach := fun _ => Classical.propDecidable _
    let Rset : Finset (Bool × (Fin k → Bool)) := univ.filter Reach
    ∃ (r : ℕ) (nu : Fin r → DOp Rot), (∀ i, nu i ∈ N.commutant ∧ nu i ∈ Mk) ∧
      let Pk := ∑ i, star (nu i) * dEj 0
  * nu i
      IsCanonicalLevelProjection N Mk (dEj 0) Pk ∧ dTr Pk = (Rset.card : ℂ) * (2⁻¹ : ℂ) ^ (k + 1)
  ∧ (Rset = univ → Pk = 1) := by
  intro N Mk Reach _ Rset; have hbn : ∀ g : Fin k → Bool, g ≠ dBar g := fun g e => by
    have := congr_fun e ⟨0, hk⟩; dsimp only [dBar] at this; cases g ⟨0, hk⟩ <;> simp at this
  have hbc : ∀ c (g : Fin k → Bool), dBar (dCons c g) = dCons (!c) (dBar g) :=
    fun _ _ => funext fun m => by cases m using Fin.cases <;> rfl
  have hce : ∀ e : Fin (k + 1) → Bool, dCons (e 0) (fun j => e j.succ) = e :=
    fun _ => funext fun m => by cases m using Fin.cases <;> rfl
  let cE : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
    ⟨fun cb => dCons cb.1 cb.2, fun e => (e 0, fun j => e j.succ), fun ⟨_, _⟩ => rfl, hce⟩
  let bP : Equiv.Perm (Bool × (Fin k → Bool)) := ⟨fun cb => (!cb.1, dBar cb.2), fun cb => (!cb.1,
    dBar cb.2), fun ⟨c, b⟩ => Prod.ext c.not_not (funext fun j => (b j).not_not), fun ⟨c, b⟩ =>
    Prod.ext c.not_not (funext fun j => (b j).not_not)⟩
  let D : Bool → (Fin (k + 1) → Bool) → DOp Rot := fun a e => dM 0 a a * dMU (k + 1) e e
  have hdm : ∀ a₁ a₂ e₁ e₂, D a₁ e₁ * D a₂ e₂ = if a₁ = a₂ ∧ e₁ = e₂ then D a₁ e₁ else 0 :=
    fun a₁ a₂ e₁ e₂ => by
      dsimp only [D]; rw [mul_assoc, ← mul_assoc (dMU ..), ← dMatU_comm_zero, mul_assoc (dM ..),
        ← mul_assoc, dM_mul_same, dMatU_mul]
      by_cases h1 : a₁ = a₂ <;> by_cases h2 : e₁ = e₂ <;> simp [h1, h2]
  let nuS : { cb // cb ∈ Rset } → DOp Rot := fun ⟨cb, hcb⟩ => let g := (mem_filter.mp hcb).2.choose
    (sqrt 2 : ℂ) • (dMU (k + 1) (dCons false g) (cE cb) + dMU (k + 1) (dBar (dCons false g))
    (dBar (cE cb)))
  have hnm : ∀ z, nuS z ∈ N.commutant ∧ nuS z ∈ Mk := fun ⟨_, h⟩ =>
    let ⟨h1, h2⟩ := dPair_mem_relComm step _ _ (mem_filter.mp h).2.choose_spec
    ⟨N.commutant.smul_mem h1 _, Mk.smul_mem h2 _⟩
  let eqv : Fin (Fintype.card { cb // cb ∈ Rset }) ≃ { cb // cb ∈ Rset } := (Fintype.equivFin
    _).symm
  refine ⟨_, fun i => nuS (eqv i), fun i => hnm (eqv i), ?_⟩
  intro Pk; have hPk : Pk = ∑ cb ∈ Rset, (D false (cE cb) + D true (cE (bP cb))) := by
    refine (eqv.sum_comp fun z => star (nuS z) * dEj 0 * nuS z).trans
      ((sum_congr rfl fun ⟨⟨c, b⟩, h⟩ _ => ?_).trans (sum_coe_sort Rset _))
    have hc1 : (sqrt 2 : ℂ) * ((sqrt 2 : ℂ) * ((2⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [← mul_assoc, csqrt2_sq]; push_cast; norm_num
    simp only [nuS, cE, bP, D, Equiv.coe_fn_mk, hbc, Bool.not_false, star_smul, star_add,
      dMatU_star, star_def, conj_ofReal, add_mul, mul_add, dMatU_dEj0_dMatU,
      ↓reduceIte, if_neg (hbn _), if_neg (hbn _).symm, smul_mul_assoc,
      mul_smul_comm, smul_zero, add_zero, zero_add, smul_add, smul_smul, hc1, one_smul]
  have hst : star Pk = Pk := by
    rw [hPk]; simp [D, star_sum, star_add, star_mul, dM_star, dMatU_star, dMatU_comm_zero]
  refine ⟨⟨hst, ?_, ⟨_, _, fun i => hnm (eqv i), rfl⟩, fun x hxN hxM => ?_⟩, ?_, fun hu => ?_⟩
  · rw [hPk, sum_mul]; refine sum_congr rfl fun cb hcb => ?_
    rw [mul_sum, sum_eq_single cb (fun cb' _ h => by
      simp [add_mul, mul_add, hdm, cE.injective.eq_iff, bP.injective.eq_iff, h.symm])
      fun h => (h hcb).elim]
    simp [add_mul, mul_add, hdm]
  · rcases dRelComm_eq_mat step (k + 1) (vna_star hxN) (vna_star hxM) with ⟨S, hSc, _, hy⟩
    suffices hs : dEj 0 * star x * Pk = dEj 0 * star x by
      simpa only [star_mul, star_star, hst, (dStep_jones step 0).1.2.2.2.1, mul_assoc] using
        congr_arg star hs
    simp only [hy, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
    refine usm fun e => usm fun f => ?_
    by_cases h0 : S e f = 0; · simp [h0]
    have hch : dChg step (k + 1) e = dChg step (k + 1) f := not_not.mp (mt (hSc e f) h0)
    refine congr_arg _ ?_
    have heM : dEj 0 * dMU (k + 1) e f = dEj 0 * dMU (k + 1) e f * D (e 0) f := by
      simp only [D, mul_assoc, ← mul_assoc (dMU _ e f), ← dMatU_comm_zero, dMatU_mul, ↓reduceIte]
      conv_rhs => rw [← dM1_mul_dMatU k e f, ← mul_assoc (dM 0 ..), ← mul_assoc, ← mul_assoc,
        dEj0_dM0_dM1, mul_assoc, dM1_mul_dMatU]
    have hDP : D (e 0) f * Pk = D (e 0) f := by
      rw [hPk, mul_sum]; cases he0 : e 0
      · rw [sum_eq_single (cE.symm f) (fun cb _ h => by
            have hn : f ≠ cE cb := fun q => h (cE.injective (by simpa using q.symm))
            simp [mul_add, hdm, hn])
          fun h => (h (mem_filter.mpr ⟨mem_univ _, ⟨fun j => e j.succ, by
            simpa [cE, hce, ← he0] using hch⟩⟩)).elim]
        simp [mul_add, hdm]
      · rw [sum_eq_single (bP (cE.symm f)) (fun cb _ h => by
            have hn : f ≠ cE (bP cb) := fun q => h (bP.injective ((cE.injective
              (q.symm.trans (cE.apply_symm_apply f).symm)).trans (bP.left_inv _).symm))
            simp [mul_add, hdm, hn])
          fun h => (h (mem_filter.mpr ⟨mem_univ _, ⟨dBar fun j => e j.succ, by
            have hb : dChg step (k + 1) (dBar e) = dChg step (k + 1) (dBar f) := by
              simp only [dChg_eq_zsmul, dChgZ_bar, sub_smul] at hch ⊢; rw [hch]
            conv_lhs at hb => rw [← hce e, hbc, he0]
            simpa [cE, bP, ← hbc, hce] using hb⟩⟩)).elim]
        simp [mul_add, hdm, show bP (bP (cE.symm f)) = cE.symm f from bP.left_inv _]
    conv_lhs => rw [heM]; rw [mul_assoc, hDP, ← heM]
  · have htr1 : ∀ cb, dTr (D false (cE cb)) + dTr (D true (cE (bP cb))) =
        (2⁻¹ : ℂ) ^ (k + 1) := fun _ => by simp only [D, dTr_diag, pow_succ]; ring
    simp only [hPk, dTr, sum_apply, add_apply, inner_sum, inner_add_right]
    simp_rw [show ∀ T, @inner ℂ _ _ dOmega (T dOmega) = dTr T from fun _ => rfl, htr1]
    simp [sum_const, nsmul_eq_mul]
  · rw [hPk, hu, sum_add_distrib]; simp only [D, ← mul_sum]
    rw [cE.sum_comp fun e => dMU (Rot := Rot) (k + 1) e e,
      Equiv.sum_comp bP fun cb => dMU (Rot := Rot) (k + 1) (cE cb) (cE cb),
      cE.sum_comp fun e => dMU (Rot := Rot) (k + 1) e e, dMatU_sum_diag, mul_one, mul_one, dM_id]
private lemma dTower_irr (step : Rot) (hstep : step ≠ 0) : let Nsub := dQ step 0; let N := dQ step 1
  let M : ℕ → VonNeumannAlgebra (L2 (DIdx Rot)) := fun k => dQ step (k + 2)
  let E : ℕ → DOp Rot → DOp Rot := fun k => dE (k + 1); let e : ℕ → DOp Rot := fun k => dEj (k + 1)
  IsFiniteIndexJonesTower
  N M dTr E e 4 ∧ IsDownwardTunnel Nsub N (M 0) dTr (dE 0) (dEj 0) 4 ∧ (∀ x ∈ N.commutant, x ∈ M 0 →
  ∃ c : ℂ, x = c • 1) := by
  intro Nsub N M E e
  have hT : IsFiniteIndexJonesTower N M dTr E e 4 := ⟨by norm_num, dQ_isII1Factor step 1, fun k =>
    dQ_isII1Factor step (k + 2), (dGNS step).2 1, fun k => (dGNS step).2 (k + 2), (dStep_jones step
    1).1, fun k => (dStep_jones step (k + 2)).1, fun k => (dE_condExp step (k + 1)).2, fun k =>
    (dStep_jones step (k + 1)).2.1, fun k => ⟨4, dLam step (k + 1), (dStep_jones step (k + 1)).2.2⟩⟩
  let eqv : Fin 4 ≃ Bool × Bool := finProdFinEquiv.symm.trans (prodCongr finTwoEquiv finTwoEquiv)
  let beta : Fin 4 → DOp Rot := fun i => (sqrt 2 : ℂ) • dM 1 (eqv i).1 (eqv i).2
  have hbeta : IsRightPimsnerPopaBasis N.commutant (dEj 0) beta := by
    refine ⟨fun i => N.commutant.smul_mem
      (subset_commutant_vnaOfComm (Or.inr (Or.inr ⟨1, (eqv i).1, (eqv i).2, le_rfl, rfl⟩))) _, ?_⟩
    have ht : ∀ i : Fin 4, star (beta i) * dEj 0 * beta i = (2 : ℂ) • (dM 1 (eqv i).2 (eqv i).1 *
      dEj 0 * dM 1 (eqv i).1 (eqv i).2) := fun _ => by
      simp only [beta, star_smul, dM_star, star_def, conj_ofReal,
        smul_mul_assoc, mul_smul_comm, smul_smul, csqrt2_sq]
    have htm : ∀ a b : Bool, (2 : ℂ) • (dM (Rot := Rot) 1 b a * dEj 0 * dM 1 a b) = dM 0 a a * dM 1
      b b := fun a b => by
      simp only [dEj, mul_smul_comm, smul_mul_assoc, smul_smul]
      rw [show (2 : ℂ) * ((2⁻¹ : ℝ) : ℂ) = 1 by push_cast; norm_num, one_smul]
      have h1 : ∀ u v : Bool, dM (Rot := Rot) 1 b a * (dM 0 u v * dM 1 u v) * dM 1 a b = if a = u ∧
        v = a then dM 0 u v * dM 1 b b else 0 := fun u v => by
        rw [← mul_assoc, dM_comm_ne (by omega), mul_assoc (dM 0 u v), dM_mul_same]
        cases a <;> cases b <;> cases u <;> cases v <;> simp [mul_assoc, dM_mul_same]
      simp only [sum_bool, mul_add, add_mul, h1]; cases a <;> simp
    simp_rw [ht]
    rw [eqv.sum_comp fun p : Bool × Bool => (2 : ℂ) • (dM 1 p.2 p.1 * dEj 0 * dM 1 p.1 p.2),
      sum_prod_type]
    simp_rw [htm]; simp only [sum_bool]
    calc _ = (dM (Rot := Rot) 0 false false + dM 0 true true) *
          (dM 1 false false + dM 1 true true) := by simp only [add_mul, mul_add]; abel
      _ = 1 := by rw [dM_id, dM_id, mul_one]
  have hTun : IsDownwardTunnel Nsub N (M 0) dTr (dE 0) (dEj 0) 4 := ⟨dQ_isII1Factor step 0, (dGNS
    step).2 0, (dStep_jones step 0).1, (dE_condExp step 0).2, (dStep_jones step 0).2.1, ⟨4, dLam
    step 0, (dStep_jones step 0).2.2⟩, ⟨4, beta, hbeta⟩⟩
  have hirr : ∀ x ∈ N.commutant, x ∈ M 0 → ∃ c : ℂ, x = c • 1 := by
    intro x hxN' hxM0; rcases dRelComm_eq_mat step 1 hxN' hxM0 with ⟨S, hSc, hSb, rfl⟩
    have h01 : S (fun _ => false) (fun _ => true) = 0 :=
      hSc _ _ (by simp [dChg, sgnPow, bval, hstep.symm])
    have h10 : S (fun _ => true) (fun _ => false) = 0 :=
      hSc _ _ (by simp [dChg, sgnPow, bval, hstep])
    have h11 : S (fun _ => true) (fun _ => true) = S (fun _ => false) (fun _ => false) := by
      exact hSb (fun _ => false) (fun _ => false)
    refine ⟨S (fun _ => false) (fun _ => false), ?_⟩
    let heqv : Bool ≃ (Fin 1 → Bool) :=
      ⟨fun u _ => u, fun e => e 0, fun _ => rfl, fun e => funext fun m => by fin_cases m; rfl⟩
    rw [← heqv.sum_comp]; simp_rw [← heqv.sum_comp]
    simp only [heqv, Equiv.coe_fn_mk, sum_bool, h01, h10, h11, zero_smul, add_zero,
      zero_add, ← smul_add, dMU, one_mul]
    rw [add_comm (dM 1 true true), dM_id]
  exact ⟨hT, hTun, hirr⟩
private lemma dTower_P0 {st : Rot} (hT : IsFiniteIndexJonesTower (dQ st 1) (fun k => dQ st (k + 2))
  dTr (fun k => dE (k + 1)) (fun k => dEj (k + 1)) 4) (hTun : IsDownwardTunnel (dQ st 0) (dQ st 1)
  (dQ st 2) dTr (dE 0) (dEj 0) 4) (hirr : ∀ x, x ∈ (dQ st 1).commutant → x ∈ dQ st 2 → ∃ c : ℂ, x =
  c • 1) : IsCanonicalLevelProjection (dQ st 1) (dQ st 2) (dEj 0) (dEj 0) ∧ dTr (dEj (Rot := Rot) 0)
  = (1 : ℂ) / 4 := ⟨⟨hTun.2.2.1.2.2.2.1, hTun.2.2.1.2.2.2.2.1,
    ⟨1, fun _ => 1, fun _ => ⟨(dQ st 1).commutant.one_mem, (dQ st 2).one_mem⟩, by simp⟩,
    fun x hN hM => by rcases hirr x hN hM with ⟨c, rfl⟩; simp [hTun.2.2.1.2.2.2.2.1]⟩,
    by simpa [hT.2.2.2.1.1] using hTun.2.2.2.2.1 1 (dQ st 1).one_mem⟩
private lemma dSlice_lt (st : Rot) {k : ℕ} (hk : 1 ≤ k) (hno : ∀ g : Fin k → Bool, dChgZ (k + 1)
  (dCons false g) • st ≠ dChgZ (k + 1) (dCons true (dGMax k)) • st) : ∃ Pk : DOp Rot,
  IsCanonicalLevelProjection (dQ st 1) (dQ st (k + 2)) (dEj 0) Pk ∧ dTr Pk = 1 - ((1 : ℂ) / 2) ^ (k
  + 1) := by
  rcases dMonomial_slice st k hk with ⟨r, nu, _, hcan, htr, _⟩
  let R : Bool × (Fin k → Bool) → Prop := fun cb =>
    ∃ g, dChg st (k + 1) (dCons false g) = dChg st (k + 1) (dCons cb.1 cb.2)
  let _ : DecidablePred R := fun _ => Classical.propDecidable _
  have hiff : ∀ cb, R cb ↔ cb ≠ (true, dGMax k) := fun ⟨c, b⟩ => by
    cases c
    · exact ⟨fun _ h => Bool.noConfusion (Prod.mk.inj h).1, fun _ => ⟨b, rfl⟩⟩
    · simp only [R, dChg_eq_zsmul, ne_eq, Prod.mk.injEq, true_and]
      refine ⟨fun ⟨g, hg⟩ hb => hno g (hb ▸ hg), fun hb => ?_⟩
      rcases dSubChgZ_bounds k b with ⟨hlo, hhi⟩
      have := lt_of_le_of_ne hhi (mt (dSubChgZ_eq_max_iff k b).mp hb)
      obtain ⟨g, hg⟩ := dSubChgZ_surj k (1 + dSubChgZ k b) (by omega) (by omega)
      exact ⟨g, by simp [dChgZ_cons, bval, hg]⟩
  have hcard : (univ.filter R).card = 2 ^ (k + 1) - 1 := by
    rw [show univ.filter R = univ.erase (true, dGMax k) by ext cb; simp [hiff cb],
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fun, card_fin, Fintype.card_bool, pow_succ']
  refine ⟨∑ i, star (nu i) * dEj 0 * nu i, hcan, ?_⟩
  rw [htr, hcard, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, one_div, sub_mul, one_mul, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

/-- **Theorem 5 (Irreducible index-`4` Bisch-Haagerup `D_infinity` counterexample).**
There exists an irreducible index-`4` inclusion `N ≤ M 0` of type `II_1` factors on a complex
Hilbert space `H` with full Markov Jones tower `M`, downward tunnel `Nsub`, and canonical dual
commutant basic construction `(M 0)' ≤ N' ≤ Nsub'` such that:
1. `(M 0)' ≤ N'` admits no finite right Pimsner-Popa basis from `⋃ k, (N' ∩ M k)` (for `eDual`, and
   likewise for every dual basic construction realization `(C₁', ED₁, e₁)`);
2. for every `K : ℕ`, there is an explicit nonzero element `w ∈ N' ∩ M (K + 1)` strictly
   `EDual`-orthogonal to `N' ∩ M K` (`EDual (w * star mu) = 0` for all `mu ∈ N' ∩ M K`);
3. the canonical level-`k` slice projections `P k` satisfy `tr (P 0) = 1 / 4` and
   `tr (P k) = 1 - (1 / 2) ^ (k + 1)` for every `k ≥ 1`. -/
theorem exists_irreducible_index_four_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (Nsub N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ)
      (E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)) (e : ℕ → H →L[ℂ] H)
      (ESub EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDual : H →L[ℂ] H),
      IsFiniteIndexJonesTower N M tr E e 4 ∧
      IsDownwardTunnel Nsub N (M 0) tr ESub eDual 4 ∧
      IsDualCommutantBasicConstruction N (M 0) Nsub.commutant (e 0) 4 EDual eDual ∧
      (∀ x : H →L[ℂ] H, x ∈ N.commutant → x ∈ M 0 → ∃ c : ℂ, x = c • 1) ∧
      ¬ HasHigherRelCommBasis N M eDual ∧
      (∀ (C₁' : VonNeumannAlgebra H) (ED₁ : (H →L[ℂ] H) → (H →L[ℂ] H)) (e₁ : H →L[ℂ] H),
        IsDualCommutantBasicConstruction N (M 0) C₁' (e 0) 4 ED₁ e₁ →
        ¬ HasHigherRelCommBasis N M e₁) ∧
      (∀ K : ℕ, ∃ w : H →L[ℂ] H, w ∈ N.commutant ∧ w ∈ M (K + 1) ∧ w ≠ 0 ∧
        ∀ mu : H →L[ℂ] H, mu ∈ N.commutant → mu ∈ M K → EDual (w * star mu) = 0) ∧
      (∃ P : ℕ → H →L[ℂ] H, (∀ k : ℕ, IsCanonicalLevelProjection N (M k) eDual (P k)) ∧
        tr (P 0) = (1 : ℂ) / 4 ∧
        ∀ k : ℕ, 1 ≤ k → tr (P k) = 1 - ((1 : ℂ) / 2) ^ (k + 1)) := by
  rcases dTower_irr (1 : ℤ) one_ne_zero with ⟨hT, hTun, hirr⟩
  let Nsub := dQ (1 : ℤ) 0; let N := dQ (1 : ℤ) 1; let M k := dQ (1 : ℤ) (k + 2)
  let E (k : ℕ) : DOp ℤ → DOp ℤ := dE (k + 1); let e (k : ℕ) : DOp ℤ := dEj (k + 1)
  rcases tunnel_induces_dualBasicConstruction hT hTun with ⟨EDual, _, hDual, _, _, _, _, _⟩
  have hP0 := dTower_P0 hT hTun hirr
  have hPk : ∀ k, 1 ≤ k → ∃ Pk, IsCanonicalLevelProjection N (M k) (dEj 0) Pk ∧
      dTr Pk = 1 - ((1 : ℂ) / 2) ^ (k + 1) := fun k hk => dSlice_lt (1 : ℤ) hk fun g hg => by
    rw [zsmul_one, zsmul_one, dChgZ_cons, dChgZ_cons,
      (dSubChgZ_eq_max_iff k (dGMax k)).mpr rfl] at hg
    simp only [bval] at hg; have := (dSubChgZ_bounds k g).2; push_cast at hg this; omega
  let P : ℕ → DOp ℤ := fun k =>
    if hk : 1 ≤ k then Classical.choose (hPk k hk) else dEj 0
  have hPs : (∀ k, IsCanonicalLevelProjection N (M k) (dEj 0) (P k)) ∧
      dTr (P 0) = (1 : ℂ) / 4 ∧ ∀ k, 1 ≤ k → dTr (P k) = 1 - ((1 : ℂ) / 2) ^ (k + 1) :=
    ⟨fun k => if hk : 1 ≤ k then by simpa only [P, dif_pos hk] using (hPk k hk).choose_spec.1
        else by rw [show P k = dEj 0 from dif_neg hk, show k = 0 by omega]; exact hP0.1,
      by simpa only [P, dif_neg (by omega : ¬ 1 ≤ 0)] using hP0.2,
      fun k hk => by simpa only [P, dif_pos hk] using (hPk k hk).choose_spec.2⟩
  have hno_lvl : ∀ k, ¬ HasLevelRelCommBasis N M (dEj 0) k := fun k =>
    canonical_proj_noBasis (hT.2.2.2.2.1 k).1 (hPs.1 k).2.2.2
      (if hk : 1 ≤ k then by
        rw [hPs.2.2 k hk, one_div]; intro he
        exact pow_ne_zero (k + 1) (inv_ne_zero (two_ne_zero' ℂ)) (by linear_combination -he)
      else by
        have htk : dTr (P k) = (1 : ℂ) / 4 := by rw [show k = 0 by omega]; exact hPs.2.1
        rw [htk]; norm_num)
  have hno_high : ¬ HasHigherRelCommBasis N M (dEj 0) := by
    rintro ⟨m, mu, hbas, hmem⟩
    choose kf hkf using hmem
    exact hno_lvl ((univ : Finset (Fin m)).sup kf) ⟨m, mu, hbas, fun j =>
      ⟨(hkf j).1, tower_mono hT (le_sup (f := kf) (mem_univ j)) (hkf j).2⟩⟩
  have hno_any : ∀ C₁' ED₁ e₁, IsDualCommutantBasicConstruction N (M 0) C₁' (e 0) 4 ED₁ e₁ →
      ¬ HasHigherRelCommBasis N M e₁ := fun C₁' ED₁ e₁ hD₁ => mt
    ((level_relCommBasis_tfae hT hTun hDual.2.1 (⟨fun _ => ⟨N.commutant.one_mem, (M 0).one_mem⟩,
      fun x hxN hxM => by
        rcases hirr x hxN hxM with ⟨c, rfl⟩
        simp [hDual.1.1.2.2.1 _ ((M 0).commutant.smul_mem (M 0).commutant.one_mem c)]⟩ :
      IsSliceRightBasis N (M 0) EDual (fun _ : Fin 1 => (1 : DOp ℤ)))).2.2.2.2.2.2.2
      C₁' ED₁ e₁ hD₁).2.mp hno_high
  have hwit : ∀ K : ℕ, ∃ w : DOp ℤ, w ∈ N.commutant ∧ w ∈ M (K + 1) ∧ w ≠ 0 ∧
      ∀ mu, mu ∈ N.commutant → mu ∈ M K → EDual (w * star mu) = 0 := fun K => by
    let g0 : Fin K → Bool := dGMax K
    have hg0_max : dSubChgZ K g0 = ((K / 2 : ℕ) : ℤ) := (dSubChgZ_eq_max_iff K g0).mpr rfl
    have hg0_min : dSubChgZ K (dBar g0) = -(((K + 1) / 2 : ℕ) : ℤ) := by
      have hb : ∀ u : Bool, bval (!u) = 1 - bval u := fun u => by cases u <;> rfl
      have hsm : ∀ n : ℕ, (∑ j : Fin n, sgnPow (j.1 + 2)) = if n % 2 = 0 then 0 else -1 := by
        intro n; induction n with
        | zero => simp
        | succ m ih =>
          rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]
          by_cases hm : m % 2 = 0
          · rw [if_pos hm, show sgnPow (m + 2) = -1 from if_pos (by omega),
              if_neg (show (m + 1) % 2 ≠ 0 by omega)]; omega
          · rw [if_neg hm, show sgnPow (m + 2) = 1 from if_neg (by omega),
              if_pos (show (m + 1) % 2 = 0 by omega)]; omega
      rw [show dSubChgZ K (dBar g0) = (∑ j : Fin K, sgnPow (j.1 + 2)) - dSubChgZ K g0 by
        simp [dSubChgZ, dBar, hb, mul_sub, sum_sub_distrib], hsm K, hg0_max]
      by_cases hK : K % 2 = 0 <;> simp [hK] <;> omega
    let snC u (g : Fin K → Bool) c : Fin (K + 2) → Bool := Fin.snoc (dCons u g) c
    have hcs u g c : dChgZ (K + 2) (snC u g c) = bval u + dSubChgZ K g + sgnPow (K + 2) * bval c :=
      by simp [snC, dChgZ, Fin.sum_univ_castSucc, ← dChgZ_cons]
    have hbs : ∀ u g c, dBar (snC u g c) = snC (!u) (dBar g) (!c) := fun _ _ _ =>
      funext fun m => Fin.lastCases (by simp [dBar, snC])
        (fun i => by simp only [dBar, snC, Fin.snoc_castSucc]; cases i using Fin.cases <;> rfl) m
    have h0s : ∀ u g c, snC u g c 0 = u := fun _ _ _ => by
      change Fin.snoc _ _ (0 : Fin (K + 1)).castSucc = _; simp [dCons]
    let p1 := if K % 2 = 0 then snC false (dBar g0) false else snC true g0 false
    let p2 := if K % 2 = 0 then snC true (dBar g0) true else snC false g0 true
    have hp12 : dChg (1 : ℤ) (K + 2) p2 = dChg (1 : ℤ) (K + 2) p1 := by
      simp only [dChg_eq_zsmul, zsmul_one, p1, p2]
      by_cases hK : K % 2 = 0
      · simp [hK, hcs, sgnPow, show (K + 2) % 2 = 0 by omega, bval]
      · simp [hK, hcs, show sgnPow (K + 2) = 1 from if_neg (by omega), bval]; ring
    have hforce : ∀ (a b : Fin (K + 1) → Bool) (c : Bool), dChgZ (K + 1) a = dChgZ (K + 1) b →
        (Fin.snoc a c = p1 → p2 0 ≠ b 0) ∧ (Fin.snoc a c = dBar p1 → (dBar p2) 0 ≠ b 0) := by
      intro a b c hab
      have hba : dChgZ (K + 1) b = bval (b 0) + dSubChgZ K (fun j => b j.succ) := by
        conv_lhs => rw [show b = dCons (b 0) fun j => b j.succ from
          funext fun i => by cases i using Fin.cases <;> rfl]
        exact dChgZ_cons _ _
      rcases dSubChgZ_bounds K (fun j => b j.succ) with ⟨hblo, hbhi⟩
      have hsi : ∀ (x y : Fin (K + 1) → Bool) (c₁ c₂ : Bool),
          (Fin.snoc x c₁ : Fin (K + 2) → Bool) = Fin.snoc y c₂ → x = y := fun x y c₁ c₂ h =>
        funext fun i => by
          have hi := congr_fun h i.castSucc; simp only [Fin.snoc_castSucc] at hi; exact hi
      have hdb : dBar (dBar g0) = g0 := funext fun _ => Bool.not_not _
      by_cases hK : K % 2 = 0 <;>
        simp only [p1, p2, hK, ↓reduceIte, hbs, Bool.not_false, Bool.not_true, h0s, hdb] <;>
        exact ⟨fun h1 => by rw [hsi _ _ _ _ h1, dChgZ_cons, hba] at hab; cases hb0 : b 0 <;>
            simp [hb0, bval, hg0_min, hg0_max] at hab ⊢; omega,
          fun h2 => by rw [hsi _ _ _ _ h2, dChgZ_cons, hba] at hab; cases hb0 : b 0 <;>
            simp [hb0, bval, hg0_min, hg0_max] at hab ⊢; omega⟩
    have hED_off : ∀ p q : Fin (K + 2) → Bool, p 0 ≠ q 0 →
        EDual (dMU (Rot := ℤ) (K + 2) p q) = 0 := fun p q hpq => by
      have hm := dMatU_mem_Ncomm (1 : ℤ) (K + 2) p q
      refine hDual.1.2.2.2.2.2.2.2.1 _ (hDual.1.1.2.1 _ hm) ?_
      rw [← hDual.1.2.2.2.2.2.2.1 (dMU (K + 2) p q) hm]
      have hspl : ∀ (m : ℕ) (a b : Fin (m + 1) → Bool), ∃ R : DOp ℤ,
          dMU (Rot := ℤ) (m + 1) a b = dM 1 (a 0) (b 0) * R ∧ dEj 0 * R = R * dEj 0 := by
        intro m; induction m with
        | zero => exact fun a b => ⟨1, by simp [dMU, Fin.last], by simp⟩
        | succ m ih =>
          intro a b; rcases ih (fun i => a i.castSucc) (fun i => b i.castSucc) with ⟨R, hR, hcR⟩
          refine ⟨R * dM (m + 2) (a (Fin.last _)) (b (Fin.last _)),
            by change dMU (m + 1) _ _ * _ = _; rw [hR, mul_assoc]; rfl, ?_⟩
          have hcm : dEj (Rot := ℤ) 0 * dM (m + 2) (a (Fin.last _)) (b (Fin.last _)) =
              dM (m + 2) (a (Fin.last _)) (b (Fin.last _)) * dEj 0 := by
            simp only [dEj, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum]
            exact congr_arg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
              rw [mul_assoc, dM_comm_ne (by omega), ← mul_assoc, dM_comm_ne (by omega), mul_assoc])
          rw [← mul_assoc, hcR, mul_assoc, hcm, ← mul_assoc]
      rcases hspl (K + 1) p q with ⟨R, hR, hcR⟩
      have he0 : dEj (Rot := ℤ) 0 * dM 1 (p 0) (q 0) * dEj 0 = 0 := by
        have ht : ∀ a b c d : Bool,
            dM (Rot := ℤ) 0 a b * dM 1 a b * dM 1 (p 0) (q 0) * (dM 0 c d * dM 1 c d) = 0 :=
          fun a b c d => by
            rw [mul_assoc (dM 0 a b), dM_mul_same]; split_ifs with h1
            · rw [← mul_assoc _ (dM 0 c d), mul_assoc (dM 0 a b), dM_comm_ne (by omega),
                ← mul_assoc (dM 0 a b), dM_mul_same]; split_ifs with h2
              · rw [mul_assoc, dM_mul_same, if_neg fun h3 => hpq (h1.symm.trans (h2.trans h3.symm)),
                  mul_zero]
              · simp
            · simp
        simp only [dEj, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum]
        simp only [mul_assoc, show ∀ a b c d : Bool,
          dM (Rot := ℤ) 0 a b * (dM 1 a b * (dM 1 (p 0) (q 0) * (dM 0 c d * dM 1 c d))) = 0 from
          fun a b c d => by simpa only [mul_assoc] using ht a b c d,
          sum_const_zero, smul_zero]
      rw [hR, ← mul_assoc (dEj 0), mul_assoc (dEj 0 * _), ← hcR, ← mul_assoc, he0, zero_mul]
    let w : DOp ℤ := dMU (K + 2) p2 p1 + dMU (K + 2) (dBar p2) (dBar p1)
    rcases dPair_mem_relComm (1 : ℤ) p2 p1 hp12 with ⟨hwN, hwM⟩
    have hw_ne : w ≠ 0 := fun h0 => by
      have hnf : p1 ≠ dBar p1 := fun he => by
        have := congr_fun he 0; dsimp only [dBar] at this; cases p1 0 <;> simp at this
      have hm : w * star w = dMU (K + 2) p2 p2 + dMU (K + 2) (dBar p2) (dBar p2) := by
        simp [w, star_add, dMatU_star, add_mul, mul_add, dMatU_mul, hnf, hnf.symm]
      have ht0 : dTr (dM (Rot := ℤ) 0 false false * (w * star w)) = 0 := by rw [h0]; simp [dTr]
      rw [hm, mul_add, show ∀ A B : DOp ℤ, dTr (A + B) = dTr A + dTr B
          from fun _ _ => inner_add_right _ _ _, dTr_diag, dTr_diag, ← two_mul] at ht0
      exact mul_ne_zero two_ne_zero (pow_ne_zero _ (inv_ne_zero two_ne_zero)) ht0
    refine ⟨w, hwN, hwM, hw_ne, fun mu hmuN hmuM => ?_⟩
    rcases dRelComm_eq_mat (1 : ℤ) (K + 1) (vna_star hmuN) (vna_star hmuM) with
      ⟨S, hSc, _, hmu_eq⟩
    have hws : ∀ a : Fin (K + 1) → Bool,
        w * ∑ b : Fin (K + 1) → Bool, S a b • dMU (K + 1) a b ∈ N.commutant := fun a =>
      N.commutant.mul_mem hwN (sm_vna _ _ _ fun b _ =>
        N.commutant.smul_mem (dMatU_mem_Ncomm (1 : ℤ) (K + 1) a b) _)
    rw [hmu_eq, mul_sum, condExp_sum hDual.1.1 _ _ fun a _ => hws a]
    refine sum_eq_zero fun a _ => ?_
    rw [mul_sum, condExp_sum hDual.1.1 _ _ fun b _ =>
      N.commutant.mul_mem hwN (N.commutant.smul_mem (dMatU_mem_Ncomm (1 : ℤ) (K + 1) a b) _)]
    refine sum_eq_zero fun b _ => ?_
    rw [mul_smul_comm, hDual.1.1.2.2.2.2.1 _ _
      (N.commutant.mul_mem hwN (dMatU_mem_Ncomm (1 : ℤ) (K + 1) a b))]
    by_cases hS0 : S a b = 0
    · simp [hS0]
    · have hab : dChgZ (K + 1) a = dChgZ (K + 1) b := by
        simpa [dChg_eq_zsmul] using not_not.mp fun h => hS0 (hSc a b h)
      have hemb : dMU (Rot := ℤ) (K + 1) a b =
          ∑ c : Bool, dMU (K + 2) (Fin.snoc (α := fun _ => Bool) a c)
            (Fin.snoc (α := fun _ => Bool) b c) := by
        trans dMU (Rot := ℤ) (K + 1) a b * (dM (K + 2) false false + dM (K + 2) true true)
        · rw [dM_id, mul_one]
        · simp only [sum_bool, dMU, Fin.snoc_castSucc, Fin.snoc_last, mul_add]
          exact add_comm _ _
      rw [hemb, mul_sum, condExp_sum hDual.1.1 _ _ fun c _ =>
        N.commutant.mul_mem hwN (dMatU_mem_Ncomm (1 : ℤ) (K + 2) _ _)]
      suffices hz : ∀ c : Bool, EDual (w * dMU (K + 2)
          (Fin.snoc (α := fun _ => Bool) a c) (Fin.snoc (α := fun _ => Bool) b c)) = 0 by
        rw [sum_eq_zero fun c _ => hz c, smul_zero]
      intro c
      have hb0 : (Fin.snoc (α := fun _ => Bool) b c) 0 = b 0 := by
        exact Fin.snoc_castSucc (α := fun _ => Bool) c b 0
      have hm_sn : dMU (Rot := ℤ) (K + 2) (Fin.snoc (α := fun _ => Bool) a c)
          (Fin.snoc (α := fun _ => Bool) b c) ∈ N.commutant :=
        dMatU_mem_Ncomm (1 : ℤ) (K + 2) _ _
      dsimp only [w]
      rw [add_mul,
        hDual.1.1.2.2.2.1 _ (N.commutant.mul_mem (dMatU_mem_Ncomm (1 : ℤ) (K + 2) p2 p1) hm_sn)
          _ (N.commutant.mul_mem (dMatU_mem_Ncomm (1 : ℤ) (K + 2) (dBar p2) (dBar p1)) hm_sn),
        dMatU_mul, dMatU_mul]
      have hf := hforce a b c hab
      have ht1 : EDual (if p1 = Fin.snoc a c then
          dMU (Rot := ℤ) (K + 2) p2 (Fin.snoc b c) else 0) = 0 := by
        split_ifs with h1
        · exact hED_off _ _ (by rw [hb0]; exact hf.1 h1.symm)
        · exact condExp_zero hDual.1.1
      have ht2 : EDual (if dBar p1 = Fin.snoc a c then
          dMU (Rot := ℤ) (K + 2) (dBar p2) (Fin.snoc b c) else 0) = 0 := by
        split_ifs with h2
        · exact hED_off _ _ (by rw [hb0]; exact hf.2 h2.symm)
        · exact condExp_zero hDual.1.1
      rw [ht1, ht2, add_zero]
  exact ⟨L2 (DIdx ℤ), inferInstance, inferInstance, inferInstance, Nsub, N, M, dTr, E, e,
    dE 0, EDual, dEj 0, hT, hTun, hDual, hirr, hno_high, hno_any, hwit, P, hPs⟩

/-- **Theorem 6 (Disproof of the general MathOverflow #322569 question).**
The proposition `mathoverflow_322569` is false. -/
theorem not_mathoverflow_322569 : ¬ mathoverflow_322569 := fun h => by
  rcases exists_irreducible_index_four_counterexample with
    ⟨H, hN, hI, hC, Nsub, N, M, tr, E, e, _, EDual, eDual, hT, _, hDual, _, hno, _, _, _⟩
  exact hno (@h H hN hI hC N M tr E e 4 Nsub.commutant EDual eDual hT hDual)
private abbrev Cyc (d : ℕ) : Type := ZMod d
private lemma cyc_zsmul_eq_iff {d : ℕ} (z₁ z₂ : ℤ) : z₁ • (1 : Cyc d) = z₂ • (1 : Cyc d) ↔ (d : ℤ) ∣
  (z₁ - z₂) := by
  rw [← sub_eq_zero]; simp only [zsmul_eq_mul, mul_one, ← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **Theorem 7 (Finite dihedral `D_d` sharp minimum level `k_min = d - 1` for all `d ≥ 2`).**
For every `d ≥ 2`, the finite dihedral `D_d` construction yields an irreducible index-`4` inclusion
`N ≤ M 0` of type `II_1` factors of depth `d` (with downward tunnel `Nsub` and canonical dual basic
construction `(M 0)' ≤ N' ≤ Nsub'`) such that:
1. `(M 0)' ≤ N'` admits an explicit finite right Pimsner-Popa basis in `N' ∩ M (d - 1)` (hence also
   in `N' ∩ M d` and in `⋃ k, (N' ∩ M k)`);
2. for every `k : ℕ`, `HasLevelRelCommBasis N M eDual k ↔ d - 1 ≤ k`, so `k_min = d - 1`;
3. the canonical level-`k` slice projections `P k` satisfy `tr (P 0) = 1 / 4`,
   `tr (P k) = 1 - (1 / 2) ^ (k + 1)` for `1 ≤ k < d - 1`, and `P k = 1` (so `tr (P k) = 1`) for
   all `k ≥ d - 1`. -/
theorem exists_irreducible_dihedral_sharp_level (d : ℕ) (hd : 2 ≤ d) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (Nsub N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ)
      (E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)) (e : ℕ → H →L[ℂ] H)
      (ESub EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDual : H →L[ℂ] H),
      IsFiniteIndexJonesTower N M tr E e 4 ∧
      IsDownwardTunnel Nsub N (M 0) tr ESub eDual 4 ∧
      IsDualCommutantBasicConstruction N (M 0) Nsub.commutant (e 0) 4 EDual eDual ∧
      (∀ x : H →L[ℂ] H, x ∈ N.commutant → x ∈ M 0 → ∃ c : ℂ, x = c • 1) ∧
      HasLevelRelCommBasis N M eDual (d - 1) ∧
      HasLevelRelCommBasis N M eDual d ∧
      HasHigherRelCommBasis N M eDual ∧
      (∀ k : ℕ, HasLevelRelCommBasis N M eDual k ↔ d - 1 ≤ k) ∧
      (∃ P : ℕ → H →L[ℂ] H, (∀ k : ℕ, IsCanonicalLevelProjection N (M k) eDual (P k)) ∧
        tr (P 0) = (1 : ℂ) / 4 ∧
        (∀ k : ℕ, 1 ≤ k → k < d - 1 → tr (P k) = 1 - ((1 : ℂ) / 2) ^ (k + 1)) ∧
        (∀ k : ℕ, d - 1 ≤ k → P k = 1 ∧ tr (P k) = 1)) := by
  let _ : NeZero d := ⟨by omega⟩; let _ : Fact (1 < d) := ⟨by omega⟩
  let st : Cyc d := 1; rcases dTower_irr st one_ne_zero with ⟨hT, hTun, hirr⟩
  let Nsub := dQ st 0; let N := dQ st 1; let M k := dQ st (k + 2)
  let E k : DOp (Cyc d) → DOp (Cyc d) := dE (k + 1); let e k : DOp (Cyc d) := dEj (k + 1)
  rcases tunnel_induces_dualBasicConstruction hT hTun with ⟨EDual, _, hDual, _, _, _, _, _⟩
  have hP0 := dTower_P0 hT hTun hirr
  have hfull : ∀ k : ℕ, d - 1 ≤ k →
      HasLevelRelCommBasis N M (dEj 0) k ∧ IsCanonicalLevelProjection N (M k) (dEj 0) 1 := by
    intro k hk
    rcases dMonomial_slice st k (by omega) with ⟨r, nu, hnu, hcan, _, hone⟩
    have hs1 := hone ((@Finset.filter_eq_self _ _ (fun _ => Classical.propDecidable _) _).mpr
      fun ⟨c, b⟩ _ => by
      let lo : ℤ := -↑((k + 1) / 2); let z : ℤ := bval c + dSubChgZ k b
      let z' : ℤ := lo + (z - lo) % d; have := Int.emod_nonneg (z - lo) (by omega : (d : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (z - lo) (by omega : (0 : ℤ) < d)
      have : (d : ℤ) - 1 ≤ ↑((k + 1) / 2) + ↑(k / 2) := by omega
      rcases dSubChgZ_surj k z' (by linarith) (by dsimp only [z', lo]; linarith) with ⟨g, hg⟩
      refine ⟨g, ?_⟩
      simp only [dChg_eq_zsmul, dChgZ_cons, bval, Bool.false_eq_true, ↓reduceIte, zero_add, hg]
      refine (cyc_zsmul_eq_iff z' (bval c + dSubChgZ k b)).mpr ?_
      have hrew : z' - (bval c + dSubChgZ k b) = -((d : ℤ) * ((z - lo) / (d : ℤ))) := by
        have := Int.mul_ediv_add_emod (z - lo) (d : ℤ); dsimp only [z', z]; linarith
      rw [hrew]; exact (dvd_mul_right (d : ℤ) _).neg_right)
    exact ⟨⟨r, nu, ⟨fun i => (hnu i).1, hs1⟩, hnu⟩, hs1 ▸ hcan⟩
  have hpart : ∀ k, 1 ≤ k → k < d - 1 → ∃ Pk, IsCanonicalLevelProjection N (M k) (dEj 0) Pk ∧
      dTr Pk = 1 - ((1 : ℂ) / 2) ^ (k + 1) := fun k hk1 hklt => dSlice_lt st hk1 fun g hg => by
    rcases (cyc_zsmul_eq_iff _ _).mp hg with ⟨q, hq⟩
    rw [dChgZ_cons, dChgZ_cons, (dSubChgZ_eq_max_iff k (dGMax k)).mpr rfl] at hq
    simp only [bval, Bool.false_eq_true, ↓reduceIte] at hq
    rcases dSubChgZ_bounds k g with ⟨h1, h2⟩
    have hk2 : ((k / 2 : ℕ) : ℤ) + (((k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) := by
      exact_mod_cast (show k / 2 + (k + 1) / 2 = k by omega)
    have hkd : (k : ℤ) + 1 < (d : ℤ) := by omega
    have hq' : (d : ℤ) * (-q) = 1 + ((k / 2 : ℕ) : ℤ) - dSubChgZ k g := by rw [mul_neg]; linarith
    rcases lt_or_ge (-q) 1 with hlt | hge
    · linarith [Int.mul_nonpos_of_nonneg_of_nonpos (by omega : (0 : ℤ) ≤ d) (by omega : -q ≤ 0)]
    · linarith [le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ d) hge]
  let P (k : ℕ) : DOp (Cyc d) := if h1 : d - 1 ≤ k then 1
    else if h2 : 1 ≤ k then (hpart k h2 (Nat.lt_of_not_ge h1)).choose else dEj 0
  have hPa : ∀ k, IsCanonicalLevelProjection N (M k) (dEj 0) (P k) := fun k =>
    if h1 : d - 1 ≤ k then by simpa only [P, dif_pos h1] using (hfull k h1).2
    else if h2 : 1 ≤ k then by
      simpa only [P, dif_neg h1, dif_pos h2] using (hpart k h2 (Nat.lt_of_not_ge h1)).choose_spec.1
    else by
      rw [show P k = dEj 0 by simp only [P, dif_neg h1, dif_neg h2], show k = 0 by omega]
      exact hP0.1
  have hP0t : dTr (P 0) = (1 : ℂ) / 4 := by
    simpa only [P, dif_neg (by omega : ¬ d - 1 ≤ 0), dif_neg (by omega : ¬ 1 ≤ 0)] using hP0.2
  have hPm : ∀ k, 1 ≤ k → k < d - 1 → dTr (P k) = 1 - ((1 : ℂ) / 2) ^ (k + 1) := fun k h1 h2 => by
    simpa only [P, dif_neg (by omega : ¬ d - 1 ≤ k), dif_pos h1] using (hpart k h1 h2).choose_spec.2
  have hPh k (hk : d - 1 ≤ k) : P k = 1 ∧ dTr (P k) = 1 :=
    ⟨dif_pos hk, by rw [show P k = 1 from dif_pos hk]; exact (hT.2.2.2.2.1 k).1⟩
  have hk_iff : ∀ k, HasLevelRelCommBasis N M (dEj 0) k ↔ d - 1 ≤ k := fun k => ⟨fun hbas => by
      by_contra hnot
      exact canonical_proj_noBasis (hT.2.2.2.2.1 k).1 (hPa k).2.2.2
        (if hk1 : 1 ≤ k then by
          rw [hPm k hk1 (by omega), one_div]; intro he
          exact pow_ne_zero (k + 1) (inv_ne_zero (two_ne_zero' ℂ)) (by linear_combination -he)
        else by
          have htk : dTr (P k) = (1 : ℂ) / 4 := by rw [show k = 0 by omega]; exact hP0t
          rw [htk]; norm_num) hbas,
      fun hk => (hfull k hk).1⟩
  rcases (hfull (d - 1) le_rfl).1 with ⟨m0, mu0, hbas0, hmem0⟩
  exact ⟨L2 (DIdx (Cyc d)), inferInstance, inferInstance, inferInstance, Nsub, N, M, dTr, E, e,
    dE 0, EDual, dEj 0, hT, hTun, hDual, hirr,
    ⟨m0, mu0, hbas0, hmem0⟩, (hfull d (by omega)).1,
    ⟨m0, mu0, hbas0, fun j => ⟨d - 1, hmem0 j⟩⟩,
    hk_iff, P, hPa, hP0t, hPm, hPh⟩
end DihedralTower

/-! ## Part III: Index-`6` `A_4 > C_2` subgroup subfactor tower -/

section SubgroupA4C2
open Complex (conj_ofReal ofReal ofReal_add ofReal_mul ofReal_natCast ofReal_ne_zero ofReal_neg
  ofReal_one ofReal_sum ofReal_zero star_def)
open Finset hiding sum_apply card_fin
open Fintype (sum_prod_type sum_sum_type sum_bool card_fin)
open Real (sqrt mul_self_sqrt)
open Finsupp (update update_apply)
open Equiv (prodCongr sumCongr mulLeft addRight)
open Function (support Injective)
private lemma sum4_swap {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : α → α → β → β → M) : (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, f a₁ a₂ b₁ b₂) =
    ∑ b₁, ∑ b₂, ∑ a₁, ∑ a₂, f a₁ a₂ b₁ b₂ := by
  simpa only [sum_prod_type] using
    (sum_comm : (∑ a : α × α, ∑ b : β × β, f a.1 a.2 b.1 b.2) = _)
private noncomputable def rdoH (N : ℕ) [NeZero N] (a u : Fin N) : ℝ :=
  if a = 0 ∨ u = 0 then 1 else (sqrt N + 1)⁻¹ - if a = u then sqrt N else 0
private lemma rdoH_zero (N : ℕ) [NeZero N] (u : Fin N) : rdoH N 0 u = 1 := if_pos (Or.inl rfl)
private lemma rdoH_symm (N : ℕ) [NeZero N] (a u : Fin N) : rdoH N a u = rdoH N u a := by
  by_cases ha : a = 0 <;> by_cases hu : u = 0 <;> by_cases h : a = u <;>
    simp [rdoH, ha, hu, h, Ne.symm]
private lemma rdoH_row (N : ℕ) [NeZero N] (a b : Fin N) : ∑ u : Fin N, rdoH N a u * rdoH N b u = if
  a = b then (N : ℝ) else 0 := by
  have hNp : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  set sr : ℝ := sqrt N; set c : ℝ := (sr + 1)⁻¹; have hsp : sr + 1 ≠ 0 := ne_of_gt (by positivity)
  have hsq : sr * sr = (N : ℝ) := mul_self_sqrt (Nat.cast_nonneg N)
  have hc1 : (sr + 1) * c = 1 := mul_inv_cancel₀ hsp; have hNc : ((N : ℝ) - 1) * c = sr - 1 := by
    rw [show (N : ℝ) - 1 = (sr - 1) * (sr + 1) by rw [← hsq]; ring, mul_assoc, hc1, mul_one]
  let S : Finset (Fin N) := univ.erase 0; have hSc : (S.card : ℝ) = (N : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub hNp, Nat.cast_one]
  have hite : ∀ {x : Fin N} (hx : x ≠ 0) (v : ℝ), (∑ u ∈ S, if x = u then v else 0) = v :=
    fun hx v => by rw [sum_ite_eq, if_pos (mem_erase.mpr ⟨hx, mem_univ _⟩)]
  have hr0 : ∀ x : Fin N, rdoH N x 0 = 1 := fun _ => if_pos (Or.inr rfl)
  have h0b : ∀ {x : Fin N}, x ≠ 0 → ∑ u : Fin N, rdoH N 0 u * rdoH N x u = 0 := fun {x} hx => by
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin N)), rdoH_zero, hr0, mul_one,
      sum_congr rfl fun u hu => show rdoH N 0 u * rdoH N x u = c - if x = u then sr else 0 by
        rw [rdoH_zero, one_mul, rdoH, if_neg (not_or.mpr ⟨hx, (mem_erase.mp hu).1⟩)],
      sum_sub_distrib, sum_const, nsmul_eq_mul, hSc, hNc, hite hx]; ring
  by_cases ha : a = 0
  · subst ha; by_cases hb : b = 0
    · subst hb; simp [rdoH_zero]
    · rw [h0b hb, if_neg (Ne.symm hb)]
  · by_cases hb : b = 0
    · subst hb; simp_rw [mul_comm (rdoH N a _)]; rw [h0b ha, if_neg ha]
    · rw [← add_sum_erase _ _ (mem_univ (0 : Fin N)), hr0, hr0, mul_one]
      have hterm : ∀ u ∈ S, rdoH N a u * rdoH N b u = (c * c - if a = u then c * sr else 0) - (if b
        = u then c * sr else 0) + if a = u then (if a = b then (N : ℝ) else 0) else 0 := fun u hu =>
        by
          have hu0 := (mem_erase.mp hu).1
          rw [rdoH, if_neg (not_or.mpr ⟨ha, hu0⟩), rdoH, if_neg (not_or.mpr ⟨hb, hu0⟩)]
          by_cases hau : a = u <;> by_cases hbu : b = u
          · have hab : a = b := hau.trans hbu.symm
            simp only [if_pos hau, if_pos hbu, if_pos hab]; linear_combination hsq
          · have hab : a ≠ b := fun e => hbu (e ▸ hau)
            simp only [if_pos hau, if_neg hbu, if_neg hab]; ring
          · simp only [hau, hbu, ↓reduceIte]; ring
          · simp only [hau, hbu, ↓reduceIte]; ring
      rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const,
        nsmul_eq_mul, hSc, hite ha, hite hb, hite ha, ← mul_assoc, hNc, ← add_assoc,
        show 1 + ((sr - 1) * c - c * sr - c * sr) = 1 - (sr + 1) * c by ring, hc1, sub_self,
        zero_add]
private lemma rdoH_col (N : ℕ) [NeZero N] (u v : Fin N) : ∑ a : Fin N, rdoH N a u * rdoH N a v = if
  u = v then (N : ℝ) else 0 := by
  simp_rw [rdoH_symm N _ u, rdoH_symm N _ v]; exact rdoH_row N u v
private abbrev MBas (N : ℕ) : Type := Fin N × Fin N
private def mBasSw (N : ℕ) (r : MBas N) : MBas N := (r.2, r.1)
private lemma mBasSw_invol (N : ℕ) (r : MBas N) : mBasSw N (mBasSw N r) = r := rfl
private lemma mBasSw_zero (N : ℕ) [NeZero N] : mBasSw N (0 : MBas N) = 0 := rfl
private noncomputable def matBR (N : ℕ) [NeZero N] (r : MBas N) (u v : Fin N) : ℝ := if r.1 = r.2
  then (if u = v then rdoH N r.1 u else 0) else if u = r.1 ∧ v = r.2 then sqrt N else 0
private noncomputable def matB (N : ℕ) [NeZero N] (r : MBas N) (u v : Fin N) : ℂ :=
  (matBR N r u v : ℂ)
private lemma matB_zero (N : ℕ) [NeZero N] (u v : Fin N) : matB N 0 u v = if u = v then 1 else 0 :=
  by
  change matB N (0, 0) u v = _; by_cases h : u = v <;> simp [matB, matBR, h, rdoH_zero]
private lemma matB_real {N : ℕ} [NeZero N] (r : MBas N) (u v : Fin N) : star (matB N r u v) = matB N
  r u v := conj_ofReal _
private lemma matB_sw {N : ℕ} [NeZero N] (r : MBas N) (u v : Fin N) : matB N (mBasSw N r) u v = matB
  N r v u := by
  by_cases h : r.1 = r.2
  · by_cases huv : u = v <;> simp [matB, matBR, mBasSw, h, huv, Ne.symm]
  · by_cases h1 : u = r.2 <;> by_cases h2 : v = r.1 <;>
      simp [matB, matBR, mBasSw, h, Ne.symm h, h1, h2]
private noncomputable def matIP {N : ℕ} (A B : Fin N → Fin N → ℂ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ u : Fin N, ∑ v : Fin N, star (A u v) * B u v
private lemma matB_orthonorm (N : ℕ) [NeZero N] (r s : MBas N) : matIP (matB N r) (matB N s) = if r
  = s then 1 else 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  suffices (N : ℝ)⁻¹ * (∑ u, ∑ v, matBR N r u v * matBR N s u v) = if r = s then 1 else 0 by
    rw [show matIP (matB N r) (matB N s) =
      (((N : ℝ)⁻¹ * ∑ u, ∑ v, matBR N r u v * matBR N s u v : ℝ) : ℂ) by simp [matIP, matB], this]
    by_cases h : r = s <;> simp [h]
  by_cases hr : r.1 = r.2 <;> by_cases hs : s.1 = s.2
  · have heq : r = s ↔ r.1 = s.1 :=
      ⟨congr_arg Prod.fst, fun h => Prod.ext h (hr.symm.trans (h.trans hs))⟩
    rw [show (∑ u, ∑ v, matBR N r u v * matBR N s u v) = if r.1 = s.1 then (N : ℝ) else 0 by
      simp [matBR, hr, hs, rdoH_row]]; by_cases h : r.1 = s.1 <;> simp [heq, h, hN0]
  · rw [if_neg fun h : r = s => hs (h ▸ hr), sum_eq_zero fun u _ => sum_eq_zero fun v _ => by
      by_cases h : u = v
      · subst h; rw [matBR, if_pos hr, if_pos rfl, matBR, if_neg hs,
          if_neg fun e => hs (e.1.symm.trans e.2),
          mul_zero]
      · simp [matBR, hr, h], mul_zero]
  · rw [if_neg fun h : r = s => hr (h.symm ▸ hs), sum_eq_zero fun u _ => sum_eq_zero fun v _ => by
      by_cases h : u = v
      · subst h; rw [matBR, if_neg hr, if_neg fun e => hr (e.1.symm.trans e.2), zero_mul]
      · simp [matBR, hs, h], mul_zero]
  · have ht : ∀ u v, matBR N r u v * matBR N s u v = if u = r.1 ∧ v = r.2 then (if r = s then (N :
      ℝ) else 0) else 0 := fun u v => by
      simp only [matBR, hr, hs, ↓reduceIte]; by_cases h1 : u = r.1 <;> by_cases h2 : v = r.2
      · subst h1; subst h2; by_cases h3 : r = s
        · subst h3; simp [mul_self_sqrt (Nat.cast_nonneg N)]
        · simp [h3, show ¬(r.1 = s.1 ∧ r.2 = s.2) from fun hh => h3 (Prod.ext hh.1 hh.2)]
      all_goals simp [h1, h2]
    simp only [ht, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    by_cases h : r = s <;> simp [h, hN0]
private lemma matB_expand (N : ℕ) [NeZero N] (X : Fin N → Fin N → ℂ) (u v : Fin N) : ∑ r : MBas N,
  matIP (matB N r) X * matB N r u v = X u v := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [sum_prod_type]; by_cases huv : u = v
  · subst huv
    have h1 : ∀ a : Fin N, ∑ b : Fin N, matIP (matB N (a, b)) X * matB N (a, b) u u = (N : ℂ)⁻¹ * ∑
      w : Fin N, (rdoH N a w * rdoH N a u : ℂ) * X w w := fun a => by
      rw [usum_single a (fun b hb => mul_eq_zero_of_right _ (by
        rw [matB, matBR, if_neg (Ne.symm hb), if_neg fun h : u = a ∧ u = b =>
          hb (h.2.symm.trans h.1)]
        simp)), show
          matIP (matB N (a, a))
        X = (N : ℂ)⁻¹ * ∑ w, (rdoH N a w : ℂ) * X w w by
          simp only [matIP, matB_real]; simp [matB, matBR, apply_ite ofReal],
        show matB N (a, a) u u = (rdoH N a u : ℂ) by simp [matB, matBR], mul_assoc, sum_mul]
      exact congr_arg _ (usm fun _ => by ring)
    simp_rw [h1, ← mul_sum]; rw [sum_comm]
    have hc : ∀ w, (∑ a, (rdoH N a w * rdoH N a u : ℂ) * X w w) =
        if w = u then (N : ℂ) * X u u else 0 := fun w => by
      simp_rw [← sum_mul, ← ofReal_mul]; rw [← ofReal_sum, rdoH_col N w u]
      by_cases h : w = u <;> simp [h]
    simp_rw [hc]; simp [inv_mul_cancel_left₀ hNc]
  · rw [usum_single u (fun a ha => sum_eq_zero fun b _ => mul_eq_zero_of_right _ (by
      by_cases hab : a = b <;> simp [matB, matBR, hab, huv, Ne.symm ha])), sum_eq_single v (fun b _
        hb
      => mul_eq_zero_of_right _ (by
        by_cases hub : u = b
        · subst hub; simp [matB, matBR, huv]
        · simp [matB, matBR, hub, Ne.symm hb]))
      (by simp), show matIP (matB N (u, v)) X = (N : ℂ)⁻¹ * ((sqrt N : ℂ) * X u v) by
        simp only [matIP, matB_real]; simp [matB, matBR, huv, apply_ite ofReal, ite_and],
      show matB N (u, v) u v = (sqrt N : ℂ) by simp [matB, matBR, huv],
      show (N : ℂ)⁻¹ * ((sqrt N : ℂ) * X u v) * (sqrt N : ℂ) =
        (N : ℂ)⁻¹ * ((sqrt N : ℂ) * (sqrt N : ℂ)) * X u v by ring,
      ← ofReal_mul, mul_self_sqrt (Nat.cast_nonneg N), ofReal_natCast, inv_mul_cancel₀ hNc, one_mul]
private lemma matB_parseval (N : ℕ) [NeZero N] (X Y : Fin N → Fin N → ℂ) : ∑ r : MBas N, star (matIP
  (matB N r) X) * matIP (matB N r) Y = matIP X Y := by
  have hrw : ∀ r : MBas N, star (matIP (matB N r) X) * matIP (matB N r) Y = (N : ℂ)⁻¹ * ∑ u, ∑ v,
    star (X u v) * (matIP (matB N r) Y * matB N r u v) := fun r => by
    rw [show star (matIP (matB N r) X) = (N : ℂ)⁻¹ * ∑ u, ∑ v, star (X u v) * matB N r u v by
      simp only [matIP, star_def, map_mul, map_inv₀, map_natCast, map_sum,
        show ∀ u v, (starRingEnd ℂ) (matB N r u v) = matB N r u v from fun _ _ => conj_ofReal _]
      exact congr_arg _ (usm fun _ => usm fun _ => mul_comm _ _), mul_assoc, sum_mul]
    exact congr_arg _ (usm fun _ => by rw [sum_mul]; exact usm fun _ => by ring)
  simp_rw [hrw, ← mul_sum]; congr 1; rw [sum_comm]; refine usm fun u => ?_
  rw [sum_comm]; exact usm fun v => by rw [← mul_sum, matB_expand]
private noncomputable def matLM {N : ℕ} [NeZero N] (u v : Fin N) (r s : MBas N) : ℂ :=
  matIP (matB N r) (fun x y => if x = u then matB N s v y else 0)
private noncomputable def matRM {N : ℕ} [NeZero N] (u v : Fin N) (r s : MBas N) : ℂ :=
  matIP (matB N r) (fun x y => if y = v then matB N s x u else 0)
private lemma matRM_eq {N : ℕ} [NeZero N] (u v : Fin N) (r s : MBas N) : matRM u v r s = matLM v u
  (mBasSw N r) (mBasSw N s) := by
  simp only [matRM, matLM, matIP, matB_sw]; congr 1; exact sum_comm
private lemma matLM_star {N : ℕ} [NeZero N] (u v : Fin N) (r s : MBas N) : star (matLM v u s r) =
  matLM u v r s := by
  simp only [matLM, matIP, star_def, map_mul, map_inv₀, map_natCast, map_sum,
    apply_ite (starRingEnd ℂ), map_zero,
    show ∀ t x y, (starRingEnd ℂ) (matB N t x y) = matB N t x y from fun _ _ _ => conj_ofReal _]
  congr 1; simp [mul_comm]
private lemma matRM_star {N : ℕ} [NeZero N] (u v : Fin N) (r s : MBas N) :
    star (matRM v u s r) = matRM u v r s := by rw [matRM_eq, matRM_eq, matLM_star]
private lemma matLM_mul {N : ℕ} [NeZero N] (_ : 0 < N) (u₁ v₁ u₂ v₂ : Fin N) (r s : MBas N) : ∑ t :
  MBas N, matLM u₁ v₁ r t * matLM u₂ v₂ t s = if v₁ = u₂ then matLM u₁ v₂ r s else 0 := by
  simp_rw [show ∀ t, matLM u₁ v₁ r t = star (matLM v₁ u₁ t r) from fun _ => (matLM_star ..).symm]
  dsimp only [matLM]; rw [matB_parseval]
  by_cases h : v₁ = u₂ <;> simp [matIP, apply_ite star, h, Ne.symm]
private lemma matRM_mul {N : ℕ} [NeZero N] (hN : 0 < N) (u₁ v₁ u₂ v₂ : Fin N) (r s : MBas N) : ∑ t :
  MBas N, matRM u₁ v₁ r t * matRM u₂ v₂ t s = if v₂ = u₁ then matRM u₂ v₁ r s else 0 := by
  simp_rw [matRM_eq]; rw [← (Equiv.prodComm (Fin N) (Fin N)).sum_comp]
  refine (matLM_mul hN v₁ u₁ v₂ u₂ _ _).trans ?_
  by_cases h : v₂ = u₁ <;> simp [h, Ne.symm]
private lemma matLM_id {N : ℕ} [NeZero N] (_ : 0 < N) (r s : MBas N) : ∑ u : Fin N, matLM u u r s =
  if r = s then 1 else 0 := by
  rw [← matB_orthonorm N r s]; simp only [matLM, matIP, ← mul_sum]; congr 1
  rw [sum_comm]; refine usm fun _ => ?_; rw [sum_comm]; simp
private lemma matRM_id {N : ℕ} [NeZero N] (hN : 0 < N) (r s : MBas N) : ∑ u : Fin N, matRM u u r s =
  if r = s then 1 else 0 := by
  simp_rw [matRM_eq]; rw [matLM_id hN]
  by_cases h : r = s
  · subst h; simp [mBasSw]
  · rw [if_neg h, if_neg fun e : mBasSw N r = mBasSw N s => h (Prod.ext (congr_arg Prod.snd e)
      (congr_arg Prod.fst e))]
private lemma matLM_RM_comm {N : ℕ} [NeZero N] (_ : 0 < N) (u₁ v₁ u₂ v₂ : Fin N) (r s : MBas N) : ∑
  t : MBas N, matLM u₁ v₁ r t * matRM u₂ v₂ t s = ∑ t : MBas N, matRM u₂ v₂ r t * matLM u₁ v₁ t s :=
  by
  simp_rw [show ∀ t, matLM u₁ v₁ r t = star (matLM v₁ u₁ t r) from fun _ => (matLM_star ..).symm,
    show ∀ t, matRM u₂ v₂ r t = star (matRM v₂ u₂ t r) from fun _ => (matRM_star ..).symm]
  dsimp only [matLM, matRM]; rw [matB_parseval, matB_parseval]
  simp [matIP, apply_ite star, mul_comm]
private lemma matLM_RM_zero {N : ℕ} [NeZero N] (u v : Fin N) (r : MBas N) :
    matLM u v r 0 = matRM u v r 0 := by simp [matLM, matRM, matIP, matB_zero, matB_real]
private lemma matRM_gen {N : ℕ} [NeZero N] (_ : 0 < N) (s r : MBas N) : ∑ u : Fin N, ∑ v : Fin N,
  matB N s u v * matRM u v r 0 = if r = s then 1 else 0 := by
  have ht : ∀ u v, matB N s u v * matRM u v r 0 = (N : ℂ)⁻¹ * (star (matB N r u v) * matB N s u v)
    := fun u v => by
    rw [← matLM_RM_zero, show matLM u v r 0 = (N : ℂ)⁻¹ * matB N r u v by
      simp [matLM, matIP, matB_zero, matB_real], matB_real]; ring
  simp_rw [ht, ← mul_sum]; exact matB_orthonorm N r s
private lemma mat_lin_eval {N : ℕ} [NeZero N] (F : (Fin N → Fin N → ℂ) → Fin N → Fin N → ℂ) (hlin :
  ∀ (c : MBas N → ℂ) (x y : Fin N), F (fun u v => ∑ s, c s * matB N s u v) x y = ∑ s, c s * F (matB
  N s) x y) (c : MBas N → ℂ) (x y : Fin N) : ∑ t : MBas N, (∑ s : MBas N, matIP (matB N t) (F (matB
  N s)) * c s) * matB N t x y = F (fun u v => ∑ s, c s * matB N s u v) x y := by
  have hip : ∀ t, (∑ s, matIP (matB N t) (F (matB N s)) * c s) = matIP (matB N t) (F fun u v => ∑ s,
    c s * matB N s u v) := fun t => by
    simp only [matIP, hlin, mul_sum, sum_mul]; rw [sum_comm]; refine usm fun _ => ?_
    rw [sum_comm]; exact usm fun _ => usm fun _ => by ring
  simp_rw [hip]; exact matB_expand N _ x y
private lemma mat_comm_zero {N : ℕ} [NeZero N] (_ : 0 < N) (c : MBas N → ℂ) (heq : ∀ (u v : Fin N)
  (r : MBas N), ∑ s, matLM u v r s * c s = ∑ s, matRM u v r s * c s) (r : MBas N) (hr : r ≠ 0) : c r
  = 0 := by
  let X : Fin N → Fin N → ℂ := fun x y => ∑ s, c s * matB N s x y
  have hLR : ∀ u v x y : Fin N, (if x = u then X v y else 0) = (if y = v then X x u else 0) :=
    fun u v x y => by
      rw [← mat_lin_eval (fun M a b => if a = u then M v b else 0) (fun _ a b => by by_cases h : a =
        u <;> simp [h]) c x y, ← mat_lin_eval (fun M a b => if b = v then M a u else 0) (fun _ a b
        => by by_cases h : b = v <;> simp [h]) c x y]
      exact usm fun t => congr_arg (· * _) (heq u v t)
  have hsc : X = fun x y => X 0 0 * matB N 0 x y := funext fun x => funext fun y => by
    rw [matB_zero]; by_cases hxy : x = y
    · subst hxy; simpa using (hLR x 0 x 0).symm
    · simpa [hxy, Ne.symm hxy] using hLR x x x y
  have hcr : matIP (matB N r) X = c r := by
    trans ∑ s : MBas N, c s * matIP (matB N r) (matB N s)
    · simp only [X, matIP, mul_sum]; refine (usm fun _ => sum_comm).trans (sum_comm.trans ?_)
      exact usm fun _ => usm fun _ => usm fun _ => by ring
    · simp [matB_orthonorm]
  rw [← hcr, hsc, show matIP (matB N r) (fun x y => X 0 0 * matB N 0 x y) =
    X 0 0 * matIP (matB N r) (matB N 0) by
    simp only [matIP, mul_sum]; exact usm fun _ => usm fun _ => by ring,
    matB_orthonorm, if_neg hr, mul_zero]
private def A4 : Type := Fin 3 × Fin 4
private instance instFintypeA4 : Fintype A4 := (inferInstance : Fintype (Fin 3 × Fin 4))
private instance instDecEqA4 : DecidableEq A4 := (inferInstance : DecidableEq (Fin 3 × Fin 4))
private abbrev Q6 : Type := Fin 3 × Bool
private def kXor (a b : Fin 4) : Fin 4 := if ha : a.1 = 0 then b else if hb : b.1 = 0 then a else if
  hab : a = b then 0
  else ⟨6 - a.1 - b.1, by have : a.1 ≠ b.1 := fun h => hab (Fin.ext h); omega⟩
private def rotK (r : Fin 3) (m : Fin 4) : Fin 4 :=
  if m.1 = 0 then 0 else ⟨1 + (m.1 - 1 + r.1) % 3, by omega⟩
private def a4Mul (g h : A4) : A4 := (g.1 + h.1, kXor (rotK (-h.1) g.2) h.2)
private def a4Inv (g : A4) : A4 := (-g.1, rotK g.1 g.2)
private def a4Pow : ℕ → A4 → A4
  | 0, _ => (0, 0)
  | n + 1, g => a4Mul (a4Pow n g) g
private instance instGroupA4 : Group A4 where
  mul := a4Mul
  one := (0, 0)
  inv := a4Inv
  div g h := a4Mul g (a4Inv h)
  div_eq_mul_inv _ _ := rfl
  npow := a4Pow
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  zpow n g := match n with
    | Int.ofNat k => a4Pow k g
    | Int.negSucc k => a4Inv (a4Pow (k + 1) g)
  zpow_zero' _ := rfl
  zpow_succ' _ _ := rfl
  zpow_neg' _ _ := rfl
  one_mul := by rintro ⟨r, m⟩; fin_cases r <;> fin_cases m <;> rfl
  mul_one := by rintro ⟨r, m⟩; fin_cases r <;> fin_cases m <;> rfl
  mul_assoc := by
    rintro ⟨r₁, m₁⟩ ⟨r₂, m₂⟩ ⟨r₃, m₃⟩
    refine Prod.ext (add_assoc r₁ r₂ r₃) ?_
    change kXor (rotK (-r₃) (kXor (rotK (-r₂) m₁) m₂)) m₃ =
      kXor (rotK (-(r₂ + r₃)) m₁) (kXor (rotK (-r₃) m₂) m₃)
    have hrr : ∀ (a b : Fin 3) (m : Fin 4), rotK a (rotK b m) = rotK (b + a) m := by
      intro a b m; fin_cases a <;> fin_cases b <;> fin_cases m <;> rfl
    have hrk : ∀ (a : Fin 3) (x y : Fin 4), rotK a (kXor x y) = kXor (rotK a x) (rotK a y) := by
      intro a x y; fin_cases a <;> fin_cases x <;> fin_cases y <;> rfl
    have hka : ∀ x y z : Fin 4, kXor (kXor x y) z = kXor x (kXor y z) := by
      intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl
    rw [hrk, hrr, hka, show -r₂ + -r₃ = -(r₂ + r₃) by abel]
  inv_mul_cancel := by rintro ⟨r, m⟩; fin_cases r <;> fin_cases m <;> rfl
private def actK (m : Fin 4) (q : Q6) : Q6 :=
  if m.1 = 0 then q else (q.1, if q.1.1 = m.1 - 1 then q.2 else !q.2)
private def actG (g : A4) (q : Q6) : Q6 := ((actK g.2 q).1 + g.1, (actK g.2 q).2)
private lemma actG_one (q : Q6) : actG 1 q = q := by
  rcases q with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl
private lemma actG_fst (g : A4) (q : Q6) : (actG g q).1 = q.1 + g.1 := by
  simp only [actG, actK]; split_ifs <;> rfl
private lemma actG_mul (g h : A4) (q : Q6) : actG (g * h) q = actG g (actG h q) := by
  refine Prod.ext (by rw [actG_fst, actG_fst, actG_fst]; change q.1 + (g.1 + h.1) = _; abel) ?_
  have hkk : ∀ (a b : Fin 4) (p : Q6), (actK (kXor a b) p).2 = (actK a (actK b p)).2 := by
    rintro a b ⟨j, t⟩; fin_cases a <;> fin_cases b <;> fin_cases j <;> cases t <;> rfl
  have hrk : ∀ (r : Fin 3) (a : Fin 4) (j : Fin 3) (t : Bool), (actK (rotK (-r) a) (j, t)).2 = (actK
    a (j + r, t)).2 := by
    intro r a j t; fin_cases r <;> fin_cases a <;> fin_cases j <;> cases t <;> rfl
  have hks : ∀ (a : Fin 4) (p : Q6), actK a p = (p.1, (actK a p).2) := fun a p => by
    simp only [actK]; split_ifs <;> rfl
  change (actK (kXor (rotK (-h.1) g.2) h.2) q).2 = (actK g.2 ((actK h.2 q).1 + h.1,
    (actK h.2 q).2)).2
  have hf : (actK h.2 q).1 = q.1 := by simp only [actK]; split_ifs <;> rfl
  rw [hkk, hf, ← hrk, show (q.1, (actK h.2 q).2) = actK h.2 q from (hks h.2 q).symm]
private def actGPerm (g : A4) : Equiv.Perm Q6 where
  toFun := actG g
  invFun := actG g⁻¹
  left_inv q := by rw [← actG_mul, inv_mul_cancel, actG_one]
  right_inv q := by rw [← actG_mul, mul_inv_cancel, actG_one]
private lemma actG_trans (p q : Q6) : ∃ g : A4, actG g p = q := by
  let sec : Q6 → A4 := fun x => (x.1, if x.2 then 2 else 0)
  have hsec : ∀ x : Q6, actG (sec x) (0, false) = x := by
    rintro ⟨i, s⟩; fin_cases i <;> cases s <;> rfl
  refine ⟨sec q * (sec p)⁻¹, ?_⟩
  have h := congr_arg (actG (sec p)⁻¹) (hsec p)
  rw [← actG_mul, inv_mul_cancel, actG_one] at h; rw [actG_mul, ← h, hsec q]
private def qAdd (u q : Q6) : Q6 := (u.1 + q.1, xor u.2 q.2)
private def qAddRightPerm (q : Q6) : Equiv.Perm Q6 where
  toFun u := qAdd u q
  invFun p := (p.1 - q.1, xor p.2 q.2)
  left_inv := fun ⟨u₁, u₂⟩ => Prod.ext (add_sub_cancel_right u₁ q.1)
    (by rcases q with ⟨_, q₂⟩; cases u₂ <;> cases q₂ <;> rfl)
  right_inv := fun ⟨p₁, p₂⟩ => Prod.ext (sub_add_cancel p₁ q.1)
    (by rcases q with ⟨_, q₂⟩; cases p₂ <;> cases q₂ <;> rfl)
private def qAddLeftPerm (u : Q6) : Equiv.Perm Q6 where
  toFun q := qAdd u q
  invFun p := (p.1 - u.1, xor u.2 p.2)
  left_inv := fun ⟨q₁, q₂⟩ => Prod.ext (add_sub_cancel_left u.1 q₁)
    (by rcases u with ⟨_, u₂⟩; cases u₂ <;> cases q₂ <;> rfl)
  right_inv := fun ⟨p₁, p₂⟩ => Prod.ext (add_sub_cancel u.1 p₁)
    (by rcases u with ⟨_, u₂⟩; cases u₂ <;> cases p₂ <;> rfl)
private def eA4 : A4 ≃ Fin 12 := finProdFinEquiv
private def eQ6 : Q6 ≃ Fin 6 :=
  (prodCongr (Equiv.refl (Fin 3)) finTwoEquiv.symm).trans finProdFinEquiv
private abbrev SGamma : Type := FGrp (OrbAlpha A4)
private abbrev SIdx : Type := SGamma × MBas 12 × (ℕ →₀ MBas 6)
private abbrev SOp : Type := L2 SIdx →L[ℂ] L2 SIdx
private noncomputable instance instDecEqSIdx : DecidableEq SIdx :=
  show DecidableEq (SGamma × MBas 12 × (ℕ →₀ MBas 6)) from inferInstance
private noncomputable def sOmega : L2 SIdx := l2e (1, 0, 0)
private noncomputable def sPSw (p : ℕ →₀ MBas 6) : ℕ →₀ MBas 6 := p.mapRange (mBasSw 6) rfl
private lemma sPSw_invol (p : ℕ →₀ MBas 6) : sPSw (sPSw p) = p := Finsupp.ext fun j => by
    change mBasSw 6 (mBasSw 6 (p j)) = p j; rcases p j with ⟨⟩ | k | ⟨⟨u, v⟩, h⟩ <;> rfl
private noncomputable def sTau : Equiv.Perm SIdx where
  toFun x := (x.1⁻¹, mBasSw 12 x.2.1, sPSw x.2.2)
  invFun x := (x.1⁻¹, mBasSw 12 x.2.1, sPSw x.2.2)
  left_inv := fun ⟨w, b, p⟩ => Prod.ext (inv_inv w)
    (Prod.ext (by rcases b with ⟨⟩ | k | ⟨⟨u, v⟩, h⟩ <;> rfl) (sPSw_invol p))
  right_inv := fun ⟨w, b, p⟩ => Prod.ext (inv_inv w)
    (Prod.ext (by rcases b with ⟨⟩ | k | ⟨⟨u, v⟩, h⟩ <;> rfl) (sPSw_invol p))
private noncomputable def sL0 (w₀ : SGamma) : SOp :=
  pOp (prodCongr (mulLeft w₀) (Equiv.refl _)) (fun _ => 1) (fun _ => norm_one)
private noncomputable def sR0 (w₁ : SGamma) : SOp :=
  pOp (prodCongr (Equiv.mulRight w₁⁻¹) (Equiv.refl _)) (fun _ => 1) (fun _ => norm_one)
private def sSplitG : SIdx ≃ (SGamma × (ℕ →₀ MBas 6)) × MBas 12 where
  toFun x := ((x.1, x.2.2), x.2.1)
  invFun y := (y.1.1, y.2, y.1.2)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
private noncomputable def sSplitQ (j : ℕ) : SIdx ≃ (SGamma × MBas 12 × { p : ℕ →₀ MBas 6 // p j = 0
  }) × MBas 6 where
  toFun x := ((x.1, x.2.1, (finsuppSplitAt j x.2.2).1), (finsuppSplitAt j x.2.2).2)
  invFun y := (y.1.1, y.1.2.1, (finsuppSplitAt j).symm (y.1.2.2, y.2))
  left_inv := fun ⟨_, _, _⟩ => by dsimp only; rw [(finsuppSplitAt j).symm_apply_apply]
  right_inv := fun ⟨⟨_, _, q⟩, r⟩ => by dsimp only; rw [(finsuppSplitAt j).apply_symm_apply]
private noncomputable def sMG (g₁ g₂ : A4) : SOp := fOp sSplitG (matLM (eA4 g₁) (eA4 g₂))
private noncomputable def sRG (g₁ g₂ : A4) : SOp := fOp sSplitG (matRM (eA4 g₁) (eA4 g₂))
private noncomputable def sMQ (j : ℕ) (p q : Q6) : SOp :=
  fOp (sSplitQ j) (matLM (eQ6 p) (eQ6 q))
private noncomputable def sRQ (j : ℕ) (p q : Q6) : SOp :=
  fOp (sSplitQ j) (matRM (eQ6 p) (eQ6 q))
private lemma sR0_star (w : SGamma) : star (sR0 w) = sR0 w⁻¹ := by
  refine l2_op_ext fun ⟨x, b, p⟩ => ?_
  simp only [sR0, permOp_star, permOp_l2e, star_one, one_smul]
  exact congr_arg l2e (Prod.ext (by simp) rfl)
private lemma fibMat_mul {B α : Type} [DecidableEq α] {N : ℕ} [NeZero N] (hN : 0 < N) (spl : SIdx ≃
  B × MBas N) (e :
  α ≃ Fin N) (a₁ b₁ a₂ b₂ : α) : (fOp spl (matLM (e a₁) (e b₁)) * fOp spl (matLM (e a₂) (e
  b₂)) = if b₁ = a₂ then fOp spl (matLM (e a₁) (e b₂)) else 0) ∧ (fOp spl (matRM (e a₁) (e
  b₁)) * fOp spl (matRM (e a₂) (e b₂)) = if b₂ = a₁ then fOp spl (matRM (e a₂) (e b₁)) else
  0) := by
  refine ⟨?_, ?_⟩ <;> simp only [fiberOp_mul]
  · by_cases h : b₁ = a₂
    · subst h; rw [if_pos rfl]; apply congr_arg; funext r t
      simpa using matLM_mul hN (e a₁) (e b₁) (e b₁) (e b₂) r t
    · rw [if_neg h, ← fiberOp_zero spl]; apply congr_arg; funext r t
      simpa [e.injective.eq_iff, h] using matLM_mul hN (e a₁) (e b₁) (e a₂) (e b₂) r t
  · by_cases h : b₂ = a₁
    · subst h; rw [if_pos rfl]; apply congr_arg; funext r t
      simpa using matRM_mul hN (e b₂) (e b₁) (e a₂) (e b₂) r t
    · rw [if_neg h, ← fiberOp_zero spl]; apply congr_arg; funext r t
      simpa [e.injective.eq_iff, h] using matRM_mul hN (e a₁) (e b₁) (e a₂) (e b₂) r t
private lemma fibMat_id {B α : Type} [Fintype α] {N : ℕ} [NeZero N] (spl : SIdx ≃ B × MBas N) (e : α
  ≃ Fin N) (F : Fin N → Fin N → MBas N → MBas N → ℂ) (hF : ∀ r s, ∑ u, F u u r s = if r = s then 1
  else 0) : ∑ a : α, fOp spl (F (e a) (e a)) = 1 := by
  simp only [fiberOp_sum, ← fiberOp_one spl]; apply congr_arg; funext r s
  exact (Fintype.sum_equiv e _ (fun u => F u u r s) fun _ => rfl).trans (hF r s)
private lemma sMG_star (a b : A4) : star (sMG a b) = sMG b a := by
  simp only [sMG, fiberOp_star]; apply congr_arg; funext r s; exact matLM_star _ _ r s
private lemma sRG_star (a b : A4) : star (sRG a b) = sRG b a := by
  simp only [sRG, fiberOp_star]; apply congr_arg; funext r s; exact matRM_star _ _ r s
private lemma sMQ_star (j : ℕ) (p q : Q6) : star (sMQ j p q) = sMQ j q p := by
  simp only [sMQ, fiberOp_star]; apply congr_arg; funext r s; exact matLM_star _ _ r s
private lemma sRQ_star (j : ℕ) (p q : Q6) : star (sRQ j p q) = sRQ j q p := by
  simp only [sRQ, fiberOp_star]; apply congr_arg; funext r s; exact matRM_star _ _ r s
private lemma sMG_mul (a₁ b₁ a₂ b₂ : A4) : sMG a₁ b₁ * sMG a₂ b₂ = if b₁ = a₂ then sMG a₁ b₂ else 0
  := (fibMat_mul (by omega) sSplitG eA4 a₁ b₁ a₂ b₂).1
private lemma sRG_mul (a₁ b₁ a₂ b₂ : A4) : sRG a₁ b₁ * sRG a₂ b₂ = if b₂ = a₁ then sRG a₂ b₁ else 0
  := (fibMat_mul (by omega) sSplitG eA4 a₁ b₁ a₂ b₂).2
private lemma sMQ_mul (j : ℕ) (p₁ q₁ p₂ q₂ : Q6) : sMQ j p₁ q₁ * sMQ j p₂ q₂ = if q₁ = p₂ then sMQ j
  p₁ q₂ else 0 := (fibMat_mul (by omega) (sSplitQ j) eQ6 p₁ q₁ p₂ q₂).1
private lemma sRQ_mul (j : ℕ) (p₁ q₁ p₂ q₂ : Q6) : sRQ j p₁ q₁ * sRQ j p₂ q₂ = if q₂ = p₁ then sRQ j
  p₂ q₁ else 0 := (fibMat_mul (by omega) (sSplitQ j) eQ6 p₁ q₁ p₂ q₂).2
private lemma sMG_id : ∑ g : A4, sMG g g = 1 := fibMat_id sSplitG eA4 matLM (matLM_id (by omega))
private lemma sRG_id : ∑ g : A4, sRG g g = 1 := fibMat_id sSplitG eA4 matRM (matRM_id (by omega))
private lemma sMQ_id (j : ℕ) : ∑ q : Q6, sMQ j q q = 1 :=
  fibMat_id (sSplitQ j) eQ6 matLM (matLM_id (by omega))
private lemma sRQ_id (j : ℕ) : ∑ q : Q6, sRQ j q q = 1 :=
  fibMat_id (sSplitQ j) eQ6 matRM (matRM_id (by omega))
private lemma sSplitG_l2e (K : MBas 12 → MBas 12 → ℂ) (w : SGamma) (b : MBas 12) (p : ℕ →₀ MBas 6) :
  fOp sSplitG K (l2e (w, b, p)) = ∑ r : MBas 12, K r b • l2e (w, r, p) := by
  simpa [sSplitG] using fiberOp_l2e sSplitG K (w, p) b
private lemma sSplitQ_l2e (j : ℕ) (K : MBas 6 → MBas 6 → ℂ) (w : SGamma) (b : MBas 12) (p : ℕ →₀
  MBas 6) : fOp (sSplitQ j) K (l2e (w, b, p)) = ∑ r : MBas 6, K r (p j) • l2e (w, b, update p j
  r) := by
  have he : (w, b, p) = (sSplitQ j).symm ((w, b, (finsuppSplitAt j p).1), p j) :=
    ((sSplitQ j).symm_apply_apply (w, b, p)).symm
  conv_lhs => rw [he]
  rw [fiberOp_l2e]; refine usm fun r => ?_
  have hup : update (update p j 0) j r = update p j r :=
    Finsupp.ext fun m => by by_cases h : m = j <;> simp [h]
  simp only [sSplitQ, finsuppSplitAt, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, hup]
private lemma sFinsupp_upd_swap {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) (p : ℕ →₀ MBas 6) (r₁ r₂ : MBas 6) :
  update (update p j₂ r₂) j₁ r₁ = update (update p j₁ r₁) j₂ r₂ := Finsupp.ext fun m => by
    by_cases h1 : m = j₁
    · subst h1; simp [hne]
    · by_cases h2 : m = j₂
      · subst h2; simp [hne.symm]
      · simp [h1, h2]
private lemma sPermW_comm_G (σ : Equiv.Perm SGamma) (K : MBas 12 → MBas 12 → ℂ) : pOp (prodCongr
  σ (Equiv.refl _)) (fun _ => 1) (fun _ => norm_one) * fOp sSplitG K = fOp sSplitG K *
  pOp (prodCongr σ (Equiv.refl _)) (fun _ => 1) (fun _ => norm_one) := l2_op_ext fun ⟨w, b, p⟩ =>
  by simp [sSplitG_l2e, map_sum, map_smul, permOp_l2e]
private lemma sPermW_comm_Q (σ : Equiv.Perm SGamma) (j : ℕ) (K : MBas 6 → MBas 6 → ℂ) : pOp
  (prodCongr σ (Equiv.refl _)) (fun _ => 1) (fun _ => norm_one) * fOp (sSplitQ j) K = fOp
  (sSplitQ j) K * pOp (prodCongr σ (Equiv.refl _)) (fun _ => 1) (fun _ => norm_one) := l2_op_ext
  fun ⟨w, b, p⟩ => by simp [sSplitQ_l2e, map_sum, map_smul, permOp_l2e]
private lemma sFibG_comm_Q (K₁ : MBas 12 → MBas 12 → ℂ) (j : ℕ) (K₂ : MBas 6 → MBas 6 → ℂ) : fOp
  sSplitG K₁ * fOp (sSplitQ j) K₂ = fOp (sSplitQ j) K₂ * fOp sSplitG K₁ := l2_op_ext fun
  ⟨w, b, p⟩ => by
    change fOp sSplitG K₁ (fOp (sSplitQ j) K₂ (l2e (w, b, p))) =
      fOp (sSplitQ j) K₂ (fOp sSplitG K₁ (l2e (w, b, p)))
    simp only [sSplitG_l2e, sSplitQ_l2e, map_sum, map_smul, smul_sum, smul_smul]; rw [sum_comm]
    exact usm fun _ => usm fun _ => by rw [mul_comm]
private lemma sFibQ_comm_ne {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) (K₁ K₂ : MBas 6 → MBas 6 → ℂ) : fOp
  (sSplitQ j₁) K₁ * fOp (sSplitQ j₂) K₂ = fOp (sSplitQ j₂) K₂ * fOp (sSplitQ j₁) K₁ :=
  l2_op_ext fun ⟨w, b, p⟩ => by
    change fOp (sSplitQ j₁) K₁ (fOp (sSplitQ j₂) K₂ (l2e (w, b, p))) =
      fOp (sSplitQ j₂) K₂ (fOp (sSplitQ j₁) K₁ (l2e (w, b, p)))
    simp only [sSplitQ_l2e, map_sum, map_smul, smul_sum, smul_smul, Finsupp.coe_update,
      Function.update_of_ne hne, Function.update_of_ne hne.symm]
    rw [sum_comm]
    exact usm fun r₁ => usm fun r₂ => by rw [mul_comm, sFinsupp_upd_swap hne]
private lemma sL0_sR0_comm (w₀ w₁ : SGamma) : sL0 w₀ * sR0 w₁ = sR0 w₁ * sL0 w₀ :=
  l2_op_ext fun ⟨w, b, p⟩ => by
    change sL0 w₀ (sR0 w₁ (l2e (w, b, p))) = sR0 w₁ (sL0 w₀ (l2e (w, b, p)))
    simp [sL0, sR0, permOp_l2e, mul_assoc]
private lemma sMG_sRG_comm (a₁ b₁ a₂ b₂ : A4) : sMG a₁ b₁ * sRG a₂ b₂ = sRG a₂ b₂ * sMG a₁ b₁ := by
  simp only [sMG, sRG, fiberOp_mul]; apply congr_arg; funext r t; exact matLM_RM_comm (by omega) ..
private lemma sMQ_sRQ_comm (j₁ j₂ : ℕ) (p₁ q₁ p₂ q₂ : Q6) : sMQ j₁ p₁ q₁ * sRQ j₂ p₂ q₂ = sRQ j₂ p₂
  q₂ * sMQ j₁ p₁ q₁ := by
  by_cases h : j₁ = j₂
  · subst h; simp only [sMQ, sRQ, fiberOp_mul]; apply congr_arg; funext r t
    exact matLM_RM_comm (by omega) _ _ _ _ r t
  · exact sFibQ_comm_ne h _ _
private lemma sMQ_comm_ne {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) (p₁ q₁ p₂ q₂ : Q6) : sMQ j₁ p₁ q₁ * sMQ j₂ p₂
  q₂ = sMQ j₂ p₂ q₂ * sMQ j₁ p₁ q₁ := sFibQ_comm_ne hne _ _
private noncomputable def sUg0 (g : A4) : SOp :=
  pOp (prodCongr (fmapEquiv (orbPerm g)) (Equiv.refl _)) (fun _ => 1) (fun _ => norm_one)
private noncomputable def sUgG (g : A4) : SOp :=
  (∑ h : A4, sMG (g * h) h) * (∑ h : A4, sRG h (g * h))
private noncomputable def sUgQ (g : A4) (j : ℕ) : SOp :=
  (∑ q : Q6, sMQ j (actG g q) q) * (∑ q : Q6, sRQ j q (actG g q))
private noncomputable def sUg (g : A4) : ℕ → SOp
  | 0 => sUg0 g * sUgG g
  | n + 1 => sUg g n * sUgQ g n
private lemma sUg0_star (g : A4) : star (sUg0 g) = sUg0 g⁻¹ := l2_op_ext fun ⟨w, b, p⟩ => by
    simp only [sUg0, permOp_star, permOp_l2e, star_one, one_smul, fmapEquiv]
    exact congr_arg l2e (Prod.ext (by change orbAct g⁻¹ w = orbAct g⁻¹ w; rfl) rfl)
private lemma sUg_comm {α : Type} [Fintype α] {M R : α → α → SOp} {f : α → α} {X : SOp}
    (hM : ∀ a b, M a b * X = X * M a b) (hR : ∀ a b, R a b * X = X * R a b) :
    ((∑ a, M (f a) a) * ∑ a, R a (f a)) * X = X * ((∑ a, M (f a) a) * ∑ a, R a (f a)) := by
  simp only [sum_mul, mul_sum, mul_assoc, hR]; simp only [← mul_assoc, hM]
private lemma sUgG_star (g : A4) : star (sUgG g) = sUgG g⁻¹ := by
  have hcm : (∑ h : A4, sRG (g * h) h) * (∑ h : A4, sMG h (g * h)) = (∑ h : A4, sMG h (g * h)) * (∑
    h : A4, sRG (g * h) h) := by
    simp only [sum_mul, mul_sum]; rw [sum_comm]
    exact usm fun _ => usm fun _ => (sMG_sRG_comm ..).symm
  simp only [sUgG, star_mul, star_sum, sMG_star, sRG_star, hcm]; exact congr_arg₂ (· * ·)
    (Fintype.sum_equiv (mulLeft g) _ (fun x => sMG (g⁻¹ * x) x) fun h => by simp)
    (Fintype.sum_equiv (mulLeft g) _ (fun x => sRG x (g⁻¹ * x)) fun h => by simp)
private lemma sUgQ_star (g : A4) (j : ℕ) : star (sUgQ g j) = sUgQ g⁻¹ j := by
  have hcm : (∑ q : Q6, sRQ j (actG g q) q) * (∑ q : Q6, sMQ j q (actG g q)) = (∑ q : Q6, sMQ j q
    (actG g q)) * (∑ q : Q6, sRQ j (actG g q) q) := by
    simp only [sum_mul, mul_sum]; rw [sum_comm]
    exact usm fun _ => usm fun _ => (sMQ_sRQ_comm j j ..).symm
  simp only [sUgQ, star_mul, star_sum, sMQ_star, sRQ_star, hcm]; exact congr_arg₂ (· * ·)
    (Fintype.sum_equiv (actGPerm g) _ (fun x => sMQ j (actG g⁻¹ x) x) fun q => by
      simp [actGPerm, ← actG_mul, actG_one])
    (Fintype.sum_equiv (actGPerm g) _ (fun x => sRQ j x (actG g⁻¹ x)) fun q => by
      simp [actGPerm, ← actG_mul, actG_one])
private lemma sUgPre_comm_Q_ge (g : A4) (n j : ℕ) (hj : n ≤ j) (K : MBas 6 → MBas 6 → ℂ) : sUg g
  n * fOp (sSplitQ j) K = fOp (sSplitQ j) K * sUg g n := by
  induction n with
  | zero => dsimp only [sUg, sUg0, sUgG]; rw [mul_assoc, sUg_comm (M := sMG) (R := sRG)
      (fun _ _ => sFibG_comm_Q ..) (fun _ _ => sFibG_comm_Q ..), ← mul_assoc, sPermW_comm_Q,
      mul_assoc]
  | succ n ih =>
    have hne : n ≠ j := by omega
    rw [sUg, sUgQ, mul_assoc, sUg_comm (M := sMQ n) (R := sRQ n)
      (fun _ _ => sFibQ_comm_ne hne ..) (fun _ _ => sFibQ_comm_ne hne ..), ← mul_assoc,
      ih (by omega), mul_assoc]
private lemma sUgPre_star (g : A4) (n : ℕ) : star (sUg g n) = sUg g⁻¹ n := by
  induction n with
  | zero => dsimp only [sUg]; rw [star_mul, sUg0_star, sUgG_star, sUgG, sUg_comm (M := sMG)
      (R := sRG) (X := sUg0 g⁻¹) (fun _ _ => (sPermW_comm_G ..).symm)
      (fun _ _ => (sPermW_comm_G ..).symm)]
  | succ m ih => dsimp only [sUg]; rw [star_mul, ih, sUgQ_star, sUgQ, sUg_comm (M := sMQ m)
      (R := sRQ m) (fun _ _ => (sUgPre_comm_Q_ge _ m m le_rfl _).symm)
      (fun _ _ => (sUgPre_comm_Q_ge _ m m le_rfl _).symm)]
private lemma sUg0_conj_L0 (g : A4) (w : SGamma) : sUg0 g * sL0 w = sL0 (orbAct g w) * sUg0 g :=
  l2_op_ext fun ⟨x, b, p⟩ => by
    change sUg0 g (sL0 w (l2e (x, b, p))) = sL0 (orbAct g w) (sUg0 g (l2e (x, b, p)))
    simp only [sUg0, sL0, permOp_l2e, one_smul, fmapEquiv]
    exact congr_arg l2e (Prod.ext (map_mul (orbAct g) w x) rfl)
private lemma sUgG_conj_MG (g a b : A4) : sUgG g * sMG a b = sMG (g * a) (g * b) * sUgG g := by
  let L := ∑ h : A4, sMG (g * h) h; let R := ∑ h : A4, sRG h (g * h)
  have hR : R * sMG a b = sMG a b * R := by simp only [R, sum_mul, mul_sum, sMG_sRG_comm]
  have hL : L * sMG a b = sMG (g * a) (g * b) * L := by
    simp only [L, sum_mul, mul_sum, sMG_mul, mul_right_inj]
    simp
  change L * R * sMG a b = sMG (g * a) (g * b) * (L * R)
  rw [mul_assoc, hR, ← mul_assoc, hL, mul_assoc]
private lemma sUgQ_conj_MQ (g : A4) (j : ℕ) (p q : Q6) : sUgQ g j * sMQ j p q = sMQ j (actG g p)
  (actG g q) * sUgQ g j := by
  let L := ∑ x : Q6, sMQ j (actG g x) x; let R := ∑ x : Q6, sRQ j x (actG g x)
  have hR : R * sMQ j p q = sMQ j p q * R := by simp only [R, sum_mul, mul_sum, sMQ_sRQ_comm]
  have hL : L * sMQ j p q = sMQ j (actG g p) (actG g q) * L := by
    have hi : ∀ x : Q6, (actG g q = actG g x) ↔ (q = x) := fun _ => (actGPerm g).injective.eq_iff
    simp [L, sum_mul, mul_sum, sMQ_mul, hi]
  change L * R * sMQ j p q = sMQ j (actG g p) (actG g q) * (L * R)
  rw [mul_assoc, hR, ← mul_assoc, hL, mul_assoc]
private lemma sUgPre_conj_L0 (g : A4) (n : ℕ) (w : SGamma) : sUg g n * sL0 w = sL0 (orbAct g w) *
  sUg g n := by
  induction n with
  | zero => rw [sUg, sUgG, mul_assoc, sUg_comm (M := sMG) (R := sRG)
      (X := sL0 w) (fun _ _ => (sPermW_comm_G ..).symm) (fun _ _ => (sPermW_comm_G ..).symm),
      ← mul_assoc, sUg0_conj_L0, mul_assoc]
  | succ n ih => rw [sUg, sUgQ, mul_assoc, sUg_comm (M := sMQ n)
      (R := sRQ n) (X := sL0 w) (fun _ _ => (sPermW_comm_Q _ n _).symm)
      (fun _ _ => (sPermW_comm_Q _ n _).symm), ← mul_assoc,
      ih, mul_assoc]
private lemma sUgPre_conj_MG (g : A4) (n : ℕ) (a b : A4) : sUg g n * sMG a b = sMG (g * a) (g *
  b) * sUg g n := by
  induction n with
  | zero =>
    rw [sUg, mul_assoc, sUgG_conj_MG, ← mul_assoc, show sUg0 g * sMG (g * a) (g * b) = sMG (g *
      a) (g * b) * sUg0 g from sPermW_comm_G _ _, mul_assoc]
  | succ n ih =>
    have hQ : sUgQ g n * sMG a b = sMG a b * sUgQ g n := by
      simp only [sUgQ, sMQ, sRQ, sMG, sum_mul, mul_sum, mul_assoc, (sFibG_comm_Q _ n _).symm]
      simp only [← mul_assoc, (sFibG_comm_Q _ n _).symm]
    rw [sUg, mul_assoc, hQ, ← mul_assoc, ih, mul_assoc]
private lemma sUgPre_conj_MQ (g : A4) {n j : ℕ} (hj : j < n) (p q : Q6) : sUg g n * sMQ j p q =
  sMQ j (actG g p) (actG g q) * sUg g n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · have hc : sUgQ g m * sMQ j p q = sMQ j p q * sUgQ g m := by
        have hne : m ≠ j := by omega
        simp only [sUgQ, sum_mul, mul_sum, mul_assoc, sRQ, sMQ, sFibQ_comm_ne hne]
        simp only [← mul_assoc, sFibQ_comm_ne hne]
      dsimp only [sUg]; rw [mul_assoc, hc, ← mul_assoc, ih hlt, mul_assoc]
    · dsimp only [sUg]; rw [mul_assoc, sUgQ_conj_MQ, ← mul_assoc, show sUg g j * sMQ j _ _ =
        sMQ j _ _ * sUg g j from sUgPre_comm_Q_ge g j j le_rfl _, mul_assoc]
private lemma sUgPre_omega (g : A4) (n : ℕ) : sUg g n sOmega = sOmega := by
  induction n with
  | zero =>
    have hG : sUgG g sOmega = sOmega := by
      have hR : ∀ a b, sRG a b sOmega = sMG a b sOmega := fun _ _ => by
        simp [sOmega, sRG, sMG, sSplitG_l2e, matLM_RM_zero]
      have h1 : ∀ a, ∑ b : A4, sMG (g * a) a (sMG b (g * b) sOmega) = sMG (g * a) (g * a) sOmega :=
        fun a => by
        have : ∀ b, sMG (g * a) a (sMG b (g * b) sOmega) = if a = b then sMG (g * a) (g * b) sOmega
          else 0 := fun b => by
          rw [← cmul, sMG_mul]; by_cases h : a = b <;> simp [h]
        simp [this]
      change (∑ a, sMG (g * a) a) ((∑ b, sRG b (g * b)) sOmega) = sOmega
      simp only [sum_apply, hR, map_sum]; rw [sum_comm]; rw [usm fun a => h1 a]
      rw [← sum_apply, show (∑ a : A4, sMG (g * a) (g * a)) = ∑ x : A4, sMG x x from
        Fintype.sum_equiv (mulLeft g) _ _ fun _ => rfl, sMG_id]; rfl
    change sUg0 g (sUgG g sOmega) = sOmega; rw [hG]
    simp only [sUg0, sOmega, permOp_l2e, one_smul, fmapEquiv]
    exact congr_arg l2e (Prod.ext (map_one (orbAct g)) rfl)
  | succ m ih =>
    have hQ : sUgQ g m sOmega = sOmega := by
      have hR : ∀ a b, sRQ m a b sOmega = sMQ m a b sOmega := fun _ _ => by
        simp [sOmega, sRQ, sMQ, sSplitQ_l2e, matLM_RM_zero]
      have h1 : ∀ a, ∑ b : Q6, sMQ m (actG g a) a (sMQ m b (actG g b) sOmega) = sMQ m (actG g a)
        (actG g a) sOmega := fun a => by
        have : ∀ b, sMQ m (actG g a) a (sMQ m b (actG g b) sOmega) = if a = b then sMQ m (actG g a)
          (actG g b) sOmega else 0 := fun b => by
          rw [← cmul, sMQ_mul]; by_cases h : a = b <;> simp [h]
        simp [this]
      change (∑ a, sMQ m (actG g a) a) ((∑ b, sRQ m b (actG g b)) sOmega) = sOmega
      simp only [sum_apply, hR, map_sum]; rw [sum_comm]; rw [usm fun a => h1 a]
      rw [← sum_apply, show (∑ a : Q6, sMQ m (actG g a) (actG g a)) = ∑ x : Q6, sMQ m x x from
        Fintype.sum_equiv (actGPerm g) _ _ fun _ => rfl, sMQ_id]; rfl
    change sUg g m (sUgQ g m sOmega) = sOmega; rw [hQ, ih]
private def sRightSet : Set (SOp) := { T | ∃ w : SGamma, T = sR0 w } ∪ ({ T | ∃ a b : A4, T = sRG a
  b } ∪ { T | ∃ (j : ℕ) (p q : Q6), T = sRQ j p q })
private lemma sRightSet_star : ∀ s ∈ sRightSet, star s ∈ sRightSet := by
  rintro _ (⟨w, rfl⟩ | ⟨a, b, rfl⟩ | ⟨j, p, q, rfl⟩)
  · exact Or.inl ⟨w⁻¹, sR0_star w⟩
  · exact Or.inr (Or.inl ⟨b, a, sRG_star a b⟩)
  · exact Or.inr (Or.inr ⟨j, q, p, sRQ_star j p q⟩)
private noncomputable def sMInf : VonNeumannAlgebra (L2 SIdx) := vnaOfComm sRightSet sRightSet_star
private def sGenSet (t : ℕ) : Set (SOp) := if t % 2 = 0 then sRightSet ∪ ({ T | ∃ g : A4, T = sUg
  g (t / 2) } ∪ { T | ∃ (j : ℕ) (p q : Q6), t / 2 ≤ j ∧ T = sMQ j p q }) else sRightSet ∪ ({ T | ∃ g
  : A4, T = sUg g (t / 2 + 1) } ∪ ({ T | ∃ q : Q6, T = sMQ (t / 2) q q } ∪ { T | ∃ (j : ℕ) (p q :
  Q6), t / 2 + 1 ≤ j ∧ T = sMQ j p q }))
private lemma sGenSet_star (t : ℕ) : ∀ s ∈ sGenSet t, star s ∈ sGenSet t := by
  intro s hs; dsimp only [sGenSet] at hs ⊢; by_cases ht : t % 2 = 0
  · rw [if_pos ht] at hs ⊢; rcases hs with hs | ⟨g, rfl⟩ | ⟨j, p, q, hj, rfl⟩
    · exact Or.inl (sRightSet_star s hs)
    · exact Or.inr (Or.inl ⟨g⁻¹, sUgPre_star g _⟩)
    · exact Or.inr (Or.inr ⟨j, q, p, hj, sMQ_star j p q⟩)
  · rw [if_neg ht] at hs ⊢; rcases hs with hs | ⟨g, rfl⟩ | ⟨q, rfl⟩ | ⟨j, p, q, hj, rfl⟩
    · exact Or.inl (sRightSet_star s hs)
    · exact Or.inr (Or.inl ⟨g⁻¹, sUgPre_star g _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨q, sMQ_star _ q q⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, q, p, hj, sMQ_star j p q⟩))
private noncomputable def sA (t : ℕ) : VonNeumannAlgebra (L2 SIdx) :=
  vnaOfComm (sGenSet t) (sGenSet_star t)
private lemma sA_le_MInf (t : ℕ) : sA t ≤ sMInf := vnaOfComm_anti fun s hs => by
    dsimp only [sGenSet] at *; split_ifs <;> exact Or.inl hs
private lemma sComm_UgQ_of_MQ_RQ {T : SOp} {n : ℕ} (g : A4) (hM : ∀ p q : Q6, T * sMQ n p q = sMQ n
  p q * T) (hR : ∀ p q : Q6, T * sRQ n p q = sRQ n p q * T) : T * sUgQ g n = sUgQ g n * T := by
  simp only [sUgQ, sum_mul, mul_sum]; refine usm fun p => usm fun q => ?_
  rw [← mul_assoc, hM, mul_assoc, hR, ← mul_assoc]
private lemma sA_step_mono (t : ℕ) : sA t ≤ sA (t + 1) := by
  intro T hT s hs; have hT' : ∀ u ∈ sGenSet t, u * T = T * u := hT; change s * T = T * s
  by_cases ht : t % 2 = 0
  · have ht1 : (t + 1) % 2 ≠ 0 := by omega
    have hd : (t + 1) / 2 = t / 2 := by omega
    simp only [sGenSet, if_neg ht1, hd] at hs; simp only [sGenSet, if_pos ht] at hT'
    rcases hs with hs | ⟨g, rfl⟩ | ⟨q, rfl⟩ | ⟨j, p, q, hj, rfl⟩
    · exact hT' s (Or.inl hs)
    · symm; rw [sUg, ← mul_assoc, (hT' _ (Or.inr (Or.inl ⟨g, rfl⟩))).symm, mul_assoc,
        sComm_UgQ_of_MQ_RQ g (fun p q => (hT' _ (Or.inr (Or.inr ⟨t / 2, p, q, le_rfl, rfl⟩))).symm)
        (fun p q => (hT' _ (Or.inl (Or.inr (Or.inr ⟨t / 2, p, q, rfl⟩)))).symm), ← mul_assoc]
    · exact hT' _ (Or.inr (Or.inr ⟨t / 2, q, q, le_rfl, rfl⟩))
    · exact hT' _ (Or.inr (Or.inr ⟨j, p, q, by omega, rfl⟩))
  · have ht1 : (t + 1) % 2 = 0 := by omega
    have hd : (t + 1) / 2 = t / 2 + 1 := by omega
    simp only [sGenSet, if_pos ht1, hd] at hs; simp only [sGenSet, if_neg ht] at hT'
    rcases hs with hs | ⟨g, rfl⟩ | ⟨j, p, q, hj, rfl⟩
    · exact hT' s (Or.inl hs)
    · exact hT' _ (Or.inr (Or.inl ⟨g, rfl⟩))
    · exact hT' _ (Or.inr (Or.inr (Or.inr ⟨j, p, q, hj, rfl⟩)))
private lemma sA_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : sA t₁ ≤ sA t₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (sA_step_mono m)
private lemma sMQ_comm_sRightSet (j : ℕ) (p q : Q6) : ∀ r ∈ sRightSet, sMQ j p q * r = r * sMQ j p q
  := by
  rintro _ (⟨w, rfl⟩ | ⟨a, b, rfl⟩ | ⟨m, p', q', rfl⟩)
  · exact (sPermW_comm_Q _ j _).symm
  · exact (sFibG_comm_Q _ j _).symm
  · exact sMQ_sRQ_comm j m p q p' q'
private lemma sMG_comm_sRightSet (a b : A4) : ∀ r ∈ sRightSet, sMG a b * r = r * sMG a b := by
  rintro _ (⟨w, rfl⟩ | ⟨a', b', rfl⟩ | ⟨m, p', q', rfl⟩)
  · exact (sPermW_comm_G _ _).symm
  · exact sMG_sRG_comm a b a' b'
  · exact sFibG_comm_Q _ m _
private lemma sL0_comm_sRightSet (w₀ : SGamma) : ∀ r ∈ sRightSet, sL0 w₀ * r = r * sL0 w₀ := by
  rintro _ (⟨w, rfl⟩ | ⟨a', b', rfl⟩ | ⟨m, p', q', rfl⟩)
  · exact sL0_sR0_comm w₀ w
  · exact sPermW_comm_G _ _
  · exact sPermW_comm_Q _ m _
private noncomputable def sTr (T : SOp) : ℂ := @inner ℂ (L2 SIdx) _ sOmega (T sOmega)
private lemma sGNS : (∀ T ∈ sMInf, T sOmega = 0 → T = 0) ∧ (∀ t : ℕ, IsNormalTracialStateOn (sA t)
  sTr) := by
  let RG : MBas 12 → SOp := fun b =>
    ∑ u : Fin 12, ∑ v : Fin 12, matB 12 b u v • sRG (eA4.symm u) (eA4.symm v)
  let RQ : ℕ → MBas 6 → SOp := fun j s =>
    ∑ u : Fin 6, ∑ v : Fin 6, matB 6 s u v • sRQ j (eQ6.symm u) (eQ6.symm v)
  have hRG_mem : ∀ b, RG b ∈ sMInf.commutant := fun b => sm_vna _ _ _ fun u _ => sm_vna _
    _ _ fun v _ => sMInf.commutant.smul_mem (subset_commutant_vnaOfComm (Or.inr (Or.inl ⟨_, _,
    rfl⟩))) _
  have hRQ_mem : ∀ j s, RQ j s ∈ sMInf.commutant := fun j s => sm_vna _ _ _ fun u _ =>
    sm_vna _ _ _ fun v _ => sMInf.commutant.smul_mem (subset_commutant_vnaOfComm (Or.inr
    (Or.inr ⟨j, _, _, rfl⟩))) _
  have hRG_st : ∀ b, star (RG b) = RG (mBasSw 12 b) := fun b => by
    simp only [RG, star_sum, star_smul, matB_real, sRG_star, matB_sw]; exact sum_comm
  have hRQ_st : ∀ j s, star (RQ j s) = RQ j (mBasSw 6 s) := fun j s => by
    simp only [RQ, star_sum, star_smul, matB_real, sRQ_star, matB_sw]; exact sum_comm
  have hRG_act : ∀ w p b, RG b (l2e (w, 0, p)) = l2e (w, b, p) := fun w p b => by
    simp only [RG, sum_apply, smul_apply, sRG, sSplitG_l2e, Equiv.apply_symm_apply,
      smul_sum, smul_smul]
    trans ∑ r : MBas 12, (∑ u : Fin 12, ∑ v : Fin 12, matB 12 b u v * matRM u v r 0) • l2e (w, r, p)
    · rw [usm fun _ => sum_comm, sum_comm]; exact usm fun r => by simp only [sum_smul]
    · simp [matRM_gen (show 0 < 12 by omega)]
  have hRQ_act : ∀ (j : ℕ) (w : SGamma) (b : MBas 12) (p : ℕ →₀ MBas 6) (s : MBas 6), p j = 0 → RQ j
    s (l2e (w, b, p)) = l2e (w, b, update p j s) := fun j w b p s hpj => by
      simp only [RQ, sum_apply, smul_apply, sRQ, sSplitQ_l2e, hpj, Equiv.apply_symm_apply,
        smul_sum, smul_smul]
      trans ∑ r : MBas 6, (∑ u : Fin 6, ∑ v : Fin 6, matB 6 s u v * matRM u v r 0) • l2e (w, b,
        update p j r)
      · rw [usm fun _ => sum_comm, sum_comm]
        exact usm fun r => by simp only [sum_smul]
      · simp [matRM_gen (show 0 < 6 by omega)]
  have hRQ_comm : ∀ {j₁ j₂ : ℕ}, j₁ ≠ j₂ → ∀ s₁ s₂, RQ j₁ s₁ * RQ j₂ s₂ = RQ j₂ s₂ * RQ j₁ s₁ :=
    fun hne s₁ s₂ => by
      simp only [RQ, sum_mul, mul_sum, mul_smul_comm, smul_mul_assoc,
        smul_sum, smul_smul, sRQ, sFibQ_comm_ne hne]
      rw [sum4_swap]; exact usm fun _ => usm fun _ =>
        usm fun _ => usm fun _ => by rw [mul_comm]
  have hcGR : ∀ b' j s, RG b' * RQ j s = RQ j s * RG b' := fun b' j s => by
    simp only [RG, RQ, sum_mul, mul_sum, mul_smul_comm,
      smul_mul_assoc, smul_sum, smul_smul, sRG, sRQ, sFibG_comm_Q]
    rw [sum4_swap]; exact usm fun _ => usm fun _ =>
      usm fun _ => usm fun _ => by rw [mul_comm]
  have hfull := gns_tracial_and_sep ((1, 0, 0) : SIdx) sTau sTau.left_inv sMInf.commutant
    (fun _ hr => vna_star hr) fun ⟨w, b, p⟩ => by
    obtain ⟨P, hP, hPc, hPa⟩ := gns_finsupp_prod (α := SGamma × MBas 12) (β := MBas 6)
      sMInf.commutant (mBasSw 6) (mBasSw_zero 6) (mBasSw_invol 6) RQ hRQ_mem hRQ_st (fun h =>
      hRQ_comm h) (fun wb q => l2e (wb.1, wb.2, q)) (fun j wb q s h => hRQ_act j wb.1 wb.2 q s h) p
    have hPG : star P * RG b = RG b * star P := by
      simpa [star_mul, hRG_st, mBasSw_invol] using
        (congr_arg star (hPc (RG (mBasSw 12 b)) fun j s => (hcGR _ j s).symm)).symm
    refine ⟨sR0 w * (RG (mBasSw 12 b) * P), sMInf.commutant.mul_mem (subset_commutant_vnaOfComm
      (Or.inl ⟨w, rfl⟩)) (sMInf.commutant.mul_mem (hRG_mem _) hP), ?_, ?_⟩
    · rw [cmul, cmul, (hPa (1, 0)).1, hRG_act]
      simp [sR0, permOp_l2e, sTau, sPSw]
    · rw [star_mul, star_mul, sR0_star, hRG_st, mBasSw_invol, hPG, mul_assoc, cmul,
        cmul, show sR0 w⁻¹ (l2e (1, 0, 0)) = l2e (w, 0, 0) by simp [sR0, permOp_l2e],
        (hPa (w, 0)).2, hRG_act]
  have hMeq : vnaOfComm (sMInf.commutant : Set _) (fun _ hr => vna_star hr) = sMInf := SetLike.ext
    fun T => ⟨fun hT r hr => Set.mem_centralizer_iff.mp hT r (subset_commutant_vnaOfComm hr), fun hT
    => Set.mem_centralizer_iff.mpr fun r hr => mem_commutant_iff.mp hr T hT⟩
  rw [hMeq] at hfull; exact ⟨hfull.2.1, fun t => hfull.2.2 (sA t) (sA_le_MInf t)⟩
private lemma sUg_unit {α : Type} [Fintype α] [DecidableEq α] (M R : α → α → SOp) (e : Equiv.Perm α)
    (hM : ∀ a₁ b₁ a₂ b₂, M a₁ b₁ * M a₂ b₂ = if b₁ = a₂ then M a₁ b₂ else 0)
    (hR : ∀ a₁ b₁ a₂ b₂, R a₁ b₁ * R a₂ b₂ = if b₂ = a₁ then R a₂ b₁ else 0)
    (hiM : ∑ a, M a a = 1) (hiR : ∑ a, R a a = 1) (hc : ∀ a₁ b₁ a₂ b₂, M a₁ b₁ * R a₂ b₂ =
      R a₂ b₂ * M a₁ b₁) :
    ((∑ a, M (e a) a) * ∑ a, R a (e a)) * ((∑ b, M (e.symm b) b) * ∑ b, R b (e.symm b)) = 1 := by
  have he : ∀ a b, e.symm b = a ↔ e a = b := fun _ _ => (Equiv.symm_apply_eq e).trans eq_comm
  have h1 : (∑ a, M (e a) a) * ∑ b, M (e.symm b) b = 1 := by
    rw [sum_mul]; simp only [mul_sum, hM, show ∀ a b, a = e.symm b ↔ e a = b from fun a b =>
      eq_comm.trans (he a b), sum_ite_eq, mem_univ, ↓reduceIte]
    exact (Equiv.sum_comp e fun x => M x x).trans hiM
  have h2 : (∑ a, R a (e a)) * ∑ b, R b (e.symm b) = 1 := by
    rw [sum_mul]; simp only [mul_sum, hR, he, sum_ite_eq, mem_univ, ↓reduceIte]
    exact (Equiv.sum_comp e fun x => R x x).trans hiR
  have h3 : (∑ a, R a (e a)) * ∑ b, M (e.symm b) b = (∑ b, M (e.symm b) b) * ∑ a, R a (e a) := by
    simp only [sum_mul, mul_sum]; rw [sum_comm]; exact usm fun _ => usm fun _ =>
      (hc ..).symm
  rw [mul_assoc, ← mul_assoc (∑ a, R a (e a)), h3, mul_assoc, ← mul_assoc (∑ a, M (e a) a), h1,
    one_mul, h2]
private lemma sUgQ_mul_inv (g : A4) (m : ℕ) : sUgQ g m * sUgQ g⁻¹ m = 1 :=
  sUg_unit (sMQ m) (sRQ m) (actGPerm g) (sMQ_mul m) (sRQ_mul m) (sMQ_id m) (sRQ_id m)
    (sMQ_sRQ_comm m m)
private lemma sUgPre_mul_inv (g : A4) (n : ℕ) : sUg g n * sUg g⁻¹ n = 1 := by
  induction n with
  | zero =>
    have h0 : sUg0 g * sUg0 g⁻¹ = 1 := l2_op_ext fun ⟨w, b, f⟩ => by
      change sUg0 g (sUg0 g⁻¹ (l2e (w, b, f))) = _; simp only [sUg0, permOp_l2e, one_smul,
        fmapEquiv]
      exact congr_arg l2e (Prod.ext ((orbAct_mul g g⁻¹ w).symm.trans
        (by rw [mul_inv_cancel, orbAct_one])) rfl)
    have hG : sUgG g * sUgG g⁻¹ = 1 :=
      sUg_unit sMG sRG (mulLeft g) sMG_mul sRG_mul sMG_id sRG_id sMG_sRG_comm
    have hc0 : sUgG g * sUg0 g⁻¹ = sUg0 g⁻¹ * sUgG g := by
      simp only [sUgG, sMG, sRG, sUg0, sum_mul, mul_sum, mul_assoc, (sPermW_comm_G _ _).symm]
      simp only [← mul_assoc, (sPermW_comm_G _ _).symm]
    dsimp only [sUg]; rw [mul_assoc, ← mul_assoc (sUgG g), hc0, mul_assoc, ← mul_assoc, h0,
      one_mul, hG]
  | succ m ih =>
    have hc : sUgQ g m * sUg g⁻¹ m = sUg g⁻¹ m * sUgQ g m := sUg_comm (M := sMQ m)
      (R := sRQ m) (fun _ _ => (sUgPre_comm_Q_ge _ m m le_rfl _).symm)
      (fun _ _ => (sUgPre_comm_Q_ge _ m m le_rfl _).symm)
    dsimp only [sUg]; rw [mul_assoc, ← mul_assoc (sUgQ g m), hc, mul_assoc, ← mul_assoc, ih,
      one_mul, sUgQ_mul_inv]
private lemma sA_even_mem {n : ℕ} {T : SOp} : T ∈ sA (2 * n) ↔ (∀ r ∈ sRightSet, T * r = r * T) ∧ (∀
  g : A4, T * sUg g n = sUg g n * T) ∧ (∀ j ≥ n, ∀ p q : Q6, T * sMQ j p q = sMQ j p q * T) :=
  by
  have he : (2 * n) % 2 = 0 := by omega
  have hd : (2 * n) / 2 = n := by omega
  have h0 : T ∈ sA (2 * n) ↔ ∀ s ∈ sGenSet (2 * n), T * s = s * T :=
    ⟨fun h s hs => (h s hs).symm, fun h s hs => (h s hs).symm⟩
  rw [h0]; simp only [sGenSet, if_pos he, hd]
  exact ⟨fun h => ⟨fun r hr => h r (Or.inl hr), fun g => h _ (Or.inr (Or.inl ⟨g, rfl⟩)), fun j hj p
    q => h _ (Or.inr (Or.inr ⟨j, p, q, hj, rfl⟩))⟩, fun ⟨h1, h2, h3⟩ s hs => by
      rcases hs with hs | ⟨g, rfl⟩ | ⟨j, p, q, hj, rfl⟩
      exacts [h1 s hs, h2 g, h3 j hj p q]⟩
private lemma sA_odd_mem {n : ℕ} {T : SOp} : T ∈ sA (2 * n + 1) ↔ (∀ r ∈ sRightSet, T * r = r * T) ∧
  (∀ g : A4, T * sUg g (n + 1) = sUg g (n + 1) * T) ∧ (∀ q : Q6, T * sMQ n q q = sMQ n q q *
  T) ∧ (∀ j ≥ n + 1, ∀ p q : Q6, T * sMQ j p q = sMQ j p q * T) := by
  have ho : (2 * n + 1) % 2 ≠ 0 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  have h0 : T ∈ sA (2 * n + 1) ↔ ∀ s ∈ sGenSet (2 * n + 1), T * s = s * T :=
    ⟨fun h s hs => (h s hs).symm, fun h s hs => (h s hs).symm⟩
  rw [h0]; simp only [sGenSet, if_neg ho, hd]
  exact ⟨fun h => ⟨fun r hr => h r (Or.inl hr), fun g => h _ (Or.inr (Or.inl ⟨g, rfl⟩)), fun q => h
    _ (Or.inr (Or.inr (Or.inl ⟨q, rfl⟩))), fun j hj p q => h _ (Or.inr (Or.inr (Or.inr ⟨j, p, q, hj,
    rfl⟩)))⟩, fun ⟨h1, h2, h3, h4⟩ s hs => by
      rcases hs with hs | ⟨g, rfl⟩ | ⟨q, rfl⟩ | ⟨j, p, q, hj, rfl⟩
      exacts [h1 s hs, h2 g, h3 q, h4 j hj p q]⟩
private lemma sTr_one : sTr 1 = 1 := (l2_inner_l2e _ _).trans (l2e_self _)
private lemma sTr_sum {ι : Type*} (s : Finset ι) (f : ι → SOp) : sTr (∑ i ∈ s, f i) = ∑ i ∈ s, sTr
  (f i) := by
  dsimp only [sTr]; rw [sum_apply, inner_sum]
private lemma sTr_smul (c : ℂ) (A : SOp) : sTr (c • A) = c * sTr A := by
  dsimp only [sTr]; rw [smul_apply, inner_smul_right]
private lemma sMQ_mem_MInf (j : ℕ) (p q : Q6) : sMQ j p q ∈ sMInf := fun r hr =>
  (sMQ_comm_sRightSet j p q r hr).symm
private lemma sTr_MQ_conj (n : ℕ) {T : SOp} (hT : T ∈ sMInf) (p q : Q6) : sTr (sMQ n q p * T * sMQ n
  p q) = sTr (T * sMQ n p p) := by
  have hMR : ∀ a b : Q6, sMQ n a b sOmega = sRQ n a b sOmega := fun a b => by
    simp [sOmega, sMQ, sRQ, sSplitQ_l2e, matLM_RM_zero]
  have hadj : @inner ℂ _ _ (sRQ n p q sOmega) (T (sRQ n p q sOmega)) = @inner ℂ _ _ sOmega (sRQ n q
    p (T (sRQ n p q sOmega))) := by
    rw [← sRQ_star n p q, l2_adj_r]
  change @inner ℂ _ _ sOmega (sMQ n q p (T (sMQ n p q sOmega))) =
    @inner ℂ _ _ sOmega (T (sMQ n p p sOmega))
  rw [← sMQ_star n p q, l2_adj_r, hMR, hadj, ← cmul,
    Set.mem_centralizer_iff.mp hT _ (Or.inr (Or.inr ⟨n, q, p, rfl⟩)), cmul,
    ← cmul (sRQ n q p), sRQ_mul, if_pos rfl, ← hMR]
private lemma sTr_MQ_indep (n : ℕ) {T : SOp} (hT : T ∈ sMInf) (hc : ∀ a b : Q6, T * sMQ n a b = sMQ
  n a b * T) (p q : Q6) : sTr (sMQ n p q * T) = if p = q then (6⁻¹ : ℂ) * sTr T else 0 := by
  by_cases hpq : p = q
  · subst hpq; have hs : ∀ a : Q6, sTr (T * sMQ n a a) = sTr (sMQ n p p * T) := fun a => by
      have h := sTr_MQ_conj n hT p a
      rw [← hc a p, mul_assoc, sMQ_mul, if_pos rfl, hc p p] at h; exact h
    have h6 : (6 : ℂ) * sTr (sMQ n p p * T) = sTr T := by
      calc (6 : ℂ) * sTr (sMQ n p p * T) = ∑ a : Q6, sTr (T * sMQ n a a) := by simp [hs]
        _ = sTr (T * ∑ a : Q6, sMQ n a a) := by rw [mul_sum, sTr_sum]
        _ = sTr T := by rw [sMQ_id, mul_one]
    rw [if_pos rfl]; linear_combination h6 / 6
  · have h := sTr_MQ_conj n (sMInf.mul_mem (sMQ_mem_MInf n p q) hT) q q
    rw [← mul_assoc, sMQ_mul, if_neg (Ne.symm hpq), zero_mul, zero_mul,
      show sTr 0 = 0 by simp [sTr], mul_assoc, hc q q, ← mul_assoc, sMQ_mul, if_pos rfl] at h
    rw [if_neg hpq]; exact h.symm
private lemma sTr_MQ (n : ℕ) (p q : Q6) : sTr (sMQ n p q) = if p = q then (6⁻¹ : ℂ) else 0 := by
  simpa only [mul_one, sTr_one] using sTr_MQ_indep n sMInf.one_mem (fun _ _ => by simp) p q
private noncomputable def sE (t : ℕ) (T : SOp) : SOp := if t % 2 = 0 then ((6⁻¹ : ℝ) : ℂ) • ∑ p :
  Q6, ∑ q : Q6, star (sMQ (t / 2) p q) * T * sMQ (t / 2) p q else ∑ q : Q6, star (sMQ (t / 2)
  q q) * T * sMQ (t / 2) q q
private lemma sSum_conj_comm {ι : Type*} (s : Finset ι) (K : ι → SOp) (x r : SOp) (hK : ∀ i, K i * r
  = r * K i) (hKs : ∀ i, star (K i) * r = r * star (K i)) (hx : x * r = r * x) : (∑ i ∈ s, star (K
  i) * x * K i) * r = r * ∑ i ∈ s, star (K i) * x * K i := by
  simp only [sum_mul, mul_sum]; exact sum_congr rfl fun i _ => by
    rw [mul_assoc, hK i, ← mul_assoc, mul_assoc (star (K i)), hx, ← mul_assoc, hKs i]
    simp only [mul_assoc]
private lemma sE_isCondExp_and_tr (t : ℕ) : IsConditionalExpectation (sA t) (sA (t + 1)) (sE t) ∧ ∀
  x ∈ sA (t + 1), sTr (sE t x) = sTr x := by
  set n := t / 2; by_cases ht : t % 2 = 0
  · have htn : t = 2 * n := by omega
    let kop {α : Type} [Fintype α] (F : α → α → SOp) (T : SOp) : SOp :=
      ((6⁻¹ : ℝ) : ℂ) • ∑ p, ∑ q, star (F p q) * T * F p q
    have hfn : sE t = kop (sMQ n) := funext fun T => by dsimp only [sE, kop]; rw [if_pos ht]
    rw [hfn, htn]
    have h1L : kop (sMQ n) 1 = 1 := by
      dsimp only [kop]; simp only [mul_one, sMQ_star, sMQ_mul, ↓reduceIte, sum_const, card_univ,
        show Fintype.card Q6 = 6 from rfl, sMQ_id, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      push_cast; norm_num
    have h1R : kop (fun p q => star (sMQ n p q)) 1 = 1 := by
      dsimp only [kop]; simp_rw [star_star, mul_one]; rw [sum_comm]
      simp only [sMQ_star, sMQ_mul, ↓reduceIte, sum_const, card_univ, show Fintype.card Q6 = 6 from
        rfl, sMQ_id, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; push_cast; norm_num
    have hmap : ∀ x ∈ sA (2 * n + 1), kop (sMQ n) x ∈ sA (2 * n) := by
      intro x hx; dsimp only [kop]; rcases sA_odd_mem.mp hx with ⟨hxR, hxU, _, hxM⟩
      set y := ∑ p : Q6, ∑ q : Q6, star (sMQ n p q) * x * sMQ n p q
      have hyc : ∀ r, (∀ p q, sMQ n p q * r = r * sMQ n p q) → x * r = r * x → y * r = r * y :=
        fun r hc hxr => by
          simp only [y, sum_mul, mul_sum]; exact usm fun p => by
            simpa only [sum_mul, mul_sum] using sSum_conj_comm _ _ x r (hc p)
              (fun q => by rw [sMQ_star]; exact hc q p) hxr
      have hyR : ∀ r ∈ sRightSet, y * r = r * y :=
        fun r hr => hyc r (fun p q => sMQ_comm_sRightSet n p q r hr) (hxR r hr)
      have hyMn : ∀ a b, y * sMQ n a b = sMQ n a b * y := fun a b => by
        simp only [y, sMQ_star, sum_mul, mul_sum]
        trans ∑ p, sMQ n a p * x * sMQ n p b
        · refine usm fun p => ?_
          rw [usum_single a (fun q h => by rw [mul_assoc, sMQ_mul, if_neg h, mul_zero]), mul_assoc,
            sMQ_mul, if_pos rfl]
        · symm; refine usm fun p => ?_; rw [usum_single b (fun q h => by
            rw [← mul_assoc, ← mul_assoc, sMQ_mul, if_neg h.symm, zero_mul, zero_mul]),
            ← mul_assoc, ← mul_assoc, sMQ_mul, if_pos rfl]
      have hyU : ∀ g, y * sUg g (n + 1) = sUg g (n + 1) * y := fun g => by
        symm; simp only [y, sMQ_star, mul_sum, sum_mul]
        have ht : ∀ p q, sUg g (n + 1) * (sMQ n q p * x * sMQ n p q) = sMQ n (actG g q) (actG g
          p) * x * sMQ n (actG g p) (actG g q) * sUg g (n + 1) := fun p q => by
            rw [← mul_assoc, ← mul_assoc, sUgPre_conj_MQ g (by omega), mul_assoc (sMQ n ..), ← hxU
              g, ← mul_assoc, mul_assoc _ (sUg ..), sUgPre_conj_MQ g (by omega), ← mul_assoc]
        simp_rw [ht]
        exact (usm fun p => Equiv.sum_comp (actGPerm g) (fun q => sMQ n q (actG g p) * x
          * sMQ n (actG g p) q * sUg g (n + 1))).trans (Equiv.sum_comp (actGPerm g)
          fun p => ∑ q, sMQ n q p * x * sMQ n p q * sUg g (n + 1))
      refine (sA (2 * n)).smul_mem (sA_even_mem.mpr ⟨hyR, fun g => ?_, fun j hj a b => ?_⟩) _
      · rw [show sUg g n = sUg g (n + 1) * sUgQ g⁻¹ n by
          rw [sUg, mul_assoc, sUgQ_mul_inv, mul_one], ← mul_assoc, hyU g, mul_assoc,
          sComm_UgQ_of_MQ_RQ g⁻¹ hyMn fun a b => hyR _ (Or.inr (Or.inr ⟨n, a, b, rfl⟩)), ←
            mul_assoc]
      · exact if h : j = n then h ▸ hyMn a b
        else hyc _ (fun _ _ => sMQ_comm_ne (by omega) ..) (hxM j (by omega) a b)
    refine ⟨?_, fun x hx => ?_⟩
    · have hkr : ∀ {α : Type} [Fintype α] (F : α → α → SOp), kop F 1 = 1 →
          kop (fun p q => star (F p q)) 1 = 1 → (∀ x ∈ sA (2 * n + 1), kop F x ∈ sA (2 * n)) →
          (∀ a ∈ sA (2 * n), ∀ p q, F p q * a = a * F p q) →
          IsConditionalExpectation (sA (2 * n)) (sA (2 * n + 1)) (kop F) :=
        fun {α} _ F a b c d => by
        have he : ∀ (G : α → α → SOp) T, ((6⁻¹ : ℝ) : ℂ) •
            ∑ pq : α × α, star (G pq.1 pq.2) * T * G pq.1 pq.2 = kop G T :=
          fun _ _ => congr_arg _ (Fintype.sum_prod_type _)
        rw [← funext (he F)]
        exact kraus_isCondExp (sA_step_mono (2 * n)) (fun pq : α × α => F pq.1 pq.2) 6⁻¹
          (by norm_num) (by simpa only [mul_one] using (he F 1).trans a)
          (by simpa only [star_star, mul_one] using (he (fun p q => star (F p q)) 1).trans b)
          (fun u hu => (he F u).symm ▸ c u hu) (fun u hu pq => d u hu pq.1 pq.2)
      exact hkr (sMQ n) h1L h1R hmap fun a ha p q =>
        (((sA_even_mem (n := n)).mp ha).2.2 n le_rfl p q).symm
    · dsimp only [kop]; rw [sTr_smul, sTr_sum, usm fun _ => sTr_sum _ _]
      simp only [sMQ_star, sTr_MQ_conj n (sA_le_MInf _ hx), sum_const, card_univ,
        show Fintype.card Q6 = 6 from rfl, nsmul_eq_mul]
      rw [← mul_sum, ← sTr_sum, ← mul_sum, sMQ_id, mul_one]; push_cast; ring
  · have hfn : sE t = fun T => ∑ q, star (sMQ n q q) * T * sMQ n q q :=
      funext fun T => by simp [sE, if_neg ht, n]
    rw [hfn, show t + 1 = 2 * (n + 1) by omega, show t = 2 * n + 1 by omega]
    have h1 : ((1 : ℝ) : ℂ) • ∑ q : Q6, star (sMQ n q q) * sMQ n q q = 1 := by
      simp only [ofReal_one, one_smul, sMQ_star, sMQ_mul, ↓reduceIte]; exact sMQ_id n
    have hmap : ∀ x ∈ sA (2 * (n + 1)), ∑ q, star (sMQ n q q) * x * sMQ n q q ∈ sA (2 * n + 1) := by
      intro x hx; rcases sA_even_mem.mp hx with ⟨hxR, hxU, hxM⟩
      refine sA_odd_mem.mpr ⟨fun r hr => sSum_conj_comm _ _ x r (fun _ => sMQ_comm_sRightSet _ _ _ r
        hr)
          (fun _ => by rw [sMQ_star]; exact sMQ_comm_sRightSet _ _ _ r hr) (hxR r hr),
        fun g => ?_, fun a => ?_, fun j hj a b => sSum_conj_comm _ _ x _
          (fun _ => sMQ_comm_ne (by omega) ..)
          (fun _ => by rw [sMQ_star]; exact sMQ_comm_ne (by omega) ..) (hxM j hj a b)⟩
      · symm; simp only [sMQ_star, mul_sum, sum_mul]
        refine (usm fun q => ?_).trans (Equiv.sum_comp (actGPerm g) (fun q => sMQ n q q
          * x * sMQ n q q * sUg g (n + 1)))
        rw [← mul_assoc, ← mul_assoc, sUgPre_conj_MQ g (by omega), mul_assoc (sMQ n ..), ← hxU g, ←
          mul_assoc, mul_assoc _ (sUg ..), sUgPre_conj_MQ g (by omega), ← mul_assoc]; rfl
      · simp only [sMQ_star, sum_mul, mul_sum, mul_assoc, sMQ_mul, mul_ite, mul_zero,
          sum_ite_eq', mem_univ, ↓reduceIte]
        simp only [← mul_assoc, sMQ_mul, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    refine ⟨?_, fun x hx => by
        simp only [sTr_sum, sMQ_star, sTr_MQ_conj n (sA_le_MInf _ hx)]
        rw [← sTr_sum, ← mul_sum, sMQ_id, mul_one]⟩
    simpa only [ofReal_one, one_smul] using kraus_isCondExp (sA_mono (by omega))
      (fun q : Q6 => sMQ n q q) 1 zero_lt_one h1 (by simpa [sMQ_star] using h1)
      (fun x hx => by simpa only [ofReal_one, one_smul] using hmap x hx)
      (fun a ha _ => ((sA_odd_mem.mp ha).2.2.1 _).symm)
private noncomputable def sEj (t : ℕ) : SOp := if t % 2 = 0 then ((6⁻¹ : ℝ) : ℂ) • ∑ p : Q6, ∑ q :
  Q6, sMQ (t / 2) p q else ∑ q : Q6, sMQ (t / 2) q q * sMQ (t / 2 + 1) q q
private noncomputable def sLam (t : ℕ) (i : Fin 6) : SOp :=
  let u : Q6 := eQ6.symm i; if t % 2 = 0
  then (sqrt 6 : ℂ) • ∑ g : A4, sMG g g * sMQ (t / 2) (actG g u) (actG g u) else ∑ g : A4, sMG g g *
  ∑ q : Q6, sMQ (t / 2) (actG g (qAdd u q)) (actG g q)
private lemma sStep_pull_even (n : ℕ) (z : SOp) : ((6 : ℂ) • ∑ q : Q6, sMQ n q q * (z * sEj (2 * n))
  * sMQ n q q) * sEj (2 * n) = z * sEj (2 * n) := by
  have hej : sEj (2 * n) = ((6⁻¹ : ℝ) : ℂ) • ∑ p : Q6, ∑ q : Q6, sMQ n p q := by
    simp [sEj, Nat.mul_mod_right]
  set S0 : SOp := ∑ p : Q6, ∑ q : Q6, sMQ n p q
  have hqS : ∀ q : Q6, sMQ n q q * S0 = ∑ d : Q6, sMQ n q d := fun q => by
    simp [S0, mul_sum, sMQ_mul]
  have hSq : ∀ q : Q6, S0 * sMQ n q q = ∑ a : Q6, sMQ n a q := fun q => by
    simp [S0, sum_mul, sMQ_mul]
  have h1 : ∀ q : Q6, sMQ n q q * (z * S0) * sMQ n q q * S0 = sMQ n q q * (z * S0) := fun q => by
    rw [mul_assoc _ (sMQ n q q) S0, hqS q, mul_assoc (sMQ n q q), mul_assoc z]; congr 2
    dsimp only [S0]; simp only [sum_mul, mul_sum, sMQ_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    exact sum_comm
  rw [show sEj (2 * n) = ((6⁻¹ : ℝ) : ℂ) • S0 from hej]
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_sum, smul_smul]
  rw [sum_mul]; simp only [h1, ← sum_mul, sMQ_id, one_mul]; congr 1; push_cast; norm_num
private lemma sLam_odd_basis (t : ℕ) (ht : t % 2 ≠ 0) : IsRightPimsnerPopaBasis (sA (t + 1)) (sEj t)
  (sLam t) := by
  set n := t / 2; have htn1 : t + 1 = 2 * (n + 1) := by omega
  have hej : sEj t = ∑ q : Q6, sMQ n q q * sMQ (n + 1) q q := by simp [sEj, if_neg ht, n]
  have hne : n ≠ n + 1 := by omega
  have hGM : ∀ (g : A4) (m : ℕ) (p q : Q6), sMG g g * sMQ m p q = sMQ m p q * sMG g g :=
    fun _ _ _ _ => sFibG_comm_Q ..
  refine ⟨fun i => ?_, ?_⟩
  · rw [htn1]; simp only [sLam, if_neg ht, n]; set u := eQ6.symm i
    refine sA_even_mem.mpr ⟨fun r hr => ?_, fun g => ?_, fun j hj a b => ?_⟩
    · simp only [sum_mul, mul_sum, mul_assoc, sMQ_comm_sRightSet _ _ _ r hr]
      refine usm fun h => ?_
      simp only [← mul_assoc, sMG_comm_sRightSet _ _ r hr]
    · symm; simp only [mul_sum, sum_mul]
      trans ∑ h : A4, ∑ q : Q6, sMG (g * h) (g * h) * sMQ n (actG (g * h) (qAdd u q)) (actG (g * h)
        q) * sUg g (n + 1)
      · refine usm fun h => usm fun q => ?_
        rw [← mul_assoc, sUgPre_conj_MG, mul_assoc _ (sUg ..),
          sUgPre_conj_MQ g (by omega), ← actG_mul, ← actG_mul, mul_assoc]
      · exact Equiv.sum_comp (mulLeft g) (fun h => ∑ q, sMG h h * sMQ n (actG h (qAdd u q))
          (actG h q) * sUg g (n + 1))
    · simp only [sum_mul, mul_sum]; refine usm fun h => usm fun q => ?_
      rw [mul_assoc, sMQ_comm_ne (by omega), ← mul_assoc, hGM h j, mul_assoc]
  · have hterm : ∀ i : Fin 6, star (sLam t i) * sEj t * sLam t i = ∑ g : A4, sMG g g * ∑ q : Q6, sMQ
      n (actG g q) (actG g q) * sMQ (n + 1) (actG g (qAdd (eQ6.symm i) q)) (actG g (qAdd (eQ6.symm
      i) q)) := fun i => by
        set u := eQ6.symm i
        have h1 : ∀ (h g : A4) (q' p q : Q6), sMG h h * sMQ n (actG h q') (actG h (qAdd u q')) *
          (sMQ n p p * sMQ (n + 1) p p) * (sMG g g * sMQ n (actG g (qAdd u q)) (actG g q)) = if p =
          actG g (qAdd u q) ∧ h = g ∧ q' = q then sMG g g * (sMQ n (actG g q) (actG g q) * sMQ (n +
          1) (actG g (qAdd u q)) (actG g (qAdd u q))) else 0 := fun h g q' p q => by
          by_cases hp0 : actG h (qAdd u q') = p; swap
          · rw [mul_assoc (sMG h h), ← mul_assoc (sMQ n ..) (sMQ n p p), sMQ_mul, if_neg hp0,
              zero_mul, mul_zero, zero_mul, if_neg (by rintro ⟨rfl, rfl, rfl⟩; exact hp0 rfl)]
          subst hp0; rw [mul_assoc (sMG h h), ← mul_assoc (sMQ n ..) (sMQ n ..), sMQ_mul,
            if_pos rfl, ← mul_assoc _ (sMG g g), mul_assoc (sMG h h), mul_assoc (sMQ n ..),
            ← hGM g (n + 1), ← mul_assoc (sMQ n ..), ← hGM g n, mul_assoc (sMG g g),
            ← mul_assoc (sMG h h) (sMG g g), sMG_mul]
          by_cases hhg : h = g
          · subst hhg; rw [if_pos rfl]; simp only [mul_assoc]
            rw [sMQ_comm_ne hne.symm, ← mul_assoc (sMQ n (actG h q') _), sMQ_mul]
            by_cases hqq : q' = q
            · subst hqq; simp only [↓reduceIte, and_self, sMQ_comm_ne hne]
            · have hne' : actG h (qAdd u q') ≠ actG h (qAdd u q) := fun e =>
                hqq ((qAddLeftPerm u).injective ((actGPerm h).injective e))
              simp only [if_neg hne', zero_mul, mul_zero, hqq, and_false, ↓reduceIte]
          · rw [if_neg hhg, zero_mul, zero_mul, if_neg fun e => hhg e.2.1]
        dsimp only [sLam]; rw [if_neg ht, hej]
        simp only [n, star_sum, star_mul, sMG_star, sMQ_star]
        rw [mul_sum]; refine usm fun g => ?_
        rw [← mul_assoc _ (sMG g g), Finset.mul_sum univ _ (_ * sMG g g),
          Finset.mul_sum univ _ (sMG g g)]
        refine sum_congr rfl fun q _ => ?_
        rw [mul_assoc _ (sMG g g), Finset.mul_sum univ _ _]; simp only [sum_mul]
        rw [usm fun p => usm fun h => usm fun q' =>
          (by rw [← hGM h n]; exact h1 h g q' p q : _ = if p = actG g (qAdd u q) ∧ h = g ∧ q' = q
            then sMG g g * (sMQ n (actG g q) (actG g q) * sMQ (n + 1) (actG g (qAdd u q))
              (actG g (qAdd u q))) else 0)]
        rw [usum_single (actG g (qAdd u q)) (fun p h => sum_eq_zero fun _ _ =>
            sum_eq_zero fun _ _ => if_neg fun e => h e.1),
          usum_single g (fun h hh => sum_eq_zero fun _ _ => if_neg fun e => hh e.2.1),
          usum_single q (fun q' hq => if_neg fun e => hq e.2.2),
          if_pos ⟨rfl, rfl, rfl⟩]
    simp_rw [hterm]; rw [sum_comm]
    trans ∑ g : A4, sMG g g * (∑ q : Q6, sMQ n (actG g q) (actG g q) * ∑ p : Q6, sMQ (n + 1) p p)
    · refine usm fun g => ?_
      rw [← mul_sum, sum_comm]; congr 1; refine usm fun q => ?_
      rw [← mul_sum]; refine congr_arg (_ * ·) ?_
      exact (eQ6.symm.sum_comp (fun u => sMQ (n + 1) (actG g (qAdd u q)) (actG g (qAdd u
        q)))).trans ((Equiv.sum_comp (qAddRightPerm q) (fun r => sMQ (n + 1) (actG
        g r) (actG g r))).trans (Equiv.sum_comp (actGPerm g) (fun r => sMQ (n + 1)
        r r)))
    · simp only [sMQ_id, mul_one]
      have hq1 : ∀ g : A4, ∑ q : Q6, sMQ n (actG g q) (actG g q) = 1 := fun g =>
        (Fintype.sum_equiv (actGPerm g) _ (fun q => sMQ n q q) fun _ => rfl).trans (sMQ_id n)
      simp only [hq1, mul_one, sMG_id]
private lemma sMQ_avg_mul_all (n : ℕ) (x : SOp) (hcq : ∀ q, x * sMQ n q q = sMQ n q q * x) : (∑ a :
  Q6, ∑ b : Q6, sMQ n a b) * x * (∑ c : Q6, ∑ d : Q6, sMQ n c d) = (∑ a : Q6, ∑ b : Q6, sMQ n b a *
  x * sMQ n a b) * ∑ c : Q6, ∑ d : Q6, sMQ n c d := by
  have h1 : ∀ a b c d, sMQ n a b * x * sMQ n c d = if b = c then sMQ n a b * x * sMQ n b d else 0 :=
    fun a b c d => by
    conv_lhs => rw [show sMQ n a b = sMQ n a b * sMQ n b b by rw [sMQ_mul, if_pos rfl],
      show sMQ n c d = sMQ n c c * sMQ n c d by rw [sMQ_mul, if_pos rfl]]
    rw [mul_assoc (sMQ n a b), mul_assoc (sMQ n a b), mul_assoc (sMQ n b b), ← mul_assoc x,
      hcq c, mul_assoc (sMQ n c c), ← mul_assoc (sMQ n b b) (sMQ n c c), sMQ_mul]
    by_cases h : b = c
    · subst h; rw [if_pos rfl, if_pos rfl, ← mul_assoc (sMQ n b b) x, ← hcq b]
      simp only [mul_assoc]; rw [← mul_assoc x (sMQ n b b), hcq b,
        mul_assoc (sMQ n b b), ← mul_assoc (sMQ n a b) (sMQ n b b), sMQ_mul, if_pos rfl]
    · rw [if_neg h, if_neg h, zero_mul, mul_zero]
  symm; trans ∑ a : Q6, ∑ b : Q6, ∑ d : Q6, sMQ n a b * x * sMQ n b d
  · rw [sum_comm]; simp only [sum_mul]; refine usm fun a => usm fun b => ?_
    simp only [mul_sum, mul_assoc (sMQ n a b * x), sMQ_mul, mul_ite, mul_zero]
    rw [sum_comm]; refine usm fun d => ?_
    rw [usum_single a (fun c h => if_neg h.symm), if_pos rfl]
  · symm; simp only [sum_mul]; refine usm fun a => usm fun b => ?_
    simp only [mul_sum]; rw [usm fun c => usm fun d => h1 _ _ c d,
      sum_comm]; refine usm fun d => ?_
    rw [usum_single b (fun c h => if_neg h.symm), if_pos rfl]
private lemma sMG_comm_MQ (j : ℕ) (a b : A4) (c d : Q6) : sMG a b * sMQ j c d = sMQ j c d * sMG a b
  := sFibG_comm_Q _ _ _
private lemma sStep_jones (t : ℕ) : IsJonesBasicConstruction (sA t) (sA (t + 1)) (sA (t + 2)) (sE t)
  (sEj t) ∧ sE (t + 1) (sEj t) = ((6⁻¹ : ℝ) : ℂ) • 1 ∧ (∀ x ∈ sA (t + 1), sTr (x * sEj t) = ((6⁻¹ :
  ℝ) : ℂ) * sTr x) ∧ IsRightPimsnerPopaBasis (sA (t + 1)) (sEj t) (sLam t) := by
  have hE1 := sE_isCondExp_and_tr (t + 1)
  have hfin : sEj t ∈ sA (t + 2) → star (sEj t) = sEj t → sEj t * sEj t = sEj t → (∀ a ∈ sA t, sEj t
    * a = a * sEj t) → (∀ x ∈ sA (t + 1), sEj t * x * sEj t = sE t x * sEj t) → sE (t + 1) (sEj t) =
    ((6⁻¹ : ℝ) : ℂ) • 1 → IsRightPimsnerPopaBasis (sA (t + 1)) (sEj t) (sLam t) → (∀ z ∈ sA (t + 2),
    ((6 : ℂ) • sE (t + 1) (z * sEj t)) * sEj t = z * sEj t) → IsJonesBasicConstruction (sA t) (sA (t
    + 1)) (sA (t + 2)) (sE t) (sEj t) ∧ sE (t + 1) (sEj t) = ((6⁻¹ : ℝ) : ℂ) • 1 ∧ (∀ x ∈ sA (t +
    1), sTr (x * sEj t) = ((6⁻¹ : ℝ) : ℂ) * sTr x) ∧ IsRightPimsnerPopaBasis (sA (t + 1)) (sEj t)
    (sLam t) := fun heM hst hid hcm hcv hEe hbs hpl => by
      have hmk : ∀ x ∈ sA (t + 1), sTr (x * sEj t) = ((6⁻¹ : ℝ) : ℂ) * sTr x := fun x hx => by
        rw [← hE1.2 _ ((sA (t + 2)).mul_mem (sA_step_mono (t + 1) hx) heM),
          condExp_mul_left hE1.1 hx heM, hEe, mul_smul_comm, mul_one, sTr_smul]
      exact ⟨⟨(sE_isCondExp_and_tr t).1, sA_step_mono (t + 1), heM, hst, hid, hcm, hcv, fun a ha h0
        => (sGNS.2 t).2.2.2.2.1 a ha ((mul_eq_zero.mp (by
          have := hmk _ (sA_step_mono t ((sA t).mul_mem (vna_star ha) ha))
          rwa [mul_assoc, h0, mul_zero, show sTr 0 = 0 by simp [sTr],
            eq_comm] at this)).resolve_left
            (by push_cast; norm_num)),
        basicConstruction_gen_of_pull (sA_step_mono (t + 1)) heM hbs fun z hz =>
          ⟨_, (sA (t + 1)).smul_mem (hE1.1.2.1 _ ((sA (t + 2)).mul_mem hz heM)) _, hpl z hz⟩⟩,
        hEe, hmk, hbs⟩
  set n := t / 2; by_cases ht : t % 2 = 0
  · have htn : t = 2 * n := by omega
    have hej : sEj t = ((6⁻¹ : ℝ) : ℂ) • ∑ p, ∑ q, sMQ n p q := by simp [sEj, if_pos ht, n]
    have heM : sEj t ∈ sA (t + 2) := by
      rw [hej, show t + 2 = 2 * (n + 1) by omega]
      refine (sA _).smul_mem (sA_even_mem.mpr
        ⟨fun r hr => by simp [sum_mul, mul_sum, sMQ_comm_sRightSet _ _ _ r hr], fun g => ?_,
          fun j hj a b => by simp [sum_mul, mul_sum, sMQ_comm_ne (by omega : n ≠ j)]⟩) _
      symm; simp only [mul_sum, sum_mul, sUgPre_conj_MQ g (by omega : n < n + 1)]
      exact Fintype.sum_equiv (actGPerm g) (fun p => ∑ q, sMQ n (actG g p) (actG g q) * sUg g (n
        + 1)) (fun p => ∑ q, sMQ n p q * sUg g (n + 1)) fun p => Equiv.sum_comp (actGPerm g) (fun
          q =>
          sMQ n (actG g p) q *
        sUg g (n + 1))
    have hcv : ∀ x ∈ sA (t + 1), sEj t * x * sEj t = sE t x * sEj t := fun x hx => by
      have hcq := (sA_odd_mem.mp (by rwa [← htn] : x ∈ sA (2 * n + 1))).2.2.1
      have hse : sE t x = ((6⁻¹ : ℝ) : ℂ) • ∑ a, ∑ b, sMQ n b a * x * sMQ n a b := by
        dsimp only [sE]; rw [if_pos ht]; simp only [sMQ_star]; rfl
      rw [hse, hej]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      exact congr_arg _ (sMQ_avg_mul_all n x hcq)
    have hEe : sE (t + 1) (sEj t) = ((6⁻¹ : ℝ) : ℂ) • 1 := by
      simp only [sE, if_neg (by omega : (t + 1) % 2 ≠ 0), show (t + 1) / 2 = n by omega, hej,
        sMQ_star, mul_smul_comm, smul_mul_assoc, ← smul_sum]; apply congr_arg
      refine (usm fun q => ?_).trans (sMQ_id n)
      simp [mul_sum, sum_mul, sMQ_mul]
    have hbs : IsRightPimsnerPopaBasis (sA (t + 1)) (sEj t) (sLam t) := by
      refine ⟨fun i => ?_, ?_⟩
      · simp only [sLam, if_pos ht]; rw [show t + 1 = 2 * n + 1 by omega]; set u := eQ6.symm i
        refine (sA _).smul_mem (sA_odd_mem.mpr ⟨fun r hr => ?_, fun g => ?_, fun q => ?_,
          fun j hj a b => ?_⟩) _
        · simp only [sum_mul, mul_sum]; exact usm fun h => by
            rw [mul_assoc, sMQ_comm_sRightSet _ _ _ r hr, ← mul_assoc, sMG_comm_sRightSet _ _ r hr,
              mul_assoc]
        · symm; simp only [mul_sum, sum_mul]
          refine (usm fun h => ?_).trans (Equiv.sum_comp (mulLeft g) (fun h => sMG h h
            * sMQ n (actG h u) (actG h u) * sUg g (n + 1)))
          rw [← mul_assoc, sUgPre_conj_MG, mul_assoc _ (sUg ..),
            sUgPre_conj_MQ g (by omega), ← actG_mul, mul_assoc]; rfl
        · simp only [sum_mul, mul_sum]; refine usm fun h => ?_
          rw [mul_assoc, sMQ_mul, ← mul_assoc, ← sMG_comm_MQ n, mul_assoc, sMQ_mul]
          by_cases e : actG h u = q
          · subst e; simp only [↓reduceIte]; rfl
          · simp only [if_neg e, if_neg (Ne.symm e), mul_zero]
        · simp only [sum_mul, mul_sum]; exact usm fun h => by
            rw [mul_assoc, sMQ_comm_ne (by omega), ← mul_assoc, sMG_comm_MQ j, mul_assoc]
      · have hs6 : (sqrt 6 : ℂ) * (((6⁻¹ : ℝ) : ℂ) * (sqrt 6 : ℂ)) = 1 := by
          rw [mul_left_comm, ← ofReal_mul, mul_self_sqrt (by norm_num)]; push_cast; norm_num
        have ht1 : ∀ i, star (sLam t i) * sEj t * sLam t i = ∑ g, sMG g g * sMQ n (actG g (eQ6.symm
          i)) (actG g (eQ6.symm i)) := fun i => by
          set u := eQ6.symm i
          have h1 : ∀ (g₁ g₂ : A4) (p q : Q6), sMG g₁ g₁ * sMQ n (actG g₁ u) (actG g₁ u) * sMQ n p q
            * (sMG g₂ g₂ * sMQ n (actG g₂ u) (actG g₂ u)) = if p = actG g₂ u ∧ q = actG g₂ u ∧ g₁ =
            g₂ then sMG g₂ g₂ * sMQ n (actG g₂ u) (actG g₂ u) else 0 := fun g₁ g₂ p q => by
            rw [mul_assoc (sMG g₁ g₁), sMQ_mul]; by_cases hp : actG g₁ u = p; swap
            · rw [if_neg hp, mul_zero, zero_mul, if_neg (by rintro ⟨rfl, _, rfl⟩; exact hp rfl)]
            subst hp; rw [if_pos rfl, ← mul_assoc, mul_assoc (sMG g₁ g₁), ← sMG_comm_MQ n,
              ← mul_assoc, sMG_mul]
            by_cases hg : g₁ = g₂
            · subst hg; rw [if_pos rfl, mul_assoc, sMQ_mul]
              by_cases hq : q = actG g₁ u <;> simp [hq]
            · simp [hg]
          simp only [sLam, if_pos ht, hej, n, star_smul, star_sum, star_mul, sMG_star, sMQ_star,
            star_def, conj_ofReal, smul_mul_assoc, mul_smul_comm, ← sMG_comm_MQ n]
          rw [smul_smul, smul_smul, mul_assoc, hs6, one_smul, mul_sum]
          refine usm fun g₂ => ?_
          simp only [sum_mul, mul_sum]; refine (usm fun p => usm fun q =>
            usm fun g₁ => h1 g₁ g₂ p q).trans ?_
          rw [usum_single (actG g₂ u) (fun p hp => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
            if_neg fun e => hp e.1), usum_single (actG g₂ u) (fun q hq => sum_eq_zero
            fun _ _ => if_neg fun e => hq e.2.1), usum_single g₂ (fun g₁ h => if_neg
            fun e => h e.2.2), if_pos ⟨rfl, rfl, rfl⟩]
        simp_rw [ht1]; rw [sum_comm, ← sMG_id]; refine usm fun g => ?_
        rw [← mul_sum, eQ6.symm.sum_comp fun u => sMQ n (actG g u) (actG g u), Fintype.sum_equiv
          (actGPerm g) (fun q => sMQ n (actG g q) (actG g q)) (fun q => sMQ n q q) fun _ => rfl,
          sMQ_id, mul_one]
    refine hfin heM (by
        rw [hej]; simp only [star_smul, star_sum, sMQ_star, star_def, conj_ofReal]
        exact congr_arg _ sum_comm) (by
        have hss : (∑ p : Q6, ∑ q : Q6, sMQ n p q) * ∑ p, ∑ q, sMQ n p q = (6 : ℂ) • ∑ p, ∑ q, sMQ n
          p q := by
          have hrow : ∀ p q : Q6, (∑ b : Q6, sMQ n p b) * sMQ n q q = sMQ n p q := fun p q => by
            rw [sum_mul, usum_single q (fun b h => by rw [sMQ_mul, if_neg h]), sMQ_mul, if_pos rfl]
          have h1 : ∀ p : Q6, (∑ b : Q6, sMQ n p b) * (∑ c : Q6, ∑ d : Q6, sMQ n c d) = (6 : ℂ) • ∑
            d : Q6, sMQ n p d := fun p => by
            rw [mul_sum]; trans ∑ _c : Q6, ∑ d : Q6, sMQ n p d
            · refine usm fun c => ?_; rw [mul_sum]; refine usm fun d => ?_
              rw [show sMQ n c d = sMQ n c c * sMQ n c d by rw [sMQ_mul, if_pos rfl],
                ← mul_assoc, hrow p c, sMQ_mul, if_pos rfl]
            · rw [sum_const, card_univ, show Fintype.card Q6 = 6 from rfl,
                ← Nat.cast_smul_eq_nsmul ℂ]; norm_num
          rw [sum_mul, smul_sum]; exact usm fun p => h1 p
        rw [hej, smul_mul_assoc, mul_smul_comm, hss, smul_smul, smul_smul]
        congr 1; push_cast; norm_num)
      (fun a ha => by
        have ha' := ((sA_even_mem (n := n)).mp (htn ▸ ha)).2.2 n le_rfl
        rw [hej, mul_smul_comm, smul_mul_assoc]; apply congr_arg
        simp only [mul_sum, sum_mul]; exact usm fun p => usm fun q =>
          (ha' p q).symm) hcv hEe hbs fun z _ => ?_
    have hp := sStep_pull_even n z; rw [← htn] at hp
    dsimp only [sE]; rw [if_neg (by omega : (t + 1) % 2 ≠ 0), show (t + 1) / 2 = n by omega]
    simp only [sMQ_star]; exact hp
  · have hne : n ≠ n + 1 := by omega
    have hej : sEj t = ∑ q, sMQ n q q * sMQ (n + 1) q q := by simp [sEj, if_neg ht, n]
    have heM : sEj t ∈ sA (t + 2) := by
      rw [hej, show t + 2 = 2 * (n + 1) + 1 by omega]
      refine sA_odd_mem.mpr ⟨fun r hr => ?_, fun g => ?_, fun a => ?_, fun j hj a b => ?_⟩
      · simp only [sum_mul, mul_sum]; exact usm fun q => by
          rw [mul_assoc, sMQ_comm_sRightSet _ _ _ r hr, ← mul_assoc, sMQ_comm_sRightSet _ _ _ r hr,
            mul_assoc]
      · symm; simp only [mul_sum, sum_mul]
        refine (usm fun q => ?_).trans (Equiv.sum_comp (actGPerm g) (fun q => sMQ n q
          q * sMQ (n + 1) q q * sUg g (n + 2)))
        rw [← mul_assoc, sUgPre_conj_MQ g (by omega), mul_assoc _ (sUg ..),
          sUgPre_conj_MQ g (by omega), mul_assoc]; rfl
      · simp only [sum_mul, mul_sum]; refine usm fun q => ?_
        rw [mul_assoc, sMQ_mul, ← mul_assoc, ← sMQ_comm_ne hne, mul_assoc, sMQ_mul]
        by_cases h : q = a
        · subst h; simp only [↓reduceIte]
        · simp only [if_neg h, if_neg (Ne.symm h), mul_zero]
      · simp only [sum_mul, mul_sum]; exact usm fun q => by
          rw [mul_assoc, sMQ_comm_ne (by omega), ← mul_assoc, sMQ_comm_ne (by omega), mul_assoc]
    have hpm : ∀ p q, sMQ n q q * sMQ (n + 1) q q * (sMQ n p p * sMQ (n + 1) p p) = if p = q then
      sMQ n q q * sMQ (n + 1) q q else 0 := fun p q => by
      rw [← mul_assoc, mul_assoc (sMQ n q q), sMQ_comm_ne hne.symm, ← mul_assoc, sMQ_mul,
        mul_assoc, sMQ_mul]; by_cases h : p = q <;> simp [h, eq_comm]
    have hcv : ∀ x ∈ sA (t + 1), sEj t * x * sEj t = sE t x * sEj t := fun x hx => by
      have hx1 := (sA_even_mem.mp (by rwa [show 2 * (n + 1) = t + 1 by omega] : x ∈ sA (2 * (n +
          1)))).2.2
        (n + 1) le_rfl
      have h1 : ∀ p q, sMQ n p p * sMQ (n + 1) p p * x * (sMQ n q q * sMQ (n + 1) q q) = if p = q
        then sMQ n q q * x * sMQ n q q * sMQ (n + 1) q q else 0 := fun p q => by
        rw [mul_assoc (sMQ n p p), ← hx1 p p]; simp only [mul_assoc]
        rw [← mul_assoc (sMQ (n + 1) p p), sMQ_comm_ne hne.symm, mul_assoc (sMQ n q q), sMQ_mul]
        by_cases h : p = q
        · subst h; simp only [↓reduceIte]
        · simp only [if_neg h, mul_zero]
      have h2 : ∀ p q, sMQ n p p * x * sMQ n p p * (sMQ n q q * sMQ (n + 1) q q) = if p = q then sMQ
        n q q * x * sMQ n q q * sMQ (n + 1) q q else 0 := fun p q => by
        rw [← mul_assoc, mul_assoc (sMQ n p p * x), sMQ_mul]; by_cases h : p = q <;> simp [h,
          mul_assoc]
      simp only [sE, if_neg ht, hej, n, sMQ_star, sum_mul, mul_sum, h1, h2]
    have hEe : sE (t + 1) (sEj t) = ((6⁻¹ : ℝ) : ℂ) • 1 := by
      dsimp only [sE]; rw [if_pos (by omega : (t + 1) % 2 = 0), show (t + 1) / 2 = n + 1 by omega,
        hej]; apply congr_arg
      have h1 : ∀ a b q, sMQ (n + 1) b a * (sMQ n q q * sMQ (n + 1) q q) * sMQ (n + 1) a b = if a =
        q then sMQ n a a * sMQ (n + 1) b b else 0 := fun a b q => by
        rw [← mul_assoc, sMQ_comm_ne hne.symm, mul_assoc, sMQ_mul, mul_assoc]; by_cases h : a = q
        · subst h; simp only [↓reduceIte, sMQ_mul]
        · rw [if_neg (Ne.symm h), if_neg h, mul_zero, mul_zero]
      simp only [sMQ_star, mul_sum, sum_mul, h1, sum_ite_eq, mem_univ, ↓reduceIte]
      simp_rw [← mul_sum, sMQ_id, mul_one]; exact sMQ_id n
    refine hfin heM (by rw [hej]; simp [star_sum, star_mul, sMQ_star, sMQ_comm_ne hne.symm]) (by
      simp only [hej, sum_mul, mul_sum, hpm, sum_ite_eq, mem_univ, ↓reduceIte]) (fun a ha => by
        have hm := ((sA_odd_mem (n := n)).mp
          (by rwa [show 2 * n + 1 = t by omega] : a ∈ sA (2 * n + 1))).2.2
        simp only [hej, sum_mul, mul_sum]; exact sum_congr rfl fun q _ => by
          rw [mul_assoc, (hm.2 (n + 1) le_rfl q q).symm, ← mul_assoc, (hm.1 q).symm, mul_assoc])
      hcv hEe (sLam_odd_basis t ht) fun z hz => ?_
    have hzd := ((sA_odd_mem (n := n + 1)).mp
      (by rwa [show 2 * (n + 1) + 1 = t + 2 by omega] : z ∈ sA (2 * (n + 1) + 1))).2.2.1
    have h1 : ∀ r s a b, sMQ (n + 1) s r * (z * (sMQ n a a * sMQ (n + 1) a a)) * sMQ (n + 1) r s *
      (sMQ n b b * sMQ (n + 1) b b) = if a = b ∧ r = b ∧ s = b then z * (sMQ n b b * sMQ (n + 1) b
      b) else 0 := fun r s a b => by
      have htail : sMQ n a a * sMQ (n + 1) a a * sMQ (n + 1) r s * (sMQ n b b * sMQ (n + 1) b b) =
        if a = b ∧ r = b ∧ s = b then sMQ n b b * sMQ (n + 1) r b else 0 := by
        rw [mul_assoc (sMQ n a a), sMQ_mul]; by_cases har : a = r; swap
        · rw [if_neg har, mul_zero, zero_mul, if_neg (by rintro ⟨rfl, rfl, _⟩; exact har rfl)]
        subst har; rw [if_pos rfl, ← mul_assoc, mul_assoc (sMQ n a a), sMQ_comm_ne hne.symm,
          ← mul_assoc, sMQ_mul]
        by_cases hab : a = b; swap
        · rw [if_neg hab, zero_mul, zero_mul, if_neg fun e => hab e.1]
        subst hab; rw [if_pos rfl, mul_assoc, sMQ_mul]; by_cases hsb : s = a
        · subst hsb; rw [if_pos rfl, if_pos ⟨rfl, rfl, rfl⟩]
        · rw [if_neg hsb, mul_zero, if_neg fun e => hsb e.2.2]
      simp only [mul_assoc] at htail ⊢; rw [htail]; by_cases h : a = b ∧ r = b ∧ s = b
      · rcases h with ⟨hab, hrb, hsb⟩; subst hsb; subst hrb; subst hab
        rw [if_pos ⟨rfl, rfl, rfl⟩, if_pos ⟨rfl, rfl, rfl⟩, ← mul_assoc (sMQ (n + 1) a a) z,
          ← hzd a, mul_assoc z, ← mul_assoc (sMQ (n + 1) a a) (sMQ n a a), sMQ_comm_ne hne.symm,
          mul_assoc (sMQ n a a), sMQ_mul, if_pos rfl]
      · rw [if_neg h, if_neg h, mul_zero, mul_zero]
    dsimp only [sE]; rw [if_pos (by omega : (t + 1) % 2 = 0), show (t + 1) / 2 = n + 1 by omega,
      hej, smul_smul,
      show (6 : ℂ) * ((6⁻¹ : ℝ) : ℂ) = 1 by push_cast; norm_num, one_smul]
    rw [mul_sum]; conv_rhs => rw [mul_sum]
    refine usm fun b => ?_
    simp only [sMQ_star, sum_mul, mul_sum]; simp_rw [h1]
    rw [usum_single b (fun r hr => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg fun e =>
      hr e.2.1), usum_single b (fun s hs => sum_eq_zero fun _ _ => if_neg fun e => hs
      e.2.2), usum_single b (fun a ha => if_neg fun e => ha e.1), if_pos
      ⟨rfl, rfl, rfl⟩]
private noncomputable def sSymL (w : SGamma) : SOp := ∑ g : A4, sL0 (orbAct g w)
private noncomputable def sSymMG (a b : A4) : SOp :=
  ∑ h : A4, sL0 (orbGen 0 h) * sMG (h * a) (h * b)
private noncomputable def sSymMQ (j : ℕ) (p q : Q6) : SOp :=
  ∑ h : A4, sL0 (orbGen 0 h) * sMQ j (actG h p) (actG h q)
private lemma sSymL_mem (w : SGamma) : sSymL w ∈ sA 0 := (sA_even_mem (n := 0)).mpr ⟨fun r hr => by
      simp only [sSymL, sum_mul, mul_sum, sL0_comm_sRightSet _ r hr],
    fun g => by
      symm; simp only [sSymL, mul_sum, sum_mul, sUgPre_conj_L0, ← orbAct_mul]
      exact Equiv.sum_comp (mulLeft g) (fun h => sL0 (orbAct h w) * sUg g 0),
    fun _ _ _ _ => by simp only [sSymL, sum_mul, mul_sum, sL0, sMQ, sPermW_comm_Q]⟩
private lemma sSymMG_mem (a b : A4) : sSymMG a b ∈ sA 0 :=
  (sA_even_mem (n := 0)).mpr ⟨fun r hr => by
      simp only [sSymMG, sum_mul, mul_sum]; refine usm fun h => ?_
      rw [mul_assoc, sMG_comm_sRightSet _ _ r hr, ← mul_assoc, sL0_comm_sRightSet _ r hr,
        mul_assoc],
    fun g => by
      symm; simp only [sSymMG, mul_sum, sum_mul]
      trans ∑ h : A4, sL0 (orbGen 0 (g * h)) * sMG (g * h * a) (g * h * b) * sUg g 0
      · refine usm fun h => ?_
        rw [← mul_assoc, sUgPre_conj_L0, orbAct_orbGen, mul_assoc _ (sUg ..),
          sUgPre_conj_MG, ← mul_assoc g h a, ← mul_assoc g h b, ← mul_assoc]
      · exact Equiv.sum_comp (mulLeft g) (fun h => sL0 (orbGen 0 h) * sMG (h * a) (h * b) * sUg g
        0),
    fun _ _ _ _ => by
      simp only [sSymMG, sum_mul, mul_sum]; refine usm fun _ => ?_
      rw [mul_assoc, sMG, sMQ, sFibG_comm_Q, ← mul_assoc, sL0, sPermW_comm_Q, mul_assoc]⟩
private lemma sSymMQ_mem (j : ℕ) (p q : Q6) : sSymMQ j p q ∈ sA (2 * (j + 1)) :=
  (sA_even_mem (n := j + 1)).mpr ⟨fun r hr => by
      simp only [sSymMQ, sum_mul, mul_sum]; refine usm fun h => ?_
      rw [mul_assoc, sMQ_comm_sRightSet _ _ _ r hr, ← mul_assoc, sL0_comm_sRightSet _ r hr,
        mul_assoc],
    fun g => by
      symm; simp only [sSymMQ, mul_sum, sum_mul]
      trans ∑ h : A4, sL0 (orbGen 0 (g * h)) * sMQ j (actG (g * h) p) (actG (g * h) q) * sUg g (j
        + 1)
      · refine usm fun h => ?_
        rw [← mul_assoc, sUgPre_conj_L0, orbAct_orbGen, mul_assoc _ (sUg ..),
          sUgPre_conj_MQ g (j.lt_succ_self), ← actG_mul, ← actG_mul, mul_assoc]
      · exact Fintype.sum_equiv (mulLeft g) _ _ fun _ => rfl,
    fun m hm p' q' => by
      simp only [sSymMQ, sum_mul, mul_sum]; refine usm fun h => ?_
      rw [mul_assoc, sMQ_comm_ne (by omega), ← mul_assoc, show sL0 (orbGen 0 h) * sMQ m p' q' = sMQ
        m p' q' * sL0 (orbGen 0 h) from sPermW_comm_Q .., mul_assoc]⟩
private lemma sVanish_w_b {T : SOp} (hTR : T ∈ sMInf) (hT0 : T ∈ (sA 0).commutant) : (∀ (w : SGamma)
  (b : MBas 12) (p : ℕ →₀ MBas 6), w ≠ 1 → (T sOmega) (w, b, p) = 0) ∧ (∀ (b : MBas 12) (p : ℕ →₀
  MBas 6), b ≠ 0 → (T sOmega) (1, b, p) = 0) := by
  have hw_z : ∀ (w : SGamma) (b : MBas 12) (p : ℕ →₀ MBas 6), w ≠ 1 → (T sOmega) (w, b, p) = 0 :=
    fun w b p hw => by
    let f : SGamma → ℂ := fun x => (T sOmega) (x, b, p)
    have hsm : Summable fun x : SGamma => ‖f x‖ ^ 2 :=
      (l2_summable_sq (T sOmega)).comp_injective fun _ _ h => (Prod.mk.inj h).1
    obtain ⟨N0, hi1, hi2⟩ := orb_fresh_inj hw; let Idx23 := A4 ⊕ { g : A4 // g ≠ 1 }
    let z : Idx23 → ℕ → SGamma
      | Sum.inl g, k => (orbGen (N0 + k) g)⁻¹ * (w * orbGen (N0 + k) 1)
      | Sum.inr g, k => w * orbGen (N0 + k) 1 * (orbGen (N0 + k) g.1)⁻¹
    let e23 : Fin (Fintype.card Idx23) ≃ Idx23 := (Fintype.equivFin Idx23).symm
    refine sq_summable_zero_of_inj_sum hsm (fun i k => z (e23 i) k) (fun i => by
      rcases e23 i with g | ⟨g, hg⟩
      · simpa only [z, mul_assoc] using hi1 g 1
      · exact hi2 1 g hg.symm) fun k => ?_
    have hR : sSymL (orbGen (N0 + k) 1) sOmega = ∑ g : A4, sR0 (orbGen (N0 + k) g)⁻¹ sOmega := by
      simp [sSymL, sL0, sR0, sOmega, permOp_l2e, orbAct_orbGen]
    have h2 : sSymL (orbGen (N0 + k) 1) (T sOmega) = ∑ g : A4, sR0 (orbGen (N0 + k) g)⁻¹ (T sOmega)
      := by
      change (sSymL (orbGen (N0 + k) 1) * T) sOmega = _
      rw [← (mem_commutant_iff.mp hT0) _ (sSymL_mem (orbGen (N0 + k) 1)), cmul, hR,
        map_sum]
      exact usm fun g =>
        (congr_arg (· sOmega) (hTR _ (Or.inl ⟨(orbGen (N0 + k) g)⁻¹, rfl⟩))).symm
    have hc := congr_arg (fun ξ : L2 SIdx => ξ (w * orbGen (N0 + k) 1, b, p)) h2
    simp only [sSymL, sum_apply, l2_sum, sL0, sR0, permOp_coeff, one_mul,
      orbAct_orbGen, mul_one, inv_inv] at hc
    change (∑ g : A4, f (z (Sum.inl g) k)) =
      ∑ g : A4, f (w * orbGen (N0 + k) 1 * (orbGen (N0 + k) g)⁻¹) at hc
    conv_rhs at hc => rw [← add_sum_erase _ _ (mem_univ (1 : A4))]
    rw [mul_inv_cancel_right] at hc
    have hfw : f w = (∑ g : A4, f (z (Sum.inl g) k)) - ∑ g : { g : A4 // g ≠ 1 }, f (z (Sum.inr g)
      k) := by
      have her : (∑ g ∈ (univ : Finset A4).erase 1, f (w * orbGen (N0 + k) 1 * (orbGen (N0 + k)
        g)⁻¹)) = ∑ g : { g : A4 // g ≠ 1 }, f (z (Sum.inr g) k) := by
        exact (sum_subtype (p := fun g : A4 => g ≠ 1) (univ.erase 1)
          (fun _ => by simp) (fun g => f (w * orbGen (N0 + k) 1 * (orbGen (N0 + k) g)⁻¹))).symm
      rw [← her]; linear_combination -hc
    rw [e23.sum_comp (fun i => ‖f (z i k)‖), sum_sum_type, hfw]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
  refine ⟨hw_z, fun b p hb => mat_comm_zero (by omega) (fun s => (T sOmega) (1, s, p))
    (fun u v r => ?_) b hb⟩
  set a := eA4.symm u; set a' := eA4.symm v
  have h1 := (congr_arg (· sOmega) ((mem_commutant_iff.mp hT0) _ (sSymMG_mem a a'))).symm
  have hLR : sSymMG a a' sOmega = ∑ h : A4, sR0 (orbGen 0 h)⁻¹ (sRG (h * a) (h * a') sOmega) := by
    simp only [sSymMG, sum_apply]; refine usm fun h => ?_
    simp [sOmega, sMG, sRG, sSplitG_l2e, matLM_RM_zero, map_sum, map_smul, sL0, sR0, permOp_l2e]
  have hTact : T (sSymMG a a' sOmega) = ∑ h : A4, sR0 (orbGen 0 h)⁻¹ (sRG (h * a) (h * a') (T
    sOmega)) := by
    rw [hLR, map_sum]; refine usm fun h => ?_
    change (T * (sR0 (orbGen 0 h)⁻¹ * sRG (h * a) (h * a'))) sOmega = _
    rw [← mul_assoc, ← hTR _ (Or.inl ⟨_, rfl⟩), mul_assoc, ← hTR _ (Or.inr (Or.inl ⟨_, _, rfl⟩))]
    rfl
  change sSymMG a a' (T sOmega) = T (sSymMG a a' sOmega) at h1; rw [hTact] at h1
  have hc := congr_arg (fun ξ : L2 SIdx => ξ (orbGen 0 1, r, p)) h1
  simp only [sSymMG, sum_apply, l2_sum] at hc
  have hLc : ∀ h : A4, ((sL0 (orbGen 0 h) * sMG (h * a) (h * a')) (T sOmega)) (orbGen 0 1, r, p) =
    (sMG (h * a) (h * a') (T sOmega))
        ((orbGen 0 h)⁻¹ * orbGen 0 1, r, p) := fun _ => by simp [sL0, permOp_coeff]
  have hRc : ∀ h : A4, (sR0 (orbGen 0 h)⁻¹ (sRG (h * a) (h * a') (T sOmega))) (orbGen 0 1, r, p) =
    (sRG (h * a) (h * a') (T sOmega))
        (orbGen 0 1 * (orbGen 0 h)⁻¹, r, p) := fun _ => by simp [sR0, permOp_coeff]
  simp_rw [hLc, hRc] at hc; rw [sum_eq_single (1 : A4), sum_eq_single (1 : A4)] at hc
  · rw [inv_mul_cancel, mul_inv_cancel, one_mul, one_mul, sMG, sRG, fiberOp_coeff, fiberOp_coeff,
      show eA4 a = u from eA4.apply_symm_apply u, show eA4 a' = v from eA4.apply_symm_apply v] at hc
    simpa only [sSplitG, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] using hc
  · intro h _ hh; simp only [sRG, fiberOp_coeff, sSplitG, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (hw_z _ _ _ fun he =>
      hh (Prod.mk.inj (orbGen_inj (mul_inv_eq_one.mp he))).2.symm)
  · intro hh; exact False.elim (hh (mem_univ 1))
  · intro h _ hh; simp only [sMG, fiberOp_coeff, sSplitG, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (hw_z _ _ _ fun he =>
      hh (Prod.mk.inj (orbGen_inj (inv_mul_eq_one.mp he))).2)
  · intro hh; exact False.elim (hh (mem_univ 1))
private lemma sSplitQ_upd (j : ℕ) (w : SGamma) (b : MBas 12) (p : ℕ →₀ MBas 6) (r s : MBas 6) :
  (sSplitQ j).symm ((sSplitQ j (w, b, update p j r)).1, s) = (w, b, update p j s) := Prod.ext rfl
  (Prod.ext rfl (Finsupp.ext fun m => by by_cases h : m = j <;> simp [sSplitQ, finsuppSplitAt, h]))
private lemma sVanish_slot_comm {T : SOp} (hTR : T ∈ sMInf) (j : ℕ) (hM : ∀ a b : Q6, T * sMQ j a b
  = sMQ j a b * T) (w : SGamma) (b : MBas 12) (p : ℕ →₀ MBas 6) (hpj : p j ≠ 0) : (T sOmega) (w, b,
  p) = 0 := by
  have hup : update p j (p j) = p := Finsupp.ext fun m => by by_cases h : m = j <;> simp [h]
  rw [← hup]; refine mat_comm_zero (by omega) (fun s => (T sOmega) (w, b, update p j s))
    (fun u v r => ?_) (p j) hpj
  have h1 : sMQ j (eQ6.symm u) (eQ6.symm v) (T sOmega) = sRQ j (eQ6.symm u) (eQ6.symm v) (T sOmega)
    := by
    change (sMQ j _ _ * T) sOmega = _; rw [← hM _ _, cmul,
      show sMQ j (eQ6.symm u) (eQ6.symm v) sOmega = sRQ j (eQ6.symm u) (eQ6.symm v) sOmega by
        simp [sOmega, sMQ, sRQ, sSplitQ_l2e, matLM_RM_zero],
      ← cmul, ← hTR _ (Or.inr (Or.inr ⟨j, _, _, rfl⟩))]; rfl
  have hc := congr_arg (fun ξ : L2 SIdx => ξ (w, b, update p j r)) h1
  simpa only [sMQ, sRQ, fiberOp_coeff, sSplitQ_upd, Equiv.apply_symm_apply,
    show (sSplitQ j (w, b, update p j r)).2 = r by simp [sSplitQ, finsuppSplitAt]] using hc
private lemma sVanish_slot_sym {T : SOp} (hTR : T ∈ sMInf) (hT0 : T ∈ (sA 0).commutant) (j : ℕ) (hTj
  : T ∈ (sA (2 * (j + 1))).commutant) (p : ℕ →₀ MBas 6) (hpj : p j ≠ 0) : (T sOmega) (1, 0, p) = 0
  := by
  have hw_z := (sVanish_w_b hTR hT0).1
  have hup : update p j (p j) = p := Finsupp.ext fun m => by by_cases h : m = j <;> simp [h]
  rw [← hup]; refine mat_comm_zero (by omega) (fun s => (T sOmega) (1, 0, update p j s))
    (fun u v r => ?_) (p j) hpj
  set q₁ := eQ6.symm u; set q₂ := eQ6.symm v
  have h1 := (congr_arg (· sOmega) ((mem_commutant_iff.mp hTj) _ (sSymMQ_mem j q₁ q₂))).symm
  have hTact : T (sSymMQ j q₁ q₂ sOmega) = ∑ h : A4, sR0 (orbGen 0 h)⁻¹ (sRQ j (actG h q₁) (actG h
    q₂) (T sOmega)) := by
    have hLR : sSymMQ j q₁ q₂ sOmega = ∑ h : A4, sR0 (orbGen 0 h)⁻¹ (sRQ j (actG h q₁) (actG h q₂)
      sOmega) := by
      simp only [sSymMQ, sum_apply]; refine usm fun h => ?_
      simp [sOmega, sMQ, sRQ, sSplitQ_l2e, matLM_RM_zero, map_sum, map_smul, sL0, sR0, permOp_l2e]
    rw [hLR, map_sum]; refine usm fun h => ?_
    change (T * (sR0 (orbGen 0 h)⁻¹ * sRQ j (actG h q₁) (actG h q₂))) sOmega = _
    rw [← mul_assoc, ← hTR _ (Or.inl ⟨_, rfl⟩), mul_assoc, ← hTR _ (Or.inr (Or.inr ⟨j, _, _, rfl⟩))]
    rfl
  change sSymMQ j q₁ q₂ (T sOmega) = T (sSymMQ j q₁ q₂ sOmega) at h1; rw [hTact] at h1
  have hc := congr_arg (fun ξ : L2 SIdx => ξ (orbGen 0 1, 0, update p j r)) h1
  simp only [sSymMQ, sum_apply, l2_sum] at hc
  have hLc : ∀ h : A4, ((sL0 (orbGen 0 h) * sMQ j (actG h q₁) (actG h q₂)) (T sOmega)) (orbGen 0 1,
    0, update p j r) = (sMQ j (actG h q₁) (actG h q₂) (T sOmega)) ((orbGen 0 h)⁻¹ * orbGen 0 1, 0,
    update p j r) := fun _ => by
    simp [sL0, permOp_coeff]
  have hRc : ∀ h : A4, (sR0 (orbGen 0 h)⁻¹ (sRQ j (actG h q₁) (actG h q₂) (T sOmega))) (orbGen 0 1,
    0, update p j r) = (sRQ j (actG h q₁) (actG h q₂) (T sOmega)) (orbGen 0 1 * (orbGen 0 h)⁻¹, 0,
    update p j r) := fun _ => by
    simp [sR0, permOp_coeff]
  simp_rw [hLc, hRc] at hc
  have hne_g : ∀ h : A4, h ≠ 1 → (orbGen 0 h)⁻¹ * orbGen 0 1 ≠ 1 ∧ orbGen 0 1 * (orbGen 0 h)⁻¹ ≠ 1
    := fun h hh => ⟨fun he => hh (Prod.mk.inj (orbGen_inj (inv_mul_eq_one.mp he))).2, fun he => hh
    (Prod.mk.inj (orbGen_inj (mul_inv_eq_one.mp he))).2.symm⟩
  rw [sum_eq_single (1 : A4), sum_eq_single (1 : A4)] at hc
  · have hsr : (sSplitQ j (1, 0, update p j r)).2 = r := by simp [sSplitQ, finsuppSplitAt]
    rw [inv_mul_cancel, mul_inv_cancel, actG_one, actG_one, sMQ, sRQ, fiberOp_coeff,
      fiberOp_coeff, hsr, show eQ6 q₁ = u from eQ6.apply_symm_apply u,
      show eQ6 q₂ = v from eQ6.apply_symm_apply v] at hc
    simpa only [sSplitQ_upd] using hc
  · intro h _ hh; simp only [sRQ, fiberOp_coeff, sSplitQ_upd]
    exact sum_eq_zero fun s _ => mul_eq_zero_of_right _ (hw_z _ 0 _ (hne_g h hh).2)
  · intro hh; exact False.elim (hh (mem_univ 1))
  · intro h _ hh; simp only [sMQ, fiberOp_coeff, sSplitQ_upd]
    exact sum_eq_zero fun s _ => mul_eq_zero_of_right _ (hw_z _ 0 _ (hne_g h hh).1)
  · intro hh; exact False.elim (hh (mem_univ 1))
private lemma sMQ_avg_step (n n₀ : ℕ) (hnn : n₀ ≤ n) {z : SOp} (hzR : z ∈ sMInf) (hzA : z ∈ (sA (2 *
  n₀)).commutant) (hzQ : ∀ j ≥ n + 1, ∀ a b, z * sMQ j a b = sMQ j a b * z) :
    let y := ∑ p : Q6, ∑ q : Q6, sMQ n q p * z * sMQ n p q
    y ∈ sMInf ∧ y ∈ (sA (2 * n₀)).commutant ∧ (∀ j ≥ n, ∀ a b, y *
    sMQ
  j a b = sMQ j a b * y) ∧ sTr y = (6 : ℂ) * sTr z := by
  have hM : ∀ p q, sMQ n p q ∈ sMInf := fun p q r hr => (sMQ_comm_sRightSet n p q r hr).symm
  have hC : ∀ p q, sMQ n p q ∈ (sA (2 * n₀)).commutant := fun p q =>
    mem_commutant_iff.mpr fun a ha => ((sA_even_mem.mp ha).2.2 n hnn p q).symm
  refine ⟨sm_vna _ _ _ fun p _ => sm_vna _ _ _ fun q _ => sMInf.mul_mem (sMInf.mul_mem (hM
    q p) hzR) (hM p q), sm_vna _ _ _ fun p _ => sm_vna _ _ _ fun q _ => (sA (2 *
    n₀)).commutant.mul_mem ((sA (2 * n₀)).commutant.mul_mem (hC q p) hzA) (hC p q), fun j hj a b =>
    ?_, ?_⟩
  · rcases eq_or_lt_of_le hj with rfl | hlt
    · have hL : ∀ p q, sMQ n q p * z * sMQ n p q * sMQ n a b = if q = a then sMQ n a p * z * sMQ n p
        b else 0 := fun p q => by
        rw [mul_assoc, sMQ_mul]; by_cases h : q = a
        · subst h; simp only [↓reduceIte]
        · simp only [if_neg h, mul_zero]
      have hR : ∀ p q, sMQ n a b * (sMQ n q p * z * sMQ n p q) = if q = b then sMQ n a p * z * sMQ n
        p b else 0 := fun p q => by
        rw [← mul_assoc, ← mul_assoc, sMQ_mul]; by_cases h : q = b
        · subst h; simp only [↓reduceIte]
        · simp only [if_neg (Ne.symm h), if_neg h, zero_mul]
      simp only [sum_mul, mul_sum]; exact (usm fun p => by
        rw [usum_single a (fun q h => by rw [hL, if_neg h]), hL, if_pos rfl]).trans
        (usm fun p => by
          rw [usum_single b (fun q h => by rw [hR, if_neg h]), hR, if_pos rfl]).symm
    · have hne : n ≠ j := hlt.ne
      simp only [sum_mul, mul_sum]; refine usm fun p => usm fun q => by
          rw [mul_assoc, sMQ_comm_ne hne, ← mul_assoc, mul_assoc (sMQ n q p), hzQ j hlt a b,
            ← mul_assoc, sMQ_comm_ne hne]; simp only [mul_assoc]
  · simp only [sTr_sum, sTr_MQ_conj n hzR, sum_const, card_univ,
      show Fintype.card Q6 = 6 from rfl, nsmul_eq_mul]
    rw [← mul_sum, ← sTr_sum, ← mul_sum, sMQ_id, mul_one]; norm_num
private lemma sScalar_of_comm (n₀ : ℕ) {T : SOp} (hTR : T ∈ sMInf) (hA : T ∈ (sA (2 *
  n₀)).commutant) (hQ : ∀ j ≥ n₀, ∀ a b : Q6, T * sMQ j a b = sMQ j a b * T) : T = sTr T • 1 := by
  have h0 : T ∈ (sA 0).commutant := vna_le_commutant (sA_mono (Nat.zero_le _)) hA
  have hv := sVanish_w_b hTR h0
  refine eq_of_sub_eq_zero (sGNS.1 _ (sMInf.sub_mem hTR (sMInf.smul_mem sMInf.one_mem _)) ?_)
  refine l2_ext fun ⟨w, b, p⟩ => ?_
  simp only [sub_apply, smul_apply, one_apply_eq_self, l2_sub, l2_smul, l2_zero]
  by_cases h : w = 1 ∧ b = 0 ∧ p = 0
  · rcases h with ⟨rfl, rfl, rfl⟩; rw [sTr, sOmega, l2_inner_l2e, l2e_self, mul_one, sub_self]
  · have hne : (w, b, p) ≠ (1, 0, 0) := fun e => h
      ⟨(Prod.mk.inj e).1, (Prod.mk.inj (Prod.mk.inj e).2).1, (Prod.mk.inj (Prod.mk.inj e).2).2⟩
    have hz : (T sOmega) (w, b, p) = 0 := if hw : w = 1 then if hb : b = 0 then by
        subst hw; subst hb; have ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
          by_contra ha; exact h ⟨rfl, rfl, Finsupp.ext fun j => not_not.mp fun n => ha ⟨j, n⟩⟩
        exact if hl : j < n₀ then sVanish_slot_sym hTR h0 j
          (vna_le_commutant (sA_mono (by omega)) hA) p hj
        else sVanish_slot_comm hTR j (hQ j (by omega)) 1 0 p hj
      else by subst hw; exact hv.2 b p hb
      else hv.1 w b p hw
    rw [hz, sOmega, l2e_eq_zero hne, mul_zero, sub_zero]
private lemma sTr_UgPre_conj {k : ℕ} (g : A4) (z : SOp) : sTr (sUg g k * z * sUg g⁻¹ k) = sTr
  z := by
  change @inner ℂ _ _ sOmega (sUg g k (z (sUg g⁻¹ k sOmega))) = _
  rw [sUgPre_omega, ← l2_adj_l, sUgPre_star, sUgPre_omega]; rfl
private lemma sExpand_one (n₀ : ℕ) {x : SOp} (hxN : x ∈ (sA (2 * n₀)).commutant) (hxM : x ∈ sA (2 *
  (n₀ + 1))) : ∃ d : Q6 → Q6 → ℂ, (∀ g p q, d (actG g p) (actG g q) = d p q) ∧ x = ∑ p, ∑ q, d p q •
  sMQ n₀ p q := by
  refine ⟨fun p q => (6 : ℂ) * sTr (sMQ n₀ q p * x), fun g p q => ?_,
    mat_expand (sMQ n₀) (sMQ_mul n₀) (sMQ_id n₀) x _ fun p q => ?_⟩
  · dsimp only; symm; rw [← sTr_UgPre_conj g (sMQ n₀ q p * x), mul_assoc (sUg g (n₀ + 1)),
      mul_assoc (sMQ n₀ q p), (sA_even_mem.mp hxM).2.1 g⁻¹, ← mul_assoc (sMQ n₀ q p), ← mul_assoc
      (sUg g (n₀ + 1)), ← mul_assoc (sUg g (n₀ + 1)), sUgPre_conj_MQ g (Nat.lt_succ_self n₀)]
    simp only [mul_assoc, sUgPre_mul_inv, mul_one]
  · rcases sMQ_avg_step n₀ n₀ le_rfl (sMInf.mul_mem (fun r hr => (sMQ_comm_sRightSet n₀ q p r
      hr).symm) (sA_le_MInf _ hxM)) ((sA (2 * n₀)).commutant.mul_mem (mem_commutant_iff.mpr fun a ha
      => ((sA_even_mem.mp ha).2.2 n₀ le_rfl q p).symm) hxN) (fun j hj a b => by
        rw [mul_assoc, (sA_even_mem.mp hxM).2.2 j hj a b, ← mul_assoc,
          sMQ_comm_ne (by omega), mul_assoc]) with ⟨hR, hA, hQ, hT⟩
    exact (sScalar_of_comm n₀ hR hA hQ).trans (by rw [hT])
private lemma sComm_MQ_of_Aodd (n : ℕ) {x : SOp} (hxN : x ∈ (sA (2 * n + 1)).commutant) (hxR : x ∈
  sMInf) (hGx : sMG 1 1 * x = x * sMG 1 1) (hxb : ∀ u w b p, b ≠ 0 → (((x * sMQ n u u - sMQ n u u *
  x) sOmega) (w, b, p)) = 0) (u : Q6) : x * sMQ n u u = sMQ n u u * x := by
  have hl := smul_right_injective _ (ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num : (0 :
    ℝ) < 6))) (by simpa only [sLam, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left n (by
    omega : 0 < 2), Equiv.symm_apply_apply, mul_smul_comm, smul_mul_assoc] using
    mem_commutant_iff.mp hxN _ ((sStep_jones (2 * n)).2.2.2.1 (eQ6 u)))
  have hGl : ∀ y : SOp, sMG 1 1 * y = y * sMG 1 1 → sMG 1 1 * (y * ∑ g, sMG g g * sMQ n (actG g u)
    (actG g u)) = sMG 1 1 * (y * sMQ n u u) := fun y hy => by
    rw [← mul_assoc, hy, mul_sum, usum_single 1 (fun g h => by
      rw [← mul_assoc, mul_assoc y, sMG_mul, if_neg h.symm, mul_zero, zero_mul]), ← mul_assoc,
        mul_assoc y, sMG_mul, if_pos rfl,
      ← hy, actG_one, mul_assoc]
  have h1 := congr_arg (sMG 1 1 * ·) hl; rw [hGl x hGx, ← mul_assoc (sMG 1 1) _ x,
    show sMG 1 1 * ∑ g, sMG g g * sMQ n (actG g u) (actG g u) = sMG 1 1 * sMQ n u u by
      simpa using hGl 1 (by simp), mul_assoc] at h1
  have hM : sMQ n u u ∈ sMInf := fun r hr => (sMQ_comm_sRightSet n u u r hr).symm
  refine eq_of_sub_eq_zero (sGNS.1 _ (sMInf.sub_mem (sMInf.mul_mem hxR hM) (sMInf.mul_mem hM hxR))
    (by
      refine l2_ext fun ⟨w, b, p⟩ => ?_; by_cases hb : b = 0; swap; · exact hxb u w b p hb
      subst hb; have hc :=
    congr_arg (fun ξ : L2 SIdx => ξ (w, 0, p))
        (show (sMG 1 1 * (x * sMQ n u u - sMQ n u u * x)) sOmega = 0 by simp [mul_sub, h1])
      simp only [cmul, sMG, fiberOp_coeff, sSplitG, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        l2_zero] at hc
      rw [usum_single 0 (fun b hb => by rw [hxb u w b p hb, mul_zero]),
        show matLM (eA4 1) (eA4 1) 0 0 = (12⁻¹ : ℂ) by simp [matLM, matIP, matB_zero]] at hc
      exact (mul_eq_zero.mp hc).resolve_left (by norm_num)))
private lemma sMQ_b_zero (n : ℕ) (a₁ a₂ : Q6) {ξ : L2 SIdx} (hξ : ∀ w b p, b ≠ 0 → ξ (w, b, p) = 0)
  (w : SGamma) (b : MBas 12) (p : ℕ →₀ MBas 6) (hb : b ≠ 0) : (sMQ n a₁ a₂ ξ) (w, b, p) = 0 := by
  simp only [sMQ, fiberOp_coeff]; exact sum_eq_zero fun r _ => mul_eq_zero_of_right _ (hξ _ _ _ hb)
private lemma sA_factor_and_irred (t : ℕ) : IsII1Factor (sA t) ∧ ∀ x, x ∈ (sA t).commutant → x ∈ sA
  (t + 1) → ∃ c : ℂ, x = c • 1 := by
  have hirr : ∀ x, x ∈ (sA t).commutant → x ∈ sA (t + 1) → ∃ c : ℂ, x = c • 1 := fun x hx' hx1 => by
    set n := t / 2
    have hxN : x ∈ (sA (2 * n)).commutant := vna_le_commutant (sA_mono (by omega)) hx'
    have hxM : x ∈ sA (2 * (n + 1)) := sA_mono (by omega) hx1
    obtain ⟨d, hdi, hdx⟩ := sExpand_one n hxN hxM
    have hxc : ∀ u, x * sMQ n u u = sMQ n u u * x := fun u => by
      by_cases ht : t % 2 = 0
      · exact (sA_odd_mem.mp (by rwa [show 2 * n + 1 = t + 1 by omega] : x ∈ sA (2 * n +
          1))).2.2.1 u
      · have h0b : ∀ w (b : MBas 12) p, b ≠ 0 → sOmega (w, b, p) = 0 := fun w b p hb => by
          exact l2e_eq_zero fun e => hb (congr_arg (fun x => x.2.1) e)
        have hxb : ∀ y : SOp, (∀ w b p, b ≠ 0 → (y sOmega) (w, b, p) = 0) → ∀ w b p, b ≠ 0 → (x (y
          sOmega)) (w, b, p) = 0 := fun y hy w b p hb => by
          rw [hdx]; simp only [sum_apply, smul_apply, l2_sum,
            l2_smul, sMQ_b_zero n _ _ hy w b p hb, mul_zero, sum_const_zero]
        exact sComm_MQ_of_Aodd n (by rwa [show 2 * n + 1 = t by omega]) (sA_le_MInf _ hxM)
          (by rw [hdx]; simp only [mul_sum, sum_mul, mul_smul_comm,
            smul_mul_assoc, sMG, sMQ, sFibG_comm_Q])
          (fun v w b p hb => by
            simp only [sub_apply, l2_sub, cmul,
              hxb (sMQ n v v) (sMQ_b_zero n v v h0b) w b p hb,
              sMQ_b_zero n v v (by simpa using hxb 1 h0b) w b p hb, sub_zero]) u
    have hdg : ∀ p q, p ≠ q → d p q = 0 := fun p q hpq => by
      have htr := sTr_MQ_conj n (sMInf.mul_mem
        (fun r hr => (sMQ_comm_sRightSet n q p r hr).symm) (sA_le_MInf _ hxM)) p p
      rw [mul_assoc (sMQ n q p), hxc p, ← mul_assoc (sMQ n q p), sMQ_mul, if_pos rfl, ← mul_assoc
        (sMQ n p p), sMQ_mul, if_neg hpq, zero_mul, zero_mul, show sTr 0 = 0 by simp [sTr]] at htr
      have hdq : (6 : ℂ) * sTr (sMQ n q p * x) = d p q := by
        rw [hdx]; simp only [mul_sum, mul_smul_comm, sMQ_mul, sTr_sum, sTr_smul,
          apply_ite sTr, show sTr 0 = 0 by simp [sTr], sTr_MQ, mul_ite, mul_zero]
        rw [usum_single p (fun r h => by simp [h.symm]),
          usum_single q (fun r h => by simp [h.symm])]
        simp only [↓reduceIte]; ring
      rw [← hdq, ← htr, mul_zero]
    refine ⟨d (0, false) (0, false), ?_⟩
    rw [hdx]; trans ∑ p, d (0, false) (0, false) • sMQ n p p
    · refine usm fun p => ?_
      rw [usum_single p (fun q h => by rw [hdg p q h.symm, zero_smul])]
      obtain ⟨g, hg⟩ := actG_trans (0, false) p; rw [← hg, hdi]
    · rw [← smul_sum, sMQ_id]
  refine ⟨gns_isII1Factor (sA t) sOmega ⟨sTr, sGNS.2 t⟩ (fun T hT => sGNS.1 T (sA_le_MInf t hT))
    (fun T hA hA' => by rcases hirr T hA' (sA_step_mono t hA) with ⟨c, rfl⟩; exact ⟨c, by simp⟩)
    ?_, hirr⟩
  have hbv : ∀ m, sSymL (orbGen m 1) sOmega = ∑ g : A4, l2e (orbGen m g, 0, 0) :=
    fun m => by simp [sSymL, sOmega, sL0, permOp_l2e, orbAct_orbGen]
  refine ⟨fun m => sSymL (orbGen m 1), fun m => ⟨sA_mono (t.zero_le) (sSymL_mem _), fun h0 => ?_⟩,
    fun m₁ m₂ hne => ?_⟩
  · have hc := congr_arg (fun ξ : L2 SIdx => ξ (orbGen m 1, 0, 0)) ((hbv m).symm.trans h0)
    have ho : ∀ g : A4, (orbGen m (1 : A4) = orbGen m g) ↔ (1 = g) := fun g =>
      ⟨fun h => (Prod.mk.inj (orbGen_inj h)).2, fun h => h ▸ rfl⟩
    simp only [l2_sum, l2_zero] at hc
    rw [usum_single (1 : A4) (fun g h => l2e_eq_zero fun e => h ((ho g).mp (Prod.mk.inj
      e).1).symm), l2e_self] at hc
    exact one_ne_zero hc
  · simp only [hbv, sum_inner, inner_sum, l2_inner_l2e]
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      l2e_eq_zero fun e => hne (Prod.mk.inj (orbGen_inj (Prod.mk.inj e).1)).1
private lemma sTower_base (t0 : ℕ) : IsFiniteIndexJonesTower (sA (t0 + 1)) (fun k => sA (t0 + 2 +
  k)) sTr (fun k => sE (t0 + 1 + k)) (fun k => sEj (t0 + 1 + k)) 6 ∧ (∀ x, x ∈ (sA (t0 +
  1)).commutant → x ∈ sA (t0 + 2) → ∃ c : ℂ, x = c • 1) := by
  have hj0 := sStep_jones (t0 + 1)
  have hjk : ∀ k : ℕ, IsJonesBasicConstruction (sA (t0 + 2 + k)) (sA (t0 + 2 + (k + 1))) (sA (t0 + 2
    + (k + 2))) (sE (t0 + 1 + (k + 1))) (sEj (t0 + 1 + (k + 1))) := fun k => by
    simpa only [show t0 + 1 + (k + 1) = t0 + 2 + k by omega, show t0 + 2 + (k + 1) = t0 + 2 + k + 1
      by omega, show t0 + 2 + (k + 2) = t0 + 2 + k + 2 by omega] using (sStep_jones (t0 + 2 + k)).1
  refine ⟨⟨by norm_num, (sA_factor_and_irred (t0 + 1)).1, fun k => (sA_factor_and_irred (t0 + 2 +
    k)).1, sGNS.2 (t0 + 1), fun k => sGNS.2 (t0 + 2 + k), hj0.1, hjk, fun k x hx =>
    (sE_isCondExp_and_tr (t0 + 1 + k)).2 x
      (by simpa only [show t0 + 1 + k + 1 = t0 + 2 + k by omega] using hx),
    fun k x hx => (sStep_jones (t0 + 1 + k)).2.2.1 x
      (by simpa only [show t0 + 1 + k + 1 = t0 + 2 + k by omega] using hx),
    fun k => ⟨6, sLam (t0 + 1 + k), by
      simpa only [show t0 + 1 + k + 1 = t0 + 2 + k by omega] using
        (sStep_jones (t0 + 1 + k)).2.2.2⟩⟩,
    (sA_factor_and_irred (t0 + 1)).2⟩
private lemma sMQ_mem_comm_even {n j : ℕ} (hj : n ≤ j) (p q : Q6) : sMQ j p q ∈ (sA (2 *
  n)).commutant := mem_commutant_iff.mpr fun _ hT => ((sA_even_mem.mp hT).2.2 j hj p q).symm
private lemma sMQ_diag_mem_comm_odd (n : ℕ) (q : Q6) : sMQ n q q ∈ (sA (2 * n + 1)).commutant :=
  mem_commutant_iff.mpr fun _ hT => ((sA_odd_mem.mp hT).2.2.1 q).symm
private lemma sDual_tunnel : IsDownwardTunnel (sA 0) (sA 1) (sA 2) sTr (sE 0) (sEj 0) 6 := by
  have hj := sStep_jones 0
  let beta : Fin 6 → SOp := fun i => (sqrt 6 : ℂ) • sMQ 0 (eQ6.symm i) (eQ6.symm i)
  have hsq6 : (sqrt 6 : ℂ) * (((6⁻¹ : ℝ) : ℂ) * (sqrt 6 : ℂ)) = 1 := by
    have : sqrt 6 * (6⁻¹ * sqrt 6) = 1 := by
      rw [← mul_assoc, mul_right_comm, mul_self_sqrt (by norm_num)]; norm_num
    exact_mod_cast this
  have hbas : IsRightPimsnerPopaBasis (sA 1).commutant (sEj 0) beta :=
    ⟨fun i => (sA 1).commutant.smul_mem (sMQ_diag_mem_comm_odd 0 (eQ6.symm i)) _, by
      have hej : sEj 0 = ((6⁻¹ : ℝ) : ℂ) • ∑ p : Q6, ∑ q : Q6, sMQ 0 p q := by simp [sEj]
      have ht : ∀ u : Q6, star ((sqrt 6 : ℂ) • sMQ 0 u u) * sEj 0 * ((sqrt 6 : ℂ) • sMQ 0 u u) = sMQ
        0 u u := fun u => by
        simp only [hej, star_smul, star_def, conj_ofReal, sMQ_star,
          smul_mul_assoc, mul_smul_comm, smul_smul, mul_sum, sum_mul, sMQ_mul]
        simp only [← smul_sum, smul_smul]; rw [show (sqrt 6 : ℂ) *
          ((6⁻¹ : ℝ) : ℂ) * (sqrt 6 : ℂ) = 1 by rw [mul_assoc]; exact hsq6, one_smul]
        have h1 : ∀ p q : Q6, (if u = p then sMQ 0 u q else 0) * sMQ 0 u u = if p = u ∧ q = u then
          sMQ 0 u u else 0 := fun p q => by
          by_cases hp : u = p <;> by_cases hq : q = u <;> simp [sMQ_mul, hp, hq, eq_comm]
        simp_rw [h1, ite_and]; simp
      simp only [beta, ht]
      rw [Fintype.sum_equiv eQ6.symm _ (fun q => sMQ 0 q q) fun _ => rfl, sMQ_id]⟩
  exact ⟨(sA_factor_and_irred 0).1, sGNS.2 0, hj.1, (sE_isCondExp_and_tr 0).2, hj.2.2.1,
    ⟨6, sLam 0, hj.2.2.2⟩, ⟨6, beta, hbas⟩⟩
private lemma sPrimal_tunnel : IsDownwardTunnel (sA 1) (sA 2) (sA 3) sTr (sE 1) (sEj 1) 6 := by
  have hj := sStep_jones 1
  let beta : Fin 6 → SOp := fun i => ∑ q : Q6, sMQ 1 (qAdd (eQ6.symm i) q) q
  have hbas : IsRightPimsnerPopaBasis (sA 2).commutant (sEj 1) beta :=
    ⟨fun i => sm_vna _ _ _ fun q _ => sMQ_mem_comm_even (n := 1) le_rfl _ _, by
      have hej : sEj 1 = ∑ r : Q6, sMQ 0 r r * sMQ 1 r r := by simp [sEj]
      have ht : ∀ u : Q6, star (∑ q : Q6, sMQ 1 (qAdd u q) q) * sEj 1 * (∑ q : Q6, sMQ 1 (qAdd u q)
        q) = ∑ q : Q6, sMQ 0 (qAdd u q) (qAdd u q) * sMQ 1 q q := fun u => by
          have h1 : ∀ q₁ r q₂ : Q6, sMQ 1 q₁ (qAdd u q₁) * (sMQ 0 r r * sMQ 1 r r) * sMQ 1 (qAdd u
            q₂) q₂ = if q₁ = q₂ ∧ r = qAdd u q₂ then sMQ 0 (qAdd u q₂) (qAdd u q₂) * sMQ 1 q₂ q₂
            else 0 := fun q₁ r q₂ => by
            rw [← mul_assoc (sMQ 1 q₁ _), sMQ_comm_ne (by omega : (1 : ℕ) ≠ 0),
              mul_assoc (sMQ 0 r r), sMQ_mul, mul_assoc (sMQ 0 r r)]
            by_cases hr : qAdd u q₁ = r
            · subst hr; have hi : (qAdd u q₁ = qAdd u q₂) ↔ (q₁ = q₂) :=
                (qAddLeftPerm u).injective.eq_iff
              by_cases hq : q₁ = q₂ <;> simp [sMQ_mul, hi, hq]
            · rw [if_neg hr, zero_mul, mul_zero, if_neg (by rintro ⟨rfl, rfl⟩; exact hr rfl)]
          simp only [hej, star_sum, sMQ_star, sum_mul, mul_sum, h1, ite_and,
            sum_ite_eq', mem_univ, ↓reduceIte]
      simp only [beta, ht]
      rw [eQ6.symm.sum_comp (fun u => ∑ q, sMQ 0 (qAdd u q) (qAdd u q) * sMQ 1 q q), sum_comm]
      trans ∑ q : Q6, (∑ r : Q6, sMQ 0 r r) * sMQ 1 q q
      · refine usm fun q => ?_
        rw [← sum_mul]; exact congr_arg (· * sMQ 1 q q)
          (Fintype.sum_equiv (qAddRightPerm q) _ (fun r => sMQ 0 r r) fun _ => rfl)
      · simp [sMQ_id]⟩
  exact ⟨(sA_factor_and_irred 1).1, sGNS.2 1, hj.1, (sE_isCondExp_and_tr 1).2, hj.2.2.1,
    ⟨6, sLam 1, hj.2.2.2⟩, ⟨6, beta, hbas⟩⟩
private def qDot (v w : Q6 → ℝ) : ℝ := ∑ q : Q6, v q * w q
private def qAct (g : A4) (v : Q6 → ℝ) (q : Q6) : ℝ := v (actG g⁻¹ q)
private noncomputable def sR1 (j : ℕ) (v w : Q6 → ℝ) : SOp :=
  ∑ p : Q6, ∑ q : Q6, ((v p * w q : ℝ) : ℂ) • sMQ j p q
private lemma sRank1_star (j : ℕ) (v w : Q6 → ℝ) : star (sR1 j v w) = sR1 j w v := by
  simp only [sR1, star_sum, star_smul, star_def, conj_ofReal, sMQ_star]
  rw [sum_comm]; exact usm fun _ => usm fun _ => congr_arg (· • _) (by rw [mul_comm])
private lemma sRank1_mul (j : ℕ) (v₁ w₁ v₂ w₂ : Q6 → ℝ) : sR1 j v₁ w₁ * sR1 j v₂ w₂ = ((qDot
  w₁ v₂ : ℝ) : ℂ) • sR1 j v₁ w₂ := by
  have h1 : ∀ p q₁ p₂ q : Q6, (((v₁ p * w₁ q₁ : ℝ) : ℂ) • sMQ j p q₁) * (((v₂ p₂ * w₂ q : ℝ) : ℂ) •
    sMQ j p₂ q) = if q₁ = p₂ then ((v₁ p * w₂ q * (w₁ q₁ * v₂ q₁) : ℝ) : ℂ) • sMQ j p q else 0 :=
    fun p q₁ p₂ q => by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, sMQ_mul]; by_cases h : q₁ = p₂
      · subst h; rw [if_pos rfl, if_pos rfl, ← ofReal_mul]; congr 2; ring
      · simp [h]
  dsimp only [sR1, qDot]; rw [sum_mul, smul_sum]; refine usm fun p => ?_
  rw [sum_mul]; simp only [mul_sum]
  rw [usm fun q₁ => usm fun p₂ => usm fun q => h1 p q₁ p₂ q]
  simp only [ofReal_sum, smul_sum, smul_smul]
  trans ∑ q : Q6, ∑ q₁ : Q6, ((v₁ p * w₂ q * (w₁ q₁ * v₂ q₁) : ℝ) : ℂ) • sMQ j p q
  · trans ∑ q₁ : Q6, ∑ q : Q6, ((v₁ p * w₂ q * (w₁ q₁ * v₂ q₁) : ℝ) : ℂ) • sMQ j p q
    · refine usm fun q₁ => ?_
      rw [usum_single q₁ (fun p₂ h => sum_eq_zero fun _ _ => if_neg h.symm)]; exact usm fun _
        => if_pos rfl
    · exact sum_comm
  · refine usm fun q => ?_
    rw [← sum_smul]; congr 1; push_cast; rw [sum_mul]; exact usm fun _ => by ring
private lemma sRank1_smul_left (j : ℕ) (c : ℝ) (v w : Q6 → ℝ) : sR1 j (fun q => c * v q) w = ((c
  : ℝ) : ℂ) • sR1 j v w := by
  simp only [sR1, smul_sum, smul_smul, ofReal_mul, mul_assoc]
private lemma sRank1_smul_right (j : ℕ) (c : ℝ) (v w : Q6 → ℝ) : sR1 j v (fun q => c * w q) = ((c
  : ℝ) : ℂ) • sR1 j v w := by
  simp only [sR1, smul_sum, smul_smul, ofReal_mul]
  exact usm fun _ => usm fun _ => congr_arg (· • _) (by ring)
private lemma sRank1_conj (g : A4) {n j : ℕ} (hj : j < n) (v w : Q6 → ℝ) : sUg g n * sR1 j v w
  = sR1 j (qAct g v) (qAct g w) * sUg g n := by
  simp only [sR1, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, sUgPre_conj_MQ g hj]
  rw [← Equiv.sum_comp (actGPerm g).symm]; refine usm fun p => ?_
  rw [← Equiv.sum_comp (actGPerm g).symm]; refine usm fun q => ?_
  have ha : ∀ x : Q6, actG g ((actGPerm g).symm x) = x := (actGPerm g).apply_symm_apply
  simp only [ha]; rfl
private lemma sRank1_comm_ne {i j : ℕ} (h : i ≠ j) (v₁ w₁ v₂ w₂ : Q6 → ℝ) : sR1 i v₁ w₁ * sR1
  j v₂ w₂ = sR1 j v₂ w₂ * sR1 i v₁ w₁ := by
  simp only [sR1, sum_mul, mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_sum, smul_smul, sMQ_comm_ne h]
  rw [sum4_swap]; exact (usm fun _ => usm fun _ =>
    usm fun _ => usm fun _ => by rw [mul_comm])
private lemma sRank1_comm_MQ_ne {i j : ℕ} (h : i ≠ j) (v w : Q6 → ℝ) (p q : Q6) : sR1 i v w * sMQ
  j p q = sMQ j p q * sR1 i v w := by
  simp only [sR1, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, sMQ_comm_ne h]
private lemma sRank1_comm_R (j : ℕ) (v w : Q6 → ℝ) {r : SOp} (hr : r ∈ sRightSet) : sR1 j v w * r
  = r * sR1 j v w := by
  simp only [sR1, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, sMQ_comm_sRightSet _ _ _ r hr]
private lemma sRank1_mem_comm_even {n j : ℕ} (hj : n ≤ j) (v w : Q6 → ℝ) : sR1 j v w ∈ (sA (2 *
  n)).commutant := sm_vna _ _ _ fun p _ => sm_vna _ _ _ fun q _ => (sA (2 *
  n)).commutant.smul_mem (sMQ_mem_comm_even hj p q) _
private def qE (p : Q6) (q : Q6) : ℝ := if q = p then 1 else 0
private lemma sRank1_qE (j : ℕ) (p q : Q6) : sR1 j (qE p) (qE q) = sMQ j p q := by
  rw [sR1, usum_single p (fun x hx => by simp [qE, hx]),
    usum_single q (fun y hy => by simp [qE, hy])]; simp [qE]
private noncomputable def qVp (i : Fin 3) (q : Q6) : ℝ := if q.1 = i then (sqrt 2)⁻¹ else 0
private noncomputable def qVm (i : Fin 3) (q : Q6) : ℝ :=
  if q.1 = i then (if q.2 then -(sqrt 2)⁻¹ else (sqrt 2)⁻¹) else 0
private def kSign (m : Fin 4) (i : Fin 3) : ℝ := if m.1 = 0 ∨ i.1 = m.1 - 1 then 1 else -1
private lemma kSign_sq (m : Fin 4) (i : Fin 3) : kSign m i * kSign m i = 1 := by
  fin_cases m <;> fin_cases i <;> norm_num [kSign]
private lemma rsqrt2_inv_sq : (sqrt 2)⁻¹ * (sqrt 2)⁻¹ = 2⁻¹ := by
  rw [← mul_inv, mul_self_sqrt (by norm_num)]
private lemma fin3_add_ne (i : Fin 3) : i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2 := by
  fin_cases i <;> simp
private lemma qVp_qVm_dot (i j : Fin 3) : qDot (qVp i) (qVp j) = (if i = j then 1 else 0) ∧ qDot
  (qVm i) (qVm j) = (if i = j then 1 else 0) ∧ qDot (qVp i) (qVm j) = 0 ∧ qDot (qVm i) (qVp j) = 0
  := by
  by_cases h : i = j
  · subst h; simp [qDot, qVp, qVm, Fintype.sum_prod_type, rsqrt2_inv_sq]; norm_num
  · simp [qDot, qVp, qVm, Fintype.sum_prod_type, h, Ne.symm h]
private lemma qVp_qVm_id (j : ℕ) : ∑ i : Fin 3, (sR1 j (qVp i) (qVp i) + sR1 j (qVm i) (qVm
  i)) = 1 := by
  simp only [sR1, ← sum_add_distrib, ← add_smul]
  rw [sum_comm]; trans ∑ p : Q6, ∑ q : Q6, (if p = q then (1 : ℂ) else 0) • sMQ j p q
  · refine usm fun p => ?_
    rw [sum_comm]; refine usm fun q => ?_; rw [← sum_smul]; congr 1
    rcases p with ⟨i₁, s₁⟩; rcases q with ⟨i₂, s₂⟩; by_cases hi : i₁ = i₂
    · subst hi; rw [usum_single i₁ (fun k hk => by simp [qVp, qVm, Ne.symm hk])]
      cases s₁ <;> cases s₂ <;> norm_num [qVp, qVm, rsqrt2_inv_sq, ← ofReal_add]
    · rw [if_neg fun e => hi (congr_arg Prod.fst e)]
      exact sum_eq_zero fun k _ => by
        by_cases hk : i₁ = k
        · subst hk; simp [qVp, qVm, Ne.symm hi]
        · simp [qVp, qVm, hk]
  · simp [sMQ_id]
private lemma qVp_qVm_act (g : A4) (i : Fin 3) : qAct g (qVp i) = qVp (i + g.1) ∧ qAct g (qVm i) =
  fun q => kSign g.2 i * qVm (i + g.1) q := by
  have hfst : ∀ q : Q6, ((actG g⁻¹ q).1 = i) ↔ (q.1 = i + g.1) := fun q => by
    have ha : (actG g⁻¹ q).1 = q.1 + -g.1 := actG_fst g⁻¹ q
    rw [ha]; exact ⟨fun h => by rw [← h]; abel, fun h => by rw [h]; abel⟩
  refine ⟨funext fun q => by simp only [qAct, qVp, hfst], funext fun ⟨j, t⟩ => ?_⟩
  simp only [qAct, qVm, hfst]; by_cases hj : j = i + g.1
  · subst hj; simp only [↓reduceIte]
    have hs : (actG g⁻¹ (i + g.1, t)).2 = if g.2.1 = 0 ∨ i.1 = g.2.1 - 1 then t else !t := by
      rcases g with ⟨r, m⟩; change (actK (rotK r m) (i + r, t)).2 = _
      fin_cases r <;> fin_cases m <;> fin_cases i <;> cases t <;> rfl
    rw [hs]; by_cases h1 : g.2.1 = 0 <;> by_cases h2 : i.1 = g.2.1 - 1 <;> cases t <;>
      simp [kSign, h1, h2]
  · simp [hj]
private noncomputable def uQ (q : Q6) (a : Fin 4) : Q6 → ℝ :=
  match a with
  | ⟨0, _⟩ => qE q
  | ⟨1, _⟩ => qE (q.1, !q.2)
  | ⟨2, _⟩ => qVp (q.1 + 1)
  | ⟨3, _⟩ => qVp (q.1 + 2)
private noncomputable def wQ (q : Q6) (c : Fin 2) : Q6 → ℝ :=
  match c with
  | ⟨0, _⟩ => qVm (q.1 + 1)
  | ⟨1, _⟩ => fun p => (if q.2 then (-1 : ℝ) else 1) * qVm (q.1 + 2) p
private lemma uQ_wQ_orthonorm (q : Q6) : (∀ a₁ a₂ : Fin 4, qDot (uQ q a₁) (uQ q a₂) = if a₁ = a₂
  then 1 else 0) ∧ (∀ c₁ c₂ : Fin 2, qDot (wQ q c₁) (wQ q c₂) = if c₁ = c₂ then 1 else 0) ∧ (∀ (a :
  Fin 4) (c : Fin 2), qDot (uQ q a) (wQ q c) = 0 ∧ qDot (wQ q c) (uQ q a) = 0) := by
  rcases q with ⟨i, s⟩; refine ⟨fun a₁ a₂ => ?_, fun c₁ c₂ => ?_, fun a c => ?_⟩
  · have hde : ∀ (p : Q6) (v : Q6 → ℝ), qDot (qE p) v = v p ∧ qDot v (qE p) = v p := fun p v =>
      by simp [qDot, qE]
    rcases fin3_add_ne i with ⟨h10, h20, h12⟩
    fin_cases a₁ <;> fin_cases a₂ <;> simp [uQ, (hde _ _).1, (hde _ _).2, (qVp_qVm_dot _ _).1,
      h12, h10.symm, h20.symm, h12.symm, qE, qVp]
  · have h12 := (fin3_add_ne i).2.2
    have hsc : ∀ (a : ℝ) (v w : Q6 → ℝ), qDot (fun p => a * v p) w = a * qDot v w ∧ qDot v (fun p =>
      a * w p) = a * qDot v w := fun a v w => ⟨by simp [qDot, mul_assoc, mul_sum], by
        simp only [qDot, mul_sum]; exact usm fun _ => by ring⟩
    fin_cases c₁ <;> fin_cases c₂ <;> cases s <;> simp only [wQ, Fin.mk_zero, Fin.mk_one,
      Fin.reduceEq, ↓reduceIte, (hsc _ _ _).1, (hsc _ _ _).2, (qVp_qVm_dot _ _).2.1, h12, h12.symm]
      <;> norm_num
  · have hde : ∀ (p : Q6) (v : Q6 → ℝ), qDot (qE p) v = v p ∧ qDot v (qE p) = v p :=
      fun p v => by simp [qDot, qE]
    have hsc : ∀ (r : ℝ) (v w : Q6 → ℝ), qDot (fun p => r * v p) w = r * qDot v w ∧ qDot v (fun p =>
      r * w p) = r * qDot v w := fun r v w => ⟨by simp [qDot, mul_assoc, mul_sum], by
        simp only [qDot, mul_sum]; exact usm fun _ => by ring⟩
    have hv0 : ∀ (j : Fin 3) (t : Bool), i ≠ j → qVm j (i, t) = 0 := fun j t h => by simp [qVm, h]
    rcases fin3_add_ne i with ⟨h10, h20, _⟩
    fin_cases a <;> fin_cases c <;> cases s <;> simp only [uQ, wQ, Fin.isValue, (hde _ _).1, (hde _
      _).2, (hsc _ _ _).1, (hsc _ _ _).2, (qVp_qVm_dot _ _).2.2.1, (qVp_qVm_dot _ _).2.2.2, hv0 _ _
      h10.symm, hv0 _ _ h20.symm, mul_zero, and_self]
private lemma sRank1_fiber_split (j : ℕ) (q : Q6) : sR1 j (uQ q 0) (uQ q 0) + sR1 j (uQ q 1)
  (uQ q 1) = sR1 j (qVp q.1) (qVp q.1) + sR1 j (qVm q.1) (qVm q.1) := by
  simp only [sR1, ← sum_add_distrib, ← add_smul]
  refine usm fun p₁ => usm fun p₂ => congr_arg (· • _) ?_
  by_cases h1 : p₁.1 = q.1 <;> by_cases h2 : p₂.1 = q.1
  · rcases q with ⟨i, t⟩; rcases p₁ with ⟨i₁, t₁⟩; rcases p₂ with ⟨i₂, t₂⟩
    dsimp only at h1 h2; subst h1; subst h2
    cases t <;> cases t₁ <;> cases t₂ <;> simp [uQ, qE, qVp, qVm, rsqrt2_inv_sq] <;> norm_num
  all_goals simp [uQ, qE, qVp, qVm, Prod.ext_iff, h1, h2]
private lemma uQ_wQ_id (j : ℕ) (q : Q6) : (∑ a : Fin 4, sR1 j (uQ q a) (uQ q a)) + (∑ c : Fin 2,
  sR1 j (wQ q c) (wQ q c)) = 1 := by
  rw [← qVp_qVm_id j]; have h01 := sRank1_fiber_split j q
  have hw1 : sR1 j (wQ q 1) (wQ q 1) = sR1 j (qVm (q.1 + 2)) (qVm (q.1 + 2)) := by
    change sR1 j (fun p => (if q.2 then -1 else 1) * qVm (q.1 + 2) p)
      (fun p => (if q.2 then -1 else 1) * qVm (q.1 + 2) p) = _
    rw [sRank1_smul_left, sRank1_smul_right, smul_smul]; cases q.2 <;> simp
  rw [Fin.sum_univ_four, Fin.sum_univ_two, h01, hw1]
  change (sR1 j (qVp q.1) (qVp q.1) + sR1 j (qVm q.1) (qVm q.1)) +
    sR1 j (qVp (q.1 + 1)) (qVp (q.1 + 1)) + sR1 j (qVp (q.1 + 2)) (qVp (q.1 + 2)) +
    (sR1 j (qVm (q.1 + 1)) (qVm (q.1 + 1)) + sR1 j (qVm (q.1 + 2)) (qVm (q.1 + 2))) = _
  have ha : ∀ a b c d e f : SOp, a + b + c + d + (e + f) = a + b + (c + e) + (d + f) :=
    fun _ _ _ _ _ _ => by abel
  rw [← Equiv.sum_comp (Equiv.addLeft q.1), Fin.sum_univ_three]
  simp only [Equiv.coe_addLeft, Fin.isValue, add_zero]; exact ha ..
private lemma uQ_wQ_act (g : A4) (q : Q6) : (∀ a : Fin 4, qAct g (uQ q a) = uQ (actG g q) a) ∧ (∀ c
  : Fin 2, qAct g (wQ q c) = fun p => kSign g.2 (q.1 + 1) * wQ (actG g q) c p) := by
  have h1 : ∀ a : Fin 4, qAct g (uQ q a) = uQ (actG g q) a := fun a => by
    have hqE : ∀ x : Q6, qAct g (qE x) = qE (actG g x) := fun x => funext fun p => by
      simp only [qAct, qE]; have : (actG g⁻¹ p = x) ↔ (p = actG g x) :=
        ⟨fun h => by rw [← h, ← actG_mul, mul_inv_cancel, actG_one],
         fun h => by rw [h, ← actG_mul, inv_mul_cancel, actG_one]⟩
      simp only [this]
    fin_cases a
    · exact hqE q
    · change qAct g (qE (q.1, !q.2)) = qE ((actG g q).1, !(actG g q).2); rw [hqE]; congr 1
      rcases g with ⟨_, m⟩; rcases q with ⟨i, s⟩
      fin_cases m <;> fin_cases i <;> cases s <;> rfl
    · change qAct g (qVp (q.1 + 1)) = qVp ((actG g q).1 + 1)
      rw [(qVp_qVm_act g _).1]; congr 1; have : (actG g q).1 = q.1 + g.1 := actG_fst g q
      rw [this]; abel
    · change qAct g (qVp (q.1 + 2)) = qVp ((actG g q).1 + 2)
      rw [(qVp_qVm_act g _).1]; congr 1; have : (actG g q).1 = q.1 + g.1 := actG_fst g q
      rw [this]; abel
  refine ⟨h1, fun c => ?_⟩
  fin_cases c
  · change qAct g (qVm (q.1 + 1)) = fun p => kSign g.2 (q.1 + 1) * qVm ((actG g q).1 + 1) p
    rw [(qVp_qVm_act g _).2]; have : q.1 + 1 + g.1 = (actG g q).1 + 1 := by
      have : (actG g q).1 = q.1 + g.1 := actG_fst g q; rw [this]; abel
    rw [this]
  · funext p
    change (if q.2 then (-1 : ℝ) else 1) * qAct g (qVm (q.1 + 2)) p =
      kSign g.2 (q.1 + 1) * ((if (actG g q).2 then (-1 : ℝ) else 1) * qVm ((actG g q).1 + 2) p)
    rw [(qVp_qVm_act g _).2, show q.1 + 2 + g.1 = (actG g q).1 + 2 by
      have : (actG g q).1 = q.1 + g.1 := actG_fst g q; rw [this]; abel]
    have hsg : (if q.2 then (-1 : ℝ) else 1) * kSign g.2 (q.1 + 2) = kSign g.2 (q.1 + 1) * (if (actG
      g q).2 then (-1 : ℝ) else 1) := by
      rcases g with ⟨r, m⟩; rcases q with ⟨i, s⟩
      fin_cases m <;> fin_cases i <;> cases s <;> simp [actG, actK, kSign]
    rw [← mul_assoc, hsg, mul_assoc]
private lemma wQ_sum_dot (p q : Q6) : ∑ c : Fin 2, qDot (wQ p c) (wQ q c) = if p = q then 2 else 0
  := by
  have h2 : ∀ (s₁ s₂ : Bool) (i₁ i₂ : Fin 3), qDot (fun x => (if s₁ then -1 else 1) * qVm i₁ x) (fun
    x => (if s₂ then -1 else 1) * qVm i₂ x) = (if s₁ then -1 else 1) * (if s₂ then -1 else 1) * (if
    i₁ = i₂ then 1 else 0) := fun s₁ s₂ i₁ i₂ => by
      rw [← (qVp_qVm_dot i₁ i₂).2.1]; simp only [qDot, mul_sum]; exact usm fun _ => by ring
  rw [Fin.sum_univ_two]; rcases p with ⟨i₁, s₁⟩; rcases q with ⟨i₂, s₂⟩
  change qDot (qVm (i₁ + 1)) (qVm (i₂ + 1)) + _ = _
  refine (congr_arg₂ (· + ·) (qVp_qVm_dot _ _).2.1 (h2 s₁ s₂ (i₁ + 2) (i₂ + 2))).trans ?_
  by_cases hi : i₁ = i₂
  · subst hi; cases s₁ <;> cases s₂ <;> norm_num
  · simp [Prod.mk.injEq, hi]
private lemma sDual_rank1_mem (v w : Q6 → Q6 → ℝ) (eps : A4 → Q6 → ℝ) (heps : ∀ g q, eps g q * eps g
  q = 1) (hv : ∀ g q, qAct g (v q) = fun p => eps g q * v (actG g q) p) (hw : ∀ g q, qAct g (w q) =
  fun p => eps g q * w (actG g q) p) : (∑ q : Q6, sMQ 0 q q * sR1 1 (v q) (w q)) ∈ (sA
  1).commutant ∧ (∑ q : Q6, sMQ 0 q q * sR1 1 (v q) (w q)) ∈ sA (2 * 2) := by
  refine ⟨sm_vna _ _ _ fun q _ => (sA 1).commutant.mul_mem (sMQ_diag_mem_comm_odd 0 q)
    (vna_le_commutant (sA_mono (by omega : 1 ≤ 2)) (sRank1_mem_comm_even (n := 1) le_rfl _ _)),
    (sA_even_mem (n := 2)).mpr ⟨fun r hr => ?_, fun g => ?_, fun j hj a b => ?_⟩⟩
  · simp only [sum_mul, mul_sum]; refine usm fun q => ?_
    rw [mul_assoc, sRank1_comm_R _ _ _ hr, ← mul_assoc, sMQ_comm_sRightSet _ _ _ r hr, mul_assoc]
  · symm; simp only [mul_sum, sum_mul]
    trans ∑ q : Q6, sMQ 0 (actG g q) (actG g q) * sR1 1 (v (actG g q)) (w (actG g q)) * sUg g
      2
    · refine usm fun q => ?_
      rw [← mul_assoc, sUgPre_conj_MQ g (by omega), mul_assoc _ (sUg g 2),
        sRank1_conj g (by omega), hv g q, hw g q, sRank1_smul_left, sRank1_smul_right, smul_smul,
        ← ofReal_mul, heps g q, ofReal_one, one_smul, ← mul_assoc]
    · exact Fintype.sum_equiv (actGPerm g) _ _ fun _ => rfl
  · simp only [sum_mul, mul_sum]; refine usm fun q => ?_
    rw [mul_assoc, sRank1_comm_MQ_ne (by omega), ← mul_assoc, sMQ_comm_ne (by omega), mul_assoc]
private lemma sSum_es {A ι α β : Type} [AddCommMonoid A] [Fintype ι] [Fintype α] [Fintype β]
    (e : ι ≃ α ⊕ β) (f : α ⊕ β → A) : ∑ i, f (e i) = (∑ a, f (.inl a)) + ∑ b, f (.inr b) :=
  (e.sum_comp f).trans (sum_sum_type f)
private lemma sSum_sm {A α β : Type} [AddCommMonoid A] [Fintype α] [Fintype β] (f : α ⊕ β → A) :
    ∑ x, f x = (∑ a, f (.inl a)) + ∑ b, f (.inr b) := sum_sum_type f
private lemma sSum_pr {A α β : Type} [AddCommMonoid A] [Fintype α] [Fintype β] (f : α × β → A) :
    ∑ x, f x = ∑ a, ∑ b, f (a, b) := sum_prod_type f
private lemma sSum_eqv {A α β : Type} [AddCommMonoid A] [Fintype α] [Fintype β] (e : α ≃ β)
    (f : β → A) : ∑ a, f (e a) = ∑ b, f b := e.sum_comp f
private lemma sSum_b {A : Type} [AddCommMonoid A] (f : Bool → A) :
    ∑ b, f b = f true + f false := sum_bool f
private lemma sSum_f3 {A : Type} [AddCommMonoid A] (f : Fin 3 → A) :
    ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three f
private lemma sSum_f4 {A : Type} [AddCommMonoid A] (f : Fin 4 → A) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
private lemma sDual_basis8 : ∃ mu : Fin 8 → SOp, IsRightPimsnerPopaBasis (sA 1).commutant (sEj 0) mu
  ∧ ∀ i : Fin 8, mu i ∈ (sA 1).commutant ∧ mu i ∈ sA 4 := by
  obtain ⟨eqv⟩ : Nonempty (Fin 8 ≃ Fin 4 ⊕ Fin 2 × Fin 2) :=
    ⟨(@finSumFinEquiv 4 4).symm.trans (sumCongr (Equiv.refl _) (@finProdFinEquiv 2 2).symm)⟩
  let raw : Fin 4 ⊕ Fin 2 × Fin 2 → SOp
    | Sum.inl a => (sqrt 6 : ℂ) • ∑ q, sMQ 0 q q * sR1 1 (uQ q 0) (uQ q a)
    | Sum.inr cb => (sqrt 3 : ℂ) • ∑ q, sMQ 0 q q * sR1 1 (wQ q cb.1) (wQ q cb.2)
  have hmem : ∀ s, raw s ∈ (sA 1).commutant ∧ raw s ∈ sA 4 := by
    rintro (a | cb)
    · rcases sDual_rank1_mem (uQ · 0) (uQ · a) (fun _ _ => 1) (fun _ _ => one_mul 1)
        (fun g q => by simp [(uQ_wQ_act g q).1]) (fun g q => by simp [(uQ_wQ_act g q).1]) with ⟨h1,
            h2⟩
      exact ⟨(sA 1).commutant.smul_mem h1 _, (sA 4).smul_mem h2 _⟩
    · rcases sDual_rank1_mem (wQ · cb.1) (wQ · cb.2) (fun g q => kSign g.2 (q.1 + 1))
        (fun g q => kSign_sq g.2 _) (fun g q => (uQ_wQ_act g q).2 _)
        (fun g q => (uQ_wQ_act g q).2 _) with ⟨h1, h2⟩
      exact ⟨(sA 1).commutant.smul_mem h1 _, (sA 4).smul_mem h2 _⟩
  have hpair : ∀ (c : ℝ) (v w : Q6 → Q6 → ℝ), star (((c : ℝ) : ℂ) • ∑ p, sMQ 0 p p * sR1 1 (v p)
    (w p)) * sEj 0 * (((c : ℝ) : ℂ) • ∑ q, sMQ 0 q q * sR1 1 (v q) (w q)) = ∑ p, ∑ q, ((c * c *
    6⁻¹ * qDot (v p) (v q) : ℝ) : ℂ) • (sMQ 0 p q * sR1 1 (w p) (w q)) := fun c v w => by
    rw [show sEj 0 = ((6⁻¹ : ℝ) : ℂ) • ∑ r, ∑ s, sMQ 0 r s by simp [sEj]]
    simp only [star_smul, star_def, conj_ofReal, star_sum, star_mul, sMQ_star, sRank1_star,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [sum_mul, sum_mul, smul_sum]; refine usm fun p => ?_
    rw [mul_sum, smul_sum]; refine usm fun q => ?_; simp only [mul_sum, sum_mul]
    have hm : ∀ r s, sR1 1 (w p) (v p) * sMQ 0 p p * sMQ 0 r s * (sMQ 0 q q * sR1 1 (v q) (w
      q)) = if r = p ∧ s = q then ((qDot (v p) (v q) : ℝ) : ℂ) • (sMQ 0 p q * sR1 1 (w p) (w q))
      else 0 := fun r s => by
      rw [sRank1_comm_MQ_ne (by omega), mul_assoc (sMQ 0 p p), sRank1_comm_MQ_ne (by omega),
        ← mul_assoc (sMQ 0 p p), sMQ_mul, ← mul_assoc _ (sMQ 0 q q),
        mul_assoc _ (sR1 1 (w p) (v p)), sRank1_comm_MQ_ne (by omega),
        ← mul_assoc _ (sMQ 0 q q), mul_assoc _ (sR1 1 (w p) (v p)), sRank1_mul, mul_smul_comm]
      by_cases h1 : p = r <;> by_cases h2 : s = q <;> simp [sMQ_mul, h1, h2, eq_comm]
    rw [usm fun r => usm fun s => hm r s, usum_single p (fun r hr => sum_eq_zero
      fun s _ => if_neg fun h => hr h.1), usum_single q (fun s hs => if_neg fun h =>
      hs h.2), if_pos ⟨rfl, rfl⟩, smul_smul]; congr 1; push_cast; ring
  have hs6 : sqrt 6 * sqrt 6 * 6⁻¹ = 1 := by norm_num [mul_self_sqrt]
  have hs3 : sqrt 3 * sqrt 3 * 6⁻¹ = 2⁻¹ := by norm_num [mul_self_sqrt]
  refine ⟨fun i => raw (eqv i), ⟨fun i => (hmem (eqv i)).1,
    (sSum_es eqv fun x => star (raw x) * sEj 0 * raw x).trans ?_⟩, fun i => hmem (eqv i)⟩
  rw [sSum_pr, usm fun a => hpair (sqrt 6) (uQ · 0) (uQ · a),
    usm fun c => usm fun b => hpair (sqrt 3) (wQ · c) (wQ · b)]
  simp only [hs6, hs3, one_mul]
  have hL : (∑ a : Fin 4, ∑ p, ∑ q, ((qDot (uQ p 0) (uQ q 0) : ℝ) : ℂ) • (sMQ 0 p q * sR1 1 (uQ p
    a) (uQ q a))) = ∑ p, sMQ 0 p p * ∑ a, sR1 1 (uQ p a) (uQ p a) := by
    rw [sum_comm]; refine usm fun p => ?_; rw [mul_sum]; refine usm fun a => ?_
    have hd : ∀ q, qDot (uQ p 0) (uQ q 0) = if q = p then 1 else 0 := fun q => by simp [uQ, qDot,
      qE]
    rw [usum_single p (fun q h => by rw [hd, if_neg h, ofReal_zero, zero_smul]), hd, if_pos rfl,
      ofReal_one, one_smul]
  have hR : (∑ c : Fin 2, ∑ b : Fin 2, ∑ p, ∑ q, ((2⁻¹ * qDot (wQ p c) (wQ q c) : ℝ) : ℂ) • (sMQ 0 p
    q * sR1 1 (wQ p b) (wQ q b))) = ∑ p, sMQ 0 p p * ∑ b, sR1 1 (wQ p b) (wQ p b) := by
    rw [sum_comm]; trans ∑ b : Fin 2, ∑ p, sMQ 0 p p * sR1 1 (wQ p b) (wQ p b)
    · refine usm fun b => ?_
      rw [sum_comm]; refine usm fun p => ?_
      rw [sum_comm]; simp_rw [← sum_smul, ← ofReal_sum, ← mul_sum, wQ_sum_dot]
      rw [usum_single p (fun q h => by simp [h.symm])]; norm_num
    · rw [sum_comm]; simp only [mul_sum]
  rw [hL, hR, ← sum_add_distrib, ← sMQ_id 0]
  exact usm fun p => by rw [← mul_add, uQ_wQ_id, mul_one]
private noncomputable def sCL (m : Fin 4) (i : Fin 3) : Q6 → ℝ :=
  match m with
  | ⟨0, _⟩ => qVp i
  | ⟨1, _⟩ => qVp i
  | ⟨2, _⟩ => qVp i
  | ⟨3, _⟩ => qVm i
private noncomputable def sCR (m : Fin 4) (i : Fin 3) : Q6 → ℝ :=
  match m with
  | ⟨0, _⟩ => qVp i
  | ⟨1, _⟩ => qVp (i + 1)
  | ⟨2, _⟩ => qVp (i + 2)
  | ⟨3, _⟩ => qVm i
private noncomputable def sBL (m : Fin 8) (i : Fin 3) : Q6 → ℝ :=
  match m with
  | ⟨0, _⟩ => qVm i
  | ⟨1, _⟩ => qVm i
  | ⟨2, _⟩ => qVm i
  | ⟨3, _⟩ => qVp i
  | ⟨4, _⟩ => qVp (i + 1)
  | ⟨5, _⟩ => qVp (i + 2)
  | ⟨6, _⟩ => qVm (i + 1)
  | ⟨7, _⟩ => qVm (i + 2)
private noncomputable def sBR (m : Fin 8) (i : Fin 3) : Q6 → ℝ :=
  match m with
  | ⟨0, _⟩ => qVp i
  | ⟨1, _⟩ => qVp (i + 1)
  | ⟨2, _⟩ => qVp (i + 2)
  | ⟨3, _⟩ => qVm i
  | ⟨4, _⟩ => qVm i
  | ⟨5, _⟩ => qVm i
  | ⟨6, _⟩ => qVm (i + 2)
  | ⟨7, _⟩ => qVm (i + 1)
private lemma sPrimal_op_mem (v₁ w₁ v₂ w₂ : Fin 3 → Q6 → ℝ) (hact : ∀ (g : A4) (i : Fin 3), sR1 1
  (qAct g (v₁ i)) (qAct g (w₁ i)) * sR1 2 (qAct g (v₂ i)) (qAct g (w₂ i)) = sR1 1 (v₁ (i +
  g.1)) (w₁ (i + g.1)) * sR1 2 (v₂ (i + g.1)) (w₂ (i + g.1))) : (∑ i : Fin 3, sR1 1 (v₁ i) (w₁
  i) * sR1 2 (v₂ i) (w₂ i)) ∈ (sA 2).commutant ∧ (∑ i : Fin 3, sR1 1 (v₁ i) (w₁ i) * sR1 2
  (v₂ i) (w₂ i)) ∈ sA (2 * 3) := by
  refine ⟨sm_vna _ _ _ fun i _ => (sA 2).commutant.mul_mem (sRank1_mem_comm_even (n := 1)
    le_rfl _ _) (sRank1_mem_comm_even (n := 1) (by omega) _ _), (sA_even_mem (n := 3)).mpr ⟨fun r hr
    => ?_, fun g => ?_, fun j hj a b => ?_⟩⟩
  · simp only [sum_mul, mul_sum]; refine usm fun i => ?_
    rw [mul_assoc, sRank1_comm_R _ _ _ hr, ← mul_assoc, sRank1_comm_R _ _ _ hr, mul_assoc]
  · symm; simp only [mul_sum, sum_mul]
    trans ∑ i : Fin 3, sR1 1 (v₁ (i + g.1)) (w₁ (i + g.1)) * sR1 2 (v₂ (i + g.1)) (w₂ (i +
      g.1)) * sUg g 3
    · refine usm fun i => ?_
      rw [← mul_assoc, sRank1_conj g (by omega), mul_assoc _ (sUg g 3),
        sRank1_conj g (by omega), ← mul_assoc, hact g i]
    · exact Fintype.sum_equiv (addRight g.1) _ _ fun _ => rfl
  · simp only [sum_mul, mul_sum]; refine usm fun i => ?_
    rw [mul_assoc, sRank1_comm_MQ_ne (by omega), ← mul_assoc, sRank1_comm_MQ_ne (by omega),
      mul_assoc]
private lemma sPrimal_op_mem_B (t : Fin 3) (m : Fin 8) : (∑ i : Fin 3, sR1 1 (qVp (i + t)) (sBL m
  i) * sR1 2 (qVm i) (sBR m i)) ∈ (sA 2).commutant ∧ (∑ i : Fin 3, sR1 1 (qVp (i + t)) (sBL m
  i) * sR1 2 (qVm i) (sBR m i)) ∈ sA 6 := sPrimal_op_mem (fun i => qVp (i + t)) (sBL m) qVm (sBR
  m) fun g i => by
    have hsh : ∀ d : Fin 3, i + d + g.1 = i + g.1 + d := fun _ => by abel
    have hb : ∃ e₁ e₂ : ℝ, e₁ * (kSign g.2 i * e₂) = 1 ∧ qAct g (sBL m i) = (fun q => e₁ * sBL m
      (i + g.1) q) ∧ qAct g (sBR m i) = (fun q => e₂ * sBR m (i + g.1) q) := by
      have hp : ∀ d : Fin 3, qAct g (qVp (i + d)) = fun q => 1 * qVp (i + g.1 + d) q := fun d => by
        rw [(qVp_qVm_act g _).1, hsh]; exact funext fun _ => (one_mul _).symm
      have hm : ∀ d : Fin 3, qAct g (qVm (i + d)) = fun q => kSign g.2 (i + d) *
        qVm (i + g.1 + d) q := fun d => by rw [(qVp_qVm_act g _).2, hsh]
      have hk := kSign_sq g.2 i
      have hkp : kSign g.2 (i + 1) * (kSign g.2 i * kSign g.2 (i + 2)) = 1 ∧ kSign g.2 (i + 2) *
        (kSign g.2 i * kSign g.2 (i + 1)) = 1 := by
        rcases g with ⟨_, a⟩; fin_cases a <;> fin_cases i <;> simp [kSign]
      fin_cases m <;> dsimp only [sBL, sBR]
      exacts [⟨_, 1, by simpa using hk, (qVp_qVm_act g i).2, by simpa using hp 0⟩,
        ⟨_, 1, by simpa using hk, (qVp_qVm_act g i).2, hp 1⟩,
        ⟨_, 1, by simpa using hk, (qVp_qVm_act g i).2, hp 2⟩,
        ⟨1, _, by simpa using hk, by simpa using hp 0, (qVp_qVm_act g i).2⟩,
        ⟨1, _, by simpa using hk, hp 1, (qVp_qVm_act g i).2⟩,
        ⟨1, _, by simpa using hk, hp 2, (qVp_qVm_act g i).2⟩,
        ⟨_, _, hkp.1, hm 1, hm 2⟩, ⟨_, _, hkp.2, hm 2, hm 1⟩]
    rcases hb with ⟨e₁, e₂, he, hL, hR⟩
    rw [(qVp_qVm_act g _).1, hsh t, (qVp_qVm_act g i).2, hL, hR, sRank1_smul_right,
      sRank1_smul_left, sRank1_smul_right, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      smul_smul, smul_smul, ← ofReal_mul, ← ofReal_mul, mul_assoc, he, ofReal_one, one_smul]
private lemma sPrimal_cb_sum : (∑ m : Fin 4, ∑ i, sR1 1 (sCL m i) (sCL m i) * sR1 2 (sCR m i)
  (sCR m i)) + (∑ m : Fin 8, ∑ i, sR1 1 (sBL m i) (sBL m i) * sR1 2 (sBR m i) (sBR m i)) = 1
  := by
  have halg {R : Type} [Semiring R] (p₁ m₁ p₂ m₂ : Fin 3 → R)
      (c : Fin 4 → Fin 3 → R) (b : Fin 8 → Fin 3 → R)
      (h0 : c 0 = fun i => p₁ i * p₂ i) (h1 : c 1 = fun i => p₁ i * p₂ (i + 1))
      (h2 : c 2 = fun i => p₁ i * p₂ (i + 2)) (h3 : c 3 = fun i => m₁ i * m₂ i)
      (g0 : b 0 = fun i => m₁ i * p₂ i) (g1 : b 1 = fun i => m₁ i * p₂ (i + 1))
      (g2 : b 2 = fun i => m₁ i * p₂ (i + 2)) (g3 : b 3 = fun i => p₁ i * m₂ i)
      (g4 : b 4 = fun i => p₁ (i + 1) * m₂ i) (g5 : b 5 = fun i => p₁ (i + 2) * m₂ i)
      (g6 : b 6 = fun i => m₁ (i + 1) * m₂ (i + 2))
      (g7 : b 7 = fun i => m₁ (i + 2) * m₂ (i + 1)) :
      (∑ m, ∑ i, c m i) + (∑ m, ∑ i, b m i) = (∑ i, (p₁ i + m₁ i)) * ∑ j, (p₂ j + m₂ j) := by
    rw [Fin.sum_univ_four, Fin.sum_univ_eight, h0, h1, h2, h3, g0, g1, g2, g3, g4, g5, g6, g7]
    have e11 : (1 : Fin 3) + 1 = 2 := rfl; have e12 : (1 : Fin 3) + 2 = 0 := rfl
    have e21 : (2 : Fin 3) + 1 = 0 := rfl; have e22 : (2 : Fin 3) + 2 = 1 := rfl
    simp only [Fin.sum_univ_three, Fin.isValue, zero_add, e11, e12, e21, e22, add_mul, mul_add]
    abel
  exact (halg (fun i => sR1 1 (qVp i) (qVp i)) (fun i => sR1 1 (qVm i) (qVm i))
    (fun i => sR1 2 (qVp i) (qVp i)) (fun i => sR1 2 (qVm i) (qVm i)) _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans
    (by rw [qVp_qVm_id 1, qVp_qVm_id 2, mul_one])
private noncomputable def sPrimalRaw : (Fin 3 × Fin 4) ⊕ (Fin 3 × Fin 8) → SOp
  | Sum.inl sm => (sqrt 2 : ℂ) • ∑ i,
      sR1 1 (qVp (i + sm.1)) (sCL sm.2 i) * sR1 2 (qVp (i + sm.1)) (sCR sm.2 i)
  | Sum.inr tm => (sqrt 2 : ℂ) • ∑ i,
      sR1 1 (qVp (i + tm.1)) (sBL tm.2 i) * sR1 2 (qVm i) (sBR tm.2 i)
private lemma sPrimalRaw_mem (x : (Fin 3 × Fin 4) ⊕ (Fin 3 × Fin 8)) : sPrimalRaw x ∈ (sA
  2).commutant ∧ sPrimalRaw x ∈ sA 6 := by
  rcases x with ⟨s, m⟩ | ⟨t, m⟩
  · have hc := sPrimal_op_mem (fun i => qVp (i + s)) (sCL m) (fun i => qVp (i + s)) (sCR m)
      fun g i => by
        have hsh : ∀ d : Fin 3, i + d + g.1 = i + g.1 + d := fun _ => by abel
        have hc0 : ∃ e : ℝ, e * e = 1 ∧ qAct g (sCL m i) = (fun q => e * sCL m (i + g.1) q) ∧
          qAct g (sCR m i) = (fun q => e * sCR m (i + g.1) q) := by
          have hp : ∀ d : Fin 3, qAct g (qVp (i + d)) = fun q => 1 * qVp (i + g.1 + d) q :=
            fun d => by rw [(qVp_qVm_act g _).1, hsh]; exact funext fun _ => (one_mul _).symm
          fin_cases m <;> dsimp only [sCL, sCR]
          exacts [⟨1, one_mul 1, by simpa using hp 0, by simpa using hp 0⟩,
            ⟨1, one_mul 1, by simpa using hp 0, hp 1⟩,
            ⟨1, one_mul 1, by simpa using hp 0, hp 2⟩,
            ⟨_, kSign_sq g.2 i, (qVp_qVm_act g i).2, (qVp_qVm_act g i).2⟩]
        rcases hc0 with ⟨e, he, hL, hR⟩
        rw [(qVp_qVm_act g _).1, hsh s, hL, hR, sRank1_smul_right, sRank1_smul_right,
          smul_mul_assoc, mul_smul_comm, smul_smul, ← ofReal_mul, he, ofReal_one, one_smul]
    exact ⟨vna_smul _ hc.1, vna_smul _ hc.2⟩
  · have hb := sPrimal_op_mem_B t m; exact ⟨vna_smul _ hb.1, vna_smul _ hb.2⟩
private lemma sPrimal_basis36 : ∃ mu : Fin 36 → SOp, IsRightPimsnerPopaBasis (sA 2).commutant (sEj
  1) mu ∧ ∀ i : Fin 36, mu i ∈ (sA 2).commutant ∧ mu i ∈ sA 6 := by
  obtain ⟨eqv⟩ : Nonempty (Fin 36 ≃ (Fin 3 × Fin 4) ⊕ (Fin 3 × Fin 8)) :=
    ⟨(@finSumFinEquiv 12 24).symm.trans
      (sumCongr (@finProdFinEquiv 3 4).symm (@finProdFinEquiv 3 8).symm)⟩
  have hblk : ∀ (w₁ w₂ : Fin 3 → Q6 → ℝ) (v₂ : Fin 3 → Fin 3 → Q6 → ℝ), (∀ s i j, qDot (v₂ s i) (v₂
    s j) = if i = j then 1 else 0) → (∑ s : Fin 3, star ((sqrt 2 : ℂ) • ∑ i, sR1 1 (qVp (i + s))
    (w₁ i) * sR1 2 (v₂ s i) (w₂ i)) * sEj 1 * ((sqrt 2 : ℂ) • ∑ j, sR1 1 (qVp (j + s)) (w₁ j)
    * sR1 2 (v₂ s j) (w₂ j))) = ∑ i, sR1 1 (w₁ i) (w₁ i) * sR1 2 (w₂ i) (w₂ i) := fun w₁ w₂
    v₂ hv => by
    have h1 : ∀ s : Fin 3, star ((sqrt 2 : ℂ) • ∑ i, sR1 1 (qVp (i + s)) (w₁ i) * sR1 2 (v₂ s
      i) (w₂ i)) * sEj 1 * ((sqrt 2 : ℂ) • ∑ j, sR1 1 (qVp (j + s)) (w₁ j) * sR1 2 (v₂ s j)
      (w₂ j)) = ∑ p, ∑ i, (if p.1 = i + s then (1 : ℂ) else 0) • (sMQ 0 p p * (sR1 1 (w₁ i) (w₁
      i) * sR1 2 (w₂ i) (w₂ i))) := fun s => by
      have hs2 : (sqrt 2 : ℂ) * (sqrt 2 : ℂ) = 2 := by
        rw [← ofReal_mul, mul_self_sqrt (by norm_num)]; norm_num
      have hqE (p : Q6) (u : Q6 → ℝ) : qDot (qE p) u = u p ∧ qDot u (qE p) = u p := by
        simp [qDot, qE]
      rw [star_smul, star_def, conj_ofReal, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        smul_smul, hs2,
        show sEj 1 = ∑ p, sMQ 0 p p * sR1 1 (qE p) (qE p) by simp_rw [sEj, sRank1_qE]; rfl,
        star_sum, sum_mul, sum_mul, smul_sum]
      have hi : ∀ i : Fin 3, (2 : ℂ) • ((star (sR1 1 (qVp (i + s)) (w₁ i) *
          sR1 2 (v₂ s i) (w₂ i)) * ∑ p, sMQ 0 p p * sR1 1 (qE p) (qE p)) *
          ∑ j, sR1 1 (qVp (j + s)) (w₁ j) * sR1 2 (v₂ s j) (w₂ j)) =
          ∑ p, (2 : ℂ) • ∑ j, sR1 2 (w₂ i) (v₂ s i) * sR1 1 (w₁ i) (qVp (i + s)) *
            (sMQ 0 p p * sR1 1 (qE p) (qE p)) *
            (sR1 1 (qVp (j + s)) (w₁ j) * sR1 2 (v₂ s j) (w₂ j)) := fun i => by
        rw [star_mul, sRank1_star, sRank1_star, Finset.mul_sum univ
          (fun p => sMQ 0 p p * sR1 1 (qE p) (qE p)) _, sum_mul, smul_sum]
        exact sum_congr rfl fun _ _ => congr_arg ((2 : ℂ) • ·) (mul_sum ..)
      simp_rw [hi]; rw [sum_comm]; refine sum_congr rfl fun p _ => sum_congr rfl fun i _ => ?_
      have ht : ∀ j, sR1 2 (w₂ i) (v₂ s i) * sR1 1 (w₁ i) (qVp (i + s)) * (sMQ 0 p p * sR1
        1 (qE p) (qE p)) * (sR1 1 (qVp (j + s)) (w₁ j) * sR1 2 (v₂ s j) (w₂ j)) = if j = i
        then ((qVp (i + s) p * qVp (i + s) p : ℝ) : ℂ) • (sMQ 0 p p * (sR1 1 (w₁ i) (w₁ i) *
        sR1 2 (w₂ i) (w₂ i))) else 0 := fun j => by
        rw [sRank1_comm_ne (by omega), mul_assoc (sR1 1 ..), ← mul_assoc (sR1 2 ..),
          sRank1_comm_MQ_ne (by omega), mul_assoc (sMQ 0 p p), sRank1_comm_ne (by omega),
          ← mul_assoc (sR1 1 ..), sRank1_comm_MQ_ne (by omega)]
        simp only [mul_assoc]
        rw [← mul_assoc (sR1 2 (w₂ i) (v₂ s i)) (sR1 1 (qVp (j + s)) (w₁ j)), sRank1_comm_ne
          (by omega), mul_assoc (sR1 1 (qVp (j + s)) (w₁ j)), sRank1_mul 2, hv s i j]
        by_cases h : j = i
        · subst h; rw [if_pos rfl, if_pos rfl, ofReal_one, one_smul,
            ← mul_assoc (sR1 1 (qE p) (qE p)), sRank1_mul 1, (hqE p _).1, smul_mul_assoc,
            mul_smul_comm, ← mul_assoc (sR1 1 (w₁ j) _), sRank1_mul 1, (hqE p _).2,
            smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, ← ofReal_mul]
        · rw [if_neg (Ne.symm h), if_neg h, ofReal_zero, zero_smul, mul_zero, mul_zero,
            mul_zero, mul_zero]
      rw [usum_single i (fun j h => by rw [ht j, if_neg h]), ht i, if_pos rfl, smul_smul]
      refine congr_arg (· • _) ?_; by_cases hp : p.1 = i + s
      · simp only [qVp, if_pos hp, rsqrt2_inv_sq]; push_cast; norm_num
      · simp only [qVp, if_neg hp, mul_zero, ofReal_zero, mul_zero]
    simp_rw [h1]; rw [sum_comm]
    refine (usm fun p => ?_).trans (by rw [← sum_mul, sMQ_id 0, one_mul])
    rw [sum_comm, mul_sum]; refine usm fun i => ?_
    rw [← sum_smul, usum_single (p.1 - i) (fun s h => if_neg fun e => h (by rw [e,
      add_sub_cancel_left])), if_pos (add_sub_cancel i p.1).symm, one_smul]
  let term (x : (Fin 3 × Fin 4) ⊕ (Fin 3 × Fin 8)) : SOp :=
    star (sPrimalRaw x) * sEj 1 * sPrimalRaw x
  have hC : ∀ m, (∑ s, term (.inl (s, m))) =
      ∑ i, sR1 1 (sCL m i) (sCL m i) * sR1 2 (sCR m i) (sCR m i) := fun m => by
    dsimp only [term, sPrimalRaw]; exact hblk (sCL m) (sCR m) (fun s i => qVp (i + s)) fun s i j =>
      (qVp_qVm_dot (i + s) (j + s)).1.trans (if_congr (add_left_inj s) rfl rfl)
  have hB : ∀ m, (∑ t, term (.inr (t, m))) =
      ∑ i, sR1 1 (sBL m i) (sBL m i) * sR1 2 (sBR m i) (sBR m i) := fun m => by
    dsimp only [term, sPrimalRaw]; exact hblk (sBL m) (sBR m) (fun _ => qVm)
      fun _ i j => (qVp_qVm_dot i j).2.1
  have hsw {A α β : Type} [AddCommMonoid A] [Fintype α] [Fintype β] (f : α × β → A) :
      ∑ x, f x = ∑ b, ∑ a, f (a, b) := (sum_prod_type f).trans sum_comm
  refine ⟨fun i => sPrimalRaw (eqv i), ⟨fun i => (sPrimalRaw_mem (eqv i)).1,
    (sSum_es eqv term).trans ?_⟩, fun i => sPrimalRaw_mem (eqv i)⟩
  exact (congr_arg₂ (· + ·) ((hsw fun x => term (.inl x)).trans (usm hC))
    ((hsw fun x => term (.inr x)).trans (usm hB))).trans sPrimal_cb_sum
private lemma sTr_MQ_two {i j : ℕ} (hne : i ≠ j) (a₁ b₁ a₂ b₂ : Q6) : sTr (sMQ i a₁ b₁ * sMQ j a₂
  b₂) = if a₁ = b₁ ∧ a₂ = b₂ then (36⁻¹ : ℂ) else 0 := by
  rw [sTr_MQ_indep i (sMQ_mem_MInf j a₂ b₂) (sMQ_comm_ne hne.symm a₂ b₂), sTr_MQ]
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂
  · simp [h1, h2]; norm_num
  all_goals simp [h1, h2]
private lemma sTr_MQ_three (a₁ b₁ a₂ b₂ a₃ b₃ : Q6) : sTr (sMQ 0 a₁ b₁ * sMQ 1 a₂ b₂ * sMQ 2 a₃ b₃)
  = if a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ then (216⁻¹ : ℂ) else 0 := by
  have hc : ∀ p q, sMQ 1 a₂ b₂ * sMQ 2 a₃ b₃ * sMQ 0 p q = sMQ 0 p q * (sMQ 1 a₂ b₂ * sMQ 2 a₃ b₃)
    := fun p q => by
    rw [mul_assoc, sMQ_comm_ne (by omega : 2 ≠ 0), ← mul_assoc,
      sMQ_comm_ne (by omega : 1 ≠ 0), mul_assoc]
  rw [mul_assoc, sTr_MQ_indep 0 (sMInf.mul_mem (sMQ_mem_MInf 1 a₂ b₂) (sMQ_mem_MInf 2 a₃ b₃))
    hc, sTr_MQ_two (by omega : 1 ≠ 2)]
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> by_cases h3 : a₃ = b₃
  · simp [h1, h2, h3]; norm_num
  all_goals simp [h1, h2, h3]
private lemma sExpand_odd_diag (n₀ : ℕ) {x : SOp} (hxN : x ∈ (sA (2 * n₀)).commutant) (hxM : x ∈ sA
  (2 * (n₀ + 1) + 1)) : ∃ c : Q6 → Q6 → Q6 → ℂ, (∀ p₁ q₁ q, c p₁ q₁ q = (36 : ℂ) * sTr (sMQ n₀ q₁ p₁
  * sMQ (n₀ + 1) q q * x)) ∧ (∀ g p₁ q₁ q, c (actG g p₁) (actG g q₁) (actG g q) = c p₁ q₁ q) ∧ x = ∑
  p₁, ∑ q₁, ∑ q, c p₁ q₁ q • (sMQ n₀ p₁ q₁ * sMQ (n₀ + 1) q q) := by
  let E : Q6 × Q6 → Q6 × Q6 → SOp := fun a b => sMQ n₀ a.1 b.1 * sMQ (n₀ + 1) a.2 b.2
  let c0 : Q6 → Q6 → Q6 → Q6 → ℂ := fun p₁ q₁ p₂ q₂ => (36 : ℂ) * sTr (E (q₁, q₂) (p₁, p₂) * x)
  have hM : ∀ n p q, sMQ n p q ∈ sMInf := fun n p q r hr => (sMQ_comm_sRightSet n p q r hr).symm
  have hC : ∀ {n}, n₀ ≤ n → ∀ p q, sMQ n p q ∈ (sA (2 * n₀)).commutant := fun hn p q =>
    mem_commutant_iff.mpr fun a ha => ((sA_even_mem.mp ha).2.2 _ hn p q).symm
  have hne : n₀ ≠ n₀ + 1 := by omega
  have hEm : ∀ a b c d, E a b * E c d = if b = c then E a d else 0 := fun a b c d => by
    dsimp only [E]; rw [mul_assoc, ← mul_assoc (sMQ (n₀ + 1) ..), sMQ_comm_ne hne.symm,
      mul_assoc, sMQ_mul, ← mul_assoc, sMQ_mul]
    rcases b with ⟨b₁, b₂⟩; rcases c with ⟨c₁, c₂⟩
    by_cases h1 : b₁ = c₁ <;> by_cases h2 : b₂ = c₂ <;> simp [h1, h2]
  have hx2 : x ∈ sA (2 * (n₀ + 2)) := sA_step_mono _ hxM
  have hrew {α : Type} [Fintype α] (F G : α → α → SOp) (y : SOp)
      (hc : ∀ a b c d, F a b * G c d = G c d * F a b) :
      (∑ a : α × α, ∑ b : α × α, F b.1 a.1 * G b.2 a.2 * y * (F a.1 b.1 * G a.2 b.2)) =
      ∑ a₁, ∑ b₁, F b₁ a₁ * (∑ a₂, ∑ b₂, G b₂ a₂ * y * G a₂ b₂) * F a₁ b₁ := by
    rw [sSum_pr]; refine usm fun a₁ => (usm fun _ => sSum_pr _).trans
      (sum_comm.trans (usm fun b₁ => by
        simp_rw [mul_sum, sum_mul]; refine usm fun a₂ => usm fun b₂ => ?_
        simp only [mul_assoc]; rw [hc]))
  have hex : x = ∑ p : Q6 × Q6, ∑ q : Q6 × Q6, c0 p.1 q.1 p.2 q.2 • E p q := mat_expand E hEm (by
    rw [show ∀ {α : Type} [Fintype α] (F G : α → α → SOp), (∑ p : α × α, F p.1 p.1 * G p.2 p.2) =
      (∑ a, F a a) * ∑ b, G b b from fun F G => by
        rw [sum_prod_type, sum_mul]; simp_rw [← mul_sum], sMQ_id, sMQ_id, mul_one]) x
    (fun p q => c0 p.1 q.1 p.2 q.2) fun p q => by
      have hzR := sMInf.mul_mem (sMInf.mul_mem (hM n₀ q.1 p.1) (hM (n₀ + 1) q.2 p.2))
        (sA_le_MInf _ hx2)
      have hzA := (sA (2 * n₀)).commutant.mul_mem ((sA (2 * n₀)).commutant.mul_mem (hC le_rfl q.1
        p.1) (hC (by omega : n₀ ≤ n₀ + 1) q.2 p.2)) hxN
      have hzQ : ∀ j ≥ n₀ + 2, ∀ a b, E q p * x * sMQ j a b = sMQ j a b * (E q p * x) :=
        fun j hj a b => by
          dsimp only [E]; rw [mul_assoc _ x, ((sA_even_mem (n := n₀ + 2)).mp hx2).2.2 j hj a b, ←
            mul_assoc _ _ x, mul_assoc (sMQ n₀ ..), sMQ_comm_ne (by omega),
            ← mul_assoc (sMQ n₀ ..), sMQ_comm_ne (by omega)]; simp only [mul_assoc]
      rcases sMQ_avg_step (n₀ + 1) n₀ (by omega) hzR hzA hzQ with ⟨h1R, h1A, h1Q, h1T⟩
      rcases sMQ_avg_step n₀ n₀ le_rfl h1R h1A h1Q with ⟨h0R, h0A, h0Q, h0T⟩
      rw [hrew (sMQ n₀) (sMQ (n₀ + 1)) _ (fun _ _ _ _ => sMQ_comm_ne hne ..),
        sScalar_of_comm n₀ h0R h0A h0Q, h0T, h1T]
      exact congr_arg (· • (1 : SOp)) (by dsimp only [c0]; ring)
  have hdiag : ∀ p₁ q₁ p₂ q₂, p₂ ≠ q₂ → c0 p₁ q₁ p₂ q₂ = 0 := fun p₁ q₁ p₂ q₂ h => by
    have htr := sTr_MQ_conj (n₀ + 1) (sMInf.mul_mem
      (sMInf.mul_mem (hM n₀ q₁ p₁) (hM (n₀ + 1) q₂ p₂)) (sA_le_MInf _ hx2)) p₂ p₂
    have hr : E (q₁, q₂) (p₁, p₂) * x * sMQ (n₀ + 1) p₂ p₂ = E (q₁, q₂) (p₁, p₂) * x := by
      dsimp only [E]; rw [mul_assoc _ x, ((sA_odd_mem (n := n₀ + 1)).mp hxM).2.2.1 p₂, ← mul_assoc _
        _ x, mul_assoc (sMQ n₀ ..), sMQ_mul, if_pos rfl, mul_assoc]
    have hl : sMQ (n₀ + 1) p₂ p₂ * (E (q₁, q₂) (p₁, p₂) * x) * sMQ (n₀ + 1) p₂ p₂ = 0 := by
      dsimp only [E]; rw [← mul_assoc, ← mul_assoc, sMQ_comm_ne hne.symm, mul_assoc (sMQ n₀ ..),
        sMQ_mul, if_neg h, mul_zero, zero_mul, zero_mul]
    rw [hr, hl, show sTr 0 = 0 by simp [sTr]] at htr; dsimp only [c0]
    linear_combination -36 * htr
  refine ⟨fun p₁ q₁ q => c0 p₁ q₁ q q, fun _ _ _ => rfl, fun g p₁ q₁ q => ?_, ?_⟩
  · dsimp only [c0, E]
    symm; rw [← sTr_UgPre_conj g (sMQ n₀ q₁ p₁ * sMQ (n₀ + 1) q q * x), mul_assoc (sUg g (n₀ +
      2)), mul_assoc (sMQ n₀ q₁ p₁ * _), ((sA_even_mem (n := n₀ + 2)).mp hx2).2.1 g⁻¹, ← mul_assoc
      (sMQ n₀ q₁ p₁ * _), ← mul_assoc (sUg g (n₀ + 2)), ← mul_assoc (sUg g (n₀ + 2)), ←
      mul_assoc (sUg g (n₀ + 2)), sUgPre_conj_MQ g (by omega : n₀ < n₀ + 2), mul_assoc (sMQ n₀
      ..) (sUg ..), sUgPre_conj_MQ g (by omega : n₀ + 1 < n₀ + 2)]
    simp only [mul_assoc, sUgPre_mul_inv, mul_one]
  · have hswap : ∀ {M : Type} [AddCommMonoid M] (F : Q6 → Q6 → Q6 → M), (∑ p₂, ∑ q : Q6 × Q6, F q.1
      p₂ q.2) = ∑ q₁, ∑ q₂, ∑ p₂, F q₁ p₂ q₂ := fun F => by
      refine (usm fun _ => Fintype.sum_prod_type _).trans ?_
      rw [sum_comm]; exact usm fun _ => sum_comm
    rw [hex, sSum_pr]; refine usm fun p₁ => ?_
    refine (hswap fun q₁ p₂ q₂ => c0 p₁ q₁ p₂ q₂ • E (p₁, p₂) (q₁, q₂)).trans
      (usm fun q₁ => usm fun q => ?_)
    dsimp only [E]; exact usum_single q (fun p₂ h => by rw [hdiag p₁ q₁ p₂ q h, zero_smul])
private lemma sDiag_proj (j : ℕ) (f : Q6 → SOp) (hs : ∀ q, star (f q) = f q) (hi : ∀ q, f q * f q =
  f q) (hc : ∀ q r, f q * sMQ j r r = sMQ j r r * f q) : star (∑ q, sMQ j q q * f q) = ∑ q, sMQ j q
  q * f q ∧ (∑ q, sMQ j q q * f q) * (∑ q, sMQ j q q * f q) = ∑ q, sMQ j q q * f q := by
  refine ⟨by simp only [star_sum, star_mul, sMQ_star, hs, hc], ?_⟩
  rw [sum_mul]; refine usm fun q => ?_; rw [mul_sum, usum_single q (fun r hr => ?_)]
  · rw [mul_assoc, ← mul_assoc (f q), hc, ← mul_assoc, ← mul_assoc, sMQ_mul, if_pos rfl,
      mul_assoc, hi]
  · rw [mul_assoc, ← mul_assoc (f q), hc, ← mul_assoc, ← mul_assoc, sMQ_mul,
      if_neg (hr.symm), zero_mul, zero_mul]
private lemma sFu_proj (j : ℕ) (q : Q6) : let f := ∑ a : Fin 4, sR1 j (uQ q a) (uQ q a); star f =
  f ∧ f * f = f ∧ (∀ a, f * sR1 j (uQ q a) (uQ q a) = sR1 j (uQ q a) (uQ q a)) ∧ (∀ k ≠ j, ∀ u
  v, f * sMQ k u v = sMQ k u v * f) ∧ ∀ k ≠ j, sTr (sMQ k q q * f) = (9⁻¹ : ℂ) := by
  have htr : ∀ (k : ℕ), k ≠ j → ∀ a, sTr (sMQ k q q * sR1 j (uQ q a) (uQ q a)) = (36⁻¹ : ℂ) :=
    fun k hk a => by
      simp only [sR1, mul_sum, mul_smul_comm, sTr_sum, sTr_smul,
        sTr_MQ_two hk, true_and, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte,
        ← sum_mul, ← ofReal_sum, show (∑ x, uQ q a x * uQ q a x) = qDot (uQ q a) (uQ q a) from rfl,
        (uQ_wQ_orthonorm q).1, ofReal_one, one_mul]
  exact ⟨by simp [sRank1_star], by simp [sum_mul, mul_sum, sRank1_mul, (uQ_wQ_orthonorm q).1,
    apply_ite ofReal],
    fun a => by simp [sum_mul, sRank1_mul, (uQ_wQ_orthonorm q).1, apply_ite ofReal],
    fun k hk u v => by simp [sum_mul, mul_sum, sRank1_comm_MQ_ne hk.symm],
    fun k hk => by simp only [mul_sum, sTr_sum, htr k hk]; norm_num⟩
private lemma sOnb_expand (j : ℕ) {ι : Type*} [Fintype ι] (b : ι → Q6 → ℝ) (hid : ∑ s : ι, sR1 j
  (b s) (b s) = 1) (c : Q6 → Q6 → ℂ) : (∑ p, ∑ q, c p q • sMQ j p q) = ∑ s₁, ∑ s₂, (∑ p, ∑ q, c p q
  * ((b s₁ p * b s₂ q : ℝ) : ℂ)) • sR1 j (b s₁) (b s₂) := by
  have hm : ∀ p q s₁ s₂, sR1 j (b s₁) (b s₁) * sMQ j p q * sR1 j (b s₂) (b s₂) = ((b s₁ p * b
    s₂ q : ℝ) : ℂ) • sR1 j (b s₁) (b s₂) := fun p q s₁ s₂ => by
    rw [← sRank1_qE, sRank1_mul, smul_mul_assoc, sRank1_mul, smul_smul,
      ← ofReal_mul]; simp [qDot, qE]
  calc (∑ p, ∑ q, c p q • sMQ j p q)
      = (∑ s₁, sR1 j (b s₁) (b s₁)) * (∑ p, ∑ q, c p q • sMQ j p q) *
          ∑ s₂, sR1 j (b s₂) (b s₂) := by rw [hid, one_mul, mul_one]
    _ = ∑ p, ∑ q, ∑ s₁, ∑ s₂, (c p q * ((b s₁ p * b s₂ q : ℝ) : ℂ)) • sR1 j (b s₁) (b s₂) := by
        simp only [mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, hm, smul_sum, smul_smul]
        rw [sum_comm]; refine usm fun p => ?_
        rw [sum_comm]; refine usm fun q => ?_; exact sum_comm
    _ = _ := by rw [← sum4_swap]; simp only [sum_smul]
private lemma sEj1_sand (v w : Q6 → Q6 → ℝ) : star ((sqrt 2 : ℂ) • ∑ q, sR1 1 (v q) (w q) * sMQ 2
  q q) * sEj 1 * ((sqrt 2 : ℂ) • ∑ r, sR1 1 (v r) (w r) * sMQ 2 r r) = ∑ p, ∑ q, ((2 * (v q p * v
  q p) : ℝ) : ℂ) • (sMQ 0 p p * sR1 1 (w q) (w q) * sMQ 2 q q) := by
  have ht : ∀ q p r, sMQ 2 q q * sR1 1 (w q) (v q) * (sMQ 0 p p * sMQ 1 p p) * (sR1 1 (v r) (w
    r) * sMQ 2 r r) = if q = r then (v r p * v r p : ℂ) • (sMQ 0 p p * sR1 1 (w r) (w r) *
    sMQ 2 r r) else 0 := fun q p r => by
    have h1 : sR1 1 (w q) (v q) * sMQ 1 p p * sR1 1 (v r) (w r) = (v q p * v r p : ℂ) •
      sR1 1 (w q) (w r) := by
      rw [← sRank1_qE, sRank1_mul, smul_mul_assoc, sRank1_mul, smul_smul,
        ← ofReal_mul]; simp [qDot, qE]
    have hrw : sMQ 2 q q * sR1 1 (w q) (v q) * (sMQ 0 p p * sMQ 1 p p) * (sR1 1 (v r) (w r) *
        sMQ 2 r r) = sMQ 0 p p * (sR1 1 (w q) (v q) * sMQ 1 p p * sR1 1 (v r) (w r)) *
        (sMQ 2 q q * sMQ 2 r r) := by
      rw [← sRank1_comm_MQ_ne (by omega : 1 ≠ 2), mul_assoc (sR1 1 ..), ← mul_assoc (sMQ 2 q q),
        sMQ_comm_ne (by omega), mul_assoc (sMQ 0 p p), sMQ_comm_ne (by omega),
        ← mul_assoc (sR1 1 ..), sRank1_comm_MQ_ne (by omega)]
      simp only [mul_assoc]; rw [← mul_assoc (sMQ 2 q q), ← sRank1_comm_MQ_ne (by omega)]
      simp only [mul_assoc]
    rw [hrw, h1, sMQ_mul]; by_cases h : q = r <;> simp [h, mul_assoc]
  have hs2 : (sqrt 2 : ℂ) * (sqrt 2 : ℂ) = ((2 : ℝ) : ℂ) := by
    rw [← ofReal_mul, mul_self_sqrt (by norm_num)]
  simp only [show sEj 1 = ∑ p, sMQ 0 p p * sMQ 1 p p by simp [sEj], star_smul, star_def,
    conj_ofReal, star_sum, star_mul, sMQ_star, sRank1_star, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_sum, sum_mul, ht, smul_ite, smul_zero,
    sum_ite_eq', mem_univ, ↓reduceIte, smul_sum]
  rw [sum_comm]; exact usm fun p => usm fun q => by
    simp only [ofReal_mul, ← mul_assoc, hs2]
private lemma sDual_PD1 : ∃ PD1 : SOp, IsCanonicalLevelProjection (sA 1) (sA 3) (sEj 0) PD1 ∧ sTr
  PD1 = (2 : ℂ) / 3 := by
  let F : Fin 4 → Q6 → Q6 → ℝ := fun a p q => match a with
    | ⟨0, _⟩ => if p = q then sqrt 6 else 0
    | ⟨1, _⟩ => if p = (q.1, !q.2) then sqrt 6 else 0
    | ⟨2, _⟩ => if p.1 = q.1 + 1 then sqrt 3 else 0
    | ⟨3, _⟩ => if p.1 = q.1 + 2 then sqrt 3 else 0
  have hfl : ∀ (g : A4) (q : Q6), actG g (q.1, !q.2) = ((actG g q).1, !(actG g q).2) :=
    fun g ⟨i, s⟩ => Prod.ext ((actG_fst g (i, !s)).trans (actG_fst g (i, s)).symm)
      (by rcases g with ⟨_, m⟩; fin_cases m <;> fin_cases i <;> cases s <;> rfl)
  have hFi : ∀ a g p q, F a (actG g p) (actG g q) = F a p q := fun a g p q => by
    fin_cases a <;> dsimp only [F]
    · simp only [show ∀ a b, (actG g a = actG g b) = (a = b) from fun _ _ =>
        propext (actGPerm g).injective.eq_iff]
    · simp only [← hfl, show ∀ a b, (actG g a = actG g b) = (a = b) from fun _ _ =>
        propext (actGPerm g).injective.eq_iff]
    · simp only [actG_fst, show q.1 + g.1 + 1 = q.1 + 1 + g.1 by abel, add_left_inj]
    · simp only [actG_fst, show q.1 + g.1 + 2 = q.1 + 2 + g.1 by abel, add_left_inj]
  let nu : Fin 4 → SOp := fun a => ∑ p, ∑ q, (F a p q : ℂ) • (sMQ 0 p p * sMQ 1 q q)
  have hnu : ∀ a, nu a ∈ (sA 1).commutant ∧ nu a ∈ sA 3 := fun a =>
    ⟨mem_commutant_iff.mpr fun y hy => by
        rcases (sA_odd_mem (n := 0)).mp hy with ⟨_, _, hy0, hy1⟩
        simp only [nu, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm]
        exact usm fun p => usm fun q => congr_arg _ (by
          rw [← mul_assoc, hy0 p, mul_assoc, ← hy1 1 le_rfl q q, ← mul_assoc]),
      (sA_odd_mem (n := 1)).mpr ⟨fun r hr => by
          simp only [nu, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm]
          exact usm fun p => usm fun q => congr_arg _ (by rw [mul_assoc,
            sMQ_comm_sRightSet _ _ _ r hr, ← mul_assoc, sMQ_comm_sRightSet _ _ _ r hr, mul_assoc]),
        fun g => by
          symm; simp only [nu, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
          have h1 : ∀ p q, sUg g 2 * (sMQ 0 p p * sMQ 1 q q) = sMQ 0 (actG g p) (actG g p) * sMQ
            1 (actG g q) (actG g q) * sUg g 2 := fun p q => by
            rw [← mul_assoc, sUgPre_conj_MQ g (by omega), mul_assoc _ (sUg g 2),
              sUgPre_conj_MQ g (by omega), mul_assoc]
          have h2 : ∀ p q, (F a p q : ℂ) • (sUg g 2 * (sMQ 0 p p * sMQ 1 q q)) = ((F a
            (actG g p) (actG g q) : ℝ) : ℂ) • (sMQ 0 (actG g p) (actG g p) * sMQ 1 (actG g q) (actG
            g q) * sUg g 2) :=
            fun p q => by rw [h1, ← hFi a g]
          simp_rw [h2]; exact (Equiv.sum_comp (actGPerm g) (fun p => ∑
            q, ((F a p (actG g q) : ℝ) : ℂ) • (sMQ 0 p p * sMQ 1 (actG g q) (actG g q) * sUg g
            2))).trans (usm fun p => Equiv.sum_comp (actGPerm g) (fun q => (F a p q : ℂ) •
              (sMQ 0 p p * sMQ 1 q q * sUg g 2))),
        fun r => by
          simp only [nu, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm]
          refine usm fun p => usm fun q => congr_arg _ ?_
          rw [mul_assoc, sMQ_mul, ← mul_assoc, sMQ_comm_ne (by omega), mul_assoc, sMQ_mul]
          by_cases h : q = r
          · subst h; simp only [↓reduceIte]
          · simp only [if_neg h, if_neg (Ne.symm h), mul_zero],
        fun j hj u v => by
          simp only [nu, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm]
          exact usm fun p => usm fun q => congr_arg _ (by rw [mul_assoc, sMQ_comm_ne
            (by omega), ← mul_assoc, sMQ_comm_ne (by omega), mul_assoc])⟩⟩
  let f0 : Q6 → SOp := fun q => ∑ a : Fin 4, sR1 0 (uQ q a) (uQ q a)
  let PD1 := ∑ a : Fin 4, star (nu a) * sEj 0 * nu a; set S0 : SOp := ∑ u, ∑ v, sMQ 0 u v
  have hej : sEj 0 = ((6⁻¹ : ℝ) : ℂ) • S0 := by simp [sEj, S0]
  have hPD1 : PD1 = ∑ q, sMQ 1 q q * f0 q := by
    have h0 : ∀ p q₁ r q₂, sMQ 1 q₁ q₁ * sMQ 0 p p * S0 * (sMQ 0 r r * sMQ 1 q₂ q₂) = if q₁ = q₂
      then sMQ 1 q₂ q₂ * sMQ 0 p r else 0 := fun p q₁ r q₂ => by
      have hS : sMQ 0 p p * S0 * sMQ 0 r r = sMQ 0 p r := by simp [S0, mul_sum, sum_mul, sMQ_mul]
      have hSc : S0 * sMQ 1 q₂ q₂ = sMQ 1 q₂ q₂ * S0 := by
        simp only [S0, sum_mul, mul_sum, sMQ_comm_ne (by omega : 0 ≠ 1)]
      rw [sMQ_comm_ne (by omega) r r]; simp only [mul_assoc]
      rw [← mul_assoc S0, hSc, mul_assoc (sMQ 1 q₂ q₂), ← mul_assoc (sMQ 0 p p),
        sMQ_comm_ne (by omega : 0 ≠ 1), mul_assoc (sMQ 1 q₂ q₂), ← mul_assoc (sMQ 1 q₁ q₁),
        sMQ_mul, ← mul_assoc (sMQ 0 p p), hS]
      by_cases h : q₁ = q₂ <;> simp [h]
    have hfu : ∀ a q p r, 6⁻¹ * (F a p q * F a r q) = uQ q a p * uQ q a r := fun a q p r => by
      have hif : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (x y : ℝ), 6⁻¹ * (x * x) = y * y →
          6⁻¹ * ((if P then x else 0) * if Q then x else 0) = (if P then y else 0) *
          if Q then y else 0 := fun P Q _ _ x y h => by by_cases P <;> by_cases Q <;> simp [*]
      fin_cases a <;> exact hif _ _ _ _ (by norm_num [mul_self_sqrt, rsqrt2_inv_sq])
    have hs : ∀ a, star (nu a) * sEj 0 * nu a = ∑ q, sMQ 1 q q * sR1 0 (uQ q a) (uQ q a) :=
      fun a => by
        rw [hej]; simp only [nu, star_sum, star_smul, star_def, conj_ofReal,
          star_mul, sMQ_star, smul_mul_assoc, mul_smul_comm, mul_sum,
          sum_mul, smul_sum, smul_smul, h0, smul_ite, smul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
        trans ∑ q, ∑ p, ∑ r, (uQ q a p * uQ q a r : ℂ) • (sMQ 1 q q * sMQ 0 p r)
        · rw [sum_comm]; refine usm fun q => ?_; rw [sum_comm]; exact usm fun p =>
            usm fun r => congr_arg (· • _) (by
          symm; rw [← ofReal_mul, ← hfu a q p r]; push_cast; ring)
        · simp only [sR1, mul_sum, mul_smul_comm, ofReal_mul]
    simp only [PD1, hs, f0, mul_sum]; exact sum_comm
  have hpr := sDiag_proj 1 f0 (fun q => (sFu_proj 0 q).1) (fun q => (sFu_proj 0 q).2.1)
    fun q r => (sFu_proj 0 q).2.2.2.1 1 (by omega) r r
  refine ⟨PD1, ⟨hPD1 ▸ hpr.1, hPD1 ▸ hpr.2, ⟨4, nu, hnu, rfl⟩, fun x hxN hxM => ?_⟩, ?_⟩
  · obtain ⟨c, hcf, hinv, heq⟩ := sExpand_odd_diag 0 (vna_le_commutant (sA_mono (by omega)) hxN) hxM
    have hdiag : ∀ p₁ q₁ q, p₁ ≠ q₁ → c p₁ q₁ q = 0 := fun p₁ q₁ q hne => by
      have h0b : ∀ w (b : MBas 12) p, b ≠ 0 → sOmega (w, b, p) = 0 := fun _ b _ hb => by
        exact l2e_eq_zero fun e => hb (congr_arg (fun x => x.2.1) e)
      have hxb : ∀ y : SOp, (∀ w b p, b ≠ 0 → (y sOmega) (w, b, p) = 0) → ∀ w b p, b ≠ 0 → (x (y
        sOmega)) (w, b, p) = 0 := fun y hy w b p hb => by
        rw [heq]; simp only [sum_apply, smul_apply, l2_sum,
          l2_smul, cmul,
          sMQ_b_zero 0 _ _ (sMQ_b_zero 1 _ _ hy) w b p hb, mul_zero, sum_const_zero]
      have hxc := sComm_MQ_of_Aodd 0 hxN (sA_le_MInf _ hxM) (by
        rw [heq]; simp only [mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
        exact usm fun _ => usm fun _ => usm fun _ => congr_arg _ (by
          rw [← mul_assoc, sMG_comm_MQ, mul_assoc, sMG_comm_MQ, ← mul_assoc]))
        (fun u w b p hb => by
          have h10 : ∀ w' (b' : MBas 12) p', b' ≠ 0 → (x sOmega) (w', b', p') = 0 := hxb 1 h0b
          rw [sub_apply, l2_sub, cmul, cmul, hxb (sMQ 0 u u)
            (sMQ_b_zero 0 u u h0b) w b p hb, sMQ_b_zero 0 u u h10 w b p hb, sub_zero])
        p₁
      have htr := sTr_MQ_conj 0 (sMInf.mul_mem (sMInf.mul_mem (fun r hr => (sMQ_comm_sRightSet 0 q₁
        p₁ r hr).symm) (fun r hr => (sMQ_comm_sRightSet 1 q q r hr).symm)) (sA_le_MInf _ hxM)) p₁ p₁
      rw [show sMQ 0 q₁ p₁ * sMQ 1 q q * x * sMQ 0 p₁ p₁ = sMQ 0 q₁ p₁ * sMQ 1 q q * x by
          rw [mul_assoc _ x, hxc, ← mul_assoc _ _ x, mul_assoc (sMQ 0 q₁ p₁),
            ← sMQ_comm_ne (by omega : 0 ≠ 1), ← mul_assoc (sMQ 0 q₁ p₁), sMQ_mul, if_pos rfl],
        show sMQ 0 p₁ p₁ * (sMQ 0 q₁ p₁ * sMQ 1 q q * x) * sMQ 0 p₁ p₁ = 0 by
          rw [← mul_assoc, ← mul_assoc, sMQ_mul, if_neg hne, zero_mul, zero_mul, zero_mul],
        show sTr 0 = 0 by simp [sTr]] at htr
      rw [hcf, ← htr, mul_zero]
    have hflc : ∀ q (d : Fin 3), d ≠ 0 → c (q.1 + d, true) (q.1 + d, true) q = c (q.1 + d, false)
      (q.1 + d, false) q := fun ⟨i, s⟩ d hd => by
      have ha : actG (0, ⟨i.1 + 1, by omega⟩) (i + d, false) = (i + d, true) ∧
          actG (0, ⟨i.1 + 1, by omega⟩) (i, s) = (i, s) := by
        fin_cases i <;> fin_cases d <;> cases s <;> first
          | exact (hd rfl).elim | exact ⟨rfl, rfl⟩
      have hi := hinv (0, ⟨i.1 + 1, by omega⟩) (i + d, false) (i + d, false) (i, s)
      rwa [ha.1, ha.2] at hi
    have hfix_q : ∀ q, f0 q * ((∑ p, c p p q • sMQ 0 p p) * S0) = (∑ p, c p p q • sMQ 0 p p) * S0 :=
      fun q => by
      have hpS : ∀ j : Fin 3, (sMQ 0 (j, false) (j, false) + sMQ 0 (j, true) (j, true)) * S0 =
        sR1 0 (qVp j) (qVp j) * S0 := fun j => by
        have h1 : ∀ p r, sMQ 0 p r * S0 = ∑ v, sMQ 0 p v := fun p r => by
          simp only [S0, mul_sum, sMQ_mul]
          rw [usum_single r (fun u h => sum_eq_zero fun _ _ => if_neg (Ne.symm h))]; simp only
            [↓reduceIte]
        have hq0 : ∀ (i : Fin 3) (s : Bool), qVp j (i, s) = if i = j then (sqrt 2)⁻¹ else 0 :=
          fun _ _ => rfl
        have hsr : ∑ r : Q6, qVp j r = 2 * (sqrt 2)⁻¹ := by
          rw [Fintype.sum_prod_type]; simp only [hq0, sum_bool, ← two_mul]
          rw [usum_single j (fun i h => by rw [if_neg h, mul_zero]), if_pos rfl]
        have hc : (((sqrt 2)⁻¹ * (2 * (sqrt 2)⁻¹) : ℝ) : ℂ) = 1 := by
          rw [mul_left_comm, rsqrt2_inv_sq]; push_cast; norm_num
        rw [add_mul, h1, h1]; symm
        simp only [sR1, sum_mul, smul_mul_assoc, h1, ← sum_smul, ← ofReal_sum, ← mul_sum, hsr]
        rw [sSum_pr, usum_single j (fun i h => by
            rw [sSum_b, hq0, hq0, if_neg h, zero_mul, ofReal_zero, zero_smul, zero_smul,
              add_zero]), sSum_b, hq0, hq0, if_pos rfl, hc, one_smul, one_smul]
        exact add_comm _ _
      have hsp : (∑ p, c p p q • sMQ 0 p p) * S0 = c q q q • (sR1 0 (uQ q 0) (uQ q 0) * S0) + c
        (q.1, !q.2) (q.1, !q.2) q • (sR1 0 (uQ q 1) (uQ q 1) * S0) + c (q.1 + 1, false) (q.1 + 1,
        false) q • (sR1 0 (uQ q 2) (uQ q 2) * S0) + c (q.1 + 2, false) (q.1 + 2, false) q •
        (sR1 0 (uQ q 3) (uQ q 3) * S0) := by
        have h1 := hflc q 1 (by intro e; have := congr_arg Fin.val e; omega)
        have h2 := hflc q 2 (by intro e; have := congr_arg Fin.val e; omega)
        have hp' : ∀ j : Fin 3, (sMQ 0 (j, true) (j, true) + sMQ 0 (j, false) (j, false)) * S0 =
            sR1 0 (qVp j) (qVp j) * S0 := fun j => by rw [add_comm, hpS]
        have h4 {A : Type} [AddCommMonoid A] (a b c d : A) : b + a + c + d = a + b + c + d := by
          rw [add_comm b a]
        rw [sSum_pr, ← sSum_eqv (Equiv.addLeft q.1), sSum_f3]
        simp only [Equiv.coe_addLeft, Fin.isValue, add_zero, sSum_b, h1, h2,
          ← smul_add, smul_mul_assoc, hp', add_mul, uQ, sRank1_qE]
        rcases q with ⟨qi, _ | _⟩
        · exact h4 _ _ _ _
        · rfl
      have hfu0 : ∀ a : Fin 4, f0 q * (sR1 0 (uQ q a) (uQ q a) * S0) = sR1 0 (uQ q a) (uQ q a)
        * S0 := fun a => by
        rw [← mul_assoc, (sFu_proj 0 q).2.2.1 a]
      rw [hsp]; simp only [mul_add, mul_smul_comm, hfu0]
    have hx' : x = ∑ q, sMQ 1 q q * ∑ p, c p p q • sMQ 0 p p := by
      rw [heq]; trans ∑ p, ∑ q, c p p q • (sMQ 0 p p * sMQ 1 q q)
      · exact usm fun p => usum_single p (fun p' h => by simp [hdiag p p' _ h.symm])
      · rw [sum_comm]; exact usm fun q => by simp [mul_sum, sMQ_comm_ne (by omega : 0 ≠ 1)]
    let B : Q6 → SOp := fun q => (∑ p, c p p q • sMQ 0 p p) * S0
    have hxe : x * sEj 0 = ((6⁻¹ : ℝ) : ℂ) • ∑ q, sMQ 1 q q * B q := by
      rw [hx', hej, mul_smul_comm]; simp only [B, sum_mul, mul_assoc]
    rw [hPD1, hxe, mul_smul_comm]; apply congr_arg; rw [mul_sum]; refine usm fun q => ?_
    rw [sum_mul, usum_single q (fun r hr => ?_)]
    · dsimp only [B]; rw [← mul_assoc (sMQ 1 q q * f0 q), mul_assoc (sMQ 1 q q),
        (sFu_proj 0 q).2.2.2.1 1 (by omega), ← mul_assoc (sMQ 1 q q), sMQ_mul, if_pos rfl]
      simp only [mul_assoc]; rw [hfix_q q]
    · dsimp only [B]; rw [← mul_assoc (sMQ 1 r r * f0 r), mul_assoc (sMQ 1 r r), (sFu_proj 0
        r).2.2.2.1 1 (by omega), ← mul_assoc (sMQ 1 r r), sMQ_mul, if_neg hr, zero_mul, zero_mul]
  · rw [hPD1, sTr_sum, usm fun q => (sFu_proj 0 q).2.2.2.2 1 (by omega),
      sum_const, card_univ, show Fintype.card Q6 = 6 from rfl, nsmul_eq_mul]; norm_num
private lemma sPrimal_PP1 : ∃ PP1 : SOp, IsCanonicalLevelProjection (sA 2) (sA 4) (sEj 1) PP1 ∧ sTr
  PP1 = (2 : ℂ) / 3 := by
  let nu : Fin 4 → SOp := fun a => (sqrt 2 : ℂ) • if ha : a.1 < 3 then ∑ i : Fin 3, sR1 1 (qVp i)
    (qVp (i + ⟨a.1, ha⟩)) else ∑ i : Fin 3, sR1 1 (qVm i) (qVm i)
  have hm : ∀ v w : Fin 3 → Q6 → ℝ, (∀ g i, sR1 1 (qAct g (v i)) (qAct g (w i)) = sR1 1 (v (i
    + g.1)) (w (i + g.1))) → (∑ i, sR1 1 (v i) (w i)) ∈ (sA 2).commutant ∧ (∑ i, sR1 1 (v i)
    (w i)) ∈ sA 4 := fun v w ha => ⟨sm_vna _ _ _ fun _ _ => sRank1_mem_comm_even (n := 1)
    le_rfl _ _, (sA_even_mem (n := 2)).mpr ⟨fun r hr => by
          simp [sum_mul, mul_sum, sRank1_comm_R _ _ _ hr],
        fun g => by
          symm; simp only [mul_sum, sum_mul, sRank1_conj g (by omega : 1 < 2), ha]
          exact Fintype.sum_equiv (addRight g.1) _ _ fun _ => rfl,
        fun j hj _ _ => by simp [sum_mul, mul_sum, sRank1_comm_MQ_ne (by omega : 1 ≠ j)]⟩⟩
  have hnu : ∀ a, nu a ∈ (sA 2).commutant ∧ nu a ∈ sA 4 := fun a => by
    dsimp only [nu]; split_ifs with ha
    · have h := hm qVp (fun i => qVp (i + ⟨a.1, ha⟩)) fun g i => by
        simp only [(qVp_qVm_act g _).1, show i + ⟨a.1, ha⟩ + g.1 = i + g.1 + ⟨a.1, ha⟩ by abel]
      exact ⟨(sA 2).commutant.smul_mem h.1 _, (sA 4).smul_mem h.2 _⟩
    · have h := hm qVm qVm fun g i => by
        simp only [(qVp_qVm_act g _).2, sRank1_smul_left, sRank1_smul_right, smul_smul,
          ← ofReal_mul, kSign_sq, ofReal_one, one_smul]
      exact ⟨(sA 2).commutant.smul_mem h.1 _, (sA 4).smul_mem h.2 _⟩
  let f1 : Q6 → SOp := fun q => ∑ a : Fin 4, sR1 1 (uQ q a) (uQ q a)
  let PP1 := ∑ a : Fin 4, star (nu a) * sEj 1 * nu a; have hPP1 : PP1 = ∑ q, sMQ 0 q q * f1 q := by
    have hblk : ∀ v w : Fin 3 → Q6 → ℝ, (∀ i q, v i q * v i q = if q.1 = i then 2⁻¹ else 0) → star
      ((sqrt 2 : ℂ) • ∑ i, sR1 1 (v i) (w i)) * sEj 1 * ((sqrt 2 : ℂ) • ∑ i, sR1 1 (v i) (w
      i)) = ∑ q, sMQ 0 q q * sR1 1 (w q.1) (w q.1) := fun v w hv => by
      have hs2 : (sqrt 2 : ℂ) * (sqrt 2 : ℂ) = ((2 : ℝ) : ℂ) := by
        rw [← ofReal_mul, mul_self_sqrt (by norm_num)]
      have ht : ∀ i q j, sR1 1 (w i) (v i) * (sMQ 0 q q * sMQ 1 q q) * sR1 1 (v j) (w j) = ((v
        i q * v j q : ℝ) : ℂ) • (sMQ 0 q q * sR1 1 (w i) (w j)) := fun i q j => by
        rw [← mul_assoc, sRank1_comm_MQ_ne (by omega), ← sRank1_qE 1 q]
        simp only [mul_assoc]; rw [← mul_assoc (sR1 1 (w i) (v i)), sRank1_mul,
          smul_mul_assoc, sRank1_mul, smul_smul, ← ofReal_mul, mul_smul_comm]
        simp [qDot, qE]
      have h0 : ∀ i j q, i ≠ j → v i q * v j q = 0 := fun i j q hij => by
        by_cases h : v i q = 0; · simp [h]
        · have hi : q.1 = i := by by_contra hn; exact h (mul_self_eq_zero.mp (by simp [hv, hn]))
          exact mul_eq_zero_of_right _ (mul_self_eq_zero.mp (by rw [hv, hi, if_neg hij]))
      simp only [show sEj 1 = ∑ q, sMQ 0 q q * sMQ 1 q q by simp [sEj], star_smul, star_def,
        conj_ofReal, star_sum, sRank1_star, smul_mul_assoc, mul_smul_comm,
        smul_smul, mul_sum, sum_mul, ht, smul_sum]
      rw [sum_comm]; refine usm fun q => ?_
      rw [usum_single q.1 (fun j hj => sum_eq_zero fun i _ => by
          by_cases e : i = j
          · subst e; simp [hv, hj.symm]
          · simp [h0 i j q e]),
        usum_single q.1 (fun i hi => by simp [h0 i q.1 q hi]),
        ← mul_assoc, hs2, ← ofReal_mul, hv, if_pos rfl]; push_cast; norm_num
    have hvp : ∀ i q, qVp i q * qVp i q = if q.1 = i then 2⁻¹ else 0 := fun i q => by
      by_cases h : q.1 = i <;> simp [qVp, h, rsqrt2_inv_sq]
    have hvm : ∀ i q, qVm i q * qVm i q = if q.1 = i then 2⁻¹ else 0 := fun i q => by
      rcases q with ⟨qi, _ | _⟩ <;> by_cases h : qi = i <;> simp [qVm, h, rsqrt2_inv_sq]
    dsimp only [PP1]; rw [sSum_f4]
    simp only [nu, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from
      rfl, show 0 < 3 by omega, show 1 < 3 by omega, show 2 < 3 by omega, show ¬(3 < 3) by omega,
      ↓reduceDIte, hblk _ _ hvp, hblk _ _ hvm, ← sum_add_distrib]
    refine usm fun q => ?_
    dsimp only [f1]; rw [sSum_f4]; simp only [← mul_add]; apply congr_arg
    rw [sRank1_fiber_split 1 q, show (⟨0, _⟩ : Fin 3) = 0 from rfl,
      show (⟨1, _⟩ : Fin 3) = 1 from rfl, show (⟨2, _⟩ : Fin 3) = 2 from rfl, add_zero]
    exact (fun {A : Type} [AddCommMonoid A] (a b c d : A) =>
      show a + b + c + d = a + d + b + c by abel) _ _ _ _
  have hpr := sDiag_proj 0 f1 (fun q => (sFu_proj 1 q).1) (fun q => (sFu_proj 1 q).2.1)
    fun q r => (sFu_proj 1 q).2.2.2.1 0 (by omega) r r
  refine ⟨PP1, ⟨hPP1 ▸ hpr.1, hPP1 ▸ hpr.2, ⟨4, nu, hnu, rfl⟩, fun x hxN hxM => ?_⟩, ?_⟩
  · obtain ⟨d, hdi, hdx⟩ := sExpand_one 1 hxN hxM
    let b : Fin 3 ⊕ Fin 3 → Q6 → ℝ := fun s => Sum.casesOn s qVp qVm
    have hbid : ∑ s, sR1 1 (b s) (b s) = 1 := by
      rw [sSum_sm, ← sum_add_distrib]; exact qVp_qVm_id 1
    set cf : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → ℂ :=
      fun s₁ s₂ => ∑ p, ∑ q, d p q * ((b s₁ p * b s₂ q : ℝ) : ℂ)
    have hsg : ∀ (m : Fin 4) s₁ s₂, cf s₁ s₂ = (((Sum.elim (fun _ => (1 : ℝ)) (kSign m) s₁) *
      (Sum.elim (fun _ => (1 : ℝ)) (kSign m) s₂) : ℝ) : ℂ) * cf s₁ s₂ := fun m s₁ s₂ => by
      have ho : ∀ s p, b s (actG (0, m)⁻¹ p) = (Sum.elim (fun _ => (1 : ℝ)) (kSign m) s) * b s p :=
        fun s p => by
        cases s with
        | inl i => simpa [b, qAct] using congr_fun (qVp_qVm_act (0, m) i).1 p
        | inr i => simpa [b, qAct] using congr_fun (qVp_qVm_act (0, m) i).2 p
      have hr : ∀ x y u z v : ℂ, x * (y * u * (z * v)) = y * z * (x * (u * v)) :=
        fun _ _ _ _ _ => by ring
      dsimp only [cf]; refine (Fintype.sum_equiv (actGPerm (0, m)⁻¹) _ (fun p => ∑ q, d p q * ((b s₁
        p * b s₂ q : ℝ) : ℂ)) fun p => Equiv.sum_comp (actGPerm (0, m)⁻¹) (fun q => d (actG (0,
        m)⁻¹ p) q * ((b s₁ (actG (0, m)⁻¹ p) * b s₂ q : ℝ) : ℂ))).symm.trans ?_
      simp only [actGPerm, Equiv.coe_fn_mk, hdi (0, m)⁻¹, ho, ofReal_mul]; rw [mul_sum]
      simp_rw [mul_sum]; exact usm fun _ => usm fun _ => hr ..
    have hng : ∀ {s₁ s₂} (m : Fin 4), (Sum.elim (fun _ => (1 : ℝ)) (kSign m) s₁) * (Sum.elim (fun _
      => (1 : ℝ)) (kSign m) s₂) = -1 → cf s₁ s₂ = 0 := fun {s₁ s₂} m hm => by
      have h := hsg m s₁ s₂; rw [hm] at h; push_cast at h; linear_combination h / 2
    have hkm : ∀ i : Fin 3, ∃ m : Fin 4, kSign m i = -1 := fun i => by
      fin_cases i; exacts [⟨2, by norm_num [kSign]⟩, ⟨1, by norm_num [kSign]⟩, ⟨1, by norm_num
        [kSign]⟩]
    have hfx : ∀ s₁ s₂, cf s₁ s₂ • (PP1 * (sR1 1 (b s₁) (b s₂) * sEj 1)) = cf s₁ s₂ • (sR1 1
      (b s₁) (b s₂) * sEj 1) := fun s₁ s₂ => by
      have hact : (∀ q, f1 q * (sR1 1 (b s₁) (b s₂) * sMQ 1 q q) = sR1 1 (b s₁) (b s₂) * sMQ 1
        q q) → PP1 * (sR1 1 (b s₁) (b s₂) * sEj 1) = sR1 1 (b s₁) (b s₂) * sEj 1 := fun hf =>
        by
        simp only [hPP1, show sEj 1 = ∑ q, sMQ 0 q q * sMQ 1 q q by simp [sEj], mul_sum]
        refine usm fun q => ?_
        rw [sum_mul, usum_single q (fun p hp => ?_)]
        · rw [← mul_assoc (sR1 1 ..), sRank1_comm_MQ_ne (by omega), mul_assoc (sMQ 0 q q),
            mul_assoc (sMQ 0 q q), ← mul_assoc (f1 q), (sFu_proj 1 q).2.2.2.1 0 (by omega),
            ← mul_assoc (sMQ 0 q q), ← mul_assoc (sMQ 0 q q), sMQ_mul, if_pos rfl,
            mul_assoc (sMQ 0 q q), hf q]
        · rw [← mul_assoc (sR1 1 ..), sRank1_comm_MQ_ne (by omega), mul_assoc (sMQ 0 q q),
            mul_assoc (sMQ 0 p p), ← mul_assoc (f1 p), (sFu_proj 1 p).2.2.2.1 0 (by omega), ←
            mul_assoc (sMQ 0 p p), ← mul_assoc (sMQ 0 p p), sMQ_mul, if_neg hp, zero_mul, zero_mul]
      have hw0 : ∀ q c v, (∀ k, k ≠ q.1 → qDot (qVm k) v = 0) → qDot (wQ q c) v = 0 :=
        fun q c v hv => by
          rcases fin3_add_ne q.1 with ⟨h1, h2, _⟩; fin_cases c
          · exact hv _ h1
          · change ∑ p, ((if q.2 then -1 else 1) * qVm (q.1 + 2) p) * v p = 0
            simp_rw [mul_assoc]; rw [← mul_sum]; exact mul_eq_zero_of_right _ (hv _ h2)
      have hf1s : ∀ q, f1 q = 1 - ∑ c, sR1 1 (wQ q c) (wQ q c) := fun q =>
        eq_sub_of_add_eq (uQ_wQ_id 1 q)
      cases s₁ with
      | inl i => cases s₂ with
        | inl j => rw [hact fun q => by
            dsimp only [b]; rw [← mul_assoc, hf1s q, sub_mul, one_mul, sum_mul]
            simp [sRank1_mul, hw0 q _ _ fun k _ => (qVp_qVm_dot k i).2.2.2]]
        | inr j =>
          obtain ⟨m, hm⟩ := hkm j
          rw [hng (s₁ := Sum.inl i) (s₂ := Sum.inr j) m (by simp [hm]), zero_smul, zero_smul]
      | inr i => cases s₂ with
        | inl j =>
          obtain ⟨m, hm⟩ := hkm i
          rw [hng (s₁ := Sum.inr i) (s₂ := Sum.inl j) m (by simp [hm]), zero_smul, zero_smul]
        | inr j =>
          by_cases e : i = j
          · subst e; rw [hact fun q => by
              dsimp only [b]; rw [← sRank1_qE, sRank1_mul,
                show qDot (qVm i) (qE q) = qVm i q by simp [qDot, qE], mul_smul_comm]
              by_cases hq : q.1 = i
              · subst hq; congr 1; rw [hf1s q, sub_mul, one_mul, sum_mul]
                simp [sRank1_mul, hw0 q _ _ fun k hk => (qVp_qVm_dot k q.1).2.1.trans (if_neg hk)]
              · simp [qVm, hq]]
          · rw [hng (s₁ := Sum.inr i) (s₂ := Sum.inr j) ⟨i.1 + 1, by omega⟩ (by fin_cases i <;>
              fin_cases j <;> first | exact (e rfl).elim | norm_num [kSign]), zero_smul, zero_smul]
    have hexp : x * sEj 1 = ∑ s₁, ∑ s₂, cf s₁ s₂ • (sR1 1 (b s₁) (b s₂) * sEj 1) := by
      rw [hdx, sOnb_expand 1 b hbid d, sum_mul]; exact usm fun s₁ => (sum_mul _ _ _).trans
        (usm fun s₂ => smul_mul_assoc (cf s₁ s₂) _ _)
    rw [hexp, mul_sum]; refine usm fun s₁ => ?_
    rw [mul_sum]; exact usm fun s₂ => (mul_smul_comm _ _ _).trans (hfx s₁ s₂)
  · rw [hPP1, sTr_sum, usm fun q => (sFu_proj 1 q).2.2.2.2 0 (by omega),
      sum_const, card_univ, show Fintype.card Q6 = 6 from rfl, nsmul_eq_mul]; norm_num
private lemma sPrimal_PP2 : ∃ PP2 : SOp, IsCanonicalLevelProjection (sA 2) (sA 5) (sEj 1) PP2 ∧ sTr
  PP2 = (8 : ℂ) / 9 := by
  obtain ⟨eqv⟩ : Nonempty (Fin 16 ≃ Fin 3 × Fin 4 ⊕ Fin 2 × Fin 2) :=
    ⟨(@finSumFinEquiv 12 4).symm.trans
      ((@finProdFinEquiv 3 4).symm.sumCongr (@finProdFinEquiv 2 2).symm)⟩
  let mkOp : (Q6 → Q6 → ℝ) → (Q6 → Q6 → ℝ) → SOp :=
    fun v w => (sqrt 2 : ℂ) • ∑ q, sR1 1 (v q) (w q) * sMQ 2 q q
  let nu : Fin 16 → SOp := fun i => match eqv i with
    | Sum.inl da => mkOp (fun q => qVp (q.1 + da.1)) (fun q => uQ q da.2)
    | Sum.inr cb => mkOp (fun q => wQ q cb.1) (fun q => wQ q cb.2)
  have hop : ∀ v w : Q6 → Q6 → ℝ, (∀ g q, sR1 1 (qAct g (v q)) (qAct g (w q)) = sR1 1 (v (actG
    g q)) (w (actG g q))) → mkOp v w ∈ (sA 2).commutant ∧ mkOp v w ∈ sA 5 := fun v w ha =>
    have h1 : (∑ q, sR1 1 (v q) (w q) * sMQ 2 q q) ∈ (sA 2).commutant :=
      sm_vna _ _ _ fun q _ => vna_mul (sRank1_mem_comm_even (n := 1) le_rfl _ _)
        (mem_commutant_iff.mpr fun a h => (((sA_even_mem (n := 1)).mp h).2.2 2 (by omega) q q).symm)
    ⟨vna_smul _ h1, vna_smul _ ((sA_odd_mem (n := 2)).mpr ⟨fun r hr => by
          simp only [sum_mul, mul_sum]; exact usm fun q => by
            rw [mul_assoc, sMQ_comm_sRightSet _ _ _ r hr, ← mul_assoc, sRank1_comm_R _ _ _ hr,
              mul_assoc],
        fun g => by
          symm; simp only [mul_sum, sum_mul]
          refine (usm fun q => ?_).trans (Equiv.sum_comp (actGPerm g) (fun q =>
            sR1 1 (v q) (w q) * sMQ 2 q q * sUg g 3))
          rw [← mul_assoc, sRank1_conj g (by omega : 1 < 3), ha, mul_assoc _ (sUg g 3),
            sUgPre_conj_MQ g (by omega : 2 < 3), mul_assoc]; rfl,
        fun r => by
          simp only [sum_mul, mul_sum]; refine usm fun q => ?_
          rw [mul_assoc, sMQ_mul, ← mul_assoc, ← sRank1_comm_MQ_ne (by omega : 1 ≠ 2), mul_assoc,
            sMQ_mul]; by_cases h : q = r
          · subst h; simp only [↓reduceIte]
          · simp only [if_neg h, if_neg (Ne.symm h), mul_zero],
        fun j hj _ _ => by
          simp only [sum_mul, mul_sum]; exact usm fun _ => by
            rw [mul_assoc, sMQ_comm_ne (by omega), ← mul_assoc, sRank1_comm_MQ_ne (by omega),
              mul_assoc]⟩)⟩
  have hnu : ∀ i, nu i ∈ (sA 2).commutant ∧ nu i ∈ sA 5 := fun i => by
    dsimp only [nu]; cases eqv i with
    | inl da =>
      exact hop _ _ fun g q => by
        rw [(qVp_qVm_act g _).1, (uQ_wQ_act g q).1 da.2, actG_fst,
          show q.1 + da.1 + g.1 = q.1 + g.1 + da.1 by abel]
    | inr cb =>
      exact hop _ _ fun g q => by
        rw [(uQ_wQ_act g q).2 cb.1, (uQ_wQ_act g q).2 cb.2, sRank1_smul_left, sRank1_smul_right,
          smul_smul, ← ofReal_mul, kSign_sq, ofReal_one, one_smul]
  let f2 : Q6 → Q6 → SOp := fun p q =>
    if p.1 = q.1 then ∑ a : Fin 4, sR1 1 (uQ q a) (uQ q a) else 1
  let PP2 := ∑ i : Fin 16, star (nu i) * sEj 1 * nu i
  have hPP2 : PP2 = ∑ p, ∑ q, sMQ 0 p p * f2 p q * sMQ 2 q q := by
    have hsd : ∀ p q : Q6, ∑ d : Fin 3, ((2 * (qVp (q.1 + d) p * qVp (q.1 + d) p) : ℝ) : ℂ) = 1 :=
      fun ⟨i₁, _⟩ ⟨i₂, _⟩ => by fin_cases i₁ <;> fin_cases i₂ <;> simp [Fin.sum_univ_three, qVp,
        rsqrt2_inv_sq]
    have hsw : ∀ p q : Q6, ∑ c : Fin 2, ((2 * (wQ q c p * wQ q c p) : ℝ) : ℂ) = if p.1 = q.1 then 0
      else 1 := fun ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ => by
      have hvm : ∀ j : Fin 3, 2 * (qVm j (i₁, s₁) * qVm j (i₁, s₁)) = if i₁ = j then 1 else 0 := fun
        j => by
        dsimp only [qVm]; by_cases h : i₁ = j
        · cases s₁ <;> simp only [h, ↓reduceIte, Bool.false_eq_true, neg_mul, mul_neg, neg_neg] <;>
            (rw [rsqrt2_inv_sq]; norm_num)
        · simp only [h, ↓reduceIte, mul_zero]
      have hw2 : ∀ c : Fin 2, 2 * (wQ (i₂, s₂) c (i₁, s₁) * wQ (i₂, s₂) c (i₁, s₁)) = if i₁ = i₂ +
        (if c.1 = 0 then 1 else 2) then 1 else 0 := fun c => by
        fin_cases c <;> cases s₂ <;> simp only [wQ, Bool.false_eq_true, ↓reduceIte, one_mul,
          neg_mul, mul_neg, neg_neg, hvm, Fin.isValue, one_ne_zero]
      simp only [Fin.sum_univ_two, hw2, Fin.isValue, Fin.val_zero, Fin.val_one, one_ne_zero,
        ↓reduceIte]
      fin_cases i₁ <;> fin_cases i₂ <;> simp
    have hbk : ∀ {α β : Type} [Fintype α] [Fintype β] (v : α → Q6 → Q6 → ℝ) (w : β → Q6 → Q6 → ℝ)
        (k : Q6 → Q6 → ℂ), (∀ p q, ∑ a, ((2 * (v a q p * v a q p) : ℝ) : ℂ) = k p q) →
        (∑ x : α × β, star (mkOp (v x.1) (w x.2)) * sEj 1 * mkOp (v x.1) (w x.2)) =
        ∑ p, ∑ q, k p q • (sMQ 0 p p * (∑ b, sR1 1 (w b q) (w b q)) * sMQ 2 q q) :=
      fun v w k hk => by
        rw [sSum_pr]; simp_rw [mkOp, sEj1_sand]
        rw [sum_comm, usm fun b => sum_comm.trans (usm fun p =>
          sum_comm.trans (usm fun q => by rw [← sum_smul, hk])), sum_comm]
        exact usm fun p => sum_comm.trans (usm fun q => by
          rw [← smul_sum, mul_sum, sum_mul])
    have h1 := hbk (fun d q => qVp (q.1 + d)) (fun a q => uQ q a) (fun _ _ => 1) hsd
    have h2 := hbk (fun c q => wQ q c) (fun b q => wQ q b) _ hsw
    have hps : PP2 = (∑ x : Fin 3 × Fin 4, star (mkOp (fun q => qVp (q.1 + x.1)) (uQ · x.2)) *
        sEj 1 * mkOp (fun q => qVp (q.1 + x.1)) (uQ · x.2)) + ∑ x : Fin 2 × Fin 2,
        star (mkOp (wQ · x.1) (wQ · x.2)) * sEj 1 * mkOp (wQ · x.1) (wQ · x.2) := by
      let gs : Fin 3 × Fin 4 ⊕ Fin 2 × Fin 2 → SOp
        | Sum.inl da => mkOp (fun q => qVp (q.1 + da.1)) (fun q => uQ q da.2)
        | Sum.inr cb => mkOp (fun q => wQ q cb.1) (fun q => wQ q cb.2)
      exact sSum_es eqv fun x => star (gs x) * sEj 1 * gs x
    rw [hps, h1, h2, ← sum_add_distrib]
    refine usm fun p => ?_; rw [← sum_add_distrib]
    refine usm fun q => ?_
    by_cases h : p.1 = q.1
    · simp [f2, h]
    · simp only [f2, h, ↓reduceIte, one_smul, ← add_mul, ← mul_add, uQ_wQ_id 1 q]
  have hf2 : ∀ p q, star (f2 p q) = f2 p q ∧ f2 p q * f2 p q = f2 p q ∧ ∀ k, k ≠ 1 → ∀ u v, f2 p q *
    sMQ k u v = sMQ k u v * f2 p q := fun p q => by
    by_cases h : p.1 = q.1
    · simp only [f2, if_pos h]; exact ⟨(sFu_proj 1 q).1, (sFu_proj 1 q).2.1,
        fun k hk u v => (sFu_proj 1 q).2.2.2.1 k hk u v⟩
    · simp only [f2, if_neg h, star_one, mul_one, one_mul, implies_true, and_self]
  have hcm3 : ∀ p q a b c (X Y : SOp), (∀ u v, X * sMQ 0 u v = sMQ 0 u v * X) → (∀ u v, Y * sMQ 2 u
    v = sMQ 2 u v * Y) → (sMQ 0 p p * X * sMQ 2 q q) * (sMQ 0 a a * Y * sMQ 2 b c) = if p = a ∧ q =
    b then sMQ 0 a a * (X * Y) * sMQ 2 b c else 0 := fun p q a b c X Y hX hY => by
      have hr : sMQ 0 p p * X * sMQ 2 q q * (sMQ 0 a a * Y * sMQ 2 b c) = (sMQ 0 p p * sMQ 0 a a) *
        (X * Y) * (sMQ 2 q q * sMQ 2 b c) := by
        simp only [mul_assoc]; apply congr_arg
        rw [← mul_assoc (sMQ 2 q q) (sMQ 0 a a), sMQ_comm_ne (by omega : 2 ≠ 0),
          mul_assoc (sMQ 0 a a), ← mul_assoc X (sMQ 0 a a), hX a a]
        simp only [mul_assoc]; congr 2; rw [← mul_assoc (sMQ 2 q q) Y, ← hY q q, mul_assoc]
      rw [hr, sMQ_mul, sMQ_mul]; by_cases h1 : p = a <;> by_cases h2 : q = b <;> simp [h1, h2]
  refine ⟨PP2, ⟨?_, ?_, ⟨16, nu, hnu, rfl⟩, fun x hxN hxM => ?_⟩, ?_⟩
  · simp only [hPP2, star_sum, star_mul, sMQ_star, (hf2 _ _).1]
    refine usm fun p => usm fun q => ?_
    rw [mul_assoc, (hf2 p q).2.2 0 (by omega), ← mul_assoc, sMQ_comm_ne (by omega : 2 ≠ 0),
      mul_assoc, ← (hf2 p q).2.2 2 (by omega), ← mul_assoc]
  · rw [hPP2]; trans ∑ a, ∑ b, ∑ p, ∑ q, (sMQ 0 p p * f2 p q * sMQ 2 q q) * (sMQ 0 a a * f2 a b *
      sMQ 2 b b)
    · rw [mul_sum]; refine usm fun a => ?_; rw [mul_sum]; refine usm fun b => ?_
      rw [sum_mul]; exact usm fun p => sum_mul _ _ _
    · refine usm fun a => usm fun b => ?_
      refine (usm fun p => usm fun q => hcm3 p q a b b _ _ (fun u v => (hf2 p q).2.2 0
        (by omega) u v) (fun u v => (hf2 a b).2.2 2 (by omega) u v)).trans ?_
      rw [usum_single a (fun p h => sum_eq_zero fun _ _ => if_neg fun e => h e.1),
        usum_single b (fun q h => if_neg fun e => h e.2), if_pos ⟨rfl, rfl⟩, (hf2 a
        b).2.1]
  · obtain ⟨c, _, hinv, heq⟩ := sExpand_odd_diag 1 hxN hxM
    let uw : Q6 → Fin 4 ⊕ Fin 2 → Q6 → ℝ := fun q s => Sum.casesOn s (uQ q) (wQ q)
    have hid : ∀ q, ∑ s, sR1 1 (uw q s) (uw q s) = 1 := fun q => by
      rw [sSum_sm]; exact uQ_wQ_id 1 q
    set d : Q6 → Fin 4 ⊕ Fin 2 → Fin 4 ⊕ Fin 2 → ℂ :=
      fun q s₁ s₂ => ∑ p₁, ∑ p₂, c p₁ p₂ q * ((uw q s₁ p₁ * uw q s₂ p₂ : ℝ) : ℂ)
    have hcr : ∀ q a b, d q (Sum.inl a) (Sum.inr b) = 0 ∧ d q (Sum.inr b) (Sum.inl a) = 0 :=
      fun q a b => by
        let g : A4 := (0, ⟨q.1.1 + 1, by omega⟩)
        have hgi : g⁻¹ = g := by
          rcases q with ⟨i, _⟩; fin_cases i <;> exact Prod.ext (by change -(0 : Fin 3) = 0; rfl) rfl
        have hgq : actG g q = q := by rcases q with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl
        have hks : kSign g.2 (q.1 + 1) = -1 := by
          rcases q with ⟨i, _⟩; dsimp only [g]; fin_cases i <;> simp [kSign]
        have hu : ∀ a p, uQ q a (actG g p) = uQ q a p := fun a p => by
          simpa [qAct, hgi, hgq] using congr_fun ((uQ_wQ_act g q).1 a) p
        have hw : ∀ b p, wQ q b (actG g p) = -wQ q b p := fun b p => by
          simpa [qAct, hgi, hgq, hks] using congr_fun ((uQ_wQ_act g q).2 b) p
        have hci : ∀ p₁ p₂, c (actG g p₁) (actG g p₂) q = c p₁ p₂ q := fun p₁ p₂ => by
          simpa [hgq] using hinv g p₁ p₂ q
        have hsum : ∀ s₁ s₂, d q s₁ s₂ = ∑ p₁, ∑ p₂, c (actG g p₁) (actG g p₂) q * ((uw q s₁ (actG g
          p₁) * uw q s₂ (actG g p₂) : ℝ) : ℂ) := fun s₁ s₂ => (Fintype.sum_equiv (actGPerm g) _ (fun
          p₁ => ∑ p₂, c p₁ p₂ q * ((uw q s₁ p₁ * uw q s₂ p₂ : ℝ) : ℂ)) fun p₁ => Fintype.sum_equiv
          (actGPerm g) _ (fun p₂ => c (actG g p₁) p₂ q * ((uw q s₁ (actG g p₁) * uw q s₂ p₂ : ℝ) :
          ℂ)) fun _ => rfl).symm
        have hneg : ∀ (F : Q6 → Q6 → ℂ), (∑ p₁, ∑ p₂, -F p₁ p₂) = -∑ p₁, ∑ p₂, F p₁ p₂ :=
          fun _ => by simp only [sum_neg_distrib]
        refine ⟨by have h := hsum (Sum.inl a) (Sum.inr b); simp only [uw, hci, hu, hw, mul_neg,
          ofReal_neg, hneg] at h; linear_combination h / 2,
                by have h := hsum (Sum.inr b) (Sum.inl a)
                   simp only [uw, hci, hu, hw, neg_mul, ofReal_neg, mul_neg, hneg] at h
                   linear_combination h / 2⟩
    have hx' : x = ∑ q, ∑ s₁, ∑ s₂, d q s₁ s₂ • (sR1 1 (uw q s₁) (uw q s₂) * sMQ 2 q q) := by
      rw [heq, usm fun _ => sum_comm, sum_comm]; refine usm fun q => ?_
      simp only [← smul_mul_assoc, ← sum_mul, sOnb_expand 1 (uw q) (hid q)]
      simp only [sum_mul, smul_mul_assoc, d]
    have hfx : ∀ q s₁ s₂, d q s₁ s₂ • (PP2 * (sR1 1 (uw q s₁) (uw q s₂) * sMQ 2 q q * sEj 1)) = d
      q s₁ s₂ • (sR1 1 (uw q s₁) (uw q s₂) * sMQ 2 q q * sEj 1) := fun q s₁ s₂ => by
      have ha : (∀ p, f2 p q * (sR1 1 (uw q s₁) (uw q s₂) * sMQ 1 p p) = sR1 1 (uw q s₁) (uw q
        s₂) * sMQ 1 p p) → PP2 * (sR1 1 (uw q s₁) (uw q s₂) * sMQ 2 q q * sEj 1) = sR1 1 (uw q
        s₁) (uw q s₂) * sMQ 2 q q * sEj 1 := fun hf => by
        have hr : ∀ p, sR1 1 (uw q s₁) (uw q s₂) * sMQ 2 q q * (sMQ 0 p p * sMQ 1 p p) = sMQ 0 p
          p * (sR1 1 (uw q s₁) (uw q s₂) * sMQ 1 p p) * sMQ 2 q q := fun p => by
          rw [← mul_assoc _ (sMQ 0 p p), mul_assoc _ (sMQ 2 q q), sMQ_comm_ne (by omega : 2 ≠ 0), ←
            mul_assoc _ (sMQ 0 p p), sRank1_comm_MQ_ne (by omega : 1 ≠ 0), mul_assoc _ (sMQ 2 q q),
            sMQ_comm_ne (by omega : 2 ≠ 1)]; simp only [mul_assoc]
        simp only [hPP2, show sEj 1 = ∑ p, sMQ 0 p p * sMQ 1 p p by simp [sEj], mul_sum, hr]
        refine usm fun p => ?_
        rw [sum_mul]; simp_rw [sum_mul]; refine (usm fun a => usm fun b =>
          hcm3 a b p q q _ _ (fun u v => (hf2 a b).2.2 0 (by omega) u v)
            (fun u v => by rw [mul_assoc, sMQ_comm_ne (by omega : 1 ≠ 2), ← mul_assoc,
              sRank1_comm_MQ_ne (by omega : 1 ≠ 2), mul_assoc])).trans ?_
        rw [usum_single p (fun a h => sum_eq_zero fun _ _ => if_neg fun e => h e.1),
          usum_single q (fun b h => if_neg fun e => h e.2), if_pos ⟨rfl, rfl⟩, hf p]
      cases s₁ with
      | inl a₁ => cases s₂ with
        | inl a₂ => rw [ha fun p => by by_cases h : p.1 = q.1 <;> simp [f2, h, uw, ← mul_assoc,
          sum_mul, sRank1_mul, (uQ_wQ_orthonorm q).1, apply_ite ofReal]]
        | inr b₂ => simp [(hcr q a₁ b₂).1]
      | inr b₁ => cases s₂ with
        | inl a₂ => simp [(hcr q a₂ b₁).2]
        | inr b₂ => rw [ha fun p => by
            by_cases h : p.1 = q.1
            · have hz : wQ q b₂ p = 0 := by
                fin_cases b₂ <;>
                  simp [wQ, qVm, h, (fin3_add_ne q.1).1.symm, (fin3_add_ne q.1).2.1.symm]
              rw [← sRank1_qE, sRank1_mul, show qDot (uw q (Sum.inr b₂)) (qE p) = wQ q b₂ p by
                simp [uw, qDot, qE], hz, ofReal_zero, zero_smul, mul_zero]
            · simp [f2, h]]
    rw [hx']; simp only [sum_mul, smul_mul_assoc, mul_sum, mul_smul_comm]; simp_rw [hfx]
  · have ht : ∀ p q, sTr (sMQ 0 p p * f2 p q * sMQ 2 q q) = if p.1 = q.1 then (54⁻¹ : ℂ) else (36⁻¹
      : ℂ) := fun p q => by
      by_cases h : p.1 = q.1
      · have hr : ∀ a, sTr (sMQ 0 p p * sR1 1 (uQ q a) (uQ q a) * sMQ 2 q q) = (216⁻¹ : ℂ) :=
          fun a => by
            rw [sR1]; simp only [mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, sTr_sum,
              sTr_smul, sTr_MQ_three, true_and, and_true, mul_ite, mul_zero, sum_ite_eq,
              mem_univ, ↓reduceIte]
            rw [← sum_mul, ← ofReal_sum, show (∑ x, uQ q a x * uQ q a x) = qDot (uQ q a) (uQ q a)
              from rfl, (uQ_wQ_orthonorm q).1, if_pos rfl, ofReal_one, one_mul]
        simp only [f2, h, ↓reduceIte, mul_sum, sum_mul, sTr_sum, hr]; norm_num
      · simp [f2, h, sTr_MQ_two (by omega : 0 ≠ 2)]
    simp only [hPP2, sTr_sum, ht]; simp [sum_prod_type, Fin.sum_univ_three]; norm_num
private def sOddMul : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | r + 1 => (4 * (sOddMul r).1 + 2 * (sOddMul r).2, 2 * (sOddMul r).1 + 4 * (sOddMul r).2)
private lemma sOddMul_pos (r : ℕ) : 0 < (sOddMul r).1 ∧ (1 ≤ r → 0 < (sOddMul r).2) := by
  induction r with
  | zero => simp [sOddMul]
  | succ r ih => simp only [sOddMul]; exact ⟨by omega, fun _ => by omega⟩
private def sGR (a : Fin 4) (b : Fin 2) : ℕ := if b.1 = 0 then 1 else if a.1 = 3 then 2 else 0
private def sGpR (a : Fin 6) (b : Fin 2) : ℕ :=
  if a.1 < 4 then (if a.1 % 2 = b.1 then 1 else 0) else 1
private def sMXE : ℕ → Fin 4 → ℕ
  | 0, a => if a = 0 then 1 else 0
  | s + 1, a => if a.1 < 3 then (sOddMul s).1 else (sOddMul s).1 + 2 * (sOddMul s).2
private def sMYE : ℕ → Fin 6 → ℕ
  | 0, a => if a = 0 then 1 else 0
  | s + 1, a => if a.1 < 4 then (if a.1 % 2 = 0 then (sOddMul s).1 else (sOddMul s).2)
      else (sOddMul s).1 + (sOddMul s).2
private lemma sGP_aux :
    (∀ r b, (if b.1 = 0 then (sOddMul r).1 else (sOddMul r).2) = ∑ᶠ a, sMXE r a * sGR a b) ∧
    (∀ r a, sMXE (r + 1) a =
      ∑ᶠ b, (if b.1 = 0 then (sOddMul r).1 else (sOddMul r).2) * sGR a b) ∧
    (∀ r b, (if b.1 = 0 then (sOddMul r).1 else (sOddMul r).2) = ∑ᶠ a, sMYE r a * sGpR a b) ∧
    (∀ r a, sMYE (r + 1) a =
      ∑ᶠ b, (if b.1 = 0 then (sOddMul r).1 else (sOddMul r).2) * sGpR a b) ∧
    (∀ a, (∑ᶠ b, (sGR a b : ℝ) * sqrt 6) = sqrt 6 * if a.1 < 3 then 1 else 3) ∧
    (∀ b, (∑ᶠ a, (sGR a b : ℝ) * if a.1 < 3 then 1 else 3) = sqrt 6 * sqrt 6) ∧
    (∀ a, (∑ᶠ b, (sGpR a b : ℝ) * sqrt 6) = sqrt 6 * if a.1 < 4 then 1 else 2) ∧
    (∀ b, (∑ᶠ a, (sGpR a b : ℝ) * if a.1 < 4 then 1 else 2) = sqrt 6 * sqrt 6) :=
  ⟨fun r b => by cases r <;> fin_cases b <;>
      simp [finsum_eq_sum_of_fintype, Fin.sum_univ_four, sMXE, sGR, sOddMul] <;> omega,
   fun _ a => by
      fin_cases a <;> simp [finsum_eq_sum_of_fintype, Fin.sum_univ_two, sMXE, sGR, mul_comm],
   fun r b => by cases r <;> fin_cases b <;>
      simp [finsum_eq_sum_of_fintype, Fin.sum_univ_six, sMYE, sGpR, sOddMul] <;> omega,
   fun _ a => by fin_cases a <;> simp [finsum_eq_sum_of_fintype, Fin.sum_univ_two, sMYE, sGpR],
   fun a => by
      fin_cases a <;> simp [finsum_eq_sum_of_fintype, Fin.sum_univ_two, sGR, mul_comm]; ring,
   fun b => by fin_cases b <;> simp [finsum_eq_sum_of_fintype, Fin.sum_univ_four, sGR] <;>
      norm_num [mul_self_sqrt],
   fun a => by fin_cases a <;> simp [finsum_eq_sum_of_fintype, Fin.sum_univ_two, sGpR] <;> ring,
   fun b => by fin_cases b <;> simp [finsum_eq_sum_of_fintype, Fin.sum_univ_six, sGpR] <;>
      norm_num [mul_self_sqrt]⟩
private noncomputable def sGP : PrincipalGraphSystem where
  idx := 6; NN := Fin 4; NM := Fin 2; MN := Fin 2; MM := Fin 6; hidx := by norm_num
  rootN := 0; rootM := 0; dNN a := if a.1 < 3 then 1 else 3; dNM _ := sqrt 6
  dMN _ := sqrt 6; dMM a := if a.1 < 4 then 1 else 2
  hd_pos := ⟨fun a => by fin_cases a <;> norm_num, fun _ => by positivity,
    fun _ => by positivity, fun a => by fin_cases a <;> norm_num⟩
  hd_root := ⟨by norm_num, by norm_num⟩; gRight := sGR; gpRight := sGpR; leftEven := sGpR
  leftOdd a b := sGR b a; hfin_gR _ := Set.toFinite _; hfin_gL _ := Set.toFinite _
  hfin_gpR _ := Set.toFinite _; hfin_gpL _ := Set.toFinite _; hfin_leR _ := Set.toFinite _
  hfin_leL _ := Set.toFinite _; hfin_loR _ := Set.toFinite _; hfin_loL _ := Set.toFinite _
  mXEven := sMXE; mXOdd r b := if b.1 = 0 then (sOddMul r).1 else (sOddMul r).2
  mYEven := sMYE; mYOdd r b := if b.1 = 0 then (sOddMul r).1 else (sOddMul r).2
  hmX0 := ⟨rfl, fun _ h => if_neg h⟩; hmY0 := ⟨rfl, fun _ h => if_neg h⟩
  hmX_odd := sGP_aux.1; hmX_even := sGP_aux.2.1; hmY_odd := sGP_aux.2.2.1
  hmY_even := sGP_aux.2.2.2.1; hassoc_even := sGP_aux.2.2.1; hassoc_odd := sGP_aux.2.1
  hdual_even := sGP_aux.2.2.2.1; hdual_odd r := sGP_aux.1 (r + 1)
  hpf_gR := sGP_aux.2.2.2.2.1; hpf_gL := sGP_aux.2.2.2.2.2.1
  hpf_gpR := sGP_aux.2.2.2.2.2.2.1; hpf_gpL := sGP_aux.2.2.2.2.2.2.2
  hpf_leR := sGP_aux.2.2.2.2.2.2.1; hpf_leL := sGP_aux.2.2.2.2.2.2.2
  hpf_loR := sGP_aux.2.2.2.2.2.1; hpf_loL := sGP_aux.2.2.2.2.1
  contra := Equiv.refl _; hcontra _ _ := rfl
private noncomputable def sGD : PrincipalGraphSystem where
  idx := 6; hidx := sGP.hidx; NN := Fin 6; NM := Fin 2; MN := Fin 2; MM := Fin 4
  rootN := 0; rootM := 0; dNN := sGP.dMM; dNM := sGP.dMN; dMN := sGP.dNM; dMM := sGP.dNN
  hd_pos := ⟨sGP.hd_pos.2.2.2, sGP.hd_pos.2.2.1, sGP.hd_pos.2.1, sGP.hd_pos.1⟩
  hd_root := ⟨sGP.hd_root.2, sGP.hd_root.1⟩; gRight := sGpR; gpRight := sGR; leftEven := sGR
  leftOdd a b := sGpR b a; hfin_gR := sGP.hfin_gpR; hfin_gL := sGP.hfin_gpL
  hfin_gpR := sGP.hfin_gR; hfin_gpL := sGP.hfin_gL; hfin_leR := sGP.hfin_gR
  hfin_leL := sGP.hfin_gL; hfin_loR := sGP.hfin_gpL; hfin_loL := sGP.hfin_gpR
  mXEven := sGP.mYEven; mXOdd := sGP.mYOdd; mYEven := sGP.mXEven; mYOdd := sGP.mXOdd
  hmX0 := sGP.hmY0; hmY0 := sGP.hmX0; hmX_odd := sGP.hmY_odd; hmX_even := sGP.hmY_even
  hmY_odd := sGP.hmX_odd; hmY_even := sGP.hmX_even; hassoc_even := sGP.hmX_odd
  hassoc_odd := sGP.hmY_even; hdual_even := sGP.hmX_even
  hdual_odd r := sGP_aux.2.2.1 (r + 1)
  hpf_gR := sGP.hpf_gpR; hpf_gL := sGP.hpf_gpL; hpf_gpR := sGP.hpf_gR; hpf_gpL := sGP.hpf_gL
  hpf_leR := sGP.hpf_gR; hpf_leL := sGP.hpf_gL; hpf_loR := sGP.hpf_gpL; hpf_loL := sGP.hpf_gpR
  contra := Equiv.refl _; hcontra _ _ := rfl
private lemma sGP_sGD_props : sGP.IsPrincipalDepth 3 ∧ sGP.IsDualDepth 4 ∧
  sGP.levelProjectionTrace 0 = 1 / 6 ∧ sGP.levelProjectionTrace 1 = 2 / 3 ∧
  sGP.levelProjectionTrace 2 = 8 / 9 ∧ (∀ k ≥ 3, sGP.levelProjectionTrace k = 1) ∧
  sGD.levelProjectionTrace 0 = 1 / 6 ∧ sGD.levelProjectionTrace 1 = 2 / 3 ∧
  ∀ k ≥ 2, sGD.levelProjectionTrace k = 1 := by
  have hdP : sGP.HasPrincipalDepthLe 3 := ⟨by omega, fun r hr (a : Fin 4) _ => by
      rcases r with _ | s; · omega
      have := (sOddMul_pos s).1; fin_cases a <;> simp [sGP, sMXE] <;> omega,
    fun r hr (b : Fin 2) _ => by
      rcases sOddMul_pos r with ⟨_, h⟩; have := h (by omega); fin_cases b <;> simp [sGP] <;> omega⟩
  have hdpP : sGP.HasDualDepthLe 4 := ⟨by omega, fun r hr (a : Fin 6) _ => by
      rcases r with _ | _ | s <;> try omega
      rcases sOddMul_pos (s + 1) with ⟨_, h⟩; have := h (by omega)
      fin_cases a <;> simp [sGP, sMYE] <;> omega,
    fun r hr (b : Fin 2) _ => by
      rcases sOddMul_pos r with ⟨_, h⟩; have := h (by omega); fin_cases b <;> simp [sGP] <;> omega⟩
  have hP3 : sGP.IsPrincipalDepth 3 := ⟨hdP, fun d₀ hd₀ => not_lt.mp fun _ => by
    simpa [sGP, sOddMul] using hd₀.2.2 0 (by omega) (1 : Fin 2) (by simp [sGP, sOddMul])⟩
  have hP4 : sGP.IsDualDepth 4 := ⟨hdpP, fun d₀ hd₀ => not_lt.mp fun _ => by
    simpa [sGP, sMYE, sOddMul] using hd₀.2.1 1 (by omega) (1 : Fin 6) (by simp [sGP, sMYE, sOddMul])
  ⟩
  refine ⟨hP3, hP4,
    by simp [PrincipalGraphSystem.levelProjectionTrace, finsum_eq_sum_of_fintype,
         Fin.sum_univ_two, Fin.sum_univ_six, sGP, sMYE, sGpR, sOddMul],
    by simp [PrincipalGraphSystem.levelProjectionTrace, finsum_eq_sum_of_fintype,
         Fin.sum_univ_two, sGP, sMXE, sGR, sOddMul]; norm_num,
    by simp [PrincipalGraphSystem.levelProjectionTrace, finsum_eq_sum_of_fintype, Fin.sum_univ_two,
         Fin.sum_univ_six, sGP, sMYE, sGpR, sOddMul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
       norm_num,
    fun k _ => ((((principalGraph_finiteDepth_iff_and_trichotomy sGP).2.2 3 ⟨3, hdP⟩).2 4
      hP3 hP4).1 k).mpr (by omega),
    by simp [PrincipalGraphSystem.levelProjectionTrace, finsum_eq_sum_of_fintype,
         Fin.sum_univ_four, sGD, sGP, sMXE, sGR, sOddMul],
    by simp [PrincipalGraphSystem.levelProjectionTrace, finsum_eq_sum_of_fintype,
         Fin.sum_univ_two, Fin.sum_univ_six, sGD, sGP, sMYE, sGpR, sOddMul]; norm_num,
    fun k _ => ((((principalGraph_finiteDepth_iff_and_trichotomy sGD).2.2 4 ⟨4, hdpP⟩).2 3
      hP4 hP3).1 k).mpr (by omega)⟩

/-- Sharpness of both extreme branches `k_min = d` and `k_min = d - 2` via a concrete index-`6`
`A_4 > C_2` subgroup `II_1` subfactor Jones tower on a single complex Hilbert space `H`:
1. the primal irreducible index-`6` depth-`3` (dual-depth-`4`) `II_1` subfactor `NP ≤ MP 0` admits
   an explicit finite right Pimsner-Popa basis of `(MP 0)' ≤ NP'` in `NP' ∩ MP 3` (matching the
   bonus bound `k ≤ d` at `d = 3`), admits NO finite right Pimsner-Popa basis in `NP' ∩ MP 2`
   (refuting `k ≤ d - 1` in general), satisfies `HasLevelRelCommBasis NP MP eDualP k ↔ 3 ≤ k` for
   all `k : ℕ`, and has canonical slice-projection traces `(1 / 6, 2 / 3, 8 / 9)` at `k = 0, 1, 2`
   and `1` for `k ≥ 3`;
2. its dual irreducible index-`6` depth-`4` (dual-depth-`3`) `II_1` subfactor `ND ≤ MD 0`
   (with `NP = MD 0` and `MP k = MD (k + 1)`) admits an explicit finite right Pimsner-Popa basis of
   `(MD 0)' ≤ ND'` in `ND' ∩ MD 2` (attaining `k_min = d - 2` at `d = 4`), satisfies
   `HasLevelRelCommBasis ND MD eDualD k ↔ 2 ≤ k` for all `k : ℕ`, and has canonical
   slice-projection traces `(1 / 6, 2 / 3)` at `k = 0, 1` and `1` for `k ≥ 2`;
3. concrete principal-graph systems `GP` and `GD` of index `6` verify `GP.IsPrincipalDepth 3`,
   `GP.IsDualDepth 4`, `GD.IsPrincipalDepth 4`, `GD.IsDualDepth 3`, and match every canonical
   slice-projection trace `tr (PP k)` and `tr (PD k)`. -/
theorem exists_subgroup_A4_C2_sharp_bonus_and_lower_bound :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (tr : (H →L[ℂ] H) → ℂ)
      (NsubP NP : VonNeumannAlgebra H) (MP : ℕ → VonNeumannAlgebra H)
      (EP : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)) (eP : ℕ → H →L[ℂ] H)
      (ESubP EDualP : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDualP : H →L[ℂ] H)
      (NsubD ND : VonNeumannAlgebra H) (MD : ℕ → VonNeumannAlgebra H)
      (ED : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)) (eD : ℕ → H →L[ℂ] H)
      (ESubD EDualD : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDualD : H →L[ℂ] H)
      (GP GD : PrincipalGraphSystem),
      NP = MD 0 ∧ (∀ k : ℕ, MP k = MD (k + 1)) ∧
      IsFiniteIndexJonesTower NP MP tr EP eP 6 ∧
      IsDownwardTunnel NsubP NP (MP 0) tr ESubP eDualP 6 ∧
      IsDualCommutantBasicConstruction NP (MP 0) NsubP.commutant (eP 0) 6 EDualP eDualP ∧
      (∀ x : H →L[ℂ] H, x ∈ NP.commutant → x ∈ MP 0 → ∃ c : ℂ, x = c • 1) ∧
      HasLevelRelCommBasis NP MP eDualP 3 ∧
      ¬ HasLevelRelCommBasis NP MP eDualP 2 ∧
      (∀ k : ℕ, HasLevelRelCommBasis NP MP eDualP k ↔ 3 ≤ k) ∧
      (∃ PP : ℕ → H →L[ℂ] H, (∀ k : ℕ, IsCanonicalLevelProjection NP (MP k) eDualP (PP k)) ∧
        tr (PP 0) = (1 : ℂ) / 6 ∧ tr (PP 1) = (2 : ℂ) / 3 ∧ tr (PP 2) = (8 : ℂ) / 9 ∧
        (∀ k : ℕ, 3 ≤ k → PP k = 1 ∧ tr (PP k) = 1) ∧
        (∀ k : ℕ, tr (PP k) = ((GP.levelProjectionTrace k : ℝ) : ℂ))) ∧
      IsFiniteIndexJonesTower ND MD tr ED eD 6 ∧
      IsDownwardTunnel NsubD ND (MD 0) tr ESubD eDualD 6 ∧
      IsDualCommutantBasicConstruction ND (MD 0) NsubD.commutant (eD 0) 6 EDualD eDualD ∧
      (∀ x : H →L[ℂ] H, x ∈ ND.commutant → x ∈ MD 0 → ∃ c : ℂ, x = c • 1) ∧
      HasLevelRelCommBasis ND MD eDualD 2 ∧
      ¬ HasLevelRelCommBasis ND MD eDualD 1 ∧
      (∀ k : ℕ, HasLevelRelCommBasis ND MD eDualD k ↔ 2 ≤ k) ∧
      (∃ PD : ℕ → H →L[ℂ] H, (∀ k : ℕ, IsCanonicalLevelProjection ND (MD k) eDualD (PD k)) ∧
        tr (PD 0) = (1 : ℂ) / 6 ∧ tr (PD 1) = (2 : ℂ) / 3 ∧
        (∀ k : ℕ, 2 ≤ k → PD k = 1 ∧ tr (PD k) = 1) ∧
        (∀ k : ℕ, tr (PD k) = ((GD.levelProjectionTrace k : ℝ) : ℂ))) ∧
      GP.idx = 6 ∧ GP.IsPrincipalDepth 3 ∧ GP.IsDualDepth 4 ∧
      GD.idx = 6 ∧ GD.IsPrincipalDepth 4 ∧ GD.IsDualDepth 3 := by
  rcases sTower_base 1 with ⟨hTP, hirrP⟩; rcases sTower_base 0 with ⟨hTD, hirrD⟩
  have hTunP := sPrimal_tunnel; have hTunD := sDual_tunnel
  rcases sGP_sGD_props with ⟨hP3, hP4, hgP0, hgP1, hgP2, hgPk, hgD0, hgD1, hgDk⟩
  rcases tunnel_induces_dualBasicConstruction hTP hTunP with ⟨EDualP, _, hDualP, _⟩
  rcases tunnel_induces_dualBasicConstruction hTD hTunD with ⟨EDualD, _, hDualD, _⟩
  rcases sPrimal_basis36 with ⟨muP, hbasP, hmemP⟩; rcases sDual_basis8 with ⟨muD, hbasD, hmemD⟩
  rcases sPrimal_PP1 with ⟨PP1, hPP1, hPP1t⟩; rcases sPrimal_PP2 with ⟨PP2, hPP2, hPP2t⟩
  rcases sDual_PD1 with ⟨PD1, hPD1, hPD1t⟩
  have hcan0 {N M0 : VonNeumannAlgebra (L2 SIdx)} {e0 : SOp} (hs : star e0 = e0)
      (hi : e0 * e0 = e0) (hr : ∀ x ∈ N.commutant, x ∈ M0 → ∃ c : ℂ, x = c • 1) :
      IsCanonicalLevelProjection N M0 e0 e0 :=
    ⟨hs, hi, ⟨1, fun _ => 1, fun _ => ⟨one_mem_vna _, one_mem_vna _⟩, by simp⟩,
      fun x hxN hxM => by rcases hr x hxN hxM with ⟨c, rfl⟩; simp [hi]⟩
  have hcanP0 := hcan0 hTunP.2.2.1.2.2.2.1 hTunP.2.2.1.2.2.2.2.1 hirrP
  have hcanD0 := hcan0 hTunD.2.2.1.2.2.2.1 hTunD.2.2.1.2.2.2.2.1 hirrD
  have htr1 : sTr 1 = 1 := hTP.2.2.2.1.1
  have htrP0 : sTr (sEj 1) = 1 / 6 := by simpa [htr1] using hTunP.2.2.2.2.1 1 (one_mem_vna _)
  have htrD0 : sTr (sEj 0) = 1 / 6 := by simpa [htr1] using hTunD.2.2.2.2.1 1 (one_mem_vna _)
  have hfl {t m n k : ℕ} {f : Fin n → SOp} (hb : IsRightPimsnerPopaBasis (sA (t + 1)).commutant
      (sEj t) f) (hm : ∀ i, f i ∈ (sA (t + 1)).commutant ∧ f i ∈ sA m) (hk : m ≤ t + 2 + k) :
      HasLevelRelCommBasis (sA (t + 1)) (fun k => sA (t + 2 + k)) (sEj t) k ∧
        IsCanonicalLevelProjection (sA (t + 1)) (sA (t + 2 + k)) (sEj t) 1 :=
    have h i := And.intro (hm i).1 (sA_mono hk (hm i).2)
    ⟨⟨n, f, hb, h⟩, star_one _, mul_one 1, ⟨n, f, h, hb.2.symm⟩, fun _ _ _ => one_mul _⟩
  let PP : ℕ → SOp | 0 => sEj 1 | 1 => PP1 | 2 => PP2 | _ + 3 => 1
  let PD : ℕ → SOp | 0 => sEj 0 | 1 => PD1 | _ + 2 => 1
  have hnb {t k : ℕ} {P : SOp} (hc : IsCanonicalLevelProjection (sA (t + 1)) (sA (t + 2 + k))
      (sEj t) P) (ht : sTr P ≠ 1) : ¬ HasLevelRelCommBasis (sA (t + 1)) (fun j => sA (t + 2 + j))
      (sEj t) k := canonical_proj_noBasis htr1 hc.2.2.2 ht
  have hPiff : ∀ k, HasLevelRelCommBasis (sA 2) (fun k => sA (1 + 2 + k)) (sEj 1) k ↔ 3 ≤ k := by
    rintro (_ | _ | _ | k); exacts [iff_of_false (hnb hcanP0 (by norm_num [htrP0])) (by omega),
      iff_of_false (hnb hPP1 (by norm_num [hPP1t])) (by omega),
      iff_of_false (hnb hPP2 (by norm_num [hPP2t])) (by omega),
      iff_of_true (hfl hbasP hmemP (by omega)).1 (by omega)]
  have hDiff : ∀ k, HasLevelRelCommBasis (sA 1) (fun k => sA (0 + 2 + k)) (sEj 0) k ↔ 2 ≤ k := by
    rintro (_ | _ | k); exacts [iff_of_false (hnb hcanD0 (by norm_num [htrD0])) (by omega),
      iff_of_false (hnb hPD1 (by norm_num [hPD1t])) (by omega),
      iff_of_true (hfl hbasD hmemD (by omega)).1 (by omega)]
  refine ⟨L2 SIdx, inferInstance, inferInstance, inferInstance, sTr,
    sA 1, sA 2, fun k => sA (3 + k), fun k => sE (2 + k), fun k => sEj (2 + k),
    sE 1, EDualP, sEj 1,
    sA 0, sA 1, fun k => sA (2 + k), fun k => sE (1 + k), fun k => sEj (1 + k),
    sE 0, EDualD, sEj 0, sGP, sGD, rfl, fun k => congr_arg sA (by omega),
    hTP, hTunP, hDualP, hirrP, (hPiff 3).mpr le_rfl, by simp [hPiff], hPiff,
    ⟨PP, by rintro (_ | _ | _ | k); exacts [hcanP0, hPP1, hPP2, (hfl hbasP hmemP (by omega)).2],
      htrP0, hPP1t, hPP2t, fun k hk => by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact ⟨rfl, htr1⟩,
      by rintro (_ | _ | _ | k)
         exacts [by simp [PP, htrP0, hgP0], by simp [PP, hPP1t, hgP1], by simp [PP, hPP2t, hgP2],
           by simp [PP, htr1, hgPk (k + 3) (by omega)]]⟩,
    hTD, hTunD, hDualD, hirrD, (hDiff 2).mpr le_rfl, by simp [hDiff], hDiff,
    ⟨PD, by rintro (_ | _ | k); exacts [hcanD0, hPD1, (hfl hbasD hmemD (by omega)).2],
      htrD0, hPD1t, fun k hk => by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact ⟨rfl, htr1⟩,
      by rintro (_ | _ | k)
         exacts [by simp [PD, htrD0, hgD0], by simp [PD, hPD1t, hgD1],
           by simp [PD, htr1, hgDk (k + 2) (by omega)]]⟩,
    rfl, hP3, hP4, rfl, hP4, hP3⟩
end SubgroupA4C2
end Mathoverflow322569

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322569.main) :=
  Mathoverflow322569.not_mathoverflow_322569

end
