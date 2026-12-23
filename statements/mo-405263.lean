import Mathlib.Data.Finsupp.SMul
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Schauder Basis in the Arens-Eells Space (MO 405263)

We formalize the Arens-Eells (Lipschitz-free) space `AE(X)` over a pointed metric space `(X, d, e)`
and its dual `Lip_0(X)` directly from first principles:

1. Exact Arens-Eells norm `‖m‖_AE = inf { ∑ |a_i| d(p_i, q_i) : m = ∑ a_i (δ_{p_i} - δ_{q_i}) }`,
   norm axioms (nonnegativity, absolute homogeneity, subadditivity, definiteness), exact isometry
   `‖m_{p,q}‖_AE = d(p, q)`, and exact `AE(X)^* ≅ Lip_0(X)` duality.
2. Cycle obstruction showing that the naive system of all-pairs elementary molecules over any
   3-point configuration admits no biorthogonal functional family.
3. Explicit monotone 1-unconditional Schauder basis `{u_i}` of normalized elementary molecules
   and biorthogonal Lipschitz coordinate functionals `{v_j}` on the infinite compact metric space
   `K = {0} ∪ {1 / (n + 1) : n ∈ ℕ} ⊂ ℝ`, with exact `ℓ¹`-isometry, strong partial-sum convergence,
   projection norm bound `‖P_N m‖_AE ≤ ‖m‖_AE`, and uniqueness of Schauder coefficients.
-/

namespace OMA.S_mo_405263

open scoped BigOperators

/-- A finite molecule on `X`: a finitely supported real-valued function with zero total mass. -/
abbrev Molecule (X : Type*) := { m : X →₀ ℝ // m.sum (fun _ c => c) = 0 }

/-- The elementary molecule `m_{p,q} = δ_p - δ_q`. -/
noncomputable def elemMol {X : Type*} (p q : X) : Molecule X :=
  ⟨Finsupp.single p (1 : ℝ) - Finsupp.single q (1 : ℝ), by
    classical
    rw [sub_eq_add_neg, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    rw [Finsupp.sum_neg_index (fun _ => rfl)]
    simp⟩

/-- Scalar multiplication on finite molecules. -/
noncomputable def smulMol {X : Type*} (a : ℝ) (m : Molecule X) : Molecule X :=
  ⟨a • m.1, by
    rw [Finsupp.sum_smul_index' (fun _ => rfl)]
    simpa [← Finset.mul_sum, Finsupp.sum] using congrArg (a * ·) m.2⟩

/-- Addition of finite molecules. -/
noncomputable def addMol {X : Type*} (m₁ m₂ : Molecule X) : Molecule X :=
  ⟨m₁.1 + m₂.1, by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), m₁.2, m₂.2, add_zero]⟩

/-- Subtraction of finite molecules. -/
noncomputable def subMol {X : Type*} (m₁ m₂ : Molecule X) : Molecule X :=
  addMol m₁ (smulMol (-1) m₂)

/-- The zero molecule. -/
def zeroMol (X : Type*) : Molecule X :=
  ⟨0, by simp⟩

/-- Molecule represented by a finite list `[(a_i, p_i, q_i)]` as `∑ a_i m_{p_i, q_i}`. -/
noncomputable def molOfList {X : Type*} : List (ℝ × X × X) → Molecule X
  | [] => zeroMol X
  | (a, p, q) :: rest => addMol (smulMol a (elemMol p q)) (molOfList rest)

/-- Total transport cost `∑ |a_i| d(p_i, q_i)` of a molecular representation. -/
def listCost {X : Type*} [PseudoMetricSpace X] : List (ℝ × X × X) → ℝ
  | [] => 0
  | (a, p, q) :: rest => |a| * dist p q + listCost rest

/-- The Arens-Eells norm `‖m‖_AE = inf { ∑ |a_i| d(p_i, q_i) : m = ∑ a_i m_{p_i, q_i} }`. -/
noncomputable def aeNorm {X : Type*} [PseudoMetricSpace X] (m : Molecule X) : ℝ :=
  sInf { c : ℝ | ∃ L : List (ℝ × X × X), molOfList L = m ∧ listCost L = c }

/-- A function `f : X → ℝ` is in `Lip_0(X, e)` with Lipschitz constant bound `L`. -/
def IsLip0 {X : Type*} [PseudoMetricSpace X] (e : X) (L : ℝ) (f : X → ℝ) : Prop :=
  f e = 0 ∧ 0 ≤ L ∧ ∀ x y : X, |f x - f y| ≤ L * dist x y

/-- Duality pairing `⟨f, m⟩ = ∑_x m(x) f(x)` between `Lip_0(X)` and `Molecule X`. -/
def pairing {X : Type*} (f : X → ℝ) (m : Molecule X) : ℝ :=
  m.1.sum (fun x c => c * f x)

/-- Real-valued realization of the compact metric space `K = {0} ∪ {1 / (n + 1) : n ∈ ℕ}`. -/
noncomputable def harmonicVal : Option ℕ → ℝ
  | none => 0
  | some n => (1 : ℝ) / ((n : ℝ) + 1)

/-- The canonical infinite compact pointed metric space `K = {0} ∪ {1 / (n + 1) : n ∈ ℕ}`
with base point `none` (representing `0`). -/
abbrev HarmonicCompact := Option ℕ

noncomputable instance : MetricSpace HarmonicCompact :=
  MetricSpace.induced harmonicVal (by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some m =>
        exfalso
        have hpos : (0 : ℝ) < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
        dsimp [harmonicVal] at h
        linarith
    | some n =>
      cases y with
      | none =>
        exfalso
        have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        dsimp [harmonicVal] at h
        linarith
      | some m =>
        dsimp [harmonicVal] at h
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        have hm : (m : ℝ) + 1 ≠ 0 := by positivity
        have heq : (n : ℝ) + 1 = (m : ℝ) + 1 := by
          field_simp at h
          linarith
        have hnm : (n : ℝ) = (m : ℝ) := by linarith
        exact congrArg some (Nat.cast_injective hnm)) inferInstance

/-- Normalized consecutive elementary molecule `u_i = (x_i - x_{i+1})⁻¹ (δ_{x_i} - δ_{x_{i+1}})`
on `HarmonicCompact`. -/
noncomputable def basisMol (i : ℕ) : Molecule HarmonicCompact :=
  smulMol (((i : ℝ) + 1) * ((i : ℝ) + 2)) (elemMol (some i) (some (i + 1)))

/-- Biorthogonal `1`-Lipschitz coordinate functional `v_j ∈ Lip_0(K)` dual to `u_j`. -/
noncomputable def dualFunc (j : ℕ) : HarmonicCompact → ℝ
  | none => 0
  | some i =>
    if i ≤ j then (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) else 0

/-- Finite linear combination `∑_{i < N} c_i u_i` of basis molecules. -/
noncomputable def basisLinComb (c : ℕ → ℝ) : ℕ → Molecule HarmonicCompact
  | 0 => zeroMol HarmonicCompact
  | N + 1 => addMol (basisLinComb c N) (smulMol (c N) (basisMol N))

/-- The `N`-th Schauder partial-sum projection `P_N(m) = ∑_{i < N} ⟨v_i, m⟩ u_i`. -/
noncomputable def schauderProj (N : ℕ) (m : Molecule HarmonicCompact) : Molecule HarmonicCompact :=
  basisLinComb (fun i => pairing (dualFunc i) m) N

/-- Main theorem for MO 405263: Arens-Eells norm and `Lip_0` duality, all-pairs cycle obstruction,
and explicit monotone `1`-unconditional Schauder basis of elementary molecules on the infinite
compact metric space `K = {0} ∪ {1 / (n + 1) : n ∈ ℕ}`. -/
theorem main :
    (∀ (X : Type) [MetricSpace X] (e : X) (m m₁ m₂ : Molecule X) (a : ℝ) (p q : X),
      0 ≤ aeNorm m ∧
      (aeNorm m = 0 ↔ m = zeroMol X) ∧
      aeNorm (smulMol a m) = |a| * aeNorm m ∧
      aeNorm (addMol m₁ m₂) ≤ aeNorm m₁ + aeNorm m₂ ∧
      aeNorm (elemMol p q) = dist p q ∧
      ∀ (L : ℝ) (f : X → ℝ),
        IsLip0 e L f ↔ (f e = 0 ∧ 0 ≤ L ∧ ∀ w : Molecule X, |pairing f w| ≤ L * aeNorm w)) ∧
    (∀ (X : Type) (p₀ p₁ p₂ : X),
      addMol (addMol (elemMol p₀ p₁) (elemMol p₁ p₂)) (elemMol p₂ p₀) = zeroMol X ∧
      ¬ ∃ f : X → ℝ,
        pairing f (elemMol p₀ p₁) = 1 ∧
        pairing f (elemMol p₁ p₂) = 0 ∧
        pairing f (elemMol p₂ p₀) = 0) ∧
    IsCompact (Set.range harmonicVal) ∧
    (∀ i j : ℕ,
      aeNorm (basisMol i) = 1 ∧
      IsLip0 (none : HarmonicCompact) 1 (dualFunc j) ∧
      pairing (dualFunc j) (basisMol i) = if i = j then 1 else 0) ∧
    (∀ (c : ℕ → ℝ) (N : ℕ),
      aeNorm (basisLinComb c N) = ∑ i ∈ Finset.range N, |c i|) ∧
    (∀ (m : Molecule HarmonicCompact),
      (∀ N : ℕ, schauderProj N (schauderProj N m) = schauderProj N m ∧
        aeNorm (schauderProj N m) ≤ aeNorm m) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, aeNorm (subMol m (schauderProj N m)) < ε) ∧
      (∀ c : ℕ → ℝ,
        (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, aeNorm (subMol m (basisLinComb c N)) < ε) →
        ∀ j : ℕ, c j = pairing (dualFunc j) m)) := by
  sorry

end OMA.S_mo_405263
