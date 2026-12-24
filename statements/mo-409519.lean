import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Does the first cohomology of the Hodge bundle over M_{g,n} vanish?

Source: https://mathoverflow.net/questions/409519 (Huge Bird)
Credit: @Cameron-Lyons (Codex)

No. The counterexample is the open moduli stack of smooth complex
curves with (g,n) = (2,1). We use coherent sheaf cohomology with the
usual Hodge bundle E, fiber H⁰(C,ω_C). On the coarse space take the
pushforward from the stack. This gives the same cohomology by tameness.
The first cohomology in this example is even infinite dimensional.

Here is the Čech and descent description of this specific cohomology
group used in the theorem. These geometric identifications explain the
translation. The formal calculation starts with the coordinate atlas.

* The forgetful map π : M_{2,1} → M₂ is the universal proper curve
  and the pointed Hodge bundle is π*E. M₂ has exact global sections on
  quasi-coherent sheaves. Indeed the smooth genus-two curves are the
  double covers with six distinct branch points. Ordering the six
  points gives a μ₂-gerbe over M_{0,6} (normalize three points to
  0,1,∞ and take the standard double cover). This base is affine, and
  μ₂ and the group of permutations have exact invariants over ℂ.
  Equivalently use Vistoli's affine binary sextic presentation of M₂,
  as in https://arxiv.org/abs/2311.12122 .
* Hence by Leray and the projection formula the requested H¹ is the
  space of global sections of R¹π_*O ⊗ E on M₂. By relative duality
  this is the space of sections of End(E). We calculate with a smooth
  atlas in which the ordered branch points are finite but otherwise
  arbitrary. Its coordinate algebra consists of polynomials in the
  points with the pairwise differences inverted. Pointwise evaluation
  is faithful because the atlas and its overlaps are smooth over ℂ.
* Above this atlas the curve has two affine charts, y² = ∏(x-bᵢ)
  and (y/x³)² = ∏(1-bᵢ/x). Sections of π*E on the overlap are pairs
  of finite Laurent sums in x with multipliers 1 and y, in the frame
  ω = (x dx/y, dx/y). The regular cochains are those with coefficients
  in the coordinate algebra. The two chart images have exponents ≥ 0
  on the first chart, and ≤ 0 and ≤ -3 respectively on the second.
  The sum of these images gives exactly the boundaries below.
* For the Serre pairing multiply by each frame differential and trace
  to the x-line. Terms without y have trace zero. For the y terms
  take the coefficient of dx/x after cancelling y. This selects
  exponents -2 and -1 with the same nonzero factor 2, which we
  divide out. The resulting matrix has row i equal to the coordinates
  of the image of ωᵢ. This is project below.
* Two such double covers are isomorphic precisely via a fractional
  linear transformation of the base carrying the six points to one
  another as sets. The lift sends y to a nonzero scalar times
  y/(cx+d)³, so the pullback of the ordered frame is Aω up to a
  common scalar. For row coordinates this says M(new) A = A M(old).
  Both choices of lift give the same test. Thus cocycles modulo
  boundaries, written H1 below, implements exactly the global section
  condition on the relative cohomology classes.

The proof gives a complete matrix description of this quotient and
independent classes, the powers of a symmetrized squared cross-ratio
times the identity.
-/

namespace OMA.S_mo_409519
noncomputable section
open scoped Classical

/-- Ordered distinct finite branch points of a smooth binary sextic. -/
abbrev Base := {b : Fin 6 → ℂ // Function.Injective b}
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
abbrev Perm := Equiv.Perm (Fin 6)

/-- The regular functions on the configuration space. The generators
are the coordinates and inverses of pairwise differences. -/
def functions : Subalgebra ℂ (Base → ℂ) :=
  Algebra.adjoin ℂ (Set.range (fun i : Fin 6 => fun x : Base => x.val i) ∪
    Set.range (fun ij : Fin 6 × Fin 6 => fun x : Base => (x.val ij.1 - x.val ij.2)⁻¹))

def denominator (A : Two) (z : ℂ) : ℂ := A 1 0 * z + A 1 1

def changeFrame (x y : Base) (A : Two) (σ : Perm) : Prop :=
  A.det ≠ 0 ∧ ∀ i, denominator A (x.val i) ≠ 0 ∧
    y.val (σ i) * denominator A (x.val i) = A 0 0 * x.val i + A 0 1

/-- The regular invariant used for producing classes. -/
def term (x : Base) (σ : Perm) : ℂ :=
  ((x.val (σ 0) - x.val (σ 1)) * (x.val (σ 2) - x.val (σ 3)) /
    ((x.val (σ 0) - x.val (σ 2)) * (x.val (σ 1) - x.val (σ 3)))) ^ 2

def invariant (x : Base) : ℂ := ∑ σ : Perm, term x σ

/-- An overlap cochain in the two Hodge coordinates. The two components
multiply 1 and y in y² = ∏(x-bᵢ). Integer indices are Laurent powers of x. -/
abbrev Vec := Fin 2 → Base → ℂ
abbrev Cochain := (ℤ →₀ Vec) × (ℤ →₀ Vec)

/-- Coefficients of a regular cochain on the ordered family. -/
def regular : Submodule ℂ Cochain where
  carrier := {w | ∀ (n : ℤ) (i : Fin 2), w.1 n i ∈ functions ∧ w.2 n i ∈ functions}
  zero_mem' := by
    intro n i
    exact ⟨functions.zero_mem, functions.zero_mem⟩
  add_mem' := by
    intro w z hw hz n i
    exact ⟨functions.add_mem (hw n i).1 (hz n i).1, functions.add_mem (hw n i).2 (hz n i).2⟩
  smul_mem' := by
    intro a w hw n i
    exact ⟨functions.toSubmodule.smul_mem a (hw n i).1,
      functions.toSubmodule.smul_mem a (hw n i).2⟩

/-- Exponent condition on the affine x-chart. -/
def firstPatch : Submodule ℂ Cochain where
  carrier := {w | ∀ n : ℤ, n < 0 → w.1 n = 0 ∧ w.2 n = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy n hn
    simp [(hx n hn).1, (hy n hn).1, (hx n hn).2, (hy n hn).2]
  smul_mem' := by
    intro a x hx n hn
    simp [(hx n hn).1, (hx n hn).2]

/-- Exponent condition on the affine chart with coordinates x⁻¹ and y/x³. -/
def secondPatch : Submodule ℂ Cochain where
  carrier := {w | ∀ n : ℤ, (0 < n → w.1 n = 0) ∧ (-3 < n → w.2 n = 0)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy n
    constructor
    · intro h
      simp [(hx n).1 h, (hy n).1 h]
    · intro h
      simp [(hx n).2 h, (hy n).2 h]
  smul_mem' := by
    intro a x hx n
    constructor
    · intro h
      simp [(hx n).1 h]
    · intro h
      simp [(hx n).2 h]

def boundaries : Submodule ℂ Cochain := (regular ⊓ firstPatch) ⊔ (regular ⊓ secondPatch)

/-- Endomorphism matrix in the frame x dx/y, dx/y. Its rows come
from the dual classes of y/x² and y/x by relative duality. -/
def project : Cochain →ₗ[ℂ] (Base → Two) where
  toFun w x := Matrix.of fun i j => w.2 ((i.val : ℤ) - 2) j x
  map_add' := by
    intro u v
    ext x i j
    simp
  map_smul' := by
    intro a u
    ext x i j
    simp

/-- Classes agreeing on the overlaps of the ordered branch atlas.
Scalar ambiguities of the lift to y cancel in the conjugation formula. -/
def descent : Submodule ℂ Cochain where
  carrier := {w | ∀ (x y : Base) (A : Two) (σ : Perm), changeFrame x y A σ →
    project w y * A = A * project w x}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv x y A σ h
    simp only [map_add, Pi.add_apply, add_mul, mul_add, hu x y A σ h, hv x y A σ h]
  smul_mem' := by
    intro a u hu x y A σ h
    simp only [map_smul, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, hu x y A σ h]

def cocycles : Submodule ℂ Cochain := regular ⊓ descent

/-- The image of regular descending cocycles modulo the Čech boundaries. -/
def H1 : Submodule ℂ (Cochain ⧸ boundaries) := cocycles.map boundaries.mkQ

theorem main :
    boundaries = regular ⊓ LinearMap.ker project ∧
    (∀ M : Base → Two,
      (∃ w ∈ cocycles, project w = M) ↔
      (∀ i j, (fun x => M x i j) ∈ functions) ∧
      (∀ (x y : Base) (A : Two) (σ : Perm), changeFrame x y A σ → M y * A = A * M x)) ∧
    invariant ∈ functions ∧ (Set.range invariant).Infinite ∧
    (∀ (x y : Base) (A : Two) (σ : Perm), changeFrame x y A σ → invariant x = invariant y) ∧
    (∃ c : ℕ → Cochain,
      (∀ n, c n ∈ cocycles ∧ ∀ x, project (c n) x = invariant x ^ n • (1 : Two)) ∧
      LinearIndependent ℂ (fun n => boundaries.mkQ (c n))) ∧
    Nontrivial ↥H1 ∧ ¬Module.Finite ℂ ↥H1 := by
  sorry

end
end OMA.S_mo_409519
