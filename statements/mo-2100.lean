import Mathlib

/-!
# The hyperfinite II₁ factor as a final coalgebra

Source: https://mathoverflow.net/questions/2100
Credit: @Cameron-Lyons

David Corfield asks for a coalgebraic characterization analogous to
Freyd's interval. His follow-up at https://mathoverflow.net/questions/5190
suggests the functor X ↦ M₂(X). Greg Kuperberg suggests considering
completely positive maps in his answer to the original question.

We use complex unital operator spaces with a distinguished scalar state
presented in a product of dyadic matrix algebras. A frame is a presentation
by linear maps into these matrices, with the zeroth coordinate giving the
state. Admissibility means a faithful unital presentation with bounded
coordinates on each element. We allow subspaces without assuming norm
closure. Arrows are unital state-preserving complete contractions.
On doubling a space we use the normalized matrix trace on the new bit.
The added scalar coordinate does not enlarge the norms, being a normalized
partial trace of the first matrix coordinate.

The object R is the tracial infinite tensor product in finite coordinates.
The theorem includes the identification of its unit ball with the weak
closure of the finite left regular actions. In the tracial construction
a dense set of vectors is the union of the finite matrix algebras. Any
pair of those vectors lives at one common finite stage. On contractions
their matrix coefficients determine weak operator convergence. Thus the
closure in tracialModel uses exactly the bounded weak operator topology.
Equivalently, it gives the unit ball of the factor by Kaplansky density.
For the construction see A. Ioana, Von Neumann algebras, §11,
https://mathweb.ucsd.edu/~aioana/von%20Neumann%20algebras.pdf#page=28 .

The final coalgebra map splits off the first matrix bit. The universal
property holds for every admissible source and every coalgebra structure
on it. The theorem also gives a two-sided inverse in this category.
-/

namespace OMA.S_mo_2100
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set
universe u v

abbrev Bit := Fin 2

/-- Binary words, with the first bit on the outside. -/
def Ix : ℕ → Type
  | 0 => Unit
  | n+1 => Bit × Ix n

instance ixFin : (n : ℕ) → Fintype (Ix n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd Bit (Ix n) inferInstance (ixFin n)

instance ixDec : (n : ℕ) → DecidableEq (Ix n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => @instDecidableEqProd Bit (Ix n) inferInstance (ixDec n)

def snoc : ∀ n, Ix n → Bit → Ix (n+1)
  | 0, _, b => (b,())
  | n+1, i, b => (i.1,snoc n i.2 b)

abbrev Level (n : ℕ) := Matrix (Ix n) (Ix n) ℂ
abbrev Family := ∀ n, Level n
abbrev Block (X : Type*) := Bit → Bit → X

def avg (z w : ℂ) : ℂ := (z + w) / 2

/-- Normalized partial trace on the last bit. -/
def trim (n : ℕ) (a : Level (n+1)) : Level n :=
  Matrix.of fun i j =>
    avg (a (snoc n i 0) (snoc n j 0)) (a (snoc n i 1) (snoc n j 1))

/-- The finite tensor factors are included by tensoring on the right
with the identity. -/
def localFamily (x : Family) : Prop :=
  ∃ m, ∀ n ≥ m, ∀ (i j : Ix n) (a b : Bit),
    x (n+1) (snoc n i a) (snoc n j b) = if a = b then x n i j else 0

def coherent (x : Family) : Prop := ∀ n, trim n (x (n+1)) = x n

def boundedBy (c : ℝ) (x : Family) : Prop := ∀ n, ‖x n‖ ≤ c

def tr (x : Family) : ℂ := x 0 () ()

def corner (x : Family) (a b : Bit) : Family :=
  fun n => Matrix.of fun i j => x (n+1) (a,i) (b,j)

def combine (x : Block Family) : Family
  | 0 => Matrix.of fun _ _ => avg (tr (x 0 0)) (tr (x 1 1))
  | n+1 => Matrix.of fun i j => x i.1 j.1 n i.2 j.2

variable {X : Type u} [AddCommGroup X] [Module ℂ X]
variable {Y : Type v} [AddCommGroup Y] [Module ℂ Y]

/-- A presentation by finite matrix coordinates. The zeroth coordinate
is the distinguished scalar state. -/
structure Frame (X : Type*) [AddCommGroup X] [Module ℂ X] where
  unit : X
  obs : X →ₗ[ℂ] Family

def admissible (S : Frame X) : Prop :=
  S.obs S.unit = 1 ∧ Function.Injective S.obs ∧ ∀ x, ∃ c : ℝ, boundedBy c (S.obs x)

def atLevel (S : Frame X) {ι : Type} (z : ι → ι → X) (n : ℕ) :
    Matrix (ι × Ix n) (ι × Ix n) ℂ :=
  Matrix.of fun i j => S.obs (z i.1 j.1) n i.2 j.2

/-- The morphisms preserve the unit and the scalar state, and contract
all finite matrix norms (the supremum of the coordinate norms). -/
def arrow (S : Frame X) (T : Frame Y) (f : X →ₗ[ℂ] Y) : Prop :=
  f S.unit = T.unit ∧
  (∀ x, tr (T.obs (f x)) = tr (S.obs x)) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (z : ι → ι → X) (c : ℝ),
    (∀ n, ‖atLevel S z n‖ ≤ c) →
    ∀ n, ‖atLevel T (fun i j => f (z i j)) n‖ ≤ c

/-- Entrywise amplification on arrows. -/
def amp (f : X →ₗ[ℂ] Y) : Block X →ₗ[ℂ] Block Y where
  toFun x i j := f (x i j)
  map_add' := by intro x y; funext i j; exact map_add f _ _
  map_smul' := by intro c x; funext i j; exact map_smul f _ _

def combineL : Block Family →ₗ[ℂ] Family where
  toFun := combine
  map_add' := by
    intro x y
    funext n
    cases n with
    | zero =>
      ext i j
      change avg (tr (x 0 0) + tr (y 0 0)) (tr (x 1 1) + tr (y 1 1)) =
        avg (tr (x 0 0)) (tr (x 1 1)) + avg (tr (y 0 0)) (tr (y 1 1))
      unfold avg
      ring
    | succ => rfl
  map_smul' := by
    intro c x
    funext n
    cases n with
    | zero =>
      ext i j
      change avg (c * tr (x 0 0)) (c * tr (x 1 1)) =
        c * avg (tr (x 0 0)) (tr (x 1 1))
      unfold avg
      ring
    | succ => rfl

/-- Tensor with a qubit. The state after doubling is the normalized
two by two trace applied to the old state entrywise. -/
def double (S : Frame X) : Frame (Block X) where
  unit a b := if a = b then S.unit else 0
  obs := combineL.comp (amp S.obs)

def isFinal (S : Frame X) (out : X →ₗ[ℂ] Block X) : Prop :=
  admissible S ∧ arrow S (double S) out ∧
    ∀ {Z : Type v} [AddCommGroup Z] [Module ℂ Z] (T : Frame Z), admissible T →
    ∀ a : Z →ₗ[ℂ] Block Z, arrow T (double T) a →
    ∃! f : Z →ₗ[ℂ] X, arrow T S f ∧ out.comp f = (amp f).comp a

/-- The bounded matrix martingale realization of the tracial infinite
tensor product of two by two matrices. -/
def martingales : Submodule ℂ Family where
  carrier := {x | coherent x ∧ ∃ c, boundedBy c x}
  zero_mem' := by
    refine ⟨?_,0,fun n => ?_⟩
    · intro n
      ext i j
      simp [trim,avg]
    · simp
  add_mem' := by
    rintro x y ⟨hx,c,hc⟩ ⟨hy,d,hd⟩
    refine ⟨?_,c+d,fun n => (norm_add_le _ _).trans (add_le_add (hc n) (hd n))⟩
    intro n
    rw [Pi.add_apply,Pi.add_apply,← hx n,← hy n]
    ext i j
    simp only [trim,Matrix.of_apply,Matrix.add_apply,avg]
    ring
  smul_mem' := by
    rintro c x ⟨hx,d,hd⟩
    refine ⟨?_,‖c‖ * d,fun n => (norm_smul_le c (x n)).trans
      (mul_le_mul_of_nonneg_left (hd n) (norm_nonneg _))⟩
    intro n
    rw [Pi.smul_apply,Pi.smul_apply,← hx n]
    ext i j
    simp only [trim,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,avg]
    ring

abbrev R := ↥martingales

/-- The tracial tower, with the actual finite matrix observations.
No additional coordinates or tests can be chosen. -/
def isTower (S : Frame R) : Prop :=
  S.obs = martingales.subtype ∧ admissible S

def locallyGenerated : Prop :=
  {x : Family | coherent x ∧ boundedBy 1 x} =
    closure {x : Family | coherent x ∧ boundedBy 1 x ∧ localFamily x}

/-- A pair of vectors from the local tracial Hilbert space can always
be written as matrices A,B at one common finite stage. -/
abbrev WeakCoordinates := ∀ n, Level n → Level n → ℂ

def pairing (n : ℕ) (A x B : Level n) : ℂ :=
  Matrix.trace (star A * (x * B)) / (2 : ℂ)^n

def matrixElements (x : Family) : WeakCoordinates :=
  fun n A B => pairing n A (x n) B

def doublesFrom (k : ℕ) (T : Family) : Prop :=
  ∀ n ≥ k, ∀ (i j : Ix n) (a b : Bit),
    T (n+1) (snoc n i a) (snoc n j b) = if a = b then T n i j else 0

/-- The matrix coefficients of left multiplication by finite contractions
in the tracial representation. At stage m all three matrices have been
embedded in the same matrix algebra. No coherence assumptions at levels
below the starting stage k are made on T. -/
def finiteLeft : Set WeakCoordinates :=
  {y | ∃ (k : ℕ) (T : Family), doublesFrom k T ∧ ‖T k‖ ≤ 1 ∧
    ∀ (n : ℕ) (A B : Family), doublesFrom n A → doublesFrom n B →
      ∀ m ≥ max n k, y n (A n) (B n) = pairing m (A m) (T m) (B m)}

/-- Matrix entries for pairs of local vectors determine the weak operator
topology on a bounded ball. Identify the bounded martingales bijectively
with the weak closure of the finite left regular actions. -/
def tracialModel : Prop :=
  Set.BijOn matrixElements {x : Family | coherent x ∧ boundedBy 1 x} (closure finiteLeft)

/-- Doubling is an endofunctor and the tracial infinite qubit tower is
its final coalgebra, with structure map given by the four corners. -/
theorem main :
    tracialModel ∧ locallyGenerated ∧
    (∀ (n : ℕ) (A : Level n), ∃ x : Family, coherent x ∧ boundedBy ‖A‖ x ∧
      doublesFrom n x ∧ x n = A) ∧
    (∀ {Z : Type u} [AddCommGroup Z] [Module ℂ Z] (T : Frame Z), admissible T →
      admissible (double T)) ∧
    (∀ {Z : Type u} [AddCommGroup Z] [Module ℂ Z] {W : Type v} [AddCommGroup W]
      [Module ℂ W] (T : Frame Z) (U : Frame W) (f : Z →ₗ[ℂ] W),
        arrow T U f → arrow (double T) (double U) (amp f)) ∧
    ∃ (S : Frame R) (out : R →ₗ[ℂ] Block R), isTower S ∧
      (∀ x a b, (out x a b).val = corner x.val a b) ∧ isFinal.{0,u} S out ∧
      ∃ join : Block R →ₗ[ℂ] R, arrow (double S) S join ∧
        join.comp out = LinearMap.id ∧ out.comp join = LinearMap.id := by
  sorry

end
end OMA.S_mo_2100
