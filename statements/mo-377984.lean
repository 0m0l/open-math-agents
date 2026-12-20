import Mathlib

/-!
# Degeneration for the enveloping algebra of a Lie algebroid

Source: https://mathoverflow.net/questions/377984

For a Lie algebroid on a smooth affine k-scheme, does the spectral sequence of the
order filtration on Hochschild cochains of its enveloping algebra degenerate at
the Poisson cohomology page? The source gives no characteristic restriction.

On the affine base, a finite locally free module of sections is represented by a
finite projective module. The anchor uses the usual left Leibniz identity and the
skew commutator convention. In the unshifted indexing the associated graded
Hochschild complex is on page 0, its Hochschild cohomology is on page 1, and the
Poisson cohomology page is page 2. The question calls the Poisson page E¹.

For the increasing order filtration, a representative of E_r in filtration p
is a cochain f in F_p with d f in F_{p-r}. Its differential is zero on E_r
exactly when d f agrees modulo F_{p-r-1} with d g for a cochain g in F_{p-1}.
This expresses degeneration directly in terms of filtered cochains.
-/

namespace OMA.S_mo_377984

noncomputable section

open scoped BigOperators

section Envelope

variable (k R L : Type*) [Field k] [CommRing R] [Algebra k R]
  [LieRing L] [LieAlgebra k L] [Module R L]

abbrev Generators := TensorAlgebra k (R × L)

def baseGen (r : R) : Generators k R L := TensorAlgebra.ι k (r, 0)

def lieGen (x : L) : Generators k R L := TensorAlgebra.ι k (0, x)

/-- Relations for the unital Lie–Rinehart enveloping algebra. -/
inductive EnvelopeRel (anchor : L →ₗ⁅k⁆ Derivation k R R) :
    Generators k R L → Generators k R L → Prop
  | baseOne : EnvelopeRel anchor (baseGen k R L 1) 1
  | baseMul (r s : R) :
      EnvelopeRel anchor (baseGen k R L (r * s)) (baseGen k R L r * baseGen k R L s)
  | baseLie (r : R) (x : L) :
      EnvelopeRel anchor (lieGen k R L (r • x)) (baseGen k R L r * lieGen k R L x)
  | anchorLie (r : R) (x : L) :
      EnvelopeRel anchor (lieGen k R L x * baseGen k R L r - baseGen k R L r * lieGen k R L x)
        (baseGen k R L (anchor x r))
  | lieLie (x y : L) :
      EnvelopeRel anchor (lieGen k R L x * lieGen k R L y - lieGen k R L y * lieGen k R L x)
        (lieGen k R L ⁅x, y⁆)

abbrev Envelope (anchor : L →ₗ⁅k⁆ Derivation k R R) := RingQuot (EnvelopeRel k R L anchor)

variable {k R L}

def base (anchor : L →ₗ⁅k⁆ Derivation k R R) (r : R) : Envelope k R L anchor :=
  RingQuot.mkAlgHom k (EnvelopeRel k R L anchor) (baseGen k R L r)

def lie (anchor : L →ₗ⁅k⁆ Derivation k R R) (x : L) : Envelope k R L anchor :=
  RingQuot.mkAlgHom k (EnvelopeRel k R L anchor) (lieGen k R L x)

def wordOrder : List (R ⊕ L) → ℤ
  | [] => 0
  | .inl _ :: w => wordOrder w
  | .inr _ :: w => wordOrder w + 1

def wordEval (anchor : L →ₗ⁅k⁆ Derivation k R R) :
    List (R ⊕ L) → Envelope k R L anchor
  | [] => 1
  | .inl r :: w => base anchor r * wordEval anchor w
  | .inr x :: w => lie anchor x * wordEval anchor w

/-- The order filtration counts only Lie algebroid generators. -/
def order (anchor : L →ₗ⁅k⁆ Derivation k R R) (p : ℤ) :
    Submodule k (Envelope k R L anchor) :=
  Submodule.span k {a | ∃ w : List (R ⊕ L), wordOrder w ≤ p ∧ wordEval anchor w = a}

end Envelope

section Hochschild

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

abbrev Cochain (k A : Type*) [Field k] [Ring A] [Algebra k A] (n : ℕ) :=
  MultilinearMap k (fun _ : Fin n => A) A

/-- The Hochschild coboundary evaluated on an input tuple. -/
def coboundary {n : ℕ} (f : Cochain k A n) (a : Fin (n + 1) → A) : A :=
  a 0 * f (fun i => a i.succ) +
    (∑ i : Fin n, (-1 : A) ^ (i.val + 1) * f (Fin.contractNth i.castSucc (· * ·) a)) +
    (-1 : A) ^ (n + 1) * (f (fun i => a i.castSucc) * a (Fin.last n))

def InOrder (F : ℤ → Submodule k A) {n : ℕ} (p : ℤ) (f : (Fin n → A) → A) : Prop :=
  ∀ (w : Fin n → ℤ) (a : Fin n → A), (∀ i, a i ∈ F (w i)) →
    f a ∈ F (p + ∑ i, w i)

/-- All higher differentials from the Poisson cohomology page onward vanish. -/
def Degenerates (F : ℤ → Submodule k A) : Prop :=
  ∀ (n : ℕ) (p r : ℤ), 2 ≤ r → ∀ f : Cochain k A n,
    InOrder F p f → InOrder F (p - r) (coboundary f) →
    ∃ g : Cochain k A n, InOrder F (p - 1) g ∧
      InOrder F (p - r - 1) (fun a => coboundary f a - coboundary g a)

end Hochschild

theorem main :
    ∀ (k R L : Type) [Field k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    [LieRing L] [LieAlgebra k L] [Module R L] [IsScalarTower k R L]
    [Module.Finite R L] [Module.Projective R L]
    (anchor : L →ₗ⁅k⁆ Derivation k R R)
    (anchor_smul : ∀ (r : R) (x : L), anchor (r • x) = r • anchor x)
    (leibniz : ∀ (r : R) (x y : L), ⁅x, r • y⁆ = r • ⁅x, y⁆ + anchor x r • y),
    Degenerates (order anchor) := by
  sorry

end

end OMA.S_mo_377984
