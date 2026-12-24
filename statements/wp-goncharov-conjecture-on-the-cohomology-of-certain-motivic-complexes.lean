import Mathlib

/-!
# Goncharov's conjecture on polylogarithmic complexes

Source: https://en.wikipedia.org/wiki/Goncharov_conjecture
Goncharov defines the symbol groups and states Conjecture A in §1.9, pp. 220–223.
https://doi.org/10.1006/aima.1995.1045
For the rational higher Chow model of motivic cohomology use §2.1 of
https://arxiv.org/abs/math/0207036.
Credit: @i-qedaudit
-/

namespace OMA.S_wp_goncharov_conjecture_on_the_cohomology_of_certain_motivic_complexes

universe u

open scoped TensorProduct

noncomputable section

variable (F : Type u) [Field F]

/-- Logarithmic units, written additively, with rational coefficients. -/
abbrev RatUnits := ℚ ⊗[ℤ] Additive Fˣ

def logUnit (x : Fˣ) : RatUnits F := TensorProduct.tmul ℤ (1 : ℚ) (Additive.ofMul x)

/-- The rational symbol space after setting the symbols at zero and infinity to zero.
The generator at one is retained. -/
abbrev Symbols := Fˣ →₀ ℚ

def wedgeWord (xs : List Fˣ) : ExteriorAlgebra ℚ (RatUnits F) :=
  (xs.map (fun x => ExteriorAlgebra.ι ℚ (logUnit F x))).prod

/-- A rational function evaluates to a unit at a point if it admits a fraction
with denominator invertible at the point and with that nonzero value. -/
def regularUnitValue {A : Type u} [CommRing A] [IsDomain A] [Algebra F A]
    (p : A →ₐ[F] F) (f : (FractionRing A)ˣ) (z : Fˣ) : Prop :=
  ∃ a b : A, p b ≠ 0 ∧
    (f : FractionRing A) * algebraMap A (FractionRing A) b = algebraMap A (FractionRing A) a ∧
    p a = (z : F) * p b

def specialize {A : Type u} [CommRing A] [IsDomain A] [Algebra F A] (p : A →ₐ[F] F) :
    Symbols (FractionRing A) →ₗ[ℚ] Symbols F := by
  classical
  exact Finsupp.linearCombination ℚ fun f =>
    if h : ∃ z, regularUnitValue F p f z then Finsupp.single h.choose 1 else 0

/-- Differences of values of a functional equation on a connected smooth curve.
The two rational points on a smooth connected curve over a field lie in a
common affine open. Its coordinate ring is smooth, integral, and one-dimensional. -/
def curveRelations (isEquation : (K : Type u) → [Field K] → Symbols K → Prop) :
    Submodule ℚ (Symbols F) :=
  Submodule.span ℚ {v | ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra F A),
    Algebra.Smooth F A ∧ ringKrullDim A = 1 ∧
    ∃ (p q : A →ₐ[F] F) (a : Symbols (FractionRing A)),
      isEquation (FractionRing A) a ∧ v = specialize F p a - specialize F q a}

def dilogBoundary : Symbols F →ₗ[ℚ] ExteriorAlgebra ℚ (RatUnits F) := by
  classical
  exact Finsupp.linearCombination ℚ fun x =>
    if h : 1 - (x : F) ≠ 0 then wedgeWord F [Units.mk0 _ h, x] else 0

def symbolBoundary (R : Submodule ℚ (Symbols F)) :
    Symbols F →ₗ[ℚ] ((Symbols F ⧸ R) ⊗[ℚ] RatUnits F) :=
  Finsupp.linearCombination ℚ fun x => TensorProduct.tmul ℚ (R.mkQ (Finsupp.single x 1)) (logUnit F x)

/-- Relations in weight k+2, recursively through the kernel in the function field.
Passing to rational coefficients commutes with taking the kernels and spans. -/
def blochRelations : ℕ → (K : Type u) → [Field K] → Submodule ℚ (Symbols K)
  | 0, K, _ => curveRelations K (fun L _ a => dilogBoundary L a = 0)
  | k + 1, K, _ => curveRelations K (fun L _ a => symbolBoundary L (blochRelations k L) a = 0)

abbrev Words := List Fˣ →₀ ℚ

/-- Degree i words have i entries. Before the final degree their first entry
is the Bloch symbol, followed by i−1 exterior factors. In final degree every
entry is an exterior factor. The complex is zero outside degrees 1 through n. -/
def wordTerm (n : ℕ) (i : ℤ) : Submodule ℚ (Words F) :=
  Submodule.span ℚ {v | ∃ xs : List Fˣ,
    1 ≤ i ∧ i ≤ (n : ℤ) ∧ (xs.length : ℤ) = i ∧ v = Finsupp.single xs 1}

def wordEval (n : ℕ) (i : ℤ) :
    Words F →ₗ[ℚ] (ExteriorAlgebra ℚ (RatUnits F) ×
      ((Symbols F ⧸ blochRelations (((n : ℤ) - i - 1).toNat) F) ⊗[ℚ]
        ExteriorAlgebra ℚ (RatUnits F))) :=
  Finsupp.linearCombination ℚ fun xs =>
    if i = (n : ℤ) then (wedgeWord F xs, 0)
    else match xs with
      | [] => 0
      | x :: rest =>
        (0, TensorProduct.tmul ℚ
          ((blochRelations (((n : ℤ) - i - 1).toNat) F).mkQ (Finsupp.single x 1))
          (wedgeWord F rest))

def wordBoundary (n : ℕ) (i : ℤ) : Words F →ₗ[ℚ] Words F := by
  classical
  exact Finsupp.linearCombination ℚ fun xs =>
    if i < 1 ∨ (n : ℤ) ≤ i then 0
    else match xs with
      | [] => 0
      | x :: rest =>
        if i + 1 = n then
          if h : 1 - (x : F) ≠ 0 then Finsupp.single (Units.mk0 _ h :: x :: rest) 1 else 0
        else Finsupp.single (x :: x :: rest) 1

def wordCycles (n : ℕ) (i : ℤ) : Submodule ℚ (Words F) :=
  wordTerm F n i ⊓ LinearMap.ker ((wordEval F n (i+1)).comp (wordBoundary F n i))

/-- Cohomology on word representatives. Quotient by all relations in the term
and the image of the preceding differential, restricted to cycle representatives. -/
def wordBoundaries (n : ℕ) (i : ℤ) : Submodule ℚ (wordCycles F n i) :=
  (LinearMap.ker (wordEval F n i) ⊔
    Submodule.map (wordBoundary F n (i-1)) (wordTerm F n (i-1))).comap (wordCycles F n i).subtype

abbrev PolylogH (n : ℕ) (i : ℤ) := (wordCycles F n i) ⧸ wordBoundaries F n i

/-- Coordinate algebra of the q-simplex, using the first q barycentric coordinates. -/
abbrev SimplexRing (q : ℕ) := MvPolynomial (Fin q) F

def barycentric (q : ℕ) (j : Fin (q+1)) : SimplexRing F q :=
  if h : j.val < q then MvPolynomial.X ⟨j.val, h⟩
  else 1 - ∑ k : Fin q, MvPolynomial.X k

/-- Restriction to a nonempty face. Barycentric coordinates outside the face go to zero. -/
def faceMap {q r : ℕ} (σ : Fin (r+1) ↪o Fin (q+1)) :
    SimplexRing F q →ₐ[F] SimplexRing F r :=
  MvPolynomial.aeval fun j => ∑ k : Fin (r+1),
    if σ k = j.castSucc then barycentric F r k else 0

/-- Codimension n irreducible closed subschemes meeting every face properly.
Heights are measured in the coordinate ring of that face. -/
abbrev Admissible (n q : ℕ) :=
  {P : PrimeSpectrum (SimplexRing F q) //
    P.asIdeal.height = n ∧ ∀ (r : ℕ) (σ : Fin (r+1) ↪o Fin (q+1))
      (Q : PrimeSpectrum (SimplexRing F r)),
      P.asIdeal.map (faceMap F σ).toRingHom ≤ Q.asIdeal → (n : ℕ∞) ≤ Q.asIdeal.height}

abbrev Chains (n q : ℕ) := Admissible F n q →₀ ℚ

/-- Multiplicity of a component in the fundamental cycle of R/J.
At the relevant minimal primes the localized quotient has finite module length. -/
def componentMultiplicity {R : Type u} [CommRing R] (J : Ideal R) (P : PrimeSpectrum R) : ℚ := by
  classical
  let L := Localization.AtPrime P.asIdeal
  let I := J.map (algebraMap R L)
  exact if J ≤ P.asIdeal then ((Module.length L (L ⧸ I)).toNat : ℚ) else 0

/-- Coefficient form of Bloch's alternating face boundary. -/
def chowBoundary (n q : ℕ) : Chains F n (q+1) →ₗ[ℚ] (Admissible F n q → ℚ) :=
  Finsupp.linearCombination ℚ fun P Q => ∑ j : Fin (q+2),
    (-1 : ℚ)^j.val * componentMultiplicity
      (P.val.asIdeal.map (faceMap F j.succAboveOrderEmb).toRingHom) Q.val

def positiveChowCycles (n : ℕ) : (q : ℕ) → Submodule ℚ (Chains F n q)
  | 0 => ⊤
  | q+1 => LinearMap.ker (chowBoundary F n q)

def chowCycles (n : ℕ) (q : ℤ) : Submodule ℚ (Chains F n q.toNat) :=
  if 0 ≤ q then positiveChowCycles F n q.toNat else ⊥

/-- Compare boundary coefficients pointwise, with cycle representatives finitely supported. -/
def chowBoundaries (n : ℕ) (q : ℤ) : Submodule ℚ (chowCycles F n q) :=
  (LinearMap.range (chowBoundary F n q.toNat)).comap
    (Finsupp.lcoeFun.comp (chowCycles F n q).subtype)

abbrev HigherChow (n : ℕ) (q : ℤ) := (chowCycles F n q) ⧸ chowBoundaries F n q

/-- Extension of scalar fields on symbol representatives. -/
def extendWords {K : Type u} [Field K] (f : F →+* K) : Words F →ₗ[ℚ] Words K :=
  Finsupp.lmapDomain ℚ ℚ (List.map (Units.map f.toMonoidHom))

/-- Flat pullback of a cycle along a field extension, including lengths when a
component splits or acquires a nonreduced generic point. -/
def extendChow {K : Type u} [Field K] (f : F →+* K) (n q : ℕ) :
    Chains F n q →ₗ[ℚ] (Admissible K n q → ℚ) :=
  Finsupp.linearCombination ℚ fun P Q =>
    componentMultiplicity (P.val.asIdeal.map (MvPolynomial.map f)) Q.val

/-- The two representatives have corresponding cohomology classes. -/
def corresponds (n : ℕ) (i : ℤ)
    (e : PolylogH F n i ≃ₗ[ℚ] HigherChow F n (2*(n : ℤ)-i))
    (x : wordCycles F n i) (y : chowCycles F n (2*(n : ℤ)-i)) : Prop :=
  e ((wordBoundaries F n i).mkQ x) = (chowBoundaries F n (2*(n : ℤ)-i)).mkQ y

/-- Naturality in field embeddings, expressed on representatives so that flat
pullback can be given directly by its coefficients. -/
def naturalComparison (n : ℕ) (i : ℤ)
    (e : (K : Type u) → [Field K] → PolylogH K n i ≃ₗ[ℚ] HigherChow K n (2*(n : ℤ)-i)) : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] (f : K →+* L)
    (x : wordCycles K n i) (y : chowCycles K n (2*(n : ℤ)-i)),
    corresponds K n i (e K) x y →
    ∃ (x' : wordCycles L n i) (y' : chowCycles L n (2*(n : ℤ)-i)),
      x'.val = extendWords K f x.val ∧
      (∀ P, y'.val P = extendChow K f n (2*(n : ℤ)-i).toNat y.val P) ∧
      corresponds L n i (e L) x' y'

/-- For every positive weight and every cohomological degree, Goncharov's
polylogarithmic cohomology is naturally isomorphic to rational motivic
cohomology of the field. Bloch's model in weight n is CHⁿ(F,2n−i) with
rational coefficients. -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (i : ℤ),
      ∃ e : (F : Type u) → [Field F] → PolylogH F n i ≃ₗ[ℚ] HigherChow F n (2*(n : ℤ)-i),
        naturalComparison n i e := by
  sorry

end

end OMA.S_wp_goncharov_conjecture_on_the_cohomology_of_certain_motivic_complexes
