import Mathlib

/-!
# Modules and comodules related to BP_*

Source: https://mathoverflow.net/questions/132007
Asker: Debasis Sen

Is the full category of BP_*BP-comodules finitely presented over BP_* abelian?

The sentence introducing the Brown–Peterson spectrum uses its usual prime-local
meaning. The prime is arbitrary. The notation BP_* and BP_*BP denotes graded
rings. Comodules are integer graded, with degree-preserving morphisms, and the
generators v_n and t_n have degree 2(p^n - 1). Finite presentation refers to
the underlying BP_*-module, as in the sentence specifying the subcategory.
For graded modules, this is equivalent to a finite homogeneous presentation.

The BP notation is implemented using the Hazewinkel presentation of the Hopf
algebroid. The coefficient ring is the polynomial ring on the v_n over the
integers localized at p, and the cooperation ring adjoins the t_n. The Lean
polynomial variable numbered n represents the generator with subscript n + 1.
Right comodules serve as coordinates for the category, equivalent to left
comodules by conjugation. For a right comodule, M tensor BP_*BP has a unique
finite expansion in the t-monomial basis over the left BP_* action. The scalar
law uses the right unit, the counit takes the constant coefficient, and the
coassociativity law uses two sets of t-variables for the two tensor factors.
The word abelian in the final question is expressed by Mathlib's Abelian.

The logarithm formulas use Ravenel, Complex Cobordism and Stable Homotopy
Groups of Spheres, 4.1.18, 4.3.12 and A2.2.1.
https://webhomes.maths.ed.ac.uk/~v1ranick/papers/ravenel2.pdf

Numerical controls used 24 exact-rational specializations at each of p = 2,
3 and 5. The recursions agreed with the expanded formulas for the right unit
on v_1 and v_2 and the coproduct on t_1 and t_2. Through subscript 3, the
specializations checked p-local denominators, identity arrows, composition
of the right units, and scaling by the assigned generator degrees.
-/

namespace OMA.S_mo_132007

open CategoryTheory MvPolynomial

universe u

/-- Integers prime to p when p is prime. -/
def primeDenominators (p : ℕ) : Submonoid ℤ :=
  (IsUnit.submonoid (ZMod p)).comap (Int.castRingHom (ZMod p))

abbrev LocalInt (p : ℕ) := Localization (primeDenominators p)

abbrev Coefficients (p : ℕ) := MvPolynomial ℕ (LocalInt p)

abbrev Monomial := ℕ →₀ ℕ

def generatorDegree (p n : ℕ) : ℤ :=
  2 * ((p : ℤ) ^ (n + 1) - 1)

def monomialDegree (p : ℕ) (a : Monomial) : ℤ :=
  a.sum fun n e => e * generatorDegree p n

/-- Interpret a rational coefficient with denominator prime to p in the localization. -/
noncomputable def localCoefficient (p : ℕ) (q : ℚ) : LocalInt p := by
  classical
  exact if q = 0 then 0
    else if h : (q.den : ℤ) ∈ primeDenominators p then
      IsLocalization.mk' (LocalInt p) q.num ⟨q.den, h⟩
    else 0

/-- Recover integral polynomials from the rational Hazewinkel formulas.
The coefficients of the right unit and coproduct belong to the localization. -/
noncomputable def integralPolynomial (p : ℕ) {σ : Type}
    (f : MvPolynomial σ (MvPolynomial ℕ ℚ)) : MvPolynomial σ (Coefficients p) := by
  classical
  let liftCoefficient : MvPolynomial ℕ ℚ → Coefficients p := fun g =>
    AddMonoidAlgebra.ofCoeff
      (Finsupp.mapRange (localCoefficient p) (by simp [localCoefficient]) (AddMonoidAlgebra.coeff g))
  have hzero : liftCoefficient 0 = 0 := by simp [liftCoefficient]
  exact AddMonoidAlgebra.ofCoeff (Finsupp.mapRange liftCoefficient hzero (AddMonoidAlgebra.coeff f))

noncomputable def indexedGenerator {R σ : Type} [CommRing R]
    (index : ℕ → σ) : ℕ → MvPolynomial σ R
  | 0 => 1
  | n + 1 => X (index n)

/-- The coefficients of the p-typical logarithm in Hazewinkel coordinates. -/
noncomputable def hazewinkelLog {S : Type} [CommRing S] [Algebra ℚ S]
    (p : ℕ) (v : ℕ → S) : ℕ → S
  | 0 => 1
  | n + 1 => algebraMap ℚ S (p : ℚ)⁻¹ *
      ∑ i : Fin (n + 1), hazewinkelLog p v i.val * v (n + 1 - i.val) ^ (p ^ i.val)
termination_by n => n
decreasing_by exact i.isLt

noncomputable def rightLog {S : Type} [CommRing S] [Algebra ℚ S]
    (p : ℕ) (v t : ℕ → S) (n : ℕ) : S :=
  ∑ i ∈ Finset.range (n + 1), hazewinkelLog p v i * t (n - i) ^ (p ^ i)

noncomputable def rightGenerator {S : Type} [CommRing S] [Algebra ℚ S]
    (p : ℕ) (v t : ℕ → S) : ℕ → S
  | 0 => 0
  | n + 1 => (p : S) * rightLog p v t (n + 1) -
      ∑ i : Fin n, rightLog p v t (i.val + 1) *
        rightGenerator p v t (n - i.val) ^ (p ^ (i.val + 1))
termination_by n => n
decreasing_by omega

noncomputable def coproductGenerator {S : Type} [CommRing S] [Algebra ℚ S]
    (p : ℕ) (v t s : ℕ → S) : ℕ → S
  | 0 => 1
  | n + 1 =>
      (∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2 - i),
        hazewinkelLog p v i * t j ^ (p ^ i) * s (n + 1 - i - j) ^ (p ^ (i + j))) -
      ∑ i : Fin (n + 1), hazewinkelLog p v (i.val + 1) *
        coproductGenerator p v t s (n - i.val) ^ (p ^ (i.val + 1))
termination_by n => n
decreasing_by omega

noncomputable def rightUnit (p : ℕ) [Fact p.Prime] :
    Coefficients p →+* MvPolynomial ℕ (Coefficients p) :=
  eval₂Hom (C.comp C) fun n =>
    integralPolynomial p (rightGenerator p (fun i => C (indexedGenerator id i))
      (indexedGenerator id) (n + 1))

noncomputable def coproduct (p : ℕ) [Fact p.Prime] :
    MvPolynomial ℕ (Coefficients p) →+* MvPolynomial (ℕ ⊕ ℕ) (Coefficients p) :=
  eval₂Hom C fun n =>
    integralPolynomial p (coproductGenerator p (fun i => C (indexedGenerator id i))
      (indexedGenerator Sum.inl) (indexedGenerator Sum.inr) (n + 1))

/-- Multiplication by a polynomial on a finite expansion with module coefficients. -/
noncomputable def multiplyExpansion {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : MvPolynomial ℕ R) (x : Monomial →₀ M) : Monomial →₀ M := by
  classical
  exact (AddMonoidAlgebra.coeff f).sum fun a r => x.sum fun b m => Finsupp.single (a + b) (r • m)

structure FPComodule (p : ℕ) [Fact p.Prime] where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module (Coefficients p) carrier]
  gradedPiece : ℤ → AddSubgroup carrier
  internal : DirectSum.IsInternal gradedPiece
  graded_smul : ∀ i j (r : Coefficients p) (m : carrier),
    r.IsWeightedHomogeneous (generatorDegree p) i → m ∈ gradedPiece j →
      r • m ∈ gradedPiece (i + j)
  finitePresentation : Module.FinitePresentation (Coefficients p) carrier
  coaction : carrier →+ (Monomial →₀ carrier)
  scalar : ∀ (r : Coefficients p) (m : carrier),
    coaction (r • m) = multiplyExpansion (rightUnit p r) (coaction m)
  graded_coaction : ∀ (j : ℤ) (m : carrier) (b : Monomial),
    m ∈ gradedPiece j → coaction m b ∈ gradedPiece (j - monomialDegree p b)
  counit : ∀ m : carrier, coaction m 0 = m
  coassoc : ∀ (m : carrier) (a b : Monomial),
    coaction (coaction m b) a =
      (coaction m).sum fun c x =>
        (coproduct p (monomial c 1)).coeff
          (a.embDomain ⟨Sum.inl, Sum.inl_injective⟩ +
           b.embDomain ⟨Sum.inr, Sum.inr_injective⟩) • x

instance {p : ℕ} [Fact p.Prime] (M : FPComodule p) : AddCommGroup M.carrier :=
  M.addCommGroup

instance {p : ℕ} [Fact p.Prime] (M : FPComodule p) : Module (Coefficients p) M.carrier :=
  M.module

def ComoduleHom {p : ℕ} [Fact p.Prime] (M N : FPComodule p) :=
  {f : M.carrier →ₗ[Coefficients p] N.carrier //
    (∀ i m, m ∈ M.gradedPiece i → f m ∈ N.gradedPiece i) ∧
    (∀ m a, N.coaction (f m) a = f (M.coaction m a))}

noncomputable instance (p : ℕ) [Fact p.Prime] : Category (FPComodule p) where
  Hom := ComoduleHom
  id M := ⟨LinearMap.id, by
    constructor
    · exact fun _ _ h => h
    · exact fun _ _ => rfl⟩
  comp {L M N} f g := ⟨g.val.comp f.val, by
    constructor
    · exact fun i m h => g.property.1 i _ (f.property.1 i m h)
    · intro m a
      change N.coaction (g.val (f.val m)) a = g.val (f.val (L.coaction m a))
      rw [g.property.2, f.property.2]⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

theorem main : ∀ (p : ℕ) [Fact p.Prime], Nonempty (Abelian (FPComodule.{u} p)) := by
  sorry

end OMA.S_mo_132007
