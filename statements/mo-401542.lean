import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Equiv.Defs

namespace OMA.S_mo_401542

/-!
# Properties of Finite-Dimensional Real Division Algebras Yielding R, C, H, and O (mo-401542)

We formalize a five-part structural theorem answering MathOverflow 401542 on which
additional properties of a finite-dimensional real division algebra single out
the four classical algebras R, C, H, and O:

1. **Cayley-Dickson tower (R, C, H, O) and the sedenion wall (dim 16)**:
   R, C, H, and O are unital, alternative, composition (absolute-valued) real
   division algebras; R and C are commutative and associative; H is associative
   and non-commutative; O is non-associative yet alternative; and the 16-dimensional
   Cayley-Dickson sedenions S fail to be a division algebra.
2. **Hopf-type classification in dimension 2**:
   Every 2-dimensional unital real division algebra (without assuming commutativity,
   associativity, or a norm) is isomorphic as an R-algebra to C.
3. **Sharpness of unitality in dimension 2**:
   The conjugate complex multiplication x * y = conj(x * y) on R^2 defines a
   2-dimensional commutative, absolute-valued real division algebra that has no
   multiplicative identity and is not isomorphic to C.
4. **Failure of unital + quadratic + flexible in dimension 4 (Darpo / Benkart-Osborn)**:
   The deformed quaternion family H_lam (lam != 0) consists of 4-dimensional unital,
   quadratic, flexible real division algebras; H_1 is isomorphic to H, whereas for
   every lam != +-1, H_lam is neither alternative nor isomorphic to H, and for all
   0 < lam1 < lam2, H_lam1 and H_lam2 are non-isomorphic (an uncountable continuum).
5. **Frobenius classification for quadratic associative real division algebras**:
   Strengthening flexibility to associativity collapses all unital, quadratic,
   associative real division algebras to exactly R, C, or H.
-/

/-- A (not necessarily associative or unital) algebra over R on a real vector space A. -/
structure RealAlg (A : Type*) [AddCommGroup A] [Module ℝ A] where
  mul : A →ₗ[ℝ] A →ₗ[ℝ] A

/-- An algebra has no nonzero zero divisors. -/
def IsDivision {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) : Prop :=
  ∀ x y : A, 𝒜.mul x y = 0 → x = 0 ∨ y = 0

/-- An element e is a nonzero two-sided multiplicative identity of 𝒜. -/
def HasUnit {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A) : Prop :=
  e ≠ 0 ∧ (∀ x : A, 𝒜.mul e x = x) ∧ (∀ x : A, 𝒜.mul x e = x)

/-- Commutativity of a real algebra. -/
def IsCommutative {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) : Prop :=
  ∀ x y : A, 𝒜.mul x y = 𝒜.mul y x

/-- Associativity of a real algebra. -/
def IsAssociative {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) : Prop :=
  ∀ x y z : A, 𝒜.mul (𝒜.mul x y) z = 𝒜.mul x (𝒜.mul y z)

/-- Alternativity (left and right) of a real algebra. -/
def IsAlternative {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) : Prop :=
  (∀ x y : A, 𝒜.mul (𝒜.mul x x) y = 𝒜.mul x (𝒜.mul x y)) ∧
  (∀ x y : A, 𝒜.mul (𝒜.mul x y) y = 𝒜.mul x (𝒜.mul y y))

/-- Flexibility of a real algebra: (x y) x = x (y x). -/
def IsFlexible {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) : Prop :=
  ∀ x y : A, 𝒜.mul (𝒜.mul x y) x = 𝒜.mul x (𝒜.mul y x)

/-- Every element satisfies a quadratic equation over R with respect to e. -/
def IsQuadratic {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A) : Prop :=
  ∀ x : A, ∃ t n : ℝ, 𝒜.mul x x = t • x + n • e

/-- Isomorphism of real algebras via an R-linear equivalence preserving multiplication. -/
def RealAlgIso {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (𝒜 : RealAlg A) (ℬ : RealAlg B) : Prop :=
  ∃ f : A ≃ₗ[ℝ] B, ∀ x y : A, f (𝒜.mul x y) = ℬ.mul (f x) (f y)

/-- Cayley-Dickson doubling of a real algebra with conjugation map conj. -/
def cdDouble {A : Type*} [AddCommGroup A] [Module ℝ A]
    (𝒜 : RealAlg A) (conj : A →ₗ[ℝ] A) : RealAlg (A × A) where
  mul :=
    { toFun := fun p =>
        { toFun := fun q =>
            (𝒜.mul p.1 q.1 - 𝒜.mul (conj q.2) p.2,
             𝒜.mul q.2 p.1 + 𝒜.mul p.2 (conj q.1))
          map_add' := fun q1 q2 => by
            apply Prod.ext
            · change 𝒜.mul p.1 (q1.1 + q2.1) - 𝒜.mul (conj (q1.2 + q2.2)) p.2 =
                (𝒜.mul p.1 q1.1 - 𝒜.mul (conj q1.2) p.2) +
                (𝒜.mul p.1 q2.1 - 𝒜.mul (conj q2.2) p.2)
              simp only [map_add, LinearMap.add_apply]
              abel
            · change 𝒜.mul (q1.2 + q2.2) p.1 + 𝒜.mul p.2 (conj (q1.1 + q2.1)) =
                (𝒜.mul q1.2 p.1 + 𝒜.mul p.2 (conj q1.1)) +
                (𝒜.mul q2.2 p.1 + 𝒜.mul p.2 (conj q2.1))
              simp only [map_add, LinearMap.add_apply]
              abel
          map_smul' := fun r q => by
            apply Prod.ext
            · change 𝒜.mul p.1 (r • q.1) - 𝒜.mul (conj (r • q.2)) p.2 =
                r • (𝒜.mul p.1 q.1 - 𝒜.mul (conj q.2) p.2)
              simp only [map_smul, LinearMap.smul_apply, smul_sub]
            · change 𝒜.mul (r • q.2) p.1 + 𝒜.mul p.2 (conj (r • q.1)) =
                r • (𝒜.mul q.2 p.1 + 𝒜.mul p.2 (conj q.1))
              simp only [map_smul, LinearMap.smul_apply, smul_add] }
      map_add' := fun p1 p2 => by
        ext q
        · change 𝒜.mul (p1.1 + p2.1) q.1 - 𝒜.mul (conj q.2) (p1.2 + p2.2) =
            (𝒜.mul p1.1 q.1 - 𝒜.mul (conj q.2) p1.2) +
            (𝒜.mul p2.1 q.1 - 𝒜.mul (conj q.2) p2.2)
          simp only [map_add, LinearMap.add_apply]
          abel
        · change 𝒜.mul q.2 (p1.1 + p2.1) + 𝒜.mul (p1.2 + p2.2) (conj q.1) =
            (𝒜.mul q.2 p1.1 + 𝒜.mul p1.2 (conj q.1)) +
            (𝒜.mul q.2 p2.1 + 𝒜.mul p2.2 (conj q.1))
          simp only [map_add, LinearMap.add_apply]
          abel
      map_smul' := fun r p => by
        ext q
        · change 𝒜.mul (r • p.1) q.1 - 𝒜.mul (conj q.2) (r • p.2) =
            r • (𝒜.mul p.1 q.1 - 𝒜.mul (conj q.2) p.2)
          simp only [map_smul, LinearMap.smul_apply, smul_sub]
        · change 𝒜.mul q.2 (r • p.1) + 𝒜.mul (r • p.2) (conj q.1) =
            r • (𝒜.mul q.2 p.1 + 𝒜.mul p.2 (conj q.1))
          simp only [map_smul, LinearMap.smul_apply, smul_add] }

/-- Cayley-Dickson conjugation on A x A: conj(a, b) = (conj a, -b). -/
def cdConj {A : Type*} [AddCommGroup A] [Module ℝ A] (conj : A →ₗ[ℝ] A) :
    (A × A) →ₗ[ℝ] (A × A) where
  toFun p := (conj p.1, -p.2)
  map_add' p1 p2 := by
    apply Prod.ext
    · exact map_add conj p1.1 p2.1
    · change -(p1.2 + p2.2) = -p1.2 + -p2.2
      abel
  map_smul' r p := by
    apply Prod.ext
    · exact map_smul conj r p.1
    · change -(r • p.2) = r • (-p.2)
      simp

/-- Cayley-Dickson squared Euclidean norm on A x A. -/
def cdNormSq {A : Type*} (N : A → ℝ) (p : A × A) : ℝ :=
  N p.1 + N p.2

/-- The 1-dimensional real algebra R. -/
def algR : RealAlg ℝ where
  mul :=
    { toFun := fun x =>
        { toFun := fun y => x * y
          map_add' := fun y1 y2 => by ring
          map_smul' := fun r y => by simp [smul_eq_mul]; ring }
      map_add' := fun x1 x2 => by
        apply LinearMap.ext; intro y; change (x1 + x2) * y = x1 * y + x2 * y; ring
      map_smul' := fun r x => by
        apply LinearMap.ext; intro y; change (r * x) * y = r * (x * y); ring }

/-- Identity conjugation on R. -/
def conjR : ℝ →ₗ[ℝ] ℝ := LinearMap.id

/-- Squared norm on R. -/
def normSqR (x : ℝ) : ℝ := x ^ 2

/-- The 2-dimensional complex algebra C = CD(R). -/
def algC : RealAlg (ℝ × ℝ) := cdDouble algR conjR

/-- Conjugation on C. -/
def conjC : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := cdConj conjR

/-- Squared norm on C. -/
def normSqC : ℝ × ℝ → ℝ := cdNormSq normSqR

/-- The 4-dimensional quaternion algebra H = CD(C). -/
def algH : RealAlg ((ℝ × ℝ) × (ℝ × ℝ)) := cdDouble algC conjC

/-- Conjugation on H. -/
def conjH : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) := cdConj conjC

/-- Squared norm on H. -/
def normSqH : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := cdNormSq normSqC

/-- The 8-dimensional octonion algebra O = CD(H). -/
def algO : RealAlg (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) := cdDouble algH conjH

/-- Conjugation on O. -/
def conjO :
    (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) →ₗ[ℝ]
    (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) := cdConj conjH

/-- Squared norm on O. -/
def normSqO : (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) → ℝ := cdNormSq normSqH

/-- The 16-dimensional sedenion algebra S = CD(O). -/
def algS :
    RealAlg ((((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) ×
             (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)))) :=
  cdDouble algO conjO

/-- The non-unital 2-dimensional conjugate complex algebra: x * y = conj(x * y). -/
def algCConj : RealAlg (ℝ × ℝ) where
  mul :=
    { toFun := fun x =>
        { toFun := fun y => (x.1 * y.1 - x.2 * y.2, -(x.1 * y.2 + x.2 * y.1))
          map_add' := fun y1 y2 => by apply Prod.ext <;> simp <;> ring
          map_smul' := fun r y => by apply Prod.ext <;> simp [smul_eq_mul] <;> ring }
      map_add' := fun x1 x2 => by
        apply LinearMap.ext; intro y; apply Prod.ext <;> simp <;> ring
      map_smul' := fun r x => by
        apply LinearMap.ext; intro y; apply Prod.ext <;> simp [smul_eq_mul] <;> ring }

/-- Darpo / Benkart-Osborn 4-dimensional deformed quaternion algebra H_lam on R^4:
    (a, u) *_lam (b, v) = (ab - <u, v>, a v + b u + lam (u x v)). -/
def algHDeform (lam : ℝ) : RealAlg (ℝ × ℝ × ℝ × ℝ) where
  mul :=
    { toFun := fun p =>
        { toFun := fun q =>
            (p.1 * q.1 - (p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2),
             p.1 * q.2.1 + q.1 * p.2.1 + lam * (p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1),
             p.1 * q.2.2.1 + q.1 * p.2.2.1 + lam * (p.2.2.2 * q.2.1 - p.2.1 * q.2.2.2),
             p.1 * q.2.2.2 + q.1 * p.2.2.2 + lam * (p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1))
          map_add' := fun q1 q2 => by
            refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp <;> ring
          map_smul' := fun r q => by
            refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [smul_eq_mul] <;> ring }
      map_add' := fun p1 p2 => by
        apply LinearMap.ext; intro q
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp <;> ring
      map_smul' := fun r p => by
        apply LinearMap.ext; intro q
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [smul_eq_mul] <;> ring }

theorem main :
    -- (1) Classical Cayley-Dickson tower R, C, H, O and sedenion failure in dim 16
    (HasUnit algR 1 ∧ IsDivision algR ∧ IsCommutative algR ∧ IsAssociative algR ∧
      IsAlternative algR ∧ (∀ x y, normSqR (algR.mul x y) = normSqR x * normSqR y)) ∧
    (HasUnit algC (1, 0) ∧ IsDivision algC ∧ IsCommutative algC ∧ IsAssociative algC ∧
      IsAlternative algC ∧ (∀ x y, normSqC (algC.mul x y) = normSqC x * normSqC y)) ∧
    (HasUnit algH ((1, 0), (0, 0)) ∧ IsDivision algH ∧ ¬ IsCommutative algH ∧
      IsAssociative algH ∧ IsAlternative algH ∧
      (∀ x y, normSqH (algH.mul x y) = normSqH x * normSqH y)) ∧
    (HasUnit algO (((1, 0), (0, 0)), ((0, 0), (0, 0))) ∧ IsDivision algO ∧
      ¬ IsAssociative algO ∧ IsAlternative algO ∧
      (∀ x y, normSqO (algO.mul x y) = normSqO x * normSqO y)) ∧
    (¬ IsDivision algS) ∧
    -- (2) Complete classification of 2D unital real division algebras (Hopf-type)
    (∀ (A : Type) [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e v : A),
      HasUnit 𝒜 e → IsDivision 𝒜 →
      (∀ x : A, ∃! p : ℝ × ℝ, x = p.1 • e + p.2 • v) →
      RealAlgIso 𝒜 algC) ∧
    -- (3) Sharpness of unitality in dim 2: commutative absolute-valued non-unital division algebra
    (IsDivision algCConj ∧ IsCommutative algCConj ∧
      (∀ x y, normSqC (algCConj.mul x y) = normSqC x * normSqC y) ∧
      (∀ e, ¬ HasUnit algCConj e) ∧ ¬ RealAlgIso algCConj algC) ∧
    -- (4) Failure of unital + quadratic + flexible in dim 4 (Darpo / Benkart-Osborn continuum)
    ((∀ lam : ℝ, lam ≠ 0 →
      HasUnit (algHDeform lam) (1, 0, 0, 0) ∧
      IsDivision (algHDeform lam) ∧
      IsQuadratic (algHDeform lam) (1, 0, 0, 0) ∧
      IsFlexible (algHDeform lam)) ∧
     RealAlgIso (algHDeform 1) algH ∧
     (∀ lam : ℝ, lam ≠ 1 → lam ≠ -1 →
      ¬ IsAlternative (algHDeform lam) ∧ ¬ RealAlgIso (algHDeform lam) algH) ∧
     (∀ lam1 lam2 : ℝ, 0 < lam1 → 0 < lam2 → lam1 ≠ lam2 →
      ¬ RealAlgIso (algHDeform lam1) (algHDeform lam2))) ∧
    -- (5) Frobenius classification for quadratic associative unital real division algebras
    (∀ (A : Type) [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A),
      HasUnit 𝒜 e → IsDivision 𝒜 → IsAssociative 𝒜 → IsQuadratic 𝒜 e →
      RealAlgIso 𝒜 algR ∨ RealAlgIso 𝒜 algC ∨ RealAlgIso 𝒜 algH) := by
  sorry

end OMA.S_mo_401542
