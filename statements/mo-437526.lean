import Mathlib

open Module

/-!
# Recognizing Frobenius algebras modulo their socles

Source: https://mathoverflow.net/questions/437526

Write the input split local algebra as K ⊕ J with radical J. Admissibility
makes J nilpotent and the residue field is K. Use any basis of J. The
criterion is to solve the homogeneous equations
    b(xy, z) = b(x, yz)
on basis triples and find a solution with invertible Gram matrix. The
construction appends one socle generator e, adds b(x,y)e to each radical
basis product, and sets eJ = Je = e² = 0. Together with the usual unit
relations, the multiplication table is a presentation: every word
reduces to a linear combination of 1, the radical basis, and e.

For QPA, construct the one-vertex quotient path algebra A, obtain an
algebra basis and use its positive-length path representatives as a
radical basis (or split off the unit by the augmentation). Compute each
product and read its coordinates with GAP's `Coefficients`. If its
radical structure constants are c[i,j,r], use one row
    sum_r c[i,j,r] * b[r,k] - sum_r c[j,k,r] * b[i,r] = 0
for each i,j,k. Apply `NullspaceMat(TransposedMat(E))` to find a basis
of the right kernel of the equation matrix E. Reshape each kernel vector
into a square matrix. Over a finite field, enumerate coefficient tuples
and test the determinant of the resulting linear combination. Over
an infinite field with effective arithmetic, test whether the generic
determinant polynomial is zero, and obtain a nonzero evaluation by
searching tuples over a grid of n+1 distinct field elements, where n is
the radical dimension. For n=0 the empty Gram determinant is 1. The
resulting product table can be used as quiver relations or supplied to
GAP's structure-constants algebra constructor.

In the adapted coordinates K ⊕ J ⊕ K, the map to A forgets the last
coordinate. Its kernel is the prescribed socle line. Products with
that line are forced: multiplication on either side acts through the
residue scalar. Indeed the kernel is a one-dimensional ideal, and the
inverse image of J is nilpotent because J is nilpotent and the kernel
has square zero. Conversely these same facts make the inverse image
of J the radical for the constructed product. Its left annihilator
condition below expresses the socle of the left regular module.

An arbitrary Frobenius witness may have semisimple direct factors. They
can be removed. For example, adjoining a direct factor K to
K[t]/(t^3) gives a nonlocal witness for K[t]/(t^2). Put R = rad(B)
and I = soc(B). In a
finite-dimensional Frobenius algebra I is the two-sided annihilator of
R. The image of I in B/R is a semisimple summand. Lift its identity to
t ∈ I and put e = t². Since t² − t lies in R ∩ I and RI = IR = 0,
e is idempotent. For any b the commutator c = eb − be lies in R, so
ec = ce = 0. The identity c = ec + ce then gives centrality. The
summand eB lies in I, while the socle of (1−e)B lies in its radical.
Passing to (1−e)B preserves the Frobenius property and the quotient A.
The resulting local algebra has residue field K. Frobenius duality
identifies its left socle with the dual of its residue field, so the
socle is a line. In a basis adapted to that line its multiplication
is exactly of the form tested below.
-/

namespace OMA.S_mo_437526

abbrev Bilinear (K J : Type*) [Field K] [AddCommGroup J] [Module K J] :=
  J →ₗ[K] J →ₗ[K] K

abbrev Multiplication (K J : Type*) [Field K] [AddCommGroup J] [Module K J] :=
  J →ₗ[K] J →ₗ[K] J

abbrev Space (K J : Type*) := K × J × K

variable {K J : Type*} [Field K] [AddCommGroup J] [Module K J]

def unitVector : Space K J := (1, 0, 0)

def socleVector : Space K J := (0, 0, 1)

def liftRadical (x : J) : Space K J := (0, x, 0)

/-- A uniform bound on the length of products of elements of a radical. -/
def nilpotentOn {V : Type*} [AddCommGroup V] [Module K V]
    (p : Multiplication K V) (inRadical : V → Prop) : Prop :=
  ∃ N : ℕ, ∀ (xs : List V) (x : V), xs.length = N →
    (∀ a ∈ xs, inRadical a) → inRadical x → xs.foldr (fun a z => p a z) x = 0

/-- The product table obtained by adjoining a socle line. -/
def table (m : Multiplication K J) (b : Bilinear K J) (u v : Space K J) :
    Space K J :=
  (u.1 * v.1,
   u.1 • v.2.1 + v.1 • u.2.1 + m u.2.1 v.2.1,
   u.1 * v.2.2 + v.1 * u.2.2 + b u.2.1 v.2.1)

/-- Adapted coordinates for a unital Frobenius algebra whose socle quotient
has radical multiplication m. The final condition is a Frobenius functional. -/
def Realizes (m : Multiplication K J) (p : Multiplication K (Space K J)) : Prop :=
  (∀ u v w, p (p u v) w = p u (p v w)) ∧
  (∀ u, p unitVector u = u ∧ p u unitVector = u) ∧
  (∀ u v, (p u v).1 = u.1 * v.1 ∧
          (p u v).2.1 = u.1 • v.2.1 + v.1 • u.2.1 + m u.2.1 v.2.1) ∧
  (∀ u, p socleVector u = u.1 • socleVector ∧ p u socleVector = u.1 • socleVector) ∧
  (∀ u, ((∀ x : J, p (liftRadical x) u = 0) ∧ p socleVector u = 0) ↔
    u.1 = 0 ∧ u.2.1 = 0) ∧
  (∃ f : Space K J →ₗ[K] K, ∀ u, (∀ v, f (p v u) = 0) → u = 0) ∧
  nilpotentOn p (fun x => x.1 = 0)

noncomputable def gram {n : ℕ} (e : Basis (Fin n) K J) (b : Bilinear K J) :
    Matrix (Fin n) (Fin n) K :=
  fun i j => b (e i) (e j)

def passes {n : ℕ} (m : Multiplication K J) (e : Basis (Fin n) K J)
    (b : Bilinear K J) : Prop :=
  (∀ i j k, b (m (e i) (e j)) (e k) = b (e i) (m (e j) (e k))) ∧
  (gram e b).det ≠ 0

/-- The solution space of the homogeneous equations on basis triples. -/
def balancedForms {n : ℕ} (m : Multiplication K J) (e : Basis (Fin n) K J) :
    Submodule K (Bilinear K J) where
  carrier := {b | ∀ i j k, b (m (e i) (e j)) (e k) = b (e i) (m (e j) (e k))}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i j k
    simp only [LinearMap.add_apply]
    rw [ha i j k, hb i j k]
  smul_mem' := by
    intro c b hb i j k
    simp only [LinearMap.smul_apply]
    rw [hb i j k]

open scoped BigOperators

/-- A coefficient tuple in the kernel basis obtained by linear algebra. -/
noncomputable def combination {d : ℕ} (forms : Fin d → Bilinear K J)
    (t : Fin d → K) : Bilinear K J := ∑ i, t i • forms i

/-- The generic determinant of the kernel basis, used for the finite search. -/
noncomputable def genericGram {n d : ℕ} (e : Basis (Fin n) K J)
    (forms : Fin d → Bilinear K J) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) K) :=
  fun i j => ∑ k, MvPolynomial.C (gram e (forms k) i j) * MvPolynomial.X k

/-- The coordinate criterion for a nilpotent radical. -/
def CoordinateCriterion : Prop := ∀ {K J : Type} [Field K] [AddCommGroup J] [Module K J]
    {n : ℕ} (e : Basis (Fin n) K J) (m : Multiplication K J),
    (∀ x y z, m (m x y) z = m x (m y z)) →
    nilpotentOn m (fun _ => True) →
    ((∃ p, Realizes m p) ↔ ∃ b, passes m e b) ∧
    (∀ b, passes m e b → ∃ p, Realizes m p ∧ ∀ u v, p u v = table m b u v) ∧
    (∀ {d : ℕ} (forms : Fin d → Bilinear K J),
      (∀ b, b ∈ balancedForms m e ↔ ∃ t, b = combination forms t) →
      ∀ (grid : Finset K), (n < grid.card ∨ (∀ a : K, a ∈ grid)) →
        ((∃ p, Realizes m p) ↔
          ∃ t : Fin d → K, (∀ i, t i ∈ grid) ∧ (gram e (combination forms t)).det ≠ 0))

section Source

abbrev Augmentation {K : Type} [Field K] (g : ℕ) :=
  FreeAlgebra.lift K (fun _ : Fin g => (0 : K))

/-- The usual admissibility bounds in the one-vertex path algebra. -/
def Admissible {K : Type} [Field K] {g : ℕ} (I : Ideal (FreeAlgebra K (Fin g))) :=
  (∃ N ≥ 2, (RingHom.ker (Augmentation (K := K) g).toRingHom) ^ N ≤ I) ∧
  I ≤ (RingHom.ker (Augmentation (K := K) g).toRingHom) ^ 2

def residue {K : Type} [Field K] {g : ℕ} {I : Ideal (FreeAlgebra K (Fin g))}
    [I.IsTwoSided] (h : Admissible I) : (FreeAlgebra K (Fin g) ⧸ I) →ₐ[K] K :=
  Ideal.Quotient.liftₐ I (Augmentation g) fun _ hx =>
    Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0) (h.2 hx)

variable {A : Type*} [Ring A] [Algebra K A]

abbrev Rad (ε : A →ₐ[K] K) := LinearMap.ker ε.toLinearMap

def radMul (ε : A →ₐ[K] K) : Multiplication K (Rad ε) :=
  LinearMap.mk₂ K (fun x y : Rad ε => ⟨(x : A) * (y : A), by
    have hx : ε x = 0 := x.property
    change ε ((x : A) * (y : A)) = 0
    rw [map_mul, hx, zero_mul]⟩)
  (fun _ _ _ => Subtype.ext (add_mul _ _ _))
  (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
  (fun _ _ _ => Subtype.ext (mul_add _ _ _))
  (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _))

/-- The socle of the left regular module, the sum of the simple left ideals. -/
def leftSocle (B : Type*) [Ring B] : Ideal B :=
  sSup {L : Ideal B | IsSimpleModule B L}

def IsFrobenius (K B : Type*) [Field K] [Ring B] [Algebra K B] : Prop :=
  ∃ f : B →ₗ[K] K, ∀ x, (∀ y, f (y * x) = 0) → x = 0

/-- A surjection with this kernel expresses an isomorphism with the socle quotient. -/
def SocleQuotient {B : Type*} [Ring B] [Algebra K B] (q : B →ₐ[K] A) : Prop :=
  Function.Surjective q ∧ RingHom.ker q.toRingHom = leftSocle B

def IsSocleQuotient (K B A : Type) [Field K] [Ring B] [Algebra K B]
    [Ring A] [Algebra K A] : Prop :=
  ∃ (S : Ideal B) (_ : S.IsTwoSided), S = leftSocle B ∧ Nonempty ((B ⧸ S) ≃ₐ[K] A)

def HasWitness (K A : Type) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ (B : Type) (_ : Ring B) (_ : Algebra K B) (_ : Module.Finite K B),
    IsFrobenius K B ∧ IsSocleQuotient K B A

/-- The idempotent cuts off a semisimple ideal. The complementary corner
surjects onto the input and its socle is a line on which the character acts. -/
def Normalized {B : Type*} [Ring B] [Algebra K B] (ε : A →ₐ[K] K)
    (q : B →ₐ[K] A) : Prop :=
  ∃ e s : B, e * e = e ∧ (∀ x, e * x = x * e) ∧ q e = 0 ∧
    e ∈ leftSocle B ∧
    (∀ a : A, ∃ x : B, e * x = 0 ∧ q x = a) ∧
    s ≠ 0 ∧ e * s = 0 ∧ (∀ x, e * x = 0 → (q x = 0 ↔ ∃ c : K, x = c • s)) ∧
    (∀ x, x * s = ε (q x) • s ∧ s * x = ε (q x) • s) ∧
    (∃ f : B →ₗ[K] K, ∀ x, e * x = 0 → (∀ y, e * y = 0 → f (y * x) = 0) → x = 0) ∧
    (∀ x, e * x = 0 → ε (q x) = 0 → IsNilpotent x)

noncomputable def structureConstants {n : ℕ} (m : Multiplication K J) (e : Basis (Fin n) K J)
    (i j r : Fin n) : K := e.repr (m (e i) (e j)) r

/-- The equation matrix before the transpose used by GAP's row-nullspace routine. -/
noncomputable def equationMatrix {n : ℕ} (m : Multiplication K J) (e : Basis (Fin n) K J) :
    Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n) K := by
  classical
  exact fun (i, j, k) (r, s) =>
    (if s = k then structureConstants m e i j r else 0) -
    (if r = i then structureConstants m e j k s else 0)

def flatten {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : Fin n × Fin n → K :=
  fun p => M p.1 p.2

noncomputable def reshapeForm {n : ℕ} (e : Basis (Fin n) K J)
    (v : Fin n × Fin n → K) : Bilinear K J :=
  e.constr K (fun i => e.constr K (fun j => v (i, j)))

/-- In a multiplication-table presentation, `none` denotes the socle generator. -/
noncomputable def gen {n : ℕ} (e : Basis (Fin n) K J) : Option (Fin n) → Space K J
  | none => socleVector
  | some i => liftRadical (e i)

noncomputable def tableRelations {n : ℕ} (m : Multiplication K J) (e : Basis (Fin n) K J)
    (b : Bilinear K J) : Set (FreeAlgebra K (Option (Fin n))) :=
  Set.range fun ij : Option (Fin n) × Option (Fin n) =>
    FreeAlgebra.ι K ij.1 * FreeAlgebra.ι K ij.2 -
    match ij with
    | (some i, some j) =>
      (∑ r, structureConstants m e i j r • FreeAlgebra.ι K (some r)) +
        gram e b i j • FreeAlgebra.ι K none
    | _ => 0

/-- The table realizes a genuine Frobenius witness, with exactly the given relations. -/
def PresentedWitness (ε : A →ₐ[K] K) {n : ℕ} (e : Basis (Fin n) K (Rad ε))
    (b : Bilinear K (Rad ε)) : Prop :=
  ∃ (r : Ring (Space K (Rad ε))) (alg : Algebra K (Space K (Rad ε)))
    (_ : @Module.Finite K (Space K (Rad ε)) _ r.toAddCommMonoid alg.toModule)
    (q : Space K (Rad ε) →ₐ[K] A),
      IsFrobenius K (Space K (Rad ε)) ∧ SocleQuotient q ∧
      (@Module.finrank K (Space K (Rad ε)) _ r.toAddCommMonoid alg.toModule =
        Module.finrank K A + 1) ∧
      (∀ u v, u * v = table (radMul ε) b u v) ∧
      (∀ u, q u = algebraMap K A u.1 + (u.2.1 : A)) ∧
      Function.Surjective (FreeAlgebra.lift K (gen e)) ∧
      TwoSidedIdeal.ker (FreeAlgebra.lift K (gen e)) =
        TwoSidedIdeal.span (tableRelations (radMul ε) e b)

/-- Recognition from the original admissible presentation, normalization of
arbitrary witnesses, and reconstruction from the QPA equation matrix. -/
theorem main : ∀ {K : Type} [Field K] {g : ℕ} (I : Ideal (FreeAlgebra K (Fin g)))
    [I.IsTwoSided] [Module.Finite K (FreeAlgebra K (Fin g) ⧸ I)] (h : Admissible I)
    {n : ℕ} (e : Basis (Fin n) K (Rad (residue h))),
    let A := FreeAlgebra K (Fin g) ⧸ I
    let ε := residue h
    let m := radMul ε
    Ring.jacobson A = RingHom.ker ε.toRingHom ∧
    (HasWitness K A ↔ ∃ b, passes m e b) ∧
    (∀ {B : Type} [Ring B] [Algebra K B] [Module.Finite K B] (q : B →ₐ[K] A),
      IsFrobenius K B → SocleQuotient q → Normalized ε q) ∧
    (∀ b, passes m e b → PresentedWitness ε e b) ∧
    (∀ b, b ∈ balancedForms m e ↔
      (equationMatrix m e).mulVec (flatten (gram e b)) = 0) ∧
    (∀ {d : ℕ} (v : Fin d → Fin n × Fin n → K),
      (∀ w, Matrix.vecMul w (equationMatrix m e).transpose = 0 ↔ ∃ t : Fin d → K,
        w = ∑ j, t j • v j) →
      ∀ grid : Finset K, (n < grid.card ∨ (∀ a : K, a ∈ grid)) →
        (HasWitness K A ↔ ∃ t : Fin d → K, (∀ i, t i ∈ grid) ∧
          (gram e (combination (fun j => reshapeForm e (v j)) t)).det ≠ 0)) := by
  sorry

end Source

end OMA.S_mo_437526
