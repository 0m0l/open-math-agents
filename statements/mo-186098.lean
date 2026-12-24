import Mathlib

/-!
# Model structures on nonnegatively graded differential graded algebras

Source: https://mathoverflow.net/questions/186098

Fix a field k. Consider associative unital differential graded k-algebras in
nonnegative cohomological degrees, with differential of degree +1 and with no
graded commutativity requirement. The weak equivalences are quasi-isomorphisms
in both proposed model structures. Case 1 prescribes the cofibrations to be
the degreewise surjections. Case 2 prescribes the fibrations to be maps f
such that multiplication induces, for every p, q ≥ 0, the isomorphism
  im(f in degree p) ⊗ₖ (A^q / (im(f in degree 1) A^(q-1)))
      ≅ (im(f in degree p) A^q) / (im(f in degree p+1) A^(q-1)).
Products of subspaces mean linear spans of products. The tensor product is
over the ground field in the posted formula. We use q = n - p and take
A^(-1) = 0, so q = 0 has zero denominators. The assertion is that neither
prescription gives a model structure on the full category.
-/

namespace OMA.S_mo_186098

open CategoryTheory HomotopicalAlgebra
open scoped TensorProduct

/-- An associative nonnegatively graded cochain algebra, in internal direct sum form. -/
structure DGA (k : Type) [Field k] where
  carrier : Type
  [ring : Ring carrier]
  [algebra : Algebra k carrier]
  grade : ℕ → Submodule k carrier
  internal : DirectSum.IsInternal grade
  one_mem : (1 : carrier) ∈ grade 0
  mul_mem {p q : ℕ} {x y : carrier} :
    x ∈ grade p → y ∈ grade q → x * y ∈ grade (p + q)
  d : carrier →ₗ[k] carrier
  d_mem {n : ℕ} {x : carrier} : x ∈ grade n → d x ∈ grade (n + 1)
  d_sq (x : carrier) : d (d x) = 0
  leibniz {p q : ℕ} {x y : carrier} (hx : x ∈ grade p) (hy : y ∈ grade q) :
    d (x * y) = d x * y + (-1 : k) ^ p • (x * d y)

variable {k : Type} [Field k]

instance (A : DGA k) : Ring A.carrier := A.ring
instance (A : DGA k) : Algebra k A.carrier := A.algebra

/-- A degree-preserving algebra homomorphism commuting with the differential. -/
structure Hom (B A : DGA k) where
  hom : B.carrier →ₐ[k] A.carrier
  grade_mem {n : ℕ} {x : B.carrier} : x ∈ B.grade n → hom x ∈ A.grade n
  comm_d (x : B.carrier) : hom (B.d x) = A.d (hom x)

instance : Category (DGA k) where
  Hom := Hom
  id A := ⟨AlgHom.id k A.carrier, fun h => h, fun _ => rfl⟩
  comp f g :=
    ⟨g.hom.comp f.hom, fun h => g.grade_mem (f.grade_mem h),
      fun x => by
        simp only [AlgHom.comp_apply, f.comm_d, g.comm_d]⟩
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc f g h := rfl

def boundaries (A : DGA k) : ℕ → Submodule k A.carrier
  | 0 => ⊥
  | n + 1 => (A.grade n).map A.d

/-- Surjectivity and injectivity of the maps on cycles modulo boundaries. -/
def IsQuasiIso {B A : DGA k} (f : B ⟶ A) : Prop :=
  ∀ n : ℕ,
    (∀ y ∈ A.grade n, A.d y = 0 →
      ∃ x ∈ B.grade n, B.d x = 0 ∧ y - f.hom x ∈ boundaries A n) ∧
    (∀ x ∈ B.grade n, B.d x = 0 →
      f.hom x ∈ boundaries A n → x ∈ boundaries B n)

def DegreewiseSurjective {B A : DGA k} (f : B ⟶ A) : Prop :=
  ∀ n : ℕ, ∀ y ∈ A.grade n, ∃ x ∈ B.grade n, f.hom x = y

def image {B A : DGA k} (f : B ⟶ A) (p : ℕ) : Submodule k A.carrier :=
  (B.grade p).map f.hom.toLinearMap

def products {B A : DGA k} (f : B ⟶ A) (p q : ℕ) : Submodule k A.carrier :=
  Submodule.span k {z | ∃ (b : image f p) (x : A.grade q),
    z = (b : A.carrier) * (x : A.carrier)}

def productElement {B A : DGA k} {f : B ⟶ A} {p q : ℕ}
    (b : image f p) (x : A.grade q) : products f p q :=
  ⟨(b : A.carrier) * (x : A.carrier), Submodule.subset_span ⟨b, x, rfl⟩⟩

def nextProducts {B A : DGA k} (f : B ⟶ A) (p : ℕ) :
    ℕ → Submodule k A.carrier
  | 0 => ⊥
  | q + 1 => products f (p + 1) q

/-- The prescribed isomorphism must exist as the map induced by multiplication. -/
def HasMultiplicationIso {B A : DGA k} (f : B ⟶ A) : Prop :=
  ∀ p q : ℕ,
    nextProducts f p q ≤ products f p q ∧
    let V := (nextProducts f 0 q).comap (A.grade q).subtype
    let W := (nextProducts f p q).comap (products f p q).subtype
    ∃ e : (image f p ⊗[k] (A.grade q ⧸ V)) ≃ₗ[k] (products f p q ⧸ W),
      ∀ (b : image f p) (x : A.grade q),
        e (b ⊗ₜ[k] V.mkQ x) = W.mkQ (productElement b x)

def CaseOne (k : Type) [Field k] : Prop :=
  ∃ M : ModelCategory (DGA k),
    letI := M
    (∀ {B A : DGA k} (f : B ⟶ A), weakEquivalences (DGA k) f ↔ IsQuasiIso f) ∧
    (∀ {B A : DGA k} (f : B ⟶ A), cofibrations (DGA k) f ↔ DegreewiseSurjective f)

def CaseTwo (k : Type) [Field k] : Prop :=
  ∃ M : ModelCategory (DGA k),
    letI := M
    (∀ {B A : DGA k} (f : B ⟶ A), weakEquivalences (DGA k) f ↔ IsQuasiIso f) ∧
    (∀ {B A : DGA k} (f : B ⟶ A), fibrations (DGA k) f ↔ HasMultiplicationIso f)

/-- Neither of the two proposed model structures exists over any field. -/
theorem main : ∀ (k : Type) [Field k], ¬ CaseOne k ∧ ¬ CaseTwo k := by
  sorry

end OMA.S_mo_186098
