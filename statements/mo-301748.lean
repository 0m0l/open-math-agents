import Mathlib

/-!
# Smooth functions with values in a bornological vector space

Source: https://mathoverflow.net/questions/301748

For an open set U in ℝⁿ (or more generally a manifold) and a separated bornological
real vector space V, can one give the scalar and V-valued smooth function spaces
canonical bornologies making C∞(U,V) isomorphic to C∞(U) ⊗̂ V as bornological
vector spaces? The claim below is the existence assertion for all Euclidean open
sets, with no completeness assumption on V. In particular, dimension zero is allowed.

We use convex vector bornologies. A separated convex bornology has a basis of
normed disks, and a complete convex bornology has a basis of Banach disks.
Smoothness into V means local factorization through a bounded linear map
from a normed space, with a smooth map into that normed space. The completed
projective tensor product is specified by its universal property. Its proposed
isomorphism with the smooth function space is expressed by transporting the
universal property to that space. The statement allows any choices of the two
bornologies and any bornological linear isomorphism.
-/

namespace OMA.S_mo_301748

open Set

def NormBounded {E : Type} [SeminormedAddCommGroup E] (s : Set E) : Prop :=
  ∃ R : ℝ, ∀ x ∈ s, ‖x‖ ≤ R

structure VectorBornology (V : Type) [AddCommGroup V] [Module ℝ V] where
  bounded : Set V → Prop
  singleton : ∀ v, bounded {v}
  mono : ∀ {s t}, s ⊆ t → bounded t → bounded s
  union : ∀ {s t}, bounded s → bounded t → bounded (s ∪ t)
  smul : ∀ (r : ℝ) {s}, bounded s → bounded ((r • ·) '' s)
  disk : ∀ {s}, bounded s → ∃ t, s ⊆ t ∧ bounded t ∧ Convex ℝ t ∧ Balanced ℝ t

def BoundedLinear {V W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (B : VectorBornology V) (C : VectorBornology W)
    (f : V →ₗ[ℝ] W) : Prop :=
  ∀ s, B.bounded s → C.bounded (f '' s)

def DiskPresentation {V : Type} [AddCommGroup V] [Module ℝ V]
    (B : VectorBornology V) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set V) : Prop :=
  ∃ j : E →ₗ[ℝ] V, Function.Injective j ∧
    (∀ t, NormBounded t → B.bounded (j '' t)) ∧
    ∃ t, NormBounded t ∧ s ⊆ j '' t

def Separated {V : Type} [AddCommGroup V] [Module ℝ V] (B : VectorBornology V) : Prop :=
  ∀ s, B.bounded s →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E), DiskPresentation B E s

def Complete {V : Type} [AddCommGroup V] [Module ℝ V] (B : VectorBornology V) : Prop :=
  ∀ s, B.bounded s →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E),
      DiskPresentation B E s

def BoundedBilinear {V W Z : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
    (B : VectorBornology V) (C : VectorBornology W) (D : VectorBornology Z)
    (f : V →ₗ[ℝ] W →ₗ[ℝ] Z) : Prop :=
  ∀ s t, B.bounded s → C.bounded t → D.bounded (Set.image2 (fun v w => f v w) s t)

def IsCompletedTensor {V W Z : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
    (B : VectorBornology V) (C : VectorBornology W) (D : VectorBornology Z) : Prop :=
  Complete D ∧ ∃ i : V →ₗ[ℝ] W →ₗ[ℝ] Z, BoundedBilinear B C D i ∧
    ∀ (Y : Type) [AddCommGroup Y] [Module ℝ Y] (F : VectorBornology Y), Complete F →
      ∀ b : V →ₗ[ℝ] W →ₗ[ℝ] Y, BoundedBilinear B C F b →
        ∃! g : Z →ₗ[ℝ] Y, BoundedLinear D F g ∧ ∀ v w, g (i v w) = b v w

noncomputable def zeroExtend {n : ℕ} {U : Set (Fin n → ℝ)} (f : U → ℝ)
    (x : Fin n → ℝ) : ℝ := by
  classical
  exact if h : x ∈ U then f ⟨x, h⟩ else 0

noncomputable def ScalarSmooth {n : ℕ} (U : Set (Fin n → ℝ)) : Submodule ℝ (U → ℝ) where
  carrier := {f | ContDiffOn ℝ ⊤ (zeroExtend f) U}
  zero_mem' := by
    exact (contDiffOn_const (c := (0 : ℝ))).congr fun x hx => by simp [zeroExtend, hx]
  add_mem' := by
    intro f g hf hg
    change ContDiffOn ℝ ⊤ (zeroExtend f) U at hf
    change ContDiffOn ℝ ⊤ (zeroExtend g) U at hg
    exact (hf.add hg).congr fun x hx => by simp [zeroExtend, hx]
  smul_mem' := by
    intro a f hf
    change ContDiffOn ℝ ⊤ (zeroExtend f) U at hf
    exact ((contDiffOn_const (c := a)).smul hf).congr fun x hx => by simp [zeroExtend, hx]

def LocallySmooth {n : ℕ} {U : Set (Fin n → ℝ)} {V : Type}
    [AddCommGroup V] [Module ℝ V] (B : VectorBornology V) (f : U → V) : Prop :=
  ∀ x : U, ∃ (N : Set (Fin n → ℝ)), IsOpen N ∧ x.val ∈ N ∧
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (l : E →ₗ[ℝ] V) (g : (Fin n → ℝ) → E),
      (∀ s, NormBounded s → B.bounded (l '' s)) ∧ ContDiffOn ℝ ⊤ g N ∧
      ∀ y : U, y.val ∈ N → f y = l (g y.val)

/-- Local factorization is closed under linear combinations by taking products of
the local normed spaces on the intersection of the neighborhoods. -/
def VectorSmooth {n : ℕ} (U : Set (Fin n → ℝ)) {V : Type}
    [AddCommGroup V] [Module ℝ V] (B : VectorBornology V) : Submodule ℝ (U → V) :=
  Submodule.span ℝ {f | LocallySmooth B f}

theorem main :
    ∀ (n : ℕ) (U : Set (Fin n → ℝ)), IsOpen U →
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (B : VectorBornology V), Separated B →
        ∃ (A : VectorBornology (ScalarSmooth U)) (C : VectorBornology (VectorSmooth U B)),
          IsCompletedTensor A B C := by
  sorry

end OMA.S_mo_301748
