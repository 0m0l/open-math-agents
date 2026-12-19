import Mathlib

/-!
Source: https://mathoverflow.net/questions/438100

For every topological space X, subspace A, and degree k ≥ 0, the homology of the
unreduced cubical singular chain complex Q(X,A) is the direct sum of the ordinary
integral relative homology groups H_j(X,A) for 0 ≤ j ≤ k. This is the answer
proposed in Tom Goodwillie's comment.

We state a chain-level form of the answer. The normalized cubical complex
Q/D is the model for ordinary singular homology used in the question.
The complex of unreduced chains and the sum of all nonnegative shifts of Q/D
are naturally chain homotopy equivalent. The shifts here use the unsigned
differential, which gives the same homology as the signed shift. Since the
chain maps and both homotopies are natural in X, they pass to quotients by
the chains of any A ⊆ X, including A empty.
-/

namespace OMA.S_mo_438100

universe u
open CategoryTheory
noncomputable section

abbrev I := unitInterval
abbrev Box (n : ℕ) := Fin n → I
abbrev Cube (X : TopCat.{u}) (n : ℕ) := C(Box n, X)

def facePoint {n : ℕ} (i : Fin (n + 1)) (b : I) : C(Box n, Box (n + 1)) :=
  ⟨Fin.insertNth (α := fun _ => I) i b, continuous_pi fun j => by
    by_cases h : j = i
    · subst j
      simpa only [Fin.insertNth_apply_same] using (continuous_const : Continuous fun _ : Box n => b)
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
      simpa only [Fin.insertNth_apply_succAbove] using (continuous_apply k : Continuous fun x : Box n => x k)⟩

def face {X : TopCat.{u}} {n : ℕ} (i : Fin (n + 1)) (b : I) (s : Cube X (n + 1)) :
    Cube X n := s.comp (facePoint i b)

def Deg {X : TopCat.{u}} {n : ℕ} (s : Cube X n) : Prop :=
  ∃ i : Fin n, ∀ x y : Box n, (∀ j ≠ i, x j = y j) → s x = s y

abbrev Q (X : TopCat.{u}) (n : ℕ) := Cube X n →₀ ℤ
abbrev N (X : TopCat.{u}) (n : ℕ) := {s : Cube X n // ¬ Deg s} →₀ ℤ

def gen {α : Type u} (s : α) : α →₀ ℤ := Finsupp.single s 1

def lin {α : Type u} {M : Type*} [AddCommGroup M] [Module ℤ M]
    (f : α → M) : (α →₀ ℤ) →ₗ[ℤ] M := Finsupp.linearCombination ℤ f

def πgen {X : TopCat.{u}} {n : ℕ} (s : Cube X n) : N X n := by
  classical
  exact if h : ¬ Deg s then gen ⟨s, h⟩ else 0

def proj (X : TopCat.{u}) (n : ℕ) : Q X n →ₗ[ℤ] N X n := lin πgen

def qMap {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) : Q X n →ₗ[ℤ] Q Y n :=
  lin fun s => gen (f.hom.comp s)

def nMap {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) : N X n →ₗ[ℤ] N Y n :=
  lin fun s => πgen (f.hom.comp s.val)

def qD (X : TopCat.{u}) (n : ℕ) : Q X (n + 1) →ₗ[ℤ] Q X n :=
  lin fun s => ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) •
    (gen (face i 0 s) - gen (face i 1 s))

def nD (X : TopCat.{u}) (n : ℕ) : N X (n + 1) →ₗ[ℤ] N X n :=
  lin fun s => proj X n (qD X n (gen s.val))

/-- The degree n group of the direct sum of all nonnegative shifts. -/
def Shifted (X : TopCat.{u}) : ℕ → ModuleCat.{u} ℤ
  | 0 => ModuleCat.of ℤ (N X 0)
  | n + 1 => @ModuleCat.of ℤ _ (N X (n + 1) × Shifted X n) _ Prod.instModule

def shiftedMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (n : ℕ) → Shifted X n →ₗ[ℤ] Shifted Y n
  | 0 => nMap f 0
  | n + 1 => (nMap f (n + 1)).prodMap (shiftedMap f n)

def shiftedD (X : TopCat.{u}) : (n : ℕ) → Shifted X (n + 1) →ₗ[ℤ] Shifted X n
  | 0 => (nD X 0).comp (LinearMap.fst ℤ _ _)
  | n + 1 => (nD X (n + 1)).prodMap (shiftedD X n)

structure Data where
  C : TopCat.{u} → ℕ → ModuleCat.{u} ℤ
  map : {X Y : TopCat.{u}} → (X ⟶ Y) → (n : ℕ) → C X n →ₗ[ℤ] C Y n
  d : (X : TopCat.{u}) → (n : ℕ) → C X (n + 1) →ₗ[ℤ] C X n

def cubical : Data.{u} := ⟨fun X n => ModuleCat.of ℤ (Q X n), qMap, qD⟩
def shifted : Data.{u} := ⟨Shifted, shiftedMap, shiftedD⟩

structure Op (F G : Data.{u}) (n m : ℕ) where
  app : (X : TopCat.{u}) → F.C X n →ₗ[ℤ] G.C X m
  natural : ∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (c : F.C X n),
    G.map f m (app X c) = app Y (F.map f n c)

structure ChainMap (F G : Data.{u}) where
  op : (n : ℕ) → Op F G n n
  comm : ∀ X n c, G.d X n ((op (n + 1)).app X c) = (op n).app X (F.d X n c)

structure ChainEquivalence (F G : Data.{u}) where
  forward : ChainMap F G
  inverse : ChainMap G F
  leftHomotopy : (n : ℕ) → Op F F n (n + 1)
  rightHomotopy : (n : ℕ) → Op G G n (n + 1)
  leftZero : ∀ X c, F.d X 0 ((leftHomotopy 0).app X c) =
    (inverse.op 0).app X ((forward.op 0).app X c) - c
  rightZero : ∀ X c, G.d X 0 ((rightHomotopy 0).app X c) =
    (forward.op 0).app X ((inverse.op 0).app X c) - c
  leftSucc : ∀ X n c, F.d X (n + 1) ((leftHomotopy (n + 1)).app X c) +
    (leftHomotopy n).app X (F.d X n c) =
      (inverse.op (n + 1)).app X ((forward.op (n + 1)).app X c) - c
  rightSucc : ∀ X n c, G.d X (n + 1) ((rightHomotopy (n + 1)).app X c) +
    (rightHomotopy n).app X (G.d X n c) =
      (forward.op (n + 1)).app X ((inverse.op (n + 1)).app X c) - c

theorem main : Nonempty (ChainEquivalence cubical.{u} shifted.{u}) := by
  sorry

end

end OMA.S_mo_438100
