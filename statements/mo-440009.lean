import Mathlib

noncomputable section
namespace OMA.S_mo_440009
namespace AffineMO
variable {L V : Type} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]

/-- A complex representation, keeping the action explicit so that two actions
on the very same vector space can be compared. -/
structure Action (L V : Type) [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V] where
  act : L →ₗ[ℂ] V →ₗ[ℂ] V
  jac : ∀ x y v, act ⁅x,y⁆ v = act x (act y v) - act y (act x v)

def adj (L : Type) [LieRing L] [LieAlgebra ℂ L] : Action L L where
  act := { toFun := fun x => { toFun := fun y => ⁅x,y⁆, map_add' := lie_add x, map_smul' := fun c y => lie_smul c x y }
           map_add' := by intros; ext; apply add_lie
           map_smul' := by intros; ext; apply smul_lie }
  jac := fun x y z => lie_lie x y z

/-- Simultaneous weights in the coordinates d,h₁,...,hₙ. -/
def wt {n : ℕ} (h : Option (Fin n) → L) (R : Action L V)
    (μ : Option (Fin n) → ℂ) : Submodule ℂ V where
  carrier := {v | ∀ i, R.act (h i) v = μ i • v}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    rw [map_add, hx i, hy i, smul_add]
  smul_mem' := by
    intro c x hx i
    rw [map_smul, hx i, smul_comm]

def weightModule {n : ℕ} (h : Option (Fin n) → L) (R : Action L V) : Prop :=
  (⨆ μ, wt h R μ) = ⊤ ∧ ∀ μ, Module.Finite ℂ (wt h R μ)

/-- Full affine Kac-Moody algebra in its standard principally graded
contragredient realization (including the outer degree derivation).
The indecomposable generalized Cartan matrix has positive null labels.
The minimality condition excludes any nonzero ideal disjoint from the Cartan.
We include the standard root decomposition data of the realization:
finite multiplicities, principal degree zero Cartan, and the projection to
the degree line in the semidirect product. -/
structure Affine (L : Type) [LieRing L] [LieAlgebra ℂ L] (n : ℕ) where
  A : Fin n → Fin n → ℤ
  diag : ∀ i, A i i = 2
  off : ∀ i j, i ≠ j → A i j ≤ 0
  symm : ∀ i j, A i j = 0 ↔ A j i = 0
  connected : ∀ i j, Relation.ReflTransGen (fun a b => A a b ≠ 0) i j
  marks : Fin n → ℕ
  positive : ∀ i, 0 < marks i
  total : 0 < ∑ i, marks i
  null : ∀ i, ∑ j, A i j * (marks j : ℤ) = 0
  h : Option (Fin n) → L
  basisH : LinearIndependent ℂ h
  e : Fin n → L
  f : Fin n → L
  hh : ∀ i j, ⁅h i, h j⁆ = 0
  de : ∀ i, ⁅h none, e i⁆ = e i
  df : ∀ i, ⁅h none, f i⁆ = -f i
  he : ∀ i j, ⁅h (some i), e j⁆ = (A i j : ℂ) • e j
  hf : ∀ i j, ⁅h (some i), f j⁆ = -(A i j : ℂ) • f j
  ef : ∀ i, ⁅e i, f i⁆ = h (some i)
  cross : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0
  serreE : ∀ i j, i ≠ j → (fun t : L => ⁅e i,t⁆)^[(1 - A i j).toNat] (e j) = 0
  serreF : ∀ i j, i ≠ j → (fun t : L => ⁅f i,t⁆)^[(1 - A i j).toNat] (f j) = 0
  generated : ∀ P : L → Prop, P 0 → (∀ i, P (h i)) → (∀ i, P (e i)) →
    (∀ i, P (f i)) → (∀ x y, P x → P y → P (x+y)) →
    (∀ (c : ℂ) x, P x → P (c • x)) → (∀ x y, P x → P y → P ⁅x,y⁆) → ∀ x, P x
  minimal : ∀ I : LieIdeal ℂ L, Disjoint I.toSubmodule (Submodule.span ℂ (Set.range h)) → I = ⊥
  roots : weightModule h (adj L)
  gradeZero : ∀ x, ⁅h none,x⁆ = 0 → ∃ (a : ℂ) (b : Fin n → ℂ),
    x = a • h none + ∑ i, b i • h (some i)
  degree : L →ₗ[ℂ] ℂ
  degreeD : degree (h none) = 1
  derived : ∀ x y : L, degree ⁅x,y⁆ = 0

variable {n : ℕ}

def integrable (G : Affine L n) (R : Action L V) : Prop :=
  weightModule G.h R ∧ ∀ i v, (∃ k : ℕ, (R.act (G.e i))^[k] v = 0) ∧
    (∃ k : ℕ, (R.act (G.f i))^[k] v = 0)

def sameCharacter (G : Affine L n) (R : Action L V) : Prop :=
  ∀ μ, Module.finrank ℂ (wt G.h R μ) = Module.finrank ℂ (wt G.h (adj L) μ)

def isoAdj (R : Action L V) : Prop :=
  ∃ T : L ≃ₗ[ℂ] V, ∀ x y, T ⁅x,y⁆ = R.act x (T y)

/-- Paired evaluations of linear combinations of words of length at most k
on the proposed generator. Letters are arbitrary Lie algebra elements. -/
inductive Words (R : Action L V) (d : L) (v : V) : ℕ → L → V → Prop
  | gen (k) : Words R d v k d v
  | zero (k) : Words R d v k 0 0
  | add {k x y u w} : Words R d v k x u → Words R d v k y w → Words R d v k (x+y) (u+w)
  | scale {k x u} (c : ℂ) : Words R d v k x u → Words R d v k (c • x) (c • u)
  | step {k x u} (a : L) : Words R d v k x u → Words R d v (k+1) ⁅a,x⁆ (R.act a u)

/-- Universal property of a cyclic presentation by all relations of
length at most three, and a generator-and-relations isomorphism test. -/
def smallPresentation (d : L) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (R : Action L W),
    (∀ v, (∀ w, Words R d v 3 0 w → w = 0) ↔
      ∃! T : L →ₗ[ℂ] W, T d = v ∧ ∀ x y, T ⁅x,y⁆ = R.act x (T y)) ∧
    (isoAdj R ↔ ∃ v, (∀ w, ∃ x, Words R d v 2 x w) ∧
      ∀ x w, Words R d v 3 x w → (x = 0 ↔ w = 0))

end AffineMO
open AffineMO

theorem main : ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] (n : ℕ) (G : Affine L n),
    (∃ R : Action L L, integrable G R ∧ sameCharacter G R ∧ ¬ isoAdj R) ∧
    smallPresentation (G.h none) := by sorry

end OMA.S_mo_440009
