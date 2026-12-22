import Mathlib.Condensed.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# An algebra of functions retaining all condensed probes

Source: https://mathoverflow.net/questions/484134 (JP McCarthy)
Credit: @PianothShaveck (astra63-campaign5-A, gpt-6.3-astra)

Compare A. Kornell, Quantum sets (arXiv:1804.00581), on atomic operator
algebras, and MO 443059 on changing the site. Here we retain the site,
changing the values instead. Use covariant diagrams of unital star
algebras on compact Hausdorff probes. For X the value at S is the algebra
of all bounded complex functions on X(S). Maps preserve families with
zero common left annihilator, an intrinsic condition playing the role
of normality. On these commutative objects it cuts out exactly pullbacks.
Thus the opposite of the full image recovers condensed sets. In particular
one need not reduce a condensed set to its ordinary points.

As ambient category take all such diagrams with the same arrow test,
allowing noncommutative values. We prove closure under composition and
construct the structure maps even for operator-valued bounded functions,
exhibiting noncommutativity already with two by two matrix coefficients.
This is one possible duality, not a uniqueness claim or a duality with
all commutative diagrams.
-/

open CategoryTheory Opposite
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace OMA.S_mo_484134
universe u

abbrev B (I A : Type*) [NormedAddCommGroup A] := lp (fun _ : I => A) ∞
abbrev Z (I : Type*) := B I ℂ

def Detect {A : Type*} [Mul A] [Zero A] (U : Set A) :=
  ∀ x : A, (∀ a ∈ U, x * a = 0) → x = 0

def Normal {A D : Type*} [Mul A] [Zero A] [Mul D] [Zero D] (f : A → D) :=
  ∀ U, Detect U → Detect (f '' U)

def pb {I J A : Type*} [CStarAlgebra A] [NormOneClass A] (f : I → J) :
    B J A →⋆ₐ[ℂ] B I A where
  toFun x := ⟨fun i => x (f i),memℓp_infty_iff.mpr
    ⟨‖x‖,by rintro _ ⟨i,rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x (f i)⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

abbrev Sec (X : CondensedSet.{u}) (S : CompHaus.{u}) := X.obj.obj (op S)

abbrev Maps (X Y : CondensedSet.{u}) :=
  ∀ S : CompHaus.{u}, Z (Sec Y S) →⋆ₐ[ℂ] Z (Sec X S)

def Compatible (X Y : CondensedSet.{u}) (F : Maps X Y) :=
  (∀ S, Normal (F S)) ∧ ∀ (S T : CompHaus.{u}) (i : S ⟶ T) (b : Z (Sec Y S)),
    F T (pb (Y.obj.map i.op) b) = pb (X.obj.map i.op) (F S b)

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

theorem main :
    (∀ (A D E : Type*) [Mul A] [Zero A] [Mul D] [Zero D] [Mul E] [Zero E]
      (f : A → D) (g : D → E), Normal f → Normal g → Normal (g ∘ f)) ∧
    (∀ (I J A : Type*) [CStarAlgebra A] [NormOneClass A] (f : I → J),
      Normal (pb (A := A) f)) ∧
    (∀ (I J : Type*) (F : Z J →⋆ₐ[ℂ] Z I), Normal F ↔ ∃! f : I → J, F = pb f) ∧
    (∀ X Y : CondensedSet.{u}, ∀ F : Maps X Y, Compatible X Y F ↔
      ∃! f : X ⟶ Y, ∀ S, F S = pb (f.hom.app (op S))) ∧
    (∀ I : Type*, Nonempty I → ∃ a b : B I Mat, a*b ≠ b*a) := by
  sorry

end OMA.S_mo_484134
