import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
The general finite-group question, using the point orbifold [*/G].
The inertia groupoid has objects g and arrows x : x⁻¹gx → g. Its twisted
bundles are described on a total space by sector projections and projective
transport. We identify the representations of the DPR double with these
bundles, including invertibility of transport and the binary fusion spaces.
The latter are spaces of bilinear intertwiners. Thus the result compares
fusion multiplicities, not just the number of labels.

We use the convention in which the coproduct coefficient is γₓ(a,b)
on the output sectors a,b. On the orbifold side the grading is convolution
under multiplication G × G → G, with γ twisting the diagonal transport.
This is the finite gauge orbifold relation. It does not claim that a WZW
realization with any specific Lie group or level always exists.
-/
namespace OMA.S_mo_153264
noncomputable section
open Module

structure Twist (G : Type) [Group G] where
  w : G → G → G → ℂ
  unit : ∀ a b c, ‖w a b c‖ = 1
  norm : ∀ a b, w 1 a b = 1 ∧ w a 1 b = 1 ∧ w a b 1 = 1
  cocycle : ∀ a b c d, w b c d * w a (b*c) d * w a b c = w (a*b) c d * w a b (c*d)

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] (o : Twist G)
def conjBy (g x : G) := x⁻¹ * g * x
def theta (g x y : G) :=
  o.w g x y * o.w x y (conjBy g (x*y)) / o.w x (conjBy g x) y
def gamma (x a b : G) :=
  o.w a b x * o.w x (conjBy a x) (conjBy b x) / o.w a x (conjBy b x)

variable {V : Type} [AddCommGroup V] [Module ℂ V]
abbrev Act (G V : Type) [AddCommGroup V] [Module ℂ V] := G → G → End ℂ V
def sector (D : Act G V) (g : G) := D g 1
def move (D : Act G V) (x : G) := ∑ g, D g x
def assemble (P T : G → End ℂ V) : Act G V := fun g x => P g * T x

def DPR (D : Act G V) : Prop :=
  (∑ g, D g 1) = 1 ∧
  ∀ g x h y, D g x * D h y =
    if h = conjBy g x then theta o g x y • D g (x*y) else 0

def Bundle (P T : G → End ℂ V) : Prop :=
  (∑ g, P g) = 1 ∧ (∀ g h, P g * P h = if h = g then P g else 0) ∧
  T 1 = 1 ∧ (∀ x, Function.Bijective (T x)) ∧
  (∀ g x, P g * T x = T x * P (conjBy g x)) ∧
  ∀ g x y, P g * T x * T y = theta o g x y • (P g * T (x*y))

variable {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

def Fusion (D : Act G U) (E : Act G V) (H : Act G W) (L : U →ₗ[ℂ] V →ₗ[ℂ] W) : Prop :=
  ∀ (g x : G) u v, H g x (L u v) =
    ∑ a, gamma o x a (a⁻¹*g) • L (D a x u) (E (a⁻¹*g) x v)

def Orbifold (D : Act G U) (E : Act G V) (H : Act G W) (L : U →ₗ[ℂ] V →ₗ[ℂ] W) : Prop :=
  (∀ g u v, sector H g (L u v) =
    ∑ a, L (sector D a u) (sector E (a⁻¹*g) v)) ∧
  ∀ x u v, move H x (L u v) =
    ∑ g, ∑ a, gamma o x a (a⁻¹*g) •
      L (sector D a (move D x u)) (sector E (a⁻¹*g) (move E x v))

theorem main :
    ∀ (K : Type) [Group K] [Fintype K] [DecidableEq K] (w : Twist K)
      (A B C : Type) [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
      [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C],
    (∀ D : Act K A, DPR w D → Bundle w (sector D) (move D) ∧
      assemble (sector D) (move D) = D) ∧
    (∀ P T : K → End ℂ A, Bundle w P T → DPR w (assemble P T) ∧
      sector (assemble P T) = P ∧ move (assemble P T) = T) ∧
    ∀ (D : Act K A) (E : Act K B) (H : Act K C),
      DPR w D → DPR w E → DPR w H →
      ∀ L : A →ₗ[ℂ] B →ₗ[ℂ] C, Fusion w D E H L ↔ Orbifold w D E H L := by
  sorry
end
end OMA.S_mo_153264
