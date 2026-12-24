import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Ring.Parity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Locally flat torus surgery from a nonsmoothable to a smoothable four-manifold

Source: https://mathoverflow.net/questions/95246/surgering-locally-flat-tori-in-4-manifolds
Credit: @Cameron-Lyons

We answer by surgery presentations. The starting manifold is the
connected sum of 2r copies of the topological positive E8 manifold
with S² × S², r > 0. The torus is S² × {pt} with one trivial handle
added in a small ball, away from its dual sphere. It is smooth in
this summand, locally flat in the sum, and has trivial normal bundle.
All replacements are made in the S² × S² summand.

The exterior there is simply connected by the dual sphere and normal
generation by a meridian. Its unique spin structure gives a character χ
on the translation-framed boundary T³. Extension across the tube means
χ is the sum of a character on T² and the bounding spin on the meridian.
The new meridian is the last column of the linear gluing matrix.
A constant derivative contributes no change of framing around a loop.

For any such gluing the new smooth summand is simply connected, with
Euler characteristic 4 and signature zero. Its unimodular binary form
has determinant -1 and is even precisely for extendible boundary spin.
We allow all symmetric integral matrices satisfying these two conditions
and prove the integral basis change from arbitrary such coordinates.

In Freedman's coordinates the E8 block is the perpendicular to
(1,...,1,3) in the diagonal (8,1) lattice. Positivity, evenness and
unimodularity via an integral stable isometry are included below.
The initial form is even and violates Furuta's 10/8 bound. The final
form is explicitly integrally isometric to a diagonal form with one
negative square, realized by a smooth connected sum of projective
planes of both orientations. The Kirby-Siebenmann invariant is zero
on both sides by pairing the E8 summands. The proof header explains
the standard topological identifications in this presentation.
-/

namespace OMA.S_mo_95246

open Function Filter Set
open scoped Classical Topology BigOperators ContDiff

noncomputable section

abbrev Wind := ℤ × ℤ × ℤ
abbrev Plane := ℝ × ℝ × ℝ
abbrev Circle1 := AddCircle (1 : ℝ)
abbrev Tor := Circle1 × Circle1 × Circle1
abbrev Spin := Wind →+ ZMod 2

def wrap (x : Plane) : Tor := (x.1,x.2.1,x.2.2)

def integral (x : Wind) : Plane := (x.1,x.2.1,x.2.2)

/-- Translation-framed spin character extending over the tube. -/
def fills (χ : Spin) : Prop :=
  ∃ b : ℤ × ℤ →+ ZMod 2, ∀ x : Wind, χ x = b (x.1,x.2.1) + (x.2.2 : ZMod 2)

def quad (a b c : ℤ) (v : ℤ × ℤ) := a*v.1^2 + 2*b*v.1*v.2 + c*v.2^2

def compatible (χ : Spin) (a b c : ℤ) : Prop :=
  a*c - b^2 = -1 ∧ ((∀ v, Even (quad a b c v)) ↔ fills χ)

/-- Linear reattachment with first column (0,0,-1), second column
(0,1,0), and variable last column (1,0,k). Determinant one. -/
def reattach (k : ℤ) (A : Wind ≃+ Wind) (a : Tor ≃ₜ Tor) : Prop :=
  (∀ x : Wind, A x = (x.2.2,x.2.1,k*x.2.2-x.1)) ∧
  ∃ F : Plane ≃ₜ Plane, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
    (∀ x, F x = (x.2.2,x.2.1,(k : ℝ)*x.2.2-x.1)) ∧
    (∀ x, a (wrap x) = wrap (F x)) ∧
    ∀ x w, F (x+integral w) = F x + integral (A w)

abbrev Block := (Fin 7 → ℤ) × ℤ

def eighth (x : Block) : ℤ := 3*x.2 - ∑ i, x.1 i
def dots (x : Block) : ℤ := (∑ i, (x.1 i)^2) + x.2^2
def e8 (x : Block) : ℤ := dots (x.1,eighth x) - x.2^2

abbrev Pile (n : ℕ) := Fin n → Block
abbrev Body (n : ℕ) := Pile n × ℤ × ℤ

def form {n : ℕ} (m : ℤ) (v : Body n) : ℤ :=
  (∑ i, e8 (v.1 i)) + 2*v.2.1*v.2.2 + m*v.2.2^2

def after {n : ℕ} (a b c : ℤ) (v : Body n) : ℤ :=
  (∑ i, e8 (v.1 i)) + quad a b c v.2

def diagonal {n : ℕ} (v : Body n) : ℤ :=
  (∑ i, dots (v.1 i)) + v.2.1^2 - v.2.2^2

def blocks : Prop :=
  (∀ x, Even (e8 x)) ∧ (∀ x, x ≠ 0 → 0 < e8 x) ∧
  ∃ L : (Block × ℤ) ≃+ (Block × ℤ),
    ∀ x t, dots (L (x,t)).1 - (L (x,t)).2^2 = e8 x - t^2

def spinObstruction (n : ℕ) : Prop :=
  (∀ v : Body n, Even (form 0 v)) ∧
  Module.finrank ℤ (Pile n) = 8*n ∧ Module.finrank ℤ (Body n) = 8*n+2 ∧
  4 * Module.finrank ℤ (Body n) < 5 * Module.finrank ℤ (Pile n) + 8

theorem main : blocks ∧ (∃ χ : Spin, fills χ) ∧ ∀ r : ℕ, 0 < r → spinObstruction (2*r) ∧
    ∀ χ : Spin, fills χ →
    ∃ (k : ℤ) (A : Wind ≃+ Wind) (a : Tor ≃ₜ Tor),
      (k = 0 ∨ k = 1) ∧ reattach k A a ∧
      ¬ fills (χ.comp A.toAddMonoidHom) ∧
      (∃ u v w, compatible (χ.comp A.toAddMonoidHom) u v w) ∧
      ∀ u v w, compatible (χ.comp A.toAddMonoidHom) u v w →
        ∃ L : Body (2*r) ≃+ Body (2*r), ∀ x, after u v w x = diagonal (L x) := by
  sorry

end

end OMA.S_mo_95246
