import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# MO 278737. Reconstruction of differential forms from plots

https://mathoverflow.net/questions/278737

The second question asks for assumptions in infinite dimensions. Here is a
sufficient criterion for a real vector space manifold E, with no dimension
bound. Use smooth evaluation on plots for smooth sections, and assume plots
detect continuity of scalar functions on finite powers. The key analytic
hypothesis is vector-valued Taylor expansion of plots along affine slices
with smooth quadratic remainders. The remaining plot hypotheses are closure
under forming affine families and polynomial combinations of plots, and the
derivative of an affine map. All these hypotheses concern the calculus of E
alone; none concern locality or extension of differential forms.

Use global Euclidean parameter spaces, as suffices on a basis of balls by
smooth coordinate changes. A sheaf form assigns a smooth alternating form
to each plot, naturally under smooth reparametrization. Only two kinds of
naturality are needed here: affine slices and the two polynomial graphs
t ↦ (t,0), t ↦ (t,(tᵢtⱼ)). We ask for just these consequences of naturality.
Pullbacks of smooth sections are the injection in the question. We prove
every sheaf form has a unique preimage, deriving first-jet locality rather
than imposing it.
-/
namespace OMA.S_mo_278737
open scoped ContDiff
abbrev V (I : Type) := I → ℝ
abbrev K (k : ℕ) := Fin k
abbrev Quad (k : ℕ) := K k ⊕ (K k × K k)
variable {E : Type} [AddCommGroup E] [Module ℝ E] {k : ℕ}

def basis (i : K k) : V (K k) := Pi.single i 1
def lin {I : Type} [Fintype I] (v : I → E) (t : V I) := ∑ i, t i • v i
def aff {I : Type} [Fintype I] (x : E) (v : I → E) (t : V I) := x + lin v t
def graph (b : Bool) (t : V (K k)) : V (Quad k) :=
  Sum.elim t (fun ij => if b then t ij.1 * t ij.2 else 0)
def extend (x : E) (v : K k → E) (r : K k → K k → V (K k) → E) (z : V (Quad k)) :=
  aff x v (z ∘ Sum.inl) + ∑ i, ∑ j, z (.inr (i,j)) • r i j (z ∘ Sum.inl)
def family {I : Type} (x : V I → E) (v : K k → V I → E) (t : V (I ⊕ K k)) :=
  aff (x (t ∘ Sum.inl)) (fun i => v i (t ∘ Sum.inl)) (t ∘ Sum.inr)

structure Calculus (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (k : ℕ) where
  plot : {I : Type} → [Fintype I] → (V I → E) → Prop
  D : {I : Type} → [Fintype I] → (V I → E) → V I → V I → E
  affine : ∀ {I : Type} [Fintype I] x (v : I → E), plot (aff x v)
  daff : ∀ {I : Type} [Fintype I] x (v : I → E) u, D (aff x v) 0 u = lin v u
  families : ∀ {I : Type} [Fintype I] (x : V I → E) (v : K k → V I → E),
    plot x → (∀ i, plot (v i)) → plot (family x v)
  constant : ∀ {I : Type} [Fintype I] x, plot (fun _ : V I => x)
  extendPlot : ∀ x (v : K k → E) r, (∀ i j, plot (r i j)) → plot (extend x v r)
  taylor : ∀ {I : Type} [Fintype I] (p : V I → E), plot p → ∀ (a : V I) (u : K k → V I),
    ∃ r : K k → K k → V (K k) → E, (∀ i j, plot (r i j)) ∧ ∀ t,
      p (aff a u t) = aff (p a) (D p a ∘ u) t + ∑ i, ∑ j, (t i * t j) • r i j t
  detect : ∀ f : (K k → E) → ℝ, (∀ {I : Type} [Fintype I] (v : K k → V I → E),
    (∀ i, plot (v i)) → ContDiff ℝ ∞ (fun t => f (fun i => v i t))) → Continuous f

variable [TopologicalSpace E]

structure PlotForm (C : Calculus E k) where
  val : {I : Type} → [Fintype I] → (V I → E) → V I → AlternatingMap ℝ (V I) ℝ (K k)
  smooth : ∀ {I : Type} [Fintype I] (p : V I → E), C.plot p → ∀ (u : K k → V I),
    ContDiff ℝ ∞ (fun a => val p a u)
  slice : ∀ {I : Type} [Fintype I] (p : V I → E), C.plot p → ∀ (a : V I) (u : K k → V I),
    val p a u = val (p ∘ aff a u) 0 basis
  graphs : ∀ p : V (Quad k) → E, C.plot p → ∀ b,
    val (p ∘ graph b) 0 basis = val p 0 (fun i => graph false (basis i))

def Represents {C : Calculus E k} (w : PlotForm C) (θ : E → AlternatingMap ℝ E ℝ (K k)) : Prop :=
  (∀ x, Continuous (fun v => θ x v)) ∧
  (∀ {I : Type} [Fintype I] (x : V I → E) (v : K k → V I → E), C.plot x →
    (∀ i, C.plot (v i)) → ContDiff ℝ ∞ (fun t => θ (x t) (fun i => v i t))) ∧
  (∀ {I : Type} [Fintype I] (p : V I → E), C.plot p → ∀ a u,
    w.val p a u = θ (p a) (C.D p a ∘ u))

theorem main : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (k : ℕ) (C : Calculus E k) (w : PlotForm C), ∃! θ, Represents w θ := by
  sorry

end OMA.S_mo_278737
