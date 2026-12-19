import Mathlib

/-!
# Time-one reachability for families of vector fields

Source: https://mathoverflow.net/questions/419641
Credit: @dzako

Clément Moreno asks whether prescribed time-one flows can reach every
point, or at least every open set, under a Chow-type assumption.
If every real multiple of each allowed field is available, rescaling
an integral curve preserves its endpoints and changes its time to one.
This also works for local segments without assuming completeness.
For a fixed list of generators we consider finite words of forward
time-one maps. A free-time word allows positive or negative times.
Assuming free-time accessibility, the theorem gives a closure criterion
and a sufficient condition in terms of irrationally sampled periodic
flows. The flat two-torus example admits an exact classification.
-/

noncomputable section
namespace OMA.S_mo_419641
open Set Filter
open scoped Topology

def walk {I X : Type*} (f : I → X → X) : List I → X → X
  | [], x => x
  | i::w, x => walk f w (f i x)

def reach {I X : Type*} (f : I → X → X) (x : X) : Set X := Set.range (fun w => walk f w x)

def fixed {I X : Type*} (F : I → ℝ → X → X) := fun i => F i 1

def free {I X : Type*} (F : I → ℝ → X → X) := fun j : I × ℝ => F j.1 j.2
end OMA.S_mo_419641
end

noncomputable section
namespace OMA.S_mo_419641
open Set
open scoped Manifold ContDiff
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

def segment (D : Set ((x : M) → TangentSpace I x)) (a : ℝ) (x y : M) : Prop :=
  ∃ (v : (z : M) → TangentSpace I z) (γ : ℝ → M), v∈D ∧
    IsMIntegralCurveOn γ v (uIcc 0 a) ∧ γ 0=x ∧ γ a=y
end OMA.S_mo_419641
end

noncomputable section
namespace OMA.S_mo_419641
open Set Filter Function
open scoped Topology

def FlowFamily {I X : Type*} (F : I → ℝ → X → X) : Prop :=
  (∀ i x, F i 0 x=x) ∧ ∀ i t s x, F i (t+s) x=F i t (F i s x)
end OMA.S_mo_419641
end

noncomputable section
namespace OMA.S_mo_419641
open Set Filter Function
open scoped Topology

abbrev C := AddCircle (1:ℝ)

abbrev Torus := C × C

def axis (a b : ℝ) (i : Bool) (t : ℝ) (x : Torus) : Torus :=
  if i then (x.1,x.2+((t*b:ℝ):C)) else (x.1+((t*a:ℝ):C),x.2)
end OMA.S_mo_419641
end

noncomputable section
namespace OMA.S_mo_419641
open Set Filter Function
open scoped Topology

def grid {q : ℕ} (x : Torus) (k : Fin q × Fin q) : Torus :=
  (x.1+(k.1:ℕ) • ((1/(q:ℝ):ℝ):C),x.2+(k.2:ℕ) • ((1/(q:ℝ):ℝ):C))
end OMA.S_mo_419641
end

noncomputable section
namespace OMA.S_mo_419641
open Set Function
open scoped Topology Manifold
theorem main :
    (∀ {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
      (D : Set ((x : M) → TangentSpace I x)), (∀ a : ℝ, ∀ v∈D, a • v∈D) → ∀ x y,
      Relation.ReflTransGen (fun u v => ∃ a : ℝ, segment I D a u v) x y ↔
      Relation.ReflTransGen (segment I D 1) x y) ∧
    (∀ {I X : Type} [Countable I] (F : I → ℝ → X → X) (x : X),
      (reach (fixed F) x).Countable) ∧
    (∀ {I X : Type} [TopologicalSpace X] (F : I → ℝ → X → X),
      (∀ i, Continuous (F i 1)) → (∀ x, reach (free F) x=univ) →
      ((∀ x, Dense (reach (fixed F) x)) ↔ ∀ i t x, F i t x∈closure (reach (fixed F) x))) ∧
    (∀ {I X : Type} [TopologicalSpace X] (F : I → ℝ → X → X), FlowFamily F →
      (∀ i, Continuous (F i 1)) → (∀ i x, Continuous (fun t => F i t x)) →
      (∀ i, ∃ p : ℝ, 0<p ∧ Irrational (1/p) ∧ ∀ x, Periodic (fun t => F i t x) p) →
      (∀ x, reach (free F) x=univ) → ∀ x, Dense (reach (fixed F) x)) ∧
    (∀ a b : ℝ, ∀ x : Torus,
      (a≠0 → b≠0 → reach (free (axis a b)) x=univ) ∧
      reach (fixed (axis a b)) x=range (fun k : ℕ×ℕ => (x.1+k.1 • (a:C),x.2+k.2 • (b:C))) ∧
      (Dense (reach (fixed (axis a b)) x) ↔ Irrational a ∧ Irrational b)) ∧
    (∀ q : ℕ, 0<q → ∀ x : Torus,
      reach (fixed (axis (1/q) (1/q))) x=range (grid (q:=q) x) ∧
      (reach (fixed (axis (1/q) (1/q))) x).ncard=q^2) ∧
    (reach (fixed (axis (1/5) (1/5))) (0:Torus)).ncard=25 := by
  sorry
end OMA.S_mo_419641
end
