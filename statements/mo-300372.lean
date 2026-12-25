/-
Topological Invariance of Chow Varieties via Continuous Algebraic Maps (CAMs)

Source: https://mathoverflow.net/questions/300372
Given a complex projective embedding f : X subset P^n, the p-th Chow monoid
is the disjoint union C_p(X, f) = bigsqcup_{d >= 0} C_{p,d}(X, f) with the
analytic topology on each Chow variety C_{p,d} (and C_{p,0} a singleton).
To prove that the topology is independent of the embedding f, Lawson defines
a continuous algebraic map (CAM) F : X -> Y between projective varieties as a
map whose graph Gamma_F = {(x, F(x))} subset X x Y is closed.

We formalize the exact general-topology core (for compact Hausdorff spaces,
such as complex projective / Chow varieties in the analytic topology):
1. Closed-graph characterization of continuity:
   - If Y is Hausdorff (T2Space Y) and F : X -> Y is continuous, then its graph
     {(x, y) | y = F x} is closed in X x Y.
   - If Y is compact (CompactSpace Y) and the graph of F : X -> Y is closed in
     X x Y, then F is continuous!
   - Combining both: for any compact Hausdorff codomain Y, F is continuous
     iff its graph is closed (i.e., iff F is a CAM).
2. Bijective CAM => Homeomorphism:
   Any bijective map F : X -> Y with closed graph from a compact space X to a
   compact Hausdorff space Y induces a homeomorphism X ≃ₜ Y agreeing with F
   (so a bijective CAM between C_{p,d}(X, f) and C_{p,d}(X, g) preserves the
   analytic topology!).
3. Closure under composition and identity:
   For compact Hausdorff spaces X, Y, Z, the identity has a closed graph, and
   the composition G ∘ F of two closed-graph maps has a closed graph.
4. Disjoint-union (Chow monoid) topological invariance:
   If for every degree d in N we have a bijective closed-graph map
   F_d : C d -> D d between compact Hausdorff spaces C d, D d, then the induced
   map on the disjoint union (Sigma d, C d) -> (Sigma d, D d) is a homeomorphism!
   And if both C 0 and D 0 are singletons (Subsingleton + Nonempty, modeling the
   unique empty cycle of degree 0), the unique map C 0 -> D 0 automatically has
   closed graph and yields a homeomorphism.
5. Sharpness of compactness for closed-graph => continuity:
   The map F : R -> R sending 0 |-> 0 and x |-> 1/x (x != 0) is NOT continuous
   at 0, even though its graph is closed in R x R (Wait: {x*y = 1} union {(0,0)}
   is closed in R x R!).

Not formalized: Zariski-closedness / algebraicity of the graph of the
re-embedding bijection C_{p,d}(X, f) -> C_{p,d}(X, g) between Chow varieties.

Conventions: all spaces live in Type; graphs use {p : X x Y | p.2 = F p.1}.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_300372

/-- Graph of a function F : X -> Y as a subset of X x Y. -/
def funcGraph {X Y : Type} (F : X → Y) : Set (X × Y) :=
  {p | p.2 = F p.1}

/-- Reciprocal function extended by 0 at 0 on R. -/
noncomputable def recipZero (x : ℝ) : ℝ :=
  if x = 0 then 0 else x⁻¹

theorem main : (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] (F : X → Y), Continuous F → IsClosed (funcGraph F)) ∧ (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] (F : X → Y), IsClosed (funcGraph F) → Continuous F) ∧ (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (F : X → Y), IsClosed (funcGraph F) ↔ Continuous F) ∧ (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y] [T2Space Y] (F : X → Y), IsClosed (funcGraph F) → Function.Bijective F → ∃ h : X ≃ₜ Y, ∀ x, h x = F x) ∧ (∀ (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [CompactSpace Y] [CompactSpace Z] [T2Space Z] (F : X → Y) (G : Y → Z), IsClosed (funcGraph F) → IsClosed (funcGraph G) → IsClosed (funcGraph (G ∘ F))) ∧ (∀ (C D : ℕ → Type) [∀ d, TopologicalSpace (C d)] [∀ d, TopologicalSpace (D d)] [∀ d, CompactSpace (C d)] [∀ d, CompactSpace (D d)] [∀ d, T2Space (D d)] (F : ∀ d, C d → D d), (∀ d, IsClosed (funcGraph (F d))) → (∀ d, Function.Bijective (F d)) → ∃ h : (Σ d, C d) ≃ₜ (Σ d, D d), ∀ d x, h ⟨d, x⟩ = ⟨d, F d x⟩) ∧ (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [Subsingleton X] [Nonempty X] [Subsingleton Y] [Nonempty Y] (F : X → Y), IsClosed (funcGraph F) ∧ Function.Bijective F) ∧ (IsClosed (funcGraph recipZero) ∧ ¬ Continuous recipZero) := by sorry

end OMA.S_mo_300372
