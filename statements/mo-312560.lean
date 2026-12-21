import Mathlib

/-!
# Uniqueness of the boundary of a hierarchically hyperbolic group

Source: https://mathoverflow.net/questions/312560
Credit: @qadmium
Conventions: Normalized HHG structures, with finitely many orbits on all domains (BHS, arXiv:1509.00632, §1; Abbott–Behrstock–Russell, arXiv:2208.07930, Def. 3.3 and Rem. 3.4). Choose points in uniformly bounded projection sets and enlarge the common constant. Boundary points are represented by their neighborhood traces on the group, using Durham–Hagen–Sisto, arXiv:1604.01061, Defs. 2.2 and 2.10, Prop. 2.17 and Thm. 3.4. The question concerns the homeomorphism type alone.
-/

namespace OMA.S_mo_312560

open Filter

structure Factor where
  X : Type
  metric : MetricSpace X

instance (C : Factor) : MetricSpace C.X := C.metric

noncomputable def gp {X : Type} [MetricSpace X] (o x y : X) : ℝ :=
  (dist o x + dist o y - dist x y) / 2

def Segment {X : Type} [MetricSpace X] (γ : ℝ → X) (L : ℝ) : Prop :=
  ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, dist (γ s) (γ t) = |s - t|

def Hyperbolic (C : Factor) (E : ℝ) : Prop :=
  (∀ x y : C.X, ∃ γ : ℝ → C.X, γ 0 = x ∧ γ (dist x y) = y ∧
    Segment γ (dist x y)) ∧
  ∀ o x y z : C.X, min (gp o x y) (gp o y z) ≤ gp o x z + E

variable {G I : Type} [Group G]

def WordMetric (d : G → G → ℝ) : Prop :=
  ∃ S : Finset G, (∀ x ∈ S, x⁻¹ ∈ S) ∧
    ∀ x y : G, IsLeast
      {r : ℝ | ∃ l : List G, (∀ a ∈ l, a ∈ S) ∧ l.prod = x⁻¹ * y ∧ r = l.length}
      (d x y)

structure Hierarchy (G I : Type) [Group G] [MulAction G I] where
  d : G → G → ℝ
  C : I → Factor
  proj : (U : I) → G → (C U).X
  orth : Set (I × I)
  center : (U V : I) → (C V).X
  down : (W V : I) → (C W).X → (C V).X
  move : (g : G) → (U : I) → (C U).X ≃ᵢ (C (g • U)).X

namespace Hierarchy

variable [PartialOrder I] [MulAction G I] (H : Hierarchy G I)

def Transverse (U V : I) : Prop := ¬ U ≤ V ∧ ¬ V ≤ U ∧ (U, V) ∉ H.orth

def HasCenter (U V : I) : Prop := U < V ∨ H.Transverse U V

def pd (U : I) (x y : G) : ℝ := dist (H.proj U x) (H.proj U y)

def Domains (E : ℝ) : Prop :=
  (∀ U, Hyperbolic (H.C U) E) ∧
  (∀ U x y, H.pd U x y ≤ E * H.d x y + E) ∧
  (∀ U (z : (H.C U).X), ∃ x, dist (H.proj U x) z ≤ E) ∧
  (Nonempty I → ∃ T : I, ∀ U, U ≤ T) ∧
  (∀ s : Finset I, IsChain (· ≤ ·) (s : Set I) → (s.card : ℝ) ≤ E) ∧
  (∀ U V, (U, V) ∈ H.orth → (V, U) ∈ H.orth ∧ ¬ U ≤ V) ∧
  (∀ U V W, U ≤ V → (V, W) ∈ H.orth → (U, W) ∈ H.orth) ∧
  ∀ T U, U ≤ T → (∃ V, V ≤ T ∧ (V, U) ∈ H.orth) →
    ∃ W, W < T ∧ ∀ V, V ≤ T → (V, U) ∈ H.orth → V ≤ W

def Consistent (E : ℝ) : Prop :=
  (∀ U V, H.Transverse U V → ∀ x,
    min (dist (H.proj V x) (H.center U V)) (dist (H.proj U x) (H.center V U)) ≤ E) ∧
  (∀ V W, V < W → ∀ x, min (dist (H.proj W x) (H.center V W))
    (dist (H.proj V x) (H.down W V (H.proj W x))) ≤ E) ∧
  ∀ U V W, U ≤ V → H.HasCenter V W → H.HasCenter U W →
    dist (H.center U W) (H.center V W) ≤ E

def LargeLinks (E : ℝ) : Prop :=
  ∀ W x y,
    let N := E * H.pd W x y + E
    ∃ s : Finset I, (s.card : ℝ) ≤ N ∧
      (∀ T ∈ s, T < W ∧ dist (H.proj W x) (H.center T W) ≤ N) ∧
      ∀ U, U < W → E ≤ H.pd U x y → ∃ T ∈ s, U ≤ T

def BoundedImage (E : ℝ) : Prop :=
  ∀ V W, V < W → ∀ L : ℝ, 0 ≤ L → ∀ γ : ℝ → (H.C W).X,
    Segment γ L →
    (∀ t ∈ Set.Icc 0 L, E < dist (γ t) (H.center V W)) →
    dist (H.down W V (γ 0)) (H.down W V (γ L)) ≤ E

def Realization (E : ℝ) : Prop :=
  ∀ s : Finset I, (s : Set I).Pairwise (fun U V => (U, V) ∈ H.orth) →
    ∀ p : (U : I) → (H.C U).X, ∃ x : G, ∀ U ∈ s,
      dist (H.proj U x) (p U) ≤ E ∧
      ∀ W, H.HasCenter U W → dist (H.proj W x) (H.center U W) ≤ E

def Uniqueness : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∃ t : ℝ, ∀ x y, t ≤ H.d x y → ∃ U, r ≤ H.pd U x y

def Equivariant (E : ℝ) : Prop :=
  (∃ s : Finset I, ∀ U : I, ∃ V ∈ s, ∃ g : G, g • V = U) ∧
  (∀ (g : G) U V, (g • U ≤ g • V ↔ U ≤ V) ∧
    ((g • U, g • V) ∈ H.orth ↔ (U, V) ∈ H.orth)) ∧
  (∀ (g h : G) U (x : (H.C U).X),
    (⟨(g * h) • U, H.move (g * h) U x⟩ : Σ V, (H.C V).X) =
      ⟨g • h • U, H.move g (h • U) (H.move h U x)⟩) ∧
  (∀ (g : G) U x, dist (H.move g U (H.proj U x)) (H.proj (g • U) (g * x)) ≤ E) ∧
  ∀ (g : G) U V, H.HasCenter U V →
    dist (H.move g V (H.center U V)) (H.center (g • U) (g • V)) ≤ E

def IsHHG : Prop :=
  WordMetric H.d ∧ H.Uniqueness ∧ ∃ E : ℝ, 1 ≤ E ∧ H.Domains E ∧ H.Consistent E ∧
    H.LargeLinks E ∧ H.BoundedImage E ∧ H.Realization E ∧ H.Equivariant E

def Direction {X : Type} [MetricSpace X] (o : X) (z : ℕ → X) : Prop :=
  ∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, R < gp o (z n) (z m)

def Interior (s : Finset I) (a : I → ℝ) (z : (U : I) → ℕ → (H.C U).X)
    (R ε : ℝ) : Set G :=
  {x | ∀ U ∈ s,
    (∀ᶠ n in atTop, R < gp (H.proj U 1) (H.proj U x) (z U n)) ∧
    (∀ V ∈ s, |a V / a U - H.pd V 1 x / H.pd U 1 x| < ε) ∧
    ∀ T, (∀ V ∈ s, (T, V) ∈ H.orth) → H.pd T 1 x / H.pd U 1 x < ε}

def Trace (s : Finset I) (a : I → ℝ) (z : (U : I) → ℕ → (H.C U).X) : Set (Set G) :=
  {A | ∃ R > (0 : ℝ), ∃ ε > (0 : ℝ), H.Interior s a z R ε ⊆ A}

def Boundary : Type :=
  {F : Set (Set G) // ∃ (s : Finset I) (a : I → ℝ) (z : (U : I) → ℕ → (H.C U).X),
    (s : Set I).Pairwise (fun U V => (U, V) ∈ H.orth) ∧
    (∀ U ∈ s, 0 < a U ∧ Direction (H.proj U 1) (z U)) ∧
    ∑ U ∈ s, a U = 1 ∧ F = H.Trace s a z}

instance : TopologicalSpace H.Boundary :=
  TopologicalSpace.generateFrom (Set.range fun A : Set G => {p : H.Boundary | A ∈ p.val})

end Hierarchy

theorem main :
    ∀ (G : Type) [Group G] (I J : Type) [PartialOrder I] [PartialOrder J]
      [MulAction G I] [MulAction G J] (H : Hierarchy G I) (K : Hierarchy G J),
      H.IsHHG → K.IsHHG → Nonempty (H.Boundary ≃ₜ K.Boundary) := by
  sorry

end OMA.S_mo_312560
