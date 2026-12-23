import Mathlib

namespace OMA.S_mo_365233

open scoped unitInterval Topology
open Topology

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Compact generation and weak Hausdorffness, tested by maps from compact Hausdorff spaces. -/
def IsCGWH (X : Type u) [TopologicalSpace X] : Prop :=
  (∀ A : Set X,
    (∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
      (g : C(K, X)), IsClosed (g ⁻¹' A)) → IsClosed A) ∧
  (∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (g : C(K, X)), IsClosed (Set.range g))

def pathComponentsMap (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f x))
    (fun {_ _} p => ZerothHomotopy.sound (p.map f.continuous))

def genLoopMap {N : Type} (f : C(X, Y)) {x : X} {y : Y} (h : f x = y)
    (p : GenLoop N X x) : GenLoop N Y y :=
  ⟨f.comp p.val, fun t ht => by
    change f (p t) = y
    rw [GenLoop.boundary p t ht, h]⟩

def homotopyGroupMap (n : ℕ) (f : C(X, Y)) (x : X) :
    HomotopyGroup (Fin n) X x → HomotopyGroup (Fin n) Y (f x) :=
  Quotient.map (genLoopMap f rfl) (fun _ _ h =>
    ContinuousMap.HomotopicRel.comp_continuousMap h f)

def IsWeakHomotopyEquivalence (f : C(X, Y)) : Prop :=
  Function.Bijective (pathComponentsMap f) ∧
    ∀ (x : X) (n : ℕ), 1 ≤ n → Function.Bijective (homotopyGroupMap n f x)

def collapseSetoid {A : Type u} (S : Set A) : Setoid A where
  r a b := a = b ∨ (a ∈ S ∧ b ∈ S)
  iseqv := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · rintro a b (rfl | ⟨ha, hb⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hb, ha⟩
    · rintro a b c (rfl | ⟨ha, hb⟩) h
      · exact h
      · rcases h with rfl | ⟨_, hc⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hc⟩

abbrev CubeN (n : ℕ) := Fin n → I

/-- The subset collapsed to the basepoint in the n-th suspension level. -/
def suspensionCollapsed (n : ℕ) (x : X) : Set (CubeN n × X) :=
  {p | p.1 ∈ Cube.boundary (Fin n) ∨ p.2 = x}

/-- The n-th level, namely the smash product of the cubical sphere Sⁿ with X. -/
abbrev SuspensionLevel (n : ℕ) (x : X) := Quotient (collapseSetoid (suspensionCollapsed n x))

def suspensionBase (n : ℕ) (x : X) : SuspensionLevel n x :=
  Quotient.mk _ ((fun _ => 0), x)

def suspensionLevelMap (n : ℕ) (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) :
    C(SuspensionLevel n x, SuspensionLevel n y) where
  toFun := Quotient.map (fun p => (p.1, f p.2)) (by
    intro a b hab
    change a = b ∨ (a ∈ suspensionCollapsed n x ∧ b ∈ suspensionCollapsed n x) at hab
    rcases hab with rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨ha.imp_right (fun (e : a.2 = x) => by rw [e, h]),
        hb.imp_right (fun (e : b.2 = x) => by rw [e, h])⟩)
  continuous_toFun := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_quotient_mk'.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))

/-- Prepend the new suspension coordinate to a representative of a point. -/
def suspensionStep (n : ℕ) (x : X) :
    C(I × SuspensionLevel n x, SuspensionLevel (n + 1) x) where
  toFun p := Quotient.lift (fun q : CubeN n × X => Quotient.mk _ (Fin.cons p.1 q.1, q.2))
    (by
      intro a b hab
      change a = b ∨ (a ∈ suspensionCollapsed n x ∧ b ∈ suspensionCollapsed n x) at hab
      rcases hab with rfl | ⟨ha, hb⟩
      · rfl
      · have push : ∀ q : CubeN n × X, q ∈ suspensionCollapsed n x →
            (Fin.cons p.1 q.1, q.2) ∈ suspensionCollapsed (n + 1) x := by
          rintro q (⟨i, hi⟩ | e)
          · exact Or.inl ⟨i.succ, by simpa using hi⟩
          · exact Or.inr e
        exact Quotient.sound (Or.inr ⟨push a ha, push b hb⟩)) p.2
  continuous_toFun := by
    apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
    apply continuous_quotient_mk'.comp
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_snd.comp continuous_snd)
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using
        (continuous_fst : Continuous fun p : I × (CubeN n × X) => p.1)
    · simp only [Fin.cons_succ]
      fun_prop

def suspendLoop {n m : ℕ} {x : X}
    (p : GenLoop (Fin m) (SuspensionLevel n x) (suspensionBase n x)) :
    GenLoop (Fin (m + 1)) (SuspensionLevel (n + 1) x) (suspensionBase (n + 1) x) := by
  refine ⟨(suspensionStep n x).comp ⟨fun t => (t 0, p (fun i => t i.succ)), ?_⟩, ?_⟩
  · exact (continuous_apply 0).prodMk
      (p.val.continuous.comp (continuous_pi fun i => continuous_apply i.succ))
  · rintro t ⟨i, hi⟩
    change suspensionStep n x (t 0, p (fun i => t i.succ)) = _
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · intro ht
      generalize p (fun i => t i.succ) = z
      refine Quotient.inductionOn z (fun q => ?_)
      apply Quotient.sound
      exact Or.inr ⟨Or.inl ⟨0, by simpa using ht⟩, Or.inr rfl⟩
    · intro ht
      rw [GenLoop.boundary p _ ⟨j, ht⟩]
      exact Quotient.sound (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)

abbrev StableStage (d : ℤ) (x : X) (k : ℕ) :=
  GenLoop (Fin ((1 + d.toNat) + k))
    (SuspensionLevel ((1 + (-d).toNat) + k) x)
    (suspensionBase ((1 + (-d).toNat) + k) x)

abbrev StableRepresentative (d : ℤ) (x : X) := Σ k : ℕ, StableStage d x k

/-- The relations imposing homotopy at each level and the suspension transitions. -/
inductive StableRelation (d : ℤ) (x : X) :
    StableRepresentative d x → StableRepresentative d x → Prop
  | homotopy {k : ℕ} {p q : StableStage d x k} :
      GenLoop.Homotopic p q → StableRelation d x ⟨k, p⟩ ⟨k, q⟩
  | suspension {k : ℕ} (p : StableStage d x k) :
      StableRelation d x ⟨k, p⟩ ⟨k + 1, suspendLoop p⟩

abbrev StableHomotopy (d : ℤ) (x : X) := Quot (StableRelation d x)

def stableHomotopyMap (d : ℤ) (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) :
    StableHomotopy d x → StableHomotopy d y := by
  let push : StableRepresentative d x → StableRepresentative d y := fun ⟨k, p⟩ =>
    ⟨k, genLoopMap (suspensionLevelMap _ f h) (by
      exact Quotient.sound (Or.inr ⟨Or.inr h, Or.inr rfl⟩)) p⟩
  refine Quot.lift (fun p => Quot.mk _ (push p)) (fun a b r => ?_)
  cases r with
  | homotopy hr =>
    exact Quot.sound (.homotopy (ContinuousMap.HomotopicRel.comp_continuousMap hr _))
  | suspension p =>
    refine (Quot.sound (.suspension (push ⟨_, p⟩).2)).trans (congrArg (Quot.mk _) ?_)
    congr 1
    apply GenLoop.ext
    intro t
    change suspensionStep _ y (t 0, suspensionLevelMap _ f h (p (fun i => t i.succ))) =
      suspensionLevelMap _ f h (suspensionStep _ x (t 0, p (fun i => t i.succ)))
    generalize p (fun i => t i.succ) = z
    exact Quotient.inductionOn z (fun _ => rfl)

/--
https://mathoverflow.net/questions/365233, asked by nikola karabatic.

Every weak homotopy equivalence of pointed compactly generated weak Hausdorff spaces
induces a stable equivalence of orthogonal suspension spectra.

The opening paragraph specifies CGWH spaces and the test on path components and on
positive homotopy groups at every source point. Pointed maps preserve the chosen basepoints,
as required for the suspension spectrum functor in that paragraph. The second remark specifies
reduced suspension and allows degenerate basepoints.

For the usual stable equivalence cited in the opening paragraph, use Mandell–May–Shipley–Schwede,
Definition 7.2, Definition 8.3(i–ii) and Proposition 8.7. On orthogonal spectra it is detected by
the integer-graded homotopy groups of the underlying prespectrum.
https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/mmss.pdf

The level indexed by n is
the smash product with the cubical sphere, using the quotient of the cube times the input by
its boundary times the input and the cube times the basepoint. The product with a compact
Hausdorff cube and the collapse of this nonempty closed subset compute the CGWH smash product.
The new suspension coordinate is prepended in both cubes. In degree d, the colimit starts
at level 1 + max(0, −d), with loop dimension 1 + max(0, d), so all loop dimensions
are positive and every integer degree is included. A map on the colimit is an isomorphism
exactly when its underlying function is bijective.

The convergent sequence in the second remark gives the expected counterexample in stable
degree zero, as discussed in https://mathoverflow.net/questions/365233#comment923292_365233
and https://mathoverflow.net/a/149056.

Controls checked in Lean on the pointed discrete two-point space. The nonbasepoint survives
at level zero. At level one, the endpoint 1 collapses and the midpoint 1/2 survives.
The transition to level two collapses a prepended 0 and preserves both midpoint coordinates
when prepending 1/2. For degrees −2, 0 and 2, the starting pairs of level and loop dimension
are (3, 1), (1, 1) and (1, 3), and the next pairs are (4, 2), (2, 2) and (2, 4).
-/
theorem main :
    ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y],
      IsCGWH X → IsCGWH Y →
      ∀ (x : X) (y : Y) (f : C(X, Y)) (h : f x = y),
        IsWeakHomotopyEquivalence f →
          ∀ d : ℤ, Function.Bijective (stableHomotopyMap d f h) := by
  sorry

end OMA.S_mo_365233
