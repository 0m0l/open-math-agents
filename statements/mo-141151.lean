import Mathlib

/-!
# Infinite loop spaces

András Szűcs, https://mathoverflow.net/questions/141151

The final question asks whether every continuous map from ΩQA to ΩQB, for connected
spaces A and B, is homotopic to an H-homomorphism.

The sentence defining Q as Ω∞S∞ is read using the derived suspension spectrum.
Before taking reduced suspensions, we replace each input by the geometric
realization of its singular simplicial set, based at the vertex for its given
basepoint. We use the mapping telescope of the sequence ΩⁿΣⁿ of this CW
replacement, with compact-open loop spaces and the basepoint of stage zero.
The structure maps are the iterated loops of the suspension-loop adjunction
units. See Malkiewich, Spectra and Stable Homotopy Theory, Definition 1.5.5,
Examples 2.2.6 and 2.2.8, Proposition 2.2.9, and Example 3.4.23.
https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/malkiewich26.pdf

The phrase connected topological spaces gives `ConnectedSpace` on A and B, and
the use of reduced suspension entails a choice of basepoint in each space.

In the phrase any map, we allow every continuous map. Homotopic means ordinary
homotopy. An H-homomorphism preserves the constant loop and preserves loop
concatenation up to a homotopy relative to the pair of constant loops.

Not stated here: The left-inverse question for QA and QB remains unresolved in
the thread. The proposed classifying-space argument pertains to that question.
The H-homomorphism question is addressed by
https://mathoverflow.net/a/151658.

Control: For A the two-torus and B the circle, the corresponding loop-component
groups are ℤ × ℤ and ℤ. For the function taking value 1 when both coordinates
are nonzero and 0 otherwise, we compared the value on a sum with the sum of the
values across all 625 ordered pairs of vectors in [-2, 2]². The function fixes
zero and fails additivity in 352 cases, including the two coordinate generators.
This checks the component-group obstruction in a basepoint-preserving example.
For the contractible cone with a non-cofibrant basepoint, the singular realization
is a contractible CW complex. Its reduced suspensions and the telescope have
trivial homotopy groups, as required for the derived construction.
-/

namespace OMA.S_mo_141151

universe u v

open scoped unitInterval
open CategoryTheory

structure BasedSpace where
  carrier : Type u
  topology : TopologicalSpace carrier
  point : carrier

instance (A : BasedSpace) : TopologicalSpace A.carrier := A.topology

noncomputable def cwApproximation (A : BasedSpace.{u}) : BasedSpace.{u} :=
  let X := TopCat.of A.carrier
  let vertex := (TopCat.toSSetObj₀Equiv (X := X)).symm A.point
  let realization := SSet.toTop.obj (TopCat.toSSet.obj X)
  { carrier := realization
    topology := inferInstance
    point := SSet.toTop.map (SSet.yonedaEquiv.symm vertex) default }

structure BasedMap (A : BasedSpace.{u}) (B : BasedSpace.{v}) where
  toContinuousMap : C(A.carrier, B.carrier)
  map_point : toContinuousMap A.point = B.point

abbrev loops (A : BasedSpace) := Path A.point A.point

def loopSpace (A : BasedSpace) : BasedSpace where
  carrier := loops A
  topology := inferInstance
  point := Path.refl A.point

def loopMap {A : BasedSpace.{u}} {B : BasedSpace.{v}} (f : BasedMap A B) :
    BasedMap (loopSpace A) (loopSpace B) where
  toContinuousMap :=
    { toFun := fun (p : loops A) =>
        { toContinuousMap := f.toContinuousMap.comp p.toContinuousMap
          source' := by
            change f.toContinuousMap (p 0) = B.point
            rw [p.source, f.map_point]
          target' := by
            change f.toContinuousMap (p 1) = B.point
            rw [p.target, f.map_point] }
      continuous_toFun := by
        apply Path.continuous_uncurry_iff.mp
        exact f.toContinuousMap.continuous.comp
          (continuous_eval : Continuous fun z : loops A × I => z.1 z.2) }
  map_point := Path.ext (funext fun _ => f.map_point)

def suspensionRel (A : BasedSpace) (p q : A.carrier × I) : Prop :=
  (p.1 = A.point ∨ p.2 = 0 ∨ p.2 = 1) ∧
  (q.1 = A.point ∨ q.2 = 0 ∨ q.2 = 1)

def suspension (A : BasedSpace) : BasedSpace where
  carrier := Quot (suspensionRel A)
  topology := inferInstance
  point := Quot.mk _ (A.point, 0)

def suspensionUnit (A : BasedSpace) : BasedMap A (loopSpace (suspension A)) where
  toContinuousMap :=
    { toFun := fun a =>
        { toFun := fun t => Quot.mk (suspensionRel A) (a, t)
          continuous_toFun := continuous_quot_mk.comp (continuous_const.prodMk continuous_id)
          source' := Quot.sound ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
          target' := Quot.sound ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩ }
      continuous_toFun := by
        apply Path.continuous_uncurry_iff.mp
        exact continuous_quot_mk }
  map_point := Path.ext (funext fun _ => Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩)

def iteratedLoop : ℕ → BasedSpace.{u} → BasedSpace.{u}
  | 0, A => A
  | n + 1, A => iteratedLoop n (loopSpace A)

def iteratedLoopMap : (n : ℕ) → {A : BasedSpace.{u}} → {B : BasedSpace.{v}} →
    BasedMap A B → BasedMap (iteratedLoop n A) (iteratedLoop n B)
  | 0, _, _, f => f
  | n + 1, _, _, f => iteratedLoopMap n (loopMap f)

def iteratedSuspension (A : BasedSpace.{u}) : ℕ → BasedSpace.{u}
  | 0 => A
  | n + 1 => suspension (iteratedSuspension A n)

def stage (A : BasedSpace) (n : ℕ) : BasedSpace :=
  iteratedLoop n (iteratedSuspension A n)

def transition (A : BasedSpace) (n : ℕ) : BasedMap (stage A n) (stage A (n + 1)) :=
  iteratedLoopMap n (suspensionUnit (iteratedSuspension A n))

abbrev telescopePieces (A : BasedSpace) := Σ n : ℕ, (stage A n).carrier × I

inductive telescopeRel (A : BasedSpace) : telescopePieces A → telescopePieces A → Prop
  | glue (n : ℕ) (x : (stage A n).carrier) :
      telescopeRel A ⟨n, (x, 1)⟩ ⟨n + 1, ((transition A n).toContinuousMap x, 0)⟩

def stabilizationTelescope (A : BasedSpace) : BasedSpace where
  carrier := Quot (telescopeRel A)
  topology := inferInstance
  point := Quot.mk _ ⟨0, (A.point, 0)⟩

noncomputable def Q (A : BasedSpace) : BasedSpace :=
  stabilizationTelescope (cwApproximation A)

def IsHHomomorphism {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [HSpace X] [HSpace Y] (h : C(X, Y)) : Prop :=
  h HSpace.e = HSpace.e ∧
    (h.comp HSpace.hmul).HomotopicRel (HSpace.hmul.comp (h.prodMap h)) {(HSpace.e, HSpace.e)}

theorem main :
    ∀ (A : BasedSpace.{u}) (B : BasedSpace.{v})
      [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]
      (g : C(loops (Q A), loops (Q B))),
      ∃ h : C(loops (Q A), loops (Q B)), IsHHomomorphism h ∧ g.Homotopic h := by
  sorry

end OMA.S_mo_141151

