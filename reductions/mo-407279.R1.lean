import OMAStatements.S_mo_407279

-- Credit: @bigdegenenergy
namespace OMA.R_mo_407279_R1

open Set Topology OMA.S_mo_407279

/-!
The wedge model identifies exactly the selected points of the sphere summands
with an extra point. The extra point also represents the empty wedge.
The source condition is a based homotopy equivalence at a common suspension
stage, so the summand dimensions need not agree.
-/
def H1 : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [PathConnectedSpace X] [PathConnectedSpace Y]
    [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)],
    CWComplex.Finite (univ : Set X) → CWComplex.Finite (univ : Set Y) →
    ∀ (x : X) (y : Y) (f : C(X, Y)), f x = y →
      (∃ (m : ℕ) (s : Sphere m) (l : ℕ) (d : Fin l → ℕ)
          (b : ∀ i, Sphere (d i)),
        let atBase := Sum.elim (fun z : Σ i, Sphere (d i) => z.2 = b z.1)
          (fun _ : Unit => (() : Unit) = ())
        let r := fun u v => atBase u ∧ atBase v
        let w : Quot r := Quot.mk r (Sum.inr ())
        let p := smash x s x s
        ∃ (e : C(Quot r, Susp x s)) (g : C(Susp x s, Quot r)),
          e w = p ∧ g p = w ∧
          (e.comp g).HomotopicRel (ContinuousMap.id _) {p} ∧
          (g.comp e).HomotopicRel (ContinuousMap.id _) {w}) →
      ZeroOnStems x y f → StablyNull x y f

def H2 : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [PathConnectedSpace X] [PathConnectedSpace Y]
    [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)],
    CWComplex.Finite (univ : Set X) → CWComplex.Finite (univ : Set Y) →
    ∀ (x : X) (y : Y) (f : C(X, Y)), f x = y →
      (¬ ∃ (m : ℕ) (s : Sphere m) (l : ℕ) (d : Fin l → ℕ)
          (b : ∀ i, Sphere (d i)),
        let atBase := Sum.elim (fun z : Σ i, Sphere (d i) => z.2 = b z.1)
          (fun _ : Unit => (() : Unit) = ())
        let r := fun u v => atBase u ∧ atBase v
        let w : Quot r := Quot.mk r (Sum.inr ())
        let p := smash x s x s
        ∃ (e : C(Quot r, Susp x s)) (g : C(Susp x s, Quot r)),
          e w = p ∧ g p = w ∧
          (e.comp g).HomotopicRel (ContinuousMap.id _) {p} ∧
          (g.comp e).HomotopicRel (ContinuousMap.id _) {w}) →
      ZeroOnStems x y f → ZeroOnIntegralHomology f → StablyNull x y f

theorem main : H1 → H2 → type_of% @OMA.S_mo_407279.main := by
  classical
  intro h1 h2 X Y _ _ _ _ _ _ _ _ hX hY x y f hf hst hhom
  by_cases hw : ∃ (m : ℕ) (s : Sphere m) (l : ℕ) (d : Fin l → ℕ)
      (b : ∀ i, Sphere (d i)),
    let atBase := Sum.elim (fun z : Σ i, Sphere (d i) => z.2 = b z.1)
      (fun _ : Unit => (() : Unit) = ())
    let r := fun u v => atBase u ∧ atBase v
    let w : Quot r := Quot.mk r (Sum.inr ())
    let p := smash x s x s
    ∃ (e : C(Quot r, Susp x s)) (g : C(Susp x s, Quot r)),
      e w = p ∧ g p = w ∧
      (e.comp g).HomotopicRel (ContinuousMap.id _) {p} ∧
      (g.comp e).HomotopicRel (ContinuousMap.id _) {w}
  · exact h1 X Y hX hY x y f hf hw hst
  · exact h2 X Y hX hY x y f hf hw hst hhom

end OMA.R_mo_407279_R1
