import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Basic
import Mathlib.Topology.Connected.Basic

/-!
# MathOverflow 480266: Birational change the variety to the higher model if the nonKLT locus is connected?

Source: https://mathoverflow.net/questions/480266 (asked 2024-10-08).

The question is about the proof of Corollary 1.4.5 (inversion of adjunction) in Birkar, Cascini,
Hacon and McKernan, "Existence of minimal models for varieties of log general type" (BCHM).
If `(X, Δ)` is not PLT near the coefficient-one component `S'`, BCHM extract the divisors of log
discrepancy `≤ 0`, giving a projective birational morphism `π : Y → X` with
`K_Y + Γ = π^*(K_X + Δ)`; "by the connectedness principle" the non-klt locus of `(Y, Γ)` is
connected, and then BCHM replace `X` by `Y`. The asker wants to know how connectedness is used.
Chen Jiang's comment on the question gives the answer: connectedness guarantees that if a non-klt
centre meets `S'`, then a non-klt centre meets the strict transform `S̃` of `S'`. This file states
that claim and its consequences, in an abstract model that keeps exactly the data the argument uses.

**The model (read this first).** Mathlib has no varieties, divisors or log discrepancies, so a log
pair is recorded only through the data that the argument touches:
* `pts`, the underlying topological space (for a variety: the Zariski topology);
* `vals`, the valuations of the function field (divisors on or over the variety);
* `ld v`, the log discrepancy `a(v; X, Δ)` (so `v` is a non-klt place when `ld v ≤ 0`, and
  `S'`, a component of coefficient one, has `ld = 0`);
* `center v`, the centre of `v` on the model, a nonempty closed set.
A crepant birational morphism `π : Y → X` (`K_Y + Γ = π^*(K_X + Δ)`, `π` proper) is recorded by:
`π` continuous and onto; the same valuations on both sides (`valEquiv`, since `X` and `Y` have the
same function field); equal log discrepancies (this is what crepant means); and
`π (centre on Y) = centre on X` (true for proper `π`).

**The connectedness principle** (Shokurov; Kollár et al., "Flips and abundance for algebraic
threefolds", Thm 17.4) is NOT proved here: it is the hypothesis `NkltFiberConnected m`, in its fibre form: the non-klt locus of `(Y, Γ)`
meets every fibre of `π` in a connected set. (Here `-(K_Y + Γ) = -π^*(K_X + Δ)` is `π`-trivial and
`π` is birational, hence `π`-nef and `π`-big, so the principle applies to any `π` as above with
`Δ ≥ 0`.) BCHM's extraction theorem is not proved either: `π` is given. One more hypothesis,
true for varieties, is that the union of the non-klt centres other than `S̃` is closed.

What `main` says:
1. `π` maps the non-klt locus of `(Y, Γ)` onto that of `(X, Δ)`.
2. If `(X, Δ)` is PLT along `S'`, then `(Y, Γ)` is PLT along `S̃` (no connectedness needed).
3. **Chen Jiang's claim, localized.** Under the connectedness principle: if a non-klt centre of
   `(X, Δ)` other than `S'` meets `S'` at a point `x`, then a non-klt centre of `(Y, Γ)` other than
   `S̃` meets `S̃` at a point lying over `x`.
4. Hence the replacement of `X` by `Y` is harmless for the PLT question: some non-klt centre other
   than `S'` meets `S'` iff some non-klt centre other than `S̃` meets `S̃`, and `(X, Δ)` is PLT
   along `S'` iff `(Y, Γ)` is PLT along `S̃`.
5. In the log canonical case (all log discrepancies `≥ 0`), the minimal log discrepancy over
   centres meeting `S'` is `0` on `X` iff the minimal log discrepancy over centres meeting `S̃` is
   `0` on `Y` (the value both sides of BCHM 1.4.5 take when `(X, Δ)` is lc but not PLT).
6. **The connectedness hypothesis cannot be dropped:** an explicit model in which `π` collapses
   `S̃` and a disjoint exceptional lc place `E` onto the same point. All other hypotheses hold, the
   non-klt fibre `S̃ ⊔ E` is disconnected, `(X, Δ)` is not PLT along `S'`, but `(Y, Γ)` is PLT along
   `S̃` and no non-klt centre other than `S̃` meets `S̃`. (For actual varieties with `Δ ≥ 0`, the
   connectedness principle rules this picture out; that is exactly its role in the proof.)
-/

namespace OMA.S_mo_480266

/-- The data of a log pair `(X, Δ)` that the BCHM argument uses: the underlying space, the
valuations of the function field, their log discrepancies, and their (nonempty, closed) centres. -/
structure LogModel where
  pts : Type
  instTop : TopologicalSpace pts
  vals : Type
  ld : vals → ℚ
  center : vals → Set pts
  center_nonempty : ∀ v : vals, (center v).Nonempty
  center_closed : ∀ v : vals, @IsClosed pts instTop (center v)

/-- The non-klt locus: the union of the centres of all valuations with log discrepancy `≤ 0`. -/
def nkltLocus (X : LogModel) : Set X.pts :=
  ⋃ (v : X.vals) (_ : X.ld v ≤ 0), X.center v

/-- The union of the non-klt centres other than the centre of the distinguished valuation `vS`. -/
def otherNkltLocus (X : LogModel) (vS : X.vals) : Set X.pts :=
  ⋃ (v : X.vals) (_ : v ≠ vS) (_ : X.ld v ≤ 0), X.center v

/-- PLT along `S' = center vS`: every valuation other than `vS` whose centre meets `S'` has
positive log discrepancy. -/
def IsPLTAlong (X : LogModel) (vS : X.vals) : Prop :=
  ∀ v : X.vals, v ≠ vS → (X.center v ∩ X.center vS).Nonempty → 0 < X.ld v

/-- Some non-klt centre other than `S' = center vS` meets `S'`. -/
def HasNkltMeeting (X : LogModel) (vS : X.vals) : Prop :=
  ∃ v : X.vals, v ≠ vS ∧ X.ld v ≤ 0 ∧ (X.center v ∩ X.center vS).Nonempty

/-- Log discrepancies of the valuations other than `vS` whose centre meets `S' = center vS`
(the set whose minimum is the right-hand side of BCHM 1.4.5). -/
def ldMeeting (X : LogModel) (vS : X.vals) : Set ℚ :=
  {q | ∃ v : X.vals, v ≠ vS ∧ (X.center v ∩ X.center vS).Nonempty ∧ X.ld v = q}

/-- A proper birational crepant morphism `π : Y → X`, `K_Y + Γ = π^*(K_X + Δ)`. -/
structure CrepantBirMorphism (X Y : LogModel) where
  π : Y.pts → X.pts
  hcont : @Continuous Y.pts X.pts Y.instTop X.instTop π
  hsurj : Function.Surjective π
  valEquiv : Y.vals ≃ X.vals
  crepant : ∀ v : Y.vals, Y.ld v = X.ld (valEquiv v)
  center_image : ∀ v : Y.vals, π '' Y.center v = X.center (valEquiv v)

/-- The connectedness principle in fibre form: the non-klt locus of `(Y, Γ)` meets every fibre
of `π` in a connected set. -/
def NkltFiberConnected {X Y : LogModel} (m : CrepantBirMorphism X Y) : Prop :=
  ∀ x : X.pts, @IsPreconnected Y.pts Y.instTop (nkltLocus Y ∩ m.π ⁻¹' {x})

/-- Explicit model for clause 6: `X` is one point carrying two valuations, `S'` (`false`) and an
exceptional lc place `E` (`true`), both with log discrepancy `0` and centre the point. -/
def discX : LogModel where
  pts := Unit
  instTop := inferInstance
  vals := Bool
  ld _ := 0
  center _ := Set.univ
  center_nonempty _ := ⟨(), Set.mem_univ ()⟩
  center_closed _ := isClosed_univ

/-- The higher model for clause 6: two discrete points, `S̃ = {false}` and `E = {true}`. -/
def discY : LogModel where
  pts := Bool
  instTop := ⊥
  vals := Bool
  ld _ := 0
  center b := {b}
  center_nonempty b := ⟨b, rfl⟩
  center_closed _ := isClosed_discrete _

/-- The crepant morphism `discY → discX` collapsing both points. -/
def discMor : CrepantBirMorphism discX discY where
  π _ := ()
  hcont := @continuous_const _ _ discY.instTop _ ()
  hsurj := fun () => ⟨false, rfl⟩
  valEquiv := Equiv.refl Bool
  crepant _ := rfl
  center_image b := by
    ext u
    cases u
    exact ⟨fun _ => Set.mem_univ _, fun _ => ⟨b, rfl, rfl⟩⟩

/-- Main theorem for MathOverflow 480266 (clauses 1-6 of the header). -/
theorem main :
    (∀ (X Y : LogModel) (m : CrepantBirMorphism X Y),
      m.π '' nkltLocus Y = nkltLocus X) ∧
    (∀ (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals),
      IsPLTAlong X vS → IsPLTAlong Y (m.valEquiv.symm vS)) ∧
    (∀ (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals),
      NkltFiberConnected m →
      X.ld vS = 0 →
      @IsClosed Y.pts Y.instTop (otherNkltLocus Y (m.valEquiv.symm vS)) →
      ∀ (v : X.vals) (x : X.pts), v ≠ vS → X.ld v ≤ 0 → x ∈ X.center v → x ∈ X.center vS →
        ∃ w : Y.vals, w ≠ m.valEquiv.symm vS ∧ Y.ld w ≤ 0 ∧
          ∃ y : Y.pts, y ∈ Y.center w ∧ y ∈ Y.center (m.valEquiv.symm vS) ∧ m.π y = x) ∧
    (∀ (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals),
      NkltFiberConnected m →
      X.ld vS = 0 →
      @IsClosed Y.pts Y.instTop (otherNkltLocus Y (m.valEquiv.symm vS)) →
      (HasNkltMeeting X vS ↔ HasNkltMeeting Y (m.valEquiv.symm vS)) ∧
      (IsPLTAlong X vS ↔ IsPLTAlong Y (m.valEquiv.symm vS))) ∧
    (∀ (X Y : LogModel) (m : CrepantBirMorphism X Y) (vS : X.vals),
      NkltFiberConnected m →
      X.ld vS = 0 →
      @IsClosed Y.pts Y.instTop (otherNkltLocus Y (m.valEquiv.symm vS)) →
      (∀ v : X.vals, 0 ≤ X.ld v) →
      (IsLeast (ldMeeting X vS) 0 ↔ IsLeast (ldMeeting Y (m.valEquiv.symm vS)) 0)) ∧
    (discX.ld false = 0 ∧
      @IsClosed discY.pts discY.instTop (otherNkltLocus discY (discMor.valEquiv.symm false)) ∧
      ¬ NkltFiberConnected discMor ∧
      HasNkltMeeting discX false ∧
      ¬ IsPLTAlong discX false ∧
      ¬ HasNkltMeeting discY (discMor.valEquiv.symm false) ∧
      IsPLTAlong discY (discMor.valEquiv.symm false)) := by
  sorry

end OMA.S_mo_480266
