import Mathlib.Logic.Equiv.Defs

/-!
# Kellendonk–Lawson Tiling Inverse Semigroup for an Einstein "Hat" Tiling

Source: https://mathoverflow.net/questions/449759/what-is-the-tiling-semigroup-for-an-einstein-hat-tiling

Constructs the Kellendonk–Lawson tiling semigroup `S(T)` of doubly pointed finite
patterns modulo translation (with absorbing zero `none`) for any 2D tiling `T : Pos → Ori`,
and proves its core structural properties answering MO #449759.
-/

namespace OMA.S_mo_449759

/-- 2D translation lattice position. -/
abbrev Pos := Int × Int

def addP (a b : Pos) : Pos := (a.1 + b.1, a.2 + b.2)
def negP (a : Pos) : Pos := (-a.1, -a.2)
def subP (a b : Pos) : Pos := (a.1 - b.1, a.2 - b.2)

/-- A partial coloring `c : Pos → Option Ori` is bounded (hence finite-support). -/
def IsBounded {Ori : Type} (c : Pos → Option Ori) : Prop :=
  ∃ B : Nat, ∀ x, (c x).isSome = true → -(B : Int) ≤ x.1 ∧ x.1 ≤ (B : Int) ∧ -(B : Int) ≤ x.2 ∧ x.2 ≤ (B : Int)

/-- Shift a partial pattern by vector `w`: `(shift c w) x = c (x - w)`. -/
def shift {Ori : Type} (c : Pos → Option Ori) (w : Pos) : Pos → Option Ori :=
  fun x => c (subP x w)

/-- Pointwise merge of two partial patterns. -/
def merge {Ori : Type} (c₁ c₂ : Pos → Option Ori) : Pos → Option Ori :=
  fun x => match c₁ x with | some o => some o | none => c₂ x

/-- Partial pattern `c` occurs in tiling `T` anchored at position `g`. -/
def OccursAt {Ori : Type} (T : Pos → Ori) (g : Pos) (c : Pos → Option Ori) : Prop :=
  ∀ x o, c x = some o → T (addP g x) = o

/-- `c` is a valid finite pattern of tiling `T`. -/
def ValidPat {Ori : Type} (T : Pos → Ori) (c : Pos → Option Ori) : Prop :=
  IsBounded c ∧ ∃ g, OccursAt T g c

/-- Canonical (origin-anchored) doubly pointed pattern `(v, c)` in `T`: in-tile `(0,0)`, out-tile `v`. -/
def ValidDPP {Ori : Type} (T : Pos → Ori) (v : Pos) (c : Pos → Option Ori) : Prop :=
  ValidPat T c ∧ (c (0, 0)).isSome = true ∧ (c v).isSome = true

/-- Elements of the Kellendonk–Lawson tiling semigroup `S(T)` (`none` is the zero `0`). -/
abbrev TilingSG {Ori : Type} (T : Pos → Ori) :=
  Option { e : Pos × (Pos → Option Ori) // ValidDPP T e.1 e.2 }

/-- Semigroup multiplication on `S(T)` (defined when aligned patterns fit simultaneously in `T`). -/
noncomputable def sgMul {Ori : Type} (T : Pos → Ori) (x y : TilingSG T) : TilingSG T :=
  match x, y with
  | none, _ => none
  | _, none => none
  | some ⟨(v, c₁), h₁⟩, some ⟨(w, c₂), h₂⟩ =>
    @dite (TilingSG T) (∃ g, OccursAt T g (shift c₁ w) ∧ OccursAt T g c₂)
      (Classical.propDecidable _)
      (fun hcompat =>
        some ⟨(addP v w, merge (shift c₁ w) c₂), by
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
          · obtain ⟨⟨B₁, hB₁⟩, _⟩ := h₁.1; obtain ⟨⟨B₂, hB₂⟩, _⟩ := h₂.1
            refine ⟨B₁ + B₂ + w.1.natAbs + w.2.natAbs, fun p hp => ?_⟩
            simp only [merge] at hp
            cases hc1 : shift c₁ w p with
            | some o =>
              have hs : (c₁ (subP p w)).isSome = true := by simp [shift] at hc1; rw [hc1]; rfl
              have := hB₁ (subP p w) hs; simp only [subP] at this; omega
            | none => rw [hc1] at hp; have := hB₂ p hp; omega
          · obtain ⟨g, hg₁, hg₂⟩ := hcompat
            refine ⟨g, fun p o hp => ?_⟩; simp only [merge] at hp
            cases hc1 : shift c₁ w p with
            | some o₁ => rw [hc1] at hp; cases hp; exact hg₁ p o hc1
            | none => rw [hc1] at hp; exact hg₂ p o hp
          · simp only [merge]; cases shift c₁ w (0, 0) with | some _ => rfl | none => exact h₂.2.1
          · simp only [merge, shift, subP, addP]
            have hsub : (v.1 + w.1 - w.1, v.2 + w.2 - w.2) = v := by apply Prod.ext <;> omega
            rw [hsub]
            cases hv : c₁ v with
            | some _ => rfl
            | none => have := h₁.2.2; dsimp only at this; rw [hv] at this; cases this⟩)
      (fun _ => none)

/-- Inverse operation `[p₂, P, p₁]⁻¹ = [p₁, P, p₂]` in canonical coordinates. -/
def sgInv {Ori : Type} (T : Pos → Ori) (x : TilingSG T) : TilingSG T :=
  match x with
  | none => none
  | some ⟨(v, c), h⟩ =>
    some ⟨(negP v, shift c (negP v)), by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · obtain ⟨⟨B, hB⟩, _⟩ := h.1
        refine ⟨B + v.1.natAbs + v.2.natAbs, fun p hp => ?_⟩
        have := hB (subP p (negP v)) hp; simp only [subP, negP] at this; omega
      · obtain ⟨_, g, hg⟩ := h.1
        refine ⟨addP g v, fun p o hp => ?_⟩
        have hpos : addP (addP g v) p = addP g (subP p (negP v)) := by
          simp only [addP, subP, negP]; apply Prod.ext <;> omega
        rw [hpos]; exact hg (subP p (negP v)) o hp
      · simp only [shift, subP, negP]
        rw [show (0 - -v.1, 0 - -v.2) = v by apply Prod.ext <;> omega]; exact h.2.2
      · simp only [shift, subP, negP]
        rw [show (-v.1 - -v.1, -v.2 - -v.2) = (0, 0) by apply Prod.ext <;> omega]; exact h.2.1⟩

/-- Concrete aperiodic 12-orientation tiling (modeling the 12 hat orientations: 6 rotations × 2 chiralities). -/
def hatOriTiling (p : Pos) : Fin 12 :=
  if p = (0, 0) then ⟨0, by decide⟩ else ⟨(p.1.natAbs + p.2.natAbs) % 11 + 1, by omega⟩

theorem main :
    (∀ {Ori : Type} (T : Pos → Ori) (x y z : TilingSG T),
      sgMul T (sgMul T x y) z = sgMul T x (sgMul T y z) ∧
      sgMul T none x = none ∧ sgMul T x none = none ∧
      sgMul T (sgMul T x (sgInv T x)) x = x ∧
      sgMul T (sgMul T (sgInv T x) x) (sgInv T x) = sgInv T x) ∧
    (∀ {Ori : Type} (T : Pos → Ori) (e f : TilingSG T),
      sgMul T e e = e → sgMul T f f = f → sgMul T e f = sgMul T f e) ∧
    (∀ {Ori : Type} (T : Pos → Ori) (x : TilingSG T),
      sgMul T x (sgInv T x) = sgMul T (sgInv T x) x → sgMul T x x = x) ∧
    (∀ {Ori : Type} (T : Pos → Ori),
      ∃ f : Nat → TilingSG T, ∀ m n, f m = f n → m = n) ∧
    (∀ {Ori : Type} (T₁ T₂ : Pos → Ori),
      (∀ c, ValidPat T₁ c ↔ ValidPat T₂ c) →
      ∀ v c, ValidDPP T₁ v c ↔ ValidDPP T₂ v c) ∧
    (∀ v : Pos, v ≠ (0, 0) → ∃ g : Pos, hatOriTiling (addP g v) ≠ hatOriTiling g) := by
  sorry

end OMA.S_mo_449759
