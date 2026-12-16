import OMAReductions.R_VaughtConjecture_vaught_conjecture_R1_H2_R1
import Mathlib

/-!
# Counting models with a fixed spectrum of realized finite types

Record, in every arity, exactly which complete types occur. Membership in
the original fibre is detected by one coordinate of this invariant. Hence
a block meeting the fibre lies entirely inside it, even when the invariant
does not classify models up to isomorphism.
-/

namespace OMA.R_VaughtConjecture_vaught_conjecture_R1_H2_R1_H4_R1

open FirstOrder FirstOrder.Language VaughtConjecture Cardinal
open scoped Cardinal

private abbrev Models {L : FirstOrder.Language.{0,0}} (T : L.Theory) :=
  Quotient (Setoid.comap (fun M : {M : T.ModelType.{0,0,0} // Countable M.Carrier} =>
    CategoryTheory.Bundled.mk M.val.Carrier M.val.struc) equivSetoid)

private noncomputable abbrev spectrum {L : FirstOrder.Language.{0,0}} {T : L.Theory}
    (q : Models T) (k : ℕ) := T.realizedTypes q.out.val (Fin k)

private abbrev scattered {L : FirstOrder.Language.{0,0}} (T : L.Theory) : Prop :=
  ∀ k : ℕ, ∀ S : Set (T.CompleteType (Fin k)), S.Nonempty →
    ∃ p ∈ S, ∃ φ : L[[Fin k]].Sentence, φ ∈ p ∧ ∀ q ∈ S, φ ∈ q → q = p

/-- The distinct spectra containing a specified type form a countable set
or have at least continuum cardinality. -/
def H1 : Prop :=
  ∀ {L : FirstOrder.Language.{0,0}}, Countable L.Symbols →
  ∀ (T : L.Theory), T.IsComplete → scattered T →
  ∀ (n : ℕ) (p : T.CompleteType (Fin n)),
    let A := {q : Models T | p ∈ spectrum q n}
    (spectrum '' A).Countable ∨ continuum.{0} ≤ #(spectrum '' A)

/-- Count models with exactly one prescribed spectrum, with no requirement
that they be homogeneous. -/
def H2 : Prop :=
  ∀ {L : FirstOrder.Language.{0,0}}, Countable L.Symbols →
  ∀ (T : L.Theory), T.IsComplete → scattered T →
  ∀ s : (k : ℕ) → Set (T.CompleteType (Fin k)),
    let B := {q : Models T | spectrum q = s}
    B.Countable ∨ continuum.{1} ≤ #B

theorem main : H1 → H2 → OMA.R_VaughtConjecture_vaught_conjecture_R1_H2_R1.H4 := by
  intro h1 h2 L hL T hT gap hs n p _ he
  let A := {q : Models T | p ∈ spectrum q n}
  change #A = ℵ₁ at he
  have bound : #A < continuum.{1} := he.trans_lt gap
  have few : (spectrum '' A).Countable := by
    rcases h1 hL T hT hs n p with h | h
    · exact h
    · have lower := (continuum_le_lift.mpr h).trans Cardinal.mk_image_le_lift
      exact (bound.not_ge (by simpa [A] using lower)).elim
  let B := fun s : (k : ℕ) → Set (T.CompleteType (Fin k)) =>
    {q : Models T | spectrum q = s}
  have blocks (s) (h : s ∈ spectrum '' A) : (B s).Countable := by
    obtain ⟨q, hq, rfl⟩ := h
    have sub : B (spectrum q) ⊆ A := by
      intro r hr
      change spectrum r = spectrum q at hr
      change p ∈ spectrum r n
      rw [hr]
      exact hq
    rcases h2 hL T hT hs (spectrum q) with hc | hc
    · exact hc
    · exact (bound.not_ge (hc.trans (Cardinal.mk_le_mk_of_subset sub))).elim
  have cover : A ⊆ ⋃ s ∈ spectrum '' A, B s := by
    intro q hq
    exact Set.mem_biUnion ⟨q, hq, rfl⟩ rfl
  have count := (few.biUnion blocks).mono cover
  have le := Cardinal.le_aleph0_iff_set_countable.mpr count
  rw [he] at le
  exact aleph0_lt_aleph_one.not_ge le

end OMA.R_VaughtConjecture_vaught_conjecture_R1_H2_R1_H4_R1
