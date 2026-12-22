import OMAStatements.S_mo_483436

/-!
A concrete simulation target is Mathlib's four-stack TM2 machine. Each fixed
source program uses finitely many control labels. The alphabet and four stack
operations are independent of that program. The ternary rule and its external
coding may depend on the fixed control, but must work for all its inputs.
-/
namespace OMA.R_mo_483436_R1

open OMA.S_mo_483436 Turing Turing.PartrecToTM2 StateTransition

/-- A fixed finite control on four stacks interprets all partial recursive
programs on the two-word input consisting of a program number and argument. -/
def H1 : Prop := ∃ c : ToPartrec.Code, ∀ e n y : ℕ,
    y ∈ (Nat.Partrec.Code.ofNatCode e).eval n ↔
    halt [y] ∈ eval (TM2.step tr) (init c [e,n])

/-- The outstanding hardware problem: decode each prepared orbit into a
four-stack trajectory. Each tick either preserves the decoded state or takes
one valid machine step. Every enabled transition is eventually taken. The
readout is checked even on the configurations between simulated steps. -/
def H2 : Prop := ∀ c : ToPartrec.Code, ∃ (f : Rule)
    (prepare : ℕ × ℕ → Seed) (output : ℕ → List Letter) (decode : (ℤ → Letter) → Cfg'),
    Computable prepare ∧ Computable output ∧ (∀ y, output y ≠ []) ∧
    ∀ e n : ℕ, let q := fun t => decode (cell f (prepare (e,n)) t)
      q 0 = init c [e,n] ∧
      (∀ t, q (t+1) = q t ∨ q (t+1) ∈ TM2.step tr (q t)) ∧
      (∀ t b, b ∈ TM2.step tr (q t) → ∃ k > t, q k = b) ∧
      ∀ t y, (∃ i : ℤ, ∀ j : Fin (output y).length,
        cell f (prepare (e,n)) t (i + j.val) = (output y)[j]) ↔ q t = halt [y]

theorem main : H1 → H2 → type_of% @OMA.S_mo_483436.main := by
  rintro ⟨c, interpreter⟩ compile
  obtain ⟨f, prep, out, dec, hp, ho, hn, sim⟩ := compile c
  refine ⟨f, prep, out, hp, ho, hn, fun e n y => (interpreter e n y).trans ?_⟩
  let q := fun t => dec (cell f (prep (e,n)) t)
  obtain ⟨h0, tick, progress, readout⟩ := sim e n
  change q 0 = init c [e,n] at h0
  have every (t : ℕ) : Reaches (TM2.step tr) (init c [e,n]) (q t) := by
    induction t with
    | zero => exact h0.symm ▸ (Relation.ReflTransGen.refl : Reaches (TM2.step tr) (init c [e,n]) (init c [e,n]))
    | succ t ih =>
      rcases tick t with h | h
      · change q (t+1) = q t at h
        rw [h]; exact ih
      · exact ih.tail h
  have live {s} (reach : Reaches (TM2.step tr) (init c [e,n]) s) : ∃ t, q t = s := by
    induction reach with
    | refl => exact ⟨0,h0⟩
    | tail _ step ih =>
      obtain ⟨t, rfl⟩ := ih
      obtain ⟨k, _, hk⟩ := progress t _ step
      exact ⟨k,hk⟩
  constructor
  · intro terminal
    obtain ⟨t, ht⟩ := live (mem_eval.mp terminal).1
    exact ⟨t, (readout t y).mpr ht⟩
  · rintro ⟨t, word⟩
    have ht : q t = halt [y] := (readout t y).mp word
    exact mem_eval.mpr ⟨ht ▸ every t, rfl⟩

end OMA.R_mo_483436_R1
