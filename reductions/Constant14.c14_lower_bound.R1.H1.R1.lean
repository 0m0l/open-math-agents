-- Credit: @MBimrose
import OMAReductions.R_Constant14_c14_lower_bound_R1

-- Reduction Constant14.c14_lower_bound.R1.H1.R1
-- Reused from reductions/Constant14.c14_ge_5.R1.lean and
-- reductions/Constant14.c14_ge_5.R1.H1.R1.lean (lefttosolve main).
-- Mathematical credit: Gödel’s incompleteness theorem; Lin–Radó (1965,
-- doi:10.1145/321264.321270); Brady (1983,
-- https://docs.bbchallenge.org/papers/Brady1983.pdf).

namespace OMA.R_Constant14_c14_lower_bound_R1_H1_R1

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver

/-- Every binary Turing machine with fewer than four states has its halting status decided in `𝗭𝗙𝗖`. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (M : Machine (Fin 2) (Fin n)), n < 4 →
    FFL.Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts M) ∨
    FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)

/-- There exists a binary Turing machine whose halting sentence is independent of `𝗭𝗙𝗖`. -/
def H2 : Prop :=
  ∃ (n : ℕ) (_ : NeZero n) (M : Machine (Fin 2) (Fin n)),
    𝗭𝗙𝗖 ⊬ Constant14.halts M ∧ 𝗭𝗙𝗖 ⊬ ∼Constant14.halts M

/-- Produce the embedded ZFC proof from a bounded four-state halting trace. -/
def H3 : Prop := ∀ M : Machine (Fin 2) (Fin 4),
  M.multiStep (Machine.init []) 108 = none →
    FFL.Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts M)

/-- Certify nonhalting in the embedded ZFC calculus for four-state machines
still live at the end of the bounded simulation. -/
def H4 : Prop := ∀ M : Machine (Fin 2) (Fin 4),
  M.multiStep (Machine.init []) 108 ≠ none →
    FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Constant14_c14_lower_bound_R1.H1 := by
  classical
  intro dec nondet halted live
  have lower : 4 ≤ Constant14.C14 := by
    let sizes : Set ℕ := {n | ∃ _ : NeZero n, ∃ M : Machine (Fin 2) (Fin n),
      𝗭𝗙𝗖 ⊬ Constant14.halts M ∧ 𝗭𝗙𝗖 ⊬ ∼Constant14.halts M}
    change 4 ≤ sInf sizes
    have hnonempty : sizes.Nonempty := by
      rcases nondet with ⟨n, hn, M, hnoHalt, hnoNonhalt⟩
      exact ⟨n, hn, M, hnoHalt, hnoNonhalt⟩
    rcases Nat.sInf_mem hnonempty with ⟨hn, M, hnoHalt, hnoNonhalt⟩
    by_contra hlt
    have hlt4 : sInf sizes < 4 := Nat.lt_of_not_ge hlt
    rcases @dec (sInf sizes) hn M hlt4 with hpos | hneg
    · exact hnoHalt hpos
    · exact hnoNonhalt hneg
  let sizes : Set ℕ := {n | ∃ _ : NeZero n, ∃ M : Machine (Fin 2) (Fin n),
    𝗭𝗙𝗖 ⊬ Constant14.halts M ∧ 𝗭𝗙𝗖 ⊬ ∼Constant14.halts M}
  change 4 ≤ sInf sizes at lower
  change 5 ≤ sInf sizes
  have inhabitedSizes : sizes.Nonempty := by
    by_contra empty
    rw [Set.not_nonempty_iff_eq_empty.mp empty, Nat.sInf_empty] at lower
    omega
  have fourExcluded : 4 ∉ sizes := by
    rintro ⟨hn, M, noHaltProof, noNonhaltProof⟩
    by_cases h : M.multiStep (Machine.init []) 108 = none
    · exact noHaltProof (halted M h)
    · exact noNonhaltProof (live M h)
  have minimumIn := Nat.sInf_mem inhabitedSizes
  by_contra small
  have eqFour : sInf sizes = 4 := by omega
  exact fourExcluded (eqFour ▸ minimumIn)

end OMA.R_Constant14_c14_lower_bound_R1_H1_R1
