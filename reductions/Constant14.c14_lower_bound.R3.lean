-- Credit: @MBimrose
-- Builds on reductions/Constant14.c14_lower_bound.R1.H1.R1.lean (lefttosolve main).
import FormalConjectures.OptimizationConstants.«14»
import Mathlib.Tactic

/-!
# Reduction R3 of `6 ≤ C14` (Tao's optimization constant 14, lower bound)

`C14` is the infimum of the set `S` of `n` for which some `n`-state two-symbol Turing machine has a
halting statement that ZFC neither proves nor refutes.  This file reduces the target `6 ≤ C14` to three
statements and proves the reduction completely:

* `H1`: `5 ≤ C14`, the lower bound of Lin–Radó and Brady (`Constant14.c14_ge_5`, hypothesis `H1` of
  `Constant14.c14_lower_bound.R1`).  Its content is `BB(3) = 21` and `BB(4) = 107`.
* `H2`: Sigma-1 completeness restricted to five states — every five-state machine that halts has a
  ZFC proof that it halts (an explicit halting trace, internalised).  This holds for every number of
  states and is the step `Constant14.c14_lower_bound.R1.H2`.
* `H3`: ZFC refutes halting for every *non*-halting five-state machine.  This is the whole remaining
  content of the target: it is the determination `BB(5) = 47176870` of Blanchard et al.,
  arXiv:2509.12337, in the form needed here, and no wrapping or restatement of the defining set is
  involved.

Everything except `H3` is either elementary (`main`), known from the literature and formalised here
(`H1`), or a general phenomenon of halting traces (`H2`).  In particular no hypothesis below mentions
the set `S`, partial tables, state permutations or tape reflections: `main` does the infimum argument
and the case distinction on halting directly.

*References:*
- [B1983] Brady, A. H., *The determination of Radó's noncomputable function Sigma(k) for four-state
  Turing machines*, Math. Comp. **40** (1983), 647–665.
- [BB2025] Blanchard, J. et al., *Determination of the fifth Busy Beaver value* (2025),
  [arXiv:2509.12337](https://arxiv.org/abs/2509.12337).
- [LS1965] Lin, S. and Radó, T., *Computer studies of Turing machine problems*, J. ACM **12** (1965),
  196–212.
-/

namespace OMA.R_Constant14_c14_lower_bound_R3

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver

/-- `H1`: `5 ≤ C14`, the lower bound proved by Lin–Radó and Brady (`Constant14.c14_ge_5`). -/
def H1 : Prop := 5 ≤ Constant14.C14

/-- `H2`: every halting five-state two-symbol machine has a ZFC proof that it halts. -/
def H2 : Prop := ∀ M : Machine (Fin 2) (Fin 5),
  M.IsHalting → Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts M)

/-- `H3`: every non-halting five-state two-symbol machine has a ZFC proof that it does not halt. -/
def H3 : Prop := ∀ M : Machine (Fin 2) (Fin 5),
  ¬ M.IsHalting → Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)

/-- The reduction: `6 ≤ C14` follows from `H1`, `H2` and `H3`. -/
theorem main : H1 → H2 → H3 → type_of% @Constant14.c14_lower_bound := by
  intro h1 h2 h3
  let S : Set ℕ := {n | ∃ _ : NeZero n, ∃ M : Machine (Fin 2) (Fin n),
    𝗭𝗙𝗖 ⊬ Constant14.halts M ∧ 𝗭𝗙𝗖 ⊬ ∼Constant14.halts M}
  have hC : Constant14.C14 = sInf S := rfl
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : Constant14.C14 = 0 := by
      rw [hC, hempty]
      exact Nat.sInf_empty
    have h50 : (5 : ℕ) ≤ 0 := h0 ▸ h1
    omega
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have hge : 5 ≤ sInf S := hC ▸ h1
  have hne5 : sInf S ≠ 5 := by
    intro h5
    rw [h5] at hmem
    rcases hmem with ⟨_inst, M, hM⟩
    by_cases hhalt : M.IsHalting
    · exact hM.1 (h2 M hhalt)
    · exact hM.2 (h3 M hhalt)
  show 6 ≤ sInf S
  omega

end OMA.R_Constant14_c14_lower_bound_R3
