import OMAReductions.R_Constant14_c14_lower_bound_improved_R2_H1_R1
import Mathlib.Tactic

-- Reduction Constant14.c14_lower_bound_improved.R2.H1.R1.H1.R1 of step Constant14.c14_lower_bound_improved.R2.H1.R1.H1
-- Adapted from reductions/Constant14.c14_ge_5.R1.lean and reductions/Constant14.c14_ge_5.R1.H1.R1.lean (@Narden91)

/-!
# Reduction `Constant14.c14_lower_bound_improved.R2.H1.R1.H1.R1`

Splits `5 ≤ Constant14.C14` into four orthogonal hypotheses:
`H1` (existence of a ZFC-independent binary Turing machine),
`H2` (`n < 4` ZFC decidability),
`H3` (4-state bounded `Σ₁`-completeness up to 108 steps), and
`H4` (4-state ZFC non-halting certificates beyond 108 steps).
-/

namespace OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H1_R1

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver

/-- Existence of a two-symbol Turing machine whose halting sentence is independent of ZFC
(Gödel incompleteness + ZFSet soundness, establishing nonemptiness of the defining set of C14). -/
def H1 : Prop :=
  ∃ (n : ℕ) (_ : NeZero n) (M : Machine (Fin 2) (Fin n)),
    𝗭𝗙𝗖 ⊬ Constant14.halts M ∧ 𝗭𝗙𝗖 ⊬ ∼Constant14.halts M

/-- Every two-symbol Turing machine with fewer than four states has its halting sentence
decided by ZFC (Lin-Radó BB(3) = 21 non-halting certificates + Sigma_1-completeness). -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n] (M : Machine (Fin 2) (Fin n)), n < 4 →
    FFL.Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts M) ∨
    FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)

/-- Bounded Sigma_1-completeness for four-state machines halting within 108 steps. -/
def H3 : Prop :=
  ∀ M : Machine (Fin 2) (Fin 4),
    M.multiStep (Machine.init []) 108 = none →
      FFL.Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts M)

/-- ZFC non-halting certificates for four-state machines still live at step 108 (Brady BB(4) = 107). -/
def H4 : Prop :=
  ∀ M : Machine (Fin 2) (Fin 4),
    M.multiStep (Machine.init []) 108 ≠ none →
      FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1.H1 := by
  intro hne hlt4 hhalt4 hlive4
  let sizes : Set ℕ := {n | ∃ _ : NeZero n, ∃ M : Machine (Fin 2) (Fin n),
    𝗭𝗙𝗖 ⊬ Constant14.halts M ∧ 𝗭𝗙𝗖 ⊬ ∼Constant14.halts M}
  change 5 ≤ sInf sizes
  have hnonempty : sizes.Nonempty := by
    rcases hne with ⟨n, hn, M, hnoHalt, hnoNonhalt⟩
    exact ⟨n, hn, M, hnoHalt, hnoNonhalt⟩
  rcases Nat.sInf_mem hnonempty with ⟨hn, M, hnoHalt, hnoNonhalt⟩
  by_contra hlt
  by_cases h4 : sInf sizes < 4
  · rcases @hlt4 (sInf sizes) hn M h4 with hpos | hneg
    · exact hnoHalt hpos
    · exact hnoNonhalt hneg
  · have heq4 : sInf sizes = 4 := by omega
    have h4mem : 4 ∈ sizes := heq4 ▸ Nat.sInf_mem hnonempty
    rcases h4mem with ⟨_, M4, hnoHalt4, hnoNonhalt4⟩
    by_cases h108 : M4.multiStep (Machine.init []) 108 = none
    · exact hnoHalt4 (hhalt4 M4 h108)
    · exact hnoNonhalt4 (hlive4 M4 h108)

end OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H1_R1
