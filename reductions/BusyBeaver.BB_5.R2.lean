import FormalConjectures.Wikipedia.BusyBeaver

-- Credit: @bigdegenenergy
namespace OMA.R_BusyBeaver_BB_5_R2

open Turing Turing.BusyBeaver

def H1 : Prop :=
  ∀ C : BusyBeaver.Candidate 5,
    (∀ q a p s, C.M q a = some (p, s) → s.symbol = default) →
    C.M.haltingNumber ≤ 5

def H2 : Prop :=
  (∀ C : BusyBeaver.Candidate 5,
    (∃ q a p s, C.M q a = some (p, s) ∧ s.symbol ≠ default) →
    C.M.haltingNumber ≤ 47176870) ∧
  (∃ C : BusyBeaver.Candidate 5,
    (∃ q a p s, C.M q a = some (p, s) ∧ s.symbol ≠ default) ∧
    C.M.haltingNumber = 47176870)

-- The two classes give a common upper bound; the witness makes it a maximum.
theorem main : H1 → H2 → type_of% @BusyBeaver.BB_5 := by
  classical
  intro hblank hnonblank
  obtain ⟨hub, Cmax, _, hmax⟩ := hnonblank
  unfold BusyBeaver.BB
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨Cmax, hmax⟩
  · intro N hN
    obtain ⟨C, hC⟩ := hN
    have hle : C.M.haltingNumber ≤ 47176870 := by
      by_cases hw : ∃ q a p s, C.M q a = some (p, s) ∧ s.symbol ≠ default
      · exact hub C hw
      · refine (hblank C ?_).trans (by decide)
        intro q a p s h
        by_contra hn
        exact hw ⟨q, a, p, s, h, hn⟩
    rw [hC] at hle
    exact_mod_cast hle

end OMA.R_BusyBeaver_BB_5_R2
