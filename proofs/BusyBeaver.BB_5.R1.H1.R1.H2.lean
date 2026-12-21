import OMAReductions.R_BusyBeaver_BB_5_R1_H1_R1

/-! After the second step the head only sees fresh zeros as it moves left.
Uses step1_cfg from reductions/BusyBeaver.BB_5.R1.H1.R1.lean (Apache-2.0). -/
open Turing Turing.BusyBeaver BusyBeaver

theorem OMA.solution : OMA.R_BusyBeaver_BB_5_R1_H1_R1.H2 := by
  intro M hA hB hhalt k hk
  suffices h : ¬ M.IsHalting from (h hhalt).elim
  rw [Machine.not_isHalting_iff_forall_isSome_multiStep]
  have first := BB5Branch0RB.step1_cfg M 0 hA
  have run (n : ℕ) : ∃ r : ListBlank (Fin 2),
      M.multiStep (Machine.init []) (n + 2) = some ⟨some 1, ⟨0, default, r⟩⟩ := by
    induction n with
    | zero =>
      refine ⟨(default : ListBlank (Fin 2)).cons 1, ?_⟩
      rw [show 0 + 2 = 1 + 1 by rfl, Machine.multiStep_succ, first]
      simp only [Option.bind_some, Machine.step, hB, Option.map_some, Tape.write, Tape.move,
        ListBlank.head_cons, ListBlank.tail_cons]
    | succ n ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨r.cons 1, ?_⟩
      rw [show n.succ + 2 = (n + 2) + 1 by omega, Machine.multiStep_succ, hr]
      simp only [Option.bind_some, Machine.step, hB, Option.map_some, Tape.write, Tape.move]
      rfl
  intro n
  cases n with
  | zero => rw [show 0 + 1 = 1 by rfl, first]; rfl
  | succ n => obtain ⟨r, hr⟩ := run n; rw [hr]; rfl
