import OMAStatements.S_mo_457939

-- Problem: mo-457939
-- Upstream: formal-conjectures statements/mo-457939.lean (declaration OMA.S_mo_457939.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. from a negative value at i, the first index after i with f >= 0 must have f = 0 because steps are <= 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_457939.main := by
  intro f step neg pos N
  classical
  obtain ⟨i, hiN, hi⟩ := neg N
  obtain ⟨j, hji, hj⟩ := pos i
  have hP : ∃ m, 0 ≤ f (i + m) := ⟨j - i, by rw [Nat.add_sub_cancel' hji]; exact hj.le⟩
  set m := Nat.find hP with hmdef
  have hm : 0 ≤ f (i + m) := Nat.find_spec hP
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, add_zero] at hm
    omega
  have hprev : f (i + (m - 1)) < 0 := by
    have := Nat.find_min hP (show m - 1 < m by omega)
    exact not_le.mp this
  have hs := step (i + (m - 1))
  rw [show i + (m - 1) + 1 = i + m by omega] at hs
  exact ⟨i + m, by omega, by omega⟩
