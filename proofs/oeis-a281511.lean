import OMAStatements.S_oeis_a281511

-- Problem: oeis-a281511
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a281511.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a281511

theorem pre_length (n : ℕ) : (pre n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre, ih]

theorem getD_boundary (l : List ℕ) (x : ℕ) (t : List ℕ) :
    (l ++ (x :: t)).getD l.length 0 = x := by
  induction l with
  | nil => rfl
  | cons y l ih => exact ih

theorem pre_last_two (n : ℕ) :
    (pre (n + 2)).getD n 0 = a n ∧
    (pre (n + 2)).getD (n + 1) 0 = a (n + 1) := by
  constructor
  · change ((pre n ++ [a n]) ++ [a (n + 1)]).getD n 0 = a n
    rw [List.append_assoc, List.singleton_append]
    simpa only [pre_length] using getD_boundary (pre n) (a n) [a (n + 1)]
  · change (pre (n + 1) ++ [a (n + 1)]).getD (n + 1) 0 = a (n + 1)
    simpa only [pre_length] using getD_boundary (pre (n + 1)) (a (n + 1)) []

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a281511.main) := fun h => by
  obtain ⟨n, h₀, h₁, h₂⟩ := h 1 1 2 (by decide) (by decide) (by decide)
  unfold a OMA.S_oeis_a281511.next at h₂
  obtain ⟨_, havoid⟩ := h₂ ▸ Nat.sInf_mem (Nat.nonempty_of_pos_sInf (by omega))
  obtain ⟨hp, hp₁⟩ := pre_last_two n
  exact havoid ⟨n, 1, 1, le_rfl, le_rfl, (pre_length (n + 2)).symm,
    hp.trans h₀, hp₁.trans h₁, hp₁.trans h₁⟩
