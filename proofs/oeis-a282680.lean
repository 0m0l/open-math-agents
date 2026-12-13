import OMAStatements.S_oeis_a282680

open OMA.S_oeis_a282680

def ev (r : List (List Bool)) (t : ℕ) (b : Bool) (x y : ℤ) : Bool :=
  if -↑t ≤ x ∧ x ≤ ↑t ∧ -↑t ≤ y ∧ y ≤ ↑t then (r.getD (y + t).toNat []).getD (x + t).toNat b
  else b

def cfg (q : ℕ) : ℕ → Bool × List (List Bool)
  | 0 => (false, [[true]])
  | t + 1 => (step q (fun _ _ => (cfg q t).1) 0 0, (List.range (2 * t + 3)).map fun j : ℕ =>
      (List.range (2 * t + 3)).map fun i : ℕ =>
        step q (ev (cfg q t).2 t (cfg q t).1) ((i : ℤ) - (t + 1)) ((j : ℤ) - (t + 1)))

lemma state_eq (q t : ℕ) : state q t = ev (cfg q t).2 t (cfg q t).1 := by
  induction t with
  | zero =>
    funext x y
    simp only [state, ev]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
      rfl
    · simp [cfg]; omega
  | succ t ih =>
    funext x y
    simp only [state, ih, ev]
    split_ifs with h
    · simp [cfg, List.getD_eq_getElem?_getD, show (y + (t + 1)).toNat < 2 * t + 3 by omega,
        show (x + (t + 1)).toNat < 2 * t + 3 by omega]
      congr 1 <;> omega
    · simp (disch := omega) only [step, ev, if_neg, cfg]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282680.main) := by
  intro h
  have h39 := h 39 (by decide)
  simp only [a, A282676, xaxisLeft2, state_eq] at h39
  revert h39
  decide +kernel
