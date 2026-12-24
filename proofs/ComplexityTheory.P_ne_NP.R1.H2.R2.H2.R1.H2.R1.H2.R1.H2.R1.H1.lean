import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step H1 of reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.lean (reduction PR #302467 by @NotoriousPyro).

/-! Proof of `H1` (own argument, proverW46): the parser inverts the unary encoding.
`unary (1^n 0 r) = (n, r)` by induction on `n`; hence `triple` reads one encoded triple; then
`clauses k (enc cs) = cs` for every fuel `k ≥ cs.length`, by induction on `cs`, and
`(enc cs).length ≥ cs.length` since each encoded triple has length at least three. -/

namespace OMA.W46Parse

/-- The reduction's `unary`, verbatim. -/
def unary : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))

/-- The reduction's `triple`, verbatim. -/
def triple : List Bool → Option ((ℕ × ℕ × ℕ) × List Bool) := fun s => do
  let (a, r) ← unary s; let (b, r) ← unary r; let (c, r) ← unary r; some ((a, b, c), r)

/-- The reduction's `clauses`, verbatim. -/
def clauses : ℕ → List Bool → Option (List (ℕ × ℕ × ℕ)) :=
  Nat.rec (fun s => if s.isEmpty then some [] else none)
    (fun _ prev s => if s.isEmpty then some [] else do
      let (t, r) ← triple s; let ts ← prev r; some (t :: ts))

/-- The reduction's `enc`, verbatim. -/
def enc : List (ℕ × ℕ × ℕ) → List Bool := fun (cs : List (ℕ × ℕ × ℕ)) =>
  let u := fun n => List.replicate n true ++ [false]
  cs.flatMap fun t => u t.1 ++ u t.2.1 ++ u t.2.2

theorem hu : ∀ (n : ℕ) (r : List Bool),
    unary (List.replicate n true ++ false :: r) = some (n, r) := by
  intro n r
  induction n with
  | zero => rfl
  | succ n ih =>
    show Option.map (fun p : ℕ × List Bool => (p.1 + 1, p.2))
      (unary (List.replicate n true ++ false :: r)) = some (n + 1, r)
    rw [ih]
    rfl

theorem ht : ∀ (a b c : ℕ) (r : List Bool),
    triple (List.replicate a true ++ false :: (List.replicate b true ++ false ::
      (List.replicate c true ++ false :: r))) = some ((a, b, c), r) := by
  intro a b c r
  simp only [triple, hu, Option.bind_eq_bind, Option.bind_some]

theorem henc : ∀ (t : ℕ × ℕ × ℕ) (ts : List (ℕ × ℕ × ℕ)),
    enc (t :: ts) = List.replicate t.1 true ++ false :: (List.replicate t.2.1 true ++ false ::
      (List.replicate t.2.2 true ++ false :: enc ts)) := by
  intro t ts
  simp [enc]

theorem hstep : ∀ (k : ℕ) (s : List Bool), clauses (k + 1) s =
    (if s.isEmpty then some [] else do
      let (t, r) ← triple s; let ts ← clauses k r; some (t :: ts)) := fun _ _ => rfl

theorem hlen : ∀ cs : List (ℕ × ℕ × ℕ), cs.length ≤ (enc cs).length := by
  intro cs
  induction cs with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    rw [henc]
    simp only [List.length_cons, List.length_append, List.length_replicate]
    omega

theorem hc : ∀ (cs : List (ℕ × ℕ × ℕ)) (k : ℕ), cs.length ≤ k → clauses k (enc cs) = some cs := by
  intro cs
  induction cs with
  | nil =>
    intro k _
    cases k <;> rfl
  | cons t ts ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    have hk' : ts.length ≤ k := by simp at hk; omega
    rw [hstep, henc, ht, if_neg (by simp)]
    simp only [Option.bind_eq_bind, Option.bind_some, ih k hk']

theorem main : ∀ cs, clauses (enc cs).length (enc cs) = some cs :=
  fun cs => hc cs _ (hlen cs)

end OMA.W46Parse

theorem OMA.solution :
    OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.W46Parse.main
