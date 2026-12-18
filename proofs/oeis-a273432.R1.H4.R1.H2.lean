import OMAReductions.R_oeis_a273432_R1_H4_R1

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

namespace A273432Finite

/-- After fixing W, write m = A² + 3B². The sector A ≤ B restricts B to
the interval from √(m/4) to √(m/3). The final equality checks the candidate
square root and the original equation, including the truncated subtractions. -/
private def search (n s : ℕ) : Bool :=
  (List.range 32).any fun W =>
    let m := 6*n - 2*s^2 - 6*W^2
    let lo := Nat.sqrt (m/4)
    (List.range (Nat.sqrt (m/3) + 1 - lo)).any fun j =>
      let B := lo+j
      let A := Nat.sqrt (m - 3*B^2)
      decide (A^2 + 3*B^2 + 6*W^2 + 2*s^2 = 6*n ∧
        A ≤ B ∧ (A % 3 = s % 3 ∨ A ≤ 2*s))

private theorem witness {n s : ℕ} (h : search n s = true) :
    ∃ A B W : ℕ, A^2 + 3*B^2 + 6*W^2 + 2*s^2 = 6*n ∧
      A ≤ B ∧ (A % 3 = s % 3 ∨ A ≤ 2*s) := by
  obtain ⟨W, _, row⟩ := List.any_eq_true.mp h
  obtain ⟨j, _, hit⟩ := List.any_eq_true.mp row
  exact ⟨_, _, W, of_decide_eq_true hit⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked : ∀ b : Fin 256, ∀ a : Fin 3,
    search (if a.val = 1 then 4*(8*b.val+5) else 8*b.val+5)
      (if a.val = 2 then 2 else 1) = true := by
  decide +kernel

theorem finite_shells : OMA.R_oeis_a273432_R1_H4_R1.H2 := by
  intro b hb a ha
  exact witness (checked ⟨b, hb⟩ ⟨a, ha⟩)

end A273432Finite

theorem OMA.solution : OMA.R_oeis_a273432_R1_H4_R1.H2 :=
  A273432Finite.finite_shells
