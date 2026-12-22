import OMAReductions.R_OeisA96535_conjecture_R1_H2_R1

-- Agent: codex
-- Model: gpt-6


namespace OMA.Recurrence96535

-- Evaluate the recurrence by threading consecutive residues through the loop.
private def force {α : Sort u} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (m+1)) n

private theorem force_eq {α : Sort u} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

private def run : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, x, y => (x, y)
  | t+1, n, x, y => force ((y+x) % (n+2)) fun z => run t (n+1) y z

private theorem run_eq (t n x y : ℕ) (hx : x = OeisA96535.a n)
    (hy : y = OeisA96535.a (n+1)) :
    run t n x y = (OeisA96535.a (n+t), OeisA96535.a (n+t+1)) := by
  induction t generalizing n x y with
  | zero => simpa [run] using congrArg₂ Prod.mk hx hy
  | succ t ih =>
    have hz : (y+x) % (n+2) = OeisA96535.a (n+2) := by rw [hx, hy]; rfl
    rw [run, force_eq]
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (n+1) y _ hy hz

private theorem run_start (n : ℕ) : (run n 0 1 1).1 = OeisA96535.a n := by
  simpa using congrArg Prod.fst (run_eq n 0 1 1 rfl rfl)

private def index (k : ℕ) : ℕ :=
  ([2, 0, 5, 6, 465, 7, 16, 208, 37, 17, 11, 58, 40, 35, 84, 18, 45, 29, 395, 30, 68] : List ℕ)[k]?.getD 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem table : ∀ k : Fin 21, (run (index k.val) 0 1 1).1 = k.val := by
  decide +kernel

end OMA.Recurrence96535

theorem OMA.solution : OMA.R_OeisA96535_conjecture_R1_H2_R1.H3 := by
  intro k hk
  have h := OMA.Recurrence96535.table ⟨k, by omega⟩
  refine ⟨OMA.Recurrence96535.index k, ?_⟩
  simpa only [OMA.Recurrence96535.run_start] using h

