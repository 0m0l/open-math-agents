import OMAStatements.S_oeis_a371113

/- Counterexample at `k = 16170`: `firstPair 16170 = (32631, 32634)`, a gap of 3.
The original transition is replayed by kernel reduction in one pass. Every 256
steps the state is evaluated to numerals, so no intermediate bitmap is written out. -/
open OMA.S_oeis_a371113

namespace A371113

theorem run_add (L n m : ℕ) (s : ℕ × ℕ) : run L (n + m) s = run L m (run L n s) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add]; exact ih (advance L s)

/-- Evaluate both arguments to numerals before they are used. -/
def f2 {β : Type} (g : ℕ × ℕ → β) : ℕ → ℕ → β
  | 0, 0 => g (0, 0)
  | 0, b + 1 => g (0, b + 1)
  | a + 1, 0 => g (a + 1, 0)
  | a + 1, b + 1 => g (a + 1, b + 1)

theorem f2_eq {β : Type} (g : ℕ × ℕ → β) (a b : ℕ) : f2 g a b = g (a, b) := by
  cases a <;> cases b <;> rfl

/-- `k` blocks of `B` steps, evaluating the state after each block. -/
def it (L B : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0 => id
  | k + 1 => fun s => match run L B s with
    | (a, b) => f2 (it L B k) a b

theorem it_eq (L B : ℕ) : ∀ k s, it L B k s = run L (B * k) s
  | 0, s => rfl
  | k + 1, s => by
    rw [show B * (k + 1) = B + B * k by ring, run_add, ← it_eq L B k]
    change (match run L B s with | (a, b) => f2 (it L B k) a b) = _
    generalize run L B s = p
    obtain ⟨a, b⟩ := p
    exact f2_eq _ _ _

def fin (L : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  match s with
  | (a, b) => f2 (fun t => (t.1, next t.2 (t.1 + 1) (L + 1))) a b

theorem pair (k : ℕ) (s : ℕ × ℕ) (h : run (3 * k + 1) k (0, 0) = s) :
    firstPair k = fin (3 * k + 1) s := by
  subst h
  generalize e : run (3 * k + 1) k (0, 0) = p
  obtain ⟨a, b⟩ := p
  rw [fin, f2_eq, firstPair, e]

theorem split : run (3 * 16170 + 1) 16170 (0, 0) = run 48511 42 (it 48511 256 63 (0, 0)) := by
  rw [it_eq]
  exact run_add 48511 (256 * 63) 42 (0, 0)

theorem witness : firstPair 16170 = (32631, 32634) :=
  (pair 16170 _ split).trans (by decide +kernel)

end A371113

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a371113.main) := by
  intro h
  have hh := h 16170
  rw [A371113.witness] at hh
  norm_num at hh
