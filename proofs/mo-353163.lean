import OMAStatements.S_mo_353163

open OMA.S_mo_353163

def s : Fin 4 → ℕ := ![241063, 898270, 902713, 888519]

def o (t : Fin 11) (i j : Fin 4) : Bool := decide (i ≠ j ∧ 1 < Nat.gcd (collatzStep^[t.val] (s i)) (collatzStep^[t.val] (s j)))

def c (b : Fin 6 → Bool) (i j : Fin 4) : Bool := i ≠ j && b (![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]] i j)

instance : Fintype (Equiv.Perm (Fin 4)) := fintypePerm

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_353163.main := by
  have h1 : ∀ b, ∃ t, ∃ e : Equiv.Perm (Fin 4), ∀ i j, o t i j = c b (e i) (e j) := by decide +kernel
  have h2 : ∀ u t : Fin 11, u ≠ t → ∀ e : Equiv.Perm (Fin 4), ¬ ∀ i j, o u i j = o t (e i) (e j) := by
    decide +kernel
  refine ⟨s, fun i j => by revert i j; decide, by decide, fun u t h ⟨f⟩ => h2 u t h f.toEquiv fun i j =>
    decide_eq_decide.2 f.map_adj_iff.symm, fun G => ?_⟩
  classical
  obtain ⟨t, e, he⟩ := h1 ![G.Adj 0 1, G.Adj 0 2, G.Adj 0 3, G.Adj 1 2, G.Adj 1 3, G.Adj 2 3]
  refine ⟨t, ⟨e, fun {i j} => ?_⟩⟩
  refine Iff.trans ?_ (decide_eq_true_iff : o t i j = true ↔ _)
  show _ ↔ o t i j = true
  rw [he]
  generalize e i = x, e j = y
  fin_cases x <;> fin_cases y <;> simp [c] <;> exact G.adj_comm _ _
