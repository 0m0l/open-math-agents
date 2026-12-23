import OMAStatements.S_arxiv_2312_16776
import Mathlib

open OMA.S_arxiv_2312_16776

lemma oma_greatest {n : ℕ} (i j : Fin n) (hij : i ≠ j) (S : Finset (Fin n)) :
    IsGreatest {k : ℕ | (step i j)^[k] (some S) ≠ none} (lengthUp i j S) := by
  have key : (step i j)^[lengthUp i j S] (some S) ≠ none ∧
      (step i j)^[lengthUp i j S + 1] (some S) = none := by
    by_cases hj : j ∈ S
    · by_cases hi : i ∈ S
      · have h1 : lengthUp i j S = 1 := by simp [lengthUp, hi, hj]
        rw [h1]
        simp [Function.iterate_succ_apply, step, hi, hj]
      · have h1 : lengthUp i j S = 2 := by simp [lengthUp, hi, hj]
        rw [h1]
        simp [Function.iterate_succ_apply, step, hi, hj, hij, hij.symm]
    · have h1 : lengthUp i j S = 0 := by simp [lengthUp, hj]
      rw [h1]
      simp [step, hj]
  refine ⟨key.1, ?_⟩
  intro k hk
  by_contra h
  have hk' : k = (k - (lengthUp i j S + 1)) + (lengthUp i j S + 1) := by omega
  apply hk
  rw [hk', Function.iterate_add_apply, key.2]
  exact Function.iterate_fixed (show step i j none = none from rfl) _

lemma oma_inv {n : ℕ} (i j : Fin n) (hij : i ≠ j) (S C : Finset (Fin n))
    (h : step i j (some S) = some C) : step j i (some C) = some S := by
  by_cases hj : j ∈ S
  · by_cases hi : i ∈ S
    · simp [step, hi, hj] at h
      subst h
      simp [step, hi, hj, hij, hij.symm, Finset.insert_erase hj]
    · simp [step, hi, hj] at h
      subst h
      simp [step, hi, hj, hij, hij.symm, Finset.erase_insert hi]
  · simp [step, hj] at h

lemma oma_nonempty {n : ℕ} (i j : Fin n) (hij : i ≠ j) (S C : Finset (Fin n))
    (h : step i j (some S) = some C) : C.Nonempty := by
  by_cases hj : j ∈ S
  · by_cases hi : i ∈ S
    · simp [step, hi, hj] at h
      subst h
      exact ⟨i, Finset.mem_erase.mpr ⟨hij, hi⟩⟩
    · simp [step, hi, hj] at h
      subst h
      exact ⟨i, Finset.mem_insert_self _ _⟩
  · simp [step, hj] at h

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_16776.main := by
  intro n i j hv S hS
  have hij : i ≠ j := by
    intro h
    subst h
    omega
  dsimp only
  refine ⟨oma_greatest i j hij S, oma_greatest j i hij.symm S, ?_, ?_, ?_, ?_⟩
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [lengthUp, hi, hj, parity_simps]
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [lengthUp, weight, hi, hj]
  · intro C hC
    rcases hC with h | h
    · exact oma_nonempty i j hij S C h
    · exact oma_nonempty j i hij.symm S C h
  · intro C
    refine ⟨⟨oma_inv i j hij S C, oma_inv j i hij.symm C S⟩, ?_⟩
    intro h
    by_cases hj : j ∈ S
    · by_cases hi : i ∈ S
      · have h1 : lengthUp i j S = 1 := by simp [lengthUp, hi, hj]
        simp [step, hi, hj] at h
        subst h
        rw [h1, if_neg (by decide)]
        funext x
        by_cases hx : x = j
        · subst hx
          simp [weight, hj]
        · simp [weight, hx]
      · have h1 : lengthUp i j S = 2 := by simp [lengthUp, hi, hj]
        simp [step, hi, hj] at h
        subst h
        rw [h1, if_pos (by decide)]
        funext x
        by_cases hx : x = i
        · subst hx
          simp [weight, hi]
        · simp [weight, hx]
    · simp [step, hj] at h
