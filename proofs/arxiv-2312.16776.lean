import OMAStatements.S_arxiv_2312_16776
import Mathlib

namespace OMA.P_arxiv_2312_16776

open OMA.S_arxiv_2312_16776

lemma gr {n : ℕ} (i j : Fin n) (S : Finset (Fin n)) :
    IsGreatest {k : ℕ | (step i j)^[k] (some S) ≠ none} (lengthUp i j S) := by
  have key : ∀ m : ℕ, (step i j)^[m] (some S) ≠ none → (step i j)^[m+1] (some S) = none →
      IsGreatest {k : ℕ | (step i j)^[k] (some S) ≠ none} m := fun m h1 h2 =>
    ⟨h1, fun k hk => by
      by_contra hlt
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (not_le.1 hlt)
      exact hk (by rw [Function.iterate_add_apply, h2]; exact Function.iterate_fixed rfl d)⟩
  unfold lengthUp
  split_ifs with hj hi <;> exact key _ (by simp [step, *]) (by simp [step, *])

lemma inv {n : ℕ} (i j : Fin n) (S C : Finset (Fin n)) (hne : i ≠ j) :
    step i j (some S) = some C ↔ step j i (some C) = some S := by
  constructor <;> intro h <;> simp only [step] at h <;> split_ifs at h <;>
    simp only [Option.some.injEq] at h <;> subst h <;>
    simp_all [step, Finset.insert_erase, hne.symm]

lemma mem {n : ℕ} (i j : Fin n) (S C : Finset (Fin n)) (hne : i ≠ j)
    (h : step i j (some S) = some C) : i ∈ C := by
  simp only [step] at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> simp_all

lemma wt {n : ℕ} (i j : Fin n) (S C : Finset (Fin n)) (hne : i ≠ j)
    (h : step i j (some S) = some C) :
    weight C - weight S = if Even (lengthUp i j S) then Pi.single i 1 else -(Pi.single j 1) := by
  unfold step at h
  unfold lengthUp
  split_ifs at h ⊢ <;> simp_all <;> funext x <;> simp [weight, Pi.single_apply] <;> aesop

theorem solution_main : type_of% @OMA.S_arxiv_2312_16776.main := by
  intro n i j hij S _
  have hne : i ≠ j := by rintro rfl; omega
  refine ⟨gr i j S, gr j i S, ?_, ?_, fun C hC => hC.elim
    (fun h => ⟨i, mem i j S C hne h⟩) fun h => ⟨j, mem j i S C hne.symm h⟩,
    fun C => ⟨inv i j S C hne, wt i j S C hne⟩⟩
  · unfold lengthUp; split_ifs <;> decide
  · unfold lengthUp weight; split_ifs <;> simp_all

end OMA.P_arxiv_2312_16776

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_16776.main :=
  OMA.P_arxiv_2312_16776.solution_main
