import OMAStatements.S_mo_278259
import Mathlib
namespace Local
lemma table (f : ℕ → ℕ) (k : ℕ) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ n, n < k → g n = f n := by
  induction k with
  | zero => exact ⟨fun _ => 0, Primrec.const 0, by intro n h; omega⟩
  | succ k ih =>
    obtain ⟨g, hg, he⟩ := ih
    refine ⟨fun n => if n = k then f k else g n, ?_, ?_⟩
    · exact Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const k)) (Primrec.const (f k)) hg
    · intro n hn
      dsimp only
      split_ifs with h
      · simp [h]
      · exact he n (by omega)
end Local
 theorem OMA.solution : type_of% @OMA.S_mo_278259.main := by
  intro U hU f
  classical
  have hex (i : ℕ) : ∃ c : Nat.Partrec.Code, ∀ n, n < i → c.eval n = Part.some (f n) := by
    obtain ⟨g, hg, he⟩ := Local.table f i
    have hp : Nat.Partrec (fun n => Part.some (g n)) := by
      simpa [Computable, Partrec] using hg.to_comp
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hp
    refine ⟨c, ?_⟩
    intro n hn
    rw [hc]
    simp [he n hn]
  choose e he using hex
  refine ⟨e, ?_⟩
  intro n
  apply Filter.mem_of_superset (hU {i | n < i} ?_)
  · intro i hi
    exact he i n hi
  · exact (Set.finite_Iic n).subset (by intro i hi; simpa using hi)
