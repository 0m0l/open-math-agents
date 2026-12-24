import OMAStatements.S_straubing_therien_level_four
import Mathlib

namespace OMA_Helpers
open OMA.S_straubing_therien_level_four

/-- Add a state to a characteristic function. -/
def ins {n : ℕ} (p : (Fin n → Bool) × Fin n) : Fin n → Bool :=
  fun q => p.1 q || decide (q = p.2)

/-- Characteristic function of the members of a list. -/
def chr {n : ℕ} (l : List (Fin n)) : Fin n → Bool :=
  l.foldl (fun t b => ins (t, b)) (fun _ => false)

theorem foldl_ins {n : ℕ} (l : List (Fin n)) (t : Fin n → Bool) (q : Fin n) :
    l.foldl (fun t b => ins (t, b)) t q = true ↔ t q = true ∨ q ∈ l := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    simp [ins, or_assoc]

theorem chr_iff {n : ℕ} (l : List (Fin n)) (q : Fin n) : chr l q = true ↔ q ∈ l := by
  simp [chr, foldl_ins]

theorem chr_primrec {n : ℕ} : Primrec (chr (n := n)) := by
  have h : Primrec (ins (n := n)) := Primrec.dom_finite _
  exact Primrec.list_foldl (h := fun _ p => ins p) Primrec.id (Primrec.const _)
    (h.comp Primrec.snd)

/-- The automaton with a given characteristic function of accepting states. -/
def aut {s n : ℕ} (x : (Fin n → Fin s → Fin n) × Fin n × (Fin n → Bool)) :
    DFA (Fin s) (Fin n) where
  step := x.1
  start := x.2.1
  accept := {q | x.2.2 q = true}

theorem aut_eq {s n : ℕ} (M : Code s n) : aut (M.1, M.2.1, chr M.2.2) = ofCode M := by
  simp [aut, ofCode, chr_iff]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_straubing_therien_level_four.main := by
  classical
  intro s n
  let f : (Fin n → Fin s → Fin n) × Fin n × (Fin n → Bool) → Bool :=
    fun x => decide ((OMA_Helpers.aut x).accepts ∈ OMA.S_straubing_therien_level_four.level s 4)
  have hf : Primrec f := Primrec.dom_finite f
  refine ⟨fun M => f (M.1, M.2.1, OMA_Helpers.chr M.2.2), ?_, ?_⟩
  · exact (hf.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (OMA_Helpers.chr_primrec.comp (Primrec.snd.comp Primrec.snd))))).to_comp
  · intro M
    simp only [f, decide_eq_true_eq, OMA_Helpers.aut_eq]
