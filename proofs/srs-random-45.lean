import OMAStatements.S_srs_random_45
import Mathlib

open OMA.S_srs_random_45

namespace OMA_Helpers

-- The active states are predicates on the prefix read so far.
-- The table is a finite certificate checked by mono, grow and strict.
inductive Q where
  | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10 | q11 | q12 | q13 | q14
  | q15 | q16 | q17 | q18 | q19 | q20 | q21 | q22 | q23 | q24 | q25 | q26 | q27 | q28

open Q

abbrev State := Q → Prop

def nextS (s : State) (a : Fin 2) : State
  | q1 => if a = 0 then True else s q6 ∨ s q18 ∨ s q23
  | q2 => if a = 0 then s q3 else True
  | q3 => if a = 0 then s q13 else s q1
  | q4 => if a = 0 then s q2 else s q6 ∨ s q18 ∨ s q23
  | q5 => if a = 0 then s q3 else s q24
  | q6 => if a = 0 then s q13 else s q4
  | q7 => if a = 0 then s q5 else s q23
  | q8 => if a = 0 then s q6 ∨ s q18 ∨ s q23 ∨ s q25 else s q24
  | q9 => if a = 0 then False else s q7
  | q10 => if a = 0 then s q8 else s q23
  | q11 => if a = 0 then s q13 else s q8
  | q12 => if a = 0 then s q28 else s q9
  | q13 => if a = 0 then False else s q10
  | q14 => if a = 0 then s q11 else False
  | q15 => if a = 0 then s q13 else s q12 ∨ s q16
  | q16 => if a = 0 then s q28 else s q13
  | q17 => if a = 0 then s q14 else False
  | q18 => if a = 0 then False else s q14
  | q19 => if a = 0 then s q15 else False
  | q20 => if a = 0 then s q16 else s q18
  | q21 => if a = 0 then s q17 ∨ s q25 else s q24
  | q22 => if a = 0 then s q19 else False
  | q23 => if a = 0 then False else s q19
  | q24 => if a = 0 then False else s q20
  | q25 => if a = 0 then s q13 else s q21
  | q26 => if a = 0 then s q22 ∨ s q25 else s q24
  | q27 => if a = 0 then s q25 else False
  | q28 => if a = 0 then s q13 else s q26

def Sub (s t : State) := ∀ i, s i → t i

theorem mono {s t : State} (h : Sub s t) (a : Fin 2) :
    Sub (nextS s a) (nextS t a) := by
  intro i
  cases i <;> simp only [nextS] <;> split <;> unfold Sub at h <;> grind

abbrev run (s : State) (w : Word) := w.foldl nextS s

theorem grow (s : State) {l r : Word} (h : (l,r) ∈ rules) :
    Sub (run s l) (run s r) := by
  simp [rules] at h
  rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
    intro i <;> cases i <;> simp [run, nextS] <;> tauto

open scoped Classical

-- Reading 0010 activates q5, and also q27 if reading 1111 would
-- activate q5. Reading 1111 always leaves q27 inactive.
-- The last letter breaks ties for the other two rules.
noncomputable def digit (s : State) (a : Fin 2) : ℕ :=
  (if s q5 then 0 else 2) + (if s q27 then 0 else 2) + (if a = 0 then 1 else 0)

theorem bound (s : State) (a : Fin 2) : digit s a < 6 := by
  unfold digit
  split_ifs <;> omega

theorem weak {s t : State} (h : Sub s t) (a : Fin 2) : digit t a ≤ digit s a := by
  have h5 := h q5
  have h27 := h q27
  unfold digit
  split_ifs <;> grind

theorem strict (s : State) {l r : Word} (h : (l,r) ∈ rules) :
    digit (run s r) (r.getLastD 0) < digit (run s l) (l.getLastD 0) := by
  simp [rules] at h
  rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
    simp [digit, run, nextS, List.getLastD] <;> split_ifs <;> grind

-- Store the digits in base six with the last letter most significant.
noncomputable def weight (s : State) : Word → ℕ
  | [] => 0
  | a :: w => digit (nextS s a) a + 6 * weight (nextS s a) w

theorem antitone {s t : State} (h : Sub s t) (v : Word) :
    weight t v ≤ weight s v := by
  induction v generalizing s t with
  | nil => exact le_rfl
  | cons a v ih =>
    have g := mono h a
    exact Nat.add_le_add (weak g a) (Nat.mul_le_mul_left 6 (ih g))

theorem append (s : State) (u v : Word) :
    weight s (u ++ v) = weight s u + 6 ^ u.length * weight (run s u) v := by
  induction u generalizing s with
  | nil => simp [weight, run]
  | cons a u ih =>
    simp only [List.cons_append, weight, ih, List.length_cons, pow_succ, run, List.foldl_cons]
    ring

theorem leading (s : State) (w : Word) (h : w.length = 4) :
    weight s w / 216 = digit (run s w) (w.getLastD 0) := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, w⟩⟩⟩⟩⟩ <;> simp at h
  have ha := bound (nextS s a) a
  have hb := bound (nextS (nextS s a) b) b
  have hc := bound (nextS (nextS (nextS s a) b) c) c
  simp [weight, run, List.getLastD]
  omega

theorem decrease (s : State) {x y : Word} (h : Step x y) :
    weight s y < weight s x := by
  obtain ⟨u, v, l, r, hr, rfl, rfl⟩ := h
  have lens : l.length = 4 ∧ r.length = 4 := by
    simp [rules] at hr
    rcases hr with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide
  rw [List.append_assoc, List.append_assoc, append s u, append s u]
  apply Nat.add_lt_add_left
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  generalize run s u = t
  have hs := strict t hr
  rw [← leading t r lens.2, ← leading t l lens.1] at hs
  have hv := antitone (grow t hr) v
  rw [append t r, append t l, lens.1, lens.2]
  omega

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_srs_random_45.main := by
  rintro ⟨f, hf⟩
  let m := fun n => weight (fun _ => False) (f n)
  have dec (n : ℕ) : m (n+1) < m n := decrease _ (hf n)
  have aux (n : ℕ) : m n + n ≤ m 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := dec n
      omega
  have := aux (m 0 + 1)
  omega
