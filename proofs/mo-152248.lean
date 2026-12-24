import OMAStatements.S_mo_152248

open OMA.S_mo_152248

namespace OMA.P_mo_152248

private theorem iterate_preserves {α β : Type*} (f : α → α) (v : α → β)
    (h : ∀ x, v (f x) = v x) (n : ℕ) (x : α) : v (f^[n] x) = v x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', h, ih]

private theorem preserves {k : ℕ} (P : SRL k) (i : Fin k)
    (h : modifies i P = false) :
    (∀ r, (evalPair P).1 r i = r i) ∧ (∀ r, (evalPair P).2 r i = r i) := by
  induction P with
  | inc j =>
    have hij : i ≠ j := by simpa [modifies] using h
    simp [evalPair, hij]
  | dec j =>
    have hij : i ≠ j := by simpa [modifies] using h
    simp [evalPair, hij]
  | seq P Q ihP ihQ =>
    have hpq : modifies i P = false ∧ modifies i Q = false := by
      simpa [modifies] using h
    obtain ⟨hp, hp'⟩ := ihP hpq.1
    obtain ⟨hq, hq'⟩ := ihQ hpq.2
    simp [evalPair, hp, hp', hq, hq']
  | loop j P ih =>
    obtain ⟨hf, hb⟩ := ih (show modifies i P = false from h)
    have hf' := iterate_preserves (evalPair P).1 (fun r => r i) hf
    have hb' := iterate_preserves (evalPair P).2 (fun r => r i) hb
    constructor <;> intro r <;> by_cases hs : 0 ≤ r j <;>
      simp [evalPair, hs, hf', hb']

private theorem inverse {k : ℕ} (P : SRL k) (h : WellFormed P) :
    Function.LeftInverse (evalPair P).2 (evalPair P).1 ∧
      Function.LeftInverse (evalPair P).1 (evalPair P).2 := by
  induction P with
  | inc j =>
    constructor <;> intro r <;> funext i <;> by_cases hij : i = j <;>
      simp [evalPair, hij]
  | dec j =>
    constructor <;> intro r <;> funext i <;> by_cases hij : i = j <;>
      simp [evalPair, hij]
  | seq P Q ihP ihQ =>
    obtain ⟨hp, hq⟩ : WellFormed P ∧ WellFormed Q := h
    obtain ⟨hp₁, hp₂⟩ := ihP hp
    obtain ⟨hq₁, hq₂⟩ := ihQ hq
    constructor <;> intro r <;> simp only [evalPair]
    · rw [hq₁ _, hp₁ r]
    · rw [hp₂ _, hq₂ r]
  | loop i P ih =>
    obtain ⟨hp, hi⟩ : WellFormed P ∧ modifies i P = false := h
    obtain ⟨hf, hb⟩ := preserves P i hi
    have hf' := iterate_preserves (evalPair P).1 (fun r => r i) hf
    have hb' := iterate_preserves (evalPair P).2 (fun r => r i) hb
    obtain ⟨hbf, hfb⟩ := ih hp
    constructor <;> intro r <;> by_cases hs : 0 ≤ r i <;>
      simp only [evalPair, hs, hf', hb', if_true, if_false] <;>
      first | exact (hbf.iterate _) _ | exact (hfb.iterate _) _

private theorem iterate_inc {k : ℕ} (i : Fin k) (n : ℕ) (r : Fin k → ℤ) :
    (evalPair (SRL.inc i)).1^[n] r i = r i + (n : ℤ) ∧
      (evalPair (SRL.inc i)).2^[n] r i = r i - (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor <;> rw [Function.iterate_succ_apply']
    · change (if i = i then (evalPair (SRL.inc i)).1^[n] r i + 1 else (evalPair (SRL.inc i)).1^[n] r i) = _
      rw [if_pos rfl, ih.1]
      omega
    · change (if i = i then (evalPair (SRL.inc i)).2^[n] r i - 1 else (evalPair (SRL.inc i)).2^[n] r i) = _
      rw [if_pos rfl, ih.2]
      omega

private theorem example_eval (r : Fin 2 → ℤ) :
    (evalPair (SRL.seq (SRL.loop (0 : Fin 2) (SRL.inc 1)) (SRL.inc 0))).1 r 0 =
        r 0 + 1 ∧
      (evalPair (SRL.seq (SRL.loop (0 : Fin 2) (SRL.inc 1)) (SRL.inc 0))).1 r 1 =
        r 1 + r 0 := by
  have hm : modifies (0 : Fin 2) (SRL.inc 1) = false := by decide
  have h0 := (preserves (SRL.loop 0 (SRL.inc 1)) 0 hm).1 r
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · change (evalPair (SRL.loop 0 (SRL.inc 1))).1 r 0 + 1 = _
    rw [h0]
  · change (if (1 : Fin 2) = 0 then
        (evalPair (SRL.loop 0 (SRL.inc 1))).1 r 1 + 1
      else (evalPair (SRL.loop 0 (SRL.inc 1))).1 r 1) = _
    rw [if_neg h10]
    change (if 0 ≤ r 0 then
        (evalPair (SRL.inc 1)).1^[(r 0).toNat] r
      else (evalPair (SRL.inc 1)).2^[(-r 0).toNat] r) 1 = _
    split
    · rw [(iterate_inc 1 (r 0).toNat r).1]
      omega
    · rw [(iterate_inc 1 (-r 0).toNat r).2]
      omega

end OMA.P_mo_152248

theorem OMA.solution : type_of% @OMA.S_mo_152248.main := by
  constructor
  · intro k P h
    exact OMA.P_mo_152248.inverse P h
  · refine ⟨?_, OMA.P_mo_152248.example_eval⟩
    exact ⟨⟨trivial, by decide⟩, trivial⟩
