import OMAStatements.S_mo_152248
import Mathlib

-- Problem: mo-152248
-- Upstream: https://mathoverflow.net/questions/152248
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_152248

namespace OMA.Aux_mo_152248

variable {k : ℕ}

lemma shift (i : Fin k) (f : (Fin k → ℤ) → Fin k → ℤ) (d : ℤ)
    (h : ∀ r, f r i = r i + d) (n : ℕ) (r : Fin k → ℤ) :
    f^[n] r i = r i + n * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', h, ih, Nat.cast_succ]
    ring

lemma fixed (i : Fin k) (P : SRL k) (h : modifies i P = false) :
    (∀ r, (evalPair P).1 r i = r i) ∧ (∀ r, (evalPair P).2 r i = r i) := by
  induction P with
  | inc j | dec j =>
    simp [modifies] at h
    simp [evalPair, h]
  | seq P Q hp hq =>
    simp [modifies] at h
    simp [evalPair, (hp h.1).1, (hp h.1).2, (hq h.2).1, (hq h.2).2]
  | loop j P ih =>
    obtain ⟨a,b⟩ := ih (by simpa [modifies] using h)
    have u := shift i (evalPair P).1 0 (by simpa using a)
    have v := shift i (evalPair P).2 0 (by simpa using b)
    constructor <;> intro r <;> simp only [evalPair] <;> split <;> simp [u,v]

lemma undo (i : Fin k) (f g : (Fin k → ℤ) → Fin k → ℤ)
    (a : Function.LeftInverse g f) (b : Function.LeftInverse f g)
    (u : ∀ r, f r i = r i) (v : ∀ r, g r i = r i) (r : Fin k → ℤ) :
    (fun s : Fin k → ℤ => if 0 ≤ s i then g^[(s i).toNat] s else f^[(-s i).toNat] s)
      (if 0 ≤ r i then f^[(r i).toNat] r else g^[(-r i).toNat] r) = r := by
  have U := shift i f 0 (by simpa using u)
  have V := shift i g 0 (by simpa using v)
  by_cases h : 0 ≤ r i
  · simp only [if_pos h, U, mul_zero, add_zero]
    exact a.iterate _ r
  · simp only [if_neg h, V, mul_zero, add_zero]
    exact b.iterate _ r

end OMA.Aux_mo_152248

open OMA.Aux_mo_152248

theorem OMA.solution : type_of% @OMA.S_mo_152248.main := by
  constructor
  · intro k P h
    induction P with
    | inc i | dec i =>
      constructor <;> intro r <;> funext j <;> by_cases e : j = i <;> simp [evalPair,e]
    | seq P Q hp hq =>
      rw [WellFormed] at h
      simp [evalPair, (hp h.1).1, (hp h.1).2, (hq h.2).1, (hq h.2).2]
    | loop i P ih =>
      rw [WellFormed] at h
      obtain ⟨a,b⟩ := ih h.1
      obtain ⟨u,v⟩ := fixed i P h.2
      rw [evalPair]
      exact ⟨undo i _ _ a b u v, undo i _ _ b a v u⟩
  · constructor
    · simp [WellFormed, modifies]
    · intro r
      let p := evalPair (SRL.inc (1 : Fin 2))
      have u := shift 1 p.1 1 (by simp [p, evalPair])
      have v := shift 1 p.2 (-1) (by simp [p, evalPair, sub_eq_add_neg])
      have z := fixed (0 : Fin 2) (.inc 1) (by decide)
      have s := shift 0 p.1 0 (by simpa [p] using z.1)
      have t := shift 0 p.2 0 (by simpa [p] using z.2)
      simp only [p, evalPair] at u v s t
      by_cases h : 0 ≤ r 0
      · simp [evalPair, h, u, s]
      · simp [evalPair, h, v, t]
        omega
