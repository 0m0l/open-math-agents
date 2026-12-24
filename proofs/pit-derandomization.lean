import OMAStatements.S_pit_derandomization
-- Upstream: lefttosolve statements/pit-derandomization.lean (declaration OMA.S_pit_derandomization.main)
-- Credit: @TataSatyaPratheek
-- Idea: `encode` truncates gate indices to `w` bits, so [const 1, mul 0 0] (poly 1) and
-- [const 1, mul 16 16] (poly 0, out-of-range indices) share an encoding; a deterministic TM cannot separate them.

namespace OMA.PitDisproof

open OMA.S_pit_derandomization

def C1 : Circuit 0 := [Gate.const 1, Gate.mul 0 0]
def C2 : Circuit 0 := [Gate.const 1, Gate.mul 16 16]

theorem enc_eq : encode C1 = encode C2 := by
  simp only [encode, C1, C2, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    Int.natAbs_one, Nat.size_one]
  decide

theorem g0 : gatePoly C1 0 = MvPolynomial.C 1 := by
  rw [gatePoly]; rfl

theorem poly1 : poly C1 ≠ 0 := by
  have h : poly C1 = gatePoly C1 1 := by
    simp [poly, C1]
  rw [h, gatePoly]
  simp only [C1, List.getElem?_cons_succ, List.getElem?_cons_zero]
  simp only [show (0:ℕ) < 1 ∧ (0:ℕ) < 1 from ⟨by omega, by omega⟩, if_true]
  rw [show ([Gate.const 1, Gate.mul 0 0] : Circuit 0) = C1 from rfl, g0]
  simp

theorem poly2 : poly C2 = 0 := by
  have h : poly C2 = gatePoly C2 1 := by
    simp [poly, C2]
  rw [h, gatePoly]
  simp [C2]

theorem halt_eq (tm : Turing.FinTM2) (a : tm.Cfg) (l1 l2 : List (tm.Γ tm.k₁)) (s1 s2 : ℕ)
    (h1 : (flip bind tm.step)^[s1] (some a) = some (Turing.haltList tm l1))
    (h2 : (flip bind tm.step)^[s2] (some a) = some (Turing.haltList tm l2)) : l1 = l2 := by
  have hnone : ∀ n, (flip bind tm.step)^[n] (none : Option tm.Cfg) = none := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  have hstop : ∀ l n, (flip bind tm.step)^[n+1] (some (Turing.haltList tm l)) = none := by
    intro l n
    rw [Function.iterate_succ_apply]
    have : (flip bind tm.step) (some (Turing.haltList tm l)) = none := rfl
    rw [this, hnone]
  have key : Turing.haltList tm l1 = Turing.haltList tm l2 := by
    rcases lt_trichotomy s1 s2 with h | h | h
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [show s1 + n + 1 = (n+1) + s1 by omega, Function.iterate_add_apply, h1, hstop] at h2
      exact absurd h2 (by simp)
    · subst h; rw [h1] at h2; exact Option.some_injective _ h2
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [show s2 + n + 1 = (n+1) + s2 by omega, Function.iterate_add_apply, h2, hstop] at h1
      exact absurd h1 (by simp)
  have e : ∀ l, (Turing.haltList tm l).stk tm.k₁ = l := by
    intro l
    simp only [Turing.haltList]
    rw [dif_pos trivial]
    rfl
  have h' : (Turing.haltList tm l1).stk tm.k₁ = (Turing.haltList tm l2).stk tm.k₁ := by rw [key]
  rwa [e, e] at h'

end OMA.PitDisproof

open OMA.S_pit_derandomization in
theorem OMA.disproof : ¬ (type_of% @OMA.S_pit_derandomization.main) := by
  intro H
  obtain ⟨f, ⟨c, _⟩, hf⟩ := H 0
  have f1 : f OMA.PitDisproof.C1 = false := by
    cases h : f OMA.PitDisproof.C1
    · rfl
    · exact absurd ((hf _).1 h) OMA.PitDisproof.poly1
  have f2 : f OMA.PitDisproof.C2 = true := (hf _).2 OMA.PitDisproof.poly2
  have o1 := c.outputsFun OMA.PitDisproof.C1
  have o2 := c.outputsFun OMA.PitDisproof.C2
  rw [OMA.PitDisproof.enc_eq] at o1
  have := OMA.PitDisproof.halt_eq c.tm _ _ _ _ _ o1.evals_in_steps o2.evals_in_steps
  rw [f1, f2] at this
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at this
  exact Bool.false_ne_true (c.outputAlphabet.symm.injective this)
