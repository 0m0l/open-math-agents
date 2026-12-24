import OMAReductions.R_ComplexityTheory_P_ne_NP_R2

/-!
# Polynomial advice from a streaming recognizer

At each input length, the recognizer reads the same zero padding and marker.
Its state at the marker supplies polynomial-length advice for deciding the
remaining input. The three hypotheses isolate nonuniform hardness, encoding NP
witnesses as short table descriptions, and polynomial-time replay of a bounded run.
-/

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R2 of step ComplexityTheory.P_ne_NP.R2.H3
-- Credit: @gearashi

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2

open ComplexityTheory

/-- Some NP language resists every polynomial-time decider with polynomial-length
advice depending only on the length of its input. -/
def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧ ¬ ∃ (test : (List Bool × List Bool) → Bool)
      (advice : ℕ → List Bool) (b : Polynomial ℕ),
    IsPolyTime test ∧ (∀ m, (advice m).length ≤ b.eval m) ∧
    ∀ y : List Bool, test (advice y.length, y) = true ↔ L y = true

/-- Embed an NP verifier into tables whose final bits consist of a marker and the
input. A code can carry the input and a witness. Invalid codes can emit all zeros.
The address width may grow polynomially to accommodate the witness. -/
def H2 : Prop :=
  ∀ L : DecisionProblem, L ∈ NP →
    ∃ (q : Polynomial ℕ) (eval : (List Bool × List Bool) → Bool), IsPolyTime eval ∧
      (∀ m : ℕ, m + 1 ≤ 2 ^ q.eval m) ∧
      ∀ y : List Bool,
        let n := q.eval y.length
        let table := (List.replicate (2 ^ n - (y.length + 1)) false ++ [true]) ++ y
        L y = true ↔ ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
          ∀ addr : List Bool, addr.length = n →
            eval (code, addr) =
              (table[addr.foldl (fun j bit => 2 * j + cond bit 1 0) 0]?).getD false

/-- Replay a block starting from a supplied state. A total polynomial-time
implementation may stop as soon as the prescribed state-length bound is exceeded. -/
def H3 : Prop :=
  ∀ (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (b : Polynomial ℕ),
    IsPolyTime step → IsPolyTime out →
    ∃ replay : (List Bool × List Bool) → Bool, IsPolyTime replay ∧
      ∀ s bits : List Bool,
        (∀ pre rest : List Bool, pre ++ rest = bits →
          (pre.foldl (fun st bit => step (st, bit)) s).length ≤ b.eval bits.length) →
        replay (s, bits) = out (bits.foldl (fun st bit => step (st, bit)) s)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2.H3 := by
  rintro ⟨L, memNP, hard⟩ embed compile
  obtain ⟨q, eval, evalTime, room, encoded⟩ := embed L memNP
  refine ⟨eval, evalTime, ?_⟩
  rintro ⟨init, step, out, k, _, stepTime, outTime, stateBound, correct⟩
  let update := fun (s : List Bool) (bit : Bool) => step (s, bit)
  let initialBits := fun m : ℕ => List.replicate (2 ^ q.eval m - (m + 1)) false ++ [true]
  let start := fun m : ℕ => init (List.replicate (q.eval m) false)
  let advice := fun m : ℕ => (initialBits m).foldl update (start m)
  let b : Polynomial ℕ := (q + 1) ^ k + Polynomial.C k
  have size (m : ℕ) : b.eval m = (q.eval m + 1) ^ k + k := by simp [b]
  have full (m : ℕ) : (initialBits m).length + m = 2 ^ q.eval m := by
    simp only [initialBits, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    have := room m
    omega
  obtain ⟨test, testTime, replay⟩ := compile step out b stepTime outTime
  apply hard
  refine ⟨test, advice, b, testTime, ?_, ?_⟩
  · intro m
    rw [size]
    exact stateBound (q.eval m) (initialBits m) (by have := full m; omega)
  · intro y
    let m := y.length
    have total : ((initialBits m) ++ y).length = 2 ^ q.eval m := by
      exact (List.length_append).trans (full m)
    have agrees := replay (advice m) y (by
      intro pre rest split
      change (pre.foldl update ((initialBits m).foldl update (start m))).length ≤ b.eval m
      rw [← List.foldl_append, size]
      apply stateBound (q.eval m) (initialBits m ++ pre)
      have lengths := congrArg List.length split
      simp only [List.length_append] at lengths ⊢
      change pre.length + rest.length = m at lengths
      have := full m
      omega)
    change test (advice m, y) = true ↔ L y = true
    rw [agrees]
    change out (y.foldl update ((initialBits m).foldl update (start m))) = true ↔ L y = true
    rw [← List.foldl_append]
    exact (correct (q.eval m) (initialBits m ++ y) total).trans (encoded y).symm

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2
