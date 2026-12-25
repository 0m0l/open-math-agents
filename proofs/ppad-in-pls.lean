import OMAStatements.S_ppad_in_pls
-- Upstream: lefttosolve statements/ppad-in-pls.lean (declaration OMA.S_ppad_in_pls.main)
-- Credit: @TataSatyaPratheek
-- Idea: the formalised END-OF-LINE never counts 0ⁿ as a solution once P(S(0ⁿ)) = 0ⁿ, so the 2-cycle
-- S = P = NOT on 1 bit is a well-formed instance with no solution, while every LOCAL-SEARCH instance has one.

namespace OMA.PpadInPlsDisproof

open OMA.S_ppad_in_pls

/-- The one-bit NOT circuit. -/
def notC : Circuit := ⟨1, [(1, 0, 0)], [1]⟩

lemma run_notC (b : Bool) : run notC [b] = [!b] := by
  have h0 : val notC [b] 0 = b := by
    rw [val]; rfl
  have h1 : val notC [b] 1 = !b := by
    rw [val]
    show (if h : 0 < 1 ∧ 0 < 1 then applyOp 1 (val notC [b] 0) (val notC [b] 0) else false) = !b
    rw [dif_pos (by decide), h0]
    cases b <;> rfl
  show [val notC [b] 1] = [!b]
  rw [h1]

lemma noSol (w : List Bool) : ¬ IsEOLSolution 1 notC notC w := by
  rintro ⟨hl, h⟩
  rcases w with _ | ⟨b, _ | ⟨c, w⟩⟩
  · simp at hl
  · rw [run_notC, run_notC, Bool.not_not] at h
    simp at h
  · simp at hl

lemma inst : IsEOLInstance 1 notC notC := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · show run notC [false] ≠ [false]
    rw [run_notC]; decide
  · show run notC (run notC [false]) = [false]
    rw [run_notC, run_notC]; rfl

lemma lsSol (m : ℕ) (N C : Circuit) (hNo : N.outs.length = m) :
    ∃ v, IsLSSolution m N C v := by
  obtain ⟨v, hv, hmax⟩ := Set.exists_max_image {l : List Bool | l.length = m} (cost C)
    (List.finite_length_eq Bool m) ⟨List.replicate m false, by simp⟩
  refine ⟨v, hv, hmax _ ?_⟩
  show (run N v).length = m
  simp [run, hNo]

end OMA.PpadInPlsDisproof

open OMA.S_ppad_in_pls OMA.PpadInPlsDisproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_ppad_in_pls.main) := by
  rintro ⟨f, h, -, -, H⟩
  obtain ⟨m, N, C, -, -, -, hNo, hsol⟩ := H 1 notC notC inst
  obtain ⟨v, hv⟩ := lsSol m N C hNo
  exact noSol _ (hsol v hv)
