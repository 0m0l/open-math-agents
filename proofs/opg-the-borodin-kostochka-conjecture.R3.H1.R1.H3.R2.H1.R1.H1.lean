import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H1_R1

open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H1_R1.H1 := by
  unfold OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H1_R1.H1
  rw [Classical.choose_spec splitsSpec]
  intro V G hG
  let O := fun {W : Type} (K : SimpleGraph W) => Classical.choose oreSpec K
  let P := fun W (K : SimpleGraph W) =>
    Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) ∨
      ∃ (M N : Type) (A : SimpleGraph M) (B : SimpleGraph N)
        (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
        O A ∧ O B ∧ (Classical.choose splitSpec) A B K x y z S e
  have base : ∀ W (K : SimpleGraph W), (Classical.choose completeSpec) K 5 → O K ∧ P W K := by
    intro W K hK
    refine ⟨?_, Or.inl ?_⟩
    · dsimp only [O]
      rw [Classical.choose_spec oreSpec]
      exact fun Q hBase _ => hBase W K hK
    · simpa only [Classical.choose_spec completeSpec] using hK
  have step : ∀ M N W (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
      x y z (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
      (O A ∧ P M A) → (O B ∧ P N B) →
      A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) →
      (∀ a b, K.Adj (e (.inl a)) (e (.inl b)) ↔ A.Adj a b ∧ s(a,b) ≠ s(x,y)) →
      (∀ a b, K.Adj (e (.inr a)) (e (.inr b)) ↔ B.Adj a b) →
      (∀ a b, K.Adj (e (.inl a)) (e (.inr b)) ↔
        B.Adj z b ∧ (a = x ∧ ↑b ∈ S ∨ a = y ∧ ↑b ∉ S)) →
      O K ∧ P W K := by
    intro M N W A B K x y z S e hA hB hxy hx hy hAA hBB hAB
    have oa := hA.1
    have ob := hB.1
    dsimp only [O] at oa ob
    rw [Classical.choose_spec oreSpec] at oa ob
    refine ⟨?_, Or.inr ⟨M, N, A, B, x, y, z, S, e, hA.1, hB.1, ?_⟩⟩
    · dsimp only [O]
      rw [Classical.choose_spec oreSpec]
      intro Q hBase hStep
      exact hStep M N W A B K x y z S e (oa Q hBase hStep) (ob Q hBase hStep)
        hxy hx hy hAA hBB hAB
    · rw [Classical.choose_spec splitSpec]
      exact ⟨hxy, hx, hy, hAA, hBB, hAB⟩
  rw [Classical.choose_spec oreSpec] at hG
  have result := (hG (fun W K => O K ∧ P W K) base step).2
  simpa only [P, O, Classical.choose_spec completeSpec] using result
