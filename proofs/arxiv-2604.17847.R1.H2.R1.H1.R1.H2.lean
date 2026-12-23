import OMAReductions.R_arxiv_2604_17847_R1_H2_R1_H1_R1

-- Step arxiv-2604.17847.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction arxiv-2604.17847.R1.H2.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ {q : ℕ}, q.Prime → 5 < q →     (pisano (q^2) = pisano q ↔       q^2 ∣ Nat.fib (if q%5 = 1 ∨ q%5 = 4 then q-1 else q+1))

theorem OMA.solution : OMA.R_arxiv_2604_17847_R1_H2_R1_H1_R1.H2 :=
  fun hq hl => OMA.R_arxiv_2604_17847_R1_H2_R1.stable_selected_iff hq hl
