import OMAReductions.R_oeis_a374445_R1

-- Credit: @DTitovAI

open OMA.S_oeis_a374445 PrimorialWalk

theorem OMA.solution : OMA.R_oeis_a374445_R1.H2 := by
  classical
  intro S hS x hx hedge
  by_contra hmissing
  obtain ⟨N, hN⟩ := b_escape x
  obtain ⟨n, hn, hs⟩ := hS N
  have hunused : x ∉ terms n := by
    intro hm
    obtain ⟨j, _, hj⟩ := mem_terms.mp hm
    exact hmissing ⟨j, hj⟩
  have hadj := edge_symm hedge
  rw [← hs] at hadj
  have heligible := (edge_iff hx (b_pos n)).mp hadj
  have hle : (terms (n + 1)).headD 0 ≤ x :=
    (b_step n).2 ⟨hx, hunused, heligible.1, heligible.2⟩
  exact hle.not_gt (hN (n + 1) (hn.trans (Nat.le_succ n)))
