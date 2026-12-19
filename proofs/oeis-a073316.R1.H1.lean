import OMAReductions.R_oeis_a073316_R1

/-!
# Step `oeis-a073316.R1.H1`

Finite kernel verification for all `2 ≤ n ≤ 25` and `1 ≤ j < n`, where `d < 2 * n ≤ 50` and both
`2 * j + d` and `2 * n + d` are `< 100`.
-/

namespace A073316R1H1Proof

set_option maxRecDepth 65536 in
private lemma check_25 :
    ∀ n : Fin 26, 2 ≤ n.val → ∀ j : Fin 26, 1 ≤ j.val → j.val < n.val →
      ∃ d : Fin 50,
        0 < d.val ∧ d.val < 2 * n.val ∧ (2 * j.val + d.val).Prime ∧ (2 * n.val + d.val).Prime := by
  decide

end A073316R1H1Proof

theorem OMA.solution : OMA.R_oeis_a073316_R1.H1 := by
  intro n hn hn2 j hj1 hjn
  obtain ⟨d, hd0, hdlt, hp1, hp2⟩ :=
    A073316R1H1Proof.check_25 ⟨n, Nat.lt_succ_of_le hn⟩ hn2 ⟨j, by omega⟩ hj1 hjn
  exact ⟨d.val, hd0, hdlt, hp1, hp2⟩
