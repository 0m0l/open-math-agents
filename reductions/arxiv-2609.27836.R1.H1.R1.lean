import OMAReductions.R_arxiv_2609_27836_R1

-- Reduction arxiv-2609.27836.R1.H1.R1 of step arxiv-2609.27836.R1.H1.
-- Credit: @mjkang-estrella
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step asks, for every number of states m ≥ 2, for a greatest lower bound c of the normalized
-- ratios with 1/(1080 m) ≤ c ≤ upperBound (m - 2). The two inequalities have unrelated proofs in
-- Xiang and Zhang, arXiv:2609.27836v3. Theorem 8.1 shows that every ratio is at least 1/(1080 m)
-- (return words, Palm inversion, a stopped Hardy inequality). Theorem 1.4 builds nested rare-state
-- kernels whose ratios come arbitrarily close to upperBound (m - 2) from above. H1 is the first
-- claim and H2 the second. Given both, the ratio set is nonempty and bounded below, so its infimum
-- is the greatest lower bound and satisfies both inequalities.

namespace OMA.R_arxiv_2609_27836_R1_H1_R1

open OMA.S_arxiv_2609_27836

/-- Uniform lower bound (Theorem 8.1 of arXiv:2609.27836v3): every normalized ratio of a reversible
kernel on `m ≥ 2` states is at least `1 / (1080 m)`. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ a ∈ normalizedRatios m, 1 / (1080 * (m : ℝ)) ≤ a

/-- Upper witnesses (Theorem 1.4 of arXiv:2609.27836v3): for `m ≥ 2` states and every tolerance
`ε > 0` some normalized ratio is below `upperBound (m - 2) + ε`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε → ∃ a ∈ normalizedRatios m, a < upperBound (m - 2) + ε

theorem main : H1 → H2 → OMA.R_arxiv_2609_27836_R1.H1 := by
  intro h1 h2 m hm
  have hne : (normalizedRatios m).Nonempty := by
    obtain ⟨a, ha, -⟩ := h2 m hm 1 one_pos
    exact ⟨a, ha⟩
  have hbdd : BddBelow (normalizedRatios m) :=
    ⟨1 / (1080 * (m : ℝ)), fun a ha => h1 m hm a ha⟩
  refine ⟨sInf (normalizedRatios m), isGLB_csInf hne hbdd,
    le_csInf hne (fun a ha => h1 m hm a ha), ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨a, ha, hlt⟩ := h2 m hm ε hε
  exact lt_of_le_of_lt (csInf_le hbdd ha) hlt

end OMA.R_arxiv_2609_27836_R1_H1_R1
