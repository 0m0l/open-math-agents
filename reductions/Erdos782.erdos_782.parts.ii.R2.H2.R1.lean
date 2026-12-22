import OMAReductions.R_Erdos782_erdos_782_parts_ii_R2

-- Reduction Erdos782.erdos_782.parts.ii.R2.H2.R1 of step Erdos782.erdos_782.parts.ii.R2.H2
-- Credit: @Alewawa

/-! A reduction using square classes and monochromatic Boolean subspaces. -/

namespace OMA.R_Erdos782_erdos_782_parts_ii_R2_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ,
    ∃ (a : ℚ) (b : Fin n → ℚ) (c : Fin k → ℚ),
      (∀ i, 0 < b i) ∧ (∀ j, c j ≠ 0) ∧
      ∀ s : Finset (Fin n), ∃ (j : Fin k) (q : ℚ),
        a + ∑ i ∈ s, b i = c j * q ^ 2

def H2 : Prop :=
  ∀ k d : ℕ, ∃ n : ℕ, ∀ color : Finset (Fin n) → Fin k,
    ∃ (base : Finset (Fin n)) (block : Fin d → Finset (Fin n)) (j : Fin k),
      (∀ i, (block i).Nonempty) ∧
      (∀ i, Disjoint base (block i)) ∧
      Pairwise (fun i l => Disjoint (block i) (block l)) ∧
      ∀ s : Finset (Fin d), color (base ∪ s.biUnion block) = j

theorem main : H1 → H2 → OMA.R_Erdos782_erdos_782_parts_ii_R2.H2 := by
  classical
  intro hcover hramsey d
  obtain ⟨k, hcover⟩ := hcover
  obtain ⟨n, hramsey⟩ := hramsey k d
  obtain ⟨a, b, c, hb, hc, hcover⟩ := hcover n
  let color (s : Finset (Fin n)) : Fin k := Classical.choose (hcover s)
  obtain ⟨base, block, j, hblock, hbase, hpair, hcolor⟩ := hramsey color
  let step (i : Fin d) : ℚ := ∑ t ∈ block i, b t
  refine ⟨(a + ∑ t ∈ base, b t) / c j, fun i => step i / c j, ?_, ?_⟩
  · intro i
    exact div_ne_zero (ne_of_gt (Finset.sum_pos (fun t _ => hb t) (hblock i))) (hc j)
  · intro s
    have hdisjoint : Disjoint base (s.biUnion block) :=
      (Finset.disjoint_biUnion_right base s block).2 (fun i _ => hbase i)
    have hsum : (∑ t ∈ base ∪ s.biUnion block, b t) =
        (∑ t ∈ base, b t) + ∑ i ∈ s, step i := by
      rw [Finset.sum_union hdisjoint, Finset.sum_biUnion]
      intro i _ l _ hil
      exact hpair hil
    obtain ⟨q, hq⟩ := Classical.choose_spec (hcover (base ∪ s.biUnion block))
    change a + (∑ t ∈ base ∪ s.biUnion block, b t) =
      c (color (base ∪ s.biUnion block)) * q ^ 2 at hq
    rw [hcolor s, hsum] at hq
    refine ⟨q, ?_⟩
    rw [← Finset.sum_div, ← add_div]
    apply (eq_div_iff (hc j)).2
    simpa [mul_comm, add_assoc] using hq.symm

end OMA.R_Erdos782_erdos_782_parts_ii_R2_H2_R1
