import OMAStatements.S_arxiv_2508_10470
import Mathlib

open Set OMA.S_arxiv_2508_10470
open scoped ENNReal

lemma OMA.chain250810470 {X : Type*} [MetricSpace X] (p : ℝ → X) (t : ℕ → ℝ) (ht : Monotone t) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, eVariationOn p (Icc (t i) (t (i + 1))) ≤
      eVariationOn p (Icc (t 0) (t n)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc (∑ i ∈ Finset.range n, eVariationOn p (Icc (t i) (t (i + 1)))) +
          eVariationOn p (Icc (t n) (t (n + 1)))
        ≤ eVariationOn p (Icc (t 0) (t n)) + eVariationOn p (Icc (t n) (t (n + 1))) :=
          add_le_add ih le_rfl
      _ ≤ eVariationOn p (Icc (t 0) (t n) ∪ Icc (t n) (t (n + 1))) :=
          eVariationOn.add_le_union p (fun x hx y hy => hx.2.trans hy.1)
      _ ≤ eVariationOn p (Icc (t 0) (t (n + 1))) := by
          apply eVariationOn.mono
          rintro z (hz | hz)
          · exact ⟨hz.1, hz.2.trans (ht (Nat.le_succ n))⟩
          · exact ⟨(ht (Nat.zero_le n)).trans hz.1, hz.2⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_10470.main := by
  intro X _ U p a b hc hm
  apply le_antisymm
  · apply iSup_le
    rintro ⟨n, t, ht, hts⟩
    calc ∑ i ∈ Finset.range n, internalDist U (p (t i)) (p (t (i + 1)))
        ≤ ∑ i ∈ Finset.range n, eVariationOn p (Icc (t i) (t (i + 1))) := by
          apply Finset.sum_le_sum
          intro i _
          have hsub : Icc (t i) (t (i + 1)) ⊆ Icc a b := Icc_subset_Icc (hts i).1 (hts (i + 1)).2
          unfold internalDist
          exact iInf_le_of_le (t i) (iInf_le_of_le (t (i + 1)) (iInf_le_of_le p
            (iInf_le_of_le ⟨ht (Nat.le_succ i), hc.mono hsub, hm.mono_left hsub, rfl, rfl⟩ le_rfl)))
      _ ≤ eVariationOn p (Icc (t 0) (t n)) := OMA.chain250810470 p t ht n
      _ ≤ eVariationOn p (Icc a b) := eVariationOn.mono p (Icc_subset_Icc (hts 0).1 (hts n).2)
  · apply iSup_le
    rintro ⟨n, t, ht, hts⟩
    calc ∑ i ∈ Finset.range n, edist (p (t (i + 1))) (p (t i))
        ≤ ∑ i ∈ Finset.range n, internalDist U (p (t i)) (p (t (i + 1))) := by
          apply Finset.sum_le_sum
          intro i _
          unfold internalDist
          refine le_iInf fun a' => le_iInf fun b' => le_iInf fun p' => le_iInf fun h => ?_
          obtain ⟨hab, -, -, hpa, hpb⟩ := h
          rw [← hpa, ← hpb]
          exact eVariationOn.edist_le p' ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
      _ ≤ internalLength U p (Icc a b) := by
          unfold internalLength
          exact le_iSup_of_le (⟨n, t, ht, hts⟩ : ℕ × {t : ℕ → ℝ // Monotone t ∧ ∀ i, t i ∈ Icc a b})
            le_rfl
