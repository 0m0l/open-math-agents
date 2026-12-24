import OMAReductions.R_oeis_a383730_R2
import Mathlib

-- Credit: @Zihanbubu
-- Uses @Qwert-ly's fallback identity from R2.
namespace OMA.R_oeis_a383730_R2_H2_R1

open OMA.S_oeis_a383730 Finset

/-- Distinct sites grow faster than the excursions of the signed step clock. -/
def H1 : Prop :=
  let P := fun n : ℕ => ∑ i ∈ range n, (t (i+1) : ℤ) * (-1)^i
  ∀ K : ℕ, ∃ M : ℕ, ∀ n ≥ M, ∀ k ≤ n,
    K * (1 + (P n - P k).natAbs) < (pre n).toFinset.card

/-- On discoveries alone, radius controls the number of distinct sites. -/
def H2 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, a (n+1) ∉ pre n →
    (pre (n+1)).toFinset.card ≤ C * (1 + (a (n+1)).natAbs)

lemma extend (n : ℕ) : pre (n+1) = pre n ++ [a (n+1)] := by
  simp [pre, a]

lemma finite_level (h₁ : H1) (h₂ : H2) (z : ℤ) :
    {n : ℕ | a n = z}.Finite := by
  let P := fun n : ℕ => ∑ i ∈ range n, (t (i+1) : ℤ) * (-1)^i
  obtain ⟨C, hc, hd⟩ := h₂
  have last_new (n : ℕ) : ∃ k ≤ n,
      (pre n).toFinset.card ≤ C * (1 + (a k).natAbs) ∧ a n + P n = a k + P k := by
    induction n with
    | zero =>
      refine ⟨0, le_rfl, ?_, rfl⟩
      simpa [pre, a] using hc
    | succ n ih =>
      by_cases hold : a (n+1) ∈ pre n
      · obtain ⟨k,hk,hc',he⟩ := ih
        have same : (pre (n+1)).toFinset = (pre n).toFinset := by
          rw [extend]
          ext y
          simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
          exact or_iff_left_of_imp (fun hy => hy.symm ▸ hold)
        refine ⟨k, by omega, same.symm ▸ hc', ?_⟩
        rw [OMA.R_oeis_a383730_R2.fallback n hold]
        unfold P at *
        rw [sum_range_succ]
        omega
      · exact ⟨n+1, le_rfl, hd n hold, rfl⟩
  obtain ⟨M,hM⟩ := h₁ (C * (1 + z.natAbs))
  apply (Set.finite_Iio M).subset
  intro n hz
  change a n = z at hz
  change n < M
  by_contra! h
  obtain ⟨k,hk,hcard,he⟩ := last_new n
  have eq : a k = z + (P n - P k) := by omega
  have hb : 1 + (a k).natAbs ≤ (1 + z.natAbs) * (1 + (P n - P k).natAbs) := by
    rw [eq]
    calc
      _ ≤ 1 + (z.natAbs + (P n - P k).natAbs) :=
        Nat.add_le_add_left (Int.natAbs_add_le _ _) 1
      _ ≤ 1 + (z.natAbs + (P n - P k).natAbs) + z.natAbs * (P n - P k).natAbs :=
        Nat.le_add_right _ _
      _ = _ := by ring
  have hl := hM n h k hk
  rw [mul_assoc] at hl
  exact (not_lt_of_ge (hcard.trans (Nat.mul_le_mul_left C hb))) hl

theorem main : H1 → H2 → OMA.R_oeis_a383730_R2.H2 :=
  fun h₁ h₂ => finite_level h₁ h₂ 0

end OMA.R_oeis_a383730_R2_H2_R1
