import OMAStatements.S_oeis_a056888

-- Credit: @TheBeems
-- Support criterion motivated by Senge-Straus, OEIS A056888 and desk #513949.
-- Desk #866676 located the last observed table hit at k = 229.
namespace OMA.R_oeis_a056888_R1

open OMA.S_oeis_a056888

private theorem support_le_sum (l : List ℕ) :
    (l.filter (fun x => x != 0)).length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = 0
    · simpa [h] using ih
    · simp [List.filter_cons, h]
      omega

-- Qualitative sparsity theorem for the two multiplicatively independent bases.
def H1 : Prop :=
  ∀ c : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    c < ((Nat.digits 10 (9 ^ k)).filter (fun x => x != 0)).length

-- An explicit support threshold for the published range.
def H2 : Prop :=
  ∀ k : ℕ, 1200 ≤ k →
    891 < ((Nat.digits 10 (9 ^ k)).filter (fun x => x != 0)).length

-- Bounded histogram including the exponent zero.
def H3 : Prop :=
  ∀ i : ℕ, i < data.length →
    ((Finset.range 1200).filter (fun k => (Nat.digits 10 (9 ^ k)).sum = 9 * (i + 1))).card =
      data.getD i 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a056888.main := by
  intro h1 h2 h3
  constructor
  · intro n _
    obtain ⟨K, hK⟩ := h1 (9 * n)
    apply (Set.finite_Iio K).subset
    intro k hk
    change (Nat.digits 10 (9 ^ k)).sum = 9 * n at hk
    change k < K
    by_contra! h
    exact (ne_of_lt ((hK k h).trans_le (support_le_sum _))) hk.symm
  · intro i hi
    have hlen : data.length = 99 := by decide
    have cut : ∀ k ∈ S (i + 1), k < 1200 := by
      intro k hk
      change (Nat.digits 10 (9 ^ k)).sum = 9 * (i + 1) at hk
      by_contra! h
      have ht := (h2 k h).trans_le (support_le_sum _)
      omega
    have he : S (i + 1) = (↑((Finset.range 1200).filter
        (fun k => (Nat.digits 10 (9 ^ k)).sum = 9 * (i + 1))) : Set ℕ) := by
      ext k
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun hk => ⟨cut k hk, hk⟩, fun hk => hk.2⟩
    rw [a, he, Set.ncard_coe_finset]
    exact h3 i hi

end OMA.R_oeis_a056888_R1
