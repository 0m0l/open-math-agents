import FormalConjectures.Wikipedia.PrimeTriplets

-- Reduction PrimeTriplets.prime_triplets.R1 of the Prime Triplet Conjecture
-- Credit: @green-notes
-- Decomposes the infinitude of prime triplets (p, p + 2, p + 6) via the triple von Mangoldt correlation sum into the Hardy-Littlewood 3-tuple lower bound (H1) and negligibility of prime-power contributions (H2).

namespace OMA.R_PrimeTriplets_prime_triplets_R1

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    c * (N : ℝ) ≤ ∑ n ∈ Finset.range N,
      ArithmeticFunction.vonMangoldt n *
      ArithmeticFunction.vonMangoldt (n + 2) *
      ArithmeticFunction.vonMangoldt (n + 6)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop,
    ∑ n ∈ (Finset.range N).filter (fun n : ℕ => ¬ (Nat.Prime n ∧ Nat.Prime (n + 2) ∧ Nat.Prime (n + 6))),
      ArithmeticFunction.vonMangoldt n *
      ArithmeticFunction.vonMangoldt (n + 2) *
      ArithmeticFunction.vonMangoldt (n + 6) ≤ ε * (N : ℝ)

theorem main : H1 → H2 → type_of% @PrimeTriplets.prime_triplets := by
  intro h1 h2
  have hsub_trip :
      {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2) ∧ Nat.Prime (p + 6)} ⊆
      {p : ℕ | Prime p ∧ (Prime (p + 2) ∨ Prime (p + 4)) ∧ Prime (p + 6)} := by
    rintro p ⟨hp, hp2, hp6⟩
    exact ⟨Nat.prime_iff.mp hp, Or.inl (Nat.prime_iff.mp hp2), Nat.prime_iff.mp hp6⟩
  refine Set.Infinite.mono hsub_trip ?_
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  let M₀ : ℕ := M + 1
  let f : ℕ → ℝ := fun n =>
    ArithmeticFunction.vonMangoldt n *
    ArithmeticFunction.vonMangoldt (n + 2) *
    ArithmeticFunction.vonMangoldt (n + 6)
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n =>
    mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
      ArithmeticFunction.vonMangoldt_nonneg
  obtain ⟨c, hc, h1'⟩ := h1
  have hc2 : 0 < c / 2 := half_pos hc
  have h2' := h2 (c / 2) hc2
  let B : ℝ := ∑ n ∈ Finset.range M₀, f n
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (B / (c / 2))
  have hBN₀ : B < (c / 2) * (N₀ : ℝ) := by
    have := (div_lt_iff₀ hc2).mp hN₀
    linarith
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      c * (N : ℝ) ≤ ∑ n ∈ Finset.range N, f n ∧
      ∑ n ∈ (Finset.range N).filter (fun n : ℕ => ¬ (Nat.Prime n ∧ Nat.Prime (n + 2) ∧ Nat.Prime (n + 6))), f n ≤
        (c / 2) * (N : ℝ) ∧
      N₀ ≤ N := by
    filter_upwards [h1', h2', Filter.eventually_ge_atTop N₀] with N hN1 hN2 hN3
    exact ⟨hN1, hN2, hN3⟩
  obtain ⟨N, hN1, hN2, hN3⟩ := hev.exists
  have hsplit : ∑ n ∈ Finset.range N, f n =
      ∑ n ∈ (Finset.range N).filter (fun n : ℕ => Nat.Prime n ∧ Nat.Prime (n + 2) ∧ Nat.Prime (n + 6)), f n +
      ∑ n ∈ (Finset.range N).filter (fun n : ℕ => ¬ (Nat.Prime n ∧ Nat.Prime (n + 2) ∧ Nat.Prime (n + 6))), f n :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range N)
      (fun n : ℕ => Nat.Prime n ∧ Nat.Prime (n + 2) ∧ Nat.Prime (n + 6)) f).symm
  have hsub : (Finset.range N).filter (fun n : ℕ => Nat.Prime n ∧ Nat.Prime (n + 2) ∧ Nat.Prime (n + 6)) ⊆
      Finset.range M₀ := by
    intro n hn
    have hnp : Nat.Prime n ∧ Nat.Prime (n + 2) ∧ Nat.Prime (n + 6) := (Finset.mem_filter.mp hn).2
    have hle : n ≤ M := hM hnp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  have hprime_le :
      ∑ n ∈ (Finset.range N).filter (fun n : ℕ => Nat.Prime n ∧ Nat.Prime (n + 2) ∧ Nat.Prime (n + 6)), f n ≤ B :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf_nonneg i)
  have hN0_le : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3
  have hB_lt : B < (c / 2) * (N : ℝ) := lt_of_lt_of_le hBN₀ (by nlinarith)
  linarith

end OMA.R_PrimeTriplets_prime_triplets_R1
