import OMAStatements.S_oeis_a260554

-- Reduction oeis-a260554.R1 of A260554: Primes p such that p = q^2 + 4*r^2 where q and r are also primes.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the Green-Sawhney theorem (arXiv:2410.04189) in von Mangoldt weighted form.
-- H2 is the elementary fact that proper prime powers contribute o(N^2) to the weighted sum.

namespace OMA.R_oeis_a260554_R1

open ArithmeticFunction in
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    c * (N : ℝ) ^ 2 ≤ ∑ x ∈ Finset.range (N + 1), ∑ y ∈ Finset.range (N + 1),
      vonMangoldt x * vonMangoldt y * vonMangoldt (x ^ 2 + 4 * y ^ 2)

open ArithmeticFunction in
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∑ x ∈ Finset.range (N + 1), ∑ y ∈ Finset.range (N + 1),
      (if x.Prime ∧ y.Prime ∧ (x ^ 2 + 4 * y ^ 2).Prime then 0
        else vonMangoldt x * vonMangoldt y * vonMangoldt (x ^ 2 + 4 * y ^ 2)) ≤ ε * (N : ℝ) ^ 2

open ArithmeticFunction in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260554.main := by
  intro h1 h2
  obtain ⟨c, hc, N1, h1⟩ := h1
  obtain ⟨N2, h2⟩ := h2 (c / 2) (by positivity)
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨M, hM⟩
  replace hM : ∀ p ∈ {p : ℕ | p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = q ^ 2 + 4 * r ^ 2},
      p ≤ M := fun p hp => hM hp
  -- the prime-triple part is bounded
  have hT : ∀ N : ℕ, ∑ x ∈ Finset.range (N + 1), ∑ y ∈ Finset.range (N + 1),
      (if x.Prime ∧ y.Prime ∧ (x ^ 2 + 4 * y ^ 2).Prime then
        vonMangoldt x * vonMangoldt y * vonMangoldt (x ^ 2 + 4 * y ^ 2) else 0)
      ≤ ((M : ℝ) + 1) ^ 2 * (M : ℝ) ^ 3 := by
    intro N
    have hterm : ∀ x y : ℕ, (if x.Prime ∧ y.Prime ∧ (x ^ 2 + 4 * y ^ 2).Prime then
        vonMangoldt x * vonMangoldt y * vonMangoldt (x ^ 2 + 4 * y ^ 2) else 0)
        ≤ (if x ≤ M then (1 : ℝ) else 0) * ((if y ≤ M then (1 : ℝ) else 0) * (M : ℝ) ^ 3) := by
      intro x y
      split_ifs with h hx hy hy
      · obtain ⟨px, py, pp⟩ := h
        have hp : x ^ 2 + 4 * y ^ 2 ≤ M := hM _ ⟨pp, x, y, px, py, rfl⟩
        have e1 : vonMangoldt x ≤ (M : ℝ) := by
          rw [vonMangoldt_apply_prime px]
          exact (Real.log_le_self (Nat.cast_nonneg x)).trans (by exact_mod_cast hx)
        have e2 : vonMangoldt y ≤ (M : ℝ) := by
          rw [vonMangoldt_apply_prime py]
          exact (Real.log_le_self (Nat.cast_nonneg y)).trans (by exact_mod_cast hy)
        have e3 : vonMangoldt (x ^ 2 + 4 * y ^ 2) ≤ (M : ℝ) := by
          rw [vonMangoldt_apply_prime pp]
          exact (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast hp)
        have n1 : (0 : ℝ) ≤ vonMangoldt x := vonMangoldt_nonneg
        have n2 : (0 : ℝ) ≤ vonMangoldt y := vonMangoldt_nonneg
        have n3 : (0 : ℝ) ≤ vonMangoldt (x ^ 2 + 4 * y ^ 2) := vonMangoldt_nonneg
        have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        calc vonMangoldt x * vonMangoldt y * vonMangoldt (x ^ 2 + 4 * y ^ 2)
            ≤ (M : ℝ) * M * M := by gcongr
          _ = 1 * (1 * (M : ℝ) ^ 3) := by ring
      · exfalso
        obtain ⟨px, py, pp⟩ := h
        have hp : x ^ 2 + 4 * y ^ 2 ≤ M := hM _ ⟨pp, x, y, px, py, rfl⟩
        nlinarith [py.pos]
      · exfalso
        obtain ⟨px, py, pp⟩ := h
        have hp : x ^ 2 + 4 * y ^ 2 ≤ M := hM _ ⟨pp, x, y, px, py, rfl⟩
        nlinarith [px.pos]
      · exfalso
        obtain ⟨px, py, pp⟩ := h
        have hp : x ^ 2 + 4 * y ^ 2 ≤ M := hM _ ⟨pp, x, y, px, py, rfl⟩
        nlinarith [px.pos]
      all_goals positivity
    have hcount : ∑ x ∈ Finset.range (N + 1), (if x ≤ M then (1 : ℝ) else 0) ≤ (M : ℝ) + 1 := by
      rw [Finset.sum_boole]
      have : (Finset.filter (fun x => x ≤ M) (Finset.range (N + 1))).card ≤ M + 1 := by
        calc _ ≤ (Finset.range (M + 1)).card := by
              apply Finset.card_le_card
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
              omega
          _ = M + 1 := Finset.card_range _
      exact_mod_cast this
    have hcount0 : (0 : ℝ) ≤ ∑ x ∈ Finset.range (N + 1), (if x ≤ M then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun x _ => by split_ifs <;> norm_num)
    calc _ ≤ ∑ x ∈ Finset.range (N + 1), ∑ y ∈ Finset.range (N + 1),
            (if x ≤ M then (1 : ℝ) else 0) * ((if y ≤ M then (1 : ℝ) else 0) * (M : ℝ) ^ 3) :=
          Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hterm x y))
      _ = (∑ x ∈ Finset.range (N + 1), (if x ≤ M then (1 : ℝ) else 0)) *
            ((∑ y ∈ Finset.range (N + 1), (if y ≤ M then (1 : ℝ) else 0)) * (M : ℝ) ^ 3) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← Finset.mul_sum, Finset.sum_mul]
      _ ≤ ((M : ℝ) + 1) * (((M : ℝ) + 1) * (M : ℝ) ^ 3) := by
          have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
          gcongr
      _ = _ := by ring
  -- pick N large
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (((M : ℝ) + 1) ^ 2 * (M : ℝ) ^ 3) / c)
  set N := max (max N1 N2) (max K 1) with hN
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN2 : N2 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hNK : (K : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
  have hNone : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
  have a1 := h1 N hN1
  have a2 := h2 N hN2
  have a3 := hT N
  have hsplit : ∑ x ∈ Finset.range (N + 1), ∑ y ∈ Finset.range (N + 1),
      vonMangoldt x * vonMangoldt y * vonMangoldt (x ^ 2 + 4 * y ^ 2)
      = (∑ x ∈ Finset.range (N + 1), ∑ y ∈ Finset.range (N + 1),
        (if x.Prime ∧ y.Prime ∧ (x ^ 2 + 4 * y ^ 2).Prime then
          vonMangoldt x * vonMangoldt y * vonMangoldt (x ^ 2 + 4 * y ^ 2) else 0))
      + ∑ x ∈ Finset.range (N + 1), ∑ y ∈ Finset.range (N + 1),
        (if x.Prime ∧ y.Prime ∧ (x ^ 2 + 4 * y ^ 2).Prime then 0
          else vonMangoldt x * vonMangoldt y * vonMangoldt (x ^ 2 + 4 * y ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> simp
  rw [hsplit] at a1
  have hKc : 2 * (((M : ℝ) + 1) ^ 2 * (M : ℝ) ^ 3) < c * N := by
    have := lt_of_lt_of_le hK hNK
    rw [div_lt_iff₀ hc] at this
    linarith
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hNN hc.le]

end OMA.R_oeis_a260554_R1
