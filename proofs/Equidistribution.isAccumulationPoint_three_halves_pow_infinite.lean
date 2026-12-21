import FormalConjectures.Books.UniformDistributionOfSequences.Equidistribution

-- Problem: Equidistributed Sequences — isAccumulationPoint three halves pow infinite
-- Upstream: formal-conjectures FormalConjectures/Books/UniformDistributionOfSequences/Equidistribution.lean:104 (declaration Equidistribution.isAccumulationPoint_three_halves_pow_infinite)
-- Credit: @rorcores (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# `(3/2)^n` has infinitely many accumulation points modulo `1` (Vijayaraghavan)

Suppose the set `S` of accumulation points of `Q n = fract ((3/2)^n)` is finite, and let
`e n = infDist (Q n) S = |Q n - s n|` with `s n ∈ S`. By compactness of `[0, 1]` and injectivity
of `Q`, every infinite `A ⊆ ℕ` contains `n` with `e n` arbitrarily small. Hence
`{n | e (n + 1) ≤ e n}` is infinite (otherwise `e` is eventually strictly increasing, hence bounded
away from `0`), so by pigeonhole on `S × S` some pair `(p.1, p.2)` occurs infinitely often with
`e (n + 1) ≤ e n`. Picking `i` in this fiber with `Q i ∉ S` and `e i < 1 / 6`, then `j` with
`e j < e i / 5`, the integers `a = 2 * Q (i + 1) - 3 * Q i` and `b = 2 * Q (j + 1) - 3 * Q j`
differ by less than `1`, so `a = b`, yielding `3 * e i ≤ 2 * e (i + 1) + 2 * e (j + 1) + 3 * e j < 3 * e i`.
-/

open Set Metric Equidistribution Int

theorem OMA.solution :
    type_of% @Equidistribution.isAccumulationPoint_three_halves_pow_infinite := by
  let c : ℝ := 3 / 2
  let Q n := fract (c ^ n)
  let S := {x | IsAccumulationPoint x Q}
  let e n := infDist (Q n) S
  intro hS
  have hQ := fract_three_halves_pow_injective
  have hne := isAccumulationPoint_three_halves_pow_exists
  choose s hs hd using fun n => hS.isCompact.exists_infDist_eq_dist hne (Q n)
  have hd n : |Q n - s n| = e n := by rw [← Real.dist_eq, ← hd]
  have he {A : Set ℕ} (hA : A.Infinite) ε (hε : 0 < ε) : ∃ n ∈ A, e n < ε := by
    obtain ⟨x, -, hx⟩ := (hA.image hQ.injOn).exists_accPt_of_subset_isCompact isCompact_Icc
      (image_subset_iff.2 fun _ _ => ⟨fract_nonneg _, (fract_lt_one _).le⟩)
    have hx' := mem_closure_iff_clusterPt.2 (accPt_principal_iff_clusterPt.1 hx)
    obtain ⟨_, ⟨⟨n, hn, rfl⟩, -⟩, _⟩ := mem_closure_iff.1 hx' ε hε
    exact ⟨n, hn, (infDist_le_dist_of_mem (s := S)
      (closure_mono (by gcongr; apply image_subset_range) hx')).trans_lt (by rwa [dist_comm])⟩
  obtain ⟨_, -, hF⟩ : ∃ p ∈ S ×ˢ S, {n | e (n + 1) ≤ e n ∧ s n = p.1 ∧ s (n + 1) = p.2}.Infinite := by
    by_contra! h
    obtain ⟨N, hN⟩ := (((hS.prod hS).biUnion h).subset fun n hn =>
      mem_iUnion₂.2 ⟨(s n, s (n + 1)), ⟨hs n, hs (n + 1)⟩, hn, rfl, rfl⟩).bddAbove
    obtain ⟨_, hk, h⟩ := he (Ici_infinite (N + 2)) (e (N + 2))
      (infDist_nonneg.trans_lt (not_le.1 (mt (@hN (N + 1)) (by omega))))
    exact h.not_ge (Nat.le_induction le_rfl
      (fun m _ h => h.trans (not_le.1 (mt (@hN m) (by omega))).le) _ hk)
  obtain ⟨i, ⟨⟨_, _, _⟩, hiS⟩, _⟩ :=
    he (hF.sdiff (hS.preimage hQ.injOn)) (1 / 6) (by norm_num)
  obtain ⟨j, ⟨_, _, _⟩, _⟩ :=
    he hF (e i / 5) (by linarith [(hS.isClosed.notMem_iff_infDist_pos hne).1 hiS])
  have t n : ∃ m : ℤ, 2 * Q (n + 1) - 3 * Q n = m :=
    ⟨3 * ⌊c ^ n⌋ - 2 * ⌊c ^ (n + 1)⌋, by
      simp only [Q, c, fract, pow_succ]; push_cast; ring⟩
  obtain ⟨a, _⟩ := t i; obtain ⟨b, _⟩ := t j
  have f n := abs_le.1 (hd n).le
  have := f (i + 1); have := f j; have := f (j + 1)
  cases eq_or_eq_neg_of_abs_eq (hd i) <;> {
    obtain rfl : a = b := by
      suffices a < b + 1 ∧ b < a + 1 by omega
      constructor <;> rify <;> linarith
    linarith }
