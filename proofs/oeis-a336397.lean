import OMAStatements.S_oeis_a336397
/-! Certifies the three factorizations by decide, then computes the conjugates and checks the Ore divisibility. -/
open OMA.S_oeis_a336397

theorem C {n : ℕ} {l : List ℕ} (h : l.prod = n) (q : l.all (fun p => decide p.Prime) = true)
    (s : l.Pairwise (· ≤ ·)) : n.primeFactorsList = l :=
  (Nat.primeFactorsList_unique h fun p hp => of_decide_eq_true (List.all_eq_true.mp q p hp)).symm.eq_of_sortedLE
    (Nat.primeFactorsList_sorted n) s.sortedLE

theorem F : (439151400324000 : ℕ).primeFactorsList =
    [2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 7, 7, 13, 13, 19, 31, 41, 61] :=
  C (by decide) (by decide) (by decide)

theorem G : (889013810412000 : ℕ).primeFactorsList =
    [2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 7, 7, 13, 13, 19, 31, 61, 83] :=
  C (by decide) (by decide) (by decide)

theorem H : (106713790278732000 : ℕ).primeFactorsList =
    [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7, 13, 13, 19, 31, 41, 61] :=
  C (by decide) (by decide) (by decide)

theorem P {r p : ℕ} (hp : p.Prime) (hr : Nat.count Nat.Prime p = r - 1) : primeAt r = p := by
  rw [primeAt, ← hr, Nat.nth_count hp]

theorem S {n : ℕ} (hn : n ≠ 0) {l : List ℕ} (h : n.primeFactorsList = l) (k : ℕ) :
    ArithmeticFunction.sigma k n =
      ∏ p ∈ l.toFinset, ∑ i ∈ Finset.range (l.count p + 1), p ^ (i * k) := by
  simp only [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,
    ← Nat.toFinset_factors, ← Nat.primeFactorsList_count_eq, h]

theorem X : IsOre 439151400324000 :=
  ⟨by decide, 2050, by rw [S (by decide) F 0, S (by decide) F 1]; decide⟩

theorem Y : IsOre 889013810412000 :=
  ⟨by decide, 2075, by rw [S (by decide) G 0, S (by decide) G 1]; decide⟩

theorem Z : IsOre 106713790278732000 :=
  ⟨by decide, 5265, by rw [S (by decide) H 0, S (by decide) H 1]; decide⟩

set_option maxRecDepth 2048 in
theorem OMA.solution : type_of% @OMA.S_oeis_a336397.main := by
  have a : primeAt 1 = 2 := P (by decide) (by decide)
  have b : primeAt 2 = 3 := P (by decide) (by decide)
  have c : primeAt 3 = 5 := P (by decide) (by decide)
  have d : primeAt 4 = 7 := P (by decide) (by decide)
  have e : primeAt 6 = 13 := P (by decide) (by decide)
  have f : primeAt 8 = 19 := P (by decide) (by decide)
  have g : primeAt 11 = 31 := P (by decide) (by decide)
  have h : primeAt 13 = 41 := P (by decide) (by decide)
  have i : primeAt 18 = 61 := P (by decide) (by decide)
  have j : primeAt 23 = 83 := P (by decide) (by decide)
  have u : conjugate 439151400324000 = 439151400324000 := by
    rw [conjugate, primeRanks, F]
    show ([18, 13, 11, 8, 6, 6, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1].map primeAt).prod = _
    simp only [List.map, a, b, c, d, e, f, g, h, i]
    decide
  have v : conjugate 889013810412000 = 106713790278732000 := by
    rw [conjugate, primeRanks, G]
    show ([18, 13, 11, 8, 6, 6, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1].map
      primeAt).prod = _
    simp only [List.map, a, b, c, d, e, f, g, h, i]
    decide
  have w : conjugate 106713790278732000 = 889013810412000 := by
    rw [conjugate, primeRanks, H]
    show ([23, 18, 11, 8, 6, 6, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1].map primeAt).prod = _
    simp only [List.map, a, b, c, d, e, f, g, i, j]
    decide
  exact ⟨⟨X, u.symm ▸ X⟩, ⟨Y, v.symm ▸ Z⟩, Z, w.symm ▸ Y⟩
