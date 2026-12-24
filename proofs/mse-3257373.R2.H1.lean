import OMAReductions.R_mse_3257373_R2

/- Reduction credit: @bigdegenenergy. -/

open OMA.S_mse_3257373

private def bTable (k : ℕ) : ℚ :=
  ([1, 1/2, 1/6, 0, -1/30, 0, 1/42, 0, -1/30, 0, 5/66, 0,
    -691/2730, 0, 7/6, 0, -3617/510, 0, 43867/798, 0, -174611/330,
    0, 854513/138, 0, -236364091/2730] : List ℚ).getD k 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem bTable_rec : ∀ i : Fin 25,
    bTable i.val = 1 - ∑ k : Fin i.val,
      (i.val.choose k.val : ℚ) / (i.val - k.val + 1) * bTable k.val := by
  decide +kernel

private theorem bTable_correct (i : ℕ) (hi : i < 25) : bernoulli' i = bTable i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [bernoulli'_def', bTable_rec ⟨i, hi⟩]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [ih k.val k.isLt (lt_trans k.isLt hi)]

private theorem floor_eq_rat (n : ℕ) :
    floorZetaNeg n = ⌊-bernoulli' (n + 1) / ((n : ℚ) + 1)⌋ := by
  have h : riemannZeta (-(n : ℂ)) = ((-bernoulli' (n + 1) / ((n : ℚ) + 1) : ℚ) : ℂ) := by
    rw [riemannZeta_neg_nat_eq_bernoulli']
    push_cast
    rfl
  rw [floorZetaNeg, h, Complex.ratCast_re, Rat.floor_cast]

private theorem prime_toNat (z : ℤ) : (∃ p : ℕ, p.Prime ∧ z = (p : ℤ)) ↔ z.toNat.Prime := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro hp
    have := hp.two_le
    exact ⟨z.toNat, hp, by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem small_floors : ∀ i : Fin 24,
    (⌊-bTable (i.val + 1) / ((i.val : ℚ) + 1)⌋ : ℤ).toNat.Prime ↔ i.val = 23 := by
  decide +kernel

theorem OMA.solution : OMA.R_mse_3257373_R2.H1 := by
  intro n hn h
  rcases h with he | hs
  · obtain ⟨k, hk⟩ := he
    have hnk : n = 2 * ((k - 1) + 1) := by omega
    have hz : floorZetaNeg n = 0 := by
      rw [floorZetaNeg, hnk]
      push_cast
      rw [← neg_mul, riemannZeta_neg_two_mul_nat_add_one]
      simp
    have hn23 : n ≠ 23 := by omega
    rw [hz, prime_toNat]
    simp [hn23, Nat.not_prime_zero]
  · rw [prime_toNat, floor_eq_rat, bTable_correct (n + 1) (by omega)]
    exact small_floors ⟨n, by omega⟩
