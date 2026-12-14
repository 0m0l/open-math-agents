import OMAStatements.S_mo_143922

open Function Polynomial OMA.S_mo_143922

theorem OMA.solution : type_of% @OMA.S_mo_143922.main := by
  intro p _ k _ _ _ V _ _ _ φ hinj hφ n hn
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hd : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp
  have hx : ∃ x : k, x ^ (p ^ n) ≠ x := by
    by_contra! h
    have hz : (X ^ (p ^ n) - X : k[X]) = 0 := by
      apply eq_zero_of_infinite_isRoot
      convert Set.infinite_univ (α := k) using 1
      ext x
      simp [IsRoot, h]
    exact FiniteField.X_pow_card_sub_X_ne_zero k hd hz
  refine ⟨?_, ?_⟩
  · intro L _ _ σ
    obtain ⟨x, hx⟩ := hx
    refine ⟨x, ?_⟩
    rw [σ.commutes]
    intro he
    exact hx (((algebraMap k L).injective he).symm)
  obtain ⟨x, hx⟩ := hx
  let w := WittVector.teichmuller p x
  let W := WittVector p k
  let K := FractionRing W
  let f : W → W := WittVector.frobenius
  have hw (j : ℕ) : ((f^[j]) w).coeff 0 = x ^ (p ^ j) := by
    induction j with
    | zero => simp [w, WittVector.teichmuller_coeff_zero]
    | succ j ih =>
      rw [iterate_succ_apply', show f ((f^[j]) w) = WittVector.frobenius ((f^[j]) w) from rfl,
        WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]
  have hww : f^[n] w ≠ w := by
    intro he
    apply hx
    rw [← hw, he]
    exact WittVector.teichmuller_coeff_zero p x
  have hs (j : ℕ) (v : V) :
      φ^[j] (algebraMap W K w • v) = algebraMap W K (f^[j] w) • φ^[j] v := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', ih, hφ, iterate_succ_apply', iterate_succ_apply']
  obtain ⟨y, hy⟩ := exists_ne (0 : V)
  obtain ⟨v, hv⟩ : ∃ v, φ^[n] v ≠ 0 := by
    by_contra! he
    exact hy ((hinj.iterate n) ((he y).trans (he 0).symm))
  refine ⟨algebraMap W K w, v, ?_⟩
  rw [hs]
  intro he
  exact hww (IsFractionRing.injective W K (smul_left_injective K hv he))
