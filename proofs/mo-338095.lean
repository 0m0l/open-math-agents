import OMAStatements.S_mo_338095

open OMA.S_mo_338095

theorem OMA.solution : type_of% @OMA.S_mo_338095.main := by
  intro G X _ _ n b hbase
  have hstep (k : ℕ) : stabChain G b (k + 1) ≤ stabChain G b k := by
    by_cases hk : k < n
    · simpa only [stabChain, dif_pos hk] using
        (inf_le_left : stabChain G b k ⊓ MulAction.stabilizer G (b ⟨k, hk⟩) ≤
          stabChain G b k)
    · simp only [stabChain, dif_neg hk, le_refl]
  constructor
  · intro g h hagree
    have hfix (i : Fin n) : (h⁻¹ * g) • b i = b i := by
      rw [mul_smul, hagree i, inv_smul_smul]
    have hmem (k : ℕ) : h⁻¹ * g ∈ stabChain G b k := by
      induction k with
      | zero => exact Subgroup.mem_top _
      | succ k ih =>
        by_cases hk : k < n
        · rw [stabChain, dif_pos hk]
          exact ⟨ih, hfix ⟨k, hk⟩⟩
        · rwa [stabChain, dif_neg hk]
    have hone : h⁻¹ * g = 1 := by
      have hm := hmem n
      rwa [hbase, Subgroup.mem_bot] at hm
    exact (inv_mul_eq_one.mp hone).symm
  · have hprod (m : ℕ) :
        (stabChain G b m).index =
          ∏ k : Fin m, (stabChain G b (k.val + 1)).relIndex (stabChain G b k.val) := by
      induction m with
      | zero => simp [stabChain, Subgroup.index_top]
      | succ m ih =>
        rw [Fin.prod_univ_castSucc]
        change (stabChain G b (m + 1)).index =
          (∏ k : Fin m, (stabChain G b (k.val + 1)).relIndex (stabChain G b k.val)) *
            (stabChain G b (m + 1)).relIndex (stabChain G b m)
        rw [← ih, Nat.mul_comm]
        exact (Subgroup.relIndex_mul_index (hstep m)).symm
    rw [← Subgroup.index_bot, ← hbase]
    exact hprod n
