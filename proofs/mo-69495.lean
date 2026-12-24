import OMAStatements.S_mo_69495

private lemma vecMulVec_quad {p : ℕ} (v x : Fin p → ℝ) :
    star x ⬝ᵥ Matrix.mulVec (Matrix.vecMulVec v v) x = (v ⬝ᵥ x) ^ 2 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
  trans (∑ j : Fin p, x j * v j) * (∑ k : Fin p, v k * x k)
  · simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  · congr 1
    refine Finset.sum_congr rfl fun j _ => mul_comm (x j) (v j)

private lemma sum_vecMulVec_isHermitian {p ν : ℕ} (u : Fin ν → Fin p → ℝ) :
    (∑ i : Fin ν, Matrix.vecMulVec (u i) (u i)).IsHermitian := by
  ext a b
  simp [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_69495.main := by
  intro p ν
  refine ⟨?_, ?_, ?_⟩
  · intro u
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨sum_vecMulVec_isHermitian u, fun x => ?_⟩
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [vecMulVec_quad]
    exact sq_nonneg _
  · intro hlt u hpd
    let L : (Fin p → ℝ) →ₗ[ℝ] (Fin ν → ℝ) :=
      { toFun := fun x i => u i ⬝ᵥ x
        map_add' := fun x y => by ext i; simp [dotProduct_add]
        map_smul' := fun c x => by ext i; simp [dotProduct_smul] }
    have hnotinj : ¬ Function.Injective L := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp at hle
      omega
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨x, hxker, hxne⟩
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hxne
    rw [Matrix.sum_mulVec, dotProduct_sum] at hpos
    have hzero : ∑ i : Fin ν, star x ⬝ᵥ Matrix.mulVec (Matrix.vecMulVec (u i) (u i)) x = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [vecMulVec_quad]
      have hi : u i ⬝ᵥ x = 0 := congr_fun hxker i
      rw [hi, zero_pow two_ne_zero]
    linarith
  · intro hle
    refine ⟨fun i => if h : i.val < p then Pi.single (⟨i.val, h⟩ : Fin p) 1 else 0, ?_⟩
    have hsum : (∑ i : Fin ν,
        Matrix.vecMulVec (if h : i.val < p then Pi.single (⟨i.val, h⟩ : Fin p) (1 : ℝ) else 0)
          (if h : i.val < p then Pi.single (⟨i.val, h⟩ : Fin p) (1 : ℝ) else 0)) = 1 := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl]
        have ha : a.val < ν := lt_of_lt_of_le a.isLt hle
        rw [Finset.sum_eq_single (⟨a.val, ha⟩ : Fin ν)]
        · simp [a.isLt]
        · intro i _ hi
          split_ifs with h
          · have hne : (⟨i.val, h⟩ : Fin p) ≠ a := by
              intro heq
              exact hi (Fin.ext (congr_arg (Fin.val : Fin p → ℕ) heq))
            simp [Pi.single_eq_of_ne (Ne.symm hne)]
          · simp
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · rw [if_neg hab]
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with h
        · by_cases hia : a = ⟨i.val, h⟩
          · have hib : b ≠ ⟨i.val, h⟩ := by intro heq; exact hab (hia.trans heq.symm)
            simp [Pi.single_eq_of_ne hib]
          · simp [Pi.single_eq_of_ne hia]
        · simp
    rw [hsum]
    exact Matrix.PosDef.one
