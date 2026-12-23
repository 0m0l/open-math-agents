import OMAStatements.S_arxiv_2503_18827

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_18827.main := by
  intro p _ K L ι _ _ _ _ _ _ _ _ _ a α hα
  have key : ∀ c : ι → ZMod p, (∑ i, c i • α i) ^ p - (∑ i, c i • α i) =
      algebraMap K L (∑ i, c i • a i) := by
    intro c
    rw [sum_pow_char, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, ZMod.pow_card, ← mul_sub,
      hα i, map_mul, ← IsScalarTower.algebraMap_apply]
  constructor
  · intro h c hc
    apply h c
    obtain ⟨x, hx⟩ := hc
    set β := ∑ i, c i • α i with hβ
    set y := β - algebraMap K L x with hy
    have hyp : y ^ p = y := by
      have h1 : y ^ p - y = 0 := by
        rw [hy, sub_pow_char, ← map_pow]
        have := key c
        rw [← hβ] at this
        rw [show β ^ p - algebraMap K L (x ^ p) - (β - algebraMap K L x) =
          (β ^ p - β) - algebraMap K L (x ^ p - x) by rw [map_sub]; ring, this, ← hx, sub_self]
      exact sub_eq_zero.1 h1
    have hbot : y ∈ (⊥ : Subfield L) := (Subfield.mem_bot_iff_pow_eq_self L p).2 hyp
    obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p L).1 hbot
    refine ⟨x + n, ?_⟩
    rw [map_add, map_intCast, hn, hy]
    ring
  · intro h c hc
    apply h c
    obtain ⟨x, hx⟩ := hc
    refine ⟨x, ?_⟩
    apply (algebraMap K L).injective
    rw [← key c, map_sub, map_pow, hx]
