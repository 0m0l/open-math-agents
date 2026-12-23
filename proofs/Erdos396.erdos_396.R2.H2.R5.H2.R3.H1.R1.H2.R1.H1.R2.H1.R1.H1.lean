import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R2_H1_R1

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R2_H1_R1.H1 := by
  classical
  intro k M hM
  refine ⟨100*M, ?_⟩
  intro T hT x P n E
  let S (p : ℕ) := (range T).filter (fun t => M*(t+1) ≡ k+2 [MOD p])
  have lower (t : ℕ) : k+2 < M*(t+1) :=
    hM.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  -- For t outside the initial segment, n(t)+1 > x/100.
  have cover : (range T).filter E ⊆ range (T/100) ∪ P.biUnion S := by
    intro t ht
    obtain ⟨htr, p, hp, hd, hp2, hp4⟩ := mem_filter.mp ht
    have htx : M*(t+1) ≤ x := Nat.mul_le_mul_left M (mem_range.mp htr)
    have hnt : n t + 1 = M*(t+1) := by
      have := lower t
      dsimp [n]
      omega
    have := lower t
    apply mem_union.mpr
    by_cases h : t < T/100
    · exact Or.inl (mem_range.mpr h)
    right
    have hpx : p ≤ x := by
      have := Nat.le_of_dvd (show 0 < n t - (k+1) by omega) hd
      omega
    have hxp : x < 100*p^2 := by
      have hh := Nat.mul_lt_mul_of_pos_left
        (show T < 100*(t+1) by omega) (show 0 < M by omega)
      rw [mul_left_comm M 100] at hh
      rw [sq]
      omega
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hxp,
        hp4.trans (Nat.pow_le_pow_left (by omega) _)⟩, ?_⟩
    refine mem_filter.mpr ⟨htr, Nat.ModEq.symm ?_⟩
    rw [Nat.modEq_iff_dvd' (lower t).le]
    rwa [show M*(t+1)-(k+2)=n t-(k+1) by omega]
  -- Every retained prime exceeds M. Thus the quotient t/p determines
  -- t uniquely within its single admissible residue class.
  have bound (p : ℕ) (hp : p ∈ P) : (S p).card ≤ T/p+1 := by
    obtain ⟨_,hprime,hbig,_⟩ := mem_filter.mp hp
    have hpx : M < p := by
      by_contra! h
      have hm := Nat.mul_le_mul_left M hT
      have hh := Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left h 2)
      rw [mul_left_comm M 100] at hm
      rw [sq M] at hh
      exact hbig.not_ge (hh.trans hm)
    have hco := hprime.coprime_iff_not_dvd.mpr
      (fun h => hpx.not_ge (Nat.le_of_dvd (show 0 < M by omega) h))
    rw [← card_range (T/p+1)]
    apply card_le_card_of_injOn (fun t => t/p)
    · intro t ht
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp ht).1).le))
    · intro t ht u hu heq
      have h := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hco
      have hr : t % p = u % p := Nat.ModEq.add_right_cancel' 1 h
      change t / p = u / p at heq
      have hd := Nat.mod_add_div t p
      rw [hr, heq, Nat.mod_add_div] at hd
      exact hd.symm
  apply (card_le_card cover).trans
  apply (card_union_le _ _).trans
  rw [card_range]
  exact Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum bound)) _
