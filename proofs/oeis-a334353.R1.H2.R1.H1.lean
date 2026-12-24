import OMAReductions.R_oeis_a334353_R1_H2_R1

private theorem clearPower (k x v t : ℕ) (hk : 0 < k) (hv : 0 < v)
    (h : x * v^k = t^k) : ∃ b : ℕ, x = b^k := by
  have dv : v^k ∣ t^k := h ▸ dvd_mul_left (v^k) x
  obtain ⟨b,hb⟩ := (Nat.pow_dvd_pow_iff hk.ne').mp dv
  refine ⟨b,Nat.eq_of_mul_eq_mul_right (pow_pos hv k) ?_⟩
  rw [h, hb, mul_pow, mul_comm]

theorem OMA.solution : OMA.R_oeis_a334353_R1_H2_R1.H1 := by
  intro k hk F sep rep J f a t eq
  choose S sub u v pos rel using fun i => rep i f
  have disj : Set.PairwiseDisjoint (↑J) S := by
    intro i _ j _ ne
    exact Disjoint.mono (sub i) (sub j) (sep i j ne)
  refine ⟨J.biUnion S, ?_, ?_⟩
  · intro p hp
    obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨i,hi,sub i hp⟩
  have all := Finset.prod_congr (s₁ := J) rfl (fun i _ => rel i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow, Finset.prod_pow] at all
  apply clearPower k _ (∏ i ∈ J, v i) (t * ∏ i ∈ J, u i) hk
    (Finset.prod_pos fun i _ => pos i)
  rw [Finset.prod_biUnion disj, mul_assoc, ← all, ← mul_assoc, eq, mul_pow]
