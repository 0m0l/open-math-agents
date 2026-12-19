import OMAReductions.R_oeis_a299537_R1_H1_R1

/-!
Zhi-Wei Sun, OEIS A299537. Reduction #158331 selected the nine pairs.
The two-square theorem supplies the remaining coordinates, including when
the residual is zero. Ordering those coordinates gives a counted quadruple.
-/

open OMA.S_oeis_a299537

private theorem admissible :
    ∀ t ∈ ({(1,0), (1,1), (4,0), (1,5), (4,4), (13,1), (16,0), (4,20), (16,16)} :
      Finset (ℕ × ℕ)),
      (∃ j : Fin 4, t.1 = 4 ^ j.val ∨ t.2 = 4 ^ j.val) ∧
      ∃ k : Fin 4, t.1 + 3 * t.2 = 4 ^ k.val := by decide

theorem OMA.solution : OMA.R_oeis_a299537_R1_H1_R1.H1 := by
  classical
  rintro n _ _ ⟨⟨x,y⟩, hp, hxy, hres⟩
  obtain ⟨⟨j, hj⟩, k, hk⟩ := admissible (x,y) hp
  have hpow : IsPow4 x ∨ IsPow4 y := hj.elim
    (fun h => Or.inl ⟨j.val, h⟩) (fun h => Or.inr ⟨j.val, h⟩)
  obtain ⟨u, v, huv⟩ := Nat.eq_sq_add_sq_iff.mpr hres
  change x ^ 2 + y ^ 2 ≤ n ^ 2 at hxy
  change n ^ 2 - (x ^ 2 + y ^ 2) = u ^ 2 + v ^ 2 at huv
  have heq : x ^ 2 + y ^ 2 + u ^ 2 + v ^ 2 = n ^ 2 := by omega
  obtain ⟨z, w, hzw, hsum⟩ : ∃ z w : ℕ, z ≤ w ∧
      x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 := by
    rcases le_total u v with h | h
    · exact ⟨u, v, h, heq⟩
    · exact ⟨v, u, h, by omega⟩
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨(x, y, z, w), Finset.mem_filter.mpr ⟨?_, hsum, hzw, hpow, ⟨k.val, hk⟩⟩⟩
  simp only [Finset.mem_product, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le (OMA.R_oeis_a299537_R1.le_of_sq_le (by omega)),
    Nat.lt_succ_of_le (OMA.R_oeis_a299537_R1.le_of_sq_le (by omega)),
    Nat.lt_succ_of_le (OMA.R_oeis_a299537_R1.le_of_sq_le (by omega)),
    Nat.lt_succ_of_le (OMA.R_oeis_a299537_R1.le_of_sq_le (by omega))⟩
