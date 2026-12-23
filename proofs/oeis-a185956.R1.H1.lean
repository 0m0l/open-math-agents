import OMAReductions.R_oeis_a185956_R1

-- Dirichlet progression argument and Lean proof by @perturbedmuffin.
-- uses note #598528
-- uses note #598593

theorem OMA.solution : OMA.R_oeis_a185956_R1.H1 := by
  intro p Q h2 hQ
  let m := Q.prod
  have hpos : 0 < m := Nat.pos_of_ne_zero (List.prod_ne_zero fun hz ↦ (hQ 0 hz).ne_zero rfl)
  have heven : 2 ∣ m := List.dvd_prod h2
  have hm : 2 ≤ m := Nat.le_of_dvd hpos heven
  have hm1 : m - 1 + 1 = m := by omega
  have hm2 : m - 1 + 2 = m + 1 := by omega
  have hc1 : (m - 1).Coprime m := by
    conv_rhs => rw [← hm1]
    simp
  have hc2 : (m - 1).Coprime (m + 1) := by
    have ho : Odd (m - 1) := by
      obtain ⟨k, hk⟩ := heven
      exact ⟨k - 1, by omega⟩
    conv_rhs => rw [← hm2]
    exact Nat.coprime_self_add_right.mpr ho.coprime_two_right
  obtain ⟨x, hx, hpx, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max p (m + 1))
      (q := m * (m + 1)) (a := m - 1) (by positivity) (hc1.mul_right hc2)
  have hshift : x + 2 ≡ m + 1 [MOD m * (m + 1)] := by
    simpa only [hm2] using hmod.add_right 2
  have hcomposite : ¬ (x + 2).Prime := by
    intro hy
    have h : m + 1 ∣ x + 2 := Nat.modEq_zero_iff_dvd.mp
      ((hshift.of_mul_left m).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
    have hlt : m + 1 < x := lt_of_le_of_lt (le_max_right p (m + 1)) hx
    rcases hy.eq_one_or_self_of_dvd _ h with h | h <;> omega
  refine ⟨x, lt_of_le_of_lt (le_max_left _ _) hx, hpx, hcomposite, ?_⟩
  intro r hr hdiv
  have hone : m + 1 ≡ 1 [MOD m] := by
    have h : m * 1 + 1 ≡ 1 [MOD m] := Nat.ModEq.modulus_mul_add
    simpa only [mul_one] using h
  have hxr := ((hshift.of_mul_right (m + 1)).trans hone).of_dvd (List.dvd_prod hr)
  have hdiv1 : r ∣ 1 := Nat.modEq_zero_iff_dvd.mp
    (hxr.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
  exact (hQ r hr).not_dvd_one hdiv1
