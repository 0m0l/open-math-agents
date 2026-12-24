import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Proof: reduce everything modulo 27. From 3 ∣ a the value q (q - 1) u + 1 is divisible by 3,
-- and q (p a) = q (q (q - 1) u + 1). A finite check over the residues of q and u modulo 27
-- and of c modulo 3 gives u ≡ 7 (mod 9), and u ≢ 16 (mod 27) when 3 ∣ c.

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  unfold OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3
  intro a p q u c ha hq hu hrel hmod
  have hpa : p * a = q * (q - 1) * u + 1 := by rw [hrel, Nat.mul_comm]
  rw [hpa] at hmod
  have hdiv3 : (q * (q - 1) * u + 1) % 3 = 0 := by
    rw [hrel]; exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right ha p)
  have key : ∀ r ∈ Finset.range 27, ∀ s ∈ Finset.range 27, ∀ t ∈ Finset.range 3, s % 3 = 1 →
      (r * ((r + 26) % 27) * s + 1) % 3 = 0 →
      (r * (r * ((r + 26) % 27) * s + 1)) % 27 = 9 * t + 3 →
      s % 9 = 7 ∧ (t = 0 → s ≠ 16) := by decide
  have e1 : q ≡ q % 27 [MOD 27] := (Nat.mod_modEq q 27).symm
  have e2 : q - 1 ≡ (q % 27 + 26) % 27 [MOD 27] := by unfold Nat.ModEq; omega
  have e3 : u ≡ u % 27 [MOD 27] := (Nat.mod_modEq u 27).symm
  have einner : q * (q - 1) * u + 1 ≡ q % 27 * ((q % 27 + 26) % 27) * (u % 27) + 1 [MOD 27] :=
    ((e1.mul e2).mul e3).add_right 1
  have eouter : q * (q * (q - 1) * u + 1) ≡
      q % 27 * (q % 27 * ((q % 27 + 26) % 27) * (u % 27) + 1) [MOD 27] := e1.mul einner
  have h3 : (q % 27 * ((q % 27 + 26) % 27) * (u % 27) + 1) % 3 = 0 := by
    have h := einner.of_dvd (by norm_num : 3 ∣ 27)
    unfold Nat.ModEq at h
    generalize q % 27 * ((q % 27 + 26) % 27) * (u % 27) + 1 = X at h ⊢
    generalize q * (q - 1) * u + 1 = Y at h hdiv3
    omega
  have h27 : (q % 27 * (q % 27 * ((q % 27 + 26) % 27) * (u % 27) + 1)) % 27 = 9 * (c % 3) + 3 := by
    have h := eouter.symm.trans hmod
    unfold Nat.ModEq at h
    generalize q % 27 * (q % 27 * ((q % 27 + 26) % 27) * (u % 27) + 1) = X at h ⊢
    omega
  obtain ⟨k1, k2⟩ := key (q % 27) (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))) (u % 27)
    (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))) (c % 3)
    (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))) (by omega) h3 h27
  refine ⟨by omega, ?_⟩
  show (if c % 3 = 0 then 34 else 16) ≤ u
  split_ifs with hc
  · have := k2 hc
    omega
  · omega
