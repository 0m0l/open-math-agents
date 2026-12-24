import OMAReductions.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1

theorem cover1113 (k M e c : ℕ) (P : Finset ℕ) (he0 : 0 < e) (hk : k ≡ c [MOD M])
    (he : 2 ^ e ≡ 1 [MOD M]) (hP : ∀ p ∈ P, p ∣ M)
    (hchk : ∀ r < e, ∃ p ∈ P, p ∣ c * 2 ^ r + 1) :
    ∀ n, ∃ p ∈ P, p ∣ k * 2 ^ n + 1 := by
  intro n
  obtain ⟨p, hp, hdvd⟩ := hchk (n % e) (Nat.mod_lt n he0)
  refine ⟨p, hp, (Nat.ModEq.dvd_iff ((hk.mul ?_).add_right 1) (hP p hp)).mpr hdvd⟩
  calc 2 ^ n = (2 ^ e) ^ (n / e) * 2 ^ (n % e) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ ≡ 1 ^ (n / e) * 2 ^ (n % e) [MOD M] := (he.pow _).mul_right _
    _ = _ := by rw [one_pow, one_mul]

open Erdos1113 in
theorem OMA.solution : OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1.H1 := by
  intro k hk
  rcases hk with hk | hk
  · exact ⟨{3, 5, 7, 13, 19, 37, 73}, by simp; norm_num,
      cover1113 k 70050435 36 78557 _ (by norm_num) hk (by decide +kernel)
        (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨{3, 5, 7, 13, 17, 241}, by simp; norm_num,
      cover1113 k 5592405 24 271129 _ (by norm_num) hk (by decide +kernel)
        (by decide +kernel) (by decide +kernel)⟩
