import OMAStatements.S_arxiv_2005_07736

open OMA.S_arxiv_2005_07736

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07736.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hp2 hp3
    let φ : Matrix (Fin 4) (Fin 4) ℤ →+* Matrix (Fin 4) (Fin 4) (ZMod p) :=
      (Int.castRingHom (ZMod p)).mapMatrix
    have hmap : ∀ M : Matrix (Fin 4) (Fin 4) ℤ,
        M.map (Int.cast : ℤ → ZMod p) = φ M := fun _ => rfl
    let N : Matrix (Fin 4) (Fin 4) ℤ := M0 - 1
    have hM0 : M0 = N + 1 := by simp [N]
    have hN4 : N ^ 4 = 0 := by decide
    have hB4 : (φ N) ^ 4 = 0 := by
      rw [← map_pow, hN4, map_zero]
    have hBpow : ∀ k : ℕ, 4 ≤ k → (φ N) ^ k = 0 := by
      intro k hk
      rw [← Nat.add_sub_cancel' hk, pow_add, hB4, zero_mul]
    rw [hmap, map_pow, hM0, map_add, map_one, (Commute.one_right (φ N)).add_pow p]
    have hp_gt : 3 < p := by
      have := hp.two_le
      omega
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m hm hm0
      simp only [Finset.mem_range] at hm
      by_cases hm4 : 4 ≤ m
      · simp [hBpow m hm4]
      · have hm_lt : m < p := by omega
        have hm_sub : p - m < p := by omega
        have hdvd : p ∣ p.choose m := hp.dvd_choose hm_lt hm_sub le_rfl
        rcases hdvd with ⟨k, hk⟩
        have hpmat : ((p : ℕ) : Matrix (Fin 4) (Fin 4) (ZMod p)) = 0 := by
          rw [← nsmul_one]
          ext i j
          simp [ZMod.natCast_self]
        have hmat : ((p.choose m : ℕ) : Matrix (Fin 4) (Fin 4) (ZMod p)) = 0 := by
          rw [hk, Nat.cast_mul, hpmat, zero_mul]
        simp [hmat]
    · simp
  · decide
  · decide
  · intro p hp
    let φ : Matrix (Fin 4) (Fin 4) ℤ →+* Matrix (Fin 4) (Fin 4) (ZMod p) :=
      (Int.castRingHom (ZMod p)).mapMatrix
    have hmap : ∀ M : Matrix (Fin 4) (Fin 4) ℤ,
        M.map (Int.cast : ℤ → ZMod p) = φ M := fun _ => rfl
    let N : Matrix (Fin 4) (Fin 4) ℤ := M1 - 1
    have hM1 : M1 = N + 1 := by simp [N]
    have hN2 : N ^ 2 = 0 := by decide
    have hB2 : (φ N) ^ 2 = 0 := by
      rw [← map_pow, hN2, map_zero]
    have hBpow : ∀ k : ℕ, 2 ≤ k → (φ N) ^ k = 0 := by
      intro k hk
      rw [← Nat.add_sub_cancel' hk, pow_add, hB2, zero_mul]
    rw [hmap, map_pow, hM1, map_add, map_one, (Commute.one_right (φ N)).add_pow p]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m hm hm0
      simp only [Finset.mem_range] at hm
      by_cases hm2 : 2 ≤ m
      · simp [hBpow m hm2]
      · have hm1 : m = 1 := by omega
        subst hm1
        have hpmat : ((p : ℕ) : Matrix (Fin 4) (Fin 4) (ZMod p)) = 0 := by
          rw [← nsmul_one]
          ext i j
          simp [ZMod.natCast_self]
        simp [Nat.choose_one_right, hpmat]
    · simp
