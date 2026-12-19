import OMAReductions.R_Erdos156_erdos_156_R1

open Filter Finset
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos156_erdos_156_R1.H1 := by
  rintro ⟨C, N₀, hC1, hN⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), eventually_atTop.mpr ⟨max N₀ 1, fun N hNge => ?_⟩⟩
  have hNN0 : N₀ ≤ N := le_trans (le_max_left _ _) hNge
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hNge
  obtain ⟨A, hAsub, hAcard, hAsidon, hAblock⟩ := hN N hNN0
  have hmax : Set.IsMaximalSidonSetIn (A : Set ℕ) N := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have := hAsub (Finset.mem_coe.mp hx)
      simpa [Finset.mem_Icc, Set.mem_Icc] using this
    · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
      have h := hAsidon i₁ hi₁ i₂ hi₂ j₁ hj₁ j₂ hj₂ heq
      rcases h with rfl | rfl
      · left; exact ⟨rfl, by omega⟩
      · right; exact ⟨rfl, by omega⟩
    · intro x hx hxnot hS
      have hxIcc : x ∈ Finset.Icc 1 N := by
        simpa [Finset.mem_Icc, Set.mem_Icc] using hx
      have hbl := hAblock x hxIcc hxnot
      rcases hbl with ⟨a, ha, b, hb, c, hc, heq⟩ | ⟨a, ha, b, hb, heq⟩
      · have h := hS x (Or.inr rfl) b (Or.inl hb) a (Or.inl ha) c (Or.inl hc) heq
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hxnot hb
        · exact hxnot hc
      · have heq' : x + x = a + b := by omega
        have h := hS x (Or.inr rfl) a (Or.inl ha) x (Or.inr rfl) b (Or.inl hb) heq'
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hxnot ha
        · exact hxnot hb
  have hle_card : Erdos156.minMaximalSidonSet N ≤ A.card := by
    unfold Erdos156.minMaximalSidonSet
    apply Nat.sInf_le
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨A, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hAsub, hmax⟩
  have hpow : (Erdos156.minMaximalSidonSet N : ℝ) ^ (3 : ℕ) ≤
      ((C : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
    have h1 : (Erdos156.minMaximalSidonSet N : ℝ) ^ (3 : ℕ) ≤ (A.card : ℝ) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle_card) 3
    have h2 : (A.card : ℝ) ^ (3 : ℕ) ≤ (C : ℝ) ^ (3 : ℕ) * (N : ℝ) := by
      exact_mod_cast hAcard
    exact le_trans h1 h2
  have hle : (Erdos156.minMaximalSidonSet N : ℝ) ≤ (C : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) hpow
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle
