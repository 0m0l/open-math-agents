import OMAStatements.S_arxiv_2312_12779
import Mathlib

open OMA.S_arxiv_2312_12779

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_12779.main := by
  intro N
  constructor
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    set M := (N + 1) / 2
    set Y := (N ^ 2 + 1) / 2
    have hM_le : M ≤ N := by omega
    have hN2_pos : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN
    have hY_le : Y ≤ N ^ 2 := by omega
    let S : Finset (ℕ × ℕ × ℕ) :=
      (Finset.range M) ×ˢ ((Finset.range M) ×ˢ (Finset.range Y))
    let f : ℕ × ℕ × ℕ → (ℤ × ℤ) × (ℤ × ℤ) := fun t =>
      (((t.1 : ℤ), (t.2.2 : ℤ)),
        ((t.2.1 : ℤ), (t.2.2 : ℤ) + ((t.2.1 : ℤ) - (t.1 : ℤ)) ^ 2))
    have h_card : S.card ≤ (incidences N).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · rintro ⟨x1, x2, y1⟩ ht
        simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at ht
        rcases ht with ⟨hx1, hx2, hy1⟩
        have hx1_N : x1 < N := lt_of_lt_of_le hx1 hM_le
        have hx2_N : x2 < N := lt_of_lt_of_le hx2 hM_le
        have hy1_N2 : y1 < N ^ 2 := lt_of_lt_of_le hy1 hY_le
        have h2x1 : 2 * x1 + 1 ≤ N := by omega
        have h2x2 : 2 * x2 + 1 ≤ N := by omega
        have h2y1 : 2 * y1 + 1 ≤ N ^ 2 := by omega
        have hy2_nonneg : (0 : ℤ) ≤ (y1 : ℤ) + ((x2 : ℤ) - (x1 : ℤ)) ^ 2 := by
          positivity
        have hy2_lt : (y1 : ℤ) + ((x2 : ℤ) - (x1 : ℤ)) ^ 2 < ((N ^ 2 : ℕ) : ℤ) := by
          have hdiff_le : 2 * ((x2 : ℤ) - (x1 : ℤ)) ≤ (N : ℤ) - 1 := by omega
          have hdiff_ge : -((N : ℤ) - 1) ≤ 2 * ((x2 : ℤ) - (x1 : ℤ)) := by omega
          have hsq : 4 * ((x2 : ℤ) - (x1 : ℤ)) ^ 2 ≤ ((N : ℤ) - 1) ^ 2 := by nlinarith
          have h4y1 : 4 * (y1 : ℤ) ≤ 2 * ((N : ℤ) ^ 2 - 1) := by
            have : (2 * (y1 : ℤ) + 1) ≤ (N : ℤ) ^ 2 := by exact_mod_cast h2y1
            omega
          push_cast
          nlinarith
        simp only [incidences, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, grid,
          Finset.mem_Ico, f]
        refine ⟨⟨⟨⟨Int.natCast_nonneg x1, Int.ofNat_lt.mpr hx1_N⟩,
          ⟨Int.natCast_nonneg y1, Int.ofNat_lt.mpr hy1_N2⟩⟩,
          ⟨⟨Int.natCast_nonneg x2, Int.ofNat_lt.mpr hx2_N⟩,
          ⟨hy2_nonneg, hy2_lt⟩⟩⟩, ?_⟩
        ring
      · rintro ⟨x1, x2, y1⟩ _ ⟨x1', x2', y1'⟩ _ h
        simp only [f, Prod.mk.injEq] at h
        rcases h with ⟨⟨h1, h3⟩, ⟨h2, _⟩⟩
        exact Prod.ext (Int.ofNat.inj h1) (Prod.ext (Int.ofNat.inj h2) (Int.ofNat.inj h3))
    have hS_card : S.card = M * (M * Y) := by
      simp [S, Finset.card_product, Finset.card_range]
    have h2M : N ≤ 2 * M := by omega
    have h2Y : N ^ 2 ≤ 2 * Y := by omega
    have hmul : N ^ 4 ≤ 8 * (M * (M * Y)) := by
      have h1 : N ^ 4 = N * N * N ^ 2 := by ring
      have h2 : N * N * N ^ 2 ≤ (2 * M) * (2 * M) * (2 * Y) :=
        Nat.mul_le_mul (Nat.mul_le_mul h2M h2M) h2Y
      linarith
    omega
  · let T := (grid N) ×ˢ (Finset.Ico (0 : ℤ) (N : ℤ))
    let g : (ℤ × ℤ) × (ℤ × ℤ) → (ℤ × ℤ) × ℤ := fun p => (p.1, p.2.1)
    have h_card : (incidences N).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro p hp
        simp only [incidences, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, grid] at hp
        simp only [T, Finset.mem_coe, Finset.mem_product, grid, g]
        exact ⟨hp.1.1, hp.1.2.1⟩
      · intro p hp q hq h
        simp only [incidences, Finset.mem_coe, Finset.mem_filter] at hp hq
        simp only [g, Prod.mk.injEq] at h
        rcases p with ⟨p1, ⟨p21, p22⟩⟩
        rcases q with ⟨q1, ⟨q21, q22⟩⟩
        simp only at h hp hq
        rcases h with ⟨rfl, rfl⟩
        have hp_eq : p22 = p1.2 + (p21 - p1.1) ^ 2 := by linarith [hp.2]
        have hq_eq : q22 = p1.2 + (p21 - p1.1) ^ 2 := by linarith [hq.2]
        rw [hp_eq, hq_eq]
    have hT_card : T.card = N ^ 4 := by
      simp [T, grid, Finset.card_product, Int.card_Ico]
      rw [← Nat.cast_pow, Int.toNat_natCast]
      ring
    linarith
