import OMAReductions.R_Erdos120_erdos_120_R2_H2_R3

/-!
# Proof of `Erdos120.erdos_120.R2.H2.R3.H1` (Finite-grid discretization and dyadic gluing)

Lifts purely finite low-density hitting sets `H : Finset ℕ` on `{0, …, M - 1} × {0, …, Q - 1}`
at every dyadic scale window `[s₀, 2 * s₀]` to a positive-measure measurable set `E ⊆ [0, 1]`
avoiding every nontrivial affine copy of `Set.range b` (`Erdos120For (Set.range b)`).

## Proof Outline
1. **Single-scale open thickening (`exists_open_hitting_of_grid`)**:
   Given `(N, M, Q, H)` with `16 ≤ ε * M`, `M * s₀ ≤ Q`, and `H.card ≤ (ε / 16) * M`,
   set `K_set := (Finset.range (M + 2)).filter (fun k => k % M ∈ H)` (so `K_set.card ≤ H.card + 2`)
   and thicken each `k ∈ K_set` to the open interval `((k - 1) / M, (k + 3) / M)` of width `4 / M`,
   adjoining `Ioi 1` (zero measure inside `[0, 1]`). For every `x' ∈ [0, 1]` and `s ∈ [s₀, 2 * s₀]`,
   discretizing `x'`, `t = s / s₀`, and the shift `M * (1 + j / Q) * s₀ * b n` accumulates total
   rounding error `< 3 / M`, placing `x' + s * b n` inside the thickened open interval whenever
   `x' + s * b n ≤ 1` (and in `Ioi 1` otherwise).
2. **Dyadic scale gluing and reflection symmetry (`h1_proof`)**:
   Apply step 1 at `s₀ j = (1 / 2) ^ (j + 1)` with budget `ε j = (1 / 2) ^ (j + 4)`, take the
   countable union `Uall = ⋃ j, U j` and its reflection `Usym = (1 - ·) '' Uall`, and set
   `E = Icc 0 1 \ (Uall ∪ Usym)`. Then `volume ((Uall ∪ Usym) ∩ Icc 0 1) ≤ 1 / 4`, giving
   `0 < volume E`, while no nonzero affine copy `s * b n + d` can remain inside `E`.
-/

namespace OMA.P_Erdos120_R2_H2_R3_H1

open Filter Topology MeasureTheory Set Erdos120
open scoped ENNReal

private lemma exists_discrete_scale {Q : ℕ} (hQ : 1 ≤ Q) {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    ∃ j : ℕ, j < Q ∧
      0 ≤ t - (1 + (j : ℝ) / (Q : ℝ)) ∧ t - (1 + (j : ℝ) / (Q : ℝ)) ≤ 1 / (Q : ℝ) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  by_cases ht2 : t < 2
  · set j := Nat.floor ((Q : ℝ) * (t - 1))
    have hnn : 0 ≤ (Q : ℝ) * (t - 1) := mul_nonneg hQpos.le (by linarith [ht.1])
    have hj_le : (j : ℝ) ≤ (Q : ℝ) * (t - 1) := Nat.floor_le hnn
    have hj_lt : (Q : ℝ) * (t - 1) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hjQ : j < Q := by
      have h1 : (j : ℝ) < (Q : ℝ) := by nlinarith [ht2, hQpos]
      exact_mod_cast h1
    refine ⟨j, hjQ, ?_, ?_⟩
    · have : (j : ℝ) / (Q : ℝ) ≤ t - 1 := (div_le_iff₀ hQpos).mpr (by linarith)
      linarith
    · have : t - 1 ≤ ((j : ℝ) + 1) / (Q : ℝ) := (le_div_iff₀ hQpos).mpr (by linarith)
      have heq : ((j : ℝ) + 1) / (Q : ℝ) = (j : ℝ) / (Q : ℝ) + 1 / (Q : ℝ) := by ring
      linarith
  · have ht_eq : t = 2 := le_antisymm ht.2 (not_lt.mp ht2)
    refine ⟨Q - 1, by omega, ?_, ?_⟩
    · have hsub : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := by rw [Nat.cast_sub hQ]; simp
      have heq : 1 + ((Q : ℝ) - 1) / (Q : ℝ) = 2 - 1 / (Q : ℝ) := by
        field_simp [ne_of_gt hQpos]; ring
      rw [ht_eq, hsub, heq]
      have : (0 : ℝ) < 1 / (Q : ℝ) := by positivity
      linarith
    · have hsub : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := by rw [Nat.cast_sub hQ]; simp
      have heq : 1 + ((Q : ℝ) - 1) / (Q : ℝ) = 2 - 1 / (Q : ℝ) := by
        field_simp [ne_of_gt hQpos]; ring
      rw [ht_eq, hsub, heq]
      linarith

private lemma exists_open_hitting_of_grid {b : ℕ → ℝ} (hb : StrictAnti b) (hpos : ∀ n, 0 < b n)
    (hb0 : b 0 = 1) {s₀ ε : ℝ} (hs₀ : 0 < s₀) (hε : 0 < ε)
    {N M Q : ℕ} (_hN : 1 ≤ N) (hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (hMε : 16 ≤ ε * (M : ℝ)) (hMQ : (M : ℝ) * s₀ ≤ (Q : ℝ))
    {H : Finset ℕ} (hHcard : (H.card : ℝ) ≤ (ε / 16) * (M : ℝ))
    (hHhit : ∀ x : ℕ, x < M → ∀ j : ℕ, j < Q → ∃ n : ℕ, n < N ∧
      (x + Nat.floor ((M : ℝ) * (1 + (j : ℝ) / (Q : ℝ)) * s₀ * b n)) % M ∈ H) :
    ∃ U : Set ℝ, IsOpen U ∧ volume (U ∩ Icc (0 : ℝ) 1) < ENNReal.ofReal ε ∧
      ∀ x' ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc s₀ (2 * s₀), ∃ n : ℕ, x' + s * b n ∈ U := by
  classical
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  let Kset : Finset ℕ := (Finset.range (M + 2)).filter (fun k => k % M ∈ H)
  have hKcard : Kset.card ≤ H.card + 2 := by
    have hsub : Kset ⊆ H ∪ ({M, M + 1} : Finset ℕ) := by
      intro k hk
      obtain ⟨hr, hmod⟩ := Finset.mem_filter.mp hk
      have hlt : k < M + 2 := Finset.mem_range.mp hr
      by_cases hkm : k < M
      · exact Finset.mem_union_left _ (by rwa [Nat.mod_eq_of_lt hkm] at hmod)
      · apply Finset.mem_union_right
        have : k = M ∨ k = M + 1 := by omega
        rcases this with rfl | rfl <;> simp
    calc Kset.card
        ≤ (H ∪ ({M, M + 1} : Finset ℕ)).card := Finset.card_le_card hsub
      _ ≤ H.card + ({M, M + 1} : Finset ℕ).card := Finset.card_union_le _ _
      _ ≤ H.card + 2 := by
          have : ({M, M + 1} : Finset ℕ).card ≤ 2 := by
            calc ({M, M + 1} : Finset ℕ).card
                ≤ ({M + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
              _ = 2 := by simp
          omega
  let Ufin : Set ℝ := ⋃ k ∈ Kset, Ioo (((k : ℝ) - 1) / (M : ℝ)) (((k : ℝ) + 3) / (M : ℝ))
  let U : Set ℝ := Ufin ∪ Ioi (1 : ℝ)
  have hUfin_open : IsOpen Ufin :=
    isOpen_biUnion fun _ _ => isOpen_Ioo
  refine ⟨U, hUfin_open.union isOpen_Ioi, ?_, ?_⟩
  · have hsubU : U ∩ Icc (0 : ℝ) 1 ⊆ Ufin := by
      intro y ⟨hyU, hyI⟩
      rcases hyU with h1 | h2
      · exact h1
      · exact False.elim ((not_lt_of_ge hyI.2) h2)
    have hvol_Ufin : volume Ufin ≤ ENNReal.ofReal ((Kset.card : ℝ) * (4 / (M : ℝ))) := by
      calc volume Ufin
          ≤ ∑ k ∈ Kset, volume (Ioo (((k : ℝ) - 1) / (M : ℝ)) (((k : ℝ) + 3) / (M : ℝ))) :=
            measure_biUnion_finset_le _ _
        _ = ∑ _k ∈ Kset, ENNReal.ofReal (4 / (M : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Real.volume_Ioo]
            congr 1
            field_simp [ne_of_gt hMpos]
            ring
        _ = (Kset.card : ℝ≥0∞) * ENNReal.ofReal (4 / (M : ℝ)) := by simp [nsmul_eq_mul]
        _ = ENNReal.ofReal ((Kset.card : ℝ) * (4 / (M : ℝ))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hlt_real : (Kset.card : ℝ) * (4 / (M : ℝ)) < ε := by
      have hKcR : (Kset.card : ℝ) ≤ (H.card : ℝ) + 2 := by exact_mod_cast hKcard
      have h8 : 8 / (M : ℝ) ≤ ε / 2 := by
        rw [div_le_iff₀ hMpos]
        linarith
      have h1 : (Kset.card : ℝ) * (4 / (M : ℝ)) ≤ ((ε / 16) * (M : ℝ) + 2) * (4 / (M : ℝ)) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : ((ε / 16) * (M : ℝ) + 2) * (4 / (M : ℝ)) = ε / 4 + 8 / (M : ℝ) := by
        field_simp [ne_of_gt hMpos]
        ring
      linarith
    calc volume (U ∩ Icc (0 : ℝ) 1)
        ≤ volume Ufin := measure_mono hsubU
      _ ≤ ENNReal.ofReal ((Kset.card : ℝ) * (4 / (M : ℝ))) := hvol_Ufin
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hlt_real
  · intro x' hx' s hs
    set t : ℝ := s / s₀
    have ht : t ∈ Icc (1 : ℝ) 2 := by
      constructor
      · rw [le_div_iff₀ hs₀]; linarith [hs.1]
      · rw [div_le_iff₀ hs₀]; linarith [hs.2]
    obtain ⟨j, hjQ, htj_lo, htj_hi⟩ := exists_discrete_scale hQ ht
    set xNat : ℕ := Nat.floor ((M : ℝ) * x')
    set x : ℕ := xNat % M
    have hxM : x < M := Nat.mod_lt xNat (by omega)
    obtain ⟨n, _, hmemH⟩ := hHhit x hxM j hjQ
    refine ⟨n, ?_⟩
    by_cases hgt1 : 1 < x' + s * b n
    · exact Or.inr hgt1
    · left
      have hle1 : x' + s * b n ≤ 1 := not_lt.mp hgt1
      set shift : ℕ := Nat.floor ((M : ℝ) * (1 + (j : ℝ) / (Q : ℝ)) * s₀ * b n)
      set k : ℕ := xNat + shift
      have hxNat_lo : (xNat : ℝ) ≤ (M : ℝ) * x' := Nat.floor_le (mul_nonneg hMpos.le hx'.1)
      have hxNat_hi : (M : ℝ) * x' < (xNat : ℝ) + 1 := Nat.lt_floor_add_one _
      have hshift_nn : 0 ≤ (M : ℝ) * (1 + (j : ℝ) / (Q : ℝ)) * s₀ * b n := by
        have := (hpos n).le
        positivity
      have hshift_lo : (shift : ℝ) ≤ (M : ℝ) * (1 + (j : ℝ) / (Q : ℝ)) * s₀ * b n :=
        Nat.floor_le hshift_nn
      have hshift_hi : (M : ℝ) * (1 + (j : ℝ) / (Q : ℝ)) * s₀ * b n < (shift : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hbn_le1 : b n ≤ 1 := by
        rw [← hb0]
        exact hb.antitone (Nat.zero_le n)
      have herr_lo : 0 ≤ (M : ℝ) * (t - (1 + (j : ℝ) / (Q : ℝ))) * s₀ * b n := by
        have := (hpos n).le
        positivity
      have herr_hi : (M : ℝ) * (t - (1 + (j : ℝ) / (Q : ℝ))) * s₀ * b n ≤ 1 := by
        have h1 : (M : ℝ) * (t - (1 + (j : ℝ) / (Q : ℝ))) * s₀ * b n ≤
            (M : ℝ) * (1 / (Q : ℝ)) * s₀ * 1 := by
          have hstep1 : (M : ℝ) * (t - (1 + (j : ℝ) / (Q : ℝ))) ≤ (M : ℝ) * (1 / (Q : ℝ)) :=
            mul_le_mul_of_nonneg_left htj_hi hMpos.le
          have hstep2 : (M : ℝ) * (t - (1 + (j : ℝ) / (Q : ℝ))) * s₀ ≤
              (M : ℝ) * (1 / (Q : ℝ)) * s₀ :=
            mul_le_mul_of_nonneg_right hstep1 hs₀.le
          exact mul_le_mul hstep2 hbn_le1 (hpos n).le (by positivity)
        have h2 : (M : ℝ) * (1 / (Q : ℝ)) * s₀ * 1 ≤ 1 := by
          have heq : (M : ℝ) * (1 / (Q : ℝ)) * s₀ * 1 = ((M : ℝ) * s₀) / (Q : ℝ) := by ring
          rw [heq, div_le_one hQpos]
          exact hMQ
        exact le_trans h1 h2
      have hdecomp : (M : ℝ) * (x' + s * b n) =
          (M : ℝ) * x' + (M : ℝ) * (1 + (j : ℝ) / (Q : ℝ)) * s₀ * b n +
          (M : ℝ) * (t - (1 + (j : ℝ) / (Q : ℝ))) * s₀ * b n := by
        have hs_eq : s = t * s₀ := by dsimp only [t]; field_simp [ne_of_gt hs₀]
        rw [hs_eq]
        ring
      have hk_lo : (k : ℝ) ≤ (M : ℝ) * (x' + s * b n) := by
        have hk_cast : (k : ℝ) = (xNat : ℝ) + (shift : ℝ) := by dsimp only [k]; push_cast; rfl
        linarith
      have hk_hi : (M : ℝ) * (x' + s * b n) < (k : ℝ) + 3 := by
        have hk_cast : (k : ℝ) = (xNat : ℝ) + (shift : ℝ) := by dsimp only [k]; push_cast; rfl
        linarith
      have hk_leM : k ≤ M := by
        have h1 : (k : ℝ) ≤ (M : ℝ) := by nlinarith
        exact_mod_cast h1
      have hk_mod : k % M ∈ H := by
        have h1 : k % M = (x + shift) % M := by
          dsimp only [k, x]
          simp [Nat.add_mod]
        rwa [h1]
      have hk_mem : k ∈ Kset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk_mod⟩
      simp only [Ufin, mem_iUnion]
      refine ⟨k, hk_mem, ?_, ?_⟩
      · rw [div_lt_iff₀ hMpos]; linarith
      · rw [lt_div_iff₀ hMpos]; linarith

private lemma tsum_half_shift4 : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 4)) = 1 / 8 := by
  have h1 : (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 4)) = fun j : ℕ => (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ j := by
    funext j; rw [pow_add]; ring
  rw [h1, tsum_mul_left, tsum_geometric_two]
  norm_num

private lemma summable_half_shift4 : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 4)) := by
  have h1 : (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 4)) = fun j : ℕ => (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ j := by
    funext j; rw [pow_add]; ring
  rw [h1]
  exact summable_geometric_two.mul_left (1 / 16 : ℝ)

private lemma volume_one_sub_image (S : Set ℝ) :
    volume ((fun y : ℝ => 1 - y) '' S) = volume S := by
  have himg : (fun y : ℝ => 1 - y) '' S = (fun y : ℝ => 1 - y) ⁻¹' S := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨1 - y, hy, by ring⟩
  rw [himg]
  have heq : (fun y : ℝ => 1 - y) = (fun y : ℝ => (-1 : ℝ) * y + 1) := by funext y; ring
  rw [heq]
  have h1 : (fun y : ℝ => (-1 : ℝ) * y + 1) ⁻¹' S =
      (fun y : ℝ => (-1 : ℝ) * y) ⁻¹' ((fun y : ℝ => y + 1) ⁻¹' S) := rfl
  rw [h1, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
  simp [measure_preimage_add_right]

theorem h1_proof : OMA.R_Erdos120_erdos_120_R2_H2_R3.H1 := by
  intro b hb hpos hb0 hlim hgrid
  have hex : ∀ j : ℕ, ∃ U : Set ℝ, IsOpen U ∧
      volume (U ∩ Icc (0 : ℝ) 1) < ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 4)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        ∀ s ∈ Icc ((1 / 2 : ℝ) ^ (j + 1)) (2 * (1 / 2 : ℝ) ^ (j + 1)),
          ∃ n : ℕ, x + s * b n ∈ U := by
    intro j
    obtain ⟨N, M, Q, hN, hM, hQ, hMε, hMQ, H, hHcard, hHhit⟩ :=
      hgrid ((1 / 2 : ℝ) ^ (j + 1)) ((1 / 2 : ℝ) ^ (j + 4)) (by positivity) (by positivity)
    exact exists_open_hitting_of_grid hb hpos hb0 (by positivity) (by positivity)
      hN hM hQ hMε hMQ hHcard hHhit
  choose U hUopen hUvol hUhit using hex
  let Uall : Set ℝ := ⋃ j : ℕ, U j
  let Usym : Set ℝ := (fun y : ℝ => 1 - y) '' Uall
  let W : Set ℝ := Uall ∪ Usym
  let E : Set ℝ := Icc (0 : ℝ) 1 \ W
  have hUall_open : IsOpen Uall := isOpen_iUnion hUopen
  have hUsym_open : IsOpen Usym := by
    have himg : Usym = (fun y : ℝ => 1 - y) ⁻¹' Uall := by
      ext y
      simp only [Usym, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨1 - y, hy, by ring⟩
    rw [himg]
    exact hUall_open.preimage (by fun_prop)
  have hW_meas : MeasurableSet W := (hUall_open.union hUsym_open).measurableSet
  refine ⟨E, measurableSet_Icc.diff hW_meas, ?_, ?_⟩
  · have hUall_vol : volume (Uall ∩ Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (1 / 8) := by
      have heq : Uall ∩ Icc (0 : ℝ) 1 = ⋃ j : ℕ, (U j ∩ Icc (0 : ℝ) 1) := by
        ext y; simp [Uall]
      rw [heq]
      calc volume (⋃ j : ℕ, (U j ∩ Icc (0 : ℝ) 1))
          ≤ ∑' j : ℕ, volume (U j ∩ Icc (0 : ℝ) 1) := measure_iUnion_le _
        _ ≤ ∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 4)) :=
            ENNReal.tsum_le_tsum fun j => le_of_lt (hUvol j)
        _ = ENNReal.ofReal (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 4)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_half_shift4).symm
        _ = ENNReal.ofReal (1 / 8) := by rw [tsum_half_shift4]
    have hUsym_vol : volume (Usym ∩ Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (1 / 8) := by
      have heq : Usym ∩ Icc (0 : ℝ) 1 = (fun y : ℝ => 1 - y) '' (Uall ∩ Icc (0 : ℝ) 1) := by
        ext y
        simp only [Usym, Set.mem_inter_iff, Set.mem_image, Set.mem_Icc]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, h0, h1⟩
          exact ⟨x, ⟨hx, by linarith, by linarith⟩, rfl⟩
        · rintro ⟨x, ⟨hx, h0, h1⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, by linarith, by linarith⟩
      rw [heq, volume_one_sub_image]
      exact hUall_vol
    have hW_vol : volume (W ∩ Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (1 / 4) := by
      have heq : W ∩ Icc (0 : ℝ) 1 = (Uall ∩ Icc (0 : ℝ) 1) ∪ (Usym ∩ Icc (0 : ℝ) 1) :=
        Set.union_inter_distrib_right Uall Usym (Icc (0 : ℝ) 1)
      rw [heq]
      calc volume ((Uall ∩ Icc (0 : ℝ) 1) ∪ (Usym ∩ Icc (0 : ℝ) 1))
          ≤ volume (Uall ∩ Icc (0 : ℝ) 1) + volume (Usym ∩ Icc (0 : ℝ) 1) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := add_le_add hUall_vol hUsym_vol
        _ = ENNReal.ofReal (1 / 4) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
    have hcov : Icc (0 : ℝ) 1 ⊆ E ∪ (W ∩ Icc (0 : ℝ) 1) := by
      intro y hy
      by_cases hyW : y ∈ W
      · exact Or.inr ⟨hyW, hy⟩
      · exact Or.inl ⟨hy, hyW⟩
    have hone : (1 : ℝ≥0∞) ≤ volume E + ENNReal.ofReal (1 / 4) := by
      calc (1 : ℝ≥0∞)
          = volume (Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
        _ ≤ volume (E ∪ (W ∩ Icc (0 : ℝ) 1)) := measure_mono hcov
        _ ≤ volume E + volume (W ∩ Icc (0 : ℝ) 1) := measure_union_le _ _
        _ ≤ volume E + ENNReal.ofReal (1 / 4) := add_le_add_right hW_vol _
    by_contra hE0
    have hEeq : volume E = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hE0)
    rw [hEeq, zero_add] at hone
    have hlt : ENNReal.ofReal (1 / 4) < ENNReal.ofReal 1 :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    rw [ENNReal.ofReal_one] at hlt
    exact not_le_of_gt hlt hone
  · have hno_pos : ∀ {s d : ℝ}, 0 < s → (∀ n : ℕ, s * b n + d ∈ E) → False := by
      intro s d hs hmem
      have hlim_seq : Tendsto (fun n => s * b n + d) atTop (𝓝 d) := by
        have h1 : Tendsto (fun n => s * b n) atTop (𝓝 (s * 0)) := hlim.const_mul s
        simpa using h1.add_const d
      have hd0 : 0 ≤ d := ge_of_tendsto hlim_seq (Eventually.of_forall fun n => (hmem n).1.1)
      have hd1 : d ≤ 1 := le_of_tendsto hlim_seq (Eventually.of_forall fun n => (hmem n).1.2)
      have hs_le1 : s ≤ 1 := by
        have h0 := (hmem 0).1.2
        rw [hb0, mul_one] at h0
        linarith
      have hex_j : ∃ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) ≤ s := by
        have h1 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat 1)
        obtain ⟨j, hj⟩ := (h1.eventually (Iio_mem_nhds hs)).exists
        exact ⟨j, le_of_lt hj⟩
      classical
      set j := Nat.find hex_j
      have hj_lo : (1 / 2 : ℝ) ^ (j + 1) ≤ s := Nat.find_spec hex_j
      have hj_hi : s ≤ 2 * (1 / 2 : ℝ) ^ (j + 1) := by
        cases hj_eq : j with
        | zero => norm_num; exact hs_le1
        | succ k =>
          have hnot : ¬ (1 / 2 : ℝ) ^ (k + 1) ≤ s :=
            Nat.find_min hex_j (show k < j by rw [hj_eq]; exact Nat.lt_succ_self k)
          have hlt : s < (1 / 2 : ℝ) ^ (k + 1) := not_le.mp hnot
          have heq : 2 * (1 / 2 : ℝ) ^ (k + 1 + 1) = (1 / 2 : ℝ) ^ (k + 1) := by
            rw [pow_succ]; ring
          linarith
      obtain ⟨n, hn⟩ := hUhit j d ⟨hd0, hd1⟩ s ⟨hj_lo, hj_hi⟩
      have hW : s * b n + d ∈ W := by
        left
        rw [add_comm]
        exact mem_iUnion.mpr ⟨j, hn⟩
      exact (hmem n).2 hW
    intro s d hs hsub
    have hmem : ∀ n : ℕ, s * b n + d ∈ E := fun n => hsub ⟨b n, ⟨n, rfl⟩, rfl⟩
    rcases lt_or_gt_of_ne hs with hsneg | hspos
    · refine hno_pos (neg_pos.mpr hsneg) (d := 1 - d) fun n => ?_
      have hn := hmem n
      have heq : -s * b n + (1 - d) = 1 - (s * b n + d) := by ring
      rw [heq]
      refine ⟨⟨by linarith [hn.1.2], by linarith [hn.1.1]⟩, ?_⟩
      rintro (hU | ⟨y, hy, heqy⟩)
      · exact hn.2 (Or.inr ⟨1 - (s * b n + d), hU, by ring⟩)
      · have hyeq : y = s * b n + d := by linarith
        rw [hyeq] at hy
        exact hn.2 (Or.inl hy)
    · exact hno_pos hspos hmem

end OMA.P_Erdos120_R2_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R2_H2_R3.H1 :=
  OMA.P_Erdos120_R2_H2_R3_H1.h1_proof
