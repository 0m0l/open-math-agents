import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7_H3_R1
import Mathlib

namespace OMA.Erdos142R7H3R1H1

/-- An integer progression of positive difference inside `S` contradicts AP-freeness. -/
theorem no_int_ap (k : ℕ) (hk : 2 ≤ k) (S : Finset ℕ) (hS : (S : Set ℕ).IsAPOfLengthFree k)
    (x0 δ : ℤ) (hδ : 0 < δ) (hmem : ∀ j : ℕ, j < k → ∃ s ∈ S, (s : ℤ) = x0 + j * δ) : False := by
  obtain ⟨s0, hs0, hs0e⟩ := hmem 0 (by omega)
  have hx0 : 0 ≤ x0 := by simp at hs0e; omega
  set a : ℕ := x0.toNat with ha
  set d : ℕ := δ.toNat with hd
  have hac : (a : ℤ) = x0 := Int.toNat_of_nonneg hx0
  have hdc : (d : ℤ) = δ := Int.toNat_of_nonneg hδ.le
  have hd0 : 0 < d := by omega
  let T : Finset ℕ := (Finset.range k).image (fun n => a + n * d)
  have hinj : Set.InjOn (fun n : ℕ => a + n * d) (Finset.range k : Set ℕ) := by
    intro x _ y _ hxy
    simp only at hxy
    have : x * d = y * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hd0 this
  have hTcard : T.card = k := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hTS : (T : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    simp only [T, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    obtain ⟨s, hs, hse⟩ := hmem n hn
    have : s = a + n * d := by
      have : (s : ℤ) = ((a + n * d : ℕ) : ℤ) := by push_cast; rw [hac, hdc, hse]
      exact_mod_cast this
    rw [← this]; exact hs
  have hAP : (T : Set ℕ).IsAPOfLength (k : ℕ∞) := by
    refine ⟨a, d, ?_, ?_⟩
    · show Set.encard (T : Set ℕ) = k
      rw [Set.encard_coe_eq_coe_finsetCard, hTcard]
    · ext x
      simp only [T, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
        Set.mem_setOf_eq, smul_eq_mul, Nat.cast_lt, exists_prop]
  have := hS _ hTS hAP
  have h2 : (2 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hk
  have : (2 : ℕ∞) ≤ 1 := h2.trans this
  exact absurd this (by decide)

end OMA.Erdos142R7H3R1H1

open OMA.Erdos142R7H3R1H1 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7_H3_R1.H1 := by
  intro k N hk hN S hSsub hS
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * k * N) (by positivity)
  have hNk : 2 * N ≤ 2 * k * N := by nlinarith
  have hkN : k * N + N ≤ 2 * k * N := by nlinarith
  refine ⟨p, hp, hlt, by linarith, S.image (fun s : ℕ => (s : ZMod p)), ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := Finset.mem_Icc.1 (hSsub hx)
    have hy' := Finset.mem_Icc.1 (hSsub hy)
    simp only at hxy
    rw [ZMod.natCast_eq_natCast_iff'] at hxy
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hxy
  · intro a d hd
    by_contra hcon
    push_neg at hcon
    have hmem : ∀ j : ℕ, j < k → ∃ s ∈ S, (s : ZMod p) = a + (j : ZMod p) * d := by
      intro j hj
      obtain ⟨s, hs, hse⟩ := Finset.mem_image.1 (hcon ⟨j, hj⟩)
      exact ⟨s, hs, by simpa using hse⟩
    choose! x hxS hxe using hmem
    have hbd : ∀ j, j < k → 1 ≤ x j ∧ x j ≤ N := fun j hj =>
      Finset.mem_Icc.1 (hSsub (hxS j hj))
    set δ : ℤ := (x 1 : ℤ) - x 0 with hδdef
    have hpz : (2 * k * N : ℤ) < p := by exact_mod_cast hlt
    -- every term lies on the integer progression through x 0 and x 1
    have hlin : ∀ j, j < k → (x j : ℤ) = x 0 + j * δ := by
      intro j hj
      have h0 := hbd 0 (by omega)
      have h1 := hbd 1 (by omega)
      have hj' := hbd j hj
      have hcong : (((x j : ℤ) - (x 0 + j * δ) : ℤ) : ZMod p) = 0 := by
        rw [hδdef]
        push_cast
        rw [hxe j hj, hxe 0 (by omega), hxe 1 (by omega)]
        push_cast; ring
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcong
      have hjk : (j : ℤ) ≤ k - 1 := by omega
      have hb1 : |(x j : ℤ) - (x 0 + j * δ)| < p := by
        have e1 : |(x j : ℤ) - x 0| ≤ N := by
          rw [abs_le]; constructor <;> push_cast <;> omega
        have e2 : |δ| ≤ N := by
          rw [abs_le]; constructor <;> omega
        have e3 : |(j : ℤ) * δ| ≤ (k - 1) * N := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ j)]
          have : (0 : ℤ) ≤ |δ| := abs_nonneg _
          have hNn : (0 : ℤ) ≤ N := by positivity
          nlinarith
        have : |(x j : ℤ) - (x 0 + j * δ)| ≤ N + (k - 1) * N := by
          calc |(x j : ℤ) - (x 0 + j * δ)| = |((x j : ℤ) - x 0) - j * δ| := by ring_nf
            _ ≤ |(x j : ℤ) - x 0| + |(j : ℤ) * δ| := abs_sub _ _
            _ ≤ N + (k - 1) * N := by linarith
        have hkN' : (N : ℤ) + (k - 1) * N < p := by
          have : ((k * N + N : ℕ) : ℤ) ≤ (2 * k * N : ℕ) := by exact_mod_cast hkN
          push_cast at this; nlinarith
        linarith
      have := Int.eq_zero_of_abs_lt_dvd hcong hb1
      linarith
    have hδ0 : δ ≠ 0 := by
      intro h0
      apply hd
      have e := hxe 1 (by omega)
      have e0 := hxe 0 (by omega)
      have : ((δ : ℤ) : ZMod p) = d := by
        rw [hδdef]; push_cast; rw [e, e0]; push_cast; ring
      rw [← this, h0]; simp
    rcases lt_or_gt_of_ne hδ0 with hneg | hpos
    · apply no_int_ap k hk S hS (x 0 + (k - 1 : ℕ) * δ) (-δ) (by linarith)
      intro j hj
      refine ⟨x (k - 1 - j), hxS _ (by omega), ?_⟩
      rw [hlin _ (by omega)]
      have c1 : ((k - 1 - j : ℕ) : ℤ) = (k : ℤ) - 1 - j := by omega
      have c2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [c1, c2]
      ring
    · exact no_int_ap k hk S hS (x 0) δ hpos fun j hj => ⟨x j, hxS j hj, hlin j hj⟩
