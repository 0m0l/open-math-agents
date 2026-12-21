import OMAStatements.S_oeis_a123723
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

open OMA.S_oeis_a123723

private lemma mir (q k : ℕ) (hk : k ≤ 2 * q) : (2 * q - k) ^ 2 ≡ k ^ 2 [MOD 4 * q] :=
  Nat.modEq_iff_dvd.mpr ⟨(k : ℤ) - q, by push_cast [hk]; ring⟩

private lemma fld (q : ℕ) (hq : 0 < q) : squares (4 * q) = (Finset.range (q + 1)).image (fun k => k ^ 2 % (4 * q)) := by
  have sm (j : ℕ) (hj : j < 2 * q) : ∃ t ≤ q, t ^ 2 ≡ j ^ 2 [MOD 4 * q] := by
    by_cases h : j ≤ q
    · exact ⟨j, h, .rfl⟩
    · exact ⟨2 * q - j, by omega, mir q j hj.le⟩
  ext s; unfold squares; simp only [Finset.mem_image, Finset.mem_range]; constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases h : k < 2 * q
    · obtain ⟨t, _, he⟩ := sm k h; exact ⟨t, by omega, he⟩
    · let j := k - 2 * q
      have shf : (j + 2 * q) ^ 2 ≡ j ^ 2 [MOD 4 * q] :=
        Nat.modEq_iff_dvd.mpr ⟨-((j : ℤ) + q), by push_cast; ring⟩
      obtain ⟨t, _, he⟩ := sm j (by dsimp [j]; omega)
      exact ⟨t, by omega, (show k = j + 2 * q by dsimp [j]; omega) ▸ he.trans shf.symm⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, by omega, rfl⟩

private lemma col (u v : ℕ) (hv : 2 ≤ v) (hvu : v ≤ u) :
    ¬Set.InjOn (fun k : ℕ => k ^ 2 % (4 * (u * v))) (Finset.range (u * v + 1)) := fun hi => by
  have hu := Nat.mul_le_mul_left u hv
  have := hi (x₁ := u - v) (x₂ := u + v) (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega))
    (Nat.modEq_iff_dvd.mpr ⟨1, by push_cast [hvu]; ring⟩)
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a123723.main := fun m hm hi hd => by
  classical
  have hr : preceding m ≤ m - 1 := by unfold preceding; simpa using Finset.card_filter_le (Finset.Ico 1 m) qualifies
  obtain ⟨q, he⟩ := hd; have hq : 1 < q := by omega
  have hc := hm.2; rw [he, show (4 * q + 4) / 4 = q + 1 by omega, fld q (by omega)] at hc
  have hi := Finset.card_image_iff.mp (hc.trans (Finset.card_range (q + 1)).symm)
  rw [he, Nat.mul_div_cancel_left _ (by decide)]
  by_contra hn
  obtain ⟨u, v, hu, hv, hue⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hn
  have hu2 : 2 ≤ u := by by_contra! h; rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> simp_all
  have hv2 : 2 ≤ v := by by_contra! h; rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> simp_all
  rcases le_total v u with huv | hvu
  · exact col u v hv2 huv (hue ▸ hi)
  · exact col v u hu2 hvu ((Nat.mul_comm v u).trans hue ▸ hi)
