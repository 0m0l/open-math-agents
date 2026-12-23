import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2_H1_R1
import Mathlib

/-!
Take `T` as the image of the sampled indices under `i ↦ 2 ^ m + i`. All of `T` lies in the
dyadic interval, and the map is injective, so the two counts agree. An arithmetic progression
inside `T` maps under `x ↦ a + d * (x - 2 ^ m)` to an arithmetic progression of the same
length inside `S`, because `0 < d` makes this map injective.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2_H1_R1.H2 := by
  intro k m a d S hd hS
  refine ⟨((Finset.range (2 ^ m)).filter (fun i => a + d * i ∈ S)).image (2 ^ m + ·),
    fun t ht ⟨a', d', hc, he⟩ => ?_, ?_⟩
  · have hge : ∀ x ∈ t, 2 ^ m ≤ x ∧ a + d * (x - 2 ^ m) ∈ S := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (ht hx)
      simpa using (Finset.mem_filter.1 hi).2
    by_contra hk1
    push Not at hk1
    have hA := (hge a' (by rw [he]; exact ⟨0, by exact_mod_cast lt_trans zero_lt_one hk1, by simp⟩)).1
    refine absurd (hS ((fun x => a + d * (x - 2 ^ m)) '' t) (by rintro _ ⟨x, hx, rfl⟩; exact (hge x hx).2) ⟨a + d * (a' - 2 ^ m), d * d', ?_, ?_⟩)
      (not_le.2 hk1)
    · rw [ENat.card_image_of_injOn fun x hx y hy h => by
        have := Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
        have := (hge x hx).1
        have := (hge y hy).1
        omega]
      exact hc
    · have key (n : ℕ) : a + d * (a' + n • d' - 2 ^ m) = a + d * (a' - 2 ^ m) + n • (d * d') := by
        rw [smul_eq_mul, smul_eq_mul, show a' + n * d' - 2 ^ m = a' - 2 ^ m + n * d' by omega]
        ring
      ext y
      rw [he]
      constructor
      · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, (key n).symm⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨_, ⟨n, hn, rfl⟩, key n⟩
  · rw [Finset.filter_true_of_mem (p := fun x => 2 ^ m ≤ x ∧ x < 2 ^ (m + 1)) fun x hx => ?_, Finset.card_image_of_injective _ (add_right_injective _)]
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    have := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    exact ⟨Nat.le_add_right _ _, by rw [pow_succ]; omega⟩
