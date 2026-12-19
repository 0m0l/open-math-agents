import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R2
import Mathlib

lemma ap4 (A : Finset ℕ) (hfree : (A : Set ℕ).IsAPOfLengthFree 4) (a e : ℕ) (he : 0 < e)
    (h0 : a ∈ A) (h1 : a + e ∈ A) (h2 : a + 2 * e ∈ A) (h3 : a + 3 * e ∈ A) : False := by
  unfold Set.IsAPOfLengthFree at hfree
  have := hfree (t := ((({a, a + e, a + 2 * e, a + 3 * e} : Finset ℕ)) : Set ℕ)) (by
    intro x hx; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption) ?_
  · norm_num at this
  · unfold Set.IsAPOfLength
    refine ⟨a, e, ?_, ?_⟩
    · rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      have : ({a, a + e, a + 2 * e, a + 3 * e} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      rw [this]; rfl
    · ext x
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, by norm_num, by simp⟩
        · exact ⟨1, by norm_num, by simp⟩
        · exact ⟨2, by norm_num, by simp⟩
        · exact ⟨3, by norm_num, by simp⟩
      · rintro ⟨n, hn, rfl⟩
        have : n < 4 := by exact_mod_cast hn
        interval_cases n <;> simp <;> ring_nf <;> simp

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R2.H1 := by
  intro A hfree d s hds
  simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx ⟨h1, h2, h3, h4, h5⟩
  have mem : ∀ y, (y = x ∨ y = x + s ∨ y = x + 2 * s ∨ y = x + d ∨ y = x + d + s ∨ y = x + d + 2 * s) → y ∈ A := by
    rintro y (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hds
  rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ap4 A hfree (x + 0) 1 (by norm_num) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega))
  · exact ap4 A hfree (x + 0) 2 (by norm_num) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega))
  · exact ap4 A hfree (x + 0) 2 (by norm_num) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega))
  · exact ap4 A hfree (x + 0) 1 (by norm_num) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega))
  · exact ap4 A hfree (x + 2) 1 (by norm_num) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega))
  · exact ap4 A hfree (x + 0) 3 (by norm_num) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega))
  · exact ap4 A hfree (x + 0) 2 (by norm_num) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega))
  · exact ap4 A hfree (x + 0) 2 (by norm_num) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega))
  · exact ap4 A hfree (x + 0) 4 (by norm_num) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega))
  · exact ap4 A hfree (x + 0) 2 (by norm_num) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega))
  · exact ap4 A hfree (x + 0) 3 (by norm_num) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega))
  · exact ap4 A hfree (x + 4) 2 (by norm_num) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega)) (mem _ (by omega))
