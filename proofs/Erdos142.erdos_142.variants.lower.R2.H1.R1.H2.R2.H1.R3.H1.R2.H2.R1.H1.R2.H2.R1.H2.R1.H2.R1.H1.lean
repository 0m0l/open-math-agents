import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Forbidden overlaps of two triples

In each of the six exceptional ratios, the two translated three-term progressions contain
an explicit four-term arithmetic progression. Since `A` is free of four-term progressions,
the filtered set is empty.
-/

open Finset

namespace Erdos142TripleOverlap

/-- A finite set is progression-free exactly when it contains no explicit positive-step
arithmetic progression of the given length. -/
lemma ap_free_iff_no_explicit {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, tt⟩
    let f (i : ℕ) := a + i * d
    let T := (range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have zc : T.card = k := by simp [T, card_image_of_injective _ hf]
    have zs : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact tt i (mem_range.1 hi)
    exact hk'.not_ge (hA _ zs ⟨a, d, by simp [zc], hT⟩)
  · intro hno T zs hT
    obtain ⟨a, d, zc, tt⟩ := hT
    have zm (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [tt]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [tt, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.2; simpa using zm 0 (by omega)
      rw [hs] at zc
      exact hk'.ne (by simpa using zc)
    exact (hno ⟨a, d, hd, fun i hi => zs (zm i hi)⟩).elim

end Erdos142TripleOverlap

open Erdos142TripleOverlap

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro A s d hfree hs hratio
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hxA, hxrest⟩ := Finset.mem_filter.mp hx
  obtain ⟨hxs, hx2s, hxd, hxds, hxd2s⟩ := hxrest
  have hno := (ap_free_iff_no_explicit (A := (A : Set ℕ)) (k := 4) (by omega)).mp hfree
  apply hno
  have mem_of_eq : ∀ {y z : ℕ}, z ∈ A → y = z → y ∈ (A : Set ℕ) := by
    intro y z hz hyz
    simpa [hyz] using hz
  rcases hratio with hcase | hcase | hcase | hcase | hcase | hcase
  · subst d
    refine ⟨x, s, hs, fun i hi => ?_⟩
    interval_cases i
    · exact mem_of_eq hxA (by omega)
    · exact mem_of_eq hxs (by omega)
    · exact mem_of_eq hx2s (by omega)
    · exact mem_of_eq hxd2s (by omega)
  · subst d
    refine ⟨x, s, hs, fun i hi => ?_⟩
    interval_cases i
    · exact mem_of_eq hxA (by omega)
    · exact mem_of_eq hxs (by omega)
    · exact mem_of_eq hx2s (by omega)
    · exact mem_of_eq hxds (by omega)
  · subst d
    refine ⟨x, s, hs, fun i hi => ?_⟩
    interval_cases i
    · exact mem_of_eq hxA (by omega)
    · exact mem_of_eq hxs (by omega)
    · exact mem_of_eq hx2s (by omega)
    · exact mem_of_eq hxd (by omega)
  · subst d
    refine ⟨x, 2 * s, by omega, fun i hi => ?_⟩
    interval_cases i
    · exact mem_of_eq hxA (by omega)
    · exact mem_of_eq hx2s (by omega)
    · exact mem_of_eq hxd (by omega)
    · exact mem_of_eq hxd2s (by omega)
  · have hdpos : 0 < d := by omega
    refine ⟨x, d, hdpos, fun i hi => ?_⟩
    interval_cases i
    · exact mem_of_eq hxA (by omega)
    · exact mem_of_eq hxd (by omega)
    · exact mem_of_eq hxs (by omega)
    · exact mem_of_eq hxds (by omega)
  · have hqpos : 0 < d - s := by omega
    refine ⟨x + s, d - s, hqpos, fun i hi => ?_⟩
    interval_cases i
    · exact mem_of_eq hxs (by omega)
    · exact mem_of_eq hxd (by omega)
    · exact mem_of_eq hx2s (by omega)
    · exact mem_of_eq hxds (by omega)
