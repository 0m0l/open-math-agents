import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1

/-! A four-term progression in a length-32 affine pullback maps to one in the original set. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 32 → (S : Set ℕ).IsAPOfLengthFree 4 → S.card ≤ 18

def H2 : Prop :=
  ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 90 → (T : Set ℕ).IsAPOfLengthFree 4 →
    (∀ a d : ℕ, 0 < d → a + 31 * d ≤ 90 →
      ((Finset.Icc 1 32).filter (fun j => a + (j - 1) * d ∈ T)).card ≤ 18) → T.card ≤ 40

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma affine_pullback_free {T : Finset ℕ} (hf : (T : Set ℕ).IsAPOfLengthFree 4)
    (a d : ℕ) (hd : 0 < d) :
    (((Finset.Icc 1 32).filter (fun j => a + (j - 1) * d ∈ T) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
  apply (apFree_iff (by decide : 1 < 4)).2
  rintro ⟨b, e, he, hm⟩
  have hb : 1 ≤ b := by
    have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hm 0 (by decide))).1).1
    simpa using h
  apply (apFree_iff (by decide : 1 < 4)).1 hf
  refine ⟨a + (b - 1) * d, e * d, Nat.mul_pos he hd, fun i hi => ?_⟩
  have h := (Finset.mem_filter.mp (hm i hi)).2
  rw [show b + i * e - 1 = (b - 1) + i * e by omega, Nat.add_mul] at h
  simpa only [Finset.mem_coe, Nat.add_assoc, Nat.mul_assoc] using h

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1.H1 := by
  intro h32 h90 T hT hf
  apply h90 T hT hf
  intro a d hd _
  exact h32 _ (Finset.filter_subset _ _) (affine_pullback_free hf a d hd)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1
