import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Universal symmetric-difference local reflection obstruction for members of size at least three in
union-closed counterexamples (mo-514705.R1.H2.R1.H1.R1.H4.R1.H4.R1.H3).

For any S in F with 3 <= S.card, the involution refl X = (X \ S) union (S \ X) negates the trace
excess S.card - 2 * (X cap S).card. Members X with refl X in F cancel in pairs, while any X in F
disjoint from S satisfies refl X = X union S in F by union-closure. Every positive contribution to
the summed trace defect across S must therefore come from members X in F with 1 <= (X cap S).card,
2 * (X cap S).card < S.card, and refl X not in F, each contributing at most S.card - 2.
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3

open Finset

private def refl {m : ℕ} (S X : Finset (Fin m)) : Finset (Fin m) :=
  (X \ S) ∪ (S \ X)

private lemma refl_invol {m : ℕ} (S X : Finset (Fin m)) :
    refl S (refl S X) = X := by
  ext a
  simp only [refl, mem_union, mem_sdiff]
  by_cases haX : a ∈ X <;> by_cases haS : a ∈ S <;> simp [haX, haS]

private lemma refl_inter {m : ℕ} (S X : Finset (Fin m)) :
    refl S X ∩ S = S \ (X ∩ S) := by
  ext a
  simp only [refl, mem_inter, mem_union, mem_sdiff]
  by_cases haX : a ∈ X <;> by_cases haS : a ∈ S <;> simp [haX, haS]

private lemma refl_score {m : ℕ} (S X : Finset (Fin m)) :
    ((S.card : ℤ) - 2 * ((refl S X ∩ S).card : ℤ)) =
      -((S.card : ℤ) - 2 * ((X ∩ S).card : ℤ)) := by
  have hsub : X ∩ S ⊆ S := inter_subset_right
  have hle : (X ∩ S).card ≤ S.card := card_le_card hsub
  have hcard : (refl S X ∩ S).card = S.card - (X ∩ S).card := by
    rw [refl_inter, card_sdiff_of_subset hsub]
  rw [hcard]
  omega

private lemma refl_disjoint_eq_union {m : ℕ} {S X : Finset (Fin m)}
    (hzero : (X ∩ S).card = 0) :
    refl S X = X ∪ S := by
  have hemp : X ∩ S = ∅ := card_eq_zero.mp hzero
  ext a
  simp only [refl, mem_union, mem_sdiff]
  by_cases haX : a ∈ X <;> by_cases haS : a ∈ S
  · have hmem : a ∈ X ∩ S := mem_inter.mpr ⟨haX, haS⟩
    rw [hemp] at hmem
    exact (notMem_empty a hmem).elim
  · simp [haX, haS]
  · simp [haX, haS]
  · simp [haX, haS]

private lemma trace_incidence {m : ℕ} (F : Finset (Finset (Fin m))) (S : Finset (Fin m)) :
    (∑ i ∈ S, ((F.filter (i ∈ ·)).card : ℤ)) = ∑ X ∈ F, ((X ∩ S).card : ℤ) := by
  calc
    _ = ∑ i ∈ S, ∑ X ∈ F, if i ∈ X then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp
    _ = ∑ X ∈ F, ∑ i ∈ S, if i ∈ X then (1 : ℤ) else 0 := sum_comm
    _ = ∑ X ∈ F, ((X ∩ S).card : ℤ) := by
      apply sum_congr rfl
      intro X _
      have h : S.filter (· ∈ X) = X ∩ S := by
        ext a
        simp [and_comm]
      rw [← sum_filter, h]
      simp

lemma prove_h3 : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
  classical
  intro m F S huc hSF hS3 hstrict
  have hdefect : (S.card : ℤ) ≤ ∑ X ∈ F, ((S.card : ℤ) - 2 * ((X ∩ S).card : ℤ)) := by
    have h1 : ∑ _i ∈ S, (1 : ℤ) ≤
        ∑ i ∈ S, ((F.card : ℤ) - 2 * ((F.filter (i ∈ ·)).card : ℤ)) := by
      apply sum_le_sum
      intro i hi
      have hst := hstrict i hi
      omega
    simp only [sum_const, nsmul_eq_mul, mul_one, sum_sub_distrib, ← mul_sum] at h1
    rw [trace_incidence] at h1
    have h2 : ((S.card : ℤ) * (F.card : ℤ) - 2 * ∑ X ∈ F, ((X ∩ S).card : ℤ)) =
        ∑ X ∈ F, ((S.card : ℤ) - 2 * ((X ∩ S).card : ℤ)) := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm (F.card : ℤ)]
    linarith
  let score (X : Finset (Fin m)) : ℤ := (S.card : ℤ) - 2 * ((X ∩ S).card : ℤ)
  let Fsym := F.filter (fun X => refl S X ∈ F)
  let Fasym := F.filter (fun X => refl S X ∉ F)
  have hsplit : (∑ X ∈ F, score X) = (∑ X ∈ Fsym, score X) + (∑ X ∈ Fasym, score X) :=
    (sum_filter_add_sum_filter_not F (fun X => refl S X ∈ F) score).symm
  have hsym_zero : (∑ X ∈ Fsym, score X) = 0 := by
    have himg : Fsym.image (refl S) = Fsym := by
      ext Y
      simp only [Fsym, mem_image, mem_filter]
      constructor
      · rintro ⟨X, ⟨hXF, hrXF⟩, rfl⟩
        exact ⟨hrXF, by rwa [refl_invol]⟩
      · rintro ⟨hYF, hrYF⟩
        exact ⟨refl S Y, ⟨hrYF, by rwa [refl_invol]⟩, refl_invol S Y⟩
    have hinj : Function.Injective (refl S) := by
      intro X₁ X₂ heq
      rw [← refl_invol S X₁, ← refl_invol S X₂, heq]
    have hsum_neg : (∑ X ∈ Fsym, score X) = -(∑ X ∈ Fsym, score X) := by
      calc
        (∑ X ∈ Fsym, score X) = ∑ Y ∈ Fsym.image (refl S), score Y := by rw [himg]
        _ = ∑ X ∈ Fsym, score (refl S X) :=
          sum_image (fun X₁ _ X₂ _ heq => hinj heq)
        _ = ∑ X ∈ Fsym, (-score X) := by
          apply sum_congr rfl
          intro X _
          exact refl_score S X
        _ = -(∑ X ∈ Fsym, score X) := by rw [sum_neg_distrib]
    omega
  let good (X : Finset (Fin m)) : Prop :=
    1 ≤ (X ∩ S).card ∧ 2 * (X ∩ S).card < S.card
  have hasym_le : (∑ X ∈ Fasym, score X) ≤
      ∑ X ∈ Fasym, if good X then ((S.card : ℤ) - 2) else 0 := by
    apply sum_le_sum
    intro X hX
    obtain ⟨hXF, hrX⟩ := mem_filter.mp hX
    by_cases hg : good X
    · rw [if_pos hg]
      obtain ⟨hge1, _⟩ := hg
      dsimp [score]
      omega
    · rw [if_neg hg]
      by_cases h0 : (X ∩ S).card = 0
      · exfalso
        have hun : refl S X = X ∪ S := refl_disjoint_eq_union h0
        exact hrX (hun ▸ huc X hXF S hSF)
      · have hge_half : S.card ≤ 2 * (X ∩ S).card := by
          by_contra hlt
          exact hg ⟨by omega, by omega⟩
        dsimp [score]
        omega
  let W := F.filter (fun X =>
    1 ≤ (X ∩ S).card ∧ 2 * (X ∩ S).card < S.card ∧ (X \ S) ∪ (S \ X) ∉ F)
  have hfilter_eq : Fasym.filter good = W := by
    ext X
    constructor
    · intro h
      obtain ⟨hXa, hg⟩ := mem_filter.mp h
      obtain ⟨hXF, hrX⟩ := mem_filter.mp hXa
      exact mem_filter.mpr ⟨hXF, hg.1, hg.2, hrX⟩
    · intro h
      obtain ⟨hXF, h1, h2, hrX⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hXF, hrX⟩, h1, h2⟩
  have hrhs : (∑ X ∈ Fasym, if good X then ((S.card : ℤ) - 2) else 0) =
      ((S.card : ℤ) - 2) * (W.card : ℤ) := by
    rw [← sum_filter, hfilter_eq, sum_const, nsmul_eq_mul, mul_comm]
  have htot : (S.card : ℤ) ≤ ((S.card : ℤ) - 2) * (W.card : ℤ) := by
    change (S.card : ℤ) ≤ ∑ X ∈ F, score X at hdefect
    linarith
  have hcast : (((S.card - 2) * W.card : ℕ) : ℤ) = ((S.card : ℤ) - 2) * (W.card : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ S.card)]
    norm_num
  rw [← hcast] at htot
  exact Int.ofNat_le.mp htot

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3.prove_h3
