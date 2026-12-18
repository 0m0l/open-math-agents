import OMAStatements.S_mo_352479
import Mathlib

namespace OMA.MO352479

open CategoryTheory

universe w

variable {C : Type} [Category.{w} C] [Fintype C] [∀ A B : C, Fintype (A ⟶ B)]

def ht (A : C) : ℕ := ∑ D : C, (if 0 < Fintype.card (D ⟶ A) then 1 else 0)

theorem ht_lt (hacyc : ∀ A B : C, Nonempty (A ⟶ B) → Nonempty (B ⟶ A) → A = B) (A B : C)
    (hAB : A ≠ B) (f : A ⟶ B) : ht A < ht B := by
  unfold ht
  apply Finset.sum_lt_sum
  · intro D _
    by_cases hD : 0 < Fintype.card (D ⟶ A)
    · obtain ⟨g⟩ := Fintype.card_pos_iff.mp hD
      have hB : 0 < Fintype.card (D ⟶ B) := Fintype.card_pos_iff.mpr ⟨g ≫ f⟩
      rw [if_pos hD, if_pos hB]
    · rw [if_neg hD]
      exact Nat.zero_le _
  · refine ⟨B, Finset.mem_univ B, ?_⟩
    have h1 : ¬ 0 < Fintype.card (B ⟶ A) :=
      fun h => hAB (hacyc A B ⟨f⟩ (Fintype.card_pos_iff.mp h))
    have h2 : 0 < Fintype.card (B ⟶ B) := Fintype.card_pos_iff.mpr ⟨𝟙 B⟩
    rw [if_neg h1, if_pos h2]
    exact Nat.zero_lt_one

theorem pos (hacyc : ∀ A B : C, Nonempty (A ⟶ B) → Nonempty (B ⟶ A) → A = B)
    (S : Finset C) (v : C → ℝ) (hv : ∃ A ∈ S, v A ≠ 0) :
    0 < ∑ A ∈ S, ∑ B ∈ S, v A * v B *
        (∑ D : C, (Fintype.card (D ⟶ A) : ℝ) * (Fintype.card (D ⟶ B) : ℝ)) := by
  classical
  have key : ∑ A ∈ S, ∑ B ∈ S, v A * v B *
        (∑ D : C, (Fintype.card (D ⟶ A) : ℝ) * (Fintype.card (D ⟶ B) : ℝ)) =
      ∑ D : C, (∑ A ∈ S, v A * (Fintype.card (D ⟶ A) : ℝ)) ^ 2 := by
    calc ∑ A ∈ S, ∑ B ∈ S, v A * v B *
          (∑ D : C, (Fintype.card (D ⟶ A) : ℝ) * (Fintype.card (D ⟶ B) : ℝ))
        = ∑ A ∈ S, ∑ B ∈ S, ∑ D : C,
            (v A * (Fintype.card (D ⟶ A) : ℝ)) * (v B * (Fintype.card (D ⟶ B) : ℝ)) := by
          refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun D _ => by ring)
      _ = ∑ A ∈ S, ∑ D : C, ∑ B ∈ S,
            (v A * (Fintype.card (D ⟶ A) : ℝ)) * (v B * (Fintype.card (D ⟶ B) : ℝ)) :=
          Finset.sum_congr rfl (fun A _ => Finset.sum_comm)
      _ = ∑ D : C, ∑ A ∈ S, ∑ B ∈ S,
            (v A * (Fintype.card (D ⟶ A) : ℝ)) * (v B * (Fintype.card (D ⟶ B) : ℝ)) :=
          Finset.sum_comm
      _ = ∑ D : C, (∑ A ∈ S, v A * (Fintype.card (D ⟶ A) : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl (fun D _ => ?_)
          first
            | (rw [sq, Finset.sum_mul_sum])
            | (rw [sq, Finset.sum_mul]
               exact Finset.sum_congr rfl (fun A _ => by rw [Finset.mul_sum]))
  rw [key]
  obtain ⟨A₁, hA₁S, hvA₁⟩ := hv
  have hT : (S.filter (fun A => v A ≠ 0)).Nonempty :=
    ⟨A₁, Finset.mem_filter.mpr ⟨hA₁S, hvA₁⟩⟩
  obtain ⟨A₀, hA₀T, hmax⟩ := Finset.exists_max_image (S.filter (fun A => v A ≠ 0)) ht hT
  obtain ⟨hA₀S, hvA₀⟩ := Finset.mem_filter.mp hA₀T
  have hsum : ∑ A ∈ S, v A * (Fintype.card (A₀ ⟶ A) : ℝ) =
      v A₀ * (Fintype.card (A₀ ⟶ A₀) : ℝ) := by
    apply Finset.sum_eq_single_of_mem A₀ hA₀S
    intro A hAS hne
    by_cases hvA : v A = 0
    · rw [hvA, zero_mul]
    · have hcard : Fintype.card (A₀ ⟶ A) = 0 := by
        by_contra hc
        obtain ⟨f⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hc)
        have h1 := ht_lt hacyc A₀ A (fun e => hne e.symm) f
        have h2 := hmax A (Finset.mem_filter.mpr ⟨hAS, hvA⟩)
        omega
      rw [hcard, Nat.cast_zero, mul_zero]
  apply Finset.sum_pos'
  · intro D _
    exact sq_nonneg _
  · refine ⟨A₀, Finset.mem_univ _, ?_⟩
    rw [hsum]
    have hpos : (0 : ℝ) < (Fintype.card (A₀ ⟶ A₀) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨𝟙 A₀⟩
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (mul_ne_zero hvA₀ hpos.ne')))

end OMA.MO352479

theorem OMA.solution : type_of% @OMA.S_mo_352479.main := by
  intro C _ _ _ hacyc
  refine ⟨fun A B => Finset.sum_congr rfl (fun D _ => mul_comm _ _), ?_⟩
  intro S v hv
  exact OMA.MO352479.pos hacyc S v hv
