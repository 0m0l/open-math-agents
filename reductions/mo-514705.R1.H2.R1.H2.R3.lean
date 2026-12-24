import OMAReductions.R_mo_514705_R1_H2_R1

/-!
For each rank-m monomial, the top member contributes its codimension
to the sum of coordinate excesses. This pays for all negative excess
when the total deficit in that monomial's fiber is at most the codimension.
In particular at most one negative member per positive monomial suffices.
If at most m variables have positive weights, one coordinate makes the
two sums vanish. The remaining cases split at degree one.
The signed fiber calculation follows the averaging in @qtyan0721's parent.
-/

namespace FranklFiber

open Finset

private theorem restrict_layer {α : Type} [DecidableEq α] {S U : Finset α}
    (h : S ⊆ U) (m : ℕ) (c : Finset α → ℝ) :
    (∑ B ∈ S.powersetCard m, c B) =
      ∑ B ∈ U.powersetCard m, if B ⊆ S then c B else 0 := by
  rw [← sum_filter]
  congr 1
  ext B
  simp only [mem_filter,mem_powersetCard]
  exact ⟨fun ⟨hB,hcard⟩ => ⟨⟨hB.trans h,hcard⟩,hB⟩, fun ⟨⟨_,hcard⟩,hB⟩ => ⟨hB,hcard⟩⟩

theorem coordinate_of_nonnegative_fibers {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (U : Finset α) (hU : U.Nonempty) (hsub : ∀ A ∈ F, A ⊆ U)
    (m : ℕ) (c : Finset α → ℝ) (hc : ∀ B, 0 ≤ c B)
    (hf : ∀ B ∈ U.powersetCard m, 0 < c B →
      0 ≤ ∑ A ∈ F, if B ⊆ A then ((A \ B).card : ℝ)-(U \ A).card else 0) :
    ∃ k ∈ U, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  let L (k : α) := ∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B
  let R (k : α) := ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B
  let sign (B A : Finset α) (k : α) : ℝ :=
    if B ⊆ A ∧ k ∉ B then (if k ∈ A then 1 else -1) else 0
  have count (B A : Finset α) (hAU : A ⊆ U) :
      ∑ k ∈ U, sign B A k = if B ⊆ A then ((A \ B).card : ℝ)-(U \ A).card else 0 := by
    by_cases hBA : B ⊆ A
    · rw [if_pos hBA]
      calc
        _ = ∑ k ∈ U, ((if k ∈ A \ B then (1:ℝ) else 0) -
            (if k ∈ U \ A then 1 else 0)) := by
          apply sum_congr rfl
          intro k hk
          by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;>
            first | exact False.elim (hA (hBA hB)) | simp [sign,hBA,hA,hB,hk]
        _ = _ := by
          rw [sum_sub_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
            inter_eq_right.mpr (sdiff_subset.trans hAU),inter_eq_right.mpr sdiff_subset]
          simp
    · simp [sign,hBA]
  have hz (B : Finset α) (hB : B ∈ U.powersetCard m) :
      0 ≤ c B * ∑ A ∈ F, ∑ k ∈ U, sign B A k := by
    by_cases hb : c B = 0
    · simp [hb]
    · apply mul_nonneg (hc B)
      have hrw : (∑ A ∈ F, ∑ k ∈ U, sign B A k) =
          ∑ A ∈ F, if B ⊆ A then ((A \ B).card : ℝ)-(U \ A).card else 0 :=
        sum_congr rfl (fun A hA => count B A (hsub A hA))
      rw [hrw]
      exact hf B hB ((hc B).lt_of_ne' hb)
  have masses (k : α) : R k-L k = ∑ A ∈ F, ∑ B ∈ U.powersetCard m, c B * sign B A k := by
    dsimp [R,L]
    rw [sum_filter,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro A hA
    have hAU := hsub A hA
    by_cases hk : k ∈ A
    · simp only [hk,if_true,not_true_eq_false,if_false,sub_zero]
      rw [restrict_layer ((erase_subset k A).trans hAU) m c]
      apply sum_congr rfl
      intro B _
      by_cases h : B ⊆ A ∧ k ∉ B <;> simp [sign,hk,subset_erase,h]
    · simp only [hk,if_false,not_false_eq_true,if_true,zero_sub]
      rw [restrict_layer hAU m c,← sum_neg_distrib]
      apply sum_congr rfl
      intro B _
      by_cases h : B ⊆ A
      · exact by simp [sign,h,hk,show k ∉ B from fun hb => hk (h hb)]
      · simp [sign,h]
  have htotal : 0 ≤ ∑ k ∈ U, (R k-L k) := by
    calc
      0 ≤ ∑ B ∈ U.powersetCard m, c B * ∑ A ∈ F, ∑ k ∈ U, sign B A k :=
        sum_nonneg hz
      _ = ∑ A ∈ F, ∑ B ∈ U.powersetCard m, ∑ k ∈ U, c B * sign B A k := by
        simp_rw [mul_sum]
        rw [sum_comm]
      _ = ∑ A ∈ F, ∑ k ∈ U, ∑ B ∈ U.powersetCard m, c B * sign B A k :=
        sum_congr rfl (fun _ _ => sum_comm)
      _ = ∑ k ∈ U, ∑ A ∈ F, ∑ B ∈ U.powersetCard m, c B * sign B A k := sum_comm
      _ = _ := sum_congr rfl (fun k _ => (masses k).symm)
  by_contra! h
  have hnegative : (∑ k ∈ U, (R k-L k)) < ∑ _k ∈ U, (0 : ℝ) :=
    sum_lt_sum_of_nonempty hU fun k hk => sub_neg.mpr (h k hk)
  rw [Finset.sum_const_zero] at hnegative
  exact hnegative.not_ge htotal


end FranklFiber

namespace FranklFiber

open Finset

private theorem top_covers_one_fiber {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (U : Finset α) (hUF : U ∈ F) {m : ℕ}
    (B : Finset α) (hB : B ∈ U.powersetCard m)
    (hload : (∑ A ∈ F, if B ⊆ A then (U \ A).card-(A \ B).card else 0) ≤ U.card-m) :
    0 ≤ ∑ A ∈ F, if B ⊆ A then ((A \ B).card : ℝ)-(U \ A).card else 0 := by
  let debt (A : Finset α) := if B ⊆ A then (U \ A).card-(A \ B).card else 0
  let excess (A : Finset α) : ℝ := if B ⊆ A then ((A \ B).card : ℝ)-(U \ A).card else 0
  obtain ⟨hBU,hBm⟩ := mem_powersetCard.mp hB
  have htop : excess U = ((U.card-m : ℕ) : ℝ) := by
    simp [excess,hBU,card_sdiff_of_subset hBU,hBm]
  have debt_top : debt U = 0 := by simp [debt,hBU]
  have hcomp (A : Finset α) : -(debt A : ℝ) ≤ excess A := by
    by_cases hBA : B ⊆ A
    · simp only [debt,excess,hBA,if_true]
      by_cases h : (A \ B).card ≤ (U \ A).card
      · rw [Nat.cast_sub h]
        linarith
      · have hh : (U \ A).card ≤ (A \ B).card := (lt_of_not_ge h).le
        rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero,neg_zero]
        exact sub_nonneg.mpr (by exact_mod_cast hh)
    · simp [debt,excess,hBA]
  have hpart : (∑ A ∈ F.erase U, debt A) ≤ U.card-m := by
    have h := Finset.sum_erase_add F debt hUF
    rw [debt_top,add_zero] at h
    rw [h]
    exact hload
  have hremainder : -((U.card-m : ℕ) : ℝ) ≤ ∑ A ∈ F.erase U, excess A := by
    calc
      _ ≤ -(↑(∑ A ∈ F.erase U, debt A) : ℝ) :=
        neg_le_neg (by exact_mod_cast hpart)
      _ = ∑ A ∈ F.erase U, -(debt A : ℝ) := by rw [Nat.cast_sum,sum_neg_distrib]
      _ ≤ _ := sum_le_sum fun A _ => hcomp A
  change 0 ≤ ∑ A ∈ F, excess A
  rw [← Finset.sum_erase_add F excess hUF,htop]
  linarith

theorem coordinate_of_deficit_budget {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (U : Finset α) (hUF : U ∈ F) (hU : U.Nonempty)
    (hsub : ∀ A ∈ F, A ⊆ U) (m : ℕ) (c : Finset α → ℝ) (hc : ∀ B, 0 ≤ c B)
    (hload : ∀ B ∈ U.powersetCard m, 0 < c B →
      (∑ A ∈ F, if B ⊆ A then (U \ A).card-(A \ B).card else 0) ≤ U.card-m) :
    ∃ k ∈ U, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B :=
  coordinate_of_nonnegative_fibers F U hU hsub m c hc
    (fun B hB hb => top_covers_one_fiber F U hUF B hB (hload B hB hb))

theorem coordinate_of_sparse_low_members {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (U : Finset α) (hUF : U ∈ F) (hU : U.Nonempty)
    (hsub : ∀ A ∈ F, A ⊆ U) (m : ℕ) (c : Finset α → ℝ) (hc : ∀ B, 0 ≤ c B)
    (hsparse : ∀ B ∈ U.powersetCard m, 0 < c B →
      (F.filter (fun A => B ⊆ A ∧ (A \ B).card < (U \ A).card)).card ≤ 1) :
    ∃ k ∈ U, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  apply coordinate_of_deficit_budget F U hUF hU hsub m c hc
  intro B hB hb
  obtain ⟨_,hBm⟩ := mem_powersetCard.mp hB
  let debt (A : Finset α) := if B ⊆ A then (U \ A).card-(A \ B).card else 0
  let D := F.filter (fun A => B ⊆ A ∧ (A \ B).card < (U \ A).card)
  have hz : (∑ A ∈ D, debt A) = ∑ A ∈ F, debt A := by
    apply sum_subset (filter_subset _ _)
    intro A hA hn
    by_cases hBA : B ⊆ A
    · have hnot : ¬ (A \ B).card < (U \ A).card :=
        fun h => hn (mem_filter.mpr ⟨hA,hBA,h⟩)
      simp [debt,hBA,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hnot)]
    · simp [debt,hBA]
  change ∑ A ∈ F, debt A ≤ U.card-m
  rw [← hz]
  calc
    _ ≤ ∑ _A ∈ D, (U.card-m) := by
      apply sum_le_sum
      intro A hA
      obtain ⟨hAF,hBA,_⟩ := mem_filter.mp hA
      have hAU := hsub A hAF
      have hle := card_le_card hBA
      rw [hBm] at hle
      simp only [debt,hBA,if_true,card_sdiff_of_subset hAU]
      omega
    _ = D.card*(U.card-m) := by simp
    _ ≤ _ := by
      simpa only [one_mul] using Nat.mul_le_mul_right (U.card-m) (hsparse B hB hb)


end FranklFiber

namespace FranklFiber

open Finset

theorem coordinate_of_small_support {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (U : Finset α) (hU : U.Nonempty) (hsub : ∀ A ∈ F, A ⊆ U)
    (m : ℕ) (hm : 0 < m) (x : α → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsmall : (U.filter (fun i => 0 < x i)).card ≤ m) :
    ∃ k ∈ U, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) =
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  let T := U.filter (fun i => 0 < x i)
  have pick : ∃ k ∈ U, (T.erase k).card < m := by
    by_cases h : T.Nonempty
    · obtain ⟨k,hk⟩ := h
      refine ⟨k,(mem_filter.mp hk).1,?_⟩
      rw [card_erase_of_mem hk]
      change T.card ≤ m at hsmall
      omega
    · obtain ⟨k,hk⟩ := hU
      have hT := not_nonempty_iff_eq_empty.mp h
      exact ⟨k,hk,by simpa [hT] using hm⟩
  obtain ⟨k,hk,hT⟩ := pick
  have term {B : Finset α} (hB : B ⊆ U) (hBm : B.card=m) (hkB : k ∉ B) :
      ∏ i ∈ B, x i = 0 := by
    by_contra hnonzero
    have Bsub : B ⊆ T.erase k := by
      intro i hi
      have hxi : x i ≠ 0 := fun h => hnonzero (prod_eq_zero hi h)
      have hik : i ≠ k := fun he => hkB (he ▸ hi)
      exact mem_erase.mpr ⟨hik,mem_filter.mpr ⟨hB hi,(hx i).lt_of_ne' hxi⟩⟩
    have h := card_le_card Bsub
    omega
  have left : (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) = 0 := by
    apply sum_eq_zero
    intro A hA
    obtain ⟨hAF,hkA⟩ := mem_filter.mp hA
    apply sum_eq_zero
    intro B hB
    obtain ⟨hBA,hBm⟩ := mem_powersetCard.mp hB
    exact term (hBA.trans (hsub A hAF)) hBm (fun hp => hkA (hBA hp))
  have right : (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i) = 0 := by
    apply sum_eq_zero
    intro A hA
    obtain ⟨hAF,_⟩ := mem_filter.mp hA
    apply sum_eq_zero
    intro B hB
    obtain ⟨hBA,hBm⟩ := mem_powersetCard.mp hB
    exact term (hBA.trans ((erase_subset k A).trans (hsub A hAF))) hBm
      (fun hp => notMem_erase k A (hBA hp))
  exact ⟨k,hk,left.trans right.symm⟩


end FranklFiber

namespace OMA.R_mo_514705_R1_H2_R1_H2_R3

open Finset
open FranklFiber

/-- Linear weights with an overloaded positive monomial. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    m = 1 →
    (∃ U ∈ F, m+4 ≤ U.card ∧ (∀ A ∈ F, A ⊆ U) ∧
      (∃ C ⊆ U, C ∉ F ∧ m+2*(U \ C).card < U.card) ∧
      m < (U.filter (fun i => 0 < x i)).card ∧
      ∃ B ∈ U.powersetCard m, 0 < ∏ i ∈ B, x i ∧
        U.card-m < ∑ A ∈ F, if B ⊆ A then (U \ A).card-(A \ B).card else 0) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∀ i, 0 ≤ x i) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

/-- Higher-degree weights with an overloaded positive monomial. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    1 < m →
    (∃ U ∈ F, m+4 ≤ U.card ∧ (∀ A ∈ F, A ⊆ U) ∧
      (∃ C ⊆ U, C ∉ F ∧ m+2*(U \ C).card < U.card) ∧
      m < (U.filter (fun i => 0 < x i)).card ∧
      ∃ B ∈ U.powersetCard m, 0 < ∏ i ∈ B, x i ∧
        U.card-m < ∑ A ∈ F, if B ⊆ A then (U \ A).card-(A \ B).card else 0) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∀ i, 0 ≤ x i) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

theorem main : H1 → H2 → OMA.R_mo_514705_R1_H2_R1.H2 := by
  intro h1 h2 n m F x hm htop hclosed hsize hx
  obtain ⟨U,hUF,hcard,hsub,hhole⟩ := htop
  have hn : U.Nonempty := card_pos.mp (by omega)
  by_cases hs : (U.filter (fun i => 0 < x i)).card ≤ m
  · obtain ⟨k,_,he⟩ := coordinate_of_small_support F U hn hsub m hm x hx hs
    exact ⟨k,he.le⟩
  let c (B : Finset (Fin n)) := ∏ i ∈ B, x i
  have hc (B : Finset (Fin n)) : 0 ≤ c B := prod_nonneg (fun _ _ => hx _)
  by_cases hl : ∀ B ∈ U.powersetCard m, 0 < c B →
      (∑ A ∈ F, if B ⊆ A then (U \ A).card-(A \ B).card else 0) ≤ U.card-m
  · obtain ⟨k,_,he⟩ := coordinate_of_deficit_budget F U hUF hn hsub m c hc hl
    exact ⟨k,he⟩
  · push Not at hl
    by_cases hm1 : m=1
    · exact h1 n m F x hm1 ⟨U,hUF,hcard,hsub,hhole,by omega,hl⟩ hclosed hsize hx
    · exact h2 n m F x (by omega) ⟨U,hUF,hcard,hsub,hhole,by omega,hl⟩ hclosed hsize hx


end OMA.R_mo_514705_R1_H2_R1_H2_R3
