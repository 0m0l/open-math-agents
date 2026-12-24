import OMAReductions.R_arxiv_2102_02606_R1_H4_R1
import Mathlib

open OMA.S_arxiv_2102_02606 Finset Filter
open scoped ENNReal Topology

theorem OMA.solution : OMA.R_arxiv_2102_02606_R1_H4_R1.H1 := by
  intro N K n g W x h v hg hW hp
  obtain ⟨hb,hr,hs⟩ := hp
  let A (i : ℕ) := if N ≤ i + K then g else min g (W i)
  let F (i : ℕ) := ∑ j ∈ range (i+1), A j
  let S := ∑ i ∈ range N, W i
  have posW : 0 ≤ S := sum_nonneg fun i hi => hW i (mem_range.mp hi)
  have pa (i) (hi : i < N) : 0 ≤ A i := by
    unfold A
    split
    · exact hg
    · exact le_min hg (hW i hi)
  have ua (i) : A i ≤ g := by unfold A; split <;> simp
  have fs (i : ℕ) : F (i+1) = F i + A (i+1) := sum_range_succ _ _
  have fpos (i) (hi : i < N) : 0 ≤ F i :=
    sum_nonneg fun j hj => pa j (lt_of_lt_of_le (mem_range.mp hj) hi)
  have fbound (i) (hi : i < N) : F i ≤ S + K*g := by
    calc
      _ ≤ ∑ j ∈ range N, A j := sum_le_sum_of_subset_of_nonneg
        (range_mono hi) (fun j hj _ => pa j (mem_range.mp hj))
      _ ≤ ∑ j ∈ range N, W j + ∑ j ∈ range N, (if N-K ≤ j then g else 0) := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun j hj => ?_
        have hw := hW j (mem_range.mp hj)
        unfold A
        split <;> split <;> first | omega | exact min_le_right _ _ | linarith [min_le_right g (W j)]
      _ ≤ _ := by
        rw [← sum_filter]
        have e : (range N).filter (fun j => N-K ≤ j) = Ico (N-K) N := by
          ext j
          simp [and_comm]
        rw [e,sum_const,Nat.card_Ico,nsmul_eq_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show N - (N-K) ≤ K by omega)) hg)
  let U := (range n).filter (fun t => g < v t)
  have small : (∑ t ∈ U, W (x t)) ≤ S := by
    have hu : ∀ t ∈ U, t < n ∧ g < v t := fun t ht => by simpa [U] using ht
    have inj : Set.InjOn x U := by
      intro i hi j hj he
      rcases lt_trichotomy i j with hl|hl|hl
      · exact ((hu j hj).2.not_ge (hr i j hl (hu j hj).1.le he)).elim
      · exact hl
      · exact ((hu i hi).2.not_ge (hr j i hl (hu i hi).1.le he.symm)).elim
    rw [← sum_image inj]
    apply sum_le_sum_of_subset_of_nonneg _ (fun j hj _ => hW j (mem_range.mp hj))
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (hb i (hu i hi).1.le).1
  let P (t : ℕ) := 2 * F (x t) - h t * g
  have step (t : ℕ) (ht : t < n) :
      v t ≤ (P t - P (t+1)) + (if g < v t then W (x t) else 0) := by
    have hx := (hb t ht.le).1
    have hw := (hb t ht.le).2.2.2
    have hv : v t ≤ A (x t) + (if g < v t then W (x t) else 0) := by
      split
      · linarith [pa (x t) hx]
      · rw [add_zero]
        unfold A
        split
        · linarith
        · exact le_min (by linarith) hw
    refine hv.trans (add_le_add ?_ le_rfl)
    unfold P
    rcases hs t ht with ⟨he,hm⟩|⟨he,hm,hc⟩
    · rw [he,fs]
      nlinarith [ua (x t),ua (x t + 1), mul_le_mul_of_nonneg_right hm hg]
    · have heq : F (x t) = F (x (t+1)) + A (x t) := by rw [he,fs]
      rw [heq]
      rcases le_or_gt (h t) (h (t+1)) with hl|hl
      · nlinarith [pa (x t) hx, mul_le_mul_of_nonneg_right hl hg]
      have hga : g ≤ A (x t) := by
        unfold A
        split
        · exact le_rfl
        · exact le_min le_rfl ((hc hl).resolve_right (by assumption))
      nlinarith [mul_le_mul_of_nonneg_right hm hg]
  have tot := sum_le_sum (s := range n) fun t ht => step t (mem_range.mp ht)
  rw [sum_add_distrib,sum_range_sub',← sum_filter] at tot
  have endW : W (x n) ≤ S := single_le_sum (f := W)
    (fun j hj => hW j (mem_range.mp hj)) (mem_range.mpr (hb n le_rfl).1)
  change _ ≤ P 0 - P n + ∑ t ∈ U, W (x t) at tot
  unfold P at tot
  rw [sum_range_succ]
  linarith [fbound _ (hb 0 (Nat.zero_le _)).1, fpos _ (hb n le_rfl).1,
    mul_nonneg (hb 0 (Nat.zero_le _)).2.1 hg, mul_le_mul_of_nonneg_right (hb n le_rfl).2.2.1 hg,
    (hb n le_rfl).2.2.2, mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hg]
