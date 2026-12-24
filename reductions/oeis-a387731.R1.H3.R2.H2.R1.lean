import OMAReductions.R_oeis_a387731_R1_H3_R2
import Mathlib

/-!
  Threshold split for H2 of oeis-a387731.R1.H3.R2 at M = 4.
  Computing the first 7 steps gives a(4)=4, a(5)=9, a(6)=8, a(7)=15, a(8)=14,
  a(9)=5, and a(10)=6. Thus n = 2 gives a(2*2+5) = a(9) = 5 (prime) < 6 = a(10),
  witnessing every M ≤ 4. The leftover is every M > 4.
-/

namespace OMA.R_oeis_a387731_R1_H3_R2_H2_R1

open OMA.S_oeis_a387731

private lemma next_above {p q k : ℕ} {t : List ℕ}
    (hnone : ∀ j < p, ¬ ok (p :: q :: t) p q j)
    (hpk : p < k) (hk : ok (p :: q :: t) p q k)
    (hmin : ∀ j < k, p < j → ¬ ok (p :: q :: t) p q j) :
    next (p :: q :: t) = k := by
  classical
  unfold next
  dsimp only
  split_ifs with h
  · exfalso
    obtain ⟨j, hj⟩ := h
    rw [Finset.mem_filter, Finset.mem_range] at hj
    exact hnone j hj.1 hj.2
  · apply le_antisymm
    · exact Nat.sInf_le ⟨hpk, hk⟩
    · refine le_csInf ⟨k, hpk, hk⟩ ?_
      rintro j ⟨hpj, hj⟩
      by_contra hlt
      exact hmin j (by omega) hpj hj

private lemma next_below {p q k : ℕ} {t : List ℕ}
    (hkp : k < p) (hk : ok (p :: q :: t) p q k)
    (hmax : ∀ j < p, k < j → ¬ ok (p :: q :: t) p q j) :
    next (p :: q :: t) = k := by
  classical
  unfold next
  dsimp only
  split_ifs with h
  · apply le_antisymm
    · refine Finset.max'_le _ _ _ ?_
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      by_contra hgt
      exact hmax j hj.1 (by omega) hj.2
    · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkp, hk⟩)
  · exfalso
    exact h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkp, hk⟩⟩

private instance (l : List ℕ) (p q k : ℕ) : Decidable (ok l p q k) := by
  unfold ok
  infer_instance

private lemma hist_1 : hist 1 = [4, 3, 2, 1] := by
  change next [3, 2, 1] :: [3, 2, 1] = [4, 3, 2, 1]
  rw [next_above (k := 4) (by decide) (by decide) (by decide) (by decide)]

private lemma hist_2 : hist 2 = [9, 4, 3, 2, 1] := by
  change next (hist 1) :: hist 1 = [9, 4, 3, 2, 1]
  rw [hist_1, next_above (k := 9) (by decide) (by decide) (by decide) (by decide)]

private lemma hist_3 : hist 3 = [8, 9, 4, 3, 2, 1] := by
  change next (hist 2) :: hist 2 = [8, 9, 4, 3, 2, 1]
  rw [hist_2, next_below (k := 8) (by decide) (by decide) (by decide)]

private lemma hist_4 : hist 4 = [15, 8, 9, 4, 3, 2, 1] := by
  change next (hist 3) :: hist 3 = [15, 8, 9, 4, 3, 2, 1]
  rw [hist_3, next_above (k := 15) (by decide) (by decide) (by decide) (by decide)]

private lemma hist_5 : hist 5 = [14, 15, 8, 9, 4, 3, 2, 1] := by
  change next (hist 4) :: hist 4 = [14, 15, 8, 9, 4, 3, 2, 1]
  rw [hist_4, next_below (k := 14) (by decide) (by decide) (by decide)]

private lemma hist_6 : hist 6 = [5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  change next (hist 5) :: hist 5 = [5, 14, 15, 8, 9, 4, 3, 2, 1]
  rw [hist_5, next_below (k := 5) (by decide) (by decide) (by decide)]

private lemma hist_7 : hist 7 = [6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  change next (hist 6) :: hist 6 = [6, 5, 14, 15, 8, 9, 4, 3, 2, 1]
  rw [hist_6, next_above (k := 6) (by decide) (by decide) (by decide) (by decide)]

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 4 → ∃ n : ℕ,
    M < a (2 * n + 5) ∧ Nat.Prime (a (2 * n + 5)) ∧ a (2 * n + 5) < a (2 * n + 6)

def H2 : Prop :=
  ∀ M : ℕ, 4 < M → ∃ n : ℕ,
    M < a (2 * n + 5) ∧ Nat.Prime (a (2 * n + 5)) ∧ a (2 * n + 5) < a (2 * n + 6)

theorem H1_holds : H1 := by
  intro M hM
  have ha9 : a 9 = 5 := by unfold a; rw [if_neg (by omega), show 9 - 3 = 6 by omega, hist_6]; rfl
  have ha10 : a 10 = 6 := by unfold a; rw [if_neg (by omega), show 10 - 3 = 7 by omega, hist_7]; rfl
  refine ⟨2, ?_, ?_, ?_⟩
  · change M < a 9; rw [ha9]; omega
  · change Nat.Prime (a 9); rw [ha9]; norm_num
  · change a 9 < a 10; rw [ha9, ha10]; omega

theorem main : H1 → H2 → OMA.R_oeis_a387731_R1_H3_R2.H2 := by
  intro h1 h2 M
  rcases Nat.lt_or_ge 4 M with h | h
  · exact h2 M h
  · exact h1 M h

end OMA.R_oeis_a387731_R1_H3_R2_H2_R1
