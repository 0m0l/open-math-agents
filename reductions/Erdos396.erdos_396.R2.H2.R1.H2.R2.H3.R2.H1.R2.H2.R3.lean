import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2
import Mathlib

/-!
# Smooth windows on powers of four

The single-offset estimate and the aggregate correlation estimate separate the marginal
prime distribution from the question of how adding more offsets affects the same rows.
At each stage the aggregate estimate gives a choice of offset retaining at least one
sixteenth of the current rows. The resulting reciprocal-density constant is independent
of the slope and prime cutoff. This argument works with the moving square threshold.

The fixed-width marginal and conditional-loss approach in reduction #68672 motivates
the construction. Here the width is arbitrary and only the sum of the remaining
overlaps is constrained.

Credit: @NotoriousPyro.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R3

open Finset
open scoped Classical

/-- If each bad set covers at most seven eighths of the row and the total
overlap satisfies the given correlation bound, some bad set covers at most
fifteen sixteenths of the survivors. -/
private theorem exists_small_overlap {ι α : Type*} [DecidableEq α]
    {R : Finset ι} (hR : R.Nonempty) {N : ℕ} (hN : 0 < N)
    (surv : Finset α) (bad : ι → Finset α)
    (hrow : ∀ i ∈ R, 8 * (bad i).card ≤ 7 * N)
    (havg : 16 * N * (∑ i ∈ R, (surv ∩ bad i).card) ≤
      (16 * (∑ i ∈ R, (bad i).card) + N * R.card) * surv.card) :
    ∃ i ∈ R, 16 * (surv ∩ bad i).card ≤ 15 * surv.card := by
  have hbad : 8 * (∑ i ∈ R, (bad i).card) ≤ R.card * (7 * N) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _i ∈ R, 7 * N := Finset.sum_le_sum hrow
      _ = _ := by simp
  have hcoeff : 16 * (∑ i ∈ R, (bad i).card) + N * R.card ≤ 15 * N * R.card := by
    have hdouble := Nat.mul_le_mul_left 2 hbad
    nlinarith only [hdouble]
  have hupper :
      16 * (∑ i ∈ R, (surv ∩ bad i).card) ≤ R.card * (15 * surv.card) := by
    apply Nat.le_of_mul_le_mul_left (c := N) _ hN
    calc
      _ = 16 * N * (∑ i ∈ R, (surv ∩ bad i).card) := by ring
      _ ≤ (16 * (∑ i ∈ R, (bad i).card) + N * R.card) * surv.card := havg
      _ ≤ (15 * N * R.card) * surv.card := Nat.mul_le_mul_right _ hcoeff
      _ = _ := by ring
  by_contra! hmiss
  have hlower :
      R.card * (15 * surv.card + 1) ≤ 16 * (∑ i ∈ R, (surv ∩ bad i).card) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ _i ∈ R, (15 * surv.card + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => hmiss i hi
  have hpositive := Finset.card_pos.mpr hR
  have hle := hlower.trans hupper
  rw [Nat.mul_add, Nat.mul_one] at hle
  omega


open scoped Classical in
private theorem card_le_pow_mul_survivors (I U : Finset ℕ) (bad : ℕ → Finset ℕ) :
    let S := fun J : Finset ℕ => U.filter fun t => ∀ i ∈ J, t ∉ bad i
    (∀ J ⊆ I, J ≠ I → ∃ i ∈ I \ J, 16 * (S J ∩ bad i).card ≤ 15 * (S J).card) →
      U.card ≤ 16 ^ I.card * (S I).card := by
  intro S h
  have aux : ∀ n : ℕ, ∀ J ⊆ I, (I \ J).card = n →
      (S J).card ≤ 16 ^ n * (S I).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro J hJ hn
      by_cases hfull : J = I
      · subst J
        have hn0 : n = 0 := by simpa using hn.symm
        simp [hn0]
      · obtain ⟨i, hi, hloss⟩ := h J hJ hfull
        have hiI := (mem_sdiff.mp hi).1
        have hJi : insert i J ⊆ I := insert_subset hiI hJ
        have herase : I \ insert i J = (I \ J).erase i := by
          ext x
          simp only [mem_sdiff, mem_insert, mem_erase]
          tauto
        have hsize : (I \ insert i J).card + 1 = (I \ J).card := by
          rw [herase]
          exact card_erase_add_one hi
        have hS : S (insert i J) = S J \ bad i := by
          ext t
          simp only [S, mem_filter, forall_mem_insert, mem_sdiff]
          tauto
        have hs : (S J).card ≤ 16 * (S (insert i J)).card := by
          rw [hS]
          have hsplit := card_sdiff_add_card_inter (S J) (bad i)
          omega
        have hnext := ih (I \ insert i J).card (by omega) (insert i J) hJi rfl
        calc
          (S J).card ≤ 16 * (S (insert i J)).card := hs
          _ ≤ 16 * (16 ^ (I \ insert i J).card * (S I).card) :=
            Nat.mul_le_mul_left 16 hnext
          _ = 16 ^ n * (S I).card := by
            rw [← hn, ← hsize, pow_succ]
            ac_rfl
  simpa [S] using aux I.card ∅ (empty_subset I) (by simp)


/-- For each single offset, a prime larger than the square root of twice the endpoint
eliminates at most seven eighths of the rows on sufficiently large dyadic scales. -/
def H1 : Prop :=
  ∀ k M : ℕ, k + 1 < M → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ i ≤ k,
    8 * ((range (4^m)).filter fun t => ∃ p : ℕ, p.Prime ∧
      p ∣ M*(t+1)-1-i ∧ 2*(M*(t+1)-1) < p^2).card ≤ 7 * 4^m

/-- On arbitrarily large dyadic scales, the average excess loss among the remaining
offsets is at most one sixteenth after conditioning on any subset of offsets. -/
def H2 : Prop :=
  ∀ k M H : ℕ, k + 1 < M → ∃ m ≥ H,
    let N := 4^m
    let I := range (k+1)
    let bad (i : ℕ) := (range N).filter fun t => ∃ p : ℕ, p.Prime ∧
      p ∣ M*(t+1)-1-i ∧ 2*(M*(t+1)-1) < p^2
    ∀ J ⊆ I, J ≠ I →
      let R := I \ J
      let S := (range N).filter fun t => ∀ i ∈ J, t ∉ bad i
      16*N*(∑ i ∈ R, (S ∩ bad i).card) ≤
        (16*(∑ i ∈ R, (bad i).card) + N*R.card)*S.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2.H2 := by
  classical
  intro hsingle hcorr k
  refine ⟨16^(k+1), by positivity, ?_⟩
  intro B M H hM _hPrimes
  obtain ⟨m₀, h₀⟩ := hsingle k M hM
  obtain ⟨m, hm, hbound⟩ := hcorr k M (max m₀ H) hM
  let N : ℕ := 4^m
  let I := range (k+1)
  let U := range N
  let bad (i : ℕ) := U.filter fun t => ∃ p : ℕ, p.Prime ∧
    p ∣ M*(t+1)-1-i ∧ 2*(M*(t+1)-1) < p^2
  let S (J : Finset ℕ) := U.filter fun t => ∀ i ∈ J, t ∉ bad i
  have hsingle' (i : ℕ) (hi : i ∈ I) : 8*(bad i).card ≤ 7*N :=
    h₀ m ((le_max_left _ _).trans hm) i (by simpa [I, Nat.lt_succ_iff] using hi)
  have choice : ∀ J ⊆ I, J ≠ I → ∃ i ∈ I \ J, 16*(S J ∩ bad i).card ≤ 15*(S J).card := by
    intro J hJI hne
    have hR : (I \ J).Nonempty := sdiff_nonempty.mpr (fun h => hne (Subset.antisymm hJI h))
    exact exists_small_overlap hR (by dsimp [N]; positivity : 0 < N) (S J) bad
      (fun i hi => hsingle' i (mem_sdiff.mp hi).1) (hbound J hJI hne)
  have hcard := card_le_pow_mul_survivors I U bad choice
  refine ⟨m, (le_max_right _ _).trans hm, S I, filter_subset _ _, ?_, ?_⟩
  · simpa only [I, U, card_range] using hcard
  · intro t ht p hp _ i hi hd
    by_contra! hlarge
    have ht' := mem_filter.mp ht
    have hmem : i ∈ I := mem_range.mpr (by omega)
    exact ht'.2 i hmem (mem_filter.mpr ⟨ht'.1, p, hp, hd, hlarge⟩)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R3
