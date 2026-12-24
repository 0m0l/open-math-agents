import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R2
import Mathlib
open Real

/-!
# Covering [1, N] by q shifted copies of a subset when 2 N (1 + log N) ≤ q |A|

and 2 N (1 + log N) ≤ q |A|, then there are q shifts and a colouring such that every x in
[1, N] satisfies y + N = x + s (c x) for some y in A. The standard greedy covering lemma.

Proof. The hypothesis gives 2 N log N < q |A|. Each x in U ⊆ [1, N] and a in A determine one
shift a + N - x < 2N, so some shift moves at least |U| |A| / (2N) points of U into A + N
(`avg`), and q greedy shifts leave at most N (1 - |A|/(2N))^q < N exp(-log N) = 1 points
(`greedy`, `cover6`). The colouring records which shift works for each x.
-/

namespace OMACoverN

open Finset

/-- Some shift t < 2N moves at least |U| |A| / (2N) points of U into A + N. -/
theorem avg (N : ℕ) (A U : Finset ℕ) (hU : U ⊆ Finset.Icc 1 N) (hA : A ⊆ Finset.Icc 1 N) :
    ∃ t : ℕ, U.card * A.card ≤ (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card * (2 * N) := by
  by_contra h
  push Not at h
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have hU0 : U.card = 0 := by
      rw [card_eq_zero]
      apply subset_empty.mp
      rw [hN] at hU
      simpa using hU
    have h0 := h 0
    rw [hU0] at h0
    simp at h0
  · have hsum : ∑ t ∈ range (2 * N),
        (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card = U.card * A.card := by
      simp_rw [card_filter]
      rw [sum_comm]
      have hx : ∀ x ∈ U, ∑ t ∈ range (2 * N),
          (if ∃ a ∈ A, x + t = a + N then 1 else 0) = A.card := by
        intro x hxU
        have hxb := mem_Icc.mp (hU hxU)
        rw [← card_filter]
        apply card_bij (fun t _ => x + t - N)
        · intro t ht
          obtain ⟨a, ha, e⟩ := (mem_filter.mp ht).2
          rw [show x + t - N = a by omega]
          exact ha
        · intro t ht t' ht' hab
          obtain ⟨a, ha, e⟩ := (mem_filter.mp ht).2
          obtain ⟨a', ha', e'⟩ := (mem_filter.mp ht').2
          have hab' : x + t - N = x + t' - N := hab
          omega
        · intro a ha
          have hab := mem_Icc.mp (hA ha)
          refine ⟨a + N - x, ?_, ?_⟩
          · rw [mem_filter, mem_range]
            exact ⟨by omega, a, ha, by omega⟩
          · show x + (a + N - x) - N = a
            omega
      rw [sum_congr rfl hx]
      simp
    have hlt : ∑ t ∈ range (2 * N),
        (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card * (2 * N)
        < ∑ _t ∈ range (2 * N), U.card * A.card :=
      sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) (fun t _ => h t)
    rw [← sum_mul, hsum, sum_const, card_range, smul_eq_mul, mul_comm]
      at hlt
    exact lt_irrefl _ hlt

/-- Greedy choice of n shifts leaves at most N (1 - |A|/(2N))^n points of [1, N] outside the
union of the shifted copies of A. -/
theorem greedy (N : ℕ) (hN : 0 < N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    ∀ n : ℕ, ∃ t : Fin n → ℕ,
      (((Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card : ℝ)
        ≤ N * (1 - (A.card : ℝ) / (2 * N)) ^ n := by
  intro n
  induction n with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨U, hU⟩ : ∃ U : Finset ℕ,
        U = (Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N) := ⟨_, rfl⟩
    rw [← hU] at ht
    have hUsub : U ⊆ Finset.Icc 1 N := by
      rw [hU]
      exact filter_subset _ _
    obtain ⟨t0, ht0⟩ := avg N A U hUsub hA
    refine ⟨Fin.cons t0 t, ?_⟩
    have hset : (Finset.Icc 1 N).filter
        (fun x => ∀ i : Fin (n + 1), ¬ ∃ a ∈ A, x + (Fin.cons t0 t : Fin (n + 1) → ℕ) i = a + N)
        = U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N) := by
      ext x
      simp only [mem_filter, hU, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      tauto
    rw [hset]
    have hsplit := card_filter_add_card_filter_not (s := U)
      (fun x => ∃ a ∈ A, x + t0 = a + N)
    have hNR : (0 : ℝ) < (N : ℝ) := mod_cast hN
    have hpR : (0 : ℝ) < 2 * (N : ℝ) := by linarith
    have h1 : (U.card : ℝ) * A.card
        ≤ ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ) * (2 * (N : ℝ)) :=
      mod_cast ht0
    have h2 : ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        + ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ) = U.card :=
      mod_cast hsplit
    have hle : (A.card : ℝ) ≤ 2 * (N : ℝ) := by
      have h := card_le_card hA
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h
      have h' : (A.card : ℝ) ≤ N := mod_cast h
      linarith
    have hr0 : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
      rw [sub_nonneg, div_le_one hpR]
      exact hle
    have h3 : ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        ≤ U.card * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := by
      have h4 : (U.card : ℝ) * A.card / (2 * (N : ℝ))
          ≤ ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ) := by
        rw [div_le_iff₀ hpR]
        exact h1
      have h5 : (U.card : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ)))
          = U.card - U.card * A.card / (2 * (N : ℝ)) := by ring
      linarith
    calc ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        ≤ U.card * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := h3
      _ ≤ ((N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ n)
            * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_right ht hr0
      _ = (N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ (n + 1) := by ring

/-- If 2 N log N < q |A| then q shifts, chosen by a colouring, move every point of [1, N]
into A + N. -/
theorem cover6 (N q : ℕ) (A : Finset ℕ) (hN2 : 0 < N) (hA : A ⊆ Finset.Icc 1 N)
    (hq : 2 * (N : ℝ) * log (N : ℝ) < (q : ℝ) * A.card) :
    ∃ (shift : Fin q → ℕ) (color : ℕ → Fin q),
      ∀ x ∈ Finset.Icc 1 N, ∃ y ∈ A, y + N = x + shift (color x) := by
  classical
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := mod_cast hNpos
  have hlog0 : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hNpos)
  have hqA : (0 : ℝ) < (q : ℝ) * A.card := lt_of_le_of_lt (by positivity) hq
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0] at hqA
      simp at hqA
    · exact h0
  have hcle : (A.card : ℝ) ≤ (N : ℝ) := by
    have h := card_le_card hA
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact_mod_cast h
  obtain ⟨t, ht⟩ := greedy N hNpos A hA q
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hρ : log (N : ℝ) < (q : ℝ) * ((A.card : ℝ) / (2 * (N : ℝ))) := by
    rw [← mul_div_assoc, lt_div_iff₀ h2N]
    linarith
  have hr0 : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
    rw [sub_nonneg, div_le_one h2N]
    linarith
  have hpow : (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ q < exp (-log (N : ℝ)) := by
    calc (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ q
        ≤ exp (-((A.card : ℝ) / (2 * (N : ℝ)))) ^ q :=
          pow_le_pow_left₀ hr0
            (by linarith [add_one_le_exp (-((A.card : ℝ) / (2 * (N : ℝ))))]) _
      _ = exp ((q : ℝ) * -((A.card : ℝ) / (2 * (N : ℝ)))) :=
          (exp_nat_mul _ _).symm
      _ < exp (-log (N : ℝ)) := exp_lt_exp.mpr (by linarith)
  have hsmall : (((Finset.Icc 1 N).filter
      (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card : ℝ) < 1 := by
    calc (((Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card : ℝ)
        ≤ (N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ q := ht
      _ < (N : ℝ) * exp (-log (N : ℝ)) := mul_lt_mul_of_pos_left hpow hNR
      _ = 1 := by rw [exp_neg, exp_log hNR, mul_inv_cancel₀ hNR.ne']
  have hzero : ((Finset.Icc 1 N).filter
      (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card = 0 := by
    have h : ((Finset.Icc 1 N).filter
        (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card < 1 :=
      mod_cast hsmall
    omega
  have hall : ∀ x : ℕ, ∃ i : Fin q, x ∈ Finset.Icc 1 N → ∃ y ∈ A, y + N = x + t i := by
    intro x
    by_cases hx : x ∈ Finset.Icc 1 N
    · by_contra hno
      have hmem : x ∈ (Finset.Icc 1 N).filter
          (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N) := by
        rw [mem_filter]
        refine ⟨hx, fun i hi => hno ⟨i, fun _ => ?_⟩⟩
        obtain ⟨a, ha, e⟩ := hi
        exact ⟨a, ha, e.symm⟩
      rw [card_eq_zero] at hzero
      rw [hzero] at hmem
      exact absurd hmem (notMem_empty _)
    · exact ⟨⟨0, hqpos⟩, fun h => absurd h hx⟩
  choose c hc using hall
  exact ⟨t, c, fun x hx => hc x hx⟩

end OMACoverN

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R2.H2 := by
  intro N q hN A hA hq
  have hNR : (0 : ℝ) < (N : ℝ) := mod_cast hN
  obtain ⟨s, c, h⟩ := OMACoverN.cover6 N q A hN hA (by linarith)
  exact ⟨c, s, h⟩
