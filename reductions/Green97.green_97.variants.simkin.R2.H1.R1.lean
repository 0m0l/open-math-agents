import OMAReductions.R_Green97_green_97_variants_simkin_R2
import Mathlib

-- Reduction of Green97.green_97.variants.simkin.R2.H1
-- Credit: @MBimrose
-- Splits the variational counting principle into its three parts in the published proof.
-- Adapted from reductions/Green97.green_97.variants.simkin.R2.lean in lefttosolve2/open-math-agents
-- (Apache-2.0): the set S of entropy scores is copied verbatim from that file.

/-!
`Green97.green_97.variants.simkin.R2.H1` is Simkin's variational counting principle: the
enumeration rate of the `n`-queens configurations is the exponential of the supremum of the
finite-grid entropy scores `S`. The published proof, M. Simkin, "The number of n-queens
configurations", Adv. Math. 427 (2023), Paper No. 109127, arXiv:2107.13460, Theorem 1.1 with
Theorem 2.24 and Section 6, has exactly three parts, and the hypotheses below are those parts:

H1 is the upper bound on the count coming from the entropy of the uniform distribution on the
placements together with the diagonal-pairing identities (Simkin Sections 3--4): for every least
upper bound `s` of `S`, `Q n` is at most `(n exp (s + eps)) ^ n` for all large `n`.
H2 is the lower bound on the count coming from the randomised construction run on a single
explicit queenon (Simkin Section 2 and Section 5): for every `t ∈ S`, `Q n` is at least
`(n exp (t - eps)) ^ n` for all large `n`.
H3 is the existence of the optimal value: `S` has a least upper bound. In the paper this is
`S ≠ ∅` together with the uniform upper certificate of the convex optimisation problem.

Nothing is lost: `main` below proves `R2.H1` from H1, H2 and H3, and the three hypotheses are
independent statements about `S` and `Q`, none of them mentioning the limit.
-/

namespace OMA.R_Green97_green_97_variants_simkin_R2_H1_R1

open Filter Topology

/-- Upper bound on the count at the optimal entropy value: Simkin's entropy upper bound
(arXiv:2107.13460, Sections 3--4), stated as an eventual inequality at the least upper bound
`s` of the score set `S`. -/
def H1 : Prop :=
  let S : Set ℝ := {r | ∃ N : ℕ, 0 < N ∧ ∃ A : Fin N → Fin N → ℝ,
    let f := fun x : ℝ ↦ x * Real.log x
    let d := fun (b : Bool) (k : ℕ) ↦ 1 - (∑ i : Fin N, ∑ j : Fin N,
      if i.val + j.val + 1 = k then A i (if b then j.rev else j) else 0) / N
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = N) ∧ (∀ j, ∑ i, A i j = N) ∧
    (∀ b (k : Fin (2*N+1)), 0 ≤ d b k.val) ∧ r = -3 - (∑ i, ∑ j, f (A i j)) / (N : ℝ)^2 -
      (∑ b : Bool, ∑ k : Fin (2*N), ∫ t in (0:ℝ)..1,
        f ((1-t) * d b k.val + t * d b (k.val+1))) / N}
  ∀ s : ℝ, IsLUB S s → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (Green97.numQueens n : ℝ) ≤ ((n : ℝ) * Real.exp (s + ε)) ^ n

/-- Lower bound on the count at every admissible entropy value: Simkin's randomised
construction (arXiv:2107.13460, Section 2), stated as an eventual inequality for each `t ∈ S`. -/
def H2 : Prop :=
  let S : Set ℝ := {r | ∃ N : ℕ, 0 < N ∧ ∃ A : Fin N → Fin N → ℝ,
    let f := fun x : ℝ ↦ x * Real.log x
    let d := fun (b : Bool) (k : ℕ) ↦ 1 - (∑ i : Fin N, ∑ j : Fin N,
      if i.val + j.val + 1 = k then A i (if b then j.rev else j) else 0) / N
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = N) ∧ (∀ j, ∑ i, A i j = N) ∧
    (∀ b (k : Fin (2*N+1)), 0 ≤ d b k.val) ∧ r = -3 - (∑ i, ∑ j, f (A i j)) / (N : ℝ)^2 -
      (∑ b : Bool, ∑ k : Fin (2*N), ∫ t in (0:ℝ)..1,
        f ((1-t) * d b k.val + t * d b (k.val+1))) / N}
  ∀ t : ℝ, t ∈ S → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ((n : ℝ) * Real.exp (t - ε)) ^ n ≤ (Green97.numQueens n : ℝ)

/-- The score set has a least upper bound: `S` is nonempty (the explicit step density of
Simkin's Claim 6.2) and bounded above (the uniform certificate of the convex programme). -/
def H3 : Prop :=
  let S : Set ℝ := {r | ∃ N : ℕ, 0 < N ∧ ∃ A : Fin N → Fin N → ℝ,
    let f := fun x : ℝ ↦ x * Real.log x
    let d := fun (b : Bool) (k : ℕ) ↦ 1 - (∑ i : Fin N, ∑ j : Fin N,
      if i.val + j.val + 1 = k then A i (if b then j.rev else j) else 0) / N
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = N) ∧ (∀ j, ∑ i, A i j = N) ∧
    (∀ b (k : Fin (2*N+1)), 0 ≤ d b k.val) ∧ r = -3 - (∑ i, ∑ j, f (A i j)) / (N : ℝ)^2 -
      (∑ b : Bool, ∑ k : Fin (2*N), ∫ t in (0:ℝ)..1,
        f ((1-t) * d b k.val + t * d b (k.val+1))) / N}
  ∃ s : ℝ, IsLUB S s

/-- The `n`-th root of `(n * x) ^ n`, divided by `n`, is `x`. -/
lemma root_div (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 ≤ x) :
    (((n : ℝ) * x) ^ n) ^ ((1 : ℝ) / n) / n = x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h0 : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  rw [one_div, Real.pow_rpow_inv_natCast h0 hn.ne']
  field_simp

/-- Rate bounds at one common constant force the enumeration limit. This is the sandwich
argument: the lower bound at every element of `S` gives the limit from below `exp s`, the upper
bound at the least upper bound `s` gives it from above. -/
lemma tendsto_of_rate_bounds (S : Set ℝ) {s : ℝ} (hs : IsLUB S s)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (Green97.numQueens n : ℝ) ≤ ((n : ℝ) * Real.exp (s + ε)) ^ n)
    (hlow : ∀ t : ℝ, t ∈ S → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) * Real.exp (t - ε)) ^ n ≤ (Green97.numQueens n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (Green97.numQueens n : ℝ) ^ ((1 : ℝ) / n) / n) atTop
      (𝓝 (Real.exp s)) := by
  have hne : S.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    have hmem : (s - 1) ∈ upperBounds S := by
      simp [upperBounds, hc]
    have h1 : s ≤ s - 1 := hs.2 hmem
    linarith
  obtain ⟨t₀, ht₀⟩ := hne
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    by_cases ha0 : 0 < a
    · have hex : ∃ t ∈ S, Real.log a < t := by
        by_contra hc
        push_neg at hc
        have hub : s ≤ Real.log a := hs.2 hc
        have hle : Real.exp s ≤ a := by
          calc Real.exp s ≤ Real.exp (Real.log a) := Real.exp_le_exp.mpr hub
            _ = a := Real.exp_log ha0
        exact absurd hle (not_le.mpr ha)
      obtain ⟨t, htS, hta⟩ := hex
      set ε : ℝ := (t - Real.log a) / 3 with hεdef
      have hε : 0 < ε := by rw [hεdef]; linarith
      have hkey : Real.log a < t - ε := by rw [hεdef]; linarith
      have hexp : a < Real.exp (t - ε) := by
        have h1 : Real.exp (Real.log a) < Real.exp (t - ε) := Real.exp_lt_exp.mpr hkey
        rwa [Real.exp_log ha0] at h1
      filter_upwards [eventually_ge_atTop 1, hlow t htS ε hε] with n hn1 hn2
      have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hbase : (0 : ℝ) ≤ (n : ℝ) * Real.exp (t - ε) :=
        mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le
      have h1 : (((n : ℝ) * Real.exp (t - ε)) ^ n) ^ ((1 : ℝ) / n)
          ≤ (Green97.numQueens n : ℝ) ^ ((1 : ℝ) / n) :=
        Real.rpow_le_rpow (pow_nonneg hbase n) hn2 (by positivity)
      have h3 : (((n : ℝ) * Real.exp (t - ε)) ^ n) ^ ((1 : ℝ) / n) / n
          = Real.exp (t - ε) := root_div n (by omega) _ (Real.exp_pos _).le
      calc a < Real.exp (t - ε) := hexp
        _ = (((n : ℝ) * Real.exp (t - ε)) ^ n) ^ ((1 : ℝ) / n) / n := h3.symm
        _ ≤ (Green97.numQueens n : ℝ) ^ ((1 : ℝ) / n) / n :=
            div_le_div_of_nonneg_right h1 hpos.le
    · push_neg at ha0
      filter_upwards [eventually_ge_atTop 1, hlow t₀ ht₀ 1 (by norm_num)] with n hn1 hn2
      have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hb : (0 : ℝ) < ((n : ℝ) * Real.exp (t₀ - 1)) ^ n :=
        pow_pos (mul_pos (by exact_mod_cast hn1) (Real.exp_pos _)) n
      have hQ : (0 : ℝ) < (Green97.numQueens n : ℝ) := lt_of_lt_of_le hb hn2
      have hr : (0 : ℝ) < (Green97.numQueens n : ℝ) ^ ((1 : ℝ) / n) :=
        Real.rpow_pos_of_pos hQ _
      have hfin : (0 : ℝ) < (Green97.numQueens n : ℝ) ^ ((1 : ℝ) / n) / n :=
        div_pos hr hpos
      exact lt_of_le_of_lt ha0 hfin
  · intro b hb
    have hb0 : 0 < b := lt_trans (Real.exp_pos s) hb
    have hlog : s < Real.log b := by
      have h1 : Real.log (Real.exp s) < Real.log b := Real.log_lt_log (Real.exp_pos s) hb
      rwa [Real.log_exp] at h1
    set ε : ℝ := (Real.log b - s) / 3 with hεdef
    have hε : 0 < ε := by rw [hεdef]; linarith
    have hkey : s + ε < Real.log b := by rw [hεdef]; linarith
    have hexp : Real.exp (s + ε) < b := by
      have h1 : Real.exp (s + ε) < Real.exp (Real.log b) := Real.exp_lt_exp.mpr hkey
      rwa [Real.exp_log hb0] at h1
    filter_upwards [eventually_ge_atTop 1, hup ε hε] with n hn1 hn2
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have h1 : (Green97.numQueens n : ℝ) ^ ((1 : ℝ) / n)
        ≤ (((n : ℝ) * Real.exp (s + ε)) ^ n) ^ ((1 : ℝ) / n) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hn2 (by positivity)
    have h3 : (((n : ℝ) * Real.exp (s + ε)) ^ n) ^ ((1 : ℝ) / n) / n
        = Real.exp (s + ε) := root_div n (by omega) _ (Real.exp_pos _).le
    calc (Green97.numQueens n : ℝ) ^ ((1 : ℝ) / n) / n
        ≤ (((n : ℝ) * Real.exp (s + ε)) ^ n) ^ ((1 : ℝ) / n) / n :=
          div_le_div_of_nonneg_right h1 hpos.le
      _ = Real.exp (s + ε) := h3
      _ < b := hexp

theorem main : H1 → H2 → H3 → OMA.R_Green97_green_97_variants_simkin_R2.H1 := by
  intro h1 h2 h3
  dsimp only [H1, H2, H3] at h1 h2 h3
  unfold OMA.R_Green97_green_97_variants_simkin_R2.H1
  dsimp only
  obtain ⟨s, hs⟩ := h3
  exact ⟨s, hs, tendsto_of_rate_bounds _ hs (h1 s hs) h2⟩

end OMA.R_Green97_green_97_variants_simkin_R2_H1_R1
