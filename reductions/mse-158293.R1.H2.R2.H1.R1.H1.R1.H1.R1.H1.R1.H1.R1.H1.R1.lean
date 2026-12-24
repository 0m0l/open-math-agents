import OMAReductions.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Discrete Parseval and dyadic harmonic-stripping reduction for collision energy on `0` modulo `16`.

For `m = n + 4`, every residue `r < 2 ^ (n + 4)` with `r % 16 = 0` has the form `16 * q` with
`q < 2 ^ n`, and every visit `u k % 2 ^ (n + 4) = 16 * q` lies in the filtered index set
`S K = (range K).filter (fun k => u k % 16 = 0)` where `u k / 2 ^ (n + 4) = (u k / 16) / 2 ^ n`.
Discrete Fourier orthogonality on `ℤ / 2 ^ n ℤ` expresses the normalized collision energy on
`0` modulo `16` exactly as `16 * (S K).card ^ 2` plus `16` times the sum of squared cosine and sine
dyadic Weyl sums over `1 ≤ h < 2 ^ n`. Dividing out powers of `2` reduces every harmonic
`1 ≤ h < 2 ^ n` at level `n + 4` to an odd harmonic `q < 2 ^ (s - 4)` at some level `5 ≤ s ≤ n + 4`.

`H1` : exact discrete Parseval identity for `0` modulo `16` residue collision counts.
`H2` : vanishing of `0` modulo `16` dyadic cosine Weyl sums at odd harmonics `q < 2 ^ (s - 4)`.
`H3` : vanishing of `0` modulo `16` dyadic sine Weyl sums at odd harmonics `q < 2 ^ (s - 4)`.
-/

namespace OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.S_mse_158293 Filter Topology Finset

/-- Discrete Parseval identity for residue collision counts of the orbit on `0` modulo `16`. -/
def H1 : Prop := ∀ n K : ℕ,
  ((2 ^ (n + 4) : ℕ) : ℝ) *
    (∑ r ∈ (range (2 ^ (n + 4))).filter (fun r => r % 16 = 0),
      (((range K).filter fun k => u k % 2 ^ (n + 4) = r).card : ℝ) ^ 2) =
    16 * (((range K).filter fun k => u k % 16 = 0).card : ℝ) ^ 2 +
      16 * ∑ h ∈ Ico (1 : ℕ) (2 ^ n),
        ((∑ k ∈ (range K).filter (fun k => u k % 16 = 0),
            Real.cos (2 * Real.pi * (h : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 4)))) ^ 2 +
         (∑ k ∈ (range K).filter (fun k => u k % 16 = 0),
            Real.sin (2 * Real.pi * (h : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 4)))) ^ 2)

/-- Dyadic cosine Weyl sums of the orbit restricted to `0` modulo `16` vanish at odd harmonics. -/
def H2 : Prop := ∀ s q : ℕ, 5 ≤ s → q < 2 ^ (s - 4) → q % 2 = 1 →
  Tendsto (fun K : ℕ =>
    (∑ k ∈ (range K).filter (fun k => u k % 16 = 0),
      Real.cos (2 * Real.pi * (q : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ s))) / (K : ℝ))
    atTop (𝓝 0)

/-- Dyadic sine Weyl sums of the orbit restricted to `0` modulo `16` vanish at odd harmonics. -/
def H3 : Prop := ∀ s q : ℕ, 5 ≤ s → q < 2 ^ (s - 4) → q % 2 = 1 →
  Tendsto (fun K : ℕ =>
    (∑ k ∈ (range K).filter (fun k => u k % 16 = 0),
      Real.sin (2 * Real.pi * (q : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ s))) / (K : ℝ))
    atTop (𝓝 0)

private lemma angle_double (n h k : ℕ) :
    2 * Real.pi * ((2 * h : ℕ) : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 1 + 4)) =
      2 * Real.pi * (h : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 4)) := by
  have hp : (2 : ℝ) ^ (n + 1 + 4) = 2 * (2 : ℝ) ^ (n + 4) := by
    rw [show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ]
    ring
  rw [hp]
  have h2 : (2 : ℝ) ^ (n + 4) ≠ 0 := by positivity
  push_cast
  field_simp

private lemma harmonic_tendsto (trig : ℝ → ℝ)
    (hodd : ∀ s q : ℕ, 5 ≤ s → q < 2 ^ (s - 4) → q % 2 = 1 →
      Tendsto (fun K : ℕ =>
        (∑ k ∈ (range K).filter (fun k => u k % 16 = 0),
          trig (2 * Real.pi * (q : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ s))) / (K : ℝ))
        atTop (𝓝 0)) :
    ∀ n h : ℕ, h ∈ Ico (1 : ℕ) (2 ^ n) →
      Tendsto (fun K : ℕ =>
        (∑ k ∈ (range K).filter (fun k => u k % 16 = 0),
          trig (2 * Real.pi * (h : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 4)))) / (K : ℝ))
        atTop (𝓝 0) := by
  intro n
  induction n with
  | zero =>
    intro h hh
    simp at hh
  | succ n ih =>
    intro h hh
    obtain ⟨hh1, hh2⟩ := mem_Ico.mp hh
    by_cases he : h % 2 = 0
    · set h' : ℕ := h / 2
      have hh_eq : 2 * h' = h := by omega
      have hh'_mem : h' ∈ Ico (1 : ℕ) (2 ^ n) := by
        rw [mem_Ico]
        rw [pow_succ] at hh2
        omega
      refine (ih h' hh'_mem).congr fun K => ?_
      congr 1
      apply sum_congr rfl
      intro k _
      rw [← hh_eq, angle_double n h' k]
    · have hmod1 : h % 2 = 1 := by omega
      have hs5 : 5 ≤ n + 1 + 4 := by omega
      have hsub4 : n + 1 + 4 - 4 = n + 1 := by omega
      exact hodd (n + 1 + 4) h hs5 (by rwa [hsub4]) hmod1

theorem main : H1 → H2 → H3 → OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3
  refine ⟨17, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
  have hterm : ∀ h ∈ Ico (1 : ℕ) (2 ^ n),
      Tendsto (fun K : ℕ =>
        (((∑ k ∈ (range K).filter (fun k => u k % 16 = 0),
            Real.cos (2 * Real.pi * (h : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 4)))) / (K : ℝ)) ^ 2 +
         ((∑ k ∈ (range K).filter (fun k => u k % 16 = 0),
            Real.sin (2 * Real.pi * (h : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 4)))) / (K : ℝ)) ^ 2))
        atTop (𝓝 0) := by
    intro h hh
    have hc := (harmonic_tendsto Real.cos h2 n h hh).pow 2
    have hs := (harmonic_tendsto Real.sin h3 n h hh).pow 2
    simpa using hc.add hs
  have hsum_zero :
      Tendsto (fun K : ℕ =>
        16 * ∑ h ∈ Ico (1 : ℕ) (2 ^ n),
          (((∑ k ∈ (range K).filter (fun k => u k % 16 = 0),
              Real.cos (2 * Real.pi * (h : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 4)))) / (K : ℝ)) ^ 2 +
           ((∑ k ∈ (range K).filter (fun k => u k % 16 = 0),
              Real.sin (2 * Real.pi * (h : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 4)))) / (K : ℝ)) ^ 2))
        atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (Ico (1 : ℕ) (2 ^ n)) hterm).const_mul 16
  have hev := hsum_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hev, eventually_ge_atTop 1] with K hKlt hK1
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hKsq_pos : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKpos
  have hweyl_rewrite :
      16 * ∑ h ∈ Ico (1 : ℕ) (2 ^ n),
        (((∑ k ∈ (range K).filter (fun k => u k % 16 = 0),
            Real.cos (2 * Real.pi * (h : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 4)))) / (K : ℝ)) ^ 2 +
         ((∑ k ∈ (range K).filter (fun k => u k % 16 = 0),
            Real.sin (2 * Real.pi * (h : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 4)))) / (K : ℝ)) ^ 2) =
      (16 * ∑ h ∈ Ico (1 : ℕ) (2 ^ n),
        ((∑ k ∈ (range K).filter (fun k => u k % 16 = 0),
            Real.cos (2 * Real.pi * (h : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 4)))) ^ 2 +
         (∑ k ∈ (range K).filter (fun k => u k % 16 = 0),
            Real.sin (2 * Real.pi * (h : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 4)))) ^ 2)) /
        (K : ℝ) ^ 2 := by
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    apply sum_congr rfl
    intro h _
    ring
  rw [hweyl_rewrite, div_lt_iff₀ hKsq_pos, one_mul] at hKlt
  have hcard_le : (((range K).filter fun k => u k % 16 = 0).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (card_filter_le (range K) (fun k => u k % 16 = 0)).trans (by rw [card_range])
  have hcard_sq : (((range K).filter fun k => u k % 16 = 0).card : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2
  rw [h1 n K]
  linarith

end OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
