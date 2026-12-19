import OMAReductions.R_Erdos241_erdos_241_R1_H2_R1

/-!
# Small-Cardinality Discharge (`|A| ≤ 1`) and Parity-Homogeneous vs. Mixed-Parity Split for Erdős Problem 241 (`R1.H2.R1.H2`)

Unconditionally establishes two structural reductions for wide `B₃` subsets `A ⊆ [1, N]` in
`Erdos241.erdos_241.R1.H2.R1.H2`:
1. Any `A` with `A.card ≤ 1` trivially satisfies `(A.card : ℝ) ≤ (1 + ε N) * N^(1/3)` for all
   `N ≥ 1` and `ε N ≥ 0`, restricting attention to `2 ≤ A.card`.
2. Combines nonnegative `o(1)` error envelopes via `max (ε₁ N) (ε₂ N)` (preserving `0 ≤ ε N` and
   `ε =o[atTop] 1`) and splits wide `B₃` sets with `2 ≤ A.card` into:
   - `H1`: parity-homogeneous `B₃` sets (`(∀ a ∈ A, Even a) ∨ (∀ a ∈ A, Odd a)`), which after
     affine halving embed as `B₃` sets in `[1, N / 2]`;
   - `H2`: mixed-parity `B₃` sets (`(∃ a ∈ A, Even a) ∧ (∃ b ∈ A, Odd b)`).
-/

namespace OMA.R_Erdos241_erdos_241_R1_H2_R1_H2_R2

open Filter Finset Asymptotics

private lemma isLittleO_max_one {ε₁ ε₂ : ℕ → ℝ}
    (h1 : ε₁ =o[atTop] (fun _ ↦ (1 : ℝ))) (h2 : ε₂ =o[atTop] (fun _ ↦ (1 : ℝ)))
    (hp1 : ∀ N, 0 ≤ ε₁ N) (hp2 : ∀ N, 0 ≤ ε₂ N) :
    (fun N => max (ε₁ N) (ε₂ N)) =o[atTop] (fun _ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff] at h1 h2 ⊢
  intro c hc
  filter_upwards [h1 hc, h2 hc] with N hN1 hN2
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left (hp1 N))]
  rw [Real.norm_eq_abs, abs_of_nonneg (hp1 N)] at hN1
  rw [Real.norm_eq_abs, abs_of_nonneg (hp2 N)] at hN2
  exact max_le hN1 hN2

/-- Parity-homogeneous wide `B₃` sets (`2 ≤ |A|`, all even or all odd). -/
def H1 : Prop :=
  ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ (∀ N, 0 ≤ ε N) ∧
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N → 2 ≤ A.card →
      (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
        (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) →
      (¬ ∃ L : ℕ, A ⊆ Icc L (L + N / 32)) →
      ((∀ a ∈ A, Even a) ∨ (∀ a ∈ A, Odd a)) →
      (A.card : ℝ) ≤ (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3)

/-- Mixed-parity wide `B₃` sets (`2 ≤ |A|`, containing both an even and an odd element). -/
def H2 : Prop :=
  ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ (∀ N, 0 ≤ ε N) ∧
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N → 2 ≤ A.card →
      (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
        (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) →
      (¬ ∃ L : ℕ, A ⊆ Icc L (L + N / 32)) →
      ((∃ a ∈ A, Even a) ∧ (∃ b ∈ A, Odd b)) →
      (A.card : ℝ) ≤ (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3)

theorem main :
    H1 → H2 → OMA.R_Erdos241_erdos_241_R1_H2_R1.H2 := by
  rintro ⟨ε₁, ho₁, hp₁, hw₁⟩ ⟨ε₂, ho₂, hp₂, hw₂⟩
  refine ⟨fun N => max (ε₁ N) (ε₂ N), isLittleO_max_one ho₁ ho₂ hp₁ hp₂,
    fun N => le_max_of_le_left (hp₁ N), ?_⟩
  filter_upwards [hw₁, hw₂, eventually_ge_atTop 1] with N hN₁ hN₂ hN1 A hsub hB3 hwide
  have hrpow_nonneg : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  by_cases hcard : A.card ≤ 1
  · have hA1 : (A.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hrpow1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow h1N (by norm_num)
    have hε0 : 0 ≤ max (ε₁ N) (ε₂ N) := le_max_of_le_left (hp₁ N)
    nlinarith
  · have h2 : 2 ≤ A.card := by omega
    by_cases hhom : (∀ a ∈ A, Even a) ∨ (∀ a ∈ A, Odd a)
    · have hb := hN₁ A hsub h2 hB3 hwide hhom
      have hle : 1 + ε₁ N ≤ 1 + max (ε₁ N) (ε₂ N) := by linarith [le_max_left (ε₁ N) (ε₂ N)]
      exact hb.trans (mul_le_mul_of_nonneg_right hle hrpow_nonneg)
    · have hmix : (∃ a ∈ A, Even a) ∧ (∃ b ∈ A, Odd b) := by
        rw [not_or] at hhom
        obtain ⟨hnot_even, hnot_odd⟩ := hhom
        push Not at hnot_even hnot_odd
        obtain ⟨b, hbA, hb⟩ := hnot_even
        obtain ⟨a, haA, ha⟩ := hnot_odd
        exact ⟨⟨a, haA, Nat.not_odd_iff_even.mp ha⟩, ⟨b, hbA, Nat.not_even_iff_odd.mp hb⟩⟩
      have hb := hN₂ A hsub h2 hB3 hwide hmix
      have hle : 1 + ε₂ N ≤ 1 + max (ε₁ N) (ε₂ N) := by linarith [le_max_right (ε₁ N) (ε₂ N)]
      exact hb.trans (mul_le_mul_of_nonneg_right hle hrpow_nonneg)

end OMA.R_Erdos241_erdos_241_R1_H2_R1_H2_R2
