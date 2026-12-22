import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Modulo-3 progression balance reduction for ZMod-p Gowers density increment

Raising `K ≥ 4` (with `A ≥ 1`) forces `48 ≤ N` and ensures all three modulo-3 progressions
(`r + j * 3`, `r ∈ {0, 1, 2}`, `1 ≤ j ≤ (N - r) / 3`) satisfy the length bound (`H1`).
Combined with mod-3 containment and covering (`H2`) and affine image-intersection cardinality (`H3`),
any mod-3 density excess closes immediately, leaving only the mod-3-balanced core (`H4`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R3

def H1 : Prop :=
  ∀ (N s : ℕ) (K A : ℝ), 4 ≤ K → 1 ≤ A → 0 < s → s ≤ N →
    K * Real.log (3 / ((s : ℝ) / (N : ℝ))) ^ A + 1 ≤ Real.log (N : ℝ) →
    48 ≤ N ∧ (N : ℝ) * Real.exp (-K * Real.log (3 / ((s : ℝ) / (N : ℝ))) ^ A) ≤ (((N - 2) / 3 : ℕ) : ℝ)

def H2 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), 6 ≤ N → S ⊆ Finset.Icc 1 N →
    (∀ r ∈ ({0, 1, 2} : Finset ℕ), ∀ j ∈ Finset.Icc 1 ((N - r) / 3), r + j * 3 ∈ Finset.Icc 1 N) ∧
    S.card ≤ (∑ r ∈ Finset.range 3, ((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + j * 3 ∈ S)).card) + 2

def H3 : Prop :=
  ∀ (S : Finset ℕ) (a d M : ℕ), 0 < d →
    ((Finset.Icc 1 M).filter (fun j => a + j * d ∈ S)).card =
      (((Finset.Icc 1 M).image (fun j => a + j * d)) ∩ S).card

def H4 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
  ∃ K A B γ : ℝ, 4 ≤ K ∧ 1 ≤ A ∧ 0 ≤ B ∧ 0 < γ ∧
    ∀ (N p : ℕ) [NeZero p], p.Prime → 48 ≤ N → k ≤ N → 2 * N < p → p ≤ 4 * N →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → 0 < S.card →
        let δ : ℝ := (S.card : ℝ) / (N : ℝ)
        let g : ZMod p → ℝ := fun x =>
          (if x.val ∈ S then (1 : ℝ) else 0) - δ * (if 1 ≤ x.val ∧ x.val ≤ N then 1 else 0)
        S.card ≤ (∑ r ∈ Finset.range 3, ((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + j * 3 ∈ S)).card) + 2 →
        (∀ r ∈ ({0, 1, 2} : Finset ℕ),
          (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + j * 3 ∈ S)).card : ℝ) / (((N - r) / 3 : ℕ) : ℝ) <
            δ * (1 + γ / Real.log (3 / δ) ^ B)) →
        (δ ^ k / (256 * (k : ℝ) ^ 2)) ^ (2 ^ (k - 1)) ≤
          (1 / (p : ℝ) ^ k) * ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
            ∏ ω : Fin (k - 1) → Bool, g (x + ∑ j : Fin (k - 1), if ω j = true then h j else 0) →
        K * Real.log (3 / δ) ^ A + 1 ≤ Real.log (N : ℝ) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧ (∀ j ∈ Finset.Icc 1 M, a + j * d ∈ Finset.Icc 1 N) ∧
          (N : ℝ) * Real.exp (-K * Real.log (3 / δ) ^ A) ≤ (M : ℝ) ∧
          δ * (1 + γ / Real.log (3 / δ) ^ B) ≤
            ((((Finset.Icc 1 M).image (fun j => a + j * d)) ∩ S).card : ℝ) / (M : ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 k hk
  rcases h4 k hk with ⟨K, A, B, γ, hK, hA, hB, hγ, hmain⟩
  refine ⟨K, A, B, γ, by linarith, hA, hB, hγ, ?_⟩
  intro N p _ hp hkN h2Np hp4N S hSsub hSpos δ g hgow hlog
  have hSleN : S.card ≤ N := by simpa using Finset.card_le_card hSsub
  obtain ⟨hN48, hlen2⟩ := h1 N S.card K A hK hA hSpos hSleN hlog
  obtain ⟨hcont, hcov⟩ := h2 N S (by omega) hSsub
  by_cases hmod :
      ∀ r ∈ ({0, 1, 2} : Finset ℕ),
        (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + j * 3 ∈ S)).card : ℝ) / (((N - r) / 3 : ℕ) : ℝ) <
          δ * (1 + γ / Real.log (3 / δ) ^ B)
  · obtain ⟨a, d, M, hd, hM, hinside, hlen, hdens⟩ :=
      hmain N p hp hN48 hkN h2Np hp4N S hSsub hSpos hcov hmod hgow hlog
    refine ⟨a, d, M, hd, hM, hinside, hlen, ?_⟩
    rw [h3 S a d M hd]
    exact hdens
  · push_neg at hmod
    obtain ⟨r, hr, hge⟩ := hmod
    have hrle : r ≤ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      omega
    have hMge : (((N - 2) / 3 : ℕ) : ℝ) ≤ (((N - r) / 3 : ℕ) : ℝ) := by
      exact_mod_cast (show (N - 2) / 3 ≤ (N - r) / 3 by omega)
    exact ⟨r, 3, (N - r) / 3, by omega, by omega, hcont r hr, hlen2.trans hMge, hge⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R3
