import OMAReductions.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Reduce coalescence above 25000 to finite certificates at arbitrarily high
crossing levels. This uses Li's frontier criterion (arXiv:2606.17926) in the
window form of Mian and Siddique (arXiv:2609.22298). -/

namespace OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Erdos414

private theorem iterate_grows {n : ℕ} (hn : 0 < n) (i : ℕ) :
    n + i ≤ h^[i] n := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hpos : 0 < h^[i] n := by omega
    have hone : 1 ∈ (h^[i] n).divisors :=
      Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hpos⟩
    have hcard : 0 < (h^[i] n).divisors.card := Finset.card_pos.mpr ⟨1, hone⟩
    rw [Function.iterate_succ_apply']
    change n + (i + 1) ≤ h^[i] n + (h^[i] n).divisors.card
    omega

private theorem crossing {B n : ℕ} (hn : 0 < n) (hnB : n < B) :
    ∃ i : ℕ, h^[i] n < B ∧ B ≤ h (h^[i] n) := by
  have hex : ∃ t : ℕ, B ≤ h^[t] n :=
    ⟨B, (by omega : B ≤ n + B).trans (iterate_grows hn B)⟩
  have ht : B ≤ h^[Nat.find hex] n := Nat.find_spec hex
  have htpos : 0 < Nat.find hex := by
    by_contra ht0
    have hzero : Nat.find hex = 0 := by omega
    have hn' : B ≤ n := by simpa [hzero] using ht
    omega
  let i := Nat.find hex - 1
  have hit : i + 1 = Nat.find hex := by dsimp [i]; omega
  have hlt : i < Nat.find hex := by omega
  have hbefore : h^[i] n < B := lt_of_not_ge (Nat.find_min hex hlt)
  have hafter : B ≤ h (h^[i] n) := by
    rw [← hit, Function.iterate_succ_apply'] at ht
    exact ht
  exact ⟨i, hbefore, hafter⟩

private theorem reaches_certificate
    (hbound : ∀ n : ℕ, 0 < n → n.divisors.card ≤ 2 * Nat.sqrt n)
    {B T x n : ℕ}
    (hcert : ∀ v ∈ Finset.Ico (B - 2 * Nat.sqrt B) B,
      B ≤ h v → ∃ j ∈ Finset.Iic T, h^[j] (h v) = x)
    (hn : 0 < n) (hnB : n < B) : ∃ k : ℕ, h^[k] n = x := by
  obtain ⟨i, hbefore, hafter⟩ := crossing hn hnB
  have hpos : 0 < h^[i] n := by have hgrow := iterate_grows hn i; omega
  have hsqrt := Nat.sqrt_le_sqrt (Nat.le_of_lt hbefore)
  have hupper := hbound (h^[i] n) hpos
  have hnear : B - 2 * Nat.sqrt B ≤ h^[i] n := by
    change B ≤ h^[i] n + (h^[i] n).divisors.card at hafter
    omega
  obtain ⟨j, _, hj⟩ := hcert (h^[i] n) (Finset.mem_Ico.mpr ⟨hnear, hbefore⟩) hafter
  refine ⟨j + (i + 1), ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_succ_apply']
  exact hj

/-- Pair the divisors below the square root with those above it. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n.divisors.card ≤ 2 * Nat.sqrt n

/-- Arbitrarily high levels have a common-future certificate. At each
level only the predecessors in a finite window that cross in their next
step are tested, and the number of further steps is bounded by the certificate. -/
def H2 : Prop :=
  ∀ L : ℕ, ∃ B T x : ℕ, L ≤ B ∧
    ∀ v ∈ Finset.Ico (B - 2 * Nat.sqrt B) B,
      B ≤ h v → ∃ j ∈ Finset.Iic T, h^[j] (h v) = x

theorem main : H1 → H2 → OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hbound hfinite n hn
  obtain ⟨B, T, x, hB, hcert⟩ := hfinite (n + 1)
  obtain ⟨i, hi⟩ := reaches_certificate hbound hcert (by omega : 0 < n) (by omega : n < B)
  obtain ⟨j, hj⟩ := reaches_certificate hbound hcert (by decide : 0 < 1) (by omega : 1 < B)
  exact ⟨i, j, hi.trans hj.symm⟩

end OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
