import OMAReductions.R_Erdos30_erdos_30_R3_H2_R2
import Mathlib

-- Credit: @cngilliland
/-
# Inverse Sidon increments from two one-sided averages

Subtract the linear trend at the base rank M. H1 bounds a forward average
of the residual from below by its initial value. H2 bounds the same
average from above using a later endpoint, with a choice of two adjacent
alignments. The two estimates concern different directions and neither
requires a pointwise estimate at any of the interior ranks.

A window of length t yields two jumps of lengths 3t and 3t+1. All lengths
at least (3t)^2 can be assembled from them. Thus we need averages at only
one shorter scale per base rank, and we incur no rounding error in the
resulting lower bound. Both estimates remain conjectural.
-/

namespace OMA.R_Erdos30_erdos_30_R3_H2_R2_H2_R1

open Filter

def H1 : Prop :=
  let W := fun m : ℕ => sInf {size : ℕ | m ≤ Erdos30.h size}
  ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 4 → ∃ N : ℕ, ∀ M ≥ N,
    let t := ⌊(M : ℝ) ^ θ / 3⌋₊
    let F := fun i : ℕ => (W i : ℝ) - (M : ℝ) * i
    ∀ x : ℕ, M ≤ x → x ≤ 2 * M →
      (t : ℝ) * F x ≤ ∑ i ∈ Finset.range t, F (x + t + i)

def H2 : Prop :=
  let W := fun m : ℕ => sInf {size : ℕ | m ≤ Erdos30.h size}
  ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 4 → ∃ N : ℕ, ∀ M ≥ N,
    let t := ⌊(M : ℝ) ^ θ / 3⌋₊
    let F := fun i : ℕ => (W i : ℝ) - (M : ℝ) * i
    ∀ x : ℕ, M ≤ x → x ≤ 2 * M → ∀ b : ℕ, b ≤ 1 →
      (∑ i ∈ Finset.range t, F (x + t + i)) ≤ (t : ℝ) * F (x + 3 * t + b)

private theorem two_lengths {a d : ℕ} (ha : 0 < a) (hd : a * a ≤ d) :
    ∃ u v : ℕ, d = u * a + v * (a + 1) := by
  have hq : a ≤ d / a := (Nat.le_div_iff_mul_le ha).2 hd
  have hv : d % a ≤ d / a := (Nat.mod_lt d ha).le.trans hq
  refine ⟨d / a - d % a, d % a, ?_⟩
  calc
    d = d % a + a * (d / a) := (Nat.mod_add_div d a).symm
    _ = d % a + a * (d / a - d % a + d % a) := by rw [Nat.sub_add_cancel hv]
    _ = _ := by ring

private theorem march (F : ℕ → ℝ) {M a : ℕ}
    (step : ∀ x : ℕ, M ≤ x → x ≤ 2 * M → F x ≤ F (x+a))
    (x u : ℕ) (lo : M ≤ x) (hi : x + u*a ≤ 2*M) : F x ≤ F (x + u*a) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at hi ⊢
    exact (ih (by omega)).trans (step (x+u*a) (by omega) (by omega))

private theorem span_bound (F : ℕ → ℝ) {M t d : ℕ}
    (ht : 0 < t) (hd : 3*t * (3*t) ≤ d) (hm : d ≤ M)
    (front : ∀ x : ℕ, M ≤ x → x ≤ 2*M →
      (t : ℝ) * F x ≤ ∑ i ∈ Finset.range t, F (x + t + i))
    (back : ∀ x : ℕ, M ≤ x → x ≤ 2*M → ∀ b : ℕ, b ≤ 1 →
      (∑ i ∈ Finset.range t, F (x + t + i)) ≤ (t : ℝ) * F (x + 3*t + b)) :
    F M ≤ F (M + d) := by
  have jump (b : ℕ) (hb : b ≤ 1) (x : ℕ) (lo : M ≤ x) (hi : x ≤ 2*M) :
      F x ≤ F (x + (3*t + b)) := by
    rw [← Nat.add_assoc]
    exact le_of_mul_le_mul_left ((front x lo hi).trans (back x lo hi b hb))
      (by positivity : (0 : ℝ) < t)
  obtain ⟨u, v, huv⟩ := two_lengths (by omega) hd
  rw [huv, ← Nat.add_assoc]
  have step := jump 0 (by decide)
  simp only [Nat.add_zero] at step
  exact (march F step M u le_rfl (by omega)).trans
    (march F (jump 1 (by decide)) _ v (by omega) (by omega))

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3_H2_R2.H2 := by
  intro h₁ h₂ e he he'
  let W := fun m : ℕ => sInf {size : ℕ | m ≤ Erdos30.h size}
  have hp : 0 < e/2 := by positivity
  have hq : e/2 ≤ 1/4 := by linarith
  obtain ⟨A, front⟩ := h₁ (e/2) hp hq
  obtain ⟨B, back⟩ := h₂ (e/2) hp hq
  have grows : Tendsto (fun m : ℕ => (m : ℝ) ^ (e/2)) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  obtain ⟨C, large⟩ := eventually_atTop.mp (grows.eventually_ge_atTop 3)
  refine ⟨max 1 (max A (max B C)), fun M hM => ?_⟩
  let t := ⌊(M : ℝ) ^ (e/2) / 3⌋₊
  let d := ⌈(M : ℝ) ^ e⌉₊
  have one : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have pos : (0 : ℝ) < M := by linarith
  have ht : 0 < t := by
    have h := large M (by omega)
    exact Nat.floor_pos.mpr (by linarith)
  have hceil : (M : ℝ) ^ e ≤ d := Nat.le_ceil _
  have hd : 3*t * (3*t) ≤ d := by
    have tf : (t : ℝ) ≤ (M : ℝ) ^ (e/2) / 3 :=
      Nat.floor_le (by positivity)
    have small : 3 * (t : ℝ) ≤ (M : ℝ) ^ (e/2) := by linarith
    have bound := mul_self_le_mul_self (by positivity) small
    rw [← Real.rpow_add pos, add_halves] at bound
    exact_mod_cast bound.trans hceil
  have hm : d ≤ M := by
    apply Nat.ceil_le.mpr
    exact (Real.rpow_le_rpow_of_exponent_le one (show e ≤ 1 by linarith)).trans_eq
      (Real.rpow_one _)
  let F := fun i : ℕ => (W i : ℝ) - (M : ℝ) * i
  have h := span_bound F ht hd hm (front M (by omega)) (back M (by omega))
  change (W M : ℝ) + (M : ℝ) ^ (1 + e) ≤ (W (M + d) : ℝ)
  dsimp only [F] at h
  rw [Nat.cast_add] at h
  rw [Real.rpow_add pos, Real.rpow_one]
  linarith [mul_le_mul_of_nonneg_left hceil pos.le]

end OMA.R_Erdos30_erdos_30_R3_H2_R2_H2_R1

