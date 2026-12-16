import OMAReductions.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Characteristic Trichotomy and Independent-Set Cardinality Bounds for VP vs VNP

Refines `wpc-vp-vs-vnp.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` (circuit lower bounds for the explicit
independent-set-count multilinear polynomial family over countable algebraically closed fields `K`)
by unconditionally proving:
1. By `CharP.char_is_prime_or_zero`, every field `K` falls into exactly one of three regimes:
   characteristic `0` (`CharZero K`, `H1`), characteristic `2` (`CharP K 2`, `H2`), or odd prime
   characteristic (`∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ CharP K p`, `H3`).
2. The empty assignment `fun _ => false` always defines an independent set, so every coefficient
   `u n x` satisfies `1 ≤ u n x ≤ 2 ^ (Nat.sqrt n)`.
-/

open OMA.S_wpc_vp_vs_vnp
open scoped Classical

namespace OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma empty_mem_indep_filter (n : ℕ) (x : Fin n → Bool) :
    (fun _ : Fin (Nat.sqrt n) => false) ∈
      Finset.univ.filter (fun y : Fin (Nat.sqrt n) → Bool =>
        ∀ k : Fin n, ∀ hk : k.val < Nat.sqrt n * Nat.sqrt n, x k = true →
          ¬ (y ⟨k.val / Nat.sqrt n, Nat.div_lt_of_lt_mul hk⟩ = true ∧
             y ⟨k.val % Nat.sqrt n, Nat.mod_lt k.val
               (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk)⟩ = true)) := by
  simp

private lemma indep_count_bounds (n : ℕ) (x : Fin n → Bool) :
    let m := Nat.sqrt n
    let c := (Finset.univ.filter fun y : Fin m → Bool =>
      ∀ k : Fin n, ∀ hk : k.val < m * m, x k = true →
        ¬ (y ⟨k.val / m, Nat.div_lt_of_lt_mul hk⟩ = true ∧
           y ⟨k.val % m, Nat.mod_lt k.val
             (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk)⟩ = true)).card
    1 ≤ c ∧ c ≤ 2 ^ m := by
  refine ⟨?_, ?_⟩
  · exact Finset.card_pos.mpr ⟨fun _ => false, empty_mem_indep_filter n x⟩
  · calc
      (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (Nat.sqrt n) → Bool)).card :=
        Finset.card_filter_le _ _
      _ = 2 ^ Nat.sqrt n := by simp

/-- Characteristic-zero countable algebraically closed fields (`CharZero K`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Countable K] [CharZero K],
    let u : (n : ℕ) → (Fin n → Bool) → ℕ := fun n x =>
      let m := Nat.sqrt n
      (Finset.univ.filter fun y : Fin m → Bool =>
        ∀ k : Fin n, ∀ hk : k.val < m * m, x k = true →
          ¬ (y ⟨k.val / m, Nat.div_lt_of_lt_mul hk⟩ = true ∧
             y ⟨k.val % m, Nat.mod_lt k.val
               (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk)⟩ = true)).card
    (∀ n x, 1 ≤ u n x ∧ u n x ≤ 2 ^ Nat.sqrt n) →
    let p : Family K (fun n => Fin n × Bool) := fun n =>
      ∑ x : Fin n → Bool, MvPolynomial.C (u n x : K) * ∏ i, MvPolynomial.X (i, x i)
    ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n ≥ N, ∀ s ≤ n ^ C, ¬ Computes s (p n)

/-- Characteristic-two countable algebraically closed fields (`CharP K 2`). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Countable K] [CharP K 2],
    let u : (n : ℕ) → (Fin n → Bool) → ℕ := fun n x =>
      let m := Nat.sqrt n
      (Finset.univ.filter fun y : Fin m → Bool =>
        ∀ k : Fin n, ∀ hk : k.val < m * m, x k = true →
          ¬ (y ⟨k.val / m, Nat.div_lt_of_lt_mul hk⟩ = true ∧
             y ⟨k.val % m, Nat.mod_lt k.val
               (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk)⟩ = true)).card
    (∀ n x, 1 ≤ u n x ∧ u n x ≤ 2 ^ Nat.sqrt n) →
    let p : Family K (fun n => Fin n × Bool) := fun n =>
      ∑ x : Fin n → Bool, MvPolynomial.C (u n x : K) * ∏ i, MvPolynomial.X (i, x i)
    ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n ≥ N, ∀ s ≤ n ^ C, ¬ Computes s (p n)

/-- Odd prime characteristic countable algebraically closed fields (`CharP K q`, `q.Prime`, `3 ≤ q`). -/
def H3 : Prop :=
  ∀ (q : ℕ), q.Prime → 3 ≤ q →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Countable K] [CharP K q],
      let u : (n : ℕ) → (Fin n → Bool) → ℕ := fun n x =>
        let m := Nat.sqrt n
        (Finset.univ.filter fun y : Fin m → Bool =>
          ∀ k : Fin n, ∀ hk : k.val < m * m, x k = true →
            ¬ (y ⟨k.val / m, Nat.div_lt_of_lt_mul hk⟩ = true ∧
               y ⟨k.val % m, Nat.mod_lt k.val
                 (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk)⟩ = true)).card
      (∀ n x, 1 ≤ u n x ∧ u n x ≤ 2 ^ Nat.sqrt n) →
      let p : Family K (fun n => Fin n × Bool) := fun n =>
        ∑ x : Fin n → Bool, MvPolynomial.C (u n x : K) * ∏ i, MvPolynomial.X (i, x i)
      ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n ≥ N, ∀ s ≤ n ^ C, ¬ Computes s (p n)

theorem main : H1 → H2 → H3 → OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  dsimp only [OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2]
  intro K _ _ _ C hC
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hprime | hzero
  · rcases hprime.eq_two_or_odd with h2eq | hodd
    · have : CharP K 2 := h2eq ▸ (inferInstance : CharP K (ringChar K))
      exact h2 K indep_count_bounds C hC
    · have h3le : 3 ≤ ringChar K := by
        have := hprime.two_le
        omega
      exact h3 (ringChar K) hprime h3le K indep_count_bounds C hC
  · have : CharP K 0 := hzero ▸ (inferInstance : CharP K (ringChar K))
    have : CharZero K := CharP.charP_to_charZero K
    exact h1 K indep_count_bounds C hC

end OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
