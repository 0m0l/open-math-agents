import OMAReductions.R_oeis_a249061_R2
import Mathlib

/-!
# A249061. A finite sieve for triangular offsets

Credit: @pankajarm. Source: https://oeis.org/A249061.
This continues @hafidh561's reduction #162112 and develops its observation
(desk note 750477) that finitely many primes cannot cover all indices.

For every cutoff B, sift the indices 1,...,2 B! by the primes up to B.
Prescribe the index modulo each p² so the shifted triangular number
reduces to n or n+1, whichever avoids p. The square handles division by
two even at p=2. The Chinese remainder theorem and periodicity guarantee
a survivor inside that interval, without assuming any prime values.

The remaining issue is size. At some cutoff the first survivor must
give a value below (B+1)². Conversely, any prime value q gives such a
cutoff B=q-1. No growth bound on the first survivor is claimed here.
-/

namespace OMA.R_oeis_a249061_R2_H2_R1

/-- Simultaneous prescribed residues modulo prime squares. -/
def H1 : Prop :=
  ∀ (B : ℕ) (r : ℕ → ℕ), ∃ k : ℕ, 0 < k ∧ ∀ p : ℕ, p.Prime → p ≤ B → k ≡ r p [MOD p^2]

/-- Local choice that avoids each prime, including 2. -/
def H2 : Prop :=
  ∀ n k p : ℕ, p.Prime → k ≡ (if p ∣ n then 1 else 0) [MOD p^2] →
    ¬ p ∣ n + k * (k+1) / 2

/-- A positive representative in one period preserves every divisibility
test for divisors of M and does not increase the index. -/
def H3 : Prop :=
  ∀ n k M : ℕ, 0 < k → 0 < M → ∃ t ∈ Finset.Icc 1 (2*M), t ≤ k ∧
    ∀ p : ℕ, p ∣ M → (p ∣ n+t*(t+1)/2 ↔ p ∣ n+k*(k+1)/2)

/-- Open size bound for the least surviving index in a finite interval. -/
def H4 : Prop :=
  ∀ n : ℕ, 2499 < n → ∃ B : ℕ,
    let S := (Finset.Icc 1 (2 * Nat.factorial B)).filter fun k =>
      ∀ p ∈ Finset.Icc 2 B, Nat.Prime p → ¬ p ∣ n + k * (k+1) / 2
    let k := if h : S.Nonempty then S.min' h else 0
    n + k * (k+1) / 2 < (B+1)^2

theorem survives (crt : H1) (avoid : H2) (period : H3) (n B : ℕ) :
    ((Finset.Icc 1 (2 * Nat.factorial B)).filter fun k =>
      ∀ p ∈ Finset.Icc 2 B, Nat.Prime p → ¬ p ∣ n + k * (k+1) / 2).Nonempty := by
  obtain ⟨k,hk,hres⟩ := crt B (fun p => if p ∣ n then 1 else 0)
  obtain ⟨t,ht,_,he⟩ := period n k _ hk (Nat.factorial_pos B)
  refine ⟨t, Finset.mem_filter.mpr ⟨ht, ?_⟩⟩
  intro p hp hprime hdiv
  have hle := (Finset.mem_Icc.mp hp).2
  exact avoid n k p hprime (hres p hprime hle)
    ((he p (Nat.dvd_factorial hprime.pos hle)).mp hdiv)

/-- A prime value yields the size test, even if its original index
is outside the chosen interval. -/
theorem size_of_prime_values (period : H3)
    (hit : ∀ n : ℕ, 2499 < n → ∃ k : ℕ, 0 < k ∧ (n + k * (k+1) / 2).Prime) : H4 := by
  intro n hn
  obtain ⟨k,hk,hprime⟩ := hit n hn
  let q := n + k * (k+1) / 2
  let B := q - 1
  have hq : 2 ≤ q := hprime.two_le
  have hb : B+1 = q := by omega
  let S := (Finset.Icc 1 (2 * Nat.factorial B)).filter fun j =>
      ∀ p ∈ Finset.Icc 2 B, Nat.Prime p → ¬ p ∣ n + j * (j+1) / 2
  obtain ⟨t,ht,hle,he⟩ := period n k _ hk (Nat.factorial_pos B)
  have htS : t ∈ S := by
    refine Finset.mem_filter.mpr ⟨ht, ?_⟩
    intro p hp hpr hd
    have hpb := (Finset.mem_Icc.mp hp).2
    have hdiv := (he p (Nat.dvd_factorial hpr.pos hpb)).mp hd
    have heq : p = q := (hprime.eq_one_or_self_of_dvd p hdiv).resolve_left hpr.ne_one
    omega
  have hs : S.Nonempty := ⟨t,htS⟩
  refine ⟨B, ?_⟩
  change let j := if h : S.Nonempty then S.min' h else 0
         n + j * (j+1) / 2 < (B+1)^2
  rw [dif_pos hs, hb]
  have hj := (S.min'_le t htS).trans hle
  have hsq : q < q^2 := by nlinarith
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.div_le_div_right
    (Nat.mul_le_mul hj (Nat.succ_le_succ hj))) n) hsq

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a249061_R2.H2 := by
  intro crt avoid period size n hn
  obtain ⟨B,hB⟩ := size n hn
  have hs := survives crt avoid period n B
  let S := (Finset.Icc 1 (2 * Nat.factorial B)).filter fun j =>
      ∀ p ∈ Finset.Icc 2 B, Nat.Prime p → ¬ p ∣ n + j * (j+1) / 2
  let k := S.min' hs
  have hk : k ∈ S := S.min'_mem hs
  obtain ⟨hrange,hfree⟩ := Finset.mem_filter.mp hk
  refine ⟨k, (Finset.mem_Icc.mp hrange).1, ?_⟩
  let q := n + k * (k+1) / 2
  dsimp only at hB
  rw [dif_pos hs] at hB
  change q < (B+1)^2 at hB
  by_contra hcomp
  have hq : 1 < q := by dsimp [q]; omega
  have hp := Nat.minFac_prime (show q ≠ 1 by omega)
  have hsq : q.minFac^2 ≤ q := Nat.minFac_sq_le_self (by omega) hcomp
  have hle : q.minFac ≤ B := by nlinarith
  exact hfree q.minFac (Finset.mem_Icc.mpr ⟨hp.two_le,hle⟩) hp (Nat.minFac_dvd q)

end OMA.R_oeis_a249061_R2_H2_R1
