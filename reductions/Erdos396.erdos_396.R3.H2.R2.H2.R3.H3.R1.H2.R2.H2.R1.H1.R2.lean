import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1

import Mathlib

/-!
# Coprime small-base elimination and large-prime carry cutoff

For n = B!^(k+1)(u+1) - 1 with u < T, every prime p > B is coprime to the
progression modulus A = B!^(k+1). Because multiplication by A permutes residue
classes modulo p^(2r+1), the number of indices u < T having a shift divisor p
with p^(2r+1) ≤ T and no base-p carry in n + n is bounded uniformly in A.
Choosing r = floor(log2(4C(k+1)(floor(log2 T) + 1))) + 1 absorbs every prime
satisfying p^(2r+1) ≤ T into a fraction of density at most 1/(2C).

At the upper end, any prime p > B with n < p^2 and p^2 ≤ 2n satisfies
p^2 ≤ 2(n mod p^2) directly at exponent j = 2. Together these cuts reduce the
carry problem to square-root smoothness plus the intermediate prime band
T < p^(2r+1) and p^2 ≤ n.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1_H1_R2

private theorem coprime_factorial_pow {B k p : ℕ} (hp : p.Prime) (hBp : B < p) :
    Nat.Coprime (B.factorial ^ (k + 1)) p := by
  have hndvd : ¬ p ∣ B.factorial := by
    intro hdvd
    exact (hp.dvd_factorial.mp hdvd).not_gt hBp
  exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_left (k + 1)

private theorem k_succ_lt_modulus {B k : ℕ} (hk2 : 2 ≤ k) (hBk : k + 1 ≤ B) :
    k + 1 < B.factorial ^ (k + 1) := by
  have hBfac : B ≤ B.factorial := Nat.self_le_factorial B
  have hpow : B.factorial ^ 2 ≤ B.factorial ^ (k + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

/-- Coprime arithmetic-progression bound for shift divisors with no base-p carry in n + n. -/
def H1 : Prop :=
  ∀ (A k T r L : ℕ), k + 1 < A → T < 2 ^ L →
    ∀ E : Finset ℕ, E ⊆ Finset.range T →
    (∀ u ∈ E, ∃ p i : ℕ, i ≤ k ∧ 3 ≤ p ∧ k < p ∧ Nat.Coprime A p ∧ p ^ (2 * r + 1) ≤ T ∧
      p ∣ A * (u + 1) - 1 - i ∧ ∀ j : ℕ, 1 ≤ j → 2 * ((A * (u + 1) - 1) % p ^ j) < p ^ j) →
    2 ^ r * E.card ≤ 2 * (k + 1) * L * T

/-- Square-root smoothness and intermediate-band carries for T < p^(2r+1) and p^2 ≤ n. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, max K 2 ≤ k ∧ ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ Finset.range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        let L := Nat.log 2 T + 1
        let r := Nat.log 2 (4 * C * (k + 1) * L) + 1
        (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i → p ^ 2 ≤ 2 * n) ∧
        (∀ p : ℕ, p.Prime → B < p → T < p ^ (2 * r + 1) → p ^ 2 ≤ n → ∀ i ≤ k, p ∣ n - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1.H1 := by
  classical
  intro hlow hmid K
  obtain ⟨k, hkge, C, hC2, hB⟩ := hmid K
  have hk2 : 2 ≤ k := le_trans (le_max_right K 2) hkge
  refine ⟨k, hkge, 2 * C, by omega, ?_⟩
  intro B₀
  obtain ⟨B, hBge, hT⟩ := hB B₀
  have hBk : k + 1 ≤ B := le_trans (le_max_right B₀ (k + 1)) hBge
  refine ⟨B, hBge, ?_⟩
  intro T₀
  obtain ⟨T, hTge, S, hST, hScard, hSgood⟩ := hT T₀
  let A := B.factorial ^ (k + 1)
  let L := Nat.log 2 T + 1
  let r := Nat.log 2 (4 * C * (k + 1) * L) + 1
  let E := S.filter (fun u =>
    let n := A * (u + 1) - 1
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ (2 * r + 1) ≤ T ∧ ∃ i ≤ k, p ∣ n - i ∧
      ∀ j : ℕ, 1 ≤ j → 2 * (n % p ^ j) < p ^ j)
  have hES : E ⊆ S := Finset.filter_subset _ _
  have hAgt : k + 1 < A := k_succ_lt_modulus hk2 hBk
  have hTL : T < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) T
  have hbad : ∀ u ∈ E, ∃ p i : ℕ, i ≤ k ∧ 3 ≤ p ∧ k < p ∧ Nat.Coprime A p ∧
      p ^ (2 * r + 1) ≤ T ∧ p ∣ A * (u + 1) - 1 - i ∧
      ∀ j : ℕ, 1 ≤ j → 2 * ((A * (u + 1) - 1) % p ^ j) < p ^ j := by
    intro u hu
    obtain ⟨_, p, hp, hBp, hsmall, i, hik, hdvd, hnoc⟩ := Finset.mem_filter.mp hu
    exact ⟨p, i, hik, by omega, by omega, coprime_factorial_pow hp hBp, hsmall, hdvd, hnoc⟩
  have hEbound : 2 ^ r * E.card ≤ 2 * (k + 1) * L * T :=
    hlow A k T r L hAgt hTL E (hES.trans hST) hbad
  have hrbound : 4 * C * (k + 1) * L ≤ 2 ^ r :=
    (Nat.lt_pow_succ_log_self (by decide) (4 * C * (k + 1) * L)).le
  have hmul : (2 * (k + 1) * L) * (2 * C * E.card) ≤ (2 * (k + 1) * L) * T := by
    calc
      (2 * (k + 1) * L) * (2 * C * E.card) = (4 * C * (k + 1) * L) * E.card := by ring
      _ ≤ 2 ^ r * E.card := Nat.mul_le_mul_right E.card hrbound
      _ ≤ 2 * (k + 1) * L * T := hEbound
  have hpos : 0 < 2 * (k + 1) * L := by
    have hLpos : 0 < L := Nat.succ_pos _
    positivity
  have h2CE : 2 * C * E.card ≤ T := Nat.le_of_mul_le_mul_left hmul hpos
  have hEcardle : E.card ≤ S.card := Finset.card_le_card hES
  have hSsplit : S.card = (S \ E).card + E.card := by
    rw [Finset.card_sdiff_of_subset hES]
    omega
  have hcard : T < 2 * C * (S \ E).card := by
    have h2S : 2 * T + 2 ≤ 2 * C * S.card := by
      have : 2 * C * S.card = 2 * (C * S.card) := by ring
      omega
    have heq : 2 * C * S.card = 2 * C * (S \ E).card + 2 * C * E.card := by
      rw [hSsplit]
      ring
    omega
  refine ⟨T, hTge, S \ E, Finset.sdiff_subset.trans hST, hcard, ?_⟩
  intro u hu
  dsimp only
  intro p hp hBp i hik hdvd
  obtain ⟨huS, huE⟩ := Finset.mem_sdiff.mp hu
  have hSu := hSgood u huS
  dsimp only at hSu
  obtain ⟨hsmooth, hmidcarry⟩ := hSu
  by_cases hsmall : p ^ (2 * r + 1) ≤ T
  · by_contra hno
    push Not at hno
    exact huE (Finset.mem_filter.mpr ⟨huS, p, hp, hBp, hsmall, i, hik, hdvd, hno⟩)
  · have hbig : T < p ^ (2 * r + 1) := lt_of_not_ge hsmall
    by_cases hsq : p ^ 2 ≤ B.factorial ^ (k + 1) * (u + 1) - 1
    · exact hmidcarry p hp hBp hbig hsq i hik hdvd
    · have hlt : B.factorial ^ (k + 1) * (u + 1) - 1 < p ^ 2 := lt_of_not_ge hsq
      have hsm : p ^ 2 ≤ 2 * (B.factorial ^ (k + 1) * (u + 1) - 1) :=
        hsmooth p hp hBp i hik hdvd
      exact ⟨2, by decide, by rw [Nat.mod_eq_of_lt hlt]; exact hsm⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1_H1_R2
