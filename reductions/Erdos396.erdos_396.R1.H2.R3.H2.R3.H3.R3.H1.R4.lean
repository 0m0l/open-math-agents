import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H1.R4 of step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H1

/-!
# Primorial Lifting (Handling `p = k + 1`) and Pomerance AP Squarefree Sieve for Even `k` (`R4`)

Reduces `OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3.H1` into three distinct parts:
1. `H1`: Arbitrary-cutoff `B` primorial lifting on `M = (k + 1)! ^ 2 * ∏_{k+1 < q ≤ B} q`:
   handles the boundary prime `p = k + 1` (using `p ^ 2 ∣ n + 1` to get `padicValNat p (n - i) ≤ 1`
   and an automatic `j = 1` Legendre jump) and eliminates all primes `k + 1 < p ≤ B` from the window.
2. `H2`: Pomerance AP squarefree sieve bounding `t < T` with any prime square `p ^ 2 ∣ n - i` (`p > B`).
3. `H3`: Remaining single-jump density core above cutoff `B` for even `k ≥ 6`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R4

open Finset

/-- Arbitrary-`B` primorial lifting on `M = (k + 1)! ^ 2 * ∏_{k+1 < q ≤ B} q`, settling
`p = k + 1` and eliminating all `k + 1 < p ≤ B`. -/
def H1 : Prop :=
  ∀ k B : ℕ, 6 ≤ k → k + 2 ≤ B →
    let P := ∏ q ∈ (Finset.Ioc (k + 1) B).filter Nat.Prime, q
    let M := (Nat.factorial (k + 1)) ^ 2 * P
    k + 1 < M ∧
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) ∧
    ∀ t : ℕ,
      let n := M * (t + 1) - 1
      k < n ∧ (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 ∧
      (∀ p : ℕ, p.Prime → k < p → p ≤ B → ∀ i ≤ k, p ∣ n - i →
        padicValNat p (n - i) ≤
          ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)))

/-- Pomerance AP squarefree sieve for shifted windows `(M * (t + 1) - 1) - i` above cutoff `B`. -/
def H2 : Prop :=
  ∀ k B M T : ℕ, 2 ≤ B → k < B → k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, t ∉ bad → ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        ¬ p ^ 2 ∣ (M * (t + 1) - 1) - i

/-- Remaining single Legendre quotient-jump density core above cutoff `B` for even `k ≥ 6`. -/
def H3 : Prop :=
  ∀ k : ℕ, 6 ≤ k → Even k → ∃ B : ℕ, k + 2 ≤ B ∧
    let M := (Nat.factorial (k + 1)) ^ 2 * (∏ q ∈ (Finset.Ioc (k + 1) B).filter Nat.Prime, q)
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ (M * (t + 1) - 1) - i →
        ∃ j ∈ Finset.Icc 1 (Nat.log p (2 * (M * (t + 1) - 1))),
          2 * ((M * (t + 1) - 1) / p ^ j) < (2 * (M * (t + 1) - 1)) / p ^ j

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3.H1 := by
  intro h1 h2 h3 k hk6 heven
  obtain ⟨B, hB, T, G, hGT, hGcard, hG⟩ := h3 k hk6 heven
  let P := ∏ q ∈ (Finset.Ioc (k + 1) B).filter Nat.Prime, q
  let M := (Nat.factorial (k + 1)) ^ 2 * P
  obtain ⟨hMlt, hMsm, hMprop⟩ := h1 k B hk6 hB
  obtain ⟨bad, hbad_card, hbad⟩ := h2 k B M T (by omega) (by omega) hMlt hMsm
  obtain ⟨t, htG, ht_not_bad⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hbad_card hGcard)
  have htT : t < T := Finset.mem_range.mp (hGT htG)
  let n := M * (t + 1) - 1
  obtain ⟨hkn, hdiv, hsmall⟩ := hMprop t
  refine ⟨n, hkn, hdiv, fun p hp hkp i hik hpi => ?_⟩
  by_cases hpB : p ≤ B
  · exact hsmall p hp hkp hpB i hik hpi
  · have hBp : B < p := by omega
    have hnot_sq := hbad t htT ht_not_bad i hik p hp hBp
    have : Fact p.Prime := ⟨hp⟩
    have hv_le1 : padicValNat p (n - i) ≤ 1 := by
      by_contra! hgt
      exact hnot_sq ((padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt (lt_of_le_of_lt hik hkn))).mpr hgt)
    obtain ⟨j, hjI, hjump⟩ := hG t htG p hp hBp i hik hpi
    have hterm_ge1 : 1 ≤ (2 * n) / p ^ j - 2 * (n / p ^ j) := Nat.sub_pos_of_lt hjump
    have hsum_ge : (2 * n) / p ^ j - 2 * (n / p ^ j) ≤
        ∑ s ∈ Finset.Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ s - 2 * (n / p ^ s)) :=
      Finset.single_le_sum (f := fun s => (2 * n) / p ^ s - 2 * (n / p ^ s)) (fun _ _ => Nat.zero_le _) hjI
    exact hv_le1.trans (hterm_ge1.trans hsum_ge)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R4
