import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R2
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1

open Finset
open scoped BigOperators Classical

def H1 : Prop :=
  let sample (k D X : ℕ) :=
    (Ioc k X).filter fun n =>
      (k + 1).factorial ^ (k + 1) * (2 * k + 2).factorial ∣ n + 1 ∧
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 * k + 2 < p → p ∣ n - i → p ^ D ≤ X
  ∀ k D : ℕ, 5 ≤ k → 2 ≤ D → ∃ C : ℕ, 0 < C ∧
    ∀ A : ℕ, ∃ X ≥ A, X ≤ C * (sample k D X).card

def H2 : Prop :=
  let sample (k D X : ℕ) :=
    (Ioc k X).filter fun n =>
      (k + 1).factorial ^ (k + 1) * (2 * k + 2).factorial ∣ n + 1 ∧
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 * k + 2 < p → p ∣ n - i → p ^ D ≤ X
  ∀ k : ℕ, 5 ≤ k → ∃ D : ℕ, 2 ≤ D ∧ ∀ C : ℕ, 0 < C → ∃ A : ℕ, ∀ X ≥ A,
    let S := sample k D X
    X ≤ C * S.card →
      (∑ i ∈ range (k + 1), (S.filter fun n =>
        ∃ p : ℕ, p.Prime ∧ 2 * k + 2 < p ∧ p ∣ n - i ∧
          (Nat.centralBinom ((n - i) / p ^ padicValNat p (n - i))).factorization p <
            padicValNat p (n - i)).card) < S.card

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R2.H2 := by
  have scaledMod (a q d i : ℕ) (hd : 0 < d) (hi : i < a) :
      (a * q + i) % (a * d) = a * (q % d) + i := by
    have hlt : a * (q % d) + i < a * d := calc
      _ < a * (q % d) + a := Nat.add_lt_add_left hi _
      _ = a * (q % d + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ a * d := Nat.mul_le_mul_left _ (Nat.mod_lt q hd)
    have hi' : i < a * d := by omega
    calc
      (a * q + i) % (a * d) = ((a * q) % (a * d) + i % (a * d)) % (a * d) :=
        Nat.add_mod _ _ _
      _ = a * (q % d) + i := by
        rw [Nat.mul_mod_mul_left, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hlt]

  intro h1 h2 K
  let k := max K 5
  have hk : 5 ≤ k := le_max_right K 5
  obtain ⟨D, hD, htests⟩ := h2 k hk
  obtain ⟨C, hC, hmass⟩ := h1 k D hk hD
  obtain ⟨A, htests⟩ := htests C hC
  obtain ⟨X, hX, hXmass⟩ := hmass A

  let M := (k + 1).factorial ^ (k + 1) * (2 * k + 2).factorial
  let sampleOK (n : ℕ) : Prop :=
    M ∣ n + 1 ∧
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 * k + 2 < p → p ∣ n - i → p ^ D ≤ X
  let S := (Ioc k X).filter sampleOK
  let bad (i n : ℕ) : Prop :=
    ∃ p : ℕ, p.Prime ∧ 2 * k + 2 < p ∧ p ∣ n - i ∧
      (Nat.centralBinom ((n - i) / p ^ padicValNat p (n - i))).factorization p <
        padicValNat p (n - i)
  let E (i : ℕ) := S.filter (bad i)
  have hsum := htests X hX hXmass
  change (∑ i ∈ range (k + 1), (E i).card) < S.card at hsum
  have hex : ∃ n ∈ S, n ∉ (range (k + 1)).biUnion E := by
    by_contra h
    have hsub : S ⊆ (range (k + 1)).biUnion E := by
      intro n hn
      by_contra hmem
      exact h ⟨n, hn, hmem⟩
    have hcard : S.card ≤ ∑ i ∈ range (k + 1), (E i).card :=
      (card_le_card hsub).trans card_biUnion_le
    exact (not_lt_of_ge hcard) hsum

  obtain ⟨n, hn, hclean⟩ := hex
  have hnData : n ∈ Ioc k X ∧ sampleOK n := mem_filter.mp hn
  have hkn : k < n := (mem_Ioc.mp hnData.1).1
  have hmod : M ∣ n + 1 := hnData.2.1
  have hfac : (k + 1).factorial ^ (k + 1) ∣ n + 1 :=
    dvd_trans (Nat.dvd_mul_right _ _) hmod
  obtain ⟨t, ht⟩ := hfac
  refine ⟨k, le_max_left K 5, t, n, ht.trans (Nat.mul_comm _ _), hkn, ?_⟩

  intro p hp hpk i hi hd
  have hpbig : 2 * k + 2 < p := by
    by_contra h
    have hpf : p ∣ (2 * k + 2).factorial :=
      Nat.dvd_factorial hp.pos (by omega)
    have hpn : p ∣ n + 1 :=
      dvd_trans (dvd_trans hpf (Nat.dvd_mul_left _ _)) hmod
    have hsumDvd : p ∣ (n - i) + (i + 1) := by
      rwa [show (n - i) + (i + 1) = n + 1 by omega]
    have hpi : p ∣ i + 1 := (Nat.dvd_add_iff_right hd).mpr hsumDvd
    have hle := Nat.le_of_dvd (Nat.succ_pos i) hpi
    omega
  have hNoBad : ¬ bad i n := by
    intro hbad
    apply hclean
    exact mem_biUnion.mpr
      ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), mem_filter.mpr ⟨hn, hbad⟩⟩

  let v := padicValNat p (n - i)
  let q := (n - i) / p ^ v
  have hval : v ≤ q.centralBinom.factorization p :=
    le_of_not_gt fun hlt => hNoBad ⟨p, hp, hpbig, hd, hlt⟩
  change v ≤ _
  by_cases hv : v = 0
  · simp [hv]
  have hpv : p ≤ p ^ v := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right hp.pos (show 1 ≤ v by omega) : p ^ 1 ≤ p ^ v)
  have hipow : i < p ^ v := by omega
  have hdPow : p ^ v ∣ n - i := by
    change p ^ padicValNat p (n - i) ∣ n - i
    first
    | exact ⟨Nat.divMaxPow (n - i) p,
        (Nat.divMaxPow_mul_pow_padicValNat p (n - i)).symm.trans
          (Nat.mul_comm _ _)⟩
    | exact pow_padicValNat_dvd
    | exact pow_padicValNat_dvd p (n - i)
  have hq : p ^ v * q = n - i := Nat.mul_div_cancel' hdPow
  have hrepr : n = p ^ v * q + i := by
    rw [hq]
    omega

  have hlog : Nat.log p (q + q) < q + q + 1 :=
    Nat.lt_succ_of_le (Nat.log_le_self p (q + q))
  have hkummer : q.centralBinom.factorization p =
      ((Ico 1 (q + q + 1)).filter fun r =>
        p ^ r ≤ q % p ^ r + q % p ^ r).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp hlog
  refine hval.trans ?_
  rw [hkummer]
  refine card_le_card_of_injOn (fun r : ℕ => v + r) ?_ ?_
  · intro r hr
    change r ∈ (Ico 1 (q + q + 1)).filter
      (fun s => p ^ s ≤ q % p ^ s + q % p ^ s) at hr
    change v + r ∈ (Ico 1 (2 * n + 1)).filter
      (fun j => p ^ j ≤ 2 * (n % p ^ j))
    obtain ⟨hrange, hcarry⟩ := mem_filter.mp hr
    have hrpos := (mem_Ico.mp hrange).1
    have hlift : p ^ (v + r) ≤ 2 * (n % p ^ (v + r)) := by
      rw [pow_add, hrepr, scaledMod _ _ _ _ (pow_pos hp.pos r) hipow]
      calc
        p ^ v * p ^ r ≤ p ^ v * (q % p ^ r + q % p ^ r) :=
          Nat.mul_le_mul_left _ hcarry
        _ ≤ 2 * (p ^ v * (q % p ^ r) + i) := by
          rw [Nat.mul_add]
          omega
    have hpow : p ^ (v + r) ≤ 2 * n :=
      hlift.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
    have hindex : v + r ≤ 2 * n :=
      (Nat.le_log_of_pow_le hp.one_lt hpow).trans (Nat.log_le_self p (2 * n))
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hlift⟩
  · intro r _ s _ heq
    change v + r = v + s at heq
    exact Nat.add_left_cancel heq

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1
