import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Aurifeuillean factorization obstruction for Erdős 1052

Proves `H1` of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R3.H2.R1.H2.R1.H2_R1`,
using the balance identity, the Aurifeuillean factorization, the primitive prime bound and the 5-ledger
already proved in the imported reduction chain.
-/

section

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H2_R1
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3

namespace Aurif1052

private lemma fac_eq_one_of_ne {n p : ℕ} (hn : n ≠ 0)
    (h41 : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 41)
    (hp : p.Prime) (hpd : p ∣ n) (hp2 : p ≠ 2) (hp41 : p ≠ 41) :
    n.factorization p = 1 :=
  (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn h41).2 p
    (Nat.mem_primeFactors.2 ⟨hp, hpd, hn⟩) hp2 hp41

private lemma mul_dvd_two_mul_of_mem {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) ∣ 2 * n := by
  have hd := Finset.prod_dvd_prod_of_subset {p, q} n.primeFactors
    (fun x => 1 + x ^ n.factorization x) (by simp [Finset.insert_subset_iff, hp, hq])
  rwa [Finset.prod_pair hne, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hd

private lemma succ_dvd_two_mul {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h41 : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 41)
    (hp : p.Prime) (hpd : p ∣ n) (hp2 : p ≠ 2) (hp41 : p ≠ 41) :
    p + 1 ∣ 2 * n := by
  have hd := ud_one_add_dvd hn (Nat.mem_primeFactors.mpr ⟨hp, hpd, hn.2.ne'⟩)
  rwa [fac_eq_one_of_ne hn.2.ne' h41 hp hpd hp2 hp41, pow_one, add_comm] at hd

private lemma dvd_7_of_mod_3_eq_2 {k : ℕ} (hk : k % 3 = 2) :
    7 ∣ 4 ^ k + 2 ^ k + 1 := by
  have hz : ((4 ^ k + 2 ^ k + 1 : ℕ) : ZMod 7) = 0 := by
    push_cast
    have h43 : (4 : ZMod 7) ^ 3 = 1 := by decide
    have h23 : (2 : ZMod 7) ^ 3 = 1 := by decide
    rw [← Nat.div_add_mod k 3, hk, pow_add, pow_mul, h43, one_pow, one_mul,
      pow_add, pow_mul, h23, one_pow, one_mul]
    decide
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

private lemma dvd_73_of_mod_9 {k : ℕ} (hk : k % 9 = 3 ∨ k % 9 = 6) :
    73 ∣ 4 ^ k + 2 ^ k + 1 := by
  have hz : ((4 ^ k + 2 ^ k + 1 : ℕ) : ZMod 73) = 0 := by
    push_cast
    have h49 : (4 : ZMod 73) ^ 9 = 1 := by decide
    have h29 : (2 : ZMod 73) ^ 9 = 1 := by decide
    rw [← Nat.div_add_mod k 9, pow_add, pow_mul, h49, one_pow, one_mul,
      pow_add, pow_mul, h29, one_pow, one_mul]
    rcases hk with h | h <;> rw [h] <;> decide
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

-- With l = 2k + 1 and u = 2^k the two Aurifeuillean halves are 2u² ∓ 2u + 1, and neither
-- half plus 1 or plus 5 vanishes modulo 41, whatever u is.
private lemma zmod41_ne {l : ℕ} (hodd : l % 2 = 1) (c : ℕ) (hc : c = 1 ∨ c = 5) :
    ¬ 41 ∣ 2 ^ l + 1 - 2 ^ ((l + 1) / 2) + c ∧ ¬ 41 ∣ 2 ^ l + 2 ^ ((l + 1) / 2) + 1 + c := by
  obtain ⟨k, rfl⟩ : ∃ k, l = 2 * k + 1 := ⟨l / 2, by omega⟩
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_succ _)
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, ← ZMod.natCast_eq_zero_iff,
    ← ZMod.natCast_eq_zero_iff]
  rcases hc with rfl | rfl <;> push_cast [Nat.cast_sub hle] <;>
    rw [show (2 : ZMod 41) ^ (2 * k + 1) = 2 * (2 ^ k) ^ 2 by ring,
      show (2 : ZMod 41) ^ (k + 1) = 2 * 2 ^ k by ring] <;>
    generalize (2 : ZMod 41) ^ k = u <;> revert u <;> decide

end Aurif1052

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn h41 ha4 h13 l hlb hl hl127
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hn0⟩
  have h4l_odd : Odd (4 ^ l + 1) := (Nat.even_pow.2 ⟨by decide, hl.ne_zero⟩).add_one
  have h4l_dvd_n : 4 ^ l + 1 ∣ n := (Nat.coprime_two_right.2 h4l_odd).dvd_of_dvd_mul_left
    ((OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.odd_half_divisor
      ha4 hlb).trans
      (by rw [add_comm, ← Nat.factorization_def n Nat.prime_two]; exact ud_one_add_dvd hn h2mem))
  have hl_odd : Odd l := hl.odd_of_ne_two (by omega)
  have hl_mod2 : l % 2 = 1 := by obtain ⟨t, ht⟩ := hl_odd; omega
  have haurif : (2 ^ l + 1 - 2 ^ ((l + 1) / 2)) * (2 ^ l + 2 ^ ((l + 1) / 2) + 1) = 4 ^ l + 1 := by
    obtain ⟨k, rfl⟩ := hl_odd
    rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    exact aurifeuillian_factor k
  have hM_dvd_n : 2 ^ l + 2 ^ ((l + 1) / 2) + 1 ∣ n :=
    dvd_trans ⟨_, by rw [mul_comm]; exact haurif.symm⟩ h4l_dvd_n
  constructor
  · -- Part 1: ¬ 9 ∣ (l - 1) / 2 → ¬ M.Prime
    intro h9 hMp
    set M := 2 ^ l + 2 ^ ((l + 1) / 2) + 1
    set k := (l - 1) / 2
    have hlk : l = 2 * k + 1 := by omega
    have hMgt : 41 < M := by
      have h64 : 64 ≤ 2 ^ l :=
        le_trans (by norm_num : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) (by omega))
      calc 41 < 64 := by norm_num
        _ ≤ 2 ^ l := h64
        _ ≤ M := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hM_succ : M + 1 = 2 * (4 ^ k + 2 ^ k + 1) := by
      have h1 : (l + 1) / 2 = k + 1 := by omega
      have h2l : 2 ^ l = 2 * 4 ^ k := by
        rw [hlk, pow_succ', pow_mul]; norm_num
      have h2k : 2 ^ ((l + 1) / 2) = 2 * 2 ^ k := by
        rw [h1, pow_succ']
      dsimp only [M]
      omega
    have hMmem : M ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hMp, hM_dvd_n, hn0⟩
    have hMfac : n.factorization M = 1 :=
      Aurif1052.fac_eq_one_of_ne hn0 h41 hMp hM_dvd_n (by omega) (by omega)
    have hk3_ne1 : k % 3 ≠ 1 := by
      intro h1
      have h3l : 3 ∣ l := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hl).mp h3l
      omega
    by_cases hk3 : k % 3 = 2
    · have h7M : 7 ∣ M + 1 := by
        rw [hM_succ]
        exact dvd_mul_of_dvd_right (Aurif1052.dvd_7_of_mod_3_eq_2 hk3) 2
      have h13mem : 13 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hn0⟩
      have h13fac : n.factorization 13 = 1 :=
        Aurif1052.fac_eq_one_of_ne hn0 h41 (by decide) h13 (by norm_num) (by norm_num)
      have hmul := Aurif1052.mul_dvd_two_mul_of_mem hn h13mem hMmem (by omega)
      rw [h13fac, hMfac, pow_one, pow_one] at hmul
      have h72 : 7 ^ 2 ∣ 2 * n := by
        have h14 : 7 ∣ 1 + 13 := by norm_num
        have hM' : 7 ∣ 1 + M := by simpa [add_comm] using h7M
        have := mul_dvd_mul h14 hM'
        rw [← sq] at this
        exact dvd_trans this hmul
      have h72n : 7 ^ 2 ∣ n := (by decide : Nat.Coprime (7 ^ 2) 2).dvd_of_dvd_mul_left h72
      exact absurd ((h41 7).mp ⟨by decide, by norm_num, h72n⟩) (by norm_num)
    · have hk9 : k % 9 = 3 ∨ k % 9 = 6 := by
        have hnot0 : k % 9 ≠ 0 := fun h => h9 (Nat.dvd_of_mod_eq_zero h)
        omega
      have h73M : 73 ∣ M + 1 := by
        rw [hM_succ]
        exact dvd_mul_of_dvd_right (Aurif1052.dvd_73_of_mod_9 hk9) 2
      have hM2n : M + 1 ∣ 2 * n :=
        Aurif1052.succ_dvd_two_mul hn h41 hMp hM_dvd_n (by omega) (by omega)
      have h73n : 73 ∣ n :=
        (by decide : Nat.Coprime 73 2).dvd_of_dvd_mul_left (dvd_trans h73M hM2n)
      have h37n : 37 ∣ n := by
        have h74 := Aurif1052.succ_dvd_two_mul hn h41 (by decide) h73n (by norm_num) (by norm_num)
        exact (by decide : Nat.Coprime 37 2).dvd_of_dvd_mul_left (dvd_trans (by norm_num) h74)
      have h38 := Aurif1052.succ_dvd_two_mul hn h41 (by decide) h37n (by norm_num) (by norm_num)
      exact ledger5_kill (r := 19) hn h41 (by norm_num) ha4 (by norm_num)
        (dvd_trans (by norm_num) h38) (by norm_num) (by norm_num)
  · -- Part 2: Aurifeuillean second primitive prime factor
    intro p hp hp4l h41p
    set L := 2 ^ l + 1 - 2 ^ ((l + 1) / 2)
    set M := 2 ^ l + 2 ^ ((l + 1) / 2) + 1
    have hL_le_M : L ≤ M :=
      le_trans (Nat.sub_le _ _) (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
    have hsqfree_4l : ∀ r : ℕ, r.Prime → r ≠ 41 → ¬ r ^ 2 ∣ 4 ^ l + 1 := by
      intro r hr hr41 hr2
      have hr2' : r ≠ 2 := by
        rintro rfl
        have : 2 ∣ 4 ^ l + 1 := dvd_trans (by norm_num) hr2
        obtain ⟨t, ht⟩ := h4l_odd; omega
      exact hr41 ((h41 r).mp ⟨hr, hr2', dvd_trans hr2 h4l_dvd_n⟩)
    have hp41 : p ≠ 41 := by
      rintro rfl
      norm_num at h41p
    have hfind : ∀ H : ℕ, H ∣ 4 ^ l + 1 → p ∣ H → H ≤ M →
        (¬ 41 ∣ H + 1) → (¬ 41 ∣ H + 5) →
        ∃ q : ℕ, q.Prime ∧ q ≠ 5 ∧ q ≠ p ∧ 4 * l + 1 ≤ q ∧ p * q ∣ H ∧ p * (4 * l + 1) ≤ M := by
      intro H hH4l hpH hHM hH1 hH5
      have hHpos : 0 < H := Nat.pos_of_dvd_of_pos hH4l (by positivity)
      set t := H / p
      have hpt : p * t = H := Nat.mul_div_cancel' hpH
      have ht0 : t ≠ 0 := by
        intro h; rw [h, mul_zero] at hpt; exact hHpos.ne' hpt.symm
      have ht1 : t ≠ 1 := by
        intro h; rw [h, mul_one] at hpt; exact hH1 (hpt ▸ h41p)
      have ht5 : t ≠ 5 := by
        intro h
        rw [h] at hpt
        have : 41 ∣ H + 5 := by
          rw [← hpt, show p * 5 + 5 = 5 * (p + 1) by ring]
          exact dvd_mul_of_dvd_right h41p 5
        exact hH5 this
      set m := if 5 ∣ t then t / 5 else t
      have hm_dvd_t : m ∣ t := by
        dsimp only [m]
        split_ifs with h5t
        · exact Nat.div_dvd_of_dvd h5t
        · exact dvd_refl t
      have hm_gt1 : 1 < m := by
        dsimp only [m]
        split_ifs with h5t
        · obtain ⟨u, hu⟩ := h5t
          have hdiv : t / 5 = u := by rw [hu, Nat.mul_div_cancel_left _ (by norm_num)]
          rw [hdiv]
          have hu0 : u ≠ 0 := fun h => ht0 (by rw [hu, h, mul_zero])
          have hu1 : u ≠ 1 := fun h => ht5 (by rw [hu, h, mul_one])
          exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hu0, hu1⟩
        · exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨ht0, ht1⟩
      have hm_not5 : ¬ 5 ∣ m := by
        dsimp only [m]
        split_ifs with h5t
        · intro h5m
          have h25t : 5 ^ 2 ∣ t := by
            have := mul_dvd_mul (dvd_refl 5) h5m
            rw [Nat.mul_div_cancel' h5t, ← sq] at this
            exact this
          have h25H : 5 ^ 2 ∣ 4 ^ l + 1 := dvd_trans h25t (dvd_trans ⟨p, by linarith⟩ hH4l)
          exact hsqfree_4l 5 (by decide) (by norm_num) h25H
        · exact h5t
      have hm_notp : ¬ p ∣ m := by
        intro hpm
        have hp2H : p ^ 2 ∣ 4 ^ l + 1 := by
          have : p * p ∣ p * t := mul_dvd_mul_left p (dvd_trans hpm hm_dvd_t)
          rw [← sq, hpt] at this
          exact dvd_trans this hH4l
        exact hsqfree_4l p hp hp41 hp2H
      set q := m.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqm : q ∣ m := Nat.minFac_dvd m
      have hq5 : q ≠ 5 := fun h => hm_not5 (h ▸ hqm)
      have hqp : q ≠ p := fun h => hm_notp (h ▸ hqm)
      have hpqH : p * q ∣ H := by
        rw [← hpt]
        exact mul_dvd_mul_left p (dvd_trans hqm hm_dvd_t)
      have hq4l : q ∣ 4 ^ l + 1 := dvd_trans (dvd_of_mul_left_dvd hpqH) hH4l
      have hqge : 4 * l + 1 ≤ q := dvd_four_pow_add_one_ge hl hl127 hq hq5 hq4l
      have hbound : p * (4 * l + 1) ≤ M :=
        le_trans (Nat.mul_le_mul_left p hqge) (le_trans (Nat.le_of_dvd hHpos hpqH) hHM)
      exact ⟨q, hq, hq5, hqp, hqge, hpqH, hbound⟩
    have hne1 := Aurif1052.zmod41_ne hl_mod2 1 (Or.inl rfl)
    have hne5 := Aurif1052.zmod41_ne hl_mod2 5 (Or.inr rfl)
    rw [← haurif] at hp4l
    rcases hp.dvd_mul.mp hp4l with hpL | hpM
    · obtain ⟨q, hq, hq5, hqp, hqge, hpqL, hbound⟩ :=
        hfind L ⟨M, haurif.symm⟩ hpL hL_le_M hne1.1 hne5.1
      exact ⟨q, hq, hq5, hqp, hqge, Or.inl hpqL, hbound⟩
    · obtain ⟨q, hq, hq5, hqp, hqge, hpqM, hbound⟩ :=
        hfind M ⟨L, by rw [mul_comm]; exact haurif.symm⟩ hpM (le_refl M) hne1.2 hne5.2
      exact ⟨q, hq, hq5, hqp, hqge, Or.inr hpqM, hbound⟩

end
