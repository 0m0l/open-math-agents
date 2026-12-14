import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H2_R1
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2.H2.R1.H1:
cardinality bound `S.card ≤ 121` from `65537 ∈ S`, 37 binary-divisor exclusions via
forced repeated primes violating `∏_{p ∈ S} (1 + 5/p) ≤ 5001/5000`, and even-exponent
membership for the four phase factors of `1 + 65537^(2^j)`.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private lemma one_add_pow_dvd_of_mod {b m e : ℕ} (h : e % (2 * m) = m) :
    1 + b ^ m ∣ 1 + b ^ e := by
  obtain ⟨t, ht⟩ : ∃ t, e = m * (2 * t + 1) := ⟨e / (2 * m), by
    have := Nat.div_add_mod e (2 * m)
    rw [h] at this; linarith⟩
  have h1 := Odd.nat_add_dvd_pow_add_pow (b ^ m) 1 ⟨t, rfl⟩
  rw [ht, pow_mul, add_comm 1 (b ^ m), add_comm 1 ((b ^ m) ^ (2 * t + 1))]
  simpa [one_pow] using h1

private lemma dvd_one_add_pow_zmod {p b e : ℕ} (h : (1 : ZMod p) + (b : ZMod p) ^ e = 0) :
    p ∣ 1 + b ^ e := by
  rw [← ZMod.natCast_eq_zero_iff]
  simpa using h

private lemma pr_3 : Nat.Prime 3 := by norm_num
private lemma pr_5 : Nat.Prime 5 := by norm_num
private lemma pr_7 : Nat.Prime 7 := by norm_num
private lemma pr_11 : Nat.Prime 11 := by norm_num
private lemma pr_13 : Nat.Prime 13 := by norm_num
private lemma pr_19 : Nat.Prime 19 := by norm_num
private lemma pr_83 : Nat.Prime 83 := by norm_num
private lemma pr_223 : Nat.Prime 223 := by norm_num
private lemma pr_17761 : Nat.Prime 17761 := by norm_num
private lemma pr_28097 : Nat.Prime 28097 := by norm_num
private lemma pr_29633 : Nat.Prime 29633 := by norm_num
private lemma pr_33889 : Nat.Prime 33889 := by norm_num
private lemma pr_35521 : Nat.Prime 35521 := by norm_num
private lemma pr_36161 : Nat.Prime 36161 := by norm_num
private lemma pr_36929 : Nat.Prime 36929 := by norm_num
private lemma pr_42689 : Nat.Prime 42689 := by norm_num
private lemma pr_44417 : Nat.Prime 44417 := by norm_num
private lemma pr_45377 : Nat.Prime 45377 := by norm_num
private lemma pr_47681 : Nat.Prime 47681 := by norm_num
private lemma pr_48449 : Nat.Prime 48449 := by norm_num
private lemma pr_51329 : Nat.Prime 51329 := by norm_num
private lemma pr_53441 : Nat.Prime 53441 := by norm_num
private lemma pr_61121 : Nat.Prime 61121 := by norm_num
private lemma pr_65537 : Nat.Prime 65537 := by norm_num
private lemma pr_67073 : Nat.Prime 67073 := by norm_num
private lemma pr_67777 : Nat.Prime 67777 := by norm_num
private lemma pr_70529 : Nat.Prime 70529 := by norm_num
private lemma pr_70657 : Nat.Prime 70657 := by norm_num
private lemma pr_74177 : Nat.Prime 74177 := by norm_num
private lemma pr_78017 : Nat.Prime 78017 := by norm_num
private lemma pr_78593 : Nat.Prime 78593 := by norm_num
private lemma pr_80833 : Nat.Prime 80833 := by norm_num
private lemma pr_82241 : Nat.Prime 82241 := by norm_num
private lemma pr_97729 : Nat.Prime 97729 := by norm_num
private lemma pr_104513 : Nat.Prime 104513 := by norm_num
private lemma pr_107201 : Nat.Prime 107201 := by norm_num
private lemma pr_155201 : Nat.Prime 155201 := by norm_num
private lemma pr_215297 : Nat.Prime 215297 := by norm_num
private lemma pr_265729 : Nat.Prime 265729 := by norm_num
private lemma pr_339649 : Nat.Prime 339649 := by norm_num
private lemma pr_366593 : Nat.Prime 366593 := by norm_num
private lemma pr_414721 : Nat.Prime 414721 := by norm_num
private lemma pr_786433 : Nat.Prime 786433 := by norm_num
private lemma pr_3604481 : Nat.Prime 3604481 := by norm_num
private lemma pr_4513793 : Nat.Prime 4513793 := by norm_num

set_option maxHeartbeats 4000000 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H2_R1.H1 := by
  intro n hn S hs hsize hweight hcore hlow h65537 hphase
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2dvd : 2 ∣ n := by
    by_contra h
    have h0 : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd h
    omega
  have h2fact : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    rw [← Nat.factorization_def n Nat.prime_two, ← hprod]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩)
  have hpfact : ∀ p : ℕ, p.Prime → p ∣ n → 1 + p ^ n.factorization p ∣ 2 * n := by
    intro p hp hpn
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)
  have prod_one_le : ∀ (U : Finset ℕ) (f : ℕ → ℚ), (∀ p ∈ U, (1 : ℚ) ≤ f p) → (1 : ℚ) ≤ ∏ p ∈ U, f p := by
    intro U f hf
    induction U using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      have h1 : (1 : ℚ) ≤ f a := hf a (Finset.mem_cons_self a s)
      have h2 : (1 : ℚ) ≤ ∏ p ∈ s, f p := ih (fun p hp => hf p (Finset.mem_cons_of_mem hp))
      nlinarith only [h1, h2]
  -- Part 1: S.card ≤ 121 from 65537 ∈ S and hweight
  have hcard121 : S.card ≤ 121 := by
    have hge1 : ∀ p ∈ S, (1 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)) := by
      intro p hp
      have hsz : (S.card : ℚ) + 3 ≤ (p : ℚ) := by exact_mod_cast hsize p hp
      have hden : (0 : ℚ) < (p : ℚ) - 2 - (S.card : ℚ) := by linarith
      rw [one_le_div hden]
      have : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
      linarith
    have hterm_le : ((65537 : ℚ) + 1) / ((65537 : ℚ) - 2 - (S.card : ℚ)) ≤
        ∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) := by
      rw [← Finset.mul_prod_erase S _ h65537]
      have hrest : (1 : ℚ) ≤ ∏ p ∈ S.erase 65537, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) :=
        prod_one_le (S.erase 65537) _ (fun p hp => hge1 p (Finset.mem_of_mem_erase hp))
      have hpos : (0 : ℚ) ≤ ((65537 : ℚ) + 1) / ((65537 : ℚ) - 2 - (S.card : ℚ)) := by
        linarith only [hge1 65537 h65537]
      simpa using mul_le_mul_of_nonneg_left hrest hpos
    have hle : ((65537 : ℚ) + 1) / ((65537 : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 :=
      hterm_le.trans hweight
    have hden_pos : (0 : ℚ) < (65537 : ℚ) - 2 - (S.card : ℚ) := by
      have : (S.card : ℚ) + 3 ≤ 65537 := by exact_mod_cast hsize 65537 h65537
      linarith
    rw [div_le_iff₀ hden_pos] at hle
    have hq : (S.card : ℚ) < 122 := by linarith
    have hnat : S.card < 122 := by exact_mod_cast hq
    omega
  -- Helper: for any subset T ⊆ S, ∏ p ∈ T, (1 + 5/p) ≤ 5001/5000
  have hsub_prod : ∀ T : Finset ℕ, T ⊆ S → ∏ p ∈ T, (1 + 5 / (p : ℚ)) ≤ 5001 / 5000 := by
    intro T hTS
    have hge1 : ∀ p ∈ S, (1 : ℚ) ≤ 1 + 5 / (p : ℚ) := fun p _ => by
      have : (0 : ℚ) ≤ 5 / (p : ℚ) := by positivity
      linarith
    have h1 : (1 : ℚ) ≤ ∏ p ∈ S \ T, (1 + 5 / (p : ℚ)) :=
      prod_one_le (S \ T) _ (fun p hp => hge1 p (Finset.sdiff_subset hp))
    have h2 : (0 : ℚ) ≤ ∏ p ∈ T, (1 + 5 / (p : ℚ)) :=
      Finset.prod_nonneg (fun p hp => by linarith [hge1 p (hTS hp)])
    have hle : ∏ p ∈ T, (1 + 5 / (p : ℚ)) ≤ ∏ p ∈ S, (1 + 5 / (p : ℚ)) := by
      rw [← Finset.prod_sdiff hTS]
      simpa using mul_le_mul_of_nonneg_right h1 h2
    exact hle.trans hlow
  -- Every p ∈ S satisfies 25000 ≤ p
  have hS_ge25000 : ∀ p ∈ S, 25000 ≤ p := by
    intro p hp
    have h1 := hsub_prod {p} (Finset.singleton_subset_iff.mpr hp)
    simp only [Finset.prod_singleton] at h1
    have hp_pos : (0 : ℚ) < (p : ℚ) := by
      have := ((hs p).mp hp).1.pos; exact_mod_cast this
    have : 5 / (p : ℚ) ≤ 1 / 5000 := by linarith
    rw [div_le_div_iff₀ hp_pos (by norm_num)] at this
    have : (25000 : ℚ) ≤ (p : ℚ) := by linarith
    exact_mod_cast this
  -- Every p ∈ S with p ≠ 65537 satisfies 40420 ≤ p
  have hS_ge40420 : ∀ p ∈ S, p ≠ 65537 → 40420 ≤ p := by
    intro p hp hne
    have hsub : ({65537, p} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h1 := hsub_prod {65537, p} hsub
    rw [Finset.prod_pair hne.symm] at h1
    have hp_pos : (0 : ℚ) < (p : ℚ) := by
      have := ((hs p).mp hp).1.pos; exact_mod_cast this
    have h2 : (1 + 5 / (65537 : ℚ)) * (1 + 5 / (p : ℚ)) ≤ 5001 / 5000 := h1
    have h3 : 5 / (p : ℚ) ≤ (5001 / 5000 : ℚ) / (1 + 5 / (65537 : ℚ)) - 1 := by
      have hpos6 : (0 : ℚ) < 1 + 5 / (65537 : ℚ) := by norm_num
      have := (le_div_iff₀' hpos6).mpr h2
      linarith
    have h4 : (5001 / 5000 : ℚ) / (1 + 5 / (65537 : ℚ)) - 1 < 5 / 40420 := by norm_num
    have h5 : 5 / (p : ℚ) < 5 / 40420 := lt_of_le_of_lt h3 h4
    rw [div_lt_div_iff₀ hp_pos (by norm_num)] at h5
    have : (40420 : ℚ) < (p : ℚ) := by linarith
    have : 40420 < p := by exact_mod_cast this
    omega
  have simple_of_lt25000 : ∀ p : ℕ, p.Prime → p ≠ 2 → p < 25000 → p ∣ n → n.factorization p = 1 := by
    intro p hp hp2 hlt hpn
    have hnotS : p ∉ S := fun h => by have := hS_ge25000 p h; omega
    have hnsq : ¬ p ^ 2 ∣ n := fun hsq => hnotS ((hs p).mpr ⟨hp, hp2, hsq⟩)
    have hpos : 0 < n.factorization p := by
      rw [Nat.factorization_def n hp]
      have : Fact p.Prime := ⟨hp⟩
      exact one_le_padicValNat_of_dvd hn0 hpn
    by_contra hne
    have hge2 : 2 ≤ n.factorization p := by omega
    exact hnsq (dvd_trans (pow_dvd_pow p hge2) (Nat.ordProj_dvd n p))
  have odd_of_lt40420 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 65537 → p < 40420 → p ∣ n → n.factorization p % 2 = 1 := by
    intro p hp hp2 hp6 hlt hpn
    have hnotS : p ∉ S := fun h => by have := hS_ge40420 p h hp6; omega
    have hnsq : ¬ p ^ 2 ∣ n := fun hsq => hnotS ((hs p).mpr ⟨hp, hp2, hsq⟩)
    have hpos : 0 < n.factorization p := by
      rw [Nat.factorization_def n hp]
      have : Fact p.Prime := ⟨hp⟩
      exact one_le_padicValNat_of_dvd hn0 hpn
    have hval1 : n.factorization p = 1 := by
      by_contra hne
      have hge2 : 2 ≤ n.factorization p := by omega
      exact hnsq (dvd_trans (pow_dvd_pow p hge2) (Nat.ordProj_dvd n p))
    omega
  have step_odd : ∀ p q : ℕ, p.Prime → p ∣ n → n.factorization p % 2 = 1 →
      q.Prime → q ≠ 2 → q ∣ p + 1 → q ∣ n := by
    intro p q hp hpn hodd hq hq2 hqp
    have h1 : 1 + p ^ 1 ∣ 1 + p ^ n.factorization p := one_add_pow_dvd_of_mod (b := p) (m := 1) hodd
    rw [pow_one, add_comm] at h1
    have h2 : q ∣ 2 * n := dvd_trans hqp (dvd_trans h1 (hpfact p hp hpn))
    exact (hq.dvd_mul.mp h2).resolve_left (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  have not_odd_of_sq : ∀ p q : ℕ, p.Prime → p ∣ n → q.Prime → q ≠ 2 → q < 25000 →
      q ^ 2 ∣ p + 1 → n.factorization p % 2 ≠ 1 := by
    intro p q hp hpn hq hq2 hqlt hqsq hodd
    have h1 : 1 + p ^ 1 ∣ 1 + p ^ n.factorization p := one_add_pow_dvd_of_mod (b := p) (m := 1) hodd
    rw [pow_one, add_comm] at h1
    have h2 : q ^ 2 ∣ 2 * n := dvd_trans hqsq (dvd_trans h1 (hpfact p hp hpn))
    have hcop : Nat.Coprime (q ^ 2) 2 :=
      ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_left 2
    have hqn : q ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left h2
    have hqS : q ∈ S := (hs q).mpr ⟨hq, hq2, hqn⟩
    have := hS_ge25000 q hqS
    omega
  have not_odd_of_supplied : ∀ p q r : ℕ, p.Prime → p ∣ n → q.Prime → q ≠ 2 → q < 25000 →
      r.Prime → r ∣ n → r ≠ 2 → r < 25000 → p ≠ r → q ∣ r + 1 → q ∣ p + 1 →
      n.factorization p % 2 ≠ 1 := by
    intro p q r hp hpn hq hq2 hqlt hr hrn hr2 hrlt hpr hqr hqp hodd
    have hvalr : n.factorization r = 1 := simple_of_lt25000 r hr hr2 hrlt hrn
    have h1p : q ∣ 1 + p ^ n.factorization p := by
      have h1 := one_add_pow_dvd_of_mod (b := p) (m := 1) hodd
      rw [pow_one, add_comm] at h1
      exact dvd_trans hqp h1
    have h1r : q ∣ 1 + r ^ n.factorization r := by
      rw [hvalr, pow_one, add_comm]; exact hqr
    have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
    have hmul : (1 + p ^ n.factorization p) * (1 + r ^ n.factorization r) ∣ 2 * n := by
      have h := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x ^ n.factorization x) hsub
      rw [hprod, Finset.prod_pair hpr] at h
      exact h
    have hqsq : q ^ 2 ∣ 2 * n := by rw [sq]; exact dvd_trans (mul_dvd_mul h1p h1r) hmul
    have hcop : Nat.Coprime (q ^ 2) 2 :=
      ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_left 2
    have hqn : q ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hqsq
    have hqS : q ∈ S := (hs q).mpr ⟨hq, hq2, hqn⟩
    have := hS_ge25000 q hqS
    omega
  have memS_and_even : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → n.factorization p % 2 ≠ 1 →
      p ∈ S ∧ Even (n.factorization p) := by
    intro p hp hp2 hpn hno
    have hpos : 0 < n.factorization p := by
      rw [Nat.factorization_def n hp]
      have : Fact p.Prime := ⟨hp⟩
      exact one_le_padicValNat_of_dvd hn0 hpn
    have heven : Even (n.factorization p) := Nat.even_iff.mpr (by omega)
    have hge2 : 2 ≤ n.factorization p := by omega
    have hsq : p ^ 2 ∣ n := dvd_trans (pow_dvd_pow p hge2) (Nat.ordProj_dvd n p)
    exact ⟨(hs p).mpr ⟨hp, hp2, hsq⟩, heven⟩
  have startD : ∀ (d p : ℕ), d ∣ padicValNat 2 n → Odd d → p.Prime → p ≠ 2 →
      p ∣ 1 + 2 ^ (16 * d) → p ∣ n := by
    intro d p hdvd hdodd hp hp2 hpd
    have hmod : padicValNat 2 n % (2 * (16 * d)) = 16 * d := by
      rcases hdvd with ⟨k, hk⟩
      have hd16 : 16 ∣ k := by
        have h16 : 16 ∣ padicValNat 2 n := by omega
        rw [hk] at h16
        have hcop : Nat.Coprime 16 d := by
          rcases hdodd with ⟨m, rfl⟩
          exact (Nat.coprime_two_left.mpr (by exact ⟨m, rfl⟩)).pow_left 4
        exact hcop.dvd_of_dvd_mul_left h16
      rcases hd16 with ⟨t, rfl⟩
      have ht_odd : t % 2 = 1 := by
        have : padicValNat 2 n = 16 * (d * t) := by rw [hk]; ring
        have hmod32 : (16 * (d * t)) % 32 = 16 := by omega
        have hdt_odd : (d * t) % 2 = 1 := by omega
        rcases hdodd with ⟨m, hm⟩
        by_contra h
        have ht0 : t % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, ht0]; simp
        omega
      have hdpos : 0 < d := by rcases hdodd with ⟨m, rfl⟩; omega
      have hrew : padicValNat 2 n = 16 * d + (2 * (16 * d)) * (t / 2) := by
        have ht2 : t = 2 * (t / 2) + 1 := by omega
        calc padicValNat 2 n = d * (16 * t) := hk
          _ = d * (16 * (2 * (t / 2) + 1)) := by rw [← ht2]
          _ = 16 * d + (2 * (16 * d)) * (t / 2) := by ring
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have h1 : p ∣ 2 * n := dvd_trans hpd (dvd_trans (one_add_pow_dvd_of_mod (b := 2) hmod) h2fact)
    exact (hp.dvd_mul.mp h1).resolve_left (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  refine ⟨hcard121, ?_, ?_⟩
  · intro d hd hdvd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd

    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- d = 185, forced = [35521]
      have hn_35521 : 35521 ∣ n := startD 185 35521 hdvd (by decide) pr_35521 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_35521 : 35521 ∈ S := (memS_and_even 35521 pr_35521 (by decide) hn_35521 ((fun hodd => let hqn := step_odd 35521 17761 pr_35521 hn_35521 hodd pr_17761 (by decide) (by decide); (fun hodd => let hqn := step_odd 17761 83 pr_17761 hqn hodd pr_83 (by decide) (by decide); not_odd_of_supplied 83 3 5 pr_83 hqn pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (odd_of_lt40420 83 pr_83 (by decide) (by decide) (by decide) hqn)) (odd_of_lt40420 17761 pr_17761 (by decide) (by decide) (by decide) hqn)))).1
      have := hsub_prod {65537, 35521} (by simp [Finset.insert_subset_iff, h65537, hS_35521])
      norm_num at this
    · -- d = 439, forced = [28097]
      have hn_28097 : 28097 ∣ n := startD 439 28097 hdvd (by decide) pr_28097 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_28097 : 28097 ∈ S := (memS_and_even 28097 pr_28097 (by decide) hn_28097 (not_odd_of_supplied 28097 3 5 pr_28097 hn_28097 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 28097} (by simp [Finset.insert_subset_iff, h65537, hS_28097])
      norm_num at this
    · -- d = 463, forced = [29633]
      have hn_29633 : 29633 ∣ n := startD 463 29633 hdvd (by decide) pr_29633 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_29633 : 29633 ∈ S := (memS_and_even 29633 pr_29633 (by decide) hn_29633 (not_odd_of_supplied 29633 3 5 pr_29633 hn_29633 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 29633} (by simp [Finset.insert_subset_iff, h65537, hS_29633])
      norm_num at this
    · -- d = 565, forced = [36161]
      have hn_36161 : 36161 ∣ n := startD 565 36161 hdvd (by decide) pr_36161 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_36161 : 36161 ∈ S := (memS_and_even 36161 pr_36161 (by decide) hn_36161 (not_odd_of_supplied 36161 3 5 pr_36161 hn_36161 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 36161} (by simp [Finset.insert_subset_iff, h65537, hS_36161])
      norm_num at this
    · -- d = 577, forced = [36929]
      have hn_36929 : 36929 ∣ n := startD 577 36929 hdvd (by decide) pr_36929 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_36929 : 36929 ∈ S := (memS_and_even 36929 pr_36929 (by decide) hn_36929 (not_odd_of_supplied 36929 3 5 pr_36929 hn_36929 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 36929} (by simp [Finset.insert_subset_iff, h65537, hS_36929])
      norm_num at this
    · -- d = 1735, forced = [44417, 414721]
      have hn_44417 : 44417 ∣ n := startD 1735 44417 hdvd (by decide) pr_44417 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_44417 : 44417 ∈ S := (memS_and_even 44417 pr_44417 (by decide) hn_44417 (not_odd_of_supplied 44417 3 5 pr_44417 hn_44417 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_414721 : 414721 ∣ n := startD 1735 414721 hdvd (by decide) pr_414721 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_414721 : 414721 ∈ S := (memS_and_even 414721 pr_414721 (by decide) hn_414721 (not_odd_of_supplied 414721 7 223 pr_414721 hn_414721 pr_7 (by decide) (by decide) pr_223 (hcore 223 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 44417, 414721} (by simp [Finset.insert_subset_iff, h65537, hS_44417, hS_414721])
      norm_num at this
    · -- d = 3335, forced = [42689, 414721]
      have hn_42689 : 42689 ∣ n := startD 3335 42689 hdvd (by decide) pr_42689 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_42689 : 42689 ∈ S := (memS_and_even 42689 pr_42689 (by decide) hn_42689 (not_odd_of_supplied 42689 3 5 pr_42689 hn_42689 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_414721 : 414721 ∣ n := startD 3335 414721 hdvd (by decide) pr_414721 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_414721 : 414721 ∈ S := (memS_and_even 414721 pr_414721 (by decide) hn_414721 (not_odd_of_supplied 414721 7 223 pr_414721 hn_414721 pr_7 (by decide) (by decide) pr_223 (hcore 223 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 42689, 414721} (by simp [Finset.insert_subset_iff, h65537, hS_42689, hS_414721])
      norm_num at this
    · -- d = 12673, forced = [42689, 70529]
      have hn_42689 : 42689 ∣ n := startD 12673 42689 hdvd (by decide) pr_42689 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_42689 : 42689 ∈ S := (memS_and_even 42689 pr_42689 (by decide) hn_42689 (not_odd_of_supplied 42689 3 5 pr_42689 hn_42689 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_70529 : 70529 ∣ n := startD 12673 70529 hdvd (by decide) pr_70529 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_70529 : 70529 ∈ S := (memS_and_even 70529 pr_70529 (by decide) hn_70529 (not_odd_of_supplied 70529 3 5 pr_70529 hn_70529 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 42689, 70529} (by simp [Finset.insert_subset_iff, h65537, hS_42689, hS_70529])
      norm_num at this
    · -- d = 12797, forced = [61121, 107201]
      have hn_61121 : 61121 ∣ n := startD 12797 61121 hdvd (by decide) pr_61121 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_61121 : 61121 ∈ S := (memS_and_even 61121 pr_61121 (by decide) hn_61121 (not_odd_of_supplied 61121 3 5 pr_61121 hn_61121 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_107201 : 107201 ∣ n := startD 12797 107201 hdvd (by decide) pr_107201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_107201 : 107201 ∈ S := (memS_and_even 107201 pr_107201 (by decide) hn_107201 (not_odd_of_supplied 107201 3 5 pr_107201 hn_107201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 61121, 107201} (by simp [Finset.insert_subset_iff, h65537, hS_61121, hS_107201])
      norm_num at this
    · -- d = 19343, forced = [42689, 215297]
      have hn_42689 : 42689 ∣ n := startD 19343 42689 hdvd (by decide) pr_42689 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_42689 : 42689 ∈ S := (memS_and_even 42689 pr_42689 (by decide) hn_42689 (not_odd_of_supplied 42689 3 5 pr_42689 hn_42689 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_215297 : 215297 ∣ n := startD 19343 215297 hdvd (by decide) pr_215297 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_215297 : 215297 ∈ S := (memS_and_even 215297 pr_215297 (by decide) hn_215297 (not_odd_of_supplied 215297 3 5 pr_215297 hn_215297 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 42689, 215297} (by simp [Finset.insert_subset_iff, h65537, hS_42689, hS_215297])
      norm_num at this
    · -- d = 23249, forced = [44417, 107201]
      have hn_44417 : 44417 ∣ n := startD 23249 44417 hdvd (by decide) pr_44417 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_44417 : 44417 ∈ S := (memS_and_even 44417 pr_44417 (by decide) hn_44417 (not_odd_of_supplied 44417 3 5 pr_44417 hn_44417 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_107201 : 107201 ∣ n := startD 23249 107201 hdvd (by decide) pr_107201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_107201 : 107201 ∈ S := (memS_and_even 107201 pr_107201 (by decide) hn_107201 (not_odd_of_supplied 107201 3 5 pr_107201 hn_107201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 44417, 107201} (by simp [Finset.insert_subset_iff, h65537, hS_44417, hS_107201])
      norm_num at this
    · -- d = 25021, forced = [61121, 67073]
      have hn_61121 : 61121 ∣ n := startD 25021 61121 hdvd (by decide) pr_61121 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_61121 : 61121 ∈ S := (memS_and_even 61121 pr_61121 (by decide) hn_61121 (not_odd_of_supplied 61121 3 5 pr_61121 hn_61121 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_67073 : 67073 ∣ n := startD 25021 67073 hdvd (by decide) pr_67073 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67073 : 67073 ∈ S := (memS_and_even 67073 pr_67073 (by decide) hn_67073 (not_odd_of_supplied 67073 3 5 pr_67073 hn_67073 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 61121, 67073} (by simp [Finset.insert_subset_iff, h65537, hS_61121, hS_67073])
      norm_num at this
    · -- d = 26867, forced = [51329, 107201]
      have hn_51329 : 51329 ∣ n := startD 26867 51329 hdvd (by decide) pr_51329 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_51329 : 51329 ∈ S := (memS_and_even 51329 pr_51329 (by decide) hn_51329 (not_odd_of_supplied 51329 3 5 pr_51329 hn_51329 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_107201 : 107201 ∣ n := startD 26867 107201 hdvd (by decide) pr_107201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_107201 : 107201 ∈ S := (memS_and_even 107201 pr_107201 (by decide) hn_107201 (not_odd_of_supplied 107201 3 5 pr_107201 hn_107201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 51329, 107201} (by simp [Finset.insert_subset_iff, h65537, hS_51329, hS_107201])
      norm_num at this
    · -- d = 33611, forced = [70529, 74177]
      have hn_70529 : 70529 ∣ n := startD 33611 70529 hdvd (by decide) pr_70529 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_70529 : 70529 ∈ S := (memS_and_even 70529 pr_70529 (by decide) hn_70529 (not_odd_of_supplied 70529 3 5 pr_70529 hn_70529 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_74177 : 74177 ∣ n := startD 33611 74177 hdvd (by decide) pr_74177 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_74177 : 74177 ∈ S := (memS_and_even 74177 pr_74177 (by decide) hn_74177 (not_odd_of_supplied 74177 3 5 pr_74177 hn_74177 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 70529, 74177} (by simp [Finset.insert_subset_iff, h65537, hS_70529, hS_74177])
      norm_num at this
    · -- d = 33659, forced = [44417, 155201]
      have hn_44417 : 44417 ∣ n := startD 33659 44417 hdvd (by decide) pr_44417 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_44417 : 44417 ∈ S := (memS_and_even 44417 pr_44417 (by decide) hn_44417 (not_odd_of_supplied 44417 3 5 pr_44417 hn_44417 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_155201 : 155201 ∣ n := startD 33659 155201 hdvd (by decide) pr_155201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_155201 : 155201 ∈ S := (memS_and_even 155201 pr_155201 (by decide) hn_155201 (not_odd_of_supplied 155201 3 5 pr_155201 hn_155201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 44417, 155201} (by simp [Finset.insert_subset_iff, h65537, hS_44417, hS_155201])
      norm_num at this
    · -- d = 33667, forced = [67073, 82241]
      have hn_67073 : 67073 ∣ n := startD 33667 67073 hdvd (by decide) pr_67073 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67073 : 67073 ∈ S := (memS_and_even 67073 pr_67073 (by decide) hn_67073 (not_odd_of_supplied 67073 3 5 pr_67073 hn_67073 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_82241 : 82241 ∣ n := startD 33667 82241 hdvd (by decide) pr_82241 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_82241 : 82241 ∈ S := (memS_and_even 82241 pr_82241 (by decide) hn_82241 (not_odd_of_supplied 82241 3 5 pr_82241 hn_82241 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 67073, 82241} (by simp [Finset.insert_subset_iff, h65537, hS_67073, hS_82241])
      norm_num at this
    · -- d = 35351, forced = [42689, 78017]
      have hn_42689 : 42689 ∣ n := startD 35351 42689 hdvd (by decide) pr_42689 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_42689 : 42689 ∈ S := (memS_and_even 42689 pr_42689 (by decide) hn_42689 (not_odd_of_supplied 42689 3 5 pr_42689 hn_42689 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_78017 : 78017 ∣ n := startD 35351 78017 hdvd (by decide) pr_78017 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_78017 : 78017 ∈ S := (memS_and_even 78017 pr_78017 (by decide) hn_78017 (not_odd_of_supplied 78017 3 5 pr_78017 hn_78017 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 42689, 78017} (by simp [Finset.insert_subset_iff, h65537, hS_42689, hS_78017])
      norm_num at this
    · -- d = 38897, forced = [51329, 155201]
      have hn_51329 : 51329 ∣ n := startD 38897 51329 hdvd (by decide) pr_51329 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_51329 : 51329 ∈ S := (memS_and_even 51329 pr_51329 (by decide) hn_51329 (not_odd_of_supplied 51329 3 5 pr_51329 hn_51329 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_155201 : 155201 ∣ n := startD 38897 155201 hdvd (by decide) pr_155201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_155201 : 155201 ∈ S := (memS_and_even 155201 pr_155201 (by decide) hn_155201 (not_odd_of_supplied 155201 3 5 pr_155201 hn_155201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 51329, 155201} (by simp [Finset.insert_subset_iff, h65537, hS_51329, hS_155201])
      norm_num at this
    · -- d = 40217, forced = [67073, 78593]
      have hn_67073 : 67073 ∣ n := startD 40217 67073 hdvd (by decide) pr_67073 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67073 : 67073 ∈ S := (memS_and_even 67073 pr_67073 (by decide) hn_67073 (not_odd_of_supplied 67073 3 5 pr_67073 hn_67073 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_78593 : 78593 ∣ n := startD 40217 78593 hdvd (by decide) pr_78593 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_78593 : 78593 ∈ S := (memS_and_even 78593 pr_78593 (by decide) hn_78593 (not_odd_of_supplied 78593 3 5 pr_78593 hn_78593 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 67073, 78593} (by simp [Finset.insert_subset_iff, h65537, hS_67073, hS_78593])
      norm_num at this
    · -- d = 40687, forced = [42689, 339649]
      have hn_42689 : 42689 ∣ n := startD 40687 42689 hdvd (by decide) pr_42689 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_42689 : 42689 ∈ S := (memS_and_even 42689 pr_42689 (by decide) hn_42689 (not_odd_of_supplied 42689 3 5 pr_42689 hn_42689 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_339649 : 339649 ∣ n := startD 40687 339649 hdvd (by decide) pr_339649 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_339649 : 339649 ∈ S := (memS_and_even 339649 pr_339649 (by decide) hn_339649 (not_odd_of_supplied 339649 5 19 pr_339649 hn_339649 pr_5 (by decide) (by decide) pr_19 (hcore 19 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 42689, 339649} (by simp [Finset.insert_subset_iff, h65537, hS_42689, hS_339649])
      norm_num at this
    · -- d = 44689, forced = [42689, 107201]
      have hn_42689 : 42689 ∣ n := startD 44689 42689 hdvd (by decide) pr_42689 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_42689 : 42689 ∈ S := (memS_and_even 42689 pr_42689 (by decide) hn_42689 (not_odd_of_supplied 42689 3 5 pr_42689 hn_42689 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_107201 : 107201 ∣ n := startD 44689 107201 hdvd (by decide) pr_107201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_107201 : 107201 ∈ S := (memS_and_even 107201 pr_107201 (by decide) hn_107201 (not_odd_of_supplied 107201 3 5 pr_107201 hn_107201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 42689, 107201} (by simp [Finset.insert_subset_iff, h65537, hS_42689, hS_107201])
      norm_num at this
    · -- d = 45457, forced = [44417, 67073]
      have hn_44417 : 44417 ∣ n := startD 45457 44417 hdvd (by decide) pr_44417 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_44417 : 44417 ∈ S := (memS_and_even 44417 pr_44417 (by decide) hn_44417 (not_odd_of_supplied 44417 3 5 pr_44417 hn_44417 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_67073 : 67073 ∣ n := startD 45457 67073 hdvd (by decide) pr_67073 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67073 : 67073 ∈ S := (memS_and_even 67073 pr_67073 (by decide) hn_67073 (not_odd_of_supplied 67073 3 5 pr_67073 hn_67073 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 44417, 67073} (by simp [Finset.insert_subset_iff, h65537, hS_44417, hS_67073])
      norm_num at this
    · -- d = 46243, forced = [67073, 67777]
      have hn_67073 : 67073 ∣ n := startD 46243 67073 hdvd (by decide) pr_67073 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67073 : 67073 ∈ S := (memS_and_even 67073 pr_67073 (by decide) hn_67073 (not_odd_of_supplied 67073 3 5 pr_67073 hn_67073 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_67777 : 67777 ∣ n := startD 46243 67777 hdvd (by decide) pr_67777 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67777 : 67777 ∈ S := (memS_and_even 67777 pr_67777 (by decide) hn_67777 ((fun hodd => let hqn := step_odd 67777 33889 pr_67777 hn_67777 hodd pr_33889 (by decide) (by decide); not_odd_of_supplied 33889 5 19 pr_33889 hqn pr_5 (by decide) (by decide) pr_19 (hcore 19 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (odd_of_lt40420 33889 pr_33889 (by decide) (by decide) (by decide) hqn)))).1
      have := hsub_prod {65537, 67073, 67777} (by simp [Finset.insert_subset_iff, h65537, hS_67073, hS_67777])
      norm_num at this
    · -- d = 47357, forced = [42689, 104513]
      have hn_42689 : 42689 ∣ n := startD 47357 42689 hdvd (by decide) pr_42689 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_42689 : 42689 ∈ S := (memS_and_even 42689 pr_42689 (by decide) hn_42689 (not_odd_of_supplied 42689 3 5 pr_42689 hn_42689 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_104513 : 104513 ∣ n := startD 47357 104513 hdvd (by decide) pr_104513 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_104513 : 104513 ∈ S := (memS_and_even 104513 pr_104513 (by decide) hn_104513 (not_odd_of_supplied 104513 3 5 pr_104513 hn_104513 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 42689, 104513} (by simp [Finset.insert_subset_iff, h65537, hS_42689, hS_104513])
      norm_num at this
    · -- d = 47503, forced = [45377, 107201]
      have hn_45377 : 45377 ∣ n := startD 47503 45377 hdvd (by decide) pr_45377 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_45377 : 45377 ∈ S := (memS_and_even 45377 pr_45377 (by decide) hn_45377 (not_odd_of_supplied 45377 3 5 pr_45377 hn_45377 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_107201 : 107201 ∣ n := startD 47503 107201 hdvd (by decide) pr_107201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_107201 : 107201 ∈ S := (memS_and_even 107201 pr_107201 (by decide) hn_107201 (not_odd_of_supplied 107201 3 5 pr_107201 hn_107201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 45377, 107201} (by simp [Finset.insert_subset_iff, h65537, hS_45377, hS_107201])
      norm_num at this
    · -- d = 49087, forced = [61121, 82241]
      have hn_61121 : 61121 ∣ n := startD 49087 61121 hdvd (by decide) pr_61121 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_61121 : 61121 ∈ S := (memS_and_even 61121 pr_61121 (by decide) hn_61121 (not_odd_of_supplied 61121 3 5 pr_61121 hn_61121 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_82241 : 82241 ∣ n := startD 49087 82241 hdvd (by decide) pr_82241 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_82241 : 82241 ∈ S := (memS_and_even 82241 pr_82241 (by decide) hn_82241 (not_odd_of_supplied 82241 3 5 pr_82241 hn_82241 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 61121, 82241} (by simp [Finset.insert_subset_iff, h65537, hS_61121, hS_82241])
      norm_num at this
    · -- d = 49915, forced = [47681, 107201]
      have hn_47681 : 47681 ∣ n := startD 49915 47681 hdvd (by decide) pr_47681 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_47681 : 47681 ∈ S := (memS_and_even 47681 pr_47681 (by decide) hn_47681 (not_odd_of_supplied 47681 3 5 pr_47681 hn_47681 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_107201 : 107201 ∣ n := startD 49915 107201 hdvd (by decide) pr_107201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_107201 : 107201 ∈ S := (memS_and_even 107201 pr_107201 (by decide) hn_107201 (not_odd_of_supplied 107201 3 5 pr_107201 hn_107201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 47681, 107201} (by simp [Finset.insert_subset_iff, h65537, hS_47681, hS_107201])
      norm_num at this
    · -- d = 50719, forced = [48449, 107201]
      have hn_48449 : 48449 ∣ n := startD 50719 48449 hdvd (by decide) pr_48449 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_48449 : 48449 ∈ S := (memS_and_even 48449 pr_48449 (by decide) hn_48449 (not_odd_of_supplied 48449 3 5 pr_48449 hn_48449 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_107201 : 107201 ∣ n := startD 50719 107201 hdvd (by decide) pr_107201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_107201 : 107201 ∈ S := (memS_and_even 107201 pr_107201 (by decide) hn_107201 (not_odd_of_supplied 107201 3 5 pr_107201 hn_107201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 48449, 107201} (by simp [Finset.insert_subset_iff, h65537, hS_48449, hS_107201])
      norm_num at this
    · -- d = 52531, forced = [51329, 67073]
      have hn_51329 : 51329 ∣ n := startD 52531 51329 hdvd (by decide) pr_51329 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_51329 : 51329 ∈ S := (memS_and_even 51329 pr_51329 (by decide) hn_51329 (not_odd_of_supplied 51329 3 5 pr_51329 hn_51329 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_67073 : 67073 ∣ n := startD 52531 67073 hdvd (by decide) pr_67073 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67073 : 67073 ∈ S := (memS_and_even 67073 pr_67073 (by decide) hn_67073 (not_odd_of_supplied 67073 3 5 pr_67073 hn_67073 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 51329, 67073} (by simp [Finset.insert_subset_iff, h65537, hS_51329, hS_67073])
      norm_num at this
    · -- d = 55151, forced = [67073, 80833]
      have hn_67073 : 67073 ∣ n := startD 55151 67073 hdvd (by decide) pr_67073 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67073 : 67073 ∈ S := (memS_and_even 67073 pr_67073 (by decide) hn_67073 (not_odd_of_supplied 67073 3 5 pr_67073 hn_67073 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_80833 : 80833 ∣ n := startD 55151 80833 hdvd (by decide) pr_80833 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_80833 : 80833 ∈ S := (memS_and_even 80833 pr_80833 (by decide) hn_80833 ((fun hodd => let hqn := step_odd 80833 13 pr_80833 hn_80833 hodd pr_13 (by decide) (by decide); not_odd_of_supplied 13 7 223 pr_13 hqn pr_7 (by decide) (by decide) pr_223 (hcore 223 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (odd_of_lt40420 13 pr_13 (by decide) (by decide) (by decide) hqn)))).1
      have := hsub_prod {65537, 67073, 80833} (by simp [Finset.insert_subset_iff, h65537, hS_67073, hS_80833])
      norm_num at this
    · -- d = 55945, forced = [53441, 107201]
      have hn_53441 : 53441 ∣ n := startD 55945 53441 hdvd (by decide) pr_53441 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_53441 : 53441 ∈ S := (memS_and_even 53441 pr_53441 (by decide) hn_53441 (not_odd_of_supplied 53441 3 5 pr_53441 hn_53441 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_107201 : 107201 ∣ n := startD 55945 107201 hdvd (by decide) pr_107201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_107201 : 107201 ∈ S := (memS_and_even 107201 pr_107201 (by decide) hn_107201 (not_odd_of_supplied 107201 3 5 pr_107201 hn_107201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 53441, 107201} (by simp [Finset.insert_subset_iff, h65537, hS_53441, hS_107201])
      norm_num at this
    · -- d = 58637, forced = [61121, 78593]
      have hn_61121 : 61121 ∣ n := startD 58637 61121 hdvd (by decide) pr_61121 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_61121 : 61121 ∈ S := (memS_and_even 61121 pr_61121 (by decide) hn_61121 (not_odd_of_supplied 61121 3 5 pr_61121 hn_61121 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_78593 : 78593 ∣ n := startD 58637 78593 hdvd (by decide) pr_78593 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_78593 : 78593 ∈ S := (memS_and_even 78593 pr_78593 (by decide) hn_78593 (not_odd_of_supplied 78593 3 5 pr_78593 hn_78593 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 61121, 78593} (by simp [Finset.insert_subset_iff, h65537, hS_61121, hS_78593])
      norm_num at this
    · -- d = 60031, forced = [44417, 265729]
      have hn_44417 : 44417 ∣ n := startD 60031 44417 hdvd (by decide) pr_44417 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_44417 : 44417 ∈ S := (memS_and_even 44417 pr_44417 (by decide) hn_44417 (not_odd_of_supplied 44417 3 5 pr_44417 hn_44417 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_265729 : 265729 ∣ n := startD 60031 265729 hdvd (by decide) pr_265729 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_265729 : 265729 ∈ S := (memS_and_even 265729 pr_265729 (by decide) hn_265729 (not_odd_of_supplied 265729 5 19 pr_265729 hn_265729 pr_5 (by decide) (by decide) pr_19 (hcore 19 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 44417, 265729} (by simp [Finset.insert_subset_iff, h65537, hS_44417, hS_265729])
      norm_num at this
    · -- d = 62113, forced = [44417, 366593]
      have hn_44417 : 44417 ∣ n := startD 62113 44417 hdvd (by decide) pr_44417 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_44417 : 44417 ∈ S := (memS_and_even 44417 pr_44417 (by decide) hn_44417 (not_odd_of_supplied 44417 3 5 pr_44417 hn_44417 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_366593 : 366593 ∣ n := startD 62113 366593 hdvd (by decide) pr_366593 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_366593 : 366593 ∈ S := (memS_and_even 366593 pr_366593 (by decide) hn_366593 (not_odd_of_supplied 366593 3 5 pr_366593 hn_366593 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 44417, 366593} (by simp [Finset.insert_subset_iff, h65537, hS_44417, hS_366593])
      norm_num at this
    · -- d = 64699, forced = [42689, 155201]
      have hn_42689 : 42689 ∣ n := startD 64699 42689 hdvd (by decide) pr_42689 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_42689 : 42689 ∈ S := (memS_and_even 42689 pr_42689 (by decide) hn_42689 (not_odd_of_supplied 42689 3 5 pr_42689 hn_42689 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_155201 : 155201 ∣ n := startD 64699 155201 hdvd (by decide) pr_155201 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_155201 : 155201 ∈ S := (memS_and_even 155201 pr_155201 (by decide) hn_155201 (not_odd_of_supplied 155201 3 5 pr_155201 hn_155201 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 42689, 155201} (by simp [Finset.insert_subset_iff, h65537, hS_42689, hS_155201])
      norm_num at this
    · -- d = 66277, forced = [44417, 61121]
      have hn_44417 : 44417 ∣ n := startD 66277 44417 hdvd (by decide) pr_44417 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_44417 : 44417 ∈ S := (memS_and_even 44417 pr_44417 (by decide) hn_44417 (not_odd_of_supplied 44417 3 5 pr_44417 hn_44417 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_61121 : 61121 ∣ n := startD 66277 61121 hdvd (by decide) pr_61121 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_61121 : 61121 ∈ S := (memS_and_even 61121 pr_61121 (by decide) hn_61121 (not_odd_of_supplied 61121 3 5 pr_61121 hn_61121 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 44417, 61121} (by simp [Finset.insert_subset_iff, h65537, hS_44417, hS_61121])
      norm_num at this
    · -- d = 66679, forced = [67073, 97729]
      have hn_67073 : 67073 ∣ n := startD 66679 67073 hdvd (by decide) pr_67073 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_67073 : 67073 ∈ S := (memS_and_even 67073 pr_67073 (by decide) hn_67073 (not_odd_of_supplied 67073 3 5 pr_67073 hn_67073 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have hn_97729 : 97729 ∣ n := startD 66679 97729 hdvd (by decide) pr_97729 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      have hS_97729 : 97729 ∈ S := (memS_and_even 97729 pr_97729 (by decide) hn_97729 (not_odd_of_supplied 97729 5 19 pr_97729 hn_97729 pr_5 (by decide) (by decide) pr_19 (hcore 19 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))).1
      have := hsub_prod {65537, 67073, 97729} (by simp [Finset.insert_subset_iff, h65537, hS_67073, hS_97729])
      norm_num at this
  · intro j q hjq hmod
    have h65537n : 65537 ∣ n := dvd_trans (dvd_pow_self 65537 (by decide)) ((hs 65537).mp h65537).2.2
    have start65537 : ∀ (j q : ℕ), n.factorization 65537 % 2 ^ (j + 1) = 2 ^ j →
        q.Prime → q ≠ 2 → q ∣ 1 + 65537 ^ (2 ^ j) → q ∣ n := by
      intro j q hmod' hq hq2 hqd
      have hmod2 : n.factorization 65537 % (2 * 2 ^ j) = 2 ^ j := by
        simpa [pow_succ, mul_comm] using hmod'
      have h1 : q ∣ 2 * n := dvd_trans hqd (dvd_trans (one_add_pow_dvd_of_mod hmod2) (hpfact 65537 pr_65537 h65537n))
      exact (hq.dvd_mul.mp h1).resolve_left (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hjq
    rcases hjq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hqn : 70657 ∣ n := start65537 9 70657 hmod pr_70657 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      exact memS_and_even 70657 pr_70657 (by decide) hqn
        (not_odd_of_supplied 70657 7 223 pr_70657 hqn pr_7 (by decide) (by decide) pr_223 (hcore 223 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))
    · have hqn : 4513793 ∣ n := start65537 12 4513793 hmod pr_4513793 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      exact memS_and_even 4513793 pr_4513793 (by decide) hqn
        (not_odd_of_supplied 4513793 3 5 pr_4513793 hqn pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))
    · have hqn : 3604481 ∣ n := start65537 15 3604481 hmod pr_3604481 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      exact memS_and_even 3604481 pr_3604481 (by decide) hqn
        (not_odd_of_supplied 3604481 3 5 pr_3604481 hqn pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))
    · have hqn : 786433 ∣ n := start65537 17 786433 hmod pr_786433 (by decide) (dvd_one_add_pow_zmod (by reduce_mod_char))
      exact memS_and_even 786433 pr_786433 (by decide) hqn (fun hodd =>
        let h11 : 11 ∣ n := step_odd 786433 11 pr_786433 hqn hodd pr_11 (by decide) (by decide)
        not_odd_of_supplied 11 3 5 pr_11 h11 pr_3 (by decide) (by decide) pr_5 (hcore 5 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
          (odd_of_lt40420 11 pr_11 (by decide) (by decide) (by decide) h11))

