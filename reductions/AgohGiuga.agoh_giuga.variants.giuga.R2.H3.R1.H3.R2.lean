import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1

-- Reduction AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R2 of step AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3
-- Credit: @minzhi4

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2

open OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1
  (prod_primeFactors_of_sqf sum_div_eq_mul_add_one)

/-- In the first branch an odd product of factors equal to minus one modulo four
forces the reciprocal sum and the factor count to add to one modulo sixteen. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → n % 3 = 1 →
    n % 4 = 3 → n.primeFactors.card % 4 = 1 → 5000000 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, 7 ≤ p ∧ p % 4 = 3) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k : ℕ, 4 ≤ k ∧ 4 ∣ k ∧ (k + n.primeFactors.card) % 16 = 1 ∧
      ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) → False

/-- In the second branch the local divisibility condition forces every prime
factor to be eleven modulo twelve. The reciprocal identity then lifts modulo 144. -/
def H2 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → n % 12 = 11 →
    n.primeFactors.card % 4 = 1 → 5000000 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, 7 ≤ p ∧ p % 12 = 11) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k : ℕ, 4 ≤ k ∧ 4 ∣ k ∧ (k + n.primeFactors.card) % 144 = 1 ∧
      ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) → False

lemma factor_param {m : ℕ} (hm : 0 < m) (p : ℕ) (hp : p % m = m - 1) :
    (p : ZMod (m * m)) = -1 + m * ((p / m + 1 : ℕ) : ZMod (m * m)) := by
  have h : p + 1 = m * (p / m + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hdiv := Nat.mod_add_div p m
    omega
  have hc := congrArg (fun x : ℕ => (x : ZMod (m * m))) h
  push_cast at hc ⊢
  linear_combination hc

lemma factor_inverse {m : ℕ} (hm : 0 < m) (p : ℕ) (hp : p % m = m - 1) :
    (p : ZMod (m * m)) * (-(p : ZMod (m * m)) - 2) = 1 := by
  rw [factor_param hm p hp]
  have hz : (m : ZMod (m * m)) * m = 0 := by rw [← Nat.cast_mul, ZMod.natCast_self]
  linear_combination -(((p / m + 1 : ℕ) : ZMod (m * m)) ^ 2) * hz

lemma product_linear {m : ℕ} (hm : 0 < m) (s : Finset ℕ) (hs : ∀ p ∈ s, p % m = m - 1) :
    ∃ t : ZMod (m * m), (∏ p ∈ s, -(p : ZMod (m * m))) = 1 - m * t ∧
      (∑ p ∈ s, (p : ZMod (m * m))) + s.card = m * t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert p s hps ih =>
    obtain ⟨t, hprod, hsum⟩ := ih (fun a ha => hs a (Finset.mem_insert_of_mem ha))
    let u : ZMod (m * m) := ((p / m + 1 : ℕ) : ZMod (m * m))
    have hp : (p : ZMod (m * m)) = -1 + m * u := factor_param hm p (hs p (Finset.mem_insert_self p s))
    have hz : (m : ZMod (m * m)) * m = 0 := by rw [← Nat.cast_mul, ZMod.natCast_self]
    refine ⟨u + t, ?_, ?_⟩
    · rw [Finset.prod_insert hps, hp, hprod]
      linear_combination (u*t)*hz
    · rw [Finset.sum_insert hps, Finset.card_insert_of_notMem hps, Nat.cast_add, Nat.cast_one, hp]
      linear_combination hsum

/-- If all factors are minus one modulo m, the integer reciprocal-sum identity lifts modulo m squared. -/
theorem sum_card_mod_square {m : ℕ} (hm : 0 < m) (n k : ℕ) (s : Finset ℕ)
    (hn : n % m = m - 1) (hs : ∀ p ∈ s, p % m = m - 1) (ho : Odd s.card)
    (hd : ∀ p ∈ s, p ∣ n) (hp : ∏ p ∈ s, p = n)
    (hk : ∑ p ∈ s, n / p = k * n + 1) : (k + s.card) % (m * m) = 1 % (m * m) := by
  obtain ⟨t, hprod, hsum⟩ := product_linear hm s hs
  have hcastprod : (∏ p ∈ s, (p : ZMod (m * m))) = (n : ZMod (m * m)) := by
    rw [← Nat.cast_prod, hp]
  rw [Finset.prod_neg, ho.neg_one_pow, hcastprod, neg_one_mul] at hprod
  have hquot (p : ℕ) (hps : p ∈ s) :
      ((n / p : ℕ) : ZMod (m * m)) = (n : ZMod (m * m)) * (-(p : ZMod (m * m)) - 2) := by
    have hfac : ((n / p : ℕ) : ZMod (m * m)) * (p : ZMod (m * m)) = n := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (hd p hps)]
    rw [← hfac, mul_assoc, factor_inverse hm p (hs p hps), mul_one]
  have h := congrArg (fun x : ℕ => (x : ZMod (m * m))) hk
  push_cast at h
  rw [Finset.sum_congr rfl hquot, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul] at h
  have hi := factor_inverse hm n hn
  have hval : (k : ZMod (m * m)) + s.card = 1 := by
    linear_combination (-(n : ZMod (m * m)) - 2) * (-h) +
      (-((∑ p ∈ s, (p : ZMod (m * m)))) - 2 * (s.card : ZMod (m * m)) - k) * hi - hsum - hprod
  exact (ZMod.natCast_eq_natCast_iff' (k + s.card) 1 (m * m)).mp (by push_cast; exact hval)

theorem primeFactor_mod_twelve {n p : ℕ} (hn : n % 3 = 2)
    (hp : p ∈ n.primeFactors) (hp4 : p % 4 = 3)
    (hdiv : p * (p - 1) ∣ n / p - 1) : p % 12 = 11 := by
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hnpos : 0 < n := by omega
  have hppos : 0 < p := by omega
  have hqpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hnpos hpn) hppos
  have hp3 : p % 3 = 2 := by
    by_contra hne
    have hp1 : p % 3 = 1 := by
      by_contra hne1
      have hzero : p % 3 = 0 := by omega
      have hnzero := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero hzero).trans hpn)
      omega
    have hthree : 3 ∣ p - 1 := by omega
    have hqdiv : 3 ∣ n / p - 1 := hthree.trans ((dvd_mul_left (p - 1) p).trans hdiv)
    have hq : (n / p) % 3 = 1 := by omega
    have hmod := congrArg (fun z : ℕ => z % 3) (Nat.div_mul_cancel hpn)
    change (n / p * p) % 3 = n % 3 at hmod
    rw [Nat.mul_mod, hp1, hq, hn] at hmod
    contradiction
  omega

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1.H3 := by
  intro h1 h2 n hc hsq hodd h3 hn4 hcard hlarge hpr hkor hpair hex
  obtain ⟨k, hk, hk4, hsum⟩ := hex
  have hn0 : n ≠ 0 := by omega
  have hprod := prod_primeFactors_of_sqf hsq hn0
  have hint := sum_div_eq_mul_add_one hn0 hsum
  have hoddcard : Odd n.primeFactors.card := Nat.odd_iff.mpr (by omega)
  have hd : ∀ p ∈ n.primeFactors, p ∣ n := fun _ hp => Nat.dvd_of_mem_primeFactors hp
  by_cases hn3 : n % 3 = 1
  · have h16 := sum_card_mod_square (m := 4) (by decide) n k n.primeFactors
      hn4 (fun p hp => (hpr p hp).2) hoddcard hd hprod hint
    exact h1 n hc hsq hodd hn3 hn4 hcard hlarge hpr hkor hpair ⟨k, hk, hk4, h16, hsum⟩
  · have hn3' : n % 3 = 2 := by omega
    have hn12 : n % 12 = 11 := by omega
    have hp12 : ∀ p ∈ n.primeFactors, p % 12 = 11 :=
      fun p hp => primeFactor_mod_twelve hn3' hp (hpr p hp).2 (hkor p hp)
    have h144 := sum_card_mod_square (m := 12) (by decide) n k n.primeFactors
      hn12 hp12 hoddcard hd hprod hint
    exact h2 n hc hsq hodd hn12 hcard hlarge (fun p hp => ⟨(hpr p hp).1, hp12 p hp⟩)
      hkor hpair ⟨k, hk, hk4, h144, hsum⟩

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2
