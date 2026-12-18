import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H4_R41

/-! Bounds for the product of unitary divisor factors when three does not divide the number. -/

namespace Erdos1052FreiBound

def progression (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => b * progression (b + 6) k

lemma progression_mono (k b c : ℕ) (h : b ≤ c) :
    progression b k ≤ progression c k := by
  induction k generalizing b c with
  | zero => rfl
  | succ k ih =>
    exact Nat.mul_le_mul h (ih _ _ (by omega))

lemma spaced_product (S : Finset ℕ) (b k : ℕ) (hk : S.card ≤ k)
    (hb : b % 6 = 1) (hS : ∀ q ∈ S, b ≤ q ∧ q % 6 = 1) :
    (∏ q ∈ S, (1 + q)) * progression b k ≤
      (∏ q ∈ S, q) * progression (b + 1) k := by
  induction S using Finset.induction_on_min generalizing b k with
  | empty => simpa using progression_mono k b (b + 1) (by omega)
  | insert q S hlt ih =>
    have hnot : q ∉ S := fun h => (hlt q h).false
    have hq := hS q (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem hnot] at hk
    cases k with
    | zero => omega
    | succ k =>
      have htail := ih (b + 6) k (by omega) (by omega) (by
        intro x hx
        have h := hS x (Finset.mem_insert_of_mem hx)
        have := hlt x hx
        omega)
      have hfirst : (1 + q) * b ≤ q * (b + 1) := by nlinarith [hq.1]
      rw [Finset.prod_insert hnot, Finset.prod_insert hnot, progression, progression]
      have e : b + 6 + 1 = b + 1 + 6 := by omega
      rw [e] at htail
      calc
        _ = ((1 + q) * b) * ((∏ x ∈ S, (1 + x)) * progression (b + 6) k) := by ac_rfl
        _ ≤ (q * (b + 1)) * ((∏ x ∈ S, x) * progression (b + 1 + 6) k) :=
          Nat.mul_le_mul hfirst htail
        _ = _ := by ac_rfl

set_option maxRecDepth 4096 in
lemma numerical_bound : ∀ i : Fin 25, 0 < i.val →
    (1 + 2 ^ (2 * i.val)) * progression 8 (2 * i.val + 1) <
      2 * 2 ^ (2 * i.val) * progression 7 (2 * i.val + 1) := by
  decide +kernel

lemma exponent_bound (a : ℕ) (ha : 0 < a) (he : Even a) (S : Finset ℕ)
    (hk : S.card ≤ a + 1) (hS : ∀ q ∈ S, 7 ≤ q ∧ q % 6 = 1)
    (hbalance : (1 + 2 ^ a) * (∏ q ∈ S, (1 + q)) = 2 * 2 ^ a * (∏ q ∈ S, q)) :
    50 ≤ a := by
  by_contra! hsmall
  obtain ⟨i, hi⟩ := he
  have hnum := numerical_bound ⟨i, by omega⟩ (by change 0 < i; omega)
  change (1 + 2 ^ (2 * i)) * progression 8 (2 * i + 1) <
    2 * 2 ^ (2 * i) * progression 7 (2 * i + 1) at hnum
  rw [show 2 * i = a by omega] at hnum
  have hprod := spaced_product S 7 (a + 1) hk (by decide) hS
  have hpos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => by
    have := (hS q hq).1
    omega
  exact (lt_irrefl ((2 * 2 ^ a * (∏ q ∈ S, q)) * progression 7 (a + 1))) <| calc
    _ = (1 + 2 ^ a) * ((∏ q ∈ S, (1 + q)) * progression 7 (a + 1)) := by
      rw [← hbalance, Nat.mul_assoc]
    _ ≤ (1 + 2 ^ a) * ((∏ q ∈ S, q) * progression 8 (a + 1)) :=
      Nat.mul_le_mul_left _ hprod
    _ = ((1 + 2 ^ a) * progression 8 (a + 1)) * (∏ q ∈ S, q) := by ac_rfl
    _ < (2 * 2 ^ a * progression 7 (a + 1)) * (∏ q ∈ S, q) :=
      Nat.mul_lt_mul_of_pos_right hnum hpos
    _ = _ := by ac_rfl

open OMA.R_Erdos1052_erdos_1052_R1

lemma power_residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hq : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans (Nat.ordProj_dvd n p))
  have hsucc : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hp
  have hnext : ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro h
    have := h.trans hsucc
    omega
  omega

lemma odd_power_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (htwo : 2 ∈ n.primeFactors) (h3 : ¬ 3 ∣ n) (he : Even (n.factorization 2)) :
    50 ≤ n.factorization 2 := by
  let P := n.primeFactors.erase 2
  let f := fun p : ℕ => p ^ n.factorization p
  let S := P.image f
  have hexp {p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hp)
  have hinj : Set.InjOn f (↑P) := by
    intro p hp r hr heq
    have hp' := Finset.mem_of_mem_erase hp
    have hr' := Finset.mem_of_mem_erase hr
    have hfp := Nat.primeFactors_prime_pow (hexp hp').ne' (Nat.prime_of_mem_primeFactors hp')
    have hfr := Nat.primeFactors_prime_pow (hexp hr').ne' (Nat.prime_of_mem_primeFactors hr')
    change f p = f r at heq
    change (f p).primeFactors = {p} at hfp
    rw [heq, hfr] at hfp
    exact (Finset.singleton_inj.mp hfp).symm
  apply exponent_bound (n.factorization 2) (hexp htwo) he S
  · have hk := card_odd_primeFactors_le hn
    rw [Finset.filter_ne', ← Nat.factorization_def n Nat.prime_two] at hk
    exact (Finset.card_image_le).trans hk
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpn
    have hm := power_residue hn h3 hpn
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    have hpar := Nat.odd_iff.mp hodd
    have hgt : 1 < p ^ n.factorization p := one_lt_pow' hpp.one_lt (hexp hpn).ne'
    change 7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1
    omega
  · have hself : f 2 * (∏ p ∈ P, f p) = n :=
      (Finset.mul_prod_erase n.primeFactors f htwo).trans (prod_primeFactors_pow_self hn.2.ne')
    have hsum : (1 + f 2) * (∏ p ∈ P, (1 + f p)) = 2 * n :=
      (Finset.mul_prod_erase n.primeFactors (fun p => 1 + f p) htwo).trans (prod_eq_two_mul hn)
    change (1 + f 2) * (∏ q ∈ P.image f, (1 + q)) = 2 * f 2 * (∏ q ∈ P.image f, q)
    rw [Finset.prod_image hinj, Finset.prod_image hinj, Nat.mul_assoc, hself, hsum]

end Erdos1052FreiBound

open Erdos1052FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H4_R41.H1 := by
  intro n hn h3
  have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have hp : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.2.ne'⟩
  rw [← Nat.factorization_def n Nat.prime_two]
  have he : Even (n.factorization 2) := by
    by_contra h
    have hodd : n.factorization 2 % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h)
    have hnext := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.three_dvd_two_pow_add_one hodd
    have hm := power_residue hn h3 hp
    omega
  exact ⟨he, odd_power_balance hn hp h3 he, fun _ hp' _ => power_residue hn h3 hp'⟩
