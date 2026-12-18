import OMAReductions.R_Erdos1052_erdos_1052_R42
import Mathlib

-- Step Erdos1052.erdos_1052.R42.H1 by faddat (claude-code, claude-opus-5-5)
-- Unitary divisors correspond to subsets of the prime factors, so there are 2^w of them and the sum
-- of their squares is prod (1 + p^(2a)). Since prod (1 + 1/m^2) over odd m from 3 to M is at most
-- (3/2)(M+1)/(M+2) (telescoping), prod (1 + p^(-2a)) is at most (257/256)(3/2) = 771/512 when
-- 16 divides n. Cauchy-Schwarz gives the last bound.

namespace O6e1052r42

open OMA.R_Erdos1052_erdos_1052_R42

abbrev UD (n : ℕ) : Finset ℕ := Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors

theorem card_udiv {n : ℕ} (hn : n ≠ 0) : (UD n).card = 2 ^ n.primeFactors.card := by
  rw [← Finset.card_powerset]
  exact Finset.card_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))

theorem sum_sq {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ UD n, d ^ 2 = ∏ p ∈ n.primeFactors, (1 + p ^ (2 * n.factorization p)) := by
  have h1 : ∑ d ∈ UD n, d ^ 2 =
      ∑ S ∈ n.primeFactors.powerset, (∏ p ∈ S, p ^ n.factorization p) ^ 2 :=
    Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
      (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
      (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
      (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
      (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
      (fun d hd => congrArg (· ^ 2) (eq_ppart_of_mem_udiv hd))
  rw [h1, show ∏ p ∈ n.primeFactors, (1 + p ^ (2 * n.factorization p)) =
      ∏ p ∈ n.primeFactors, (p ^ (2 * n.factorization p) + 1) from
      Finset.prod_congr rfl (fun p _ => add_comm _ _), Finset.prod_add]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_const_one, mul_one, ← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun p _ => by ring)

theorem step (K : ℚ) (hK : 0 ≤ K) :
    (2 * K + 2) / (2 * K + 3) * (1 + 1 / (2 * K + 3) ^ 2) ≤ (2 * K + 4) / (2 * K + 5) := by
  have h1 : (1 : ℚ) + 1 / (2 * K + 3) ^ 2 = ((2 * K + 3) ^ 2 + 1) / (2 * K + 3) ^ 2 := by
    field_simp
  rw [h1, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hK hK, mul_nonneg (mul_nonneg hK hK) hK]

theorem tele (K : ℕ) :
    ∏ j ∈ Finset.range K, (1 + 1 / (2 * (j : ℚ) + 3) ^ 2) ≤
      3 / 2 * ((2 * (K : ℚ) + 2) / (2 * K + 3)) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.prod_range_succ]
    calc _ ≤ 3 / 2 * ((2 * (K : ℚ) + 2) / (2 * K + 3)) * (1 + 1 / (2 * (K : ℚ) + 3) ^ 2) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ 3 / 2 * ((2 * (K : ℚ) + 4) / (2 * K + 5)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (step K (by positivity)) (by norm_num)
      _ = 3 / 2 * ((2 * ((K + 1 : ℕ) : ℚ) + 2) / (2 * ((K + 1 : ℕ) : ℚ) + 3)) := by
          push_cast; ring

theorem odd_bound (O : Finset ℕ) (hO : ∀ p ∈ O, p.Prime ∧ p ≠ 2) :
    ∏ p ∈ O, (1 + 1 / (p : ℚ) ^ 2) ≤ 3 / 2 := by
  have hsub : O ⊆ (Finset.range (O.sup id + 1)).image (fun j => 2 * j + 3) := by
    intro p hp
    obtain ⟨hpp, h2⟩ := hO p hp
    have := hpp.two_le
    have hodd := Nat.odd_iff.mp (hpp.odd_of_ne_two h2)
    have hle : p ≤ O.sup id := Finset.le_sup (f := id) hp
    rw [Finset.mem_image]
    exact ⟨(p - 3) / 2, Finset.mem_range.mpr (by omega), by omega⟩
  calc ∏ p ∈ O, (1 + 1 / (p : ℚ) ^ 2)
      ≤ ∏ m ∈ (Finset.range (O.sup id + 1)).image (fun j => 2 * j + 3), (1 + 1 / ((m : ℕ) : ℚ) ^ 2) :=
        Finset.prod_le_prod_of_subset_of_one_le hsub (fun _ _ => by positivity)
          (fun _ _ _ => le_add_of_nonneg_right (by positivity))
    _ = ∏ j ∈ Finset.range (O.sup id + 1), (1 + 1 / (2 * (j : ℚ) + 3) ^ 2) := by
        rw [Finset.prod_image (fun a _ b _ h => by omega)]
        norm_num
    _ ≤ 3 / 2 * ((2 * ((O.sup id + 1 : ℕ) : ℚ) + 2) / (2 * ((O.sup id + 1 : ℕ) : ℚ) + 3)) :=
        tele _
    _ ≤ 3 / 2 := by
        have : (2 * ((O.sup id + 1 : ℕ) : ℚ) + 2) / (2 * ((O.sup id + 1 : ℕ) : ℚ) + 3) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith

theorem big (n : ℕ) (hn : n ≠ 0) (h4 : 4 ≤ n.factorization 2)
    (hpow : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n) :
    512 * ∏ p ∈ n.primeFactors, (1 + p ^ (2 * n.factorization p)) ≤ 771 * n ^ 2 := by
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn⟩
  have hn2 : (n : ℚ) ^ 2 = ∏ p ∈ n.primeFactors, (p : ℚ) ^ (2 * n.factorization p) := by
    have e : (n : ℚ) = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) := by rw [hpow]
    rw [e]
    push_cast
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun p _ => by ring)
  have hfac : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ (2 * n.factorization p)) =
      (∏ p ∈ n.primeFactors, (p : ℚ) ^ (2 * n.factorization p)) *
        ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ (2 * n.factorization p)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have : (p : ℚ) ^ (2 * n.factorization p) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
    field_simp
    ring
  have hbound : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ (2 * n.factorization p)) ≤ 771 / 512 := by
    rw [← Finset.mul_prod_erase _ _ h2mem]
    have hA : 1 + 1 / (2 : ℚ) ^ (2 * n.factorization 2) ≤ 257 / 256 := by
      have h8 : (256 : ℚ) ≤ 2 ^ (2 * n.factorization 2) := by
        calc (256 : ℚ) = 2 ^ 8 := by norm_num
          _ ≤ 2 ^ (2 * n.factorization 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have : 1 / (2 : ℚ) ^ (2 * n.factorization 2) ≤ 1 / 256 :=
        one_div_le_one_div_of_le (by norm_num) h8
      linarith
    have hB : ∏ p ∈ n.primeFactors.erase 2, (1 + 1 / (p : ℚ) ^ (2 * n.factorization p)) ≤ 3 / 2 := by
      refine le_trans (Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => ?_))
        (odd_bound _ (fun p hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp),
          Finset.ne_of_mem_erase hp⟩))
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      have ha := hpp.factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
      have h1 : (1 : ℚ) ≤ p := by exact_mod_cast hpp.one_le
      have : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ (2 * n.factorization p) := pow_le_pow_right₀ h1 (by omega)
      have := one_div_le_one_div_of_le (by positivity) this
      linarith
    calc (1 + 1 / ((2 : ℕ) : ℚ) ^ (2 * n.factorization 2)) *
          ∏ p ∈ n.primeFactors.erase 2, (1 + 1 / (p : ℚ) ^ (2 * n.factorization p))
        ≤ 257 / 256 * (3 / 2) := by
          push_cast
          exact mul_le_mul hA hB (by positivity) (by norm_num)
      _ = 771 / 512 := by norm_num
  have hq : (512 : ℚ) * ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ (2 * n.factorization p)) ≤
      771 * (n : ℚ) ^ 2 := by
    rw [hfac, hn2]
    have hpos : 0 ≤ ∏ p ∈ n.primeFactors, (p : ℚ) ^ (2 * n.factorization p) := by positivity
    nlinarith
  exact_mod_cast hq

end O6e1052r42

open O6e1052r42 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R42.H1 := by
  intro n hn
  dsimp only
  have hn0 : n ≠ 0 := by omega
  refine ⟨card_udiv hn0, sum_sq hn0, fun h4 hpow => ?_, fun hU => ?_⟩
  · rw [sum_sq hn0]
    exact big n hn0 h4 hpow
  · have cs := sq_sum_le_card_mul_sum_sq (s := UD n) (f := fun d => d)
    calc 4 * n ^ 2 = (∑ d ∈ UD n, d) ^ 2 := by rw [hU]; ring
      _ ≤ (UD n).card * ∑ d ∈ UD n, d ^ 2 := cs
      _ = 2 ^ n.primeFactors.card * ∑ d ∈ UD n, d ^ 2 := by rw [card_udiv hn0]
