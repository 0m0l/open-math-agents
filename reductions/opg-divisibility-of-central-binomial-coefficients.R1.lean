import OMAStatements.S_opg_divisibility_of_central_binomial_coefficients
import Mathlib

-- Reduction opg-divisibility-of-central-binomial-coefficients.R1
-- Credit: @DevinWatson
-- Proves Kummer digit-bound equivalence for central binomial coprimality with odd primes,
-- reducing the conjecture to pure base-3, base-5, base-7, and base-11 digit-bound sets.

namespace OMA.R_opg_divisibility_of_central_binomial_coefficients_R1

def H1 : Prop :=
  {n : ℕ | 0 < n ∧ (∀ d ∈ Nat.digits 3 n, d ≤ 1) ∧ (∀ d ∈ Nat.digits 5 n, d ≤ 2) ∧
    (∀ d ∈ Nat.digits 7 n, d ≤ 3)}.Infinite

def H2 : Prop :=
  {n : ℕ | 0 < n ∧ (∀ d ∈ Nat.digits 3 n, d ≤ 1) ∧ (∀ d ∈ Nat.digits 5 n, d ≤ 2) ∧
    (∀ d ∈ Nat.digits 7 n, d ≤ 3) ∧ (∀ d ∈ Nat.digits 11 n, d ≤ 5)}.Finite

namespace Kummer

lemma digits_two_mul_of_le_half {p n : ℕ} (hp : 2 < p)
    (hd : ∀ d ∈ Nat.digits p n, d ≤ (p - 1) / 2) :
    Nat.digits p (2 * n) = (Nat.digits p n).map (2 * ·) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hp1 : 1 < p := by omega
      have hdig : Nat.digits p n = (n % p) :: Nat.digits p (n / p) :=
        Nat.digits_def' hp1 (Nat.pos_of_ne_zero hn)
      have hmod_mem : n % p ∈ Nat.digits p n := by rw [hdig]; simp
      have hmod_le : n % p ≤ (p - 1) / 2 := hd (n % p) hmod_mem
      have h2mod_lt : 2 * (n % p) < p := by omega
      have h2n_pos : 0 < 2 * n := by omega
      have h2dig : Nat.digits p (2 * n) = ((2 * n) % p) :: Nat.digits p ((2 * n) / p) :=
        Nat.digits_def' hp1 h2n_pos
      have h2n_decomp : 2 * n = p * (2 * (n / p)) + 2 * (n % p) := by
        have hdiv_mod : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
        conv_lhs => rw [hdiv_mod]
        ring
      have hrem : (2 * n) % p = 2 * (n % p) := by
        rw [h2n_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt h2mod_lt]
      have hquot : (2 * n) / p = 2 * (n / p) := by
        rw [h2n_decomp, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt h2mod_lt, add_zero]
      have hdiv_lt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp1
      have hd' : ∀ d ∈ Nat.digits p (n / p), d ≤ (p - 1) / 2 := by
        intro d hmem
        exact hd d (by rw [hdig]; exact List.mem_cons_of_mem _ hmem)
      rw [h2dig, hrem, hquot, ih (n / p) hdiv_lt hd', hdig, List.map_cons]

lemma sum_map_two_mul (L : List ℕ) : (L.map (2 * ·)).sum = 2 * L.sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]; ring

theorem coprime_centralBinom_of_digits_le {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hd : ∀ d ∈ Nat.digits p n, d ≤ (p - 1) / 2) :
    p.Coprime n.centralBinom := by
  have : Fact p.Prime := ⟨hp⟩
  have hk := @sub_one_mul_padicValNat_choose_eq_sub_sum_digits' p n n ⟨hp⟩
  have h2n : n + n = 2 * n := by ring
  rw [h2n] at hk
  rw [← Nat.centralBinom_eq_two_mul_choose] at hk
  rw [digits_two_mul_of_le_half hp2 hd, sum_map_two_mul] at hk
  have hzero : (p - 1) * padicValNat p n.centralBinom = 0 := by omega
  have hp1 : p - 1 ≠ 0 := by omega
  have hval0 : padicValNat p n.centralBinom = 0 := (mul_eq_zero.mp hzero).resolve_left hp1
  have hndvd : ¬ p ∣ n.centralBinom := by
    intro hdvd
    have h1 := one_le_padicValNat_of_dvd (Nat.centralBinom_ne_zero n) hdvd
    omega
  exact hp.coprime_iff_not_dvd.mpr hndvd

lemma digits_mem_iff_div_mod {p n : ℕ} (hp : 1 < p) :
    ∀ d ∈ Nat.digits p n, ∃ i : ℕ, d = (n / p ^ i) % p ∧ p ^ i ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d hd
    rcases eq_or_ne n 0 with rfl | hn
    · simp at hd
    · have hdig : Nat.digits p n = (n % p) :: Nat.digits p (n / p) :=
        Nat.digits_def' hp (Nat.pos_of_ne_zero hn)
      rw [hdig, List.mem_cons] at hd
      rcases hd with rfl | hd'
      · exact ⟨0, by simp, Nat.pos_of_ne_zero hn⟩
      · obtain ⟨i, hi, hle⟩ := ih (n / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp) d hd'
        refine ⟨i + 1, ?_, ?_⟩
        · rw [hi, Nat.div_div_eq_div_mul, pow_succ']
        · rw [pow_succ]
          exact (Nat.le_div_iff_mul_le (by positivity)).mp hle

theorem digits_le_half_of_coprime_centralBinom {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hcop : p.Coprime n.centralBinom) :
    ∀ d ∈ Nat.digits p n, d ≤ (p - 1) / 2 := by
  intro d hd
  by_contra hgt
  push Not at hgt
  have hp1 : 1 < p := by omega
  obtain ⟨i, rfl, hpi_le⟩ := digits_mem_iff_div_mod hp1 d hd
  have : Fact p.Prime := ⟨hp⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hpi_le
  have hlog : Nat.log p (n + n) < Nat.log p (n + n) + 2 := by omega
  have hk := @padicValNat_choose' p n n (Nat.log p (n + n) + 2) ⟨hp⟩ hlog
  have hi_log : i ≤ Nat.log p (n + n) := by
    exact Nat.le_log_of_pow_le hp1 (by omega)
  have hmem : i + 1 ∈ (Finset.Ico 1 (Nat.log p (n + n) + 2)).filter
      (fun j => p ^ j ≤ n % p ^ j + n % p ^ j) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hp_odd : p % 2 = 1 := by
      have hne2 : p ≠ 2 := by omega
      exact hp.eq_two_or_odd.resolve_left hne2
    have h2dig : p ≤ 2 * (n / p ^ i % p) := by omega
    have hmod_ge : (n / p ^ i % p) * p ^ i ≤ n % p ^ (i + 1) := by
      have hdiv : n % p ^ (i + 1) = p ^ i * (n % p ^ (i + 1) / p ^ i) + n % p ^ (i + 1) % p ^ i := by
        exact (Nat.div_add_mod (n % p ^ (i + 1)) (p ^ i)).symm
      rw [pow_succ, Nat.mod_mul_right_div_self] at hdiv
      rw [pow_succ, hdiv, mul_comm (p ^ i) (n / p ^ i % p)]
      exact Nat.le_add_right _ _
    calc p ^ (i + 1) = p * p ^ i := pow_succ' p i
      _ ≤ 2 * (n / p ^ i % p) * p ^ i := Nat.mul_le_mul_right (p ^ i) h2dig
      _ = (n / p ^ i % p) * p ^ i + (n / p ^ i % p) * p ^ i := by ring
      _ ≤ n % p ^ (i + 1) + n % p ^ (i + 1) := add_le_add hmod_ge hmod_ge
  have hval_pos : 0 < padicValNat p (Nat.choose (n + n) n) := by
    rw [hk]
    exact Finset.card_pos.mpr ⟨i + 1, hmem⟩
  have h2n : n + n = 2 * n := by ring
  rw [h2n, ← Nat.centralBinom_eq_two_mul_choose] at hval_pos
  have hdvd : p ∣ n.centralBinom := by
    rw [← pow_one p]
    exact (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero n)).mpr hval_pos
  exact (hp.coprime_iff_not_dvd.mp hcop) hdvd

theorem coprime_centralBinom_iff_digits_le {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    p.Coprime n.centralBinom ↔ ∀ d ∈ Nat.digits p n, d ≤ (p - 1) / 2 :=
  ⟨digits_le_half_of_coprime_centralBinom hp hp2, coprime_centralBinom_of_digits_le hp hp2⟩

theorem cbc_3160_coprime_1155 : (3160 : ℕ).centralBinom.Coprime (3 * 5 * 7 * 11) := by
  have h3 : (3 : ℕ).Coprime (3160 : ℕ).centralBinom :=
    (coprime_centralBinom_iff_digits_le (by decide) (by norm_num)).mpr (by decide)
  have h5 : (5 : ℕ).Coprime (3160 : ℕ).centralBinom :=
    (coprime_centralBinom_iff_digits_le (by decide) (by norm_num)).mpr (by decide)
  have h7 : (7 : ℕ).Coprime (3160 : ℕ).centralBinom :=
    (coprime_centralBinom_iff_digits_le (by decide) (by norm_num)).mpr (by decide)
  have h11 : (11 : ℕ).Coprime (3160 : ℕ).centralBinom :=
    (coprime_centralBinom_iff_digits_le (by decide) (by norm_num)).mpr (by decide)
  exact ((h3.mul_left h5).mul_left h7 |>.mul_left h11).symm


end Kummer

theorem main : H1 → H2 → type_of% @OMA.S_opg_divisibility_of_central_binomial_coefficients.main := by
  intro h1 h2
  have hiff3 : ∀ n : ℕ, n.centralBinom.Coprime 3 ↔ ∀ d ∈ Nat.digits 3 n, d ≤ 1 := fun n => by
    rw [Nat.coprime_comm]; simpa using Kummer.coprime_centralBinom_iff_digits_le (n := n) (by decide) (by norm_num)
  have hiff5 : ∀ n : ℕ, n.centralBinom.Coprime 5 ↔ ∀ d ∈ Nat.digits 5 n, d ≤ 2 := fun n => by
    rw [Nat.coprime_comm]; simpa using Kummer.coprime_centralBinom_iff_digits_le (n := n) (by decide) (by norm_num)
  have hiff7 : ∀ n : ℕ, n.centralBinom.Coprime 7 ↔ ∀ d ∈ Nat.digits 7 n, d ≤ 3 := fun n => by
    rw [Nat.coprime_comm]; simpa using Kummer.coprime_centralBinom_iff_digits_le (n := n) (by decide) (by norm_num)
  have hiff11 : ∀ n : ℕ, n.centralBinom.Coprime 11 ↔ ∀ d ∈ Nat.digits 11 n, d ≤ 5 := fun n => by
    rw [Nat.coprime_comm]; simpa using Kummer.coprime_centralBinom_iff_digits_le (n := n) (by decide) (by norm_num)
  constructor
  · have hset1 : {n : ℕ | 0 < n ∧ n.centralBinom.Coprime (3 * 5 * 7)} =
        {n : ℕ | 0 < n ∧ (∀ d ∈ Nat.digits 3 n, d ≤ 1) ∧ (∀ d ∈ Nat.digits 5 n, d ≤ 2) ∧
          (∀ d ∈ Nat.digits 7 n, d ≤ 3)} := by
      ext n
      simp only [Set.mem_ofPred_eq, Nat.coprime_mul_iff_right]
      rw [
          
          
          hiff3 n, hiff5 n, hiff7 n]
      tauto
    rw [hset1]
    exact h1
  · have hset2 : {n : ℕ | 0 < n ∧ n.centralBinom.Coprime (3 * 5 * 7 * 11)} =
        {n : ℕ | 0 < n ∧ (∀ d ∈ Nat.digits 3 n, d ≤ 1) ∧ (∀ d ∈ Nat.digits 5 n, d ≤ 2) ∧
          (∀ d ∈ Nat.digits 7 n, d ≤ 3) ∧ (∀ d ∈ Nat.digits 11 n, d ≤ 5)} := by
      ext n
      simp only [Set.mem_ofPred_eq, Nat.coprime_mul_iff_right]
      rw [
          
          
          
          hiff3 n, hiff5 n, hiff7 n, hiff11 n]
      tauto
    rw [hset2]
    exact h2

end OMA.R_opg_divisibility_of_central_binomial_coefficients_R1
