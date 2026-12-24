import OMAReductions.R_Erdos396_erdos_396_R16

namespace OMA.R_Erdos396_erdos_396_R16_H2_R1

open Finset
open OMA.R_Erdos396_erdos_396_R16

/-- Kummer's single borrow criterion for a binomial coefficient. -/
def H1 : Prop :=
  ∀ a b p j : ℕ, p.Prime → b ≤ a → 0 < j →
    a % p ^ j < b % p ^ j → p ∣ a.choose b

open scoped Classical in
/-- A lower density estimate along an unbounded subsequence, purely in terms
of residues. The factor two leaves room for the square sieve error. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧
    let M := ∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)
    ∀ L : ℕ, ∃ T : ℕ, L ≤ T ∧
      2 * (k + 1) * (T / B) ≤
        ((range T).filter fun t =>
          let n := M * (t + 1) - 1
          ∀ i < k + 1, ∀ p : ℕ, p.Prime → B < p → p ∣ n - i →
            ∃ j : ℕ, 0 < j ∧ p ^ j ≤ 2 * (n % p ^ j)).card

lemma borrow : H1 := by
  intro a b p j hp hba hj h
  have hc : p ^ j ≤ b % p ^ j + (a - b) % p ^ j := by
    by_contra! hn
    have he := Nat.add_mod b (a - b) (p ^ j)
    rw [Nat.add_sub_of_le hba, Nat.mod_eq_of_lt hn] at he
    rw [he] at h
    exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) h
  have hz : 1 ≤ (a.choose b).factorization p := by
    rw [Nat.factorization_choose hp hba
      (show Nat.log p a < Nat.log p a + j + 1 by omega)]
    exact Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, by omega⟩, hc⟩⟩
  simpa using (hp.pow_dvd_iff_le_factorization (Nat.choose_pos hba).ne').mpr hz

lemma local_dvd (h : H1) (k B n : ℕ) (hb : 2 * k + 2 ≤ B) (hn : k < n)
    (hg : ∀ i < k + 1, ∀ p : ℕ, p.Prime → B < p → p ∣ n - i →
            ∃ j : ℕ, 0 < j ∧ p ^ j ≤ 2 * (n % p ^ j)) (p : ℕ) (hp : p.Prime) (hbp : B < p)
    (hd : p ∣ n.descFactorial (k + 1)) :
    p ∣ n.centralBinom - (2 * n).choose (n + k + 1) := by
  obtain ⟨i, hi, hdi⟩ := prime_dvd_descFactorial_exists hp hd
  obtain ⟨j, hj, hc⟩ := hg i hi p hp hbp hdi
  apply Nat.dvd_sub
  · apply h (2*n) n p j hp (by omega) hj
    rw [two_mul, Nat.add_mod, Nat.mod_eq_sub_mod (by omega : p^j ≤ n % p^j + n % p^j)]
    have := Nat.mod_lt n (pow_pos hp.pos j)
    have := Nat.mod_le (n % p^j + n % p^j - p^j) (p^j)
    omega
  · apply h (2*n) (n+k+1) p 1 hp (by omega) (by decide)
    have he : n % p = i := by
      calc
        _ = ((n-i)+i) % p := by rw [Nat.sub_add_cancel (by omega : i ≤ n)]
        _ = i := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdi, zero_add,
                         Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [pow_one, two_mul, Nat.add_mod n n, he, Nat.mod_eq_of_lt (by omega : i+i < p),
      Nat.add_assoc, Nat.add_mod n (k+1), he, Nat.mod_eq_of_lt (by omega : k+1 < p),
      Nat.mod_eq_of_lt (by omega : i+(k+1) < p)]
    omega

lemma error_bound (M B T : ℕ) (hb : 0 < B)
    (ht : B * (M * B + 4) ≤ T) : Nat.sqrt (M*T) + 1 < T / B := by
  have hq := (Nat.le_div_iff_mul_le hb).mpr
    (show (M*B+4)*B ≤ T by rwa [Nat.mul_comm])
  have hu : T < (T / B + 1) * B := by
    have := Nat.mod_lt T hb
    have := Nat.mod_add_div T B
    rw [Nat.add_mul, one_mul, Nat.mul_comm (T / B)]
    omega
  have hm := Nat.mul_le_mul_left M hu.le
  have hv := Nat.mul_le_mul_right (T / B + 1) hq
  have hs := Nat.sqrt_le (M*T)
  by_contra! he
  have hw : T / B - 1 ≤ Nat.sqrt (M*T) := by omega
  have hx := Nat.pow_le_pow_left hw 2
  have hy : T / B - 1 + 1 = T / B := by omega
  nlinarith [congrArg (fun x : ℕ => x ^ 2) hy]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R16.H2 := by
  classical
  intro h d k
  obtain ⟨B, hb, hd⟩ := d k
  let M := ∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)
  obtain ⟨T, ht, hc⟩ := hd (B * (M * B + 4))
  refine ⟨B, hb, T, (range T).filter (fun t =>
          let n := M * (t + 1) - 1
          ∀ i < k + 1, ∀ p : ℕ, p.Prime → B < p → p ∣ n - i →
            ∃ j : ℕ, 0 < j ∧ p ^ j ≤ 2 * (n % p ^ j)),
    filter_subset _ _, ?_, ?_⟩
  · apply lt_of_lt_of_le _ hc
    have he := error_bound M B T (by omega) ht
    rw [Nat.mul_comm 2 (k+1), Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by change T / B + Nat.sqrt (M*T) + 1 < 2*(T/B); omega)
      (by omega)
  · intro t ht' p hp hbp
    have hm : k + 2 ≤ M := primorial_pow_ge_succ_succ hb
    have hn : k < M * (t+1) - 1 := by rw [Nat.mul_add, Nat.mul_one]; omega
    exact local_dvd h k B _ hb hn (mem_filter.mp ht').2 p hp hbp

end OMA.R_Erdos396_erdos_396_R16_H2_R1
