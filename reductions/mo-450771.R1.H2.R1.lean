import OMAReductions.R_mo_450771_R1
import Mathlib

-- Reduction mo-450771.R1.H2.R1
-- of step mo-450771.R1.H2
-- Credit: @galkatz373

/-!
# Pronic factorization, elimination of `k`, and exact prime-power concentration for triangular `n! + 1`

We unconditionally reduce `mo-450771.R1.H2` (`∀ n k, 100 < n → n! + 1 = k * (k + 1) / 2 → n! + 1 = 3`)
as follows:
1. **Exact pronic reduction (`pronic_of_triangular`):** for `100 < n`, `n! + 1 = k * (k + 1) / 2`
   implies `2 * n! = (k - 1) * (k + 2)` and `3 ∣ (k - 1)`, `3 ∣ (k + 2)`. Writing `a = (k - 1) / 3`
   yields `9 * a * (a + 1) = 2 * n!`, `a = Nat.sqrt (2 * n! / 9)` (eliminating `k` completely), and
   `Nat.Coprime a (a + 1)`.
2. **Exact prime-power concentration (`prime_power_concentration`):** since `Nat.Coprime a (a + 1)`:
   - for `p = 2`, the full 2-adic part `2 ^ (n!.factorization 2 + 1)` divides either `a` or `a + 1`;
   - for `p = 3`, `3 ^ (n!.factorization 3 - 2)` divides either `a` or `a + 1`;
   - for every prime `p ≥ 5` with `p ≤ n`, `p ^ (n!.factorization p)` divides either `a` or `a + 1`;
   - every prime factor `q` of `a` or `a + 1` satisfies `q ≤ n` (consecutive `n`-smooth integers).
3. **Two-way structural split by the 2-adic side:**
   - `H1`: `2 ^ (n!.factorization 2 + 1) ∣ a` (`Even a`, i.e., `k ≡ 1 [MOD 6]`);
   - `H2`: `2 ^ (n!.factorization 2 + 1) ∣ a + 1` (`Odd a`, i.e., `k ≡ 4 [MOD 6]`).
-/

namespace OMA.R_mo_450771_R1_H2_R1

private theorem prime_pow_dvd_coprime_mul {p e a b : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime a b) (hdvd : p ^ e ∣ a * b) :
    p ^ e ∣ a ∨ p ^ e ∣ b := by
  by_cases ha : p ∣ a
  · left
    have hnb : ¬ p ∣ b := fun hb => by
      have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd ha hb
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    have hcp : Nat.Coprime (p ^ e) b := (hp.coprime_iff_not_dvd.mpr hnb).pow_left e
    exact hcp.dvd_of_dvd_mul_right hdvd
  · right
    have hcp : Nat.Coprime (p ^ e) a := (hp.coprime_iff_not_dvd.mpr ha).pow_left e
    exact hcp.dvd_of_dvd_mul_left hdvd

private theorem pronic_of_triangular {n k : ℕ} (hn : 100 < n)
    (heq : n.factorial + 1 = k * (k + 1) / 2) :
    let a := Nat.sqrt (2 * n.factorial / 9)
    9 * a * (a + 1) = 2 * n.factorial ∧
    1 ≤ a ∧
    Nat.Coprime a (a + 1) ∧
    (2 ^ (n.factorial.factorization 2 + 1) ∣ a ∨ 2 ^ (n.factorial.factorization 2 + 1) ∣ a + 1) ∧
    (3 ^ (n.factorial.factorization 3 - 2) ∣ a ∨ 3 ^ (n.factorial.factorization 3 - 2) ∣ a + 1) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ n →
      p ^ (n.factorial.factorization p) ∣ a ∨ p ^ (n.factorial.factorization p) ∣ a + 1) ∧
    (∀ q : ℕ, q.Prime → (q ∣ a ∨ q ∣ a + 1) → q ≤ n) := by
  have heven_k : 2 ∣ k * (k + 1) := by
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
    exact ⟨t, by omega⟩
  have h2eq : 2 * (n.factorial + 1) = k * (k + 1) := by
    have hdiv := Nat.mul_div_cancel' heven_k
    omega
  have hfac24 : 24 ≤ n.factorial :=
    le_trans (by decide : 24 ≤ Nat.factorial 4) (Nat.factorial_le (by omega))
  have hk2 : 2 ≤ k := by nlinarith
  have hfact : 2 * n.factorial = (k - 1) * (k + 2) := by
    have : (k - 1) * (k + 2) + 2 = k * (k + 1) := by
      zify [show 1 ≤ k by omega]
      ring
    omega
  have h3fac : 3 ∣ n.factorial := Nat.dvd_factorial (by decide) (by omega)
  have h3prod : 3 ∣ (k - 1) * (k + 2) := by
    rw [← hfact]; exact dvd_mul_of_dvd_right h3fac 2
  have h3km1 : 3 ∣ k - 1 := by
    rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp h3prod with h | h
    · exact h
    · obtain ⟨t, ht⟩ := h
      exact ⟨t - 1, by omega⟩
  obtain ⟨a₀, ha₀⟩ := h3km1
  have hkp2 : k + 2 = 3 * (a₀ + 1) := by omega
  have h9eq : 9 * a₀ * (a₀ + 1) = 2 * n.factorial := by
    rw [hfact, ha₀, hkp2]; ring
  have ha₀_pos : 1 ≤ a₀ := by nlinarith
  have hdiv9 : 2 * n.factorial / 9 = a₀ * (a₀ + 1) := by
    rw [← h9eq, show 9 * a₀ * (a₀ + 1) = 9 * (a₀ * (a₀ + 1)) by ring,
        Nat.mul_div_right _ (by decide : 0 < 9)]
  have ha_eq : Nat.sqrt (2 * n.factorial / 9) = a₀ := by
    rw [hdiv9]
    have hlo : a₀ ≤ Nat.sqrt (a₀ * (a₀ + 1)) := Nat.le_sqrt.mpr (by nlinarith)
    have hhi : Nat.sqrt (a₀ * (a₀ + 1)) < a₀ + 1 := Nat.sqrt_lt'.mpr (by nlinarith)
    omega
  intro a
  have ha_val : a = a₀ := ha_eq
  rw [ha_val]
  have hcop : Nat.Coprime a₀ (a₀ + 1) := by
    simp
  have hfac_ne0 : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  refine ⟨h9eq, ha₀_pos, hcop, ?_, ?_, ?_, ?_⟩
  · have h2dvd : 2 ^ (n.factorial.factorization 2 + 1) ∣ 2 * n.factorial := by
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left 2 (Nat.ordProj_dvd n.factorial 2)
    rw [← h9eq, show 9 * a₀ * (a₀ + 1) = 9 * (a₀ * (a₀ + 1)) by ring] at h2dvd
    have hcop29 : Nat.Coprime (2 ^ (n.factorial.factorization 2 + 1)) 9 :=
      (by decide : Nat.Coprime 2 9).pow_left _
    exact prime_pow_dvd_coprime_mul Nat.prime_two hcop (hcop29.dvd_of_dvd_mul_left h2dvd)
  · have h9fac : 9 ∣ n.factorial := by
      have h6 : 9 ∣ Nat.factorial 6 := by decide
      exact dvd_trans h6 (Nat.factorial_dvd_factorial (by omega))
    have h3ge2 : 2 ≤ n.factorial.factorization 3 := by
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hfac_ne0).mp
        (show 3 ^ 2 ∣ n.factorial by simpa using h9fac)
      exact this
    have h3pow : 9 * 3 ^ (n.factorial.factorization 3 - 2) ∣ 2 * n.factorial := by
      have hsub : 9 * 3 ^ (n.factorial.factorization 3 - 2) = 3 ^ (n.factorial.factorization 3) := by
        rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le h3ge2]
      rw [hsub]
      exact dvd_mul_of_dvd_right (Nat.ordProj_dvd n.factorial 3) 2
    rw [← h9eq, show 9 * a₀ * (a₀ + 1) = 9 * (a₀ * (a₀ + 1)) by ring] at h3pow
    have h3dvd : 3 ^ (n.factorial.factorization 3 - 2) ∣ a₀ * (a₀ + 1) :=
      (Nat.mul_dvd_mul_iff_left (by decide : 0 < 9)).mp h3pow
    exact prime_pow_dvd_coprime_mul Nat.prime_three hcop h3dvd
  · intro p hp hp5 _
    have hpdvd : p ^ (n.factorial.factorization p) ∣ 2 * n.factorial :=
      dvd_mul_of_dvd_right (Nat.ordProj_dvd n.factorial p) 2
    rw [← h9eq, show 9 * a₀ * (a₀ + 1) = 9 * (a₀ * (a₀ + 1)) by ring] at hpdvd
    have hp_not3 : ¬ p ∣ 3 := fun h => by
      have := Nat.le_of_dvd (by decide) h; omega
    have hcop_p9 : Nat.Coprime (p ^ (n.factorial.factorization p)) 9 := by
      have h1 : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr hp_not3
      simpa using (h1.pow_right 2).pow_left (n.factorial.factorization p)
    exact prime_pow_dvd_coprime_mul hp hcop (hcop_p9.dvd_of_dvd_mul_left hpdvd)
  · intro q hq hqa
    have hq_prod : q ∣ 2 * n.factorial := by
      rw [← h9eq, show 9 * a₀ * (a₀ + 1) = 9 * (a₀ * (a₀ + 1)) by ring]
      rcases hqa with h | h
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) 9
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) 9
    rcases hq.dvd_mul.mp hq_prod with h2 | hfac
    · have := Nat.le_of_dvd (by decide) h2; omega
    · exact hq.dvd_factorial.mp hfac

/-- Even-`a` branch (`2 ^ (v_2(n!) + 1) ∣ a`, corresponding to `k ≡ 1 [MOD 6]`): no `n > 100`
has `2 * n! / 9 = a * (a + 1)` with `a = Nat.sqrt (2 * n! / 9)` carrying the full 2-adic part. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n →
    let a := Nat.sqrt (2 * n.factorial / 9)
    9 * a * (a + 1) = 2 * n.factorial →
    1 ≤ a →
    Nat.Coprime a (a + 1) →
    2 ^ (n.factorial.factorization 2 + 1) ∣ a →
    (3 ^ (n.factorial.factorization 3 - 2) ∣ a ∨ 3 ^ (n.factorial.factorization 3 - 2) ∣ a + 1) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ n →
      p ^ (n.factorial.factorization p) ∣ a ∨ p ^ (n.factorial.factorization p) ∣ a + 1) →
    (∀ q : ℕ, q.Prime → (q ∣ a ∨ q ∣ a + 1) → q ≤ n) →
    False

/-- Odd-`a` branch (`2 ^ (v_2(n!) + 1) ∣ a + 1`, corresponding to `k ≡ 4 [MOD 6]`): no `n > 100`
has `2 * n! / 9 = a * (a + 1)` with `a + 1` carrying the full 2-adic part. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    let a := Nat.sqrt (2 * n.factorial / 9)
    9 * a * (a + 1) = 2 * n.factorial →
    1 ≤ a →
    Nat.Coprime a (a + 1) →
    2 ^ (n.factorial.factorization 2 + 1) ∣ a + 1 →
    (3 ^ (n.factorial.factorization 3 - 2) ∣ a ∨ 3 ^ (n.factorial.factorization 3 - 2) ∣ a + 1) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ n →
      p ^ (n.factorial.factorization p) ∣ a ∨ p ^ (n.factorial.factorization p) ∣ a + 1) →
    (∀ q : ℕ, q.Prime → (q ∣ a ∨ q ∣ a + 1) → q ≤ n) →
    False

theorem main : H1 → H2 → OMA.R_mo_450771_R1.H2 := by
  intro heven hodd n k hn heq
  obtain ⟨h9eq, hapos, hcop, h2, h3, hp, hsmooth⟩ := pronic_of_triangular hn heq
  exfalso
  rcases h2 with h2a | h2b
  · exact heven n hn h9eq hapos hcop h2a h3 hp hsmooth
  · exact hodd n hn h9eq hapos hcop h2b h3 hp hsmooth

end OMA.R_mo_450771_R1_H2_R1
