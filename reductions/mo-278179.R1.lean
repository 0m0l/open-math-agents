import OMAStatements.S_mo_278179

-- Reduction mo-278179.R1
-- Credit: @SirMacke

/-!
Reduction of mo-278179. The upper estimate `q ^ k = O(n)` is proved here for Euler
exponent `k = 1` (argument after Acquaah and Konyagin, "On prime factors of odd
perfect numbers"), so only `k ≥ 5` remains (`H1`), together with the lower estimate
`n = O(q ^ k)` (`H2`). Both parts are also necessary for the target.
-/

namespace OMA.R_mo_278179_R1

open ArithmeticFunction

/-- Upper estimate for the Euler prime power when the exponent is at least five. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ q k n : ℕ, Nat.Prime q → q % 4 = 1 → k % 4 = 1 → 5 ≤ k → 0 < n →
    Nat.Coprime q n → Odd (q ^ k * n ^ 2) → Nat.Perfect (q ^ k * n ^ 2) →
    (q : ℝ) ^ k ≤ C * n

/-- Lower estimate for the Euler prime power. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ q k n : ℕ, Nat.Prime q → q % 4 = 1 → k % 4 = 1 → 0 < n →
    Nat.Coprime q n → Odd (q ^ k * n ^ 2) → Nat.Perfect (q ^ k * n ^ 2) →
    (n : ℝ) ≤ C * (q : ℝ) ^ k

lemma sigma_dvd_mul_le {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    sigma 1 a * b ≤ sigma 1 b * a := by
  obtain ⟨t, rfl⟩ := hab
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have ht : t ≠ 0 := right_ne_zero_of_mul hb
  have key : sigma 1 a * t ≤ sigma 1 (a * t) := by
    rw [sigma_one_apply, sigma_one_apply, Finset.sum_mul]
    calc ∑ d ∈ a.divisors, d * t = ∑ x ∈ a.divisors.image (· * t), x := by
          rw [Finset.sum_image]
          intro x _ y _ h
          exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ht) h
      _ ≤ ∑ x ∈ (a * t).divisors, x := by
          apply Finset.sum_le_sum_of_subset
          intro x hx
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
          exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) t, hb⟩
  calc sigma 1 a * (a * t) = (sigma 1 a * t) * a := by ring
    _ ≤ sigma 1 (a * t) * a := Nat.mul_le_mul_right _ key

lemma sigma_perfect {N : ℕ} (h : Nat.Perfect N) : sigma 1 N = 2 * N := by
  rw [sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h

/-- The arithmetic core: `r ^ e` is the exact power of `r` in `n ^ 2`. -/
lemma core {q r e c u D W : ℕ} (hq : 2 ≤ q) (hr : 3 ≤ r) (hu : (r - 1) * (q * u) + 1 = r ^ (e + 1))
    (hD : q + 1 = r ^ c * D) (hDW : D ≤ 2 * W) :
    q ^ 2 < 6 * (r ^ e * W) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have hs : 1 ≤ s := by omega
  have e1 : s + 2 - 1 = s + 1 := by omega
  rw [e1] at hu
  have hupos : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · subst h
      have : 1 < (s + 2) ^ (e + 1) := Nat.one_lt_pow (by omega) (by omega)
      simp at hu; omega
    · exact h
  have hDpos : 1 ≤ D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; simp at hD
    · exact h
  have hce : c ≤ e + 1 := by
    by_contra hcon
    have h1 : (s + 2) ^ (e + 1) ≤ (s + 2) ^ c := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (s + 2) ^ c ≤ q + 1 := by rw [hD]; exact Nat.le_mul_of_pos_right _ hDpos
    have h3 : 2 * q ≤ (s + 1) * (q * u) :=
      Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ hupos)
    omega
  have hdvd : (s + 2) ^ c ∣ (s + 1) * u - 1 := by
    have h1 : (s + 2) ^ c ∣ (s + 1) * u * (q + 1) := by
      rw [hD]; exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
    have h2 : (s + 2) ^ c ∣ (s + 2) ^ (e + 1) := pow_dvd_pow _ hce
    have h3 := Nat.dvd_sub h1 h2
    have h4 : (s + 1) * u * (q + 1) - (s + 2) ^ (e + 1) = (s + 1) * u - 1 := by
      rw [← hu]
      have : (s + 1) * u * (q + 1) = (s + 1) * (q * u) + (s + 1) * u := by ring
      omega
    rwa [h4] at h3
  obtain ⟨m, hm⟩ := hdvd
  have hsu : 1 ≤ (s + 1) * u := Nat.mul_pos (by omega) hupos
  have hm' : (s + 1) * u = (s + 2) ^ c * m + 1 := by omega
  have hmod : (s + 2) ^ c ≡ 1 [MOD (s + 1)] := by
    have : s + 2 ≡ 1 [MOD (s + 1)] := by
      have : s + 2 = 1 + (s + 1) := by ring
      rw [this]; exact Nat.add_modEq_right
    simpa using this.pow c
  have hdm : (s + 1) ∣ m + 1 := by
    have h1 : (s + 2) ^ c * m + 1 ≡ 1 * m + 1 [MOD (s + 1)] := (hmod.mul_right m).add_right 1
    have h2 : (s + 1) ∣ (s + 2) ^ c * m + 1 := ⟨u, hm'.symm⟩
    have := (h1.dvd_iff (dvd_refl _)).mp h2
    simpa using this
  have hms : s ≤ m := by have := Nat.le_of_dvd (by omega) hdm; omega
  -- r^(e+1) > q * s * r^c
  have h5 : q * ((s + 2) ^ c * s) < (s + 2) ^ (e + 1) := by
    rw [← hu]
    have : (s + 1) * (q * u) = q * ((s + 2) ^ c * m + 1) := by rw [← hm']; ring
    rw [this]
    have : q * ((s + 2) ^ c * s) ≤ q * ((s + 2) ^ c * m + 1) :=
      Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left ((s + 2) ^ c) hms; omega)
    omega
  have h6 : q * (s + 2) ^ c < 3 * (s + 2) ^ e := by
    have h7 : (s + 2) * (q * (s + 2) ^ c) < (s + 2) * (3 * (s + 2) ^ e) := by
      calc (s + 2) * (q * (s + 2) ^ c) ≤ (3 * s) * (q * (s + 2) ^ c) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 3 * (q * ((s + 2) ^ c * s)) := by ring
        _ < 3 * (s + 2) ^ (e + 1) := by omega
        _ = (s + 2) * (3 * (s + 2) ^ e) := by ring
    exact Nat.lt_of_mul_lt_mul_left h7
  calc q ^ 2 ≤ q * (q + 1) := by nlinarith
    _ = (q * (s + 2) ^ c) * D := by rw [hD]; ring
    _ < (3 * (s + 2) ^ e) * D := Nat.mul_lt_mul_of_pos_right h6 hDpos
    _ ≤ (3 * (s + 2) ^ e) * (2 * W) := Nat.mul_le_mul_left _ hDW
    _ = 6 * ((s + 2) ^ e * W) := by ring

/-- For Euler exponent one, `q ^ 2 < 6 n ^ 2` (after Acquaah and Konyagin). -/
lemma euler_exponent_one {q n : ℕ} (hq : q.Prime) (hn : 0 < n) (hqn : q.Coprime n)
    (hodd : Odd (q * n ^ 2)) (hP : Nat.Perfect (q * n ^ 2)) : q ^ 2 < 6 * n ^ 2 := by
  have hn2 : n ^ 2 ≠ 0 := by positivity
  have hcop : q.Coprime (n ^ 2) := hqn.pow_right 2
  have hs := sigma_perfect hP
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop] at hs
  have hsq : sigma 1 q = q + 1 := by
    have := sigma_one_apply_prime_pow (p := q) (i := 1) hq
    simpa [Finset.sum_range_succ, add_comm] using this
  rw [hsq] at hs
  have hcq : q.Coprime (q + 1) := by simp
  have hqs : q ∣ sigma 1 (n ^ 2) :=
    hcq.dvd_of_dvd_mul_left (by rw [hs]; exact ⟨2 * n ^ 2, by ring⟩)
  rw [isMultiplicative_sigma.multiplicative_factorization _ hn2, Finsupp.prod,
    hq.prime.dvd_finsetProd_iff] at hqs
  obtain ⟨r, hrs, hqr⟩ := hqs
  have hrs' : r ∈ (n ^ 2).primeFactors := by rwa [Nat.support_factorization] at hrs
  have hr : r.Prime := Nat.prime_of_mem_primeFactors hrs'
  have hrn : r ∣ n ^ 2 := Nat.dvd_of_mem_primeFactors hrs'
  have hrodd : Odd r := (hodd.of_dvd_nat (Dvd.dvd.mul_left hrn q))
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    rcases hrodd with ⟨t, ht⟩
    omega
  set e := (n ^ 2).factorization r with he
  obtain ⟨u, hu⟩ := hqr
  obtain ⟨W, hW⟩ : r ^ e ∣ n ^ 2 := Nat.ordProj_dvd _ _
  have hgeom : (r - 1) * (q * u) + 1 = r ^ (e + 1) := by
    rw [← hu, sigma_one_apply_prime_pow hr, mul_comm, Nat.geomSum_eq hr.two_le,
      Nat.div_mul_cancel (by simpa using Nat.sub_dvd_pow_sub_pow r 1 (e + 1))]
    have : 1 ≤ r ^ (e + 1) := Nat.one_le_pow _ _ hr.pos
    omega
  obtain ⟨c, D, hrD, hD⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := q + 1) (by omega) r hr.ne_one
  have hWpos : 0 < W := by
    rcases Nat.eq_zero_or_pos W with h | h
    · subst h; simp at hW; omega
    · exact h
  have hD1 : D ∣ 2 * W := by
    have h1 : q + 1 ∣ q * (2 * n ^ 2) := ⟨sigma 1 (n ^ 2), by rw [hs]; ring⟩
    have h2 : q + 1 ∣ 2 * n ^ 2 := hcq.symm.dvd_of_dvd_mul_left h1
    have h3 : D ∣ r ^ e * (2 * W) := by
      have : r ^ e * (2 * W) = 2 * n ^ 2 := by rw [hW]; ring
      rw [this]; exact (Dvd.intro_left _ hD.symm).trans h2
    exact (((Nat.Prime.coprime_iff_not_dvd hr).mpr hrD).symm.pow_right e).dvd_of_dvd_mul_left h3
  have := core hq.two_le hr3 hgeom hD (Nat.le_of_dvd (by omega) hD1)
  rwa [← hW] at this

lemma sigma_le_two_mul {a N : ℕ} (h : Nat.Perfect N) (ha : a ∣ N) : sigma 1 a ≤ 2 * a := by
  have h1 := sigma_dvd_mul_le h.2.ne' ha
  rw [sigma_perfect h] at h1
  exact Nat.le_of_mul_le_mul_right (by linarith) h.2

theorem main : H1 → H2 → type_of% @OMA.S_mo_278179.main := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨2 * max A 3 + 2 * B + 1, ?_⟩
  intro q k n hq hq4 hk4 hn hqn hodd hP
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hqR : (0 : ℝ) < (q : ℝ) ^ k := by have := hq.pos; positivity
  have hup : (q : ℝ) ^ k ≤ max A 3 * n := by
    by_cases hk : 5 ≤ k
    · exact (hA q k n hq hq4 hk4 hk hn hqn hodd hP).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hnR.le)
    · obtain rfl : k = 1 := by omega
      rw [pow_one] at hodd hP ⊢
      have h1 := euler_exponent_one hq hn hqn hodd hP
      have h2 : q ≤ 3 * n := by nlinarith
      have h3 : (q : ℝ) ≤ 3 * n := by exact_mod_cast h2
      exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnR.le)
  have hlow := hB q k n hq hq4 hk4 hn hqn hodd hP
  have s1 : (sigma 1 (q ^ k) : ℝ) ≤ 2 * (q : ℝ) ^ k := by
    exact_mod_cast sigma_le_two_mul hP (dvd_mul_right _ _)
  have s2 : (sigma 1 n : ℝ) ≤ 2 * n := by
    exact_mod_cast sigma_le_two_mul hP (Dvd.dvd.mul_left (dvd_pow_self n two_ne_zero) _)
  have t1 : (sigma 1 (q ^ k) : ℝ) / n ≤ 2 * max A 3 := by
    rw [div_le_iff₀ hnR]; linarith
  have t2 : (sigma 1 n : ℝ) / (q : ℝ) ^ k ≤ 2 * B := by
    rw [div_le_iff₀ hqR]; linarith
  linarith

end OMA.R_mo_278179_R1
