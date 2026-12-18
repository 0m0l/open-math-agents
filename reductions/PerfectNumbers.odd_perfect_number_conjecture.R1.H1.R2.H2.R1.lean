import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2

/-!
# The cofactor equation at exponent four of three

Write k = 11^e m with 11 coprime to m and put S = σ(11^(e+2)).
The equation forces e even and S to divide m. Every divisor d of m
satisfies 133 σ(d) ≤ 162 d. When 3 divides e, both 7 and 19 divide S.
A single factor 7 contributes too much at 2, while 49 times 19
violates the divisor bound. This removes the entire class 3 ∣ e.

If 5 divides m, it occurs exactly once. Removing it gives an odd
divisor sum on a cofactor with no prime factor below 67.
Otherwise S is prime to 5, excluding e congruent to 2 modulo 5.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H2_R1

open ArithmeticFunction Finset

private def S (e : ℕ) := sigma 1 (11 ^ (e + 2))

private lemma start : S 0 = 133 := by
  unfold S
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
  norm_num [sum_range_succ]

private lemma step (e : ℕ) : S (e + 1) = 11 * S e + 1 := by
  unfold S
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
      show e + 1 + 2 = e + 2 + 1 by omega, sum_range_succ', mul_sum]
  simp [pow_succ']

private lemma lower (e : ℕ) : 133 * 11 ^ e ≤ S e := by
  induction e with
  | zero => simp [start]
  | succ e ih =>
    rw [step, pow_succ]
    omega

private lemma residues (e : ℕ) :
    S e % 12 = (if e % 2 = 0 then 1 else 0) ∧
    S e % 11 = 1 ∧ S e % 5 = (e + 3) % 5 := by
  induction e with
  | zero => rw [start]; decide
  | succ e ih =>
    rw [step]
    split at ih <;> split <;> omega

private lemma chain (e : ℕ) (he : 3 ∣ e) : 133 ∣ S e := by
  obtain ⟨j, rfl⟩ := he
  induction j with
  | zero => simp [start]
  | succ j ih =>
    rw [Nat.mul_succ, step, step, step]
    omega

private lemma scale_sigma (d u : ℕ) (h : 0 < d * u) :
    u * sigma 1 d ≤ sigma 1 (d * u) := by
  have hu : 0 < u := Nat.pos_of_mul_pos_left h
  have hs : d.divisors.image (fun a => u * a) ⊆ (d * u).divisors := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact Nat.mem_divisors.mpr
      ⟨by rw [Nat.mul_comm d]; exact Nat.mul_dvd_mul_left u (Nat.dvd_of_mem_divisors ha), h.ne'⟩
  have hi : Set.InjOn (fun a : ℕ => u * a) ↑d.divisors :=
    fun _ _ _ _ heq => Nat.mul_left_cancel hu heq
  rw [sigma_one_apply, sigma_one_apply, mul_sum]
  exact (sum_image (f := fun x => x) hi).symm.le.trans (sum_le_sum_of_subset hs)

private lemma budget {e m : ℕ} (hm : 0 < m)
    (eq : S e * sigma 1 m = 162 * 11 ^ e * m) :
    ∀ d : ℕ, d ∣ m → 133 * sigma 1 d ≤ 162 * d := by
  intro d hd
  obtain ⟨u, rfl⟩ := hd
  have hu : 0 < u := Nat.pos_of_mul_pos_left hm
  apply Nat.le_of_mul_le_mul_left (c := 11 ^ e * u) _ (by positivity)
  calc
    _ = (133 * 11 ^ e) * (u * sigma 1 d) := by ring
    _ ≤ S e * sigma 1 (d * u) := Nat.mul_le_mul (lower e) (scale_sigma d u hm)
    _ = _ := by rw [eq]; ring

private lemma prime_sum {p : ℕ} (hp : p.Prime) : sigma 1 p = 1 + p := by
  rw [sigma_one_apply, hp.divisors, sum_pair hp.ne_one.symm]

private lemma product_bound {m a b : ℕ}
    (bound : ∀ d : ℕ, d ∣ m → 133 * sigma 1 d ≤ 162 * d)
    (hc : Nat.Coprime a b) (ha : a ∣ m) (hb : b ∣ m) :
    133 * (sigma 1 a * sigma 1 b) ≤ 162 * (a * b) := by
  rw [← isMultiplicative_sigma.map_mul_of_coprime hc]
  exact bound _ (hc.mul_dvd_of_dvd_of_dvd ha hb)

private lemma exclude_three {m e : ℕ} (hdiv : S e ∣ m)
    (hfour : ¬ 4 ∣ sigma 1 m)
    (bound : ∀ d : ℕ, d ∣ m → 133 * sigma 1 d ≤ 162 * d) : ¬ 3 ∣ e := by
  intro he
  have h133 := (chain e he).trans hdiv
  have h7 := dvd_trans (by decide : 7 ∣ 133) h133
  have h19 := dvd_trans (by decide : 19 ∣ 133) h133
  obtain ⟨u, rfl⟩ := h7
  have hu : 7 ∣ u := by
    by_contra hn
    have hp : Nat.Prime 7 := by decide
    apply hfour
    rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hn),
      prime_sum hp]
    exact dvd_mul_of_dvd_left (by decide : 4 ∣ 1 + 7) _
  have h49 : 7 ^ 2 ∣ 7 * u := by
    rw [pow_two]
    exact Nat.mul_dvd_mul_left 7 hu
  have h := product_bound bound (by decide : Nat.Coprime (7 ^ 2) 19) h49 h19
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7), prime_sum (by decide : Nat.Prime 19)] at h
  norm_num [sum_range_succ] at h

private lemma large_primes {t : ℕ}
    (bound : ∀ d : ℕ, d ∣ 5 * t → 133 * sigma 1 d ≤ 162 * d) :
    ¬ 5 ∣ t ∧ ∀ p : ℕ, p.Prime → p ∣ t → 67 ≤ p := by
  have ht : ¬ 5 ∣ t := by
    intro hf
    have h := bound (5 ^ 2) (by rw [pow_two]; exact Nat.mul_dvd_mul_left 5 hf)
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)] at h
    norm_num [sum_range_succ] at h
  refine ⟨ht, fun p hp hd => ?_⟩
  have h := bound (5 * p) (Nat.mul_dvd_mul_left 5 hd)
  have h5 : Nat.Prime 5 := by decide
  have hc := (h5.coprime_iff_not_dvd.mpr ht).of_dvd_right hd
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, prime_sum h5, prime_sum hp] at h
  omega

/-- After removing 5, the remaining cofactor has only large prime factors. -/
def H1 : Prop :=
  ∀ e b t : ℕ, Even e → ¬ 3 ∣ e → Odd b → ¬ 3 ∣ b → ¬ 11 ∣ b →
    (∀ p : ℕ, p.Prime → p ∣ t → 67 ≤ p) →
    5 * t = sigma 1 (11 ^ (e + 2)) * b →
    sigma 1 t ≠ 27 * 11 ^ e * b

/-- The cofactor free of 5, with both exponent restrictions imposed. -/
def H2 : Prop :=
  ∀ e b : ℕ, Even e → ¬ 3 ∣ e → ¬ 5 ∣ (e + 3) →
    Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → ¬ 11 ∣ b →
    sigma 1 (sigma 1 (11 ^ (e + 2)) * b) ≠ 162 * 11 ^ e * b

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2.H2 := by
  intro h1 h2 k hk hk3 hsig
  have hkodd := Nat.odd_iff.mp hk
  have hk0 : k ≠ 0 := by omega
  have hp : Nat.Prime 11 := by decide
  let e := k.factorization 11
  let m := k / 11 ^ e
  have heq : 11 ^ e * m = k := Nat.ordProj_mul_ordCompl_eq_self k 11
  have hcop : Nat.Coprime 11 m := Nat.coprime_ordCompl hp hk0
  have hmk : m ∣ k := Nat.ordCompl_dvd k 11
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmk (by omega)
  have hprod : S e * sigma 1 m = 162 * 11 ^ e * m := by
    unfold S
    rw [← isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (e + 2)),
        pow_add, show 11 ^ 2 = 121 by decide, mul_comm (11 ^ e) 121,
        mul_assoc, heq, hsig, mul_assoc, heq]
  have hfour : ¬ 4 ∣ S e * sigma 1 m := by
    rw [hprod, mul_assoc, heq]
    omega
  have hres := residues e
  have he : e % 2 = 0 := by
    by_contra h
    rw [if_neg h] at hres
    exact hfour (dvd_mul_of_dvd_left (by omega : 4 ∣ S e) _)
  rw [if_pos he] at hres
  have htwo : Nat.Coprime (S e) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have hthree : Nat.Coprime (S e) 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have heleven : Nat.Coprime (S e) 11 :=
    (hp.coprime_iff_not_dvd.mpr (by omega)).symm
  have hc : Nat.Coprime (S e) (162 * 11 ^ e) := by
    rw [show 162 = 2 * 3 ^ 4 by decide]
    exact (htwo.mul_right (hthree.pow_right 4)).mul_right (heleven.pow_right e)
  have hdiv : S e ∣ m :=
    hc.dvd_of_dvd_mul_left (by rw [← hprod]; exact dvd_mul_right _ _)
  have bound := budget hm hprod
  have hex := exclude_three hdiv (fun h => hfour (dvd_mul_of_dvd_right h _)) bound
  obtain ⟨b, hb⟩ := hdiv
  have hbm : b ∣ m := by rw [hb]; exact dvd_mul_left _ _
  have hbo := hk.of_dvd_nat (hbm.trans hmk)
  have hb3 : ¬ 3 ∣ b := fun h => hk3 (h.trans (hbm.trans hmk))
  have hb11 := hp.coprime_iff_not_dvd.mp (hcop.of_dvd_right hbm)
  have hcancel : sigma 1 m = 162 * 11 ^ e * b := by
    apply Nat.mul_left_cancel (show 0 < S e from lt_of_lt_of_le (by positivity) (lower e))
    rw [hprod, hb]
    ac_rfl
  have hev := Nat.even_iff.mpr he
  by_cases h5 : 5 ∣ m
  · obtain ⟨t, ht⟩ := h5
    rw [ht] at bound hcancel
    obtain ⟨hnot, hlarge⟩ := large_primes bound
    have hf : Nat.Prime 5 := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime (hf.coprime_iff_not_dvd.mpr hnot),
      prime_sum hf] at hcancel
    apply h1 e b t hev hex hbo hb3 hb11 hlarge (ht.symm.trans hb)
    rw [mul_assoc] at hcancel ⊢
    omega
  · have hb5 : ¬ 5 ∣ b := fun h => h5 (h.trans hbm)
    have hs5 : ¬ 5 ∣ S e := fun h => h5 (h.trans (by rw [hb]; exact dvd_mul_right _ _))
    have he5 : ¬ 5 ∣ e + 3 := by omega
    apply h2 e b hev hex he5 hbo hb3 hb5 hb11
    rw [hb] at hcancel
    exact hcancel

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H2_R1
