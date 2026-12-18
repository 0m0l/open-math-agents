import OMAReductions.R_Erdos1052_erdos_1052_R50

/-!
# Proof of Step H1 for `Erdos1052.erdos_1052.R50`

We prove unconditionally that every unitary perfect number `n` with `n.factorization 2 ≤ 2`
satisfies `n = 6 ∨ n = 60 ∨ n = 90`:
1. Full unitary divisor sum `uSigma n = ∑ d ∈ n.divisors with d.Coprime (n / d), d` satisfies
   `uSigma n = 2 * n` whenever `IsUnitaryPerfect n`, is multiplicative on coprime arguments,
   and evaluates to `p ^ e + 1` on every prime power `p ^ e` (`e ≥ 1`).
2. Writing `n = 2 ^ a * m` with `a = n.factorization 2 ≤ 2` and `Odd m`, each odd prime factor
   `p ∈ m.primeFactors` contributes an even factor `q p + 1` (`q p = p ^ m.factorization p ≥ 3`)
   to `uSigma m`, forcing `2 ^ m.primeFactors.card ∣ uSigma m` and hence `m.primeFactors.card ≤ a + 1`.
3. Solving the resulting Diophantine equations for `a = 0, 1, 2` and `card ≤ 3` (using `4 ∣ q + 1`
   when `q % 4 = 3` in the `a = 2, card = 3` case to force `q_i ≥ 5, 9, 13`, where
   `5 * (q_1 + 1) * (q_2 + 1) * (q_3 + 1) < 8 * q_1 * q_2 * q_3`) yields `n ∈ {6, 60, 90}`.
-/

namespace OMA.Erdos1052R50H1

def uDivs (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => d.Coprime (n / d))

def uSigma (n : ℕ) : ℕ :=
  ∑ d ∈ uDivs n, d

private lemma proper_eq_erase {n : ℕ} (hn : 0 < n) :
    Erdos1052.properUnitaryDivisors n = (uDivs n).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, uDivs, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd1, hdn⟩, hdvd, hcop⟩
    exact ⟨by omega, ⟨hdvd, hn.ne'⟩, hcop⟩
  · rintro ⟨hne, ⟨hdvd, _⟩, hcop⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
    have hd_le : d ≤ n := Nat.le_of_dvd hn hdvd
    exact ⟨⟨by omega, by omega⟩, hdvd, hcop⟩

private lemma self_mem_uDivs {n : ℕ} (hn : 0 < n) : n ∈ uDivs n := by
  simp only [uDivs, Finset.mem_filter, Nat.mem_divisors]
  exact ⟨⟨dvd_refl n, hn.ne'⟩, by rw [Nat.div_self hn]; exact Nat.coprime_one_right n⟩

private lemma uSigma_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    uSigma n = 2 * n := by
  rcases h with ⟨hsum, hn⟩
  have hadd := Finset.sum_erase_add (uDivs n) (fun x => x) (self_mem_uDivs hn)
  rw [← proper_eq_erase hn, hsum] at hadd
  unfold uSigma
  omega

private lemma uSigma_one : uSigma 1 = 1 := by decide

private lemma uSigma_mul_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    uSigma (a * b) = uSigma a * uSigma b := by
  have hab_pos : 0 < a * b := Nat.mul_pos ha hb
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(uDivs a ×ˢ uDivs b) := by
    intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_coe, Finset.mem_product, uDivs, Finset.mem_filter,
      Nat.mem_divisors] at hp1 hp2
    change p1.1 * p1.2 = p2.1 * p2.2 at heq
    have hx1_y2 : p1.1.Coprime p2.2 := hab.coprime_dvd_left hp1.1.1.1 |>.coprime_dvd_right hp2.2.1.1
    have hx2_y1 : p2.1.Coprime p1.2 := hab.coprime_dvd_left hp2.1.1.1 |>.coprime_dvd_right hp1.2.1.1
    have hd12 : p1.1 ∣ p2.1 := hx1_y2.dvd_of_dvd_mul_right ⟨p1.2, heq.symm⟩
    have hd21 : p2.1 ∣ p1.1 := hx2_y1.dvd_of_dvd_mul_right ⟨p2.2, heq⟩
    have hx_eq : p1.1 = p2.1 := Nat.dvd_antisymm hd12 hd21
    have hx_pos : 0 < p2.1 := Nat.pos_of_dvd_of_pos hp2.1.1.1 ha
    rw [hx_eq] at heq
    have hy_eq : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hx_pos heq
    exact Prod.ext hx_eq hy_eq
  have himg : (uDivs a ×ˢ uDivs b).image (fun p : ℕ × ℕ => p.1 * p.2) = uDivs (a * b) := by
    ext d
    simp only [Finset.mem_image, Finset.mem_product, uDivs, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨⟨hxa, _⟩, hxc⟩, ⟨⟨hyb, _⟩, hyc⟩⟩, rfl⟩
      simp only
      refine ⟨⟨Nat.mul_dvd_mul hxa hyb, hab_pos.ne'⟩, ?_⟩
      rw [← Nat.div_mul_div_comm hxa hyb]
      have hx_by : x.Coprime (b / y) :=
        (hab.coprime_dvd_left hxa).coprime_dvd_right (Nat.div_dvd_of_dvd hyb)
      have hy_ax : y.Coprime (a / x) :=
        (hab.symm.coprime_dvd_left hyb).coprime_dvd_right (Nat.div_dvd_of_dvd hxa)
      exact (hxc.mul_right hx_by).mul_left (hy_ax.mul_right hyc)
    · rintro ⟨⟨hdvd, _⟩, hcop⟩
      let x := d.gcd a
      let y := d.gcd b
      have hxy : x * y = d := by
        have h1 : d.gcd (a * b) = x * y := hab.gcd_mul d
        rw [Nat.gcd_eq_left hdvd] at h1
        exact h1.symm
      have hxa : x ∣ a := Nat.gcd_dvd_right d a
      have hyb : y ∣ b := Nat.gcd_dvd_right d b
      have hdiv_eq : (a * b) / d = (a / x) * (b / y) := by
        rw [← hxy, ← Nat.div_mul_div_comm hxa hyb]
      rw [hdiv_eq, ← hxy] at hcop
      refine ⟨(x, y), ⟨⟨⟨hxa, ha.ne'⟩, ?_⟩, ⟨⟨hyb, hb.ne'⟩, ?_⟩⟩, hxy⟩
      · exact (hcop.coprime_dvd_left (dvd_mul_right x y)).coprime_dvd_right
          (dvd_mul_right (a / x) (b / y))
      · exact (hcop.coprime_dvd_left (dvd_mul_left y x)).coprime_dvd_right
          (dvd_mul_left (b / y) (a / x))
  unfold uSigma
  rw [← himg, Finset.sum_image hinj, Finset.sum_product, ← Finset.sum_mul_sum]

private lemma uSigma_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    uSigma (p ^ e) = p ^ e + 1 := by
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hset : uDivs (p ^ e) = {1, p ^ e} := by
    ext d
    simp only [uDivs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd_mem, hcop⟩
      rw [Nat.divisors_prime_pow hp, Finset.mem_map] at hd_mem
      obtain ⟨j, hj, rfl⟩ := hd_mem
      simp only [Finset.mem_range, Function.Embedding.coeFn_mk] at hj hcop ⊢
      by_cases hj0 : j = 0
      · left; simp [hj0]
      by_cases hje : j = e
      · right; simp [hje]
      exfalso
      have hdiv : p ^ e / p ^ j = p ^ (e - j) :=
        Nat.pow_div (by omega) hp.pos
      rw [hdiv] at hcop
      have hp1 : p ∣ p ^ j := dvd_pow_self p hj0
      have hp2 : p ∣ p ^ (e - j) := dvd_pow_self p (by omega)
      have hg : p ∣ (p ^ j).gcd (p ^ (e - j)) := Nat.dvd_gcd hp1 hp2
      rw [hcop.gcd_eq_one] at hg
      exact hp.ne_one (Nat.dvd_one.mp hg)
    · rintro (rfl | rfl)
      · exact ⟨Nat.one_mem_divisors.mpr hpe_pos.ne', Nat.coprime_one_left _⟩
      · exact ⟨Nat.mem_divisors_self _ hpe_pos.ne',
          by rw [Nat.div_self hpe_pos]; exact Nat.coprime_one_right _⟩
  have h1lt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
  unfold uSigma
  rw [hset, Finset.sum_pair (by omega), add_comm]

private lemma uSigma_prod_prime_powers (S : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime) (he : ∀ p ∈ S, 1 ≤ e p) :
    uSigma (∏ p ∈ S, p ^ e p) = ∏ p ∈ S, (p ^ e p + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [uSigma_one]
  | insert p T hpT ih =>
    have hp_prime : p.Prime := hp p (Finset.mem_insert_self p T)
    have he_p : 1 ≤ e p := he p (Finset.mem_insert_self p T)
    have hpT' : ∀ q ∈ T, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have heT' : ∀ q ∈ T, 1 ≤ e q := fun q hq => he q (Finset.mem_insert_of_mem hq)
    have hcop : (p ^ e p).Coprime (∏ q ∈ T, q ^ e q) := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hne : p ≠ q := fun h => hpT (h ▸ hq)
      exact (((Nat.coprime_primes hp_prime (hpT' q hq)).2 hne).pow_left _).pow_right _
    have ha_pos : 0 < p ^ e p := pow_pos hp_prime.pos _
    have hb_pos : 0 < ∏ q ∈ T, q ^ e q :=
      Finset.prod_pos (fun q hq => pow_pos (hpT' q hq).pos _)
    rw [Finset.prod_insert hpT, Finset.prod_insert hpT,
      uSigma_mul_of_coprime ha_pos hb_pos hcop, uSigma_prime_pow hp_prime he_p, ih hpT' heT']

private lemma two_pow_card_dvd_prod {S : Finset ℕ} {q : ℕ → ℕ}
    (hodd : ∀ p ∈ S, Odd (q p)) : 2 ^ S.card ∣ ∏ p ∈ S, (q p + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    rw [Finset.card_insert_of_notMem hpT, pow_succ', Finset.prod_insert hpT]
    have h2 : 2 ∣ q p + 1 := by
      obtain ⟨k, hk⟩ := hodd p (Finset.mem_insert_self p T)
      exact ⟨k + 1, by omega⟩
    exact Nat.mul_dvd_mul h2 (ih (fun r hr => hodd r (Finset.mem_insert_of_mem hr)))

private lemma dioph_a1_two {q1 q2 : ℕ} (hq1 : 3 ≤ q1) (hq2 : 3 ≤ q2)
    (ho1 : Odd q1) (hle : q1 < q2)
    (heq : 3 * ((q1 + 1) * (q2 + 1)) = 4 * (q1 * q2)) : q1 * q2 = 45 := by
  have hlin : (q1 - 3) * (q2 - 3) = 12 := by
    zify [hq1, hq2]
    linarith
  by_cases hbig : 9 ≤ q1
  · have hq2_ge : 10 ≤ q2 := by omega
    have : 6 * 7 ≤ (q1 - 3) * (q2 - 3) := Nat.mul_le_mul (by omega) (by omega)
    omega
  · obtain ⟨k, rfl⟩ := ho1
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl <;> omega

private lemma dioph_a2_two {q1 q2 : ℕ} (hq1 : 3 ≤ q1) (hq2 : 3 ≤ q2)
    (ho1 : Odd q1) (hle : q1 < q2)
    (heq : 5 * ((q1 + 1) * (q2 + 1)) = 8 * (q1 * q2)) : q1 * q2 = 15 := by
  by_cases hbig : 7 ≤ q1
  · have hq2_ge : 8 ≤ q2 := by omega
    nlinarith
  · obtain ⟨k, rfl⟩ := ho1
    have hk : k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl <;> omega

private lemma dioph_a2_three_impossible {q1 q2 q3 : ℕ}
    (hq1 : 3 ≤ q1) (hq2 : 3 ≤ q2) (hq3 : 3 ≤ q3)
    (ho1 : Odd q1) (ho2 : Odd q2) (ho3 : Odd q3)
    (hneq12 : q1 ≠ q2) (hneq13 : q1 ≠ q3) (hneq23 : q2 ≠ q3)
    (heq : 5 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) = 8 * (q1 * q2 * q3)) : False := by
  have hodd_prod : Odd (q1 * q2 * q3) := Odd.mul (Odd.mul ho1 ho2) ho3
  have hmod1 : q1 % 4 = 1 := by
    obtain ⟨k1, hk1⟩ := ho1
    obtain ⟨k2, hk2⟩ := ho2
    obtain ⟨k3, hk3⟩ := ho3
    by_contra h1
    have h4 : 4 ∣ q1 + 1 := by omega
    have h2b : 2 ∣ q2 + 1 := ⟨k2 + 1, by omega⟩
    have h2c : 2 ∣ q3 + 1 := ⟨k3 + 1, by omega⟩
    have h16 : 16 ∣ 5 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) :=
      dvd_mul_of_dvd_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul h4 h2b) h2c) 5
    rw [heq] at h16
    obtain ⟨c, hc⟩ := h16
    obtain ⟨r, hr⟩ := hodd_prod
    omega
  have hmod2 : q2 % 4 = 1 := by
    obtain ⟨k1, hk1⟩ := ho1
    obtain ⟨k2, hk2⟩ := ho2
    obtain ⟨k3, hk3⟩ := ho3
    by_contra h2
    have h2a : 2 ∣ q1 + 1 := ⟨k1 + 1, by omega⟩
    have h4 : 4 ∣ q2 + 1 := by omega
    have h2c : 2 ∣ q3 + 1 := ⟨k3 + 1, by omega⟩
    have h16 : 16 ∣ 5 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) :=
      dvd_mul_of_dvd_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul h2a h4) h2c) 5
    rw [heq] at h16
    obtain ⟨c, hc⟩ := h16
    obtain ⟨r, hr⟩ := hodd_prod
    omega
  have hmod3 : q3 % 4 = 1 := by
    obtain ⟨k1, hk1⟩ := ho1
    obtain ⟨k2, hk2⟩ := ho2
    obtain ⟨k3, hk3⟩ := ho3
    by_contra h3
    have h2a : 2 ∣ q1 + 1 := ⟨k1 + 1, by omega⟩
    have h2b : 2 ∣ q2 + 1 := ⟨k2 + 1, by omega⟩
    have h4 : 4 ∣ q3 + 1 := by omega
    have h16 : 16 ∣ 5 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) :=
      dvd_mul_of_dvd_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul h2a h2b) h4) 5
    rw [heq] at h16
    obtain ⟨c, hc⟩ := h16
    obtain ⟨r, hr⟩ := hodd_prod
    omega
  have bound_sorted : ∀ a b c : ℕ, 5 ≤ a → a < b → b < c → a % 4 = 1 → b % 4 = 1 → c % 4 = 1 →
      5 * ((a + 1) * (b + 1) * (c + 1)) < 8 * (a * b * c) := by
    intro a b c ha hab hbc ha4 hb4 hc4
    have hb9 : 9 ≤ b := by omega
    have hc13 : 13 ≤ c := by omega
    zify
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (a : ℤ) - 5 by omega) (show (0 : ℤ) ≤ (b : ℤ) - 9 by omega),
      mul_nonneg (show (0 : ℤ) ≤ (a : ℤ) - 5 by omega) (show (0 : ℤ) ≤ (c : ℤ) - 13 by omega),
      mul_nonneg (show (0 : ℤ) ≤ (b : ℤ) - 9 by omega) (show (0 : ℤ) ≤ (c : ℤ) - 13 by omega),
      mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ (a : ℤ) - 5 by omega)
        (show (0 : ℤ) ≤ (b : ℤ) - 9 by omega)) (show (0 : ℤ) ≤ (c : ℤ) - 13 by omega)]
  have h5_1 : 5 ≤ q1 := by omega
  have h5_2 : 5 ≤ q2 := by omega
  have h5_3 : 5 ≤ q3 := by omega
  rcases lt_trichotomy q1 q2 with h12 | rfl | h21
  · rcases lt_trichotomy q2 q3 with h23 | rfl | h32
    · exact absurd heq (bound_sorted q1 q2 q3 h5_1 h12 h23 hmod1 hmod2 hmod3).ne
    · exact hneq23 rfl
    · rcases lt_trichotomy q1 q3 with h13 | rfl | h31
      · have hlt := bound_sorted q1 q3 q2 h5_1 h13 h32 hmod1 hmod3 hmod2
        linarith
      · exact hneq13 rfl
      · have hlt := bound_sorted q3 q1 q2 h5_3 h31 h12 hmod3 hmod1 hmod2
        linarith
  · exact hneq12 rfl
  · rcases lt_trichotomy q1 q3 with h13 | rfl | h31
    · have hlt := bound_sorted q2 q1 q3 h5_2 h21 h13 hmod2 hmod1 hmod3
      linarith
    · exact hneq13 rfl
    · rcases lt_trichotomy q2 q3 with h23 | rfl | h32
      · have hlt := bound_sorted q2 q3 q1 h5_2 h23 h31 hmod2 hmod3 hmod1
        linarith
      · exact hneq23 rfl
      · have hlt := bound_sorted q3 q2 q1 h5_3 h32 h21 hmod3 hmod2 hmod1
        linarith

end OMA.Erdos1052R50H1

open OMA.Erdos1052R50H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R50.H1 := by
  intro n hup ha_le
  have hn_pos : 0 < n := hup.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  have hu_eq : uSigma n = 2 * n := uSigma_eq_two_mul hup
  let a := n.factorization 2
  let m := n / 2 ^ a
  have hdvd2 : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  have hn_split : n = 2 ^ a * m := (Nat.mul_div_cancel' hdvd2).symm
  have hm_pos : 0 < m := by
    by_contra h0
    simp [Nat.eq_zero_of_not_pos h0] at hn_split
    exact hn0 hn_split
  have hm0 : m ≠ 0 := hm_pos.ne'
  have hm_not2 : ¬ 2 ∣ m := by
    intro h2m
    obtain ⟨r, hr⟩ := h2m
    have hpow : 2 ^ (a + 1) ∣ n := ⟨r, by rw [hn_split, hr]; ring⟩
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp hpow
    dsimp only [a] at hle
    omega
  have hcop2m : (2 ^ a).Coprime m :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm_not2).pow_left a
  let S := m.primeFactors
  let q : ℕ → ℕ := fun p => p ^ m.factorization p
  have hm_prod : ∏ p ∈ S, q p = m := (Nat.prod_primeFactors_pow_factorization hm0).symm
  have hpS : ∀ p ∈ S, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have heS : ∀ p ∈ S, 1 ≤ m.factorization p := fun p hp =>
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
  have hq_ge3 : ∀ p ∈ S, 3 ≤ q p := by
    intro p hp
    have hp_prime := hpS p hp
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hp_ne2 : p ≠ 2 := fun h2 => hm_not2 (h2 ▸ Nat.dvd_of_mem_primeFactors hp)
    have hp3 : 3 ≤ p := by omega
    exact le_trans hp3 (Nat.le_self_pow (by have := heS p hp; omega) p)
  have hq_odd : ∀ p ∈ S, Odd (q p) := by
    intro p hp
    have hp_prime := hpS p hp
    have hp_ne2 : p ≠ 2 := fun h2 => hm_not2 (h2 ▸ Nat.dvd_of_mem_primeFactors hp)
    exact (hp_prime.odd_of_ne_two hp_ne2).pow
  have hq_inj : ∀ p1 ∈ S, ∀ p2 ∈ S, p1 ≠ p2 → q p1 ≠ q p2 := by
    intro p1 hp1 p2 hp2 hne heq
    have hcop_pq : (q p1).Coprime (q p2) :=
      (((Nat.coprime_primes (hpS p1 hp1) (hpS p2 hp2)).2 hne).pow_left _).pow_right _
    rw [heq, Nat.coprime_self] at hcop_pq
    have := hq_ge3 p2 hp2
    omega
  have hu_m : uSigma m = ∏ p ∈ S, (q p + 1) := by
    rw [← hm_prod]
    exact uSigma_prod_prime_powers S m.factorization hpS heS
  have h2card_dvd : 2 ^ S.card ∣ uSigma m := by
    rw [hu_m]
    exact two_pow_card_dvd_prod hq_odd
  change a ≤ 2 at ha_le
  interval_cases a
  · simp only [pow_zero, one_mul] at hn_split
    rw [hn_split] at hu_eq
    have hdvd2m : 2 ^ S.card ∣ 2 * m := hu_eq ▸ h2card_dvd
    have hcop_pow : (2 ^ S.card).Coprime m :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm_not2).pow_left _
    have hdvd2_only : 2 ^ S.card ∣ 2 := hcop_pow.dvd_of_dvd_mul_right hdvd2m
    have hcard_le : S.card ≤ 1 := by
      by_contra! hgt
      have h4 : 4 ∣ 2 := dvd_trans (pow_dvd_pow 2 hgt) hdvd2_only
      omega
    interval_cases hcard : S.card
    · rw [Finset.card_eq_zero] at hcard
      simp only [hcard, Finset.prod_empty] at hm_prod hu_m
      omega
    · rw [Finset.card_eq_one] at hcard
      obtain ⟨p, hp_eq⟩ := hcard
      have hp_mem : p ∈ S := by simp [hp_eq]
      have h3 := hq_ge3 p hp_mem
      simp only [hp_eq, Finset.prod_singleton] at hm_prod hu_m
      omega
  · simp only [pow_one] at hn_split hcop2m
    have hu_2m : uSigma n = 3 * uSigma m := by
      rw [hn_split, uSigma_mul_of_coprime (by decide) hm_pos hcop2m]
      have h21 : uSigma (2 ^ 1) = 2 ^ 1 + 1 := uSigma_prime_pow Nat.prime_two (le_refl 1)
      simpa using congrArg (· * uSigma m) h21
    have heq4 : 3 * uSigma m = 4 * m := by omega
    have hdvd4m : 2 ^ S.card ∣ 4 * m := heq4 ▸ dvd_mul_of_dvd_right h2card_dvd 3
    have hcop_pow : (2 ^ S.card).Coprime m :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm_not2).pow_left _
    have hdvd4 : 2 ^ S.card ∣ 4 := hcop_pow.dvd_of_dvd_mul_right hdvd4m
    have hcard_le : S.card ≤ 2 := by
      by_contra! hgt
      have h8 : 8 ∣ 4 := dvd_trans (pow_dvd_pow 2 hgt) hdvd4
      omega
    interval_cases hcard : S.card
    · rw [Finset.card_eq_zero] at hcard
      simp only [hcard, Finset.prod_empty] at hm_prod hu_m
      omega
    · rw [Finset.card_eq_one] at hcard
      obtain ⟨p, hp_eq⟩ := hcard
      simp only [hp_eq, Finset.prod_singleton] at hm_prod hu_m
      left
      omega
    · rw [Finset.card_eq_two] at hcard
      obtain ⟨p1, p2, hne, hp_eq⟩ := hcard
      have hp1 : p1 ∈ S := by simp [hp_eq]
      have hp2 : p2 ∈ S := by simp [hp_eq]
      have hq_ne : q p1 ≠ q p2 := hq_inj p1 hp1 p2 hp2 hne
      simp only [hp_eq, Finset.prod_pair hne] at hm_prod hu_m
      rw [hu_m, ← hm_prod] at heq4
      right; right
      rcases lt_trichotomy (q p1) (q p2) with hlt | heq_q | hgt
      · have hm45 := dioph_a1_two (hq_ge3 p1 hp1) (hq_ge3 p2 hp2) (hq_odd p1 hp1) hlt heq4
        omega
      · exact absurd heq_q hq_ne
      · have heq4' : 3 * ((q p2 + 1) * (q p1 + 1)) = 4 * (q p2 * q p1) := by linarith
        have hm45 := dioph_a1_two (hq_ge3 p2 hp2) (hq_ge3 p1 hp1) (hq_odd p2 hp2) hgt heq4'
        have : q p1 * q p2 = 45 := by linarith
        omega
  · have hpow2 : (2 : ℕ) ^ 2 = 4 := by norm_num
    have hu_4m : uSigma n = 5 * uSigma m := by
      rw [hn_split, uSigma_mul_of_coprime (by decide) hm_pos hcop2m]
      have h22 : uSigma (2 ^ 2) = 2 ^ 2 + 1 := uSigma_prime_pow Nat.prime_two (by decide)
      simpa using congrArg (· * uSigma m) h22
    have heq8 : 5 * uSigma m = 8 * m := by
      rw [hpow2] at hn_split
      omega
    have hdvd8m : 2 ^ S.card ∣ 8 * m := heq8 ▸ dvd_mul_of_dvd_right h2card_dvd 5
    have hcop_pow : (2 ^ S.card).Coprime m :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm_not2).pow_left _
    have hdvd8 : 2 ^ S.card ∣ 8 := hcop_pow.dvd_of_dvd_mul_right hdvd8m
    have hcard_le : S.card ≤ 3 := by
      by_contra! hgt
      have h16 : 16 ∣ 8 := dvd_trans (pow_dvd_pow 2 hgt) hdvd8
      omega
    interval_cases hcard : S.card
    · rw [Finset.card_eq_zero] at hcard
      simp only [hcard, Finset.prod_empty] at hm_prod hu_m
      omega
    · rw [Finset.card_eq_one] at hcard
      obtain ⟨p, hp_eq⟩ := hcard
      simp only [hp_eq, Finset.prod_singleton] at hm_prod hu_m
      omega
    · rw [Finset.card_eq_two] at hcard
      obtain ⟨p1, p2, hne, hp_eq⟩ := hcard
      have hp1 : p1 ∈ S := by simp [hp_eq]
      have hp2 : p2 ∈ S := by simp [hp_eq]
      have hq_ne : q p1 ≠ q p2 := hq_inj p1 hp1 p2 hp2 hne
      simp only [hp_eq, Finset.prod_pair hne] at hm_prod hu_m
      rw [hu_m, ← hm_prod] at heq8
      rw [hpow2] at hn_split
      right; left
      rcases lt_trichotomy (q p1) (q p2) with hlt | heq_q | hgt
      · have hm15 := dioph_a2_two (hq_ge3 p1 hp1) (hq_ge3 p2 hp2) (hq_odd p1 hp1) hlt heq8
        omega
      · exact absurd heq_q hq_ne
      · have heq8' : 5 * ((q p2 + 1) * (q p1 + 1)) = 8 * (q p2 * q p1) := by linarith
        have hm15 := dioph_a2_two (hq_ge3 p2 hp2) (hq_ge3 p1 hp1) (hq_odd p2 hp2) hgt heq8'
        have : q p1 * q p2 = 15 := by linarith
        omega
    · rw [Finset.card_eq_three] at hcard
      obtain ⟨p1, p2, p3, h12, h13, h23, hp_eq⟩ := hcard
      have hp1 : p1 ∈ S := by simp [hp_eq]
      have hp2 : p2 ∈ S := by simp [hp_eq]
      have hp3 : p3 ∈ S := by simp [hp_eq]
      have hnot1 : p1 ∉ ({p2, p3} : Finset ℕ) := by simp [h12, h13]
      simp only [hp_eq, Finset.prod_insert hnot1, Finset.prod_pair h23, ← mul_assoc] at hm_prod hu_m
      rw [hu_m, ← hm_prod] at heq8
      exfalso
      exact dioph_a2_three_impossible
        (hq_ge3 p1 hp1) (hq_ge3 p2 hp2) (hq_ge3 p3 hp3)
        (hq_odd p1 hp1) (hq_odd p2 hp2) (hq_odd p3 hp3)
        (hq_inj p1 hp1 p2 hp2 h12) (hq_inj p1 hp1 p3 hp3 h13) (hq_inj p2 hp2 p3 hp3 h23)
        heq8
