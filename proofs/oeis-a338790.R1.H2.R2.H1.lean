import OMAReductions.R_oeis_a338790_R1_H2_R2

-- Step oeis-a338790.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a338790.R1.H2.R2
-- Credit: @zlutao663939-hub
-- H1 := ∀ n : ℕ, 0 < n → 4 ∣ n → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n) → n.primeFactors.card ≤ 4 → rad n ^ 2 ≠ sigma 1 n

namespace OMA.P_oeis_a338790_R1_H2_R2_H1

open OMA.S_oeis_a338790
open ArithmeticFunction

/-!
# 证明思路（简体中文说明）
设 n > 0 满足 4 ∣ n，存在素数 p 使 p ∥ n，ω(n) ≤ 4，且 rad(n)^2 = sigma 1 n。
令 S = n.primeFactors \ {2, p}，则 |S| ∈ {0, 1, 2}。
- |S| = 0：4 p^2 = (2^(a+1) - 1)(p + 1)，直接导出 p = 3 与 2^(a+1) = 10 矛盾。
- |S| = 1：4 p^2 q^2 = (2^(a+1) - 1)(p + 1) sigma(q^b)，p = 3 矛盾，p ≥ 5 推出 q < 16 且 b ≤ 6，有限检验排除。
- |S| = 2：4 p^2 q^2 r^2 = (2^(a+1) - 1)(p + 1) sigma(q^b) sigma(r^c)。
  - p = 3 时由 2^(a+1) - 1 < 9 推出 a = 2（即 7 ∣ n），进而 2 r^2 = 19 r + 19 无整数解。
  - p ≥ 5 时分解指数并令 A = b - z*w, B = z*d + e, C = c - s*d, D = s*w + t，
    用纯自然数不等式证明 A ≥ 1, C ≥ 1 且 A ≤ 15, C ≤ 15；
    两条 Δ = 0 的例外情形直接用 nlinarith 排除，其余所有有限情形通过无浮点、无对数的自然数证书检验器（decide +kernel）彻底排除。
-/

/-- 素数幂因子和 σ(q^b) = 1 + q + ... + q^b 的可计算版本。 -/
def sigmaPP (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + q * sigmaPP q k

lemma sigmaPP_eq_sum (q : ℕ) : ∀ b, sigmaPP q b = ∑ i ∈ Finset.range (b + 1), q ^ i
  | 0 => by simp [sigmaPP]
  | k + 1 => by
    rw [sigmaPP, sigmaPP_eq_sum q k, Finset.sum_range_succ' (fun i => q ^ i) (k + 1),
      Finset.mul_sum]
    simp [pow_succ', add_comm]

lemma sigma_one_prime_pow_eq {q : ℕ} (hq : q.Prime) (b : ℕ) :
    sigma 1 (q ^ b) = sigmaPP q b := by
  rw [sigmaPP_eq_sum, sigma_one_apply_prime_pow hq]

lemma sigmaPP_gt_pow {q b : ℕ} (_hq : 2 ≤ q) (hb : 1 ≤ b) : q ^ b < sigmaPP q b := by
  rw [sigmaPP_eq_sum]
  have h0 : 0 ∈ Finset.range (b + 1) := Finset.mem_range.mpr (by omega)
  have hb' : b ∈ Finset.range (b + 1) := Finset.mem_range.mpr (by omega)
  have hne : (0 : ℕ) ≠ b := by omega
  have hsub : ({0, b} : Finset ℕ) ⊆ Finset.range (b + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum := Finset.sum_le_sum_of_subset (f := fun i => q ^ i) hsub
  rw [Finset.sum_pair hne] at hsum
  simp only [pow_zero] at hsum
  omega

lemma two_mul_sigmaPP_lt {q : ℕ} (hq : 3 ≤ q) : ∀ b, 2 * sigmaPP q b < 3 * q ^ b
  | 0 => by simp [sigmaPP]
  | k + 1 => by
    have ih := two_mul_sigmaPP_lt hq k
    rw [sigmaPP, pow_succ']
    have hqpow : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    nlinarith

lemma sigmaPP_mod_two {q : ℕ} (hq : q % 2 = 1) : ∀ b, sigmaPP q b % 2 = (b + 1) % 2
  | 0 => by simp [sigmaPP]
  | k + 1 => by
    have ih := sigmaPP_mod_two hq k
    rw [sigmaPP, Nat.add_mod, Nat.mul_mod, hq, ih]
    omega

lemma sigmaPP_coprime (q : ℕ) : ∀ b, Nat.Coprime (sigmaPP q b) q
  | 0 => by simp [sigmaPP]
  | k + 1 => by
    rw [sigmaPP]
    simp

lemma sigmaPP_two (a : ℕ) : sigmaPP 2 a = 2 ^ (a + 1) - 1 := by
  induction a with
  | zero => simp [sigmaPP]
  | succ k ih =>
    rw [sigmaPP, ih]
    have hge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by omega)
    omega

lemma sigma_two_pow (a : ℕ) : sigma 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by
  rw [sigma_one_prime_pow_eq Nat.prime_two, sigmaPP_two]

/-- 若 x 整除 4 * p^2（p 为奇素数），则 x = 2^u * p^z 且 u, z ≤ 2。 -/
lemma factor_dvd_four_p2 {p x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : x ∣ 4 * p ^ 2) :
    ∃ u z, u ≤ 2 ∧ z ≤ 2 ∧ x = 2 ^ u * p ^ z := by
  have hp0 : 0 < p := hp.pos
  have hne : 4 * p ^ 2 ≠ 0 := by positivity
  have hx0 : x ≠ 0 := ne_zero_of_dvd_ne_zero hne hdvd
  have hsub : x.primeFactors ⊆ {2, p} := by
    intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrd : r ∣ 4 * p ^ 2 := dvd_trans (Nat.dvd_of_mem_primeFactors hr) hdvd
    rw [show 4 * p ^ 2 = 2 ^ 2 * p ^ 2 by norm_num] at hrd
    rcases hrp.dvd_mul.mp hrd with h1 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp (hrp.dvd_of_dvd_pow h1)
      simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hrp hp).mp (hrp.dvd_of_dvd_pow h2)
      simp [this]
  have hprod : x = ∏ r ∈ ({2, p} : Finset ℕ), r ^ x.factorization r := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hx0]
    rw [Finsupp.prod]
    apply Finset.prod_subset hsub
    intro r _ hr
    have : x.factorization r = 0 := by
      by_contra h0
      exact hr (Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr h0)
    simp [this]
  rw [Finset.prod_pair hp2.symm] at hprod
  have hle := Nat.factorization_le_iff_dvd hx0 hne |>.mpr hdvd
  have h2 : (4 * p ^ 2).factorization 2 = 2 := by
    rw [show 4 * p ^ 2 = 2 ^ 2 * p ^ 2 by norm_num,
        Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow hp]
    simp [hp2]
  have hpv : (4 * p ^ 2).factorization p = 2 := by
    rw [show 4 * p ^ 2 = 2 ^ 2 * p ^ 2 by norm_num,
        Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow hp]
    simp [hp2.symm]
  exact ⟨x.factorization 2, x.factorization p,
    by linarith [hle 2], by linarith [hle p], hprod⟩

/-- 若 x 整除 4 * p^2 * q^2（p, q 为不同奇素数），则 x = 2^u * p^z * q^w 且指数均 ≤ 2。 -/
lemma factor_dvd_four_p2_q2 {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hdvd : x ∣ 4 * p ^ 2 * q ^ 2) :
    ∃ u z w, u ≤ 2 ∧ z ≤ 2 ∧ w ≤ 2 ∧ x = 2 ^ u * p ^ z * q ^ w := by
  have hp0 : 0 < p := hp.pos
  have hq0 : 0 < q := hq.pos
  have hne : 4 * p ^ 2 * q ^ 2 ≠ 0 := by positivity
  have hx0 : x ≠ 0 := ne_zero_of_dvd_ne_zero hne hdvd
  have hsub : x.primeFactors ⊆ {2, p, q} := by
    intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrd : r ∣ 4 * p ^ 2 * q ^ 2 := dvd_trans (Nat.dvd_of_mem_primeFactors hr) hdvd
    rw [show 4 * p ^ 2 * q ^ 2 = (2 ^ 2 * p ^ 2) * q ^ 2 by ring] at hrd
    rcases hrp.dvd_mul.mp hrd with h12 | h3
    · rcases hrp.dvd_mul.mp h12 with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp (hrp.dvd_of_dvd_pow h1)
        simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hrp hp).mp (hrp.dvd_of_dvd_pow h2)
        simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hrp hq).mp (hrp.dvd_of_dvd_pow h3)
      simp [this]
  have hprod : x = ∏ r ∈ ({2, p, q} : Finset ℕ), r ^ x.factorization r := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hx0]
    rw [Finsupp.prod]
    apply Finset.prod_subset hsub
    intro r _ hr
    have : x.factorization r = 0 := by
      by_contra h0
      exact hr (Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr h0)
    simp [this]
  have h2mem : (2 : ℕ) ∉ ({p, q} : Finset ℕ) := by simp [hp2.symm, hq2.symm]
  rw [Finset.prod_insert h2mem, Finset.prod_pair hpq, ← mul_assoc] at hprod
  have hle := Nat.factorization_le_iff_dvd hx0 hne |>.mpr hdvd
  have hfac : (4 * p ^ 2 * q ^ 2).factorization =
      Finsupp.single 2 2 + Finsupp.single p 2 + Finsupp.single q 2 := by
    rw [show 4 * p ^ 2 * q ^ 2 = 2 ^ 2 * p ^ 2 * q ^ 2 by ring,
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow hp,
        Nat.Prime.factorization_pow hq]
  have h2 : (4 * p ^ 2 * q ^ 2).factorization 2 = 2 := by
    rw [hfac]; simp [hp2, hq2]
  have hpv : (4 * p ^ 2 * q ^ 2).factorization p = 2 := by
    rw [hfac]; simp [hp2.symm, hpq.symm]
  have hqv : (4 * p ^ 2 * q ^ 2).factorization q = 2 := by
    rw [hfac]; simp [hq2.symm, hpq]
  exact ⟨x.factorization 2, x.factorization p, x.factorization q,
    by linarith [hle 2], by linarith [hle p], by linarith [hle q], hprod⟩

/-- 若 x 整除 4 * p^2 * q^2 * r^2（p, q, r 为两两不同奇素数），则 x = 2^u * p^z * q^w * r^d 且指数均 ≤ 2。 -/
lemma factor_dvd_four_p2_q2_r2 {p q r x : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hdvd : x ∣ 4 * p ^ 2 * q ^ 2 * r ^ 2) :
    ∃ u z w d, u ≤ 2 ∧ z ≤ 2 ∧ w ≤ 2 ∧ d ≤ 2 ∧ x = 2 ^ u * p ^ z * q ^ w * r ^ d := by
  have hp0 : 0 < p := hp.pos
  have hq0 : 0 < q := hq.pos
  have hr0 : 0 < r := hr.pos
  have hne : 4 * p ^ 2 * q ^ 2 * r ^ 2 ≠ 0 := by positivity
  have hx0 : x ≠ 0 := ne_zero_of_dvd_ne_zero hne hdvd
  have hsub : x.primeFactors ⊆ {2, p, q, r} := by
    intro s hs
    have hsp : s.Prime := Nat.prime_of_mem_primeFactors hs
    have hsd : s ∣ 4 * p ^ 2 * q ^ 2 * r ^ 2 := dvd_trans (Nat.dvd_of_mem_primeFactors hs) hdvd
    rw [show 4 * p ^ 2 * q ^ 2 * r ^ 2 = ((2 ^ 2 * p ^ 2) * q ^ 2) * r ^ 2 by ring] at hsd
    rcases hsp.dvd_mul.mp hsd with h123 | h4
    · rcases hsp.dvd_mul.mp h123 with h12 | h3
      · rcases hsp.dvd_mul.mp h12 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hsp Nat.prime_two).mp (hsp.dvd_of_dvd_pow h1)
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hsp hp).mp (hsp.dvd_of_dvd_pow h2)
          simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hsp hq).mp (hsp.dvd_of_dvd_pow h3)
        simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hsp hr).mp (hsp.dvd_of_dvd_pow h4)
      simp [this]
  have hprod : x = ∏ s ∈ ({2, p, q, r} : Finset ℕ), s ^ x.factorization s := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hx0]
    rw [Finsupp.prod]
    apply Finset.prod_subset hsub
    intro s _ hs
    have : x.factorization s = 0 := by
      by_contra h0
      exact hs (Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr h0)
    simp [this]
  have h2mem : (2 : ℕ) ∉ ({p, q, r} : Finset ℕ) := by simp [hp2.symm, hq2.symm, hr2.symm]
  have hpmem : p ∉ ({q, r} : Finset ℕ) := by simp [hpq, hpr]
  rw [Finset.prod_insert h2mem, Finset.prod_insert hpmem, Finset.prod_pair hqr] at hprod
  rw [← mul_assoc, ← mul_assoc] at hprod
  have hle := Nat.factorization_le_iff_dvd hx0 hne |>.mpr hdvd
  have hfac : (4 * p ^ 2 * q ^ 2 * r ^ 2).factorization =
      Finsupp.single 2 2 + Finsupp.single p 2 + Finsupp.single q 2 + Finsupp.single r 2 := by
    rw [show 4 * p ^ 2 * q ^ 2 * r ^ 2 = 2 ^ 2 * p ^ 2 * q ^ 2 * r ^ 2 by ring,
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow hp,
        Nat.Prime.factorization_pow hq,
        Nat.Prime.factorization_pow hr]
  have h2 : (4 * p ^ 2 * q ^ 2 * r ^ 2).factorization 2 = 2 := by
    rw [hfac]; simp [hp2, hq2, hr2]
  have hpv : (4 * p ^ 2 * q ^ 2 * r ^ 2).factorization p = 2 := by
    rw [hfac]; simp [hp2.symm, hpq.symm, hpr.symm]
  have hqv : (4 * p ^ 2 * q ^ 2 * r ^ 2).factorization q = 2 := by
    rw [hfac]; simp [hq2.symm, hpq, hqr.symm]
  have hrv : (4 * p ^ 2 * q ^ 2 * r ^ 2).factorization r = 2 := by
    rw [hfac]; simp [hr2.symm, hpr, hqr]
  exact ⟨x.factorization 2, x.factorization p, x.factorization q, x.factorization r,
    by linarith [hle 2], by linarith [hle p], by linarith [hle q], by linarith [hle r], hprod⟩

/-- 素因子分解下 sigma 1 n 的展开。 -/
lemma sigma_one_eq_prod_primeFactors {n : ℕ} (hn : 0 < n) :
    sigma 1 n = ∏ q ∈ n.primeFactors, sigma 1 (q ^ n.factorization q) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
  rw [Finsupp.prod]
  have hcop : Set.Pairwise (n.primeFactors : Set ℕ)
      (fun a b => Nat.Coprime (a ^ n.factorization a) (b ^ n.factorization b)) := by
    intro a ha b hb hab
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).mpr hab).pow _ _
  have hsupp : n.factorization.support = n.primeFactors := Nat.support_factorization n
  rw [hsupp]
  exact isMultiplicative_sigma.map_prod (fun q => q ^ n.factorization q) n.primeFactors hcop

/-- 通用区间布尔检验辅助函数。 -/
def allRangeAux (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | cur, rem + 1 => f cur && allRangeAux f (cur + 1) rem

lemma allRangeAux_spec (f : ℕ → Bool) :
    ∀ cur rem x, allRangeAux f cur rem = true → cur ≤ x → x < cur + rem → f x = true
  | _, 0, _, _, h1, h2 => by omega
  | cur, rem + 1, x, h, h1, h2 => by
    simp only [allRangeAux, Bool.and_eq_true] at h
    by_cases hx : x = cur
    · subst hx; exact h.1
    · exact allRangeAux_spec f (cur + 1) rem x h.2 (by omega) (by omega)

/-- 简单二分求整数上根：返回满足 x^k ≥ n 的较小自然数（仅用作提示值，正确性由调用处显式断言）。 -/
def ceilRootAux (n k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if n ≤ mid ^ k then ceilRootAux n k fuel lo mid
      else ceilRootAux n k fuel (mid + 1) hi
    else hi

def findUpHi (n k : ℕ) : ℕ → ℕ → ℕ
  | 0, hi => hi
  | fuel + 1, hi => if n ≤ hi ^ k then hi else findUpHi n k fuel (2 * hi)

def ceilRoot (n k : ℕ) : ℕ :=
  if k = 0 then 1
  else
    let hi := findUpHi n k 64 1
    ceilRootAux n k 64 0 hi

/-- 简单二分求整数下根：返回满足 x^k ≤ n 的较大自然数（仅用作提示值，正确性由调用处显式断言）。 -/
def floorRootAux (n k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if mid ^ k ≤ n then floorRootAux n k fuel mid hi
      else floorRootAux n k fuel lo mid
    else lo

def floorRoot (n k : ℕ) : ℕ :=
  if k = 0 then 0
  else
    let hi := findUpHi (n + 1) k 64 1
    floorRootAux n k 64 0 hi

/-! ### |S| = 1 且 p ≥ 5 的有限检验 -/

def checkCase1 : Bool :=
  allRangeAux (fun u =>
    let v := 2 - u
    allRangeAux (fun w =>
      allRangeAux (fun z =>
        allRangeAux (fun q =>
          allRangeAux (fun b =>
            if q % 2 == 1 && b % 2 == v then
              let p1 := 2 ^ u * q ^ w
              let p := p1 - 1
              let rem := p ^ (2 - z) * q ^ (2 - w)
              !(p ≥ 5 && p != q && sigmaPP q b == 2 ^ v * p ^ z && rem ≥ 7)
            else true
          ) 1 6
        ) 3 13
      ) 1 2
    ) 1 2
  ) 1 2

lemma checkCase1_ok : checkCase1 = true := by decide +kernel

lemma case_card_one {a p q b : ℕ}
    (ha : 2 ≤ a) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (hb : 1 ≤ b)
    (heq : 4 * p ^ 2 * q ^ 2 = (2 ^ (a + 1) - 1) * (p + 1) * sigmaPP q b) : False := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact (hp2 rfl).elim
    · exact h
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · exact (hq2 rfl).elim
    · exact h
  have hM7 : 7 ≤ 2 ^ (a + 1) - 1 := by
    have : 2 ^ 3 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hModd : (2 ^ (a + 1) - 1) % 2 = 1 := by
    have h2ge : 2 ≤ 2 ^ (a + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h2even : 2 ∣ 2 ^ (a + 1) := dvd_pow_self 2 (by omega)
    omega
  -- 分解 p + 1
  have hp1_dvd : p + 1 ∣ 4 * p ^ 2 * q ^ 2 := ⟨(2 ^ (a + 1) - 1) * sigmaPP q b, by linarith⟩
  rcases factor_dvd_four_p2_q2 hp hq hp2 hq2 hpq hp1_dvd with ⟨u, zp, w, hu2, _, hw2, hp1_eq⟩
  have hzp0 : zp = 0 := by
    by_contra h0
    have hpd : p ∣ p + 1 := by
      rw [hp1_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p h0) _) _
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp hpd
    exact hp.not_dvd_one h1
  rw [hzp0, pow_zero, mul_one] at hp1_eq
  have hu1 : 1 ≤ u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    rw [hu0, pow_zero, one_mul] at hp1_eq
    have hqpow_odd : q ^ w % 2 = 1 := by rw [Nat.pow_mod, hq_odd]; simp
    omega
  -- 分解 sigmaPP q b
  have hsq_dvd : sigmaPP q b ∣ 4 * p ^ 2 * q ^ 2 := ⟨(2 ^ (a + 1) - 1) * (p + 1), by linarith⟩
  rcases factor_dvd_four_p2_q2 hp hq hp2 hq2 hpq hsq_dvd with ⟨v, z, wq, hv2, hz2, _, hsq_eq⟩
  have hwq0 : wq = 0 := by
    by_contra h0
    have hqd : q ∣ sigmaPP q b := by
      rw [hsq_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self q h0) _
    exact hq.not_dvd_one ((sigmaPP_coprime q b).gcd_eq_one ▸ Nat.dvd_gcd hqd (dvd_refl q))
  rw [hwq0, pow_zero, mul_one] at hsq_eq
  -- 由 2-adic 赋值推出 u + v = 2
  have heq' : 2 ^ 2 * p ^ 2 * q ^ 2 = (2 ^ (a + 1) - 1) * 2 ^ (u + v) * p ^ z * q ^ w := by
    calc 2 ^ 2 * p ^ 2 * q ^ 2 = 4 * p ^ 2 * q ^ 2 := by ring
      _ = (2 ^ (a + 1) - 1) * (p + 1) * sigmaPP q b := heq
      _ = (2 ^ (a + 1) - 1) * (2 ^ u * q ^ w) * (2 ^ v * p ^ z) := by rw [hp1_eq, hsq_eq]
      _ = (2 ^ (a + 1) - 1) * (2 ^ u * 2 ^ v) * p ^ z * q ^ w := by ring
      _ = (2 ^ (a + 1) - 1) * 2 ^ (u + v) * p ^ z * q ^ w := by rw [← pow_add]
  have huv : u + v = 2 := by
    have hf := congrArg (fun t => t.factorization 2) heq'
    have hne1 : 2 ^ (a + 1) - 1 ≠ 0 := by omega
    have hM2 : (2 ^ (a + 1) - 1).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      omega
    have hp_f2 : p.factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
    have hq_f2 : q.factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h; exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
    have hp0 : 0 < p := hp.pos
    have hq0 : 0 < q := hq.pos
    rw [Nat.factorization_mul (by positivity : (2 : ℕ) ^ 2 * p ^ 2 ≠ 0) (by positivity),
      Nat.factorization_mul (by positivity : (2 : ℕ) ^ 2 ≠ 0) (by positivity),
      Nat.factorization_mul (by positivity : (2 ^ (a + 1) - 1) * 2 ^ (u + v) * p ^ z ≠ 0) (by positivity),
      Nat.factorization_mul (by positivity : (2 ^ (a + 1) - 1) * 2 ^ (u + v) ≠ 0) (by positivity),
      Nat.factorization_mul hne1 (by positivity)] at hf
    simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two, hM2, hp_f2, hq_f2] at hf
    omega
  -- 消去 4 得到剩余式
  have hrem_eq : p ^ (2 - z) * q ^ (2 - w) = 2 ^ (a + 1) - 1 := by
    have hmul : (p ^ (2 - z) * q ^ (2 - w)) * (2 ^ 2 * p ^ z * q ^ w) =
        (2 ^ (a + 1) - 1) * (2 ^ 2 * p ^ z * q ^ w) := by
      have h1 : p ^ (2 - z) * p ^ z = p ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hz2]
      have h2 : q ^ (2 - w) * q ^ w = q ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hw2]
      calc (p ^ (2 - z) * q ^ (2 - w)) * (2 ^ 2 * p ^ z * q ^ w)
          = 2 ^ 2 * (p ^ (2 - z) * p ^ z) * (q ^ (2 - w) * q ^ w) := by ring
        _ = 2 ^ 2 * p ^ 2 * q ^ 2 := by rw [h1, h2]
        _ = (2 ^ (a + 1) - 1) * 2 ^ (u + v) * p ^ z * q ^ w := heq'
        _ = (2 ^ (a + 1) - 1) * (2 ^ 2 * p ^ z * q ^ w) := by rw [huv]; ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
  -- 奇偶性 b % 2 = v
  have hbv : b % 2 = v := by
    have hmod := sigmaPP_mod_two hq_odd b
    rw [hsq_eq] at hmod
    have hpz_odd : p ^ z % 2 = 1 := by rw [Nat.pow_mod, hp_odd]; simp
    have hv1 : v = 0 ∨ v = 1 := by omega
    rcases hv1 with rfl | rfl
    · simp only [pow_zero, one_mul] at hmod; omega
    · simp only [pow_one] at hmod; omega
  -- 排除 p = 3
  by_cases hp3eq : p = 3
  · subst hp3eq
    have hw0 : w = 0 := by
      by_contra h
      have hqw : 3 ≤ q ^ w := le_trans hq3 (le_self_pow₀ (by omega) h)
      have h2u : 2 ≤ 2 ^ u := le_trans (by omega) (Nat.pow_le_pow_right (by omega) hu1)
      nlinarith
    rw [hw0, pow_zero, mul_one] at hp1_eq
    have hu2eq : u = 2 := by
      have : u = 1 ∨ u = 2 := by omega
      rcases this with rfl | rfl <;> omega
    have hv0 : v = 0 := by omega
    have hb2 : 2 ≤ b := by omega
    have hsq_ge : 3 ^ 2 < sigmaPP q b := by
      have hq5 : 5 ≤ q := by omega
      calc 3 ^ 2 < q ^ 2 := by nlinarith
        _ ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb2
        _ < sigmaPP q b := sigmaPP_gt_pow (by omega) hb
    rw [hsq_eq, hv0, pow_zero, one_mul] at hsq_ge
    have : 3 ^ z ≤ 3 ^ 2 := Nat.pow_le_pow_right (by omega) hz2
    omega
  -- 现 p ≥ 5
  have hp5 : 5 ≤ p := by omega
  have hw1 : 1 ≤ w := by
    by_contra h
    have hw0 : w = 0 := by omega
    rw [hw0, pow_zero, mul_one] at hp1_eq
    have : 2 ^ u ≤ 4 := by
      have : 2 ^ u ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hu2
      omega
    omega
  have hz1 : 1 ≤ z := by
    by_contra h
    have hz0 : z = 0 := by omega
    rw [hz0, pow_zero, mul_one] at hsq_eq
    have hlt : q ^ b < 2 ^ v := hsq_eq ▸ sigmaPP_gt_pow (by omega) hb
    have h2v : 2 ^ v ≤ 2 := by
      have : v ≤ 1 := by omega
      have : 2 ^ v ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) this
      omega
    have hqb : 3 ≤ q ^ b := le_trans hq3 (le_self_pow₀ (by omega) (by omega))
    omega
  -- 证明 b > z * w
  have hA1 : z * w + 1 ≤ b := by
    have h2sig := two_mul_sigmaPP_lt hq3 b
    rw [hsq_eq] at h2sig
    have h6p : 5 * (2 ^ u * q ^ w) ≤ 6 * p := by omega
    have h6pz : (5 * 2 ^ u) ^ z * q ^ (z * w) ≤ 6 ^ z * p ^ z := by
      calc (5 * 2 ^ u) ^ z * q ^ (z * w)
          = (5 * 2 ^ u * q ^ w) ^ z := by rw [mul_pow (5 * 2 ^ u), ← pow_mul q, mul_comm w z]
        _ ≤ (6 * p) ^ z := Nat.pow_le_pow_left (by linarith) z
        _ = 6 ^ z * p ^ z := mul_pow 6 p z
    have hpow_lt : q ^ (z * w) < q ^ b := by
      have hcoeff : 3 * 6 ^ z < 2 * 2 ^ v * (5 * 2 ^ u) ^ z := by
        have h2u : 2 ≤ 2 ^ u := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hu1
        have h2v : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by omega)
        have hz12 : z = 1 ∨ z = 2 := by omega
        rcases hz12 with rfl | rfl
        · nlinarith only [h2u, h2v]
        · nlinarith only [h2u, h2v]
      have hmul : 3 * 6 ^ z * q ^ (z * w) < 3 * 6 ^ z * q ^ b := by
        calc 3 * 6 ^ z * q ^ (z * w)
            < 2 * 2 ^ v * (5 * 2 ^ u) ^ z * q ^ (z * w) := by
              exact Nat.mul_lt_mul_of_pos_right hcoeff (by positivity)
          _ = 2 * 2 ^ v * ((5 * 2 ^ u) ^ z * q ^ (z * w)) := by ring
          _ ≤ 2 * 2 ^ v * (6 ^ z * p ^ z) := Nat.mul_le_mul_left _ h6pz
          _ = 6 ^ z * (2 * (2 ^ v * p ^ z)) := by ring
          _ < 6 ^ z * (3 * q ^ b) := Nat.mul_lt_mul_of_pos_left h2sig (by positivity)
          _ = 3 * 6 ^ z * q ^ b := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < q)).mp hpow_lt
    omega
  -- 证明 q^(b - z*w) < 2^(v + u*z) ≤ 16，故 q < 16 且 b ≤ 6
  have hqA_lt : q ^ (b - z * w) < 2 ^ (v + u * z) := by
    have hgt := sigmaPP_gt_pow (by omega : 2 ≤ q) hb
    rw [hsq_eq] at hgt
    have hp_lt : p < 2 ^ u * q ^ w := by omega
    have hpz_lt : p ^ z < (2 ^ u) ^ z * q ^ (z * w) := by
      calc p ^ z < (2 ^ u * q ^ w) ^ z := Nat.pow_lt_pow_left hp_lt (by omega)
        _ = (2 ^ u) ^ z * q ^ (z * w) := by rw [mul_pow, ← pow_mul q, mul_comm w z]
    have hmul : q ^ (b - z * w) * q ^ (z * w) < 2 ^ (v + u * z) * q ^ (z * w) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc q ^ b < 2 ^ v * p ^ z := hgt
        _ < 2 ^ v * ((2 ^ u) ^ z * q ^ (z * w)) := Nat.mul_lt_mul_of_pos_left hpz_lt (by positivity)
        _ = 2 ^ (v + u * z) * q ^ (z * w) := by rw [pow_add, pow_mul]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hvuz : v + u * z ≤ 4 := by nlinarith only [huv, hu2, hz2]
  have h2bound : 2 ^ (v + u * z) ≤ 16 := by
    calc 2 ^ (v + u * z) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hvuz
      _ = 16 := by norm_num
  have hq16 : q < 16 := by
    have hq1 : q ≤ q ^ (b - z * w) := le_self_pow₀ (by omega) (by omega)
    omega
  have hb6 : b ≤ 6 := by
    have hA2 : b - z * w ≤ 2 := by
      by_contra h
      have h3 : 3 ^ 3 ≤ q ^ (b - z * w) := by
        calc 3 ^ 3 ≤ 3 ^ (b - z * w) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ q ^ (b - z * w) := Nat.pow_le_pow_left hq3 _
      omega
    have hzw4 : z * w ≤ 4 := by nlinarith only [hz2, hw2]
    omega
  -- 调用 decide +kernel 结论推出矛盾
  have hok := checkCase1_ok
  unfold checkCase1 at hok
  have h1 := allRangeAux_spec _ 1 2 u hok (by omega) (by omega)
  have h2 := allRangeAux_spec _ 1 2 w h1 (by omega) (by omega)
  have h3 := allRangeAux_spec _ 1 2 z h2 (by omega) (by omega)
  have h4 := allRangeAux_spec _ 3 13 q h3 (by omega) (by omega)
  have h5 := allRangeAux_spec _ 1 6 b h4 (by omega) (by omega)
  have hv_eq : 2 - u = v := by omega
  have hp_eq : 2 ^ u * q ^ w - 1 = p := by omega
  simp only [hv_eq, hp_eq, hq_odd, hbv, hsq_eq, hrem_eq, beq_self_eq_true, Bool.and_true,
    ite_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    bne_eq_false_iff_eq, not_le] at h5
  rcases h5 with (h5 | h5) | h5
  · omega
  · exact hpq h5
  · omega

/-! ### |S| = 2 且 p ≥ 5 的自然数证书检验器 -/

/-- 检查单个 (u, v, l, w, t, d, e, z, s, A, C) 元组在所有 q, r ≥ 3 奇素数下均无解。 -/
def checkTuple (u v l w t d e z s A C : ℕ) : Bool :=
  let b := A + z * w
  let c := C + s * d
  if b % 2 != v || c % 2 != l then true
  else if (u == 1 && v == 0 && l == 1 && w == 0 && t == 2 && d == 1 && e == 1 &&
           z == 0 && s == 0 && A == 2 && C == 1) ||
          (u == 1 && v == 1 && l == 0 && w == 1 && t == 1 && d == 0 && e == 2 &&
           z == 0 && s == 0 && A == 1 && C == 2) then true
  else
    let B := z * d + e
    let D := s * w + t
    let K1 := v + u * z
    let K2 := l + u * s
    let N1 := 2 * 2 ^ v * (5 * 2 ^ u) ^ z
    let M1 := 3 * 6 ^ z
    let N2 := 2 * 2 ^ l * (5 * 2 ^ u) ^ s
    let M2 := 3 * 6 ^ s
    if A * C < B * D then
      let delta := B * D - A * C
      (M1 ^ C * M2 ^ B ≤ N1 ^ C * N2 ^ B * 3 ^ delta) ||
      (M2 ^ A * M1 ^ D ≤ N2 ^ A * N1 ^ D * 3 ^ delta)
    else if A * C == B * D then
      (M1 ^ C * M2 ^ B ≤ N1 ^ C * N2 ^ B) ||
      (M2 ^ A * M1 ^ D ≤ N2 ^ A * N1 ^ D)
    else
      let delta := A * C - B * D
      let rhsQ := 2 ^ (C * K1 + B * K2)
      let rhsR := 2 ^ (A * K2 + D * K1)
      if rhsQ ≤ 3 ^ delta || rhsR ≤ 3 ^ delta then true
      else
        let qB := ceilRoot rhsQ delta
        let rB := ceilRoot rhsR delta
        (rhsQ ≤ qB ^ delta) && (rhsR ≤ rB ^ delta) &&
        if qB ≤ rB then
          allRangeAux (fun q =>
            if q % 2 == 0 then true
            else
              let rHi := min rB (ceilRoot (2 ^ K2 * q ^ D) C)
              let rLo := floorRoot (N2 * q ^ D / M2) C
              (2 ^ K2 * q ^ D ≤ rHi ^ C || rHi == rB) &&
              (M2 * rLo ^ C ≤ N2 * q ^ D) &&
              let start := max 3 (rLo + 1)
              allRangeAux (fun r =>
                if r % 2 == 0 || r == q then true
                else
                  let p1 := 2 ^ u * q ^ w * r ^ d
                  let p := p1 - 1
                  !(p ≥ 5 && p != q && p != r &&
                    sigmaPP q b == 2 ^ v * p ^ z * r ^ e &&
                    sigmaPP r c == 2 ^ l * p ^ s * q ^ t)
              ) start (rHi - start)
          ) 3 (qB - 3)
        else
          allRangeAux (fun r =>
            if r % 2 == 0 then true
            else
              let qHi := min qB (ceilRoot (2 ^ K1 * r ^ B) A)
              let qLo := floorRoot (N1 * r ^ B / M1) A
              (2 ^ K1 * r ^ B ≤ qHi ^ A || qHi == qB) &&
              (M1 * qLo ^ A ≤ N1 * r ^ B) &&
              let start := max 3 (qLo + 1)
              allRangeAux (fun q =>
                if q % 2 == 0 || q == r then true
                else
                  let p1 := 2 ^ u * q ^ w * r ^ d
                  let p := p1 - 1
                  !(p ≥ 5 && p != q && p != r &&
                    sigmaPP q b == 2 ^ v * p ^ z * r ^ e &&
                    sigmaPP r c == 2 ^ l * p ^ s * q ^ t)
              ) start (qHi - start)
          ) 3 (rB - 3)

/-- 遍历全部满足约束的指数元组并验证 checkTuple 为 true。 -/
def checkAllTuples : Bool :=
  allRangeAux (fun u =>
    allRangeAux (fun v =>
      let l := 2 - u - v
      allRangeAux (fun w =>
        allRangeAux (fun t =>
          allRangeAux (fun d =>
            allRangeAux (fun e =>
              allRangeAux (fun z =>
                allRangeAux (fun s =>
                  if (z + s == 2 && w + t == 2 && d + e == 2) ||
                     (w == 0 && d == 0) ||
                     (z == 0 && e == 0) ||
                     (s == 0 && t == 0) then true
                  else
                    allRangeAux (fun A =>
                      allRangeAux (fun C =>
                        checkTuple u v l w t d e z s A C
                      ) 1 15
                    ) 1 15
                ) 0 (3 - z)
              ) 0 3
            ) 0 (3 - d)
          ) 0 3
        ) 0 (3 - w)
      ) 0 3
    ) 0 (3 - u)
  ) 1 2

set_option maxRecDepth 200000 in
lemma checkAllTuples_ok : checkAllTuples = true := by decide +kernel

lemma checkAllTuples_spec {u v l w t d e z s A C : ℕ}
    (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (huvl : u + v + l = 2)
    (hw2 : w ≤ 2) (hwt : w + t ≤ 2) (hd2 : d ≤ 2) (hde : d + e ≤ 2)
    (hz2 : z ≤ 2) (hzs : z + s ≤ 2)
    (hnot_all2 : ¬(z + s = 2 ∧ w + t = 2 ∧ d + e = 2))
    (hwd : ¬(w = 0 ∧ d = 0)) (hze : ¬(z = 0 ∧ e = 0)) (hst : ¬(s = 0 ∧ t = 0))
    (hA1 : 1 ≤ A) (hA15 : A ≤ 15) (hC1 : 1 ≤ C) (hC15 : C ≤ 15) :
    checkTuple u v l w t d e z s A C = true := by
  have hall := checkAllTuples_ok
  unfold checkAllTuples at hall
  have h1 := allRangeAux_spec _ 1 2 u hall (by omega) (by omega)
  have h2 := allRangeAux_spec _ 0 (3 - u) v h1 (by omega) (by omega)
  have h3 := allRangeAux_spec _ 0 3 w h2 (by omega) (by omega)
  have h4 := allRangeAux_spec _ 0 (3 - w) t h3 (by omega) (by omega)
  have h5 := allRangeAux_spec _ 0 3 d h4 (by omega) (by omega)
  have h6 := allRangeAux_spec _ 0 (3 - d) e h5 (by omega) (by omega)
  have h7 := allRangeAux_spec _ 0 3 z h6 (by omega) (by omega)
  have h8 := allRangeAux_spec _ 0 (3 - z) s h7 (by omega) (by omega)
  have hcond_f : ((z + s == 2 && w + t == 2 && d + e == 2) ||
      (w == 0 && d == 0) || (z == 0 && e == 0) || (s == 0 && t == 0)) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · by_contra h; push Not at h; exact hnot_all2 ⟨h.1.1, h.1.2, h.2⟩
    · by_contra h; push Not at h; exact hwd h
    · by_contra h; push Not at h; exact hze h
    · by_contra h; push Not at h; exact hst h
  rw [hcond_f] at h8
  simp only [Bool.false_eq_true, ite_false] at h8
  have h9 := allRangeAux_spec _ 1 15 A h8 (by omega) (by omega)
  have h10 := allRangeAux_spec _ 1 15 C h9 (by omega) (by omega)
  have hl_eq : 2 - u - v = l := by omega
  rwa [hl_eq] at h10

/-- 若 checkTuple 返回 true 且满足对应的纯自然数不等式与方程，则矛盾（排除两个 Δ=0 例外后）。 -/
lemma checkTuple_sound {u v l w t d e z s A C p q r : ℕ}
    (hcheck : checkTuple u v l w t d e z s A C = true)
    (hA1 : 1 ≤ A) (hC1 : 1 ≤ C)
    (hp5 : 5 ≤ p) (hq3 : 3 ≤ q) (hr3 : 3 ≤ r)
    (hq_odd : q % 2 = 1) (hr_odd : r % 2 = 1)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hparb : (A + z * w) % 2 = v) (hparc : (C + s * d) % 2 = l)
    (hnot1 : ¬(u = 1 ∧ v = 0 ∧ l = 1 ∧ w = 0 ∧ t = 2 ∧ d = 1 ∧ e = 1 ∧
               z = 0 ∧ s = 0 ∧ A = 2 ∧ C = 1))
    (hnot2 : ¬(u = 1 ∧ v = 1 ∧ l = 0 ∧ w = 1 ∧ t = 1 ∧ d = 0 ∧ e = 2 ∧
               z = 0 ∧ s = 0 ∧ A = 1 ∧ C = 2))
    (hp1 : p + 1 = 2 ^ u * q ^ w * r ^ d)
    (hsq : sigmaPP q (A + z * w) = 2 ^ v * p ^ z * r ^ e)
    (hsr : sigmaPP r (C + s * d) = 2 ^ l * p ^ s * q ^ t)
    (huq : q ^ A < 2 ^ (v + u * z) * r ^ (z * d + e))
    (hur : r ^ C < 2 ^ (l + u * s) * q ^ (s * w + t))
    (hlq : 2 * 2 ^ v * (5 * 2 ^ u) ^ z * r ^ (z * d + e) < 3 * 6 ^ z * q ^ A)
    (hlr : 2 * 2 ^ l * (5 * 2 ^ u) ^ s * q ^ (s * w + t) < 3 * 6 ^ s * r ^ C) : False := by
  set B := z * d + e
  set D := s * w + t
  set K1 := v + u * z
  set K2 := l + u * s
  set N1 := 2 * 2 ^ v * (5 * 2 ^ u) ^ z
  set M1 := 3 * 6 ^ z
  set N2 := 2 * 2 ^ l * (5 * 2 ^ u) ^ s
  set M2 := 3 * 6 ^ s
  -- 消元得到仅含 q 或仅含 r 的上下界
  have hq_up : q ^ (A * C) < 2 ^ (C * K1 + B * K2) * q ^ (B * D) := by
    have h1 : (q ^ A) ^ C < (2 ^ K1 * r ^ B) ^ C := Nat.pow_lt_pow_left huq (by omega)
    rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at h1
    have h2 : (r ^ C) ^ B ≤ (2 ^ K2 * q ^ D) ^ B := Nat.pow_le_pow_left (le_of_lt hur) B
    rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at h2
    have hmul : q ^ (A * C) * r ^ (B * C) < (2 ^ (C * K1 + B * K2) * q ^ (B * D)) * r ^ (B * C) := by
      calc q ^ (A * C) * r ^ (B * C)
          < (2 ^ (K1 * C) * r ^ (B * C)) * r ^ (B * C) := by
            exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        _ = 2 ^ (K1 * C) * r ^ (C * B) * r ^ (B * C) := by rw [mul_comm B C]
        _ ≤ 2 ^ (K1 * C) * (2 ^ (K2 * B) * q ^ (D * B)) * r ^ (B * C) := by
            have := Nat.mul_le_mul_left (2 ^ (K1 * C)) h2
            exact Nat.mul_le_mul_right _ this
        _ = (2 ^ (C * K1 + B * K2) * q ^ (B * D)) * r ^ (B * C) := by
            rw [pow_add, mul_comm C K1, mul_comm B K2, mul_comm D B]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hr_up : r ^ (A * C) < 2 ^ (A * K2 + D * K1) * r ^ (B * D) := by
    have h1 : (r ^ C) ^ A < (2 ^ K2 * q ^ D) ^ A := Nat.pow_lt_pow_left hur (by omega)
    rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at h1
    have h2 : (q ^ A) ^ D ≤ (2 ^ K1 * r ^ B) ^ D := Nat.pow_le_pow_left (le_of_lt huq) D
    rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at h2
    have hmul : r ^ (A * C) * q ^ (A * D) < (2 ^ (A * K2 + D * K1) * r ^ (B * D)) * q ^ (A * D) := by
      calc r ^ (A * C) * q ^ (A * D)
          = r ^ (C * A) * q ^ (A * D) := by rw [mul_comm A C]
        _ < (2 ^ (K2 * A) * q ^ (D * A)) * q ^ (A * D) := by
            exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        _ = 2 ^ (K2 * A) * q ^ (A * D) * q ^ (A * D) := by rw [mul_comm D A]
        _ ≤ 2 ^ (K2 * A) * (2 ^ (K1 * D) * r ^ (B * D)) * q ^ (A * D) := by
            have := Nat.mul_le_mul_left (2 ^ (K2 * A)) h2
            exact Nat.mul_le_mul_right _ this
        _ = (2 ^ (A * K2 + D * K1) * r ^ (B * D)) * q ^ (A * D) := by
            rw [pow_add, mul_comm A K2, mul_comm D K1]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hq_lo : N1 ^ C * N2 ^ B * q ^ (B * D) < M1 ^ C * M2 ^ B * q ^ (A * C) := by
    have h1 : N1 ^ C * r ^ (B * C) < M1 ^ C * q ^ (A * C) := by
      have h := Nat.pow_lt_pow_left hlq (by omega : C ≠ 0)
      rw [mul_pow N1, mul_pow M1, ← pow_mul r, ← pow_mul q] at h
      exact h
    have h2 : N2 ^ B * q ^ (D * B) ≤ M2 ^ B * r ^ (C * B) := by
      have h := Nat.pow_le_pow_left (le_of_lt hlr) B
      rw [mul_pow N2, mul_pow M2, ← pow_mul q, ← pow_mul r] at h
      exact h
    have hmul : (N1 ^ C * N2 ^ B * q ^ (B * D)) * r ^ (B * C) <
        (M1 ^ C * M2 ^ B * q ^ (A * C)) * r ^ (B * C) := by
      calc (N1 ^ C * N2 ^ B * q ^ (B * D)) * r ^ (B * C)
          = N1 ^ C * r ^ (B * C) * (N2 ^ B * q ^ (D * B)) := by rw [mul_comm B D]; ring
        _ ≤ N1 ^ C * r ^ (B * C) * (M2 ^ B * r ^ (C * B)) := Nat.mul_le_mul_left _ h2
        _ = (N1 ^ C * r ^ (B * C)) * (M2 ^ B * r ^ (B * C)) := by rw [mul_comm C B]
        _ < (M1 ^ C * q ^ (A * C)) * (M2 ^ B * r ^ (B * C)) :=
            Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        _ = (M1 ^ C * M2 ^ B * q ^ (A * C)) * r ^ (B * C) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hr_lo : N2 ^ A * N1 ^ D * r ^ (B * D) < M2 ^ A * M1 ^ D * r ^ (A * C) := by
    have h1 : N2 ^ A * q ^ (D * A) < M2 ^ A * r ^ (C * A) := by
      have h := Nat.pow_lt_pow_left hlr (by omega : A ≠ 0)
      rw [mul_pow N2, mul_pow M2, ← pow_mul q, ← pow_mul r] at h
      exact h
    have h2 : N1 ^ D * r ^ (B * D) ≤ M1 ^ D * q ^ (A * D) := by
      have h := Nat.pow_le_pow_left (le_of_lt hlq) D
      rw [mul_pow N1, mul_pow M1, ← pow_mul r, ← pow_mul q] at h
      exact h
    have hmul : (N2 ^ A * N1 ^ D * r ^ (B * D)) * q ^ (A * D) <
        (M2 ^ A * M1 ^ D * r ^ (A * C)) * q ^ (A * D) := by
      calc (N2 ^ A * N1 ^ D * r ^ (B * D)) * q ^ (A * D)
          = N2 ^ A * q ^ (D * A) * (N1 ^ D * r ^ (B * D)) := by rw [mul_comm A D]; ring
        _ ≤ N2 ^ A * q ^ (D * A) * (M1 ^ D * q ^ (A * D)) := Nat.mul_le_mul_left _ h2
        _ < (M2 ^ A * r ^ (C * A)) * (M1 ^ D * q ^ (A * D)) :=
            Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        _ = (M2 ^ A * M1 ^ D * r ^ (A * C)) * q ^ (A * D) := by rw [mul_comm C A]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- 展开 checkTuple
  unfold checkTuple at hcheck
  have hpar_f : ((A + z * w) % 2 != v || (C + s * d) % 2 != l) = false := by
    simp [hparb, hparc]
  have hex_f : ((u == 1 && v == 0 && l == 1 && w == 0 && t == 2 && d == 1 && e == 1 &&
      z == 0 && s == 0 && A == 2 && C == 1) ||
      (u == 1 && v == 1 && l == 0 && w == 1 && t == 1 && d == 0 && e == 2 &&
      z == 0 && s == 0 && A == 1 && C == 2)) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    constructor
    · by_contra h; push Not at h
      exact hnot1 ⟨h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2,
        h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2,
        h.1.1.2, h.1.2, h.2⟩
    · by_contra h; push Not at h
      exact hnot2 ⟨h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2,
        h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2,
        h.1.1.2, h.1.2, h.2⟩
  dsimp only at hcheck
  rw [hpar_f, hex_f] at hcheck
  simp only [Bool.false_eq_true, ite_false] at hcheck
  change (if A * C < B * D then
      (M1 ^ C * M2 ^ B ≤ N1 ^ C * N2 ^ B * 3 ^ (B * D - A * C)) ||
      (M2 ^ A * M1 ^ D ≤ N2 ^ A * N1 ^ D * 3 ^ (B * D - A * C))
    else if (A * C == B * D) = true then
      (M1 ^ C * M2 ^ B ≤ N1 ^ C * N2 ^ B) ||
      (M2 ^ A * M1 ^ D ≤ N2 ^ A * N1 ^ D)
    else _) = true at hcheck
  by_cases hlt : A * C < B * D
  · rw [if_pos hlt] at hcheck
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hcheck
    have hsplit : B * D = A * C + (B * D - A * C) := by omega
    rcases hcheck with h1 | h2
    · have hq3p : 3 ^ (B * D - A * C) ≤ q ^ (B * D - A * C) := Nat.pow_le_pow_left hq3 _
      have hcontra : M1 ^ C * M2 ^ B * q ^ (A * C) ≤ N1 ^ C * N2 ^ B * q ^ (B * D) := by
        calc M1 ^ C * M2 ^ B * q ^ (A * C)
            ≤ (N1 ^ C * N2 ^ B * 3 ^ (B * D - A * C)) * q ^ (A * C) :=
              Nat.mul_le_mul_right _ h1
          _ ≤ (N1 ^ C * N2 ^ B * q ^ (B * D - A * C)) * q ^ (A * C) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq3p)
          _ = N1 ^ C * N2 ^ B * (q ^ (A * C) * q ^ (B * D - A * C)) := by ring
          _ = N1 ^ C * N2 ^ B * q ^ (B * D) := by rw [← pow_add, ← hsplit]
      omega
    · have hr3p : 3 ^ (B * D - A * C) ≤ r ^ (B * D - A * C) := Nat.pow_le_pow_left hr3 _
      have hcontra : M2 ^ A * M1 ^ D * r ^ (A * C) ≤ N2 ^ A * N1 ^ D * r ^ (B * D) := by
        calc M2 ^ A * M1 ^ D * r ^ (A * C)
            ≤ (N2 ^ A * N1 ^ D * 3 ^ (B * D - A * C)) * r ^ (A * C) :=
              Nat.mul_le_mul_right _ h2
          _ ≤ (N2 ^ A * N1 ^ D * r ^ (B * D - A * C)) * r ^ (A * C) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr3p)
          _ = N2 ^ A * N1 ^ D * (r ^ (A * C) * r ^ (B * D - A * C)) := by ring
          _ = N2 ^ A * N1 ^ D * r ^ (B * D) := by rw [← pow_add, ← hsplit]
      omega
  · rw [if_neg hlt] at hcheck
    by_cases heqAC : A * C = B * D
    · have hbeq : (A * C == B * D) = true := beq_iff_eq.mpr heqAC
      rw [if_pos hbeq] at hcheck
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcheck
      rw [heqAC] at hq_lo hr_lo
      rcases hcheck with h1 | h2
      · have := Nat.lt_of_mul_lt_mul_right hq_lo; omega
      · have := Nat.lt_of_mul_lt_mul_right hr_lo; omega
    · have hbeq : (A * C == B * D) = false := beq_false_of_ne heqAC
      rw [if_neg (by rw [hbeq]; decide)] at hcheck
      have hgt : B * D < A * C := by omega
      set delta := A * C - B * D
      have hsplit : A * C = delta + B * D := by omega
      have hq_del : q ^ delta < 2 ^ (C * K1 + B * K2) := by
        rw [hsplit, pow_add] at hq_up
        exact Nat.lt_of_mul_lt_mul_right hq_up
      have hr_del : r ^ delta < 2 ^ (A * K2 + D * K1) := by
        rw [hsplit, pow_add] at hr_up
        exact Nat.lt_of_mul_lt_mul_right hr_up
      set rhsQ := 2 ^ (C * K1 + B * K2)
      set rhsR := 2 ^ (A * K2 + D * K1)
      by_cases htriv : rhsQ ≤ 3 ^ delta ∨ rhsR ≤ 3 ^ delta
      · rcases htriv with h1 | h2
        · have : 3 ^ delta ≤ q ^ delta := Nat.pow_le_pow_left hq3 _
          omega
        · have : 3 ^ delta ≤ r ^ delta := Nat.pow_le_pow_left hr3 _
          omega
      · have htriv_f : (decide (rhsQ ≤ 3 ^ delta) || decide (rhsR ≤ 3 ^ delta)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact not_or.mp htriv
        rw [htriv_f] at hcheck
        simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hcheck
        rcases hcheck with ⟨⟨hqB_le, hrB_le⟩, hloop⟩
        set qB := ceilRoot rhsQ delta
        set rB := ceilRoot rhsR delta
        have hq_lt_B : q < qB := by
          by_contra h
          push Not at h
          exact Nat.not_le.mpr hq_del (le_trans hqB_le (Nat.pow_le_pow_left h delta))
        have hr_lt_B : r < rB := by
          by_contra h
          push Not at h
          exact Nat.not_le.mpr hr_del (le_trans hrB_le (Nat.pow_le_pow_left h delta))
        have hp_eq : 2 ^ u * q ^ w * r ^ d - 1 = p := by
          rw [← hp1]; exact Nat.add_sub_cancel p 1
        by_cases hqrB : qB ≤ rB
        · rw [if_pos hqrB] at hloop
          have hqstep := allRangeAux_spec _ 3 (qB - 3) q hloop hq3
            (by rw [Nat.add_sub_cancel' (le_trans hq3 (le_of_lt hq_lt_B))]; exact hq_lt_B)
          clear hloop
          have hqe : (q % 2 == 0) = false := beq_false_of_ne (by rw [hq_odd]; decide)
          rw [hqe] at hqstep
          simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq, beq_iff_eq] at hqstep
          rcases hqstep with ⟨⟨hrHi_ok, hrLo_ok⟩, hrloop⟩
          set rHi := min rB (ceilRoot (2 ^ K2 * q ^ D) C)
          set rLo := floorRoot (N2 * q ^ D / M2) C
          have hr_lt_Hi : r < rHi := by
            rcases hrHi_ok with h1 | h2
            · by_contra h; push Not at h
              exact Nat.not_le.mpr hur (le_trans h1 (Nat.pow_le_pow_left h C))
            · exact h2 ▸ hr_lt_B
          have hr_gt_Lo : rLo + 1 ≤ r := by
            by_contra h; push Not at h
            have hr_le : r ≤ rLo := Nat.le_of_lt_succ h
            exact Nat.not_le.mpr hlr
              (le_trans (Nat.mul_le_mul_left M2 (Nat.pow_le_pow_left hr_le C)) hrLo_ok)
          have hr_lo_le : max 3 (rLo + 1) ≤ r := max_le_iff.mpr ⟨hr3, hr_gt_Lo⟩
          have hrstep := allRangeAux_spec _ (max 3 (rLo + 1)) (rHi - max 3 (rLo + 1)) r hrloop
            hr_lo_le (by rw [Nat.add_sub_cancel' (le_trans hr_lo_le (le_of_lt hr_lt_Hi))]; exact hr_lt_Hi)
          clear hrloop
          have hne_r : ¬(r % 2 = 0 ∨ r = q) :=
            fun h => h.elim (fun h1 => by rw [hr_odd] at h1; cases h1) hqr.symm
          rw [if_neg hne_r] at hrstep
          simp only [hp_eq, hsq, hsr, beq_self_eq_true,
            Bool.and_true, Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_false_iff_not, bne_eq_false_iff_eq, not_le] at hrstep
          rcases hrstep with (h1 | h2) | h3
          · exact Nat.not_lt.mpr hp5 h1
          · exact hpq h2
          · exact hpr h3
        · rw [if_neg hqrB] at hloop
          have hrstep := allRangeAux_spec _ 3 (rB - 3) r hloop hr3
            (by rw [Nat.add_sub_cancel' (le_trans hr3 (le_of_lt hr_lt_B))]; exact hr_lt_B)
          clear hloop
          have hre : (r % 2 == 0) = false := beq_false_of_ne (by rw [hr_odd]; decide)
          rw [hre] at hrstep
          simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq, beq_iff_eq] at hrstep
          rcases hrstep with ⟨⟨hqHi_ok, hqLo_ok⟩, hqloop⟩
          set qHi := min qB (ceilRoot (2 ^ K1 * r ^ B) A)
          set qLo := floorRoot (N1 * r ^ B / M1) A
          have hq_lt_Hi : q < qHi := by
            rcases hqHi_ok with h1 | h2
            · by_contra h; push Not at h
              exact Nat.not_le.mpr huq (le_trans h1 (Nat.pow_le_pow_left h A))
            · exact h2 ▸ hq_lt_B
          have hq_gt_Lo : qLo + 1 ≤ q := by
            by_contra h; push Not at h
            have hq_le : q ≤ qLo := Nat.le_of_lt_succ h
            exact Nat.not_le.mpr hlq
              (le_trans (Nat.mul_le_mul_left M1 (Nat.pow_le_pow_left hq_le A)) hqLo_ok)
          have hq_lo_le : max 3 (qLo + 1) ≤ q := max_le_iff.mpr ⟨hq3, hq_gt_Lo⟩
          have hqstep := allRangeAux_spec _ (max 3 (qLo + 1)) (qHi - max 3 (qLo + 1)) q hqloop
            hq_lo_le (by rw [Nat.add_sub_cancel' (le_trans hq_lo_le (le_of_lt hq_lt_Hi))]; exact hq_lt_Hi)
          clear hqloop
          have hne_q : ¬(q % 2 = 0 ∨ q = r) :=
            fun h => h.elim (fun h1 => by rw [hq_odd] at h1; cases h1) hqr
          rw [if_neg hne_q] at hqstep
          simp only [hp_eq, hsq, hsr, beq_self_eq_true,
            Bool.and_true, Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_false_iff_not, bne_eq_false_iff_eq, not_le] at hqstep
          rcases hqstep with (h1 | h2) | h3
          · exact Nat.not_lt.mpr hp5 h1
          · exact hpq h2
          · exact hpr h3

/-- 关键初等不等式：3^x < 2^y 蕴含 3*x < 2*y。 -/
lemma three_pow_lt_two_pow_imp {x y : ℕ} (h : 3 ^ x < 2 ^ y) : 3 * x < 2 * y := by
  have h1 : 2 ^ (3 * x) ≤ 3 ^ (2 * x) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num : 2 ^ 3 ≤ 3 ^ 2) x
  have h2 : 3 ^ (2 * x) < 2 ^ (2 * y) := by
    rw [mul_comm 2 x, mul_comm 2 y, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left h (by omega)
  exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt h1 h2)

lemma bound_from_three_pow {A C B D K1 K2 : ℕ}
    (hC1 : 1 ≤ C) (hBD8 : B * D ≤ 8) (hK14 : K1 ≤ 4) (hBK2 : B * K2 ≤ 8)
    (hgt : B * D < A * C)
    (hlin : 3 * (A * C - B * D) < 2 * (C * K1 + B * K2)) : A ≤ 15 := by
  have h1 : 3 * (A * C) < 3 * (B * D) + 2 * (C * K1) + 2 * (B * K2) := by omega
  have h2 : 3 * (B * D) + 2 * (B * K2) ≤ 40 := by omega
  have h3 : 2 * (C * K1) ≤ 8 * C := by nlinarith
  have h4 : 3 * A * C < 8 * C + 40 := by linarith
  have h5 : 40 ≤ 40 * C := by nlinarith
  nlinarith

/-- |S| = 2 且 p = 3 情形（a ≥ 2 时 10 行直接导出矛盾）。 -/
lemma case_card_two_p3 {a q r b c : ℕ}
    (ha : 2 ≤ a) (hq : q.Prime) (hr : r.Prime)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hq3 : q ≠ 3) (hr3 : r ≠ 3) (hqr : q ≠ r)
    (hb : 1 ≤ b) (hc : 1 ≤ c)
    (heq : 4 * 3 ^ 2 * q ^ 2 * r ^ 2 = (2 ^ (a + 1) - 1) * (3 + 1) * sigmaPP q b * sigmaPP r c) :
    False := by
  have heq9 : 9 * q ^ 2 * r ^ 2 = (2 ^ (a + 1) - 1) * sigmaPP q b * sigmaPP r c := by linarith
  have hq5 : 5 ≤ q := by have := hq.two_le; rcases hq.eq_two_or_odd with rfl | h <;> omega
  have hr5 : 5 ≤ r := by have := hr.two_le; rcases hr.eq_two_or_odd with rfl | h <;> omega
  have hq_odd : q % 2 = 1 := by rcases hq.eq_two_or_odd with rfl | h; exact (hq2 rfl).elim; exact h
  have hr_odd : r % 2 = 1 := by rcases hr.eq_two_or_odd with rfl | h; exact (hr2 rfl).elim; exact h
  -- 右侧为奇数，故 b, c 均为偶数，因此 b ≥ 2, c ≥ 2
  have hlhs_odd : (9 * q ^ 2 * r ^ 2) % 2 = 1 := by
    simp [Nat.mul_mod, Nat.pow_mod, hq_odd, hr_odd]
  have hsq_odd : sigmaPP q b % 2 = 1 := by
    have : ((2 ^ (a + 1) - 1) * sigmaPP q b * sigmaPP r c) % 2 = 1 := heq9 ▸ hlhs_odd
    by_contra h
    have h0 : sigmaPP q b % 2 = 0 := by omega
    simp [Nat.mul_mod, h0] at this
  have hsr_odd : sigmaPP r c % 2 = 1 := by
    have : ((2 ^ (a + 1) - 1) * sigmaPP q b * sigmaPP r c) % 2 = 1 := heq9 ▸ hlhs_odd
    by_contra h
    have h0 : sigmaPP r c % 2 = 0 := by omega
    simp [Nat.mul_mod, h0] at this
  have hb2 : 2 ≤ b := by have := sigmaPP_mod_two hq_odd b; omega
  have hc2 : 2 ≤ c := by have := sigmaPP_mod_two hr_odd c; omega
  have hsq_gt : q ^ 2 < sigmaPP q b :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hb2) (sigmaPP_gt_pow (by omega) hb)
  have hsr_gt : r ^ 2 < sigmaPP r c :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hc2) (sigmaPP_gt_pow (by omega) hc)
  -- 推出 2^(a+1) - 1 < 9，结合 a ≥ 2 唯一得到 a = 2，即 2^(a+1) - 1 = 7
  have hMlt9 : 2 ^ (a + 1) - 1 < 9 := by
    have h1 : (2 ^ (a + 1) - 1) * (q ^ 2 * r ^ 2) < 9 * (q ^ 2 * r ^ 2) := by
      have hprod : q ^ 2 * r ^ 2 < sigmaPP q b * sigmaPP r c :=
        Nat.mul_lt_mul_of_lt_of_lt hsq_gt hsr_gt
      have hMpos : 0 < 2 ^ (a + 1) - 1 := by
        have : 2 ^ 3 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      calc (2 ^ (a + 1) - 1) * (q ^ 2 * r ^ 2)
          < (2 ^ (a + 1) - 1) * (sigmaPP q b * sigmaPP r c) :=
            Nat.mul_lt_mul_of_pos_left hprod hMpos
        _ = 9 * (q ^ 2 * r ^ 2) := by linarith
    exact Nat.lt_of_mul_lt_mul_right h1
  have ha2 : a = 2 := by
    by_contra h
    have h3 : 3 ≤ a := by omega
    have : 2 ^ 4 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  subst ha2
  have heq7 : 9 * q ^ 2 * r ^ 2 = 7 * sigmaPP q b * sigmaPP r c := by norm_num at heq9; exact heq9
  -- 7 ∣ 9 * q^2 * r^2，故 q = 7 或 r = 7
  have h7dvd : 7 ∣ 9 * q ^ 2 * r ^ 2 := ⟨sigmaPP q b * sigmaPP r c, by linarith⟩
  have h7p : Nat.Prime 7 := by decide
  have h7qr : q = 7 ∨ r = 7 := by
    rcases h7p.dvd_mul.mp h7dvd with h12 | h3
    · rcases h7p.dvd_mul.mp h12 with h1 | h2
      · norm_num at h1
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq h7p hq).mp (h7p.dvd_of_dvd_pow h2)).symm
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq h7p hr).mp (h7p.dvd_of_dvd_pow h3)).symm
  -- 公共消元引理：已知其中一个素数为 7 时直接导出 2*x^2 = 19*x + 19 无解
  have hkill : ∀ {x ex ey : ℕ}, 5 ≤ x → 2 ≤ ex → 2 ≤ ey →
      9 * 7 ^ 2 * x ^ 2 = 7 * sigmaPP 7 ey * sigmaPP x ex → False := by
    intro x ex ey hx5 hex2 hey2 h7eq
    have h63 : 63 * x ^ 2 = sigmaPP 7 ey * sigmaPP x ex := by linarith
    have hey_eq : ey = 2 := by
      by_contra h
      have hey3 : 3 ≤ ey := by omega
      have h73 : 7 ^ 3 < sigmaPP 7 ey :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hey3) (sigmaPP_gt_pow (by omega) (by omega))
      have hx2 : x ^ 2 < sigmaPP x ex :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hex2) (sigmaPP_gt_pow (by omega) (by omega))
      nlinarith
    subst hey_eq
    have h57 : sigmaPP 7 2 = 57 := by decide
    rw [h57] at h63
    have h21 : 21 * x ^ 2 = 19 * sigmaPP x ex := by omega
    have hex_eq : ex = 2 := by
      by_contra h
      have hex3 : 3 ≤ ex := by omega
      have hx3 : x ^ 3 < sigmaPP x ex :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hex3) (sigmaPP_gt_pow (by omega) (by omega))
      nlinarith
    subst hex_eq
    have hsig2 : sigmaPP x 2 = x ^ 2 + x + 1 := by simp [sigmaPP]; ring
    rw [hsig2] at h21
    have hquad : 2 * x ^ 2 = 19 * x + 19 := by omega
    have : x ≤ 10 ∨ 11 ≤ x := by omega
    rcases this with hle | hge
    · nlinarith only [hquad, hle]
    · nlinarith only [hquad, hge]
  rcases h7qr with rfl | rfl
  · exact hkill hr5 hc2 hb2 heq7
  · exact hkill hq5 hb2 hc2 (by linarith)

/-- |S| = 2 一般情形。 -/
lemma case_card_two {a p q r b c : ℕ}
    (ha : 2 ≤ a) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hb : 1 ≤ b) (hc : 1 ≤ c)
    (heq : 4 * p ^ 2 * q ^ 2 * r ^ 2 =
      (2 ^ (a + 1) - 1) * (p + 1) * sigmaPP q b * sigmaPP r c) : False := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hp_odd : p % 2 = 1 := by rcases hp.eq_two_or_odd with rfl | h; exact (hp2 rfl).elim; exact h
  have hq_odd : q % 2 = 1 := by rcases hq.eq_two_or_odd with rfl | h; exact (hq2 rfl).elim; exact h
  have hr_odd : r % 2 = 1 := by rcases hr.eq_two_or_odd with rfl | h; exact (hr2 rfl).elim; exact h
  -- 先处理 p = 3
  by_cases hp3eq : p = 3
  · subst hp3eq
    exact case_card_two_p3 ha hq hr hq2 hr2 hpq.symm hpr.symm hqr hb hc heq
  have hp5 : 5 ≤ p := by omega
  have hM7 : 7 ≤ 2 ^ (a + 1) - 1 := by
    have : 2 ^ 3 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hModd : (2 ^ (a + 1) - 1) % 2 = 1 := by
    have : 2 ∣ 2 ^ (a + 1) := dvd_pow_self 2 (by omega)
    omega
  -- 分解 p + 1, sigmaPP q b, sigmaPP r c
  have hp1_dvd : p + 1 ∣ 4 * p ^ 2 * q ^ 2 * r ^ 2 :=
    ⟨(2 ^ (a + 1) - 1) * sigmaPP q b * sigmaPP r c, by linarith⟩
  rcases factor_dvd_four_p2_q2_r2 hp hq hr hp2 hq2 hr2 hpq hpr hqr hp1_dvd
    with ⟨u, zp, w, d, hu2, _, hw2, hd2, hp1_eq⟩
  have hzp0 : zp = 0 := by
    by_contra h0
    have hpd : p ∣ p + 1 := by
      rw [hp1_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p h0) _) _) _
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hpd)
  rw [hzp0, pow_zero, mul_one] at hp1_eq
  have hu1 : 1 ≤ u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    rw [hu0, pow_zero, one_mul] at hp1_eq
    have hqw_odd : (q ^ w * r ^ d) % 2 = 1 := by
      simp [Nat.mul_mod, Nat.pow_mod, hq_odd, hr_odd]
    omega
  have hsq_dvd : sigmaPP q b ∣ 4 * p ^ 2 * q ^ 2 * r ^ 2 :=
    ⟨(2 ^ (a + 1) - 1) * (p + 1) * sigmaPP r c, by linarith⟩
  rcases factor_dvd_four_p2_q2_r2 hp hq hr hp2 hq2 hr2 hpq hpr hqr hsq_dvd
    with ⟨v, z, wq, e, hv2, hz2, _, he2, hsq_eq⟩
  have hwq0 : wq = 0 := by
    by_contra h0
    have hqd : q ∣ sigmaPP q b := by
      rw [hsq_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q h0) _) _
    exact hq.not_dvd_one ((sigmaPP_coprime q b).gcd_eq_one ▸ Nat.dvd_gcd hqd (dvd_refl q))
  rw [hwq0, pow_zero, mul_one] at hsq_eq
  have hsr_dvd : sigmaPP r c ∣ 4 * p ^ 2 * q ^ 2 * r ^ 2 :=
    ⟨(2 ^ (a + 1) - 1) * (p + 1) * sigmaPP q b, by linarith⟩
  rcases factor_dvd_four_p2_q2_r2 hp hq hr hp2 hq2 hr2 hpq hpr hqr hsr_dvd
    with ⟨l, s, t, dr, hl2, hs2, ht2, _, hsr_eq⟩
  have hdr0 : dr = 0 := by
    by_contra h0
    have hrd : r ∣ sigmaPP r c := by
      rw [hsr_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self r h0) _
    exact hr.not_dvd_one ((sigmaPP_coprime r c).gcd_eq_one ▸ Nat.dvd_gcd hrd (dvd_refl r))
  rw [hdr0, pow_zero, mul_one] at hsr_eq
  -- 由素因子指数比较得到 u + v + l = 2, z + s ≤ 2, w + t ≤ 2, d + e ≤ 2
  have heq' : 2 ^ 2 * p ^ 2 * q ^ 2 * r ^ 2 =
      (2 ^ (a + 1) - 1) * 2 ^ (u + v + l) * p ^ (z + s) * q ^ (w + t) * r ^ (d + e) := by
    calc 2 ^ 2 * p ^ 2 * q ^ 2 * r ^ 2 = 4 * p ^ 2 * q ^ 2 * r ^ 2 := by ring
      _ = (2 ^ (a + 1) - 1) * (p + 1) * sigmaPP q b * sigmaPP r c := heq
      _ = (2 ^ (a + 1) - 1) * (2 ^ u * q ^ w * r ^ d) * (2 ^ v * p ^ z * r ^ e) *
          (2 ^ l * p ^ s * q ^ t) := by rw [hp1_eq, hsq_eq, hsr_eq]
      _ = (2 ^ (a + 1) - 1) * (2 ^ u * 2 ^ v * 2 ^ l) * (p ^ z * p ^ s) *
          (q ^ w * q ^ t) * (r ^ d * r ^ e) := by ring
      _ = (2 ^ (a + 1) - 1) * 2 ^ (u + v + l) * p ^ (z + s) * q ^ (w + t) * r ^ (d + e) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  have hp0 : 0 < p := hp.pos
  have hq0 : 0 < q := hq.pos
  have hr0 : 0 < r := hr.pos
  have hneM : 2 ^ (a + 1) - 1 ≠ 0 := by omega
  have hdiv_prod : 2 ^ (u + v + l) * p ^ (z + s) * q ^ (w + t) * r ^ (d + e) ∣
      2 ^ 2 * p ^ 2 * q ^ 2 * r ^ 2 := ⟨2 ^ (a + 1) - 1, by linarith⟩
  have hfac_le := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr hdiv_prod
  have hfac_lhs : (2 ^ 2 * p ^ 2 * q ^ 2 * r ^ 2).factorization =
      Finsupp.single 2 2 + Finsupp.single p 2 + Finsupp.single q 2 + Finsupp.single r 2 := by
    rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow hp,
        Nat.Prime.factorization_pow hq,
        Nat.Prime.factorization_pow hr]
  have hfac_rhs :
      (2 ^ (u + v + l) * p ^ (z + s) * q ^ (w + t) * r ^ (d + e)).factorization =
      Finsupp.single 2 (u + v + l) + Finsupp.single p (z + s) +
       Finsupp.single q (w + t) + Finsupp.single r (d + e) := by
    rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow hp,
        Nat.Prime.factorization_pow hq,
        Nat.Prime.factorization_pow hr]
  have hzs : z + s ≤ 2 := by
    have := hfac_le p; rw [hfac_lhs, hfac_rhs] at this
    simpa [hp2.symm, hpq.symm, hpr.symm] using this
  have hwt : w + t ≤ 2 := by
    have := hfac_le q; rw [hfac_lhs, hfac_rhs] at this
    simpa [hq2.symm, hpq, hqr.symm] using this
  have hde : d + e ≤ 2 := by
    have := hfac_le r; rw [hfac_lhs, hfac_rhs] at this
    simpa [hr2.symm, hpr, hqr] using this
  have huvl : u + v + l = 2 := by
    have hf := congrArg (fun x => x.factorization 2) heq'
    have hM2 : (2 ^ (a + 1) - 1).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd; omega
    have hfac_eq :
        ((2 ^ (a + 1) - 1) * 2 ^ (u + v + l) * p ^ (z + s) * q ^ (w + t) * r ^ (d + e)).factorization 2 =
        (2 ^ (a + 1) - 1).factorization 2 +
        (2 ^ (u + v + l) * p ^ (z + s) * q ^ (w + t) * r ^ (d + e)).factorization 2 := by
      rw [show (2 ^ (a + 1) - 1) * 2 ^ (u + v + l) * p ^ (z + s) * q ^ (w + t) * r ^ (d + e) =
          (2 ^ (a + 1) - 1) * (2 ^ (u + v + l) * p ^ (z + s) * q ^ (w + t) * r ^ (d + e)) by ring,
          Nat.factorization_mul hneM (by positivity), Finsupp.add_apply]
    rw [hfac_lhs, hfac_eq, hM2, zero_add, hfac_rhs] at hf
    simpa [hp2, hq2, hr2] using hf.symm
  -- 排除退化情形
  have hnot_all2 : ¬(z + s = 2 ∧ w + t = 2 ∧ d + e = 2) := by
    rintro ⟨h1, h2, h3⟩
    rw [huvl, h1, h2, h3] at heq'
    have hmul : 1 * (2 ^ 2 * p ^ 2 * q ^ 2 * r ^ 2) =
        (2 ^ (a + 1) - 1) * (2 ^ 2 * p ^ 2 * q ^ 2 * r ^ 2) := by linarith
    have := Nat.eq_of_mul_eq_mul_right (by positivity) hmul
    omega
  have hwd : ¬(w = 0 ∧ d = 0) := by
    rintro ⟨rfl, rfl⟩
    simp only [pow_zero, mul_one] at hp1_eq
    have : 2 ^ u ≤ 4 := by
      calc 2 ^ u ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hu2
        _ = 4 := by norm_num
    omega
  have hze : ¬(z = 0 ∧ e = 0) := by
    rintro ⟨rfl, rfl⟩
    simp only [pow_zero, mul_one] at hsq_eq
    have hlt := hsq_eq ▸ sigmaPP_gt_pow (by omega : 2 ≤ q) hb
    have hqb : 3 ≤ q ^ b := le_trans hq3 (le_self_pow₀ (by omega) (by omega))
    have h2v : 2 ^ v ≤ 2 := by
      calc 2 ^ v ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 2 := by norm_num
    omega
  have hst : ¬(s = 0 ∧ t = 0) := by
    rintro ⟨rfl, rfl⟩
    simp only [pow_zero, mul_one] at hsr_eq
    have hlt := hsr_eq ▸ sigmaPP_gt_pow (by omega : 2 ≤ r) hc
    have hrc : 3 ≤ r ^ c := le_trans hr3 (le_self_pow₀ (by omega) (by omega))
    have h2l : 2 ^ l ≤ 2 := by
      calc 2 ^ l ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 2 := by norm_num
    omega
  -- 奇偶性 b % 2 = v, c % 2 = l
  have hbv : b % 2 = v := by
    have hmod := sigmaPP_mod_two hq_odd b
    rw [hsq_eq] at hmod
    have hpr_odd : (p ^ z * r ^ e) % 2 = 1 := by
      simp [Nat.mul_mod, Nat.pow_mod, hp_odd, hr_odd]
    have hv1 : v = 0 ∨ v = 1 := by omega
    rcases hv1 with rfl | rfl
    · simp only [pow_zero, one_mul] at hmod; omega
    · simp only [pow_one] at hmod; rw [Nat.mul_assoc] at hmod; omega
  have hcl : c % 2 = l := by
    have hmod := sigmaPP_mod_two hr_odd c
    rw [hsr_eq] at hmod
    have hpq_odd : (p ^ s * q ^ t) % 2 = 1 := by
      simp [Nat.mul_mod, Nat.pow_mod, hp_odd, hq_odd]
    have hl1 : l = 0 ∨ l = 1 := by omega
    rcases hl1 with rfl | rfl
    · simp only [pow_zero, one_mul] at hmod; omega
    · simp only [pow_one] at hmod; rw [Nat.mul_assoc] at hmod; omega
  -- 建立纯自然数下界：2 * 2^v * (5 * 2^u)^z * r^(z*d + e) < 3 * 6^z * q^(b - z*w) 及 A ≥ 1
  have h6p : 5 * (2 ^ u * q ^ w * r ^ d) ≤ 6 * p := by omega
  have h6pz : (5 * 2 ^ u) ^ z * q ^ (z * w) * r ^ (z * d) ≤ 6 ^ z * p ^ z := by
    calc (5 * 2 ^ u) ^ z * q ^ (z * w) * r ^ (z * d)
        = (5 * 2 ^ u * q ^ w * r ^ d) ^ z := by
          rw [mul_pow (5 * 2 ^ u * q ^ w), mul_pow (5 * 2 ^ u),
            ← pow_mul q, ← pow_mul r, mul_comm w z, mul_comm d z]
      _ ≤ (6 * p) ^ z := Nat.pow_le_pow_left (by linarith) z
      _ = 6 ^ z * p ^ z := mul_pow 6 p z
  have h6ps : (5 * 2 ^ u) ^ s * q ^ (s * w) * r ^ (s * d) ≤ 6 ^ s * p ^ s := by
    calc (5 * 2 ^ u) ^ s * q ^ (s * w) * r ^ (s * d)
        = (5 * 2 ^ u * q ^ w * r ^ d) ^ s := by
          rw [mul_pow (5 * 2 ^ u * q ^ w), mul_pow (5 * 2 ^ u),
            ← pow_mul q, ← pow_mul r, mul_comm w s, mul_comm d s]
      _ ≤ (6 * p) ^ s := Nat.pow_le_pow_left (by linarith) s
      _ = 6 ^ s * p ^ s := mul_pow 6 p s
  have hlq_raw : 2 * 2 ^ v * (5 * 2 ^ u) ^ z * r ^ (z * d + e) * q ^ (z * w) <
      3 * 6 ^ z * q ^ b := by
    have h2sig := two_mul_sigmaPP_lt hq3 b
    rw [hsq_eq] at h2sig
    calc 2 * 2 ^ v * (5 * 2 ^ u) ^ z * r ^ (z * d + e) * q ^ (z * w)
        = 2 * 2 ^ v * ((5 * 2 ^ u) ^ z * q ^ (z * w) * r ^ (z * d)) * r ^ e := by rw [pow_add]; ring
      _ ≤ 2 * 2 ^ v * (6 ^ z * p ^ z) * r ^ e :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h6pz)
      _ = 6 ^ z * (2 * (2 ^ v * p ^ z * r ^ e)) := by ring
      _ < 6 ^ z * (3 * q ^ b) := Nat.mul_lt_mul_of_pos_left h2sig (by positivity)
      _ = 3 * 6 ^ z * q ^ b := by ring
  have hlr_raw : 2 * 2 ^ l * (5 * 2 ^ u) ^ s * q ^ (s * w + t) * r ^ (s * d) <
      3 * 6 ^ s * r ^ c := by
    have h2sig := two_mul_sigmaPP_lt hr3 c
    rw [hsr_eq] at h2sig
    calc 2 * 2 ^ l * (5 * 2 ^ u) ^ s * q ^ (s * w + t) * r ^ (s * d)
        = 2 * 2 ^ l * ((5 * 2 ^ u) ^ s * q ^ (s * w) * r ^ (s * d)) * q ^ t := by rw [pow_add]; ring
      _ ≤ 2 * 2 ^ l * (6 ^ s * p ^ s) * q ^ t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h6ps)
      _ = 6 ^ s * (2 * (2 ^ l * p ^ s * q ^ t)) := by ring
      _ < 6 ^ s * (3 * r ^ c) := Nat.mul_lt_mul_of_pos_left h2sig (by positivity)
      _ = 3 * 6 ^ s * r ^ c := by ring
  -- 证明 A = b - z*w ≥ 1 且 C = c - s*d ≥ 1
  have hA1_raw : z * w + 1 ≤ b := by
    by_cases hz0 : z = 0
    · subst hz0; omega
    · have hcoeff : 3 * 6 ^ z < 2 * 2 ^ v * (5 * 2 ^ u) ^ z := by
        have h2u : 2 ≤ 2 ^ u := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hu1
        have h2v : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by omega)
        have hz12 : z = 1 ∨ z = 2 := by omega
        rcases hz12 with rfl | rfl <;> nlinarith only [h2u, h2v]
      have hpow : q ^ (z * w) < q ^ b := by
        have hmul : 3 * 6 ^ z * q ^ (z * w) < 3 * 6 ^ z * q ^ b := by
          have hrpos : 1 ≤ r ^ (z * d + e) := Nat.one_le_pow _ r (by omega)
          calc 3 * 6 ^ z * q ^ (z * w)
              < (2 * 2 ^ v * (5 * 2 ^ u) ^ z) * q ^ (z * w) :=
                Nat.mul_lt_mul_of_pos_right hcoeff (by positivity)
            _ ≤ (2 * 2 ^ v * (5 * 2 ^ u) ^ z * r ^ (z * d + e)) * q ^ (z * w) := by
                have := Nat.mul_le_mul_left (2 * 2 ^ v * (5 * 2 ^ u) ^ z) hrpos
                rw [mul_one] at this
                exact Nat.mul_le_mul_right _ this
            _ < 3 * 6 ^ z * q ^ b := hlq_raw
        exact Nat.lt_of_mul_lt_mul_left hmul
      have := (Nat.pow_lt_pow_iff_right (by omega : 1 < q)).mp hpow
      omega
  have hC1_raw : s * d + 1 ≤ c := by
    by_cases hs0 : s = 0
    · subst hs0; omega
    · have hcoeff : 3 * 6 ^ s < 2 * 2 ^ l * (5 * 2 ^ u) ^ s := by
        have h2u : 2 ≤ 2 ^ u := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hu1
        have h2l : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by omega)
        have hs12 : s = 1 ∨ s = 2 := by omega
        rcases hs12 with rfl | rfl <;> nlinarith only [h2u, h2l]
      have hpow : r ^ (s * d) < r ^ c := by
        have hmul : 3 * 6 ^ s * r ^ (s * d) < 3 * 6 ^ s * r ^ c := by
          have hqpos : 1 ≤ q ^ (s * w + t) := Nat.one_le_pow _ q (by omega)
          calc 3 * 6 ^ s * r ^ (s * d)
              < (2 * 2 ^ l * (5 * 2 ^ u) ^ s) * r ^ (s * d) :=
                Nat.mul_lt_mul_of_pos_right hcoeff (by positivity)
            _ ≤ (2 * 2 ^ l * (5 * 2 ^ u) ^ s * q ^ (s * w + t)) * r ^ (s * d) := by
                have := Nat.mul_le_mul_left (2 * 2 ^ l * (5 * 2 ^ u) ^ s) hqpos
                rw [mul_one] at this
                exact Nat.mul_le_mul_right _ this
            _ < 3 * 6 ^ s * r ^ c := hlr_raw
        exact Nat.lt_of_mul_lt_mul_left hmul
      have := (Nat.pow_lt_pow_iff_right (by omega : 1 < r)).mp hpow
      omega
  set A := b - z * w
  set C := c - s * d
  have hb_eq : A + z * w = b := Nat.sub_add_cancel (by omega)
  have hc_eq : C + s * d = c := Nat.sub_add_cancel (by omega)
  have hA1 : 1 ≤ A := by omega
  have hC1 : 1 ≤ C := by omega
  -- 消去 q^(z*w) 与 r^(s*d) 得到下界与上界
  have hlq : 2 * 2 ^ v * (5 * 2 ^ u) ^ z * r ^ (z * d + e) < 3 * 6 ^ z * q ^ A := by
    have h' : (2 * 2 ^ v * (5 * 2 ^ u) ^ z * r ^ (z * d + e)) * q ^ (z * w) <
        (3 * 6 ^ z * q ^ A) * q ^ (z * w) := by
      calc (2 * 2 ^ v * (5 * 2 ^ u) ^ z * r ^ (z * d + e)) * q ^ (z * w)
          < 3 * 6 ^ z * q ^ b := hlq_raw
        _ = 3 * 6 ^ z * (q ^ A * q ^ (z * w)) := by rw [← hb_eq, pow_add]
        _ = (3 * 6 ^ z * q ^ A) * q ^ (z * w) := by ring
    exact Nat.lt_of_mul_lt_mul_right h'
  have hlr : 2 * 2 ^ l * (5 * 2 ^ u) ^ s * q ^ (s * w + t) < 3 * 6 ^ s * r ^ C := by
    have h' : (2 * 2 ^ l * (5 * 2 ^ u) ^ s * q ^ (s * w + t)) * r ^ (s * d) <
        (3 * 6 ^ s * r ^ C) * r ^ (s * d) := by
      calc (2 * 2 ^ l * (5 * 2 ^ u) ^ s * q ^ (s * w + t)) * r ^ (s * d)
          < 3 * 6 ^ s * r ^ c := hlr_raw
        _ = 3 * 6 ^ s * (r ^ C * r ^ (s * d)) := by rw [← hc_eq, pow_add]
        _ = (3 * 6 ^ s * r ^ C) * r ^ (s * d) := by ring
    exact Nat.lt_of_mul_lt_mul_right h'
  have hp_lt : p < 2 ^ u * q ^ w * r ^ d := by omega
  have huq : q ^ A < 2 ^ (v + u * z) * r ^ (z * d + e) := by
    have hgt := hsq_eq ▸ sigmaPP_gt_pow (by omega : 2 ≤ q) hb
    have hpz_le : p ^ z ≤ (2 ^ u) ^ z * q ^ (z * w) * r ^ (z * d) := by
      calc p ^ z ≤ (2 ^ u * q ^ w * r ^ d) ^ z := Nat.pow_le_pow_left (le_of_lt hp_lt) z
        _ = (2 ^ u) ^ z * q ^ (z * w) * r ^ (z * d) := by
          rw [mul_pow, mul_pow, ← pow_mul q, ← pow_mul r, mul_comm w z, mul_comm d z]
    have hmul : q ^ A * q ^ (z * w) < (2 ^ (v + u * z) * r ^ (z * d + e)) * q ^ (z * w) := by
      rw [← pow_add, hb_eq]
      calc q ^ b < 2 ^ v * p ^ z * r ^ e := hgt
        _ ≤ 2 ^ v * ((2 ^ u) ^ z * q ^ (z * w) * r ^ (z * d)) * r ^ e :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpz_le)
        _ = (2 ^ (v + u * z) * r ^ (z * d + e)) * q ^ (z * w) := by
            rw [pow_add, pow_add, pow_mul]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hur : r ^ C < 2 ^ (l + u * s) * q ^ (s * w + t) := by
    have hgt := hsr_eq ▸ sigmaPP_gt_pow (by omega : 2 ≤ r) hc
    have hps_le : p ^ s ≤ (2 ^ u) ^ s * q ^ (s * w) * r ^ (s * d) := by
      calc p ^ s ≤ (2 ^ u * q ^ w * r ^ d) ^ s := Nat.pow_le_pow_left (le_of_lt hp_lt) s
        _ = (2 ^ u) ^ s * q ^ (s * w) * r ^ (s * d) := by
          rw [mul_pow, mul_pow, ← pow_mul q, ← pow_mul r, mul_comm w s, mul_comm d s]
    have hmul : r ^ C * r ^ (s * d) < (2 ^ (l + u * s) * q ^ (s * w + t)) * r ^ (s * d) := by
      rw [← pow_add, hc_eq]
      calc r ^ c < 2 ^ l * p ^ s * q ^ t := hgt
        _ ≤ 2 ^ l * ((2 ^ u) ^ s * q ^ (s * w) * r ^ (s * d)) * q ^ t :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hps_le)
        _ = (2 ^ (l + u * s) * q ^ (s * w + t)) * r ^ (s * d) := by
            rw [pow_add, pow_add, pow_mul]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- 证明统一上界 A ≤ 15 与 C ≤ 15
  set B := z * d + e
  set D := s * w + t
  set K1 := v + u * z
  set K2 := l + u * s
  have hBD8 : B * D ≤ 8 := by
    have hz_cases : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    rcases hz_cases with hzc | hzc | hzc
    · have hB : B ≤ 2 := by dsimp only [B]; rw [hzc]; omega
      have hD : D ≤ 4 := by dsimp only [D]; nlinarith only [hwt, hs2]
      nlinarith only [hB, hD]
    · have hs1 : s ≤ 1 := by omega
      have hB : B ≤ 2 := by dsimp only [B]; nlinarith only [hzc, hde]
      have hD : D ≤ 2 := by dsimp only [D]; nlinarith only [hs1, hwt]
      nlinarith only [hB, hD]
    · have hs0 : s = 0 := by omega
      have hB : B ≤ 4 := by dsimp only [B]; nlinarith only [hzc, hde]
      have hD : D ≤ 2 := by dsimp only [D]; rw [hs0]; omega
      nlinarith only [hB, hD]
  have hK14 : K1 ≤ 4 := by dsimp only [K1]; nlinarith only [huvl, hu2, hz2]
  have hK24 : K2 ≤ 4 := by dsimp only [K2]; nlinarith only [huvl, hu2, hs2]
  have hBK2 : B * K2 ≤ 8 := by
    have hz_cases : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    rcases hz_cases with hzc | hzc | hzc
    · have hB : B ≤ 2 := by dsimp only [B]; rw [hzc]; omega
      nlinarith only [hB, hK24]
    · have hB : B ≤ 2 := by dsimp only [B]; nlinarith only [hzc, hde]
      nlinarith only [hB, hK24]
    · have hs0 : s = 0 := by omega
      have hB : B ≤ 4 := by dsimp only [B]; nlinarith only [hzc, hde]
      have hK2 : K2 ≤ 1 := by dsimp only [K2]; rw [hs0]; omega
      nlinarith only [hB, hK2]
  have hDK1 : D * K1 ≤ 8 := by
    have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hs_cases with hsc | hsc | hsc
    · have hD : D ≤ 2 := by dsimp only [D]; rw [hsc]; omega
      nlinarith only [hD, hK14]
    · have hD : D ≤ 2 := by dsimp only [D]; nlinarith only [hsc, hwt]
      nlinarith only [hD, hK14]
    · have hz0 : z = 0 := by omega
      have hD : D ≤ 4 := by dsimp only [D]; nlinarith only [hsc, hwt]
      have hK1 : K1 ≤ 1 := by dsimp only [K1]; rw [hz0]; omega
      nlinarith only [hD, hK1]
  have hA15 : A ≤ 15 := by
    by_cases hAC : A * C ≤ B * D
    · nlinarith only [hAC, hBD8, hC1]
    · have h1 : (q ^ A) ^ C < (2 ^ K1 * r ^ B) ^ C := Nat.pow_lt_pow_left huq (by omega)
      rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at h1
      have h2 : (r ^ C) ^ B ≤ (2 ^ K2 * q ^ D) ^ B := Nat.pow_le_pow_left (le_of_lt hur) B
      rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at h2
      have hq_up : q ^ (A * C) < 2 ^ (C * K1 + B * K2) * q ^ (B * D) := by
        have hmul : q ^ (A * C) * r ^ (B * C) < (2 ^ (C * K1 + B * K2) * q ^ (B * D)) * r ^ (B * C) := by
          calc q ^ (A * C) * r ^ (B * C)
              < (2 ^ (K1 * C) * r ^ (B * C)) * r ^ (B * C) :=
                Nat.mul_lt_mul_of_pos_right h1 (by positivity)
            _ = 2 ^ (K1 * C) * r ^ (C * B) * r ^ (B * C) := by rw [mul_comm B C]
            _ ≤ 2 ^ (K1 * C) * (2 ^ (K2 * B) * q ^ (D * B)) * r ^ (B * C) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
            _ = (2 ^ (C * K1 + B * K2) * q ^ (B * D)) * r ^ (B * C) := by
                rw [pow_add, mul_comm C K1, mul_comm B K2, mul_comm D B]; ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hsplit : A * C = (A * C - B * D) + B * D := by omega
      rw [hsplit, pow_add] at hq_up
      have h3lt : 3 ^ (A * C - B * D) < 2 ^ (C * K1 + B * K2) :=
        lt_of_le_of_lt (Nat.pow_le_pow_left hq3 _) (Nat.lt_of_mul_lt_mul_right hq_up)
      exact bound_from_three_pow hC1 hBD8 hK14 hBK2 (by omega) (three_pow_lt_two_pow_imp h3lt)
  have hC15 : C ≤ 15 := by
    by_cases hAC : A * C ≤ B * D
    · nlinarith only [hAC, hBD8, hA1]
    · have h1 : (r ^ C) ^ A < (2 ^ K2 * q ^ D) ^ A := Nat.pow_lt_pow_left hur (by omega)
      rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at h1
      have h2 : (q ^ A) ^ D ≤ (2 ^ K1 * r ^ B) ^ D := Nat.pow_le_pow_left (le_of_lt huq) D
      rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at h2
      have hr_up : r ^ (A * C) < 2 ^ (A * K2 + D * K1) * r ^ (B * D) := by
        have hmul : r ^ (A * C) * q ^ (A * D) < (2 ^ (A * K2 + D * K1) * r ^ (B * D)) * q ^ (A * D) := by
          calc r ^ (A * C) * q ^ (A * D)
              = r ^ (C * A) * q ^ (A * D) := by rw [mul_comm A C]
            _ < (2 ^ (K2 * A) * q ^ (D * A)) * q ^ (A * D) :=
                Nat.mul_lt_mul_of_pos_right h1 (by positivity)
            _ = 2 ^ (K2 * A) * q ^ (A * D) * q ^ (A * D) := by rw [mul_comm D A]
            _ ≤ 2 ^ (K2 * A) * (2 ^ (K1 * D) * r ^ (B * D)) * q ^ (A * D) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
            _ = (2 ^ (A * K2 + D * K1) * r ^ (B * D)) * q ^ (A * D) := by
                rw [pow_add, mul_comm A K2, mul_comm D K1]; ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hsplit : A * C = (A * C - B * D) + B * D := by omega
      rw [hsplit, pow_add] at hr_up
      have h3lt : 3 ^ (A * C - B * D) < 2 ^ (A * K2 + D * K1) :=
        lt_of_le_of_lt (Nat.pow_le_pow_left hr3 _) (Nat.lt_of_mul_lt_mul_right hr_up)
      have hgt' : D * B < C * A := by rw [mul_comm D B, mul_comm C A]; omega
      have hlin' : 3 * (C * A - D * B) < 2 * (A * K2 + D * K1) := by
        rw [mul_comm C A, mul_comm D B]; exact three_pow_lt_two_pow_imp h3lt
      have hDB8 : D * B ≤ 8 := by rw [mul_comm]; exact hBD8
      exact bound_from_three_pow hA1 hDB8 hK24 hDK1 hgt' hlin'
  -- 先排除两条 Δ = 0 的代数例外
  have hnot1 : ¬(u = 1 ∧ v = 0 ∧ l = 1 ∧ w = 0 ∧ t = 2 ∧ d = 1 ∧ e = 1 ∧
      z = 0 ∧ s = 0 ∧ A = 2 ∧ C = 1) := by
    rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hA2, hC1'⟩
    have hb2 : b = 2 := by omega
    have hc1 : c = 1 := by omega
    rw [hb2] at hsq_eq; rw [hc1] at hsr_eq
    simp only [sigmaPP, pow_zero, pow_one, mul_one, one_mul] at hsq_eq hsr_eq
    nlinarith only [hsq_eq, hsr_eq, hq3]
  have hnot2 : ¬(u = 1 ∧ v = 1 ∧ l = 0 ∧ w = 1 ∧ t = 1 ∧ d = 0 ∧ e = 2 ∧
      z = 0 ∧ s = 0 ∧ A = 1 ∧ C = 2) := by
    rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hA1', hC2⟩
    have hb1 : b = 1 := by omega
    have hc2 : c = 2 := by omega
    rw [hb1] at hsq_eq; rw [hc2] at hsr_eq
    simp only [sigmaPP, pow_zero, pow_one, mul_one, one_mul] at hsq_eq hsr_eq
    nlinarith only [hsq_eq, hsr_eq, hr3]
  -- 从 checkAllTuples_spec 提取当前元组的 checkTuple = true 并调用 checkTuple_sound
  have h10 := checkAllTuples_spec hu1 hu2 huvl hw2 hwt hd2 hde hz2 hzs hnot_all2 hwd hze hst
    hA1 hA15 hC1 hC15
  exact checkTuple_sound h10 hA1 hC1 hp5 hq3 hr3 hq_odd hr_odd hpq hpr hqr
    (hb_eq.symm ▸ hbv) (hc_eq.symm ▸ hcl) hnot1 hnot2 hp1_eq
    (hb_eq.symm ▸ hsq_eq) (hc_eq.symm ▸ hsr_eq) huq hur hlq hlr

end OMA.P_oeis_a338790_R1_H2_R2_H1

theorem OMA.solution : OMA.R_oeis_a338790_R1_H2_R2.H1 := by
  intro n hn h4 ⟨p, hp, hpn, hnp2⟩ hcard heq
  open OMA.P_oeis_a338790_R1_H2_R2_H1 in
  open OMA.S_oeis_a338790 in
  open ArithmeticFunction in
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have h2n : 2 ∣ n := dvd_trans (by decide : 2 ∣ 4) h4
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hnp2 h4
  have ha2 : 2 ≤ n.factorization 2 := by
    have h4eq : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4eq] at h4
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h4
  have hpfac : n.factorization p = 1 := by
    have h1 : 1 ≤ n.factorization p := by
      have hp1d : p ^ 1 ∣ n := by simpa only [pow_one] using hpn
      exact (hp.pow_dvd_iff_le_factorization hn0).mp hp1d
    have hlt : n.factorization p < 2 := by
      by_contra h
      push Not at h
      exact hnp2 ((hp.pow_dvd_iff_le_factorization hn0).mpr h)
    omega
  -- 展开 rad(n)^2 与 sigma 1 n
  have hsig := sigma_one_eq_prod_primeFactors hn
  rw [hsig] at heq
  unfold rad at heq
  rw [← Finset.prod_pow] at heq
  -- 令 S = n.primeFactors \ {2, p}
  set S := n.primeFactors \ {2, p}
  have hsub : ({2, p} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hunion : n.primeFactors = {2, p} ∪ S := (Finset.union_sdiff_of_subset hsub).symm
  have hdisj : Disjoint ({2, p} : Finset ℕ) S := Finset.disjoint_sdiff
  have hScard : S.card ≤ 2 := by
    have hc : S.card = n.primeFactors.card - ({2, p} : Finset ℕ).card :=
      Finset.card_sdiff_of_subset hsub
    rw [Finset.card_pair hp2.symm] at hc
    omega
  have hS_split : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hS_split with hS0 | hS1 | hS2
  · -- 情形 |S| = 0
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
    rw [hunion, hSe, Finset.union_empty, Finset.prod_pair hp2.symm, Finset.prod_pair hp2.symm,
      sigma_two_pow, hpfac, sigma_one_prime_pow_eq hp] at heq
    have hsp1 : sigmaPP p 1 = p + 1 := by simp [sigmaPP]; ring
    rw [hsp1] at heq
    have heq' : 4 * p ^ 2 = (2 ^ (n.factorization 2 + 1) - 1) * (p + 1) := by linarith
    have hp1_dvd : p + 1 ∣ 4 * p ^ 2 := ⟨2 ^ (n.factorization 2 + 1) - 1, by linarith⟩
    have hp1_4 : p + 1 ∣ 4 := by
      have hcop : Nat.Coprime (p + 1) (p ^ 2) :=
        (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left p)).pow_right 2
      exact hcop.dvd_of_dvd_mul_right hp1_dvd
    have hp1_le : p + 1 ≤ 4 := Nat.le_of_dvd (by omega) hp1_4
    have hp3 : p = 3 := by have := hp.two_le; omega
    subst hp3
    have hM9 : 2 ^ (n.factorization 2 + 1) - 1 = 9 := by omega
    have h10 : 2 ^ (n.factorization 2 + 1) = 10 := by
      have : 1 ≤ 2 ^ (n.factorization 2 + 1) := Nat.one_le_pow _ 2 (by omega)
      omega
    have hlt : n.factorization 2 + 1 ≤ 3 ∨ 4 ≤ n.factorization 2 + 1 := by omega
    rcases hlt with hle | hge
    · have : 2 ^ (n.factorization 2 + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hle
      omega
    · have : 2 ^ 4 ≤ 2 ^ (n.factorization 2 + 1) := Nat.pow_le_pow_right (by omega) hge
      omega
  · -- 情形 |S| = 1
    rcases Finset.card_eq_one.mp hS1 with ⟨q, hSq⟩
    have hqmemS : q ∈ S := by rw [hSq]; simp
    have hqmem : q ∈ n.primeFactors := (Finset.mem_sdiff.mp hqmemS).1
    have hqnot : q ∉ ({2, p} : Finset ℕ) := (Finset.mem_sdiff.mp hqmemS).2
    have hq2 : q ≠ 2 := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqnot; exact hqnot.1
    have hpq : p ≠ q := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqnot; exact Ne.symm hqnot.2
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hb : 1 ≤ n.factorization q := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
      (Nat.support_factorization n ▸ hqmem))
    rw [hunion, Finset.prod_union hdisj, Finset.prod_union hdisj,
      Finset.prod_pair hp2.symm, Finset.prod_pair hp2.symm, hSq,
      Finset.prod_singleton, Finset.prod_singleton,
      sigma_two_pow, hpfac, sigma_one_prime_pow_eq hp, sigma_one_prime_pow_eq hq] at heq
    have hsp1 : sigmaPP p 1 = p + 1 := by simp [sigmaPP]; ring
    rw [hsp1] at heq
    exact case_card_one ha2 hp hq hp2 hq2 hpq hb (by linarith)
  · -- 情形 |S| = 2
    rcases Finset.card_eq_two.mp hS2 with ⟨q, r, hqr, hSqr⟩
    have hqmemS : q ∈ S := by rw [hSqr]; simp
    have hrmemS : r ∈ S := by rw [hSqr]; simp
    have hqmem : q ∈ n.primeFactors := (Finset.mem_sdiff.mp hqmemS).1
    have hrmem : r ∈ n.primeFactors := (Finset.mem_sdiff.mp hrmemS).1
    have hqnot : q ∉ ({2, p} : Finset ℕ) := (Finset.mem_sdiff.mp hqmemS).2
    have hrnot : r ∉ ({2, p} : Finset ℕ) := (Finset.mem_sdiff.mp hrmemS).2
    have hq2 : q ≠ 2 := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqnot; exact hqnot.1
    have hpq : p ≠ q := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqnot; exact Ne.symm hqnot.2
    have hr2 : r ≠ 2 := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot; exact hrnot.1
    have hpr : p ≠ r := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot; exact Ne.symm hrnot.2
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hr : r.Prime := Nat.prime_of_mem_primeFactors hrmem
    have hb : 1 ≤ n.factorization q := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
      (Nat.support_factorization n ▸ hqmem))
    have hc : 1 ≤ n.factorization r := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
      (Nat.support_factorization n ▸ hrmem))
    rw [hunion, Finset.prod_union hdisj, Finset.prod_union hdisj,
      Finset.prod_pair hp2.symm, Finset.prod_pair hp2.symm, hSqr,
      Finset.prod_pair hqr, Finset.prod_pair hqr,
      sigma_two_pow, hpfac, sigma_one_prime_pow_eq hp,
      sigma_one_prime_pow_eq hq, sigma_one_prime_pow_eq hr] at heq
    have hsp1 : sigmaPP p 1 = p + 1 := by simp [sigmaPP]; ring
    rw [hsp1] at heq
    exact case_card_two ha2 hp hq hr hp2 hq2 hr2 hpq hpr hqr hb hc (by linarith)
