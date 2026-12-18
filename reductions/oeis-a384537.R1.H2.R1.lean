-- Credit: @MBimrose
import OMAReductions.R_oeis_a384537_R1


open OMA.S_oeis_a384537

namespace OMA.A384537H2Skel

open OMA.S_oeis_a384537

/-! ### Generic helpers for the H2 skeleton -/

private lemma tokens_four {p q a e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (ha : 2 ≤ a) (he : 2 ≤ e) :
    factorTokens (p ^ a * q ^ e) = [p, a, q, e] := by
  have h := OMA.DavisWidth.factorTokens_two_prime_powers hp hq hpq
    (by omega : 0 < a) (by omega : 0 < e)
  simpa [show 1 < a by omega, show 1 < e by omega] using h

private lemma digits_len_one {b x : ℕ} (hx0 : 0 < x) (hxb : x < b) :
    (Nat.digits b x).length = 1 := by
  rw [Nat.digits_of_lt b x hx0.ne' hxb]
  simp

private lemma concat_four_value {b p a q e wa wq we : ℕ}
    (ha : (Nat.digits b a).length = wa)
    (hq : (Nat.digits b q).length = wq)
    (he : (Nat.digits b e).length = we) :
    concatenate b [p, a, q, e] =
      p * b ^ (wa + wq + we) + a * b ^ (wq + we) + q * b ^ we + e := by
  simp only [concatenate, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
    ha, hq, he]
  calc
    ((p * b ^ wa + a) * b ^ wq + q) * b ^ we + e
        = p * (b ^ wa * b ^ wq * b ^ we) + a * (b ^ wq * b ^ we) + q * b ^ we + e := by
          ring
    _ = p * b ^ (wa + wq + we) + a * b ^ (wq + we) + q * b ^ we + e := by
          rw [← pow_add, ← pow_add, ← pow_add]

private lemma davis_four_expand {N b p a q e wa wq we : ℕ}
    (hb : IsDavisIn N b) (hTokens : factorTokens N = [p, a, q, e])
    (ha : (Nat.digits b a).length = wa)
    (hq : (Nat.digits b q).length = wq)
    (he : (Nat.digits b e).length = we) :
    N = p * b ^ (wa + wq + we) + a * b ^ (wq + we) + q * b ^ we + e := by
  have hval := hb.2.2.2
  rw [hTokens] at hval
  rw [concat_four_value ha hq he] at hval
  exact hval.symm

private lemma primeFactors_two_powers {p q a e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (_hpq : p < q) (ha : 0 < a) (he : 0 < e) :
    (p ^ a * q ^ e).primeFactors = {p, q} := by
  have hp0 : p ^ a ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hq0 : q ^ e ≠ 0 := pow_ne_zero _ hq.ne_zero
  rw [Nat.primeFactors_mul hp0 hq0, Nat.primeFactors_pow p ha.ne',
    Nat.primeFactors_pow q he.ne', hp.primeFactors, hq.primeFactors]
  ext r
  simp

private lemma two_prime_sup_factorization {p q a e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 0 < a) (he : 0 < e) :
    (p ^ a * q ^ e).primeFactors.sup id = q ∧
      (p ^ a * q ^ e).factorization q = e := by
  have hpf := primeFactors_two_powers hp hq hpq ha he
  constructor
  · rw [hpf]
    simp [hpq.le]
  · have hp0 : p ^ a ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hq0 : q ^ e ≠ 0 := pow_ne_zero _ hq.ne_zero
    rw [Nat.factorization_mul hp0 hq0, Finsupp.add_apply]
    have h1 : (p ^ a).factorization q = 0 := by
      rw [hp.factorization_pow]
      simp [hpq.ne]
    have h2 : (q ^ e).factorization q = e := by
      rw [hq.factorization_pow]
      simp
    rw [h1, h2, zero_add]

private lemma two_prime_decomp {n : ℕ} (hn : 1 < n)
    (hcard : n.primeFactors.card = 2) :
    ∃ p q a e : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 0 < a ∧ 0 < e ∧
      n = p ^ a * q ^ e := by
  rw [Finset.card_eq_two] at hcard
  obtain ⟨p, q, hpqne, hset⟩ := hcard
  have hn0 : n ≠ 0 := by omega
  have hmem_p : p ∈ n.primeFactors := by rw [hset]; simp
  have hmem_q : q ∈ n.primeFactors := by rw [hset]; simp
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hmem_p
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hmem_q
  have hfac_p : 0 < n.factorization p :=
    hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hmem_p)
  have hfac_q : 0 < n.factorization q :=
    hq.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hmem_q)
  have hprod : n = p ^ n.factorization p * q ^ n.factorization q := by
    have h := Nat.prod_primeFactors_pow_factorization hn0
    rw [hset, Finset.prod_pair hpqne] at h
    exact h
  rcases lt_or_gt_of_ne hpqne with hlt | hgt
  · exact ⟨p, q, n.factorization p, n.factorization q,
      hp, hq, hlt, hfac_p, hfac_q, hprod⟩
  · refine ⟨q, p, n.factorization q, n.factorization p,
      hq, hp, hgt, hfac_q, hfac_p, ?_⟩
    simpa [mul_comm] using hprod

private lemma equation_square_two_one_b {q a b : ℕ} (hq : q.Prime) (h2q : 2 < q)
    (ha : 2 ≤ a) (hb : IsDavisIn (2 ^ a * q ^ 2) b)
    (hab : a < b) (h2b : 2 < b) (hBq : (Nat.digits b q).length = 2) :
    2 ^ a * q ^ 2 = 2 * b ^ 4 + a * b ^ 3 + q * b + 2 := by
  have hTokens : factorTokens (2 ^ a * q ^ 2) = [2, a, q, 2] := by
    simpa using tokens_four (p := 2) (q := q) (a := a) (e := 2)
      Nat.prime_two hq (by omega) ha (by decide : 2 ≤ 2)
  have h := davis_four_expand hb hTokens
    (digits_len_one (by omega : 0 < a) hab)
    hBq
    (digits_len_one (by decide : 0 < 2) h2b)
  norm_num at h
  exact h

private lemma equation_square_two_one_c {q a c : ℕ} (hq : q.Prime) (h2q : 2 < q)
    (ha : 2 ≤ a) (hc : IsDavisIn (2 ^ a * q ^ 2) c)
    (hac : a < c) (h2c : 2 < c) (hCq : (Nat.digits c q).length = 1) :
    2 ^ a * q ^ 2 = 2 * c ^ 3 + a * c ^ 2 + q * c + 2 := by
  have hTokens : factorTokens (2 ^ a * q ^ 2) = [2, a, q, 2] := by
    simpa using tokens_four (p := 2) (q := q) (a := a) (e := 2)
      Nat.prime_two hq (by omega) ha (by decide : 2 ≤ 2)
  have h := davis_four_expand hc hTokens
    (digits_len_one (by omega : 0 < a) hac)
    hCq
    (digits_len_one (by decide : 0 < 2) h2c)
  norm_num at h
  exact h

private lemma equation_square_three_two_b {q a b : ℕ} (hq : q.Prime) (h2q : 2 < q)
    (ha : 2 ≤ a) (hb : IsDavisIn (2 ^ a * q ^ 2) b)
    (hab : a < b) (h2b : 2 < b) (hBq : (Nat.digits b q).length = 3) :
    2 ^ a * q ^ 2 = 2 * b ^ 5 + a * b ^ 4 + q * b + 2 := by
  have hTokens : factorTokens (2 ^ a * q ^ 2) = [2, a, q, 2] := by
    simpa using tokens_four (p := 2) (q := q) (a := a) (e := 2)
      Nat.prime_two hq (by omega) ha (by decide : 2 ≤ 2)
  have h := davis_four_expand hb hTokens
    (digits_len_one (by omega : 0 < a) hab)
    hBq
    (digits_len_one (by decide : 0 < 2) h2b)
  norm_num at h
  exact h

private lemma equation_square_three_two_c {q a c : ℕ} (hq : q.Prime) (h2q : 2 < q)
    (ha : 2 ≤ a) (hc : IsDavisIn (2 ^ a * q ^ 2) c)
    (hac : a < c) (h2c : 2 < c) (hCq : (Nat.digits c q).length = 2) :
    2 ^ a * q ^ 2 = 2 * c ^ 4 + a * c ^ 3 + q * c + 2 := by
  have hTokens : factorTokens (2 ^ a * q ^ 2) = [2, a, q, 2] := by
    simpa using tokens_four (p := 2) (q := q) (a := a) (e := 2)
      Nat.prime_two hq (by omega) ha (by decide : 2 ≤ 2)
  have h := davis_four_expand hc hTokens
    (digits_len_one (by omega : 0 < a) hac)
    hCq
    (digits_len_one (by decide : 0 < 2) h2c)
  norm_num at h
  exact h

private lemma equation_cube_two_one_b {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (ha : 2 ≤ a) (hb : IsDavisIn (p ^ a * q ^ 3) b)
    (hab : a < b) (h3b : 3 < b) (hBq : (Nat.digits b q).length = 2) :
    p ^ a * q ^ 3 = p * b ^ 4 + a * b ^ 3 + q * b + 3 := by
  have hTokens : factorTokens (p ^ a * q ^ 3) = [p, a, q, 3] := by
    simpa using tokens_four (p := p) (q := q) (a := a) (e := 3)
      hp hq hpq ha (by decide : 2 ≤ 3)
  have h := davis_four_expand hb hTokens
    (digits_len_one (by omega : 0 < a) hab)
    hBq
    (digits_len_one (by decide : 0 < 3) h3b)
  norm_num at h
  exact h

private lemma equation_cube_two_one_c {p q a c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (ha : 2 ≤ a) (hc : IsDavisIn (p ^ a * q ^ 3) c)
    (hac : a < c) (h3c : 3 < c) (hCq : (Nat.digits c q).length = 1) :
    p ^ a * q ^ 3 = p * c ^ 3 + a * c ^ 2 + q * c + 3 := by
  have hTokens : factorTokens (p ^ a * q ^ 3) = [p, a, q, 3] := by
    simpa using tokens_four (p := p) (q := q) (a := a) (e := 3)
      hp hq hpq ha (by decide : 2 ≤ 3)
  have h := davis_four_expand hc hTokens
    (digits_len_one (by omega : 0 < a) hac)
    hCq
    (digits_len_one (by decide : 0 < 3) h3c)
  norm_num at h
  exact h

/-! ### High-residual proof and helper facts -/

/-- Residual two-prime high-exponent core. -/
private lemma pow7_le_two_pow : ∀ n : ℕ, 37 ≤ n → n ^ 7 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hstep : (n + 1) ^ 7 ≤ 2 * n ^ 7 := by
      have hpos : 0 ≤ n := Nat.zero_le n
      ring_nf
      nlinarith [pow_nonneg hpos 6, pow_nonneg hpos 5, pow_nonneg hpos 4,
        pow_nonneg hpos 3, pow_nonneg hpos 2, hpos]
    calc
      (n + 1) ^ 7 ≤ 2 * n ^ 7 := hstep
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by rw [pow_succ']

private lemma g_le_three_pow : ∀ e : ℕ, 4 ≤ e → 81 * e ≤ 4 * 3 ^ e := by
  intro e he
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
    have h3 : 81 ≤ 3 ^ e := by
      calc 81 = 3 ^ 4 := by norm_num
        _ ≤ 3 ^ e := Nat.pow_le_pow_right (by decide : 0 < 3) he
    calc
      81 * (e + 1) = 81 * e + 81 := by ring
      _ ≤ 4 * 3 ^ e + 81 := by omega
      _ ≤ 4 * 3 ^ e + 8 * 3 ^ e := by omega
      _ = 12 * 3 ^ e := by ring
      _ = 4 * 3 ^ (e + 1) := by rw [pow_succ']; ring

private lemma concat_ge_head_mul_pow_three {b p a q e : ℕ}
    (hb : 1 < b) (ha : 0 < a) (hq : 0 < q) (he : 0 < e) :
    p * b ^ 3 ≤ concatenate b [p, a, q, e] := by
  have hlen : ∀ t : ℕ, 0 < t → 1 ≤ (Nat.digits b t).length := by
    intro t ht
    have hne : (Nat.digits b t) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr ht.ne'
    have hpos : 0 < (Nat.digits b t).length := List.length_pos_iff.mpr hne
    omega
  have hla : 1 ≤ (Nat.digits b a).length := hlen a ha
  have hlq : 1 ≤ (Nat.digits b q).length := hlen q hq
  have hle : 1 ≤ (Nat.digits b e).length := hlen e he
  let A := (Nat.digits b a).length
  let Q := (Nat.digits b q).length
  let E := (Nat.digits b e).length
  have hpowA : b ^ 1 ≤ b ^ A := Nat.pow_le_pow_right (by omega : 0 < b) hla
  have hpowQ : b ^ 1 ≤ b ^ Q := Nat.pow_le_pow_right (by omega : 0 < b) hlq
  have hpowE : b ^ 1 ≤ b ^ E := Nat.pow_le_pow_right (by omega : 0 < b) hle
  have hprod : b ^ 3 ≤ b ^ A * b ^ Q * b ^ E := by
    calc
      b ^ 3 = b ^ 1 * b ^ 1 * b ^ 1 := by ring
      _ ≤ b ^ A * b ^ Q * b ^ E :=
        Nat.mul_le_mul (Nat.mul_le_mul hpowA hpowQ) hpowE
  have hlow : p * b ^ 3 ≤ p * (b ^ A * b ^ Q * b ^ E) :=
    Nat.mul_le_mul_left p hprod
  have hstep1 : p * b ^ A ≤ p * b ^ A + a := Nat.le_add_right _ _
  have hstep2 : (p * b ^ A) * b ^ Q ≤ (p * b ^ A + a) * b ^ Q :=
    Nat.mul_le_mul_right _ hstep1
  have hstep3 : ((p * b ^ A) * b ^ Q) * b ^ E ≤
      ((p * b ^ A + a) * b ^ Q + q) * b ^ E := by
    apply Nat.mul_le_mul_right
    exact le_trans hstep2 (Nat.le_add_right _ _)
  have hstep4 : ((p * b ^ A) * b ^ Q) * b ^ E ≤
      ((p * b ^ A + a) * b ^ Q + q) * b ^ E + e :=
    le_trans hstep3 (Nat.le_add_right _ _)
  calc
    p * b ^ 3 ≤ p * (b ^ A * b ^ Q * b ^ E) := hlow
    _ = ((p * b ^ A) * b ^ Q) * b ^ E := by ring
    _ ≤ ((p * b ^ A + a) * b ^ Q + q) * b ^ E + e := hstep4
    _ = concatenate b [p, a, q, e] := by
      simp only [concatenate, List.foldl_cons, List.foldl_nil, Nat.zero_mul,
        Nat.zero_add, A, Q, E]

private lemma base_lt_130 {n b : ℕ} (hn : n < 4000000) (hlow : 2 * b ^ 3 ≤ n) :
    b < 130 := by
  by_contra h
  have h130 : 130 ≤ b := by omega
  have hpow : 130 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left h130 3
  norm_num at hpow
  nlinarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem cert_e2 :
    ∀ q : Fin 17, q.val.Prime →
    ∀ a : Fin 17, 4 ≤ a.val → a.val % 2 = 0 → q.val < a.val →
    2 ^ a.val * q.val ^ 2 < 6 * a.val ^ 4 * q.val →
    2 ^ a.val * q.val ^ 2 < 4000000 ∧
    ∀ b : Fin 130, 2 ≤ b.val →
      concatenate b.val [2, a.val, q.val, 2] ≠ 2 ^ a.val * q.val ^ 2 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem cert_e3 :
    ∀ p : Fin 16, p.val.Prime →
    ∀ q : Fin 16, q.val.Prime → p.val < q.val →
    ∀ a : Fin 16, q.val < a.val →
    p.val ^ a.val * q.val ^ 3 < 3 * (p.val + 1) * a.val ^ 4 * q.val →
    p.val ^ a.val * q.val ^ 3 < 4000000 ∧
    ∀ b : Fin 130, 2 ≤ b.val →
      concatenate b.val [p.val, a.val, q.val, 3] ≠ p.val ^ a.val * q.val ^ 3 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem cert_e_ge_a :
    ∀ p : Fin 16, p.val.Prime →
    ∀ q : Fin 16, q.val.Prime → p.val < q.val →
    ∀ a : Fin 17, 2 ≤ a.val →
    ∀ e : Fin 17, a.val ≤ e.val →
    (q.val < a.val ∨ q.val < e.val) →
    (e.val ≠ 2 ∨ (p.val = 2 ∧ a.val % 2 = 0)) →
    p.val ^ a.val * q.val ^ e.val <
      (p.val + 1) * e.val ^ 3 * (a.val * (q.val * e.val)) →
    p.val ^ a.val * q.val ^ e.val < 4000000 ∧
    ∀ b : Fin 130, 2 ≤ b.val →
      concatenate b.val [p.val, a.val, q.val, e.val] ≠
        p.val ^ a.val * q.val ^ e.val := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem cert_a_gt_e :
    ∀ p : Fin 23, p.val.Prime →
    ∀ q : Fin 23, q.val.Prime → p.val < q.val →
    ∀ a : Fin 23,
    ∀ e : Fin 23, 4 ≤ e.val → e.val < a.val → q.val < a.val →
    p.val ^ a.val * q.val ^ e.val <
      (p.val + 1) * a.val ^ 3 * (a.val * (q.val * e.val)) →
    p.val ^ a.val * q.val ^ e.val < 4000000 ∧
    ∀ b : Fin 130, 2 ≤ b.val →
      concatenate b.val [p.val, a.val, q.val, e.val] ≠
        p.val ^ a.val * q.val ^ e.val := by
  decide +kernel

/-- Residual two-prime high-exponent core. -/

theorem HighResidualCore
    {p q a e b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 2 ≤ a) (he : 2 ≤ e)
    (hHigh : q < a ∨ q < e)
    (hResidual : e ≠ 2 ∨ (p = 2 ∧ Even a))
    (hbc : b < c)
    (hSize : ∀ p0 ts, factorTokens (p ^ a * q ^ e) = p0 :: ts →
      p ^ a * q ^ e < (p0 + 1) * (ts.foldr max 0) ^ ts.length * ts.prod)
    (hb : IsDavisIn (p ^ a * q ^ e) b)
    (hc : IsDavisIn (p ^ a * q ^ e) c)
    (hWidth : ∃ t ∈ (factorTokens (p ^ a * q ^ e)).tail,
      (Nat.digits b t).length ≠ (Nat.digits c t).length) :
    False := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hp1le : p + 1 ≤ q := by omega
  have hq3 : 3 ≤ q := by omega
  have hTokens : factorTokens (p ^ a * q ^ e) = [p, a, q, e] :=
    tokens_four hp hq hpq ha he
  have hb2 : 2 ≤ b := hb.1
  have hSize' : p ^ a * q ^ e <
      (p + 1) * (List.foldr max 0 [a, q, e]) ^ 3 * (a * (q * e)) := by
    have h := hSize p [a, q, e] (by simpa using hTokens)
    simpa using h
  set M : ℕ := max a (max q e) with hMdef
  have hSizeM : p ^ a * q ^ e < (p + 1) * M ^ 3 * (a * (q * e)) := by
    simpa [hMdef] using hSize'
  have haM : a ≤ M := by
    rw [hMdef]
    exact le_max_left _ _
  have hqMle : q ≤ M := by
    rw [hMdef]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have heM : e ≤ M := by
    rw [hMdef]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hqM : q < M := by
    rw [hMdef]
    rcases hHigh with h | h
    · exact lt_of_lt_of_le h (le_max_left _ _)
    · exact lt_of_lt_of_le h (le_trans (le_max_right _ _) (le_max_right _ _))
  have hMpos : 0 < M := by omega
  have hp1M : p + 1 < M := by omega
  have hMle : M ≤ a + e := by
    rw [hMdef]
    apply max_le
    · omega
    · apply max_le
      · rcases hHigh with h | h <;> omega
      · omega
  have hnLower : 2 ^ M ≤ p ^ a * q ^ e := by
    have hpa : 2 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp2 a
    have hqe : 2 ^ e ≤ q ^ e := Nat.pow_le_pow_left hq2 e
    have hmul : 2 ^ a * 2 ^ e ≤ p ^ a * q ^ e := Nat.mul_le_mul hpa hqe
    calc
      2 ^ M ≤ 2 ^ (a + e) := Nat.pow_le_pow_right (by decide : 0 < 2) hMle
      _ = 2 ^ a * 2 ^ e := by rw [pow_add]
      _ ≤ p ^ a * q ^ e := hmul
  have hnUpper : p ^ a * q ^ e < M ^ 7 := by
    have hprod : a * (q * e) ≤ M ^ 3 := by
      calc
        a * (q * e) ≤ M * (M * M) := by
          gcongr
        _ = M ^ 3 := by ring
    have h1 : (p + 1) * M ^ 3 * (a * (q * e)) ≤ (p + 1) * M ^ 3 * M ^ 3 :=
      Nat.mul_le_mul_left _ hprod
    have h2a : (p + 1) * M ^ 3 < M * M ^ 3 :=
      Nat.mul_lt_mul_of_pos_right hp1M (pow_pos hMpos 3)
    have h2 : (p + 1) * M ^ 3 * M ^ 3 < M * M ^ 3 * M ^ 3 :=
      Nat.mul_lt_mul_of_pos_right h2a (pow_pos hMpos 3)
    calc
      p ^ a * q ^ e < (p + 1) * M ^ 3 * (a * (q * e)) := hSizeM
      _ ≤ (p + 1) * M ^ 3 * M ^ 3 := h1
      _ < M * M ^ 3 * M ^ 3 := h2
      _ = M ^ 7 := by ring
  have hM36 : M ≤ 36 := by
    by_contra! h37
    have hle : M ^ 7 ≤ 2 ^ M := pow7_le_two_pow M (by omega)
    have hlt : 2 ^ M < M ^ 7 := lt_of_le_of_lt hnLower hnUpper
    exact (not_lt_of_ge hle) hlt
  by_cases hale : a ≤ e
  · -- Branch a ≤ e, so M = e and e must be small.
    have hM_eq : M = e := by
      rw [hMdef]
      have hqe : q ≤ e := by
        rcases hHigh with h | h <;> omega
      rw [max_eq_right hqe, max_eq_right hale]
    have hSize_e : p ^ a * q ^ e < (p + 1) * e ^ 3 * (a * (q * e)) := by
      simpa [hM_eq] using hSizeM
    have he16 : e ≤ 16 := by
      by_contra! h17
      have hqe : q ≤ e := by
        rcases hHigh with h | h <;> omega
      have hpa4 : 4 ≤ p ^ a := by
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
          _ ≤ p ^ a := Nat.pow_le_pow_left hp2 a
      have hqpow : 3 ^ e ≤ q ^ e := Nat.pow_le_pow_left hq3 e
      have hlow : 4 * 3 ^ e ≤ p ^ a * q ^ e := Nat.mul_le_mul hpa4 hqpow
      have hprodpq : (p + 1) * q ≤ e ^ 2 := by
        calc
          (p + 1) * q ≤ q * q := Nat.mul_le_mul_right q hp1le
          _ = q ^ 2 := by ring
          _ ≤ e ^ 2 := Nat.pow_le_pow_left hqe 2
      have hRHS : (p + 1) * e ^ 3 * (a * (q * e)) ≤ e ^ 7 := by
        calc
          (p + 1) * e ^ 3 * (a * (q * e)) = e ^ 4 * ((p + 1) * q) * a := by ring
          _ ≤ e ^ 4 * e ^ 2 * e := by
            exact Nat.mul_le_mul (Nat.mul_le_mul_left (e ^ 4) hprodpq) hale
          _ = e ^ 7 := by ring
      have he36 : e ≤ 36 := by
        rw [hM_eq] at hM36
        exact hM36
      have hnum : e ^ 7 ≤ 4 * 3 ^ e := by
        interval_cases e <;> norm_num
      have hlt : 4 * 3 ^ e < e ^ 7 :=
        lt_of_le_of_lt hlow (lt_of_lt_of_le hSize_e hRHS)
      exact (not_lt_of_ge hnum) hlt
    have hResidual' : e ≠ 2 ∨ (p = 2 ∧ a % 2 = 0) := by
      rcases hResidual with h | ⟨hp_eq, hEven⟩
      · exact Or.inl h
      · refine Or.inr ⟨hp_eq, ?_⟩
        have hdvd : 2 ∣ a := even_iff_two_dvd.mp hEven
        exact Nat.dvd_iff_mod_eq_zero.mp hdvd
    have hcert := cert_e_ge_a ⟨p, by omega⟩ hp ⟨q, by omega⟩ hq hpq
      ⟨a, by omega⟩ ha ⟨e, by omega⟩ hale hHigh hResidual' hSize_e
    have hnBound : p ^ a * q ^ e < 4000000 := hcert.1
    have hconcat : concatenate b [p, a, q, e] = p ^ a * q ^ e := by
      have hval := hb.2.2.2
      rw [hTokens] at hval
      exact hval
    have hlow : 2 * b ^ 3 ≤ p ^ a * q ^ e := by
      rw [← hconcat]
      have hhead := concat_ge_head_mul_pow_three (b := b) (p := p) (a := a) (q := q)
        (e := e) (by omega) (by omega) (by omega) (by omega)
      have hp2b : 2 * b ^ 3 ≤ p * b ^ 3 := Nat.mul_le_mul_right (b ^ 3) hp2
      exact le_trans hp2b hhead
    have hb130 : b < 130 := base_lt_130 hnBound hlow
    have hno := hcert.2 ⟨b, hb130⟩ hb2
    exact hno hconcat
  · -- Branch e < a.  Separate e = 2, e = 3, and e ≥ 4.
    have helt : e < a := by omega
    have ha4 : 4 ≤ a := by
      rcases hHigh with h | h <;> omega
    have hq_lt_a : q < a := by
      rcases hHigh with h | h
      · exact h
      · omega
    have hM_eq_a : M = a := by
      rw [hMdef]
      have hqe_le : max q e ≤ a := max_le hq_lt_a.le helt.le
      exact max_eq_left hqe_le
    have hSize_a : p ^ a * q ^ e <
        (p + 1) * a ^ 3 * (a * (q * e)) := by
      simpa [hM_eq_a] using hSizeM
    by_cases he2 : e = 2
    · -- e = 2
      have hres := hResidual
      rw [he2] at hres
      have hp_eq : p = 2 := by
        rcases hres with h | h
        · exact absurd rfl h
        · exact h.1
      have haEven : Even a := by
        rcases hres with h | h
        · exact absurd rfl h
        · exact h.2
      have haMod : a % 2 = 0 := by
        have hdvd : 2 ∣ a := even_iff_two_dvd.mp haEven
        exact Nat.dvd_iff_mod_eq_zero.mp hdvd
      have hSize_e2 : 2 ^ a * q ^ 2 < 6 * a ^ 4 * q := by
        have h := hSize_a
        rw [he2, hp_eq] at h
        have hring : (2 + 1) * a ^ 3 * (a * (q * 2)) = 6 * a ^ 4 * q := by ring
        rwa [hring] at h
      have hcancel : 2 ^ a * q < 6 * a ^ 4 := by
        have hqpos : 0 < q := hq.pos
        have h' : (2 ^ a * q) * q < (6 * a ^ 4) * q := by
          calc
            (2 ^ a * q) * q = 2 ^ a * q ^ 2 := by ring
            _ < 6 * a ^ 4 * q := hSize_e2
            _ = (6 * a ^ 4) * q := by ring
        exact Nat.lt_of_mul_lt_mul_right h'
      have hge3 : 2 ^ a * 3 ≤ 2 ^ a * q := Nat.mul_le_mul_left _ hq3
      have hlt3 : 2 ^ a * 3 < 6 * a ^ 4 := lt_of_le_of_lt hge3 hcancel
      have h2a : 2 ^ a < 2 * a ^ 4 := by
        have h6 : 6 * a ^ 4 = (2 * a ^ 4) * 3 := by ring
        rw [h6] at hlt3
        exact Nat.lt_of_mul_lt_mul_right hlt3
      have ha16 : a ≤ 16 := by
        by_contra! h17
        have h18 : 18 ≤ a := by omega
        have ha36 : a ≤ 36 := by
          rw [hM_eq_a] at hM36
          exact hM36
        interval_cases a <;> norm_num at h2a
      have hSize_cert : 2 ^ a * q ^ 2 < 6 * a ^ 4 * q := hSize_e2
      have hcert := cert_e2 ⟨q, by omega⟩ hq ⟨a, by omega⟩ ha4 haMod hq_lt_a hSize_cert
      have hnBound : 2 ^ a * q ^ 2 < 4000000 := hcert.1
      have hconcat_p : concatenate b [p, a, q, 2] = p ^ a * q ^ 2 := by
        have hval := hb.2.2.2
        rw [hTokens, he2] at hval
        exact hval
      have hconcat : concatenate b [2, a, q, 2] = 2 ^ a * q ^ 2 := by
        rw [hp_eq] at hconcat_p
        exact hconcat_p
      have hlow : 2 * b ^ 3 ≤ 2 ^ a * q ^ 2 := by
        rw [← hconcat]
        exact concat_ge_head_mul_pow_three (b := b) (p := 2) (a := a) (q := q)
          (e := 2) (by omega) (by omega) (by omega) (by omega)
      have hb130 : b < 130 := base_lt_130 hnBound hlow
      have hno := hcert.2 ⟨b, hb130⟩ hb2
      exact hno hconcat
    · by_cases he3 : e = 3
      · -- e = 3
        have hSize_e3 : p ^ a * q ^ 3 < 3 * (p + 1) * a ^ 4 * q := by
          have h := hSize_a
          rw [he3] at h
          have hring : (p + 1) * a ^ 3 * (a * (q * 3)) =
              3 * (p + 1) * a ^ 4 * q := by ring
          rwa [hring] at h
        have hcancel : p ^ a * q ^ 2 < 3 * (p + 1) * a ^ 4 := by
          have h' : (p ^ a * q ^ 2) * q < (3 * (p + 1) * a ^ 4) * q := by
            calc
              (p ^ a * q ^ 2) * q = p ^ a * q ^ 3 := by ring
              _ < 3 * (p + 1) * a ^ 4 * q := hSize_e3
              _ = (3 * (p + 1) * a ^ 4) * q := by ring
          exact Nat.lt_of_mul_lt_mul_right h'
        have hRHSle : 3 * (p + 1) * a ^ 4 ≤ 3 * q * a ^ 4 := by
          have hp1a : (p + 1) * a ^ 4 ≤ q * a ^ 4 :=
            Nat.mul_le_mul_right (a ^ 4) hp1le
          calc
            3 * (p + 1) * a ^ 4 = 3 * ((p + 1) * a ^ 4) := by ring
            _ ≤ 3 * (q * a ^ 4) := Nat.mul_le_mul_left 3 hp1a
            _ = 3 * q * a ^ 4 := by ring
        have hcomb : p ^ a * q ^ 2 < 3 * q * a ^ 4 :=
          lt_of_lt_of_le hcancel hRHSle
        have hcancel2 : p ^ a * q < 3 * a ^ 4 := by
          have h' : (p ^ a * q) * q < (3 * a ^ 4) * q := by
            calc
              (p ^ a * q) * q = p ^ a * q ^ 2 := by ring
              _ < 3 * q * a ^ 4 := hcomb
              _ = (3 * a ^ 4) * q := by ring
          exact Nat.lt_of_mul_lt_mul_right h'
        have hpa2 : 2 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp2 a
        have hge3 : 2 ^ a * 3 ≤ p ^ a * q := Nat.mul_le_mul hpa2 hq3
        have hlt3 : 2 ^ a * 3 < 3 * a ^ 4 := lt_of_le_of_lt hge3 hcancel2
        have h2a : 2 ^ a < a ^ 4 := by
          have h3 : 3 * a ^ 4 = a ^ 4 * 3 := by ring
          rw [h3] at hlt3
          exact Nat.lt_of_mul_lt_mul_right hlt3
        have ha15 : a ≤ 15 := by
          by_contra! h16
          have ha36 : a ≤ 36 := by
            rw [hM_eq_a] at hM36
            exact hM36
          interval_cases a <;> norm_num at h2a
        have hSize_cert : p ^ a * q ^ 3 < 3 * (p + 1) * a ^ 4 * q := hSize_e3
        have hcert := cert_e3 ⟨p, by omega⟩ hp ⟨q, by omega⟩ hq hpq
          ⟨a, by omega⟩ hq_lt_a hSize_cert
        have hnBound : p ^ a * q ^ 3 < 4000000 := hcert.1
        have hconcat : concatenate b [p, a, q, 3] = p ^ a * q ^ 3 := by
          have hval := hb.2.2.2
          rw [hTokens, he3] at hval
          exact hval
        have hlow : 2 * b ^ 3 ≤ p ^ a * q ^ 3 := by
          rw [← hconcat]
          have hhead := concat_ge_head_mul_pow_three (b := b) (p := p) (a := a)
            (q := q) (e := 3) (by omega) (by omega) (by omega) (by omega)
          have hp2b : 2 * b ^ 3 ≤ p * b ^ 3 := Nat.mul_le_mul_right (b ^ 3) hp2
          exact le_trans hp2b hhead
        have hb130 : b < 130 := base_lt_130 hnBound hlow
        have hno := hcert.2 ⟨b, hb130⟩ hb2
        exact hno hconcat
      · -- e ≥ 4 and e < a
        have he4 : 4 ≤ e := by omega
        have hRHSle : (p + 1) * a ^ 3 * (a * (q * e)) ≤ a ^ 6 * e := by
          have hprodpq : (p + 1) * q ≤ a ^ 2 := by
            calc
              (p + 1) * q ≤ q * q := Nat.mul_le_mul_right q hp1le
              _ = q ^ 2 := by ring
              _ ≤ a ^ 2 := Nat.pow_le_pow_left hq_lt_a.le 2
          calc
            (p + 1) * a ^ 3 * (a * (q * e)) = a ^ 4 * ((p + 1) * q) * e := by ring
            _ ≤ a ^ 4 * a ^ 2 * e := by
              exact Nat.mul_le_mul (Nat.mul_le_mul_left (a ^ 4) hprodpq) (le_refl e)
            _ = a ^ 6 * e := by ring
        have hnUpper2 : p ^ a * q ^ e < a ^ 6 * e :=
          lt_of_lt_of_le hSize_a hRHSle
        have hpa2 : 2 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp2 a
        have hq3e : 3 ^ e ≤ q ^ e := Nat.pow_le_pow_left hq3 e
        have hnLower2 : 2 ^ a * 3 ^ e ≤ p ^ a * q ^ e :=
          Nat.mul_le_mul hpa2 hq3e
        have he81 : 81 * e ≤ 4 * 3 ^ e := g_le_three_pow e he4
        have hstep : (81 * 2 ^ a) * 3 ^ e < (4 * a ^ 6) * 3 ^ e := by
          calc
            (81 * 2 ^ a) * 3 ^ e = 81 * (2 ^ a * 3 ^ e) := by ring
            _ < 81 * (a ^ 6 * e) :=
              Nat.mul_lt_mul_of_pos_left
                (lt_of_le_of_lt hnLower2 hnUpper2) (by norm_num : 0 < 81)
            _ = a ^ 6 * (81 * e) := by ring
            _ ≤ a ^ 6 * (4 * 3 ^ e) := Nat.mul_le_mul_left (a ^ 6) he81
            _ = (4 * a ^ 6) * 3 ^ e := by ring
        have hfinal : 81 * 2 ^ a < 4 * a ^ 6 :=
          Nat.lt_of_mul_lt_mul_right hstep
        have ha22 : a ≤ 22 := by
          by_contra! h23
          have ha36 : a ≤ 36 := by
            rw [hM_eq_a] at hM36
            exact hM36
          have hnum : 4 * a ^ 6 ≤ 81 * 2 ^ a := by
            interval_cases a <;> norm_num
          exact (not_lt_of_ge hnum) hfinal
        have hSize_cert : p ^ a * q ^ e <
            (p + 1) * a ^ 3 * (a * (q * e)) := hSize_a
        have hcert := cert_a_gt_e ⟨p, by omega⟩ hp ⟨q, by omega⟩ hq hpq
          ⟨a, by omega⟩ ⟨e, by omega⟩ he4 helt hq_lt_a hSize_cert
        have hnBound : p ^ a * q ^ e < 4000000 := hcert.1
        have hconcat : concatenate b [p, a, q, e] = p ^ a * q ^ e := by
          have hval := hb.2.2.2
          rw [hTokens] at hval
          exact hval
        have hlow : 2 * b ^ 3 ≤ p ^ a * q ^ e := by
          rw [← hconcat]
          have hhead := concat_ge_head_mul_pow_three (b := b) (p := p) (a := a)
            (q := q) (e := e) (by omega) (by omega) (by omega) (by omega)
          have hp2b : 2 * b ^ 3 ≤ p * b ^ 3 := Nat.mul_le_mul_right (b ^ 3) hp2
          exact le_trans hp2b hhead
        have hb130 : b < 130 := base_lt_130 hnBound hlow
        have hno := hcert.2 ⟨b, hb130⟩ hb2
        exact hno hconcat

/-! ### Easy residual facts -/

private lemma mod4_of_dvd_sub2 {N B : ℕ} (hNpos : 0 < N) (hBeven : Even B)
    (hN4 : 4 ∣ N) (hBN : B ∣ N - 2) : B % 4 = 2 := by
  obtain ⟨k, hk⟩ := hN4
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk, hk0] at hNpos
    omega
  have hNsub : N - 2 = 4 * (k - 1) + 2 := by
    rw [hk]
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1]
    rw [mul_add, mul_one]
    omega
  have hN2mod : (N - 2) % 4 = 2 := by
    rw [hNsub]
    omega
  obtain ⟨t, ht⟩ := hBeven
  have hB2 : B = 2 * t := by omega
  by_cases htEven : Even t
  · obtain ⟨s, hs⟩ := htEven
    have hBs : B = 4 * s := by omega
    obtain ⟨m, hm⟩ := hBN
    have h4dvd : 4 ∣ N - 2 := by
      refine ⟨s * m, ?_⟩
      rw [hm, hBs]
      ring
    obtain ⟨u, hu⟩ := h4dvd
    have hzero : (N - 2) % 4 = 0 := by
      rw [hu]
      simp
    omega
  · have htOdd : Odd t := Nat.not_even_iff_odd.mp htEven
    obtain ⟨s, hs⟩ := htOdd
    have hBs : B = 4 * s + 2 := by omega
    rw [hBs]
    omega

/-- The `(2,1)` square residual satisfies `4 ≤ a`, `q < 2^(a-1)` and both
bases are `2 mod 4`. -/
theorem LowSquareTwoOneFacts
    {q a b c : ℕ}
    (hq : q.Prime) (h2q : 2 < q)
    (ha : 2 ≤ a) (haEven : Even a)
    (hbc : b < c) (h2b : 2 < b)
    (hCq1 : (Nat.digits c q).length = 1)
    (hEqB : 2 ^ a * q ^ 2 = 2 * b ^ 4 + a * b ^ 3 + q * b + 2)
    (hEqC : 2 ^ a * q ^ 2 = 2 * c ^ 3 + a * c ^ 2 + q * c + 2) :
    4 ≤ a ∧ q < 2 ^ (a - 1) ∧ b % 4 = 2 ∧ c % 4 = 2 := by
  have hc_gt1 : 1 < c := by omega
  have hqc : q < c := by
    have hle : (Nat.digits c q).length ≤ 1 := by omega
    have h := (Nat.digits_length_le_iff hc_gt1 q).mp hle
    simpa using h
  have ha4 : 4 ≤ a := by
    by_contra hlt
    have heven : a % 2 = 0 := Nat.even_iff.mp haEven
    have ha2 : a = 2 := by omega
    subst a
    norm_num at hEqC
    have hq2_lt_q3 : 2 * q ^ 2 < q ^ 3 := by
      have hqge3 : 3 ≤ q := by omega
      nlinarith [hqge3]
    have hq3_lt_c3 : q ^ 3 < c ^ 3 :=
      Nat.pow_lt_pow_left hqc (by decide : 3 ≠ 0)
    have hlow : 4 * q ^ 2 < 2 * c ^ 3 := by
      nlinarith [hq2_lt_q3, hq3_lt_c3]
    have hrest : 0 ≤ 2 * c ^ 2 + q * c + 2 := by positivity
    nlinarith [hEqC, hlow, hrest]
  have hn_lower : 2 * q ^ 3 < 2 ^ a * q ^ 2 := by
    rw [hEqC]
    have hstep : 2 * q ^ 3 < 2 * c ^ 3 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hqc (by decide : 3 ≠ 0))
        (by decide : 0 < 2)
    have hle : 2 * c ^ 3 ≤ 2 * c ^ 3 + a * c ^ 2 + q * c + 2 := by omega
    exact lt_of_lt_of_le hstep hle
  have hqBound : q < 2 ^ (a - 1) := by
    have ha1 : a = (a - 1) + 1 := by omega
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
      conv_lhs => rw [ha1]
      rw [pow_add]
      norm_num
      ring
    have h1 : 2 * q ^ 3 < 2 * (2 ^ (a - 1) * q ^ 2) := by
      simpa [hpow, mul_assoc] using hn_lower
    have h2 : q ^ 3 < 2 ^ (a - 1) * q ^ 2 :=
      (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp h1
    have hq3 : q ^ 3 = q * q ^ 2 := by ring
    rw [hq3] at h2
    exact Nat.lt_of_mul_lt_mul_right h2
  have hqOdd : Odd q := hq.odd_iff.mpr (by omega : 3 ≤ q)
  have hqNotEven : ¬ Even q := Nat.not_even_iff_odd.mpr hqOdd
  have hN_even : Even (2 ^ a * q ^ 2) :=
    (even_two.pow_of_ne_zero (by omega : a ≠ 0)).mul_right (q ^ 2)
  have hbEven : Even b := by
    have hRHS_even : Even (2 * b ^ 4 + a * b ^ 3 + q * b + 2) := by
      simpa [hEqB] using hN_even
    simpa [parity_simps, haEven, hqNotEven] using hRHS_even
  have hcEven : Even c := by
    have hRHS_even : Even (2 * c ^ 3 + a * c ^ 2 + q * c + 2) := by
      simpa [hEqC] using hN_even
    simpa [parity_simps, haEven, hqNotEven] using hRHS_even
  have hNpos : 0 < 2 ^ a * q ^ 2 := by positivity
  have hN4 : 4 ∣ 2 ^ a * q ^ 2 := by
    have hpow4 : 2 ^ a = 4 * 2 ^ (a - 2) := by
      have : a = (a - 2) + 2 := by omega
      conv_lhs => rw [this]
      rw [pow_add]
      norm_num
      ring
    rw [hpow4]
    refine ⟨2 ^ (a - 2) * q ^ 2, ?_⟩
    ring
  have hb_dvd : b ∣ 2 ^ a * q ^ 2 - 2 := by
    refine ⟨2 * b ^ 3 + a * b ^ 2 + q, ?_⟩
    rw [hEqB]
    have hsub : 2 * b ^ 4 + a * b ^ 3 + q * b + 2 - 2 =
        2 * b ^ 4 + a * b ^ 3 + q * b := by omega
    rw [hsub]
    ring
  have hc_dvd : c ∣ 2 ^ a * q ^ 2 - 2 := by
    refine ⟨2 * c ^ 2 + a * c + q, ?_⟩
    rw [hEqC]
    have hsub : 2 * c ^ 3 + a * c ^ 2 + q * c + 2 - 2 =
        2 * c ^ 3 + a * c ^ 2 + q * c := by omega
    rw [hsub]
    ring
  have hbMod := mod4_of_dvd_sub2 hNpos hbEven hN4 hb_dvd
  have hcMod := mod4_of_dvd_sub2 hNpos hcEven hN4 hc_dvd
  exact ⟨ha4, hqBound, hbMod, hcMod⟩

/-- In the `(3,2)` square residual the second base is strictly below `q`. -/
theorem LowSquareThreeTwoCq
    {q a b c : ℕ}
    (hq : q.Prime) (h2q : 2 < q) (_ha : 2 ≤ a)
    (hbc : b < c) (h2b : 2 < b)
    (hCq2 : (Nat.digits c q).length = 2)
    (hEqC : 2 ^ a * q ^ 2 = 2 * c ^ 4 + a * c ^ 3 + q * c + 2) :
    c < q := by
  have hc1 : 1 < c := by omega
  have hc_le_q : c ≤ q := by
    have hlt : 1 < (Nat.digits c q).length := by omega
    have h := (Nat.lt_digits_length_iff hc1 q).mp hlt
    simpa using h
  by_contra hnot
  have hceq : c = q := by omega
  subst q
  have hdvd_lhs : c ∣ 2 ^ a * c ^ 2 := ⟨2 ^ a * c, by ring⟩
  have hdvd_rest : c ∣ 2 * c ^ 4 + a * c ^ 3 + c * c :=
    ⟨2 * c ^ 3 + a * c ^ 2 + c, by ring⟩
  have hdvd_all : c ∣ 2 * c ^ 4 + a * c ^ 3 + c * c + 2 := by
    rw [← hEqC]
    simpa [mul_assoc] using hdvd_lhs
  have hdvd_two : c ∣ 2 := by
    have := Nat.dvd_sub hdvd_all hdvd_rest
    simpa using this
  have hc_le_two : c ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hdvd_two
  omega

/-- The width `(3,1)` subcase of the low-square residual is impossible. -/
theorem LowSquareThreeOneImpossible
    {q a b c : ℕ}
    (hq : q.Prime) (h2q : 2 < q)
    (ha : 2 ≤ a) (haEven : Even a)
    (hbc : b < c) (h2b : 2 < b) (hab : a < b)
    (hBq3 : (Nat.digits b q).length = 3)
    (hCq1 : (Nat.digits c q).length = 1)
    (hEqB : 2 ^ a * q ^ 2 = 2 * b ^ 5 + a * b ^ 4 + q * b + 2)
    (hEqC : 2 ^ a * q ^ 2 = 2 * c ^ 3 + a * c ^ 2 + q * c + 2) :
    False := by
  have hb_gt1 : 1 < b := by omega
  have hc_gt1 : 1 < c := by omega
  have hb2q : b ^ 2 ≤ q := by
    have hlt : 2 < (Nat.digits b q).length := by omega
    have h := (Nat.lt_digits_length_iff hb_gt1 q).mp hlt
    simpa using h
  have hqc : q < c := by
    have hle : (Nat.digits c q).length ≤ 1 := by omega
    have h := (Nat.digits_length_le_iff hc_gt1 q).mp hle
    simpa using h
  have hn_lower : 2 * q ^ 3 < 2 ^ a * q ^ 2 := by
    rw [hEqC]
    have hstep : 2 * q ^ 3 < 2 * c ^ 3 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hqc (by decide : 3 ≠ 0))
        (by decide : 0 < 2)
    have hle : 2 * c ^ 3 ≤ 2 * c ^ 3 + a * c ^ 2 + q * c + 2 := by omega
    exact lt_of_lt_of_le hstep hle
  have hqBound : q < 2 ^ (a - 1) := by
    have ha1 : a = (a - 1) + 1 := by omega
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
      conv_lhs => rw [ha1]
      rw [pow_add]
      norm_num
      ring
    have h1 : 2 * q ^ 3 < 2 * (2 ^ (a - 1) * q ^ 2) := by
      simpa [hpow, mul_assoc] using hn_lower
    have h2 : q ^ 3 < 2 ^ (a - 1) * q ^ 2 :=
      (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp h1
    have hq3 : q ^ 3 = q * q ^ 2 := by ring
    rw [hq3] at h2
    exact Nat.lt_of_mul_lt_mul_right h2
  have ha4 : 4 ≤ a := by
    by_contra hlt
    have heven : a % 2 = 0 := Nat.even_iff.mp haEven
    have ha2 : a = 2 := by omega
    have : q < 2 := by simpa [ha2] using hqBound
    omega
  have hb_upper : 2 ^ a * q ^ 2 < 4 * b ^ 3 * q := by
    have hb2q' : b ^ 5 ≤ b ^ 3 * q := by
      calc
        b ^ 5 = b ^ 3 * b ^ 2 := by ring
        _ ≤ b ^ 3 * q := Nat.mul_le_mul_left _ hb2q
    have hA1 : 2 * b ^ 5 ≤ 2 * (b ^ 3 * q) := Nat.mul_le_mul_left 2 hb2q'
    have hA2 : a * b ^ 4 < b ^ 3 * q := by
      calc
        a * b ^ 4 < b * b ^ 4 :=
          Nat.mul_lt_mul_of_pos_right hab (pow_pos (by omega : 0 < b) 4)
        _ = b ^ 5 := by ring
        _ ≤ b ^ 3 * q := hb2q'
    have h2bb : 2 * b < b ^ 3 := by
      have hb2 : 2 < b := h2b
      calc
        2 * b < b * b := Nat.mul_lt_mul_of_pos_right hb2 (by omega : 0 < b)
        _ = b ^ 2 := by ring
        _ < b ^ 2 * b := by
          have : b ^ 2 * 1 < b ^ 2 * b :=
            Nat.mul_lt_mul_of_pos_left (by omega : 1 < b)
              (pow_pos (by omega : 0 < b) 2)
          simpa using this
        _ = b ^ 3 := by ring
    have hA3 : q * b + 2 < b ^ 3 * q := by
      have h2lt : 2 < q * b := by
        calc
          2 < q := h2q
          _ = q * 1 := (mul_one q).symm
          _ ≤ q * b := Nat.mul_le_mul_left q (by omega : 1 ≤ b)
      have hstep1 : q * b + 2 < 2 * (q * b) := by omega
      have hstep2 : 2 * (q * b) < b ^ 3 * q := by
        have := Nat.mul_lt_mul_of_pos_right h2bb hq.pos
        simpa [mul_assoc, mul_comm, mul_left_comm] using this
      exact lt_trans hstep1 hstep2
    rw [hEqB]
    nlinarith [hA1, hA2, hA3]
  have hb_lower : 2 ^ (a - 2) < b := by
    have h1 : 2 ^ a * q < 4 * b ^ 3 := by
      have hq2eq : q ^ 2 = q * q := by ring
      have h2 : 2 ^ a * (q * q) < (4 * b ^ 3) * q := by
        simpa [hq2eq, mul_assoc] using hb_upper
      have h3 : (2 ^ a * q) * q < (4 * b ^ 3) * q := by
        simpa [mul_assoc] using h2
      exact Nat.lt_of_mul_lt_mul_right h3
    have h4 : 2 ^ a * b ^ 2 < 4 * b ^ 3 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left (2 ^ a) hb2q) h1
    have h5 : 2 ^ a * b ^ 2 < (4 * b) * b ^ 2 := by
      simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h4
    have h6 : 2 ^ a < 4 * b := Nat.lt_of_mul_lt_mul_right h5
    have hpow2 : 2 ^ a = 4 * 2 ^ (a - 2) := by
      have : a = (a - 2) + 2 := by omega
      conv_lhs => rw [this]
      rw [pow_add]
      norm_num
      ring
    have h7 : 4 * 2 ^ (a - 2) < 4 * b := by simpa [hpow2] using h6
    exact (Nat.mul_lt_mul_left (by decide : 0 < 4)).mp h7
  have hb2_gt : 2 ^ (a - 1) < b ^ 2 := by
    have hexp : a - 1 ≤ 2 * (a - 2) := by omega
    have hpow_le : 2 ^ (a - 1) ≤ 2 ^ (2 * (a - 2)) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hexp
    have hsq_eq : (2 ^ (a - 2)) ^ 2 = 2 ^ (2 * (a - 2)) := by
      rw [← pow_mul]
      congr 1
      ring
    calc
      2 ^ (a - 1) ≤ (2 ^ (a - 2)) ^ 2 := by simpa [hsq_eq] using hpow_le
      _ < b ^ 2 := Nat.pow_lt_pow_left hb_lower (by decide : 2 ≠ 0)
  omega


end OMA.A384537H2Skel

namespace OMA.R_oeis_a384537_R1_H2_R1

open OMA.S_oeis_a384537

/-- Residual low-square core for exponent `2`, base widths `(2,1)`. -/
def H1 : Prop :=
    ∀ {q a b c : ℕ},
    q.Prime → 2 < q →
    2 ≤ a → a ≤ q → Even a →
    ¬ (2 + 1) * q ^ 2 ≤ 2 ^ a →
    IsDavisIn (2 ^ a * q ^ 2) b → IsDavisIn (2 ^ a * q ^ 2) c →
    b < c →
    max a 2 < b →
    (Nat.digits b q).length = 2 →
    (Nat.digits c q).length = 1 →
    2 ^ a * q ^ 2 = 2 * b ^ 4 + a * b ^ 3 + q * b + 2 →
    2 ^ a * q ^ 2 = 2 * c ^ 3 + a * c ^ 2 + q * c + 2 →
    (∀ p ts, factorTokens (2 ^ a * q ^ 2) = p :: ts →
      2 ^ a * q ^ 2 < (p + 1) * (ts.foldr max 0) ^ ts.length * ts.prod) →
    4 ≤ a → q < 2 ^ (a - 1) →
    b % 4 = 2 → c % 4 = 2 →
    False

/-- Residual low-square core for exponent `2`, base widths `(3,2)`. -/
def H2 : Prop :=
    ∀ {q a b c : ℕ},
    q.Prime → 2 < q →
    2 ≤ a → a ≤ q → Even a →
    ¬ (2 + 1) * q ^ 2 ≤ 2 ^ a →
    IsDavisIn (2 ^ a * q ^ 2) b → IsDavisIn (2 ^ a * q ^ 2) c →
    b < c →
    max a 2 < b →
    (Nat.digits b q).length = 3 →
    (Nat.digits c q).length = 2 →
    c < q →
    2 ^ a * q ^ 2 = 2 * b ^ 5 + a * b ^ 4 + q * b + 2 →
    2 ^ a * q ^ 2 = 2 * c ^ 4 + a * c ^ 3 + q * c + 2 →
    (∀ p ts, factorTokens (2 ^ a * q ^ 2) = p :: ts →
      2 ^ a * q ^ 2 < (p + 1) * (ts.foldr max 0) ^ ts.length * ts.prod) →
    False

/-- Residual low-cube core for exponent `3`, base widths `(2,1)`. -/
def H3 : Prop :=
    ∀ {p q a b c : ℕ},
    p.Prime → q.Prime → p < q →
    2 ≤ a → a ≤ q → a % 3 ≠ 1 →
    IsDavisIn (p ^ a * q ^ 3) b → IsDavisIn (p ^ a * q ^ 3) c →
    b < c →
    max a 3 < b →
    b ≤ q → q < c →
    (Nat.digits b q).length = 2 →
    (Nat.digits c q).length = 1 →
    p ^ a * q ^ 3 = p * b ^ 4 + a * b ^ 3 + q * b + 3 →
    p ^ a * q ^ 3 = p * c ^ 3 + a * c ^ 2 + q * c + 3 →
    (∀ p0 ts, factorTokens (p ^ a * q ^ 3) = p0 :: ts →
      p ^ a * q ^ 3 < (p0 + 1) * (ts.foldr max 0) ^ ts.length * ts.prod) →
    False

/-- Residual core for at least three distinct prime factors. -/
def H4 : Prop :=
    ∀ {n b c : ℕ},
    3 ≤ n.primeFactors.card →
    b < c →
    n.factorization (n.primeFactors.sup id) ≠ 1 →
    ¬ (Odd n ∧ IsSquare n ∧ Even n.primeFactors.card) →
    IsDavisIn n b → IsDavisIn n c →
    (∃ t ∈ (factorTokens n).tail,
      (Nat.digits b t).length ≠ (Nat.digits c t).length) →
    False

open OMA.A384537H2Skel

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a384537_R1.H2 := by
  intro h1 h2 h3 h4
  intro n b c hbc hnSq hnPP hRest hLastPow hTwoPow hTwoCub hTwoSq hTwoOddSq
    hOddSqEven hSup hLow hSize hb hc hWidth
  have hcard2 : 2 ≤ n.primeFactors.card :=
    Finset.one_lt_card_iff_nontrivial.mpr
      ((Nat.not_isPrimePow_iff_nontrivial_of_two_le
        (by have := hb.2.1; omega)).mp hnPP)
  by_cases hcardEq : n.primeFactors.card = 2
  · obtain ⟨p, q, a, e, hp, hq, hpq, ha0, he0, hform⟩ :=
      two_prime_decomp hb.2.1 hcardEq
    subst n
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have ha1 : a = 1 := by omega
      apply hLastPow
      refine ⟨p, q, e, hp, hq, hpq, he0, ?_⟩
      simp [ha1]
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      have hsupq := (two_prime_sup_factorization hp hq hpq ha0 he0).1
      have hfacq := (two_prime_sup_factorization hp hq hpq ha0 he0).2
      apply hSup
      rw [hsupq, hfacq, he1]
    by_cases heEq2 : e = 2
    · subst e
      by_cases haEven : Even a
      · by_cases hp2 : p = 2
        · subst p
          by_cases haq : a ≤ q
          · by_cases hLarge : (2 + 1) * q ^ 2 ≤ 2 ^ a
            · exact hTwoSq ⟨2, q, a, Nat.prime_two, hq, by omega, ha2, haq, hLarge, rfl⟩
            · have hlowdata := hLow 2 q a 2 Nat.prime_two hq (by omega) ha2 haq
                (Or.inl rfl) rfl
              obtain ⟨hAbove, hWidthLt, hWidthLe, _⟩ := hlowdata
              have hWidthLe3 : (Nat.digits b q).length ≤ 3 := by simpa using hWidthLe
              have hCpos : 0 < (Nat.digits c q).length :=
                List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hq.ne_zero)
              have hBpos : 0 < (Nat.digits b q).length := by omega
              have hWcases : (Nat.digits b q).length = 2 ∨
                  (Nat.digits b q).length = 3 := by omega
              rcases hWcases with hW2 | hW3
              · have hC1 : (Nat.digits c q).length = 1 := by omega
                have hab : a < b := (max_lt_iff.mp hAbove).1
                have h2b : 2 < b := (max_lt_iff.mp hAbove).2
                have hac : a < c := by omega
                have h2c : 2 < c := by omega
                have hEqB := equation_square_two_one_b hq (by omega) ha2 hb hab h2b hW2
                have hEqC := equation_square_two_one_c hq (by omega) ha2 hc hac h2c hC1
                have hFacts := LowSquareTwoOneFacts hq (by omega) ha2 haEven hbc h2b
                  hC1 hEqB hEqC
                exact h1 hq (by omega) ha2 haq haEven hLarge hb hc
                  hbc hAbove hW2 hC1 hEqB hEqC hSize hFacts.1 hFacts.2.1
                  hFacts.2.2.1 hFacts.2.2.2
              · by_cases hC2 : (Nat.digits c q).length = 2
                · have hab : a < b := (max_lt_iff.mp hAbove).1
                  have h2b : 2 < b := (max_lt_iff.mp hAbove).2
                  have hac : a < c := by omega
                  have h2c : 2 < c := by omega
                  have hEqB := equation_square_three_two_b hq (by omega) ha2 hb
                    hab h2b hW3
                  have hEqC := equation_square_three_two_c hq (by omega) ha2 hc
                    hac h2c hC2
                  have hCq := LowSquareThreeTwoCq hq (by omega) ha2 hbc h2b hC2 hEqC
                  exact h2 hq (by omega) ha2 haq haEven hLarge hb hc
                    hbc hAbove hW3 hC2 hCq hEqB hEqC hSize
                · have hC1 : (Nat.digits c q).length = 1 := by omega
                  have hab : a < b := (max_lt_iff.mp hAbove).1
                  have h2b : 2 < b := (max_lt_iff.mp hAbove).2
                  have hac : a < c := by omega
                  have h2c : 2 < c := by omega
                  have hEqB := equation_square_three_two_b hq (by omega) ha2 hb
                    hab h2b hW3
                  have hEqC := equation_square_two_one_c hq (by omega) ha2 hc
                    hac h2c hC1
                  exact LowSquareThreeOneImpossible hq (by omega) ha2 haEven hbc h2b hab
                    hW3 hC1 hEqB hEqC
          · have hqa : q < a := by omega
            exact HighResidualCore hp hq hpq ha2 (by decide : 2 ≤ 2)
              (Or.inl hqa) (Or.inr ⟨rfl, haEven⟩) hbc hSize hb hc hWidth
        · have hpOdd : Odd p := hp.odd_iff.mpr (by have := hp.two_le; omega)
          have hqOdd : Odd q := hq.odd_iff.mpr (by have := hp.two_le; omega)
          have hOddN : Odd (p ^ a * q ^ 2) := (hpOdd.pow).mul (hqOdd.pow)
          have hSqN : IsSquare (p ^ a * q ^ 2) := by
            obtain ⟨k, hk⟩ := haEven
            have hak : a = 2 * k := by omega
            refine ⟨p ^ k * q, ?_⟩
            calc
              p ^ a * q ^ 2 = (p ^ k) ^ 2 * q ^ 2 := by
                rw [hak, mul_comm 2 k, ← pow_mul]
              _ = (p ^ k * q) * (p ^ k * q) := by ring
          have hpf := primeFactors_two_powers hp hq hpq ha0 (by decide : 0 < 2)
          have hCardN : (p ^ a * q ^ 2).primeFactors.card = 2 := by
            rw [hpf]
            exact Finset.card_pair hpq.ne
          have hEvenCard : Even (p ^ a * q ^ 2).primeFactors.card := by
            rw [hCardN]
            exact even_two
          exact hOddSqEven ⟨hOddN, hSqN, hEvenCard⟩
      · have haOdd : a % 2 = 1 := by
          have hodd : Odd a := Nat.not_even_iff_odd.mp haEven
          exact Nat.odd_iff.mp hodd
        have ha3 : 3 ≤ a := by omega
        exact hTwoOddSq ⟨p, q, a, hp, hq, hpq, ha3, haOdd, rfl⟩
    · have he3 : 3 ≤ e := by omega
      by_cases heEq3 : e = 3
      · subst e
        by_cases haq : a ≤ q
        · by_cases haMod : a % 3 = 1
          · exact hTwoCub ⟨p, q, a, hp, hq, hpq, ha2, haq, haMod, rfl⟩
          · have hlowdata := hLow p q a 3 hp hq hpq ha2 haq (Or.inr rfl) rfl
            obtain ⟨hAbove, hWidthLt, hWidthLe, hCube⟩ := hlowdata
            obtain ⟨hBq, hqC⟩ := hCube rfl
            have hWidthLe2 : (Nat.digits b q).length ≤ 2 := by simpa using hWidthLe
            have hCpos : 0 < (Nat.digits c q).length :=
              List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hq.ne_zero)
            have hBq2 : (Nat.digits b q).length = 2 := by
              have hposB : 0 < (Nat.digits b q).length := by omega
              omega
            have hCq1 : (Nat.digits c q).length = 1 := by omega
            have hab : a < b := (max_lt_iff.mp hAbove).1
            have h3b : 3 < b := (max_lt_iff.mp hAbove).2
            have hac : a < c := by omega
            have h3c : 3 < c := by omega
            have hEqB := equation_cube_two_one_b hp hq hpq ha2 hb hab h3b hBq2
            have hEqC := equation_cube_two_one_c hp hq hpq ha2 hc hac h3c hCq1
            exact h3 hp hq hpq ha2 haq haMod hb hc hbc hAbove
              hBq hqC hBq2 hCq1 hEqB hEqC hSize
        · have hqa : q < a := by omega
          exact HighResidualCore hp hq hpq ha2 (by decide : 2 ≤ 3)
            (Or.inl hqa) (Or.inl (by decide : 3 ≠ 2)) hbc hSize hb hc hWidth
      · by_cases hHigh : q < a ∨ q < e
        · exact HighResidualCore hp hq hpq ha2 (by omega : 2 ≤ e) hHigh
            (Or.inl (by omega : e ≠ 2)) hbc hSize hb hc hWidth
        · have haq : a ≤ q := by omega
          have heq : e ≤ q := by omega
          exact hTwoPow ⟨p, q, a, e, hp, hq, hpq, ha2, haq, by omega, heq, rfl⟩
  · have hcard3 : 3 ≤ n.primeFactors.card := by omega
    exact h4 hcard3 hbc hSup hOddSqEven hb hc hWidth


end OMA.R_oeis_a384537_R1_H2_R1
