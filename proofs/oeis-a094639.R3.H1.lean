import OMAReductions.R_oeis_a094639_R3

/-!
# No Rational Roots for Odd-Degree Catalan-Square Polynomials (`oeis-a094639.R3.H1`)

Proves `OMA.R_oeis_a094639_R3.H1`: for every `m ≥ 1`, `catalanSqPoly (2 * m + 1)` has no
rational root.

## Proof Outline
1. Since all coefficients `C_k^2` are strictly positive and `C_0^2 = 1`, any rational root
   `r` must be strictly negative. Writing `r = -a / b` in lowest terms (`a, b ≥ 1`,
   `Nat.Coprime a b`) and clearing `b ^ n` forces `a ∣ b ^ n`, hence `a = 1` and `r = -1 / b`.
2. From `(k + 2) * C_{k+1} = 2 * (2 * k + 1) * C_k`, the consecutive term ratio
   `t_{k+1} / t_k = (2 * (2 * k + 1) / (k + 2))^2 / b` is strictly increasing in `k` and
   strictly less than `16 / b`.
3. For `b ≥ 16`, `t_{k+1} < t_k` for all `k`, so grouping consecutive pairs yields
   `P_{2m+1}(-1/b) = ∑_{j=0}^m (t_{2j} - t_{2j+1}) > 0`.
4. For each `1 ≤ b ≤ 15`, `S(m) = P_{2m+1}(-1/b)` is unimodal: nondecreasing up to the
   explicit threshold `M_inc(b)` (staying `≥ S(0) = 1 - 1/b > 0` for `b ≥ 2`) and
   nonincreasing thereafter. Checking the two adjacent sign-straddling values at
   `m_star(b)` (`> 0`) and `m_star(b) + 1` (`< 0`) via an exact linear-time integer
   Horner recurrence (`decide +kernel`) rules out `S(m) = 0` for all `m ≥ 1`.
-/

namespace OMA.Proof_oeis_a094639_R3_H1

open Polynomial OMA.S_oeis_a094639

private lemma catalan_pos (n : ℕ) : 0 < catalan n := by
  by_contra h
  have h0 : catalan n = 0 := Nat.eq_zero_of_not_pos h
  have hc := succ_mul_catalan_eq_centralBinom n
  rw [h0, mul_zero] at hc
  exact (Nat.centralBinom_pos n).ne hc

private lemma catalan_succ_mul (k : ℕ) :
    (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
  have h1 := succ_mul_catalan_eq_centralBinom (k + 1)
  have h2 := succ_mul_catalan_eq_centralBinom k
  have hcb := Nat.succ_mul_centralBinom_succ k
  have hmul : (k + 1) * ((k + 2) * catalan (k + 1)) =
      (k + 1) * (2 * (2 * k + 1) * catalan k) := by
    calc
      (k + 1) * ((k + 2) * catalan (k + 1))
          = (k + 1) * Nat.centralBinom (k + 1) := by rw [h1]
      _ = 2 * (2 * k + 1) * Nat.centralBinom k := hcb
      _ = 2 * (2 * k + 1) * ((k + 1) * catalan k) := by rw [← h2]
      _ = (k + 1) * (2 * (2 * k + 1) * catalan k) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul

private lemma eval_catalanSqPoly (n : ℕ) (r : ℚ) :
    (catalanSqPoly n).eval r = ∑ k ∈ Finset.range (n + 1), (catalan k : ℚ) ^ 2 * r ^ k := by
  simp [catalanSqPoly, eval_finsetSum]

private lemma rational_root_eq_neg_inv {n : ℕ} {r : ℚ} (hr : (catalanSqPoly n).eval r = 0) :
    ∃ b : ℕ, 1 ≤ b ∧ r = -(1 : ℚ) / (b : ℚ) := by
  have hneg : r < 0 := by
    by_contra hge
    push Not at hge
    have hpos : (0 : ℚ) < (catalanSqPoly n).eval r := by
      rw [eval_catalanSqPoly]
      have h0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
      have hterm : (0 : ℚ) < (catalan 0 : ℚ) ^ 2 * r ^ 0 := by simp
      have hnonneg : ∀ k ∈ Finset.range (n + 1), (0 : ℚ) ≤ (catalan k : ℚ) ^ 2 * r ^ k := by
        intro k _
        positivity
      exact lt_of_lt_of_le hterm (Finset.single_le_sum hnonneg h0)
    linarith
  have hnum_neg : r.num < 0 := by
    have hdiv := Rat.num_div_den r
    have hden_pos : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast r.pos
    have hq : (r.num : ℚ) < 0 := by
      have : (r.num : ℚ) / (r.den : ℚ) < 0 := by rwa [hdiv]
      exact (div_neg_iff.mp this).elim
        (fun h => absurd h.2 (not_lt.mpr hden_pos.le))
        (fun h => h.1)
    exact_mod_cast hq
  set a : ℕ := r.num.natAbs
  set b : ℕ := r.den
  have ha_pos : 1 ≤ a := by
    have : r.num ≠ 0 := hnum_neg.ne
    exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr this)
  have hb_pos : 1 ≤ b := r.pos
  have hnum_eq : r.num = -(a : ℤ) := by
    dsimp only [a]
    omega
  have hr_eq : r = -(a : ℚ) / (b : ℚ) := by
    rw [← Rat.num_div_den r, hnum_eq]
    simp [b]
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hsum_q : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * (catalan k : ℤ) ^ 2 * (a : ℤ) ^ k * (b : ℤ) ^ (n - k) : ℤ) = (0 : ℚ) := by
    have hmul : (catalanSqPoly n).eval r * (b : ℚ) ^ n = 0 := by rw [hr, zero_mul]
    rw [eval_catalanSqPoly, Finset.sum_mul] at hmul
    push_cast
    rw [← hmul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hr_eq, div_pow, neg_eq_neg_one_mul, mul_pow]
    have hpow : (b : ℚ) ^ n = (b : ℚ) ^ k * (b : ℚ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [hpow]
    field_simp [hb_ne]
    ring
  have hsum_z : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * (catalan k : ℤ) ^ 2 * (a : ℤ) ^ k * (b : ℤ) ^ (n - k) = 0 := by
    exact_mod_cast hsum_q
  rw [Finset.sum_range_succ'] at hsum_z
  simp only [pow_zero, catalan_zero, Nat.cast_one, one_pow, mul_one, one_mul, Nat.sub_zero] at hsum_z
  have hdvd_sum : (a : ℤ) ∣ ∑ k ∈ Finset.range n,
      (-1 : ℤ) ^ (k + 1) * (catalan (k + 1) : ℤ) ^ 2 * (a : ℤ) ^ (k + 1) *
        (b : ℤ) ^ (n - (k + 1)) := by
    refine Finset.dvd_sum fun k _ => ?_
    rw [pow_succ]
    refine ⟨(-1 : ℤ) ^ (k + 1) * (catalan (k + 1) : ℤ) ^ 2 * (a : ℤ) ^ k *
      (b : ℤ) ^ (n - (k + 1)), by ring⟩
  have hdvd_bn_z : (a : ℤ) ∣ (b : ℤ) ^ n := by
    have heq : (b : ℤ) ^ n = -(∑ k ∈ Finset.range n,
        (-1 : ℤ) ^ (k + 1) * (catalan (k + 1) : ℤ) ^ 2 * (a : ℤ) ^ (k + 1) *
          (b : ℤ) ^ (n - (k + 1))) := by linarith
    rw [heq]
    exact dvd_neg.mpr hdvd_sum
  have hdvd_bn : a ∣ b ^ n := by
    have : (a : ℤ) ∣ ((b ^ n : ℕ) : ℤ) := by simpa using hdvd_bn_z
    exact Int.ofNat_dvd.mp this
  have hcop : Nat.Coprime a (b ^ n) := r.reduced.pow_right n
  have ha1 : a = 1 := Nat.eq_one_of_dvd_coprimes hcop (dvd_refl a) hdvd_bn
  exact ⟨b, hb_pos, by simpa [ha1] using hr_eq⟩

private noncomputable def term (b k : ℕ) : ℚ :=
  (catalan k : ℚ) ^ 2 / (b : ℚ) ^ k

private noncomputable def oddSum (b m : ℕ) : ℚ :=
  (catalanSqPoly (2 * m + 1)).eval (-(1 : ℚ) / (b : ℚ))

private lemma oddSum_zero (b : ℕ) :
    oddSum b 0 = 1 - 1 / (b : ℚ) := by
  unfold oddSum
  rw [eval_catalanSqPoly]
  simp [Finset.sum_range_succ, neg_div]
  ring

private lemma oddSum_succ (b m : ℕ) :
    oddSum b (m + 1) = oddSum b m + (term b (2 * m + 2) - term b (2 * m + 3)) := by
  unfold oddSum term
  rw [eval_catalanSqPoly, eval_catalanSqPoly]
  have h1 : 2 * (m + 1) + 1 + 1 = (2 * m + 1 + 1) + 2 := by omega
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
  have hpow_even : (-(1 : ℚ) / (b : ℚ)) ^ (2 * m + 2) = 1 / (b : ℚ) ^ (2 * m + 2) := by
    rw [div_pow, show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]
    norm_num
  have hpow_odd : (-(1 : ℚ) / (b : ℚ)) ^ (2 * m + 3) = -(1 / (b : ℚ) ^ (2 * m + 3)) := by
    rw [div_pow, show 2 * m + 3 = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
    ring
  have he2 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
  have he3 : 2 * m + 1 + 1 + 1 = 2 * m + 3 := by omega
  rw [he2, he3, hpow_even, hpow_odd]
  ring

private lemma term_le_term_succ_iff {b k : ℕ} (hb : 1 ≤ b) :
    term b k ≤ term b (k + 1) ↔ b * (k + 2) ^ 2 ≤ (2 * (2 * k + 1)) ^ 2 := by
  unfold term
  have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hbk_pos : (0 : ℚ) < (b : ℚ) ^ k := pow_pos hb_pos k
  have hbk1_pos : (0 : ℚ) < (b : ℚ) ^ (k + 1) := pow_pos hb_pos (k + 1)
  have hc_pos : (0 : ℚ) < (catalan k : ℚ) ^ 2 := by
    have : (0 : ℚ) < (catalan k : ℚ) := by exact_mod_cast catalan_pos k
    positivity
  have hk2_pos : (0 : ℚ) < ((k + 2 : ℕ) : ℚ) ^ 2 := by positivity
  have hrec : ((k + 2 : ℕ) : ℚ) * (catalan (k + 1) : ℚ) =
      ((2 * (2 * k + 1) : ℕ) : ℚ) * (catalan k : ℚ) := by
    exact_mod_cast catalan_succ_mul k
  have hsq : ((k + 2 : ℕ) : ℚ) ^ 2 * (catalan (k + 1) : ℚ) ^ 2 =
      ((2 * (2 * k + 1) : ℕ) : ℚ) ^ 2 * (catalan k : ℚ) ^ 2 := by
    calc
      ((k + 2 : ℕ) : ℚ) ^ 2 * (catalan (k + 1) : ℚ) ^ 2
          = (((k + 2 : ℕ) : ℚ) * (catalan (k + 1) : ℚ)) ^ 2 := by ring
      _ = (((2 * (2 * k + 1) : ℕ) : ℚ) * (catalan k : ℚ)) ^ 2 := by rw [hrec]
      _ = ((2 * (2 * k + 1) : ℕ) : ℚ) ^ 2 * (catalan k : ℚ) ^ 2 := by ring
  rw [div_le_div_iff₀ hbk_pos hbk1_pos, pow_succ (b : ℚ) k]
  constructor
  · intro h
    have h1 : (catalan k : ℚ) ^ 2 * (b : ℚ) ≤ (catalan (k + 1) : ℚ) ^ 2 := by
      have : (catalan k : ℚ) ^ 2 * (b : ℚ) * (b : ℚ) ^ k ≤
          (catalan (k + 1) : ℚ) ^ 2 * (b : ℚ) ^ k := by linarith
      exact le_of_mul_le_mul_right this hbk_pos
    have h2 : ((b : ℚ) * ((k + 2 : ℕ) : ℚ) ^ 2) * (catalan k : ℚ) ^ 2 ≤
        ((2 * (2 * k + 1) : ℕ) : ℚ) ^ 2 * (catalan k : ℚ) ^ 2 := by
      nlinarith
    have h3 : (b : ℚ) * ((k + 2 : ℕ) : ℚ) ^ 2 ≤ ((2 * (2 * k + 1) : ℕ) : ℚ) ^ 2 :=
      le_of_mul_le_mul_right h2 hc_pos
    exact_mod_cast h3
  · intro h
    have h3 : (b : ℚ) * ((k + 2 : ℕ) : ℚ) ^ 2 ≤ ((2 * (2 * k + 1) : ℕ) : ℚ) ^ 2 := by
      exact_mod_cast h
    have h2 : ((k + 2 : ℕ) : ℚ) ^ 2 * ((catalan k : ℚ) ^ 2 * (b : ℚ)) ≤
        ((k + 2 : ℕ) : ℚ) ^ 2 * (catalan (k + 1) : ℚ) ^ 2 := by
      nlinarith
    have h1 : (catalan k : ℚ) ^ 2 * (b : ℚ) ≤ (catalan (k + 1) : ℚ) ^ 2 :=
      le_of_mul_le_mul_left h2 hk2_pos
    nlinarith

private lemma term_succ_lt_term_of_ge_sixteen {b k : ℕ} (hb : 16 ≤ b) :
    term b (k + 1) < term b k := by
  have hb1 : 1 ≤ b := by omega
  by_contra hge
  push Not at hge
  have h := (term_le_term_succ_iff hb1).mp hge
  have h16 : 16 * (k + 2) ^ 2 ≤ b * (k + 2) ^ 2 := Nat.mul_le_mul_right _ hb
  have hlt : (2 * (2 * k + 1)) ^ 2 < 16 * (k + 2) ^ 2 := by
    have : 2 * (2 * k + 1) < 4 * (k + 2) := by omega
    have hsq : (2 * (2 * k + 1)) ^ 2 < (4 * (k + 2)) ^ 2 :=
      Nat.pow_lt_pow_left this (by norm_num)
    have heq : (4 * (k + 2)) ^ 2 = 16 * (k + 2) ^ 2 := by ring
    omega
  omega

private lemma oddSum_pos_of_ge_sixteen {b : ℕ} (hb : 16 ≤ b) (m : ℕ) :
    0 < oddSum b m := by
  induction m with
  | zero =>
    rw [oddSum_zero b]
    have hb_gt : (1 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 1 < b)
    have : 1 / (b : ℚ) < 1 := (div_lt_one (by linarith)).mpr hb_gt
    linarith
  | succ m ih =>
    rw [oddSum_succ]
    have hlt := term_succ_lt_term_of_ge_sixteen hb (k := 2 * m + 2)
    linarith

private def evalQAux (b : ℕ) : ℕ → ℕ × ℤ
  | 0 => (1, 1)
  | k + 1 =>
      let prev := evalQAux b k
      let c := (2 * (2 * k + 1) * prev.1) / (k + 2)
      let termZ : ℤ := if (k + 1) % 2 = 0 then (c : ℤ) ^ 2 else -((c : ℤ) ^ 2)
      (c, (b : ℤ) * prev.2 + termZ)

private def evalQ (b n : ℕ) : ℤ := (evalQAux b n).2

private lemma evalQAux_fst (b n : ℕ) : (evalQAux b n).1 = catalan n := by
  induction n with
  | zero => simp [evalQAux]
  | succ k ih =>
    simp only [evalQAux, ih]
    have hrec := catalan_succ_mul k
    rw [← hrec, Nat.mul_div_right _ (by omega)]

private lemma evalQ_eq (b n : ℕ) (hb : 1 ≤ b) :
    (evalQ b n : ℚ) = (b : ℚ) ^ n * (catalanSqPoly n).eval (-(1 : ℚ) / (b : ℚ)) := by
  unfold evalQ
  induction n with
  | zero =>
    rw [eval_catalanSqPoly]
    simp [evalQAux]
  | succ k ih =>
    have hc : (2 * (2 * k + 1) * (evalQAux b k).1) / (k + 2) = catalan (k + 1) := by
      rw [evalQAux_fst, ← catalan_succ_mul k, Nat.mul_div_right _ (by omega)]
    have hstep : (evalQAux b (k + 1)).2 =
        (b : ℤ) * (evalQAux b k).2 +
          if (k + 1) % 2 = 0 then (catalan (k + 1) : ℤ) ^ 2 else -((catalan (k + 1) : ℤ) ^ 2) := by
      simp only [evalQAux, hc]
    rw [hstep]
    push_cast
    rw [ih, eval_catalanSqPoly k, eval_catalanSqPoly (k + 1), Finset.sum_range_succ _ (k + 1), mul_add]
    have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have hpow_neg : (-(1 : ℚ) / (b : ℚ)) ^ (k + 1) =
        ((if (k + 1) % 2 = 0 then (1 : ℚ) else -1) / (b : ℚ) ^ (k + 1)) := by
      rw [div_pow]
      rcases Nat.mod_two_eq_zero_or_one (k + 1) with he | ho
      · simp only [he, ↓reduceIte]
        have hev : Even (k + 1) := Nat.even_iff.mpr he
        rw [hev.neg_one_pow]
      · simp only [ho, one_ne_zero, ↓reduceIte]
        have hodd : Odd (k + 1) := Nat.odd_iff.mpr ho
        rw [hodd.neg_one_pow]
    have hterm_eq : (b : ℚ) ^ (k + 1) * ((catalan (k + 1) : ℚ) ^ 2 * (-(1 : ℚ) / (b : ℚ)) ^ (k + 1)) =
        (if (k + 1) % 2 = 0 then (catalan (k + 1) : ℚ) ^ 2 else -((catalan (k + 1) : ℚ) ^ 2)) := by
      rw [hpow_neg]
      split_ifs <;> field_simp [hb_ne]
    rw [hterm_eq, pow_succ (b : ℚ) k]
    split_ifs <;> ring

private lemma oddSum_pos_of_evalQ_pos {b m : ℕ} (hb : 1 ≤ b) (h : 0 < evalQ b (2 * m + 1)) :
    0 < oddSum b m := by
  have hb_pos : (0 : ℚ) < (b : ℚ) ^ (2 * m + 1) := pow_pos (by exact_mod_cast hb) _
  have hq : (0 : ℚ) < (evalQ b (2 * m + 1) : ℚ) := by exact_mod_cast h
  rw [evalQ_eq b (2 * m + 1) hb] at hq
  exact pos_of_mul_pos_right hq hb_pos.le

private lemma oddSum_neg_of_evalQ_neg {b m : ℕ} (hb : 1 ≤ b) (h : evalQ b (2 * m + 1) < 0) :
    oddSum b m < 0 := by
  have hb_pos : (0 : ℚ) < (b : ℚ) ^ (2 * m + 1) := pow_pos (by exact_mod_cast hb) _
  have hq : (evalQ b (2 * m + 1) : ℚ) < 0 := by exact_mod_cast h
  rw [evalQ_eq b (2 * m + 1) hb] at hq
  by_contra hge
  push Not at hge
  have : 0 ≤ (b : ℚ) ^ (2 * m + 1) * oddSum b m := mul_nonneg hb_pos.le hge
  unfold oddSum at this
  linarith

private lemma oddSum_monotone_le {b M : ℕ} (hb : 1 ≤ b)
    (hinc : ∀ m < M, (2 * (2 * (2 * m + 2) + 1)) ^ 2 ≤ b * (2 * m + 4) ^ 2) :
    ∀ m ≤ M, oddSum b 0 ≤ oddSum b m := by
  intro m hm
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    have hstep : term b (2 * m + 3) ≤ term b (2 * m + 2) := by
      by_contra hlt
      push Not at hlt
      have hle := (term_le_term_succ_iff hb).mp hlt.le
      have hhi := hinc m (by omega)
      have h4 : 2 * m + 2 + 2 = 2 * m + 4 := by omega
      rw [h4] at hle
      have hne : b * (2 * m + 4) ^ 2 = (2 * (2 * (2 * m + 2) + 1)) ^ 2 := by omega
      have heq : term b (2 * m + 2) = term b (2 * m + 3) := by
        have h1 : term b (2 * m + 2) ≤ term b (2 * m + 3) := hlt.le
        have h2 : term b (2 * m + 3) ≤ term b (2 * m + 2) := by
          unfold term
          have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
          have hbk : (0 : ℚ) < (b : ℚ) ^ (2 * m + 2) := pow_pos hb_pos _
          have hbk1 : (0 : ℚ) < (b : ℚ) ^ (2 * m + 3) := pow_pos hb_pos _
          have hrec : ((2 * m + 4 : ℕ) : ℚ) * (catalan (2 * m + 3) : ℚ) =
              ((2 * (2 * (2 * m + 2) + 1) : ℕ) : ℚ) * (catalan (2 * m + 2) : ℚ) := by
            exact_mod_cast catalan_succ_mul (2 * m + 2)
          have hneq : (b : ℚ) * ((2 * m + 4 : ℕ) : ℚ) ^ 2 =
              ((2 * (2 * (2 * m + 2) + 1) : ℕ) : ℚ) ^ 2 := by exact_mod_cast hne
          rw [div_le_div_iff₀ hbk1 hbk, pow_succ (b : ℚ) (2 * m + 2)]
          have hsq : ((2 * m + 4 : ℕ) : ℚ) ^ 2 * (catalan (2 * m + 3) : ℚ) ^ 2 =
              ((2 * (2 * (2 * m + 2) + 1) : ℕ) : ℚ) ^ 2 * (catalan (2 * m + 2) : ℚ) ^ 2 := by
            calc
              _ = (((2 * m + 4 : ℕ) : ℚ) * (catalan (2 * m + 3) : ℚ)) ^ 2 := by ring
              _ = (((2 * (2 * (2 * m + 2) + 1) : ℕ) : ℚ) * (catalan (2 * m + 2) : ℚ)) ^ 2 := by rw [hrec]
              _ = _ := by ring
          have hm4 : (0 : ℚ) < ((2 * m + 4 : ℕ) : ℚ) ^ 2 := by positivity
          have hcat : (catalan (2 * m + 3) : ℚ) ^ 2 = (b : ℚ) * (catalan (2 * m + 2) : ℚ) ^ 2 := by
            nlinarith
          nlinarith
        linarith
      linarith
    have := ih (by omega)
    rw [oddSum_succ]
    linarith

private lemma oddSum_antitone_ge {b M : ℕ} (hb : 1 ≤ b)
    (hdec : ∀ m ≥ M, b * (2 * m + 4) ^ 2 ≤ (2 * (2 * (2 * m + 2) + 1)) ^ 2) :
    ∀ {m₁ m₂ : ℕ}, M ≤ m₁ → m₁ ≤ m₂ → oddSum b m₂ ≤ oddSum b m₁ := by
  intro m₁ m₂ hm1 hm12
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm12
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : term b (2 * (m₁ + d) + 2) ≤ term b (2 * (m₁ + d) + 3) :=
      (term_le_term_succ_iff hb).mpr (hdec (m₁ + d) (by omega))
    have h1 : oddSum b (m₁ + (d + 1)) ≤ oddSum b (m₁ + d) := by
      rw [show m₁ + (d + 1) = (m₁ + d) + 1 by omega, oddSum_succ]
      linarith
    exact h1.trans (ih (by omega))

private lemma unimodal_ne_zero {b M mStar : ℕ} (hb : 1 ≤ b) (hMb : M = 0 ∨ 2 ≤ b)
    (hMle : M ≤ mStar + 1)
    (hinc : ∀ m < M, (2 * (2 * (2 * m + 2) + 1)) ^ 2 ≤ b * (2 * m + 4) ^ 2)
    (hdec : ∀ m ≥ M, b * (2 * m + 4) ^ 2 ≤ (2 * (2 * (2 * m + 2) + 1)) ^ 2)
    (hpos : mStar = 0 ∨ 0 < evalQ b (2 * mStar + 1))
    (hneg : evalQ b (2 * (mStar + 1) + 1) < 0) :
    ∀ m : ℕ, 1 ≤ m → oddSum b m ≠ 0 := by
  intro m hm
  by_cases h1 : m ≤ M
  · have hMpos : M ≠ 0 := by omega
    have hb2 : 2 ≤ b := hMb.resolve_left hMpos
    have h0 : 0 < oddSum b 0 := by
      rw [oddSum_zero b]
      have hb_gt : (1 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 1 < b)
      have : 1 / (b : ℚ) < 1 := (div_lt_one (by linarith)).mpr hb_gt
      linarith
    have hge := oddSum_monotone_le hb hinc m h1
    linarith
  · by_cases h2 : m ≤ mStar
    · have hmStar_pos : mStar ≠ 0 := by omega
      have hqpos := oddSum_pos_of_evalQ_pos hb (hpos.resolve_left hmStar_pos)
      have hge := oddSum_antitone_ge hb hdec (by omega : M ≤ m) h2
      linarith
    · have hqneg := oddSum_neg_of_evalQ_neg hb hneg
      have hle := oddSum_antitone_ge hb hdec hMle (by omega : mStar + 1 ≤ m)
      linarith

theorem no_rational_root_odd : OMA.R_oeis_a094639_R3.H1 := by
  intro m hm r hr
  obtain ⟨b, hb, rfl⟩ := rational_root_eq_neg_inv hr
  change oddSum b m = 0 at hr
  by_cases hb16 : 16 ≤ b
  · exact (oddSum_pos_of_ge_sixteen hb16 m).ne' hr
  · have hlt : b ≤ 15 := by omega
    interval_cases b
    · exact unimodal_ne_zero (b := 1) (M := 0) (mStar := 0) (by omega) (Or.inl rfl) (by omega)
        (fun _ h => by omega) (fun _ _ => by nlinarith) (Or.inl rfl) (by decide +kernel) m hm hr
    · exact unimodal_ne_zero (b := 2) (M := 0) (mStar := 0) (by omega) (Or.inl rfl) (by omega)
        (fun _ h => by omega) (fun _ _ => by nlinarith) (Or.inl rfl) (by decide +kernel) m hm hr
    · exact unimodal_ne_zero (b := 3) (M := 0) (mStar := 1) (by omega) (Or.inl rfl) (by omega)
        (fun _ h => by omega) (fun _ _ => by nlinarith) (Or.inr (by decide +kernel)) (by decide +kernel) m hm hr
    · exact unimodal_ne_zero (b := 4) (M := 0) (mStar := 1) (by omega) (Or.inl rfl) (by omega)
        (fun _ h => by omega) (fun _ _ => by nlinarith) (Or.inr (by decide +kernel)) (by decide +kernel) m hm hr
    · exact unimodal_ne_zero (b := 5) (M := 0) (mStar := 2) (by omega) (Or.inl rfl) (by omega)
        (fun _ h => by omega) (fun _ _ => by nlinarith) (Or.inr (by decide +kernel)) (by decide +kernel) m hm hr
    · exact unimodal_ne_zero (b := 6) (M := 0) (mStar := 3) (by omega) (Or.inl rfl) (by omega)
        (fun _ h => by omega) (fun _ _ => by nlinarith) (Or.inr (by decide +kernel)) (by decide +kernel) m hm hr
    · exact unimodal_ne_zero (b := 7) (M := 1) (mStar := 4) (by omega) (Or.inr (by omega)) (by omega)
        (fun m h => by interval_cases m; omega) (fun _ _ => by nlinarith) (Or.inr (by decide +kernel)) (by decide +kernel) m hm hr
    · exact unimodal_ne_zero (b := 8) (M := 1) (mStar := 6) (by omega) (Or.inr (by omega)) (by omega)
        (fun m h => by interval_cases m; omega) (fun _ _ => by nlinarith) (Or.inr (by decide +kernel)) (by decide +kernel) m hm hr
    · exact unimodal_ne_zero (b := 9) (M := 1) (mStar := 8) (by omega) (Or.inr (by omega)) (by omega)
        (fun m h => by interval_cases m; omega) (fun _ _ => by nlinarith) (Or.inr (by decide +kernel)) (by decide +kernel) m hm hr
    · exact unimodal_ne_zero (b := 10) (M := 2) (mStar := 11) (by omega) (Or.inr (by omega)) (by omega)
        (fun m h => by nlinarith) (fun _ _ => by nlinarith) (Or.inr (by decide +kernel)) (by decide +kernel) m hm hr
    · exact unimodal_ne_zero (b := 11) (M := 3) (mStar := 15) (by omega) (Or.inr (by omega)) (by omega)
        (fun m h => by nlinarith) (fun _ _ => by nlinarith) (Or.inr (by decide +kernel)) (by decide +kernel) m hm hr
    · exact unimodal_ne_zero (b := 12) (M := 4) (mStar := 22) (by omega) (Or.inr (by omega)) (by omega)
        (fun m h => by nlinarith) (fun _ _ => by nlinarith) (Or.inr (by decide +kernel)) (by decide +kernel) m hm hr
    · exact unimodal_ne_zero (b := 13) (M := 6) (mStar := 34) (by omega) (Or.inr (by omega)) (by omega)
        (fun m h => by nlinarith) (fun _ _ => by nlinarith) (Or.inr (by decide +kernel)) (by decide +kernel) m hm hr
    · exact unimodal_ne_zero (b := 14) (M := 10) (mStar := 59) (by omega) (Or.inr (by omega)) (by omega)
        (fun m h => by nlinarith) (fun _ _ => by nlinarith) (Or.inr (by decide +kernel)) (by decide +kernel) m hm hr
    · exact unimodal_ne_zero (b := 15) (M := 22) (mStar := 145) (by omega) (Or.inr (by omega)) (by omega)
        (fun m h => by nlinarith) (fun _ _ => by nlinarith) (Or.inr (by decide +kernel)) (by decide +kernel) m hm hr

end OMA.Proof_oeis_a094639_R3_H1

theorem OMA.solution : OMA.R_oeis_a094639_R3.H1 :=
  OMA.Proof_oeis_a094639_R3_H1.no_rational_root_odd
