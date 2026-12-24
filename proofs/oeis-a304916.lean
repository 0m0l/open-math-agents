import OMAStatements.S_oeis_a304916
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

open _root_ renaming mul_le_mul_of_nonneg_left → zMa, mul_le_mul_of_nonneg_right → zMb, div_le_div_of_nonneg_left → zMc, div_le_div_of_nonneg_right → zMd, lt_of_le_of_lt → zMi, mul_nonneg → zMj
open Finset renaming mem_filter → zMe, mem_product → zMf, mem_Icc → zMg, mem_Ico → zMh, sum_congr → zQa, sum_le_sum → zQj, sum_le_sum_of_subset_of_nonneg → zQl, mul_sum → zQn, sum_add_distrib → zQq, sum_nonneg → zQv, filter_subset → zQy, sum_const → zQD, disjoint_filter → zQE, sum_bij → zQG, Icc_eq_empty → zQT, sum_mul → zQaa, sum_filter → zQab, sum_empty → zQag, sum_Ico_succ_top → zQai, sum_mul_sq_le_sq_mul_sq → zQaj, sum_comm → zQak, Ioc → zQal, sum_subset → zQao, sum_insert → zQap, sum_union → zQaD, sum_eq_zero → zQaN, mem_filter → zQaV, card_range → zQaW, sum_sigma → zQaZ, Icc → zQbb, mem_coe → zQbh, mem_Ioc → zQbi
open Nat renaming pow_le_pow_right → zQb, mul_div_cancel' → zQc, pos_of_ne_zero → zQd, pos_of_dvd_of_pos → zQf, dvd_iff_mod_eq_zero → zQg, mem_divisors → zQh, factorial → zQk, le_div_iff_mul_le → zQm, div_lt_iff_lt_mul → zQo, pow_log_le_self → zQr, pow_le_pow_left → zQs, mul_le_mul_left → zQt, le_of_dvd → zQu, div_le_self → zQA, mul_le_mul_right → zQC, eq_of_mul_eq_mul_left → zQI, mod_eq_of_lt → zQK, cast_sub → zQL, lt_pow_succ_log_self → zQM, mul_div_cancel_left → zQN, exists_eq_add_of_le → zQO, le_sqrt' → zQR, card_Icc → zQS, le_mul_of_pos_left → zQU, sub_add_cancel → zQY, centralBinom_eq_two_mul_choose → zQac, centralBinom_ne_zero → zQae, minFac_sq_le_self → zQam, div_pos → zQan, cast_mul → zQaq, factorization_choose' → zQas, one_le_pow → zQav, mod_lt → zQaz, cast_one → zQaA, minFac_prime → zQaB, zero_le → zQaE, cast_div_le → zQaF, succ_pos → zQaG, minFac_dvd → zQaH, mod_mod_of_dvd → zQaJ, eq_zero_or_pos → zQaK, div_mul_cancel → zQaL, add_sub_cancel → zQaM, sub_le → zQaP, prime_two → zQaS, gcd_dvd_right → zQaT, floor_natCast → zQaU, gcd_dvd_left → zQaY, cast_add → zQba, mul_le_mul → zQbd, mul_div_le → zQbe
open ArithmeticFunction renaming vonMangoldt → zQe, vonMangoldt_nonneg → zQi, vonMangoldt_sum → zQad
open Real renaming sqrt_le_sqrt → zQp, sq_sqrt → zQw, log_le_sub_one_of_pos → zQx, log_le_log → zQz, sqrt_nonneg → zQB, log_nonneg → zQH, norm_eq_abs → zQJ, log_pow → zQP, log_mul → zQQ, log_two_lt_d9 → zQW, log_two_gt_d9 → zQX, sqrt_mul → zQZ, rpow_le_rpow_of_exponent_le → zQah, sqrt_pos → zQar, rpow_natCast → zQat, pi_pos → zQau, sqrt_sq → zQax, log_div → zQay, sqrt_eq_rpow → zQaQ, sqrt_div → zQaR, sqrt_le_iff → zQaX, rpow_add → zQbj, log_sqrt → zQbk
open Complex renaming norm_real → zQF, exp → zQV, exp_ofReal_mul_I → zQaf, ofReal_re → zQaw, re_sum → zQaI, ofReal_sum → zQaO, exp_add → zQbc
open List renaming all_eq_true → zQaC, range' → zQbf
open Int renaming floor_mono → zQbg

-- Composite from merged proofs/oeis-a304916.R1.H1.lean and .H2.lean (see source for credits).

namespace OMA.zZJ

open OMA.S_oeis_a304916

private lemma zZdj {n:ℕ} (hn:n ≠ 0) (p:ℕ) :
    n.factorization p+1 ∣ n.divisors.card := by
  rw [Nat.card_divisors hn]
  by_cases hp:p ∈ n.primeFactors
  · exact Finset.dvd_prod_of_mem _ hp
  · have hz:n.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (by rwa [Nat.support_factorization])
    simp [hz]

private lemma zZF {n p:ℕ}
    (he:Even (n.centralBinom.factorization p)) (hpos:0 < n.centralBinom.factorization p) :
    ¬ IsTerm n := by
  obtain ⟨t, ht⟩ := he
  rintro ⟨j, hj⟩
  have hd := zZdj (zQae n) p
  rw [hj] at hd
  obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow zQaS).mp hd
  cases u with
  | zero => simp at hu; omega
  | succ u => rw [pow_succ] at hu; omega

private lemma zZO {n p:ℕ}
    (hn:2082 ≤ n) (hp:p.Prime) (hge:n ≤ 5*p^2)
    (hdvd:p^2 ∣ n.centralBinom):n.centralBinom.factorization p = 2 := by
  have hl := (hp.pow_dvd_iff_le_factorization (zQae n)).mp hdvd
  have h21:20 < p := by
    by_contra! hsmall
    have hh := zQs hsmall 2
    omega
  have hcubed:2*n < p^3 := by
    calc
      2*n ≤ 10*p^2 := by omega
      _ < p*p^2 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos 2)
      _ = p^3 := by ring
  have hu := Nat.pow_factorization_choose_le (p := p) (k := n) (by omega:0 < 2*n)
  rw [← zQac] at hu
  by_contra! hne
  have hbig := pow_le_pow_right₀ hp.one_lt.le (show 3 ≤ n.centralBinom.factorization p by omega)
  exact hcubed.not_ge (hbig.trans hu)

theorem zZad
    (h : ∀ n:ℕ, 2082 ≤ n → ∃ p:ℕ, p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom) :
    ∀ n:ℕ, 2082 ≤ n → ¬ IsTerm n := by
  intro n hn
  obtain ⟨p, hp, hge, hdvd⟩ := h n hn
  have hv := zZO hn hp hge hdvd
  exact zZF (p := p) (by rw [hv]; exact even_two)
    (by rw [hv]; decide)

private def zZcy:List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private lemma zZcx (p:ℕ) (hp:p ∈ zZcy):p.Prime := by
  simp [zZcy] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def zZec (n p:ℕ):ℕ :=
  (zQbf 1 12).countP (fun i => decide (p^i ≤ n % p^i+n % p^i))

private lemma zZcQ {n p:ℕ} (hn:n < 2082) (hp:p.Prime) :
    zZec n p = n.centralBinom.factorization p := by
  have hlog:Nat.log p (n+n) < 13 :=
    Nat.log_lt_of_lt_pow' (by decide) <|
      (show n+n < 2^13 by omega).trans_le (zQs hp.two_le 13)
  rw [zQac, two_mul, zQas hp hlog]
  have hIco:Finset.Ico 1 13 = ⟨(zQbf 1 12:Multiset ℕ), by decide⟩ := by
    ext i
    simp [List.mem_range'_1]
  rw [hIco, zZec, List.countP_eq_length_filter]
  simp [Finset.card, Finset.filter_val, Multiset.filter_coe, Multiset.coe_card]

private def zZdU (n:ℕ):Bool :=
  zZcy.any fun p => let e := zZec n p; (0 < e) && (e % 2 == 0)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private lemma zZef (i:ℕ) (hi:i ≤ 40) :
    (zQbf (785+32*i) 32).all
      (fun n => if n < 2082 then zZdU n else true) = true := by
  interval_cases i <;> decide +kernel

theorem zZbh (n:ℕ) (hlo:784 < n) (hhi:n < 2082) : ¬ IsTerm n := by
  let j := (n-785)/32
  have hj:j ≤ 40 := by dsimp [j]; omega
  have hm:n ∈ zQbf (785+32*j) 32 := by
    apply List.mem_range'_1.mpr
    dsimp [j]
    omega
  have hw := (zQaC.mp (zZef j hj)) n hm
  rw [if_pos hhi] at hw
  obtain ⟨p, hp, hv⟩ := List.any_eq_true.mp hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  rw [zZcQ hhi (zZcx p hp)] at hv
  exact zZF (Nat.even_iff.mpr hv.2) hv.1

def H1:Prop := ∀ n:ℕ, 2^1617 ≤ n →
  ∃ p:ℕ, p.Prime ∧ n < p^2 ∧ p^2 ∣ n.centralBinom

def H2:Prop := ∀ n:ℕ, 2082 ≤ n → n < 2^1617 →
  ∃ p:ℕ, p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom

theorem main:H1 → H2 → type_of% @OMA.S_oeis_a304916.main := by
  intro hlarge hmiddle n hn
  by_cases hsmall:n < 2082
  · exact zZbh n hn hsmall
  · apply zZad _ n (by omega)
    intro k hk
    by_cases h:2^1617 ≤ k
    · obtain ⟨p, hp, hpk, hdvd⟩ := hlarge k h
      exact ⟨p, hp, by omega, hdvd⟩
    · exact hmiddle k hk (by omega)

end OMA.zZJ

namespace zZbL

open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius BigOperators
open Finset Real Complex

private noncomputable def e (x:ℝ):ℂ :=
  zQV (((2*Real.pi*x:ℝ):ℂ)*Complex.I)

private lemma e_norm (x:ℝ) : ‖e x‖ = 1 := by
  simpa [e] using Complex.norm_exp_ofReal_mul_I (2*Real.pi*x)

private lemma e_add (x y:ℝ):e (x+y) = e x*e y := by
  simp only [e, ← zQbc]
  congr 1
  push_cast
  ring

private lemma e_neg (x:ℝ):e (-x) = starRingEnd ℂ (e x) := by
  simp only [e, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma e_sub (x y:ℝ):e (x-y) = e x*starRingEnd ℂ (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

private lemma zZdV (h:ℝ) (k d:ℕ) :
    zQV (((h*(2*Real.pi*(k:ℝ)/(d:ℝ)):ℝ):ℂ)*Complex.I) =
      e (h*(k:ℝ)/(d:ℝ)) := by
  simp only [e]
  congr 1
  push_cast
  ring

private noncomputable def cotPi (x:ℝ):ℝ :=
  Real.cos (Real.pi*x)/Real.sin (Real.pi*x)

private lemma zZcI (x:ℝ):cotPi (x+1) = cotPi x := by
  simp only [cotPi, mul_add, mul_one, Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]

private lemma zZdM (x:ℝ) (k:ℤ):cotPi (x+(k:ℝ)) = cotPi x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [← add_assoc, zZcI]
    simpa using ih
  | pred n ih =>
    have h1:cotPi (x-(n:ℝ)-1+1) = cotPi (x-(n:ℝ)-1) := zZcI _
    have h2:x-(n:ℝ)-1+1 = x-(n:ℝ) := by ring
    rw [h2] at h1
    push_cast
    rw [show x+(-(n:ℝ)-1) = x-(n:ℝ)-1 by ring, ← h1]
    simpa [sub_eq_add_neg] using ih

private lemma zZdb {x:ℝ} (hx0:0 < x) (hx1:x < 1):0 < Real.sin (Real.pi*x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos zQau hx0)
    (by nlinarith [zQau])

private lemma zZcz {x:ℝ} (hx0:0 ≤ x) (hx1:x ≤ 1/2) :
    2*x ≤ Real.sin (Real.pi*x) := by
  have h := Real.mul_le_sin (zMj zQau.le hx0) (by nlinarith [zQau])
  have hpi:Real.pi ≠ 0 := Real.pi_ne_zero
  have heq:2/Real.pi*(Real.pi*x) = 2*x := by field_simp [hpi]
  linarith

private lemma zZbp {x y:ℝ} (hx0:0 < x) (hxy:x ≤ y) (hy1:y < 1) :
    cotPi y ≤ cotPi x := by
  have hsx:0 < Real.sin (Real.pi*x) := zZdb hx0 (zMi hxy hy1)
  have hsy:0 < Real.sin (Real.pi*y) := zZdb (lt_of_lt_of_le hx0 hxy) hy1
  rw [cotPi, cotPi, div_le_div_iff₀ hsy hsx]
  have hsub:Real.sin (Real.pi*(y-x)) =
      Real.sin (Real.pi*y)*Real.cos (Real.pi*x) -
      Real.cos (Real.pi*y)*Real.sin (Real.pi*x) := by
    rw [mul_sub, Real.sin_sub]
  have hnn:0 ≤ Real.sin (Real.pi*(y-x)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (zMj zQau.le (sub_nonneg.mpr hxy))
      (by nlinarith [zQau])
  linarith

private lemma zZdL (x:ℝ):cotPi (1-x) = -cotPi x := by
  simp only [cotPi, mul_sub, mul_one, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

private lemma zZdW {x δ:ℝ} (hδ0:0 < δ) (hδ1:δ ≤ 1/2)
    (hxlo:δ ≤ x) (hxhi:x ≤ 1-δ) : |cotPi x| ≤ 1/(2*δ) := by
  have hlo : -cotPi δ ≤ cotPi x := by
    rw [← zZdL]
    exact zZbp (lt_of_lt_of_le hδ0 hxlo) hxhi (by linarith)
  have hhi:cotPi x ≤ cotPi δ :=
    zZbp hδ0 hxlo (by linarith)
  have hsin:2*δ ≤ Real.sin (Real.pi*δ) := zZcz hδ0.le hδ1
  have hsin_pos:0 < Real.sin (Real.pi*δ) := by linarith
  have hbound:cotPi δ ≤ 1/(2*δ) := by
    rw [cotPi, div_le_div_iff₀ hsin_pos (by positivity)]
    nlinarith [Real.cos_le_one (Real.pi*δ)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma zZaZ {θ:ℝ} (hsin:Real.sin (Real.pi*θ) ≠ 0) :
    e θ+1 = -(Complex.I*((cotPi θ:ℝ):ℂ))*(e θ-1) := by
  have h2:e θ = zQV (((Real.pi*θ:ℝ):ℂ)*Complex.I) *
      zQV (((Real.pi*θ:ℝ):ℂ)*Complex.I) := by
    rw [← zQbc]
    simp only [e]
    congr 1
    push_cast
    ring
  set z := zQV (((Real.pi*θ:ℝ):ℂ)*Complex.I)
  set w := zQV (-(((Real.pi*θ:ℝ):ℂ)*Complex.I))
  have hzw:z*w = 1 := by
    simp only [z, w, ← zQbc, add_neg_cancel, Complex.exp_zero]
  have hz_add:z+w = 2*((Real.cos (Real.pi*θ):ℝ):ℂ) := by
    have hz:z = ((Real.cos (Real.pi*θ):ℝ):ℂ)+((Real.sin (Real.pi*θ):ℝ):ℂ)*Complex.I := by
      dsimp only [z]; exact zQaf (Real.pi*θ)
    have hw:w = ((Real.cos (Real.pi*θ):ℝ):ℂ)-((Real.sin (Real.pi*θ):ℝ):ℂ)*Complex.I := by
      dsimp only [w]
      rw [← neg_mul, ← Complex.ofReal_neg, zQaf, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hz, hw]; ring
  have hz_sub:z-w = 2*Complex.I*((Real.sin (Real.pi*θ):ℝ):ℂ) := by
    have hz:z = ((Real.cos (Real.pi*θ):ℝ):ℂ)+((Real.sin (Real.pi*θ):ℝ):ℂ)*Complex.I := by
      dsimp only [z]; exact zQaf (Real.pi*θ)
    have hw:w = ((Real.cos (Real.pi*θ):ℝ):ℂ)-((Real.sin (Real.pi*θ):ℝ):ℂ)*Complex.I := by
      dsimp only [w]
      rw [← neg_mul, ← Complex.ofReal_neg, zQaf, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hz, hw]; ring
  have he1:e θ+1 = z*(z+w) := by rw [h2, mul_add, hzw]
  have he2:e θ-1 = z*(z-w) := by rw [h2, mul_sub, hzw]
  rw [he1, he2, hz_add, hz_sub, cotPi, Complex.ofReal_div]
  have hsinC:((Real.sin (Real.pi*θ):ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  field_simp [hsinC]
  ring_nf
  simp [Complex.I_sq]

private lemma zZdl {u:ℕ → ℝ} {n:ℕ}
    (hsin:Real.sin (Real.pi*(u (n+1)-u n)) ≠ 0) :
    e (u (n+1))+e (u n) =
      -(Complex.I*((cotPi (u (n+1)-u n):ℝ):ℂ))*(e (u (n+1))-e (u n)) := by
  have hstep:e (u (n+1)) = e (u (n+1)-u n)*e (u n) := by
    rw [← e_add, sub_add_cancel]
  rw [hstep]
  calc
    e (u (n+1)-u n)*e (u n)+e (u n)
        = (e (u (n+1)-u n)+1)*e (u n) := by ring
    _ = -(Complex.I*((cotPi (u (n+1)-u n):ℝ):ℂ)) *
          (e (u (n+1)-u n)-1)*e (u n) := by rw [zZaZ hsin]
    _ = -(Complex.I*((cotPi (u (n+1)-u n):ℝ):ℂ)) *
          (e (u (n+1)-u n)*e (u n)-e (u n)) := by ring

private lemma zZdN (c:ℕ → ℝ) (f:ℕ → ℂ) {a b:ℕ} (hab:a < b) :
    ∑ n ∈ Ico a b, (c n:ℂ)*(f (n+1)-f n) =
      (c (b-1):ℂ)*f b-(c a:ℂ)*f a -
        ∑ n ∈ Ico a (b-1), ((c (n+1)-c n:ℝ):ℂ)*f (n+1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction k with
  | zero =>
    simp
    ring
  | succ k ih =>
    have h1:a+(k+1)+1-1 = a+k+1 := by omega
    have h2:a+k+1-1 = a+k := by omega
    rw [show a+(k+1)+1 = (a+k+1)+1 by omega,
      zQai (by omega:a ≤ a+k+1), ih (by omega),
      show a+k+1+1-1 = a+k+1 by omega, h2,
      zQai (by omega:a ≤ a+k)]
    push_cast
    ring

private lemma zZaj (c:ℕ → ℝ) {a b:ℕ} (hab:a ≤ b) :
    ∑ n ∈ Ico a b, (c n-c (n+1)) = c a-c b := by
  obtain ⟨k, rfl⟩ := zQO hab
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a+(k+1) = (a+k)+1 by omega,
      zQai (by omega:a ≤ a+k), ih (by omega)]
    ring

private lemma zZdG {u:ℕ → ℝ} {a b:ℕ} (hab:a ≤ b) {δ:ℝ}
    (hδ0:0 < δ) (hδ1:δ ≤ 1/2) {k:ℤ}
    (hrange : ∀ n ∈ Ico a b, (k:ℝ)+δ ≤ u (n+1)-u n ∧ u (n+1)-u n ≤ (k:ℝ)+1-δ)
    (hmono : ∀ n ∈ Ico a (b-1), u (n+1)-u n ≤ u (n+2)-u (n+1)) :
    ‖∑ n ∈ Icc a b, e (u n)‖ ≤ 1+1/δ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [e_norm]
    positivity
  · let c:ℕ → ℝ := fun n => cotPi (u (n+1)-u n)
    have hshift : ∀ n ∈ Ico a b, δ ≤ (u (n+1)-u n)-(k:ℝ) ∧
        (u (n+1)-u n)-(k:ℝ) ≤ 1-δ := by
      intro n hn
      have h := hrange n hn
      constructor <;> linarith
    have hc_eq : ∀ n ∈ Ico a b, c n = cotPi ((u (n+1)-u n)-(k:ℝ)) := by
      intro n _
      dsimp only [c]
      rw [← zZdM ((u (n+1)-u n)-(k:ℝ)) k, sub_add_cancel]
    have hsin : ∀ n ∈ Ico a b, Real.sin (Real.pi*(u (n+1)-u n)) ≠ 0 := by
      intro n hn
      have hsh := hshift n hn
      have hpos:0 < Real.sin (Real.pi*((u (n+1)-u n)-(k:ℝ))) :=
        zZdb (by linarith) (by linarith)
      intro hz
      have hper:Real.sin (Real.pi*((u (n+1)-u n)-(k:ℝ))) = 0 := by
        have hrew:Real.pi*((u (n+1)-u n)-(k:ℝ)) =
            Real.pi*(u (n+1)-u n)+(-k:ℤ)*Real.pi := by push_cast; ring
        rw [hrew, Real.sin_add_int_mul_pi, hz]
        simp
      linarith
    have hc_bound : ∀ n ∈ Ico a b, |c n| ≤ 1/(2*δ) := by
      intro n hn
      rw [hc_eq n hn]
      exact zZdW hδ0 hδ1 (hshift n hn).1 (hshift n hn).2
    have hc_anti : ∀ n ∈ Ico a (b-1), c (n+1) ≤ c n := by
      intro n hn
      have hn1:n ∈ Ico a b := by
        simp only [zMh] at hn ⊢; omega
      have hn2:n+1 ∈ Ico a b := by
        simp only [zMh] at hn ⊢; omega
      rw [hc_eq n hn1, hc_eq (n+1) hn2]
      have hm := hmono n hn
      exact zZbp (by linarith [(hshift n hn1).1]) (by linarith)
        (by linarith [(hshift (n+1) hn2).2])
    have hdouble:(2:ℂ) * ∑ n ∈ Icc a b, e (u n) =
        e (u a)+e (u b) + ∑ n ∈ Ico a b, (e (u (n+1))+e (u n)) := by
      have h1 : ∑ n ∈ Icc a b, e (u n) = (∑ n ∈ Ico a b, e (u n))+e (u b) := by
        rw [← Finset.sum_Ico_add_eq_sum_Icc hab]
      have h2 : ∑ n ∈ Icc a b, e (u n) = e (u a) + ∑ n ∈ Ico a b, e (u (n+1)) := by
        have hI:Icc a b = insert a (Ioc a b) := by
          ext x; simp only [zMg, mem_insert, mem_Ioc]; omega
        rw [hI, zQap (by simp)]
        congr 1
        refine zQG (fun x _ => x-1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_Ioc, zMh] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ heq; simp only [mem_Ioc] at hx₁ hx₂; omega
        · intro y hy
          refine ⟨y+1, ?_, by omega⟩
          simp only [zMh, mem_Ioc] at hy ⊢; omega
        · intro x hx; simp only [mem_Ioc] at hx; congr 2; omega
      rw [zQq]
      linear_combination h1+h2
    have hpair : ∑ n ∈ Ico a b, (e (u (n+1))+e (u n)) =
        -Complex.I * ∑ n ∈ Ico a b, (c n:ℂ)*(e (u (n+1))-e (u n)) := by
      rw [zQn]
      refine zQa rfl fun n hn => ?_
      rw [zZdl (hsin n hn)]
      dsimp only [c]
      ring
    rw [hpair, zZdN c (fun n => e (u n)) hlt] at hdouble
    have hnorm_double : ‖(2:ℂ) * ∑ n ∈ Icc a b, e (u n)‖ ≤
        1+1+(|c (b-1)| + |c a| + ∑ n ∈ Ico a (b-1), |c (n+1)-c n|) := by
      rw [hdouble]
      have htr1 := norm_add_le (e (u a)+e (u b))
        (-Complex.I*((c (b-1):ℂ)*e (u b)-(c a:ℂ)*e (u a) -
          ∑ n ∈ Ico a (b-1), ((c (n+1)-c n:ℝ):ℂ)*e (u (n+1))))
      have htr2 := norm_add_le (e (u a)) (e (u b))
      rw [e_norm, e_norm] at htr2
      have hnormI : ‖(-Complex.I:ℂ)‖ = 1 := by simp
      have hpart : ‖-Complex.I*((c (b-1):ℂ)*e (u b)-(c a:ℂ)*e (u a) -
          ∑ n ∈ Ico a (b-1), ((c (n+1)-c n:ℝ):ℂ)*e (u (n+1)))‖ ≤
          |c (b-1)| + |c a| + ∑ n ∈ Ico a (b-1), |c (n+1)-c n| := by
        rw [norm_mul, hnormI, one_mul]
        calc
          ‖(c (b-1):ℂ)*e (u b)-(c a:ℂ)*e (u a) -
              ∑ n ∈ Ico a (b-1), ((c (n+1)-c n:ℝ):ℂ)*e (u (n+1))‖
              ≤ ‖(c (b-1):ℂ)*e (u b)-(c a:ℂ)*e (u a)‖ +
                ‖∑ n ∈ Ico a (b-1), ((c (n+1)-c n:ℝ):ℂ)*e (u (n+1))‖ :=
            norm_sub_le _ _
          _ ≤ (‖(c (b-1):ℂ)*e (u b)‖ + ‖(c a:ℂ)*e (u a)‖) +
                ∑ n ∈ Ico a (b-1), ‖((c (n+1)-c n:ℝ):ℂ)*e (u (n+1))‖ := by
            gcongr
            · exact norm_sub_le _ _
            · exact norm_sum_le _ _
          _ = |c (b-1)| + |c a| + ∑ n ∈ Ico a (b-1), |c (n+1)-c n| := by
            simp only [norm_mul, zQF, zQJ, e_norm, mul_one]
      linarith
    have htele : ∑ n ∈ Ico a (b-1), |c (n+1)-c n| = c a-c (b-1) := by
      have hcongr : ∑ n ∈ Ico a (b-1), |c (n+1)-c n| =
          ∑ n ∈ Ico a (b-1), (c n-c (n+1)) := by
        refine zQa rfl fun n hn => ?_
        have hle := hc_anti n hn
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
      rw [hcongr, zZaj c (by omega)]
    have ha_mem:a ∈ Ico a b := by simp [hlt]
    have hb_mem:b-1 ∈ Ico a b := by simp; omega
    have hca := hc_bound a ha_mem
    have hcb := hc_bound (b-1) hb_mem
    have hca_le:c a ≤ 1/(2*δ) := (abs_le.mp hca).2
    have hcb_ge : -(1/(2*δ)) ≤ c (b-1) := (abs_le.mp hcb).1
    have hnorm2 : ‖(2:ℂ) * ∑ n ∈ Icc a b, e (u n)‖ = 2 * ‖∑ n ∈ Icc a b, e (u n)‖ := by
      rw [norm_mul]; simp
    have h4:4*(1/(2*δ)) = 2/δ := by ring
    have h2d:2*(1/δ) = 2/δ := by ring
    linarith

private lemma zZbW {θ:ℕ → ℝ} {a b:ℕ} {lam:ℝ}
    (hstep : ∀ n ∈ Ico a (b-1), lam ≤ θ (n+1)-θ n)
    {x y:ℕ} (hx:a ≤ x) (hxy:x ≤ y) (hy:y < b) :
    ((y-x:ℕ):ℝ)*lam ≤ θ y-θ x := by
  obtain ⟨k, rfl⟩ := zQO hxy
  induction k with
  | zero => simp
  | succ k ih =>
    have hk:x+k ∈ Ico a (b-1) := by simp only [zMh]; omega
    have h1 := hstep (x+k) hk
    have h2 := ih (by omega) (by omega)
    have hsub1:x+(k+1)-x = (x+k-x)+1 := by omega
    rw [hsub1, show x+(k+1) = x+k+1 by omega, zQba, zQaA, add_mul, one_mul]
    linarith

private lemma zZav {θ:ℕ → ℝ} {a b:ℕ} {lam:ℝ} (hlam:0 < lam)
    (hstep : ∀ n ∈ Ico a (b-1), lam ≤ θ (n+1)-θ n)
    {lo hi:ℝ} (hlo:lo ≤ hi) (s:Finset ℕ) (hs:s ⊆ Ico a b)
    (hval : ∀ n ∈ s, lo ≤ θ n ∧ θ n ≤ hi) :
    (s.card:ℝ) ≤ (hi-lo)/lam+1 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
    positivity
  · let m := s.min' hne
    let M := s.max' hne
    have hm_mem:m ∈ s := s.min'_mem hne
    have hM_mem:M ∈ s := s.max'_mem hne
    have hm_Ico := zMh.mp (hs hm_mem)
    have hM_Ico := zMh.mp (hs hM_mem)
    have hmM:m ≤ M := s.min'_le M hM_mem
    have hsub:s ⊆ Icc m M := fun n hn =>
      zMg.mpr ⟨s.min'_le n hn, s.le_max' n hn⟩
    have hcard:s.card ≤ M-m+1 := by
      calc s.card ≤ (Icc m M).card := Finset.card_le_card hsub
        _ = M-m+1 := by rw [zQS]; omega
    have hdiff := zZbW hstep hm_Ico.1 hmM hM_Ico.2
    have hbound:((M-m:ℕ):ℝ)*lam ≤ hi-lo := by
      linarith [(hval m hm_mem).1, (hval M hM_mem).2]
    have hdiv:((M-m:ℕ):ℝ) ≤ (hi-lo)/lam :=
      (le_div_iff₀ hlam).mpr hbound
    have hcardR:(s.card:ℝ) ≤ ((M-m:ℕ):ℝ)+1 := by exact_mod_cast hcard
    linarith

private lemma zZcX {u:ℕ → ℝ} {a b:ℕ} (hab:a < b) {lam:ℝ}
    (hlam0:0 < lam) (hlam1:lam ≤ 1/4)
    (hstep : ∀ n ∈ Ico a (b-1), lam ≤ (u (n+2)-u (n+1))-(u (n+1)-u n)) :
    ‖∑ n ∈ Ico a b, e (u n)‖ ≤
      (((u b-u (b-1))-(u (a+1)-u a))+2)*(5/Real.sqrt lam) := by
  let θ:ℕ → ℝ := fun n => u (n+1)-u n
  have hθstep : ∀ n ∈ Ico a (b-1), lam ≤ θ (n+1)-θ n := hstep
  have hθmono : ∀ {x y:ℕ}, a ≤ x → x ≤ y → y < b → θ x ≤ θ y := by
    intro x y hx hxy hy
    have h := zZbW hθstep hx hxy hy
    have hnn:0 ≤ ((y-x:ℕ):ℝ)*lam := by positivity
    linarith
  let δ:ℝ := Real.sqrt lam
  have hδ0:0 < δ := zQar.mpr hlam0
  have hδ1:δ ≤ 1/2 := by
    rw [show (1/2:ℝ) = Real.sqrt (1/4) by norm_num]
    exact zQp hlam1
  have hδsq:δ*δ = lam := Real.mul_self_sqrt hlam0.le
  have hdivδ:δ/lam = 1/δ := by
    field_simp [hδ0.ne', hlam0.ne']
    linarith
  let K:Finset ℤ := zQbb ⌊θ a⌋ ⌊θ (b-1)⌋
  have hmaps : ∀ n ∈ Ico a b, ⌊θ n⌋ ∈ K := by
    intro n hn
    rw [zMh] at hn
    rw [zMg]
    exact ⟨zQbg (hθmono le_rfl hn.1 (by omega)),
      zQbg (hθmono (by omega) (by omega) (by omega))⟩
  have hpart : ∑ n ∈ Ico a b, e (u n) =
      ∑ k ∈ K, ∑ n ∈ (Ico a b).filter (fun n => ⌊θ n⌋ = k), e (u n) := by
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hper_k : ∀ k ∈ K,
      ‖∑ n ∈ (Ico a b).filter (fun n => ⌊θ n⌋ = k), e (u n)‖ ≤ 5/δ := by
    intro k _
    let Sk := (Ico a b).filter (fun n => ⌊θ n⌋ = k)
    let Sleft := Sk.filter (fun n => θ n < (k:ℝ)+δ)
    let Smid := Sk.filter (fun n => (k:ℝ)+δ ≤ θ n ∧ θ n ≤ (k:ℝ)+1-δ)
    let Sright := Sk.filter (fun n => (k:ℝ)+1-δ < θ n)
    have hsplit : ∑ n ∈ Sk, e (u n) =
        (∑ n ∈ Sleft, e (u n))+(∑ n ∈ Smid, e (u n))+(∑ n ∈ Sright, e (u n)) := by
      have hunion:Sk = (Sleft ∪ Smid) ∪ Sright := by
        ext n
        simp only [Sleft, Smid, Sright, mem_union, zMe]
        constructor
        · intro hn
          by_cases h1:θ n < (k:ℝ)+δ
          · exact Or.inl (Or.inl ⟨hn, h1⟩)
          · by_cases h2:θ n ≤ (k:ℝ)+1-δ
            · exact Or.inl (Or.inr ⟨hn, not_lt.mp h1, h2⟩)
            · exact Or.inr ⟨hn, not_le.mp h2⟩
        · rintro ((⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩) <;> exact hn
      have hd1:Disjoint Sleft Smid := zQE.mpr fun _ _ h1 h2 => by linarith
      have hd2:Disjoint (Sleft ∪ Smid) Sright := by
        rw [Finset.disjoint_union_left]
        refine ⟨zQE.mpr fun _ _ h1 h2 => by linarith,
          zQE.mpr fun _ _ h1 h2 => by linarith⟩
      rw [hunion, zQaD hd2, zQaD hd1]
    have hleft : ‖∑ n ∈ Sleft, e (u n)‖ ≤ 1/δ+1 := by
      calc ‖∑ n ∈ Sleft, e (u n)‖
          ≤ ∑ n ∈ Sleft, ‖e (u n)‖ := norm_sum_le _ _
        _ = (Sleft.card:ℝ) := by simp [e_norm]
        _ ≤ (((k:ℝ)+δ)-(k:ℝ))/lam+1 := by
          apply zZav hlam0 hθstep (by linarith) Sleft
          · exact (zQy _ _).trans (zQy _ _)
          · intro n hn
            simp only [Sleft, Sk, zMe] at hn
            exact ⟨by rw [← hn.1.2]; exact Int.floor_le (θ n), hn.2.le⟩
        _ = 1/δ+1 := by rw [add_sub_cancel_left, hdivδ]
    have hright : ‖∑ n ∈ Sright, e (u n)‖ ≤ 1/δ+1 := by
      calc ‖∑ n ∈ Sright, e (u n)‖
          ≤ ∑ n ∈ Sright, ‖e (u n)‖ := norm_sum_le _ _
        _ = (Sright.card:ℝ) := by simp [e_norm]
        _ ≤ (((k:ℝ)+1)-((k:ℝ)+1-δ))/lam+1 := by
          apply zZav hlam0 hθstep (by linarith) Sright
          · exact (zQy _ _).trans (zQy _ _)
          · intro n hn
            simp only [Sright, Sk, zMe] at hn
            have hlt:θ n < (k:ℝ)+1 := by
              rw [← hn.1.2]; exact Int.lt_floor_add_one (θ n)
            exact ⟨hn.2.le, hlt.le⟩
        _ = 1/δ+1 := by rw [show (k:ℝ)+1-((k:ℝ)+1-δ) = δ by ring, hdivδ]
    have hmid : ‖∑ n ∈ Smid, e (u n)‖ ≤ 2+1/δ := by
      rcases Smid.eq_empty_or_nonempty with hempty | hne
      · rw [hempty, zQag, norm_zero]
        positivity
      · let p := Smid.min' hne
        let q := Smid.max' hne
        have hp_mem:p ∈ Smid := Smid.min'_mem hne
        have hq_mem:q ∈ Smid := Smid.max'_mem hne
        have hp_flt := zMe.mp hp_mem
        have hq_flt := zMe.mp hq_mem
        have hp_Ico := zMh.mp (zMe.mp hp_flt.1).1
        have hq_Ico := zMh.mp (zMe.mp hq_flt.1).1
        have hpq:p ≤ q := Smid.min'_le q hq_mem
        have hSmid_eq:Smid = Icc p q := by
          ext n
          constructor
          · intro hn
            exact zMg.mpr ⟨Smid.min'_le n hn, Smid.le_max' n hn⟩
          · intro hn
            rw [zMg] at hn
            have hn_Ico:n ∈ Ico a b := zMh.mpr ⟨le_trans hp_Ico.1 hn.1, zMi hn.2 hq_Ico.2⟩
            have hθlo:(k:ℝ)+δ ≤ θ n :=
              le_trans hp_flt.2.1 (hθmono hp_Ico.1 hn.1 (zMi hn.2 hq_Ico.2))
            have hθhi:θ n ≤ (k:ℝ)+1-δ :=
              le_trans (hθmono (le_trans hp_Ico.1 hn.1) hn.2 hq_Ico.2) hq_flt.2.2
            have hfl : ⌊θ n⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
            simp only [Smid, Sk, zMe]
            exact ⟨⟨hn_Ico, hfl⟩, hθlo, hθhi⟩
        rw [hSmid_eq]
        have hkl : ‖∑ n ∈ Icc p (q+1), e (u n)‖ ≤ 1+1/δ := by
          apply zZdG (by omega:p ≤ q+1) hδ0 hδ1 (k := k)
          · intro n hn
            rw [zMh] at hn
            have hn_mem:n ∈ Smid := by rw [hSmid_eq, zMg]; omega
            exact (zMe.mp hn_mem).2
          · intro n hn
            rw [zMh] at hn
            exact hθmono (by omega) (by omega) (by omega)
        have hsplit1 : ∑ n ∈ Icc p (q+1), e (u n) =
            (∑ n ∈ Icc p q, e (u n))+e (u (q+1)) := by
          rw [show Icc p (q+1) = insert (q+1) (Icc p q) by
            ext x; simp only [zMg, mem_insert]; omega]
          rw [zQap (by simp), add_comm]
        have htri : ‖∑ n ∈ Icc p q, e (u n)‖ ≤
            ‖∑ n ∈ Icc p (q+1), e (u n)‖ + ‖e (u (q+1))‖ := by
          have heq : ∑ n ∈ Icc p q, e (u n) =
              (∑ n ∈ Icc p (q+1), e (u n))-e (u (q+1)) := by rw [hsplit1]; ring
          rw [heq]
          exact norm_sub_le _ _
        rw [e_norm] at htri
        linarith
    have h4le:(4:ℝ) ≤ 2/δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    have h5d:1/δ+1/δ+1/δ+2/δ = 5/δ := by ring
    have htr_sk : ‖∑ n ∈ Sk, e (u n)‖ ≤
        ‖∑ n ∈ Sleft, e (u n)‖ + ‖∑ n ∈ Smid, e (u n)‖ + ‖∑ n ∈ Sright, e (u n)‖ := by
      rw [hsplit]
      have h1 := norm_add_le ((∑ n ∈ Sleft, e (u n))+(∑ n ∈ Smid, e (u n))) (∑ n ∈ Sright, e (u n))
      have h2 := norm_add_le (∑ n ∈ Sleft, e (u n)) (∑ n ∈ Smid, e (u n))
      linarith
    linarith
  have hKcard:(K.card:ℝ) ≤ (θ (b-1)-θ a)+2 := by
    have hfl_le : ⌊θ a⌋ ≤ ⌊θ (b-1)⌋ :=
      zQbg (hθmono le_rfl (by omega) (by omega))
    have hc:(K.card:ℤ) = ⌊θ (b-1)⌋ + 1 - ⌊θ a⌋ := by
      dsimp only [K]
      rw [Int.card_Icc]
      omega
    have hcR:(K.card:ℝ) = (⌊θ (b-1)⌋ : ℝ)+1-(⌊θ a⌋ : ℝ) := by exact_mod_cast hc
    have h1:(⌊θ (b-1)⌋ : ℝ) ≤ θ (b-1) := Int.floor_le _
    have h2:θ a-1 < (⌊θ a⌋ : ℝ) := Int.sub_one_lt_floor _
    linarith
  have hθb:θ (b-1) = u b-u (b-1) := by
    dsimp only [θ]
    rw [zQY (by omega:1 ≤ b)]
  calc ‖∑ n ∈ Ico a b, e (u n)‖
      ≤ ∑ k ∈ K, ‖∑ n ∈ (Ico a b).filter (fun n => ⌊θ n⌋ = k), e (u n)‖ := by
        rw [hpart]; exact norm_sum_le _ _
    _ ≤ ∑ _k ∈ K, (5/δ) := zQj hper_k
    _ = (K.card:ℝ)*(5/δ) := by simp
    _ ≤ ((θ (b-1)-θ a)+2)*(5/δ) :=
        zMb hKcard (by positivity)
    _ = (((u b-u (b-1))-(u (a+1)-u a))+2)*(5/Real.sqrt lam) := by
        rw [hθb]

private lemma zZbt (α:ℝ) (n:ℕ) (hn:1 ≤ n) :
    (α/((n+2:ℕ):ℝ)-α/((n+1:ℕ):ℝ)) -
      (α/((n+1:ℕ):ℝ)-α/(n:ℝ)) =
      2*α/((n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2)) := by
  have hn0:(n:ℝ) ≠ 0 := by positivity
  have hn1:(n:ℝ)+1 ≠ 0 := by positivity
  have hn2:(n:ℝ)+2 ≠ 0 := by positivity
  push_cast
  field_simp [hn0, hn1, hn2]
  ring

private lemma zZaV {α:ℝ} (hα:0 < α) {a b:ℕ}
    (ha:1 ≤ a) (hab:a ≤ b) :
    ‖∑ n ∈ zQbb a b, e (α/(n:ℝ))‖ ≤
      5*Real.sqrt (α*(b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2)/2)/(a:ℝ)^2 +
        11*Real.sqrt ((b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2)/(2*α)) := by
  set B3:ℝ := (b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2)
  have haR:(1:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
  have habR:(a:ℝ) ≤ (b:ℝ) := by exact_mod_cast hab
  have ha0:(0:ℝ) < (a:ℝ) := by linarith
  have hb0:(0:ℝ) < (b:ℝ) := by linarith
  have hB3_pos:0 < B3 := by dsimp [B3]; positivity
  have hB3_ge:(b:ℝ)^3 ≤ B3 := by
    dsimp [B3]; nlinarith
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [Finset.Icc_self, Finset.sum_singleton, e_norm]
    have hprod:(5*Real.sqrt (α*B3/2)/(a:ℝ)^2) *
        (11*Real.sqrt (B3/(2*α))) =
        55*(B3/(2*(a:ℝ)^2)) := by
      have hsq:Real.sqrt (α*B3/2)*Real.sqrt (B3/(2*α)) = B3/2 := by
        rw [← zQZ (by positivity)]
        have heq:α*B3/2*(B3/(2*α)) = (B3/2)^2 := by field_simp [hα.ne']
        rw [heq, zQax (by positivity)]
      calc
        (5*Real.sqrt (α*B3/2)/(a:ℝ)^2)*(11*Real.sqrt (B3/(2*α)))
            = 55*(Real.sqrt (α*B3/2)*Real.sqrt (B3/(2*α)))/(a:ℝ)^2 := by ring
        _ = 55*(B3/2)/(a:ℝ)^2 := by rw [hsq]
        _ = 55*(B3/(2*(a:ℝ)^2)) := by ring
    have hB3a:(a:ℝ)^2 ≤ B3 := by dsimp [B3]; nlinarith
    have hge1:(1:ℝ) ≤ 55*(B3/(2*(a:ℝ)^2)) := by
      have h1:(1:ℝ) ≤ B3/(a:ℝ)^2 := (one_le_div (by positivity)).mpr hB3a
      have h2:B3/(2*(a:ℝ)^2) = (B3/(a:ℝ)^2)/2 := by ring
      linarith
    have hsum_ge:1 ≤ 5*Real.sqrt (α*B3/2)/(a:ℝ)^2 +
        11*Real.sqrt (B3/(2*α)) := by
      set x := 5*Real.sqrt (α*B3/2)/(a:ℝ)^2
      set y := 11*Real.sqrt (B3/(2*α))
      have hx:0 ≤ x := by positivity
      have hy:0 ≤ y := by positivity
      nlinarith [sq_nonneg (x-y)]
    simpa only [B3, mul_assoc] using hsum_ge
  · set lam:ℝ := 2*α/B3
    have hlam0:0 < lam := by positivity
    by_cases hbig:1/4 < lam
    · have htriv : ‖∑ n ∈ Icc a b, e (α/(n:ℝ))‖ ≤ (b:ℝ) := by
        calc ‖∑ n ∈ Icc a b, e (α/(n:ℝ))‖
            ≤ ∑ n ∈ Icc a b, ‖e (α/(n:ℝ))‖ := norm_sum_le _ _
          _ = ((Icc a b).card:ℝ) := by simp [e_norm]
          _ ≤ (b:ℝ) := by
            rw [zQS]
            exact_mod_cast (show b+1-a ≤ b by omega)
      have hα_ge:B3/8 < α := by
        dsimp [lam] at hbig
        rw [div_lt_div_iff₀ (by norm_num) hB3_pos] at hbig
        linarith
      have hsq:B3/4 ≤ Real.sqrt (α*B3/2) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        nlinarith
      have hmain:(b:ℝ) ≤ 5*Real.sqrt (α*B3/2)/(a:ℝ)^2 := by
        rw [le_div_iff₀ (by positivity)]
        have hab2:(a:ℝ)^2 ≤ (b:ℝ)^2 := by nlinarith
        have hba:(b:ℝ)*(a:ℝ)^2 ≤ (b:ℝ)^3 := by nlinarith
        nlinarith
      have h2nd:0 ≤ 11*Real.sqrt (B3/(2*α)) := by positivity
      have hres : ‖∑ n ∈ Icc a b, e (α/(n:ℝ))‖ ≤
          5*Real.sqrt (α*B3/2)/(a:ℝ)^2+11*Real.sqrt (B3/(2*α)) := by
        linarith
      simpa only [B3, mul_assoc] using hres
    · push Not at hbig
      have hstep : ∀ n ∈ Ico a (b-1),
          lam ≤ (α/((n+2:ℕ):ℝ)-α/((n+1:ℕ):ℝ)) -
            (α/((n+1:ℕ):ℝ)-α/(n:ℝ)) := by
        intro n hn
        rw [zMh] at hn
        rw [zZbt α n (by omega)]
        dsimp only [lam, B3]
        have hn_pos:(0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hnb:(n:ℝ) ≤ (b:ℝ) := by exact_mod_cast (show n ≤ b by omega)
        have hden:(n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2) ≤
            (b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2) := by
          have h1:(n:ℝ) ≤ (b:ℝ) := hnb
          have h2:(n:ℝ)+1 ≤ (b:ℝ)+1 := by linarith
          have h3:(n:ℝ)+2 ≤ (b:ℝ)+2 := by linarith
          gcongr
        exact zMc (by positivity) (by positivity) hden
      have hvdc := zZcX (u := fun n => α/(n:ℝ)) hlt hlam0 hbig hstep
      have hsplit : ∑ n ∈ Icc a b, e (α/(n:ℝ)) =
          (∑ n ∈ Ico a b, e (α/(n:ℝ)))+e (α/(b:ℝ)) := by
        rw [← Finset.sum_Ico_add_eq_sum_Icc hab]
      have htri : ‖∑ n ∈ Icc a b, e (α/(n:ℝ))‖ ≤
          ‖∑ n ∈ Ico a b, e (α/(n:ℝ))‖ + 1 := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (by rw [e_norm])
      have hvar:(α/(b:ℝ)-α/((b-1:ℕ):ℝ)) -
          (α/((a+1:ℕ):ℝ)-α/(a:ℝ)) ≤ α/(a:ℝ)^2 := by
        have hb1:(b-1:ℕ) < b := by omega
        have hb1pos:(0:ℝ) < ((b-1:ℕ):ℝ) := by exact_mod_cast (show 0 < b-1 by omega)
        have hfirst:α/(b:ℝ)-α/((b-1:ℕ):ℝ) ≤ 0 := by
          have:α/(b:ℝ) ≤ α/((b-1:ℕ):ℝ) :=
            zMc hα.le hb1pos (by exact_mod_cast hb1.le)
          linarith
        have hsecond:α/(a:ℝ)-α/((a+1:ℕ):ℝ) ≤ α/(a:ℝ)^2 := by
          have ha0:(a:ℝ) ≠ 0 := by positivity
          have ha1:(a:ℝ)+1 ≠ 0 := by positivity
          have heq:α/(a:ℝ)-α/((a+1:ℕ):ℝ) = α/((a:ℝ)*((a:ℝ)+1)) := by
            push_cast; field_simp [ha0, ha1]; ring
          rw [heq]
          exact zMc hα.le (by positivity) (by nlinarith)
        linarith
      have hsqrt_inv:1/Real.sqrt lam = Real.sqrt (B3/(2*α)) := by
        dsimp only [lam]
        rw [zQaR (by positivity), one_div_div, ← zQaR (by positivity)]
      have h1le:(1:ℝ) ≤ 1/Real.sqrt lam := by
        rw [one_le_div (zQar.mpr hlam0)]
        have:Real.sqrt lam ≤ Real.sqrt (1/4) := zQp hbig
        have h14:Real.sqrt (1/4:ℝ) = 1/2 := by norm_num
        linarith
      have hterm1:(α/(a:ℝ)^2)*(5/Real.sqrt lam) =
          5*Real.sqrt (α*B3/2)/(a:ℝ)^2 := by
        rw [show (5:ℝ)/Real.sqrt lam = 5*(1/Real.sqrt lam) by ring, hsqrt_inv]
        have hsq:α*Real.sqrt (B3/(2*α)) = Real.sqrt (α*B3/2) := by
          calc α*Real.sqrt (B3/(2*α))
              = Real.sqrt (α^2)*Real.sqrt (B3/(2*α)) := by rw [zQax hα.le]
            _ = Real.sqrt (α^2*(B3/(2*α))) := (zQZ (sq_nonneg α) _).symm
            _ = Real.sqrt (α*B3/2) := by congr 1; field_simp [hα.ne']
        calc
          α/(a:ℝ)^2*(5*Real.sqrt (B3/(2*α)))
              = 5*(α*Real.sqrt (B3/(2*α)))/(a:ℝ)^2 := by ring
          _ = 5*Real.sqrt (α*B3/2)/(a:ℝ)^2 := by rw [hsq]
      have hres : ‖∑ n ∈ Icc a b, e (α/(n:ℝ))‖ ≤
          5*Real.sqrt (α*B3/2)/(a:ℝ)^2+11*Real.sqrt (B3/(2*α)) := by
        have hmul:(((α/(b:ℝ)-α/((b-1:ℕ):ℝ)) -
            (α/((a+1:ℕ):ℝ)-α/(a:ℝ)))+2)*(5/Real.sqrt lam) ≤
            (α/(a:ℝ)^2+2)*(5/Real.sqrt lam) :=
          zMb (by linarith) (by positivity)
        have h10:(α/(a:ℝ)^2+2)*(5/Real.sqrt lam) =
            (α/(a:ℝ)^2)*(5/Real.sqrt lam)+10*(1/Real.sqrt lam) := by ring
        have hexp:(α/(a:ℝ)^2+2)*(5/Real.sqrt lam)+1 ≤
            (α/(a:ℝ)^2)*(5/Real.sqrt lam)+11*(1/Real.sqrt lam) := by
          linarith
        rw [hterm1, hsqrt_inv] at hexp
        linarith
      simpa only [B3, mul_assoc] using hres

private lemma zZv {α:ℝ} (hα:0 < α) {A B a b:ℕ}
    (hA:1 ≤ A) (ha:A ≤ a) (hb:b ≤ B) :
    ‖∑ n ∈ zQbb a b, e (α/(n:ℝ))‖ ≤
      5*Real.sqrt (α*(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/2)/(A:ℝ)^2 +
        11*Real.sqrt ((B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/(2*α)) := by
  by_cases hab:a ≤ b
  · have h := zZaV hα (le_trans hA ha) hab
    have hApos:(0:ℝ) < (A:ℝ) := by exact_mod_cast (show 0 < A by omega)
    have haR:(A:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
    have hbR:(b:ℝ) ≤ (B:ℝ) := by exact_mod_cast hb
    have hB3:(b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2) ≤
        (B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2) := by gcongr
    have h1:5*Real.sqrt (α*(b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2)/2)/(a:ℝ)^2 ≤
        5*Real.sqrt (α*(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/2)/(A:ℝ)^2 := by
      have hnum:α*(b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2)/2 ≤
          α*(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/2 := by
        have:α*((b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2)) ≤
            α*((B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)) :=
          zMa hB3 hα.le
        linarith
      have hsq := zQp hnum
      have hsq2:(A:ℝ)^2 ≤ (a:ℝ)^2 := by gcongr
      exact div_le_div₀ (by positivity) (by linarith) (by positivity) hsq2
    have h2:11*Real.sqrt ((b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2)/(2*α)) ≤
        11*Real.sqrt ((B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/(2*α)) := by
      have hnum := zMd hB3 (by positivity:(0:ℝ) ≤ 2*α)
      linarith [zQp hnum]
    linarith
  · have hemp:zQbb a b = ∅ := zQT hab
    rw [hemp, zQag, norm_zero]
    positivity

private lemma zZdC {a b:ℕ} (ha:1 ≤ a) (f:ℕ → ℂ) {B:ℝ} (hB:0 ≤ B)
    (hpref : ∀ b' ∈ Icc a b, ‖∑ n ∈ Icc a b', f n‖ ≤ B) :
    ‖∑ n ∈ Icc a b, ((Real.log (n:ℝ):ℝ):ℂ)*f n‖ ≤ 2*Real.log (b:ℝ)*B := by
  by_cases hab:a ≤ b
  · let S:ℕ → ℂ := fun m => ∑ n ∈ Icc a m, f n
    have hid : ∑ n ∈ Icc a b, ((Real.log (n:ℝ):ℝ):ℂ)*f n =
        ((Real.log (b:ℝ):ℝ):ℂ)*S b -
          ∑ n ∈ Ico a b, ((Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ):ℝ):ℂ)*S n := by
      clear hpref
      obtain ⟨k, rfl⟩ := zQO hab
      induction k with
      | zero => simp [S]
      | succ k ih =>
        have hIcc:Icc a (a+(k+1)) = insert (a+k+1) (Icc a (a+k)) := by
          ext x; simp only [zMg, mem_insert]; omega
        have hnot:a+k+1 ∉ Icc a (a+k) := by simp
        rw [hIcc, zQap hnot, ih (by omega)]
        rw [show a+(k+1) = (a+k)+1 by omega,
          zQai (by omega:a ≤ a+k)]
        have hSsucc:S (a+k+1) = S (a+k)+f (a+k+1) := by
          dsimp only [S]
          rw [show Icc a (a+k+1) = insert (a+k+1) (Icc a (a+k)) by
            ext x; simp only [zMg, mem_insert]; omega,
            zQap hnot, add_comm]
        rw [hSsucc]
        push_cast
        ring
    rw [hid]
    have hlogb_nn:0 ≤ Real.log (b:ℝ) := zQH (by exact_mod_cast (le_trans ha hab))
    have hloga_nn:0 ≤ Real.log (a:ℝ) := zQH (by exact_mod_cast ha)
    have hSb : ‖((Real.log (b:ℝ):ℝ):ℂ)*S b‖ ≤ Real.log (b:ℝ)*B := by
      rw [norm_mul, zQF, zQJ, abs_of_nonneg hlogb_nn]
      exact zMa (hpref b (zMg.mpr ⟨hab, le_rfl⟩)) hlogb_nn
    have hsum : ‖∑ n ∈ Ico a b, ((Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ):ℝ):ℂ)*S n‖ ≤
        (Real.log (b:ℝ)-Real.log (a:ℝ))*B := by
      calc ‖∑ n ∈ Ico a b, ((Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ):ℝ):ℂ)*S n‖
          ≤ ∑ n ∈ Ico a b, ‖((Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ):ℝ):ℂ)*S n‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Ico a b, (Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ))*B := by
          refine zQj fun n hn => ?_
          rw [zMh] at hn
          have hd_nn:0 ≤ Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ) := by
            have h1:Real.log (n:ℝ) ≤ Real.log ((n+1:ℕ):ℝ) :=
              zQz (by exact_mod_cast (show 0 < n by omega))
                (by exact_mod_cast (show n ≤ n+1 by omega))
            linarith
          rw [norm_mul, zQF, zQJ, abs_of_nonneg hd_nn]
          exact zMa (hpref n (zMg.mpr ⟨hn.1, hn.2.le⟩)) hd_nn
        _ = (∑ n ∈ Ico a b, (Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ)))*B := by
          rw [zQaa]
        _ = (Real.log (b:ℝ)-Real.log (a:ℝ))*B := by
          have ht := zZaj (fun n => -Real.log (n:ℝ)) hab
          have heq : ∑ n ∈ Ico a b, (Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ)) =
              ∑ n ∈ Ico a b, (-Real.log (n:ℝ) - -Real.log ((n+1:ℕ):ℝ)) := by
            refine zQa rfl fun _ _ => by ring
          rw [heq, ht]
          ring
    have htri := norm_sub_le (((Real.log (b:ℝ):ℝ):ℂ)*S b)
      (∑ n ∈ Ico a b, ((Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ):ℝ):ℂ)*S n)
    have hlogaB:0 ≤ Real.log (a:ℝ)*B := zMj hloga_nn hB
    linarith
  · have hemp:zQbb a b = ∅ := zQT hab
    rw [hemp, zQag, norm_zero]
    have hlogb_nn:0 ≤ Real.log (b:ℝ) := by
      rcases zQaK b with rfl | hbpos
      · simp
      · exact zQH (by exact_mod_cast hbpos)
    positivity

private lemma zZbn (X:ℕ) (hX:1 ≤ X) :
    ∑ m ∈ Icc 1 X, (1/(m:ℝ)) ≤ Real.log (X:ℝ)+1 := by
  obtain ⟨k, rfl⟩ := zQO hX
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep:Icc 1 (1+(k+1)) = insert (1+k+1) (Icc 1 (1+k)) := by
      ext x; simp only [zMg, mem_insert]; omega
    rw [hstep, zQap (by simp)]
    have hih := ih (by omega)
    set n:ℕ := 1+k
    have hn:(0:ℝ) < (n:ℝ) := by positivity
    have hlog := zQx (show (0:ℝ) < (n:ℝ)/((n:ℝ)+1) by positivity)
    rw [zQay hn.ne' (by positivity)] at hlog
    have hdiff:1/((n:ℝ)+1) ≤ Real.log ((n:ℝ)+1)-Real.log (n:ℝ) := by
      have heq:(n:ℝ)/((n:ℝ)+1)-1 = -(1/((n:ℝ)+1)) := by
        field_simp [show (n:ℝ)+1 ≠ 0 by positivity]; ring
      linarith
    have hcast:((1+k+1:ℕ):ℝ) = (n:ℝ)+1 := by dsimp [n]; push_cast; ring
    have hcast2:((1+(k+1):ℕ):ℝ) = (n:ℝ)+1 := by dsimp [n]; push_cast; ring
    rw [hcast, hcast2]
    linarith

private lemma zZck (X:ℕ) (hX:1 ≤ X) :
    ∑ n ∈ Icc 1 X, ((n.divisors.card:ℝ)^2) ≤ (X:ℝ)*(Real.log (X:ℝ)+1)^3 := by
  let S := Icc 1 X
  let Q := ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter
    (fun q => q.1.1*q.1.2*q.2.1*q.2.2 ≤ X)
  have hcard_le : ∑ n ∈ S, n.divisors.card^2 ≤ Q.card := by
    let T := S.sigma (fun n => n.divisors ×ˢ n.divisors)
    have hT_card:T.card = ∑ n ∈ S, n.divisors.card^2 := by
      dsimp only [T]
      rw [Finset.card_sigma]
      refine zQa rfl fun n _ => ?_
      rw [Finset.card_product, sq]
    rw [← hT_card]
    let φ:Sigma (fun _:ℕ => ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun x =>
      let n := x.1
      let a := x.2.1
      let b := x.2.2
      let g := Nat.gcd a b
      ((g, a/g), (b/g, n/Nat.lcm a b))
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro x hx
      rcases x with ⟨n, ⟨a, b⟩⟩
      simp only [zQbh, T, Finset.mem_sigma, Finset.mem_product, zQh] at hx
      obtain ⟨hnS, ⟨han, hn0⟩, ⟨hbn, _⟩⟩ := hx
      have hn1:1 ≤ n := (zMg.mp hnS).1
      have hnX:n ≤ X := (zMg.mp hnS).2
      have ha0:0 < a := zQf han (by omega)
      have hb0:0 < b := zQf hbn (by omega)
      have hg0:0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha0
      have hga:Nat.gcd a b ∣ a := zQaY a b
      have hgb:Nat.gcd a b ∣ b := zQaT a b
      have hlcm_dvd:Nat.lcm a b ∣ n := Nat.lcm_dvd han hbn
      have hlcm_pos:0 < Nat.lcm a b := Nat.lcm_pos ha0 hb0
      have hprod_lcm:Nat.gcd a b*(a/Nat.gcd a b)*(b/Nat.gcd a b) = Nat.lcm a b := by
        have h1:Nat.gcd a b*(a/Nat.gcd a b) = a := zQc hga
        have h2:Nat.gcd a b*Nat.lcm a b = a*b := Nat.gcd_mul_lcm a b
        have h3:Nat.gcd a b*(a*(b/Nat.gcd a b)) = a*b := by
          rw [mul_left_comm, zQc hgb]
        rw [h1]
        exact zQI hg0 (by rw [h3, h2])
      have hprod_n:Nat.gcd a b*(a/Nat.gcd a b)*(b/Nat.gcd a b)*(n/Nat.lcm a b) = n := by
        rw [hprod_lcm, zQc hlcm_dvd]
      have ha_le:a ≤ X := le_trans (zQu (by omega) han) hnX
      have hb_le:b ≤ X := le_trans (zQu (by omega) hbn) hnX
      simp only [zQbh, Q, φ, zMe, zMf, S, zMg]
      refine ⟨⟨⟨⟨hg0, le_trans (Nat.gcd_le_left b ha0) ha_le⟩,
        ⟨zQan (Nat.gcd_le_left b ha0) hg0, le_trans (zQA _ _) ha_le⟩⟩,
        ⟨⟨zQan (Nat.gcd_le_right a hb0) hg0, le_trans (zQA _ _) hb_le⟩,
        ⟨zQan (zQu (by omega) hlcm_dvd) hlcm_pos,
          le_trans (zQA _ _) hnX⟩⟩⟩, ?_⟩
      rw [hprod_n]
      exact hnX
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases x₁ with ⟨n₁, ⟨a₁, b₁⟩⟩
      rcases x₂ with ⟨n₂, ⟨a₂, b₂⟩⟩
      simp only [zQbh, T, Finset.mem_sigma, Finset.mem_product, zQh] at hx₁ hx₂
      obtain ⟨_, ⟨ha₁, _⟩, ⟨hb₁, _⟩⟩ := hx₁
      obtain ⟨_, ⟨ha₂, _⟩, ⟨hb₂, _⟩⟩ := hx₂
      simp only [φ, Prod.mk.injEq] at heq
      obtain ⟨⟨hg, ha'⟩, ⟨hb', hc'⟩⟩ := heq
      have hga₁:Nat.gcd a₁ b₁*(a₁/Nat.gcd a₁ b₁) = a₁ := zQc (zQaY a₁ b₁)
      have hga₂:Nat.gcd a₂ b₂*(a₂/Nat.gcd a₂ b₂) = a₂ := zQc (zQaY a₂ b₂)
      have hgb₁:Nat.gcd a₁ b₁*(b₁/Nat.gcd a₁ b₁) = b₁ := zQc (zQaT a₁ b₁)
      have hgb₂:Nat.gcd a₂ b₂*(b₂/Nat.gcd a₂ b₂) = b₂ := zQc (zQaT a₂ b₂)
      have ha_eq:a₁ = a₂ := by rw [← hga₁, ← hga₂, ha', hg]
      have hb_eq:b₁ = b₂ := by rw [← hgb₁, ← hgb₂, hb', hg]
      subst ha_eq; subst hb_eq
      have hn₁:Nat.lcm a₁ b₁*(n₁/Nat.lcm a₁ b₁) = n₁ :=
        zQc (Nat.lcm_dvd ha₁ hb₁)
      have hn₂:Nat.lcm a₁ b₁*(n₂/Nat.lcm a₁ b₁) = n₂ :=
        zQc (Nat.lcm_dvd ha₂ hb₂)
      have hn_eq:n₁ = n₂ := by rw [← hn₁, ← hn₂, hc']
      subst hn_eq
      rfl
  have hQ_card:Q.card = ∑ g ∈ S, ∑ a ∈ S, ∑ b ∈ S, (X/(g*a*b)) := by
    have hstep1:Q.card = ∑ g ∈ S, ∑ a ∈ S, ∑ b ∈ S,
        (S.filter (fun c => g*a*b*c ≤ X)).card := by
      dsimp only [Q]
      rw [Finset.card_filter]
      simp_rw [Finset.sum_product, Finset.card_filter]
    rw [hstep1]
    refine zQa rfl fun g hg => zQa rfl fun a ha =>
      zQa rfl fun b hb => ?_
    have hg0:0 < g := (zMg.mp hg).1
    have ha0:0 < a := (zMg.mp ha).1
    have hb0:0 < b := (zMg.mp hb).1
    have hp0:0 < g*a*b := Nat.mul_pos (Nat.mul_pos hg0 ha0) hb0
    have hflt:S.filter (fun c => g*a*b*c ≤ X) = Icc 1 (X/(g*a*b)) := by
      ext c
      simp only [S, zMe, zMg]
      constructor
      · intro ⟨⟨hc1, _⟩, hmul⟩
        exact ⟨hc1, (zQm hp0).mpr (by rwa [mul_comm])⟩
      · intro ⟨hc1, hcdiv⟩
        have hmul:g*a*b*c ≤ X := by
          rw [mul_comm]; exact (zQm hp0).mp hcdiv
        exact ⟨⟨hc1, le_trans (zQU c hp0) hmul⟩, hmul⟩
    rw [hflt, zQS, zQaM]
  have hcard_R:(∑ n ∈ S, ((n.divisors.card:ℝ)^2)) ≤
      ∑ g ∈ S, ∑ a ∈ S, ∑ b ∈ S, ((X/(g*a*b):ℕ):ℝ) := by
    exact_mod_cast (hcard_le.trans hQ_card.le)
  calc ∑ n ∈ S, ((n.divisors.card:ℝ)^2)
      ≤ ∑ g ∈ S, ∑ a ∈ S, ∑ b ∈ S, ((X/(g*a*b):ℕ):ℝ) := hcard_R
    _ ≤ ∑ g ∈ S, ∑ a ∈ S, ∑ b ∈ S, ((X:ℝ)*(1/(g:ℝ))*(1/(a:ℝ))*(1/(b:ℝ))) := by
      refine zQj fun g hg => zQj fun a ha =>
        zQj fun b hb => ?_
      have hg0:(0:ℝ) < g := by exact_mod_cast (zMg.mp hg).1
      have ha0:(0:ℝ) < a := by exact_mod_cast (zMg.mp ha).1
      have hb0:(0:ℝ) < b := by exact_mod_cast (zMg.mp hb).1
      have hdiv:((X/(g*a*b):ℕ):ℝ) ≤ (X:ℝ)/((g*a*b:ℕ):ℝ) :=
        zQaF
      have heq:(X:ℝ)/((g*a*b:ℕ):ℝ) =
          (X:ℝ)*(1/(g:ℝ))*(1/(a:ℝ))*(1/(b:ℝ)) := by
        push_cast; field_simp [hg0.ne', ha0.ne', hb0.ne']
      linarith
    _ = (X:ℝ)*(∑ m ∈ S, (1/(m:ℝ)))^3 := by
      have h1 : ∀ g ∈ S, ∑ a ∈ S, ∑ b ∈ S, ((X:ℝ)*(1/(g:ℝ))*(1/(a:ℝ))*(1/(b:ℝ))) =
          (X:ℝ)*(1/(g:ℝ))*(∑ m ∈ S, (1/(m:ℝ)))^2 := by
        intro g _
        calc ∑ a ∈ S, ∑ b ∈ S, ((X:ℝ)*(1/(g:ℝ))*(1/(a:ℝ))*(1/(b:ℝ)))
            = ∑ a ∈ S, ((X:ℝ)*(1/(g:ℝ))*(1/(a:ℝ))) * ∑ b ∈ S, (1/(b:ℝ)) := by
              refine zQa rfl fun a _ => by rw [← zQn]
          _ = (∑ a ∈ S, ((X:ℝ)*(1/(g:ℝ)))*(1/(a:ℝ))) * ∑ b ∈ S, (1/(b:ℝ)) := by
              rw [← zQaa]
          _ = ((X:ℝ)*(1/(g:ℝ)) * ∑ a ∈ S, (1/(a:ℝ))) * ∑ b ∈ S, (1/(b:ℝ)) := by
              rw [← zQn]
          _ = (X:ℝ)*(1/(g:ℝ))*(∑ m ∈ S, (1/(m:ℝ)))^2 := by ring
      rw [zQa rfl h1, ← zQaa]
      have h2 : ∑ g ∈ S, (X:ℝ)*(1/(g:ℝ)) = (X:ℝ) * ∑ g ∈ S, (1/(g:ℝ)) := by
        rw [← zQn]
      rw [h2]; ring
    _ ≤ (X:ℝ)*(Real.log (X:ℝ)+1)^3 := by
      have hH := zZbn X hX
      have hHnn:0 ≤ ∑ m ∈ S, (1/(m:ℝ)) := zQv fun _ _ => by positivity
      gcongr

private noncomputable def zZC (U V m:ℕ):ℝ :=
  ∑ a ∈ m.divisors with a ≤ U ∧ m/a ≤ V, Λ a*(μ (m/a):ℝ)

private noncomputable def zZn (V n:ℕ):ℝ :=
  ∑ c ∈ n.divisors with V < c, (μ c:ℝ)

private lemma zZA (n:ℕ) : |(μ n:ℝ)| ≤ 1 := by
  have h : |μ n| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  exact_mod_cast h

private lemma zZaL (n:ℕ) :
    ∑ d ∈ n.divisors, (μ d:ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f:ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.natCoe_apply] at h
  have hZ : ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 := by
    rw [← h, Nat.sum_divisorsAntidiagonal (fun a b => μ a*((ArithmeticFunction.zeta b:ℕ):ℤ))]
    refine zQa rfl fun d hd => ?_
    have hd_pos:0 < n/d := by
      have ⟨hdvd, hn0⟩ := zQh.mp hd
      exact zQan (zQu (zQd hn0) hdvd)
        (zQf hdvd (zQd hn0))
    simp [ArithmeticFunction.zeta_apply, hd_pos.ne']
  have hR:((∑ d ∈ n.divisors, μ d:ℤ):ℝ) = ((if n = 1 then (1:ℤ) else 0:ℤ):ℝ) := by
    rw [hZ]
  simpa using hR

private lemma zZcY (U V m:ℕ) : |zZC U V m| ≤ Real.log (m:ℝ) := by
  calc |zZC U V m|
      ≤ ∑ a ∈ m.divisors with a ≤ U ∧ m/a ≤ V, |Λ a*(μ (m/a):ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ m.divisors with a ≤ U ∧ m/a ≤ V, Λ a := by
      refine zQj fun a _ => ?_
      rw [abs_mul, abs_of_nonneg zQi]
      calc Λ a * |(μ (m/a):ℝ)| ≤ Λ a*1 :=
            zMa (zZA _)
              zQi
        _ = Λ a := mul_one _
    _ ≤ ∑ a ∈ m.divisors, Λ a :=
      zQl (zQy _ _)
        (fun _ _ _ => zQi)
    _ = Real.log (m:ℝ) := zQad

private lemma zZcZ (V n:ℕ) : |zZn V n| ≤ (n.divisors.card:ℝ) := by
  calc |zZn V n|
      ≤ ∑ c ∈ n.divisors with V < c, |(μ c:ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ n.divisors with V < c, (1:ℝ) :=
        zQj fun c _ => zZA c
    _ ≤ ∑ _c ∈ n.divisors, (1:ℝ) :=
        zQl (zQy _ _) (fun _ _ _ => by norm_num)
    _ = (n.divisors.card:ℝ) := by simp

private lemma zZaa {V n:ℕ} (hn:n ≤ V):zZn V n = 0 := by
  dsimp only [zZn]
  refine zQaN fun c hc => ?_
  rw [zMe, zQh] at hc
  have hle:c ≤ n := zQu (zQd hc.1.2) hc.1.1
  omega

private lemma zZcM (U V d:ℕ) (hd:U < d) :
    Λ d =
      (∑ m ∈ d.divisors with m ≤ V, (μ m:ℝ)*Real.log ((d/m:ℕ):ℝ)) -
      (∑ m ∈ d.divisors with m ≤ U*V, zZC U V m) +
      (∑ m ∈ d.divisors with U < m, Λ m*zZn V (d/m)) := by
  have hd0:d ≠ 0 := by omega
  have hB_split : ∀ m ∈ d.divisors,
      zZn V (d/m) =
        (if d/m = 1 then (1:ℝ) else 0) - ∑ c ∈ (d/m).divisors with c ≤ V, (μ c:ℝ) := by
    intro m _
    have hsum := zZaL (d/m)
    have hpart := Finset.sum_filter_add_sum_filter_not (d/m).divisors (fun c => c ≤ V)
      (fun c => (μ c:ℝ))
    have hgt:((d/m).divisors.filter fun c => ¬c ≤ V) =
        (d/m).divisors.filter fun c => V < c := by
      ext c; simp only [zMe, not_le]
    rw [hgt] at hpart
    dsimp only [zZn]
    linarith
  have hT3_eq : ∑ m ∈ d.divisors with U < m, Λ m*zZn V (d/m) =
      Λ d - ∑ m ∈ d.divisors with U < m, Λ m * ∑ c ∈ (d/m).divisors with c ≤ V, (μ c:ℝ) := by
    have hcongr : ∑ m ∈ d.divisors with U < m, Λ m*zZn V (d/m) =
        ∑ m ∈ d.divisors with U < m,
          (Λ m*(if d/m = 1 then (1:ℝ) else 0) -
            Λ m * ∑ c ∈ (d/m).divisors with c ≤ V, (μ c:ℝ)) := by
      refine zQa rfl fun m hm => ?_
      rw [hB_split m (zMe.mp hm).1, mul_sub]
    rw [hcongr, Finset.sum_sub_distrib]
    congr 1
    have hd_mem:d ∈ d.divisors.filter (U < ·) := by
      rw [zMe, zQh]
      exact ⟨⟨dvd_refl d, hd0⟩, hd⟩
    rw [Finset.sum_eq_single d]
    · simp [Nat.div_self (zQd hd0)]
    · intro m hm hne
      rw [zMe, zQh] at hm
      have hdiv_ne:d/m ≠ 1 := by
        intro h1
        have hmul:m*(d/m) = d := zQc hm.1.1
        rw [h1, mul_one] at hmul
        exact hne hmul
      simp [hdiv_ne]
    · intro h; exact absurd hd_mem h
  
  let P_all := (d.divisors.filter (· ≤ V)).sigma (fun c => (d/c).divisors)
  let P_gt := (d.divisors.filter (U < ·)).sigma (fun m => (d/m).divisors.filter (· ≤ V))
  let P_C := (d.divisors.filter (· ≤ U*V)).sigma
    (fun r => r.divisors.filter (fun m => m ≤ U ∧ r/m ≤ V))
  have hPall_sum : ∑ x ∈ P_all, Λ x.2*(μ x.1:ℝ) =
      ∑ c ∈ d.divisors with c ≤ V, (μ c:ℝ)*Real.log ((d/c:ℕ):ℝ) := by
    dsimp only [P_all]
    rw [zQaZ]
    refine zQa rfl fun c _ => ?_
    rw [← zQad, zQn]
    refine zQa rfl fun m _ => by ring
  have hPgt_sum : ∑ x ∈ P_gt, Λ x.1*(μ x.2:ℝ) =
      ∑ m ∈ d.divisors with U < m, Λ m * ∑ c ∈ (d/m).divisors with c ≤ V, (μ c:ℝ) := by
    dsimp only [P_gt]
    rw [zQaZ]
    refine zQa rfl fun m _ => by rw [zQn]
  have hPC_sum : ∑ x ∈ P_C, Λ x.2*(μ (x.1/x.2):ℝ) =
      ∑ r ∈ d.divisors with r ≤ U*V, zZC U V r := by
    dsimp only [P_C, zZC]
    rw [zQaZ]
  have hsplit_all : ∑ x ∈ P_all, Λ x.2*(μ x.1:ℝ) =
      (∑ x ∈ P_all with U < x.2, Λ x.2*(μ x.1:ℝ)) +
      (∑ x ∈ P_all with x.2 ≤ U, Λ x.2*(μ x.1:ℝ)) := by
    have h := (Finset.sum_filter_add_sum_filter_not P_all (fun x => U < x.2)
      (fun x => Λ x.2*(μ x.1:ℝ))).symm
    have hle:(P_all.filter fun x => ¬U < x.2) = P_all.filter fun x => x.2 ≤ U := by
      ext x; simp only [zMe, not_lt]
    rw [hle] at h
    exact h
  have hbij_gt : ∑ x ∈ P_all with U < x.2, Λ x.2*(μ x.1:ℝ) =
      ∑ x ∈ P_gt, Λ x.1*(μ x.2:ℝ) := by
    refine zQG (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨c, m⟩ hx
      simp only [P_all, P_gt, zMe, mem_sigma, zQh] at hx ⊢
      obtain ⟨⟨⟨⟨hcd, _⟩, hcV⟩, hmd, _⟩, hmU⟩ := hx
      have hmc_dvd:c*m ∣ d := by
        obtain ⟨k, hk⟩ := hmd
        refine ⟨k, ?_⟩
        have h1:c*(d/c) = d := zQc hcd
        rw [hk] at h1
        linarith
      have hmd' : m ∣ d := dvd_trans (dvd_mul_left m c) hmc_dvd
      have hcm_div:c ∣ d/m := by
        obtain ⟨k, hk⟩ := hmc_dvd
        refine ⟨k, ?_⟩
        have hm0:0 < m := zQf hmd' (zQd hd0)
        exact zQI hm0 (by rw [zQc hmd']; linarith)
      have hdm0:d/m ≠ 0 :=
        (zQan (zQu (zQd hd0) hmd')
          (zQf hmd' (zQd hd0))).ne'
      exact ⟨⟨⟨hmd', hd0⟩, hmU⟩, ⟨hcm_div, hdm0⟩, hcV⟩
    · intro ⟨c₁, m₁⟩ _ ⟨c₂, m₂⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rfl
    · intro ⟨m, c⟩ hy
      simp only [P_gt, mem_sigma, zMe, zQh] at hy
      obtain ⟨⟨⟨hmd, _⟩, hmU⟩, ⟨hcdm, _⟩, hcV⟩ := hy
      have hmc_dvd:m*c ∣ d := by
        obtain ⟨k, hk⟩ := hcdm
        refine ⟨k, ?_⟩
        have h1:m*(d/m) = d := zQc hmd
        rw [hk] at h1
        linarith
      have hcd:c ∣ d := dvd_trans (dvd_mul_left c m) hmc_dvd
      have hmdc:m ∣ d/c := by
        obtain ⟨k, hk⟩ := hmc_dvd
        refine ⟨k, ?_⟩
        have hc0:0 < c := zQf hcd (zQd hd0)
        exact zQI hc0 (by rw [zQc hcd]; linarith)
      have hdc0:d/c ≠ 0 :=
        (zQan (zQu (zQd hd0) hcd)
          (zQf hcd (zQd hd0))).ne'
      refine ⟨⟨c, m⟩, ?_, rfl⟩
      simp only [P_all, zMe, mem_sigma, zQh]
      exact ⟨⟨⟨⟨hcd, hd0⟩, hcV⟩, hmdc, hdc0⟩, hmU⟩
    · intro ⟨c, m⟩ _; rfl
  have hbij_C : ∑ x ∈ P_all with x.2 ≤ U, Λ x.2*(μ x.1:ℝ) =
      ∑ x ∈ P_C, Λ x.2*(μ (x.1/x.2):ℝ) := by
    refine zQG (fun x _ => ⟨x.2*x.1, x.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨c, m⟩ hx
      simp only [P_all, P_C, zMe, mem_sigma, zQh] at hx ⊢
      obtain ⟨⟨⟨⟨hcd, _⟩, hcV⟩, hmdc, hdc0⟩, hmU⟩ := hx
      have hm0:0 < m := zQf hmdc (zQd hdc0)
      have hc0:0 < c := zQf hcd (zQd hd0)
      have hmc_dvd:m*c ∣ d := by
        obtain ⟨k, hk⟩ := hmdc
        refine ⟨k, ?_⟩
        have h1:c*(d/c) = d := zQc hcd
        rw [hk] at h1
        linarith
      refine ⟨⟨⟨hmc_dvd, hd0⟩, zQbd hmU hcV⟩, ⟨dvd_mul_right m c, by positivity⟩, hmU, ?_⟩
      rwa [zQN c hm0]
    · intro ⟨c₁, m₁⟩ hx₁ ⟨c₂, m₂⟩ hx₂ heq
      simp only [P_all, zMe, mem_sigma, zQh] at hx₁ hx₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hmul, hm_eq⟩ := heq
      subst hm_eq
      have hm0:0 < m₁ := zQf hx₁.1.2.1 (zQd hx₁.1.2.2)
      have hc_eq:c₁ = c₂ := zQI hm0 hmul
      subst hc_eq
      rfl
    · intro ⟨r, m⟩ hy
      simp only [P_C, mem_sigma, zMe, zQh] at hy
      obtain ⟨⟨⟨hrd, _⟩, _⟩, ⟨hmr, hr0⟩, hmU, hrmV⟩ := hy
      have hm0:0 < m := zQf hmr (zQd hr0)
      have hmul:m*(r/m) = r := zQc hmr
      have hcd:r/m ∣ d := dvd_trans ⟨m, by rw [mul_comm]; exact hmul.symm⟩ hrd
      have hc0:0 < r/m := zQf hcd (zQd hd0)
      have hmdc:m ∣ d/(r/m) := by
        obtain ⟨k, hk⟩ := hrd
        refine ⟨k, ?_⟩
        exact zQI hc0 (by
          rw [zQc hcd]
          calc d = r*k := hk
            _ = (m*(r/m))*k := by rw [hmul]
            _ = r/m*(m*k) := by ring)
      have hdc0:d/(r/m) ≠ 0 :=
        (zQan (zQu (zQd hd0) hcd) hc0).ne'
      refine ⟨⟨r/m, m⟩, ?_, ?_⟩
      · simp only [P_all, zMe, mem_sigma, zQh]
        exact ⟨⟨⟨⟨hcd, hd0⟩, hrmV⟩, hmdc, hdc0⟩, hmU⟩
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
        exact hmul
    · intro ⟨c, m⟩ hx
      simp only [P_all, zMe, mem_sigma, zQh] at hx
      have hm0:0 < m := zQf hx.1.2.1 (zQd hx.1.2.2)
      simp [zQN c hm0]
  linarith

private lemma zZbY {L₁ L₂ H:ℕ} (hH:1 ≤ H) (f:ℕ → ℂ) :
    ‖∑ n ∈ Icc L₁ L₂, f n‖ ^ 2 ≤
      (((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ) *
        (∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H-1), (1-(r:ℝ)/(H:ℝ)) *
            (∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
              f n*starRingEnd ℂ (f (n+r))).re) := by
  by_cases hle:L₁ ≤ L₂
  · let Sidx:Finset ℕ := Icc L₁ (L₂+H-1)
    let g:ℕ → ℕ → ℂ := fun s j => if L₁+j ≤ s ∧ s ≤ L₂+j then f (s-j) else 0
    have hHpos:(0:ℝ) < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
    have hsum_id : ∑ s ∈ Sidx, ∑ j ∈ range H, g s j = (H:ℂ) * ∑ n ∈ Icc L₁ L₂, f n := by
      rw [zQak]
      have hinner : ∀ j ∈ range H, ∑ s ∈ Sidx, g s j = ∑ n ∈ Icc L₁ L₂, f n := by
        intro j hj
        rw [mem_range] at hj
        dsimp only [g]
        rw [← zQab]
        have hflt:Sidx.filter (fun s => L₁+j ≤ s ∧ s ≤ L₂+j) = Icc (L₁+j) (L₂+j) := by
          ext s; simp only [Sidx, zMe, zMg]; omega
        rw [hflt]
        refine zQG (fun s _ => s-j) ?_ ?_ ?_ ?_
        · intro s hs; simp only [zMg] at hs ⊢; omega
        · intro s₁ hs₁ s₂ hs₂ heq; simp only [zMg] at hs₁ hs₂; omega
        · intro n hn
          refine ⟨n+j, ?_, by omega⟩
          simp only [zMg] at hn ⊢; omega
        · intro s _; rfl
      rw [zQa rfl hinner, zQD, zQaW, nsmul_eq_mul]
    have hcs:((H:ℝ) * ‖∑ n ∈ Icc L₁ L₂, f n‖)^2 ≤
        (Sidx.card:ℝ) * ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 := by
      have h1:(H:ℝ) * ‖∑ n ∈ Icc L₁ L₂, f n‖ = ‖∑ s ∈ Sidx, ∑ j ∈ range H, g s j‖ := by
        rw [hsum_id, norm_mul, Complex.norm_natCast]
      have h2 : ‖∑ s ∈ Sidx, ∑ j ∈ range H, g s j‖ ≤ ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ :=
        norm_sum_le _ _
      have h3:(∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖)^2 ≤
          (Sidx.card:ℝ) * ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 := by
        simpa using zQaj Sidx (fun _ => (1:ℝ))
          (fun s => ‖∑ j ∈ range H, g s j‖)
      calc ((H:ℝ) * ‖∑ n ∈ Icc L₁ L₂, f n‖)^2
          = ‖∑ s ∈ Sidx, ∑ j ∈ range H, g s j‖ ^ 2 := by rw [h1]
        _ ≤ (∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖)^2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ ≤ (Sidx.card:ℝ) * ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 := h3
    have hnorm_sq : ∀ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 =
        ∑ j₁ ∈ range H, ∑ j₂ ∈ range H, (g s j₁*starRingEnd ℂ (g s j₂)).re := by
      intro s _
      have hmc:((∑ j ∈ range H, g s j)*starRingEnd ℂ (∑ j ∈ range H, g s j)).re =
          ‖∑ j ∈ range H, g s j‖ ^ 2 := by
        rw [Complex.mul_conj, zQaw, Complex.normSq_eq_norm_sq]
      rw [← hmc, map_sum, zQaa]
      simp_rw [zQn, zQaI]
    have hswap : ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 =
        ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          ∑ s ∈ Sidx, (g s j₁*starRingEnd ℂ (g s j₂)).re := by
      rw [zQa rfl hnorm_sq]
      rw [zQak]
      refine zQa rfl fun j₁ _ => zQak
    let T:ℕ → ℝ := fun r =>
      (∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
        f n*starRingEnd ℂ (f (n+r))).re
    have hdiag : ∀ j ∈ range H,
        ∑ s ∈ Sidx, (g s j*starRingEnd ℂ (g s j)).re = ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 := by
      intro j hj
      rw [mem_range] at hj
      have hre : ∀ s, (g s j*starRingEnd ℂ (g s j)).re =
          if L₁+j ≤ s ∧ s ≤ L₂+j then ‖f (s-j)‖ ^ 2 else 0 := by
        intro s
        dsimp only [g]
        split_ifs
        · rw [Complex.mul_conj, zQaw, Complex.normSq_eq_norm_sq]
        · simp
      simp_rw [hre, ← zQab]
      have hflt:Sidx.filter (fun s => L₁+j ≤ s ∧ s ≤ L₂+j) = Icc (L₁+j) (L₂+j) := by
        ext s; simp only [Sidx, zMe, zMg]; omega
      rw [hflt]
      refine zQG (fun s _ => s-j) ?_ ?_ ?_ ?_
      · intro s hs; simp only [zMg] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ heq; simp only [zMg] at hs₁ hs₂; omega
      · intro n hn
        refine ⟨n+j, ?_, by omega⟩
        simp only [zMg] at hn ⊢; omega
      · intro s _; rfl
    have hoff_lt : ∀ j₁ ∈ range H, ∀ j₂ ∈ range H, j₁ < j₂ →
        ∑ s ∈ Sidx, (g s j₁*starRingEnd ℂ (g s j₂)).re = T (j₂-j₁) := by
      intro j₁ hj₁ j₂ hj₂ hlt
      rw [mem_range] at hj₁ hj₂
      have hterm : ∀ s, (g s j₁*starRingEnd ℂ (g s j₂)).re =
          if L₁+j₂ ≤ s ∧ s ≤ L₂+j₁ then
            (f (s-j₂)*starRingEnd ℂ (f (s-j₁))).re else 0 := by
        intro s
        dsimp only [g]
        by_cases hcond:L₁+j₂ ≤ s ∧ s ≤ L₂+j₁
        · rw [if_pos (by omega), if_pos (by omega), if_pos hcond]
          have hconj:(f (s-j₁)*starRingEnd ℂ (f (s-j₂))).re =
              (starRingEnd ℂ (f (s-j₁)*starRingEnd ℂ (f (s-j₂)))).re := by
            rw [Complex.conj_re]
          rw [hconj, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          simp [mul_comm]
        · rw [if_neg hcond]
          by_cases h1:L₁+j₁ ≤ s ∧ s ≤ L₂+j₁
          · rw [if_pos h1, if_neg (by omega)]; simp
          · rw [if_neg h1]; simp
      simp_rw [hterm, ← zQab]
      have hflt:Sidx.filter (fun s => L₁+j₂ ≤ s ∧ s ≤ L₂+j₁) = Icc (L₁+j₂) (L₂+j₁) := by
        ext s; simp only [Sidx, zMe, zMg]; omega
      rw [hflt]
      dsimp only [T]
      rw [zQaI]
      refine zQG (fun s _ => s-j₂) ?_ ?_ ?_ ?_
      · intro s hs; simp only [zMg, zMe] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ heq; simp only [zMg] at hs₁ hs₂; omega
      · intro n hn
        simp only [zMe, zMg] at hn
        refine ⟨n+j₂, ?_, by omega⟩
        simp only [zMg]; omega
      · intro s hs
        simp only [zMg] at hs
        have heq:s-j₁ = s-j₂+(j₂-j₁) := by omega
        rw [heq]
    have hoff_gt : ∀ j₁ ∈ range H, ∀ j₂ ∈ range H, j₂ < j₁ →
        ∑ s ∈ Sidx, (g s j₁*starRingEnd ℂ (g s j₂)).re = T (j₁-j₂) := by
      intro j₁ hj₁ j₂ hj₂ hlt
      rw [← hoff_lt j₂ hj₂ j₁ hj₁ hlt]
      refine zQa rfl fun s _ => ?_
      have hconj:(g s j₁*starRingEnd ℂ (g s j₂)).re =
          (starRingEnd ℂ (g s j₁*starRingEnd ℂ (g s j₂))).re := by rw [Complex.conj_re]
      rw [hconj, map_mul]
      simp [mul_comm]
    let F:ℕ × ℕ → ℝ := fun p => ∑ s ∈ Sidx, (g s p.1*starRingEnd ℂ (g s p.2)).re
    have hpair_sum : ∑ j₁ ∈ range H, ∑ j₂ ∈ range H, F (j₁, j₂) =
        (H:ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H-1), ((H-r:ℕ):ℝ)*T r := by
      rw [← Finset.sum_product']
      let P := range H ×ˢ range H
      let P_eq := P.filter (fun p => p.1 = p.2)
      let P_lt := P.filter (fun p => p.1 < p.2)
      let P_gt := P.filter (fun p => p.2 < p.1)
      have hunion:P = (P_eq ∪ P_lt) ∪ P_gt := by
        ext ⟨j₁, j₂⟩
        simp only [P, P_eq, P_lt, P_gt, mem_union, zMe]
        constructor
        · intro h
          rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
          · exact Or.inl (Or.inr ⟨h, hlt⟩)
          · exact Or.inl (Or.inl ⟨h, heq⟩)
          · exact Or.inr ⟨h, hgt⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hd1:Disjoint P_eq P_lt := zQE.mpr fun _ _ h1 h2 => by omega
      have hd2:Disjoint (P_eq ∪ P_lt) P_gt := by
        rw [Finset.disjoint_union_left]
        exact ⟨zQE.mpr fun _ _ h1 h2 => by omega,
          zQE.mpr fun _ _ h1 h2 => by omega⟩
      have hPe : ∑ p ∈ P_eq, F p = (H:ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 := by
        have hbij : ∑ p ∈ P_eq, F p = ∑ j ∈ range H, F (j, j) := by
          refine zQG (fun p _ => p.1) ?_ ?_ ?_ ?_
          · intro ⟨j₁, j₂⟩ hp; simp only [P_eq, P, zMe, zMf] at hp; exact hp.1.1
          · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
            simp only [P_eq, zMe] at h₁ h₂
            simp only [Prod.mk.injEq]; exact ⟨heq, by omega⟩
          · intro j hj
            refine ⟨(j, j), ?_, rfl⟩
            simp only [P_eq, P, zMe, zMf]; exact ⟨⟨hj, hj⟩, trivial⟩
          · intro ⟨j₁, j₂⟩ hp
            simp only [P_eq, zMe] at hp
            rw [hp.2]
        rw [hbij]
        have hcongr : ∑ j ∈ range H, F (j, j) = ∑ _j ∈ range H, ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 :=
          zQa rfl fun j hj => hdiag j hj
        rw [hcongr, zQD, zQaW, nsmul_eq_mul]
      have hPlt : ∑ p ∈ P_lt, F p = ∑ r ∈ Icc 1 (H-1), ((H-r:ℕ):ℝ)*T r := by
        have hmaps : ∀ p ∈ P_lt, p.2-p.1 ∈ Icc 1 (H-1) := by
          intro ⟨j₁, j₂⟩ hp
          simp only [P_lt, P, zMe, zMf, mem_range, zMg] at hp ⊢; omega
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine zQa rfl fun r hr => ?_
        rw [zMg] at hr
        have hcongr : ∑ p ∈ P_lt.filter (fun p => p.2-p.1 = r), F p =
            ∑ _p ∈ P_lt.filter (fun p => p.2-p.1 = r), T r := by
          refine zQa rfl fun p hp => ?_
          rcases p with ⟨j₁, j₂⟩
          simp only [P_lt, P, zMe, zMf] at hp
          rw [← hp.2]
          exact hoff_lt j₁ hp.1.1.1 j₂ hp.1.1.2 hp.1.2
        rw [hcongr, zQD, nsmul_eq_mul]
        congr 1
        have hcard:(P_lt.filter (fun p => p.2-p.1 = r)).card = H-r := by
          rw [← zQaW (H-r)]
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro ⟨j₁, j₂⟩ hp
            simp only [P_lt, P, zMe, zMf, mem_range] at hp ⊢; omega
          · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
            simp only [P_lt, zMe] at h₁ h₂
            simp only [Prod.mk.injEq]; exact ⟨heq, by omega⟩
          · intro j₁ hj₁
            rw [mem_range] at hj₁
            refine ⟨(j₁, j₁+r), ?_, rfl⟩
            simp only [P_lt, P, zMe, zMf, mem_range]; omega
        rw [hcard]
      have hPgt : ∑ p ∈ P_gt, F p = ∑ p ∈ P_lt, F p := by
        refine zQG (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro ⟨j₁, j₂⟩ hp; simp only [P_gt, P_lt, P, zMe, zMf] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.2 heq.1
        · intro ⟨j₁, j₂⟩ hp
          simp only [P_lt, P, zMe, zMf] at hp
          refine ⟨(j₂, j₁), ?_, rfl⟩
          simp only [P_gt, P, zMe, zMf]
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro ⟨j₁, j₂⟩ hp
          simp only [P_gt, P, zMe, zMf] at hp
          dsimp only [F]
          rw [hoff_gt j₁ hp.1.1 j₂ hp.1.2 hp.2, hoff_lt j₂ hp.1.2 j₁ hp.1.1 hp.2]
      calc ∑ p ∈ P, F p
          = (∑ p ∈ P_eq, F p)+(∑ p ∈ P_lt, F p) + ∑ p ∈ P_gt, F p := by
            rw [hunion, zQaD hd2, zQaD hd1]
        _ = (H:ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
              2 * ∑ r ∈ Icc 1 (H-1), ((H-r:ℕ):ℝ)*T r := by
            rw [hPe, hPgt, hPlt]; ring
    have hnn_sum:0 ≤ ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 :=
      zQv fun _ _ => sq_nonneg _
    have hScard_le:(Sidx.card:ℝ) ≤ (((Icc L₁ L₂).card+H:ℕ):ℝ) := by
      have hc:Sidx.card ≤ (Icc L₁ L₂).card+H := by
        dsimp only [Sidx]
        rw [zQS, zQS]
        omega
      exact_mod_cast hc
    have hstep1:((H:ℝ) * ‖∑ n ∈ Icc L₁ L₂, f n‖)^2 ≤
        (((Icc L₁ L₂).card+H:ℕ):ℝ) *
          ((H:ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
            2 * ∑ r ∈ Icc 1 (H-1), ((H-r:ℕ):ℝ)*T r) := by
      calc ((H:ℝ) * ‖∑ n ∈ Icc L₁ L₂, f n‖)^2
          ≤ (Sidx.card:ℝ) * ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 := hcs
        _ ≤ (((Icc L₁ L₂).card+H:ℕ):ℝ) * ∑ s ∈ Sidx, ‖∑ j ∈ range H, g s j‖ ^ 2 :=
            zMb hScard_le hnn_sum
        _ = (((Icc L₁ L₂).card+H:ℕ):ℝ) *
              ((H:ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
                2 * ∑ r ∈ Icc 1 (H-1), ((H-r:ℕ):ℝ)*T r) := by
            rw [hswap]; exact congrArg _ hpair_sum
    have hdiv_eq :
        ((H:ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H-1), ((H-r:ℕ):ℝ)*T r)/(H:ℝ) =
        ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H-1), (1-(r:ℝ)/(H:ℝ))*T r := by
      rw [add_div, mul_div_cancel_left₀ _ hHpos.ne', mul_div_assoc, Finset.sum_div]
      congr 2
      refine zQa rfl fun r hr => ?_
      rw [zMg] at hr
      have hcast:((H-r:ℕ):ℝ) = (H:ℝ)-(r:ℝ) := zQL (by omega)
      rw [hcast, mul_div_right_comm]
      congr 1
      field_simp [hHpos.ne']
    have hH2pos:(0:ℝ) < (H:ℝ)^2 := sq_pos_of_pos hHpos
    rw [mul_pow] at hstep1
    have hstep2 := (le_div_iff₀' hH2pos).mpr hstep1
    have hrew:(((Icc L₁ L₂).card+H:ℕ):ℝ) *
        ((H:ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H-1), ((H-r:ℕ):ℝ)*T r)/(H:ℝ)^2 =
        (((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ) *
          (((H:ℝ) * ∑ n ∈ Icc L₁ L₂, ‖f n‖ ^ 2 +
            2 * ∑ r ∈ Icc 1 (H-1), ((H-r:ℕ):ℝ)*T r)/(H:ℝ)) := by
      field_simp [hHpos.ne']
    rw [hrew, hdiv_eq] at hstep2
    simpa only [T] using hstep2
  · have hemp:Icc L₁ L₂ = ∅ := zQT hle
    simp [hemp]

private lemma zZby
    {X:ℝ} (hX:0 < X) {N₀ N₁ M L₁ L₂ shift r n:ℕ}
    (hM:2 ≤ M) (hL₁:1 ≤ L₁) (hr:1 ≤ r) (hn1:L₁ ≤ n) (hn2:n+r ≤ L₂)
    (b:ℕ → ℝ) :
    let P:ℕ → ℕ → Prop := fun m t => N₀ < m*t ∧ m*t ≤ N₁ ∧ t+shift ≤ m
    let c:ℕ → ℕ → ℂ := fun m t =>
      if P m t then (b t:ℂ)*e (X/((m:ℝ)*(t:ℝ))) else 0
    let Km := 15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ) +
      32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ)
    ‖∑ m ∈ Ioc M (2*M), c m n*starRingEnd ℂ (c m (n+r))‖ ≤
      |b n| * |b (n+r)| * (Km*Real.sqrt (r:ℝ)) := by
  intro P c Km
  have hMpos:(0:ℝ) < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hL₁pos:(0:ℝ) < (L₁:ℝ) := by exact_mod_cast (show 0 < L₁ by omega)
  have hL₂pos:(0:ℝ) < (L₂:ℝ) := by exact_mod_cast (show 0 < L₂ by omega)
  have hn_pos:(0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnr_pos:(0:ℝ) < ((n+r:ℕ):ℝ) := by exact_mod_cast (show 0 < n+r by omega)
  have hr_pos:(0:ℝ) < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hB3_le:((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1)*(((2*M:ℕ):ℝ)+2) ≤
      16*(M:ℝ)^3 := by
    have hM2:(2:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
    push_cast
    nlinarith [sq_nonneg ((M:ℝ)-2)]
  let α:ℝ := X*(r:ℝ)/((n:ℝ)*((n+r:ℕ):ℝ))
  have hα_pos:0 < α := by positivity
  let m_lo := max (max (M+1) (N₀/n+1)) (n+r+shift)
  let m_hi := min (2*M) (N₁/(n+r))
  have hflt_eq:(Ioc M (2*M)).filter (fun m => P m n ∧ P m (n+r)) = Icc m_lo m_hi := by
    ext m
    simp only [zMe, mem_Ioc, zMg, P, m_lo, m_hi, max_le_iff, le_min_iff]
    have hn0:0 < n := by omega
    have hnr0:0 < n+r := by omega
    have hdiv1:N₀/n+1 ≤ m ↔ N₀ < m*n := by
      rw [show N₀/n+1 ≤ m ↔ N₀/n < m by omega, zQo hn0, mul_comm]
    have hdiv2:m ≤ N₁/(n+r) ↔ m*(n+r) ≤ N₁ := zQm hnr0
    constructor
    · intro ⟨⟨hM1, hM2⟩, ⟨h1, _, _⟩, ⟨_, h5, h6⟩⟩
      exact ⟨⟨⟨by omega, hdiv1.mpr h1⟩, h6⟩, hM2, hdiv2.mpr h5⟩
    · intro ⟨⟨⟨hM1, h1⟩, h6⟩, hM2, h5⟩
      have h1' := hdiv1.mp h1
      have h5' := hdiv2.mp h5
      have hmn_le:m*n ≤ m*(n+r) := zQt m (by omega)
      exact ⟨⟨by omega, hM2⟩, ⟨h1', le_trans hmn_le h5', by omega⟩,
        ⟨lt_of_lt_of_le h1' hmn_le, h5', h6⟩⟩
  have hterm_eq : ∑ m ∈ Ioc M (2*M), c m n*starRingEnd ℂ (c m (n+r)) =
      ((b n*b (n+r):ℝ):ℂ) * ∑ m ∈ Icc m_lo m_hi, e (α/(m:ℝ)) := by
    have hpt : ∀ m ∈ Ioc M (2*M),
        c m n*starRingEnd ℂ (c m (n+r)) =
          if P m n ∧ P m (n+r) then
            ((b n*b (n+r):ℝ):ℂ)*e (α/(m:ℝ))
          else 0 := by
      intro m hm
      have hmpos:(0:ℝ) < (m:ℝ) := by
        rw [mem_Ioc] at hm; exact_mod_cast (show 0 < m by omega)
      dsimp only [c]
      by_cases h1:P m n
      · by_cases h2:P m (n+r)
        · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, map_mul, Complex.conj_ofReal]
          have hphase:X/((m:ℝ)*(n:ℝ))-X/((m:ℝ)*((n+r:ℕ):ℝ)) =
              α/(m:ℝ) := by
            dsimp only [α]
            push_cast
            field_simp [hmpos.ne', hn_pos.ne', hnr_pos.ne']
            ring
          calc (b n:ℂ)*e (X/((m:ℝ)*(n:ℝ))) *
                  ((b (n+r):ℂ)*starRingEnd ℂ (e (X/((m:ℝ)*((n+r:ℕ):ℝ)))))
              = ((b n*b (n+r):ℝ):ℂ) *
                  (e (X/((m:ℝ)*(n:ℝ))) *
                    starRingEnd ℂ (e (X/((m:ℝ)*((n+r:ℕ):ℝ))))) := by
                push_cast; ring
            _ = ((b n*b (n+r):ℝ):ℂ)*e (α/(m:ℝ)) := by
                rw [← e_sub, hphase]
        · simp [h1, h2]
      · simp [h1]
    rw [zQa rfl hpt, ← zQab, hflt_eq, zQn]
  rw [hterm_eq, norm_mul, zQF, zQJ, abs_mul]
  apply zMa _ (by positivity)
  have hvdc := zZv hα_pos (A := M) (B := 2*M) (a := m_lo) (b := m_hi)
    (by omega) (le_trans (le_trans (by omega) (le_max_left (M+1) _)) (le_max_left _ _))
    (min_le_left _ _)
  have hα_hi:α ≤ X*(r:ℝ)/(L₁:ℝ)^2 := by
    dsimp only [α]
    have hden:(L₁:ℝ)^2 ≤ (n:ℝ)*((n+r:ℕ):ℝ) := by
      have h1:(L₁:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
      have h2:(L₁:ℝ) ≤ ((n+r:ℕ):ℝ) := by exact_mod_cast (show L₁ ≤ n+r by omega)
      nlinarith
    exact zMc (by positivity) (by positivity) hden
  have hα_lo:X*(r:ℝ)/(L₂:ℝ)^2 ≤ α := by
    dsimp only [α]
    have hden:(n:ℝ)*((n+r:ℕ):ℝ) ≤ (L₂:ℝ)^2 := by
      have h1:(n:ℝ) ≤ (L₂:ℝ) := by exact_mod_cast (show n ≤ L₂ by omega)
      have h2:((n+r:ℕ):ℝ) ≤ (L₂:ℝ) := by exact_mod_cast hn2
      nlinarith
    exact zMc (by positivity) (by positivity) hden
  have ht1:5*Real.sqrt (α*((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
      (((2*M:ℕ):ℝ)+2)/2)/(M:ℝ)^2 ≤
      15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ)*Real.sqrt (r:ℝ) := by
    have hrad:α*((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
        (((2*M:ℕ):ℝ)+2)/2 ≤
        9*(X/(M:ℝ))*(r:ℝ)*((M:ℝ)^2/(L₁:ℝ))^2 := by
      have h1:α*(((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1)*(((2*M:ℕ):ℝ)+2)) ≤
          (X*(r:ℝ)/(L₁:ℝ)^2)*(16*(M:ℝ)^3) :=
        mul_le_mul hα_hi hB3_le (by positivity) (by positivity)
      have h2:(X*(r:ℝ)/(L₁:ℝ)^2)*(16*(M:ℝ)^3)/2 =
          8*(X/(M:ℝ))*(r:ℝ)*((M:ℝ)^2/(L₁:ℝ))^2 := by
        field_simp [hMpos.ne', hL₁pos.ne']; ring
      have h3:0 ≤ (X/(M:ℝ))*(r:ℝ)*((M:ℝ)^2/(L₁:ℝ))^2 := by positivity
      linarith
    have hsq:Real.sqrt (α*((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
        (((2*M:ℕ):ℝ)+2)/2) ≤
        3*Real.sqrt (X/(M:ℝ))*Real.sqrt (r:ℝ)*((M:ℝ)^2/(L₁:ℝ)) := by
      calc Real.sqrt _
          ≤ Real.sqrt (9*(X/(M:ℝ))*(r:ℝ)*((M:ℝ)^2/(L₁:ℝ))^2) :=
            zQp hrad
        _ = Real.sqrt 9*Real.sqrt (X/(M:ℝ))*Real.sqrt (r:ℝ) *
              Real.sqrt (((M:ℝ)^2/(L₁:ℝ))^2) := by
            rw [zQZ (by positivity), zQZ (by positivity),
              zQZ (by positivity)]
        _ = 3*Real.sqrt (X/(M:ℝ))*Real.sqrt (r:ℝ)*((M:ℝ)^2/(L₁:ℝ)) := by
            rw [show Real.sqrt (9:ℝ) = 3 by norm_num, zQax (by positivity)]
    calc 5*Real.sqrt _/(M:ℝ)^2
        ≤ 5*(3*Real.sqrt (X/(M:ℝ))*Real.sqrt (r:ℝ) *
            ((M:ℝ)^2/(L₁:ℝ)))/(M:ℝ)^2 :=
          zMd (by linarith) (by positivity)
      _ = 15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ)*Real.sqrt (r:ℝ) := by
          field_simp [hMpos.ne', hL₁pos.ne']; ring
  have ht2:11*Real.sqrt (((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
      (((2*M:ℕ):ℝ)+2)/(2*α)) ≤
      32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ)*Real.sqrt (r:ℝ) := by
    have h1r:(1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
    have hrad:((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
        (((2*M:ℕ):ℝ)+2)/(2*α) ≤
        8*((M:ℝ)*(L₂:ℝ))^2*((M:ℝ)/X)*(r:ℝ) := by
      have h1:((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
          (((2*M:ℕ):ℝ)+2)/(2*α) ≤
          (16*(M:ℝ)^3)/(2*(X*(r:ℝ)/(L₂:ℝ)^2)) :=
        div_le_div₀ (by positivity) hB3_le (by positivity) (by linarith)
      have h2:(16*(M:ℝ)^3)/(2*(X*(r:ℝ)/(L₂:ℝ)^2)) =
          8*((M:ℝ)*(L₂:ℝ))^2*((M:ℝ)/X)/(r:ℝ) := by
        field_simp [hX.ne', hr_pos.ne', hL₂pos.ne']; ring
      have h3:8*((M:ℝ)*(L₂:ℝ))^2*((M:ℝ)/X)/(r:ℝ) ≤
          8*((M:ℝ)*(L₂:ℝ))^2*((M:ℝ)/X)*(r:ℝ) := by
        rw [div_le_iff₀ hr_pos]
        have hnn:0 ≤ 8*((M:ℝ)*(L₂:ℝ))^2*((M:ℝ)/X) := by positivity
        have h1r2:1 ≤ (r:ℝ)*(r:ℝ) := by nlinarith
        nlinarith
      linarith
    have hsq:Real.sqrt (((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
        (((2*M:ℕ):ℝ)+2)/(2*α)) ≤
        Real.sqrt 8*((M:ℝ)*(L₂:ℝ))*Real.sqrt ((M:ℝ)/X)*Real.sqrt (r:ℝ) := by
      calc Real.sqrt _
          ≤ Real.sqrt (8*((M:ℝ)*(L₂:ℝ))^2*((M:ℝ)/X)*(r:ℝ)) :=
            zQp hrad
        _ = Real.sqrt 8*Real.sqrt (((M:ℝ)*(L₂:ℝ))^2) *
              Real.sqrt ((M:ℝ)/X)*Real.sqrt (r:ℝ) := by
            rw [zQZ (by positivity), zQZ (by positivity),
              zQZ (by positivity)]
        _ = Real.sqrt 8*((M:ℝ)*(L₂:ℝ))*Real.sqrt ((M:ℝ)/X)*Real.sqrt (r:ℝ) := by
            rw [zQax (by positivity)]
    have h11s8:11*Real.sqrt 8 ≤ 32 := by
      have h8:Real.sqrt 8 ≤ 32/11 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    calc 11*Real.sqrt _
        ≤ (11*Real.sqrt 8)*(((M:ℝ)*(L₂:ℝ))*Real.sqrt ((M:ℝ)/X)*Real.sqrt (r:ℝ)) := by
          nlinarith
      _ ≤ 32*(((M:ℝ)*(L₂:ℝ))*Real.sqrt ((M:ℝ)/X)*Real.sqrt (r:ℝ)) :=
          zMb h11s8 (by positivity)
      _ = 32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ)*Real.sqrt (r:ℝ) := by ring
  calc ‖∑ m ∈ Icc m_lo m_hi, e (α/(m:ℝ))‖
      ≤ 5*Real.sqrt (α*((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
          (((2*M:ℕ):ℝ)+2)/2)/(M:ℝ)^2 +
        11*Real.sqrt (((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
          (((2*M:ℕ):ℝ)+2)/(2*α)) := hvdc
    _ ≤ 15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ)*Real.sqrt (r:ℝ) +
        32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ)*Real.sqrt (r:ℝ) := by linarith
    _ = Km*Real.sqrt (r:ℝ) := by dsimp only [Km]; ring

private lemma zZz
    {X:ℝ} (hX:0 < X) {N₀ N₁ M L₁ L₂ shift H:ℕ}
    (hM:2 ≤ M) (hL₁:1 ≤ L₁) (hH:1 ≤ H)
    (a b:ℕ → ℝ) :
    ‖∑ m ∈ Ioc M (2*M), (a m:ℂ) *
      ∑ n ∈ Icc L₁ L₂,
        if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
          (b n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
        else 0‖ ^ 2 ≤
      (∑ m ∈ Ioc M (2*M), (a m)^2)*(∑ n ∈ Icc L₁ L₂, (b n)^2) *
        ((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
        ((M:ℝ)+2*(15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ) +
          32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ)) *
          (H:ℝ)*Real.sqrt (H:ℝ)) := by
  set A₂:ℝ := ∑ m ∈ Ioc M (2*M), (a m)^2
  set B₂:ℝ := ∑ n ∈ Icc L₁ L₂, (b n)^2
  set Km:ℝ := 15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ) +
    32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ)
  have hA2_nn:0 ≤ A₂ := zQv fun _ _ => sq_nonneg _
  have hB2_nn:0 ≤ B₂ := zQv fun _ _ => sq_nonneg _
  have hKm_nn:0 ≤ Km := by dsimp [Km]; positivity
  have hHpos:(0:ℝ) < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  let P:ℕ → ℕ → Prop := fun m n => N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m
  let c:ℕ → ℕ → ℂ := fun m n =>
    if P m n then (b n:ℂ)*e (X/((m:ℝ)*(n:ℝ))) else 0
  let inner:ℕ → ℂ := fun m => ∑ n ∈ Icc L₁ L₂, c m n
  have hCS_m : ‖∑ m ∈ Ioc M (2*M), (a m:ℂ)*inner m‖ ^ 2 ≤
      A₂ * ∑ m ∈ Ioc M (2*M), ‖inner m‖ ^ 2 := by
    have htri : ‖∑ m ∈ Ioc M (2*M), (a m:ℂ)*inner m‖ ≤
        ∑ m ∈ Ioc M (2*M), |a m| * ‖inner m‖ := by
      calc ‖∑ m ∈ Ioc M (2*M), (a m:ℂ)*inner m‖
          ≤ ∑ m ∈ Ioc M (2*M), ‖(a m:ℂ)*inner m‖ := norm_sum_le _ _
        _ = ∑ m ∈ Ioc M (2*M), |a m| * ‖inner m‖ := by
          refine zQa rfl fun m _ => by rw [norm_mul, zQF, zQJ]
    have hsq := zQaj (Ioc M (2*M)) (fun m => |a m|) (fun m => ‖inner m‖)
    have hA2_eq : ∑ m ∈ Ioc M (2*M), |a m| ^ 2 = A₂ :=
      zQa rfl fun m _ => sq_abs _
    rw [hA2_eq] at hsq
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hstep1 : ∑ m ∈ Ioc M (2*M), ‖inner m‖ ^ 2 ≤
      ((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
        ((∑ m ∈ Ioc M (2*M), ∑ n ∈ Icc L₁ L₂, ‖c m n‖ ^ 2) +
          2 * ∑ r ∈ Icc 1 (H-1), (1-(r:ℝ)/(H:ℝ)) *
            ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
              (∑ m ∈ Ioc M (2*M), c m n*starRingEnd ℂ (c m (n+r))).re) := by
    calc ∑ m ∈ Ioc M (2*M), ‖inner m‖ ^ 2
        ≤ ∑ m ∈ Ioc M (2*M),
            ((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
              (∑ n ∈ Icc L₁ L₂, ‖c m n‖ ^ 2 +
                2 * ∑ r ∈ Icc 1 (H-1), (1-(r:ℝ)/(H:ℝ)) *
                  (∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
                    c m n*starRingEnd ℂ (c m (n+r))).re) :=
          zQj fun m _ => zZbY hH (c m)
      _ = ((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
            ((∑ m ∈ Ioc M (2*M), ∑ n ∈ Icc L₁ L₂, ‖c m n‖ ^ 2) +
              2 * ∑ r ∈ Icc 1 (H-1), (1-(r:ℝ)/(H:ℝ)) *
                ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
                  (∑ m ∈ Ioc M (2*M), c m n*starRingEnd ℂ (c m (n+r))).re) := by
          rw [← zQn, zQq, ← zQn]
          congr 1; congr 1; congr 1
          rw [zQak]
          refine zQa rfl fun r _ => ?_
          rw [← zQn]
          congr 1
          simp_rw [zQaI]
          rw [zQak]
  have hdiag_le : ∑ m ∈ Ioc M (2*M), ∑ n ∈ Icc L₁ L₂, ‖c m n‖ ^ 2 ≤ (M:ℝ)*B₂ := by
    have hpt : ∀ m ∈ Ioc M (2*M), ∑ n ∈ Icc L₁ L₂, ‖c m n‖ ^ 2 ≤ B₂ := by
      intro m _
      refine zQj fun n _ => ?_
      dsimp only [c]
      split_ifs
      · rw [norm_mul, zQF, zQJ, e_norm, mul_one, sq_abs]
      · simp; exact sq_nonneg _
    calc ∑ m ∈ Ioc M (2*M), ∑ n ∈ Icc L₁ L₂, ‖c m n‖ ^ 2
        ≤ ∑ _m ∈ Ioc M (2*M), B₂ := zQj hpt
      _ = ((Ioc M (2*M)).card:ℝ)*B₂ := by rw [zQD, nsmul_eq_mul]
      _ = (M:ℝ)*B₂ := by rw [Nat.card_Ioc, show 2*M-M = M by omega]
  have hoff_le : ∑ r ∈ Icc 1 (H-1), (1-(r:ℝ)/(H:ℝ)) *
        ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
          (∑ m ∈ Ioc M (2*M), c m n*starRingEnd ℂ (c m (n+r))).re ≤
      B₂*Km*(H:ℝ)*Real.sqrt (H:ℝ) := by
    have hper_r : ∀ r ∈ Icc 1 (H-1),
        (1-(r:ℝ)/(H:ℝ)) *
          ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
            (∑ m ∈ Ioc M (2*M), c m n*starRingEnd ℂ (c m (n+r))).re ≤
        B₂*Km*Real.sqrt (H:ℝ) := by
      intro r hr
      rw [zMg] at hr
      have h1mr_nn:0 ≤ 1-(r:ℝ)/(H:ℝ) := by
        have hrH:(r:ℝ) ≤ (H:ℝ) := by exact_mod_cast (show r ≤ H by omega)
        have:(r:ℝ)/(H:ℝ) ≤ 1 := (div_le_one hHpos).mpr hrH
        linarith
      have h1mr_le:1-(r:ℝ)/(H:ℝ) ≤ 1 := by
        have:0 ≤ (r:ℝ)/(H:ℝ) := by positivity
        linarith
      have hsum_n : ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
            (∑ m ∈ Ioc M (2*M), c m n*starRingEnd ℂ (c m (n+r))).re ≤
          B₂*(Km*Real.sqrt (r:ℝ)) := by
        have h1 : ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
              (∑ m ∈ Ioc M (2*M), c m n*starRingEnd ℂ (c m (n+r))).re ≤
            ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
              (|b n| * |b (n+r)|)*(Km*Real.sqrt (r:ℝ)) := by
          refine zQj fun n hn => ?_
          rw [zMe, zMg] at hn
          exact (Complex.re_le_norm _).trans
            (zZby hX hM hL₁ hr.1 hn.1.1 hn.2 b)
        have hcs_b : ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂), |b n| * |b (n+r)| ≤ B₂ := by
          have hsq := zQaj
            ((Icc L₁ L₂).filter (fun n => n+r ≤ L₂)) (fun n => |b n|) (fun n => |b (n+r)|)
          have hleft : ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂), |b n| ^ 2 ≤ B₂ := by
            simp_rw [sq_abs]
            exact zQl (zQy _ _)
              (fun _ _ _ => sq_nonneg _)
          have hright : ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂), |b (n+r)| ^ 2 ≤ B₂ := by
            simp_rw [sq_abs]
            have hbij : ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂), (b (n+r))^2 =
                ∑ n ∈ (Icc L₁ L₂).filter (fun n => L₁+r ≤ n), (b n)^2 := by
              refine zQG (fun n _ => n+r) ?_ ?_ ?_ ?_
              · intro n hn; simp only [zMe, zMg] at hn ⊢; omega
              · intro n₁ _ n₂ _ heq; omega
              · intro m hm
                simp only [zMe, zMg] at hm
                refine ⟨m-r, ?_, by omega⟩
                simp only [zMe, zMg]; omega
              · intro _ _; rfl
            rw [hbij]
            exact zQl (zQy _ _)
              (fun _ _ _ => sq_nonneg _)
          have hnn_sum:0 ≤ ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂), |b n| * |b (n+r)| :=
            zQv fun _ _ => by positivity
          nlinarith [mul_le_mul hleft hright (zQv fun _ _ => sq_nonneg _) hB2_nn]
        rw [← zQaa] at h1
        exact h1.trans (zMb hcs_b (zMj hKm_nn (zQB _)))
      have hsqr:Real.sqrt (r:ℝ) ≤ Real.sqrt (H:ℝ) :=
        zQp (by exact_mod_cast (show r ≤ H by omega))
      calc (1-(r:ℝ)/(H:ℝ))*_
          ≤ (1-(r:ℝ)/(H:ℝ))*(B₂*(Km*Real.sqrt (r:ℝ))) :=
            zMa hsum_n h1mr_nn
        _ ≤ 1*(B₂*(Km*Real.sqrt (r:ℝ))) :=
            zMb h1mr_le
              (zMj hB2_nn (zMj hKm_nn (zQB _)))
        _ ≤ B₂*Km*Real.sqrt (H:ℝ) := by
            rw [one_mul, ← mul_assoc]
            exact zMa hsqr (zMj hB2_nn hKm_nn)
    calc ∑ r ∈ Icc 1 (H-1), _
        ≤ ∑ _r ∈ Icc 1 (H-1), (B₂*Km*Real.sqrt (H:ℝ)) := zQj hper_r
      _ = ((Icc 1 (H-1)).card:ℝ)*(B₂*Km*Real.sqrt (H:ℝ)) := by
          rw [zQD, nsmul_eq_mul]
      _ ≤ (H:ℝ)*(B₂*Km*Real.sqrt (H:ℝ)) := by
          have hc:((Icc 1 (H-1)).card:ℝ) ≤ (H:ℝ) := by
            rw [zQS]
            exact_mod_cast (show H-1+1-1 ≤ H by omega)
          exact zMb hc
            (zMj (zMj hB2_nn hKm_nn) (zQB _))
      _ = B₂*Km*(H:ℝ)*Real.sqrt (H:ℝ) := by ring
  have hfac_nn:0 ≤ (((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ) := by positivity
  have hsum_inner : ∑ m ∈ Ioc M (2*M), ‖inner m‖ ^ 2 ≤
      B₂*((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
        ((M:ℝ)+2*Km*(H:ℝ)*Real.sqrt (H:ℝ)) := by
    calc ∑ m ∈ Ioc M (2*M), ‖inner m‖ ^ 2
        ≤ ((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
            ((M:ℝ)*B₂+2*(B₂*Km*(H:ℝ)*Real.sqrt (H:ℝ))) :=
          hstep1.trans (zMa (by linarith) hfac_nn)
      _ = B₂*((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
            ((M:ℝ)+2*Km*(H:ℝ)*Real.sqrt (H:ℝ)) := by ring
  calc ‖∑ m ∈ Ioc M (2*M), (a m:ℂ)*inner m‖ ^ 2
      ≤ A₂ * ∑ m ∈ Ioc M (2*M), ‖inner m‖ ^ 2 := hCS_m
    _ ≤ A₂*(B₂*((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
          ((M:ℝ)+2*Km*(H:ℝ)*Real.sqrt (H:ℝ))) :=
        zMa hsum_inner hA2_nn
    _ = A₂*B₂*((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
          ((M:ℝ)+2*Km*(H:ℝ)*Real.sqrt (H:ℝ)) := by ring

private lemma zZaW (n:ℕ) (hn:32 ≤ n) :
    503*(48*n+83) ≤ 2^n := by
  obtain ⟨k, rfl⟩ := zQO hn
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hprev := ih (by omega)
    rw [show 32+(k+1) = (32+k)+1 by omega, pow_succ]
    omega

private lemma zZdk (b:ℕ) (hb:1617 ≤ b) :
    503*b ≤ 2^((24*((b/4-1)/3)-b)/48) := by
  set n := (24*((b/4-1)/3)-b)/48
  have hn32:32 ≤ n := by dsimp [n]; omega
  have hble:b ≤ 48*n+83 := by dsimp [n]; omega
  exact le_trans (zQt 503 hble) (zZaW n hn32)

private lemma zZt {k:ℕ} (hk:2^1617 ≤ k):0 < k :=
  lt_of_lt_of_le (Nat.pow_pos (by decide)) hk

private lemma zZdF {r k:ℕ} (hk:2^r ≤ k):r ≤ Nat.log 2 k :=
  Nat.le_log_of_pow_le Nat.one_lt_two hk

private lemma zZal {k:ℕ} (hk:2^1617 ≤ k):1617 ≤ Nat.log 2 k :=
  zZdF hk

private lemma zZE (N₀ N₁ M₁ M₂:ℕ) (hM₁:1 ≤ M₁) (F:ℕ → ℕ → ℂ) :
    ∑ d ∈ Ioc N₀ N₁, ∑ m ∈ d.divisors with M₁ ≤ m ∧ m ≤ M₂, F m (d/m) =
      ∑ m ∈ Icc M₁ M₂, ∑ n ∈ Icc (N₀/m+1) (N₁/m), F m n := by
  have hL : ∑ d ∈ Ioc N₀ N₁, ∑ m ∈ d.divisors with M₁ ≤ m ∧ m ≤ M₂, F m (d/m) =
      ∑ x ∈ (Ioc N₀ N₁).sigma (fun d => d.divisors.filter (fun m => M₁ ≤ m ∧ m ≤ M₂)),
        F x.2 (x.1/x.2) :=
    Finset.sum_sigma' (Ioc N₀ N₁) (fun d => d.divisors.filter (fun m => M₁ ≤ m ∧ m ≤ M₂))
      (fun d m => F m (d/m))
  have hR : ∑ m ∈ Icc M₁ M₂, ∑ n ∈ Icc (N₀/m+1) (N₁/m), F m n =
      ∑ y ∈ (Icc M₁ M₂).sigma (fun m => Icc (N₀/m+1) (N₁/m)), F y.1 y.2 :=
    Finset.sum_sigma' (Icc M₁ M₂) (fun m => Icc (N₀/m+1) (N₁/m)) F
  rw [hL, hR]
  refine zQG (fun x _ => ⟨x.2, x.1/x.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨d, m⟩ hx
    simp only [mem_sigma, mem_Ioc, zMe, zQh, zMg] at hx ⊢
    obtain ⟨⟨hN0, hN1⟩, ⟨hmd, hd0⟩, hm1, hm2⟩ := hx
    have hm0:0 < m := by omega
    have hmul:m*(d/m) = d := zQc hmd
    have hlo:N₀/m+1 ≤ d/m := by
      have:N₀/m < d/m := (zQo hm0).mpr (by rw [mul_comm, hmul]; exact hN0)
      omega
    have hhi:d/m ≤ N₁/m := (zQm hm0).mpr (by rw [mul_comm, hmul]; exact hN1)
    exact ⟨⟨hm1, hm2⟩, hlo, hhi⟩
  · intro ⟨d₁, m₁⟩ hx₁ ⟨d₂, m₂⟩ hx₂ heq
    simp only [mem_sigma, zMe, zQh] at hx₁ hx₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨hm_eq, hdiv_eq⟩ := heq
    subst hm_eq
    have hd1:m₁*(d₁/m₁) = d₁ := zQc hx₁.2.1.1
    have hd2:m₁*(d₂/m₁) = d₂ := zQc hx₂.2.1.1
    have hd_eq:d₁ = d₂ := by rw [← hd1, ← hd2, hdiv_eq]
    subst hd_eq
    rfl
  · intro ⟨m, n⟩ hy
    simp only [mem_sigma, zMg] at hy
    obtain ⟨⟨hm1, hm2⟩, hn1, hn2⟩ := hy
    have hm0:0 < m := by omega
    have hlo:N₀ < m*n := by
      have:N₀/m < n := by omega
      rw [mul_comm]; exact (zQo hm0).mp this
    have hhi:m*n ≤ N₁ := by
      rw [mul_comm]; exact (zQm hm0).mp hn2
    have hdiv:m*n/m = n := zQN n hm0
    refine ⟨⟨m*n, m⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_Ioc, zMe, zQh]
      exact ⟨⟨hlo, hhi⟩, ⟨dvd_mul_right m n, by omega⟩, hm1, hm2⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      exact hdiv
  · intro ⟨d, m⟩ _; rfl

private lemma zZbA (X:ℝ) {U V N₀ N₁:ℕ} (hU:U ≤ N₀) :
    ∑ d ∈ Ioc N₀ N₁, (Λ d:ℂ)*e (X/(d:ℝ)) =
      (∑ m ∈ Icc 1 V, ((μ m:ℝ):ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m),
          ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ)))) -
      (∑ m ∈ Icc 1 (U*V), (zZC U V m:ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m), e (X/((m:ℝ)*(n:ℝ)))) +
      (∑ m ∈ Ioc U N₁, (Λ m:ℂ) *
        ∑ n ∈ Ioc V N₁,
          if N₀ < m*n ∧ m*n ≤ N₁ then
            (zZn V n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0) := by
  have hpt : ∀ d ∈ Ioc N₀ N₁, (Λ d:ℂ)*e (X/(d:ℝ)) =
      (∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ V,
        ((μ m:ℝ):ℂ)*((Real.log ((d/m:ℕ):ℝ):ℝ):ℂ) *
          e (X/((m:ℝ)*((d/m:ℕ):ℝ)))) -
      (∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ U*V,
        (zZC U V m:ℂ)*e (X/((m:ℝ)*((d/m:ℕ):ℝ)))) +
      (∑ m ∈ d.divisors with U+1 ≤ m ∧ m ≤ N₁,
        (Λ m:ℂ)*(zZn V (d/m):ℂ)*e (X/((m:ℝ)*((d/m:ℕ):ℝ)))) := by
    intro d hd
    rw [mem_Ioc] at hd
    have hvid := zZcM U V d (by omega)
    have hcast:(Λ d:ℂ) =
        ((∑ m ∈ d.divisors with m ≤ V, (μ m:ℝ)*Real.log ((d/m:ℕ):ℝ):ℝ):ℂ) -
        ((∑ m ∈ d.divisors with m ≤ U*V, zZC U V m:ℝ):ℂ) +
        ((∑ m ∈ d.divisors with U < m, Λ m*zZn V (d/m):ℝ):ℂ) := by
      rw [hvid]; push_cast; ring
    rw [hcast, add_mul, sub_mul]
    have hmul_eq : ∀ m ∈ d.divisors, ((m:ℝ)*((d/m:ℕ):ℝ)) = (d:ℝ) := by
      intro m hm
      have h1:m*(d/m) = d := zQc (zQh.mp hm).1
      exact_mod_cast h1
    have h1:((∑ m ∈ d.divisors with m ≤ V, (μ m:ℝ)*Real.log ((d/m:ℕ):ℝ):ℝ):ℂ) *
          e (X/(d:ℝ)) =
        ∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ V,
          ((μ m:ℝ):ℂ)*((Real.log ((d/m:ℕ):ℝ):ℝ):ℂ) *
            e (X/((m:ℝ)*((d/m:ℕ):ℝ))) := by
      have hflt:(d.divisors.filter (· ≤ V)) = d.divisors.filter (fun m => 1 ≤ m ∧ m ≤ V) := by
        ext m; simp only [zMe, zQh]
        constructor
        · intro ⟨⟨hmd, hd0⟩, hmV⟩
          exact ⟨⟨hmd, hd0⟩, zQf hmd (zQd hd0), hmV⟩
        · intro ⟨h, _, hmV⟩; exact ⟨h, hmV⟩
      rw [hflt, zQaO, zQaa]
      refine zQa rfl fun m hm => ?_
      rw [hmul_eq m (zMe.mp hm).1]; push_cast; ring
    have h2:((∑ m ∈ d.divisors with m ≤ U*V, zZC U V m:ℝ):ℂ)*e (X/(d:ℝ)) =
        ∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ U*V,
          (zZC U V m:ℂ)*e (X/((m:ℝ)*((d/m:ℕ):ℝ))) := by
      have hflt:(d.divisors.filter (· ≤ U*V)) = d.divisors.filter (fun m => 1 ≤ m ∧ m ≤ U*V) := by
        ext m; simp only [zMe, zQh]
        constructor
        · intro ⟨⟨hmd, hd0⟩, hmV⟩
          exact ⟨⟨hmd, hd0⟩, zQf hmd (zQd hd0), hmV⟩
        · intro ⟨h, _, hmV⟩; exact ⟨h, hmV⟩
      rw [hflt, zQaO, zQaa]
      refine zQa rfl fun m hm => ?_
      rw [hmul_eq m (zMe.mp hm).1]
    have h3:((∑ m ∈ d.divisors with U < m, Λ m*zZn V (d/m):ℝ):ℂ)*e (X/(d:ℝ)) =
        ∑ m ∈ d.divisors with U+1 ≤ m ∧ m ≤ N₁,
          (Λ m:ℂ)*(zZn V (d/m):ℂ)*e (X/((m:ℝ)*((d/m:ℕ):ℝ))) := by
      have hflt:(d.divisors.filter (U < ·)) = d.divisors.filter (fun m => U+1 ≤ m ∧ m ≤ N₁) := by
        ext m; simp only [zMe, zQh]
        constructor
        · intro ⟨⟨hmd, hd0⟩, hmU⟩
          have hle:m ≤ d := zQu (zQd hd0) hmd
          exact ⟨⟨hmd, hd0⟩, by omega, by omega⟩
        · intro ⟨h, hmU, _⟩; exact ⟨h, by omega⟩
      rw [hflt, zQaO, zQaa]
      refine zQa rfl fun m hm => ?_
      rw [hmul_eq m (zMe.mp hm).1]; push_cast; ring
    rw [h1, h2, h3]
  rw [zQa rfl hpt, zQq, Finset.sum_sub_distrib]
  have hs1 : ∑ d ∈ Ioc N₀ N₁, ∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ V,
        ((μ m:ℝ):ℂ)*((Real.log ((d/m:ℕ):ℝ):ℝ):ℂ) *
          e (X/((m:ℝ)*((d/m:ℕ):ℝ))) =
      ∑ m ∈ Icc 1 V, ((μ m:ℝ):ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m),
          ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ))) := by
    rw [zZE N₀ N₁ 1 V le_rfl
      (fun m n => ((μ m:ℝ):ℂ)*((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ))))]
    refine zQa rfl fun m _ => ?_
    rw [zQn]
    refine zQa rfl fun n _ => by ring
  have hs2 : ∑ d ∈ Ioc N₀ N₁, ∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ U*V,
        (zZC U V m:ℂ)*e (X/((m:ℝ)*((d/m:ℕ):ℝ))) =
      ∑ m ∈ Icc 1 (U*V), (zZC U V m:ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m), e (X/((m:ℝ)*(n:ℝ))) := by
    rw [zZE N₀ N₁ 1 (U*V) le_rfl
      (fun m n => (zZC U V m:ℂ)*e (X/((m:ℝ)*(n:ℝ))))]
    refine zQa rfl fun m _ => by rw [zQn]
  have hs3 : ∑ d ∈ Ioc N₀ N₁, ∑ m ∈ d.divisors with U+1 ≤ m ∧ m ≤ N₁,
        (Λ m:ℂ)*(zZn V (d/m):ℂ)*e (X/((m:ℝ)*((d/m:ℕ):ℝ))) =
      ∑ m ∈ Ioc U N₁, (Λ m:ℂ) *
        ∑ n ∈ Ioc V N₁,
          if N₀ < m*n ∧ m*n ≤ N₁ then
            (zZn V n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0 := by
    rw [zZE N₀ N₁ (U+1) N₁ (by omega)
      (fun m n => (Λ m:ℂ)*(zZn V n:ℂ)*e (X/((m:ℝ)*(n:ℝ))))]
    have hI:Icc (U+1) N₁ = Ioc U N₁ := by
      ext m; simp only [zMg, mem_Ioc]; omega
    rw [hI]
    refine zQa rfl fun m hm => ?_
    rw [mem_Ioc] at hm
    have hm0:0 < m := by omega
    have hmul_sum : ∑ n ∈ Icc (N₀/m+1) (N₁/m),
          (Λ m:ℂ)*(zZn V n:ℂ)*e (X/((m:ℝ)*(n:ℝ))) =
        (Λ m:ℂ) * ∑ n ∈ Icc (N₀/m+1) (N₁/m),
          (zZn V n:ℂ)*e (X/((m:ℝ)*(n:ℝ))) := by
      rw [zQn]; refine zQa rfl fun n _ => by ring
    rw [hmul_sum]
    congr 1
    rw [← zQab]
    have hflt_sub:(Ioc V N₁).filter (fun n => N₀ < m*n ∧ m*n ≤ N₁) ⊆
        Icc (N₀/m+1) (N₁/m) := by
      intro n hn
      simp only [zMe, mem_Ioc, zMg] at hn ⊢
      have h1:N₀/m < n := (zQo hm0).mpr (by rw [mul_comm]; exact hn.2.1)
      have h2:n ≤ N₁/m := (zQm hm0).mpr (by rw [mul_comm]; exact hn.2.2)
      omega
    symm
    refine zQao hflt_sub fun n hn hnot => ?_
    simp only [zMg] at hn
    have hlo:N₀ < m*n := by
      rw [mul_comm]; exact (zQo hm0).mp (by omega)
    have hhi:m*n ≤ N₁ := by
      rw [mul_comm]; exact (zQm hm0).mp hn.2
    have hn_le_N1:n ≤ N₁ := le_trans (zQU n hm0) hhi
    have hn_le_V:n ≤ V := by
      by_contra hgt
      push Not at hgt
      apply hnot
      simp only [zMe, mem_Ioc]
      exact ⟨⟨hgt, hn_le_N1⟩, hlo, hhi⟩
    rw [zZaa hn_le_V]
    simp
  rw [hs1, hs2, hs3]

private lemma zZdx {k:ℕ} (hk0:k ≠ 0) :
    Real.sqrt ((2:ℝ)^Nat.log 2 k)/2 ≤ (k.sqrt:ℝ) := by
  set b := Nat.log 2 k
  have h2b:2^b ≤ k := zQr 2 hk0
  have hsqN:2^(b/2) ≤ k.sqrt := by
    apply zQR.mpr
    calc (2^(b/2))^2 = 2^(2*(b/2)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2^b := zQb (by norm_num) (by omega)
      _ ≤ k := h2b
  have hsqR:((2:ℝ)^(b/2)) ≤ (k.sqrt:ℝ) := by exact_mod_cast hsqN
  have hpow:(2:ℝ)^b ≤ (2*(2:ℝ)^(b/2))^2 := by
    have h1:(2*(2:ℝ)^(b/2))^2 = (2:ℝ)^(2*(b/2)+2) := by
      rw [mul_pow, ← pow_mul, show (2:ℝ)^2 = (2:ℝ)^2 by rfl]
      rw [← pow_add]; ring_nf
    rw [h1]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hrt:Real.sqrt ((2:ℝ)^b) ≤ 2*(2:ℝ)^(b/2) :=
    zQaX.mpr ⟨by positivity, hpow⟩
  linarith

private lemma zZbe {k:ℕ} :
    ((2*k).sqrt:ℝ) ≤ 2*Real.sqrt ((2:ℝ)^Nat.log 2 k) := by
  set b := Nat.log 2 k
  have hk_lt:k < 2^(b+1) := zQM (by norm_num) k
  have hN1_sq:((2*k).sqrt:ℝ)^2 ≤ (2*Real.sqrt ((2:ℝ)^b))^2 := by
    have h1:(2*k).sqrt^2 ≤ 2*k := Nat.sqrt_le' (2*k)
    have h2:((2*k).sqrt:ℝ)^2 ≤ 2*(k:ℝ) := by exact_mod_cast h1
    have h3:(k:ℝ) ≤ 2*(2:ℝ)^b := by
      have:k ≤ 2^(b+1) := hk_lt.le
      have hR:(k:ℝ) ≤ (2:ℝ)^(b+1) := by exact_mod_cast this
      rw [pow_succ'] at hR
      exact hR
    have h4:(2*Real.sqrt ((2:ℝ)^b))^2 = 4*(2:ℝ)^b := by
      rw [mul_pow, zQw (by positivity)]; ring
    linarith
  nlinarith [zQB ((2:ℝ)^b)]

private lemma zZbM {k:ℕ} (hk:2^1617 ≤ k) :
    Real.log (((2*k).sqrt:ℕ):ℝ)+1 ≤ (Nat.log 2 k:ℝ) := by
  set b := Nat.log 2 k
  have hb:1617 ≤ b := zZal hk
  have hkpos:0 < k := zZt hk
  have hN1_pos:(0:ℝ) < ((2*k).sqrt:ℝ) := by
    have:1 ≤ (2*k).sqrt := zQR.mpr (by omega)
    exact_mod_cast this
  have hN1_le:((2*k).sqrt:ℝ) ≤ (2:ℝ)^(b/2+2) := by
    have h1 := zZbe (k := k)
    have h2:Real.sqrt ((2:ℝ)^b) ≤ (2:ℝ)^(b/2+1) := by
      apply zQaX.mpr
      refine ⟨by positivity, ?_⟩
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc ((2*k).sqrt:ℝ)
        ≤ 2*Real.sqrt ((2:ℝ)^b) := h1
      _ ≤ 2*(2:ℝ)^(b/2+1) := by linarith
      _ = (2:ℝ)^(b/2+2) := by rw [← pow_succ']
  have hlog:Real.log (((2*k).sqrt:ℕ):ℝ) ≤ ((b/2+2:ℕ):ℝ)*Real.log 2 := by
    calc Real.log (((2*k).sqrt:ℕ):ℝ)
        ≤ Real.log ((2:ℝ)^(b/2+2)) := zQz hN1_pos hN1_le
      _ = ((b/2+2:ℕ):ℝ)*Real.log 2 := zQP 2 (b/2+2)
  have hlog2:Real.log 2 ≤ 1 := by linarith [zQW]
  have hnat:((b/2+2:ℕ):ℝ)+1 ≤ (b:ℝ) := by
    exact_mod_cast (show b/2+2+1 ≤ b by omega)
  nlinarith [zQX]

private lemma zZba {k h m B' : ℕ}
    (hk:2^1617 ≤ k) (hh1:1 ≤ h) (hh2:h ≤ 2)
    (hm1:1 ≤ m) (hm2:m ≤ 2^(2*(Nat.log 2 k/10)))
    (hB' : B' ≤ (2*k).sqrt/m) :
    ‖∑ n ∈ Icc (k.sqrt/m+1) B', e (((h:ℝ)*(k:ℝ))/((m:ℝ)*(n:ℝ)))‖ ≤
      255*Real.sqrt (Real.sqrt ((2:ℝ)^Nat.log 2 k)) := by
  set b := Nat.log 2 k
  set q := b/10
  set N₀ := k.sqrt
  set N₁ := (2*k).sqrt
  set X:ℝ := (h:ℝ)*(k:ℝ)
  set S2:ℝ := Real.sqrt ((2:ℝ)^b)
  set R:ℝ := Real.sqrt S2
  have hb:1617 ≤ b := zZal hk
  have hk0:k ≠ 0 := (zZt hk).ne'
  clear hk
  have h2b_le:(2:ℝ)^b ≤ (k:ℝ) := by exact_mod_cast zQr 2 hk0
  have hk_le:(k:ℝ) ≤ 2*(2:ℝ)^b := by
    have:k ≤ 2^(b+1) := (zQM (by norm_num) k).le
    have hR:(k:ℝ) ≤ (2:ℝ)^(b+1) := by exact_mod_cast this
    rw [pow_succ'] at hR; exact hR
  have hX_lo:(2:ℝ)^b ≤ X := by
    dsimp only [X]
    have hh:(1:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh1
    nlinarith
  have hX_hi:X ≤ 4*(2:ℝ)^b := by
    dsimp only [X]
    have hh:(h:ℝ) ≤ 2 := by exact_mod_cast hh2
    nlinarith
  have hmpos:(0:ℝ) < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hS2_pos:0 < S2 := zQar.mpr (by positivity)
  have hS2_sq:S2^2 = (2:ℝ)^b := zQw (by positivity)
  have hR_sq:R^2 = S2 := zQw hS2_pos.le
  have hrew : ∑ n ∈ Icc (N₀/m+1) B', e (X/((m:ℝ)*(n:ℝ))) =
      ∑ n ∈ Icc (N₀/m+1) B', e ((X/(m:ℝ))/(n:ℝ)) := by
    refine zQa rfl fun n _ => by rw [div_div]
  rw [hrew]
  have hα_pos:0 < X/(m:ℝ) := by positivity
  set A := N₀/m+1
  set B := N₁/m
  have hvdc := zZv hα_pos (A := A) (B := B) (a := A) (b := B')
    (zQaG _) le_rfl hB'
  have hA_lo:S2/(2*(m:ℝ)) ≤ (A:ℝ) := by
    have hlt:N₀ < A*m := by
      dsimp only [A]
      have := Nat.lt_div_mul_add (a := N₀) (b := m) (by omega)
      linarith
    have hltR:(N₀:ℝ) ≤ (A:ℝ)*(m:ℝ) := by exact_mod_cast hlt.le
    have hN0 := zZdx hk0
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hB_hi:(B:ℝ) ≤ 2*S2/(m:ℝ) := by
    have h1:(B:ℝ) ≤ (N₁:ℝ)/(m:ℝ) := zQaF
    have h2:(N₁:ℝ) ≤ 2*S2 := zZbe (k := k)
    exact h1.trans (zMd h2 hmpos.le)
  have hB_ge1:(1:ℝ) ≤ (B:ℝ) := by
    have hN1_ge:2^(b/2) ≤ N₁ := by
      apply zQR.mpr
      calc (2^(b/2))^2 = 2^(2*(b/2)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2^b := zQb (by norm_num) (by omega)
        _ ≤ k := zQr 2 hk0
        _ ≤ 2*k := zQU k (by norm_num)
    have hm_le_N1:m ≤ N₁ :=
      hm2.trans ((zQb (by norm_num) (by omega:2*q ≤ b/2)).trans hN1_ge)
    have h1:1 ≤ B := zQan hm_le_N1 (by omega)
    exact_mod_cast h1
  have hB3_le:(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2) ≤ 48*S2^3/(m:ℝ)^3 := by
    have hB2:(B:ℝ) ≤ (B:ℝ)^2 := by nlinarith
    have h1:(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2) ≤ 6*(B:ℝ)^3 := by nlinarith
    have h2:(B:ℝ)^3 ≤ (2*S2/(m:ℝ))^3 :=
      pow_le_pow_left₀ (by positivity) hB_hi 3
    have h3:6*(2*S2/(m:ℝ))^3 = 48*S2^3/(m:ℝ)^3 := by ring
    linarith
  have ht1:5*Real.sqrt ((X/(m:ℝ))*(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/2)/(A:ℝ)^2 ≤
      200*R := by
    have hrad:(X/(m:ℝ))*(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/2 ≤
        (10*S2^2*R/(m:ℝ)^2)^2 := by
      have h1:(X/(m:ℝ))*((B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)) ≤
          (4*S2^2/(m:ℝ))*(48*S2^3/(m:ℝ)^3) := by
        apply mul_le_mul
        · exact zMd (by linarith [hS2_sq]) hmpos.le
        · exact hB3_le
        · positivity
        · positivity
      have hrew2:(X/(m:ℝ))*(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2) =
          (X/(m:ℝ))*((B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)) := by ring
      have h2:(4*S2^2/(m:ℝ))*(48*S2^3/(m:ℝ)^3)/2 =
          96*S2^5/(m:ℝ)^4 := by ring
      have h3:(10*S2^2*R/(m:ℝ)^2)^2 = 100*S2^5/(m:ℝ)^4 := by
        have:R^2 = S2 := hR_sq
        calc (10*S2^2*R/(m:ℝ)^2)^2
            = 100*S2^4*R^2/(m:ℝ)^4 := by ring
          _ = 100*S2^4*S2/(m:ℝ)^4 := by rw [this]
          _ = 100*S2^5/(m:ℝ)^4 := by ring
      have h1' : (X/(m:ℝ))*((B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2))/2 ≤
          (4*S2^2/(m:ℝ))*(48*S2^3/(m:ℝ)^3)/2 :=
        zMd h1 (by norm_num)
      have hnn:0 ≤ S2^5/(m:ℝ)^4 := by positivity
      have h96:96*S2^5/(m:ℝ)^4 = 96*(S2^5/(m:ℝ)^4) := by ring
      have h100:100*S2^5/(m:ℝ)^4 = 100*(S2^5/(m:ℝ)^4) := by ring
      rw [hrew2]
      linarith
    have hsq:Real.sqrt ((X/(m:ℝ))*(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/2) ≤
        10*S2^2*R/(m:ℝ)^2 := by
      calc Real.sqrt _
          ≤ Real.sqrt ((10*S2^2*R/(m:ℝ)^2)^2) := zQp hrad
        _ = 10*S2^2*R/(m:ℝ)^2 := zQax (by positivity)
    have hA2:(S2/(2*(m:ℝ)))^2 ≤ (A:ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) hA_lo 2
    calc 5*Real.sqrt _/(A:ℝ)^2
        ≤ 5*(10*S2^2*R/(m:ℝ)^2)/(S2/(2*(m:ℝ)))^2 :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hA2
      _ = 200*R := by field_simp [hS2_pos.ne', hmpos.ne']; ring
  have ht2:11*Real.sqrt ((B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/(2*(X/(m:ℝ)))) ≤
      55*R := by
    have hm1R:(1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm1
    have hrad:(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/(2*(X/(m:ℝ))) ≤ (5*R)^2 := by
      have h1:(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/(2*(X/(m:ℝ))) ≤
          (48*S2^3/(m:ℝ)^3)/(2*(S2^2/(m:ℝ))) := by
        apply div_le_div₀ (by positivity) hB3_le (by positivity)
        have:S2^2/(m:ℝ) ≤ X/(m:ℝ) :=
          zMd (by linarith [hS2_sq]) hmpos.le
        linarith
      have h2:(48*S2^3/(m:ℝ)^3)/(2*(S2^2/(m:ℝ))) = 24*S2/(m:ℝ)^2 := by
        field_simp [hS2_pos.ne', hmpos.ne']; ring
      have h3:24*S2/(m:ℝ)^2 ≤ 24*S2 := by
        rw [div_le_iff₀ (by positivity)]
        have hm2R:(1:ℝ) ≤ (m:ℝ)^2 := by nlinarith
        nlinarith
      have h4:(5*R)^2 = 25*S2 := by rw [mul_pow, hR_sq]; ring
      linarith
    have hsq:Real.sqrt ((B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/(2*(X/(m:ℝ)))) ≤ 5*R := by
      calc Real.sqrt _
          ≤ Real.sqrt ((5*R)^2) := zQp hrad
        _ = 5*R := zQax (by positivity)
    linarith
  linarith

private lemma zZct {k h:ℕ} (hk:2^1617 ≤ k) (hh1:1 ≤ h) (hh2:h ≤ 2) :
    let b := Nat.log 2 k
    let q := b/10
    let N₀ := k.sqrt
    let N₁ := (2*k).sqrt
    let X:ℝ := (h:ℝ)*(k:ℝ)
    ‖∑ m ∈ Icc 1 (2^q), ((μ m:ℝ):ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m),
          ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ)))‖ +
    ‖∑ m ∈ Icc 1 (2^q*2^q), (zZC (2^q) (2^q) m:ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m), e (X/((m:ℝ)*(n:ℝ)))‖ ≤
      765*(b:ℝ)*((2:ℝ)^(2*q))*Real.sqrt (Real.sqrt ((2:ℝ)^b)) := by
  intro b q N₀ N₁ X
  set R:ℝ := Real.sqrt (Real.sqrt ((2:ℝ)^b))
  have hb:1617 ≤ b := zZal hk
  have hk0:k ≠ 0 := (zZt hk).ne'
  have hlogN1:Real.log (N₁:ℝ) ≤ (b:ℝ) := by linarith [zZbM hk]
  have h2q_eq:2^q*2^q = 2^(2*q) := by rw [← pow_add, two_mul]
  have hS1 : ‖∑ m ∈ Icc 1 (2^q), ((μ m:ℝ):ℂ) *
      ∑ n ∈ Icc (N₀/m+1) (N₁/m),
        ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ)))‖ ≤
      510*(b:ℝ)*((2:ℝ)^q)*R := by
    calc ‖∑ m ∈ Icc 1 (2^q), _‖
        ≤ ∑ m ∈ Icc 1 (2^q), ‖((μ m:ℝ):ℂ) *
            ∑ n ∈ Icc (N₀/m+1) (N₁/m),
              ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Icc 1 (2^q), (510*(b:ℝ)*R) := by
          refine zQj fun m hm => ?_
          rw [zMg] at hm
          rw [norm_mul, zQF, zQJ]
          have hmu : |(μ m:ℝ)| ≤ 1 := zZA m
          have hm_le2:m ≤ 2^(2*q) :=
            hm.2.trans (zQb (by norm_num) (by omega))
          have habel := zZdC (a := N₀/m+1) (b := N₁/m) (zQaG _)
            (fun n => e (X/((m:ℝ)*(n:ℝ)))) (B := 255*R) (by positivity)
            (fun B' hB' => zZba hk hh1 hh2 hm.1 hm_le2 (zMg.mp hB').2)
          have hlog_div:Real.log ((N₁/m:ℕ):ℝ) ≤ (b:ℝ) := by
            rcases zQaK (N₁/m) with h0 | hpos
            · rw [h0]; simp
            · exact (zQz (by exact_mod_cast hpos)
                (by exact_mod_cast zQA N₁ m)).trans hlogN1
          have hinner : ‖∑ n ∈ Icc (N₀/m+1) (N₁/m),
              ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ)))‖ ≤
              510*(b:ℝ)*R := by
            calc _ ≤ 2*Real.log ((N₁/m:ℕ):ℝ)*(255*R) := habel
              _ ≤ 2*(b:ℝ)*(255*R) := by gcongr
              _ = 510*(b:ℝ)*R := by ring
          calc |(μ m:ℝ)| * ‖∑ n ∈ Icc (N₀/m+1) (N₁/m), _‖
              ≤ 1*(510*(b:ℝ)*R) := mul_le_mul hmu hinner (norm_nonneg _) (by norm_num)
            _ = 510*(b:ℝ)*R := one_mul _
      _ = ((Icc 1 (2^q)).card:ℝ)*(510*(b:ℝ)*R) := by rw [zQD, nsmul_eq_mul]
      _ = 510*(b:ℝ)*((2:ℝ)^q)*R := by
          rw [zQS, zQaM]; push_cast; ring
  have hS2 : ‖∑ m ∈ Icc 1 (2^q*2^q), (zZC (2^q) (2^q) m:ℂ) *
      ∑ n ∈ Icc (N₀/m+1) (N₁/m), e (X/((m:ℝ)*(n:ℝ)))‖ ≤
      255*(b:ℝ)*((2:ℝ)^(2*q))*R := by
    rw [h2q_eq]
    calc ‖∑ m ∈ Icc 1 (2^(2*q)), _‖
        ≤ ∑ m ∈ Icc 1 (2^(2*q)), ‖(zZC (2^q) (2^q) m:ℂ) *
            ∑ n ∈ Icc (N₀/m+1) (N₁/m), e (X/((m:ℝ)*(n:ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Icc 1 (2^(2*q)), (255*(b:ℝ)*R) := by
          refine zQj fun m hm => ?_
          rw [zMg] at hm
          rw [norm_mul, zQF, zQJ]
          have hc_le : |zZC (2^q) (2^q) m| ≤ (b:ℝ) := by
            have h1 := zZcY (2^q) (2^q) m
            have hm_le_N1:m ≤ N₁ := by
              have hN1_ge:2^(b/2) ≤ N₁ := by
                apply zQR.mpr
                calc (2^(b/2))^2 = 2^(2*(b/2)) := by rw [← pow_mul, mul_comm]
                  _ ≤ 2^b := zQb (by norm_num) (by omega)
                  _ ≤ k := zQr 2 hk0
                  _ ≤ 2*k := zQU k (by norm_num)
              exact hm.2.trans ((zQb (by norm_num) (by omega)).trans hN1_ge)
            have h2:Real.log (m:ℝ) ≤ Real.log (N₁:ℝ) :=
              zQz (by exact_mod_cast hm.1) (by exact_mod_cast hm_le_N1)
            linarith
          have hinner := zZba hk hh1 hh2 hm.1 hm.2 le_rfl
          calc |zZC (2^q) (2^q) m| * ‖∑ n ∈ Icc (N₀/m+1) (N₁/m), _‖
              ≤ (b:ℝ)*(255*R) := mul_le_mul hc_le hinner (norm_nonneg _) (by positivity)
            _ = 255*(b:ℝ)*R := by ring
      _ = ((Icc 1 (2^(2*q))).card:ℝ)*(255*(b:ℝ)*R) := by
          rw [zQD, nsmul_eq_mul]
      _ = 255*(b:ℝ)*((2:ℝ)^(2*q))*R := by
          rw [zQS, zQaM]; push_cast; ring
  have hpow_le:((2:ℝ)^q) ≤ ((2:ℝ)^(2*q)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h1' : 510*(b:ℝ)*((2:ℝ)^q)*R ≤ 510*(b:ℝ)*((2:ℝ)^(2*q))*R := by
    gcongr
  linarith

private lemma zZk {x y:ℝ} (hy:0 ≤ y) (h:x^2 ≤ y^2):x ≤ y := by
  nlinarith

private lemma zZaK
    {k h j shift:ℕ} (hk:2^1617 ≤ k) (hh1:1 ≤ h) (hh2:h ≤ 2)
    (hj1:Nat.log 2 k/4-1 ≤ j) (hj2:j ≤ Nat.log 2 k/2-Nat.log 2 k/10+2)
    (a b_w:ℕ → ℝ)
    (hAB:(∑ m ∈ Ioc (2^j) (2*2^j), (a m)^2) *
        (∑ n ∈ Icc (k.sqrt/(2*2^j)+1) ((2*k).sqrt/2^j), (b_w n)^2) ≤
        4*Real.sqrt ((2:ℝ)^Nat.log 2 k)*(Nat.log 2 k:ℝ)^5) :
    let b := Nat.log 2 k
    let N₀ := k.sqrt
    let N₁ := (2*k).sqrt
    let M := 2^j
    let X:ℝ := (h:ℝ)*(k:ℝ)
    ‖∑ m ∈ Ioc M (2*M), (a m:ℂ) *
      ∑ n ∈ Icc (N₀/(2*M)+1) (N₁/M),
        if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
          (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
        else 0‖ ≤
      100*(b:ℝ)^2*Real.sqrt (b:ℝ) *
        Real.sqrt ((2:ℝ)^(b-((b/4-1)/3))) := by
  intro b N₀ N₁ M X
  set L₁ := N₀/(2*M)+1
  set L₂ := N₁/M
  set e_min := (b/4-1)/3
  have hb:1617 ≤ b := zZal hk
  have hk0:k ≠ 0 := (zZt hk).ne'
  clear hk
  by_cases hL:L₁ ≤ L₂
  · set S2:ℝ := Real.sqrt ((2:ℝ)^b)
    have hS2_pos:0 < S2 := zQar.mpr (by positivity)
    have hS2_sq:S2^2 = (2:ℝ)^b := zQw (by positivity)
    have hM2:2 ≤ M := by
      dsimp only [M]
      exact le_trans (by norm_num:2 ≤ 2^1) (zQb (by norm_num) (by omega))
    have hMpos:(0:ℝ) < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hL₁_pos:1 ≤ L₁ := zQaG _
    have hL₁_lo:S2/(4*(M:ℝ)) ≤ (L₁:ℝ) := by
      have hlt:N₀ < L₁*(2*M) := by
        dsimp only [L₁]
        have := Nat.lt_div_mul_add (a := N₀) (b := 2*M) (by omega)
        linarith
      have hltR:(N₀:ℝ) ≤ (L₁:ℝ)*(2*(M:ℝ)) := by exact_mod_cast hlt.le
      have hN0 := zZdx hk0
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hL₂_hi:(L₂:ℝ) ≤ 2*S2/(M:ℝ) := by
      have h1:(L₂:ℝ) ≤ (N₁:ℝ)/(M:ℝ) := zQaF
      have h2:(N₁:ℝ) ≤ 2*S2 := zZbe (k := k)
      exact h1.trans (zMd h2 hMpos.le)
    have hX_lo:(2:ℝ)^b ≤ X := by
      dsimp only [X]
      have h1:(2:ℝ)^b ≤ (k:ℝ) := by exact_mod_cast zQr 2 hk0
      have h2:(1:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh1
      nlinarith
    have hX_hi:X ≤ 4*(2:ℝ)^b := by
      dsimp only [X]
      have hk_lt:(k:ℝ) ≤ 2*(2:ℝ)^b := by
        have:k ≤ 2^(b+1) := (zQM (by norm_num) k).le
        have hR:(k:ℝ) ≤ (2:ℝ)^(b+1) := by exact_mod_cast this
        rw [pow_succ'] at hR; exact hR
      have h2:(h:ℝ) ≤ 2 := by exact_mod_cast hh2
      nlinarith
    have hX_pos:0 < X := lt_of_lt_of_le (by positivity) hX_lo
    set Km:ℝ := 15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ) +
      32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ)
    have hKm_nn:0 ≤ Km := by dsimp [Km]; positivity
    have hKm_le:Km ≤ 184*Real.sqrt (M:ℝ) := by
      have h1:15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ) ≤ 120*Real.sqrt (M:ℝ) := by
        have hsq:Real.sqrt (X/(M:ℝ)) ≤ 2*S2/Real.sqrt (M:ℝ) := by
          calc Real.sqrt (X/(M:ℝ))
              ≤ Real.sqrt (4*(2:ℝ)^b/(M:ℝ)) :=
                zQp (zMd hX_hi hMpos.le)
            _ = Real.sqrt (4*(2:ℝ)^b)/Real.sqrt (M:ℝ) := zQaR (by positivity) _
            _ = 2*S2/Real.sqrt (M:ℝ) := by
                rw [zQZ (by norm_num), show Real.sqrt (4:ℝ) = 2 by norm_num]
        calc 15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ)
            ≤ 15*(2*S2/Real.sqrt (M:ℝ))/(S2/(4*(M:ℝ))) :=
              div_le_div₀ (by positivity) (by linarith) (by positivity) hL₁_lo
          _ = 120*((M:ℝ)/Real.sqrt (M:ℝ)) := by field_simp [hS2_pos.ne', hMpos.ne']; ring
          _ = 120*Real.sqrt (M:ℝ) := by rw [Real.div_sqrt]
      have h2:32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ) ≤ 64*Real.sqrt (M:ℝ) := by
        have hsq:Real.sqrt ((M:ℝ)/X) ≤ Real.sqrt (M:ℝ)/S2 := by
          calc Real.sqrt ((M:ℝ)/X)
              ≤ Real.sqrt ((M:ℝ)/(2:ℝ)^b) :=
                zQp (zMc hMpos.le (by positivity) hX_lo)
            _ = Real.sqrt (M:ℝ)/S2 := zQaR hMpos.le _
        calc 32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ)
            ≤ 32*(M:ℝ)*(Real.sqrt (M:ℝ)/S2)*(2*S2/(M:ℝ)) := by gcongr
          _ = 64*Real.sqrt (M:ℝ) := by field_simp [hS2_pos.ne', hMpos.ne']; ring
      linarith
    have hcard_le:((Icc L₁ L₂).card:ℝ) ≤ (L₂:ℝ) := by
      rw [zQS]
      exact_mod_cast (show L₂+1-L₁ ≤ L₂ by omega)
    have hAB_nn:0 ≤ (∑ m ∈ Ioc M (2*M), (a m)^2)*(∑ n ∈ Icc L₁ L₂, (b_w n)^2) :=
      zMj (zQv fun _ _ => sq_nonneg _)
        (zQv fun _ _ => sq_nonneg _)
    have hsq_goal : ‖∑ m ∈ Ioc M (2*M), (a m:ℂ) *
        ∑ n ∈ Icc L₁ L₂,
          if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
            (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0‖ ^ 2 ≤
        (100*(b:ℝ)^2*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min)))^2 := by
      have hRHS_eq:(100*(b:ℝ)^2*Real.sqrt (b:ℝ) *
          Real.sqrt ((2:ℝ)^(b-e_min)))^2 =
          10000*(b:ℝ)^5*(2:ℝ)^(b-e_min) := by
        rw [mul_pow, mul_pow, mul_pow, zQw (by positivity), zQw (by positivity)]
        ring
      rw [hRHS_eq]
      by_cases hj_lo:j ≤ 3*b/8
      · set eH := j/3
        set H := 2^eH
        have hH1:1 ≤ H := zQav _ _ (by norm_num)
        have hHpos:(0:ℝ) < (H:ℝ) := by exact_mod_cast hH1
        have hbil := zZz hX_pos (N₀ := N₀) (N₁ := N₁)
          (M := M) (L₁ := L₁) (L₂ := L₂) (shift := shift) (H := H) hM2 hL₁_pos hH1 a b_w
        have hH_le_M:(H:ℝ)*Real.sqrt (H:ℝ) ≤ Real.sqrt (M:ℝ) := by
          have hpow:(H:ℝ)^3 ≤ (M:ℝ) := by
            dsimp only [H, M, eH]
            have:(2^(j/3))^3 ≤ 2^j := by
              rw [← pow_mul]
              exact zQb (by norm_num) (by omega)
            exact_mod_cast this
          apply zZk (zQB _)
          rw [mul_pow, zQw hHpos.le, zQw hMpos.le]
          linarith [show (H:ℝ)^2*(H:ℝ) = (H:ℝ)^3 by ring]
        have hinside:(M:ℝ)+2*Km*(H:ℝ)*Real.sqrt (H:ℝ) ≤ 369*(M:ℝ) := by
          have h1:Km*((H:ℝ)*Real.sqrt (H:ℝ)) ≤ (184*Real.sqrt (M:ℝ))*Real.sqrt (M:ℝ) :=
            mul_le_mul hKm_le hH_le_M (by positivity) (by positivity)
          rw [mul_assoc, Real.mul_self_sqrt hMpos.le] at h1
          linarith
        have hMH_le:(M:ℝ)*(H:ℝ) ≤ S2 := by
          have hpow:(M*H)^2 ≤ 2^b := by
            dsimp only [M, H, eH]
            rw [← pow_add, ← pow_mul]
            exact zQb (by norm_num) (by omega)
          have hpowR:((M:ℝ)*(H:ℝ))^2 ≤ (2:ℝ)^b := by exact_mod_cast hpow
          exact Real.le_sqrt_of_sq_le hpowR
        have hfac:((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) ≤ 3*S2/((M:ℝ)*(H:ℝ)) := by
          push_cast
          have hH_le:(H:ℝ) ≤ S2/(M:ℝ) := (le_div_iff₀ hMpos).mpr (by linarith)
          have h3eq:2*S2/(M:ℝ)+S2/(M:ℝ) = 3*S2/(M:ℝ) := by ring
          have hnum:((Icc L₁ L₂).card:ℝ)+(H:ℝ) ≤ 3*S2/(M:ℝ) := by linarith
          calc (((Icc L₁ L₂).card:ℝ)+(H:ℝ))/(H:ℝ)
              ≤ (3*S2/(M:ℝ))/(H:ℝ) := zMd hnum hHpos.le
            _ = 3*S2/((M:ℝ)*(H:ℝ)) := by rw [div_div]
        have he_ge:e_min ≤ eH := by dsimp only [e_min, eH]; omega
        have hpow_div:(2:ℝ)^b/(H:ℝ) ≤ (2:ℝ)^(b-e_min) := by
          rw [div_le_iff₀ hHpos]
          have hnat:2^b ≤ 2^(b-e_min)*H := by
            dsimp only [H]
            rw [← pow_add]
            exact zQb (by norm_num) (by omega)
          exact_mod_cast hnat
        calc ‖∑ m ∈ Ioc M (2*M), _‖ ^ 2
            ≤ (∑ m ∈ Ioc M (2*M), (a m)^2)*(∑ n ∈ Icc L₁ L₂, (b_w n)^2) *
                ((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
                ((M:ℝ)+2*Km*(H:ℝ)*Real.sqrt (H:ℝ)) := hbil
          _ ≤ (4*S2*(b:ℝ)^5)*(3*S2/((M:ℝ)*(H:ℝ)))*(369*(M:ℝ)) := by
              have hnn2:0 ≤ ((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) := by positivity
              have hnn3:0 ≤ (M:ℝ)+2*Km*(H:ℝ)*Real.sqrt (H:ℝ) := by positivity
              exact mul_le_mul (mul_le_mul hAB hfac hnn2 (by positivity)) hinside hnn3 (by positivity)
          _ = 4428*(b:ℝ)^5*(S2^2/(H:ℝ)) := by field_simp [hMpos.ne', hHpos.ne']; ring
          _ = 4428*(b:ℝ)^5*((2:ℝ)^b/(H:ℝ)) := by rw [hS2_sq]
          _ ≤ 4428*(b:ℝ)^5*(2:ℝ)^(b-e_min) :=
              zMa hpow_div (by positivity)
          _ ≤ 10000*(b:ℝ)^5*(2:ℝ)^(b-e_min) := by
              have hnn:0 ≤ (b:ℝ)^5*(2:ℝ)^(b-e_min) := by positivity
              linarith
      · push Not at hj_lo
        have hL₂_1:1 ≤ L₂ := by omega
        have hL₂_pos:(0:ℝ) < (L₂:ℝ) := by exact_mod_cast hL₂_1
        have hbil := zZz hX_pos (N₀ := N₀) (N₁ := N₁)
          (M := M) (L₁ := L₁) (L₂ := L₂) (shift := shift) (H := L₂) hM2 hL₁_pos hL₂_1 a b_w
        have hfac:((((Icc L₁ L₂).card+L₂:ℕ):ℝ)/(L₂:ℝ)) ≤ 2 := by
          push_cast
          rw [div_le_iff₀ hL₂_pos]
          linarith
        have hL2_pow:Real.sqrt (M:ℝ)*(L₂:ℝ)*Real.sqrt (L₂:ℝ) ≤ 3*(M:ℝ) := by
          have h1:Real.sqrt (M:ℝ)*(L₂:ℝ)*Real.sqrt (L₂:ℝ) ≤
              Real.sqrt (M:ℝ)*(2*S2/(M:ℝ))*Real.sqrt (2*S2/(M:ℝ)) := by gcongr
          have h2:(Real.sqrt (M:ℝ)*(2*S2/(M:ℝ))*Real.sqrt (2*S2/(M:ℝ)))^2 =
              8*(2:ℝ)^b*S2/(M:ℝ)^2 := by
            rw [mul_pow, mul_pow, zQw hMpos.le, zQw (by positivity)]
            field_simp [hMpos.ne']
            nlinarith [hS2_sq]
          have h3:8*(2:ℝ)^b*S2/(M:ℝ)^2 ≤ (3*(M:ℝ))^2 := by
            rw [div_le_iff₀ (by positivity)]
            apply zZk (by positivity)
            have hpow:(2:ℝ)^(3*b) ≤ (M:ℝ)^8 := by
              dsimp only [M]
              have:2^(3*b) ≤ (2^j)^8 := by
                rw [← pow_mul]
                exact zQb (by norm_num) (by omega)
              exact_mod_cast this
            have hL:(8*(2:ℝ)^b*S2)^2 = 64*(2:ℝ)^(3*b) := by
              rw [mul_pow, mul_pow, hS2_sq, ← pow_mul, mul_assoc, ← pow_add,
                show b*2+b = 3*b by omega]
              norm_num
            have hR:((3*(M:ℝ))^2*(M:ℝ)^2)^2 = 81*(M:ℝ)^8 := by ring
            rw [hL, hR]
            have hnn:0 ≤ (2:ℝ)^(3*b) := by positivity
            linarith
          have hsq:Real.sqrt (M:ℝ)*(2*S2/(M:ℝ))*Real.sqrt (2*S2/(M:ℝ)) ≤
              3*(M:ℝ) :=
            zZk (by positivity) (by rw [h2]; exact h3)
          exact h1.trans hsq
        have hinside:(M:ℝ)+2*Km*(L₂:ℝ)*Real.sqrt (L₂:ℝ) ≤ 1105*(M:ℝ) := by
          have h1:Km*((L₂:ℝ)*Real.sqrt (L₂:ℝ)) ≤
              (184*Real.sqrt (M:ℝ))*((L₂:ℝ)*Real.sqrt (L₂:ℝ)) :=
            zMb hKm_le (by positivity)
          linarith [show 184*Real.sqrt (M:ℝ)*((L₂:ℝ)*Real.sqrt (L₂:ℝ)) =
            184*(Real.sqrt (M:ℝ)*(L₂:ℝ)*Real.sqrt (L₂:ℝ)) by ring]
        have hS2M:S2*(M:ℝ) ≤ (2:ℝ)^(b-e_min) := by
          apply zZk (by positivity)
          rw [mul_pow, hS2_sq, ← pow_mul]
          dsimp only [M]
          have hnat:2^b*(2^j)^2 ≤ 2^((b-e_min)*2) := by
            rw [← pow_mul, ← pow_add]
            exact zQb (by norm_num) (by dsimp only [e_min]; omega)
          exact_mod_cast hnat
        calc ‖∑ m ∈ Ioc M (2*M), _‖ ^ 2
            ≤ (∑ m ∈ Ioc M (2*M), (a m)^2)*(∑ n ∈ Icc L₁ L₂, (b_w n)^2) *
                ((((Icc L₁ L₂).card+L₂:ℕ):ℝ)/(L₂:ℝ)) *
                ((M:ℝ)+2*Km*(L₂:ℝ)*Real.sqrt (L₂:ℝ)) := hbil
          _ ≤ (4*S2*(b:ℝ)^5)*2*(1105*(M:ℝ)) := by
              have hnn2:0 ≤ ((((Icc L₁ L₂).card+L₂:ℕ):ℝ)/(L₂:ℝ)) := by positivity
              have hnn3:0 ≤ (M:ℝ)+2*Km*(L₂:ℝ)*Real.sqrt (L₂:ℝ) := by positivity
              exact mul_le_mul (mul_le_mul hAB hfac hnn2 (by positivity)) hinside hnn3 (by positivity)
          _ = 8840*(b:ℝ)^5*(S2*(M:ℝ)) := by ring
          _ ≤ 8840*(b:ℝ)^5*(2:ℝ)^(b-e_min) :=
              zMa hS2M (by positivity)
          _ ≤ 10000*(b:ℝ)^5*(2:ℝ)^(b-e_min) := by
              have hnn:0 ≤ (b:ℝ)^5*(2:ℝ)^(b-e_min) := by positivity
              linarith
    exact zZk (by positivity) hsq_goal
  · have hemp:Icc L₁ L₂ = ∅ := zQT hL
    simp only [hemp, zQag, mul_zero, Finset.sum_const_zero, norm_zero]
    positivity

private lemma zZbb
    {k h shift:ℕ} (hk:2^1617 ≤ k) (hh1:1 ≤ h) (hh2:h ≤ 2)
    (a b_w:ℕ → ℝ)
    (hb_zero : ∀ n ≤ 2^(Nat.log 2 k/10), b_w n = 0)
    (hAB : ∀ j ∈ Icc (Nat.log 2 k/4-1) (Nat.log 2 k/2-Nat.log 2 k/10+2),
      (∑ m ∈ Ioc (2^j) (2*2^j), (a m)^2) *
        (∑ n ∈ Icc (k.sqrt/(2*2^j)+1) ((2*k).sqrt/2^j), (b_w n)^2) ≤
        4*Real.sqrt ((2:ℝ)^Nat.log 2 k)*(Nat.log 2 k:ℝ)^5) :
    let b := Nat.log 2 k
    let q := b/10
    let N₀ := k.sqrt
    let N₁ := (2*k).sqrt
    let X:ℝ := (h:ℝ)*(k:ℝ)
    ‖∑ m ∈ Ioc (2^q) N₁, (a m:ℂ) *
      ∑ n ∈ Ioc (2^q) N₁,
        if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
          (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
        else 0‖ ≤
      100*(b:ℝ)^3*Real.sqrt (b:ℝ) *
        Real.sqrt ((2:ℝ)^(b-((b/4-1)/3))) := by
  intro b q N₀ N₁ X
  set j_min := b/4-1
  set j_max := b/2-q+2
  set e_min := (b/4-1)/3
  have hb:1617 ≤ b := zZal hk
  have hk0:k ≠ 0 := (zZt hk).ne'
  have h2b:2^b ≤ k := zQr 2 hk0
  have h2q_pos:0 < 2^q := Nat.pow_pos (by norm_num)
  have h2jmin_pos:1 ≤ 2^j_min := zQav _ _ (by norm_num)
  have hN0_ge:2^(b/2) ≤ N₀ := by
    apply zQR.mpr
    calc (2^(b/2))^2 = 2^(2*(b/2)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2^b := zQb (by norm_num) (by omega)
      _ ≤ k := h2b
  have hN1_lt:N₁ < 2^(b/2+2) := by
    have hlt:2*k < (2^(b/2+2))^2 := by
      have hklt:k < 2^(b+1) := zQM (by norm_num) k
      have hpow:2^(b+2) ≤ (2^(b/2+2))^2 := by
        rw [← pow_mul]
        exact zQb (by norm_num) (by omega)
      have h2k:2*k < 2^(b+2) := by rw [pow_succ']; omega
      exact lt_of_lt_of_le h2k hpow
    exact Nat.sqrt_lt'.mpr hlt
  let g:ℕ → ℂ := fun m => (a m:ℂ) *
    ∑ n ∈ Ioc (2^q) N₁,
      if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
        (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
      else 0
  have hg_zero : ∀ m, ¬(2^j_min < m ∧ m ≤ 2^(j_max+1)) → g m = 0 := by
    intro m hnot
    dsimp only [g]
    suffices h0:(∑ n ∈ Ioc (2^q) N₁,
        if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
          (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
        else 0) = 0 by rw [h0, mul_zero]
    refine zQaN fun n hn => ?_
    rw [mem_Ioc] at hn
    rw [if_neg]
    intro ⟨hlo, hhi, hnm⟩
    apply hnot
    constructor
    · by_contra hm_le
      push Not at hm_le
      have hmn_le:m*n ≤ m*m := zQt m (by omega)
      have hmm_le:m*m ≤ 2^(2*j_min) := by
        calc m*m ≤ 2^j_min*2^j_min := zQbd hm_le hm_le
          _ = 2^(2*j_min) := by rw [← pow_add, two_mul]
      have h2j:2^(2*j_min) ≤ 2^(b/2) :=
        zQb (by norm_num) (by dsimp only [j_min]; omega)
      omega
    · by_contra hm_gt
      push Not at hm_gt
      have hmn_ge:2^(j_max+1)*2^q ≤ m*n :=
        zQbd hm_gt.le hn.1.le
      have hpow:2^(b/2+2) ≤ 2^(j_max+1)*2^q := by
        rw [← pow_add]
        exact zQb (by norm_num) (by dsimp only [j_max]; omega)
      omega
  have hrew_outer : ∑ m ∈ Ioc (2^q) N₁, g m =
      ∑ m ∈ Ioc (2^j_min) (2^(j_max+1)), g m := by
    have h1 : ∑ m ∈ Ioc (2^q) N₁, g m =
        ∑ m ∈ (Ioc (2^q) N₁) ∪ (Ioc (2^j_min) (2^(j_max+1))), g m := by
      refine zQao Finset.subset_union_left fun m hm hnot => ?_
      rw [mem_union] at hm
      have hm2:m ∈ Ioc (2^j_min) (2^(j_max+1)) := hm.resolve_left hnot
      rw [mem_Ioc] at hm2
      have hq_le:2^q ≤ 2^j_min :=
        zQb (by norm_num) (by dsimp only [q, j_min]; omega)
      have hm_gt_N1:N₁ < m := by
        by_contra hle; push Not at hle
        exact hnot (mem_Ioc.mpr ⟨zMi hq_le hm2.1, hle⟩)
      dsimp only [g]
      suffices h0:(∑ n ∈ Ioc (2^q) N₁,
          if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
            (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0) = 0 by rw [h0, mul_zero]
      refine zQaN fun n hn => ?_
      rw [mem_Ioc] at hn
      rw [if_neg]
      intro ⟨_, hhi, _⟩
      have hn_pos:0 < n := lt_trans h2q_pos hn.1
      have h1:m ≤ m*n := Nat.le_mul_of_pos_right m hn_pos
      omega
    have h2 : ∑ m ∈ Ioc (2^j_min) (2^(j_max+1)), g m =
        ∑ m ∈ (Ioc (2^q) N₁) ∪ (Ioc (2^j_min) (2^(j_max+1))), g m := by
      refine zQao Finset.subset_union_right fun m _ hnot => ?_
      rw [mem_Ioc] at hnot
      exact hg_zero m hnot
    rw [h1, h2]
  have hdyadic : ∑ m ∈ Ioc (2^j_min) (2^(j_max+1)), g m =
      ∑ j ∈ Icc j_min j_max, ∑ m ∈ Ioc (2^j) (2*2^j), g m := by
    have hunion:Ioc (2^j_min) (2^(j_max+1)) =
        (Icc j_min j_max).biUnion (fun j => Ioc (2^j) (2*2^j)) := by
      ext m
      simp only [mem_Ioc, Finset.mem_biUnion, zMg]
      constructor
      · intro ⟨hlo, hhi⟩
        have hm1_pos:m-1 ≠ 0 := by omega
        refine ⟨Nat.log 2 (m-1), ?_, ?_, ?_⟩
        · have hm1:2^j_min ≤ m-1 := by omega
          have h1:j_min ≤ Nat.log 2 (m-1) := Nat.le_log_of_pow_le (by norm_num) hm1
          have hm2:m-1 < 2^(j_max+1) := by omega
          have h2:Nat.log 2 (m-1) < j_max+1 := Nat.log_lt_of_lt_pow hm1_pos hm2
          omega
        · have hle:2^Nat.log 2 (m-1) ≤ m-1 := zQr 2 hm1_pos
          omega
        · have hlt:m-1 < 2^(Nat.log 2 (m-1)+1) :=
            zQM (by norm_num) (m-1)
          rw [pow_succ'] at hlt
          omega
      · rintro ⟨j, ⟨hj1, hj2⟩, h1, h2⟩
        have hlo:2^j_min ≤ 2^j := zQb (by norm_num) hj1
        have hhi:2*2^j ≤ 2^(j_max+1) := by
          rw [← pow_succ']
          exact zQb (by norm_num) (by omega)
        omega
    rw [hunion, Finset.sum_biUnion]
    intro j₁ _ j₂ _ hne
    change Disjoint (Ioc (2^j₁) (2*2^j₁)) (Ioc (2^j₂) (2*2^j₂))
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [mem_Ioc] at hm1 hm2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have:2*2^j₁ ≤ 2^j₂ := by
        rw [← pow_succ']; exact zQb (by norm_num) (by omega)
      omega
    · have:2*2^j₂ ≤ 2^j₁ := by
        rw [← pow_succ']; exact zQb (by norm_num) (by omega)
      omega
  have hinner_eq : ∀ j ∈ Icc j_min j_max, ∀ m ∈ Ioc (2^j) (2*2^j),
      g m = (a m:ℂ) *
        ∑ n ∈ Icc (N₀/(2*2^j)+1) (N₁/2^j),
          if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
            (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0 := by
    intro j _ m hm
    rw [mem_Ioc] at hm
    dsimp only [g]
    congr 1
    let fn:ℕ → ℂ := fun n =>
      if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
        (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
      else 0
    have h1 : ∑ n ∈ Ioc (2^q) N₁, fn n =
        ∑ n ∈ (Ioc (2^q) N₁) ∪ (Icc (N₀/(2*2^j)+1) (N₁/2^j)), fn n := by
      refine zQao Finset.subset_union_left fun n _ hnot => ?_
      dsimp only [fn]
      by_cases hc:N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m
      · rw [if_pos hc]
        have hn_le_N1:n ≤ N₁ := le_trans (zQU n (by omega)) hc.2.1
        have hn_le_V:n ≤ 2^q := by
          by_contra hgt; push Not at hgt
          exact hnot (mem_Ioc.mpr ⟨hgt, hn_le_N1⟩)
        rw [hb_zero n hn_le_V]; simp
      · rw [if_neg hc]
    have h2 : ∑ n ∈ Icc (N₀/(2*2^j)+1) (N₁/2^j), fn n =
        ∑ n ∈ (Ioc (2^q) N₁) ∪ (Icc (N₀/(2*2^j)+1) (N₁/2^j)), fn n := by
      refine zQao Finset.subset_union_right fun n _ hnot => ?_
      dsimp only [fn]
      rw [if_neg]
      intro ⟨hlo, hhi, _⟩
      apply hnot
      rw [zMg]
      have h2j0:0 < 2*2^j := by positivity
      have hj0:0 < 2^j := by positivity
      have hlo' : N₀/(2*2^j) < n := by
        apply (zQo h2j0).mpr
        calc N₀ < m*n := hlo
          _ ≤ (2*2^j)*n := zQC n hm.2
          _ = n*(2*2^j) := mul_comm _ _
      have hhi' : n ≤ N₁/2^j := by
        apply (zQm hj0).mpr
        calc n*2^j = 2^j*n := mul_comm _ _
          _ ≤ m*n := zQC n hm.1.le
          _ ≤ N₁ := hhi
      omega
    rw [h1, h2]
  have hsum_eq : ∑ m ∈ Ioc (2^q) N₁, g m =
      ∑ j ∈ Icc j_min j_max, ∑ m ∈ Ioc (2^j) (2*2^j), (a m:ℂ) *
        ∑ n ∈ Icc (N₀/(2*2^j)+1) (N₁/2^j),
          if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
            (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0 := by
    rw [hrew_outer, hdyadic]
    refine zQa rfl fun j hj => zQa rfl fun m hm => hinner_eq j hj m hm
  change ‖∑ m ∈ Ioc (2^q) N₁, g m‖ ≤ _
  rw [hsum_eq]
  calc ‖∑ j ∈ Icc j_min j_max, _‖
      ≤ ∑ j ∈ Icc j_min j_max, ‖∑ m ∈ Ioc (2^j) (2*2^j), (a m:ℂ) *
          ∑ n ∈ Icc (N₀/(2*2^j)+1) (N₁/2^j),
            if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
              (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
            else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Icc j_min j_max,
          (100*(b:ℝ)^2*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min))) := by
        refine zQj fun j hj => ?_
        have hj' := zMg.mp hj
        exact zZaK hk hh1 hh2 hj'.1 hj'.2 a b_w (hAB j hj)
    _ = ((Icc j_min j_max).card:ℝ) *
          (100*(b:ℝ)^2*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min))) := by
        rw [zQD, nsmul_eq_mul]
    _ ≤ (b:ℝ)*(100*(b:ℝ)^2*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min))) := by
        have hc:((Icc j_min j_max).card:ℝ) ≤ (b:ℝ) := by
          rw [zQS]
          exact_mod_cast (show j_max+1-j_min ≤ b by dsimp only [j_min, j_max, q]; omega)
        exact zMb hc (by positivity)
    _ = 100*(b:ℝ)^3*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min)) := by ring

private lemma zZch {k h:ℕ} (hk:2^1617 ≤ k) (hh1:1 ≤ h) (hh2:h ≤ 2) :
    let b := Nat.log 2 k
    let q := b/10
    let N₀ := k.sqrt
    let N₁ := (2*k).sqrt
    let X:ℝ := (h:ℝ)*(k:ℝ)
    ‖∑ m ∈ Ioc (2^q) N₁, (Λ m:ℂ) *
      ∑ n ∈ Ioc (2^q) N₁,
        if N₀ < m*n ∧ m*n ≤ N₁ then
          (zZn (2^q) n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
        else 0‖ ≤
      200*(b:ℝ)^3*Real.sqrt (b:ℝ) *
        Real.sqrt ((2:ℝ)^(b-((b/4-1)/3))) := by
  intro b q N₀ N₁ X
  set e_min := (b/4-1)/3
  have hb:1617 ≤ b := zZal hk
  have hlogN1:Real.log (N₁:ℝ)+1 ≤ (b:ℝ) := zZbM hk
  let S3a:ℂ := ∑ m ∈ Ioc (2^q) N₁, (Λ m:ℂ) *
    ∑ n ∈ Ioc (2^q) N₁,
      if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+0 ≤ m then
        (zZn (2^q) n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
      else 0
  let lamGt:ℕ → ℝ := fun m => if 2^q < m then Λ m else 0
  let S3b:ℂ := ∑ n ∈ Ioc (2^q) N₁, (zZn (2^q) n:ℂ) *
    ∑ m ∈ Ioc (2^q) N₁,
      if N₀ < n*m ∧ n*m ≤ N₁ ∧ m+1 ≤ n then
        (lamGt m:ℂ)*e (X/((n:ℝ)*(m:ℝ)))
      else 0
  have hsplit:(∑ m ∈ Ioc (2^q) N₁, (Λ m:ℂ) *
      ∑ n ∈ Ioc (2^q) N₁,
        if N₀ < m*n ∧ m*n ≤ N₁ then
          (zZn (2^q) n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
        else 0) = S3a+S3b := by
    have hS3b_swap:S3b = ∑ m ∈ Ioc (2^q) N₁, (Λ m:ℂ) *
        ∑ n ∈ Ioc (2^q) N₁,
          if N₀ < m*n ∧ m*n ≤ N₁ ∧ m < n then
            (zZn (2^q) n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0 := by
      dsimp only [S3b]
      simp_rw [zQn]
      rw [zQak]
      refine zQa rfl fun m hm => zQa rfl fun n _ => ?_
      rw [mem_Ioc] at hm
      have hlg:lamGt m = Λ m := if_pos hm.1
      have hiff:(N₀ < n*m ∧ n*m ≤ N₁ ∧ m+1 ≤ n) ↔ (N₀ < m*n ∧ m*n ≤ N₁ ∧ m < n) := by
        rw [mul_comm n m]; omega
      by_cases hc:N₀ < m*n ∧ m*n ≤ N₁ ∧ m < n
      · rw [if_pos (hiff.mpr hc), if_pos hc, hlg, mul_comm (n:ℝ) (m:ℝ)]; ring
      · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]; ring
    rw [hS3b_swap]
    dsimp only [S3a]
    rw [← zQq]
    refine zQa rfl fun m _ => ?_
    rw [← mul_add, ← zQq]
    congr 1
    refine zQa rfl fun n _ => ?_
    by_cases h1:N₀ < m*n ∧ m*n ≤ N₁
    · by_cases h2:n ≤ m
      · rw [if_pos h1, if_pos ⟨h1.1, h1.2, by omega⟩, if_neg (by omega), add_zero]
      · rw [if_pos h1, if_neg (by omega), if_pos ⟨h1.1, h1.2, by omega⟩, zero_add]
    · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg (fun h => h1 ⟨h.1, h.2.1⟩), add_zero]
  have hlog2M : ∀ j ∈ Icc (b/4-1) (b/2-q+2),
      Real.log ((2*2^j:ℕ):ℝ)+1 ≤ (b:ℝ) := by
    intro j hj
    rw [zMg] at hj
    have hpow:((2*2^j:ℕ):ℝ) = (2:ℝ)^(j+1) := by
      push_cast; rw [pow_succ']
    rw [hpow, zQP]
    have hlog2:Real.log 2 ≤ 1 := by linarith [zQW]
    have hj_le:((j+1:ℕ):ℝ)+1 ≤ (b:ℝ) := by
      exact_mod_cast (show j+1+1 ≤ b by omega)
    nlinarith [zQX]
  have hlam_sq : ∀ (s:Finset ℕ) (B:ℕ), 1 ≤ B → (∀ x ∈ s, x ≤ B) →
      ∑ x ∈ s, (Λ x)^2 ≤ (s.card:ℝ)*(Real.log (B:ℝ))^2 := by
    intro s B hB hs
    calc ∑ x ∈ s, (Λ x)^2
        ≤ ∑ _x ∈ s, (Real.log (B:ℝ))^2 := by
          refine zQj fun x hx => ?_
          have h1:0 ≤ Λ x := zQi
          have h2:Λ x ≤ Real.log (B:ℝ) := by
            rcases zQaK x with rfl | hxpos
            · simp; exact zQH (by exact_mod_cast hB)
            · exact ArithmeticFunction.vonMangoldt_le_log.trans
                (zQz (by exact_mod_cast hxpos) (by exact_mod_cast hs x hx))
          exact pow_le_pow_left₀ h1 h2 2
      _ = (s.card:ℝ)*(Real.log (B:ℝ))^2 := by rw [zQD, nsmul_eq_mul]
  have hB_sq : ∀ (s:Finset ℕ) (B:ℕ), 1 ≤ B → (∀ x ∈ s, 1 ≤ x ∧ x ≤ B) →
      ∑ x ∈ s, (zZn (2^q) x)^2 ≤ (B:ℝ)*(Real.log (B:ℝ)+1)^3 := by
    intro s B hB hs
    calc ∑ x ∈ s, (zZn (2^q) x)^2
        ≤ ∑ x ∈ s, ((x.divisors.card:ℝ)^2) := by
          refine zQj fun x _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (zZcZ (2^q) x) 2
      _ ≤ ∑ x ∈ Icc 1 B, ((x.divisors.card:ℝ)^2) := by
          refine zQl ?_ (fun _ _ _ => sq_nonneg _)
          intro x hx; exact zMg.mpr (hs x hx)
      _ ≤ (B:ℝ)*(Real.log (B:ℝ)+1)^3 := zZck B hB
  have hS3a_le : ‖S3a‖ ≤ 100*(b:ℝ)^3*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min)) := by
    apply zZbb hk hh1 hh2 Λ (zZn (2^q)) (fun n hn => zZaa hn)
    intro j hj
    set M := 2^j
    set L₁ := N₀/(2*M)+1
    set L₂ := N₁/M
    have hL₁_1:1 ≤ L₁ := zQaG _
    have h2M_1:1 ≤ 2*M := by
      have:1 ≤ M := zQav _ _ (by decide)
      omega
    by_cases hL₂0:L₂ = 0
    · have hemp:Icc L₁ L₂ = ∅ := zQT (by omega)
      rw [hemp, zQag, mul_zero]; positivity
    · have hL₂_pos:1 ≤ L₂ := zQd hL₂0
      have hA : ∑ m ∈ Ioc M (2*M), (Λ m)^2 ≤ (M:ℝ)*(b:ℝ)^2 := by
        have h1 := hlam_sq (Ioc M (2*M)) (2*M) h2M_1 (fun m hm => (mem_Ioc.mp hm).2)
        have hc:((Ioc M (2*M)).card:ℝ) = (M:ℝ) := by
          rw [Nat.card_Ioc, show 2*M-M = M by omega]
        rw [hc] at h1
        have hlog:Real.log ((2*M:ℕ):ℝ) ≤ (b:ℝ) := by linarith [hlog2M j hj]
        have hlog_nn:0 ≤ Real.log ((2*M:ℕ):ℝ) :=
          zQH (by exact_mod_cast h2M_1)
        calc ∑ m ∈ Ioc M (2*M), (Λ m)^2
            ≤ (M:ℝ)*(Real.log ((2*M:ℕ):ℝ))^2 := h1
          _ ≤ (M:ℝ)*(b:ℝ)^2 :=
              zMa (pow_le_pow_left₀ hlog_nn hlog 2) (by positivity)
      have hB : ∑ n ∈ Icc L₁ L₂, (zZn (2^q) n)^2 ≤ (L₂:ℝ)*(b:ℝ)^3 := by
        have h1 := hB_sq (Icc L₁ L₂) L₂ hL₂_pos (fun n hn => by
          rw [zMg] at hn; exact ⟨le_trans hL₁_1 hn.1, hn.2⟩)
        have hlog:Real.log (L₂:ℝ)+1 ≤ (b:ℝ) := by
          have:Real.log (L₂:ℝ) ≤ Real.log (N₁:ℝ) :=
            zQz (by exact_mod_cast hL₂_pos) (by exact_mod_cast zQA N₁ M)
          linarith
        have hlog_nn:0 ≤ Real.log (L₂:ℝ)+1 := by
          have:0 ≤ Real.log (L₂:ℝ) := zQH (by exact_mod_cast hL₂_pos)
          linarith
        calc ∑ n ∈ Icc L₁ L₂, (zZn (2^q) n)^2
            ≤ (L₂:ℝ)*(Real.log (L₂:ℝ)+1)^3 := h1
          _ ≤ (L₂:ℝ)*(b:ℝ)^3 :=
              zMa (pow_le_pow_left₀ hlog_nn hlog 3) (by positivity)
      have hML₂:(M:ℝ)*(L₂:ℝ) ≤ 2*Real.sqrt ((2:ℝ)^b) := by
        have h1:(M:ℝ)*(L₂:ℝ) ≤ (N₁:ℝ) := by
          exact_mod_cast zQbe N₁ M
        exact h1.trans (zZbe (k := k))
      calc (∑ m ∈ Ioc M (2*M), (Λ m)^2)*(∑ n ∈ Icc L₁ L₂, (zZn (2^q) n)^2)
          ≤ ((M:ℝ)*(b:ℝ)^2)*((L₂:ℝ)*(b:ℝ)^3) :=
            mul_le_mul hA hB (zQv fun _ _ => sq_nonneg _) (by positivity)
        _ = ((M:ℝ)*(L₂:ℝ))*(b:ℝ)^5 := by ring
        _ ≤ (2*Real.sqrt ((2:ℝ)^b))*(b:ℝ)^5 := by gcongr
        _ ≤ 4*Real.sqrt ((2:ℝ)^b)*(b:ℝ)^5 := by
            have hnn:0 ≤ Real.sqrt ((2:ℝ)^b)*(b:ℝ)^5 := by positivity
            linarith
  have hS3b_le : ‖S3b‖ ≤ 100*(b:ℝ)^3*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min)) := by
    apply zZbb hk hh1 hh2 (zZn (2^q)) lamGt
      (fun m hm => if_neg (not_lt.mpr hm))
    intro j hj
    set M := 2^j
    set L₁ := N₀/(2*M)+1
    set L₂ := N₁/M
    have hL₁_1:1 ≤ L₁ := zQaG _
    have h2M_1:1 ≤ 2*M := by
      have:1 ≤ M := zQav _ _ (by decide)
      omega
    by_cases hL₂0:L₂ = 0
    · have hemp:Icc L₁ L₂ = ∅ := zQT (by omega)
      rw [hemp, zQag, mul_zero]; positivity
    · have hL₂_pos:1 ≤ L₂ := zQd hL₂0
      have hA : ∑ m ∈ Ioc M (2*M), (zZn (2^q) m)^2 ≤ 2*(M:ℝ)*(b:ℝ)^3 := by
        have h1 := hB_sq (Ioc M (2*M)) (2*M) h2M_1
          (fun m hm => by
            rw [mem_Ioc] at hm
            have hM1:1 ≤ M := zQav _ _ (by norm_num)
            exact ⟨le_trans hM1 hm.1.le, hm.2⟩)
        have hlog:Real.log ((2*M:ℕ):ℝ)+1 ≤ (b:ℝ) := hlog2M j hj
        have hlog_nn:0 ≤ Real.log ((2*M:ℕ):ℝ)+1 := by
          have:0 ≤ Real.log ((2*M:ℕ):ℝ) :=
            zQH (by exact_mod_cast h2M_1)
          linarith
        calc ∑ m ∈ Ioc M (2*M), (zZn (2^q) m)^2
            ≤ ((2*M:ℕ):ℝ)*(Real.log ((2*M:ℕ):ℝ)+1)^3 := h1
          _ ≤ ((2*M:ℕ):ℝ)*(b:ℝ)^3 :=
              zMa (pow_le_pow_left₀ hlog_nn hlog 3) (by positivity)
          _ = 2*(M:ℝ)*(b:ℝ)^3 := by push_cast; ring
      have hB : ∑ n ∈ Icc L₁ L₂, (lamGt n)^2 ≤ (L₂:ℝ)*(b:ℝ)^2 := by
        have h0 : ∑ n ∈ Icc L₁ L₂, (lamGt n)^2 ≤ ∑ n ∈ Icc L₁ L₂, (Λ n)^2 := by
          refine zQj fun n _ => ?_
          dsimp only [lamGt]
          split_ifs
          · exact le_rfl
          · simp
        have h1 := hlam_sq (Icc L₁ L₂) L₂ hL₂_pos (fun n hn => (zMg.mp hn).2)
        have hc:((Icc L₁ L₂).card:ℝ) ≤ (L₂:ℝ) := by
          rw [zQS]; exact_mod_cast (show L₂+1-L₁ ≤ L₂ by omega)
        have hlog:Real.log (L₂:ℝ) ≤ (b:ℝ) := by
          have:Real.log (L₂:ℝ) ≤ Real.log (N₁:ℝ) :=
            zQz (by exact_mod_cast hL₂_pos) (by exact_mod_cast zQA N₁ M)
          linarith
        have hlog_nn:0 ≤ Real.log (L₂:ℝ) := zQH (by exact_mod_cast hL₂_pos)
        calc ∑ n ∈ Icc L₁ L₂, (lamGt n)^2
            ≤ ∑ n ∈ Icc L₁ L₂, (Λ n)^2 := h0
          _ ≤ ((Icc L₁ L₂).card:ℝ)*(Real.log (L₂:ℝ))^2 := h1
          _ ≤ (L₂:ℝ)*(b:ℝ)^2 :=
              mul_le_mul hc (pow_le_pow_left₀ hlog_nn hlog 2) (sq_nonneg _) (by positivity)
      have hML₂:(M:ℝ)*(L₂:ℝ) ≤ 2*Real.sqrt ((2:ℝ)^b) := by
        have h1:(M:ℝ)*(L₂:ℝ) ≤ (N₁:ℝ) := by
          exact_mod_cast zQbe N₁ M
        exact h1.trans (zZbe (k := k))
      calc (∑ m ∈ Ioc M (2*M), (zZn (2^q) m)^2)*(∑ n ∈ Icc L₁ L₂, (lamGt n)^2)
          ≤ (2*(M:ℝ)*(b:ℝ)^3)*((L₂:ℝ)*(b:ℝ)^2) :=
            mul_le_mul hA hB (zQv fun _ _ => sq_nonneg _) (by positivity)
        _ = 2*((M:ℝ)*(L₂:ℝ))*(b:ℝ)^5 := by ring
        _ ≤ 2*(2*Real.sqrt ((2:ℝ)^b))*(b:ℝ)^5 := by gcongr
        _ = 4*Real.sqrt ((2:ℝ)^b)*(b:ℝ)^5 := by ring
  rw [hsplit]
  exact (norm_add_le S3a S3b).trans (by linarith)

theorem zZw {k h:ℕ} (hk:2^1617 ≤ k) (hh1:1 ≤ h) (hh2:h ≤ 2) :
    ‖∑ d ∈ zQal k.sqrt (2*k).sqrt, (Λ d:ℂ) *
      zQV ((((h:ℝ)*(2*Real.pi*(k:ℝ)/(d:ℝ)):ℝ):ℂ)*Complex.I)‖ ≤
      (16/5:ℝ)*(k:ℝ)^(23/48:ℝ)*(Real.log (256*(k:ℝ)))^(11/4:ℝ) := by
  set b := Nat.log 2 k
  set q := b/10
  set e_min := (b/4-1)/3
  set N₀ := k.sqrt
  set N₁ := (2*k).sqrt
  set X:ℝ := (h:ℝ)*(k:ℝ)
  have hb:1617 ≤ b := zZal hk
  have hbR:(1617:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb
  have hbpos:(0:ℝ) < (b:ℝ) := by linarith
  have hk0:k ≠ 0 := (zZt hk).ne'
  have h2b_le:(2:ℝ)^b ≤ (k:ℝ) := by exact_mod_cast zQr 2 hk0
  have hU_le_N0:2^q ≤ N₀ := by
    apply zQR.mpr
    calc (2^q)^2 = 2^(2*q) := by rw [← pow_mul, mul_comm]
      _ ≤ 2^b := zQb (by norm_num) (by dsimp only [q]; omega)
      _ ≤ k := zQr 2 hk0
  have hrew : ∑ d ∈ Ioc N₀ N₁, (Λ d:ℂ) *
        zQV ((((h:ℝ)*(2*Real.pi*(k:ℝ)/(d:ℝ)):ℝ):ℂ)*Complex.I) =
      ∑ d ∈ Ioc N₀ N₁, (Λ d:ℂ)*e (X/(d:ℝ)) := by
    refine zQa rfl fun d _ => by rw [zZdV]
  rw [hrew, zZbA (V := 2^q) X hU_le_N0]
  have htypeI := zZct hk hh1 hh2
  have htypeII := zZch hk hh1 hh2
  have hI_absorb:765*(b:ℝ)*((2:ℝ)^(2*q))*Real.sqrt (Real.sqrt ((2:ℝ)^b)) ≤
      (b:ℝ)^3*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min)) := by
    have hpow_le:((2:ℝ)^(2*q))*Real.sqrt (Real.sqrt ((2:ℝ)^b)) ≤
        Real.sqrt ((2:ℝ)^(b-e_min)) := by
      apply zZk (zQB _)
      rw [mul_pow, zQw (zQB _), zQw (by positivity)]
      apply zZk (by positivity)
      rw [mul_pow, zQw (by positivity), ← pow_mul, ← pow_mul, ← pow_mul]
      have hnat:2^(2*q*(2*2))*2^b ≤ 2^((b-e_min)*2) := by
        rw [← pow_add]
        exact zQb (by norm_num) (by dsimp only [q, e_min]; omega)
      exact_mod_cast hnat
    have hcoef:765*(b:ℝ) ≤ (b:ℝ)^3*Real.sqrt (b:ℝ) := by
      have hsb:(1:ℝ) ≤ Real.sqrt (b:ℝ) := Real.one_le_sqrt.mpr (by linarith)
      have hb2:(765:ℝ) ≤ (b:ℝ)^2 := by nlinarith
      have hb3:765*(b:ℝ) ≤ (b:ℝ)^3 := by nlinarith
      nlinarith
    rw [show 765*(b:ℝ)*((2:ℝ)^(2*q))*Real.sqrt (Real.sqrt ((2:ℝ)^b)) =
      (765*(b:ℝ))*(((2:ℝ)^(2*q))*Real.sqrt (Real.sqrt ((2:ℝ)^b))) by ring]
    exact mul_le_mul hcoef hpow_le (by positivity) (by positivity)
  have htotal : ‖(∑ m ∈ Icc 1 (2^q), ((μ m:ℝ):ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m),
          ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ)))) -
      (∑ m ∈ Icc 1 (2^q*2^q), (zZC (2^q) (2^q) m:ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m), e (X/((m:ℝ)*(n:ℝ)))) +
      (∑ m ∈ Ioc (2^q) N₁, (Λ m:ℂ) *
        ∑ n ∈ Ioc (2^q) N₁,
          if N₀ < m*n ∧ m*n ≤ N₁ then
            (zZn (2^q) n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0)‖ ≤
      201*(b:ℝ)^3*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min)) := by
    have htr1 := norm_add_le
      ((∑ m ∈ Icc 1 (2^q), ((μ m:ℝ):ℂ) *
          ∑ n ∈ Icc (N₀/m+1) (N₁/m),
            ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ)))) -
        (∑ m ∈ Icc 1 (2^q*2^q), (zZC (2^q) (2^q) m:ℂ) *
          ∑ n ∈ Icc (N₀/m+1) (N₁/m), e (X/((m:ℝ)*(n:ℝ)))))
      (∑ m ∈ Ioc (2^q) N₁, (Λ m:ℂ) *
        ∑ n ∈ Ioc (2^q) N₁,
          if N₀ < m*n ∧ m*n ≤ N₁ then
            (zZn (2^q) n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0)
    have htr2 := norm_sub_le
      (∑ m ∈ Icc 1 (2^q), ((μ m:ℝ):ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m),
          ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ))))
      (∑ m ∈ Icc 1 (2^q*2^q), (zZC (2^q) (2^q) m:ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m), e (X/((m:ℝ)*(n:ℝ))))
    linarith
  
  have hlog_lo:(b:ℝ)/2 ≤ Real.log (256*(k:ℝ)) := by
    have h1:(2:ℝ)^b ≤ 256*(k:ℝ) := by linarith
    have h2:Real.log ((2:ℝ)^b) ≤ Real.log (256*(k:ℝ)) :=
      zQz (by positivity) h1
    rw [zQP] at h2
    have hl2:(1/2:ℝ) ≤ Real.log 2 := by linarith [zQX]
    nlinarith
  have hlog_rpow:(b:ℝ)^(11/4:ℝ)/8 ≤ (Real.log (256*(k:ℝ)))^(11/4:ℝ) := by
    have h1:((b:ℝ)/2)^(11/4:ℝ) ≤ (Real.log (256*(k:ℝ)))^(11/4:ℝ) :=
      Real.rpow_le_rpow (by positivity) hlog_lo (by norm_num)
    rw [Real.div_rpow hbpos.le (by norm_num)] at h1
    have h2:(2:ℝ)^(11/4:ℝ) ≤ 8 := by
      calc (2:ℝ)^(11/4:ℝ) ≤ (2:ℝ)^(3:ℝ) :=
            zQah (by norm_num) (by norm_num)
        _ = 8 := by norm_num
    have h3:(b:ℝ)^(11/4:ℝ)/8 ≤ (b:ℝ)^(11/4:ℝ)/(2:ℝ)^(11/4:ℝ) :=
      zMc (by positivity) (by positivity) h2
    exact h3.trans h1
  have hk_rpow:(2:ℝ)^((23:ℝ)*(b:ℝ)/48) ≤ (k:ℝ)^(23/48:ℝ) := by
    calc (2:ℝ)^((23:ℝ)*(b:ℝ)/48)
        = ((2:ℝ)^(b:ℝ))^(23/48:ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ = ((2:ℝ)^b)^(23/48:ℝ) := by rw [zQat]
      _ ≤ (k:ℝ)^(23/48:ℝ) := Real.rpow_le_rpow (by positivity) h2b_le (by norm_num)
  have hb_rpow:(b:ℝ)^3*Real.sqrt (b:ℝ) ≤ (b:ℝ)*(b:ℝ)^(11/4:ℝ) := by
    have h1:(b:ℝ)^3*Real.sqrt (b:ℝ) = (b:ℝ)^(7/2:ℝ) := by
      rw [zQaQ, ← zQat (b:ℝ) 3, ← zQbj hbpos]
      norm_num
    have h2:(b:ℝ)*(b:ℝ)^(11/4:ℝ) = (b:ℝ)^(15/4:ℝ) := by
      calc (b:ℝ)*(b:ℝ)^(11/4:ℝ)
          = (b:ℝ)^(1:ℝ)*(b:ℝ)^(11/4:ℝ) := by rw [Real.rpow_one]
        _ = (b:ℝ)^((1:ℝ)+11/4) := (zQbj hbpos 1 (11/4)).symm
        _ = (b:ℝ)^(15/4:ℝ) := by norm_num
    rw [h1, h2]
    exact zQah (by linarith) (by norm_num)
  have hmargin:503*(b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min)) ≤
      (2:ℝ)^((23:ℝ)*(b:ℝ)/48) := by
    have hmN:(503*(b:ℝ)) ≤ (2:ℝ)^((24*e_min-b)/48) := by
      exact_mod_cast zZdk b hb
    have hsqrt_eq:Real.sqrt ((2:ℝ)^(b-e_min)) = (2:ℝ)^(((b-e_min:ℕ):ℝ)/2) := by
      rw [zQaQ, ← zQat (2:ℝ) (b-e_min), ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hsqrt_eq]
    calc 503*(b:ℝ)*(2:ℝ)^(((b-e_min:ℕ):ℝ)/2)
        ≤ (2:ℝ)^((24*e_min-b)/48)*(2:ℝ)^(((b-e_min:ℕ):ℝ)/2) :=
          zMb hmN (by positivity)
      _ = (2:ℝ)^((((24*e_min-b)/48:ℕ):ℝ)+((b-e_min:ℕ):ℝ)/2) := by
          rw [← zQat, ← zQbj (by norm_num)]
      _ ≤ (2:ℝ)^((23:ℝ)*(b:ℝ)/48) := by
          apply zQah (by norm_num)
          have hsub1:((b-e_min:ℕ):ℝ) = (b:ℝ)-(e_min:ℝ) :=
            zQL (by dsimp only [e_min]; omega)
          have hsub2:(((24*e_min-b)/48:ℕ):ℝ) ≤ (24*(e_min:ℝ)-(b:ℝ))/48 := by
            have h1:(((24*e_min-b)/48:ℕ):ℝ) ≤ ((24*e_min-b:ℕ):ℝ)/48 :=
              zQaF
            have h2:((24*e_min-b:ℕ):ℝ) = 24*(e_min:ℝ)-(b:ℝ) := by
              rw [zQL (by dsimp only [e_min]; omega)]; push_cast; ring
            linarith
          linarith
  calc ‖_‖
      ≤ 201*(b:ℝ)^3*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min)) := htotal
    _ = 201*((b:ℝ)^3*Real.sqrt (b:ℝ))*Real.sqrt ((2:ℝ)^(b-e_min)) := by ring
    _ ≤ 201*((b:ℝ)*(b:ℝ)^(11/4:ℝ))*Real.sqrt ((2:ℝ)^(b-e_min)) := by gcongr
    _ = (201/503:ℝ)*(503*(b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min))) *
          (b:ℝ)^(11/4:ℝ) := by ring
    _ ≤ (2/5:ℝ)*(2:ℝ)^((23:ℝ)*(b:ℝ)/48)*(b:ℝ)^(11/4:ℝ) := by
        have h1:(201/503:ℝ)*(503*(b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min))) ≤
            (2/5:ℝ)*(2:ℝ)^((23:ℝ)*(b:ℝ)/48) := by
          have hc:(201/503:ℝ) ≤ 2/5 := by norm_num
          exact mul_le_mul hc hmargin (by positivity) (by norm_num)
        exact zMb h1 (by positivity)
    _ = (16/5:ℝ)*(2:ℝ)^((23:ℝ)*(b:ℝ)/48)*((b:ℝ)^(11/4:ℝ)/8) := by ring
    _ ≤ (16/5:ℝ)*(k:ℝ)^(23/48:ℝ)*(Real.log (256*(k:ℝ)))^(11/4:ℝ) := by
        gcongr

end zZbL

namespace zZj
open Finset Real
open scoped ArithmeticFunction.vonMangoldt

theorem zZm (M:ℕ) {n:ℕ} (hn:n ≤ M) :
    log (n.factorial:ℝ) = ∑ d ∈ Ioc 0 M, (n/d:ℕ)*Λ d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs:((Ioc 0 M).filter fun d => d ∣ n+1) = (n+1).divisors := by
      ext d
      simp only [zMe,mem_Ioc,zQh]
      exact ⟨fun h => ⟨h.2,by omega⟩, fun h => ⟨⟨zQf h.1 (by omega),
        (zQu (by omega) h.1).trans hn⟩,h.1⟩⟩
    rw [Nat.factorial_succ, zQaq, zQQ (by positivity) (by positivity),
      ih (by omega)]
    simp_rw [Nat.succ_div, zQba, add_mul, zQq]
    suffices log (n+1:ℕ) = ∑ d ∈ Ioc 0 M, ((if d ∣ n+1 then 1 else 0:ℕ):ℝ)*Λ d by
      push_cast at *
      linarith
    rw [← zQad, ← hs, sum_filter]
    apply sum_congr rfl
    intro d _
    split_ifs <;> simp

theorem zZau (t:ℕ) :
    (Real.log (zQk (30*t):ℝ)+Real.log (zQk t:ℝ)-Real.log (zQk (15*t):ℝ)-Real.log (zQk (10*t):ℝ)-Real.log (zQk (6*t):ℝ)) ≤ Chebyshev.psi (30*t:ℕ) ∧
      Chebyshev.psi (30*t:ℕ) ≤ (Real.log (zQk (30*t):ℝ)+Real.log (zQk t:ℝ)-Real.log (zQk (15*t):ℝ)-Real.log (zQk (10*t):ℝ)-Real.log (zQk (6*t):ℝ))+Chebyshev.psi (5*t:ℕ) := by
  let I := Ioc 0 (30*t)
  let v (d:ℕ) := ((30*t/d:ℕ):ℝ)+(t/d:ℕ)
    - (15*t/d:ℕ)-(10*t/d:ℕ)-(6*t/d:ℕ)
  have hv (d:ℕ):0 ≤ v d ∧ v d ≤ 1 ∧ (5*t < d → d ≤ 30*t → v d = 1) := by
    let q := 30*t/d
    have floor_mul (a b:ℕ) (hab:a*b=30) (hb:0 < b):q/b = a*t/d := by
      dsimp only [q]
      rw [Nat.div_div_eq_div_mul, ← hab, show a*b*t=(a*t)*b by ring, Nat.mul_div_mul_right _ _ hb]
    have q1 := floor_mul 1 30 rfl (by decide)
    have q2 := floor_mul 15 2 rfl (by decide)
    have q3 := floor_mul 10 3 rfl (by decide)
    have q5 := floor_mul 6 5 rfl (by decide)
    rw [one_mul] at q1
    have hle:q/2+q/3+q/5 ≤ q+q/30 := by omega
    have hge:q+q/30 ≤ q/2+q/3+q/5+1 := by omega
    rw [q1,q2,q3,q5] at hle hge
    dsimp only [q] at hle hge
    have lo:(((15*t/d:ℕ):ℝ)+(10*t/d:ℕ)+(6*t/d:ℕ)) ≤ (30*t/d:ℕ)+(t/d:ℕ) := by exact_mod_cast hle
    have hi:(((30*t/d:ℕ):ℝ)+(t/d:ℕ)) ≤ (15*t/d:ℕ)+(10*t/d:ℕ)+(6*t/d:ℕ)+1 := by exact_mod_cast hge
    refine ⟨by dsimp only [v]; linarith, by dsimp only [v]; linarith, ?_⟩
    intro hd hl
    have hq0:0 < q := zQan hl (by omega)
    have hq6:q < 6 := (zQo (by omega:0<d)).mpr (by omega)
    have hq:q+q/30=q/2+q/3+q/5+1 := by interval_cases q <;> decide
    rw [q1,q2,q3,q5] at hq
    dsimp only [q] at hq
    have:(((30*t/d:ℕ):ℝ)+(t/d:ℕ)) = (15*t/d:ℕ)+(10*t/d:ℕ)+(6*t/d:ℕ)+1 := by exact_mod_cast hq
    dsimp only [v]
    linarith
  have hw:(Real.log (zQk (30*t):ℝ)+Real.log (zQk t:ℝ)-Real.log (zQk (15*t):ℝ)-Real.log (zQk (10*t):ℝ)-Real.log (zQk (6*t):ℝ)) = ∑ d ∈ I, v d*Λ d := by
    simp only [zZm (30*t) (show 30*t ≤ 30*t by omega),
      zZm (30*t) (show t ≤ 30*t by omega),
      zZm (30*t) (show 15*t ≤ 30*t by omega),
      zZm (30*t) (show 10*t ≤ 30*t by omega),
      zZm (30*t) (show 6*t ≤ 30*t by omega),
      v,I,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib]
  have h5:(I.filter fun d => d ≤ 5*t) = Ioc 0 (5*t) := by ext d; simp [I]; omega
  rw [hw]
  simp only [Chebyshev.psi,zQaU]
  constructor
  · exact sum_le_sum fun d _ => by simpa using
      (zMb (hv d).2.1 (zQi (n:=d)))
  · rw [← h5, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    by_cases h:d ≤ 5*t
    · simp only [if_pos h,le_add_iff_nonneg_left]
      exact zMj (hv d).1 zQi
    · simp [h,(hv d).2.2 (by omega) (mem_Ioc.mp hd).2]

end zZj

namespace zZj
open Real

theorem zZaX {n:ℕ} (hn:0 < n) :
    let main := (n:ℝ)*(log n-1)
    main ≤ log (n.factorial:ℝ) ∧ log (n.factorial:ℝ) ≤ main+log n+2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 := Stirling.log_stirlingSeq_bounded_by_constant k
  have h2 := Stirling.log_stirlingSeq'_antitone (show 0 ≤ k by omega)
  change log (Stirling.stirlingSeq (k+1)) ≤ log (Stirling.stirlingSeq 1) at h2
  rw [Stirling.stirlingSeq_one,zQay (by positivity) (by positivity),
    Real.log_exp,zQbk (by positivity)] at h2
  have h3 := Stirling.log_stirlingSeq_formula (k+1)
  rw [zQQ (by positivity) (by positivity), zQay (by positivity) (by positivity),
    Real.log_exp] at h3
  have hp:0 ≤ log ((k+1:ℕ):ℝ) := zQH (by exact_mod_cast Nat.succ_le_succ (zQaE k))
  dsimp only
  constructor <;> linarith [zQX, zQW]

theorem zZaU {m:ℕ} (hm:2^100 ≤ m) :
    (138/5:ℝ)*m ≤ (Real.log (zQk (30*m):ℝ)+Real.log (zQk m:ℝ)-Real.log (zQk (15*m):ℝ)-Real.log (zQk (10*m):ℝ)-Real.log (zQk (6*m):ℝ)) ∧ (Real.log (zQk (30*m):ℝ)+Real.log (zQk m:ℝ)-Real.log (zQk (15*m):ℝ)-Real.log (zQk (10*m):ℝ)-Real.log (zQk (6*m):ℝ)) ≤ (277/10:ℝ)*m := by
  let f (a:ℕ) := (a:ℝ)*m*(log m-1)+(a:ℝ)*m*log a
  have hmb:(2^100:ℝ) ≤ m := by exact_mod_cast hm
  have hmR:(0:ℝ) < m := by linarith
  have hsm:4096 ≤ sqrt (m:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hslog:log (m:ℝ) ≤ 2*sqrt (m:ℝ) := by
    simpa [zQaQ, div_eq_mul_inv, mul_comm] using
      (Real.log_le_rpow_div hmR.le (show (0:ℝ)<1/2 by norm_num))
  have fact (a:ℕ) (ha:1≤a) (ha' : a≤30) :
      f a ≤ log ((a*m).factorial:ℝ) ∧ log ((a*m).factorial:ℝ) ≤ f a+m/1000 := by
    have h := zZaX (n:=a*m) (Nat.mul_pos ha (by omega))
    have haux:((a*m:ℕ):ℝ)*(log (a*m:ℕ)-1) = f a := by
      rw [zQaq, zQQ (by positivity) hmR.ne']
      dsimp only [f]
      ring
    rw [haux] at h
    refine ⟨h.1,h.2.trans ?_⟩
    rw [zQaq, zQQ (by positivity) hmR.ne']
    have haR:(a:ℝ) ≤ 30 := by exact_mod_cast ha'
    have halog := zQx (by positivity:(0:ℝ)<a)
    nlinarith [zQw hmR.le, zMj (sub_nonneg.mpr hsm) (zQB (m:ℝ)),
      zMj (sub_nonneg.mpr hsm) (show (0:ℝ) ≤ 2 by norm_num)]
  have h30 := fact 30 (by decide) (by decide)
  have h15 := fact 15 (by decide) (by decide)
  have h10 := fact 10 (by decide) (by decide)
  have h6 := fact 6 (by decide) (by decide)
  have h1 := fact 1 (by decide) (by decide)
  rw [one_mul] at h1
  let c := 14*log 2+9*log 3+5*log 5
  have cval:f 30+f 1-f 15-f 10-f 6 = c*m := by
    dsimp [f,c]
    norm_num only [Nat.cast_ofNat,zQaA,log_one]
    rw [show (30:ℝ)=2*(3*5) by norm_num, show (15:ℝ)=3*5 by norm_num,
      show (10:ℝ)=2*5 by norm_num,show (6:ℝ)=2*3 by norm_num]
    simp only [zQQ (by norm_num:(2:ℝ) ≠ 0) (by norm_num:(3*5:ℝ) ≠ 0),
      zQQ (by norm_num:(3:ℝ) ≠ 0) (by norm_num:(5:ℝ) ≠ 0),
      zQQ (by norm_num:(2:ℝ) ≠ 0) (by norm_num:(5:ℝ) ≠ 0),
      zQQ (by norm_num:(2:ℝ) ≠ 0) (by norm_num:(3:ℝ) ≠ 0)]
    ring
  have h5l := zQz (by positivity:(0:ℝ)<2^58) (by norm_num:(2:ℝ)^58 ≤ 5^25)
  have h5u := zQz (by positivity:(0:ℝ)<5^3) (by norm_num:(5:ℝ)^3 ≤ 2^7)
  rw [zQP, zQP] at h5l h5u
  norm_num1 at h5l h5u
  have cl:27.62 ≤ c := by dsimp [c]; linarith [zQX,Real.log_three_gt_d9]
  have cu:c ≤ 27.69 := by dsimp [c]; linarith [zQW,Real.log_three_lt_d9]
  constructor <;> linarith only [cval,h30.1,h30.2,h15.1,h15.2,h10.1,h10.2,h6.1,h6.2,h1.1,h1.2,hmR,zMb cl hmR.le,zMb cu hmR.le]

end zZj

namespace zZj
open Finset Real
open scoped ArithmeticFunction.vonMangoldt

theorem zZdp (t:ℕ) (ht:2^100 ≤ t) :
    (6000:ℝ)*t+Chebyshev.psi (32400*t:ℕ) ≤ Chebyshev.psi (45720*t:ℕ) := by
  have lower {m:ℕ} (hm:2^100 ≤ m) :=
    (zZaU hm).1.trans (zZau m).1
  have upper {m:ℕ} (hm:2^100 ≤ m) :=
    (zZau m).2.trans (add_le_add_left (zZaU hm).2 _)
  have hL := lower (m:=1524*t) (by omega)
  have hU1 := upper (m:=1080*t) (by omega)
  have hU2 := upper (m:=180*t) (by omega)
  have hU3 := upper (m:=30*t) (by omega)
  have hU4 := upper (m:=5*t) (by omega)
  have htail := Chebyshev.psi_le_const_mul_self (x:=((25*t:ℕ):ℝ)) (by positivity)
  have hl4:log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,zQP]
    norm_num1
    linarith [zQW]
  have htail' : Chebyshev.psi (25*t:ℕ) ≤ 6*(25*t:ℕ) := htail.trans
    (zMb (by linarith) (by positivity))
  push_cast at hL hU1 hU2 hU3 hU4 htail' ⊢
  norm_num [← mul_assoc] at hL hU1 hU2 hU3 hU4 htail' ⊢
  linarith only [hL,hU1,hU2,hU3,hU4,htail',show 0 ≤ (t:ℝ) by positivity]

theorem zZK {n:ℕ} (hn:2^250 ≤ n) :
    (5/27:ℝ)*Real.sqrt n ≤ ∑ d ∈ Ioc n.sqrt (2*n).sqrt, Λ d := by
  let a := n.sqrt
  let b := (2*n).sqrt
  let t := a/32400+1
  have ha:2^125 ≤ a := zQR.mpr (by rw [← pow_mul]; exact hn)
  clear hn
  have ht:2^100 ≤ t := Nat.le_succ_of_le ((zQm (by decide:0<32400)).mpr
    ((by decide:2^100*32400 ≤ 2^125).trans ha))
  have haU:a+1 ≤ 32400*t := by dsimp only [t]; omega
  have hV:900*(45720*t) ≤ 1271*a := by
    have hab:42000000 ≤ a := le_trans (by decide:42000000 ≤ 2^125) ha
    have div_le:32400*(a/32400) ≤ a := zQbe _ _
    calc
      _ = 1270*(32400*(a/32400))+41148000 := by dsimp only [t]; ring
      _ ≤ 1270*a+41148000 := Nat.add_le_add_right (zQt _ div_le) _
      _ ≤ 1270*a+a := Nat.add_le_add_left ((by decide:41148000 ≤ 42000000).trans hab) _
      _ = _ := by ring
  have hVb:45720*t ≤ b := by
    apply zQR.mpr
    have hsq := zQs hV 2
    have ha2:a^2 ≤ n := Nat.sqrt_le' _
    have hh:810000*(45720*t)^2 ≤ 1615441*n := calc
      _ = (900*(45720*t))^2 := by ring
      _ ≤ (1271*a)^2 := hsq
      _ = 1615441*a^2 := by ring
      _ ≤ _ := zQt _ ha2
    apply (Nat.mul_le_mul_left_iff (by decide:0<810000)).mp
    calc
      _ ≤ 1615441*n := hh
      _ ≤ 1620000*n := zQC _ (by decide)
      _ = _ := by ring
  have hmonoU := Chebyshev.psi_mono (by exact_mod_cast (Nat.le_succ a).trans haU :
    (a:ℝ) ≤ (32400*t:ℕ))
  have hmonoL := Chebyshev.psi_mono (by exact_mod_cast hVb:((45720*t:ℕ):ℝ) ≤ b)
  have hV2:Real.sqrt n ≤ (32400*t:ℕ) := by
    apply zQaX.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast (Nat.lt_succ_sqrt' n).le.trans (zQs haU 2)
  have hsum:Chebyshev.psi a+(∑ d ∈ Ioc a b, Λ d) = Chebyshev.psi b := by
    simp only [Chebyshev.psi,zQaU]
    exact sum_Ioc_consecutive _ (zQaE _) (Nat.sqrt_le_sqrt (by omega:n ≤ 2*n))
  have hLU := zZdp t ht
  push_cast at hmonoU hmonoL hV2 hLU
  change (5/27:ℝ)*Real.sqrt n ≤ ∑ d ∈ Ioc a b, Λ d
  linarith only [hLU,hmonoU,hmonoL,hV2,hsum,show 0 ≤ (t:ℝ) by positivity]

end zZj

namespace zZj

theorem zZbZ {n p:ℕ} (hp:p.Prime)
    (hl:n < p^2) (hu:p^2 ≤ 2*n) (hc:p ≤ n%p+n%p) :
    n.centralBinom.factorization p = 2 := by
  have hcub:2*n < p^3 := by
    have hy := zQC (p^2) hp.two_le
    rw [pow_succ, mul_comm (p^2) p]
    omega
  change ((2*n).choose n).factorization p = 2
  rw [two_mul, zQas hp (b:=3)
    ((Nat.log_lt_iff_lt_pow hp.one_lt (by have := hp.pos; omega)).mpr (by omega))]
  rw [show Finset.Ico 1 3 = {1,2} by decide, Finset.filter_eq_self.mpr ?_]
  · decide
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · simpa using hc
    · simpa only [zQK hl, ← two_mul] using hu

theorem zZbC {n p:ℕ} (hp:0<p) (hlo:2*(n%p) ≤ p) :
    0 ≤ Real.sin (2*Real.pi*(n:ℝ)/p) := by
  have hpR:0<(p:ℝ) := by exact_mod_cast hp
  have hid:((n%p:ℕ):ℝ)+(p:ℝ)*((n/p:ℕ):ℝ)=n := by
    exact_mod_cast Nat.mod_add_div n p
  have harg:2*Real.pi*(n:ℝ)/p =
      2*Real.pi*((n%p:ℕ):ℝ)/p+((n/p:ℕ):ℝ)*(2*Real.pi) := by
    field_simp
    linarith
  rw [harg, Real.sin_add_nat_mul_two_pi]
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  apply (div_le_iff₀ hpR).mpr
  have hloR:2*((n%p:ℕ):ℝ) ≤ p := by exact_mod_cast hlo
  nlinarith [zMa hloR zQau.le]

theorem zZca (n:ℕ) :
    let I := zQal n.sqrt (2*n).sqrt
    let w := zQe
    let S := fun (h:ℝ) => ∑ d ∈ I, (w d:ℂ) *
      zQV (((h*(2*Real.pi*n/d):ℝ):ℂ)*Complex.I)
    (∀ p ∈ I, Nat.Prime p → n.centralBinom.factorization p ≠ 2) →
    ∑ d ∈ I, w d ≤ 2*‖S 1‖ + ‖S 2‖ +
      4 * ∑ d ∈ I with ¬d.Prime, w d := by
  intro I w S hn
  let t (d:ℕ) := 2*Real.pi*n/d
  have hl (d:ℕ) (hd:d ∈ I) (hp:d.Prime) :
      0 ≤ Real.sin (t d) := by
    apply zZbC hp.pos
    by_contra! h
    apply hn d hd hp
    obtain ⟨h1,h2⟩ := zQbi.mp hd
    exact zZbZ hp (Nat.sqrt_lt'.mp h1) (zQR.mp h2) (by omega)
  have pt (d:ℕ) (hd:d ∈ I):w d ≤
      2*(w d*Real.sin (t d))+w d*Real.cos (2*(t d)) +
      (if ¬d.Prime then 4*w d else 0) := by
    have hw:0 ≤ w d := zQi
    by_cases hp:d.Prime
    · simp only [hp,not_true_eq_false,if_false,add_zero,Real.cos_two_mul_eq_one_sub]
      have hs := hl d hd hp
      have hs' := Real.sin_le_one (t d)
      have hk := zMj hs (sub_nonneg.mpr hs')
      nlinarith [zMj hw hk]
    · simp only [hp, not_false_eq_true, if_true]
      have hs := Real.neg_one_le_sin (t d)
      have hc := Real.neg_one_le_cos (2*(t d))
      nlinarith [zMa hs hw, zMa hc hw]
  have him:(S 1).im = ∑ d ∈ I, w d*Real.sin (t d) := by
    simp only [S, Complex.im_sum, one_mul, Complex.mul_im, zQaw, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    rfl
  have hre:(S 2).re = ∑ d ∈ I, w d*Real.cos (2*(t d)) := by
    simp only [S, zQaI, Complex.mul_re, zQaw, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    rfl
  calc
    ∑ d ∈ I, w d ≤ _ := zQj pt
    _ = 2*(S 1).im+(S 2).re+4*∑ d ∈ I with ¬ d.Prime, w d := by
      rw [him,hre,zQq,zQq,zQn,zQn]
      congr 1
      rw [zQab]
    _ ≤ _ := by linarith [Complex.im_le_norm (S 1), Complex.re_le_norm (S 2)]

theorem zZL {n:ℕ} (hn:2^160 ≤ n) :
    4*(∑ d ∈ zQal n.sqrt (2*n).sqrt with ¬d.Prime,
      zQe d) ≤ (1/1000000:ℝ)*Real.sqrt n := by
  let b:ℕ := (2*n).sqrt
  have hb:2^80 ≤ b := zQR.mpr (by norm_num; omega)
  have hbR:(2:ℝ)^80 ≤ b := by exact_mod_cast hb
  have hbpos:0<(b:ℝ) := by linarith
  have hI:(zQal n.sqrt b).filter (fun d => ¬d.Prime) ⊆
      (zQal 0 b).filter (fun d => ¬d.Prime) := by
    intro d hd
    simp only [zQaV,zQbi] at hd ⊢
    exact ⟨⟨(zQaE _).trans_lt hd.1.1, hd.1.2⟩, hd.2⟩
  have hmass :
      ∑ d ∈ zQal n.sqrt b with ¬d.Prime, zQe d ≤
      2*(Real.sqrt b)*Real.log b := by
    calc
      _ ≤ ∑ d ∈ zQal 0 b with ¬d.Prime, zQe d :=
        zQl hI (fun _ _ _ => zQi)
      _ = Chebyshev.psi b-Chebyshev.theta b := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, zQaU]
      _ ≤ _ := Chebyshev.psi_sub_theta_le (by linarith)
  have hs:(1099511627776:ℝ) ≤ Real.sqrt b := (Real.le_sqrt (by norm_num) hbpos.le).mpr (by norm_num at hbR ⊢; exact hbR)
  have hq:0 < Real.sqrt b/1099511627776 := by positivity
  have hlog:Real.log b ≤ 80*(Real.sqrt b/1099511627776) := by
    have hlog2 := zQx (by norm_num:(0:ℝ)<2)
    have hlogq := zQx hq
    rw [zQay (by positivity) (by norm_num), zQbk hbpos.le,
      show (1099511627776:ℝ)=2^40 by norm_num, zQP] at hlogq
    linarith
  have hb' : (b:ℝ) ≤ 2*Real.sqrt n := by
    have hsq := Nat.sqrt_le' (2*n)
    change b^2 ≤ 2*n at hsq
    have hsqR:(b:ℝ)^2 ≤ 2*(n:ℝ) := by exact_mod_cast hsq
    nlinarith [zQw (by positivity:(0:ℝ) ≤ n), zQB (n:ℝ),
      sq_nonneg ((b:ℝ)-Real.sqrt n)]
  have hprod := zMa hlog (zQB (b:ℝ))
  change 4*(∑ d ∈ zQal n.sqrt b with ¬d.Prime, zQe d) ≤ _
  nlinarith [zQw hbpos.le]

theorem zZap {n:ℕ} (hn:2^160 ≤ n) :
    let I := zQal n.sqrt (2*n).sqrt
    let w := zQe
    let S := fun (h:ℝ) => ∑ d ∈ I, (w d:ℂ) *
      zQV (((h*(2*Real.pi*n/d):ℝ):ℂ)*Complex.I)
    (5/27:ℝ)*Real.sqrt n ≤ ∑ d ∈ I, w d →
    ‖S 1‖ ≤ (3/50:ℝ)*Real.sqrt n → ‖S 2‖ ≤ (3/50:ℝ)*Real.sqrt n →
    ∃ p ∈ I, Nat.Prime p ∧ n.centralBinom.factorization p = 2 := by
  intro I w S hm h1 h2
  by_contra! h
  have hd := zZca n h
  have he := zZL hn
  change (∑ d ∈ I, w d) ≤ 2*‖S 1‖ + ‖S 2‖ + 4*(∑ d ∈ I with ¬d.Prime, w d) at hd
  change 4*(∑ d ∈ I with ¬d.Prime, w d) ≤ _ at he
  have hn' : 0 < n := (by positivity:(0:ℕ)<2^160).trans_le hn
  linarith [zQar.mpr (show (0:ℝ)<n by exact_mod_cast hn')]

end zZj

namespace zZj

theorem zZY {x:ℝ} (hx:2^1617 ≤ x) :
    (16/5:ℝ)*x^(23/48:ℝ)*(Real.log (256*x))^(11/4:ℝ) ≤ (3/50:ℝ)*Real.sqrt x := by
  have hx0:0<x := (by positivity:(0:ℝ)<2^1617).trans_le hx
  have hL := zQz (by positivity) hx
  rw [zQP] at hL
  norm_num at hL
  have hl2 := zQX
  have hu2 := zQW
  let t := Real.log (256*x)
  have ht:t=8*Real.log 2+Real.log x := by
    dsimp only [t]
    rw [zQQ (by norm_num) hx0.ne', show (256:ℝ)=2^8 by norm_num, zQP]
    norm_num
  have ht0:0<t := by linarith
  have htup := zQx (div_pos ht0 (by norm_num:(0:ℝ)<1024))
  rw [zQay ht0.ne' (by norm_num),show (1024:ℝ)=2^10 by norm_num,zQP] at htup
  have hc := zQx (by norm_num:(0:ℝ)<(160/3)/64)
  rw [zQay (by norm_num) (by norm_num),show (64:ℝ)=2^6 by norm_num, zQP] at hc
  rw [show (3/50:ℝ)*Real.sqrt x = Real.sqrt x/(50/3) by ring, le_div_iff₀ (by norm_num:(0:ℝ)<50/3)]
  change (16/5:ℝ)*x^(23/48:ℝ)*t^(11/4:ℝ)*(50/3) ≤ Real.sqrt x
  rw [show (16/5:ℝ)*x^(23/48:ℝ)*t^(11/4:ℝ)*(50/3)=(160/3:ℝ)*x^(23/48:ℝ)*t^(11/4:ℝ) by ring]
  apply (Real.log_le_log_iff (by positivity) (zQar.mpr hx0)).mp
  rw [zQQ (by positivity) (by positivity),zQQ (by positivity) (by positivity),
    Real.log_rpow hx0, Real.log_rpow ht0, zQbk hx0.le]
  norm_num at hc htup ⊢
  linarith

end zZj

theorem child1:OMA.zZJ.H1 := by
  intro n hn
  have h250:2^250 ≤ n := le_trans (zQb (by decide) (by decide)) hn
  have h160:2^160 ≤ n := le_trans (zQb (by decide) (by decide)) h250
  have hnR:(2:ℝ)^1617 ≤ (n:ℝ) := by exact_mod_cast hn
  have hcut := zZj.zZY hnR
  have h1 : ‖∑ d ∈ zQal n.sqrt (2*n).sqrt,
      (zQe d:ℂ) *
        zQV (((1*(2*Real.pi*(n:ℝ)/(d:ℝ)):ℝ):ℂ)*Complex.I)‖ ≤
      (16/5:ℝ)*(n:ℝ)^(23/48:ℝ)*(Real.log (256*(n:ℝ)))^(11/4:ℝ) := by
    simpa using zZbL.zZw hn (h := 1) (by decide) (by decide)
  have h2 : ‖∑ d ∈ zQal n.sqrt (2*n).sqrt,
      (zQe d:ℂ) *
        zQV (((2*(2*Real.pi*(n:ℝ)/(d:ℝ)):ℝ):ℂ)*Complex.I)‖ ≤
      (16/5:ℝ)*(n:ℝ)^(23/48:ℝ)*(Real.log (256*(n:ℝ)))^(11/4:ℝ) := by
    simpa using zZbL.zZw hn (h := 2) (by decide) (by decide)
  obtain ⟨p, hpI, hp, he⟩ := zZj.zZap h160
    (zZj.zZK h250) (h1.trans hcut) (h2.trans hcut)
  have hlt:n < p^2 := Nat.sqrt_lt'.mp (zQbi.mp hpI).1
  have hdvd:p^2 ∣ n.centralBinom :=
    (hp.pow_dvd_iff_le_factorization (zQae n)).mpr (by omega)
  exact ⟨p, hp, hlt, hdvd⟩

namespace P156

theorem zZD (n p:ℕ) (hp:p.Prime)
    (h1:p ≤ 2*(n % p)) (h2:p^2 ≤ 2*(n % p^2)) :
    p^2 ∣ n.centralBinom := by
  apply (hp.pow_dvd_iff_le_factorization (zQae n)).2
  rw [zQac, two_mul,
    zQas hp (b := Nat.log p (n+n)+3) (by omega)]
  have hsub:({1, 2} : Finset ℕ) ⊆
      (Finset.Ico 1 (Nat.log p (n+n)+3)).filter
        (fun i => p^i ≤ n % p^i+n % p^i) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp only [zQaV, Finset.mem_Ico, pow_one]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [zQaV, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hc := Finset.card_le_card hsub
  simpa using hc

theorem zZbo (n L U m:ℕ)
    (hLn:L ≤ n) (hnU:n ≤ U) (hdiv:L/m = U/m) :
    n/m = L/m := by
  apply le_antisymm
  · exact (Nat.div_le_div_right hnU).trans hdiv.ge
  · exact Nat.div_le_div_right hLn

theorem zZaR (n L U m:ℕ)
    (hLn:L ≤ n) (hnU:n ≤ U) (hdiv:L/m = U/m) :
    L % m ≤ n % m := by
  have hquot := zZbo n L U m hLn hnU hdiv
  rw [Nat.mod_eq_sub_mul_div, Nat.mod_eq_sub_mul_div, hquot]
  exact Nat.sub_le_sub_right hLn _

theorem zZcA (n L U p:ℕ)
    (hLn:L ≤ n) (hnU:n ≤ U) (hp:p.Prime)
    (hdiv:L/p = U/p) (hdivsq:L/p^2 = U/p^2)
    (hcarry:p ≤ 2*(L % p)) (hcarrysq:p^2 ≤ 2*(L % p^2))
    (hU:U ≤ 5*p^2) :
    ∃ q:ℕ, q.Prime ∧ n ≤ 5*q^2 ∧ q^2 ∣ n.centralBinom := by
  refine ⟨p, hp, hnU.trans hU, zZD n p hp ?_ ?_⟩
  · exact hcarry.trans (zQt 2 (zZaR n L U p hLn hnU hdiv))
  · exact hcarrysq.trans
      (zQt 2 (zZaR n L U (p^2) hLn hnU hdivsq))

end P156

namespace P156

lemma zZH (n d a b:ℕ) (heq:n = a*d+b) (hb:b < d) :
    n % d = b := by
  rw [heq, Nat.add_mod, Nat.mul_mod]
  simp [zQK hb]

lemma zZdt (m n q:ℕ) (hm:5 ≤ m) (hq:q+1 = 12*m)
    (hlo:96*m^2 ≤ n+2*m) (hhi:n+2 ≤ 108*m^2+3*m) :
    0 < q ∧ 8*m*q+6*m ≤ n ∧ n < (9*m+1)*q ∧
    n < q^2 ∧ q^2 ≤ 2*n ∧
    n < (12*m+1)^2 ∧ (12*m+1)^2 ≤ 2*n ∧
    n < 3*(6*m+1)^2 := by
  have hmm:5*m ≤ m^2 := by
    nlinarith only [zQC m hm]
  have hq8 := congrArg (fun x:ℕ => 8*m*x) hq
  have hq9 := congrArg (fun x:ℕ => (9*m+1)*x) hq
  have hq2 := congrArg (fun x:ℕ => x^2) hq
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem zZda (m n q:ℕ) (hm:5 ≤ m) (hq:q+1 = 12*m)
    (hlo:96*m^2 ≤ n+2*m) (hhi:n+2 ≤ 108*m^2+3*m) :
    ((6*m+1 ≤ 2*(n % (6*m+1))) ∧
      (6*m+1)^2 ≤ 2*(n % (6*m+1)^2)) ∨
    ((q ≤ 2*(n % q)) ∧ q^2 ≤ 2*(n % q^2)) ∨
    ((12*m+1 ≤ 2*(n % (12*m+1))) ∧
      (12*m+1)^2 ≤ 2*(n % (12*m+1)^2)) := by
  rcases zZdt m n q hm hq hlo hhi with
    ⟨hqpos, hlow, hupp, hnq, hqcarry, hnr, hrcarry, hnp⟩
  let t := n/q
  let u := n % q
  have hnu:n = t*q+u := by
    dsimp [t, u]
    exact by simpa only [Nat.mul_comm] using (Nat.div_add_mod n q).symm
  have hu:u < q := zQaz n hqpos
  have htlo:8*m ≤ t := by
    apply (zQm hqpos).2
    omega
  have hthi:t ≤ 9*m := by
    have := (zQo hqpos).2 hupp
    dsimp [t]
    omega
  have hqc:q^2 ≤ 2*(n % q^2) := by
    simpa only [zQK hnq] using hqcarry
  have hrc:(12*m+1)^2 ≤ 2*(n % (12*m+1)^2) := by
    simpa only [zQK hnr] using hrcarry
  by_cases hqu:q ≤ 2*u
  · exact Or.inr (Or.inl ⟨hqu, hqc⟩)
  have husmall:u < 6*m := by omega
  have htlo' : 8*m+1 ≤ t := by
    by_contra ht
    have he:t = 8*m := by omega
    rw [he] at hnu
    omega
  by_cases hr:u+(12*m+1) < 2*t
  · have hsub:2*t ≤ u+2*(12*m+1) := by omega
    have hv:u+2*(12*m+1)-2*t < 12*m+1 := by omega
    have hvcarry:12*m+1 ≤ 2*(u+2*(12*m+1)-2*t) := by omega
    have ht2:2 ≤ t := by omega
    have hj:t-2+2 = t := zQY ht2
    have hv' := zQY hsub
    have hmul := congrArg (fun x:ℕ => x*(12*m+1)) hj
    have hqmul := congrArg (fun x:ℕ => t*x) hq
    have heq:n = (t-2)*(12*m+1) +
        (u+2*(12*m+1)-2*t) := by
      nlinarith only [hnu, hv', hmul, hqmul]
    exact Or.inr (Or.inr ⟨by rw [zZH _ _ _ _ heq hv]; exact hvcarry,
      hrc⟩)
  · have hr' : 2*t ≤ u+(12*m+1) := by omega
    have hsub:3*t ≤ u+4*(6*m+1) := by omega
    have hv:u+4*(6*m+1)-3*t < 6*m+1 := by omega
    have hvcarry:6*m+1 ≤ 2*(u+4*(6*m+1)-3*t) := by omega
    have ht4:4 ≤ 2*t := by omega
    have hj:2*t-4+4 = 2*t := zQY ht4
    have hv' := zQY hsub
    have hmul := congrArg (fun x:ℕ => x*(6*m+1)) hj
    have hqmul := congrArg (fun x:ℕ => t*x) hq
    have heq:n = (2*t-4)*(6*m+1) +
        (u+4*(6*m+1)-3*t) := by
      nlinarith only [hnu, hv', hmul, hqmul]
    have hfirst:6*m+1 ≤ 2*(n % (6*m+1)) := by
      rw [zZH _ _ _ _ heq hv]
      exact hvcarry
    have htl := zQC (12*m+1) htlo'
    have hnlow:8*m*(12*m+1) ≤ n := by
      nlinarith only [hnu, hr', hqmul, htl]
    have hmm:5*m ≤ m^2 := by
      nlinarith only [zQC m hm]
    have hp5:5*(6*m+1)^2 ≤ 2*n := by
      nlinarith only [hnlow, hmm, hm]
    have hp2:2*(6*m+1)^2 ≤ n := by omega
    have hrem:n-2*(6*m+1)^2 < (6*m+1)^2 := by omega
    have hdecomp:n = 2*((6*m+1)^2)+(n-2*(6*m+1)^2) := by omega
    have hsecond:(6*m+1)^2 ≤ 2*(n % (6*m+1)^2) := by
      rw [zZH _ _ _ _ hdecomp hrem]
      omega
    exact Or.inl ⟨hfirst, hsecond⟩

end P156

namespace P156

theorem zZB (m n:ℕ) (hm:5 ≤ m)
    (hp:(6*m+1).Prime) (hq:(12*m-1).Prime)
    (hr:(12*m+1).Prime)
    (hlo:96*m^2-2*m ≤ n)
    (hhi:n ≤ 108*m^2+3*m-2) :
    ∃ p:ℕ, p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  have hqeq:12*m-1+1 = 12*m := by omega
  have hhi' : n+2 ≤ 108*m^2+3*m := by
    have:2 ≤ 108*m^2+3*m := by omega
    omega
  have hlo' : 96*m^2 ≤ n+2*m := by omega
  have hsmall:n ≤ 5*(6*m+1)^2 := by nlinarith only [hhi']
  have hpq:6*m+1 ≤ 12*m-1 := by omega
  have hpr:6*m+1 ≤ 12*m+1 := by omega
  rcases zZda m n (12*m-1) hm hqeq hlo' hhi' with h | h | h
  · exact ⟨_, hp, hsmall, zZD n _ hp h.1 h.2⟩
  · refine ⟨_, hq, ?_, zZD n _ hq h.1 h.2⟩
    exact hsmall.trans (zQt 5 (zQs hpq 2))
  · refine ⟨_, hr, ?_, zZD n _ hr h.1 h.2⟩
    exact hsmall.trans (zQt 5 (zQs hpr 2))

end P156

namespace zZah

def zZbq (n d:Nat):Bool :=
  decide (n % (d+0) ≠ 0) && (decide (n % (d+4) ≠ 0) && (decide (n % (d+6) ≠ 0) && (decide (n % (d+10) ≠ 0) && (decide (n % (d+12) ≠ 0) && (decide (n % (d+16) ≠ 0) && (decide (n % (d+22) ≠ 0) && (decide (n % (d+24) ≠ 0))))))))

def zZaE (n:Nat):Nat → Nat → Bool
  | 0, _ => true
  | fuel+1, d => zZbq n d && zZaE n fuel (d+30)

def zZaF (n:Nat):Bool :=
  if n ≤ 31 then decide (Nat.Prime n) else
    decide (n % 2 = 1) && decide (n % 3 ≠ 0) && decide (n % 5 ≠ 0) &&
      zZaE n (Nat.sqrt n/30+1) 7

end zZah

namespace zZah

theorem zZcj (n d:ℕ) (h:zZbq n d = true) :
    ∀ r ∈ [0, 4, 6, 10, 12, 16, 22, 24], ¬(d+r) ∣ n := by
  simp only [zZbq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h4, h6, h10, h12, h16, h22, h24⟩ := h
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mt zQg.mp h0
  · exact mt zQg.mp h4
  · exact mt zQg.mp h6
  · exact mt zQg.mp h10
  · exact mt zQg.mp h12
  · exact mt zQg.mp h16
  · exact mt zQg.mp h22
  · exact mt zQg.mp h24

theorem zZci (n fuel d:ℕ) (h:zZaE n fuel d = true) :
    ∀ j < fuel, ∀ r ∈ [0, 4, 6, 10, 12, 16, 22, 24], ¬(d+30*j+r) ∣ n := by
  induction fuel generalizing d with
  | zero => simp
  | succ fuel ih =>
    have hh:zZbq n d = true ∧ zZaE n fuel (d+30) = true := by
      simpa only [zZaE, Bool.and_eq_true] using h
    obtain ⟨hblock, htail⟩ := hh
    intro j hj r hr
    cases j with
    | zero => simpa only [Nat.mul_zero, Nat.add_zero] using zZcj n d hblock r hr
    | succ j =>
      have hh := ih (d+30) htail j (by omega) r hr
      have heq:d+30*(j+1)+r = d+30+30*j+r := by omega
      rw [heq]
      exact hh

theorem zZcl (n:ℕ) (h:zZaF n = true):n.Prime := by
  by_cases hn31:n ≤ 31
  · simpa only [zZaF, hn31, ↓reduceIte, decide_eq_true_eq] using h
  simp only [zZaF, hn31, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h2, h3⟩, h5⟩, htrial⟩ := h
  by_contra hprime
  let p := n.minFac
  have hp:p.Prime := zQaB (by omega:n ≠ 1)
  have hd:p ∣ n := zQaH n
  have hpsq:p^2 ≤ n := zQam (by omega:0 < n) hprime
  have hple:p ≤ Nat.sqrt n := zQR.2 hpsq
  have hp2:p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with hp0 | hp1
    · have hh := (zQg.mpr hp0).trans hd
      have := zQg.mp hh
      omega
    · exact hp1
  have hp3:p % 3 ≠ 0 := by
    intro hh
    exact h3 (zQg.mp ((zQg.mpr hh).trans hd))
  have hp5:p % 5 ≠ 0 := by
    intro hh
    exact h5 (zQg.mp ((zQg.mpr hh).trans hd))
  have hpne3:p ≠ 3 := by intro hh; exact hp3 (by rw [hh])
  have hpne5:p ≠ 5 := by intro hh; exact hp5 (by rw [hh])
  have hp7:7 ≤ p := by have := hp.two_le; omega
  have hr2:(p % 30) % 2 = 1 := by
    simpa only [zQaJ p (by decide:2 ∣ 30)] using hp2
  have hr3:(p % 30) % 3 ≠ 0 := by
    simpa only [zQaJ p (by decide:3 ∣ 30)] using hp3
  have hr5:(p % 30) % 5 ≠ 0 := by
    simpa only [zQaJ p (by decide:5 ∣ 30)] using hp5
  have hrem:p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 13 ∨
      p % 30 = 17 ∨ p % 30 = 19 ∨ p % 30 = 23 ∨ p % 30 = 29 := by
    have hc : ∀ r:Fin 30, r.val % 2 = 1 → r.val % 3 ≠ 0 → r.val % 5 ≠ 0 →
        r.val = 1 ∨ r.val = 7 ∨ r.val = 11 ∨ r.val = 13 ∨
        r.val = 17 ∨ r.val = 19 ∨ r.val = 23 ∨ r.val = 29 := by decide +kernel
    exact hc ⟨p % 30, zQaz _ (by decide)⟩ hr2 hr3 hr5
  have hrepr : ∃ j r, j < Nat.sqrt n/30+1 ∧
      r ∈ [0, 4, 6, 10, 12, 16, 22, 24] ∧ 7+30*j+r = p := by
    rcases hrem with h1 | h7 | h11 | h13 | h17 | h19 | h23 | h29
    · exact ⟨p/30-1, 24, by omega, by simp, by omega⟩
    · exact ⟨p/30, 0, by omega, by simp, by omega⟩
    · exact ⟨p/30, 4, by omega, by simp, by omega⟩
    · exact ⟨p/30, 6, by omega, by simp, by omega⟩
    · exact ⟨p/30, 10, by omega, by simp, by omega⟩
    · exact ⟨p/30, 12, by omega, by simp, by omega⟩
    · exact ⟨p/30, 16, by omega, by simp, by omega⟩
    · exact ⟨p/30, 22, by omega, by simp, by omega⟩
  obtain ⟨j, r, hj, hr, hpr⟩ := hrepr
  apply zZci n _ 7 htrial j hj r hr
  rwa [hpr]

end zZah

namespace zZi

def get (width data index:Nat):Nat :=
  (data >>> (width*index)) &&& ((1 <<< width)-1)

def zZbd (L p:Nat):Nat :=
  min (min (L+p-1-L%p) (L+p^2-1-L%(p^2))) (5*p^2)

def zZcT (zZs zZp:Nat) (L H:Nat):Nat → Nat → Bool
  | 0, _ => decide (H < L)
  | count+1, data =>
      let x := data &&& 4095
      let rest := data >>> 12
      if x < 2589 then
        let p := get 16 zZs x
        let a := L%p
        let b := L%(p^2)
        let U := min H (min (min (L+p-1-a) (L+p^2-1-b)) (5*p^2))
        decide (L ≤ H ∧ L ≤ 5*p^2 ∧ p ≤ 2*a ∧ p^2 ≤ 2*b) &&
          zZcT zZs zZp (U+1) H count rest
      else
        let i := x-2589
        let m := get 27 zZp i
        let U := min H (108*m^2+3*m-2)
        decide (i < 233 ∧ L ≤ H ∧ 5 ≤ m ∧ 96*m^2-2*m ≤ L ∧ L ≤ 108*m^2+3*m-2) &&
          zZcT zZs zZp (U+1) H count rest

def zZcJ (test:Nat → Bool) (width:Nat):Nat → Nat → Bool
  | 0, _ => true
  | count+1, data =>
      test (get width data 0) && zZcJ test width count (data >>> width)

theorem zZel (width data i:Nat) :
    get width (data >>> width) i = get width data (i+1) := by
  simp only [get, Nat.mul_add, Nat.mul_one, ← Nat.shiftRight_add]
  rw [Nat.add_comm width (width*i)]

theorem zZdq (test:Nat → Bool) (width count data:Nat)
    (h:zZcJ test width count data = true) :
    ∀ i < count, test (get width data i) = true := by
  induction count generalizing data with
  | zero => intro i hi; omega
  | succ count ih =>
      have hh:test (get width data 0) = true ∧ zZcJ test width count (data >>> width) = true := by
        simpa only [zZcJ, Bool.and_eq_true] using h
      intro i hi
      cases i with
      | zero => exact hh.1
      | succ i =>
          have hv := ih (data >>> width) hh.2 i (by omega)
          simpa only [zZel, Nat.succ_eq_add_one] using hv

theorem zZam (L U p:Nat) (hp:0 < p)
    (hLU:L ≤ U) (hU:U ≤ L+p-1-L%p):L/p = U/p := by
  symm
  apply (Nat.div_eq_iff hp).2
  have he := Nat.mod_add_div L p
  rw [Nat.mul_comm p (L/p)] at he
  have hm := zQaz L hp
  constructor <;> omega

theorem zZdw (L H p:Nat) (hp:0 < p)
    (hLH:L ≤ H) (hL5:L ≤ 5*p^2) :
    L ≤ min H (zZbd L p) ∧
    L/p = min H (zZbd L p)/p ∧
    L/p^2 = min H (zZbd L p)/p^2 ∧
    min H (zZbd L p) ≤ 5*p^2 := by
  have hp2:0 < p^2 := pow_pos hp 2
  have hm := zQaz L hp
  have hm2 := zQaz L hp2
  have ha:L ≤ L+p-1-L%p := by omega
  have hb:L ≤ L+p^2-1-L%(p^2) := by omega
  have hLU:L ≤ min H (zZbd L p) :=
    le_min hLH (le_min (le_min ha hb) hL5)
  have hUp:min H (zZbd L p) ≤ L+p-1-L%p :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hUp2:min H (zZbd L p) ≤ L+p^2-1-L%(p^2) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  exact ⟨hLU, zZam L _ p hp hLU hUp,
    zZam L _ (p^2) hp2 hLU hUp2,
    (min_le_right _ _).trans (min_le_right _ _)⟩

def zZcK (m:Nat):Prop :=
  (6*m+1).Prime ∧ (12*m-1).Prime ∧ (12*m+1).Prime

theorem zZdA (zZs zZp L H count data:Nat)
    (hp : ∀ i < 2589, (get 16 zZs i).Prime)
    (ht : ∀ i < 233, zZcK (get 27 zZp i))
    (h:zZcT zZs zZp L H count data = true) :
    ∀ n, L ≤ n → n ≤ H →
      ∃ p:Nat, p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  induction count generalizing L data with
  | zero =>
      simp only [zZcT, decide_eq_true_eq] at h
      intro n hLn hnH
      omega
  | succ count ih =>
      unfold zZcT at h
      dsimp only at h
      split at h
      · rename_i hidx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hLH, hL5, hc1, hc2⟩, htail⟩ := h
        let p := get 16 zZs (data &&& 4095)
        let U := min H (zZbd L p)
        have hprime:p.Prime := hp _ hidx
        obtain ⟨hLU, hdiv, hdiv2, hU5⟩ := zZdw L H p hprime.pos hLH hL5
        intro n hLn hnH
        by_cases hnU:n ≤ U
        · exact P156.zZcA n L U p hLn hnU hprime hdiv hdiv2 hc1 hc2 hU5
        · exact ih (U+1) (data >>> 12) htail n (by omega) hnH
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hidx, hLH, hm, hlo, hhi⟩, htail⟩ := h
        let m := get 27 zZp ((data &&& 4095)-2589)
        let U := min H (108*m^2+3*m-2)
        obtain ⟨hp0,hq0,hr0⟩ := ht _ hidx
        intro n hLn hnH
        by_cases hnU:n ≤ U
        · apply P156.zZB m n hm hp0 hq0 hr0 (hlo.trans hLn)
          exact hnU.trans (min_le_right _ _)
        · exact ih (U+1) (data >>> 12) htail n (by omega) hnH

structure zZee where
  lo:Nat
  hi:Nat
  count:Nat
  data:Nat

def zZS (zZs zZp H:Nat):Nat → List zZee → Bool
  | L, [] => decide (H < L)
  | L, ⟨lo,hi,c,d⟩::rest =>
      decide (lo ≤ L ∧ L ≤ hi) && zZcT zZs zZp lo hi c d &&
        zZS zZs zZp H (hi+1) rest

theorem zZaD (zZs zZp H L:Nat) (blocks:List zZee)
    (hp : ∀ i < 2589, (get 16 zZs i).Prime)
    (ht : ∀ i < 233, zZcK (get 27 zZp i))
    (h:zZS zZs zZp H L blocks = true) :
    ∀ n, L ≤ n → n ≤ H →
      ∃ p:Nat, p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  induction blocks generalizing L with
  | nil =>
      simp only [zZS, decide_eq_true_eq] at h
      intro n hLn hnH
      omega
  | cons b bs ih =>
      rcases b with ⟨lo,hi,c,d⟩
      simp only [zZS, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hlo,hhi⟩, hblock⟩, hrest⟩ := h
      intro n hLn hnH
      by_cases hnhi:n ≤ hi
      · exact zZdA zZs zZp lo hi c d hp ht hblock n
          (hlo.trans hLn) hnhi
      · exact ih (hi+1) hrest n (by omega) hnH

end zZi

namespace zZi

def zZs:Nat := 0xd58bd55fd549d537d535d531d523d513d50dd50bd4f9d4f5d4e7d4e3d4e1d4ddd4c5d4b1d4abd4a5d495d493d48dd489d483d481d469d463d45fd459d44bd43bd433d42fd427d415d40fd405d3fdd3ebd3c9d3b1d3a5d397d393d387d37bd375d369d355d34bd343d32bd321d315d2fdd2fbd2f1d2e9d2e3d2c7d2bfd2b3d2a7d2a3d29dd28bd289d283d27fd279d265d261d259d247d23bd235d21fd217d211d20dd1ffd1e3d1d7d1d5d1c3d1bdd1b1d199d195d187d181d17dd177d171d16bd169d15dd159d157d141d12fd12dd117d103d0ffd0e7d0cdd0c1d0bdd0abd0a3d09fd099d085d081d06fd069d04fd04bd03dd033d021d01fd015d013cff7cff1cfefcfd1cfcdcfc5cfb5cfb3cfa9cf9dcf9bcf89cf7dcf79cf6dcf65cf61cf5fcf55cf4dcf3bcf37cf19cf0bcf07cef5ceedcee7cee3ceddced7cec9ceb7cea7cea5ce99ce93ce8fce7dce7bce65ce51ce4dce47ce2fce21ce15ce0bcdfdcdf7cdf1cde7cde5cdd9cdd3cdc1cdbbcd9fcd97cd93cd81cd67cd63cd5bcd57cd51cd49cd3fcd3dcd31cd25cd1fcd15cd09cce9cce5ccd1cca7cca3cc9bcc91cc8bcc89cc61cc59cc4dcc43cc41cc2bcc23cc1dcc19cc0dcbffcbe9cbddcbd7cbd5cbd1cbc3cbb9cbb3cb9fcb99cb71cb65cb63cb59cb53cb35cb17cb09cb05cb03caedcae5cad9cac9cac3cabbcab5ca9fca9dca93ca8dca7fca75ca73ca69ca5bca55ca4bca39ca37ca25ca09ca07ca01c9ebc9e3c9dfc9d9c9cbc9b5c9afc997c98fc989c979c96bc95fc953c941c93dc91fc919c911c905c8f9c8efc8edc8e7c8e3c8dbc8cfc8b7c8a1c895c893c88fc88dc881c857c853c83fc839c829c81dc803c7fdc7bbc775c773c739c707c6b9c6b3c6a9c6a1c697c623c5fbc5dbc5c3c5a7c575c4f1c499a5dda5d9a5c5a5a7a5a3a59da597a58ba585a577a56da561a55ba553a543a53ba535a52ba529a511a4ffa4f3a4efa4eda4e1a4d5a4d1a4cba4c5a4c3a4b9a4ada49ba493a475a469a463a459a457a44da43ba427a423a421a41da40fa3ffa3fda3f1a3e7a3e5a3e1a3dba3d5a3c7a3b7a3afa3a9a3a5a39fa397a387a37ba379a373a355a351a349a331a32ba321a31fa309a301a2d7a2d1a2bba2b3a2afa2a9a29ba295a291a28ba289a283a27da279a26ba24da247a231a22fa229a223a213a207a1fba1b7a1ada1aba1a5a18da187a17da175a11ba111a105a0f3a0e5a0dfa0dba0c9a0bda0b7a0b5a099a079a075a061a033a00d9fe59fc19fb39f919f7d9f779f439f3b9f379efb9ebf9ea19e8f9e819e6f9dc39da59d5b9c659b939b358b218b138af58ad78ad18ac78ac18ab58ab38aa38a858a798a778a6d8a5f8a5b8a4f8a498a418a358a238a198a0b89ff89fb89f589ef89db89d189cf89c389b989b3899b89958981896389578951894d89458939892d89278923891b8911890b890988fd88f388ed88eb88d388cf88a5889388918885887b8867886188518843883d88378821881f881b8819880387f787dd87cb87c787c587bb87b387a987a1878f8785877f87778771876b875b875987478735872f872b871f871d871786f586ef86e986d786d186cf86c586c386b786b386a786a586998687867d86758663864d8641863f8639862f86218617860f860985ff85fd85f985eb85e185db85d585d385cd85b785a985a585a38587857b856f856d8563855d8551854f854b850d850984f784f184ef84e384cd84af84a984958491848b8483847784658461844f84478441843b8425842384138411840583ff83ed83e983e783dd83d783d583cb83b983b183a7838f836f83698365835d835783538351834d8341833f83358333832d83298321831b830b82fd82f982f182df82d582cf82c782bd82b582b1829382858281827b826f8261824f824982458243823f823382318225821f82158209820781df81c781bb81b381af81a7819d819b8189817f817d815f815981538143813b8131812f811d8119810d810580ff80f580e780e180db80d780cb80c980bd80ad80ab80a58095808f808d80778065804b80478041803f80238021801d8015800f800b80037fed7fcf7fcd7fc97fc37fb57faf7f8d7f877f797f6d7f637f617f5b7f4b7f437f3d7f397f337f317f197f157f137efb7ef77ef17eeb7edf7ed37ebb7eb97ead7ea77e9d7e9b7e917e7d7e797e737e717e6b7e677e617e557e477e437e417e357e2f7e2b7e297e057e017dfb7ded7de97dd57dcb7dbf7dbd7db77dad7d9f7d8f7d8d7d777d637d537d3f7d3b7d397d337d1b7d097d037cf77ced7ce57cdb7cd57ca37c8b7c817c737c697c677c497c377c197bef7beb7be97bb37ba97ba17b9b7b717b4f7b3b7b377b1d7b177aed7aa17a7d7a657a277a237a1579f379cd79a379576e036ddb6dcf6dcd6dc36dc16db76db16da56d996d936d7f6d7b6d736d616d5d6d4f6d3f6d396d316d2b6d276d256d0f6d0d6cfd6cf56ceb6ccb6cc76cb36caf6ca96ca16c9b6c976c916c8f6c836c7d6c776c736c676c656c5f6c5b6c596c556c356c316c2b6c296c196c056bff6bef6be16bdb6bbf6bbd6b9f6b956b936b896b876b756b5f6b596b576b416b396b2d6b276b236b116b0f6b056ae76ae16ac96ac16aa36a936a916a8d6a876a7b6a756a696a676a4b6a3d6a376a2b6a0769f769e569e369df69d369c569c169bb69b569b369a36997698969836971696b6965694f69496947694369296917690d690b690168ff68ef68ed68e168d768d168c568bd68b168996871686b68696863685d6859684d684b6839682d681768116809680367e567df67856781673f671f670366e366b96689667d6673663b6607660165e365a565a164c764755d135cf95ced5cdd5cc95cc35cbf5ca75c895c875c7d5c775c755c6f5c515c4d5c4b5c475c395c335c2f5c295c1d5c0f5c0b5c095c055bfd5bf35bf15beb5bd55bc95bb15ba35b975b875b795b675b4b5b495b3d5b2b5b255b1f5b195b0f5b015afd5afb5aef5ae55ad35abb5aa95aa35aa15a9d5a955a855a7f5a775a675a5b5a4d5a3b5a2f5a295a1f5a175a135a115a0d5a0159ff59f559f359ed59e959e359db59d159bd59b359b1599f59995989597b5975595d5957594d594b59455921591b5917590358ff58f958f158df58d558d358c758c158bd58b558ab58a958a35897588d587b5873586f586d585d585b5855582d582b58275815580f580d580357ef57e557d357d157c557b557af57a957a15789577d5777576d5761575f574d57475723571f5713570b57075705570156ff56f356e756d556b156ad569b568f568d5689568356755671566b565f565d564d564b563f56395633562f562356175615560f560b55fd55f355ed55e755d955c955b755b155a9559755855579556f55675563555b5551554f553d5539552b551b550d550754fd54f754eb54e954df54d154c554b3549d5491548f5471546d546b5461545f545554535449543b54375435541954135411540d53f553f353ef53e953db53b953995395538f538753835381534b5347534553415323531d52eb52db52935273521f51df510750fb3d9d3d913d853d7b3d753d6f3d433d3f3d373d333d2d3d213d1f3d1b3d193d0d3d033cf73cf13cdf3cdd3cd13cc73cbf3cb53ca73c973c893c853c713c6b3c653c5b3c533c4f3c433c353c293c1f3c173c113c0d3c013bff3bf53be33be13bd73bd13bcb3bc33bb93bb73bad3ba73ba53b9f3b9b3b893b813b7b3b713b5f3b593b533b453b393b2d3b233b213b1b3b113b033afd3af33aeb3ae53ae13ad53acd3ab73aa93aa53a873a793a6d3a673a5b3a513a4b3a313a2b3a273a1f3a153a133a0339fb39ef39eb39e539dd39cd39bf39af39a7399b39953991398b397d3979396b395b394d3941393d392f392939253923390138ff38dd38d538c538a7388f387d3871386f385f385738533835380537f737df3707366d364f2e972e852e7f2e5b2e572e3f2e392e332e2d2e252e032e012ddf2dd32dc72dc52db52db32da92da12d892d652d4d2d492d432d3b2d1f2d1d2cff2cef2ce32ccb2c352c232c092be72b992b6f2b4b2ae32abb289f28972881287528672861285d285b28512849283f283d28312821281f281b2813280d2807280327ef27e327d127c527c127b927b327af27a7279d279b2795277f27772773276d276b275f27552753274d273727352719271726f526ef26dd26d526cb26c926c326b326ad269f269b268f26832681267b266f2669266526592653264b263f263b2635262926272615260f260b260525f925f725e125d925cf25cd25bd25b125ab259f259d25972593258d25812573254f2543253125272519250124fb24f724f524df24dd24d924d724cd24cb24c524bb24b524af24a1249b2485247f247d2479246b2467245f244d24432441243d242924192417240b240523f923f323ef23e323dd23d523c923c523bf23b123ad23a72395238f2383236b2363235923532351234523352333232f23292327230b2309230322f722ed22e522e122db22bd22b722a3229f229d229122872285227f2275227322672263224f224b22392231222b22252221221b220f2209220321fb21f521f121e921e521dd21d721c721c121b521b321af21a1219721952185217d2173215f215b2159214f2149214121352113210d20ef20ed20e720c520c320b920b120ab20a12089207d2077206920652063205f2051204d20472033202d20292027201d201b20111fff1ff31feb1fe71fe11fbb1fb51fa51f9d1f971f911f751f671f511f491f391f1b1f0f1efd1ecb1ec51ea11e891e491e2f1df91de11ddb1ba71b911b831b7f1b731b6b1b651b591b551b4f1b471b411b3b1b371b311b2f1b251b231b051aff1afb1af31ae31ad71ad51acf1ac91ab91ab11aad1aab1aa71a931a891a871a7d1a7b1a6b1a691a511a4d1a3f1a351a2f1a2d1a231a211a171a111a051a0319fd19ed19db19cf19c719b519b119ab19a919a319991997199319811979195b19511949194519331931191b191518fd18f518eb18e518df18d918d718d118c718c118b918b318ad18a7189d189b188f1885187f187d1877187118671855184d18491843183b18371835181d1813180717ff17f517f317e917e117d517cb17c917bf17b917b317a5179f179b1795178d177b17771763175d174117331723170916f716eb16cf16c3169316451625161b16151613160f160915f715d715cd15c515c115bb15b5159b15971591158f1583157f157d156b15671565155f154915431541153d1537152b15291525151f15171511150b150514e714e314d514cb14bd14b714b114a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb13df13d913d513c313bb13af139f139d13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130712fd12df12d112cd12bf12b912b312af1297128f127912731271125f1241122b1223121f121d120d11fb11f511ef11e711d711d111c511c311ab11a711a511a1119b118d11831181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e590e570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f0b2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a630a610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b08830869085f085d0859085308510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d0761075707550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b06550653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e705db05d505d105cf05cb05c905bf05b305ad05ab05a7059f059905950593058f058105770565055d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c704c104bd04b104a904a3049d0493048b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f0409040703fd03fb03f503f103e503df03d703d103cb03c703b903b303ad03a903a10397038f038b037703730371036d035f035b035903550347033d033b03370335032b0329031d03130305030102f902f502ef02e702e302dd02d702cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b02390233022d0223021d020b020901fd01f701f301eb01e701df01d301cf01cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d0139013701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b00890083007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d0017
def zZp:Nat := 0x5bc935aad13123465a56e6760e0c885f6988c16df01df8e9e640e8b94ea886c0f6b0cbc31398037f3ad47e555561e74a0ffb812f962ca3c74b643775887f37b88efe4e69c45ab7354fc3a6486d48bd8e2c165719b2a206984f6f56495c8f611a7331214991e3ec4868765d700df31951a4dcfa319a5245d88858b05e6414c931a2731e5c49e8c388b5f0c106cd3c1efa2083a694f86e245a0cfb188187a3f02e27d00570acc0a421a81357ecc247983044c740081b0fc0f491501cd2a483659f206680280c14e0816c84902af5bd05101fa098c48812014f021f60c0400a12078c24c0e3c7c01ad8710329ee805f74e40b4041015373c028019a04b742c08e483810c55201f9ffa03ba29007074c80d4149019008402f2ba005904c80a7e8c013c9dc02552b40466700084c3900fa64201d824c037a5d006906f00c63c20175f9c02c169005327e009cec001281fc022eaa0041d85007c2a600ea2f401ba91803434b006274600b9a8c015e19802943c004dd3c0092e000115008020bfd003dc3e00748f000dc198019f370031026005ca4800aeb300149830026e080049524008aac8010635001ef32003a9f8006ebe000d0fd0018abc002e8a0005882000a78f0013c86002550c0046a800085df000fd9a001df780038ae0006ca2000cdc00018744002e33800573a000a4a800137800024b88004574000841e000f94c001d628003796000690a000c68400176b0002c3e000538e0009eec001321800241800045ba00084d0000fa78001da600038ce0006b80000cba000186b0002e7200058e8000a9b800140a000268e0004a780008e080010c200020280003da800070d0000d7b00019a200032140005fd0000b3c00016460002a5c00050580008c600010e200020980003f9800075d0000e620001b9800035c00005f60000b4200015a800028f80005000000980000122400023a000041500007f80000f3c0001d1000038900006ba0000ca800018100002ef000055a000096400011a800022b000042400007fc0000da00001a9000033600005900000b1800014f000021e000036000006180000a10000138000021c00003c800006e


def zZcs:ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, prev, data =>
    let c := data &&& 127
    let v := if c = 127 then (data >>> 7) &&& 4095
      else if c % 2 = 0 then prev+c/2 else prev-(c/2+1)
    let rest := if c = 127 then data >>> 19 else data >>> 7
    v+(zZcs n v rest <<< 12)

def zZc (n data:ℕ):ℕ :=
  if n = 0 then 0 else
    let v := data &&& 4095
    v+(zZcs (n-1) v (data >>> 12) <<< 12)

def blocks:List zZee := [
⟨2082,5394,128,(zZc 128 0x82860424402122850f0260a8114208842454108060c303024068402100810414805020c0860e08301062070f06101030408182081c4050238581284409822144030c0c0830418083202c0820620085082868408081820a2050d02385812034086020c102040c10204141040c2c30c000)⟩,
⟨5395,10959,128,(zZc 128 0x2008124047810620107040c202140c5840c2440602041830828684281c58c0224507080428a0a0410606082881844b130690c8506101040238881181c3030a081030c1858602487811024a150858c841434202062008508145010610284102c3122e18103081450106108150840984010)⟩,
⟨10960,18744,128,(zZc 128 0xc08308387921a0c30612081900a081873c4c4880220085042888c08142820c08187082858204607870628109141408e16041030c103860e20201042450502180830c1c6010e0818a060818a1608202061029a22143071460e842464c0b1630383343c48a0a0c50306184030604204014)⟩,
⟨18745,29055,128,(zZc 128 0x281830e381870c10386081008b181048e2a48383242438e16303171814106102c1812424382180438812283070c1c088163048a0a152131e281040e1c403040c082100418308387843874205180858c1a182050c24206081c409183c31c047d1130e20186062cf150c043832834284021)⟩,
⟨29056,41963,128,(zZc 128 0x1420534343840a186050c4c402062851324547010e102860428113383c30b181c0852c0c68e22501150c081960a187850c383832044a190820492083c4090c0428a0e282810c1c1880c2c10c0e04182241c089080812a4a2490b0a3851528341080c4c20206285840e18206022450d02c)⟩,
⟨41964,57731,128,(zZc 128 0x344020e2048a0618381041060d083008a2e0c5011008485141858c1a2859004342020610298361850d1020184122889a0a3c80b180c488022868e1614d1104140900434309045078218243090c1c0901608181303470f0e0821016242121a04711082858a0610686306c501060850502f)⟩,
⟨57732,76178,128,(zZc 128 0x3018102147041a1838802582970c081122e6048b102450b18204943610909144c90b062840f040cc19201c290102c2840a3879c3a10607082c3163220707100c48a1e4098e02143091c40d840c0491b404c3880208301022c6061a10284084028106308942e1850d0c408922e2019402f)⟩,
⟨76179,97250,128,(zZc 128 0x1811026502840a4ca062a3078a0204103281068822380841c74202101818b0438617062840b1c1c4051614c020a18b840c1c7041e38784040cc022e0819e1e2c103080890d0e501090e0c40106388921250a820620084083440a0e30a84040c70f28242983210110122450b244c90103c)⟩,
⟨97251,121793,128,(zZc 128 0x445813c8510926088050a88799405c30706104090c18f2b586c28c0e2471236081081e286111c0c2112c5d1130e811860ea0b89304418c0c3c3900a142072458c830e189070e1430e1e98c891024210163089226183861814301202478e1e408920a10c1d060818816a0985060c60f04c)⟩,
⟨121794,149005,128,(zZc 128 0xc7183e083840c1c41a2e147031a80d8318388830280d960e1cc152c74f0b161c905122808d1c085980c6cc0f0a08a02262808b0c1c913281c10706a14a0026c50812041922a1850218642050c885823a3820d204c3020c0c48a387c3070814b031a20490083c403184c7204a1058c04f)⟩,
⟨149006,178796,128,(zZc 128 0x302890a1029838746863c842962c7c29c1a10aa02a0420a1e0c205204430a0a1868a302c093282c1061630796102c483102c61636081840e38109285c3100a1c192309c70f5c9430720041050e1c20a020858c1a38e2538340830e204a4027d01b14109921630686021c604401ce82056)⟩,
⟨178797,212646,128,(zZc 128 0x80c821a6879c0a7cc07103418a184c208022c60306102a422342862854b170c1010d1c0848c1e1839612142071c105900a142922a8868d1c4440e1e402850a6848b18349130c247020e102a00a2c08b1450c8c1e30107040d00d120849a28ac1080234704342cd840e20218320c50b063)⟩,
⟨212647,249490,128,(zZc 128 0x44e0f38bc20518384922e20790349532748946141a0c4b65e0c913142cb050c3418a1660287082c207241c7145620d1b344461730341a02e61288082821518057271e1860d0c306850c3879c08247811404187103819714081840a285a01a04089244c3072c691881e79092288592b069)⟩,
⟨249491,289037,128,(zZc 128 0x815883c7c40944445922a18394043c504044ca1c1e4c0810e904932c5ce1f100890718614aa2a6ce0f02889930650207487448d0c98b882e60a0f260522b4814c8e1e1028604081074c6c38214144b43a046833874b20262522d0a18a1d200878c0a0c1b0520d52b081430c183c484072)⟩,
⟨289038,331565,128,(zZc 128 0x8786301c487346c905504c290322c41a042cb8220181831608183581108706285841c10515202c48a0240589081420424311840a4088608387230ca958a04a8a9d3064d1110443071c0848a0c30a96187c19822309942a58b860e88313062c30738107943e80b921648c855c34d9c06c)⟩,
⟨331566,377130,128,(zZc 128 0x20112024ca19341430d1c3c8012a58d073e1ca07200c2112030b870cb98a4262410a084ca013c9c2840e9019908148020c7470e2a58c9a24641841c6cd1d14387900c2468e265050d060c2040c549143a103a21a385870a1d01574dc29e186c290448c7902688c810c044062a180b6064)⟩,
⟨377131,426731,128,(zZc 128 0x5c8091010a034690c8860f410308184060434584181858c0e2068a445ce2750c470f2438cac5a701110c3c8113c85117301c9820658c980ea8b8b063c8032854b170a682830818790061c28914184042a5953912298331458b841410c9e122450c22140820c2c60d1c3838812a1c86089)⟩,
⟨426732,478585,128,(zZc 128 0x515920a145010c4490e3248986123922b5834c942a10102161861410b461a3e3878a18443981a3810d1c1c41934713830a30184082010706343071010204348c1a44e8058c2cc421c22483910e70603361c3102220204246d63114c1a8a1648a8c2c3428b1c1cd16561868e0e38796086)⟩,
⟨478586,534487,128,(zZc 128 0x6ce0710047941a38c88140db3d08157250610d111e1880a0e54b19200c1a44a3828622182366e4028a044c2980a3440b0c1cb0e0a247900c449021624c0b0e206071a707870e2049e02143154c9c60d1c389942a58b98323819e1e0c2130814b02062c18a1e20a0212289853c2c808086)⟩,
⟨534488,593814,128,(zZc 128 0x147121c8a5ae127c386148048b086cb17507450316300a64e0d51b085cc19241840a423090452b8295061c30924187033a68e9406810853c4c517440ca96121c2050c38ea42a5809b387441802443021e1839226881973c54b23206872b1628c1914a0e870e081a652790967924a150a2)⟩,
⟨593815,656165,128,(zZc 128 0x7c22120188840c815ac5a183b24a1530d0624e2b3834a0646184a80e5cc090658d8e1ef9f9c2094590082c50b78f4a082b01c8c0208c90286ce1d3c7ce0b0e68dac5e48a960cc1b8d183470f20c86972608298365838c28ac42e3e0c08328541842044b083210e1d0a3070714643020a6)⟩,
⟨656166,721695,128,(zZc 128 0x68117384c3110c1c40e021c205061030622393168214e11180c8092e18712361d8311c042860e80884268858d1c4491e522450b18405943e383882248c01108c71514284152c10e8270ac4a2362c2045824f83346ce0b164048a022d623183530f164d8311c1010b06102163e102100a7)⟩,
⟨721696,790301,128,(zZc 128 0x306980e58e3f1024409383038d163069226c9283144828f2074f1e66102962e60d9a1c7cc19341818d020c19c3e8019508c1191081481124145052451abc3a783416428d822650f8860c55190244901122048a02e21883064205180c1081a50ab0621839a0224183244ca17443c5840b7)⟩,
⟨790302,862414,128,(zZc 128 0x86a00a3e1270a6c91328652063670e9e3ea98b4049c1101625733a0f531f1e40886129028f2004193181032a5aba0901c54b07140c883081de054e810a23240c9212282903a78a8506e838866381150818214065422a4a2c61a2a143110c1c31c0a28b02048411b246118940148860bd)⟩,
⟨862415,937118,128,(zZc 128 0x302024074f152a119331aa0585040c613349531b6021fc0824028408353091475521061428438448a61620b870ca0329547c8860c1c38810102873005443146868e3a203226629e3f244c5060c30303428918a1a30b09140448f142d7171658387122049c3e3142b58b450f2c202040ba)⟩,
⟨937119,1014187,128,(zZc 128 0x1ca963cbc2842465831c0f458f08185070a3078708481942e611840a69b21226420c082c2ac2a442aa2e3735f0880e841e68dac147c68454d4f0826203170a183a61228d9c38fc60412401091708e8b107460d111938f08246b252a8d8f3c7ce1f489d20c2e0c7a8021c994105c2130d2)⟩,
⟨1014188,1095604,128,(zZc 128 0x448712f15870c2440a024ca3236112881221719120d73b142c60d185040c56b978a16301051834f0d0848f82061029e2a592a60e449151c56521361839e26145aa121c486389d4092a0971d367069a122450a2a3471368250d6961cc0622b998d1c604915c7c58c2a5021160c450c0cb)⟩,
⟨1095605,1328267,128,(zZc 128 0x44917552b2840ae9e881381a8d54fc30710245304e48193281cbfe877f8b1e2858a183470f1025e1b1e4ca1032892983228594300498b810cc1b3c1e0331e40d9c3e80483082898308785990c1c409142cb060808b865c7d00c463c308261c40d1cd0e812c2d1a00e4562f101913314306860da)⟩,
⟨1328268,1598808,128,(zZc 128 0x611a41a1011758b541d043c41226f9fa416303dbfd0f7f38e2cc87a1839202243860c54b0c321971a8618994340918c1c8501866e10810e1c3b87220f1f408452a2e6169a36204962e2858a180ce29142d6092028d852e60ca80448f895cf460d4c5419210395ac5ac9ab64a0cb0d1c0c78c0eb)⟩,
⟨1598809,1702163,128,(zZc 128 0x54905236a7852008685c186a37121dd3b0a4899404c929d3c0c99c3a281b22e6118b1a20b194c1c41d08484111e2859a1c6a2981a050195cd512574ec84076253150818805460c6034c584992a58f840aa8b83066819b08157230a402071a30686122942954515ac721430b300458c102)⟩,
⟨1702164,2031198,128,(zZc 128 0xd51b027450b2054b0550a40a44a387a85e802872480c8218d50143a794840ab18963c0461d0a4c3097474f151024f880814f345e4408f2044c071618477fd0fff2c7d0112e103c6760c2263e10b25142c6283a7838b3a7829a4288f8f2028a850c586aa66d16861e41533280593b0a14e1110c)⟩,
⟨2031199,2149105,128,(zZc 128 0x90c9a0c245131a1871b5440f9d8cb47b0461c3b46a203062c34302208c3864c6c8860f6ae8a1010f2b2c50b972c0c3307e2049a161458a16809275009089544c6962e18390229938a16a8c921a3440914503973064d10060cb8612a158c202563374ecb19341c4090e214094e710ca101)⟩,
⟨2149106,2270370,128,(zZc 128 0x2013a9220a1462e9e8c081481124283254494f2c7f00b910e0c9ea8a64f1f28551234806053202458c1a381032248e042a4491a311430750b62193a78a963e8051d1a38994606c3832084205384490b06895841c11c410678fa63a3470f40247ce6a4c70522b0fae3a5c8110c1821811a)⟩,
⟨2270371,2862654,128,(zZc 128 0x878b142c60f204848206909840a44913d5ad023302c2134c346b67260c922650190229079760d49137050f9d06102050a40527f82a20fe8d203350460d187888e1e143307ad1cba3e3590312643872454b1634a48b60c358ae3234b121a6c3142a70c23025882f0eb90851628f02410613512e)⟩,
⟨2862655,3004915,128,(zZc 128 0x110885223c812361da1d3cdd71b12a8985246c39c3ab978a16d9089485dc21224c5162ed1aa448553831e3880588ce46918680a92010b1a2634b981218bb672402053c7c307448d225b484b8f0a482870a183ba7e3060a1e894311654b19142da0d36717411010aaa56792904c9f56b154)⟩,
⟨3004916,3149017,128,(zZc 128 0x11cd851d088b30a90d8314050192a5931d20642130c1c3304e3030f2040d9c5b12298362861e0a96c331274d1d503c6b0623830432686a824dc1850c1cf07108ca181a1478648098ca02d41852c5c913102cb062308f8326510d85e851152c8d2173099b957c74b983cc590914cc3b2146)⟩,
⟨3149018,3295727,128,(zZc 128 0xa16ae326861d1a0c4099d552091239a3d18442c6326c2060c5d42d205c61c08248840420a92163052a5a1e353604c8a456b0e9e2a592a60e08c2514642d0166c0a1442503116081cc6a24b0f12d968d08142222224528262c18f0ae869706360291ea0d371611058ce0c3820828e9e157)⟩,
⟨3295728,3445543,128,(zZc 128 0x880a26a041a9b392a10e58a2340bca062c6471906b17b02a0d9350a1422028e520b047810c86183072c5dd2d5c24d952c6443c421011908693a806100ae8ef9690363cc090a191127af8b8b3cc48090c3c811244d0211860cbc62fa68a16903916085b47306ce1d343840f14643a6156)⟩,
⟨3445544,3599536,128,(zZc 128 0x842b46e401820c347365a08985081430710245103854b054e1821e5238994a8dc50c2e61b872854b07709c49848b4ed8b700ba67e153170814f0e42893b486198027ab8caa56b023d104058e2c289813e68401463830b183552348aca173065b17163069a1149f812274a152c7d002160)⟩,
⟨3599537,4221039,128,(zZc 128 0x878c28a440460524871025703106c79a37311886648402481939570e590e6e34618321823e92f9fc0520cf2750a5507064da41102653d7c25b9848b48962ed9cc24f38dc3889438914585f3fd117f144c783201c81b382451d3c4500726a19860ed9ba04ea030d062c602063cc191434738158)⟩,
⟨4221040,4393033,128,(zZc 128 0x2d83d142c3a04628312163470c065c70f2004a0d9544f051a0c892082d005108cc19945568c065040a5ec139036a0e8c146476abe64d030e3ff73067098507210a87a412a6208d2247e1215b2854b173048a821b0209c3a184d88e7868508543072044409142cb030f811991f22e88194)⟩,
⟨4393034,5133207,128,(zZc 128 0x2868e3e811b873a9c81123c10744a53295cbc40b801c39f608cc132a58c9a3671a471868c114ea148354bd8084e04528351440f12f94e217cff447fc21606210414c6ce2b581938474b488e22205d28309c8d40544132856011223c8121a38c890aa85892e60d8c343dd450c48a210a2da3a16a)⟩,
⟨5133208,5322346,128,(zZc 128 0x64310046d817303c80b3b829850e2020512d1abc210614310b0a2f0a1438c2592e8a6e289030e4858d1c3e54d183472a562048864cc3b01a388396cdde291228219142c50b18350206678fa0166178c1026a096e56b312e0c092265052286a04a6267c381040dd332c7d0214494a4c18b)⟩,
⟨5322347,5514493,128,(zZc 128 0xf4c9a62063490e184941840b98047c08206d928e2a583170a501864a30913c8b42a7505c595743ce8c1a387860c301e0661d28d346d1254c91b837c057b692102b6521080126b8889261c915141839e228849d3c298b26ad86911864d6ad62c287347d00d0b3878d665839e66383041b7)⟩,
⟨5514494,5710832,128,(zZc 128 0x64d1b3848d4b1828a3124a958a162940b52306ac0e3c20d5c5c4c068313fc94e9e78fba2264994449c8904c449163e7d731285cb1730151106ad93842fcab870e60199c18e44f407008b3a086041228b9e42892d68680f1502ace1d0c1d025c034da34894716574008b421c11c56505931c8)⟩,
⟨5710833,5910317,128,(zZc 128 0x39a921c3c88812204bc1494293101881f648c33e7e7858b2650a8a7c7d598690e2356d1d502423472a186ce887c3d4aa56b02ad5c14e13521838b34e97860434b0b189458c60c54190e26c5b58bd009140829a1620b8710718b21a1082f1418389142ce32664832112285a4143c5a01b5)⟩,
⟨5910318,6113972,128,(zZc 128 0x987378c2dea64e50a9632b8f837cdc19a066664d347e2254c4d2aa420818306b1aac3c54b3d084848d081532d8ca450b58306b30ae043b3c4d9210a3898f700538f780c58f2e610312c61ab66ec028f063da294464d14761c33e12b470c4268684262070f200d7153e15e3d7cfe0031b9)⟩,
⟨6113973,6321770,128,(zZc 128 0x5c093285d9163e80c430a28607428949208203345d1caa54c344090a88b330ab8fa05e4899433286370e889a66e1c3070c38f2190bd84912f9fc69228c2842245b20a34f8b7419bb66ee13a83670a9940350c0422408548953296c48b8f2a21016862059e2c6cc9a089082b1298a4f1db)⟩,
⟨6321771,6534208,128,(zZc 128 0x20494061c4882cb8fa51b51797301c3960e60d97306464c9ab1d5b1a3366d10da7903c2c50f20286a87634711207888312810ae5e994aa2a597b01ee9d8d912c60d9d4693308343de72548922650b1d1e58cda5e5c37cca7c4093474f1f408e72b1e4048113f8693f8e1e408ee66a551f1db)⟩,
⟨6534209,6750028,128,(zZc 128 0x11a3c873737a20c6e93d1a60693244ca155c6c28e0c514aa56e0b9912f1fc0264c205061c3073c7ca15808c8b2084c28b2678f8a08145bc3628b29343488760cda3920183880c1c4307f012832e7908c5048e8f0c61387403cd2b58c5918496452c4a902a13b197b06250a8a0864d1d1ef)⟩,
⟨6750029,6969510,128,(zZc 128 0x40828096baa3102ce010a651010410a965041a884a993a8563879060942ce0f3582348212952c65e1f38942ae0238f951ca08a5127812262b234f324491328685a71821715644493b121c40ae5e4b052aa0e8a164ca302e6ce1308e1cba82144b06a387c7ff94499dbc5aad62f7c847a21e0)⟩,
⟨6969511,8080377,128,(zZc 128 0xd4fa022e1c87f1e41b67a704042a419494c3c91934a55050428697142c290dffda08219142c42880adf8c045784d286ce032a5821d2ad9b884921ca3062c604a05b68b4c0cb9820aff449fcd0b0445327953470e093b088126951b57124ca411f54d1e4148b142d22954088920e990b6a752a8c1f6)⟩,
⟨8080378,8320275,128,(zZc 128 0x697a40a4c68e281888bc995342b62021d1cb1696160458c04c07255a48a152c5d52b64d562d24047214421024bed9b9a36913be0c9530b06a450d9d3e855b905109223c2a23218a942b517841636a290e94811102552ff96c39e3e813a80e3c9942a58dc632247861c3123f1c74f21221)⟩,
⟨8320276,8562958,128,(zZc 128 0x291ece2c0c87ed54d87c095395408d8126640888244ca1c7658bd6623088791244041e2cb1730c1e9137ff238da24690a883a9019406786a7505422b402c2981228dc2661821642b16a60e4440d12287215c6ce07103e93f4ea11433874f12778a6ce1f244281e1419d18b02912aba26721e)⟩,
⟨8562959,8809370,128,(zZc 128 0x28d9d1030083956574492b47346ad9b9e1228fa009136980531aa3387f14b1e3614388248923e8169022891b242885332c10903323d7316485d5134917cc5e9218a4054b986834d85610c4047116349c885bb822495850838dbc4a9a1b430fe93d30bd8212085125988c18f201489e21b)⟩,
⟨8809371,9058775,128,(zZc 128 0x100f902a982f6e2a491d4414121440c803847598a3a58ccc7a1101a191e421169746f340879006b128d2c282864ea17d0369cc09142c2205618389484d51732469ff0870e3c3a0221d123240c28e2c8959a22b57033cdc5c204ecb0b265061713819973c5032333bb7860f714a1237b08a22e)⟩,
⟨9058776,9312927,128,(zZc 128 0x2c98d183df0d4258d133e3140e5ec23ce63cb185750c41b38b12a51c3eb2126513bc521c58a24263199249322661b469223ee6138c9d881258c10326c6c4965171f40443971c3cd0d043c811387631f2834fa01ed048f20b4a8e1e409ba360f36fd55ca2b81265420eed6ba8aa96ae223)⟩,
⟨9312928,9571602,128,(zZc 128 0x111a80e113a856b06b8721429a60dc9920c7c307102d21124a8b8a4e1899e148c3a24718ba52c795ac2638b013a316c05e681c6a24e53d2a582892c5cb123e24913fd3522440914f01272e2b66d1668205309d4282eede3d182031b381d832973368a163030760325ae2e244093c483a9240)⟩,
⟨9571603,9834043,128,(zZc 128 0x743874085111404c9c238e4b984a9811c2aa5f153e8058b5c0959825163021631d711238704469068b18f9683224821f402c2a81aad6201229db47af9f8a167061d1834705300c50b08851237cfe04184fb59842b118622489c08280205063878d1c3e347b5766173011d98428819b244)⟩,
⟨9834044,10098851,128,(zZc 128 0x6ca96329809b1630318241fec57ad5d2e64f3c593a244bdf2b0e8a3922af8689046c307f5946841c64d1b388472a2e6108e326a65522205e2a34a38f2015537707d039142c60ff45d8812a1481862c918632e032f08178453244906065d0216c459174e58b854040a965d4df3b084c312240)⟩,
⟨10098852,10368125,128,(zZc 128 0x5ce0f9cecc8d1c19f057e617116ad8fac9329a87440af515620721449510bb13c88878b38f2e6206a61e10409061c4180c34395144481044a550b32154291758e5b082019a06b450b2855125206818f0e701916d2ae844228d9c3a7818b70e5d3ba10c19832311072a74f161064d2924e)⟩,
⟨10368126,10639979,128,(zZc 128 0x1029848ac89307f20cfe34d9c3a7ad6d0c1c374ea14a1544d20952c663090e7c4881c3c4b46ee17430a0c1941c5468b142c512e7fda1485ada0831056306ae0284d1b14f088e2610f861eb868e4a999c08258b21a4566a481045962e1ca15fdbcb1c6e3ce4a7a1918a16b168c20aa49c0ed8d82247)⟩,
⟨10639980,13842230,128,(zZc 128 0x34b981c6c587885cc451025a2370346824ee928b12f0615461da2c4e08e822248d3d70fcc061ea8a8e4640b36be7919058409ab24e9d94bff040a897f9c4a249152c7869160c4712c7f216fe719331c851071142995021c307a556b3b1e4110b4eb90940c7c488124c9ff58a1018091160e253346ce1f265)⟩,
⟨13842231,14155610,128,(zZc 128 0x1d62d2abff655ac066421578f43860ef01b184847963845e0ade2491a4a8868d443522f2248252b60c7dc0545f0b2a5a2792814319b8ec60e5ec02405a755e6d6a02e49e9d40f2075a1d1a6602fbd1e45f0af2096a8f57a630c43644284899346ce1d19625cc8f207512e60c9a085562d2a1)⟩,
⟨14155611,14475810,128,(zZc 128 0x5cc141074f19262db1b38747905cdd0171931681694c0912532a9e1e40f89244d125585cc105f42898322a43d04351231741689306491d100ab3599ec60d2afff355a62e6153f2319c835c74fce632a097300971646b451d85155152c90a832502995a8cdab6162c58c187d00c4a58bba288)⟩,
⟨14475811,14797036,128,(zZc 128 0x183b48611a35b0565cca6681be08298b2863c8041a387251039403e44bffd80e8b4298a88c4d15120cb01321644ba08529022c1184142c18418caaf26abee5d2c28c8660f5f1f1610a06568a35158f459c132889c7e3da410c1ca465eb57302a8448b685c1990e993a80610b983351387298)⟩,
⟨14797037,15123378,128,(zZc 128 0x3c746922d32b4c24564f2285b066d1ab82a4ca94142d2011e42e13d7f183470f2bdffac991249128a58b4512523069c3ec1892276178b54d4811244f061bd8d10a101138e7c7d6ae5f9ac811f4ac9e3446b69993e841249532d30285ac46a90822f1a5cca7518830670e832c1879174fef0b290)⟩,
⟨15123379,15454498,128,(zZc 128 0x6de4b993eb1f2297d144ff24b16962ea0f083274b9832c0e9456790ae0a1cae7fd5149c299912da39a4a429446902970e98a8910250209b38a88522031710259358ccc491a044c8a04b8aad12a15a042790312241e3d18204a64d5f9751c3d025282869c0f091a91512ca45370c8212b460d2bd)⟩,
⟨15454499,15788983,128,(zZc 128 0x59ffc9a7fbac2d90a25254b1710265210864d184661b3d4e58bf076b468c18387867cd5b2120f5f3f448c60d1c3c70f541c9b44cede510c695ac66f0c91246863d48108a22a3c48820444ce2e851050471e871e4151f40b57110b92ca35cc4e04a1ce5016ee0e96146c98316306b86cc60c22a9)⟩,
⟨15788984,16127172,128,(zZc 128 0xe4fa042892a62a586ba4691d8e2e20b102e6ce1d0c2450b483c705ad7f4693c4c790287c6f4427ced28e1889e3e721198ac92867c12481dd65a353a2049681044152cc18954c5d021062702b0a49cba3e81dbc56b16a82a24c8c200cf2b081652f60a4e1d2c18a8d06242a44a1839e2be)⟩,
⟨16127173,20807498,128,(zZc 128 0x8ac91630416165199c3aa021f1a3068ef1e5429185285126e06b98c45291941d9b4421c58c641dbd86a547aa22190b408314aa3ae8e733874f08799730abf211993418c8e023178e1e810a04650f17e7f040a8a3f8576f1e90270a296b7f76de6451a8042150c593368ddc397455f3f07b0a43fa02c0)⟩,
⟨20807499,21197862,128,(zZc 128 0x72f271e42bd2a658b982475c0d4a9872d482c7932856b49281165760308053e14c1e9b398864e704aa617d4290c2090e0aa4308bdcf81d71dcb0e57404bf15020c22a9a9885c0468422851043e805040ebd8085ee81233229a1bc525d88306458c3014f3119925a54c14adc966c50b317)⟩,
⟨21197863,21589713,128,(zZc 128 0x2c61708a17931e408a226891b81271d8e06c94aa961db371034f543b043b857195ba82315ac5a294243ebd50b2a106055c40bbb7809b15aee9d9c08126690c089c806441152ca552b78f62458cb4293159a784220c2b4068542082190c4269531bc50d0a2069c409285782136c864930a)⟩,
⟨21589714,21986565,128,(zZc 128 0x489942ab81988712394b956b4d1311e91244ca151d00eb558600913a78fd44d94b98323013c9e6821c3b31b85490613740b7571244fc61504cf132805a8e11538d07ed03afd1a421c7d1cd31582c93bc06d59a1a45b0e857d6ae62c99b432e052fb184184120c28590095a3143ea0e2f4)⟩,
⟨21986566,22387620,128,(zZc 128 0x28a03850c49c2c44531bd34923102eb59788d2250e21c0a369c3cc722c5062f3aa997ff2defe253220b0c5405f8ba891034cbbfc3365cc9a06e03bd16655fcb9ff8ac13c18464b44922661337708cb07563474606557ca2e6018472146ce4a9a8d276f0fa54c0c49b8c117b07a3d22520306886c5d38831f)⟩,
⟨22387621,22790472,128,(zZc 128 0x3879a445c6b4313a8d59c54b512044d1b245692f21d0b97f83808d4aa1a193a653c9da3485d824a35969f91a610f137ba840ac8c90239ad912e38a9e442c6919534414047cb172c64d1dc5242c2426c29c3a78fa04261099a7f9ae5d3b0a4830e2e54306105dd3bcc94f252a18fb64eb9ebe30d)⟩,
⟨22790473,23199082,128,(zZc 128 0x148ab318fa1978ca338b994692518150ac451441aa5dc4b67a40b0540c593368218b2662ccebf97c7f1cd8b8623284330e41d8c1a30b07a52d1ba324491a38a4ae64aacaae16bd8742e5fe233494eb169608346ca20bd6ae62675ff5940751cb7142e54b78f5f0c771a3c83644d9c3a78317311b68e32d)⟩,
⟨23199083,23611256,128,(zZc 128 0x3c70f60c591e4e1c1903ef8c926ee1dbc7e48994340d7153a54a2a26214860854b17306ce1d3c8059872e8fb09ae9dae287d39258b574eeaa9585f8cd999306531328b4d0ffd54298b860e143c85a4c5d20e11091952d83f2c60233688c8254c9c7421ead31790f0bb3fe204dd7e63274d89338)⟩,
⟨23611257,24027362,128,(zZc 128 0xd058b3e31b37167295336307dc6ae2217dff94ec1a64ea14aa06208923e50a862e58b9a37f2e6feb97852bf96bf8c34733dc609fd903267d021645c38812204d666d0c830e9adbe82691ff2dc62ede3d24546060e2e201428c713c8cc20c02851230e987863e808026a307e69a1083a8b194952cbd831341)⟩,
⟨24027363,24446581,128,(zZc 128 0x1017b062ca5922d42fe0a60c23e56a6f63204ca1c1e14f1f0e60f033516337335aea0990615bb9745060f216ae46044a348a4824224b579061c31a562868c290a1b826e5d1442647050884c193414e1d129235315a0c13f9a57f304fe387e246052860c55933685df5b148893f8d24f0c50a269432c)⟩,
⟨24446582,24870470,128,(zZc 128 0x3cd205644913244d9105e481b083098b23e8138d2648750eef07254cd5b373c81251a54ea6d2c5cc346a6b8792670b5430efea95ac5e6affef9b08151568ad502170e5d3b346d32750b6327743cd9c62183b420bcb9a8ff307fee1dbc8290238020879928d4d3bfdf4a2f16560cda126b2881718c4e9e33f)⟩,
⟨24870471,39065311,128,(zZc 128 0xb450808751fcacf8238ab418741fe8bff91221133770e470f1c98b9d3c7d02350ad61a5e993a82a20a10365c6a852a8aaa8e61d0902cd73178181c3385fe08102a2bff2654b64782b1171228c182858b1e6bbfcc1bf95183460d30396254288aa406fe0192a58d113ef1eb634dcda44a4089026a88277c1d494344)⟩,
⟨39065312,39603979,128,(zZc 128 0x6ddfca4a9730505222d2a6184d8b21e7a19e1ff371fec875e377fe162458c746233b5fe6d9fc39b54ad62d5cbc8180f40e75e585f1b52799b41e41ab66ee0291648cbba2a0c7e4b294d1b38903811d35207f8f64b84a763fe0d314513a852a819412452a6129ae7910103043e2e449190169f74fc81124e9dae3a1)⟩,
⟨39603980,40145725,128,(zZc 128 0xd0997313b8894894f23fbd76f1823cb7089d0c9e0271e2450b4070206a63068e23a07b564953458105332231c70f94bb5913cbff7c31da855bb897785437cc5a9c813671f02b4b060d535ecc266349946229f24d012ecaf058a7f0089f404cd9c3a78f9244321ca5cd52a616190863cc4f0bf9b47f3b1)⟩,
⟨40145726,40690490,128,(zZc 128 0x1415aca3092ee388fe69070ce0d5854859a879cfc4172c5ef0122acf28b369f8a0df0ddbf9e7b19aa41ca756b6c048af2c5cb1730e93a85ec0ac1183e32d1018b27511b1a246715ac5ad9b9e67f38cff8b3a418a8f831c49f96061c5850c1cf2bf9c2ff4c9d42b580e0216a78ffce09379fe6819f122048a16f1faa3b8)⟩,
⟨40690491,41241958,128,(zZc 128 0x6c22636729a82a1cc32861c6a44a994e6d2b06cc830982ba2d95952c5d10b98e4d9c7d444fe9e914a418947bc8e4168c1e7abfce1bff23f04518248258e28909a2ae2450dfc729fcb608e142863c7c98c1aa8c84702e1c4932a594b4852ce12295ac0b0616188c59045e6c8159ccc2860d083a13b9)⟩,
⟨41241959,41793017,128,(zZc 128 0x1c218d697d84e52d49aa366ce0320b57105ba22978914a4cda7b7ff0e239affebd8eecbc5511908fa02e622942a3672057163095b91ca882156229218e900c1c78e1fc8d8946905103aecd141c798850235f195a2058a1111d8e52f1fe43e834ea766c4063cbfe70dfc610227a1fd1990b5ec377176f413cd)⟩,
⟨41793018,42348043,128,(zZc 128 0x140401223db9a53a91bb179b4c87c541650d7a28f309d41934a552b580f077900cedff9bb7f0b72eaa0a761312ef1ebe7ec999f17fe61a2510c513414084468aa6c40939f8e4ffbe070c42c5b08892a348fab2c821c44254f6ffdf49c438915b24ad5cbc5084c5cf3bfb71356b49064029316285ac2a79cba3c4)⟩,
⟨42348044,42908585,128,(zZc 128 0x851231c3e2453c088e8512e2ce56b1e8717292a2932a5d8b369b9168d4f93ff5edb46a0e072ffc7204234fa3ff5adf570fc12cec8927a0492a7cbfce97f8e0dc0e93f922f311a43c6ffee18928e96a3f9f562d5cccb46760c3c893310ee395fe285965c446028ea97a25409057b166d3f38e0f1cd7f3e3ff6ee1d17f2454b5e3af)⟩,
⟨42908586,43470871,128,(zZc 128 0x16271ce7f4a703085ec19dc12fc5085c8f913e23600f4a3d8333f4ff7528a16b841e8ffcadca883a78504125468e2690f87ffd3dcfe6dffc351a4a5553401de5b6c5c4ba3cc4a9652e1cba2641c9f77f39ffee8f9f17fdae450b789e23ae686449947d04d4030dba7780eb716d87391aa8f3b1a7d7fcdebf9f6ff395ff61da7dcd45b83b4)⟩,
⟨43470872,44038344,128,(zZc 128 0x45f3f80aaca22329e9e18bcb980e7d9ff9a144e0bcf0c4898710d8b0710aaa81046630b2afe016bc73ffc8aa0ce4b103a49604aa68d9c3b0a4ba3ddffecfb34495603103fd1d2ff28ad0254c7cdfce53ff2b28511edff39afe7bbfce37fb11a78fa044f33b216bd81d3c247152a20f165a74f1498769fcfdbfcb6b020c202d7f3f3ca)⟩,
⟨44038345,44610554,128,(zZc 128 0x25503c40abb71c3f973206cd3e7f01f5d445cc9a5660c8c747b3fce67f9ffff3a9fe4c915448e7254cd3a881c8db1722448112456b0b4ac1f8817932e6765163b62409ee8e5451a3709485f4759fc3d84a99fa7b176f2132d9ba262e843770e44983268db063089a2ab589940cb421f3f4fe741fcb175c3c8913f9)⟩,
⟨44610555,50823144,128,(zZc 128 0x1a1377134d27c48c2069f41faa3e4c38828daae29e1c43a2e650d7fd187f2a1c6ac480aa9027806de3aefef9063c9d6851449752f56459356c31699f9644505eac3a830a55723a5ff68bb32e61a09265db0116341972c5cc199c942a764ded3b0cf25cc9af8135162858a16d9c8e1818205c00e1833e8)⟩,
⟨50823145,51437158,128,(zZc 128 0x1bc71c26c593368dca152ce1ca228084a7040c2a217fe21c9d6b6891fd0a2c2ad20c79864532044409bd7dd3d7d0e22a9f523c8bb786bf806dbb8163c7904a409aa408a986fcbd1930a1821b8d505e506c1c851f00b4f0c4e75c3e8fe883ffc8356b17b066d16377081fb1648c3073851bcc7a88ba1442)⟩,
⟨51437159,52054715,128,(zZc 128 0xe9ecc9f404b1f5ec7406a2091d045c60f810522750a64148f5849ca6247a257f632c6b03210f9226e094072fcd0c08b6a18bab0a51204d2254cad60398cda43888dda23ff8a4653b924899436d821a56b10ccae4450c43bfe7dbfc64e7aecc366ee325762789951e3879030502273ed0a102ef0e65434)⟩,
⟨52054716,52678548,128,(zZc 128 0x8abfd04ff8e1ef0882f080bfc41d5cbc811201838f455fe7fffd12788521c48b3269e4310f93228848722408a2b7fcbc0e615627b617ca40ab58b6d5bad5ca1550245348f209511410c8a14e27d0a23a90d3605cd8b3691a41d4e245183464808e498d993471458747a92c704b8561065e404fe70e9e5c2628e447)⟩,
⟨52678549,53307721,128,(zZc 128 0x511113c1512ce216953a956b57b166d450e45229c094c33912650470beeca97326b26742ab87ba09bd4cb0f5d08170156a9d15ffa027f54af46d244ca1a646712057fd164c9a448ff85ece56b278a174aa8e1e409cc56b049b249463e12749371981cb31834715a028d9b1a38e323ebd80aa52ddbc42c)⟩,
⟨53307722,53942817,128,(zZc 128 0xe86bb1c44816350d19ffefe1dc6ac94e5ebe3e44920516c7b23210fa042e1c962e62423492cc22243d731652c399346ce225a46c3f0e54b17306532462c84874260c8c456ffec3a2a7f76f2e9d4258b983b0832b458fe8ea861066d5d8098ad1b575c3974fe01f419104bfa22c5c988328b5fd00ffde46931ac448)⟩,
⟨53942818,118119350,128,(zZc 128 0x593d4aa70e0483086930eaa2c637a928ff9632e1d9c4e5fe08102040a8d3f973c41f900c0819040ddc3924d058126953278cacd37208028302596aa56a95c40e447852a58b962ee861930d4807486fe081518ffb4e6f0aaa6d13f810cb6e6ee388c202128c80879fcfdbfaa56b06cede50ac6365517ff88ee806b9462)⟩,
⟨118119351,119063884,128,(zZc 128 0x1021962fc38f271e6e756cdd3c7fa4aff244ca160ab165f28d5a352c5dc3931f90637bab5ecda50a94907c2a526a038d2fe92ebfb40c755060c7c38f70b10c389153c3f88d69d426fffaf4ea574f6fe965fd02757f92f47a767f117c68176489a44c164e6cee1ff06a64c1443d9dcd9cf2daf98be5694f0ff8d899e1c53d3fc54bd)⟩,
⟨119063885,120014339,128,(zZc 128 0x2c5292857875503ff1d3a87f392c4dfc01dd19a92dffa7dff4b7ff20b8556b080e9bd3db695947277ff9e82e8d84aafbc4b9018bda453f3fd9b496dfd407f884b4fe9e9fc1c56ee21570e3489022d09946aa848d269f7fd2ebffa4bffe7344f4e6fe05297fa44af81cb4c18d9164cda111e57c53fc953fda34309623f81dfc1566d0ec722c941b4d7)⟩,
⟨120014340,120970288,128,(zZc 128 0x1932944fdff6e525fff4ffff0598b18313d3ffb26d5b093a3dc099165b37715ca157c9d1fd28bfa2466871d14745a7f7f4a0fe746d6ae387dab7088f04b3fe50ae216a59491c204ba4a70ea164cda1916293cffa4f7f25babafb88430743cac89847d8cc1a6c4891f39b13aeba6942e5bd63123465c86977031e24502076ee124c5)⟩,
⟨120970289,121925802,128,(zZc 128 0x13c120c2e128a08bd83350dfe9530fc7928874c1d58c4ca2f738e3068e1f02090acfa5cc8c92dfc9a04218ba7fff497ff10967489db0856a05fd2cffac4edffc5e8a0c9e3fd273fdc4a9c7a837fbaa51a2106cd486ec033d28ede142c74f4f7d56b57d5ada205e949136c6449c84c874f09245d2a6c99a280bc39b38250a827f498)⟩,
⟨121925803,122884027,128,(zZc 128 0x50327a7f4a5fea15fe78656b1ea63c4d99e507549e3fc38a887f4cdfea23fe8f64e25cb1647db0f2062b8df80c4f1e5cc91328f8fb4643faf60d8c921fd7d8315ba8097a7bb7a69008e79906c9c0dc949fc2b5fc995fd6072e3460d94c782647f50ffeedfa8a83e4991390d0a82442da9733b892e5945cf3ea1c45a9ca9b507)⟩,
⟨122884028,123848420,128,(zZc 128 0x58ba8d7f574690d065b9255ff507fe2f9cfa1469343bad72f60c5933b89168dcc989fd427fc75e4c5a887fd67d0591aa25fca2617f46912962e58b98330831d3d188265ff4cf8ec790cda491ca15fc725f7f2856955ac94927bff494fe1031076683aa7af951502d4eb876f1f963f2124d9cbc29c0cede5c4c0fea0ffd303f9bc997367510ffae365515)⟩,
⟨123848421,224264269,128,(zZc 128 0x81020408151d7f90fc2061a1502f60c544ffa53ff18345a8dff4c0ff092a68aa1494c4b53f3fa58ff401099394b4e1d948b1e49e14f915cbd83164cda6086ea1c4ae0df4d1e4143ffd94d9fee82cec4951fd5019b3a9a8f7f4c6d9cd9c5c6a97cfe041843509388f2ddc3edca9995e12f3fae0855c8a16c18b2674822b568090e4f6)⟩,
⟨224264270,252878934,128,(zZc 128 0x158425574fea43fd4ac8ffd62258c9934d187f00e2aceb0dfd497fd2ab5acacdff798e0942a3460d183274130f5f3f8102786577fea4dfe22322b1dfedbb599ff643aeba4d23804c14fff902242e3b0c2208e8c859ac9ff3269537ff67ca79ffa193a787848f213510cfe01757bffed3b66e4502a724c915bd8710a1ed0fa0f7f3efeca2842bcffa41)⟩,
⟨252878935,254269706,128,(zZc 128 0x495ac0c450a559efea55fcd2caff527ffd154bf8e8c75626b60c20b1ab1bfd4e3fb872b160ffa9dffa80f2ac5a58bae5f80803095e245d4c096d0c61d8d58cfea8dfc732577fea5ffd667feb3a953071e3fb18b2ae9fd4aff868ca62a81a183ac47f53cfeb13fdbb1b3480d723b3794117157bff83d8f2045f4637e1ea71fd63683224eca2e5d594c9d409296addc552)⟩,
⟨254269707,255660702,128,(zZc 128 0xa49ffd46530fe2770216e5765591fea47fc6423245c91244ca3a76b33fd52bfac7fff2341a87af8b9824ae7fd4a7fab4ff523fea27b83b020b6a37b0d6af62ead37f6eaddfd49bfce29bf80b6eb566ffab58aa1fcf4e4fa9517f9fddbf83f619736b5a5fea87fd652552fec99b46ad0408264a39048812a6af62c942b71cfc8e6ce2f58efe6e7bf80519a11835667faa9ff59a)⟩,
⟨255660703,257057828,128,(zZc 128 0xe09f63fbc62cbff535ffaa686610452ccff53fff42be456b033b10504ae0b3c60d50a550a78f518fc18482ceff66d4d4fa1bf879f43cc31421d32c37f392c68e55cfe89c39592fe09513fc8582fea67fd60b72b55fc317313c09874f43abe56c446ae35683f82e2b572ff4e182997f2c29b10420caa6582cd8692f8941114a295850cb0c588)⟩,
⟨257057829,258457753,128,(zZc 128 0x408ac57ffb7c83032b6f053a0d65ffe9090615d114a98a3ab4ffd58bf8e489633342387f0626d4b8b1efe3f08b0ab01b8f20e893f78d683d657fa947f0e4491528b45fd537f95811e044a38bbc48b197b00e454265099507f9d5ad8e9e58cfea97fcbad67f54efe70d2c76f1ebe09382aac7f5a4fea45fc4982449ee609f654b99469307a7d66ff8755c)⟩,
⟨258457754,259863552,128,(zZc 128 0x124307d805dc55aeff0c4eceabc952a752a9770e56dbfcd0ba75410f6068eb7517b0aab5bfd3a80525cce66d27d03644f44d6dac9c3afa0c286896a3fad330d757333132b67f44912f6ab056bbfa7174ea57b166d5bb8dd42c77f53aff8b2ad4ff52efee54aa5a408905a5fea6dff84706795bbfac5bc3cfa2ff9523fcc562feb45ff79d18b47fd4bffa959e)⟩,
⟨259863553,261274966,128,(zZc 128 0xb77ff79932b7bff08d3668754581feb83fe5bf8090e2b9ff1c3d6d7faba5ad063d8ecdad77f47d54298cf95837a78f9e3f006a174113e456dfec8c3975195b7fe6cfa08c256dfe60eadeff539ff9c722469089fd5ad6c7fa9bff263cb934ca4a28405afe060acbfd6effab2ff5bfff759ad77f53bfe12a2b2ff543d59022408ba776ada85a0fea99fcb9833428d8b36afe058d)⟩,
⟨261274967,262687989,128,(zZc 128 0xf1eadeff9e33663a2a932751068032a74f16765951d9798e892e28b2f4c9d6effaac7f69f32d46fa49135c0ff0566ffaa87f1e4c9155c3fea63ff1e4960e664548fe66c59b4b0bfd4d3f943451e457250aadfff9a11677faacff2ba37b812f954a0c8512a97f164e85128285d6587fea5bfcb173065703faa57f56b1219367301ff64864e9f813710c11fadd7f546)⟩,
⟨262687990,264104373,128,(zZc 128 0x1f448f4c9dd188710cbd7d0d9568a15326589fea89ffb8a5bcffad3f4eae0ddab63959226b91fd5bff942a58bae5ffcfb9ed2d69868530bb78c8d7f06350a4820597f06385170391c3c6d0a3aa6ce7649683febeab238e1e416ebfab1ff56b05ada7f548fe59d14209c3862694710543d5908916465cda756bd8d5099e45996759e)⟩,
⟨264104374,265523163,128,(zZc 128 0x1122c68f229f059efeaa5fde2822b3bfd537fac0a6e97d2068d9c5b5feab7fd733fe75bffeab5fca152c6ce0a80b41fd4aaaff9ab8dfd527fb20cb32e613d957ff92b92d294846e0d02e7c6340834bf85b4c41f5c6ff6c6c95c8ff66d5b12a542954b4e6883a8add16b73fd5abfb214be00c56845da7cdf1e4462675f52b97fd5c3faddff570fe79a895c1feabfff71b2ab88ce570)⟩,
⟨265523164,266951165,128,(zZc 128 0x1c1cbaea58c983268faed7f599febbdfd959b4b01fd733fdd2e3561308b7fffaabdd5c31f2045747fac5ff5d4feb17fd757fab6ff5d7feb25fd76ffb952a9d5b126842dcff548fe55e1f92b99fd4fbfae14bb3d21ad47d4ab5abd8bab17b062c9b49940c237b8d072b87fc946d2b93598887570bab87f6ce4b17308502e3ff20acbfd7ae47f577fe1c40916f9225105598e1f7821f5ac)⟩,
⟨266951166,268381988,128,(zZc 128 0x10afaebff54dfebb5fd5affaedff598fe7052e4ff73e4faefff589febc1fd663fa4952fc18227e8d240b25fea1b08f5f3f5d8feb2bfd76bfacaff58b5773fb13f05126a5b45ae7ff541fed31a0439a0c2d3aa6a091cc548dbb83593a78fdcbebbffe3c857dfc65793d520115c8135d4feb05fd757ff910ddc3974f5f3f68dd1235deff4ea7332681f682844383ef5f20aa99eee599)⟩,
⟨268381989,269816889,128,(zZc 128 0x1494652abbbfd4c3fb75befeac3fc32e37f549fe5282348b5c942ae9d942af9f963b49703fabd7f2c5d42970ba797b1d95dffe61e356bffab6ff2857871e5d6b197473c942b1a3aed7f57bfe443407d352a14418e8b142cc983260caf0ff59efebc5fcf2c7ff5d6fed421188b2bfd763fd92e58944b6b4e6ee4abffdebe0f4ea087e76b573c8ef2b1e39733ffb524a2c65b2)⟩,
⟨269816890,271258590,128,(zZc 128 0x6188aa4d642b87114ca6adb3e86e8d2382255f44583febcffd647faf4ff3eb3ffca961c41bc691d59132979663fe4218c88bdd4696f18bbbfc8ad0ff5cbc811244fd55513ff2d5ff8cf94841a3913f988e88ed1a576bfdb255c6b872e822f60b89fd5b3f922650a2e9ff568fe342ae57f563febabff8f2dab35fc92ebff558fe448220ab675124ca02d17f5e5feb45fd7a7fe95d1)⟩,
⟨271258591,272703360,128,(zZc 128 0x105429306562eeffaa0aba4d466e8c47da28d5d9feb25fe30c218d00a76405084a994aa50c01e7d0bc747182070c1a3503209bea1808ed743fa967f8d857b3fd74654b1d38907aed7f56dfed45e0c2906108a4a8255cbfeae7fddfa5ede5311ee2aaf67f595ff481b16459f89d54472e87fe66d763fd53aa470a5dafff4e9e5c3fea83fc4cc6258bb15ed)⟩,
⟨272703361,274148755,128,(zZc 128 0x69bdd60c57cffac5ff5f5feb4dfcb19eddde0cbcb4dfd72f5e8febee881c18e9e3ebdffd547fca18b4dfc7af97f5acfeea2319f429b0ad1636b5ebff8713b793e4ca1b2464c9abd1fcc6766bd3fc12144b37fde3f5f5feb4bfcc4862c8f993483a2c67f5dcff9e62caff0a79aca3ea1335924860d3c6a5a85250bd206b9dfd627f8e8dcd7abffb59aff38dc15ebff9703d5ea1c955f0)⟩,
⟨274148756,275598942,128,(zZc 128 0xc8ec90acbc3b86b22a34895338932a5a494b71fd7e7fac07f237d7effadc7f2d797e65a7febe5fd69ffaf9ff59bfe32b397eb977bfac4ff46bedfe9b72b51bf25b1fe51d3b2ebf9fd307971f20f219470fe1c52255f5ffd5767fd3c2a57e3fabe7f325d52b5992bd8f2bdffd69ffc01318eb3157bdaf2ff581fe489c85d1ff9c4a30a6963a59ffebd3fe2b55ce4b2b58b7b77f17c4185d4)⟩,
⟨275598943,277051234,128,(zZc 128 0x8899478896c7fb007f9aad63e5b1ff71d93281ce1d322771556b7857550e22b1635e3d5fefeb0bfc942871237bf9035d13424f2f5f3feb15fd7fc27755226085eb8cb9b3b8126d7dbfd19fa17ad3c82d1d3cb3ffd7e7f99c2e472f9ff6a94fa520469280ac298a5d1feaedfe9d4aa412068ccd0a262c9a04b66c9922650a942058a3b5f5)⟩,
⟨277051235,278503568,128,(zZc 128 0xb4bfc4afaff5b1fec863692bd1fd643f8c361774dcfa209a82784872b832b04ffc2857cffaccff5e5feb2dfc62f77f7ab2dfce6aba2135781065174a45229881fe2d57f5f7ff9d3924b7a5f4522aab84a1468c3ebfffd6e7fce2e550a256c0dfd60bf9e6ea57abffb2e5540b34ebefeb6551397583b925e4feb27fd803fac9ff2cbf3fda9d4bebd883abf5fd667ffe5b1febf7fd03bf2b83295f7)⟩,
⟨278503569,279965109,128,(zZc 128 0xbde3d60afeb27fcd1b60dfeb81fea05a9dd41b0a19b2edff569fe205a8bc850a93a4089e11c96effb04ff5a0fec15fd697fb06ff5b9fec23fc20280b2dfeb111251767fabcffad5d80bf8b5b6fe6e851a556b132966d5b3064d1b39611ab90e44a25e7feb23fc4fc1a0b8aa56b16b46b8b4962e60cee9731d99c4d9f1d5a2fe9d43a3914fe0dfc1dbf601ff7449f790cc1b60a)⟩,
⟨279965110,281432333,128,(zZc 128 0x12654d64cda745bdfec09fd69ffc1347cf2140c0ffc4adcff0cbfbfe2943655bead7b36ee9e14cf0e6a95b6281c2baf7730b0bff8a5ec5b201b157a4cd7b012e7c79f5f6f254d87165ccbbdff8d50f3021d6ad91d6d2994eedfc10a27a7da2742b97b062c99d4ab5adb08ff5d0ff40a860e47b67b9448c2c1b41c1850fc415ed)⟩,
⟨281432334,282898267,128,(zZc 128 0xaa896611feb6d0f5b3ffe96e7f8d1cbd84bfad47f1ec15fd72bf952c5f63730c33ccccb69fd86ffae2ff380d59227122d23e7d07cc6c3d9226c27fd693fe4cb998a25a4481160cfeae1fe833124e1438914b17611ff4ec8e1ec11fdbad87f5902a9974d80aab8756aff92265151b390a1a92ec21fec9f40997ab34bcbb0a7f5cdff224ca0a96c072696767d1a4b300ff57c)⟩,
⟨282898268,384129766,128,(zZc 128 0xd29fd8dffa040d603e1afd2a1448da2bfb127fe4ad6322ffa14536ede96a07667fe08102a42ff7560d1a4d72f9d80dc572c2dfe68823367124eec80eb166803f3eacdafac18be323472a08f473067feb4c7b86cbadfd85ffc7918da36f2c21fd533fafb97f0617d0610c2a183d68285a155ec18b0a7fc23c83027f5a1fec2ffd637fa262c998d60efeb6bfca94610)⟩,
⟨384129767,385847332,128,(zZc 128 0x1f33a2e2995ac5ed35fd6ae275ec2144531f6694703167f8106129683fec67fe640fa477152cfe053f51deaa066d2023ad05fe4e3c8eead6af618256e8ad35ebdbcaa0f2b9b4c7f025ccba308e9d4aad0bfd0a237bc421183201935045fca0c45fed325ff78b943d4fe190bf8e41896ab6856ad6ae41e3337f7ec83fc78ed94df3c63e)⟩,
⟨385847333,387571785,128,(zZc 128 0x1224b4eff623fed41fd8a3fac35531e48e9d429c18712d288cbb46ffe776f5f489d329541c499346de3f69efecbdfd1254de8fa14bc193bfb487f973218692d25fd93bfb49ff50c75fda33f8f76558b4aff64efe58b9832d35fd943fb4eff932a1b7ac0e38a178910376f37f08336751694fe339eb244ca152c5ec6369efe0ec98394c3b39ff12b5e3187f5f49c8846891b49ff64e)⟩,
⟨387571786,389299869,128,(zZc 128 0x962c6f4c8ffd4ca685fec75fe53368cfff438667afec75fd3274c144b497f629fe5da7ffb2d7f78fda8ffb2d7f6a4ff9d9152c5da07fd7eff995bffcfab08b8aad35fd95bfb4dffba53e152cc7bfce9c3f3108b188a9a44ef20042a5a75d7688437695fec71fdd4289e7d31bff70e4d1b74ef165cda756dddcd726401cf8338b5a37fb137f7ea171ba2387a046891942b70a81678)⟩,
⟨389299870,391031191,128,(zZc 128 0x1e9bb8fad57fe3a586894296a2ff352a44a3878e1fd2db1fc43a8e1420d0f686fec5dfd6ae1019a03fb3649fed13fd927ff804b57613a732657da9913f9c3a709348fffa2b39c3fb0e931647871d413331a7f6a0fec69fda8bfb1bffb166d5bb97510a1668d9f40878254dc5021448d1666210e4126521434472994d817efeb771983fb517f12475b527f64f)⟩,
⟨391031192,392768166,128,(zZc 128 0x1406ad5c1dfb5affa24c8b66feaf8922e1c8d542499284167b527fee34bd47f5f873e9dfc79f52e61d82d4ffeacb986c4d748144962e297904c391c4de58d9a36d69fd89ffb2c3899c32854b34eff1b45fe67d1c4ce64efe4fc792858bbe7e54b1bc18ed0608647232e58bb537fb655abc55ccb983c7ee351cb0f32eff69e)⟩,
⟨392768167,394506088,128,(zZc 128 0x59b4466efed6ffeaaee2790f6c5e42706fefe3387f6b0ff2e4aa270e2346ad83d3a8cd49964cda353874f1fa0d13d2664fe3086cdbb92b91e395b587ff7f1f8d5ff9bb882338f2eaf3e32f7f15e17d31449a77fb277f517d824480e3af1c3ff5bb8ce3fda08396fc7b74edadffe121382636a3fe718d7fda663fe309131ad5bfd8fff8b7f2a7946a7)⟩,
⟨394506089,396251614,128,(zZc 128 0xe19effb60ff67bffd9bb88f20f8b657f061c4529ac295196ffa1f5ede2eaf60949424daebfcb4256b311e6ce1f6c2fe6289dd5f623116d51fd91ff9f4a51ab3ff7eb0a1c4404e9aa5660ce0c7329ec14f24c76b2ff9c58a169e52e1badad7fb18ffaf635b66e5dae7fd942b57316bcff6ee43b351fc0ae9880477dbb9226f829caad69fe9de669)⟩,
⟨396251615,545265016,128,(zZc 128 0x15dbebf90607a04b265d4ba27f6fafee8bfdb7ffac5ab84f66faff4a9d4af603b373efe08102a46ff8713d6b2ff74699947baf6b771bb11ed79fd8abfe8d3a85a57250ad4aa58bd8b3d24aeb2d89fd91ff99166849f6b8fecebfdae7febad1e4731c3fb0dc0caffda63c994a0e88d5a9bfb2eff3874e35b7f66cda4ffb28ff34d43fd91bf90232808d30a88dbb91d3926b3ffc5fb5eff67b)⟩,
⟨545265017,547318368,128,(zZc 128 0xe95ff886b2e9bfdbabfea46ad624dbbb8f2ebd98ba76f0da31aa9c3867f6c7fe8c88b746fed9dfdd23fb75ffc00e49308ede179dddd3ffb75ff751fec4fad9071f846cfce13b368a5d73dff2d3844adb04d10e3ffdb1bfdcbae99fdb63fba7ff6e1ff79b6f488b63747f36b168b6420ab987f6e6fe55cd7fb62ff13835df54b4b6e92eca172c5cc196cddd3bfb687f2e60c859934890739)⟩,
⟨547318369,549377557,128,(zZc 128 0xe9ebce4e0bfdd2bfc7a2d664d9c74f05665cb3a27f6edfe41a952cd90e6cfa2ad637ece1d3dc9fd33c3bc2f263d02d2019ebe7f4821f6ea95debf59c8ffc76fdfe6a24510399ba9ff6fdff8b3e8d7b1c93fefacdc7fd4133a3ee2f7197339d8d68952c5e4499420fec5fce347912de3f4c2870fd4dc3accae91fdb37f996e30689741)⟩,
⟨549377558,551439493,128,(zZc 128 0x3878e4ce63ffdac66e27fcb4460869d420c59b48994d073d7f0613c851242ca6c38e7f6d6fee85fded4663dc2ffbaa7f70bfeeabfeab72114bd6aff0291ceeb5fdf186d2fe8a6142a64d3957f6c8fee21fca1e3f41cab58e7bfdbd3fabc87d6ba4ff6f4febf404a274e54721fedbfff163c87d09226e9bfc4373ff26e9ffdba4707feea1fcd9cba7cbba97fa3ecbbaa7f6e1fe7aedebeeb1fef8973d)⟩,
⟨551439494,553506502,128,(zZc 128 0x1a580d901a0b1b56cc193067061eddee4e711ff89a07711fe49d43ffc6cffe4d6ae28bc9ae5eeb9fefe0e269cf7fb7aff7f02096c184a962eec3fdc47fccf4e05fc79c5473191758ff9dcdbffdbd09b87f9375aff87be6e4dcbfda166b59bb832a5559b585d9bfb56c199895511bf7f928579bf7f9f26eb1fdb2ffbd74fff370bad7fba31998750ff0dbf7ff8fa792bb2ffe29a0381ff754)⟩,
⟨553506503,555571270,128,(zZc 128 0x797bc8b0e24664e13fd97a276746948f5d63fa598e07fc6ee0939c03fac5ab85252ac189675bffa58bb3ff714feeabfdc03fb8c4bc5f8700fe9d42975efedc9fd78e750fe99bc3f8d4b592386ff764fee1bfdd97fb747f766feeeedea089bcbfd8326ac8d754fedabfdd57fb667f88e4ccf64cd4047af9fb06250abb1ff700fe6143a2ff700feecffd9b4d6ea5fd6b39a47917ad15ebe2ecc78f9936720727)⟩,
⟨555571271,557648054,128,(zZc 128 0x9a965cd9f4586feffaa0c7907888f04c44b8a6408be1025fc083085372eeddfdc63fbb9ff9cde3fdd93fb8e7f765ffd462422ede603295c0471afe4c922c53e87919d83b8e7f768fee09fddabfb717f3896a2175aff8e5baaff874c790ec88c3827f19b92a67e9503550fe0418551c4ffc48b1a3983268eb8c561bd7f93503d659189ed196ce4dfdb7ffa980b11cb765)⟩,
⟨557648055,559724747,128,(zZc 128 0x1d7b3877f10e9dfdb4ffaebb7afe074e47fc73b07f6f6fe1c476714feeedfdc53fbbcff865b7dcba1e119f9661a014d5daffe66f5fe35db7fb7e7f75ffedf9fddcbfbb73e776f3875ddbfed79871633cea5fc23837fbc29da2727fe8ab436bc0ccb765fee5bae5e3cad6b2ee7fdc6bfbba7fc388ecd9c4dccffb79ff607abd8b2298198dd5225742586376cfee4bfddbbfb807f2854b17306db3975f0fd1753)⟩,
⟨559724748,561806725,128,(zZc 128 0x1444bb3ff6ecfe2afe0c6790a046e8568ae6dd93fb83ff753ff3cfe750ebffdacd9df7f01c793297775fe128d216e6bfe851a41cbb368d5021715050442a5501b2eddff7aa86edffdcabfbb8ff72afeee5fd438b7f1a315ac75eff956bb2ff6d8fe78e0a9b71d3ffe94b0682a72e95d1a49d42c72efed93fddc7fb917f7c2773f801ee9b763fee15fdddffb7f7f779fee2dfde3aeff6e0fe218193f8a58d766)⟩,
⟨561806726,563895052,128,(zZc 128 0x1195938b701bb3e4b239bff1c3ddeff91740fedcffd758e25cc3e117f063912f43369583391ff76cff250bc3ae97cfa145dbbfdf10f0a391ff766fee47fc992771fee3ffca152a58bbbfffb369cf3fbc17f5a143daf3e8ac995e7d16b6d5327777fee0bfd3a81165de7fb070afe79d7ffb6e7f54ae74fa144e1da95d02345403ba6ff6d4feeabfdbabfb7715e333760fede3fdd87fb78ffcb9b49a76b)⟩,
⟨563895053,565986025,128,(zZc 128 0x12653aeff6f4ff2e60458e8dfda356cddc3b78afee8dfde3ff853ea87be72dff63c382ff6aefdfdce7fae6c14353777fee25fd1226adacbc1ff7275d17fc086f0ffdbabfbc7ff72e90b92cce64d6855db3ffd9f0ddf7fb7cff0d4ea3176efe7dcd3f952ceeffdc33f921cede1bfb8d7f8c80988f896fbb27f6f1ff81cebff64d368d25e44930a752afeb369cfff962ef03fdc47fc68e70e9e25cb991804ca0575a)⟩,
⟨565986026,568084897,128,(zZc 128 0xf09fdc93fa144ed7fdc4ffa44b1138926f0ffdb2bfbc57f6ddfe69dfffd1ebdbda24691e03fb80ff503f239b7f80ec3ffda751c5e0fffd775fee39fca3bd7f4ce39fc5ab283052d788fee53fde27f85e2c59095556b59b575329793ff02abf76bffce3c3779ffd1b6bf85b79a4f6ab59ce7faeddbf839b7f2ef0dfeea53268dbc4ff6edffcd0cca34aad6ece59fd87c6b6c68f9cc5905723d60fc0f5f61773)⟩,
⟨568084898,570180848,128,(zZc 128 0x2199e3ffa8025b664a018d0fa13f2a5bcbff728fea871cbd98c3827f54ad606e1f469778dfee77fc43138d1a9d68d7b77c8366457685e57fba9ff796feea7fde63fc112ef3fdcbffbc37f78a738d13d9cd3fbc5ffef52afa734fef1ffdd1bf9e3f306ac75cfedcdfc83bdff72ffe9b7f06e3f551778fee0dfd58ff0d1cbff91787ffcd03fd4cef39fff42e17fe93e37f5f0c155d4244a91dc7fb75ff763)⟩,
⟨570180849,572284985,128,(zZc 128 0x790a2794ff455bc3ff712fe79b275af13fdbf7f9914eaad618c597964eabd8b25175b2c5e651388f56a739fef25ffd9b3b5383997f09fa5cfeddccbcaff876c8116c659bcb7f6fcfe6091378cfef6ddcbb7b0e2d3c9d9ffb887f3af5e43fba67f3430c3f792fee99fde4ffba67fb9e9ca7fbb9ff729fe67a4d8ef0ffdc37f9bfcfd19d3c9129d799fee77fe40b26993bc67f3ae77fcbe2caf21fdc47ff8755)⟩,
⟨572284986,574386756,128,(zZc 128 0x10be3927ffc4b7c179bfee49fd045a410606aa54b107da5e8ffb8e7f290de9fff7cfc27d0461dd93fb8b7f16eadfc8a257bcdff75bfef39fc5b0749fef3dfdd6ffd60f79d27fbc5ff7af9d27fc28fe2d7545006d5acea1fde5bf8de235e5ffe9d43afe02f84bbc97f749fe3e851204de7bfb8bff788fee8ffde83fba3ff8435e27f8a9e5de9478bffe9b8ffa7753fede7fc89278effc5f90702a99099f1cb7fbbdff72dfe60d2c770)⟩,
⟨574386757,576504542,128,(zZc 128 0xe5d3caaa994643b772274efef41fc9e564cd5ac3cd6e3b57f98df3fc3e6752fec9af412d5ba0428942942891a454445bcaffa6e5d5379dfe55cf3fa349b3eaf7a0ffcfa4536f13ff4fd90f01fdc93fa865d7b797a8feecbfde3f7abfeb4fbc67f9f4dd27fd8b39a3c8cec18f8ae891da7a528d262ca9d40c232e68224ebc1452eecdf5aca81583089798)⟩,
⟨576504543,578617556,128,(zZc 128 0x720bc87f18e55fc9c21e7ff4f87e3c96244cbfe3671dc3fbd8ff38bdf93448ca2078bfee85fcfd64e503cd9cb46bceff74efef3dfd9152ce6bfdeabfc6712fe41e63fb947f4664d1dc18711f790fee1dfc444c38b1e4568500f4fd835553ebd98a0eebfdc9ffac20f19ff1e4731ff5a9076736734def93c20a4a7bc77f713ff705bf5dacc19306572f34f39fdeaf4e75a357ad)⟩,
⟨578617557,580729943,128,(zZc 128 0x1ab5fac8e83fc9b062f65fdc97fbd0ffd3ab59566c9bbdbff759fed06b5b0e5e73fb88ff1a09d7ff90b9efe2057cd73cc7f73bfe2c6bd2cd06bc9ff72afe41a5b7b4feee1fce1034f29fdc77f97b36ad92c58c93cd7f6effef0dc63a35ed4ab5abbd87f736fe68de2223f49a71316a6768fedf1fd5ac77ffee71fe77d7d109bf44cb8937acfedcfff163d9bf864746ff295bb7b4feeb7fde77fd71af1dfdb4ffc0788)⟩,
⟨580729944,582846517,128,(zZc 128 0x79c8e18f4ffdd4bf9a7e3159289da3c8752fef3bfdd4bfcaf4add4bfa58cf1ffdd2ff8c91245bd5ff734fe99df7fb8d7f51b1d3ffbd67f739ff2654b283af3bbff6039e6bfbabff4ef5ffdd2bfbd87f32eaffe105932a77471dfe0c2bcc7ff2b5706bb79fe8770ffab6ee0755eb3fed48949a9203333b6ff98b5f270eb5ec7fbb77f7b2fe44971f4fc25ffd15293a55da37b4beb06d7b353a0ff66f5bfdc83fe877a)⟩,
⟨582846518,584964110,128,(zZc 128 0xda3bd67f4b0c28ca4c49cb1a892bde7f75dfef7bfdd9ffbe07ff2d9f27c790f8b16e16956d25b500a47d8fa43de63f9772dfef4dfc63dc2a5f41851df07fd1c625eb7ffd4a76d0554edffc58a16e9dbc8155d3b4af71fdd3ffbd57f7f4d20a82f79fdff47eefbfdcd7f8da8ee41776f5bfdc2ff90d4e71fd0bd7ff75efef61fcc855c29d4bfbc1394c0e7abff8f22480e65fe116968d134781)⟩,
⟨584964111,587089370,128,(zZc 128 0xf7dfce057ef21fdd07fab684e5cc9b3a8fa5f985ab28a503f32f69fdc0ffbb77f7bafeeddff453a9ac73e2ed5b18552c468771fe5cc19346d93d6ff746fef73fd7b00681d77f9a3d69d97ffcfa31eabff17d29d27fea425c3888d1db9459f9d83f9636f8bfd1b675cfef51fdd73fb7a7f786fee83fc40a7a4feddd87fbd9ffe0e53fe35bb97f01f41871098a5d62d5cc8534772fee63fc7617b1fee8ffd040782)⟩,
⟨587089371,589219328,128,(zZc 128 0x144b9633e3dbe326a4e46dcfa03aa75e4853061334cc18984d4c3b164cda50782fee71fcc377c7feef9fdf2ffbbe7f5499396d0ef9fdc77fa9556c48af55c43d27f739fef04a982cb601a349dd3fbe27fa69d3fc788fef91fddd3ff678a5501774fe163497bcfedcdfd70999d502c55dfc2b2ea85bcc7f72bffb777178f5f458cf1e2bfb9aff105cc3d07f722ff3e74fa0ecff2784)⟩,
⟨589219329,591357407,128,(zZc 128 0x7df1bfacae1eb8f1d68c3c3ff7c9fef0ffdf2bf8d8ba5f33fb9eff71e9dd3f9b3875f47fba97fa566d3d57f32bedb0267c8be27f4a943af76f353165dd06876bffdbbf8f658b98bd7f04b7823da246fa7fcb8864f5f3bdff71bfe9665b7a3feebbfdf0ffbaeff2dcb9942af79fd99542ba697e024fa09f4057b6d9bef63e81a9527f37f00799d1bf8610226be27fd29e7a67b3)⟩,
⟨591357408,593495473,128,(zZc 128 0x25403a08573bcff7c1feecdfdf5ffebaad0cbf48306c20b3b7f0784fec18d2a9a5ebe7fb835d448d236e6fa3fddc3fd2a6fa7fddc3fbea7f789fefaffddc3fbec7f789fefb3fd69f4380b3c37f74ee427fcef7fda35e4f07fdf3bfe57b6feec5fce0c1a68a4de91e47bf9f7f2d9081d8c4b598b770c9df7fbe4ff749fe91ee3fbb57f4a52020ebdbcfa9f43ebe8ff77dfefa5fde4bfbe9ff792fefa9fd73bdff7c4fecddd3f927ac)⟩,
⟨593495474,595642684,128,(zZc 128 0x2de23fbe9ff73afebd4115650868d3a9cbf1db278ee841dbbfbecff4b5530d6260c9825f1e23fbeeff788fefc3fe0299775f4bf8aaaf51feda2784fea14bc33a1e13f9964f7dfddf7f997ccbf3b0ff3449f0ffbc17f6cddc0b14f5f70788fef9bfde23fbe77f247d063b185abe8ff96f5dff5cccaf19fdd27fe737dbc9ed5acefc1354e9c3ef1fc0c4cc9b7e556b315a4c91528694357bf)⟩,
⟨595642685,597788545,128,(zZc 128 0xe90d31efb7fdd4ffcd7bdfeedbfd6ee428b8c287122c6a0f2dfca962e6200d9efcdff6be7ff2617b927c7fee8ffd0be8ff08ec7fc8e082bd80d18bd8207b8a28814aacbea7fc36d1254dc38e6cfa22d246955f656d5122d9f63c891f521058128d2f651f4bfbc8ff749ff429bf0ff773fedaffdf13fbbb7f7d5feeedfca3e7adfee69fdf63fbae7f1a387be77f6eefeede3bfbe87f36a02bc5ffb16cd257e5)⟩,
⟨597788546,599942226,128,(zZc 128 0x60cec8ba82f14d4b6ee7a0fefe1ff4b54de91bcfff50f0e65ccf3ffdf83faebf54a0c1cc6b4c936ee5d3875fa7fbb4ff6574f21449f47aa34bdfc77efe35f5bfbc2ff50102871e39f27fd15af8bfc0bc2ff34e30e241864ca9afd3fddebfbf5ff87129a7c91df33fbb9ffbd9baf6cce8dfea8f78f7ffdde7fbb7deffadd5b7e0feb56b5294173ccff7e6feea5fdf1120f2dc01e8480a7c5)⟩,
⟨599942227,602094568,128,(zZc 128 0xd64f6f2792a47e5fef0dfdf63fb7ae9e0047c5ffef38b3e2900b12afd30795fe6726739089cb7f0fef5bfdd0a4afc7fdd0bf9f7dbff53dbc37f7dcfeec5fd4bf3ffd3a9e5ffd0904a8bdeff760fe68d9c7defe75e6bfbf7ff79aff4aba67e0fef3bff34b583169a349d0a2e0f23ff0057b9fee9ffcb19a85c56424f17fcd3eeff8bbf871e4262a67ccff5e9d4dbbb7907d9febd8131af45fdd63fb063183867c4)⟩,
⟨602094569,604254632,128,(zZc 128 0xdc711e40ced17825f5ffbc97f24fd1fdd53f937f3fef43fdfd7fbd0ffb8bc63b99e09c93cbcc8d644987522408bf77f72d7a0f268d214f658bc48b1a39a372a5cc9b38d9399cb9947216e4b3afc3fdcfffc97eafef43fdfb3fb372a552b7eefed67d0a25700f765dfcbfbd0ff993e83e77f782ff23cbc3afb3fc9bc67f7deff1608afcf19fdf57fbb4ff27ab5942be91a978f5f557e3)⟩,
⟨604254633,606419407,128,(zZc 128 0x35f61c58dfeffbd2ffa96664d800fef4bfe02a573975e5ef1dfee3d5410b979250a96c413e962e5a1257869ecff9832ff5fdecffbfdff764fe3d0c007f86d780ac2dc73f4ffe2fb9fdca7fc3d0f27fdf8bfbc9ff78f5f3f7f5fef4bfdfdbffd162882a8b1a39b9125feffbd47f7fdfea1e43fc892fddffcfa20f11fdf9ffb532c8dbd2ff22fe5fde5ffbf0ff797ff429b266d1abfbffd2724bfcff7adfeaa8037c4feedbff7137bf)⟩,
⟨606419408,608583561,128,(zZc 128 0x1e7d3d4a7680dacd49befffdbd5b1aebd93473841faf78fa7fde37fbff7f78dfe298f288f4bfd8b270f99fdd27fa74c9c83f7ff747fef5dfde242eab41aa6bda871abcd1b3540ad5ac582e7801fedee8e40c2fbfa7f79bfee1c927820e0fca4862cac64d755aff5fdd53f962eff9fddebfbfeff62f43fcc039a810a07f2ffedf22a29dfcffe53e4c93f67fdbb8d9c79afe31f9ffed7c6)⟩,
⟨608583562,610750388,128,(zZc 128 0x6ef5f80dfe66c9faced5bc3db90d1468a9fab36ad8d8055f947faff35ec3f9832d1ab66f015ff2bd6ff1273927cf5959076f0430ea3a33a7b0feff1fc4e3341683daff803fef6bfe44d993d03fdff721ff5ec2d2019f4ffb8eff79cfefcdfebddbc8106f3e3c8707b8ff007fd0af9b3a8d2610676d4c1c6917fbffad06fe1b1e3bfc17fefef33fcc32bcf57fe32c7b4fefebfc2bdbff801)⟩,
⟨610750389,612921686,128,(zZc 128 0x6e78a17009fdefbf8c1b00dff9bfc7f799fefb3fde67fc03ff78f51fc8c04ff366d6ac8076a67c6d1bb873c868e3ecc70c7f5ff29dd7fe9341647bf976f077ccfeee7ff265a02caf47b7fe9934636f8bfe043f991cc438d7faff71dfff8d6424414b36a06ddcf73fc8be7e4886e6e7bec68f20e8f70810977f1fef5bfddabf97aaff3fde47fa7802ff4023c9ff1071993805fef5bfc795807fef8dfe023fbe37f80a)⟩,
⟨612921687,615099019,128,(zZc 128 0xfe9fde3b67f2301bfce3dfff14eabaa90fadfde5bfc08ff768fe65796372b1633b003ff1b58900e29a296b3b79dac83531e42a68f75fcb204257d03c38b1952d90c9a096e53188cc3aeb700ffde9bfc047f96189347a6fe2e9647a6fef1fb7ffe74aff7afe0a9571e47e1cfc87effef5bff312a0f45fd7fcc2a6449809ff5de7bf9652aca158075feffbddff9d3d80b7fcff678f27be)⟩,
⟨615099020,617279800,128,(zZc 128 0x5288b40f8287c38b1e4cb9b59a809c4211d00ffde07f9f1c3db191a81fe7fbbe7f1c1a2c6a6f9f5ffbbaff48b209030ec915817fef4dfe01bff9b0f4dfc9138701dfe1bf1ff773fe406400ff797fe653a6d1f6027fbd8ff0b005fddabfeb4621ebe830a1c4927b265cca4a37702249e3ef08b9c48cb980ae603fff590f69fca4c6a980ad1e4e04ffe5eaffdfdd0bfd07c4ff017fdf13fb87f0)⟩,
⟨617279801,619466822,128,(zZc 128 0x12296112275576921f2ffc077fb08dec7fbf183460c18c99a54c9dc3950a4a1581cfef2bfcc438926503801ff743324cf71fc34eda2908c15007bb16306dab77178a7fbfef09fc992605afc0eff76bff0254b804ffaf93d87f13017fdd8bfaea185ffbfbd87fa089fbfcff77ffe7298f815fef91fe449941d7955c2c63181bfefa7fe07bf8bd63360b19d9e63fbec7f798feeef0c34472987f8)⟩,
⟨619466823,621654455,128,(zZc 128 0xe67c057fab36073ffdd37af88346d42687e1f3ffbb0ff406ab69127d021827ffce0af3a7984ccb99f2bfc0c7fce550a248feffde6ffaabb1a3c0f7f7caff01dffa898144dc087047fdf2bfc07ff7cfff04ffe892399e057fbc37f816fe1788b817fef85fcc2f818fe7e1de58f85fea5581cfef85fec3510b6083fbe17f822fef85fd208986dfdbfbd6ff7feff8613e2ff0ea96be0a53b4bbe2c7fc7dbff037fdd5bfc0eff760ff3a7b2807)⟩,
⟨621654456,623852247,128,(zZc 128 0x810a20cede3d7cfed5dbd860bbfd679cfeebe57a2f7c3edff787fee8399e9d7b63b199ec7f946d6c830af04fff3b12f051fdf4ff9a3f05bfdee7fb3e8e6365d8fb7fe07ffbd56cfb7750a7d7bf8849c7904e53668f61fcbad35031fe6befff346e0a3fa57ceff217c07ff4cf77fc9c0eff7ceff03dff5953ce52e8696e29c3a72f0b7267026827e0c12ff7d3fed0c07d03b0bd81a)⟩,
⟨623852248,626048562,128,(zZc 128 0xda9c12ff6ef91fc840bff7acff04dfdf4ff8e820fee73fc2408ff9aa5d91823fef0ffead6aef8c9a7f020c28b1a5c1a7f7bcff039fdf2ff862126097f877a8741f416ca76bb396af802fef0dff2c10ff7c4fe4491368d784726560bbfbf17f831fe98aef947845dbd3e87138f9fbbfbc77f2243a751f04dfdeebfc0aff77dfebc940b7f7bafefa098820feee7938108f6520ff9fde63f956c20e037f9ffbd5f7f0fd3fde57fc7826)⟩,
⟨626048563,628252445,128,(zZc 128 0x12eddcef428faf7f21a32bfafe04289fcffea5abb7f0eae86f44264d4581effc66ceaf0610f71ae0b7fbddff6f04bff8ad58b6427bcfe3fdeb7f99833fe2f29b399864185a48167899f7ffc147f7dffe2887a7dfff055ffd8e57e3cc16ffeeb1faffc177f7ebfec18b267063fdf7ffc197f9e4e4c1b7f336c610818fea77f04ea38aedcbd18dd095dd3a84e033ff97cbfecdf1b81e)⟩,
⟨628252446,630458953,128,(zZc 128 0x6e1c1dff7efff07bfded3ff53e8310e7f7fef61ffd307dcfe4dd0e6ad82227fbfef2dff5467dcff043fde6bfa081cfef1bfdf47f998d1e41d3d360fbfab5924fbc7b05ffdf27fea6f81fa3fa681fffb6cda0704af8f2a95c48b1a39a3a70ecca2e862390c608bfef7bbfe1872349a25cc47ad3277d99aef832ffe46a9833fe52f819e6766f838fefb5ffa794d4a007fcf9b82a98871241f7ea)⟩,
⟨630458954,632664530,128,(zZc 128 0x1085fdff7fa06181d3e87f2e3c84177f8f230c007c794007f79cfeff7fe73e4ba681d06260affe1b6ccd21bcb60b7fbe17f6706bfc3857eeff06dfd15b2e2449b2a50e050f053fdf37fc1e7f7cdfe7484157f7cdff98bb59501dfe585b712c3eb7f16cbe3eb7f836fefadff2707cdfe560e7fdf820ffc7d97306776f35063ffed7b176f1b43065ff3e8aa6c8c19ff798fe8b375ec0ebbcd76addcbb79de07f7)⟩,
⟨632664531,893605868,128,(zZc 128 0x117ffe197fe8db187fe197fc62ff370cffe2cff91250cffe2d3f82040a92bffb2d326ce66c611bfc00ffc902dfd43d17f1f079fe6c077f7aeffb2594a869fb7fc17ff7edfea85bebb081ff2ad2f087fdfb7fd02bd1fb7fb66ee20affbcaff0ec123fbff203154791589cd9cfeffe0fbfb910a426cebd9fb7f8e712bbb1a0a469d845feae98e949d8c437049fde0bfa8826ff356ae9b3a78a827ffce083ff35781ebe8184733821)⟩,
⟨893605869,896241650,128,(zZc 128 0x462f7fc38ff28407400fb77491b16dfc8dfc10e3fdd3d8c7ff6c3a017762c3f8a856ffdac9c31773254d5a14ff92545aaca89ee54b2e60c9a37187fefc567f855fe9841f19fb5ec428aede290affc84587f290afff44791a7524f64ca176cddc4517f85ffe6cd1d8c2ff097fc8a18c5fe5e1cffc5aff311636b40f62b3fc2eff582f7433ff2914bfe197fc443f1ebec62f904865fe926dc88f)⟩,
⟨896241651,898881636,128,(zZc 128 0x10b1fe283f94850fe9b0988b7ff0a5fc4c537f84afe318b21b167fc142a7f611cdb267191fe68dec4e1fbfc667f87eff19dfcadb6dac70fa1456454ff8624a990f16347912630ffb9866ff16ffe1f9682c6a8bd0ebfe31ffc3affede52254c9d43c34bc5da490dbfc742bfcb9c5eff862ff17dfce42aff27181fdde284fffa34b61a31ac62ffcd0a3fcfd4af62ca45319bfebee3aa5543883628d1ca32436ff8bc)⟩,
⟨898881637,901526596,128,(zZc 128 0x1dbb9837d3bf83d0ebd83a56317fa583090da86aff179fc8cb5eba3c80a752ba17e084327f225e333fc39ff8cdff0fffe33bfc3fff8cfff105fce1d8d2ff0e7fe357fc3fff89169ff5ec3b7c4c507faf4d18cd8ae243fc26ffcbd9d8c489a203fc65ff86cfee1cba779b4ead7b0fa98c1ff0d7ff74d9cdc5ab88597a4990effcc45cffdf87a43dff34e23042f10bfcf0ac510bfe32ffc42ff3c7e337fc42ff44a5445fff860)⟩,
⟨901526597,1409516242,128,(zZc 128 0x1af6477ff412b7fe437fdb97dff7e55bf908e5ff4d1452855a35c59660ffc78ff792cffe3bbfea7daf64917f98cfe217871246c3d7c36dcbd7f90dfeb17cbeff912ff2d5fe393fcbf7f5335e4987f1c925cc9a68ed0a34a9cc2ff8ddfff22354e12553fe1937ff1cbfc84b87f0408102a4eff0ddfe343fb91d0fdfe34bfc3f7f8d4ff04475ede7d433db21e3fa8754ea04d3428d20a35f948c0ff0bdfd6c65ff85dfeeca968c2ff0e7fcada8a1)⟩,
⟨1409516243,1412838044,128,(zZc 128 0x1af66d56b16fe49263fc64b97f17e6b4a0ff651c9fdab597affb4d9ccd479cc4ffc324dfce9e3e791cc7ffeb1e1c4326a54ffc877f96ffeb49c97ff5d2d1fe0b162c8975edde60ffc9bff984fe9e52fff5929fe6fe7d74c99b9988ff1d3fe4a7f9f40850214496637fa9a89e42bfc095dff1edfdb4ac7f8f8fe525d3fc85ff975fecfb4757f932ff301fe4cbfcc0ff932fe60ccc1ff4a33dcb87ffa2222d955ff1e5fc7209f42acc67fefe28480ff979)⟩,
⟨1412838045,1416159769,128,(zZc 128 0x891cbeffe3c8bca27fc8fd05c938ff2fdfd5b06123dfe2083a2919798bff4f64977f98eff9d19f990ff295fd021448e64ffc9d7f4ca6663fca53f7f435a365ebfc7aff1d2e9fe497fcbaff8f3ff0579697dff5cf33948fe58bcc57fb6c0ccb5ff8ffff319fe3fffa0438b1e4cf327fe50bfb05150de1244ee5d58b7e4a37f8fafec070836747de3b66623fc767fbb7af97912662bfef11277fdc3b98eff277fe643fc6fffe52b9fe45ffe294e)⟩,
⟨1416159770,1419484672,128,(zZc 128 0xa77739d2f5fe4c96ff1d33590bd583ef9f428d25b9252bfcc87fdbba4effcc8ff61213fe61bf88929ff32bfe54bfccb7f952fe82623fe3eb18e1d977b01e5ec24c3fe591afeac3a8824e148ee41f20de4e637fc89ff23309fc3496ff3130bfe4489ff97dff227fe657fc937fc99e663fc937fb98667bfc327311fe36bfbc5c809c99ff27b20694ca2507fcc5ff2a5934977f6b2a59a24baedebef05cbd7f90cff3dfa05578e6d96a)⟩,
⟨1419484673,1422814084,128,(zZc 128 0x1265fd1e8d3a99cc47f8edd9c1a92d3ff2966fc6657fc6dff6869a9bd50724a97f999fe9d44a97fc4d45cc5ff903fe7d0383639a4aeffb4265e3ff1967ff8f692e1d2457fcc8ffaf60c6787125c7fc7cff91d239bfb66ee1cba97bff24ffc70f439a5a3fe595aff0ac5987123c897325f7fc877ff0c495b98eff27dff87185194df2930ffe367f887ddc5c7912651d657e65bfc83ff998fe46573fe9cfa21eb99d)⟩,
⟨1422814085,1426148743,128,(zZc 128 0x14f9733c7e69bfca2ff85153162e6384aa7f8e2ff28bfcb9898dfefe53ff962f337fd0c115519ae9f42557fb6982ff265fe60ffc97ffa26a62d40c2cda95cffe0cbf995ff257fe65bf953d257fcc4c5ff461fba6b4b4a4acff99aff2b3fce264f8a577ff17f2cc1934a8523492edfe47bfcc07f917ffdbb9f850e68ffc977f4cbaf5fc085130eb2e1fd7b1d947d8b918662ffca37f904ff337fc3b3975ffd5f4a77f3e7a63ffdb960)⟩,
⟨1426148744,1429484068,128,(zZc 128 0x7445d73b034b77f924ffdaddc958ff35bfe563fa8d872ede6ee2c4c906fef3367d1289ffe4b17f9a2ff1ddfecdab7331fe3e9d5232cd9d3e823fd96613fca27f346e6a3fca27f9aaff2b9fe6bbfa2f7da7873e821922733bfe4cace225effc7bff2a50acd07fc62261ffc707fd782a4a4ff3748f8a1731dfe473fb6d68b6154ebe20637307fe3a7fcc8ff8e1fe56677f86942fe1c44c2ff903fea656bfc8c7f99fff4c9cfa12f3fe1ab95b)⟩,
⟨1429484069,1432824282,128,(zZc 128 0x1321fd3ca1ff9aafea34b77a64d1b35005cc37f8fbff2e1fce1d9b1ff28ffe6cbff3e928ffc8cd1ff90bfec8d4bf7f91efe2a2cd37fcf8a47bfed2b34ffe55bfcd47f956ff1f9ff5cd4ff8e7fe3254ffcd67f953ff35dfe54ffccbff953fe351a247365fe54ffc79ff9a2ff205fc79099bf82177e9ab68b26697fd194cff3e4bbfb99a8fe524ebf993066823202364a97f9acff2a5feb599b0ff2a5fe6cbfc747f25b36ee957ff341fdaa2e7345fe453fcc87f7f2dbff9ca87f999fefa497f912a58bba989)⟩,
⟨1432824283,1436168378,128,(zZc 128 0x135bfd9b4af0934ae7f9a4ff2a9fd8ea78bfccd8ff951fed8d8d9844f74932ff36bfe427fcdc7fbf2c5fe6a3f93932ff33ffe4cbf8e3b56b0b349a271d5ae05f1a3374abff6932bfe407f999b1ff0248ffcb77f344b56b224870ca5b667bfc787f4f315fe47ffa0433b6ae991ffb45315e5ac591d7a5abfcd5ff93afe58b9620387e096bff361fe56bf9ca12f7fe48bfa09a4fe153c97cfc81c3ae29d4ab33bfe4bffcc7ffcf2c7fec08978)⟩,
⟨1436168379,1439514069,128,(zZc 128 0x1215fcba8ab50ab11a3268bfc71ff8a8cbc329353fe543fbec5e448812ce6dffcad7f34386393c7d0238133dfee48c7f3143af66f8c8faf7f07870a5cc0697efeb651bf885a5a69ffc82ff33b257bfcda7f95eff343fe57bfcd17faef4d9a37371fe493fcdf7fa121ffe59ffc87ffa0bc7939aefe5f8b2b12a7fca15d12f9fe487fcbeff8f9fec0429963fe666d3fe7142e683fca77f70da603fc8cff4cd9f06f6b0c8a95662929a3)⟩,
⟨1439514070,1442870187,128,(zZc 128 0x6de07986ffccf970a8443d4ea14e0115c89075327fe46ffcce7f910ff6edfafbfa5fffce07fb36a55fff066d1d4b97f208a667fcaaff9a4fef5f03232c1fe6cfff31822d4b1ff80ad091c10669bfcb1ff20466dff83957febe6e3fcaaff8f7ff27dfe54dc99f46d853a7cd17f092abfea4bf7f63cf0ace0b678d9aaff24ffdfc082b184c37f92dff349fe4affe6844e5aff942a59e3d2b371fca43dfc39f4894508799f)⟩,
⟨1442870188,1446228427,128,(zZc 128 0x12b3fe6e3fa9652abfd08d9b9ff2abfe6effef3cfe6f7fca37f9beff2abfee4b5ffb56ee24c675c563a7a34acff9c5ff2b3fde3d7d638a750a672bfddbdd66bffcb57fa8565a69a4ff29dfea1597317cd57f93cfed2597fcdcff85237ff7944cdb9f4eb37ffe597ff8f3ea6cd5ff901ffd9033ce995ce57fefe2597fc8ad2bffe6d7ff934be69ffcafff919ff35ffe467f92eaa554d1ff90bff2b3fe6e7fc91ff692f7fe6f7fc6e7f953670bfca3f2d9fe727fca77f148265bfcaaff99f)⟩,
⟨1446228428,1449587828,128,(zZc 128 0xa75079a1ff2bdfe68bfcaf7f2a5a6d7fad975ff4124c47f901ffca87114a66affb4948ff38bfe1bb6738dfcfcd9c83af696cff395feabd82b17aef534ecd9ff909fe3c8119bdff2dffe041c187e08d682697fc6f7f5f2b3fc4c790d2e9f3c7e50a117e727fefc2fd33435323fe52ffc08335bfe3d3fa81b35dfe3e3fd39b3ff285fcacdfff97bff383fe47bfce17f944ff349fe513f9e151391493c5cdebf38ffe49bfb2a0f7efe562b00b976)⟩,
⟨1449587829,1452957725,128,(zZc 128 0x1565cffcdcff973fe64c4ddffb926dfd1c1846c6cde7f143f7f0967fe26e4bfff9cbff265fcb179cdff2bffcb9974266dffc90ff9d1ff165dffa79d7ff2a9fe44ffcafff581c2e2978ffb0ba7a530dfe49ffae0f369fe593fb592ffe726effda949ff395fd2eb20466fbff1d3ab5fcfbf92b93f3a1fe643fa24f3abfe4615adce99597a5fbfc89ff11349fe3f7fca1ff7cfcc3e5b028e59c8ff255fc5a145002999a9ff1fdfdccd9d3e8514c904539d0)⟩,
⟨1452957726,1456325023,128,(zZc 128 0x851259ddff14c880c989be989ff293fdece5ff971782297bff399fe694d74a9ce7ff936ff169c48b3a3fe62bfb594ffe6335296bff3adfe5affced7f4bbe6dbfca17f224e72bfcb77f31347ff9491ff999ff237feb8915367fe52bf9364a904c7ffac6464d5ff95cff625f73460d4d9d3fe234932dfd22b5538ffe14afff7d734b1e4493cc87f929ff34dfe4a7f93a88e1929c2feee5f7fc68f39dfe5f7fce7ffb6a4bce87f935ff3a5fda4b97fac096619a3)⟩,
⟨1456325024,1459701030,128,(zZc 128 0x11970926464043b3494e47f89a5db94576f3d7d7f64cf7f9f2ebfe75bfcbaff70e6763fdd8f397feacc97f9dcfe7694bc7f9dfff2f1fc9346a38b2ce7d28cdf7fbf303fd4047af854d67f946ff2b1e476d62458cbb2e698fff3a9fe63ffc7d7f96bff3adfe5affcec7f96bff387fe5affe8d33bdfe5aff87b8f5771e5ce737fad0acc243d1a4893c185b0f1cd6218d92ddff871e5cee3123393fdff5ede6763fcab7f9b3)⟩,
⟨1459701031,1463079261,128,(zZc 128 0x9532b9179389886c1639cdff2e9fd4aa9d9673bfcc77f9b2ddfe73ffdddfc24ce47fde777a93e7bc43ab3c5fe62ffcf2ffc38b1a6b819d4ae7f58b6757fb34a2a613f95d5ae763fcae7fcd1bcfa352effcc199dcfe6074beff9deff0e24bbff9c8ff2effc6a1e5d7b79513a3ffe949b9ff2ddfc7ce62ca6affcb0ff9532dfee9d98cff3abfe5dbfcdb7f94efeccab267517a4973333399aff3918f3f3bdfe4cffa298272c29c0)⟩,
⟨1463079262,1466454135,128,(zZc 128 0x1844c5ff33b1a51a33d3fe61bfcf5ff986fe8ad259c1ff2bbfd7562ef3daf952bdce9ff6f33bfe48ffc99cdff27dfe78bfc9f7f0ff0533734cf1fa95793e4b347fd1234897d20aaf881d2e8e743fe3ee5b328d22e717ffbcb3bffe45bfcf07f932fffe71bfca95afe8ceb8727894e67f924fea2ecf47f9a1ff813da20a5506b2ae3479136dfe453fcb77f9dbff20ffe777fc8dff9deff2d3fe77ffcf4e14fd19e1ff215fe3a3ccc59679e6)⟩,
⟨1466454136,1469835747,128,(zZc 128 0x35b2346adb739e9ff2c3c99eafed69d20a703cd87f9f0ff361fe7cbfcd87f92afe849debe52763fc8dff8e3d225273c9ff64b37f6469e8f8a58bb86c199891654cba1654d9c4a92783f82af112193532dfe787fccb7f9e2ff563979e3ffaa2cc27f233b3fe637fced7fd276747fe3c885de19e8ffb4f8d266cd1b9ebff357fe7b3f90980ffabd8d2f3bfff5a8064d0511d5294bdff8ebfe3574c97f36d384c97f9d7)⟩,
⟨1469835748,1473221366,128,(zZc 128 0x13b5fe647fca27f833d7fd1cceff9f2f7fc84edff996ff3ddfe65bf8f78738cf8ff929febddbc6137bfe47ff9e9e6ff2d7ff01d67dfc06da5382b2b4e7a7fcb5ff9eaff1e8d2375d0211bb95d92c5e7bbfcc1ff9efff2d5fe7c7fcd3ff9f2ff34ffcf1226ba73bfcb17f4da49139ddffc61995b5a6effca47f9defede69bfcf47f9a6ff46577fe8d3ab24c1ff3a30d0e6ad2fe0c2e8d393b3e1fe5b3fa2204678ffca57ff9329fe797fe74b3b7fe4ccaff9e6ff745319e7)⟩,
⟨1473221367,1476606728,128,(zZc 128 0x31bb89deff2a7ffc980bea1f59d3e8068a3224df7f962febea2c7717c0ada567cffca37f829d44dfff59227fcc1b9f7ff291fd2629b9ff26ffc624d09d5c550a46cf67f511f1f06f3a3fe4ebfc9aa50aca9ccff2adfc88d55326b3fb69d9ff327fdaf2eb3effe9e57038c8656b3491dd367256e388111a4484f2ff9fbf84c3ff9deff9f44c17f30667cffd7b1edf4d0fff9373fe593fcdd7f953ff399fe04a27f9a4)⟩,
⟨1476606729,1480000980,128,(zZc 128 0x558316481d9ba15504f8ff957ff3c7fe55ffe19e9ffd65a3a1385fe55ffa3233e9fe477faf9e0ff2effccc808ce8d2494694d5ff2f224ca973054e87f973ff405ff1cf47f973fe9d4298099e899e2ff2e1fc93d173d3fcadd1ef984d0e8fd7be555e1ed380afb306da3d493dbfe68bfcf77f622d1ce9ff990fe4279ffdb9b0ff3e1fe6c3f929e8fefe9aecc566cfff69b8ff2d9fd1a42d62667f8d9eaff2f7fe3cfaff9b4fe58bcfbff999)⟩,
⟨1480000981,1483399292,128,(zZc 128 0x13fbfe69ffcff7fbf8269ffd007f9a7ff203dc9b4ff40bfe6d3fc613c8b39754dab63f927e48b18d4cd7f981d0b28e3c70f9f9ff30ffe757fcc3ff20467effcc3ff9fdff355fe3479ffff279bb790e823fbfbed3190693a5fe5cbfcf3ff96cff26528538464f47f93affac3539efff325fd4cfc7f964ff249cfd7f7ad63c8188e7673f405ff9cc97f4d3c1ff4be9b5ff2ddfc1db7ce12d89a0ff3d9fe557fb2fa89c6b9f6ff252d3a956b269bb)⟩,
⟨1483399293,1486802905,128,(zZc 128 0x67d1d17027c3891d008cd37ffd227a0bff2affe6bffdea0cc3177dd43cf27f8fcfe6fdfc56b26c3fcff7f912fecaaee907d0db15d26dbfdec38b3aa570a4f0146d0f69ace7e3fd35a290ec3f66d1934f5f5bb976851553d1fe57bfbd28398539ffff33dfe803fccf7fd0aef4daff912e64fa08ff2dffe82bfcd17f5d3ebfe59ffcf4fffaf70e2cd5d857973f1fd5d11dc154cf7f900fe408e29cb)⟩,
⟨1486802906,1490216186,128,(zZc 128 0xf7b9e9fdffa75ece3421fe653fc0830a2c68f42dfe43bfe19ffff0674d8ff2c1a7cffcb47f9b5ff3efff44c0ff99367fd62da05ffad465a08feb5ca34926577702a7abfccf7f448d1234895327a10ff359fe84bff4972fef0cdafbfb4ea94ad9b49a3ff403fe55ff9ae9343fe7dbfdf7af9fd027f98bff0a1d03ffca2ecdab6891bc7b419fe733fc497429fe52bfcd6ff9fbff35bfd32c9d3ff2ddfe7f7fccd7f7d689cd6ff9fefef66e7fcad7f3cf672f9f1)⟩,
⟨1490216187,1493626560,128,(zZc 128 0x132ffce229f1ff345fe847f8f4d32ffe91687122d027f9bdfead55037f976fe636372a2032decc6ede14e57e0153adfeecb07f324cba69e3ff2a5fcde2ce81123a01ff30dfcc9aa34a9c287cbbd0cff6e0e68ffa54c59e7b519854dcffa08fe7894d0ffa09ff343ff06e9a3fea277bfc83ffe93a5fd2cba7f7030c614c48d5754ad536113c5ff1e46aba657fd027f991ff40bfe4e17f020d0d1359fceb29f0feec3ef9fc)⟩,
⟨1493626561,14087928124708,128,(zZc 128 0x810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102a53fef0b353e809133e78f9e3e810d0cff9c4ff435fe767fd0dff9aafe9a827fccc7f2c1ce993520acf2ff970ff3674e0ffa0cfe92667fd0ce40899a0e)⟩,
⟨14087928124709,1000000000000000000,95,(zZc 95 0x10204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102aa7)⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000000 in
theorem zZem:zZS zZs zZp (10^18) 2082 blocks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem zZcB:zZcJ zZah.zZaF 16 2589 zZs = true := by
  decide +kernel

theorem zZdc (i:Nat) (hi:i < 2589):(get 16 zZs i).Prime := by
  exact zZah.zZcl _
    (zZdq zZah.zZaF 16 2589 zZs zZcB i hi)

theorem zZbQ
    (ht : ∀ i < 233, zZcK (get 27 zZp i)) :
    ∀ n:Nat, 2082 ≤ n → n ≤ 10^18 →
      ∃ p:Nat, p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  exact zZaD zZs zZp (10^18) 2082 blocks
    zZdc ht zZem

end zZi

namespace zZe

def powMod (n a:Nat):Nat → Nat → Nat
  | 0, _ => 1 % n
  | fuel+1, e =>
      if e = 0 then 1 % n else
      let x := powMod n a fuel (e/2)
      let y := (x*x) % n
      if e % 2 = 0 then y else (y*a) % n

theorem zZdZ (n a fuel e:Nat) (hn:0 < n):powMod n a fuel e < n := by
  cases fuel with
  | zero => exact zQaz _ hn
  | succ fuel =>
      simp only [powMod]
      split
      · exact zQaz _ hn
      · split <;> exact zQaz _ hn

theorem zZU (n a fuel e:Nat) (he:e < 2^fuel) :
    (powMod n a fuel e:ZMod n) = (a:ZMod n)^e := by
  induction fuel generalizing e with
  | zero =>
      have:e = 0 := by simpa using he
      subst e
      simp [powMod]
  | succ fuel ih =>
      have hhalf:e/2 < 2^fuel := by
        have hh:e < 2^fuel*2 := by simpa only [pow_succ] using he
        omega
      by_cases hz:e = 0
      · subst e; simp [powMod]
      · simp only [powMod, hz, if_false]
        split
        · rename_i heven
          simp only [ZMod.natCast_mod, zQaq, ih _ hhalf]
          rw [← pow_two, ← pow_mul]
          congr 1
          omega
        · rename_i hodd
          simp only [ZMod.natCast_mod, zQaq, ih _ hhalf]
          rw [← pow_two, ← pow_mul, ← pow_succ]
          congr 1
          omega

def zZh (fs:List (Nat × Nat)):Nat :=
  (fs.map fun qe => qe.1^qe.2).prod

theorem zZbg {q:Nat} (hq:q.Prime)
    (fs:List (Nat × Nat)) (hd:q ∣ zZh fs) :
    ∃ qe ∈ fs, q ∣ qe.1 := by
  induction fs with
  | nil =>
      simp [zZh] at hd
      exact (hq.ne_one hd).elim
  | cons qe fs ih =>
      have hh:q ∣ qe.1^qe.2*zZh fs := by
        simpa only [zZh, List.map_cons, List.prod_cons] using hd
      rcases hq.dvd_mul.mp hh with hhead | htail
      · exact ⟨qe, List.mem_cons_self, hq.dvd_of_dvd_pow hhead⟩
      · obtain ⟨r, hr, hqr⟩ := ih htail
        exact ⟨r, List.mem_cons_of_mem _ hr, hqr⟩

def zZcg (values:Nat → Nat) (fs:List (Nat × Nat)) :
    List (Nat × Nat) := fs.map fun ie => (values ie.1, ie.2)

def zZd (test:Nat → Bool) (start:Nat):Nat → Bool
  | 0 => true
  | count+1 => test start && zZd test (start+1) count

theorem zZaw (test:Nat → Bool) (start count:Nat)
    (hc:zZd test start count = true) :
    ∀ i, start ≤ i → i < start+count → test i = true := by
  induction count generalizing start with
  | zero => intro i hlo hhi; omega
  | succ count ih =>
      have hh:test start = true ∧ zZd test (start+1) count = true := by
        simpa only [zZd, Bool.and_eq_true] using hc
      intro i hlo hhi
      by_cases heq:i = start
      · subst i; exact hh.1
      · exact ih (start+1) hh.2 i (by omega) (by omega)

theorem zZbE (n a fuel e:Nat) (hn:1 < n) (he:e < 2^fuel)
    (hc:powMod n a fuel e ≠ 1):(a:ZMod n)^e ≠ 1 := by
  rw [← zZU n a fuel e he]
  intro hbad
  have hv := congrArg ZMod.val hbad
  simp only [ZMod.val_natCast, ZMod.val_one_eq_one_mod] at hv
  rw [zQK (zZdZ _ _ _ _ (by omega)), zQK hn] at hv
  exact hc hv

def zZar (n a fuel:Nat) (fs:List (Nat × Nat)):Bool :=
  decide (2 < n ∧ n % 2 = 1 ∧ n < 2^fuel) &&
  (zZh fs == n-1) &&
  (powMod n a fuel ((n-1)/2) == n-1) &&
  fs.all (fun qe => (qe.1 == 2) || (powMod n a fuel ((n-1)/qe.1) != 1))

theorem zZbf (n a fuel:Nat) (fs:List (Nat × Nat))
    (hprime : ∀ qe ∈ fs, Nat.Prime qe.1)
    (hc:zZar n a fuel fs = true):n.Prime := by
  simp only [zZar, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hn, hodd, hnf⟩, hprod⟩, hhalf⟩, hf⟩ := hc
  have hn1:n-1 < 2^fuel := zMi (zQaP _ _) hnf
  have hhbound:(n-1)/2 < 2^fuel := zMi (zQA _ _) hn1
  have hhalfcast:(a:ZMod n)^((n-1)/2) = -1 := by
    rw [← zZU n a fuel ((n-1)/2) hhbound, hhalf,
      zQL (by omega:1 ≤ n)]
    simp
  apply lucas_primality n (a:ZMod n)
  · have heven:(n-1)/2*2 = n-1 := by omega
    rw [← heven, pow_mul, hhalfcast]
    simp
  · intro q hq hqd
    by_cases htwo:q = 2
    · subst q
      apply zZbE n a fuel ((n-1)/2) (by omega) hhbound
      rw [hhalf]
      omega
    · have hd:q ∣ zZh fs := by rwa [hprod]
      obtain ⟨qe, hqe, hdqe⟩ := zZbg hq fs hd
      have heq:q = qe.1 := (Nat.prime_dvd_prime_iff_eq hq (hprime qe hqe)).mp hdqe
      subst q
      have htest := zQaC.mp hf qe hqe
      have hne:powMod n a fuel ((n-1)/qe.1) ≠ 1 := by
        simpa [htwo] using htest
      exact zZbE n a fuel _ (by omega)
        (zMi (zQA _ _) hn1) hne

end zZe

namespace zZQ

def zZN (n:Nat) (f:Nat → Bool):Bool :=
  match n with
  | 0 => f 0
  | n+1 => f (n+1)

theorem zZaG (n:Nat) (f:Nat → Bool):zZN n f = f n := by
  cases n <;> rfl

def zZcG (n fuel:Nat):List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => true
  | (q,e)::fs, a, F =>
    zZN q fun q =>
    zZN e fun e =>
    zZN (q^e) fun W =>
    zZN (F/q) fun E =>
      decide (1 < q ∧ 0 < e ∧ W < 2^fuel ∧ E < 2^fuel) &&
      (if q = 2 then zZe.powMod n a fuel E == n-1
        else zZe.powMod n a fuel E != 1) &&
      match fs with
      | [] => true
      | _::_ => zZN (zZe.powMod n a fuel W) fun b =>
        zZN (F/W) fun G => zZcG n fuel fs b G

def zZas (n a fuel:Nat) (fs:List (Nat × Nat)):Bool :=
  decide (2 < n ∧ n % 2 = 1 ∧ n < 2^fuel) &&
  (zZe.zZh fs == n-1) &&
  fs.any (fun qe => qe.1 == 2) &&
  zZcG n fuel fs.reverse a (n-1)

def zZP (n a F q:Nat):Prop :=
  if q = 2 then (a:ZMod n)^(F/q) = -1 else (a:ZMod n)^(F/q) ≠ 1

end zZQ

namespace zZQ

open zZe

theorem zZcn (qe:Nat × Nat) (fs:List (Nat × Nat)) :
    zZh (qe::fs) = qe.1^qe.2*zZh fs := rfl

theorem zZbH (fs:List (Nat × Nat)) :
    zZh fs.reverse = zZh fs := by
  simp only [zZh, List.map_reverse, List.prod_reverse]

theorem zZaY (fs:List (Nat × Nat))
    (qe:Nat × Nat) (hqe:qe ∈ fs) (he:0 < qe.2):qe.1 ∣ zZh fs := by
  have hpower:qe.1 ∣ qe.1^qe.2 := by
    refine ⟨qe.1^(qe.2-1), ?_⟩
    rw [← pow_succ']
    congr 1
    omega
  apply dvd_trans hpower
  exact List.dvd_prod (List.mem_map.mpr ⟨qe, hqe, rfl⟩)

theorem zZdm (n fuel:Nat) (hn:2 < n) (fs:List (Nat × Nat)) :
    ∀ a F, F = zZh fs → zZcG n fuel fs a F = true →
      ∀ qe ∈ fs, 1 < qe.1 ∧ 0 < qe.2 ∧ zZP n a F qe.1 := by
  induction fs with
  | nil =>
    intro a F hF hc qe hqe
    simp at hqe
  | cons qe fs ih =>
    rcases qe with ⟨q,e⟩
    intro a F hF hc
    simp only [zZcG, zZaG, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hq, he, hW, hE⟩, hhead⟩, htail⟩ := hc
    have hheadProp:zZP n a F q := by
      unfold zZP
      split
      · rename_i htwo
        have htest:powMod n a fuel (F/q) = n-1 := by
          simpa [htwo] using hhead
        rw [← zZU n a fuel (F/q) hE, htest,
          zQL (by omega:1 ≤ n)]
        simp
      · rename_i htwo
        have htest:powMod n a fuel (F/q) ≠ 1 := by
          simpa [htwo] using hhead
        exact zZbE n a fuel (F/q) (by omega) hE htest
    intro qe hqe
    rcases List.mem_cons.mp hqe with heq | hqe
    · subst qe
      exact ⟨hq, he, hheadProp⟩
    · have hWpos:0 < q^e := pow_pos (by omega) e
      have hF' : F = q^e*zZh fs := by
        simpa only [zZcn] using hF
      have hG:F/(q^e) = zZh fs := by
        rw [hF', zQN _ hWpos]
      have hcTail:zZcG n fuel fs (powMod n a fuel (q^e)) (F/(q^e)) = true := by
        cases fs with
        | nil => simp at hqe
        | cons t ts => simpa only [zZaG] using htail
      obtain ⟨hqq, hqePos, hs⟩ :=
        ih (powMod n a fuel (q^e)) (F/(q^e)) hG hcTail qe hqe
      have hdiv:qe.1 ∣ zZh fs := zZaY fs qe hqe hqePos
      have hpower:(powMod n a fuel (q^e):ZMod n)^((F/(q^e))/qe.1) =
          (a:ZMod n)^(F/qe.1) := by
        rw [zZU n a fuel (q^e) hW, ← pow_mul, hG,
          ← Nat.mul_div_assoc _ hdiv, ← hF']
      refine ⟨hqq, hqePos, ?_⟩
      simpa only [zZP, hpower] using hs

theorem zZaB (n a fuel:Nat) (fs:List (Nat × Nat))
    (hc:zZas n a fuel fs = true):zZar n a fuel fs = true := by
  simp only [zZas, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hn, hodd, hnf⟩, hprod⟩, htwo⟩, hdesc⟩ := hc
  have hF:n-1 = zZh fs.reverse := by
    rw [zZbH, hprod]
  have hs := zZdm n fuel hn fs.reverse a (n-1) hF hdesc
  have hs' : ∀ qe ∈ fs, 1 < qe.1 ∧ 0 < qe.2 ∧ zZP n a (n-1) qe.1 := by
    intro qe hqe
    exact hs qe (by simpa only [List.mem_reverse] using hqe)
  have hn1:n-1 < 2^fuel := zMi (zQaP _ _) hnf
  have hhbound:(n-1)/2 < 2^fuel := zMi (zQA _ _) hn1
  obtain ⟨qe, hqe, hqeTwo⟩ := List.any_eq_true.mp htwo
  have hqeTwo' : qe.1 = 2 := by simpa using hqeTwo
  have hhalfCast:(a:ZMod n)^((n-1)/2) = -1 := by
    have h := (hs' qe hqe).2.2
    simpa [zZP, hqeTwo'] using h
  have hnCast:((n-1:Nat):ZMod n) = -1 := by
    rw [zQL (by omega:1 ≤ n)]
    simp
  have hresCast:(powMod n a fuel ((n-1)/2):ZMod n) = ((n-1:Nat):ZMod n) := by
    rw [zZU n a fuel ((n-1)/2) hhbound, hhalfCast, hnCast]
  have hhalf:powMod n a fuel ((n-1)/2) = n-1 := by
    have h := (ZMod.natCast_eq_natCast_iff' _ _ n).mp hresCast
    rw [zQK (zZdZ n a fuel _ (by omega)),
      zQK (by omega:n-1 < n)] at h
    exact h
  have hall:fs.all (fun qe => (qe.1 == 2) || (powMod n a fuel ((n-1)/qe.1) != 1)) = true := by
    apply zQaC.mpr
    intro qe hqe
    by_cases h2:qe.1 = 2
    · simp [h2]
    · have hneCast:(a:ZMod n)^((n-1)/qe.1) ≠ 1 := by
        simpa only [zZP, if_neg h2] using (hs' qe hqe).2.2
      have hbound:(n-1)/qe.1 < 2^fuel := zMi (zQA _ _) hn1
      have hne:powMod n a fuel ((n-1)/qe.1) ≠ 1 := by
        intro hbad
        apply hneCast
        rw [← zZU n a fuel ((n-1)/qe.1) hbound, hbad, zQaA]
      simp [h2, hne]
  simp only [zZar, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨hn, hodd, hnf⟩, hprod⟩, hhalf⟩, hall⟩

end zZQ

namespace zZr

def zZN (n:ℕ) (f:ℕ → Bool):Bool :=
  match n with
  | 0 => f 0
  | n+1 => f (n+1)

theorem zZaG (n:ℕ) (f:ℕ → Bool):zZN n f = f n := by
  cases n <;> rfl

theorem zZT (q K n r:ℕ)
    (hq:q.Prime) (hpow:q^K ∣ n) (hr:r ∣ n)
    (hquot : ¬ r ∣ n/q):q^K ∣ r := by
  obtain ⟨t, ht⟩ := hr
  have hcop:Nat.Coprime q t := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hqt
    obtain ⟨u, hu⟩ := hqt
    apply hquot
    refine ⟨u, ?_⟩
    rw [ht, hu, Nat.mul_left_comm r q u]
    exact zQN _ hq.pos
  apply (hcop.pow_left K).dvd_of_dvd_mul_right
  simpa only [ht] using hpow

theorem zZax (N q K w:ℕ) (a:ZMod N)
    (hN:1 < N) (hq:q.Prime) (hdiv:q^K ∣ N-1)
    (hsize:N < (q^K)^2) (hpow:a^(N-1) = 1)
    (hw:a^((N-1)/q) = (w:ZMod N))
    (hcop:Nat.gcd (w+N-1) N = 1):N.Prime := by
  by_contra hnot
  let p := N.minFac
  have hp:p.Prime := zQaB (by omega)
  have hpN:p ∣ N := zQaH N
  have hpsq:p^2 ≤ N := zQam (by omega) hnot
  let:Fact p.Prime := ⟨hp⟩
  let f:ZMod N →+* ZMod p := ZMod.castHom hpN (ZMod p)
  let b:ZMod p := f a
  have hbpow:b^(N-1) = 1 := by
    simpa only [map_pow, map_one] using congrArg f hpow
  have hbw:b^((N-1)/q) = (w:ZMod p) := by
    simpa only [map_pow, map_natCast] using congrArg f hw
  have hb:b ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega)] at hbpow
    exact zero_ne_one hbpow
  have hord:orderOf b ∣ N-1 := orderOf_dvd_of_pow_eq_one hbpow
  have hquot : ¬ orderOf b ∣ (N-1)/q := by
    intro hd
    have hone:b^((N-1)/q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hwone:(w:ZMod p) = 1 := hbw.symm.trans hone
    have hNzero:(N:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpN
    have hwd:p ∣ w+N-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [zQL (by omega:1 ≤ w+N), zQba,
        zQaA, hwone, hNzero]
      simp
    have hpone:p ∣ 1 := by
      rw [← hcop]
      exact Nat.dvd_gcd hwd hpN
    exact hp.ne_one (Nat.dvd_one.mp hpone)
  have hF:q^K ∣ orderOf b :=
    zZT q K (N-1) (orderOf b) hq hdiv hord hquot
  have hFp:q^K ∣ p-1 := hF.trans (ZMod.orderOf_dvd_card_sub_one hb)
  have hbound:q^K ≤ p-1 := zQu (by have := hp.two_le; omega) hFp
  have hle:q^K ≤ p := hbound.trans (zQaP p 1)
  have hsquare:(q^K)^2 ≤ p^2 := zQs hle 2
  exact (not_lt_of_ge (hsquare.trans hpsq)) hsize

theorem zZbD (N q K w:ℕ) (a:ZMod N)
    (hN:1 < N) (hq:q.Prime) (hK:0 < K)
    (hdiv:q^K ∣ N-1) (hsize:N < (q^K)^2)
    (hw:a^((N-1)/q) = (w:ZMod N))
    (hwpow:(w:ZMod N)^q = 1)
    (hcop:Nat.gcd (w+N-1) N = 1):N.Prime := by
  have hqd:q ∣ N-1 := (dvd_pow_self q (Nat.ne_of_gt hK)).trans hdiv
  have hpow:a^(N-1) = 1 := by
    rw [← zQaL hqd, pow_mul, hw]
    exact hwpow
  exact zZax N q K w a hN hq hdiv hsize hpow hw hcop

def check (N a q K fuel:ℕ):Bool :=
  zZN q fun q =>
  zZN K fun K =>
  zZN (q^K) fun Q =>
    decide (1 < N ∧ 0 < K ∧ Q ∣ N-1 ∧ N < Q^2 ∧ N < 2^fuel) &&
    zZN ((N-1)/q) fun E =>
    zZN (zZe.powMod N a fuel E) fun w =>
      (zZe.powMod N w fuel q == 1) && (Nat.gcd (w+N-1) N == 1)

theorem zZdz (N a q K fuel:ℕ) (hq:q.Prime)
    (hc:check N a q K fuel = true):N.Prime := by
  simp only [check, zZaG, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hN, hK, hdiv, hsize, hnf⟩, hwpow, hcop⟩ := hc
  let w := zZe.powMod N a fuel ((N-1)/q)
  have hqd:q ∣ N-1 := (dvd_pow_self q (Nat.ne_of_gt hK)).trans hdiv
  have hqle:q ≤ N-1 := zQu (by omega) hqd
  have hqfuel:q < 2^fuel := zMi (hqle.trans (zQaP _ _)) hnf
  have hquotfuel:(N-1)/q < 2^fuel :=
    zMi ((zQA _ _).trans (zQaP _ _)) hnf
  apply zZbD N q K w (a:ZMod N) hN hq hK hdiv hsize
  · exact (zZe.zZU N a fuel _ hquotfuel).symm
  · rw [← zZe.zZU N w fuel q hqfuel]
    change (zZe.powMod N (zZe.powMod N a fuel ((N-1)/q)) fuel q :
      ZMod N) = 1
    rw [hwpow]
    simp
  · exact hcop

end zZr

namespace zZr

open zZe

def zZbj (n a fuel:Nat) (fs:List (Nat × Nat)):Bool :=
  match fs.find? (fun qe => decide (n < (qe.1^qe.2)^2)) with
  | none => zZQ.zZas n a fuel fs
  | some (q,K) => check n a q K fuel

theorem zZbN (n a fuel:Nat) (fs:List (Nat × Nat))
    (hprime : ∀ qe ∈ fs, Nat.Prime qe.1)
    (hc:zZbj n a fuel fs = true):n.Prime := by
  cases hfind:fs.find? (fun qe => decide (n < (qe.1^qe.2)^2)) with
  | none =>
      have hd:zZQ.zZas n a fuel fs = true := by
        simpa only [zZbj, hfind] using hc
      exact zZbf n a fuel fs hprime
        (zZQ.zZaB n a fuel fs hd)
  | some qe =>
      rcases qe with ⟨q,K⟩
      have hm:(q,K) ∈ fs := List.mem_of_find?_eq_some hfind
      have hp:q.Prime := hprime (q,K) hm
      apply zZdz n a q K fuel hp
      simpa only [zZbj, hfind] using hc

def zZu (values bases:Nat → Nat)
    (factors:Nat → List (Nat × Nat)) (fuel i:Nat):Bool :=
  if values i = 2 then true else
  (factors i).all (fun ie => decide (ie.1 < i)) &&
    zZbj (values i) (bases i) fuel (zZcg values (factors i))

theorem zZbv (values bases:Nat → Nat)
    (factors:Nat → List (Nat × Nat)) (fuel count:Nat)
    (hc : ∀ i < count, zZu values bases factors fuel i = true) :
    ∀ i < count, (values i).Prime := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi
      have hci := hc i hi
      by_cases ht:values i = 2
      · rw [ht]; exact zQaS
      · simp only [zZu, ht, if_false, Bool.and_eq_true] at hci
        apply zZbN _ _ _ _ ?_ hci.2
        intro qe hqe
        obtain ⟨ie, hie, heq⟩ := List.mem_map.mp hqe
        subst qe
        have hlt:ie.1 < i := by
          simpa only [decide_eq_true_eq] using zQaC.mp hci.1 ie hie
        exact ih ie.1 hlt (lt_trans hlt hi)

theorem zZaM (values bases:Nat → Nat)
    (factors:Nat → List (Nat × Nat)) (fuel count:Nat)
    (hc:zZd (zZu values bases factors fuel) 0 count = true) :
    ∀ i < count, (values i).Prime := by
  apply zZbv values bases factors fuel count
  intro i hi
  exact zZaw _ 0 count hc i (zQaE _) (by simpa using hi)

end zZr

namespace P156DAG

inductive zZcL where
  | leaf:Nat → zZcL
  | node:zZcL → zZcL → zZcL

def treeGet:zZcL → Nat → Nat
  | .leaf n, _ => n
  | .node a b, i => if i % 2 = 0 then treeGet a (i/2) else treeGet b (i/2)

def field (width data offset:Nat):Nat :=
  (data >>> offset) &&& ((1 <<< width)-1)

def zZej:zZcL := (.node (.node (.node (.node (.node (.node (.node (.leaf 0x4de67258dc662b0f86c1e02fb78bbdd2e571b7da6c762b057eb559ab54ea34ea5d2a8b44a0cfe71369acce6530964a64f2491c863d1d8d45e2b148943e1d0b84c220d0581c0a030109) (.leaf 0x6c6e6bfc19caebc19c001eeaebc19c001ee9ebc19c00049be68404ccd0f4e5b55a000d32e5b55a000d31e5b55a000abfe268abe2bea7e00000002184e00000002183e00000001eb1da9ca5000de0da9ca5000306da9ca5000305d6f34c5e5401d586ba002364d586ba002363d586ba000e97d4eb198defdcd0b9dd00d188d0b9dd00d187d0b9dd0006abcc31fa006474cc31fa006473cc31fa0004efc7eb3000412ec7eb30001560c7eb3000155fc3e1da002e32c3e1da002e31c3e1da000c24c01283001815c01283000102c01283000101bc79e60034dabc79e60034d9bc79e60019efbb01895f93d3b914fa007362b914fa007361b914fa001dcab5e0ce001692b5e0ce001691b5e0ce000f75b2daad003ceab2daad003ce9b2daad000699b20bd80d19dbb13455f15f53b000000010c2b000000010b0b000000010afad4e52802e98ad4e52802e97ad4e52800183ad40399fc961aac35d005736aac35d005735aac35d0011b2aa8102fd5f66aa0ec6e46e4aa94b308b6159a88f1172849ab0)) (.node (.leaf 0x4db93e6bdab326979864ecc2c7e5c3532add594b3bca461e4f9ff275d393ae8c9cae64c1cb260e39219ec8a9b6402e71dcaf8e42bc7027e37a671894b8b3e9c57b662bdaf154cb89b6bc3f6261d0f70b74385128c213561099b0699183499c183260c18f0575b81d44c091fdf5b1ef79697b912bdc88deb99ef4b3b79e7dbc76b5e37c6f054778027bbb1d5dc362eb5d175647baa90dd2f6ae943174a17ba21ddce572e632372e3395) (.leaf 0x0))) (.node (.node (.leaf 0x62adc51b894f120e217c393871f08de0dfc0f3817efe2df65bec77c26f6cde8bbc8b75e6ea7dd47b9f371f6e3bdc4bb88f7016dd8da4db4276806cd8d945b22f6176c2dd855b01f5ebeba6d6ffade75a6eb3ad64dac97585eb0ad5c9aacf558ea9ed4f7a98b5276a36d449a86b4ffe9f7d3dba70f4b269638f) (.leaf 0x0)) (.node (.leaf 0x78f3f9e7dc49254f3622a1bcd88a85f229fd0fc5c074af008c37bb323c76ecc8f1d7af06814e957e207a39578be80812cb9a4449ae691126799e3726e5f8ae5f96d5bb7e56a5d239551aa9e4bff93b8e13953e2bd3d27848a17ee0b3d57382cf55be02a126b8000687e0001a1b754df7ddb2c2b9b6cb0ae5da9cd47366fb7a3d88974e757d7f30d5f5fcbf57ba380d586d0474d4c437d2058def470ad42d10b9043442e40fd0f18d47431882bd0b9e6f342b62edcf4a48233aba265cc69275331a49d3cc31fc2b2fffc8dca3906f727e9b19c9ce81c3237a5c4c80a7dab2029f69c7eb450f1d9bd98c50270ef135ba0e9e) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x5a4ecdb669b2ad916c4b615b09d81eb9b5c1adad66eabf543a9bd496a3f511a82d38e9ab4b1a4fd2668eb471a37d11685f421a0dcfce7db3eb9efcebe70f3819aecd2668b34399bcc6661b2fd966cae651f27392fc8c641b1fb8f3c7163571a78d0c66e31b1838b48d) (.leaf 0x43e1da000000edae1f0ed000000313b0f876800000189b8025060000056dfc01283000000a236009418000005116f1e7980000166bd78f3cc00000b35dbc79e6000000dc6dc8a7d0000011012e453e80000088077229f4000002784b5e0ce000001318daf0670000003572d78338000001ab765b55a000003114b2daad000001889d96d5680000010eec0000000000fac9600000000007d63b0000000000241e56a729400001e42eb5394a0000005a15a9ca50000002cfaac35d000004c775561ae80000263b6ab0d7400000178f50b9dd0000036f6a85cee800001b7ad42e77400000cbde9863f400000af5d4c31fa0000057ada618fd0000000c4d1facc000001405a8fd66000000a02b47eb3000000247ba1f0ed00000091850f87680000048be87c3b4000000c4f40128300000350aa00941800001a84d004a0c00000288e78f3cc00000b35f3c79e60000059469e3cf3000002ca2ce453e800000880a7229f400000081d3914fa00000040d9af067000000dce4d78338000006e6e6bc19c000000d5d32daad0000038b2996d56800001c58ccb6ab400000622a60000000000b551300000000005aa7980000000001f594b5394a0000432925a9ca50000219472d4e528000001689561ae80000263bcab0d74000002e6a5586ba000001733285cee80000f2dcbd)) (.node (.leaf 0x5db7bceddb3f36cbadfb52372da91b8ed071db66721bb2ba8bd84bba6c082275c283facefdbd5e4546ab574355ab9fa87a64d3b77f69ba0034c4c35a5b505d24d7b68c375b4569e5a2a821d146626874c9342254da112a5d0724067e56a33f236d9b2004ccea8f66700f32fb97197dcb7cbe31a6548a3729c82d949a7bc9bf4ce43ea1b1e5ead8f2f55c6c76fe34e6631777ab8ad490c458db61cb32b0e061987030bc2a4eb61408db05799d8175f8c07c20e0384df00ff5d7f4b68bfa5b3dfcdee2fc3b237da0e199) (.leaf 0x0))) (.node (.node (.leaf 0x4182305aec16b7057ac149f04c7c12f70464bffc2fec7bf202fc20beaaafaa9be926f936be452f6fcbd8bef623bd3def31bbc9b6f111bbe9aef60bbabeee62bb986ed8fbb086e9a0ba486e7c8b978ee592b9646e3d8b8d3ae231b7fa6df9eb71dadc53b7066db1ab694ad93eb642ed8b3b627ad890b623ed7d3b5ea6d75ab59bad60ab581ed5d4b4eb6d39bb4966d12e92) (.leaf 0x0)) (.node (.leaf 0x6752a4928f96d5689abe5b55a0cdb96d568335e53c5db0238f34ee0b1e0000049cb800001271e000000fdb6a7295c26da9ca570976a729449bd73bce16d357943462dd5b727efb3561aeaa12d586baa847561ae97e8d4c131bd6344d014cffd0b9dd84c342e77612fd0b9dd03e730c7e8b40cc31fa2cff30c7e803ccc31fa00ef2c9e902acca436f00871fc36bca3c7eb3049fb1facc127dc7eb30166b1486d2934c4e2b9fb23111111169c3e1da35370f8768618c3e1da185f0489a489cc01283f393004a0fce3c012831bc2fd877199bbdb6de5176f6bb2c720bd933498a2f24a03b3cbc79e6dec2f1e79b7afbc79e63faaf0fbe5770ba0b89bc12e453ea010b914fa803ee453e8195b6f8b158fad9ad87ec7b5e0ce0aa6d783381f8b5e0ce07dececd0101cb2daadb492cb6ab6d23a6) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x452c4fc4dc38c34c2ec2cc29c28c1fc19c14c13c11c10c0ac02bfbbf6bf5bf0bedbe9be7be4be1bddbdabcfbcebc6bc5bbcbb9bb6bb0babbaaba8ba7b9bb93b8fb89b84b7eb7db7bb78b6fb6cb69b66b62b5db5cb51b50b4eb42b41b3fb3cb328c) (.leaf 0x6bc19c0000088baf06700000221e5b55a0000d08f96d5680001db8e5b55a000076df8000000000fdee0000000003f778000000000579da9ca500004fcb6a729400013f1da9ca500003dfb6a72940000f7dd73091e5c0b4cf561ae80002544d586ba0000950f561ae80001635d0b9dd000279f342e7740009e7bd0b9dd0000af6b30c7e80005811cc31fa0000249330c7e80000923c9fd60912cb9771facc0000bbd4c7eb300001507b1facc0000541dc3e1da00007ccb0f87680001f31c3e1da000020a3004a0c00018b4c01283000062cf004a0c0000759bce32ccccccd12f1e7980002e5fbc79e600001982f1e798000065fb914fa0001d41ae453e80007505b914fa00000b06d78338000141cb5e0ce0000506ed783380000111b2daad000140d2cb6ab40005033b2daad00003b72c3449b6db6db7b0ced3dd87bc96c000000003834b000000000e0cec0000000007efad4e5280003ae2b5394a0000eb7ad4e5280001efeb3d377972f1c8aac35d00011c2aab0d740004709aac35d00004a8aa173ba0004f3ea85cee800132daa173ba0004cb5a618fd0000124a9863f40000491a618fd0000034a9863f400000d1b6)) (.node (.leaf 0x4db5f19791672c73fe580c6ca83fd94ad1b295a2e52582c8f0a7919b57208d4640c4dc7e4e98d82e318e44e30f6ac61ed38aa05f12979e1a490c3239785872f0ac24e1439bc256bf8443b308875e0bf05c0a2df7dee92fa28d5f3c9ebe5de97cbbcef95ce5ef666bdaf1b7aa4def42adde5e41bc7f8b76bb2aeb6205d6c3fba9133738c1ae5c355c8d86b915ef718562e2d195c57bfb8acd3709802e06915c010ab7fc0f6f74fede17d5bc2f9b7396f6e6d3edafd8db12a597) (.leaf 0x0))) (.node (.node (.leaf 0x6fd5efb4efb3ef14eed0ee37ed28ed14ecf8ece9ec5fec48ec47eb8aeaf7ea86ea85ea71e98ae92ce8e1e897e896e7d4e732e70ae6ece6dde630e62ce584e582e49ee48ce48be46ee467e3dee3abe39ce320e2afe22be22ae1b3e1b2e192e13de0ede0a4e078e077e032dfeedfb8df46df13ded9de8bde79ddeddde7dde4dd1490) (.leaf 0x0)) (.node (.leaf 0x5ecec740f6a72a0ccda9ca6f9b6a729be5da68502275c522e84d6430d29b579ebf06d586ba3c3561ae8efd586ba13b55317845d3b3edca746769309d161897d742e7839cd0b9e0e6f42e7746fcf2909c573b8bbc77ce04e04e334400006cc79abc2730c7fba4cc31fb59330c7ed63cb0aa0cff23d42314c884785271facc423c7eb305131facc143c682b017314fd0272c51d9a23311dbb17dc3e1debf30f877afbc3e1db24b0895d677c16f50877038a1f7ec01283fc3004a0c36c012830d6ffcb14cebec665222fa22d840be33707a6f6bc36c1bcf4c8e8af1e7b606bc79ed816f1e79fd1bb1759e4eeade4817ba1e7d60ae55c888bb91500d0ae4540341b914fa2c6d8bf4774b5e0cf1a2d7833c67a2) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x5e17784dd63751dcdf72ddcaf719dc4b706dc0f700dbbf6e9db6b6d9dae36a6da3b683d9df674d9c7667d96f620d85f607d7e75f3d7475ccd72f5c6d6f759fd67b593d627575d5c7566d53b536d4d7500d3db4f4d3874dfd31f4b2d27f488d20b46cd1ab44fd0c342ed0b7428d07b40f8e) (.leaf 0x5586ba0000000635fd0b9dd00000006c06d0b9dd00000006c05cc31fa00000001662cc31fa00000001661c7eb30000000024d2c7eb30000000024d1c3e1da000000049dac3e1da000000049d9c0128300000002a24c0128300000002a23bc79e6000000019aabc79e6000000019a9b914fa0000000f4c8b914fa0000000f4c7b5e0ce0000000ab9cb5e0ce0000000ab9bb2daad00000005d9cb2daad00000005d9bb0000000000007b5ab0000000000007b59ad4e528000000634ead4e528000000026aad4e5280000000269aac35d0000000b07caac35d0000000b07baac35d000000031b0a85cee80000019dfaa85cee80000019df9a85cee80000003603a618fd00000010950a618fd0000001094fa618fd00000000b31a3f5980000000939ca3f5980000000939ba3f59800000001269a3f59800000001268a1f0ed00000003ed6a1f0ed00000003ed5a1f0ed000000024eda0094180000001512a009418000000054ca009418000000054b9e3cf300000001b7e9e3cf300000001b7d9e3cf300000000cd59c8a7d0000000ae009c8a7d0000000adff9c8a7d00000007a649af067000000055ce9af06700000000cd29af06700000000cd1996d5680000005454996d5680000005453996d5680000002ece98000000000003dad98000000000002f2298000000000002f2196a7294000000fcb496a7294000000fcb396a729400000001359561ae800000065be9561ae800000065bd9561ae8000000583ec4)) (.node (.leaf 0x7cb729bf7be6f7e85714fcf4c9bf727017ebe62b7d656c57acad89f523527e65b233cc695a798b68ef2cf73fe47eb93c6be5df8b09cbf0d0a61e0ad713c0923c77da98fef7cd3fddba4abbb7494f6d36d1eb8365dd445e77a7e83974f5993e95fa6dd231523a40f9af443a48e88748fd04c7f39b591ef343335e55886bc8e66838f72d6f1519d9e28cf69c519ecf88ad81f07ef6bdefdb7bbdec02b7b4d0eef1364edcee619b9dcc2f6f3999ed75471d8c6141afbb7275e77dd6bcefb9d6483b9abcfe4b4eca5fe95ba59d29b439a53686f45b2886870c319b) (.leaf 0x0))) (.node (.node (.leaf 0x58009afec35fbd6be0cd7943adecb58a8ead2cd51abaa0a35413ea7a9d4bfba833f4f8269ec4d3ccba73f34c3a68d4bd1799a2f2f45216810ad01a79ff5f3f7767e12cf5a39e4233c0e672f7cdccf9aea734a06693fcd1b59a2bf342066330cbdc9963cf28efe501ac970992ba3257364ae5c8e6f9139b1fcbe3f13c7df78f9671f1c63e1ac791b8e2cb1c2fe3283c61518b9e3153562a6993) (.leaf 0x0)) (.node (.leaf 0x5a9ca50bae3b5394a06ed36a09e00040ebe7ac12b67d586ba18f9dab0d7431f37561ae8073e691e9e64d90d0b9dd0723da173ba0e47742e7740fb46792088f2cacc31fa04efd9863f409df730c7e80322e4fc20ba5adc7eb30025878fd660029131facc00521e3a09a4d273c3e1da019c987c3b40338f0f8768021c614e5165165c1748092f1180672bf3ebf004a0c2bf6e0094181d16c0128303a2b78f3cc0190af1e7980320de3cf300075bc79e6000e9752490543c2e453e807da5c8a7d00fb3b914fa011cb6ee0c5962c2d7833805d05af06700b9fb5e0ce000c165b55a09a3acb6ab40720596d5680e3fb24e640a7d561a24db7002c0000023105800000461fb00000009735a9ca50bae6b5394a016e56a729402dbad413c01f915586ba18f9eab0d7413565561ae826aba85cee8391f50b9dd0592aa173ba0b24d41f8065068a685079503b4cccccce5ae9863f4130e530c7e8261bab) (.leaf 0x0)))))) (.node (.node (.node (.node (.node (.leaf 0x4939172063fc698c71762ac4f89311621c3f85b09e0dc1981f02603bfd7f6fd5f8be57bef5de8bcb78eee5d9bad752e85cbb8f716dddb9b716dad7dadb596aad1d9eb3b66ecd595b2963ac4d82b015f2bd577ae75c6b756b8b) (.leaf 0x65b55a0000c7fc29eaaaaaaab780000000215d70000000042b9e000000002689bf911555560936a72940027d26d4e528004fa3da9ca50003b2fab0d74000a33b561ae8001466eac35d0000fa8d0b9dd0012abda173ba002557742e77400169566d67063e7068ccdcef90274d19863f40013a2b30c7e8002744e618fd0004d2bcc1bf800009a993f082e8bb5df1facc000147663f59800014b8c7eb30000296f87c3b4000502b0f8768000a04e1f0ed000111cc01283000298f8025060004d73004a0c0009addfeab8da19471bd9334924945978f3cc000e74af1e798001ce8de3cf30000516b914fa00082bd7229f40010576e453e800051f5af06700051f0b5e0ce000a3df6bc19c000b85ecb6ab400245d596d5680048b9b2daad000271f6318c6318c77ec4359d38a1bfd830c26666709b0000000042bb6000000008572c0000000109b5800000002135aee3ad89d97655a9ca5000f182b5394a001e2fd6a72940027d2aac35d00028cf5586ba00022caab0d74000458d45198000007fa85cee800955f50b9dd000a3b2a173ba001475d30c7e8002745b3)) (.node (.leaf 0x4d3cd334507ccd8e33268fcc852b30c9dcbe31b2e619cad39f295a3c9d74b275d1c8f0a72367ec8d38322fa0c7947b1ae46c6b49b1a558c668b718ce2c61ed7167d2c59f4715137c445930b7bec221db08875c2133707be6c1a64706932c1a4c70618dc00a12feef2bfaa56fe2c2bf2d46fc872becc66faebabe5deaf860abde5a2f7967bdc65af66d4bcb43ef1ccabc643aeeae8bb5792eba1ebad882ea900ba5ed2e97b3ba3c36e8877b9a63ae5c6796) (.leaf 0x0))) (.node (.node (.leaf 0x4b1dcad8ca93ca52c962c941c8cec86fc85cc7dcc7dbc7cfc6b8c66ec5f0c5ecc5d7c5abc524c4cac4c0c449c442c3fbc3c7c3c2c377c368c367c359c2e9c2d2c2d1c2aec2a8c277c15ec158c097c073c052c047c020bfe7bfb0bfa5bf8abf89bf4dbeeabebabe9fbe9cbe99be7bbe76be1bbe0dbe03bdf5bdd7bd7abce6bc7d90) (.leaf 0x0)) (.node (.leaf 0x6bc19c96ebc19c95e82f4397e80828fce666668ae5b56f1ee5b5604ee5b5604de01dfaa8e00017d3e000156ce000156bdb707879da9cb568da9cb567da9cad10da8b7762d9a6716cd586ce6ad586ce69d586bf3ad3951370d1d5a349d0b9e70ed0b9e70dd0b9e051cff7acb7cf83ce0fcebe148fcc31fc94cc31fc93cc31fa0fcb25cffec922a2b8c7eb392ac7eb3929c7eb31e6c7eb31e5c3e1f896c3e1f895c3e1f0fbc30c4fe4c2ae6585c257d2d2c246b04ac18d31a5c012879ec012879dc01283d2be17d561bc79fcf2bc79fcf1bc79e945bbc44e9ebbc14adbbb74b7dcbb169c8fba8d8318b9d1635ab914fe86b914fe85b914faf6b8f71d7bb8124788a0) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x42e70a7c227076c1cf062c173044c0fb03bc0d3016c05300ec036fffbfcefe9bf3afccbef6fbabea2fa5be1ef65bd8ef62bd76f50bc7af09bc02ef0bbb6ed9bb4eecfbb12ebebae2e7cb9e6e70b96ee5ab932e46b902e27b896e22b85ae15b832e04b7eede2b77edc8b706db5b69eda38e) (.leaf 0x6000000000002b74e000000000002b73da9ca5000000d8a8da9ca5000000d8a7da9ca500000008e5d586ba0000004fe0d586ba0000001794d586ba0000001793d0b9dd000000c10bd0b9dd0000002d00d0b9dd0000002cffcc31fa00000046e6cc31fa00000046e5cc31fa00000020a6c7eb3000000068d0c7eb3000000068cfc7eb3000000033b7c3e1da0000003df2c3e1da000000263ac3e1da0000002639c0128300000071cac01283000000069cc01283000000069bbc79e60000004faabc79e60000004fa9bc79e6000000383ab914fa000001148ab914fa0000011489b914fa0000007254b5e0ce0000008730b5e0ce000000872fb5e0ce0000007d46b2daad0000005d27b2daad0000002a66b2daad0000002a65b0000000000015bab000000000001560b00000000000155fad4e528000006c54ad4e52800000089aad4e528000000899aac35d0000005100aac35d00000050ffaac35d0000000bcaa85cee8000007ce0a85cee8000007cdfa85cee8000001680a618fd0000002373a618fd00000009a2a618fd00000009a1a3f5980000003468a3f5980000001e36a3f5980000001e35a1f0ed000000131da1f0ed00000009a2a1f0ed00000009a1a00941800000034ea0094180000001b0a0094180000001af9e3cf300000038ca9e3cf300000038c99e3cf300000027d59c8a7d0000008a459c8a7d00000054b4c0)) (.node (.leaf 0x6d6c88fb17d7debca1d7ace87deadb3c7a21d24e82a4c39cab80e72adff9ab0e0e4ada5b8fb4c9e3cad2b8a33dae18692f8512f4e144bcf829c9fdee49537b4d0edde43ef73b986dc340d76ed9f8dbb67df6dc178db4769b64d903d8771b3606097d7da1475e77ddd79add359dfb6d677ed7558e21d48c6ff500c7ed39bccb4a6d0ed186eb3461babd0741433fe410cf4550f378a4ccd87e97356353cd576df338078cce01df30fe14cad1f472ab651c96ebd3221e90c87d43321f50bc6a210f14eee0c458db311636bc3e6edb0e31ef9a) (.leaf 0x0))) (.node (.node (.leaf 0x6c677b0daebbf7ad98eaf2faac8ea4afa7f6e9fc3a4b3e8d87a0b8e82dfa082e7c379d33e5543953be533392b7e467790aae420f8e55e35338c5ae31678c20e2c638a92e25d78947e1ac3861de15f37ff3df19f7bf7decbb7918dd7cb75f1dcef77105dc37f6ff8dbca76f22dba936e53dac87679ad99ab62b1d827b609dd721f5ab3d62a757acd55535414d4f5353b692) (.leaf 0x0)) (.node (.leaf 0x4012831085de3cf300d6af1e79806b378f3cc007bbc04b52b555d5cd0d0aa2e453e8e0597229f4702bb914fa11c5dbb9f8e2bd6db6db6e0b76bc19c0b1cb5e0ce00ff5af067007f6cb6ab428bd65b55a145db2daad04d1583060c1852c00000915160000048a7b0000010ec57c4b2a6696bc9e9ae9af5a9ca505dcad4e5282edd6a729400daac372cccdb5586ba0477aac35d010e5561ae8086ea9f054655954c6b70969aa4da87dcdd49d42815dea25dccce1550fd01a0c9a85cee9617542e774b0b6a173ba0a274f41c614dea65b4ccd24d30c7e8c7529863f463a74c31fa1e00a3f5982cd651facc166ae8fd6601d2347b690f1bea276c993fcd1219f115e687c3b42d7943e1da16bba1f0ed00b5d0f6db3fe9e824e5087f14012831086a00941845f5004a0c22f67fde589a073f3d4cdc7d9e8dd98c7ccf38cb3385678f3cc08a13c79e6044fa9) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x6deedbed5ed1ec6ec5ec3ec0ebceaae9fe9ee96e95e90e89e81e80e7de78e75e72e71e63e5de5ce5ae59e4ee4ae48e3be36e30e2fe2de08e05e03dfddfadf4df0deede7ddcddbdc6dc4dbddb7db2daedabda8da3d96d91d8dd8ad81d79d78d768c) (.leaf 0x6bc19c000027e0f5e0ce0000057b796d56800008e21cb6ab40000470fe5b55a00000b77f0000000000c363800000000061afc00000000011c7db54c333333699ed4e5280000b0136a729400001cc9b5394a00000e63d586ba0000100e6ac35d00000806f561ae8000021e5a173ba0000caced0b9dd00006566e85cee80000a7af30c7e8000077899863f4000013eccc31fa000009f5e3f59800001d41b1facc00000ea0b8fd6600000079bc3e1da000035a061f0ed00001acff0f8768000027df8025060000751bc012830000057f600941800002bf6f1e798000052a578f3cc00002951bc79e600001063dc8a7d000039f62e453e80001cfaf7229f4000006b7b9047c000000525af06700001948ad783380000ca436bc19c000027e1b2daad000023b8596d56800011dbecb6ab4000047116000000000186cb0000000000a11580000000005086b5394a000047b95a9ca5000023dbad4e52800003995561ae80000403aab0d7400000b7d5586ba000005bda85cee80005181542e77400028c06a173ba0000cacf4c37f9435e5102a618fd00002529530c7e8000129469863f4000013ed4c31fa000009f5a5f611f246badfd2399a740da74528fd6600000750747eb3000001bccb9)) (.node (.leaf 0x541544d27205d24633d21d84d111eed0cf88d08953d08952d07cbad077e6cf87b6cf87b5ce63cbcd4a35cceed8cbee5ccb08a2cb018ccb018bca0aa1c9fb20c95314c8d9fac8d382c836c2c797abc7947ac70bacc6c170c6c16fc6b49ac64afbc63fc4c5a08bc38186c38185c36655c2c396c2c395c1ea19c13046c08b97bffb25bfa5b4bef748bef747bef085bec1c6bdd7c6bd9c01bd1081bd0ab7bc3251bc0267bbfc0fbba245bb937fbb5d94bb5d93ba9133b9c02fb89721b7fc0eb7fc0d98) (.leaf 0x0))) (.node (.node (.leaf 0x52d6e91fb485da290d0f0e8503427fa088cff6e7a5b3b1f9d8eceade74b3394f9c8ccdf0e6c4f35f59aebcd6ce6a0f34ff994bcc66662e3316f9875cbf365ddb2ea59717cb61e58a72be395c0ca71e505b280b93fbc9c964d1f25479282c940e461b21758ec1c6aee35231a738cf0c6416304f174f8b8ec5ab62d5716778b2ec4c76259f12b7894c91) (.leaf 0x0)) (.node (.leaf 0x600001017da9ca569cda9ca5366da9ca5365da827800dd90958abcd8c56a42ed586bb4afd586ba528d586ba527d0b9ddec4d0b9ddec3d0b9dd879cf14814fbce58d1392cc31fb22dcc31fab0acc31fab09cbb1d6e0fc7eb30bdcc7eb30bdbc7eb30051c6981642dc4e379cfac3e1daf03c3e1da2eec3e1da2edc360617d1c2ee2d943c2b4ae528c01283465c01283030c0128302fbc79e665dbc79e6054bc79e6053bb93e7999bb8775954b9acd5e8ab914fb566b914fb565b914fb389b5e0ce6d8b5e0ce426b5e0ce425b563ac63fb49b35427b30a4a0f6b2daad741b2daad096b2daad095b22bfc563b1c713b9db15fc7359b02127f45b000019f2b0000114cb0000114baf6763a07ad6636b3fad4e54198ad4e54197ad4e529b3ac59e8a27a4) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x438d87170da61abc33786670b4e144c27384ab079e0e5c17b82cb04fe084c0f981ef02f6048c0438062ffa5fc5bf657dfefb5df61be777b92f645ebdbd757ae6f50de7bbcb57912f1c5e32bc437802effddebbbb7773eee25db8bb3975faeb55d66ba877456e80dcf5b9af7336e655cc5b94d7246e475c808f) (.leaf 0x0)) (.node (.leaf 0x53014d8e885c823431882b9fef4aecff7a56e7cd376f37595659a8c9c8ccb69ab663493ab30aedb796ca3eccb651f5e4f171cb26eee01924a5dac87d992e43eaef72029f6b8e2aa10c715507e323eb3f14906738a42afac3ebd7fe1cc822f0ddc5e1860a9a2c3054d0e181a1f704def098012daebfd71a35f984f22fcc278f7e47a7abe2ed1b5f0bd946f24365b78bfca0bb9380b5dc9c056eaac4ef742b078b91fae4dc76142ee3aa9a571d1f79b8d7cbbdc560d8ee0ad7117056b87b75a0cfdaf18bbed6abc4569eb326b4f5992da63bdaacee156966d647bb36954d599a459ecaccdb16537eb49d) (.leaf 0x0))) (.node (.node (.leaf 0x53454d30e8d30e7d2899d1938d12e2d063ad031bcfcdacf92ecf0d4cea52ce5eece5edcdda5cc23fcb950cb58acb41acadaeca6a3ca034ca033c99e2c9839c9638c8bf1c7949c5cf0c5cefc57b6c4c6dc36a3c349fc2f77c2618c2617c1d7ec1cc0c1832c131ec111dc0bd1c0a84c06f5c023fbfc72bf21cbf1e8bf1b8bef3abed5abed59beaa4be3abbdc89bdaf7bd841bd4d2bd478bcc0cbc36fbc323bbf9194) (.leaf 0x0)) (.node (.leaf 0x43e1da02f59b0f87680bd65c3e1da00a2030252c333488c0128302566b004a0c09599c0128300075ef1e798026d0bc79e6009b3ef1e79800ecab914fa01342ae453e804d09b914fa0000aae037d043e94b5e0ce004ffad78338013fdb5e0ce001a96cb6ab401f32b2daad007cc6cb6ab400879b2d34f0ca23ac6071f9953bb0000000f8d2c0000003e33b000000099dabf9115555abad4e52801fcab5394a007f1ad4e5280168eab0d74019b9aac35d001d2aab0d7400749aa8102fd5f66a173ba02808a85cee8094e2a173ba02537a751b101767e9863f401b4ea618fd006d369863f4004bfa539e7d35a9691d73e72d0ca434300001568fd660008caa3f598000f4a8fd660003d1a2539230e67e87c3b405eb3a1f0ed00277a87c3b4009dda1ef20c9c6428798f37eb3da1ded862cd8286d58d93e7ca0e08af8b0ba834faa64ccfa0ba4049788a8129619ae8da00941812b368025060109ea0094180427679eead5461a9e6b9137fb1a78f3cc0487eae) (.leaf 0x0))))))) (.node (.node (.node (.node (.node (.node (.leaf 0x59f62d7b59d5752d434ad2746d0f41d033bcd734ccb2fcb32bca325c831dc7319c5b11c3b05c12febeef9bd6f3bbee9b9ee6b92e0b76dbb62d7b4ad1b32c8b1ac2afebdaeab7aceb0abaadaa2a5a7a9c8a) (.leaf 0x4c31fa00033ab30c7e8000ce9c9b92be2be2c71facc00030a2c7eb30000c2871facc0000a5cc3e1da00159f30f876800567bc3e1da0002817004a0c002994c01283000a64f004a0c0009aebd60305494032f1e79800269abc79e60009a66f1e798001ce9b914fa000cacae453e80032b1b914fa00082beda48a4154525b5e0ce000a3e2d78338000936b5e0ce00024d6d7833800060fb3dd9b380e92accccccccccfbb2daad0009176cb6ab400157eb2daad00055f6c00000003d62b00000000f586c0000000109bad4e5280078c2b5394a001bc0ad4e528006efeb4c4ea425dd4acfd8a22721feab0d74001d2eaac35d00074b6ab0d74000459a85cee80051daa173ba000d56a85cee80035569879ed25e6aea618fd000277a9863f40009dda618fd00019d68fd66000825ca3f598002096e8fd660001851a235e40000c8687c3b4002b3ea1f0ed000612287c3b4001847a00941800c0aa802506003029a00941800532a78f3cc0033de9e3cf3000cf7678f3cc00134d9e1dd5be80e1e7229f4003b949c8a7d000ee4e7229f4001959b2)) (.node (.leaf 0x6fd4ef785f7bbf2ddc500ee27ff65e83ae063d52d3e8d6a745ff3a1307d083fe835673f01b9f80bce99ce475cf236d390571c588fe23f7711fb787393c1575e02d36fd7177cb97bc7b9dda31eeb3db747f3b94badca5cee47876a293b32e9d8ac26c44f75f46faed68d76b3ebb00b5b9adabc8ad572fea987b51eada8588d3aed69846f4bed3a575bd28996944c744f61a1e56d07fde7d3cb393c39bf15cddd666ed2b376939b82695) (.leaf 0x0))) (.node (.node (.leaf 0x78a1f10be20fc1ef7e1ebf7d767a92f42de7e7ceaf9abf2f5e5c7cacf94df27fe487c81f87ff0ede1cbbfd77daef17dc77b3d764bec73d8bfb0c75deeb89d60baa1f4e0e989d307a5274a3e90bd1c3a15f425e845cfcb9eaf3b7e6c5cc8396972abe54dca9794bf290e4f7c9279237233e421c8078d071828f) (.leaf 0x0)) (.node (.leaf 0x6bc1a051d783409faf06725f5d8636ceaac78abd31bd5479b591ee72dab76ee5b56edbcb6ac09f913277c71d0323ee2e043b3c000343b8000686f0000ab6de38ffe5ba6ba6336c41ed46d4e6a38da9cd46fb5396ad3632022fec4cfb78d86a58afb0bc80c3608a6846b24e893d586d045ab0da087561b39aea5708f1d29e56fba224879b43e5b84e85ed900d0b9e70fa173cde342e79bbe6503778cc31fc959863f85330c7f09e5f784d9c90591c990faa4c31fad14363f5a285c7eb31e78e8f40d317137c2e2c212e4c55b36c189add073135ba0de1f0fc4bc340be5382c253eb039c9b360739365c012879f7c8d38faf4c3c115e9878219f) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x6cdf65faf3d64eae755baabd44e9f74f7a4dd1ae8bf45ba21d08e8174079fdcf6e76f3639abcc0e5e72b7951c98e46f22b8f5c72e3671af8c1c59e29f0ff87dc3be126feb7f3bf4df86fab7bfbcfde56f1b77bbb1dd76e83723b84dbb6dc36dbb6cdb0ed5f6a9b4f8d) (.leaf 0x7229f400000152cfc823e000000087aebc19c000001654baf0670000005951ebc19c0000010e6396d568000004e3ce5b55a00000138ef96d568000001533e0000000000199cb800000000006671e000000000002ac36a7294000000f0cda9ca50000003c2f6a729400000044dd586ba000000a203561ae8000001ed8d586ba0000007b5f42e77400000598ed0b9dd000001663742e774000003e70cc31fa000001e34b30c7e80000078d1cc31fa00000013471facc0000006d56c7eb30000001b5571facc0000000f1bc46bc80000003fe70f8768000003b6ac3e1da000000eda70f87680000004d1c01283000002b6fb004a0c00000adbdc012830000000362f1e79800000371abc79e6000000dc66f1e798000001c65b914fa0000013c22e453e8000004f07b914fa000000a96ad78338000004c62b5e0ce0000013186d78338000002ca9b2daad0000009c7acb6ab4000000876b2daad00000021d6c00000000009078b0000000000241dec00000000003339b00000000000cce2b5394a00000f216ad4e52800003c856b5394a000000786aac35d0000005e3aab0d7400000178daac35d0000003db2a173ba0000065eea85cee80000197b6a173ba000002cc7a618fd000000f1a69863f4000000312a618fd0000000c468fd6600000048f6a3f59800000123d68fd6600000036abbe)) (.node (.leaf 0x4322a2f0b1c4cc1967a70655d5c171167052064c0b399b020827c0709bb01c26dbff43eeff6567bf070d6fac3f8bd8c9f2f435a1bce331af31941bcc17baf305edbca90aef266debc53272f14397bc02722ee9e6cbb5d182eb5d10ba07c66e64cd2b9863b6e526ccb949b2ee4e7d1b8ec19ee0ae3db781712dd58ceb6b644ad82258b603ed2d80fb3b56d9e2d249e2b40babace55c0b333412cbc448b2f111ecaa589b1de3a2c710bab1b697ac3d623b0a25eac163c4b05393ec0ee0ab0078dac01e35b004ebebf5e36afcf0e6bc495d9a) (.leaf 0x0))) (.node (.node (.leaf 0x5499f5183d3ee34e4fd38474d84d360f4915d179b44ccd06134069d001b3f04cf83f3d39cf1733b1ecec773a78ce99339f7ce6b73884cd83b35d4cd73334a0cc89b3199cc3c72e51cb75f2bd3cabd729c6ca7172774c9a0f2678c95cf2483c8d5320e7c813b1d87c64131903c626b1781c54d70e87c380f0cfdc2ba30abec2abb0974c25cf0917c23ab0839c203b070d92) (.leaf 0x0)) (.node (.leaf 0x78f3cc035bea819999abc911456f1f914fa3816f229f41411e453e8281fc00baaf87f6ef9dd616ebc19c0979d7833812efaf067007ff2daad1356e5b55a26abcb6ab428bf875bcb9acf037a22222e0000048a9c000001fb38000003f5ee2110965dda9ca5126db5394a24d76a72941776ac35d2fd0d586ba5f9fab0d74043b5140164e9685cee9617d0b9dd03e5a173ba07c73fe08613ee618fd18eacc31fa2d019863f459ff2cd27bfc1e4ce4cc67dc91659771f90c110bdaf1fc36bca3e3f5982cd6c7eb3016698fd6602ccf1c4629221e1f0ed1a9ac3e1da353387c3b42d7b0f38f019b614f2cb1bcc0ec19d13b8025063783004a0c6efe00941845fbe950ae69178f3cc7f52f1e798fe9de3cf30228bc79e6044f76ce00003ee453e82825c8a7d032ab914fa06536bc19c154ad783382a8daf067025ea7) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x573d72d6cd67d60d5ed5ad55d4fd4cd4bd49d45d42d40d3fd3dd37d33d31d30d2bd1ed1cd18d10d0fcfbcfacf7cf5cf1cecce3cd4cd1ccdcc7cc4cc2cbbcb8cafcaccaaca7ca6c9ac97c92c91c8ec83c82c7cc77c74c70c6ec6dc61c5fc5ec568c) (.leaf 0x47eb3000001bcbc64824865bf6e0c3e1da000048e4c3e1da000048e3c3e1da000035a0c1e608a60dd81ec186f97dd49c3ac0128300000c00c0128300000bffc012830000057fc012830000057ebc79e600002dd2bc79e600002dd1bc79e6000014a9bc79e6000014a8b914fa000073ecb914fa00000b52b914fa00000b51b63e966666668ab5e0ce00003291b5e0ce00001ce0b5e0ce00001cdfb2daad00006846b2daad00006845b2daad000023b8b2845aca6b2a5db0000000000af2b0000000000af1b0000000000a11ad4e52800027e4ad4e52800027e3ad4e52800011eeab0159999999c1aac35d00002c6aaac35d00002c69aac35d000002dfa85cee800057b4a85cee800057b3a85cee80005181a857fd54e37b41a618fd0000b022a618fd0000b021a618fd00002529a51c18e7ac98eba3f598000177a8a3f598000177a7a3f59800000de6a1f0ed00002472a1f0ed00001050a1f0ed0000104fa0094180000eb2a0094180000eb1a00941800006009ed995d6bfb2739e3cf300005cbe9e3cf300005cbd9e3cf3000016e99c8a7d000005a99c8a7d000005a89c8a7d000005829c8a7d000005819b65c92492494c9af06700000e709af06700000e6fb8)) (.node (.leaf 0x6f74ffdd1c63b5bb1f696baeb046bd56c57a66a074cd3fe8ec09ccf44396b4ff294c0e49fedc7255b8e4aaf18af1e2e71dc5b1a38957a70d06bdf4473be4a877b7fbef6ff6dece89bd06ef79c29eef2c6dde58bbb4beb756336e9f83dcdbc9b90feb6ac83ecb9ecd8f8cdb10dcb621b8ebfde5d7ddadae93ef5c7396b2dcbd54b97a97973515e5e9d528d378b9a6f16f4b06f694459d15a79a2225343e626833c8d06047a0116f3e335e7c3dbcec5359d8a673a378e7130897) (.leaf 0x0))) (.node (.node (.leaf 0x44886234711298841c3c361ba30d9b866ac2e5615730ab784c9c25d612cf08958375c12f6096703a3819cc061e029700b18051bfa55fd26fe577eb6bf4c5f556f9117bf8bdd8deb32f2ed78d2bc1e5e0eeef4d7793bb98ddb16ed5b7674bb35dd842ebdf7598bab15d066e75573a9b9a3dcb26e40b71ffb8bf5c432e1ef70e8b850dc0f6e045701391) (.leaf 0x0)) (.node (.leaf 0x587dc04fdab0d74a53561ae84e6ac35d09bd1d6a6c17a173bbd8b42e7746f685cee8ddcd7b21d919863fdd2330c7fba3e618fd585c92fd7f0b924098f4b1facc42363f598845c7eb30bdd8d302c85b120608b8e1f0ed924c3e1db24787c3b45df0ac60537e0104d9f7c01283fc1802507f7f004a0c0c5ff50fd56bfbeb9ba77efad391af1e79fd15e3cf3fa1bc79e60557364d712ae5a0137cdca1f590db914fb5677229f458ae453e8b0dc22bce77b755e90fd6dc68a13ed8ec6cd2db04aa800b5e0ce4456bc19c886d7833909daab1e2acb5286f02369e042ecad0410095d986dd5dab2dab153d65b562a76cb6ab425d95a5828fb1a4696d962bce04d6c50a41d7d848e6a0cb017805c160000271ac00004e2d800008a6a3) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x71ffc6bf193c53f11fbf8eebbba2edc7b5ced5fb36ecd7b1dec0badbeb33abbeae3ab7ea77a8bea13a78e94ba2ae8379d6e6ff9afe60f97ce5e7965e55b953e53393de4bb92ce42b904e3ef8f6e2db8a2e273890e21387ee1f7872e06f806dfdb7e8df9f7d9df577d2df077bade8b7948e) (.leaf 0x5a9ca50000000c69cda9ca50000000c69bd586ba00000006360c4)) (.node (.leaf 0x653304ce48ed05e3dcb5ae3dcb59e162bb1df69ca6de8a941de26c9cde26c9bdd7f6bedcd2858dc35d21dc146bedbeff08db24fbfdadf57dda5f559d9f5d67d8c6140d8c613fd875191d56e051d4d1025d4d1024d454ea3d3b297ed3b297dd27175cd21941ed0c620acff7a57cee96eecee96edcecd17ccebb668cd6b72dcd10870ccb7091cb893ebcb651f6ca6b527ca677b6ca677b5c8a53adc792c34c715508c6de259c626642c626641c60f065c5ee3ecc582536c559ba9c4d5390c3da546c3a5b23c3054d1c223658c223657c186f4dc170ba5bf309e4be688aabe5b94e9c) (.leaf 0x0))) (.node (.node (.leaf 0x773e1ed747dac97b591f61e3ead2fd591fa6b6f4aa7e9433d10ef9d3bf37c3e5f3bcb8cf9245eff25dfe47bbf2f76b3edfb7d86d7b0c47603beb8d9d65c3aaf8f50d9e9fc1d3f7fa7b17400be7a99cec5b9886f2b0ae4675c8ce7911ef1cb9e2d2fc4eff894ff0f98e16c3c24337d456f8d1df19dbe3377599ee72bdcd97b9b2b71ee6dbd6dacd9b541b69c1ecf34d9e67b3c8b666aecc0793) (.leaf 0x0)) (.node (.leaf 0x78f3cc0487df8f3cc01368f229f4034e6f229f4034e5f229f402685ebc19c061daebc19c061d9ebc19c009ffe80ac408551e5b55a01296e5b55a01295e5b55a00f99e57aa000168e4a2de2035ae0000002502e0000002501e0000001f1ada9ca503768da9ca503767da9ca5003f9d7447fca6dad586ba01cf8d586ba01cf7d586ba003a5d0b9dd03ed0d0b9dd03ecfd0b9dd0129ccecb1a7a843cc31fa00da7cc31fa00c8acc31fa00c89c8686000024c7eb3002586c7eb3002585c7eb30001e9c651ba91fa8c3e1da00870c3e1da0086fc3e1da004efc012830afdac012830afd9c012830084fbc79e60243fbc79e6000eabc79e6000e9bb1be8ba2eab914fa01a73b914fa011cab914fa011c9b7ba7f3967fb5e0ce030edb5e0ce000c0b5e0ce000bfb4ed0e588dbb2daad04d1cb2daad04d1bb2daad0094bb0d06ebdd98b02271d305eb0000001281b0000000972b0000000971ae4a32419bfad4e5285d72ac) (.leaf 0x0)))))) (.node (.node (.node (.node (.node (.leaf 0x65bcab94f26e49c8f9071ee2fc4787f0be11c1b81efddf3bcf76eeadd1b9f72ee4dbfb676b6d5da7b3f666cad93b1f606bbd65abb55ea8d2fa5349e8dd17a2b44685d09a073fe7eceb9c335667ccd98f3065ecb195328e4e8b) (.leaf 0x47eb300001507e3f5980000a83b1facc000022c98fd6600001163c3e1da000148561f0ed0000a4270f87680001f3384e2d135a656cc094b0cccd4f36009418001651b004a0c000b28b8025060000c5abc79e60000bc45e3cf300005e1ef1e79800006617229f40006bbeb914fa00035dedc8a7d0000ea0ed7833800060fd6bc19c000307db5e0ce00005075a44795aed00d2cb6ab4000503565b55a0000c7eb2daad000063ed8000000009a22c000000004d0f6000000001c1aaf1dfa2587d55d6a7294000ecbab5394a000765b5a9ca5000075caac35d00011c2d561ae80007d42ab0d740003e9f50b9dd0005a54a85cee8002d29d42e774000996e9b28cdb6dc1454c31fa0009a56a618fd0004d2ad30c7e800001a68fd660000a3b147eb3000051d7a3f598000045950f876800088e287c3b4000446f43e1da0001485a009418001651d004a0c000a63a802506000531b3c79e60000bc49e3cf300005164f1e79800028ae7229f40006bbf3914fa000147c9c8a7d0000a3dcd7833800170ba6bc19c000b85b35e0ce000183f9af0670000c1f4d3ed66081a8a665b55a0004e3d32daad000271db5)) (.node (.leaf 0x6b6a9fabcb8e99a83a4a17e8bfe3a2ff7e7e42f9d436e6755395beee4c67792b78e41dff8e7d8e392af8d527e2c47b8b11de2c3577f406dfae6f7e44fdf4a3b7c2fbdec2d777963ddb94f75a3add2c7b747f2dd1fc7747ecdd1bc3728ffdc6ab36f215dbaadb6884ed9810f656fbd91587621b9d880b35f46ed7d1b75e4fbd76a735917ad5c6e3567b9d4bc9350b0cd378bb4c117d2fb4b4bed1d1ad7344b8acec537393c2ce4f073869ccde6df3733c96) (.leaf 0x0))) (.node (.node (.leaf 0x5c7cdc7bdbe5dbc8db59dab7da7bd9e2d98ed8f2d898d883d874d7bad7a7d77ed72cd6f3d69fd678d5f8d5ebd535d526d4c9d49cd49bd498d44bd41bd3dcd3d8d387d328d29dd29ad24dd211d180d0e2d0e1d0c6d0a0cff2ceadcde2cddecdd0cd75cd5bcd3fcce6cce5cc98cc64cc5ccc53cc37cc14cc0acbd2cba8cba1cb1e90) (.leaf 0x0)) (.node (.leaf 0x6bc19c88f5778bb8fa7ea46ebce6ce148e5b56f1e72dab78ef96d58a9fc5d28e05e273916f70000be9b80005f4bc00004e3dfa40b376f5f18c2f6a72b441b5395a1fda9ca6f9eac35f9d3561afce7ab0d7478d148d135685cf073b42e78145a173c0a1cf5ce9bfe7194eeab336a95cf98f35784cc31fb596618fd07b30c7e83b96c758d3c96bb9a1e3f59c9531face4a78fd660a2c7320f12e2a48aaa7133bd70d88edd8bec3e1f0fb61f0f87d70f877afd87c3bd7dc30b335be13f00e570847d2c5809716a0c02c3545e00941e93004a0f478025061bbc79ed81de3cf4a2af1e7a5137842581abbc44e9edd8b4e47ee577acf7722a01a1b914faf65c8a7d7aed94c18416bc19e34a1) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x4f733cdcf2b3b9cebf3aacdeb377cdbb365cd93359cd37332ccb331acc4f30acc0b2fccbef2f0cb1b2b9ca8729eca63283ca0326fc99b233c89b20cc82f1f1c7bb1e2c74f1cac6d71a9c68b19ac66715bc54714fc50f131c49711cc44b110c4370fac3e30f4c3bb0ebc38f0e0c32f0ca8e) (.leaf 0x50b9dd00000033bf742e7740000001ed8d0b9dd00000007b5f30c7e80000009e1ccc31fa0000002786f30c7e800000084a8c7eb300000001273b1facc0000000279cc7eb3000000009e6f0f87680000011220c3e1da0000004487f0f87680000001f6bc012830000000f04b004a0c0000003c11c0128300000000a9af1e7980000000dbfbc79e6000000005d2f1e7980000000173b914fa0000002458ae453e80000009161b914fa00000015c02d7833800000014eeb5e0ce000000053b6d783380000000669b2daad000000766e2cb6ab4000001d9b7b2daad0000000a8aac000000000015f84b0000000000057e0ec000000000001791ad4e528000001f96ab5394a00000011caad4e5280000004726ab0d740000009fc0aac35d00000027efeab0d7400000032dfa85cee8000006085aa173ba0000018215a85cee80000003db29863f40000004f0ea618fd000000105329863f4000000414ba3f59800000019dba8fd660000000676da3f59800000004f3a87c3b40000008910a1f0ed0000001ef9287c3b40000007be3a0094180000038e52802506000000e393a009418000000782678f3cc00000070749e3cf30000001c1ce78f3cc00000000ba9c8a7d000000392a27229f4000000e4a79c8a7d000000122c66bc19c000000fa8c9af0670000003ea2e6bc19c0000000a77996d568000003b37265b55a000000ba4e996d568000002e936600000000000afc2c2)) (.node (.leaf 0x4f9f75d9dd564f3ba5bbe6f1498cde292f9b396c3356353e6937e7cd2110199d838330c98a655498cca677b7945aabb25baf464b75e7c8a53ad910f4871de2bf632ea62c6266438bade6314eee0629ddbfc4e2ded88823eb0e96c8e1816edc302c9b849011f088d9660ece59c148191829031f012e2d60153edbf8d6d97e74926fce7c2df3f5febe5b94f7cb729af6327c5ec64f7bc8ed8378d6972f136b35e0e9b4bb26b4f764bc8aeb4624dd656c5ba07c65740f8c6e6416e5c66137b8cae157176116e2d5995c1dfd5b7835336edd256dd58cedb5b2249b) (.leaf 0x0))) (.node (.node (.leaf 0x4496b89067111661b37c35d185caf09fc6130cc21f983b83076160d54c1a7182d7305ade097bc0f45817a30295e0463c04877f92efec25f901bed5b7d486fa07df22fbe1537c0caf7055edf8bdbef7b79af66d5ec20bcd8d78fb2f176de210bb7af76b26e9a05d33fba3257443ae5c65c965b8dbb717c2e22edc098b7f936fd5adf6fdb8a9b714d6e296dbe2db5e2b6b476d17ed9dedb1e293) (.leaf 0x0)) (.node (.leaf 0x4c31fa04eff2674a29d00c7eb30073b31facc01cebc7eb300148b0f8768108cc3e1da0422f0f87680672c18269aaed7049ca10fe2c0e270a5bd3004a0c453cc01283114ef004a0c0e8bbdc2412168af1e7980321bc79e6003daf1e79800f5ba949507516e453e84716b914fa11c56e453e807dab5e0ce058e2d783381637b5e0ce01742d7833805cfb44a139bcbecef99f80f1b2daad04d12cb6ab41343b2daad01c82c68259b493b0000010ec2c0000043afb0000008c42bd08c7b6d3ad4e52805bab5394a006cad4e52801aeb343249d0aabb843282f2aec0680682aac35d04d5aab0d7408eeaac35d023b6a936a1f737aa26f0f99eaa173ba0b25a85cee8289aa173ba0a25a618fd0f0029863f43bffa618fd04c3a979682ceb8a4204315d5a8fd6601d22a3f598074868fd6600e76a1f0ed0211a87c3b402d6a1f0ed00b568576f2c2b7a0094188a7a802506210caa) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x458e28f12d88ac3f61e30e7858c2be14b0a384ec1ee0f3073834c14607b025807bff5ff6fe97ecbf4df76fb57d9beb5f4ef957bfbd4de9ef43783bbbdddaedb76abb45d72e95747b9f5ceae7172eb965caee4b71db89dc42e1d70bb825bfadf36f3b795ba6dc96e38d) (.leaf 0x50b9dd00001e5b7a173ba000006def30c7e80000f5556618fd00001eaa9cc31fa0000057af8fd66000000a02f1facc0000001da63f5980000003b3c3e1da00001d0c587c3b400003a1870f87680000048c600941800008b7ac012830000116f3802506000006a16f1e79800001651de3cf3000000336bc79e600000066b7229f40000044eae453e80000089cdc8a7d000000207b5e0ce0000057b56bc19c00000af66d78338000006e7596d56800002ddeb2daad000005bbb65b55a000007166c00000000016aa58000000000238eb0000000000471b5a9ca500002194ab5394a00002c0456a729400005807aac35d0000043c95586ba00000878eab0d74000002e6d42e7740000796ea85cee80000f2db50b9dd000014f5aa173ba000029ead34c0cf359c0275a618fd00001eaab4c31fa00001de229863f400003bc3d3017eaaaaaaafea3f598000001e6d47eb30000003cd68fd660000000ed5192b0fac687e17a1f0ed00000e86343e1da000009f7a87c3b4000013eed02081999999a89a0094180001d46d40128300003a8d6802506000022decf34655555556389e3cf300000831d3c79e600001063678f3cc000000cdce453e800000d6e9c8a7d000001adb3914fa0000022766c9ad1a3468d24cd7833800004fc2bb)) (.node (.leaf 0x7d4162fcfd7ffcba5efb424dfb233dfa0139f982f7f8dea4f89e52f804cef804cdf7800ef5076df37360f29366f2361af195c2f15efef12e42f12e41efe9d9efd520ee6d3eec07daebfb98eb7f5aeab62aeab629e9ef00e6d4d6e65b52e5f8a1e5e224e58ce5e54171e4ada5e49fece49febe1e7cee063bde00f1be009d7df3159df0b3bdef569dedfeededfeddca3fedb5c2fda91b9d973d8d973d7d91e01d8b0ead82d7dd71ce5d674a6d63a02d56ae8d532abd4f63cd45ca8d45796d4579598) (.leaf 0x0))) (.node (.node (.leaf 0x6896f423fa0cbd05ce82373eff9945cbd8e56172b079513ca61e3bef1ce38e6fc6abe316f180f8895c405e0b87046b8055be8cdee4eef6b77b3bb01dd7cee7ab7249b7c9dab0ed5036a5fb44bd9e26c79363c7b1ccd87eec13f600fafd7d7daeb7a35ba1adbbd6946b49754d5aa69d52aea4075115a84dd3f9e9ebb4f47a6c2d34de99a34c45a5c391) (.leaf 0x0)) (.node (.leaf 0x65b55a0cdf256ad2133849e00047c183060c2e0000101770000080b7800001273bfc88026dda9ca5709ed4e52b4e36a7295a6fab0d7695ed586bb4aeeac35d542755b8105c5a8d06d6cdd0b9dd879685ceec3c742e77613199b378205cc8a4ccd4e618fd916b30c7ec8b39863f401eca4448d086514c3e33f213bae2278fd66093fc7eb3005163f59802871bd2c062d89a141947c3e1daf0361f0ed78170f876861986a9bb45bc10b8fc5d6069e85613024dff28d802507e72c01283465600941a326f6c5d745f78f3cdbd8bc79e665d5e3cf332e6ee4f9e66774182f134b914fb3895c8a7d9c46e453ea0116d54b5afeb5e0ce6d85af06736bed783381f969c1379eeb32446386596d56da4acb6ab5d0565b55ae81b2bd500fcd8c5e69b1ac000067c96000033e3a5) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x52c3a54b4a76949d26da4c3492e8e5d189a28f438e850d09fa07f3f667d2cf879e4b3ad6748ce5f9c1738166a8cce799c331ce610cc1b97b32eee58fcadb950f29f652bca419257247e481c8b990f32166423c8138fdb1f763c4c7878e9b1ce6387c6a98d3b1a36345c67b8c07171e2bbc4d788b30fae1e38f) (.leaf 0x0)) (.node (.leaf 0x44a8154b0faf5fec3ebd7f70dfdeb1c366113f045b79ec0e726cf0025b5cc0096d6efcc4053bef447defa5c068be25ad0ef4c3c11bc5fe502f17f93fbbdde926ea07e5dba79a41ee6c4543b925c9eee433e2bb8ec285ae3b0a15b8cb7f66e2be898b8854d26df6b3bab7d5d2b2df07a23b66478eed991e3ab6223a5ad6abc44b5aaf10ed2afc40b47c8d92cf1cf94b3488936cd080c3b2bd5072ca66098b299825ec9085d1b207f002c709ca9b061876ac167aaeb01d848abed394cafb4e52ebbc87dcaee3ae5eb6a9897ad9615ceb658572ad1e251eb3ebaceacfaeb36abebf98aa68812aa9a2049aa380536a62929a9e) (.leaf 0x0))) (.node (.node (.leaf 0x72704f1715f13dbf130df074cefc29ee280edfb6edfb5edabaed916ed653eb4a8eaf50eae00ead28ea5ade8016e8015e7e03e71dee621be519ee4bffe45e6e253ee253de23f7e1d19e1ce0e1664e1440e0f3fe0b01dfa8cdf6a0dcea0dcd96dcd95dcd78dcd33dca5ddca5cdc5fbdbd0adaf71dabb2da7a4d9c43d9ba1d873ad8256d7ef4d7ef3d7ce0d7782d76b4d72dcd71cdd6c88d5d88d4339d3dc6d396a94) (.leaf 0x0)) (.node (.leaf 0x50b9dd00d189a173ba010c5342e77402189e618fd00360ccc31fa006c179863f400c8eb2b6fcdfb23863f598005274c7eb3000a4e78fd660002ac30f87680288061f0ed0050ffc3e1da002e3383e23bdca7e7004a0c001d76009418003adc012830001037ec84e01a71af64cd2495365e3cf3001d94bc79e6003b2778f3cc0069b6e65c3b542e65cbc29999a68b914fa0073637229f4000152e453e800029db1f4b333368b5e0ce001a956bc19c003526d78338005a4d9fee28b623ab34202666eb765b55a0079d6cb6ab400879596d568010f1b1253b1e5fb5611ae470c982c0000002676580000004cebb000000010b15db90539782ab9b2bf237bcd7108849277ead9d3000010b5a9ca5005d32b5394a005a356a729400b45abc89a9387cf5586ba00cdcaab0d74019b8d561ae802b9ba96c2e2be46f50b9dd014042a173ba02807d42e7740218aa618fd00360d4c31fa0025fa9863f4004bed2c40644f69fa3f59800527547eb300046528fd660008c9d129c918733faf) (.leaf 0x0))))))))

def zZeg:zZcL := (.node (.node (.node (.node (.node (.node (.node (.leaf 0x10054488e1108185100a4410803a20c5850c0c188022214c8430804a208403f10b0020cd043200871c10e20098831e10c201d8821005c418b0a09082021822103064c20980428f09314222030420178821006c410805a21508410d0852410c200b88210044410e0831a1042c442060d0041990861007c410e08524104a021460418803220868419108516141030e30208504880c1080262086841080222145841980862210428242060c58410c085221048020c80410a082121064020840410002f39710b4e58a2b39528a6e51a27e93a89ae4c4258925090246422390707f23e61e98f0073a3801b18d186663201868bc05a62c01568a284ee26412388d044220e0fd87783961b80ca86082be14209784481fe0ec06c82d814609003e81a80ae0440188078016000) (.leaf 0x16694410b4b2208502313bc4786841410a42a20d88d140a090838316344438b4222184ec91039c40cd1005440111060429038847a205d8c090830518074428b55a21c5aef10e29368858e20378c090830515834438a69221de8d0b0a0910382154dc410973e24008810e202388282143bc4bdd14323052e2ceb88711aac416f101b4786858504842470bbc620c589910a2f8689f118c44415100b440211c16121080a2d3988515aec458b47220c524f10d64402314222060e29bd880322008a93028712dfc41751039c401716141070e2db28851495c421310144605041810bcf621c5e25116265389426206391102821776c410a20a25978c0b0910302129c441f3103cc70685041c109446222f8806254282420e18588511a2e9d88a173c4410b91a2084e13114e440e5161220622283d88fc220598a0828216964418a7f62085e6110c2d0888215c1c4188456204d8805a201388042200d8a0840b16ab4410b4ae22c5b511162290886162105880422480c14537510e29a48877a342c282420e0c534f13bbc6041010a7ae20851af12edc589041430a1de25ee8a191028617cfc410a38228be891020213b3c40c3101e44065121060426178941a20178a11103026fbb769b26d3c68fb40992ac3c60fb0097cab8c5b7ac615f6aa052ca8f13969ae4c8a5d12028e4463a2a90a28003ca9de0e3e7023729a50cee6282e39598a9252c28793c893244821590387e23d41db8cc06262f616c89d84b22020e186982be11807d82f00b2000)) (.node (.leaf 0x1033c4093121040625608821145c418841220840792614221050620b68803a246081c404f1008c401320404248b885135244188516214411d26141210506209b8805a8060c423f106249a885100e470689041410806a20168b0a1028a101fc4013181220504233e8821113c41880be20128d090828b1078c4288a6220841ef104208b8803a282420a08404b100c488c1028807e20158c0a08287103f4402f2210406201c88022484420a18415914323041621da8821029c4011181410514210c88711e3c41082ea20842e310621458821130c428900e2344a0f10c22d08a711304438830220c408114423043823b588a12624410930629441ed10423e988210b6c41081e2201b8b0820210124786050484181899ce21840c9101144881010809a20148a20203103d4402f40306277988b114a44108022302c286440c1841af12e204188082302082c4eeb1162362885104fc404d1210404277188754ca9f14bea42502a7192fa9604a1a4991d28b244aa1e10767f43d69e40ee672c3879bc8daa68e3279820b925822a694c09d24cc25792488ea45821d90788023e41e38ea86ea35819d8c786022e41638a204862260f386a02e215409b83c81aa09603c817003a000) (.leaf 0x0))) (.node (.node (.leaf 0x1028c438803e382c408084123106201f893018a10054510841018808a2c246081442bd11a20db88210f6c431b08510ae445880c221440171814122050e205188210cac41881ba20c4683104212a8861053c438835e20c467910e382c486080c424910a2037883119bc410807a200a89082061011c6848810288096214447f10420118b190820390116200c8b0a202061016441080a620c40131a1412205042037882111cc41160831006c401322104062023882100fc705041038811e2084105104205f882101bc431003a208439f10c20898821008c5088c108881d2214439910420b48821004cd04841018802a2c4840808b8410844e20840151004c48c10288106208411f10a21c68831188c4108c3e21441311162025887457a1e90ba8303fd9f18f5278c3b79d70e7e7223729b20d5668e3389950c6e61a2fe9748b6a5982bd94f0a0e4ea266926090a45021990587b23bc1cf8e3069a33017d8b785822a414389a849a2300fd87783821a40b784e824e10a06582b812207402b80e803a000) (.leaf 0x0)) (.node (.leaf 0x12c4c410807e200d8802a34302860e0c55ed10427ad8821537c418a0a6218454d109345048814509032200c8e0a091030615f044109e1624c57b91042b4d88711ecc40171614222060c28ac8851089c40331006c605041810a3a220848711005c401514121060c27d788311694405710055010189aea2084e771042bd288b14524410a96e208404d100fc403514223061a294788b101444033100c4401114206062a518861173440a526204062af488214604458af22208458f14723041c29d08871484c410838e20288802624a0a14467110094685850418389a3e24c4c9312e2630883141f44508dde23459018210dcc409f14125051628a188b100dc4035100cc4023141060c2bbd885115b44031161412306162aa98821398c4188eca226989082021057440311007c5048c1870817620278c1b0828712bfc4109eee2144739100e4402312105042b1888212e3c470843a20479418203147bc4509a0e2084b5510a21f788436288080c4e7f10a24e38825bbac595f2adc55faa894b6a0c4f7a74936a9984a4a4b11a68b642ea100fee7da3de9e80f067663869bc0d1a6703189850bee5da2d29620ad651a26592b892247422b90807b23bc1ac8cf05da2d015989d04361d40db866829212c087834016609603c80e803a000) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x4037104200c8b0a102021019c428838220878904881010807220c404910a201d88210c1c438802a2844408184013126031a2059882100ac450819221c4135104202988310064604881028803e38242080c4087106203888352106200d8802a40608408510620098d0b08207103bc418e0c0b10203100e4450818a21c41a3104200c8b1108206100445940c28805a2084017100444841010e12091020610b1c410858a2144063116384c242080dc042880422c244080840e110620208821004c705041030856e234401d1a30306200f880224060948458813a20840d91066824c4113104214f885100c4478c0b0a0910282100846848410108056214409510c3c382c20814406b106200e89281871042441082ea208402d1042065883462a2410e6856415a038fe27d43db9e08eaa73838d9bf8dc26c43479968c7a6203069758b725842b394f0a3e50227292c09064662138ff07be3c21d28de86ce33218a8be05862a613c890845e2120fa878838a1a80c5856024610607482f814207402b80e803a000) (.leaf 0x15bf44221101c440151a1412108042c0f89a4620258a09103061711c410a02a26678803220098f0c0a090848317a54410c19e20856ed1496458508881810b6e620856c712c6c4319141210606291c890b2218d8808e2460c14636f12623b388c6e2063880e62c48646104c60d91042f4588517014458a4d623c18d13391830517ae4488c5b620c5b5b10a30a088e16924428b732214523713ff44029100544941850a30621b98852220488c0a0838b166d4438b7822085825130b4408514121060c2c818851576c4fa11c181614107042f3c88517694410b5a62085d151042f8a8821699c410bfba20c5c5b10a2f3888b1607c4d231012c504841818bbda208536d144b4801124105042f4a88315bb45259161422106062d7f8821510453931008c7841410a472242c8863620238910307188fc410ba12208513f14014416f323051e2f8888d17a2c410a90223cb881164c282440e08591d104293588f06344ce440c085da310a2c1088716d6c428b25a21c57cd12d2440671004441488a46e27fe88052200a8920305166d4430b8ea238608710429378879e2052940a1118387648b0e1836ba05c1ad9962eafa550a8f94429ae4c8a5d12ae908475a33916289443ba168fee78c3b79d48df26dc34299a0c9662e30897d0bae5ba2ce9600a4e50a25c927089a4301ef8df06be3421788b5056e25611c87a839a1b00c985d82360b804d81f80c2000)) (.node (.leaf 0x491f104264e88d1439c42881a2302c286440c184baf104276c882142344108dc62144659106249a88313ec441880225c342c282420e1c50a9106204b880262c44a0a144119101ac605041458807a20088b0a191830b13d5c41080724d8060c48e7104217f88346242080c40df102845848814109cea2285297104220b88510754405b223040a200d8802a38344460c28404d1006c98504881810a6e2208403b628030a228188311a6c410982a20c412b100846088814308202302c284460c4440a31016450490145884aa20199308207145cc41885a6201d8c09082831106c41088222344131100bc4019121050427938821361441088d62284f8b10a222c8831180c41087aa2021a81831073c40131614122061c244988211fcc468a6722444e0d10e285b882101bc40511a162050620e28804a308080c41b31018cc841010813a20108e0b09083031013c40231e161220604201e88022382c2480c2c4add11a250f88512ac4418813220168e0a09083035b8ad5166eaf256aaae1536a7e530a91144e9da4dea5d925e8e0461a2590f283a3f99f58f7279c3ae9c38d7e6a233a9960c7661e2eb9648a9650c27792a091646e20e90007c63c61d48e306de3381748b3055e29213a89604221d20c985101ea0a604481b009e000) (.leaf 0x0))) (.node (.node (.leaf 0x401b1a14124050e20098c0b0a09103061110c410926e208440110c58302c2420a1c4adf10420198c0a091829c1a16142250522228e883100cc5200c1884ae20c401510044508881410806a20178b0820210eb4410802a6c24408184123106205b88f100dc40151e1040a201f8802e342081c447710a20588861011c40411210404227c8821027c410812e20c401b1004c9841038839620842b3104234389612a94410805e2c24c083c41f91042296883102fc41881da22843711042041880228060c801110620408802e2820808405718321040a200e880262c2440a0848cd1042134883101544021141040420158804e28408084011145220404200a88022342440a0847ab10620418b120820b10194705881010c0b0a11282c51299c468825a21440671816121050620228802e284080841a9114245e882101ec7060410288022382c2860a0c405f5210304205988312964410e0b12111028654aa941466a164fca71935296c49ca4711de8d2445a13105e7fa3ee9f00f027423929c20d926ac34799c8c666162fc9770b7e58a2b69540a6651627c930894a4662188fa879a3b01b88cc85fa2b614c899045e1fc0ef870830a14609484301ae09a0368140066000) (.leaf 0x0)) (.node (.leaf 0x15634458b4ee20c526311a25c3888fa202f8820212fd4402b182612406142578880d220138d0b0830513dbc41096162545920820615674410ab122084f71104283888312f644b471230414290b88212ddc410f2e30406269f8887a284440a085a1f11420e5882ea20128b0a092039715b94418b28e20c566710e23698842e202b8f0829313c4c4188c9e20eb920938287169d44389bfa201d88036282460c1c513312e297d88511c0c4347103344841410a86e22c4569103ac40111614222072427668821475c4109e922284d53100ec78584901828aa9a2144f89104263c8811634282480c7c517f12624fd888f2342860a0c4cc71e18162412307222b6788d145e4428b5222344fcf10426418b393020a11d744039100c4401d405062087881de200a88022284460e2c50db11c2d1d8871343c4aa9122040423cd880fe200a88022a0a0c45511069440111a143060e2bd788515cdc4588902202a8807e200e910830312c8c4051100bc9081418a59620c58cf10423a388b46382480a1c53791162b348831021440131c2a1814223080e2d07887643b1a989ac045daad7167eb00571ab19552a8c526a8c13e29aa4c6a4b121e8f246aa2110ce8204019ea8f1a77038f9c08d426843339928bf65de2e095c8aaa50e260929090e46a226906077a35219a8c605b227e11288203d618809b84681fa0b604c81f003a000) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x402b10420b788510244428a1920197101c4418806e208402f11420138821e1640306202e8871057c4108026446061c404510a20448821a1450306200e8821e322030420aa8872a10420a988216225030a20128831a18161040a200b9908183100b4428810a208401b1004440c1080263840608689048410188172208401116122040a202b8821019c4188286208789080c10804220c408110c20128821a224031438302820838402710a2011883104dc42880a62189088c0c58808a218401d104842284017124030a203d886100a443880622084013141220404205388210064584841018803620c4079106200f8831007441080862089841080ea20c40112230316204f8824089fd0fae7b43cb9de8eba74038e9c00dc66b634c99f0cb263c30c97f0bd25cc2d49630ac253428b93e898649623591388323fc1ef8f0873e3821b28d2064a2fa16e8b0054628613189184522160f4873035e1920ae85002160ee06882d012e07a033812803a000) (.leaf 0x17a74410ab622a018b082021615c4189f8a26758f0e0b092038516d8c4e8b66a2145ad110c3066882151bc51c914222050c2f72882151ec4dc5162412206042e3388616c244b8b69221c44f5107344187101b440351e107162a3688262294420a0c5457105b4403b1008488c1850b29621c55a7100fc40351c1a1412208042f2c88217a94528c40a21c5c771062a8f899a234282460c2c549d12f0c402514122061430fe8821447c4e67100d4604881810a996280e8802a2820a085d3d10a2c0a88513b54472911a04605041838aa4e238da30908282150544c531814223060e2ed688c15d84438c24224c5a3110a2b94886142b447b51013440111a121070429578a19a2c282460c4457c51162f4e8821634c450b51221c4fc5133ac78705848c1c58a86222fd900422820a345f81104296c8a366284460a1c5cf310e2d9a88315714404d100e458508901cb8bf6e234547b1371458904841830967622f988af62011a028314b6c4613114ac4881410af9e2085b491042a2b882da201d880424440c1453231008c40152c161422208042fcf88217a94410b5ca208580d1142ed888267bb2e1936c44613b0297dabd05c4adb163ab00571ab194a2a0a4d3a629242904473a32915a85e4029fa0f1e73e3909c10d5666430a97e0bb65be2d09610a324ca25692408e64561ff8eb872234a1968c4055e29212187a032e17a0ae83e812207402b80e803a000)) (.node (.leaf 0x466d11c26fb88211d2c418814620218b0910282114d441096da21c4e69104208e88026382440a18516710e21278f0b110828210154706859014188fca21843df10a402188d1256c4108352203d89102021187441080be20188b0a09083031291448886c620c409f1012c6048414188c0220c4777104201a8805a38282420c0c4f9b10621e38871451446882ea344c2420a1c412510154684105883ca200b911820a1047c402116122050a20cb880e62440818486310a206088052302820a2c4be7106207e8803e6440808437510427038871037c406b1a1040e25198831043440c3141040c20b188046282440a08402d28127040e20eb8802e2c2820a1c41e91064440c109c66208409f100846848814108af2214403d100d46860414508c7221440d910074604881410803638502c2420c0c427b11420c38950185101bc406514122050e20c08802e2c2440a0842ad10626e98851080c40232220404223088212e444189ea22144ab910423128875acacf163ead855daa79502a3a50ea7813469864b4a53125e8f0469a2110ce84a4019f98f9277a3ae9d00e466e635399a0c425e22e295f8ac252228293a095248c22690187a238a1a98cd85de2d214589b844e1e20e286602a210a076834012207402b80e803a000) (.leaf 0x0))) (.node (.node (.leaf 0x433f10421528851006c785850414388a1a20c405922503143c30286420a0c40bd10620288d091820e1020c418819e20848c510a302c284480a9840c511a217b8821016440431030a20198a19102021009440171810404203d883100ac788881010807a200f98183122b4410e0b1211082831062c410815623840171c161220504201c9410182104fc41883ca2084039141250422205f883100bc402930306201388046244080948430d0c0a111829110e84438824e208488910a21f6882621063868246081c40231a60306204e883115cc418811e20c409b106201188032284080840531004448810288052200a8c08202104e4418832620cd8428815a22c421d10421eb8821055c49880e621840231e16121050624308821217c42881f2208406310e216e8861094c428802e20088b182034baa5612368fe468a27910284c417a048fea7c23d29e20ea271c36e9b00d1665431b9810bce5ca2c69580a86526278935093a45e22590607f63de1e08e9072236619c8c705fe2e21628a1848e2080f5873837619e0c0859028e12a076834016609603c817007e000) (.leaf 0x0)) (.node (.leaf 0x10b5c427d10054585041838a68221c56151042c52882136bc410853a201a8805a2014982831600c410a3ca208489f100cc50c941458acb221c48811036458c881478a9d222846531009c705108418189f7a208423d1072c4029321050420238805640098a191830715004438ab9e22c578311625fe885100e440291005c78688901c789266204c8804a2440a0859c91042a4188a106a440111624523062c2bcb88b159bc4289fae22856eb1042bb7883100e440371e2814223071c216588282203b8b082871349445094ea201192191028214b74418b3622084e0f13e2cd488d14e5c450a0b221c4aef11abc5041010a7d220847a71051c5049414989a8220850331042b8f886103ec403d2a16144060c28e988d15754418992e208440d102ec407d122050426258821416c4108f0e20c08d0a090830e1104c41b11017448414188ba620dc880f6208144c3d10420ce88226201a8802e20a1446df100ac40151e122060425ac8820e342820a08413d1033c40b7141210604290f89f1077440112c14224060e2a0988b5f7af4976ab985bdac81606ae654faa09476a1e4e7a6c92c2908475a3391628944199f88f8a7a83ac9cf0e3e7023729b20ce262030196f0b3e5822b29520a5650e26792c88d644e218905078a3a81c58db863a3001718a504861fa0ee86082520e204481b003a000) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x405f104200d8b0a18203100b48900c28807a20840791062045882103bc41880528420608431f10420518821010442c8083100d4784841018802238282420a0c6890888103089122084101106202f88310c44410807621440274210306205b8871025c418802e200a8a0820b100c440211030a201089301871004c6850484141888de21d10468846620c4173104200a8a1118207104544388276228401f16141210504200c8a190820310be441080de20c40451042116882102f4410805a302440814403332203042029882100bc4023103052022c42df1042022887105944108082214405910c2098885111444b88052448061cd0410835220c40251a122040a210a8861e1c50306200c8b11102051056c410803628248081c403510420158d0a0820747ea32113687e430a11104e7fa3ee9f00f467903ad9c78de66d635c9a70cfe66231a9860bf65bc2c29560a364fe275933896247c22f910880a3d01d98e586f235c19f8c285ba2c014489d84b223c10f88083ca1c80d585f82d614e08c83f01b20a4043814806a000) (.leaf 0x606111629fa8a55a219a8c0a09103821663c41c51020c401b2a16107042bcf89c8e20198e0d0a09104021899c410ac4e2b018d1a0910306198dc410a93228db8847e20099110302162fc53911006c401114106042f7788518ec4468a192222b8814e202f88076200d911040215c0c4fa71007c401d1624107042de788b15f24554b103545041438b136251d8805a20088a191838e166fc4d5d12aac41058c3e229449f11195445d510e1443471060e261188bce21f08827a20198b111040513eec4869118ec413f1824107042f9688a15e3c54fd100a4c881410a70e24a69011a200a8b0a0838214cc44211101d44045100d4685048c2470b1ea2739880aa20108b0830717824488c7422084e8112c6444b11011440131a141080429fa8a55a219a8c0a09083831839c468b34e265d88042200e8802220c1c579f1391c40331c1a1412108042d8a8871679454871005c5841438ac4e2b018d1a090830216dd4418b9722085f171042a4c8a36e211f880264420c085eef10a2c4e89bae20088e1209183871888c458be0621462b11042864888ae2053880be201d88036442100858051289c6860504a81c38beaa2445bcf10e2c4d89476201688022286440e3456c915acc590881410c5fa20855631491c4649123050a2bed881be206e8811a342c282103861f110c261188bce21f08827a20198b11084021803c410b19624a78808a200e8c0b08382182a4438b39a20c68817a20328b0a0838715e3c54fd100a4c841410c9fa21461c7104299888422203a8808a201a8d0a09104828e0c5821eb08c837c082006fa079ebc81e06e7c708b7d1b46d38677b3498cabe85bead8161eaa450fa6f133e982482a29110e81a3d89e50e866f436b9ae8d3a63a30e96f0b3e5822b2937890e46a2268f8873637e1968ae853a22010186602f611005f828810a000)) (.node (.leaf 0x156b4410a0fe20c4adb1062a27885120bc458a66e20853671042879882149044188a5e21299818310764401d1006c50c1430949e208443b1044c50484143097b620c49a31222094880ca306420a0c4eb310a201d88052382c282460e2c4c351142232884ea282084c46b110e27d288214e54410938a20c51d510427c188213fa4410a84a20c533f10424bc88314b0c4509f6e21446f71222149880f22c2460a2c457d112e440c1085aa20a28b090828212ce44189e762144a57104271e88211f1c47893b621c4c5110e256588511dd44108a3a20318a091028615564410a1ba21880152a241230522274788710264403b100a4504841818868620568c0908282100acb8704981428a396208431d1030c5048814109ffe2084a2b11622a99003e406084085100dc4021161210606242e8821393c428a0ea21c41071e16325051e29338824ffa78938a9a84c5a5b92a293448ba38111e872415a038fe27aa3c69cd8e326da35e9a80d0666632498b0c1e5f22ea96e0b3657e2b094689c649c23f918888a4282058fb87a23b41cb8d4066631616c8af04c621c0ef87082f615e0a0842816209403b816803a000) (.leaf 0x0))) (.node (.node (.leaf 0x103b4428808684a061c40131004450c881438825e21c40291a16321050424768821062c45080fe200e891820b10e1c410839221c41c511626818821004c78585088418589506218409f1614123054c24e088311eec4288afe20c589148c1088805620148802620814403514423041a202c940b0820b12de441082a62084ce910a20328802e3c2084c40651a322041c20128803e200890202102cc68c841010814a200ea018310054401314223051a229d88310c4c468999a208411d10a3854302820a384079100548881010830621440131c1470406201e8c0b28203100dca048c107085ce20c40731c181210506204e8b19102021092c41885be20c40bb1c2220404202d8808e2820808407518261040a22188821285442883de20c4351106400a88326341240422201388022284440a1847f110423068831020c70c84101884ce214406518164040c200b880222c2480a34402d1e14222050c2128882567aa894b6a3e500a79138e9884b5a539262914467a2c90ea85841da078fe67aa3ba9d00e467063749aa8cea62c2fb9700af255c29f9488a0a4d224991d888240c1eb8ee86fa3481958c385b229a132892045620e0f887503521620a284a01e60d6050816803a000) (.leaf 0x0)) (.node (.leaf 0x16eac430b19a22c54b1104265a88242205d930828515804430ab36218566b10a227d880622013880422c44a0e1452a51042e6c88213c944d79124040a28d0882165e4430ae4e218565710426e189612200e890828713afc419f1006c58504841c38acea21c54c51162d50883153dc438a37621c556912e2a13882139c44ba5224040a2894897a2302081458a710627458802620088c0a211038714f14410b41a2184bed11d64404f161050c2966882139bc4a0310054c1018b5362384eff1097c404b123050a2ac7887138bc4677100848841428b60221858b112a2ee688d1165c401f1005cd0c981838b94622c53cf1142ba588b1417441631007c6881410afea22c518f1142a7c88d1526c410a59e20c4109102bc40a9100645888c1c509a9e214788046302820c2c4a091125490c901470ac0221c50a51004ca09048c18889b062501880822081c52a510c29ee88710e6c40a9100e4802f105042a338911550c410b872214579910a29fc8875a7acc962aac4553aa294daa024f2a72131296c4a7a4c922a8c4431a11905280c3f79f48f6a7983ac9c68dfa69c33f9988c225f42d59638a7a52026792c892a47820f90087ca3c81bb8d6867a3201818b984f62220ed86f82de12608483b012207402b80e803a000) (.leaf 0x0)))))) (.node (.node (.node (.node (.node (.leaf 0x1a14221040420168857010a2008920819110074458e0c0908202100548880c1080ea20840131e1030a20208831a16122040a201c8821014c418805e21840211062c48242081c403f10620278831006c428806a238705048810508182208401118203062c448062c402d10e3028442081840bb10a2011883100c443080222c24208147058c0c188036208401d10434446061540418e19081871a1614104222023882102ac4293082181440306201488210294428d0c0908202100dc418804e20840a11162008911018210084410808220c40191048420c4033106202d882100fc41080ae20a00458f0a181861632203046820c401f10a200c8831008c43140853e89ed0f427743ab9cb0dfe6e235a9a60cda6503199858bf25ce2d89650aee55a29794489ca4c225291e88ba4402118fb87963ae1c88db86b63381868bc05a62c014e8a004c623810d87f83c21b40cb85e82ba14a09684401e60d606182800fa06a02680c0026000) (.leaf 0x17f24418b7422084aa111ee4f0904881810c23a208547511dc4589048c1898a82e291a89182051750c428ad4e22c55871062c7c882174c4410b5922284a3511d3c45751c12206042d38882173f4438963e20838815a201f992030514a0c40651008c60585049020b8b40a2145c0d104288d89856202d8a090830f1654c438aeea2185aaf11e2c3e88517c4c470be562185e8d1042f6089116aec4189d462621880b6282460c2c5b1713a2fd58821609c418b2562185ccb1042984882ce38882440c184ee112efc6058904881c10afae20859f1104266a887ba202c92112830717f6c438a69622bb884a22420a18509d1229c425f122050e2d32886172dc418b05e21c57dd10c2a8c88312a8447b93c2412106162eae88314d7c52f912204042ee5882176e4410a6fe243b8a113028b16e44438ba8621858f91062730886ce202988022342440e3857d51042b5188b128d4474f115d4704841818a22620918802a34286460e1c5fa910e2d028825a5acb95beac2539a8d142e9fa4eea701346986496a4411e6890413a028fda7943bb9d68e7a7203819b98d926ac34798d8c325fc2ef9708b4a55627f938898a46c2278ff875a3901b98d5867231c1668ac04e225411b87c03a61b60cc84b82220f404d80e803a000)) (.node (.leaf 0x403f10044585048c1858908222c40251004d0901070856221c413d1017c4881010a0f220840511011c401120404228d88212a4c41896da20c411d26141220514283488212c044108b8e20841b7326030e202a8d0a093028710f0c41081c220408910202134c4410814220088a092029610b8c41083d620841a9101ec4841010822e200e8a091028612fac411e08b137ec418936e20843c710c2660882140f4410815a204e891020a140ec410851620846a710c218288210094401314323054424a888611f34410929e2184bc11042790882103fc401f321040424a18821218c4308d7e208408114424041c240788b105ac40b32030426dd88310114402f24121050625eb882110044708aba21c40771013c50c103080b620189210202100b4a049810288086652061440111816143230622244788d102b470d041010a00e21c41a528122040428008914ffa7893469864a3a4a91c28c4453a22909a8304099fd8f9278c3b79cc0e266cc3579a48ca660c2f79770b7e5a22c295a0a9650c277934896a49822890d082e3fa1ee8f007023641a38ca85ea2d81508a1047a220101879834e16809984181820a4037814803a000) (.leaf 0x0))) (.node (.node (.leaf 0x1009440191610404205b883105d4428808e2c44408144033100544881028803a3c2c2420a4445c110420988831028c43080522c446083c4079122206b885100a4401540306206d8821024c46880a2486060c413f116200c88026282420a0c402124123041a206a886182470306224388211654410890620c478110a2010930910206100cc78884103081fe22c40131c16141050e208d88210ad4410861a208407f1042067882100acc900c58805a200c8a0820710bf44108032382480828435711621508871159c41082da20c78c980c2880323c2c2420a0c4155106223088210bac410869620840b310422aa8821005c40151620404200c88022382081443c5106207388a102bc438803234282440a18418d116204688a100f4d040c5880fe20c421d106201188036244081841e910420258f0a082024baa561276906463a2290da8504199ff8fc27c43c69dc0ea67263849b08d1a67032698c0c265f62ec9690ade55228a93e09b64be25092108ae4181fd8f1875238c1b78d4865e2f216a8ae053627e130891040a1c60d486302de13208a83e01960ae048814806a000) (.leaf 0x0)) (.node (.leaf 0x492b10044785888818109e5e2084bf3106238c88066200c8b1828611234402d10054784881810863a20598f0c09103021517441082a22031880ba2c2820c184aaf10e29f388613b944709042202c8803e2c20a1c557d104264388515d74438983e27455c110624c2881a2386080c487b10cec88810288b5a20698c120828211b044045100648881410870220358c112828f1545c41096ca20845df1127440111040428628821051c4051100b44015121060627bc885132cc4288c7a344c284460c4450fb1222386888fe282420a4c4de110c20c1880f64c4480a2c47ed1090c504881410879a218b8806a2080848bf102e4508881410a576208494b1012458504881810896220148803e200e88282154ac430966a20c4a631042b6b882146344188e1e204292110828211a84401718161412207142ad188215b544108ce6202b8d0b0a0830212c4c430844e202d8808a3c20a08564f10425e288210a5c42011007c504148888ba21768e1820315bcc458831620198802e6480a3848c110dfc5081010a9be208492d10f7458410108256204488032342440c2c56e310e2b2d883659b2598f2c285e7ae016c6b0a576ab41566a62522a8a14169ee4e8a6492a690c45da1d10ae83a3f89f50ee275439b9bc8daa68e33898a8bc659a2a994d89ce48c237914886a4181fd8ed06ba3401918b5056e26612488b03b619c0bf84b81de0d204980e803a000) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x106fc41080264c2420814402d1c1210404200d931018210f8c42880ca218408b10a20448871816322040c203a8831008c70c0c18804e20099018236114202088210354410d0b0a1108291106c441887a6208b0410810e244402b1c121040620118c091020210134428805e284420838401f24121040c2066882100cc41880a220840111e22104064c28a0630401b14222040e20ce88390122203388310ed441080a620840111814121050c202f8851614323041a200b8e091020210124438806a2147868504841410c0b09282052624121040c20268821008c5048c103880262c4440819c0428872e21440271c1210404201299101821036c428806a20840151004cc0c1880223424608284185106210f88210094401f1030a4c448061440bf10450208406510c21bc88549ba40919a8a0441a19909282c4009f90f6e7803b69d40e667003719b18d6669633098b0c1e5da2d29620ad654e28c93d89824a424891d08ae43a1fe8f8076a3801b18d186262e815e8a804d623611188183a21a40c385a82660fe070831011a06a02680e803a000) (.leaf 0x1639c40951009440111c1614123092c2c898ac9a200a882131672c438b0ce277388e8a2083462f31042b0d88d4a20168d13093038b18ea4428b86221c547113dfc455914221060c2fd68851542c4fc3126645041458ad122235885c220178a091038a1705c410acc227b488272342440c08628510a2cdb88d1657c56df22104062dda88218c44428c1722185ab91042fb288e18aa44b8bdae20854e51415c41b5100b441410c732208555b1357c4829222050e31298821692c458b87a2145a1d10e29d88a0ee236c91102861807c418b58a22862951042c738812a201288022382c2824412085d411162e7d8871672c4388362204b880864019880323c2c2884414185fc11042f8788518584438c7522085e4d10a27428974e241a880323c2820e2c5fad10a2b44888d621708805e282420e0c597b10a2efe88218a14428a8162746895ea2440a08600310431888831611448a310494401112206042e0c88217d94410c44a2145dc11222eca882147f44ef5137445041410bdae208555b1357c482922105042dd188e5e6ae116ceb1e580aa81506a66506a7c133e93448ba2f9142884422a0a10167ee3e89ed0f2e77a38f9c08d6269433b9968c7a5ec2e796c8b2a51a27e938098643620c8ff07be3c21d28ce863a2b214a89e04b620a0f687402da15009984581f20dc04581b803a000)) (.node (.leaf 0x11b5c4688eda20851d9106226d951208202152ac4109f6e21c425d10054c941028960e214529910e23d888d14ee4410a1e2208525110423e38821118c402318161050a213088056342460a2840c110194401b141053a2a4788510a5c40111a22305162544882149ec469002a54482440a0840511007470a841410993a234501111620618804e848081441f51075c50810188bc22144df910a28f488712814410863a20618a090828310a3c4123123041e2008970d0b0a09103861027c408d101244101084b2204f99082021243c428a4222084bf11042727882139d4458a38e21c402346225041a235d883106d4415114121050620388802230482460c684e65104274d8851056440111e14221060e20808c0b0a112030d13f944b89c2220c43891013460484145891d220843331030c48c1028923620c4f2710a21cb882be28208344cd911a21228806224c081441cf1004c585048c1928849a201e8804e2082c450b1042508883591ac195d2ab454ba9e9476a1e500a79138e9aa4c6a5c12528e2448a1d105a8103f99ed8ede75239a9bd8d6e69a33e9980c865fc2de95c0a4e4e826592b892247422b90e880a3e81d08d4866a3181648a104ce24a101879834e18a0b684b82220d204180e803a000) (.leaf 0x0))) (.node (.node (.leaf 0x804510420f78821121441080ca2010a01831011498504841430848e21440291009c5848414188f2e2187870584941450980621c4047100ac8841010807a2c282480a44414f11620d988210234401b161040420868911068c418815e24443a5106201588026284420a30411510620378d0a09102861019c68604841418844a20840c7106211b8821017c68585041430867a20c40711007500c18802e342c282440c08402b1c24121050420c488710074785941018834620841831142053880c22061440611a18121050620588851034441082da20c434110421aa88210bbc43888d220849051062024920920207100c47870484141093f2208b86850c10588d9a21c408118321040620318804a2440808438310620108f21082031008470508881450883a20848ef106201888046282420a0c48e510620168803e286080c406d1c143040620e48871019c6858c1018804a20108c1020354aa9e14b6a244f3a729306966499a4591ae89a43ea1810428043f39f28f5a7663a49c30d9e6b234a99e0c7661e2f39688aca54828993d89b24a2232912085640e1f88f5076e39a1be8d206162ee1618a984e223210a87803461860b4848820a0c604881d007e000) (.leaf 0x0)) (.node (.leaf 0x4c8f123244013141051c26568815e20088c0a0910396137d44def16104042cfc88b11d5c4561108fc81010ac1220c4a891034c989048c1958b2ba22c5b8710622b588a6e215f89082821534c42899fe24ee8a091829a1191c46211009cc881410b51620858351042a1f882133e4407910134c881428b7f220c4ce3109dc984901450a6a223459771262e1488313b0c434b100645841428a5da214592710e278e882d220088a091030212d0c422d100ac6048418109b6220c88802a342420c1444f710414404f1614123077a297e88b11bf44113101b440153050628d2883167bc458b81e20c55f1104298e88213ea4462b16122050a23e888df620348a08282129b440ef1005c70504841c18a8462085411104210f8812220378803e4460c1c585910e20418809e200b8b0a1150391117dc417b102ac5048c18389ae6249888036208445bf11062d638821455c4309e1e269989082021124c4035100849108c1838a7e221c542f10a24b0881f238302c4420e0c582d10e2bdf88213abc405d101448881410971a22018d0c0a0830613e7c4c5512104062a1a882157d4410a14620840df101bc4041261412507222e4788d69cb361932c7c619b05978ebaa5c6acf163ead8543a9a949aa304efa7092f695e4a0a4911a68b644ca100fce78e3969c40d6a69833d9978c826242ee9630a5650e27892388e24101db8db86a233418b8b604fe26212287b83a21b40b184501aa0b804d81f803a000) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x101ec410d0a19082071007c6048410108116208b0410842a20840d3106e021c40a51062092882100ec4194083101dc428810e208585049410b080ce20840171422104070020c40471042008912018a1004c784841010c120910206100c4410807220c4053106200b8c18183101cc411a086101c443080222c2840828402510a20098c0a0820b1007c504881038c1128187107bc428802a38242080c405710620128824210c20148821c14222040c201e88b1e145030620088c091020210774429a08e1076c488820a2084019223031a201d8821e18161040ac4214410110420e48851014c418802e34242081468605081010f1209082021004c9840c1081fa20841bb104205a882162440306203288242fa0d0ffe7e23e79ec8f2a7823b29d20e5671837d9b78d666963309938c626042e79690b0e56a2a69480a064f0269927890244c20b8fd07ae3a21c28da06aa3381868bc059a29813d89a049622e10087903721a60c485b029e11a077831012e07a02e810003a000) (.leaf 0x5ff31042f8c882138b44b111021c401116125070a2cf388b16f34418b5ce214571d127d4402f18141060e2b1b8a3da384420a144cc3131ec4bb132105062a918a886282460a1c575314f5448c1050ab2227958f0e0a083071668c468bb5e21c536310d2c416d1017c4881810c0de208513514454408f1005441410ad522b11890820518424468b84a24c630911a2c2a8851781c41092e622148837620438802a28242100c5a5b10a2ce78871730c428b5ee218600510c317588215a4c44051009cd04881890c5c62085dc910630ab8851559c547f2410416261f88f52204b8804a2c8420e1857011020c4081100f448c1858c2ea2085def10e2fc488714eec50211432505162d55887138b44b111021c401116124075e2d7388513fb4478d100fc4023161412208043092882175b4438ac9621ca8802e6c2820c1c57531042cd188216ecc430bc7a2085f1b10430f7882181bc418a71e205e8812e201e8d091038616c84410ab1626958812a2820a085c251162b868821662c418bbd6228585510a2da2887606afc170ab685a5acb95aaa8e51ea7d936e9684a5a4b91968ae429a050fee7da3de9e80f067063749b30d5e69233a9960bfe5e22e296a0ad24fe24d91f88c24441fe8f806ea3581728b2055625211a88603f61de0e0869030e11c07f82b812207402b80e803a000)) (.node (.leaf 0x1237c428826e207791082021340442881f220108c091828512f4c4289af6214404d1006c9850484181888e2208401d1006c401314222060e27f3882102fc404918122051a21478815e2820808502d12e22d58821316c4188146202c8a091828d106ec408b14204042051880862c2460a28501911a22638821073c40356030621fa88314594410a2c620843fd10426c28831457c41080a6201c880426080c804311a202988082383020a2c515b10421db88d101e4402d263040627b688511fcc430898a2084ad7104230088213f84410839620a6890820212f8441080e6200d940908283104d44025100444841418807a20088e0b091830b107944017224040a23b48871023440191e14121060422a58851362c4109ac62084a4110a29198931213441080c2302c484420c0c41a71029458410289f722084d1b10a20b188046282460a384a2d10e291388712ee4428f150c0b0a090838310ab44011181220522242888257daaf153ea5851da87939e9b24aca4f11ea8b644ca1f10be8183ec9e48eea7583909c10dce6ca3569a40ce662a3069718b5258c2a694c0a264f626c92f093e4602218ff075635c18e8c0056229413b896847a22010186f82fe1620a283f81c20c4053819003a000) (.leaf 0x0))) (.node (.node (.leaf 0x100b44029161040421f1882102d443960871070441080362824e081c449110e205a8851103c418812e20842e31062012880362c4080849a710a205b8851021c42880ca200d9818310224410813a20c4067100b480c10933e21c4117104203d8861266c428807a201a8908203100f46058c101880a66480614417311620cb8821132c4108f8620842f91042359883100b4401514121050c21908821049441081b220ca05850884143080be382840808410710a20978851072c41082aa21440311006c8841018803a3c2c2440a0840d310c20998821e1a241220504229088210f2c410808230248081c40351a3210406200c8c0a28206100e4605048814108cf620c40fb10623c588210064401314122050c2079882200e4418818220c448f11420128b12090828610eec4588066200989182054aaa4e1236908475a2d913287c42fa10904a7e63e49eb0f1e75839d9c78dce6ca3569a40ce66342ff9748b6a5982bd9578a8252426e930094648622990788023e41e38ea86d632e1888bd05822a4143894843a1e80d586382e215408683c01a60b604c817007e000) (.leaf 0x0)) (.node (.leaf 0x1280440211007468504841c18a20621c47af11ab4704881410ab6e218465f1026440211a16106042ab689612cfc4283100444881428842a21018803234282420e0c4fd312223c2881ce20178802220a34517110e2c07887107dc40bf1c16242210706292988513a3c4109996208c8803e2420a08576510424f58829a342c2820c0858b910627fc887126944031100544011161060e280188716b74410af6e208562510a20548806a20198f0b0a0910402158d4410abe620840bb1009c40151e16341071c2a5d88d11e6443d7181612106042a54885113ac41af1816241060e27c288211f2446e514123050e26f688715c8441090ae20308804a3060a0c549710c29248821215444d9100c441010a4d2208403d1005440113814124072a247b881ee20088a09103021369c430839620098f0e0d2108386156cc418a4e2208529b104257088152302c2440c14563d104267688d1382441099be20b49209082821667c4108992201c8803a34282440e08557b11a29f789d169fc428a68627c534111a270a88711ebc46ad1c121050c2b3d883613b029786ba65a6acc15bea7e530a8193d29cc4baa5612768ea466a1f90c28443f09f10f4e78a3b69c10dce6ca3349930bfa5e02c895d0a5a510279928890a46820f90087423481958b5056e29a13e88b84221f40eb86402e611207a836017609e040819003a000) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x403f18122040e3c342c2820a1840ff10a54218418f10a20118803a2420808430d106213788352104203c882101a4488813a208b0410802a286440818418510a21318831816323041e2102893106dc41082b620c401d16241040e20158d201831027c41885d620c43d110420818851025c42880ea20840191a1412105182077885101644188046200d890820210044788881030d140a082021151441160831005c58504881430808a20c414510620888821049c4150087105b4458802e20089108203114ec42881aa214403d116204188a10254418808e208406b10420138803e40608406110620eb882182432104042046882100dc40111210406201988052206084025181420404205d88a1015c410806a2013881821006c7050810140085462a2490ea862422a018fd27cc3dc9e70efe7623a79c68dfa6e035a9a60cf665e31497f0bbe5c22d29620ad654e28893d09ae49823190e08364081e58eb87223741ab8d1064e2e81658ab852227412b88e843a1e60e486b030216409283b817209c03f8120026000) (.leaf 0x0)) (.node (.leaf 0x1560c41086e6204f8a092028715b144108faa21c45551c26241050e272488512b8c410834220138e0d20283107a46899088141082ba20188803e282440c084209100eca05841458a20221454d111a21118802620088d0a1030710354d84a410288a92201b8d0b1028211ddc40151e1412106062aae883147bc418806e200d92212828e13734470981623442751006c589088418388656202c941020210274405b1c16141210706283688311264405d165040621f28806630282440c0852c1104243788212a14418875e203b8b111028614afc41091ae22c522511c293f88211b4440791c2040626558821231c410a11e214482f10c29aa882135ac418858621288920217159944108c2a20858a090828d142444589276208566310a2954883100ec40291c16141240734294088d12e844309d3220c4447101a4508881410a84a21840d3101dc4041141050420539002a3c2c40a0841bb106745048c1468ac762144b95104210e883ae200c8820510e8c40ff144040629498835d5ad9168eb2a576ab41566a6c517a75931e9724aaa3f118e880418a050fee7b03c99dd8e4e6e834899d0c6a5e62e496b0b1e54829594389e24d424a91e08b643e21090107ce3a81c58d1064e30a1768b404f225c11f88883b61be0b684981be0c2052817003a000) (.leaf 0x0))) (.node (.node (.leaf 0x103c4401b12304162c48a48082c4665116261388e10ec44188026344c4440a184205104211a887102244049122040420848802a2c40808405f28123040a248e882114ec4288072200a8f0a0828610ca44108e26214421d106204088026384080c4041342220404204988082244080840271007d0841028813a2c64608144aa71222658882124d4410809a484480838425910623138821005c401116125050a20168803e342820a2c404b100c4888103080ea201d9108202102a440171c1040a203a880b6282081c40b11c16141051c2326885100bc401d1a1410522238b88210f8c41889862184c7510420ef88613774410816634306081840111c243210504246d886103944011222041420768c1118205108ec418813e2015a01831015490c881058812620088a0910286125a4410806a20178b1820310c0c4288ed62084b7d10c26dc882101747058508141080d6688060c4065100bc48c103887e623440f72e1031425b788257eab4956aa9853da8f9442a044e2a6192a293448ba34116689643ca0e900a7c63c39d48e6a71837d9b18d5268c32297f8b7e5802a0940898a4a8230911084e40a1f68f4076637e1a08c905ca2b0149897044e1e00e186102ce14a09684401a60a6033812803a000) (.leaf 0x0)) (.node (.leaf 0x1785c430b1762085b7710e2ea588512634458d108545048818109bbe26028803a3420a085cb31062cd989117124438ac8e2185d0510c2d2a88612c84416710184401314122070e26c888636203e8f1828313664498f182412206042d548821194443131053c404512106042a0e88616a3c410b8fe2084903101c4405b1005450c881c38ae9a20c584b10a2f0288b16324410b342214550310a2aa388613e4442a7100c4904841818ac8a20859fd10c24c9891c62017880222820c085031102c4401d2a12106042cfd88712bcc40671008478904901c38ac3222c4e5d10cdc40611422106062863880b2302c484440e085d2110429b288b138d445bd101345848418189c62202088022502c2460e1454bd10429e3882163ac410ae4620859c110e2f0b88512cf44723106bc4881410abfe21c53571062a078821282c48f51016d81018b11e20c4f351132440a71220504273e8834a200a880226420c445e4f1042bfb88512634458d10854504841810957620f1880223c2c2824410344e9111bc44047181050427ef8939a200b891028514104438d1c16222060c269e889ca20088a1910302685b3b99a2cb462db0297dabd05d9ae596f2b5c578aa814a2a344e8a6d132e97a487a3c91aa8b844da1f90c28443f59f38f6274e37a9b60cee65a30096a8b1a57028b92d893247c22f910884a4081db8e686fa36018b8be8552246114883036614a07c82a00b2000) (.leaf 0x0))))))) (.node (.node (.node (.node (.node (.node (.leaf 0x1023c4588042208589080c10802228242080c401510a5420940428c0a0910202100744108096208787040c28806e22dc0418b0a1108203100d4410c0b181831c222030420198832410e20088d081871005c41880f620980428f0a09082031009c41880ee2084043104342c2420808c841080262086850c0c18807a208406b10a201688726104a420c406711a20328821816121040620088821e123031ac020c706840c10805223cc8428803621c58504881010f0c081821c123032a4820c608880c288062208405510a64208401510420118861014443a80831004c410809e208584900c50c0a0908203100ac410d091818a3b99d58e666fe3709b38d766903399958c666163019760b765982ba9560a8a51827d93789964a0241919889241e2058fb87963ae1c88dd06c234e1988c505d22cc1548a584e625612188983f61d80da86882fe1620a284c822a0f806d832015608e0358100046000) (.leaf 0x14e7c40851008c60588881c10baee2085f371042ad088215dcc430b0fa22851cf1434c5048c1438997a261d88032200a8d0830b17cac450a9c22145fbf10e275189886202d8a091030215f9c4189bb62096880b23c384440e08529511adc411114105042c9588a17b9c428a9222084ee112efc6058904841c30a17a26ca881f2208084cd510f74405924224061a290a883623450282440e285b251042fa688516f0c430b942214509d1229c425f121050a29038847a205d8c09103021291c4a3711d745041410a4da2163880de302440c08569710429af8a5f2242080c537f121dc508941468ac1a2144ca911edc46f3141051c278289bb2201e891828511e74465d10d344019161060e2355882de20368f0d0b0a0910482158a44109cc221b3880a620088d09083821444c4123100546850c881c508c62220a8805a20108e0b091040e17de4410beae2145a391042a2288214e7c40851008c60588841c28a49e21ac88046284460c1c54ff1162ad088217e9c410a39e28698a0910282179ec428a3c2238f94120828717894410a58a214d8808e342820c0854e11042511888be2018950a091038214f844157100ec6058418309bb62096880b23c384420e085321145545841028b91a2145be110e2f73882717b849beadd86ddb679aaecf466bb2e993ac44613af196eab5859dac7958ea7e512a7393629944bba5692128b042fa018fd27aa3b19d18dea6a43209740b6654827391d08ae43a20e900073e3461948c305de2a8145891044e1ce0d885401ee09602b80e803a000)) (.node (.leaf 0x1022c58d04841438840620c4edb104200e92094820e10a8c48882b264c061c422710620548e0d110828310114403f183040621028871077c4188bc620c40b5102bcc0c188046200a92111028212d044109ac220c46c3104241f88a4810626f588311efc41099ae2084183243210404230b88b1005ca85888814589baa20c404d1004c4011161051a247f882102fc40232410416262f8861371c410827a2884408084fab104200b88022308420a08406b1016450484146092a620c48991062537882200a4418819a200f8920207100ac401726141050e200d8803220098b102821095448883be21840f11023448410b881ca20158b1020210254402d1820404202488046448081c42c310c24b088b127a44188e862144c27104205e880e62820828402110074504941438837220840af1005c684841418902e20849bf10424bb882100e4786058c1428865221841eb11421a188652fa90944a9f04e9a69931294c486a3c11a68b643fa0e10367fe3f09f10f627943bb9d68e4a7083659ab8cba6403009790b8e5922ba94b89ce4ca25692408e64341f68e706fe3621918b9054a26612488b041e1f20ea865829e132075833816209402b80e803a000) (.leaf 0x0))) (.node (.node (.leaf 0x1015c418824e20840e11043c28844080840411650306238e88210284438e13111020210754410806238442082c401d16142210506200b8f0b090828310584410809e2084075104238388210524418d1a11082021010c5850484143883ea20c40291822204045820c41c31042152882101a4458883220c4091104201d88032242081c40f110620188d0c082051034c42880b220840171005448c1038821a208403314321040c200e9130185101f44288052200b8a08202105d4438c13120820710b8c430824620c42dd116211e88211384410807220119018210ff4410839e20c44d5104204f883106944108072382c208144279104216688210714428822e20c46b510a206f8821a1814222050c2029885100bc8940c2880d6208409b106225d882477a34916a88a42ea1010467f83ed9e98ed272c3879bc8daa6b834d99c0c666162f09738b625942bb9568a7a4fe27092b091e47221990587c23b41cb8d606763101798b5857229c13f892045620e0f8875036e1820b2852025610e078835014208402b80e803a000) (.leaf 0x0)) (.node (.leaf 0x4f0b1162233881ca200b8b08287124ac40111e16221060a22db8838e386080c4d1d10429d988215c244189f5e214461b1024c401b141050c2a2e883123c4404d16124051a2850887132fc458a9462085847104277288214974438a8b22284317100cc6891014308b1e28e48081c484b1044c4019104162643885157f4418a28220c4ef710626868851094c401b1005c401340506214688062201293082851324c43094b6218487b10cec8841018979220c549510428ca88212b44428906e3445208144b6510622b6880622c282480c344c9911a2526883118f4689850888189895fe23c5679126286f882111fc402928123053a2250881422824a0a2c4b5510a2524882122fc40b914221050c275e8831418441089a2208f99182071010c401d10044a181418938e234481d1029c40231040e24a588313094410a3e22084685100c460584881828920e20298f0a0828211a8440171816141210718226588296200c90202117bc4583122040a28248825b0ac41582a82532a921456a0e4dea6812b293c48fa4091ca8c8455a23908e8123e49eb0f1e7723aa9ce0dba68c3379948c265f62ec96f0b3e56a2a693f89c24c423f918888a4281f08e686fa36018c8bf05be2a012788c83d21cc0d786482860fc052817003a000) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x1006d0840c28804e4c2061c436f10420938831e14223042c206788210db441080f2228403b10421b48821c182220404200d8d0910202105cc428804a4840608786140c188086214401714222040c21ae8821081441080562c2440808416f1042020885100a450884101b80871012c430804230282080908438802a348060c7058c841018806e21841f1104201099101821007c5048c1099608d182260314201c88210394438f0c0a090828b107ac4108066214401716123040a20148b09102051037c410e0a1118207101544188046484060841531222193885102fc428808220840db1042014880322060840111a1420406200a893018710074588841010804a306060c404b104201189281871a242210404200d8e181831051c410862a21440132430306202b88648ba3a919a8b0442a1a109682e4089fd0f927943bb9d28e4e70a36a9ae0d3666632498b0bee5e42e39648afe55229394289da4c024591e08aa43820d8fa07963ae1bc8d1064e2fc16f8ac852a27812d88f84421ea0da86202a61260848370162084033812803a000) (.leaf 0x594910e2c3a8a19e20208a1028213c24471510bec415d14222070e303f882170f4478b53e214615f10e2d62883155e4496f109bc68504881c30c93e2085d411262be3883e220408805a2c2460e145739146c440a3141051620d88812e202190066200c8f0b0a210850217c3c428c66e2145b0b1222bd48aca2282440a185f051042f2688517b24410c5ea208597b104300088218614410a8162746895ea2420a0c63911042b7e8844220388802a3428244101862cd1042c22891462092880222420c0850151333c40191004c7860504882438c0b221c622510a2b6389636218c8a09103021694c410bb2a2084767118dc40c7101cc5890c902058aee22aec880362082c5ba3104306c88515cac537d100a450414109e12238a885f620ae8a110838316a7c410c5b62184ba710f5c40c7102bc40891004c41c10b49222860b71222abc892de21378d0a0908382180cc430b7322085d391042be3883e220408805a2c2440e145825130b4408514122060c29878869a20308809a200e8e0838618cdc450bcf22145bb71042bd48aca2282420a185ec91062e8a882178d4410bfba20854f3135b440451c16141070e30008836b4b46195ac90639b159872c1c5ddae79702b16562a8e14369fe4f0a6692fa9604a1a4992128ec467a1f90c27ee3e89db8de66d635c9980c866262d995a8a9a53026f91d08ae43a1dd8e787023201818b9859225e10286402e615609c83c81aa0b804d81f803a000)) (.node (.leaf 0x147fc4989d4a20c4d291042564882128fc4108a96214428d10064685881410990a294409d1008470584881810948620840831008cb04841438833220368e0908283121b44109f022144de713a22d888210ffc404b1820406260388211b2c430953e20840751010c4021161050e27cc882133ec418894620c46e110624ac89113bf4418a02620c4f411042441882122e441095aa21446a91162135882ae2c208084a7710a234f882109c440cf123040a285a88213f044108652200f8c2020310824403316123050a20c5880a2342820a2c4a25106280d88212c0c410960e214487d10a202b9002a4480814414b1e1a181410616207f8807e200e8908283106b4419340306246e882100cc40111c18141220704203288046200d8b090830310984402b1a1220504201f8804a5c6080c419b101e45850414389b7a208513710428bd88214eb44289c3e2084c95104284f882533a92945aa104f9a75931e972491a41917e87842da0f90428043e29ea0f1676e38e9c00dc66c63549a30cde65231a9860bf65de2e09608aca54828493b099e49022490087ca3c81d58e386e23321768a704ca2480f886602a211206582b812207402b80e803a000) (.leaf 0x0))) (.node (.node (.leaf 0x1029442881122016890820310e345290046214414b10420de88e11a24438805a20098b0a08282100d45108810108032542460814f842880ae3848208084041100446881010830e20c4039100b4884101880ee5820608409b1c123040a217188212da441081122009a0183102347848c105881d223440271004c68484141080762010891820711b2441080d6201598183109ec428823a21c406f1011480c10969e2084187104204e882103644188036382c282420c1c406f100c4484101140b0a111028610adc41080aa304460814413310e2045992018d102ec41880c6201c8908206100ec605048c148880ea2017890820311a54410815620c40391814123050e2033880362c2081c4103104201188022382420a0c402d1e142210504c421848431062229882100a468890102881b220844f3104208b88511b544b8907620c403d100bc4881010868a21c40b31042419885539a8d142e9fa4eea70134695c493a3c91be8aa435a13901e7e23d69e40ee673c3839ba8d466643239840be65d62cf9608aca548295939894e47422b908880a3d81dd8df067e3001718b1851224a11687983521960bc857024e10a076834016609602b80e803a000) (.leaf 0x0)) (.node (.leaf 0x4cad102bc4011181412107042786881723c6440a08591110a2544881a64c482440c18491110214405714124061a258e88772209788207135444cf1161040e278a8862e2015902021299446ed24123050e2a998911191c46211009cc841428b4ee21447ad1069c40431a141060c2c1a8831334c48a926104042b7b8821338c427726123050a2ace887128bc42e71006c585041838b252208507110e298888214bb4410839620ba8804a2c2824a0e9852b7116227b8820a20278b0a091038e119c442571004460504881c109f522744f1310124b848814109e46256c8a0820213a4c41191006c6841410843e2048880de200f91103021193c41d72412805382e2788d13e8c41898c621978802a3420a084abf11844402b121051a2807883171144588bee20bd88156282440c2851d711a29188871385c4cfd121040627c488216a344108926201a88042488440c084cf9101e4404d222050c2ae48831583c410a2f22144b4f12c1490410389d5e202e880a24420a344db71008c706851018189a1e2554891820715fb443881be2037880824c282480e7447af1099440591c105162abb8851244440851015c5048c18a88902202a8807e200e911030214fdc410b19e2084d9b1097498504145094ca2376920910282720b7e9bbad8e69ab3b195ac6460eb00175eb9259cac715baac053ca9714069e64e4a6b131e92e488a2c109e8323f59eb0eb66f83589a50cee6262ea96e0b3654229294209924ac24790d87ca3c81d58e3869e2fe15789c04a61f20d086102560c8055823808e000) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x401514221040c200c8e1018210224418816220d8041880c62184041104342c282420a0c4047106201d885101cc43880323024208084027104207988270126201588510114410805e21ce04288156208402d1064c642060c403f104201c8851012c41a10871005c585041038e1209082061a2620304200c8802a20614401d321030420088c0a08202161422304222021883100d44288082208418f10420c68851008c43080262c2440808404f10a2023883100e44588022346060c405b104204d8851c161420406200a8f10182100749040c68d0a111020710134410803e208605850484141881a62084019163030a201e8931e14123040e201388342104201a88210084410812620c401b1a20304200b8a0910202438a11104e80a3fb9f68f7a78a3b69d40e666fe3709b10d6269433b9968c8e62a30697a8b9a5b02c99600a9652027e931893246421c90707fe3e21e28ea071635619c8c705fe2d215a8a604da24010987a03961ae0bd8578262114074833017209c03f818806a000) (.leaf 0x15fe4458b0d221458df10e30d98871696c428aeaa2085a3f10428ce882ce302c482560ea4588d122300288616b6c410acda2a39891020216af4430ad2622028804e682420c2853bd11d0441c9164050630ab88517944430c5162085cbb10430ba8821754c458c50222c585710c30aa88214eec50211432405442dc288218334410ba0e2084fed11e34403f1008c58504842018a8de28e48a111828b189b4438bada2084b25125ec414910094685041c10a8da20988a511028214e9c4b93107cc5841410b76621855a7100fc40351c1a14123085c2a5389f1a200f8c0828717c6c410b31a2085e5910c308b88216c84410982623f788c66202089083031547c4cd11a1412406262a268a4063c2c20a1c5b4510c2c6f88a174f4428ab4a2a618a0821a1549c471b46122050c2af78820a20138e1a0830614674416718162412a071a2bef887176b4410ad2a208566d151cc4841010bca220c5d93106285688f6a202688022342440e145a3d1042a2f89faa2c282460c2c5d5310e309f8875e5aeb9722b745abace963aac6554aa314dea30509a6e92d294c497a4491ea8d845da27910286440ea000fc67c63a99c30dde6d23339880b9e5b22a493e09b64be25092108ce4041da8db86a233418b8b605222380f0871034e18a0a584b82220a604480e803a000)) (.node (.leaf 0x520d10a204488026284480a2c4643106203d8802e30282440c0841412004458410288e6e20840711009449c102897aa21c482311c228c88310e2c43082f22844e081c4123100fc504881410840a201c9110206100cc40271a1614106042559882100bcb05888814108d2622840a91024450c101888be2144c8910420778805a3c2420a084d5b10624848821307441881262008970820b12d6c42885ae2344387104243c88210604401716142050420fb880ba442080c409d101cc58c1018914a208501f10620a7930a091828d11b9449880ca2016920910286105cc401f261040420278806630282420c0c491310e257c8851303c41093ca20c801f12621a788513fdc428806620098d112028e106044057123040e2121880f2282082c403b1009ca8810109c4a20c4d8111e207688076446081c470b11a200d8802e2008912028512d7c418880621c408f10104401f1040e205f88092302420a0c403b100754881030858a208805b10425fd88a5a8ac295daa9e52fa9094069e64e4a6b131e95a489a35110a868415a038f9e7b23ca9d38e6271437b9ae0d3667e3309910bfa5be2bf9588a8a50827592908ca4161fc8f7077e3a21c28da06963041628a1848e22a10687383621600a184981ba09602b80e803a000) (.leaf 0x0))) (.node (.node (.leaf 0x401b1c125040a205a8871165c418808e302c2420a08402d1e182040420e288a1195c410802e200a8a091028e10104d080c18819e21c442510e20cb8821045c41080ba20088b0820510084401916204042058882100644017182040620309309082021016c404d1030420158b0a0918291101d4428925e2088017114203e88211184411b0821025c438810a20c43cf106200a88022284420a1c411510621e0883109b441080e620c428110420ac8821e14423040e21fd8871055c41087f221441cb104212c8821006478684841419708b10074401b14121050c211c88310184785841028804e200fa01831036c4188bd2208401d1614222050420ab882105ac42881da22cb0410812a21c405b100a480c10838e20c4067281031621c9883106d4418817220840b3104213e885496a4411e68b6440a19108e8003e99ed8f3277c3af9c80dc26c43429940c325dc2df9688b0a5682a594e0a364fe27092688fa46022190988123ec1e08e9070e36a1a68cc05e62e014c89f048e2100f9875833217c0af850825e11206d82f812207402b80e803a000) (.leaf 0x0)) (.node (.leaf 0x11ad442a31015c810109fa627448811036458c8c1428a25e22c52a710c28b88821573c45098e22056880a6208084fd11162a41885153ac458aeca208513910425ae886963c40808576f126282388213fe4410aa2a2084de911429cb88b1203445e51006c410388152201a880663c2c28242100c4a291041440691040e2a6488511e9c414714126050e20b788046400a8f0b08307152a4450a9aa2184ff5106282a88211e1c41811a14122060425c0883fa20108820211f2446e514122051a25478809a3c2c2440c0846751044c6090484181080d6201a8d140b190838b14924430827a20678816e282440c0850ab1042b9a885160ec410ae662344c4f1042122880562008e020314bfc430910e240a8d08202123dc40f710044504841818b1ee20c57a7104287588e158e449898d220850b910e2bf488212b8440a91816121060a26228831046440e510054585048c1c888b1220138f0b210830215a74418ab2621447db1009c401d126050a22a58828634302440c084f5f10c2abd8825cfae09676b1e580ab9158ea7e530a91144ea0a4f6a6b93229744aba4e923a90045ba13900a7e83d09d20e5670e3789b50d0a63c2fa9698aae50027192288da45021990587f23b01c98d505f62de1608a9050e26a12688c03c21c40b184501ee0da04480e803a000) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x41cd1162018920908203100ac4011303062156883100f441880a220c4181104201f886101dc410806a386060c4299106200da1101821016c41081ca20843711048822cd8418851e20c785089010b0829221c410b1042023883108344194083105d441080b22087868c84101086ae208e841880de234407f10a20328831133c41080b2214401d10044488107084f220c41fb10620138d0b08202101ec41880a223440e710420f98831066c438804e284440808433910420b088216242230416201f88a10314428f0c0a091028e112cc410808a218a0438803248244080843311043828448081c405d11a200b8c0a090828211294410865a208425910a219488228106205f8874089f70f4a7883b59d38e6271437b9b28d5a6803319918c526163019798b7659e2c09590a8e53428b93e899e4b224f92088ca448215903879e3b21ca8d806863261848bb059e29a13e898046a2180fd872035618e0bd85182520fe070829010e06a02680c003a000) (.leaf 0xbe5a23461d510e2f0489600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e803a000)) (.node (.leaf 0x43091057488c1028a88e2084a5710c24468821232c410a80a20854e7104286e893147cc4888d1221e49018210e44436740306275488212ccc410a08620c42291023c98484141880aa200a8f140b083021091441251e12105042095881122c284420c0c402b2e1c127050a287088b1467c4188dd62084f3310421b088052342c60a18473310c20428806e20108b0910302101dc80151a2410504208f880ee200a891828d10c9440f7161220504231688222284080847d510628cc88213b444109e522144967122278f88211b744689b0e20849a9106288088210314401336141210618202288082344c2440c084d9f1042aef8821088440e31c30406201b88036488480a5c44c51012c40271040428b788210bb441bf1e104042199880d2304420a144e7911422ad880563c2440a084d6510421c088336a060c4aad1042ae588510f94403318141210604242389d1452c43881ca201c8802e6420a0844d710744584101091ae23c409910194b881010813e40148a09102825bfad8968ab28585abb95a2ab454ba981452a0c4f7a74931693c47aa2990d284c417a048fea7ae3c89ce0de26a032c9868bfa5e02e19698b1256c2a794c8a2a4f8254916887a4201f08e686a233417a8ab852224a11687d83b21bc0b685402660e2051821808e000) (.leaf 0x0))) (.node (.node (.leaf 0x11c94418916e20c40291005c5088814308032504c20808474d10625b08831183c46884d622c40371004c605841428835e21c4da5104232488310724410809a200e8a09102861368c4108782208407310074888102893de2084b31104204f8802e282420a0c412b10a26be8821230c4188fb2214415d10620388e092821610ccc410815230284420a087870584981428939e234415b10420089b19082051015c6090c1018835220843b310425f788210454410803a2c882080848e110a25748831053c4288062302c6420a0c405134221040620108e122020610cec4108082502460874406914422040420128f0e1108282101846860488141093162184ac310623fc883108a4418866220849fd10620ca88211cd4458806a200f8e102021155445880c620128918205107cc488817e201189102021345c4108052200aa1082034f1a7192fe94a496a4411e68d6447a1c90aa83840d9f50f6e79a3ad9cf8e426da35e9a80d066663249850bee5ba2c395a8a9a518271931895248c23790e883a4001f18e986e233c18f8ba856a27811d88784021e40e386a831a1700a984501ee0b804d817007e000) (.leaf 0x0)) (.node (.leaf 0x10c044293100e4402d1a18107042cd988d13ab446991005c584881870a436221c8805a2820a085d0510427a5889ba203f8910282122e446bd1036c5850418109b3224c78c120908303172d4410b53222c5bfb1042a0e88716d4c418aec6208567d1142eb58821612c410b19a2445a2f11a2a81882146fc4e4d12204042b3588712eac44bd101ec585041858b3fa2144f25135e44941028acbe2344af31019c40211e24123070e2a358831431c4059181624221070e2b2b88213e744f6b18104042c7988313afc419f1006c58504881c50a20e2284881222080858eb1062bbf883155a4468a19626848e0821f12cf44723106bc4841418b14e2085873104255d883c620088f0b0a0908403134f444e51004450c841860a59a22c5e3f10425c588e42203f8a1028213ab446991005c5848418189c5e233b880424440a084afb107c440773410504297088513d2c44dd101fc48414108b2e200f8802e6864e0c9c583110e2b5c8861728c450a5422445a9910627ae893ce282480a4453e51042b3e8831526c410a3ce218545110c296788660aafe173eb4e598ab8150ea3850da7f93c29c44d3a6292da950499a4591f28dc44ea20104e80a3e59eb8e9a73036c9af0cfa6602ff96d8b3257c2af948099e4b224a90b07a63b61cc8d205de29e12688c03be1860b4853025e11207a82b812207402b80e803a000) (.leaf 0x0)))))) (.node (.node (.node (.node (.node (.leaf 0x101cc41a10821045c410802a344060c402510e2014885601063c2c244082c403b10a20248821004cc840c18803224c4031106200d882101b4428e0a110820210434410808e22c40371042049882100544900c70820e21478684841010802e286060c9843310832810420099208182101a441881fe21c4051106382c244081840151004440c10805620dc041880ca23440111412204046c20840f710a38288060c70684841018c0a091820d103bc46881da208401516121040c3448406090845080362084011163030c20738821009c4188026304060840171043424a061c4035104200c883101f4410803a215804188066208904900c58808a20c40d710420108873f79f70f7e7923ba9d60e8a71a37e9b80d6669633c9970c7e6142fb9768b7a5a02b99558a564fe275936098a49823d91788824161ef8f0875e3921ae8d2865a30a16f8ad052e27a122888841e1f20e286a031615e0a084782020e406382a812e07a02b80e803a000) (.leaf 0x549d12f0c4025141210616285d8943a20f58c1028214ddc403b100d440151814123088a2c2d88715d7c428a86626a3940a082821447c4e67100d4604841810b71e20c58dd1042e1388a160f4410b02a20856e911a2b5788715d84428b48e2084d7f11e5445411a14106042d1888317f44450c30e20852af143345850488181093a221ce880fa3c3028446101c58d310a2fe488a179a4410a8ea23b88b12092030d1614c468a5b228d98a111028214f0c438f3c161050e2ac388217e5c410ab8a24452db1184c452b12105042d648851826c458b9fa24450a711d1441671008441438a64620118802a582c28442100c54dd103ac40a1100ac81410a2362615880b6282440c1c59011042c0688216abc478b95624c5377100ec40351005460504882030bd8221c5353125544029261050e2baf8821709c418b57620860771042b7488514c2441671c44123060e2e2c88b1691c418b3e2228578112229a588aee212889102821540440a910104402f14106042fe888318344410a51a263b881562420a085cb710c2c0e8825faae91662b1457baac14aea3a50ea8013c69c64d4a6312de95247ca37117e8a24299fa8f9a7b03c99d10e4e6e034c99f0cbe6422f89750b6e59a29f93588f64222028fa07963ae19d8c7859a2b014989d84b223c0f687403661960bc84a018a0a804580e803a000)) (.node (.leaf 0x404b1008c4021121050626bb883101c44025126040a225b88510814401b124041e272f8871006c40131a1614121071e20a5880322c2440a0841b3101f4c0c188cfe208485b10a26ac8831049440e7121040620e38803a248083c4205100e48841028936620c4deb1042721882101fc401b281040425cb88211f7c42889fa20c402d1e1814222060c2158893112ec41085ae20c4a7910626e488512bdc4109b8e208484910c205288042282460a7040c31008c494102883222020910820310cfc4188056200e8a21082821257c4788dce20842f310e20e4882a22064442a310420328805a482420a0841ef1018cc0c190052228403b100dc705841410826234682082c43ad106216a88210114403f224040a22f7883101d44051163040c250b883106044057122042c2207885127a443891b22184051100bc5848c14589eea208403b100754841010937e21840df1004468584141097ee21c4b2b10a271f883554aa3149aa304f8a7512fa93647fa38918a8a8434a0a8fd67ce3d89e50eaa73838d9bf8d7269c33f9988c8a62830597b8ba258a2a594309de4a824591b88a241a1fe8ed86fe36218d8b985922ac13689404221f40da86602f615e08b83e817609e02b80e803a000) (.leaf 0x0))) (.node (.node (.leaf 0x109244288282234413f10420178c0920205107a44108a8620c416f10620108d0a091028210ed4428802230284440a2858510901058805a342c2420a0c40171c223041c202c8f09102051060443887562084115106241688d104cc49885f220c403f16124041620168803e282084440f110420278b11102021071c419708d10144a040c5885d220c451310622888831089442885be20c480510a209988711fec410807220189018210a74410808a200e89082028010620098e0b0910286100cc40191410404202e8821006c504981088812a208422d10421ad882117c4410805a2824a087c406b104200c880222c2420a0c403b16241040e202b8e0910216100f440151410404200d8f09202071109c41880a66460614404d1a22104062028880722061440c710a22ed882103ac41080e22144155104207388d4d5a6392e293c48fa4091ca8a8445a1390467e63d89df0ebe7423929c20dd66ce34c9968c7a6082f59760b5658e2b89550a6e51a27e938098648c23790c083a3e01d08e1069e33218a8be05b62a6144890841a1d80cc859028e11a07282b812207402b80e803a000) (.leaf 0x0)) (.node (.leaf 0x14bfc468a2ee20c574310c2170884fa2014a020310c7440b31e18123060a22648828e201c8a0828e142e4468af96208524310429f388214cbc4308a9620a18d0c0908306138744108fc620b78803a2420a0c4c1f11c2bda887158544188d822022880324460a284c9f10e244f88066286480a3449b5113345081010808e201590026286440c3850c510429958821372c418ad32214586110c2783883106a440111624522060c2386888fe282440a084c811042ba2883148ec4388fda21218a091828b164e44388072201b8f140a111038a1496c418a79a208512b10c25b1882154ac41086f621298d12082821383c410a11220851851062741882155ac488ab7620c507310a2b6a88515ec44589a822144c4b11a2b2788215e8c410a21a20859151042c87885142044288dbe20158802a3c2420c08412b1022440191a123060a2bca89313e1c42883ba2008960a1118313535a9394629e84cca52125690e478a35116e8684259fe8fba7c03d19d48e6a6ee3579958c7261c2ff9788b8a5a82ac94489ea4d825d91d08ae4001f18f1875238c1b78ca06162ee1688ad052e27a12e89004462060f4873035e1920ba85602760e204481b009e000) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x10064401530306202088210114410e0c1908202110dc45882462084075116202388310484410810a22840291c30306201e8821008d0840c10d0b191020a1027c4288096218406d10a2158882104644129087100ec4888066228402f3220304220f882101ac410854a2087058510101881ea21e0041940961012441083ce20c4033104302c282460a34404512620f08831c143220404201c8862a10620088c111020a10774418808220c40231005c80c108212214401f1c141040420e88831005468604101080ba20c40bb10620258821e1816121051620148a091821710044785081010d0b0928205100c4410803e200c901821014c468802a2c286083c405910420138804620614403f1062864c064441c3106203e882440a19108e81c3ff9f88f8a7a83c59db8e8272437b9b30d5e69233a9960c7662830597b8b825a42c395a8a7e52228793f09be4c225291c88aa4382068fc07ba3a81c58db866e31a1728b2052627612c88f04121d40cf85d02ae120081833816207a02e80e803a000) (.leaf 0x63a11042d1688b17cbc438bc4e2145fe510e307388e16c54450b7fa214630711a2a3088db6223a8e0b093038514cb4502f13b2c5041498b972214630510e2ba88aa8a202c8b08282162744dd71004470904881c10be0620c5c21114310a88d16894410a5aa27e389ee62820a0858051289c6860504a41c389d4e20938811a202188076342c28444142863831042b648ad662c8420a585d7510a2d8988d1558c5247119244881410b17a29c692111828b17f4c438c01e20860a910a31798821617c506f1015c685041810ac3623528805a344c24e0e1464cb126327e883151c44f7f11564508881810aa7e27c9882a2204588282168b44b8bc4e214566113da441391a123060a30918871657c56df22204042c08898422060880422820c085bfd1042a3088db6223a8e0b092838516ed4438ad0e29e9880b24820a2c5ab911627f189b3a2398881aa2820c44630510431cc8871801c438b8422085a4b12229c28a57a206a8f0c0831316894410a762283b88db24460a1c5c9f10e27538824e204688086201d8d0b0a1108503175d4428c03e2145897156d4785041430b17a29c6921110286684b3b199ecb264ab1e18b6c3e610af016deb5259aab91506a66524a8b141e9be4b3a36917a87642ca0f0fd67a43c39da8e9a73036b99d8cb263c2f19620ad654e27a936093243620c8ee073634a1968b2855a29013989584721e00e185c82aa0c8055823808e000)) (.node (.leaf 0x40ad1018c40131620506254b8851466441880e220088c1209203071017c40331005c984143880ca20108802e28a0a0c552110a2535883100ac401b100544a014288e2220c4409109fcc0c18839620568a09182871011440411a261210606296f88b10ccc40c3124040a20508803a20088e0a0830711894418aa222084a9110c2283880626440808516f10620c38806a200ba020310914403112704142222880ee482081c412110104401f122050424dd886126f44108fee20c498710426c48911211c438a0be208454b1014c490102885d620199a0820b102dc40831005c4881410a22e208519b10a272888214ba4430a7fa208409f200a450484145880c63c583440a084de710e24dc88710ad4404f241210504286888314a44410913a20c51f910a24b18821081c41bd1a1040429b388213d04410807220098c0b1a08306129cc45881e6200d9b090828514f7c4108f22208419b1016440212040424a2883110fc404310064410289f4a20c54b510427e088f5a6acc1626ac4539a88940a9e84cba5e92868fc456a2410a27f83ed9ef8f427623a29bf0d7a67e3169840be65d62dc9670afe562291939092647622c90f083e4021dd8df86c234417e8b805862a614489b045a2100f9869030e140091841817a0a002b80e803a000) (.leaf 0x0))) (.node (.node (.leaf 0x44e310624fb8821140c430805e200e8c090828b10dbc4188aae21440d510623268871008c4017141230522203b8a093020d10054401324122050e20f98a15610620098c0b0a0918311131ec48898e6234482b10423ad88312284438832e20c40191e2a1040a218a88c1249c41898d6208409310044504841410808a200c8b09082831221449882e223440a51008450410108a122084059100dc4881010816e302480814439311c20fe8821005c4015181420514201e8802ac060c401b10044588881450920220c4645104209388510ba44308052200b8a1108282100bc5849c1028818222c42cb10420348f0d1020212394418841a2084171104203899281851007c40111e141050c20098c0a11202a2101cc401d2210406253f8821017c78c841018831220c426910a203d8c0b0a082821088c4188092382c2440a144031181614121060c20fd885100d4b848410188056200b8f1020254eaa014c6a1c4ffa78938a9a84b0a4b11ca8c845aa1c10a683640c9ff0fbe7c23c69dc0ea67363779aa0d1666e3179848ba659e2c09590a3a4e624f92088ca4482158f9075e3921ba8d006463061748af04ea2380fc877034e18a0b684c02260d604881d007e000) (.leaf 0x0)) (.node (.leaf 0x165e441893aa201688032302520c4451b911c20d0880da401f8802a2c20c2c56751042a298851392c4ac71814105162a7b8861235442f1100c4984841838ba262085b331162df188511d04449b101446850418889d1620098802230288420e0c50451186c508881410b41a22859f91042d0988214874410b70e20854d710e277f884be20258910282133fc49dd14124050e2e11887162c4438b2de21c5b4710e2af2882133e4407910134c8c1428ab7221c53cf10a24678814e2024931108303165dc4a89b6624e48c0b082871463c42896e2205188056306420c184109102bc40a910064588881c309e3a20b488022282460c74548510e2a9c88215774438b32221450a510e26d888322200a8d091030215734410ba7e2144ffb1226c504881410a7ba2284a6d103bc40171c14122070428da8821020c404f1005c58508ac1c5890fe22f68859e2082c57991042c9288315b9c410b7e2214593f10428dc8861514c428a85e2184ba31013440211e16141070c232688a7a4c286420c0c5be31042bdf885601aea971ab2a586abc1552a8c519a8593f29dc4c1a4891b68be450a2110ce84a4169f70f2a7783ad9cf8e427043599a58cf262030196f0b3e54626d92088ca44821590387e23981bd8d7862e2fa14c89f04361d20da86602f615e0a0849020e0ea04480e803a000) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x100bc410804a20c404910420b58821059c41080e620c403510620178851008c585041038804e208426f10420b18821005c784841010802a386060c40a310c2c48246082c4013224030a20ae8821056c41080822304015181220404204f8821030441950854211420118c09082031009441080324c2060840211c2030421298851053c41081e2218401f1005c40c1081da20c401516221040420738851a261210406202a883108ec4108052208402b10a2024887101fc4121083100d4410802e484060860584901028827220870c8c0c28812223440211005440c1081ba208422910a201d8831006c58488101081b621440ad10620288821c16141210504206b883100f441080462089888c0c888036200c8818543fa18908a8284059fb8fa27b43bf9d88e8a7283799b18d5267e32898d0c2e5fa2e296a0b165782b294c0a264e625c92708fe46221590387b23bc1c88dd06ae33a18e8c005c62d01598a184b623e10d87f838e1aa0c685c027611e080839016209403b816806e000) (.leaf 0x18edc468b20620c4f011394c4017162442207042ab98957a205a8806e20a085da51062f8a88317554470b8ca21c527d13d6440671614122071c2cc18821716c428ba1622c57eb14bac4019104042ef688216bfc438c1f6238595510c2d34882135144811117e4401f181410704311f88317c64430b1d2208513f14014416f322050a2de688217474410a90223cb881164c282420e085da31142b1b8a3da384440a145ce31042c968821548c544314124052a2dec89114d8c434b105b4405f123060a2c2888b171d4418a4de21e78814a50284440e184f2d119ac42c7104645841830ad522b118910205170ec430b64622c4f011394c40171624421070e308489317ed4458ad22254e880262c4840c084973110a441bb1021c401514122080e2e8f88217554410b92e21c527d13d644067161412107142e61885143fc504b100ec689041810c57e2085af71042f418861742c410c2fa2185dc91042a4688b3a215a9a08282183ec430987e23d48812e20128b21103821604c410b4d22085b191042fc4882601af9970ab2a586abc15a6ab652aa8e14369fe4daa6612f695e4a0a49117289c43fa1890227f43eb9dd8eb271237a9b60d2267430897d0bae576289935096e49a21c90707fe3a61948c305de2d213889503f61de0e0869030e16a0a683f01be07402b80e803a000)) (.node (.leaf 0x4081100744015222050a209288062304420a0c45c510420e988142342080841d5100950841018824220748a090828211b2c418815220448d182031022c404724122052220308c0b12111031312c64410840e2009a110202112a441087062012b018312b54410a44220841a1200544881030a43220878a86058504881cb08f9620880131e1c3210516249488314814410841220198b091028610ddc70504901458861620108b091028211cdc4109c5620840d31007640c188f4a24c4c7f10420478805238282420c1c40572005488c1028a12621841ab1006c6888414108b9622c4123100fc5048c149880ea20288f0b08287126744389c4e208513710c209d880e648208444965104275c88c110844109ab620852d110428de88210afc78d04109881a2302c286420c3c414f2614124052e227888d105bc408d141210514212488176244080849e1104295588210d7440171004481010855a20268b102031025c401316224051e260488312ef443894a220c4ff7104203d8c1b0a082825ccad4966aaf655ba9c14a6a144e6a6212d692c487a36117689e42fa108ffe7e23d29e20ed67243739a80d066663179848bea5a62b39528a064e624f916087641e2008f0874a3881b58d3866231416f8a684ba2400fc86e833a18009b83e016209403b816807a000) (.leaf 0x0))) (.node (.node (.leaf 0x4a53104400b88511e24418807a2c282460a5c40bf10421ea8851164c41081ae20c405d10064488103083a6208411d104205f88210354418e1a092021f10efc43888e220c4237104203a88046242080c4025341220404204c8821038c430806e302c2440a08413710420398a111820b100ac401914121051420318b0a091028610b0441082922144341104205688210064b0c0c188e7620841131042009923818311cc441880a638282420a1c40211a14123050e20088c0a1118291100ec40151a1040e21d7885106d4418804238284420a0c4209106219288310724410803e2c282480a744035325030a206b883108bc42880b248442080c40f110420458821e1c14321051a20608821007470c881010832221c4583116201e951018210c3c418837a21840f510a201392092021610fa4410803220088a11082834dca6712fe942492a4211d68ce447a1c90aa83840d9fc0fa67b63cc9d68e4a7083759ab8d2265c30a9760b7659e2c09590a6e51a27e934096647621c8ff077a3a01c18d1865230c1778ac850a26812588583f21dc0d486302ae13a08e83c01a60b604c819008e000) (.leaf 0x0)) (.node (.leaf 0x1498c430841a2062880262c482460e58596710a2c6d8821280440211007468504881c10a02e2084f6f10626088845a38282420c305589146288188714ea4458842a21018803234282440e1848091168c406910404269f8887a284420a0853591042d58882107dc40bf1c1624222070c2543888f6201f882021599c470b21a21c4e0b104266588232200f89102821686c4109bfa201d88036282440c084f4d106297b885144944288ad22075880222c284420e1c500310425ab893b23020808420f10154401b1a161412208142c5488515894428a6322084c791022c685048c18b0ae7e23c590b10429e088d1151c401b1005440131e122070e26638f0c0b12091039611e6443d71816122060426938817a20148a0828214474418a1b62f44f8510426da898de206085b3711a21a98805e201188026282460e84526910c262c880822013920828215ebc428adc2208403d1005440113814125073a2b1588711d1c45a31c123050a240f880e6200f8a11103061476c450810a20098e150c0a111041314a6c410907a23518f0a0828215084410962a20418d0a111030211324403910074685048c1c389836210c8f0b082876b3b4199d2ccc635b139862be25e2aea1716b2a570aa694faa60504a7013469864b4a4611f68a2442a1a10967ea3e69e38e4a7083759b38cfe66232298a0b7a570290934096649623c910884a3ba1ce8d3065e3121588a5049a1f40eb85e02b611407b82a008e000) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x4037182210404200d880322440808407f10620398821017441081de20c437d1045c20842cf106201a880662061440131c16121050a200d8a0928207103744588c02214402916143040621078861004c68c84105882a62084029100444881010814222841c310a20df882110cc410832620c405710a200c8a092820b100d478504101080262c24a084c4055104208b8851023c41081ce21840251a181040422e788710184410809e22c60c980cb88466208405510e20178b0a090828310144418822221440b31064009885100649088410188826208402916222040c201c8b091820a108b446950851007c401b30306201b8e0a0821d1e1c163040622058821006c585048814308b562084031100544841010806a200989082021018c430818a214402f182210406e42144591104204488b4aaa4591f28dc45fa28910a87242aa078fc27ac3c79dc8e7a7203759b38d1e67232a98e0c365fe2f096b0aee54229294209d64ce24c91f08be44220f90087ca3a81c58db86a233417f8b8855a27812d89204221dc0d886502ae13a07d82f013e08202680e803a000) (.leaf 0x0)) (.node (.leaf 0x503f104204e880b6382c282440e1846f9107746841010a8b62084eb1106222d8804234302440c084685100c460584841818875e203b8b111828d149dc458a97221447d7100dc4019121050628888831468c4288bde22c189082021423c428951a21c42891026c40152210516271b88311ba440dd1004c41068abda20c55eb10c20a6880e6308420a0c46151042c504881410916a2084a5d10428f588a14eac41083ea20178d0b111030610dfc40511005448c1450aa92244481910625d488210a5440dd42204042223880d2284460a1c4185105447060414589e0620c531310c219088046200d8b182831456441085ea202d8807e2420a14415f1042c4025304062184882ba448081451751162ae388210474402d12b040a24ab882153c4410809a201f8806a284440c2c41b31005c7858504881c50a80a214531b10e2aab883104644033461040a214288476284420a18518110c266288214c1c468825620448b0a1110306133dc410838e2028880262480a284f3310c2b688821095441f3181410504287488260eaf1970eb6a5a6abf955ea68525a8b93ba9c04d1a59128e92a46ca2f10e685641c9fc8f5678e3b89d50e6e6e834b99e8cba64030096e8ae655629c93a099647a2188fc87aa3b81bc8d7067e2e614789c84aa2380fc86c832a1780ad84301de09e040819003a000) (.leaf 0x0))) (.node (.node (.leaf 0x10554438865220c4bbb12e265f8821049450c8c105883c2208401d24128040e2095880264440814405d1008c58504141083ca26849e3104251088311e7c4988b6621680470806a201091202071060c41080226c644082c4b8510420118802a484420a1848f3104275d885126bc410815e200d8b09082861048c98508107080a2684440808411f102e440c108f7e20c48ab106201b8d1130205116bc418805a4824e081c44ff10620b488310104686050c14308042200891302051083c41884522084e95104219e88b11774418827a20c46d110621fb8831063c41091a620842e510420448805e24608144c4d10c200d8802e302c2420c1c4aa3104200c8802e382c40a0840131004450c8c14388ffe29446451062025880922c4080840cd1007c48c10688072342c4460a7440471010c7041010885e22c40111a26124051624be882112fc410823e20089110205527a8c942a9f84e1a6992e2932475a33916289443ba16908e8083f59ed8f3275239a9c60df66b433f9928c265f62ec9690b0e55229a94609b649c23f918888a4282058fb87a23b41cb8de86ba31e1808ac852a24e10387a839a18e0a784481a60b603c817007e000) (.leaf 0x0)) (.node (.leaf 0x16264428b7ae268559f1162bff88515af44b8b4e62084697116e44533125050a2e9789115c14438a6f62145b77114291188042200e8d0c120838716d94410ad6a2185cb310425a288336206a940a083021329c4a131031c8841410a62e23ee88072408085bcb1062b238aa17614468a20a25978c0b09083021718c418ae2e20c5d3b1042590882ce203088026282460e445a6310e2e7088d1194443131053c40451220604257288a4e204f880262820c084e13114e440e5161210604287a889e6200e921028316a74468a7f62345c7f10c2b8a88615334430b44621458c910a2ddc88d1695c5109f7e21589c0a1028216a1c410b27a208522f128e4401912105042290886162105880422460c144f9110a9c403124122060427698938638302c20c0856b71062b2288216884410a7ae24c58c11062cfd89312b4c49f3101644017105162deb88215ffc410a6ca20853ff1042c35883174bc470a78e22c51ab1092440f9141050e2f9188559bac695faae0561aa994aaa3850da7f93c29804b1a5192528d043fa0d90327fc3ef9e40ee675639c9b38d626943189738aea52428393a899a4b024991d88b243c20f8f6077639e1a68ba852224211288203d61ce0d8865027211c07f838818a0a804581b803a000) (.leaf 0x0))))))))

def value (i:Nat):Nat :=
  match treeGet zZej (i/64) with
  | 0 => 0
  | r+1 =>
    let width := (r+1) &&& 127
    field width (r+1) (7+width*(i%64))

def row (i:Nat):Nat :=
  match treeGet zZeg (i/64) with
  | 0 => 0
  | r+1 => (r+1) >>> (832+field 13 (r+1) (13*(i%64)))

def base (i:Nat):Nat := row i &&& 127

def zZdy:Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | count+1, d =>
      let w := if d%2 = 0 then 3 else 13
      let i := field w d 1
      let e := field 4 d (1+w)
      (i,e) :: zZdy count (d >>> (5+w))

def factors (i:Nat):List (Nat × Nat) :=
  let r := row i
  zZdy (field 4 r 7) (r >>> 11)

def zZN (n:Nat) (f:Nat → Bool):Bool :=
  match n with
  | 0 => f 0
  | n+1 => f (n+1)

def checked (i:Nat):Bool :=
  zZN (value i) fun n =>
  if n = 2 then true else
  (factors i).all (fun ie => decide (ie.1 < i)) &&
    zZN (base i) fun a =>
    zZr.zZbj n a 70 (zZe.zZcg value (factors i))

theorem zZaG (n:Nat) (f:Nat → Bool):zZN n f = f n := by
  cases n <;> rfl

theorem zZf (test:Nat → Bool) (start a b:Nat) :
    zZe.zZd test start (a+b) =
      (zZe.zZd test start a && zZe.zZd test (start+a) b) := by
  induction a generalizing start with
  | zero => simp [zZe.zZd]
  | succ a ih =>
      simp only [Nat.succ_add, zZe.zZd, ih, Bool.and_assoc]
      congr 2

theorem zZeh (i:Nat):checked i = zZr.zZu value base factors 70 i := by
  simp only [checked, zZaG, zZr.zZu]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_0:zZe.zZd checked 0 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_1:zZe.zZd checked 256 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_2:zZe.zZd checked 512 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_3:zZe.zZd checked 768 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_4:zZe.zZd checked 1024 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_5:zZe.zZd checked 1280 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_6:zZe.zZd checked 1536 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_7:zZe.zZd checked 1792 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_8:zZe.zZd checked 2048 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_9:zZe.zZd checked 2304 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_10:zZe.zZd checked 2560 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_11:zZe.zZd checked 2816 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_12:zZe.zZd checked 3072 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_13:zZe.zZd checked 3328 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_14:zZe.zZd checked 3584 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_15:zZe.zZd checked 3840 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_16:zZe.zZd checked 4096 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_17:zZe.zZd checked 4352 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_18:zZe.zZd checked 4608 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_19:zZe.zZd checked 4864 67 = true := by decide +kernel

theorem zZed:zZe.zZd checked 0 4931 = true := by
  have tail19:zZe.zZd checked 4864 67 = true := dag_19
  have tail18:zZe.zZd checked 4608 323 = true := by
    rw [zZf checked 4608 256 67, dag_18, tail19]
    rfl
  have tail17:zZe.zZd checked 4352 579 = true := by
    rw [zZf checked 4352 256 323, dag_17, tail18]
    rfl
  have tail16:zZe.zZd checked 4096 835 = true := by
    rw [zZf checked 4096 256 579, dag_16, tail17]
    rfl
  have tail15:zZe.zZd checked 3840 1091 = true := by
    rw [zZf checked 3840 256 835, dag_15, tail16]
    rfl
  have tail14:zZe.zZd checked 3584 1347 = true := by
    rw [zZf checked 3584 256 1091, dag_14, tail15]
    rfl
  have tail13:zZe.zZd checked 3328 1603 = true := by
    rw [zZf checked 3328 256 1347, dag_13, tail14]
    rfl
  have tail12:zZe.zZd checked 3072 1859 = true := by
    rw [zZf checked 3072 256 1603, dag_12, tail13]
    rfl
  have tail11:zZe.zZd checked 2816 2115 = true := by
    rw [zZf checked 2816 256 1859, dag_11, tail12]
    rfl
  have tail10:zZe.zZd checked 2560 2371 = true := by
    rw [zZf checked 2560 256 2115, dag_10, tail11]
    rfl
  have tail9:zZe.zZd checked 2304 2627 = true := by
    rw [zZf checked 2304 256 2371, dag_9, tail10]
    rfl
  have tail8:zZe.zZd checked 2048 2883 = true := by
    rw [zZf checked 2048 256 2627, dag_8, tail9]
    rfl
  have tail7:zZe.zZd checked 1792 3139 = true := by
    rw [zZf checked 1792 256 2883, dag_7, tail8]
    rfl
  have tail6:zZe.zZd checked 1536 3395 = true := by
    rw [zZf checked 1536 256 3139, dag_6, tail7]
    rfl
  have tail5:zZe.zZd checked 1280 3651 = true := by
    rw [zZf checked 1280 256 3395, dag_5, tail6]
    rfl
  have tail4:zZe.zZd checked 1024 3907 = true := by
    rw [zZf checked 1024 256 3651, dag_4, tail5]
    rfl
  have tail3:zZe.zZd checked 768 4163 = true := by
    rw [zZf checked 768 256 3907, dag_3, tail4]
    rfl
  have tail2:zZe.zZd checked 512 4419 = true := by
    rw [zZf checked 512 256 4163, dag_2, tail3]
    rfl
  have tail1:zZe.zZd checked 256 4675 = true := by
    rw [zZf checked 256 256 4419, dag_1, tail2]
    rfl
  have tail0:zZe.zZd checked 0 4931 = true := by
    rw [zZf checked 0 256 4675, dag_0, tail1]
    rfl
  exact tail0

theorem zZds (i:Nat) (hi:i < 4931):(value i).Prime := by
  apply zZr.zZaM value base factors 70 4931 ?_ i hi
  have heq:checked = zZr.zZu value base factors 70 := funext zZeh
  rw [← heq]
  exact zZed

def zZai (values:Nat → Nat) (ms refs bound i:Nat):Bool :=
  let m := field 27 ms (27*i)
  let ip := field 13 refs (39*i)
  let iq := field 13 refs (39*i+13)
  let ir := field 13 refs (39*i+26)
  decide (ip < bound ∧ iq < bound ∧ ir < bound ∧
    values ip = 6*m+1 ∧ values iq = 12*m-1 ∧ values ir = 12*m+1)

theorem zZbc (values:Nat → Nat) (ms refs bound i:Nat)
    (hp : ∀ j < bound, (values j).Prime)
    (hc:zZai values ms refs bound i = true) :
    (6*field 27 ms (27*i)+1).Prime ∧
    (12*field 27 ms (27*i)-1).Prime ∧
    (12*field 27 ms (27*i)+1).Prime := by
  simp only [zZai, decide_eq_true_eq] at hc
  obtain ⟨hip,hiq,hir,hep,heq,her⟩ := hc
  rw [← hep, ← heq, ← her]
  exact ⟨hp _ hip, hp _ hiq, hp _ hir⟩

def zZI:Nat := zZi.zZp
def zZcV:Nat := 0x3129892c00622b1117f2c416202fc987ac3c5f630e186ebe161930c57b2c276132f41842c205e4b071836bc460ab05177cc0d6062ed980ac045d6aff97faba75fc2fdd740bf15f82e617d2be85c92f797bab895eb2f556febce5e6ade978cbc55b72f0d784b695de2eed6c2bb45d9ad61758bab5a92e91746b475cf2e75684b975cb2ced71ab8c5972e2170eb245beadf1632b785bbac416dab6c585ad996cab055b02d7d5fab565aaabcd6a0b4f575ad1968aae15a02cfd5aeb3959c2b31654b295612c8163eaba58bac59564b0f5872aa9612b085502c0d604a9857e2bed524af15782a255d2ae85422b7d5bca7a56aab514e2acb565298d580abf52caae156ea525582abd492aa8553a8f953ca9d51a2a5d52ca2a5472a3543ca875432859506a82507a9dd4eca06536a9b13f2a6052fa7c54aea564f4294149e9df522a9113aea3c51da739464a314e2a8954489b950ea871360a1550a269941aa0c4cea8114069944fb27d53149ed4f626093ca9e44bd276d3b49734e927452d29cd4e625713829c04a8a6d53689444d726b52789a34d124c9334999495264d3249224c3261522c9814c0241d2f297847ea5c92e28f14b2258d1cc95a4aca35929e94e465a50d2848c549d24e516c930497a2a524c925451a47d23c89348aa45110e90548221f91f68fa43b23bd1dc86c47123850c28d4469a1651928c8426a31118684545aa2d106a8a8453a0a113c89d40e2245120815442a21100c87c43d9fe50e48713f621ad0d47e4430217cfac85842b9f1d09684a3de21090827b141920c4f4e8274131e8503681a3cc2051026788402a010eec7f83fb9dacfdc7ed3b01f98fca7553ed1f64e967cb3e51cf4f7c7bd3969eccf647203d51ea4e287a33d11c08f3879b37c1e30f166e73be9df0dac76f3b71b2cec676235b9d6ceb46ab3a79d38d367443a19a30e6c7353411cace5467738e9c70cc8711388195ce027003269bc8de263e3701b7cc5c6d536a1880d8e6c630a1ad0d665fc3531a94bde69734b178cd126882eb19e8cf25c433719b4b6a65c32d966cca26502c59918c8a57331998c8ac4624311955cc3861b2a51830c1653430017fca545f22f89460bcc5e52819768bb24f62e697309d25ba2dc9354b4c5a52641650b264ba2c3961895c5762ba9278ace566249156cab447c2a695308ea53e29e91a0a6052f22e9478a3a445286943086c4ff27f10a49cc4e520493609ae3f5266132c7ce4c025f8f8096c4b51e892909463bd250127c7724912480ea08fc47d1cb91648b036722591286b843a21c8d308664321a3107483832520990486344012000c307e83f31810f4079e2da1df8ef85863af1d70adc73e39e1518e5872a29f1c00dfc51e3741b989fc6da36c13d8d3869a25a1a40d1c4a8331198091464031f11b0c506262301820c0c4442ec17588445bc2dd1050b505a62031590ac43d828b14507204ee2760da89bc4dc1af12f897833e25612a866044a2240b4087843a16410b08542b81f80fb84e43ec1f509c07943c812a0d286901fe1660b2834429c14d05f84842400a208c846013c0fe07e82301ca0e404003581aa078

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000000 in
theorem zZbJ :
    zZe.zZd (zZai value zZI zZcV 4931) 0 233 = true := by
  decide +kernel

theorem zZbI (i:Nat) (hi:i < 233) :
    (6*field 27 zZI (27*i)+1).Prime ∧
    (12*field 27 zZI (27*i)-1).Prime ∧
    (12*field 27 zZI (27*i)+1).Prime := by
  apply zZbc value zZI zZcV 4931 i zZds
  exact zZe.zZaw _ 0 233 zZbJ i (zQaE _) (by simpa using hi)

end P156DAG

namespace P156DAG

theorem zZek : ∀ n:Nat, 2082 ≤ n → n ≤ 10^18 →
    ∃ p:Nat, p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  apply zZi.zZbQ
  intro i hi
  exact zZbI i hi

end P156DAG

namespace zZag

def zZcv (values:Nat → Nat) (primeCount m ip iq ir:Nat):Bool :=
  decide (ip < primeCount ∧ iq < primeCount ∧ ir < primeCount ∧
    values ip = 6*m+1 ∧ values iq = 12*m-1 ∧ values ir = 12*m+1)

theorem zZcu (values:Nat → Nat) (primeCount m ip iq ir:Nat)
    (hp : ∀ i < primeCount, (values i).Prime)
    (hc:zZcv values primeCount m ip iq ir = true) :
    (6*m+1).Prime ∧ (12*m-1).Prime ∧ (12*m+1).Prime := by
  simp only [zZcv, decide_eq_true_eq] at hc
  obtain ⟨hip, hiq, hir, hep, heq, her⟩ := hc
  exact ⟨hep ▸ hp ip hip, heq ▸ hp iq hiq, her ▸ hp ir hir⟩

def lower (m:Nat):Nat := 96*m^2-2*m

def upper (m:Nat):Nat := 108*m^2+3*m-2

def zZS (ms:Nat → Nat) (start lo:Nat):Nat → Bool
  | 0 => true
  | count+1 =>
      let m := ms start
      decide (5 ≤ m ∧ lower m ≤ lo ∧ lo ≤ upper m) &&
        zZS ms (start+1) (upper m+1) count

def zZdR (ms:Nat → Nat) (start lo:Nat):Nat → Nat
  | 0 => lo
  | count+1 => zZdR ms (start+1) (upper (ms start)+1) count

theorem zZaD (ms:Nat → Nat) (start lo count:Nat)
    (hp : ∀ i, start ≤ i → i < start+count →
      (6*ms i+1).Prime ∧ (12*ms i-1).Prime ∧ (12*ms i+1).Prime)
    (hc:zZS ms start lo count = true) :
    ∀ n:Nat, lo ≤ n → n < zZdR ms start lo count →
      ∃ p:Nat, p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  induction count generalizing start lo with
  | zero =>
      intro n hlo hhi
      simp only [zZdR] at hhi
      omega
  | succ count ih =>
      simp only [zZS, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hm, hl, hu⟩, ht⟩ := hc
      intro n hlo hhi
      by_cases hn:n ≤ upper (ms start)
      · obtain ⟨hpp, hqp, hrp⟩ := hp start (by omega) (by omega)
        exact P156.zZB (ms start) n hm hpp hqp hrp
          (hl.trans hlo) hn
      · have hp' : ∀ i, start+1 ≤ i → i < start+1+count →
            (6*ms i+1).Prime ∧ (12*ms i-1).Prime ∧ (12*ms i+1).Prime := by
          intro i hi0 hi1
          exact hp i (by omega) (by omega)
        exact ih (start+1) (upper (ms start)+1) hp' ht n (by omega) hhi

end zZag

namespace zZcr

def data:Nat := 0xf1a1b8000000211ae411f00000001090d744f80000001201cb2ff000000003bbbfc8800000000623b504f00000000c4faadc080000000706a1451000000004479837f000000028cc8facd00000001c9a879c780000000f9a800000000000148f78d0dc00000000677208f80000001d6a6ba27c00000044ff6597f80000002c385fe440000000189a5a82780000000a79556e0400000000e250a28800000004954c1bf80000001d0047d668000000022343ce3c0000000e0e40000000000007db3c686e0000002a1e39047c00000010f535d13e000000052432cbfc0000001a5a2ff220000000069a2d413c0000002db02ab7020000000a03285144000000003e260dfc000000183b23eb34000000037d21e71e0000004ef42000000000003a961e343700000002f71c823e0000001aa01ae89f00000040591965fe0000000ae217f910000000113d16a09e00000014a6155b8100000025ee1428a200000012be1306fe000000261c11f59a00000029c210f38f0000001f0d100000000000073e0f1a1b800000241c0e411f00000003ee0d744f80000007800cb2ff0000000bd10bfc8800000011780b504f000000065f0aadc0800000011a0a14510000000d4709837f0000002e1708facd00000016880879c780000007110800000000000390078d0dc00000016f07208f8000000d8006ba27c0000014d006597f800000019b05fe44000000050905a827800000019b0556e04000000048050a28800000097704c1bf8000000e1e047d668000000ee3043ce3c000000d0a040000000000111303c686e000000282039047c000000524035d13e000000eed032cbfc00000142302ff22000000123902d413c0000009e702ab702000001cf5028514400000092f0260dfc000000d2c023eb34000000cbb021e71e000000169020000000000181401e343700000285901c823e0000003ed01ae89f0000010fd01965fe000000083017f910000000c29016a09e00000020d0155b8100000036101428a2000001de501306fe000000b56011f59a00000023a010f38f00000082e01000000000014e600f1a1b80000007800e411f00000197d00d744f80000092900cb2ff000000e9d00bfc88000000d5900b504f00000030800aadc08000008d700a1451000000ee1009837f0000000ad008facd00000049a00879c78000009730080000000000f1c0078d0dc00002cc6007208f8000001ef006ba27c0000287a006597f8000051c7005fe4400000009e005a8278000026bb00556e040000173f0050a28800000089004c1bf8000002df0047d6680000074f0043ce3c000007a500400000000005ed003c686e00000eac0039047c000005a60035d13e00000df90032cbfc000013ec002ff22000000289002d413c000006a5002ab702000027090028514400000aed00260dfc0000023d0023eb3400000d4b0021e71e00000bd80020000000000824001e343700000266001c823e0000055a001ae89f000021cd001965fe000003520017f910000013810016a09e000011e000155b81000001d5001428a2000006e3001306fe000026a40011f59a000010db0010f38f00000be8001000000000035b000f1a1b800005fa000e411f000000f5000d744f80001b2b000cb2ff00000c63000bfc88000004a2000b504f00000c26000aadc080000200000a1451000007a30009837f000001e30008facd000004d0000879c78000116100080000000001d300078d0dc00006a60007208f800007670006ba27c0000e9e0006597f80001d5b0005fe4400003e9c0005a827800002b8000556e04000027300050a2880000f750004c1bf800000eb00047d668000005b00043ce3c00004f400040000000002a50003c686e000029500039047c000063600035d13e0001a6a00032cbfc00001860002ff2200000e050002d413c00005330002ab702000041e0002851440000110000260dfc000138100023eb34000035a00021e71e0000d5e000200000000095e0001e343700002740001c823e0000bd70001ae89f0000cc90001965fe000002300017f91000002e600016a09e00006d7000155b810000ee10001428a200003ec0001306fe00011f500011f59a000081500010f38f0000215000100000000066c0000f1a1b80009dd0000e411f00005380000d744f8000f0e0000cb2ff00019b90000bfc880000da40000b504f00005b40000aadc080006ed0000a145100001b200009837f000036a00008facd0000f5d0000879c780006850000800000000b1f000078d0dc000d4600007208f80006cd00006ba27c0018e500006597f8000d1700005fe44000037400005a82780003570000556e0400033a000050a2880009a300004c1bf8000ae5000047d668000da8000043ce3c000c1f000040000000058900003c686e000a10000039047c000173000035d13e0006d2000032cbfc00022700002ff22000081b00002d413c000e6a00002ab7020006ee000028514400066f0000260dfc000873000023eb34000189000021e71e0003950000200000000a3b00001e34370004a000001c823e0004dd00001ae89f00023900001965fe0001a5000017f9100015ba000016a09e00040c0000155b8100080700001428a20008a500001306fe0009ee000011f59a000527000010f38f000233000010000000059600000f1a1b80008100000e411f0005e600000d744f8022ec00000cb2ff0010be00000bfc8800039000000b504f0007b300000aadc080002b00000a14510008cf000009837f00133b000008facd0003c300000879c7800a2700000800000002c80000078d0dc007c4000007208f800e89000006ba27c00b2e000006597f800902000005fe44000dbe000005a827800d8000000556e040009d0000050a288004ee000004c1bf80000e0000047d668002370000043ce3c002d30000040000000cd2000003c686e001e10000039047c008930000035d13e00d580000032cbfc00195000002ff220002ee000002d413c01f91000002ab702018ef000002851440067800000260dfc00cd70000023eb34003550000021e71e005330000020000000a5e000001e343700153000001c823e00137000001ae89f00634000001965fe0048d0000017f910000a30000016a09e001a500000155b81002c5000001428a200c15000001306fe008d10000011f59a0104f0000010f38f00319000001000000062b000000f1a1b8093c000000e411f004d4000000d744f80a78000000cb2ff00217000000bfc8800641000000b504f00168000000aadc081d4f000000a1451000270000009837f002f70000008facd00020000000879c780cda000000800000019300000078d0dc0f930000007208f8214d0000006ba27c09850000006597f806950000005fe44001b60000005a82780226000000556e0404d900000050a288010b0000004c1bf8029e00000047d66801f000000043ce3c02600000004000000bb00000003c686e007a00000039047c067200000035d13e03b700000032cbfc065a0000002ff22004d20000002d413c02c20000002ab7020b8a0000002851440029000000260dfc0bd900000023eb3403b400000021e71e03360000002000000b480000001e343700120000001c823e017d0000001ae89f01b10000001965fe0a0000000017f91004db00000016a09e0079000000155b8105820000001428a2008f0000001306fe12b200000011f59a005500000010f38f03650000001000000c1c0000000f1a1b80fa0000000e411f005a0000000d744f875d0000000cb2ff084e0000000bfc880ef20000000b504f03ca0000000aadc081750000000a145100b800000009837f01ac00000008facd00ca0000000879c783390000000800000152000000078d0dc18900000007208f87f800000006ba27c05300000006597f83c000000005fe4401de00000005a827846f0000000556e04250000000050a28854e00000004c1bf8087000000047d6680e3000000043ce3c089000000040000031300000003c686e4b1000000039047c703000000035d13e588000000032cbfc00a00000002ff22031500000002d413c10400000002ab702a2600000002851449480000000260dfc558000000023eb34054000000021e71e786000000020000055d00000001e343723400000001c823e6e500000001ae89f2d300000001965fe60f000000017f91001b000000016a09e5010000000155b8117700000001428a221f00000001306fe683000000011f59a248000000010f38f26b00000001000008a600000000f1a1b89100000000e411f0dc00000000d744fa7600000000cb2ff1d700000000bfc881fa00000000b504f07d00000000aadc080800000000a145100e000000009837f391000000008facd0b100000000879c781900000000800002e20000000078d0e044000000007208f81a000000006ba27c25000000006597fe8c000000005fe44161000000005a82798600000000556e05500000000050a28a9b000000004c1bf83b0000000047d6685b0000000043ce41c500000000400001a1000000003c686f510000000039047c280000000035d1409a0000000032cbfce6000000002ff22036000000002d413f2a000000002ab70209000000002851490100000000260e008b0000000023eb34bc0000000021e7250a00000000200007f1000000001e3439b0000000001c823fbe000000001ae8a01b000000001965fe050000000017f9130e0000000016a0a5a900000000155b8146000000001428a317000000001306fe520000000011f59a190000000010f3900d0000000010000392000000000f1a1e3c000000000e412267000000000d74512d000000000cb2ff6e000000000bfc8851000000000b505419000000000aadc145000000000a1454d30000000009837fc10000000008facd5c000000000879c93d000000000800022d00000000078d11b4000000000720915b0000000006ba28940000000006597fae0000000005fe45c1
def refs:Nat := 0x4d0a68332a9a04cfe64b33e99ecc8a67933b98fccea67331c99c4cde63133699acc5e6693339894cca66330f9984cbe61d32e996cc2665932b9844ca6651303993cc9a601324991cbfe64332097d4c7a63b2f998d4c665e931698acbc66293139784c466212eb986cc325d130b9854b9660f3069714c166092e19814c065b92fe97ecb665f92fb96c4be25ef2d397b4bd65a52f39794b365df2ee9654bb65d92c79754ba65892e79734b0e5c92e39604b825bf2bb96f4b765752db96d4ade5af2d69594b565a92af968cb4255d2cf9674aae5992cb9534b265912a39634b165412c2960ca7e57f2be94e4af657929995ccae25292b695aca465692b39484ac656128d956cab25152aa954ca1e5512a79414a965492819514a864f729e94ec9e253729a93aca6252f27294b4a564e329394949b251f28e934ca32517266944ca224c5286942c97e50928392e4a024ff25993ec9f24ad27a93cc9564ef27692849d24e724c93849be49326e936c91a4d726a922c9a24cf240932498e47f26193048f24bd25d91bc96e4b523492c495e467254929c8ba4a5251915c93a49b22a925c92a44b248923c88a48924390fc90a48321c91f48f643323b91d485a47323890ac8da46b21291948c641b230917c82a45b22c903c8a6451204913c89a407224911c7fa4432208fdc87a43b1fa90dc86a3eb21890bc7ca4292138f8c8464211ec907c83a3d320c905c79a4132088f2c81a40b1e290148063bb2008ffc7723fb1fc8ebc7e63f11d18fbc7da39f1f48f9c7263e11ef8e2c7ba3db1c28f5c7aa37d1e88f3c6ee3c91e38dc47863c11b68efc77a3631da8ecc6ba3ad1d58d6c74e3a51a88e7473634b1cb8e5469238f1c68cfc71238719c8e046fe3311bd8de46563751b98ca46d636918f8d9c6ca31d1b08d7c6263591ab8c2c6aa3531818d3c69a2f71a38d145da3431a08b9467a33b1708cd46662d91978cb459e3271928b1c6463211608c6c6322b918b8c5456630f1868aac6022ff1518bec5f22a11788bbc52e2e91738a3c5be2dd1468b5c5aa2831698b444f62cb16489c458a2c31378af457626115b8ad44b62af156896454e2a51288a7c53a24714d8a6448229314888f451228711989fc4fa22d13c89dc44e27513988744d626910b89944c620f12f897441a25712a881c49e24d0ff892c4921f3122890c3d223b11c878c46e2350ee88c445e1d711588a43a622110f87244362190e0884c4221bf105882436a20310086b43f61f90d387dc3ea1a10f687ac33e1e70f286643c21df0c9876c3b21890e8873c2fe1cd0e585dc38a1c30b786f43761690dc86dc2c61b10d785643561a90a986943461490ce866c28e1970ca84e432218f099863431612d0c1860424e17b0bc847c2e617108885b42d610f0b3859420e15d0ad84042a214f07a85342960ef0a2850c1d213d09d838426e13506d84c425e0d709584a419611b08c830422a11305f84342160b1082840c15e0ff07e828c1f20f704e83cc1e209907683ac11e0e507182241be0dd04083541a6079064831c0e20c506181a417a0bb03382d416605b05682ac0a60a7052813414209f025825c12a041049824407e08d04580d410a08301681f40f602703a81cc04206d035806c0ca063008817c0ba00902b8153ffe0510277fd4092046ff68114085fe701e80ebfbe03901b7f5406202efe780ac051fc3012808bf7a01900b7ebc02a012fd28034015f98ffe7febf21ff8ffb7e3bfe1feefc37fabfd1f7aff17f83ee5fd8feb7db3f99fcafb37f1bf89f5efdd7ee3eb1fb2fd87d3bf45fa0fa37e73f35f44fca7e4be79f8cfc57cc3f09f82f947dfbef9f20fbb7dd3e15f70fb77bf3ed5f68f7b7d8bec1ef0fae7d6bdd1f52fa87b7be95f48f6c7d0be81ed0f9d7ce3d95f34f997b1be4df24f5d7c7be39eb2f847c1bd59f00f7f7aabdf5ef8f517bd3de5e9af767babd1dee2f707a23db9edaf3e7b53da5e72f677b33cd5ec4f61798bd7debcf2f7adbd69e52f587abbc95ea8f537903d41e9ef1b7a63d2de2ef497a43c59e86f42787bd01e7ef0e79dbce9e14f3779b3c1de66f3277fbcb9e5aefb795bca9df0f24791bbc9e44f217783c75e38eea78cbc61dcef1578a3b85e22f1076ebc35e18edb784bc21daaf06782bb41e02f00765bbf5df8ec677d3be5d8aef4779bb05ddeeee75e3bb1dd6eb7774bba1d68ee37713abddbeede755bb69db2ea676a3b4dd48ecf7673a65d9aecc74a3b21d8ee917623b0dd16ec075fba21d7cebd73fbae5d70e7c759bac9ceaeb175839c9d5aeac737baa1d4ee69751ba89ccce9b74d3991d2ce957303a4dd24e58746ba31ca4e877433931d02e8072439edcf4e4573bb9d9c80e74739b8f9cdce6d71bb9adcd4e34734399dc5ce6373138a5cbee5e714395dcace1f72a394dc36e4e726b855c94e49706b911c86e087213905c0ae3d71e37fdc72e386fcb8d9c6adf771838bdbe4e2b71537b5c4ce256f43885c40de470d3865bbae1770b3761c1ee0e6ea3829c12dcd702380db92e017003719bf6dfa6dfb7d9beadbe6fa37cdb70def6f736cdbd4de96d8378dbc4daa6efb779b4edd76eb3685ba6dd26cf373db9cd966e5b729b2adc56e2363db82dc06c436f5b78d816dbb6d9afcdb56da35e9b5edae6ba36b1b56d6f6d33695ad4da06cfb595b3ad9c6afb661b2ed5b6ca364daa2d8e6c6b525b0ed866a0360db04d3e6beb5f1a6ad796bc34b9aecd7569435c5ae0d226b635ada32d676b33455ac2d606853569ab2d036a9b5499fed4b6a533e5a84d4167a34f5a78cef69bb4d99d8d30697b3a9a4ed26671b485a40cdc68db4699aad14689b331a18d0b665b415a08cc4680b401980cfb67d32e99eccf565b33c59e0cb067733b5956ce967432999c4ce165033799bac9d66bb35992ecce666b23d994cc9645b30d984c8265fb2f98facb965c31d996acb463832c9962c6a656b2b18c2ca8653b16d944ca162bb26d934c4f64cb261890c91648310d91ac8c61fb211906c3b63fb1f986cc7863bb0b98e4c7161231b18d6c1f631b189832c5a62cb0458acc55605b1458a0c03

def field (width data offset:Nat):Nat :=
  (data >>> offset) &&& ((1 <<< width)-1)

def value (i:Nat):Nat := field 64 data (64*i)

def zZen (values:Nat → Nat) (i:Nat):Bool :=
  zZag.zZcv values 4931 (value i)
    (field 13 refs (39*i)) (field 13 refs (39*i+13)) (field 13 refs (39*i+26))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000000 in
theorem zZdT:zZe.zZd (zZen P156DAG.value) 0 449 = true := by
  decide +kernel

theorem primes (hp : ∀ i < 4931, (P156DAG.value i).Prime) (i:Nat) (hi:i < 449) :
    (6*value i+1).Prime ∧ (12*value i-1).Prime ∧ (12*value i+1).Prime := by
  apply zZag.zZcu P156DAG.value 4931 (value i)
    (field 13 refs (39*i)) (field 13 refs (39*i+13)) (field 13 refs (39*i+26)) hp
  exact zZe.zZaw _ 0 449 zZdT i (zQaE _) (by omega)

def finish:Nat := zZag.zZdR value 0 (10^18+1) 449

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000000 in
theorem zZcE:zZag.zZS value 0 (10^18+1) 449 = true := by
  decide +kernel

theorem covered (hp : ∀ i < 4931, (P156DAG.value i).Prime)
    (n:Nat) (hlo:10^18+1 ≤ n) (hhi:n < finish) :
    ∃ p:Nat, p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  apply zZag.zZaD value 0 (10^18+1) 449 ?_ zZcE n hlo hhi
  intro i _ hi
  exact primes hp i (by omega)

end zZcr

namespace P156

theorem zZW (K n r:ℕ)
    (hpow:2^K ∣ n) (hr:r ∣ n) (hhalf : ¬ r ∣ n/2) :
    2^K ∣ r := by
  obtain ⟨t, ht⟩ := hr
  have hcop:Nat.Coprime 2 t := by
    apply zQaS.coprime_iff_not_dvd.mpr
    intro htwo
    obtain ⟨u, hu⟩ := htwo
    apply hhalf
    refine ⟨u, ?_⟩
    rw [ht, hu, Nat.mul_left_comm r 2 u]
    simp
  apply (hcop.pow_left K).dvd_of_dvd_mul_right
  simpa only [ht] using hpow

theorem zZM (N k:ℕ) (y:ZMod N)
    (hN:1 < N) (hodd:Odd N)
    (hsize:N < (2^(k+1))^2) (hy:y^(2^k) = -1):N.Prime := by
  by_contra hnot
  let q := N.minFac
  have hq:q.Prime := zQaB (by omega)
  have hqN:q ∣ N := zQaH N
  have hqsq:q^2 ≤ N := zQam (by omega) hnot
  have hqgt:2 < q := by
    have hq2 := hq.two_le
    by_contra hh
    have hqe:q = 2 := by omega
    rw [hqe] at hqN
    obtain ⟨s, hs⟩ := hqN
    obtain ⟨t, ht⟩ := hodd
    omega
  let:Fact q.Prime := ⟨hq⟩
  let:Fact (2 < q) := ⟨hqgt⟩
  let f:ZMod N →+* ZMod q := ZMod.castHom hqN (ZMod q)
  let b:ZMod q := f y
  have hminus:b^(2^k) = -1 := by
    simpa only [map_pow, map_neg, map_one] using congrArg f hy
  have hpow:b^(2^(k+1)) = 1 := by
    rw [pow_succ, pow_mul, hminus]
    simp
  have hb:b ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity)] at hpow
    exact zero_ne_one hpow
  have hord:orderOf b ∣ 2^(k+1) := orderOf_dvd_of_pow_eq_one hpow
  have hhalf : ¬ orderOf b ∣ 2^(k+1)/2 := by
    intro hd
    have he:2^(k+1)/2 = 2^k := by rw [pow_succ]; omega
    rw [he] at hd
    have hone:b^(2^k) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    exact ZMod.neg_one_ne_one (hminus.symm.trans hone)
  have hF:2^(k+1) ∣ orderOf b :=
    zZW (k+1) (2^(k+1))
      (orderOf b) (dvd_refl _) hord hhalf
  have hFq:2^(k+1) ∣ q-1 := hF.trans (ZMod.orderOf_dvd_card_sub_one hb)
  have hbound:2^(k+1) ≤ q-1 := zQu (by omega) hFq
  have hle:2^(k+1) ≤ q := hbound.trans (zQaP q 1)
  have hsquare:(2^(k+1))^2 ≤ q^2 := zQs hle 2
  exact (not_lt_of_ge (hsquare.trans hqsq)) hsize

end P156

namespace zZl

abbrev Quad (p:ℕ) := QuadraticAlgebra (ZMod p) (-1) 0

theorem zZei (p:ℕ):(QuadraticAlgebra.omega:Quad p)^2 = -1 := by
  rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp

theorem zZdP (p:ℕ):(QuadraticAlgebra.omega:Quad p)^4 = 1 := by
  calc
    (QuadraticAlgebra.omega:Quad p)^4 =
        ((QuadraticAlgebra.omega:Quad p)^2)^2 := by rw [← pow_mul]
    _ = 1 := by rw [zZei]; simp

theorem zZaO (p:ℕ) (hp:p % 4 = 1) :
    (QuadraticAlgebra.omega:Quad p)^p = QuadraticAlgebra.omega := by
  have he:p = 4*(p/4)+1 := by omega
  calc
    (QuadraticAlgebra.omega:Quad p)^p =
        (QuadraticAlgebra.omega:Quad p)^(4*(p/4)+1) :=
      congrArg (fun n:ℕ => (QuadraticAlgebra.omega:Quad p)^n) he
    _ = QuadraticAlgebra.omega := by rw [pow_add, pow_mul, zZdP]; simp

theorem zZaA (p:ℕ) (hp:p % 4 = 3) :
    (QuadraticAlgebra.omega:Quad p)^p = -QuadraticAlgebra.omega := by
  have he:p = 4*(p/4)+3 := by omega
  have hthree:(QuadraticAlgebra.omega:Quad p)^3 = -QuadraticAlgebra.omega := by
    rw [show (3:ℕ) = 2+1 from rfl, pow_succ, zZei]
    simp
  calc
    (QuadraticAlgebra.omega:Quad p)^p =
        (QuadraticAlgebra.omega:Quad p)^(4*(p/4)+3) :=
      congrArg (fun n:ℕ => (QuadraticAlgebra.omega:Quad p)^n) he
    _ = -QuadraticAlgebra.omega := by
      rw [pow_add, pow_mul, zZdP, hthree]
      simp

theorem zZeb {p:ℕ} (z:Quad p) :
    z = algebraMap (ZMod p) (Quad p) z.re +
      algebraMap (ZMod p) (Quad p) z.im*QuadraticAlgebra.omega := by
  ext <;> simp

theorem zZdY {p:ℕ} (hp:p.Prime) (z:Quad p) :
    z^p = algebraMap (ZMod p) (Quad p) z.re +
      algebraMap (ZMod p) (Quad p) z.im*(QuadraticAlgebra.omega:Quad p)^p := by
  letI:Fact p.Prime := ⟨hp⟩
  letI:CharP (Quad p) p :=
    charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  calc
    z^p = (algebraMap (ZMod p) (Quad p) z.re +
        algebraMap (ZMod p) (Quad p) z.im*QuadraticAlgebra.omega)^p :=
      congrArg (fun w:Quad p => w^p) (zZeb z)
    _ = _ := by
      rw [add_pow_char, mul_pow]
      simp only [← map_pow, ZMod.pow_card]

theorem zZaN {p:ℕ} (hp:p.Prime) (hmod:p % 4 = 1)
    (z:Quad p):z^p = z := by
  rw [zZdY hp, zZaO p hmod]
  exact (zZeb z).symm

theorem zZaz {p:ℕ} (hp:p.Prime) (hmod:p % 4 = 3)
    (z:Quad p):z^p = star z := by
  rw [zZdY hp, zZaA p hmod]
  ext <;> simp

theorem zZbP {p:ℕ} (z:Quad p) (hz:z.norm = 1) :
    z*star z = 1 := by
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hz, map_one]

theorem zZcD {p:ℕ} (hp:p.Prime) (hmod:p % 4 = 1)
    (z:Quad p) (hz:z.norm = 1):z^(p-1) = 1 := by
  have hnorm := zZbP z hz
  calc
    z^(p-1) = z^(p-1)*(z*star z) := by rw [hnorm, mul_one]
    _ = (z^(p-1)*z)*star z := by rw [mul_assoc]
    _ = z^p*star z := by rw [← pow_succ, zQY hp.pos]
    _ = 1 := by rw [zZaN hp hmod, hnorm]

theorem zZcC {p:ℕ} (hp:p.Prime) (hmod:p % 4 = 3)
    (z:Quad p) (hz:z.norm = 1):z^(p+1) = 1 := by
  rw [pow_succ, zZaz hp hmod, mul_comm]
  exact zZbP z hz

theorem zZak {p:ℕ} (hp:p.Prime) (hodd:Odd p)
    (z:Quad p) (hz:z.norm = 1):z^(p-1) = 1 ∨ z^(p+1) = 1 := by
  have hmod:p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rcases hmod with hmod | hmod
  · exact Or.inl (zZcD hp hmod z hz)
  · exact Or.inr (zZcC hp hmod z hz)

end zZl

namespace zZl

def reduce {N p:ℕ} (h:p ∣ N):Quad N →+* Quad p where
  toFun z := ⟨ZMod.castHom h (ZMod p) z.re, ZMod.castHom h (ZMod p) z.im⟩
  map_zero' := by ext <;> simp [-ZMod.castHom_apply]
  map_one' := by
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, -ZMod.castHom_apply]
  map_add' z w := by ext <;> simp [-ZMod.castHom_apply]
  map_mul' z w := by ext <;> simp [-ZMod.castHom_apply]

theorem zZea {N p:ℕ} (h:p ∣ N) (z:Quad N) :
    (reduce h z).norm = ZMod.castHom h (ZMod p) z.norm := by
  simp [reduce, QuadraticAlgebra.norm_def, -ZMod.castHom_apply]

theorem zZbi {p:ℕ} (hp:2 < p):(-1:Quad p) ≠ 1 := by
  let:Fact (2 < p) := ⟨hp⟩
  intro h
  apply ZMod.neg_one_ne_one (n := p)
  simpa [QuadraticAlgebra.re_one] using congrArg QuadraticAlgebra.re h

theorem zZbF {p k:ℕ} (hp:2 < p) (z:Quad p)
    (hz:z^(2^k) = -1):orderOf z = 2^(k+1) := by
  let:Fact (Nat.Prime 2) := ⟨zQaS⟩
  apply orderOf_eq_prime_pow
  · rw [hz]
    exact zZbi hp
  · rw [pow_succ, pow_mul, hz]
    simp

theorem zZab {N p k:ℕ}
    (hp:p.Prime) (hpodd:Odd p) (hd:p ∣ N)
    (z:Quad N) (hnorm:z.norm = 1) (hhalf:z^(2^k) = -1) :
    2^(k+1) ∣ p-1 ∨ 2^(k+1) ∣ p+1 := by
  have hp2:2 < p := by
    have := hp.two_le
    obtain ⟨t, ht⟩ := hpodd
    omega
  let w:Quad p := reduce hd z
  have hwnorm:w.norm = 1 := by
    change (reduce hd z).norm = 1
    rw [zZea, hnorm, map_one]
  have hwhalf:w^(2^k) = -1 := by
    change (reduce hd z)^(2^k) = -1
    rw [← map_pow, hhalf, map_neg, map_one]
  have hwOrder:orderOf w = 2^(k+1) := zZbF hp2 w hwhalf
  rcases zZak hp hpodd w hwnorm with h | h
  · exact Or.inl (hwOrder ▸ orderOf_dvd_of_pow_eq_one h)
  · exact Or.inr (hwOrder ▸ orderOf_dvd_of_pow_eq_one h)

theorem zZaq {N k:ℕ} (hN:1 < N) (hodd:Odd N)
    (hsize:N < (2^(k+1)-1)^2)
    (z:Quad N) (hnorm:z.norm = 1) (hhalf:z^(2^k) = -1) :
    N.Prime := by
  by_contra hprime
  let p := N.minFac
  have hp:p.Prime := zQaB (by omega:N ≠ 1)
  have hd:p ∣ N := zQaH N
  have hpodd:Odd p := hodd.of_dvd_nat hd
  have hpsq:p^2 ≤ N := zQam (by omega:0 < N) hprime
  have hdiv := zZab hp hpodd hd z hnorm hhalf
  have hle:2^(k+1) ≤ p+1 := by
    rcases hdiv with hdiv | hdiv
    · have hp1:0 < p-1 := by have := hp.two_le; omega
      have := zQu hp1 hdiv
      omega
    · exact zQu (by omega:0 < p+1) hdiv
  have hle' : 2^(k+1)-1 ≤ p := by omega
  have hsq:(2^(k+1)-1)^2 ≤ p^2 := zQs hle' 2
  exact (not_lt_of_ge (hsq.trans hpsq)) hsize

end zZl

namespace P156Cert

def sqIter:ℕ → ℕ → ℕ → ℕ
  | 0, x, n => x % n
  | k+1, x, n => sqIter k (x*x % n) n

def zZeo:ℕ → ℕ → ℕ → ℕ
  | 0, x, n => x % n
  | k+1, x, n => zZeo k ((2*x*x+n-1) % n) n

end P156Cert

namespace zZg

def zZbB:Nat → Nat → Nat → Nat
  | 0, x, n => x % n
  | k+1, x, n => zZbB k ((x*x+n-2) % n) n

def zZG (n p:Nat):Nat → Nat → Nat × Nat
  | 0, _ => (2 % n, p % n)
  | bits+1, e =>
    if e = 0 then (2 % n, p % n) else
      let ab := zZG n p bits (e/2)
      let middle := (ab.1*ab.2+n-p) % n
      if e % 2 = 0 then
        ((ab.1*ab.1+n-2) % n, middle)
      else
        (middle, (ab.2*ab.2+n-2) % n)

def zZx (n:Nat):Nat := (7*n+30)/17

end zZg

namespace zZg

open zZl

theorem zZbz {n:ℕ} (z w:Quad n) (hz:z.norm = 1) :
    QuadraticAlgebra.trace (z^2*w) =
      QuadraticAlgebra.trace z*QuadraticAlgebra.trace (z*w) -
        QuadraticAlgebra.trace w := by
  rw [QuadraticAlgebra.sq_eq_trace_smul_sub_norm, hz, map_one,
    sub_mul, one_mul, smul_mul_assoc, map_sub, map_smul]
  rfl

theorem zZcR {n:ℕ} (z:Quad n) (hz:z.norm = 1) :
    QuadraticAlgebra.trace (z^2) = (QuadraticAlgebra.trace z)^2-2 := by
  simpa [pow_two] using zZbz z 1 hz

theorem zZce {n:ℕ} (z:Quad n) (hz:z.norm = 1) (e:ℕ) :
    QuadraticAlgebra.trace (z^(2*e)) =
      (QuadraticAlgebra.trace (z^e))^2-2 := by
  rw [mul_comm, pow_mul]
  exact zZcR (z^e) (by rw [map_pow, hz, one_pow])

theorem zZdD {n:ℕ} (z:Quad n) (hz:z.norm = 1) (e:ℕ) :
    QuadraticAlgebra.trace (z^(2*e+1)) =
      QuadraticAlgebra.trace (z^e)*QuadraticAlgebra.trace (z^(e+1)) -
        QuadraticAlgebra.trace z := by
  rw [pow_succ, mul_comm 2 e, pow_mul]
  simpa only [pow_succ] using
    zZbz (z^e) z (by rw [map_pow, hz, one_pow])

theorem zZac (n x:ℕ) (hn:2 ≤ n) :
    (((x*x+n-2) % n:ℕ):ZMod n) = (x:ZMod n)^2-2 := by
  rw [ZMod.natCast_mod, zQL (by omega:2 ≤ x*x+n)]
  simp [pow_two]

theorem zZcw (n p x y:ℕ) (hp:p ≤ n) :
    (((x*y+n-p) % n:ℕ):ZMod n) =
      (x:ZMod n)*(y:ZMod n)-(p:ZMod n) := by
  rw [ZMod.natCast_mod, zQL (by omega:p ≤ x*y+n)]
  simp

theorem zZdu {n:ℕ} (hn:2 ≤ n) (p:ℕ) (hp:p ≤ n)
    (z:Quad n) (hz:z.norm = 1) (htrace:(p:ZMod n) = QuadraticAlgebra.trace z)
    (bits e:ℕ) (he:e < 2^bits) :
    ((zZG n p bits e).1:ZMod n) = QuadraticAlgebra.trace (z^e) ∧
    ((zZG n p bits e).2:ZMod n) = QuadraticAlgebra.trace (z^(e+1)) := by
  induction bits generalizing e with
  | zero =>
    have he0:e = 0 := by simpa using he
    subst e
    simpa [zZG] using And.intro (rfl:(2:ZMod n) = 2) htrace
  | succ bits ih =>
    by_cases he0:e = 0
    · subst e
      simpa [zZG] using And.intro (rfl:(2:ZMod n) = 2) htrace
    have hediv:e/2 < 2^bits := by
      rw [pow_succ] at he
      omega
    obtain ⟨ha, hb⟩ := ih (e/2) hediv
    have hmiddle :
        ((((zZG n p bits (e/2)).1*(zZG n p bits (e/2)).2+n-p) % n
          : ℕ):ZMod n) = QuadraticAlgebra.trace (z^(2*(e/2)+1)) := by
      rw [zZcw _ _ _ _ hp, ha, hb, htrace, zZdD z hz]
    rcases Nat.mod_two_eq_zero_or_one e with heven | hodd
    · have hexp:e = 2*(e/2) := by omega
      simp only [zZG, he0, ↓reduceIte, heven]
      constructor
      · rw [zZac _ _ hn, ha, ← zZce z hz, ← hexp]
      · simpa only [← hexp] using hmiddle
    · have hexp:e = 2*(e/2)+1 := by omega
      have hnext:e+1 = 2*(e/2+1) := by omega
      simp only [zZG, he0, ↓reduceIte, hodd, Nat.one_ne_zero]
      constructor
      · simpa only [← hexp] using hmiddle
      · rw [zZac _ _ hn, hb, ← zZce z hz, ← hnext]

theorem zZdv {n:ℕ} (hn:2 ≤ n) (z:Quad n) (hz:z.norm = 1)
    (k x:ℕ) (hx:(x:ZMod n) = QuadraticAlgebra.trace z) :
    (zZbB k x n:ZMod n) = QuadraticAlgebra.trace (z^(2^k)) := by
  induction k generalizing z x with
  | zero => simpa [zZbB] using hx
  | succ k ih =>
    rw [zZbB]
    have hnorm:(z^2).norm = 1 := by rw [map_pow, hz, one_pow]
    rw [ih (z^2) hnorm _ (by rw [zZac _ _ hn, hx, zZcR z hz])]
    rw [← pow_mul, pow_succ]
    congr 2
    omega

theorem zZX {n:ℕ} (z:Quad n)
    (hz:z.norm = 1) (ht:QuadraticAlgebra.trace z = 0):z^2 = -1 := by
  rw [QuadraticAlgebra.sq_eq_trace_smul_sub_norm, hz, ht, zero_smul, map_one, zero_sub]

end zZg

namespace zZg

open zZl

def zZaP (n:ℕ):ℕ := (11*n+1)/17

def zZbV (n:ℕ):Quad n :=
  ⟨15*(zZaP n:ZMod n), 8*(zZaP n:ZMod n)⟩

theorem zZcf {n:ℕ} (hmod:n % 17 = 3) :
    (17:ZMod n)*(zZaP n:ZMod n) = 1 := by
  have hd:17 ∣ 11*n+1 := by omega
  have h := congrArg (fun t:ℕ => (t:ZMod n)) (zQaL hd)
  simpa [zZaP, mul_comm] using h

theorem zZdi {n:ℕ} (hmod:n % 17 = 3):(zZbV n).norm = 1 := by
  have h := zZcf hmod
  simp only [zZbV, QuadraticAlgebra.norm_def]
  calc
    _ = ((17:ZMod n)*(zZaP n:ZMod n))^2 := by ring
    _ = 1 := by rw [h]; simp

theorem zZdI {n:ℕ} (hn:3 < n):zZx n < n := by
  apply (zQo (by decide:0 < 17)).2
  omega

theorem zZdh {n:ℕ} (hmod:n % 17 = 3) :
    (zZx n:ZMod n) = QuadraticAlgebra.trace (zZbV n) := by
  have hd:17 ∣ 7*n+30 := by omega
  have h := congrArg (fun t:ℕ => (t:ZMod n)) (zQaL hd)
  have ht:(17:ZMod n)*(zZx n:ZMod n) = 30 := by
    simpa [zZx, mul_comm] using h
  have hi := zZcf hmod
  have heq:(zZx n:ZMod n) = 30*(zZaP n:ZMod n) := by
    calc
      (zZx n:ZMod n) =
          ((17:ZMod n)*(zZaP n:ZMod n))*(zZx n:ZMod n) := by
        rw [hi, one_mul]
      _ = (zZaP n:ZMod n)*((17:ZMod n)*(zZx n:ZMod n)) := by ring
      _ = 30*(zZaP n:ZMod n) := by rw [ht]; ring
  rw [heq]
  simp only [zZbV, QuadraticAlgebra.trace_def, zero_mul, add_zero]
  ring

end zZg

namespace zZi

def zZcS (x n:ℕ):ℕ :=
  let a := x*x % n
  let b := a*a % n
  let c := b*b % n
  c*c % n

def zZdE:ℕ → ℕ → ℕ → ℕ
  | 0, x, n => x % n
  | f+1, x, n => zZdE f (zZcS x n) n

def zZcp (n:ℕ):ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | fuel+1, e =>
      if e = 0 then 1 % n else
        let a := zZcp n fuel (e/16)
        zZcS a n*17^(e % 16) % n

def zZdX (x n:ℕ):ℕ :=
  let a := (x*x+n-2) % n
  let b := (a*a+n-2) % n
  let c := (b*b+n-2) % n
  (c*c+n-2) % n

def zZdS:ℕ → ℕ → ℕ → ℕ
  | 0, x, n => x % n
  | f+1, x, n => zZdS f (zZdX x n) n

end zZi

namespace zZi

def zZq (n:ℕ) (f:ℕ → Bool):Bool :=
  match n with
  | 0 => f 0
  | n+1 => f (n+1)

theorem zZae (n:ℕ) (f:ℕ → Bool):zZq n f = f n := by
  cases n <;> rfl

end zZi

namespace zZi

def crtIter:Nat → Nat → Nat → Nat → Nat
  | 0, x, T, _ => x % T
  | k+1, x, T, C => crtIter k ((x*x+T-C) % T) T C

def zZcc (x T C:Nat):Nat :=
  let x1 := (x*x+T-C) % T
  let x2 := (x1*x1+T-C) % T
  let x3 := (x2*x2+T-C) % T
  (x3*x3+T-C) % T

def zZR:Nat → Nat → Nat → Nat → Nat
  | 0, x, T, _ => x % T
  | f+1, x, T, C => zZR f (zZcc x T C) T C

def crtFast (k x T C:Nat):Nat :=
  crtIter (k % 4) (zZR (k/4) x T C) T C

theorem zZaH (x T p:ℕ) (hp:p ∣ T) :
    ((x % T:ℕ):ZMod p) = (x:ZMod p) := by
  let f:ZMod T →+* ZMod p := ZMod.castHom hp (ZMod p)
  have h := congrArg f (ZMod.natCast_mod x T)
  simpa only [map_natCast] using h

theorem zZcH (x T C p:ℕ) (hC:C ≤ T) (hp:p ∣ T) :
    (((x*x+T-C) % T:ℕ):ZMod p) = (x:ZMod p)^2-(C:ZMod p) := by
  rw [zZaH _ _ _ hp, zQL (by omega:C ≤ x*x+T)]
  have hT:(T:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff T p).2 hp
  simp only [zQba, zQaq, hT, add_zero, pow_two]

theorem zZbX (x T C p:ℕ) (hC:C ≤ T)
    (hpT:p ∣ T) (hpC:p ∣ C) :
    (((x*x+T-C) % T:ℕ):ZMod p) = (x:ZMod p)^2 := by
  rw [zZcH _ _ _ _ hC hpT,
    (ZMod.natCast_eq_zero_iff C p).2 hpC, sub_zero]

theorem zZcb (x T C q:ℕ) (hC:C ≤ T)
    (hqT:q ∣ T) (hCq:C % q = 2) :
    (((x*x+T-C) % T:ℕ):ZMod q) = (x:ZMod q)^2-2 := by
  have hc:(C:ZMod q) = 2 := by
    simpa using congrArg (fun a:ℕ => (a:ZMod q)) hCq
  rw [zZcH _ _ _ _ hC hqT, hc]

theorem zZaI {p T C:ℕ} (hC:C ≤ T)
    (hpT:p ∣ T) (hpC:p ∣ C) (k x:ℕ) :
    (crtIter k x T C:ZMod p) = (x:ZMod p)^(2^k) := by
  induction k generalizing x with
  | zero =>
    rw [crtIter, zZaH _ _ _ hpT]
    simp
  | succ k ih =>
    rw [crtIter, ih, zZbX _ _ _ _ hC hpT hpC, ← pow_mul, pow_succ]
    congr 1
    omega

theorem zZbw {q T C:ℕ} (hq:2 ≤ q) (hC:C ≤ T)
    (hqT:q ∣ T) (hCq:C % q = 2) (k x tau:ℕ)
    (hx:(x:ZMod q) = (tau:ZMod q)) :
    (crtIter k x T C:ZMod q) = (zZg.zZbB k tau q:ZMod q) := by
  induction k generalizing x tau with
  | zero =>
    rw [crtIter, zZg.zZbB, zZaH _ _ _ hqT, ZMod.natCast_mod]
    exact hx
  | succ k ih =>
    rw [crtIter, zZg.zZbB]
    apply ih
    rw [zZcb _ _ _ _ hC hqT hCq,
      zZg.zZac q tau hq, hx]

open zZl in
theorem zZaT {q T C:ℕ} (hq:2 ≤ q) (hC:C ≤ T)
    (hqT:q ∣ T) (hCq:C % q = 2)
    (z:Quad q) (hz:z.norm = 1) (k x:ℕ)
    (hx:(x:ZMod q) = QuadraticAlgebra.trace z) :
    (crtIter k x T C:ZMod q) = QuadraticAlgebra.trace (z^(2^k)) := by
  rw [zZbw hq hC hqT hCq k x x rfl]
  exact zZg.zZdv hq z hz k x hx

theorem zZcW (x T C:ℕ):zZcc x T C = crtIter 4 x T C := by
  simp only [zZcc, crtIter, Nat.mod_mod]

theorem zZbx {p T C:ℕ} (hC:C ≤ T)
    (hpT:p ∣ T) (hpC:p ∣ C) (f x:ℕ) :
    (zZR f x T C:ZMod p) = (x:ZMod p)^(2^(4*f)) := by
  induction f generalizing x with
  | zero =>
    rw [zZR, zZaH _ _ _ hpT]
    simp
  | succ f ih =>
    rw [zZR, ih, zZcW,
      zZaI hC hpT hpC, ← pow_mul, ← pow_add]
    congr 2
    omega

theorem zZaJ {p T C:ℕ} (hC:C ≤ T)
    (hpT:p ∣ T) (hpC:p ∣ C) (k x:ℕ) :
    (crtFast k x T C:ZMod p) = (x:ZMod p)^(2^k) := by
  rw [crtFast, zZaI hC hpT hpC,
    zZbx hC hpT hpC, ← pow_mul, ← pow_add]
  congr 2
  omega

open zZl in
theorem zZbK {q T C:ℕ} (hq:2 ≤ q) (hC:C ≤ T)
    (hqT:q ∣ T) (hCq:C % q = 2)
    (z:Quad q) (hz:z.norm = 1) (f x:ℕ)
    (hx:(x:ZMod q) = QuadraticAlgebra.trace z) :
    (zZR f x T C:ZMod q) =
      QuadraticAlgebra.trace (z^(2^(4*f))) := by
  induction f generalizing z x with
  | zero =>
    rw [zZR, zZaH _ _ _ hqT]
    simpa using hx
  | succ f ih =>
    rw [zZR]
    have hb:(zZcc x T C:ZMod q) = QuadraticAlgebra.trace (z^16) := by
      rw [zZcW]
      exact zZaT hq hC hqT hCq z hz 4 x hx
    rw [ih (z^16) (by rw [map_pow, hz, one_pow]) _ hb, ← pow_mul]
    rw [show (16:ℕ) = 2^4 by decide, ← pow_add]
    congr 3
    omega

open zZl in
theorem zZco {q T C:ℕ} (hq:2 ≤ q) (hC:C ≤ T)
    (hqT:q ∣ T) (hCq:C % q = 2)
    (z:Quad q) (hz:z.norm = 1) (k x:ℕ)
    (hx:(x:ZMod q) = QuadraticAlgebra.trace z) :
    (crtFast k x T C:ZMod q) = QuadraticAlgebra.trace (z^(2^k)) := by
  rw [crtFast]
  have hb := zZbK hq hC hqT hCq z hz (k/4) x hx
  rw [zZaT hq hC hqT hCq (z^(2^(4*(k/4))))
    (by rw [map_pow, hz, one_pow]) (k%4) _ hb, ← pow_mul, ← pow_add]
  congr 3
  omega

theorem zZbO (p T C k x:ℕ) (hC:C ≤ T)
    (hpT:p ∣ T) (hpC:p ∣ C)
    (hp:1 < p) (hodd:Odd p) (hsize:p < (2^(k+1))^2)
    (hcheck:crtFast k x T C % p = p-1):p.Prime := by
  apply P156.zZM p k (x:ZMod p) hp hodd hsize
  rw [← zZaJ hC hpT hpC]
  have h := congrArg (fun t:ℕ => (t:ZMod p)) hcheck
  simpa only [ZMod.natCast_mod, zQL (by omega:1 ≤ p),
    zQaA, ZMod.natCast_self, zero_sub] using h

theorem zZay (p T C k x:ℕ) (hC:C ≤ T)
    (hpT:p ∣ T) (hpC:p ∣ C)
    (hp:1 < p) (hodd:Odd p) (hsize:p < (2^(k+2))^2)
    (hcheck:(crtFast k x T C*crtFast k x T C) % p = p-1):p.Prime := by
  apply P156.zZM p (k+1) (x:ZMod p) hp hodd hsize
  rw [pow_succ, pow_mul, ← zZaJ hC hpT hpC]
  have h := congrArg (fun t:ℕ => (t:ZMod p)) hcheck
  simpa only [ZMod.natCast_mod, zQL (by omega:1 ≤ p), zQaA,
    ZMod.natCast_self, zero_sub, zQaq, pow_two] using h

open zZl in
theorem zZbu {n T C bits k u x:ℕ}
    (hn:3 < n) (hodd:Odd n) (hmod:n % 17 = 3) (hu:u < 2^bits)
    (hsize:n < (2^(k+2)-1)^2)
    (hC:C ≤ T) (hnT:n ∣ T) (hCn:C % n = 2)
    (hseed:x % n = (zZg.zZG n (zZg.zZx n) bits u).1)
    (hcheck:crtFast k x T C % n = 0):n.Prime := by
  let z := zZg.zZbV n
  have hz:z.norm = 1 := zZg.zZdi hmod
  have htr := (zZg.zZdu (by omega:2 ≤ n)
    (zZg.zZx n) (Nat.le_of_lt (zZg.zZdI hn))
    z hz (zZg.zZdh hmod) bits u hu).1
  have hseed_cast:(x:ZMod n) =
      ((zZg.zZG n (zZg.zZx n) bits u).1:ZMod n) := by
    simpa only [ZMod.natCast_mod] using
      congrArg (fun t:ℕ => (t:ZMod n)) hseed
  have hx:(x:ZMod n) = QuadraticAlgebra.trace (z^u) := hseed_cast.trans htr
  have hzpow:(z^u).norm = 1 := by rw [map_pow, hz, one_pow]
  have hc:(crtFast k x T C:ZMod n) = 0 := by
    simpa only [ZMod.natCast_mod, Nat.cast_zero] using
      congrArg (fun t:ℕ => (t:ZMod n)) hcheck
  have ht:QuadraticAlgebra.trace ((z^u)^(2^k)) = 0 := by
    rw [← zZco (by omega:2 ≤ n) hC hnT hCn (z^u) hzpow k x hx]
    exact hc
  have hnorm:((z^u)^(2^k)).norm = 1 := by rw [map_pow, hzpow, one_pow]
  have hhalf := zZg.zZX _ hnorm ht
  apply zZl.zZaq (by omega:1 < n) hodd
    hsize (z^u) hzpow
  rw [pow_succ, pow_mul]
  exact hhalf

end zZi

namespace zZi

def zZcq:Nat → Nat → Nat → Nat → Nat
  | 0, x, T, _ => x % T
  | k+1, x, T, D => zZcq k ((x*x+D) % T) T D

def zZcd (x T D:Nat):Nat :=
  let x1 := (x*x+D) % T
  let x2 := (x1*x1+D) % T
  let x3 := (x2*x2+D) % T
  (x3*x3+D) % T

def zZaQ:Nat → Nat → Nat → Nat → Nat
  | 0, x, T, _ => x % T
  | f+1, x, T, D => zZaQ f (zZcd x T D) T D

def zZdn (k x T D:Nat):Nat :=
  zZcq (k % 4) (zZaQ (k/4) x T D) T D

theorem zZdJ {T C:ℕ} (hC:C ≤ T) (k x:ℕ) :
    zZcq k x T (T-C) = crtIter k x T C := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [zZcq, crtIter, ih, Nat.add_sub_assoc hC]

theorem zZdo {T C:ℕ} (hC:C ≤ T) (x:ℕ) :
    zZcd x T (T-C) = zZcc x T C := by
  simp only [zZcd, zZcc, Nat.add_sub_assoc hC]

theorem zZcP {T C:ℕ} (hC:C ≤ T) (f x:ℕ) :
    zZaQ f x T (T-C) = zZR f x T C := by
  induction f generalizing x with
  | zero => rfl
  | succ f ih =>
    simp only [zZaQ, zZR, ih, zZdo hC]

theorem zZdK {T C:ℕ} (hC:C ≤ T) (k x:ℕ) :
    zZdn k x T (T-C) = crtFast k x T C := by
  simp only [zZdn, crtFast, zZdJ hC, zZcP hC]

end zZi

namespace zZi

def zZcU (k s:Nat):Bool :=
  let m := s*2^k
  let p := 6*m+1
  let q := 12*m-1
  let r := 12*m+1
  let u := 3*s
  let A := p*r
  let T := A*q
  let C := 8*m*A
  let tau := (zZg.zZG q (zZg.zZx q) 64 u).1
  let alpha := zZcp A 16 u
  zZq (alpha+A*((tau+q-alpha%q)*(4*m)%q)) fun x0 =>
    decide (C ≤ T) && (C%q == 2) && (x0%q == tau) &&
      zZq (crtFast k x0 T C) fun x =>
        (x%p == p-1) && ((x*x)%r == r-1) && (x%q == 0)

def zZaf (k s:Nat):Bool :=
  let m := s*2^k
  let p := 6*m+1
  let q := 12*m-1
  let r := 12*m+1
  let u := 3*s
  let A := p*r
  let T := A*q
  let C := 8*m*A
  let tau := (zZg.zZG q (zZg.zZx q) 64 u).1
  let alpha := zZcp A 16 u
  zZq T fun T => zZq C fun C =>
    zZq (T-C) fun D =>
      zZq (alpha+A*((tau+q-alpha%q)*(4*m)%q)) fun x0 =>
        decide (C ≤ T) && (C%q == 2) && (x0%q == tau) &&
          zZq (zZdn k x0 T D) fun x =>
            (x%p == p-1) && ((x*x)%r == r-1) && (x%q == 0)

theorem zZcm (k s:ℕ)
    (hm:5 ≤ s*2^k) (hu:3*s < 2^64)
    (hmod:(12*(s*2^k)-1) % 17 = 3)
    (hp:6*(s*2^k)+1 < (2^(k+1))^2)
    (hr:12*(s*2^k)+1 < (2^(k+2))^2)
    (hq:12*(s*2^k)-1 < (2^(k+2)-1)^2)
    (hcheck:zZcU k s = true) :
    (6*(s*2^k)+1).Prime ∧
      (12*(s*2^k)-1).Prime ∧
      (12*(s*2^k)+1).Prime := by
  let m := s*2^k
  let p := 6*m+1
  let q := 12*m-1
  let r := 12*m+1
  let u := 3*s
  let A := p*r
  let T := A*q
  let C := 8*m*A
  let tau := (zZg.zZG q (zZg.zZx q) 64 u).1
  let alpha := zZcp A 16 u
  let x0 := alpha+A*((tau+q-alpha%q)*(4*m)%q)
  change zZq x0 (fun x0 =>
    decide (C ≤ T) && (C%q == 2) && (x0%q == tau) &&
      zZq (crtFast k x0 T C) (fun x =>
        (x%p == p-1) && ((x*x)%r == r-1) && (x%q == 0))) = true at hcheck
  simp only [zZae, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  obtain ⟨⟨⟨hC, hCq⟩, hseed⟩, ⟨⟨hcp, hcr⟩, hcq⟩⟩ := hcheck
  have hm' : 5 ≤ m := hm
  have hpodd:Odd p := ⟨3*m, by dsimp [p]; omega⟩
  have hrodd:Odd r := ⟨6*m, by dsimp [r]; omega⟩
  have hqodd:Odd q := ⟨6*m-1, by dsimp [q]; omega⟩
  have hpT:p ∣ T := ⟨r*q, by dsimp [T, A]; ring⟩
  have hpC:p ∣ C := ⟨8*m*r, by dsimp [C, A]; ring⟩
  have hrT:r ∣ T := ⟨p*q, by dsimp [T, A]; ring⟩
  have hrC:r ∣ C := ⟨8*m*p, by dsimp [C, A]; ring⟩
  have hqT:q ∣ T := ⟨A, by dsimp [T]; ring⟩
  exact ⟨zZbO p T C k x0 hC hpT hpC
      (by dsimp [p]; omega) hpodd hp hcp,
    zZbu (n := q) (T := T) (C := C) (bits := 64)
      (k := k) (u := u) (x := x0)
      (by dsimp [q]; omega) hqodd hmod hu hq hC hqT hCq hseed hcq,
    zZay r T C k x0 hC hrT hrC
      (by dsimp [r]; omega) hrodd hr hcr⟩

theorem zZbG (k s:ℕ)
    (hm:5 ≤ s*2^k) (hu:3*s < 2^64)
    (hmod:(12*(s*2^k)-1) % 17 = 3)
    (hp:6*(s*2^k)+1 < (2^(k+1))^2)
    (hr:12*(s*2^k)+1 < (2^(k+2))^2)
    (hq:12*(s*2^k)-1 < (2^(k+2)-1)^2)
    (hcheck:zZaf k s = true) :
    (6*(s*2^k)+1).Prime ∧
      (12*(s*2^k)-1).Prime ∧
      (12*(s*2^k)+1).Prime := by
  apply zZcm k s hm hu hmod hp hr hq
  have hC:8*(s*2^k)*((6*(s*2^k)+1)*(12*(s*2^k)+1)) ≤
      ((6*(s*2^k)+1)*(12*(s*2^k)+1))*(12*(s*2^k)-1) := by
    have h := hcheck
    simp only [zZaf, zZae, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact h.1.1.1
  simpa only [zZaf, zZcU, zZae, zZdK hC] using hcheck

end zZi

namespace zZi

def zZde (k s:ℕ):ℕ :=
  let m := s*2^k
  96*m^2-2*m

def zZbk (k s:ℕ):ℕ :=
  let m := s*2^k
  108*m^2+3*m-2

def zZdd (k s:ℕ):Bool :=
  let m := s*2^k
  decide (5 ≤ m ∧ 3*s < 2^64 ∧
    (12*m-1) % 17 = 3 ∧
    6*m+1 < (2^(k+1))^2 ∧
    12*m+1 < (2^(k+2))^2 ∧
    12*m-1 < (2^(k+2)-1)^2) && zZaf k s

def zZbR (n:ℕ):Prop :=
  ∃ p:ℕ, p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom

theorem zZcN (k s n:ℕ) (h:zZdd k s = true)
    (hlo:zZde k s ≤ n) (hhi:n ≤ zZbk k s):zZbR n := by
  simp only [zZdd, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hm, hu, hmod, hp, hr, hq⟩, hc⟩ := h
  obtain ⟨hpp, hqp, hrp⟩ := zZbG k s hm hu hmod hp hr hq hc
  exact P156.zZB (s*2^k) n hm hpp hqp hrp hlo hhi

def zZbm (packed:ℕ):ℕ := packed &&& 1073741823

def zZdQ (packed:ℕ):ℕ := packed >>> 30

def zZy {σ:Type} (next:σ → σ) (params:σ → ℕ → ℕ × ℕ) :
    σ → ℕ → ℕ → ℕ → Bool
  | _, 0, _, _ => true
  | state, count+1, packed, lo =>
      let a := params state (zZbm packed)
      zZdd a.1 a.2 && decide (zZde a.1 a.2 ≤ lo) &&
        decide (lo ≤ zZbk a.1 a.2) &&
        zZy next params (next state) count (zZdQ packed)
          (zZbk a.1 a.2+1)

def zZbs {σ:Type} (next:σ → σ) (params:σ → ℕ → ℕ × ℕ) :
    σ → ℕ → ℕ → ℕ → ℕ
  | _, 0, _, lo => lo
  | state, count+1, packed, _ =>
      let a := params state (zZbm packed)
      zZbs next params (next state) count (zZdQ packed)
        (zZbk a.1 a.2+1)

theorem zZbU {σ:Type}
    (next:σ → σ) (params:σ → ℕ → ℕ × ℕ)
    (state:σ) (count packed lo:ℕ)
    (h:zZy next params state count packed lo = true) :
    ∀ n:ℕ, lo ≤ n → n < zZbs next params state count packed lo →
      zZbR n := by
  induction count generalizing state packed lo with
  | zero =>
    intro n hlo hhi
    simp only [zZbs] at hhi
    omega
  | succ count ih =>
    simp only [zZy, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hv, hl⟩, hu⟩, ht⟩ := h
    intro n hlo hhi
    by_cases hn:n ≤ zZbk (params state (zZbm packed)).1
        (params state (zZbm packed)).2
    · exact zZcN _ _ n hv (hl.trans hlo) hn
    · apply ih (next state) (zZdQ packed)
        (zZbk (params state (zZbm packed)).1
          (params state (zZbm packed)).2+1) ht n (by omega)
      exact hhi

def zZV {σ:Type} (params:σ → ℕ → ℕ × ℕ)
    (state:σ) (packed:ℕ):ℕ :=
  let a := params state (zZbm packed)
  zZde a.1 a.2

structure zZZ (σ:Type) (next:σ → σ) (params:σ → ℕ → ℕ × ℕ) where
  state:σ
  count:ℕ
  packed:ℕ
  checked:zZy next params state count packed
    (zZV params state packed) = true

def zZdH {σ:Type} {next:σ → σ} {params:σ → ℕ → ℕ × ℕ}
    (state:σ) (count packed:ℕ)
    (checked:zZy next params state count packed
      (zZV params state packed) = true):zZZ σ next params :=
  ⟨state, count, packed, checked⟩

def zZZ.lower {σ:Type} {next:σ → σ} {params:σ → ℕ → ℕ × ℕ}
    (b:zZZ σ next params):ℕ := zZV params b.state b.packed

def zZZ.finish {σ:Type} {next:σ → σ} {params:σ → ℕ → ℕ × ℕ}
    (b:zZZ σ next params):ℕ :=
  zZbs next params b.state b.count b.packed b.lower

theorem zZZ.covers {σ:Type} {next:σ → σ}
    {params:σ → ℕ → ℕ × ℕ} (b:zZZ σ next params)
    (n:ℕ) (hlo:b.lower ≤ n) (hhi:n < b.finish):zZbR n :=
  zZbU next params b.state b.count b.packed b.lower b.checked n hlo hhi

def zZat {σ:Type} {next:σ → σ} {params:σ → ℕ → ℕ × ℕ} :
    List (zZZ σ next params) → ℕ → Bool
  | [], _ => true
  | b :: bs, lo => decide (b.lower ≤ lo) && zZat bs b.finish

def zZbr {σ:Type} {next:σ → σ} {params:σ → ℕ → ℕ × ℕ} :
    List (zZZ σ next params) → ℕ → ℕ
  | [], lo => lo
  | b :: bs, _ => zZbr bs b.finish

theorem zZbT {σ:Type} {next:σ → σ}
    {params:σ → ℕ → ℕ × ℕ} (bs:List (zZZ σ next params))
    (lo:ℕ) (h:zZat bs lo = true) :
    ∀ n:ℕ, lo ≤ n → n < zZbr bs lo → zZbR n := by
  induction bs generalizing lo with
  | nil =>
    intro n hlo hhi
    simp only [zZbr] at hhi
    omega
  | cons b bs ih =>
    simp only [zZat, Bool.and_eq_true, decide_eq_true_eq] at h
    intro n hlo hhi
    by_cases hn:n < b.finish
    · exact b.covers n (h.1.trans hlo) hn
    · exact ih b.finish h.2 n (by omega) hhi

end zZi

namespace zZi

def zZo {σ:Type}
    (next:σ → σ) (params:σ → ℕ → ℕ × ℕ) :
    σ → ℕ → ℕ → ℕ → Bool
  | _, 0, _, _ => true
  | state, count+1, packed, lo =>
      let a := params state (zZbm packed)
      zZq a.1 fun k => zZq a.2 fun s =>
        zZdd k s && decide (zZde k s ≤ lo) &&
          decide (lo ≤ zZbk k s) &&
          zZo next params (next state) count (zZdQ packed)
            (zZbk k s+1)

theorem zZao {σ:Type}
    (next:σ → σ) (params:σ → ℕ → ℕ × ℕ)
    (state:σ) (count packed lo:ℕ) :
    zZo next params state count packed lo =
      zZy next params state count packed lo := by
  induction count generalizing state packed lo with
  | zero => rfl
  | succ count ih =>
      simp only [zZo, zZae, zZy, ih]

def zZa {σ:Type}
    {next:σ → σ} {params:σ → ℕ → ℕ × ℕ}
    (state:σ) (count packed:ℕ)
    (checked:zZo next params state count packed
      (zZV params state packed) = true):zZZ σ next params :=
  zZdH state count packed
    (by simpa only [zZao] using checked)

end zZi

namespace zZi

abbrev zZdr := ℕ × ℕ

private def zZbS (packed width index:ℕ):ℕ :=
  (packed >>> (width*index)) &&& ((1 <<< width)-1)

def zZaS (state:zZdr) (d:ℕ):ℕ × ℕ :=
  let a := if state.1 = 0 then
    let b := 65+state.2/12
    let k := max (b-56) ((b+2)/2)
    let c := zZbS 0xf1a1bf208fb5d13f965febfc885a827aab703428a29837f47d66a1e71f00000 21 (state.2 % 12)
    (k, c*2^(b-21-k))
  else state
  let c := zZbS 0xe9feb2ec77 5 (a.1 % 8)
  (a.1, a.2+((c+34-a.2 % 34) % 34)+34*d)

def zZcO (state:zZdr):zZdr :=
  if state.1 = 0 then
    if state.2 = 575 then (57, 2^55) else (0, state.2+1)
  else
    let v := 21213*state.2/20000
    if v < 2^56 then (state.1, v) else (state.1+1, v/2)

end zZi

namespace zZi


def zZb:ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, data =>
    let u := data >>> 20
    let q := Nat.log2 ((u ^^^ (u+1))+1)-1
    let v := (data &&& 1048575)+(q <<< 20)
    v+(zZb n (data >>> (21+q)) <<< 30)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
def zZbl:List (zZZ zZdr zZcO zZaS) :=
  [zZa (0, 0) 32 (zZb 32 0x180a003820055320097c00e4a00aac00062a0087a0047200123800ad00174100a2100933c0036001d5c0005b805740002920212e0046a0005040110000b9800a7a809b2005b6000fe1000c00055f001856003da) (by decide +kernel),
   zZa (0, 32) 32 (zZb 32 0xb080019d80293002414002f28034500088800f570029d80152c02b7603b870084e003a7c040da0175a0004600c0200005600d6f009a080d1800344200e09012d5809144036d40108800d56803340003d80103a) (by decide +kernel),
   zZa (0, 64) 32 (zZb 32 0x264c8124cc0186c06d9d0052500b79c0318e01d410015e802fbc0351a012a000114006854001720135b000fe0052e401b8200675003c280474c04c4603c8c0102a00e4bc0dc600040e00a4300f668066f400416) (by decide +kernel),
   zZa (0, 96) 32 (zZb 32 0xc8400fb2003c54032470000a80540c060a4009a7007cc001eac0098c016c3014478012a001fae037930019382277009bb204cf10028a80028c0281c011b5007f2801008011b0000650063680472c043ea00a47) (by decide +kernel),
   zZa (0, 128) 32 (zZb 32 0x120805ea80251a0093e006b8809124009f60525d00bae00080803dc8019810142700bd9c03cda01f4801bf601d5f802b66007f9000638004180586c059ef018a200790c0388c00fa9005be00abf40430c002cd) (by decide +kernel),
   zZa (0, 160) 32 (zZb 32 0x5f90008a801b9c00bc2008de802e6800d320540c02c1a004dfc025f8025e0016b8005b1c00fd80367b00725004d100413004c5b01411800ad4003c202eaf00c2d0031ac0853002c51007b00059400304e00202) (by decide +kernel),
   zZa (0, 192) 32 (zZb 32 0x10918041980259e0163e015d98095cc0aa60003a7004018104a801afc02d590080480bed0010ce0366502b6c00130c009c20080c0188f8267d40059e011b001d6c801b80001420052300c27003a8c02b6601b0c) (by decide +kernel),
   zZa (0, 224) 32 (zZb 32 0x3ce007c0c05ee404745012820074380c5160048800191000a0c04b9c02b8000bb30040140207805c260391e80b4e0007d6014bf00bdd000d3405dc200573007c68084cc007c600084003c20058d00115007a2f) (by decide +kernel),
   zZa (0, 256) 32 (zZb 32 0x11b002a4640432c0204003426806984092be0262e0002d816ab413826104fd0216203248c0de5a09a5b01763009b5405b9205ab70200380fbec004b807248000b780b3340405c026a9004a080aa1801eb00287f) (by decide +kernel),
   zZa (0, 288) 32 (zZb 32 0x12b000695c1fdf000a41007b80041281685a01c2b01cbc009fac0eb040d46900c4f004b4806e500684e01868817bf40ddf2044720313600825c011920b912006c300123801f38027fc01cd30032f8069aa03f14) (by decide +kernel),
   zZa (0, 320) 32 (zZb 32 0x16b802346c0151607c3502fd7009cf80a2f8014050137c801ff00168a05509002d0804634011c80496c03303003860034a400620005fe80bfb40df1601050044d1005eec0bef2003ec01f68809394073c201cb7) (by decide +kernel),
   zZa (0, 352) 32 (zZb 32 0x225280678c15c0a030be006db8224e810a980824e02d16801cb0049f60a3f0004408068680d6840062400b7400118c03f3202bb700f6b01a6b40cba207d8c01d788076ac065c804d2201ea30184a0027ca0049b) (by decide +kernel),
   zZa (0, 384) 32 (zZb 32 0x2d6d01680c10e1c0099b0225c00095410dde082f100a4181816807632008c301ef000b89404d2801301003a1007ef001d0c04be108784801d580175400fff00344000fc814f06043fd00c70805550001cc0097d) (by decide +kernel),
   zZa (0, 416) 32 (zZb 32 0x3c2e004c00046ac02ebe0147a0217e80293a024ec037de02346000dd60092d018cf0248c806f6006ca202945020ff409d000158203a5b81f9dc182060371700c11000da803864088b0001b701a02c0ebd6016ec) (by decide +kernel),
   zZa (0, 448) 32 (zZb 32 0xacc8068f40d2380c4b9016fa0058600e0420047d006ac017450020200bccd03f74001868009240820b004d7829b0c12f720065700a6400d690051c00828803800001244071f804c6b000610097900cae002793) (by decide +kernel),
   zZa (0, 480) 32 (zZb 32 0x2c0816f000b9e000a2802e728158ac1185c0005101dc5007000065fa014ca038b980a1480583c0006b007d602718001e74007230167a030a180042206d3e02f4d80004004c7a014ee02b60002c9c04d4003924) (by decide +kernel),
   zZa (0, 512) 32 (zZb 32 0x613b00ecec04400050570030900d92c038d600f5f00e830073a802fae02fb100bf701b3c81637002d4c0070e81ad1c02b7000e52011ca84473806eb000f3002c18833798099360153800c6000bb58008f8135c5) (by decide +kernel),
   zZa (0, 544) 32 (zZb 32 0x181e0024280bbd80795200a96806a2c01358015570000c8267cc080100e7b9012ad01c7bc00210016d70001a8015ec0003008ec8025f58006140819e04a240136c8135382c5de0128f01a1a810de4145a801301) (by decide +kernel),
   zZa (57, 36028797018963968) 32 (zZb 32 0xdc1842e0004d3e12c6d002c3849df8033f6027ba076248039440656604c700081e00e3741514004a6b0060f836d0801b8a0d4ce0486a81989c08b940784c03cc0006d4c130a60073604dde80ea700ad7a0178f) (by decide +kernel),
   zZa (59, 59278451705918794) 32 (zZb 32 0x1c330d01d40c496043d900db8812b640623c000a100dd101cdf81f02c0de7f003bc81775c0bd341803d028810393a40c22e0a820001cd809c0c019cc0d43600eb50286bc0f61a10a5e053fd80812c06eee00cfc) (by decide +kernel),
   zZa (62, 48765642033528993) 32 (zZb 32 0x7c833e841d0220857000e8482bf08023820aa9700c65829c600221e1093c01da0810e8c0cc1407ea200238025fd0177ca0e13400d140086e40af7c07d320424a05c0b01044003eca01d38806e2011fb204765) (by decide +kernel),
   zZa (65, 40117239477508894) 32 (zZb 32 0x3b39015c8019a1e0b3550027c825fbc079ee04ae307317004c5c02dd4024cb056928249c002da00542a06851010d5c075440d5d40075380a61400ee402cde02c84804ea4024b60194f0544f84fcf810a7e28fd3) (by decide +kernel),
   zZa (67, 66005196945392583) 32 (zZb 32 0x1b0b81baec04d321a2c80273e809bd40a1b20dabc031be00ab241b37c050730079e81179825a4609eff014f60230cc0968c00b7b009cf818f300b1b205e5d0d9f08036e4192680310e008f402d3340555a0062d) (by decide +kernel),
   zZa (70, 54299424393876487) 32 (zZb 32 0xd7081d4f82a04e0108e0072384150c06918203cc0f1a4818148217d200b9f0e04981164c07f2a0932f067f50040740bd7c19f2002c890293380217e0ad7d022a101ca40331040927f04644012ac41347e18ec9) (by decide +kernel),
   zZa (73, 44669626422683079) 32 (zZb 32 0x676e8097700c3da0c43a037950352a010c3c0a5e000d3d00d5583b450046fc02f43866c600109c01e2d00da304b0dc07cfa003120bb4181d45402b381e4520511881125c078a207ade021eb80b80c0b9040653e) (by decide +kernel),
   zZa (76, 36747636775447862) 32 (zZb 32 0x78c1009aac168341d15c013d080a378057dc00e3900fde806c38034d61664b031f183155812fe6080df11155844b18183d20876102e95015698180b6067a210bc40121900ae12071470c9008294d411d1024318) (by decide +kernel),
   zZa (78, 60461164183568160) 32 (zZb 32 0x1c0e03c81c016a80118e012858097280c8a4052ce011d482278002c560957e011d505e14002f50068400ef8a82d6900fbe80c7d309f2a00aa284074601e630ea2b8104880c24607f5d06d3a8110281139c023da) (by decide +kernel),
   zZa (81, 49738604917238700) 32 (zZb 32 0xf870005ab401b62149d01051301dd700cb9e023980392a0052fc201800120f01a74013fb4096f61093303fe18252d40d42a1e4cf00a3183d43c0196a0427500dca04a6f838ff805711066098157d0070140c71a) (by decide +kernel),
   zZa (84, 40917651066095650) 32 (zZb 32 0x79f81f87c00a0c010a70d7b001dad002e860a20a06cff02ded803ee80eabd044ff01c17000752048ea0703d000af0177541926901dee01779c343500701e0344000b36c144181adef0910101086800f1026401) (by decide +kernel),
   zZa (86, 67322120174162166) 32 (zZb 32 0x1acb00b6d403290039760927a017f3406a62013de07d988127ac011d20c19b04db30172ac4c22a257b309f0d032874061e0233580af6780134c03e5a1927f0882c81dfb00d7d000dc20523682f84404e4e0b8d2) (by decide +kernel),
   zZa (89, 55382796258553650) 32 (zZb 32 0x2861092c5c21bae0a8a70521d8839682a2cc092f6062f2012c5008d8c04ea80c5970286a41b7160171c0786a01884019464073f600e1605c0541660c02ab50a4f30054f809598089880022b81a6bc1a3ce07860) (by decide +kernel),
   zZa (92, 45560866376184904) 32 (zZb 32 0x69418cece0091342dddc0d26a00aac40a0a80022104ba58815a801f720f2a0115870044500a3d0002e20d40c87b5f448f9c180b20491e823d1c0da2206b3518c618016b81aa260d9900b11180fce8309ee01dd1) (by decide +kernel),
   zZa (95, 37480818687048117) 32 (zZb 32 0x16d730109f81db08624990780904a060189f00d64b042fb052eb85250007cf50a3a20163a006a0207b4f0955f02397838bd003dd707765817ea4585bc02f291372c01d3a006d02048b208acd81573817ae22205d) (by decide +kernel),
   zZa (97, 61667473917295117) 32 (zZb 32 0x1b4cc82a8d4667680b9b10242f03cbb40286600a27000f11429601a832256bc05088028d08448620fb4b0adf8081b5877b981db36064380325b05d30a1697f08859032fc41e958027a4018b582395805b0c1763f) (by decide +kernel),
   zZa (100, 50730980172724948) 32 (zZb 32 0x9f12808008076f401b3401c0101253c070ce02d7b04b838282400fb800205f01b5082f0d001122247550907480b1081e11a0109c0dedb002dc8121da022e9102d10683f41273601e2d0154a00a0786611021446) (by decide +kernel),
   zZa (103, 41734032315593470) 32 (zZb 32 0x22ca004f6c038b00e2e40236f853c1426fe60a638037e2018908671120154000b6b0a22e41ebb809b5802992828f900ff7803ab010edf847218798242292108b8b0051b40dd441216a1052b85c5cc1a9aa02b18) (by decide +kernel),
   zZa (105, 68665318406578910) 32 (zZb 32 0xd6ea09710c0624e328cb02d358267441aef81c5740aebb84410c0856209e74079350077ac1626c0276b18c2501fc68635c01353011518829660081fc2184909b3d832d2c10ad4026cd06dbb018ce02581c06807) (by decide +kernel),
   zZa (108, 56487783354152230) 32 (zZb 32 0x2b07804a2412c44089e2044350a0e84269942c41c08522020a88074dc0a18c11aa408fc881c88a1d9b9061b9032a900041007f4f0c4bc8174380432c2430c09c31806a30082da023f2046d2013c301a06c015a2) (by decide +kernel),
   zZa (111, 46469888180987696) 32 (zZb 32 0x2267f849c2c0ff682444600d321784bc3665a13b440a64305ee581cab60f80010ca60739bc838b8146810392181adf84067c0f82b1c99581c4e4418682df931df2f84a96c0bb06068ba0266e8a3b34281f61c448) (by decide +kernel),
   zZa (114, 38228628905736051) 32 (zZb 32 0x1958c862dbc33fe61d72f204820492a82d3dc2c5d6095821059f83633c0d14a06ae302e48c1f41e37dff061b08873ac1788235be212653840dd41d07a0cee7064ca8613f0182181eb600a4cd8b80581ac1218223) (by decide +kernel),
   zZa (116, 62897851715098147) 32 (zZb 32 0x434686005c0f4ce0560a04a0a0c631c014e00b1d50be40014b08197222fbe6089508421d00f48c0d1f10bf6904e37c016ec102ba21c6880731813c9a130cc1b733811b2c07ba412f2406397840d48321cc22d39) (by decide +kernel),
   zZa (119, 51743155111964688) 32 (zZb 32 0x1f22c07504c0de64031ab01cdb8076a41a46e022760bda8002e7400400254fc000a60d2c0c26b2205abf0c516011bf8119b40a30f14fcd8a360c7789c0e83a0b63305d6041a8a017cea065520cac802e9ce2d659) (by decide +kernel),
   zZa (122, 42566701849662047) 32 (zZb 32 0xa17002e9782e5e0030c10c5dd019a443635463d424c23b80a1102cf7212055320ab8d71042a51e09a6c0e56a021ff44e15423a7f135098587805c9540f3a5042008405541ccbe10ba205c5f88326c0a1f2303e5) (by decide +kernel),
   zZa (124, 70035315876555313) 32 (zZb 32 0x12ce80f900212222e0bc0908301314844d50244a12420a8416c4375820c3eb1ed6f8b48140608e129ad04656814f9420bde172ef08d9001c3b4b70182a78b01acd8778504a17a12871372e900a07c0cad61905d) (by decide +kernel),
   zZa (127, 57614816943678979) 32 (zZb 32 0x1982c80383c2cf8e020880056d021ea4a2126182da01b0a95d4b003a3c0f73d298dd1d614ca201e0b660029ab02e01c0f3e606ec0109f20216203d550154792a7da06fba022b461c877007b380317022daa58fd8) (by decide +kernel),
   zZa (130, 47397046617231682) 32 (zZb 32 0x299b8eaaac7996401fd40b5d21301342c2e0106570353f81e28402ffe0cb950fea021f2e864a220deda06e5d0402581d9e81b84013adb8c6b086dcd403a400462d831ad49403452e98135bb888a300608400940) (by decide +kernel),
   zZa (133, 38991359292733090) 32 (zZb 32 0xe7a8811afc635280b1b801c78008d541e358056130be5202d5e4812ec03313064a50973b854cba0d5c4179720201f81e9e823c9e0e6ef840c9c266fa08d60155ff0424781f8601a9b2047ac03ffa436f4806a43) (by decide +kernel),
   zZa (135, 64152777778448036) 32 (zZb 32 0x49850f45d46baf2095463fa340068f8ab67a252920091984e5000efd20da80175cd8283b47ad664c6a103e8c8f82a04b4dc5cc011bd778501542736c1230b23a9d88b8cc0dd1604669058f493a01874b221129a) (by decide +kernel),
   zZa (138, 52775524774510312) 32 (zZb 32 0x3ce18141f00e09e5a274026520544780719821ba00ef548b27bc01cb4071a507e5a03fef03373a9345b2492206fa0c4f33413289062c48016b42578c36217067ac07dfa405a861be4f21904033360106c811045) (by decide +kernel),
   zZa (141, 43415984649080177) 32 (zZb 32 0xb49f1a4e0401e663e28d0a5448dd374746523beed03da61199f0381ca10b540a0e485efc0310d62a84b097cc999204127820ad1004b4986e0943d77426e921367282d3683de3016fa5122cc89b8483ad642018b) (by decide +kernel),
   zZa (143, 71432647277419911) 32 (zZb 32 0x26b0482e3e4a23e40137e01f6704367c5a8880e04007e45835f1861c681e5ab1e96f8487a811176270502333408a4ec51186653b30acd89823348423a7d1cf102188c98744798a315822058c83a28c209880bb0a) (by decide +kernel),
   zZa (146, 58764336894618741) 32 (zZb 32 0xad1380515c269a62f2dd0b2b9898d1c1ca62217043033404c3201fdba2ab060791a96d3a428dd40eff414a248328c84e2de3620d08d042452a804662870eb0ac3586056cad3123499d2e6f5000dec12c26111cb) (by decide +kernel),
   zZa (149, 48342703543563504) 32 (zZb 32 0x20fe22405fc59f6a22edc1861c8f420cb2bc81057d053260c2e6c700c66d0a904a1f038f044f1ee4f72028f3417e8646e3d019d8d01fcf9b985c4d2521c44b1279c80bb9416e203fce30e23684dd3015a284be44) (by decide +kernel),
   zZa (152, 39769307532420674) 32 (zZb 32 0x4cc715fb94d748007b4e03f2f879c6003f90086421a4a2905bccb75a808cb50c0fe179a30112de0dc860503d0988480c0d80876d120970a70384be9201d480174202adf0279161dafa0df0c19827c0fbee1431c) (by decide +kernel),
   zZa (154, 65432741889704700) 32 (zZb 32 0xb33b86b6c95f53c6b383213360611940b6f811e220860a0303a859f7841df90e640812d44fe482050ca076dd06d84421b144ee920cce41de328536b60d6161f82a86ef948ff3e012cd09a4e0b76580f4400c091) (by decide +kernel),
   zZa (157, 53828492081668814) 32 (zZb 32 0x241f8bc8600e93407dcb09fd093c0b02c7e20f60d0eff88bdbb8d3f24a726609e1187aef80b586046041baa39713bc411cc1339c006dd84523c5301a2e5bf110d48493b4278e62c34e108fd005ff82185a0f6fd) (by decide +kernel),
   zZa (160, 44282212178581820) 32 (zZb 32 0x198e8479c8cc18a0693c11dc60a4aec4d816787720fde284274c00c301e40c0d59a850a743397e0d9541271e8077ccb4f7cbbc6f3e78214b2b4310c01457208eb903763093ae0093bb097a70a04a829050146ba) (by decide +kernel),
   zZa (163, 36428928985300805) 32 (zZb 32 0xb368d1f4025ed6086bc048f688fee801bae1c112103200125bc35a8659ce933f7c2b92885d254086b105fe20cc4ac240085a30e1faa3ab27a0c427c1d199048f90f986866b2603c4c11019852dc4fae660daa2) (by decide +kernel),
   zZa (165, 59936791850609381) 32 (zZb 32 0x268f830624724960ccb31590c08f3543f7ea1a0cc0eb6814639859ed45118e071218688c5099f8190230d0e6950ce8af13417ebf022f58099ec038a409519130778b1bc417a80124c0030f883d4dc2a42a20a6f) (by decide +kernel),
   zZa (168, 49307228038365171) 32 (zZb 32 0x5a2935bcc6557200c5112c428715106f4f0662f003c0d8b03085cf2c517ae0467800127c1d1100ee5c3e41005ae043268a012d6184d1022db82f2620f0380d8b68274885653a1d9f3110748952742da7606f2e) (by decide +kernel),
   zZa (171, 40562777248522792) 32 (zZb 32 0x22b6d8f82a08cdbe6d76406c1304b4841c9e83ae2f2b8f08857dc0ab6663a0422a608c1f4d0e11837a1f100c90944702f822553d100c9607f8d503e7a002ef06d700074d44dc641b9be137e910a63c10c46239cd) (by decide +kernel),
   zZa (173, 66738243603273184) 32 (zZb 32 0x2c3a1089dc0f5d6b5e771e2e70a7900651744153f23f211a7a2814f403e3580f6a703edb001b82001fc2210d066c1409272178c70c1e1897228b549a142bd16166ad3b8d3138c0a97c1240004f14d106565601f) (by decide +kernel),
   zZa (176, 54902467993756994) 32 (zZb 32 0x4e68083de4d6bc2289610807e81d21d499108f2bc1641eabf1e02019e058d61755d02d6e8b44e40cfaa36017833e147c29a491ae178ea819934bbc2840705126b302cf4004d984a239003ba035c380489e4859f) (by decide +kernel),
   zZa (179, 45165722516222700) 32 (zZb 32 0x685a31adc08615f850ce40c6e1064a7ce7f70087370b2cd905a582a23c1b4b91622b3814a87cab24ace516bed034d14a645a0ea7a356ad8735e81899a1a53801923142e145ba20323dd060cc868794ef84270439) (by decide +kernel),
   zZa (182, 37155752099238775) 32 (zZb 32 0xa1d173ef80b19e5774856eaf0ebd2c023662bbd50742e85a9f888b4c5f773787298b8438127da36a4602fd8006f14699fa005b55be3e89dedc6ff0c17bfa0040001c8bc39072174af0ecdb0a85c0b206601f79) (by decide +kernel),
   zZa (184, 61132639406541918) 32 (zZb 32 0x5bd5283507c9c40c07d09208b613d2e4220602769f059301619dc06e620198424da5ba02309146609448073250f77b4218e872f920d7df2f9dd04042a13fd11119e06911c2e5dc61dd20d763042c185c5b6128bd) (by decide +kernel),
   zZa (187, 50290996543800918) 32 (zZb 32 0x239d780318da37660f3a06381312d69405f44011001de2b013f043f6728e60b00b8e88a0303307a9f21522d6693210d1da783f6ff0d3579d889424ca4c1cd85525987821826ad65620205b3d8689e5835ee42a60) (by decide +kernel),
   zZa (190, 41372078122606681) 32 (zZb 32 0x2a740110f2ce72d26827d3502d8c05d4fdfd401736109c2964fe02264c1ffc8009ec0137391b4564d1d8302d3802c381979403245130fc0155b43124e2e16f0a713050c54503107899f03fd0056360049fc5850d) (by decide +kernel),
   zZa (192, 68069792440573756) 32 (zZb 32 0x80e2102ff43b3b644853253f013b90c68364c2a2a2c3268187ac34cc612ce7410ee01ab5c79b8e9481d02f1e84b678498f01897e0e0ae1ad27c747e80833b0bdd32b57b81af36078f80ab218447c948d6212b09) (by decide +kernel),
   zZa (195, 55997871670494355) 32 (zZb 32 0x23d5e94e4c48163a0a8840b7fc06f7555f0422ede705f4e032e31b5fae119bb09862837cf41a95e0ca3d3d147871bcc6b1006c10d1d246292a24926b24fb6040f4e105980a8742caebd0d78322e74003edc5fa05) (by decide +kernel),
   zZa (198, 46066860485328126) 32 (zZb 32 0x2794b827b6c5189a10db22a8df056ec4145b452c72198bf196f10dde38182f3044a59515dc209b62ada00a62580b64474d28204b806e6608c93c2fd8c1e36a22824022500faa2211f4601fdf84b3b4874362e3b8) (by decide +kernel),
   zZa (201, 37897076650733915) 32 (zZb 32 0x3f82148455025dd41b2b00dbf402fce4567302b4523c38082eb792babc0b2b622c5300ea389eda2b349968af60a2cf0f4ec612f471862b08e01c23ad4112285ca330620485247a4cfe3068618ac85dd1be005a63) (by decide +kernel),
   zZa (203, 62352346287154276) 32 (zZb 32 0x13c1d8ddaf01636e005361fc480b80e00d1dc070352fff9953f400635e30bd502184aae01c1991408d060a1829ebb4994c8a28dad1b4b895c008b0618427e41d638031b00a6ed80597a4e6d2a1c008601183554e) (by decide +kernel),
   zZa (206, 51294393012737971) 32 (zZb 32 0x1a9e793335d60a3c3cb0e1c2b28779909a864b5ef909205934174552f631d7e24ea60935384a220571bf0a3939241848a0f8486ec1cf849a31c8624362005742ad4822c3461f080b1c211390081674326568ddea) (by decide +kernel),
   zZa (209, 42197526014947728) 32 (zZb 32 0x1773b0eb5e82218830ad612ea7214738b71e88f1961a1890f0a181cbf81d0d41f0435c5db20d768426b60749b111e82152722143f006842f05b9de0cabe5bb37ae3065bf03346e0ad3e279e101502047c505a0ba) (by decide +kernel),
   zZa (211, 69427908088901842) 32 (zZb 32 0xe9bc47629f29750a0e39084568011cf3c4afa6ec201996e08445009d806c749a7fde5a88a0bc290764300df546fa2b2c51d19490c009941972d0db2f3732ac6102a4f0f13d6551901204728ecdf712934b53461b) (by decide +kernel),
   zZa (214, 57115130634595956) 32 (zZb 32 0x749d064863ab4d656062a200242e77311d6745f6b891f591bec0b8a0145dc14126fea049ec062cc312fa05d1482c5d5287bc1609a464e910df1c6b36a0d4d16228989d2384a318727f11d47b91e7f086d741b876) (by decide +kernel),
   zZa (217, 46985977789073255) 32 (zZb 32 0x951228c82885c3d8c6bd41f7a534082ce3d4e67a860029fa495b0061fa0ddfc8ba83cc7710ab23601e0901f2f06bcae354523f4f0151be4ae7222ae4e3b170ab052025aa4c8d7343f6e434ee000e3e584c634bf6f) (by decide +kernel),
   zZa (220, 38653191969730720) 32 (zZb 32 0x60bab12165c878524cecf388cea42480ad5bc6cdee4831d83922dfc3ac1892b241da0912145d69a698555b9a884e3ec45ff4220690330a92f6545af2082dcc45ddf00185170b3ec8472199f2b6ff844468e17eda) (by decide +kernel),
   zZa (222, 63596388529188219) 32 (zZb 32 0x157d634ccbba8826114678a41a80169327e08e49fff23b4a8241501e2180d8f1452ff1045c856c126e0b11b48220e2c41dbf47351408c8380e5988284a03d7b14ba332e7d9960d233a7d02c55924cfccd5326b62c) (by decide +kernel),
   zZa (225, 52317809058598671) 32 (zZb 32 0xa614a105cd265dca30829867fc29c171935715f8d441bfc14ae71ff9a894bf849fce808b30690300dd285fbda0d752057d69c331d537b00db532769eaa6eaf470d106a5e005f426ea4c0116482f5a47880c490fa) (by decide +kernel),
   zZa (228, 43039443087805915) 32 (zZb 32 0x1350a20b6477ef17055a551d866a229c86fa542b720aefc50235020282d35a4cb35000085bc98d5a916db1459f00f8e412cd0077490bd41070a4d583468d82e1c9f203b638067122d1ed322d19cf4f4f143e1463a) (by decide +kernel),
   zZa (230, 70813120604255698) 32 (zZb 32 0x3a28f17437433c1e4a67b2811704d9b42cfe000e6d00cad06bf81481ec628c3066cf8a15342fb1c372f04acda8b618c08bd6c30214fef61836000ccdcef50f05b870dd4e4205e46cb281969d1e0879d4cc459051) (by decide +kernel),
   zZa (233, 58254680938629379) 32 (zZb 32 0x1833de8382f9c54a52c91c623ff5cca204b82a104f70e6ee1f0c199e9ea14c234ea53ac1dde280eb6528e8f0a160d59448cda4377e427c61707edb258b064e041d09ca5eaf40cd90769b00f412aca1a8ab21626edb) (by decide +kernel),
   zZa (236, 47923433147748633) 32 (zZb 32 0x1b88507dc3020aaa52cdf02a57815ccc45645355978bde689cfbacc1fd1117a8ec2e583f521c2e11ce8805b35811294162815df478e1f3480516c2e1f87d920230aeca7e10bab0a1684a0875015b598a5cc425c1e) (by decide +kernel),
   zZa (239, 39424393158830138) 32 (zZb 32 0x1b78489e4b0d08c298006217a92fa5485041a2243953a2782e770d61b3805b440999605c602823d1619dcb6b8e1b4152fc9808f56d553c46cdc5069e48758493d32c2f87c2b36c6fe66d0537d0c5a7c32fe810652) (by decide +kernel),
   zZa (241, 64865251667180705) 32 (zZb 32 0x3c6bd386f1113cc18f9602e45a1463d34865b3643a6e7b9845d9111ff8d73950c1d1dfb2760195183245c1f56a76d244e97e110b84f202226c8f0377782e86c0012eb2e3e222d72c5364504109af402255e810d93) (by decide +kernel),
   zZa (244, 53361644108202430) 32 (zZb 32 0x75adcd182648daa2ead03a079103d9303bab10576c2ec5a883a701fdd5538a05f5f766b79c56c306cee0540879850dce3260ad3ae332780109fec54fa46bdd8a269b36466058ee8605d03fff103dda06cfcd53288) (by decide +kernel),
   zZa (247, 43898157931161808) 32 (zZb 32 0x60cb512acb1aeaa01bfae0b4e138144149129814b22137e4aa010469b488b458c9b4977cb08d2000f54c9db8d823510047301512e81be983513e4b56a84d00c05e93091b522b479c5ec4ddf3c63e7e07c0924506f) (by decide +kernel),
   zZa (250, 36112985309105385) 32 (zZb 32 0x21672a4372c0ad74903374e444b855508e14203d668a037580d38a249ba69bd45950e3a8e61706ada7f4d465781d29883218ab97be282080d3c79c5d8c20dfa4854a12c6d41427415e9c60aba101860394ec61fee) (by decide +kernel),
   zZa (252, 59416967335200700) 32 (zZb 32 0xb04f33378f57eeca523ad0886d318b1b1417a1d1b61202d2323a3b2241a164ee016028b54344719714073867c856bd4a31eb710f50451a6e51e2139f69067c247e148589970fc2a92083523b934992e10c8c0f362e) (by decide +kernel),
   zZa (255, 48879592438764292) 32 (zZb 32 0x2248722951999d5db06bf220ce0039390ab27453dcd2ea82616b3e819d88d6304241442c368103f31e74e435fec380910ca6f1ac0dd77e12a3ba1199159405298906c5879392b9a0079cd394f5098854d9cca6cb7f) (by decide +kernel),
   zZa (258, 40210981208464484) 32 (zZb 32 0x219a8168859e24b52389a01a6009635041b414818e9762a8a563c2e5d4c8a4b99f13deabb2664ed0185c83fe643945d0b47f1c71294f8e8c31e2013f005c9aa1dfc8615c9055ae51710001c97a698b95c022d342c) (by decide +kernel),
   zZa (260, 66159430922962117) 32 (zZb 32 0x71ed19bec978b814e6d9403a0683105b2530c81a23cd44da09e024c15b3bb9050c00688b0059302dc68298c47942a121c5d7fc6818c68451d61d89fa3903d1b522ae0430016961531c0af408c4310f42f2a7dd9) (by decide +kernel),
   zZa (263, 54426305557657156) 32 (zZb 32 0x69db7050a59d883568e30f83dd06ea29bd284863862acdc24a6e8f0c60148449c87e2fe96027194a75c2e29c7503a3d0266ba7f14a5f7ae380432ffa7cc71329a015017e918543803ef1c50dd34151a0027ed641df) (by decide +kernel),
   zZa (266, 44774005690961231) 32 (zZb 32 0x19350687ca08f59588ed49094c0959894249f89ef842c2f4143e3c257e4ce90314d1e95e9b03f15c0432c2ef25ad6f553ab9ea1a6106e62b6c4aa6c7cd9e033999a5e3747f9f4a80ab64cefaa6809a5893ef4865aa) (by decide +kernel),
   zZa (269, 36833504774460826) 32 (zZb 32 0xf09029e724d36ecde09b7cb254d64000158b236ea049299395b0e52da000ed82ea28ced8415ef280c3c647b5c416699514b0884fa0810184f4806498e47e6556ac10e014825e9650084185b086252df6b287a738) (by decide +kernel),
   zZa (271, 60602443450536045) 32 (zZb 32 0x766c10cdb00c19a07a812f6c432646503a51d681c4024b2119d02d8bfc7edfc0934491bb94ab24af76ac81cf482e63c4174d756a792221d53883387cd31e12459b283d1413e65392f16239a154baaf0f8502199a3) (by decide +kernel),
   zZa (274, 49854828839447305) 32 (zZb 32 0x2e43c897e966648a3d6c20b50e1d65a08f736251a652bd3b058f2226e24f26a406c85d3949c4fbe60e77ebf7d8d713e69b6100a2156c0a7cb550dc59912773130091d87e28455794f6e3b0790b2f4ce920cbabfd29) (by decide +kernel),
   zZa (277, 41013263114370375) 32 (zZb 32 0xa03c1620742df08faa3b0f62e2cc42c2080f5b76321122e7c97f4d88cadc3906c404ec6532c13f68ddc387bdd0a63ed1360183fc318ce7479e9d90181e6c8f025d0a9e49506218ed680323286850ac9aa05225394) (by decide +kernel),
   zZa (279, 67479431398935335) 32 (zZb 32 0x59532160911410cc65b209bf902cef06c5edb688bb4885ca31994342be2124261f2465164b0076f1b0c1a72e250864ed96e83e031f526cf41c2bb859b58489034364aa28498522e2329aa203c98ea87d3aa7c84f6b) (by decide +kernel),
   zZa (282, 55512208931361002) 32 (zZb 32 0x5946616ac88afba0e6c7324ebe1da5b95a6205d57a1b3ee10f1486baba7b9d920a7ea138ecabf80c06fa09b905962b461c2490af3d79a28296038f6e74246ce712cb2af26ae3eb205b7445817046cfdccc0472fe9) (by decide +kernel),
   zZa (285, 45667328199918662) 32 (zZb 32 0x823ac0096e1ca24244a513dae5072c8e9ccb563a7897a6db68a50260fb97f6b823d429c5d4715080b89e858bd24a9751d16d374acc6a8d0e1044e9883201b6002d0583b4642522200af5d2e194fb0df8c56ea0e68a) (by decide +kernel),
   zZa (288, 37568399908166931) 32 (zZb 32 0x12e30b13e7ea1adc54ae192383c0f68a4cad3c0877c07a462170a80240a5dd7e2c0dc3a4395773a4755b71031ec5984c2166a5184fa948f4a3117719352ae4401c85d0927aabbc781af223393e250c9a9097800807) (by decide +kernel),
   zZa (290, 61811571961526356) 32 (zZb 32 0x2497b8a1910358fb14ca80471628e2e51d0580ddd280c58107a7614d0515ca6c6e24c1e1f5a70ce090e6f3ff260861411f45cc44ba06def1529ac4dae45fe1742b278b6a785e87c4fb1a232a2a62bf96c3c6e5aec) (by decide +kernel),
   zZa (293, 50849522972688303) 32 (zZb 32 0x8d8b005d7e30a2ccdb974acf7a06b97068fac79c2e97e12afc5887482245949bace0c2af50189e405170350c48e4521e75d4a5d09786c84ebd77216aea321d588ecf6b6c7f84bfb12c1d847e5e0e60d1c025a59127) (by decide +kernel),
   zZa (296, 41831551997405401) 32 (zZb 32 0x2ec4847d848af3445ad4449e8b7f3a4a628b104cec0d3082a8914c58dc705d181d617517dc5d6626af84f6c10023342a36c84e45e9515a5816f234b2508fa13d6352a05daac9dc20b02ed3c791146cb55b718e90d6) (by decide +kernel),
   zZa (298, 68825768275210999) 32 (zZb 32 0x19cc3a2dce18cd120a1e0a6c9bc2067622f0a6b8f3726c4e89c467871a313280752861bde36482fe51b3d8c4b2d4c509184cfac406ec20d5ba05dfc41a1624e9c0305fd88e5cf7ff461d732050f019960ba530730e22) (by decide +kernel),
   zZa (301, 56619778044176467) 32 (zZb 32 0x53b604cbfb194f2a92c4a3315f0c535522cfb2169edcdd001f3671a26235aa09db693306ff4cc62b2b0e7db919797683c05ff16568e82c80cc362af2dcc1f0aebe66346917ed04bfd2d88bd0d2294444d5a209a1d311) (by decide +kernel),
   zZa (304, 46578474110930361) 32 (zZb 32 0x7908541f4cf545d1030254b37ccc77c3b1860e07e8c206c50e3874d8836076bc10e67e40e386d4bbc4e1aac6dbd11e49d348050b9bd91039cc15dc9cfa771a622d988e58e8d14739bbd4960110535f96421fce47d70) (by decide +kernel),
   zZa (307, 38317957530844749) 32 (zZb 32 0x14527880d0b080aec2ac74f5e6c27c05c67e0e80c66399e4e9c84012f6d27f95778838020fe031d5c6e5a742f9a01d34084df4570750d7dfd7e478c2d0d516ee1bd354c3278eb6533064ea5417b2a19e022da93eba0) (by decide +kernel),
   zZa (309, 63044824776304573) 32 (zZb 32 0x126a08427d2806d91c4bb3942e4e3274a2b2228f2d1ed6d6c721080b238bf412769896761a766d6565261e5044e11c222d141c62c1d807d4539f311190f090964e9f4377cd1a4ced11a81e2a5c0422b3dc1e7e14b94) (by decide +kernel),
   zZa (312, 51864063055494005) 32 (zZb 32 0x29a262dca9cef12586c5672dd993aaff1db93a582473ce5989cbd263f4252edeb8954b7a8c9300fe4eb23e3cb9a51df901624e8238188f5b854c58597a867a3997293d740669d3a3128445ca459000c8c5c4f65dfc8) (by decide +kernel),
   zZa (315, 42666167225755401) 32 (zZb 32 0x376ff863bdd210ebd08d5738de32be4bda84e1fb6e47c9c302e31aa42d9d2d3e5b5e20c62d8cd51f0d6d7dcb14db4bb14f22d7e227ec95a8edc429afea559c4d97305c616a220551ed8c28ebebbaf21f398c220de42714) (by decide +kernel),
   zZa (317, 70198967010676095) 32 (zZb 32 0xf22c858544e18c628e16b41b74ca439b34ec82f1a2ca7921a3191b68449a340f863286296969bbcb97c84311705d8038466139381a3ef1aa15aa7a0361ea7ba20252b992a83c64b04bcaa400d727e980755353e8948a) (by decide +kernel),
   zZa (320, 57749445166840187) 32 (zZb 32 0x77d2b619b4357a6200f5f68fdae21f388cc42683238bb1b20b6df28e3f73b73cac3fd4a45b4bb47326b641cadf1452ca293445292c927614e1eba6e738093419159b8526be07c0a10b2c89f9251a5376e2276e4511) (by decide +kernel),
   zZa (323, 47507799033149357) 32 (zZb 32 0x2fc082a3055fee9ed114808e5f4d3218aabe4eb35d3c516d05812af20497c8712d0cb8ca38839d392b9697ce6822fc8f7092ac701faca83a81c2a14326c00b8876d8d5cedd6543562221dad3287251247155f137a49eac) (by decide +kernel),
   zZa (326, 39082470185706206) 32 (zZb 32 0x4c6cacb9c163f04e42368989578bf7f688176151f02cc89f90a4d278b8725f084dd90aa0acd467f8f0c6d66a68e92b978b8c5598ec7ede77d1586d02af9db54ee81f971cb054cc3e12820fde917690347387666bbc32) (by decide +kernel),
   zZa (328, 64302683218425597) 32 (zZb 32 0x29df28fbfad3da90001a3202d631bf216c40f2e674cca6fce257ab19426968cfa6e1a8e4772c34fb03a3fb5e94e5ce892ead129e45b2b7f6f7bad59d7771ef119883c258211059a1a7c6edc584a588af20a1bbeb2b50) (by decide +kernel),
   zZa (331, 52898845050503524) 32 (zZb 32 0x42ed2b053b8e2da887c025dad3502cfc14838912f4d22caf413df69a4a8b37eddc5e4404c2840cdef53f26ca999c83c8137a491ba46d3d49e3e94822f2849a1385910c026590f601989e72931f2a39af26cf90b66839) (by decide +kernel),
   zZa (334, 43517434539579939) 32 (zZb 32 0x1f98cb686544394c8b67e5fa2a8f8e4389920ecf5a7b183b5b960164a2e8271438d17d18f5ba010e9b59374e9eceb03cac22c52d8f4433568b1f80f04c32c0cb32b424019c0ea6f0e81fad4e5ade269e00162dac55b2) (by decide +kernel),
   zZa (336, 71599563548074063) 32 (zZb 32 0x55ad8b111c549067346552ec283e9b0eed50ca8a4394070a44c837908a79f70333d2b3506af7ec38515bb950194ed8a6154094cb8380633f96dcd6120544fe0ebb4b094e962a5b17ed569970e4b2da26dfc8e75f7) (by decide +kernel),
   zZa (339, 58901651194672890) 32 (zZb 32 0x27edb741a706e674ed1d41776b4e1945168b810899be1bc2fb88b22839a9d280d92205aed20f7fa974f931a4d626aa4b0b0665e5503b16698055cdc84848995f34cb6b890fad2fdf00eac6aaaa75933e694501c27271) (by decide +kernel),
   zZa (342, 48455665670775348) 32 (zZb 32 0xcf9d00926597ae446974036fcb8f0d5e7093380184531bb15cb4a28b9ac606ce57d030cbc50821621c217145cc19156b41e573b5b0a3305a3337688842e9e0dad92bc600addceea6025bbb8ee0648c7d9c49af63f792) (by decide +kernel),
   zZa (345, 39862236252730165) 32 (zZb 32 0x30ead813d0d49feceb12118d6d00f0e5826af918270dcccf248d8112968d63742a696591ce557e0f158508bb0e020bb88f16e17163321abe2650b6fac4913a158237a3a7ce4cc248c92d48e6541aaaa080621c6f62) (by decide +kernel),
   zZa (347, 65585638214721033) 32 (zZb 32 0x543cd4a0d56a0170674ec9a6653c1d4a4d6a21a320523268fa0a57315118a0fa8f998f6add8226bf50becb1d3bd64daf4d808446223a90cad8a23b068baa4fb0cdfc160dbb23c65b1b5b216dc92fe4f5d95d2a7085c4) (by decide +kernel),
   zZa (350, 53954272820527822) 32 (zZb 32 0x34796c0166e77f515963f8cc175d3470993144a2f085a6412b9e73160e0552a45fcbc48bb9d294c5629962502f85a57d29e230c9468259b28059c2e2a98510fa171c2b0d6552ebf8325e9134a9aacf35e92bc63617f4) (by decide +kernel),
   zZa (353, 44385686178144779) 32 (zZb 32 0xa0de358f3600f3e5cad8d1cd636a1cbb3a613650f4eac28d7ffcb2dc3398d35e900531f9c1c54620fa2c7d003885b15b58fc4b0a729220b91fa43098d58b41ce12deb237128be6b1074867a650931258deef3e0c156) (by decide +kernel),
   zZa (356, 36514052261588419) 32 (zZb 32 0x305f6f5034c11cb57119739398b59db4a3ea26409a8ac97795ff24fc16cc554fcc6485b1116904f5adce11d5c101a1110e7d408ae0be8ad0e456051a58bf7b1d8b2a8f927fc5fcd8aecb4ec498ae8c71c710c1ff972a91) (by decide +kernel),
   zZa (358, 60076845819655560) 32 (zZb 32 0x888dcc20f49b101ebceeece9e606112d6f39dc58e6738568c0b386c95486f6a702f48c25d526278c062b72bcfb2d866544f35c192e5250abea0a27123281941113b9256ab8ea47f44d9dc39d94576726400511965af3d) (by decide +kernel),
   zZa (361, 49422443964613780) 32 (zZb 32 0x150aeec31d694bbb77c64ccdc2ee4396576eedd19bb66d5800fb16790f2d8837de1673a694451a58457ee69703f19ea8813aee2e60afce7ff2ca277bd1a59383ed40c10c926daff5956ff47ba47c589597497d6f55e6ad) (by decide +kernel),
   zZa (364, 40657560065116502) 32 (zZb 32 0x1ae3dc768ae736e22240c74b1b18bd067750f267e3dc65f4c0428c29fe6a1f34630bae53e44e23991aea55b17d50e41a668ef160b1102aeb7c5c357bab1ea2844dab03b971d9a17a2686887275d13c1f9b32cf20239f4482) (by decide +kernel),
   zZa (366, 66894190486901962) 32 (zZb 32 0xfc796445cdae0aae37ef5d41275785aeab8ed0bde147e101694254944a9034c731726bbbf66d29aee1bd0cc6169e9c65d680cca50a1cd2bcc3a04fb605bdc63f7c05b8bdd67fa939d64d1f907493176caaaa7a0f234b34ce8) (by decide +kernel),
   zZa (369, 55030758286172409) 32 (zZb 32 0x1243838b297632d297ee909c18c99dd70974a306986c721263ce0e935b279eee8072e91549cc4446a884b167fd513fb99673e8082255662449c95a756a94cde50e279e984033b83d82e438ea367b4409bf34f4cce1407) (by decide +kernel),
   zZa (372, 45271261009490775) 32 (zZb 32 0x1f9c996f74e0404a59aa6283b0c646b001b0cac42f0899ade07e1ca4ef3951588758475905f1a2e2d79eb58d072f7ac23a94b232c927980a05fcd6416f0c6ce93f095c835ddf6f70011c72e2d2457017ac10744f5140a27d9) (by decide +kernel),
   zZa (375, 37242573739065025) 32 (zZb 32 0xbb23ae24edebca69997ba61d926acef8c5e9a69dbd6b2ba161354457a8b0ca320ff1d39feb46c9cc071700765195668a9ee0467b908988c1b51dc1f035a78ef60afd7c1ea63730808226152854e3f3daa075adaf521) (by decide +kernel),
   zZa (377, 61275487705938647) 32 (zZb 32 0x53fffbcce5d527a8c4abb535eb0436f827a2404b18460c21eb184f9acad29780ad20220cbd83fb311ab6da2238e9c007bff6c382ef417eea102fc47625ca5d1a4201f78e40b3657a975f1e02037269e091079f010df9) (by decide +kernel),
   zZa (380, 50408511236459189) 32 (zZb 32 0x691ca2f6a226ec6bb080f53830da6857a8157e0857b5f0f72c22dc99299c5f80930bb4c014edda7b624cb596a8912c18bb7e9e302cc1e6257475315f2e4a75f88a6344e868498ff4818cddc08d37579d4915ec22a7009a1b) (by decide +kernel),
   zZa (383, 41468752028063646) 32 (zZb 32 0xdb393499bb181c7531c1f8a6a5223594669d12a2dff9982f579af64424fada0553cb497f47ac7eeee7780aefd8d9518152524facbac019e10cec59d7b18fe437f08569786f3541d3867985009e58948f645238ace57fc) (by decide +kernel),
   zZa (385, 68228850746984511) 32 (zZb 32 0x4fa0927fce6136bccc7734f6ba2cbae309ed1a9ee802bdb9424d530fa29782531ad765559fd8792473ebecb96bd90c201502e1e64fafaf4356a4d4d03fd321d2b8147c491ca239c6a0d4a7af3b6d97c51a165d75e8a4ea) (by decide +kernel),
   zZa (388, 56128721586604965) 32 (zZb 32 0xbac17602af1d9dc1e65822def82d18cfe14bb72b06f06527252569d9dcaf40c405fd58a2d1e4b66cc2c8f1cec3ebd8bffa015ad409ea6778095ef13ef96949b2c7d9c87ac38077844225f83d5f731c952f29b0281397d76c) (by decide +kernel),
   zZa (391, 46174504662689966) 32 (zZb 32 0x3c2c75b4037dfedfc5c82cd0145d017547c4ccfd8228512d891000bda6baba6e6387ba1debdbc0a27891ceba491ff83881b8c976563196d228ea13336d823e7a66b6049df2f54440d88f12f1281f78f4c723e6edd0e8425165) (by decide +kernel),
   zZa (394, 37985630539527492) 32 (zZb 32 0x3c73fa9154707b6a44756958a8d0a2aa53668cec3d9c686a4f67e27125772c9158b2322d7723757dc8d2cc65aad5ee443b7b1758bbafc5565b41ac857602f1f50d74de1c35c44359415d05ff37b0c229563738a295c3d10a0) (by decide +kernel),
   zZa (396, 62498044668853186) 32 (zZb 32 0x7e39f2b2b3692359803f41d674a962f6ddc30b85fca90aace27bf49f2fec6a9f68f1045e9c211f9ccac9f2b8627c695a4398ddf8eaef91b9450281b258c2e35b6e6aa19e47d3a1a02d40b761fc0e31d1b650fc7849c9c6d9a3) (by decide +kernel),
   zZa (399, 51414252336359339) 32 (zZb 32 0x3940af51edb1f8453d0899d41e863d48644ba65004a452928a7d27e13c7d951a514ec70c138ae0173002beb37945ee68dd84d640af3202ffb1983f970ec8c5303ed715ae0dbce061dda827286fd1d503337de1ab8d791ad0) (by decide +kernel),
   zZa (402, 42296128739915944) 32 (zZb 32 0xbce430d172b970b97818ed5e1336937246db52f5969fc55a056a60d9c5525b9a8bcb1f914a345ee09d39c2463397918b881108d7698282c2c85dc8ec33c6f2f9ce1d1421ec813c3b7c2ab572eaa463d0fd7917080eeaae) (by decide +kernel),
   zZa (404, 69590139896614535) 32 (zZb 32 0x386a2d5a3eae731a3d5b8ea036dc8accf17f40b27249555bcea2a82ee60696d0882d6c2aedbe2adc1dfe11e142a12f171c1b37764772fc5e6474e3b2a1f474175e40c4566b83d20d65c7d244714db6a1abbd33a277c8c44) (by decide +kernel),
   zZa (407, 57248591243530509) 32 (zZb 32 0x4b2133be675f1c61cea0c98ba2c9df530ecdd07a529875cca9e19bbfaf9040c942be1775213aada0594b6fdd563987427efae2f6d224ebc6758a05247c2fdca3acbef3e8c656d2d06ff858f7fd765c2bacfe201843153a2) (by decide +kernel),
   zZa (410, 47095769662740385) 32 (zZb 32 0x779c0f75a90053defc9ac384c1224f797105c9c6870b6709625dd42325f6e28f3836d14f767ec2ccf54b3164184af2dedc95c7bb92472107856a76934b8d46e8d198691a4f8de55b15075fed73d77fab28f3d14bee7dfea854) (by decide +kernel),
   zZa (413, 38743512668995996) 32 (zZb 32 0x10264ab8fe893cf24daf6ad5238754fad7c44815850e9634222dce4dd02dc035b04fc3376c66587225694477faa294022997cb952a93042d2d25853904fc47eaa80ba9802ecead87b47b7ac997108a64a5793c05b293805e) (by decide +kernel),
   zZa (415, 63744993857493331) 32 (zZb 32 0xf6f5d24ed05131a919059c82026f0bee55b7fca6e63011806cfd815d556e95b28589737a00e02e5ddf6fb16bac0b2dd95760b181fc70bdc869ac20e900c3dd62668bfb52e843e043805d440e3452e5cfa1f25827ea3674d8a2) (by decide +kernel),
   zZa (418, 52440059792817471) 32 (zZb 32 0x61e3b79be66487a7ddeb7c55e7181b42900cc42e6839635daec36227316da7fe4e43b99c456e56866dc09bd5032b68a26a3fc626f81a7b087ef425b9a4471f208c794039322698a313fa75868204de829189bcafbd54bca) (by decide +kernel),
   zZa (421, 43140013115728134) 32 (zZb 32 0xdce78251ad9ee1f3c255fc6358335116bcf49f2b2281ea2afd54b874421096f5f96f2a3cd938468b5c2db0653becdee4941dc2dfa1a7e8d5e1ed32f6dd668ac29c63702a6158bc5665beccac2a134014af36c4cfa33137a39db) (by decide +kernel),
   zZa (423, 70978589230369194) 32 (zZb 32 0x3af3b6642323242ea7ebed87e85c76986c4bcad6c1a1c9c3ec8c99f7604a45348017f809aeab243729a0c219047dd515bb1629d761369fa8779d347ca003c55c02267e581f2860f511c13326b3ff3bb8274804e490a844882fed0ae) (by decide +kernel),
   zZa (426, 58390804328438240) 32 (zZb 32 0x3f6d90702633a32ce630f5d739736610cfacc9393533bd2bb0945a4c7a8e8b5c63931bf563b9d8e6a0107fe77d0f6a4c936f23d48e6ee1051b2fc5836ca6c40dbdbacb01d65625183263cb65a3dcbc00e08c2d88e7fa99f) (by decide +kernel),
   zZa (429, 48035415568152277) 32 (zZb 32 0x49ca4ff369bb1018e3a204cbf97b98be77519a810a20d03b1fd88650404f9c82bf518270a600be8b2ca02b3762d1607c5684459aa8b25816a054903277f844534688957942b3fce5af558e754bad95d7ccc4edd88d174716a7db980) (by decide +kernel),
   zZa (432, 39516515919636101) 32 (zZb 32 0x5b1a099091f5eedb1b06ec13c9f8c1bddd827672d03ccc6e4319e232a8240f37b5c2dfb1a649439fd167029d385dacffbf3b2172dbb1076469cd92fcafba9c7d596f9ce39456b34689f15e8038eea2b264353a6d2796747794de3) (by decide +kernel),
   zZa (434, 65016821940941933) 32 (zZb 32 0x3c916000c95a9f5793febcd6ada9d2dc195543d0aa80722c69128ff3efcf61f647e7e21181876adfd6f49ca82552b4c6f41c8e5d10ab33cb6c24323999c492452f2443cba46cb6e7a22f950616ed0e7337888455bf91ec7e79) (by decide +kernel),
   zZa (437, 53486333965991449) 32 (zZb 32 0x9b0ea21f015ff5607bf9c710e1f0d9f8da69b50808c79f0acf5d7e1cb015a1779df54752be4e2aa78fe23e28a0782aff3caffa924d01b1f666d93c57bf96ce42f9919f8293d5ff449fa103eda9dafc1c7357614f73fd7220ed2953ce3) (by decide +kernel),
   zZa (440, 44000734513295172) 32 (zZb 32 0x4b3901e6a4fa71eac7e71558c32d3bae5fe3b3851fc88ed6f0897f70b793a4c3f9ca20848690011cfef77fdfc85259f1bbaa03f5d3e8d2199a7304fb115ccc603a0af2fd54f240e44b7e7a029f40c0572be4e333d7a23a27173f651f) (by decide +kernel),
   zZa (443, 36197370321557374) 32 (zZb 32 0x132ab2620bacf2fc0b48b8940a0314b91e092d792ef89fed69d90be9993ac8190cd3ff1618a009fcd048adc09cc75d525115a17bfa44b624bc75900b860f686cb4a333c080110bf5893556204348afd93a3e03a5523f217632b) (by decide +kernel),
   zZa (445, 59555806633185190) 32 (zZb 32 0xe11de50459da1b60bf0c4801af04e262ceca8abe182a5c965f22ba49f89ef0169a88c7864c8ff579c770f2b0f7896eeeafa1c9a6c56a26020ad697884833f3650d6dab68cb49bf9404c8fc2f1964dc8099505bd87e43d72e20) (by decide +kernel),
   zZa (448, 48993809111279410) 32 (zZb 32 0xa38a83dd73761c2a27527a7f62acb767c15dd947f0e8cf5f0553ffa13b1b2253e2813a398bc0307496f676886986dcab88bbf2b5f4e0437ef25c084bebf1ff4c32fe11e9da3e0e31e8ca63b6504d536f4c2b9aaf6aa4df71910f14c) (by decide +kernel),
   zZa (451, 40304941985202806) 32 (zZb 32 0x638e7210b5fbe448867b2d8d2dfedd5961096c766841cd8355e66eb49c150399213b0b1222962f21c801712e84af1d0127eef2769343c105f66bbc19ae3e25b2a3262c9d7eddefb92bb43b0d8e7d7ee3e97b65f77119742269) (by decide +kernel),
   zZa (453, 66314025298211494) 32 (zZb 32 0x5214ebb2f89bc20d488d7423ab369bc453eee81a64bdb8ba0036a95bfe37288c445555f9f81863e7603b4530cfb055da75d80e31cc63d1210b8c6e6a8769ef78cdbb41154a6a6df781a13abc603579c1fa9873798f9a252bb5c) (by decide +kernel),
   zZa (456, 54553483203949418) 32 (zZb 32 0x9f3859b6d070f21526c3b3885dc3f858e8eabf4a3f1733878dbde7fa0726d2f9a0ca056c5fd070a4de71c2706efebca56bfcb0bffbddc77b777916b569f44054ec408818826bf2629b1c4b39f40fd7b42f658c2939b0e86a3bae5) (by decide +kernel),
   zZa (459, 44878628861696574) 32 (zZb 32 0x408134ec29240b89f496d87df594186fb8188aecf7e488800530c72d472c394afc8019527c118e9c564af7627ca79918d3db3a113bc1801285a8bdb8a0f9fe917e87e3b3beda5fa731d28f5c8d981c634ad4abe3378e5bfee7f) (by decide +kernel),
   zZa (462, 36919573420750776) 32 (zZb 32 0x3a71071f7a11f92a2565f0e5f24e51ea92d0a21ca7346b9e1cb06487eea789d237be992fabc8cce92f885c28c5940c1f3ae6a3c2ddeddb707fe60316c10a3c4079dda6fb29823c3f63b6926a716f2d32fa88542dd5c1d23fcdf) (by decide +kernel),
   zZa (464, 60744052843983377) 32 (zZb 32 0x1ee4ee9d03d3d021fa31f93065cc5ef84b8b476350d6f82a569988e2d2666dbe26e7f36fc6d3c4855efe5e059858edae3eaef0df84e4f7be6f13c4cf662df5a10c6409d2c8576c1f8bab0d8ef9141f9a6150c7b40d23f8a69934d867) (by decide +kernel),
   zZa (467, 49971324341450242) 32 (zZb 32 0x1fdb59b3fde51864164bf02880e784e174e081cfbce28c1186100a9f3466aca905c93850d955ba967ff8dcae0e6bb78c28378567b90edc28ee8a426b37e16644d169dffbbab3397dd15a0386eb9688cc5cfa1037bc4d584f0bb70a36a) (by decide +kernel),
   zZa (470, 41109098578787954) 32 (zZb 32 0x166e425c5fb6138fa4102de70809f1747d7fc737f591fcb3b1d1b0bd37b2965a9c13471238361badccf3b2b3611c7d14599439fb2241cff25080d58babd9954b7548e8faa3824854c61e87efb3c3aca1887236f76d00fdbfcf41) (by decide +kernel),
   zZa (472, 67637110211974849) 32 (zZb 32 0xe2f4657382f72831fe23c9907924e6ca305477b038d93f2137af8b66c96c2b0c7fd995e5f2d6943fe79b0f828424629ddbf5c8bc419777d80b86c5386a41836cca0cc4d06bc6bce3c9a500a1a0877ac9bb2bb895beae5d47a666) (by decide +kernel),
   zZa (475, 55641924002043070) 32 (zZb 32 0xa8039c96d99c578212db917fce7b818ed10ac26d1682a990c7d8899ef241571ea987c74c616564648c91fcaa247f587aa255a0b7b661f8c429cd2bccbc23e91db800d721f36ae4c9ec6a014727083548f980737af2dd0983c8e) (by decide +kernel),
   zZa (478, 45774038792405408) 32 (zZb 32 0x23bf12de9b6bf82df6e3b2b5e6a1d6d28f53df35db9b21ce69d5af2d0fb9437f9fa1fb3139543fc9a962321001eb97807a32df39b9f29674c8d9d45ee6e27feabf2cf8a1c583278a17379ffa0fa5fe8e125ed338bd1a7bc646a505283) (by decide +kernel),
   zZa (481, 37656185779839336) 32 (zZb 32 0xd7ee1b1db70d5ddb8ce8c17f4a37ca3d028e63bf4181a0d9c3367a934497037da407704e7f6f0f2f9dce8bffff2c3f382755e69994fda8421bb259aa4d47f1b790eadb58abb32e4db3bf977698940017313b7f2b3424ddb619bee39bb1) (by decide +kernel),
   zZa (483, 61956006718858265) 32 (zZb 32 0xf884874457e1f427e97e87e13c583b288a4b38143f8aacefc44f73d41a93de958d37cd4784f921b993869bf3e4ed5789bcf2fe35db6e0ccbcc792363d41b281f89ab1fa8b15b680b6b02dc16bfccd36b8f0e03f9722fdaf38964ad8) (by decide +kernel),
   zZa (486, 50968342770954799) 32 (zZb 32 0xfa8a0573aa9206298921c1a5431cd82c6a606269c09232738431857bf0d3b0197959012c186cc116a501d050ba0f583f21a4ff247e01621d5d84b8280e15a6e5bfd0480af9388d837b6d4677323ef9d62900db84853a962532) (by decide +kernel),
   zZa (489, 41929299552916902) 32 (zZb 32 0x3e030c1ed8546ffc2be8d962126ef2f32a02fc25e24b5eafffdbade530a0bc0e5b6c1d04b75cede19570042467c8d78f36707ca5018d7ad0b59caafe8dceb5dc843a737e175450a3f785b78a2c1abcbddedd9291ed84272acbff88b1f) (by decide +kernel),
   zZa (491, 68986593066161151) 32 (zZb 32 0xdeaa9597cb37fb7ae28a020fb34adef64b855c8b73bc6b7d4652088b786aeee3fe5271dfc146c87fb8edb0001160d3d0adbedae95bc8d62e6eb1dff331eee29429fe1a146d9b39143547eb8fbcfe8bb87ca2dc3bbffd45eedba7471) (by decide +kernel),
   zZa (494, 56752081165460744) 32 (zZb 32 0x3c27f80341f3ff40201f0f54c7413883b0e34de3a6409e5f75d7487acdbdd24c85e8b04233e3a90afe7365cf6bd5197b7cfc43644f73c1bcb139ef8bb97c54b9128aae6bd3b71519028df577d46366733a2515b0c6ce238d42e52) (by decide +kernel),
   zZa (497, 46687313773013223) 32 (zZb 32 0xf1f5ac612b5affbe383631a41f9ac47d80ec79b41fed79a2d9f992185b2e8a96c7f42af54dd77f38ceab7a1f026667e0656b777fe036747d88f85205a865ea32ffccb3605050816d18f7954ed87fb7fd0d4f1fb484e6da39c684c165d) (by decide +kernel),
   zZa (500, 38407494889656248) 32 (zZb 32 0x3c19a65673a9df829688fb060bf8fd3bb075254ffff52c26a8dbc8b5a31f9b4680ccfbeefc36fec4a4246647759e116161e0b2da33d4191402c29200dd8590f759cf77d94a16bae96f7c30b7aa6183fe09112fc8e1fb6158572ec321778) (by decide +kernel),
   zZa (502, 63192141268647888) 32 (zZb 32 0xc0b6f9e3d3b55f86bf9e4b9efe9a4ee2b50db163f421b95113ee545c930444cc729e2bef38210779f5793419b4dad56d34f18958e88ee62105bcd92e307ff7f4e39b66b4380e541b29fada099db537e5ce42ea5b44c35e313c86d) (by decide +kernel),
   zZa (505, 51985253523944315) 32 (zZb 32 0x1fae5b8fadee1d6777de5906de12eedf6428b13e5fb8583fbb6ff027ad6ca0d4036fd1ee9545b0ce3f3f600d019b31fe2d692efff2909d7cc80d5d550612433bf41a5778159008e7c1b92c3feedd16edcbc46c032f9420b889c4dfe7f9) (by decide +kernel),
   zZa (508, 42765865022041352) 32 (zZb 32 0x1e7dab90d3ba6debf4cb8113e752a475736f3cc986441c9ff2757073f46ce65cc63d255798ad334e11a6e2999f06b3bcfe6fb0e6cf9bec4273992a65e72fb819dfba41914ada563e592d9e0c19ffeedc33a6d7f5ecc09ff23956ff97515) (by decide +kernel),
   zZa (510, 70363000547494229) 32 (zZb 32 0x702970600fb37c9e7e4aa5289bc53fff030697fded28f2c7e0123d8240ccbe51e1317623542900f45726ce6cd69381f4ded5d2b923f6f19376c99f7d84c49b0d70d5d139f89cb97fe5ed6fb42b67f9e4cf3c5e7d258d97f6dcd4e17705ef74) (by decide +kernel),
   zZa (513, 57884387975023685) 32 (zZb 32 0xed789e7fe6367c098c9f91effe2cf6090eff295c98b69c3e0854ecb18673aa896d645007ebadcf481ff4404d5413c9ff8e60162ba41372cd194892e8590ffeb89a2b173e7cd26dbb2f315dd92e9dd251faf1f88095361d2cf9b9038a3bb) (by decide +kernel),
   zZa (516, 47618810243622970) 32 (zZb 32 0x1f828aabf8fae2c629b5ffec495ed3088fe0765d2a34cfeb5f3f8705d32f38cc86ead6d9d1970ccf7cec199e79fca75fa3790cc830a3890efff263e292760bf1a70fff5cd20ef6441dabb9d2fd0b32fd5439ac12fbb436fd7ffffff2cd3af08) (by decide +kernel),
   zZa (519, 39173793976997545) 32 (zZb 32 0xfc1969bfabe108d61ebd42e9b31cb9065233ea0d33fd0b9af3739d6203c4a13340a60314aaa4ffce0d39fffeb8dfda82dcbbec2aba01fda1deeee4811538f76ad1d17c31f2ebb98ff2e92f7a999178f2fb46da7099092cb5c2e71b4508e4) (by decide +kernel),
   zZa (521, 64452938941613235) 32 (zZb 32 0x2e2c4af0a2fd51bc09c62536848b441d144b4fb54ed58c5c4ea1ce83d8492ffb870f3fe5a515001b9f72a2f13e4fba508a63bfdf49770c9bef7fb5088fcb49affafc9cb1f3868e99b7353b34320d7b01dcc5db2da5e8e6751a3d670b) (by decide +kernel),
   zZa (524, 53022453488301604) 32 (zZb 32 0xffa85c3be90ff79ca0efffa599e0b7db1e5f37af2b4e3ff54ec2f342eeb30ee3fffcd53b5b53cd6eec7dfd99609708a71718d51f481c41cd18a487701db4774d7a74a7ece074c3a3e396c78c1e34c34c53db96251ff406a0ea6a24e15bb4e5c6b) (by decide +kernel),
   zZa (527, 43619121487476101) 32 (zZb 32 0x2f2f74e1bc2370c9976c61e928bf3a39423ee4874c8f419fe005b7940353cad67ffe61155c3256b9b87b3e8037ac9017d193977cdd4b15e66d55099074427b0da2fb1f260cb5fb6fb01213502680d30fef86204313e53e7ffffe7a2eef32655) (by decide +kernel),
   zZa (529, 71766869851051988) 32 (zZb 32 0x3ff4b30dfe3e8e3fbf2f6ad8f7cd45805826267f187f3c22a48b671bf409750c2157292acbaddbbda6307ffcefde5fa86fcff4bb6176d94ebad41b59888cdd961a7c78e175de2f63a7f9126d1bf01fe2953c2c676afdca7511af44563130cb) (by decide +kernel),
   zZa (532, 59039286356290314) 32 (zZb 32 0xfc173c3cbf827f2d293e2a0ecf71ae6e0ccd0c4a331cc24a3f8c455720ab4afedc3c8c360ef0eaea9e19992b637b108f946febe844bcfb5c88c731095649e1babd01836f138738722f290cd0e04585e4dff0a2753bfddabeae021db65a7) (by decide +kernel),
   zZa (535, 48568891755963263) 32 (zZb 32 0x1c0aca1c571f80ff0cfe14039fffda3f6b6d1cb8712205e99e89442f36ee7e0bd02f0bddf6fcd51d96735d9c777fffff90bd4df59a901fcc7ffdc85352f5fd372dea479c54538af72a90d149f99ad85fadf067feb812bffe2a114b667831b4f1e0b7) (by decide +kernel),
   zZa (538, 39955382119064933) 32 (zZb 32 0x1e3d0fe43ef617265ac575bfe9fb0de28e37de810fa5167ae1e4bfffffecdc1dd93035b050685f06b9f4947ec12f9cb065dfaa85577c53c7c4f0d928eaedc5f0dff47728791c95bf9329c51175fcc7ff5ec8309d4a14df48b2f5f8414226d2f4741b) (by decide +kernel),
   zZa (540, 65738891811731924) 32 (zZb 32 0x3473780989c7ff358b046ebfdfbe4e3fc7bcbd27550f96a67fe1b10efae5a4f8d6362c0460c7d5f7db0543ff9b4083b6f428b6eb7f2e2b27ee7fe8bbd69da9269ff5bebfd8d33b5ae947ff9aee1fceccfab7d9cf6cd007986a5c320732b4e9f83969) (by decide +kernel),
   zZa (543, 54080347470541624) 32 (zZb 32 0x4f84fdffa25f40c76d1ef68c780cb72c2cfadd0813feb43ec53c34e28239fb5724bf31818c99c31f6d1a19a8f00e528ec840ec657b7fa60dabc4ea13e1b2e6bb1de8ac35827874346127d886c5534fb3c1c1143b6312becffee590fc4bab) (by decide +kernel),
   zZa (546, 44489401964828551) 32 (zZb 32 0x7ca04442c5be6e48565a65ac6171dc6a843ff7727a75b77fa807c65ee2efd468cdf28087639463acd49bffcc6df25390509d0952ebd317f2fb1ad57fe4af409aff201cd6afd43c9630c7362927fcfc32191606b693e5628be92b5e3af504) (by decide +kernel),
   zZa (549, 36599374444963555) 32 (zZb 32 0x3fba5993c4ec7c99a3af9c3fe9f7b45abde18a33f3ffc209bbff6b39dd6bde7f06cd7662908f14f2457036d277cf787223f9495cd77a1db695ffbacabf8bdfadd7da4211a5b175b35b309c8cbc6a2207e30f39ea6b5f02b8f7465b1dcd79) (by decide +kernel),
   zZa (551, 60217227052034322) 32 (zZb 32 0xfc0365ff11ea9519edf2e5c227134f811bfbffd4087997741c9c747e848d75b865fe2705ad258d7713fd0d8d6174887e6a5fcc1a42b549bcdee968504cbfff6eb81f6e6437b4f59be53f64d6f49541bc0e9a78b9fdf23b4815b036f27f43fc4) (by decide +kernel),
   zZa (554, 49537929115278145) 32 (zZb 32 0x1e4deb6f59ba6e5f734ff6f1850d7f5f8db6effe3e6b1bdbdb617e10fff533ffffa1927b4a76246ddd291cf3f968afb905d4b5863d041ce7f68e8154a80c41fa51abd915fc02e848008671c3c7d1224556ba0120eef17af9ce3f98b37bdbd36) (by decide +kernel),
   zZa (557, 40752564360191982) 32 (zZb 32 0x363a19d4ba63079605c77d5f07fa8f443f29ad2ba3c2b9d834070e7144096e9eeac5bf67f537f5b05f898f80c767e4b637c3c3c093903fffa31c8bd02504762a50ce8d080b5ffa6e8d3ffecf5d6dc774df6b5452391ef20a3f456ddd05702) (by decide +kernel),
   zZa (559, 67050501770748666) 32 (zZb 32 0x377af0425ee5ffea9e83d2fdcfd1ee7db2d8f7809821f763c0bfa4946943d7d734d76a26a6d6257f2f90dfcbef9868e3197cc659d5541707affa5fe60569822a7fb3fe58a8941f0038449643d8a3bb70f22a7dc1ec5f47b556b58a24ec0) (by decide +kernel),
   zZa (562, 55159348353802477) 32 (zZb 32 0x3ffa9b55e26886732a334b4261695eb7f437da9d95d0f295fe918372d61259346ca6935ff9bf65debdc12db1e0118c3358b17f8f5d5b18d34ff08ace7f796cd783137ffd8ffe9dbc59e00e3af060f5ff14d89d8d400b1f64ccdb99ebeccbff0cafd) (by decide +kernel),
   zZa (565, 45377046113970638) 32 (zZb 32 0xcafac7eca256ea1d6c8158a3490e6ff8e514669e7ded1005f325e97c15f49c12107c0bc69981b6b8fa33ff2e9554e802d0075e332f4093e013453776e230734de30bb7b7417dce182c8fffb1c9df3c1b8433cebffc6893b962903fec372f8ccb7) (by decide +kernel),
   zZa (568, 37329598254535447) 32 (zZb 32 0x1c743a384fb6a27da5d6e49bfa2d37b4c9ffeb6ccdc0c4a9829c8a9476fcded5b564f0e0729bffeaa1baffde543df8d0a999d801ff4e3f8703b4a65980f9270daa29a523336d300bd7976f7cecea1e794288cbb633e0ef41a64135f8873f482) (by decide +kernel),
   zZa (570, 61418669798164180) 32 (zZb 32 0x3ff01fe40ecc01a762fd2de4dfbe9c470542c7f16a6de6dd10a3807225201ff4f8467fda0cbbe653151fae97ffc7da51f2c7007fcfe0906db3df98c1ee5e3d4d313a96285dfcb387dff19e9d15cd6902ebfeae1f9d00c5d2081d102883df6af9f57585) (by decide +kernel),
   zZa (573, 50526300525047931) 32 (zZb 32 0x2494e4ff1abdf37e6fbbd89adaaf40c95cddddc7d9a8c23fd346f986a3961cf90f2094f4b4ee1fff941e12af559c6247bea8f7affa33d43a662dbfbac6a3d496c7bd96b42ad78a3fe9f9d83429a61f1bca6fd358c22071dd4de5be92aa6c496b) (by decide +kernel),
   zZa (576, 41565651830899238) 32 (zZb 32 0xffef30dd80726d57c2f9c45c750fc56a5d2afef5165d05dc3ace1e7ecdfc7bc5f872d5a9555bf3fe9001bd28ba5ff18d8f8a903796724a98d59ffeebf3afffc6b129fb714a7823abf1d7d7fb45893fff9462db7266e5fa4c9a521338c7602e770bff455c) (by decide +kernel),
   zZa (578, 68388280724057545) 32 (zZb 32 0x1014fe7e228d1411505e9d93a941d8007e110559fd3a25dd182f0e4f653d5ef7a2ff40ea35c3b313fe60169ff30f26fe60b196e7dd87cc2ffa5dc37fcf15d5cb4ab521afbffdfecfcc2c3202099f73f1634a1bff727982b667f89451756c47) (by decide +kernel),
   zZa (581, 56259877258988712) 32 (zZb 32 0x3fe1e52470373ffe9dadef50f9ebf7d9f59a143133b7f7e61e7fe8ab1a9f3bb7f9b7893ffff695101666eff802732f01098f06cffff5bd2866542bc012b3a11147fe7b071efe2af236fcdefda1ea8ec2ed6a5adb026ddb8ce003d71f06267f01dc7f9ae4c) (by decide +kernel),
   zZa (584, 46282400371603935) 32 (zZb 32 0x2e3514bffb0494983a87213f2f1c57900fbffcd8047fd8e257eff7a312f46caf8cbffb7ccb69b632a1acc3fdf75a7a4f78bfff02913665f43d9ab67f798602df7ee5ce82c8e5b3cae901d3424bfc5a397819034687bf80d20ff5322ca3a26bfa621) (by decide +kernel),
   zZa (587, 38074391351701792) 32 (zZb 32 0xf7c3346ea284e990a9ed3049d08faa5aade215827fcce459424cd49eb25fffffffc6003fb62d51ef71feaa2e9faf39cbb91f8b5244c129953ffcff9870e3ab0e842efd691b618edef0149e19cac8d39c0f6a9b2d107ed0c475e5b1af1340999) (by decide +kernel),
   zZa (589, 62644083503152397) 32 (zZb 32 0x7b0a34ffcfaf424776efdd3e0df4db76caa8d9c395f1d12d3172b0c994ef85ac22116bf84586ff6901f7e1ae7af7cd5587837b90ab02cc1bcf93bae359188fd25babfffffee574acb0cb50aaad8f3f13f9fc9cd2cf1d56a3affe1af2c17534fd79dd) (by decide +kernel),
   zZa (592, 51534391734597332) 32 (zZb 32 0xde004be9fb0bfe64d075cd721dbc3ff05b54ffd3ffad63b07dd68c3c74b27fecd3a7ca42d3cd7eb3134b97a9ccbbf452507ee0718bf929bf09bd00705647e10480d4bfffffa19317c2c459d10fe5d1ef3c7e46209043cc1a2e9715af14d6c7a5339) (by decide +kernel),
   zZa (595, 42394961869324632) 32 (zZb 32 0xae07235fea6f942567bbcf02592a587b2ab05ca6f9a66a5bb536724c50a9187c4caf7db4db7f776be217baf00e48ef647af1de49fd8f375cd38d7ff5bc380625c94572bfd5bd13fb4822d5bbe3fabcf46e0d9920c7effdd94a1eeb065047) (by decide +kernel),
   zZa (597, 69752750790492397) 32 (zZb 32 0x38d5244b29d1fc0d5a9a86638b387d986797d60e03fff2f1e9499dc1d5c2f7b12330eba167b157626ab6b2bb3ff706590f8747c761e9eb31aae288c0ef6b2cfdc026036edbc49f1b660e8ff9d463e93a8beb28e9c4253389dfbbfffff98839993f) (by decide +kernel),
   zZa (600, 57382363709129646) 32 (zZb 32 0x1f46dc87c6b145959a696d06810e3eabdec7cb3475fbe0b27ffffae528f623fb34fcf3fff3274af0b668cba4ffa8746a29cc42fd29fff642685b60b3f7b573107c43c11c7befd8bcff0836a7557f1fe39b3fc4dedf7d0ca78dce7fff3ba576f006051c41) (by decide +kernel),
   zZa (603, 47205818086469688) 32 (zZb 32 0x7fd2a29ee7411fff1ff3978da0b3fff63d0c7f90aedfccec11ef41fde2fee0a97303fc4a52e227ef4ec0140a13dfc4f8a7ffe93881ffe9fea3fef33ffffffffc77607fffef141dfab4673a72f738ce93d497affff1e5827e30758a579dd685c0876f6ce5391e093b4d3d90) (by decide +kernel),
   zZa (606, 38834044420138234) 32 (zZb 32 0x3b9da5bfffb0fcc3f4930b03ffe60ec3bfd5bec034db3ede2a2618e6693e11f5507ecff78f1a6836ed34ec2237f19a7861c2ff8f573ff21f8c5de7ba09866fc9631b64b6cfba5303ffab76970ae94616d4cffef021bfc14564ef70bfa7cee04518) (by decide +kernel),
   zZa (608, 63893946431044777) 32 (zZb 32 0x3fb3e4e56e2634a5b5f2445dd65e3fffff46989d76db0781bc9f7af395584ae44d242783679b39fd2d0b68fa8cd9042ffe4095ecc7adff99287556d7dcb6c53f5a187a4ae57a06f0b1ae8a7ff76c0efdfc86934ef0c4fe73fee9fc6f91b2dff4564e) (by decide +kernel),
   zZa (611, 52562596189648790) 32 (zZb 32 0xc4a833125b87f52d5cd47b81f9ac277e901cdfffcae1a89cc8195a373830c7ffc983ff182dc7b912ab07a37fffaa3e5266f61bf4ed898ef281e4bff9528fa9ffc1899337fffff6c5f97ffde8d3bfe4813a9e3d07756e429919fff353982214b7f663d1170f2) (by decide +kernel),
   zZa (614, 43240818145076733) 32 (zZb 32 0x1df541ffebc49cd347e3eca3b1029b17ffff7d557fd91121dde27dd4ffb1e35b51fc13425e8d92342334fca9c436eda27fff082407ab3b594c29ba4be23fe7fef5fe63ea87e8377ca9200d10512ee7f50d63b49c637f8feb5ffa2114e1b62ef4583a78e205) (by decide +kernel),
   zZa (616, 71144444506103477) 32 (zZb 32 0x427057e1a9abe3bc29ffff0ec537f8b0bd3f882477ff9fe2dfff9caabf8e040bcf6651fc3e2ebfafa7b646f73fffffff05be66fe475febe2379cdc71b26d172c406f96989a6e9bffff9d20ffff926a4333c49fffff01b0f731e4d705fe817afc183795c62b56c49811b536) (by decide +kernel),
   zZa (619, 58527245797016994) 32 (zZb 32 0x70379b7f000dbfff4cb88e9dce2fb128779a731369aa06f52aae945a3d7d4566f0400f032fdab4a5dc75a28e926ffef1dd7b8efe2ad5e0a07bb7f4bc267ffffff790f1f44100daa0e980f365aab57fffcfb3352e8f81bcd8b9509dff92ae4e9d36cfd8c43) (by decide +kernel),
   zZa (622, 48147659657256519) 32 (zZb 32 0xfc7549b1aad777cc12ff3fe388431a2a46b26e5a4fffffd7d0b9d89f379ad5c7e6e5649fd2870f77243b64fc744119c898d72252addfcfaf014fefed8083f1bc413e739dc2fe7d01cfff10fa73b89637b13f72b97be6dc13c61e944b2a014b80) (by decide +kernel),
   zZa (625, 39608853943186243) 32 (zZb 32 0x2d2ff42e42f7fc4c185c49e0f951ef3a0cc7ab8a94ff90a2e7c6c525ffd611abf978533ff2a87a7e3a437db730beb2d1af28351be8f47fd81ece754a4fcd9b1beea960158b5d841cdf9552b6044e1a52b6e5a6e4fffe50640bc9dd510fc70a34b7f57579) (by decide +kernel),
   zZa (627, 65168746388121121) 32 (zZb 32 0x1ccfd5ffdf8fcffba218ffa6a45bffeec2f7fffbb103bfebd5f4ffff45ec7bb1757fc695658fbfd3feef1c4f080c27ffff5d6f97ffff480d37f2bd237fdd6e83fa753939037339f61f7f743d2783422bd4379fec7e56ff7bbac7f6a33eff95a703fffc3eb8e81e3ae1be9ca5cd5331a0a) (by decide +kernel),
   zZa (630, 53611315185879523) 32 (zZb 32 0x1fe7d3caf908e3be6e3f4f6103effe8d767f237bd5c50c3dd93076e9262b4eefffe8a249fff50638307301bea2e4dc9dacca4ff42e9dee072926476ec3b273806d7fc70a7c04b62b54b75eb9c3ffb9d25fe110f7fcdaaf9bc3e17fffe2720e80914310a49) (by decide +kernel),
   zZa (633, 44103550785559030) 32 (zZb 32 0x3f91f417ffce3049fffe86835c1bccdf4568479f6d8ff6d725fffa74d1febc834ff5945cf9c7504e9627ca6b8f29107e9dcaae57513f96ef67ffb92443fcdf5e9fc392affc07623e43daedd7ab8cfb5dfffffd0a1533b061dd38afcd2e93fd0d731a58bcffdf7a93fa506) (by decide +kernel),
   zZa (636, 36281952515999890) 32 (zZb 32 0x3fff2d8237412777ff8b5c87ccb91f34e2dec0c8471d3fffaabe7183623f2fa59693499fd4e2c83ad6bffffdc4d0fc5586aae516fff0055c71b786fe596c7fde418dffee9770fb69239d6409ffd6b5aa70a55ffb36b3ef51edff34c8f791fa82b146f556de5308f) (by decide +kernel),
   zZa (638, 59694970356187158) 32 (zZb 32 0x3fdfc9b174c407fe92bc0789cd7e89e63fff9a4a9f6c1d278619a7ffd6faeaa08aad476fdcbccfed4cb6203a07ffe5a0b5fffeba182fffdd48788d532b060cb2fa957ff327cf7dd0560ec095f197c01792bbf845d73d37065fff3e89dffea2ba0fd7c87fe13f2fb0350) (by decide +kernel),
   zZa (641, 49108292673259650) 32 (zZb 32 0x1c25f119a80c3677e57f95144f3cdc5503e13e6c1f863d5bfd2abd7405f7fffff25072ffa011a79559f7dfd92be20a77050a3fd510c3f9dbe4fad9e93ffa71bc25d65cfc686dbfff9b5e3ff6f6767fffc01d282efad572d679b4d567a4d4971dc3b0dcbff07dcd) (by decide +kernel),
   zZa (644, 40399122319566937) 32 (zZb 32 0xfffffff5be827e7e3fe93ab2fe111c1ffdcbb44231293c60a099e945161dfded0ceeca5df8dab1bff9908f639a3aff83d67bf5abbd52f52bf064e90599a9be447e514edff816c82c78b6f45e837ed08d2fd6b5012dc239b7a3b3851d4313ffe26b20ff10cab) (by decide +kernel),
   zZa (646, 66468980913279986) 32 (zZb 32 0x6e525f596a67fef8525d369b7be74ffff48f6bfcb0c47f43d50f86ee078820a629d87284fbff20703fffe8408afec3245faffb5561f15ffc2239f69cecfffeef2ce686f8df60fff458e1fffeed853b1ccd3fffff0fca27fc67737809b23ff9c224bfffab4a6760dbbfff031e5) (by decide +kernel),
   zZa (649, 54680958025542323) 32 (zZb 32 0x19fcbf701d94f753f1ff70947b1ba97ff4b5bf7ffd3b5a3fab3b3652e58cdcebbabb0e80db8a46b8bcdba180dc94fff5196bfb413a3e001d3fffdee9c95644ef058b85343befb753959b2d8002b81dcb3ffdff1b3fffed4917bff35fa4d147ffffc18229ffc454b) (by decide +kernel),
   zZa (652, 44983496504814637) 32 (zZb 32 0x3fff9cbabaa350051fcc52ce63485b37d81923f90e0bffe58c9eb6af736c9c1e00ae87d30afe6724c4a7637c19637fee90af13012f6f6c17fe6b000f9ff0162a521ffffffc8c175c4625de55455fd7e6ade557a7da6cd7802c7a73d47e986aec49e2cc72d) (by decide +kernel),
   zZa (655, 37005843183169094) 32 (zZb 32 0x7fea2b06fe1d0373d4df7f43a547ff27a5fad55de505b6e7bcabf5c84e662efafd54dffefda71ffe28c4aff436a974669affffbf4fc3dbfb63e9e03e9fa9702cf49dfca79ed5d2effffeedffdf4fea50e740bfa2cbf390dabbf75dfaddbf7dfcadcdb380067f550f) (by decide +kernel),
   zZa (657, 60885993135314883) 32 (zZb 32 0x1fff437c57ba1f5fffda3791ff01682ffffee7026ffff1ea9affbaeec3fd653f5ffffffffaff5a226407ff9a660ffffffef53eafa7b7a3ffff854d5fc98d8613bde9ba259474167e4d3fffe92c60ffcca72df588727f9ea93b31bc37fffff29b80ffffb66b6be982dfea8b26fb3b5406631dffb990e2a790) (by decide +kernel),
   zZa (660, 50088092057846513) 32 (zZb 32 0x79c15a211939f0463da74937ffffffe49eacfe518c7fc6c5833c325fb14943ff841aa3f3f856fbdc8abfffff3344d7db185dc055f788d8efe498e8acede9399cbc584d9f05cdcfff14580fb7241ff69b291e9c3bfeb91e2e91592fdb55f3fd2d2c9dc26149bd3cfffbb091) (by decide +kernel),
   zZa (663, 41205157981403634) 32 (zZb 32 0x1cdd05ff3e90eb6a3b7fe584d6ffffd257e9e3efdcfff69f82f801b63beff73fc67087fe601705592265785bfc15e6ffbd1193b19a2bfffe91fbbfe593b909902d16090aacccfc6335e2be02fffffcc129dc25d6dc24eb3fd4f911ffff430a6734396f5954f660706ff6a851) (by decide +kernel),
   zZa (665, 67795157472222142) 32 (zZb 32 0x3f64ecc19646be4709cd351e1e6df21d3f125fffec1125dde039ffaaa22a7db709f3287fc31bc1e886e3e2264ddb2f878c3e8fc12ed8c5b04fffff09576c60df1ffdd564172731fa658750152ba8268fcd481c044701226affe02d76d24e7dffdc0cab23f88) (by decide +kernel),
   zZa (668, 55771942177211262) 32 (zZb 32 0x70f2d2fd27862e340ffc629f3783c0e7a566137f5e59d23fffb29decedcadfa999e7ef04edfebd90b5439d7fffd7f3fce6f64f165fa7b0f1878fa017e05d0dfda8329d96c4bd16eedf21a699633de4823cf715237f0ced67d78c9ba2f6d66d21c98315) (by decide +kernel),
   zZa (671, 45880998734941687) 32 (zZb 32 0x3ffcba137267c374850c7e15e29ffed369551f10934e59f08839b03673cc646d1819e0df73ffe50e80ff6901d620febfe9502de8b7d9dfa27df283633d922faa1a5e226756a1ec7f16e9c7390c454d5e1ff86883fbf254bfbd59ebefd1bdf78a80718638) (by decide +kernel),
   zZa (674, 37744176780271119) 32 (zZb 32 0xfff169d97fad81c20ac8ffc56fa5feb5f3eea8172eb1bdb46adf7b098a7f827843f9bc237f29ad4f07fa58966ebfff8f5633fffefe5b1c51e23ff89342745d7dfdfbf1ffff058d7f48f1dfe4cfc4ecfb71ffffa6b7af6988f6b20dfffffead1dfe87febfef2154ffc47e179f8b) (by decide +kernel),
   zZa (676, 62100778976086432) 32 (zZb 32 0x3fdfee8a41a72fc07f41b55ca73f80a7e2dbef99575b60d3fbb7808179dc5f930ffffab68e7f874cbbe16165866813edb221ad556be4d777fff7d4b8784a39fffcb945dfcce6f5f992c9b6fafed6c8a5f281d2c630f9a05987ffc50b47ffffff2432778ea957f3829) (by decide +kernel),
   zZa (679, 51087440214784797) 32 (zZb 32 0x1fe08898d7b96692747f8f779bb209f85c9484bfe5b76b2bfffb04007e8e38ef5e70e49ec48ebea6f970827ffffff4f09e7d9c2c1803925ad05fff9b545bffdd7081b7e2affe74a5dfffc8bfd7ffb41c3b538e90a49d33aa77354a7ff6ca9d7fffd88178715cbe9930) (by decide +kernel),
   zZa (682, 42027275514599150) 32 (zZb 32 0x48648df1d4b16e2ce9c7d69b88112fa154bfd7d660c3c88fa7c54be4503a74374f8dd6dbff9e831ee9194fd77f1ffedbe6dfffe37d1b99301b8f670fcb0e4d225df6b55b2fffca8ef8c0e02ffb737e3fb7e39bffffffbc863bb247a7dffa0bfffdc07eea0874c0d15) (by decide +kernel),
   zZa (684, 69147793655508194) 32 (zZb 32 0x1faa42b38c13ba92671fffffe3f96e84dc7ffff6107bbb0997df639bfaf948b93c8a24c836c60e4dfdaea63ff9e716d1400a65652fffc96e99fffffe4ddcd5545241702ff8dd1dbff0a42bebafe3fffffffe73b8ca9430638be5eab0b1ff7058462c0fdfffb24207e51f6c0f468) (by decide +kernel),
   zZa (687, 56884693438714615) 32 (zZb 32 0x1fffa9aea1001a59804dfd11339ffffa84e5ffffd04734943847b2d67f0d9e9ed8b4bffce034ce29e9eaa8f1fd1415b66757d9d26d5548d7fe15e86ba1dabfffd11ebe8f153ff19df94adac9fe15062fff587c9619283ff558710c65be251645460cd14391387ce) (by decide +kernel),
   zZa (690, 46796407760130724) 32 (zZb 32 0xff027647d59ac3f62091fffd49c5bc0fad9ff84b8cfa0f2f7f8fc2c284af4ffffffe59495cc2bb1d2f093fe9cd12fd4392b949297ffffd294ebf8de813cfcd8e9484c6d81b9fffd7fa3bf13f8c369fffffffe14d13ffc54e7a67919ea78c6eedadaff7c397ff1650fa29741694b) (by decide +kernel),
   zZa (693, 38497241469917408) 32 (zZb 32 0x9a9a6be583e7d0a0c372b4aebbf7ff4b10b7f505d37fffffe584acffff7a1227df48f134632ef091d9b46f71ffa268e93e8d775923c9dfffcd57b1fec93ccfae74eb0135bffffd55e29ffffe899749e52bbc6f9ade4e04af6cffd4c4702a8184c77fca9124a6fd8e) (by decide +kernel),
   zZa (695, 63339801994621674) 32 (zZb 32 0x7f5b3afdac7178ee24bfff050587b1671181757ffffff9acd97ec1a1c9d78c3fffd8ac3bf788157ffcc0983ffff84edb3fffeeb047ffecd970fffffffff3977ba1a117b4662ffc0a819eaa1ccaaf947ecb49afadce0bc7811414420a64587ff1996bf426907ff85ab1bddfe95fffb40d0ff1cf76) (by decide +kernel),
   zZa (698, 52106727177489983) 32 (zZb 32 0x7fff997b13ffa1a39f1718994953fff1eb5871cce57e9ed71cfce512172c638c16fffffd3e77b6c55bb033b7fb5fe3bfffd13355bc34ababd3affff930461afbf2b08c8d84cc1ff1b0c46da01bffe8f13dfffbbe0c507057cdf27209c80f94e976adbc156e92f0ab84) (by decide +kernel),
   zZa (701, 42865795781614845) 32 (zZb 32 0x7ff36436335893ffff99806368740ffffffff871e5b2ff15df96e5ffe11e78dffaabffdc6615fff3ad0c7c432a9fffb2c75671468e19920a273c7f848db2ca9cf6cb5a7e1e2d19b398fc9b70b4a826fff991bb389461fffff8b32aff59bd8c83861fcb13e7fffed8cdbe4d34effddf1d) (by decide +kernel),
   zZa (703, 70527417380567923) 32 (zZb 32 0x3f8c7687af0ff3fffda2cf9fff7d1d845e21fffb58e5abcde9fed30eefa2daa6688f61514ff30eb0f604a2dff63c34a4dbf9375c7687fed2723f39cb27ae6aa3b36e24826bbffffe55ed0ea3e9cff8335d7fcee3834f11b7fd12a39f1d6d07fc96455fffc3bd898e3be) (by decide +kernel),
   zZa (706, 58019646103318522) 32 (zZb 32 0x3d93e8dfd8fa6062ad7dd8c0bf2d644fff288daff525c409c902b95dffaf050fe8b1b229c42ea63abfec1601e69bd5b96142dbcb3fe006bef805abbfbde16f25332e21e6be9e395fff750a0c04343faa253ffffffa796c7acc993f86f86bffffb30503ff0d440707bc6) (by decide +kernel),
   zZa (709, 47730080853376304) 32 (zZb 32 0xff47f8a7f834d74c613cc5c41ffffffe88603ffff59650c2ebe5fb376affeb22f9b612e7ffffffd60f4df73a167f5d06dfdcedb3ff44da75d3a91ffe2f8e7fff393f9c8874a204b4fee4758fd8380dff44b71fffff6ffb33cea9ffffff3a08dfb987bbff9523d41605dfffffcfbb25fe355754829a) (by decide +kernel),
   zZa (712, 39265331164085408) 32 (zZb 32 0x7bbb48a58801fedabdb9b267945133ffaef207ffd529cdff8d31e6b8d43ffff0fec3fd07d4ffe4129cab70dbff869bcb91288b6f3fae62098d2f67925f73782c146996c6561b57938e0b871a2bf603cd577aa3899227fffffff87e267ffffec4981be588fe11437ffbfd76) (by decide +kernel),
   zZa (714, 64603545766515755) 32 (zZb 32 0xf810d3b35c907417cb7c67c2dea3df2fd25313ffffe2ca2be38a3acdfc67e4035dfffffff822b53ffda3f3bd7e6d9d2967ca8c61ff40300ffc97a6dfe3beb0ffed71d3ff5fdb3fc3fa5df70dd1ffc34fe7fcc6279328b5fffe5443effdde209fabbb87c18875fe3f8c8ff4f0cff770cb) (by decide +kernel),
   zZa (717, 53146350761250613) 32 (zZb 32 0x5ef1edc0a465ffc96813dc9821452657e022a7e8b27d07ca7660f83ffffd4fc15fffe607cffd812358281e3fff3a35affeddc64ffff905639d1267ff306a77ffac3fbfcbfb6dffffeef7e6ffff8d0eac2a269ff6496d7fd5f93dffaf0457fffd55347fffff2b531721630fffe2c02bfb07c33f2f3a) (by decide +kernel),
   zZa (720, 43721046046699339) 32 (zZb 32 0x1ff5e69caa6cc528a074c5977ffffffff1fc667ffffff46a2f7f1f919ff3159f7e0e4c4ffffcbf9a3ffff4ae367f38a6effc28383e7160489ec97ce0dfcaddb4f925533ff66624ff30ad0fffd81a69f1b027fcd346740c814c7b65e0a52fa5d52f6f5edf0111dea1da9fff58d4d7f511c2) (by decide +kernel),
   zZa (722, 71934567097740005) 32 (zZb 32 0x7fd024ec1c6d283021f5644e248d4489b7bfffffffffffffffcb5a6dffffffda9bb9ffffd104a2943b9ff53371fb3120825804fe0d71cf2ef16840ffed85ccffcf91434b1ea7f4f21def8f43eae5b8fffb7e493ff4493723c8dfbd9aa681a91ffe09e71e7c751fffffffbafc93fff9cba77871e4) (by decide +kernel),
   zZa (725, 59177243129226401) 32 (zZb 32 0xff08f65472dbffffffbccbabee5748fed0349ff9d8de6a348ffdd9ffecc3b3ac7b0204f4afa14ff7ee91e6fffe9c809c30bc7fffffc78f3baedfb7fffffffee634f9359cf22cfa4befa4b3b85ffeeb47ecaf29df25eab1322e1ba5ebf80455bffec3bf7f991204e24aff5c8bc) (by decide +kernel),
   zZa (728, 48682382415916354) 32 (zZb 32 0x6b4c0e9515a3502b27fffb39e77fdf25ac0d772ffdf91b1bb73092e7a4fee68f881181897af52d1664a5edffff677f57eab746fe877aafac68307afd46d7fffffffad81e7ccb575ffffc89c3305319fffa52fe7fffffffff445027fe7b95af78c2476b155fda2211ff14df17e791c) (by decide +kernel),
   zZa (731, 40048745638828875) 32 (zZb 32 0x3fe20f48869100594f3fff96ea6fec73c0fff91fa98d475bc15f43c9e629d87889454a17f5f8527fc77d1ded8309e9ed24652f6e1b0d1ffd3681b9674abfffaddefff67745491e0f2f5370c0d4bffedab65fffe0243dff877463fffff926e09e7f35ff6e0e2f82de8f50103) (by decide +kernel),
   zZa (733, 65892503515572838) 32 (zZb 32 0x1e4d2f8f11bf3fe87f35fdcc731c20243e5507cffa9513bfffd1a7c3bedb907103df2a2ff7f1280be06be2fd275425d2a2ff2d077cd7b6e4fe1299d5dbfffffff1e578fffe0e25347c52ff80c49b1766f7e43760ffd17d1d8dc5db194187ffef034bfe3f648ff0d92bcdb6f) (by decide +kernel),
   zZa (736, 54206716718490769) 32 (zZb 32 0xfffa35f1bffffff23188fec7205ffe45b18bb28cbb6276f3c7474d465f1b6ce4bfbabea8f52fffd908eff9ee573f8e6497fef3036f1ccb0f8a302fffff82bdd23ec25fdbe1adea0df0c2321dfa80ed7b6fb73fa4aa7f4cec0f259fd78b8104bafbbff932845d41d3b65af) (by decide +kernel),
   zZa (739, 44593360103615753) 32 (zZb 32 0xf429912b371fc759f1ffffffffffc317aba8333aa9253ff716fc00f213fffffb5818f21b752a52c3af949f3af06ed1f1ffff7f0a87ffc308b9fdfa6c3e9172cf710407a763bbc56415ffa6fffba48f07ffec3eadfffffa70d021f47dfd8a07fff309a9ffee6b8db30cd128b963a0) (by decide +kernel),
   zZa (742, 36684896000211304) 32 (zZb 32 0x7e2de48f33c16cd78e982e087fffd56333ffff33509ffffff6f44fe09b4cff92674fffdebd03feb1614fe73eb3fffe96a8128cccf350de4de1a23251cf91c92bfdc5d0f6e092fc1bd7cd3a14bf1033fb2a97ba622c1b5505ffc39ff7fffffd1d5f5ffff941f63e0d9cdfffc230cff642d0) (by decide +kernel),
   zZa (744, 60357936312460094) 32 (zZb 32 0x1fb13a6bffff0610c7fffffffc4c60aad376ffff924fd1f3811eb2ea6ca4df1d4cf1dffad875f8b88a7c7e491272f67d6c7a7ca67e3d13a1fffcb20158a99c747f4eff42ad6fffcd1cc112a09ffffbcbd4bffd484b9ffffa8e90bfffa86267f69ea87e2e8c2fff1b07d7dac1557d21c7ffffb5522) (by decide +kernel),
   zZa (747, 49653684119453480) 32 (zZb 32 0x1ffffffe6908e365c62525f157b5ffffffffed399d80a5dbfffffcda11bfeabd4cfebc88d644b3ff376127e60b99fffffff9bcd2bfffffe94893ffffb18de9d2cddf62d3bfa8bf684b503e32729ff9c98cbfa6af3bffc00a73bda14bfff2a8df7ed38dbbf2bb304c5bffca0799f99c15bffd8e4f7ff96d7) (by decide +kernel),
   zZa (750, 40847790651276778) 1 (zZb 1 0xffffffffdfd0f) (by decide +kernel) ]

def zZan:ℕ := zZV zZaS (0, 0) 986

def zZdB:ℕ := zZbr zZbl zZan

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
theorem zZdg:zZat zZbl zZan = true := by
  decide +kernel

theorem zZdf (n:ℕ) (hlo:zZan ≤ n)
    (hhi:n < zZdB):zZbR n :=
  zZbT zZbl zZan zZdg n hlo hhi

end zZi

namespace zZdO

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
theorem zZaC :
    zZi.zZan ≤ zZcr.finish := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
theorem zZcF:2^1617 ≤ zZi.zZdB := by decide +kernel

end zZdO

theorem child2:OMA.zZJ.H2 := by
  intro n hn hu
  by_cases hl:n ≤ 10^18
  · exact P156DAG.zZek n hn hl
  by_cases hb:n < zZcr.finish
  · exact zZcr.covered P156DAG.zZds n (by omega) hb
  · exact zZi.zZdf n
      (zZdO.zZaC.trans (by omega))
      (hu.trans_le zZdO.zZcF)

theorem OMA.solution:type_of% @OMA.S_oeis_a304916.main :=
  OMA.zZJ.main child1 child2

