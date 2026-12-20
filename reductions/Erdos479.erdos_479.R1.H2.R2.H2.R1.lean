import OMAReductions.R_Erdos479_erdos_479_R1_H2_R2
import Mathlib

-- Reduction Erdos479.erdos_479.R1.H2.R2.H2.R1 of step Erdos479.erdos_479.R1.H2.R2.H2
-- Credit: @samuelmichelich
-- The base-two Bang–Zsigmondy proof is adapted from the repository proof
-- of Erdos977.erdos_977.variants.schinzel by @sebastianbachmaier.

/-!
For every positive exponent `i`, there are infinitely many `n` such that
`2 ^ n ≡ -(2 ^ i) [ZMOD n]`. In fact `n` can have exactly `i` factors of two.

Take `d` to be the largest power of two dividing `i` and set
`n = 2 ^ i * (2 ^ d + 1)`. The difference `e = n - i` is an odd multiple of `d`,
so the odd part of `n` divides `2 ^ e + 1`.

At any such `n`, a prime `p` with `orderOf (2 : ZMod p) = 2 * e` exceeds `n`.
Modulo `p` and modulo the odd part of `n`, the power `2 ^ e` is `-1`,
and `np - i` differs from `e` by a multiple of `2 * e` since `2 * e ∣ p - 1`.
Consequently the odd part of `np` divides `2 ^ (np - i) + 1` and the argument iterates.
The initial seed satisfies `n > 2 * i` and `n - i ≥ 4`, so Bang–Zsigmondy applies
throughout. The remaining positive and negative residues form the two hypotheses.
-/

open Polynomial

namespace Erdos479BangZsigmondy

lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  haveI := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  haveI : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one ha0
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2:ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1:ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q:ℤ) ^ 2 ∣ (q : ℤ) := by
      have := (dvd_sub (hsq.trans hS) key)
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

lemma le_of_prime_factors (N n e : ℕ) (hN : 1 < N) (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ N → q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ e) :
    N ≤ (Nat.maxPrimeFac n) ^ e := by
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqn, hqmax, hqe⟩ := h q hq hqN
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = q := by
    intro d hd hdN
    obtain ⟨hdn, hdmax, _⟩ := h d hd hdN
    exact le_antisymm (hqmax _ hd hdn) (hdmax _ hq hqn)
  have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
  have hf : N.factorization q = N.primeFactorsList.length := by
    conv_lhs => rw [hNe]
    simp [hq.factorization_pow]
  rw [hNe, ← hf]
  calc q ^ N.factorization q ≤ q ^ e := Nat.pow_le_pow_right hq.pos hqe
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_maxPrimeFac hn.ne' hq hqn) e

lemma norm_cyclotomic_le (m : ℕ) (hm : 0 < m) (Y : ℂ) :
    ‖eval Y (cyclotomic m ℂ)‖ ≤ (‖Y‖ + 1) ^ Nat.totient m := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y - μ‖ ≤ ‖Y‖ + ‖μ‖ := norm_sub_le _ _
    _ = ‖Y‖ + 1 := by rw [hμ.norm'_eq_one hm.ne']

lemma norm_cyclotomic_ge (m : ℕ) (hm : 0 < m) (Y : ℂ) (hY : 1 ≤ ‖Y‖) :
    (‖Y‖ - 1) ^ Nat.totient m ≤ ‖eval Y (cyclotomic m ℂ)‖ := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => sub_nonneg.2 hY)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y‖ - 1 = ‖Y‖ - ‖μ‖ := by rw [hμ.norm'_eq_one hm.ne']
    _ ≤ ‖Y - μ‖ := norm_sub_norm_le _ _

lemma eval_cyclotomic_mul_pow (R : Type*) [CommRing R] (r : ℕ) (hr : r.Prime) (a : ℕ)
    (har : r ∣ a) : ∀ (t : ℕ) (z : R),
    eval z (cyclotomic (a * r ^ t) R) = eval (z ^ (r ^ t)) (cyclotomic a R)
  | 0, z => by simp
  | t + 1, z => by
    rw [pow_succ, ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic hr (dvd_mul_of_dvd_left har _),
      expand_eval, eval_cyclotomic_mul_pow R r hr a har t, ← pow_mul]
    congr 2; ring

lemma lower_bound (r s m : ℕ) (hr : r.Prime) (hs : 1 ≤ s) (hm : 0 < m) (hrm : ¬ r ∣ m)
    (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ((‖z‖ ^ (r ^ (s - 1))) ^ r - 1) ^ Nat.totient m ≤
      ‖eval z (cyclotomic (r ^ s * m) ℂ)‖ * (‖z‖ ^ (r ^ (s - 1)) + 1) ^ Nat.totient m := by
  have hk : r ^ s * m = (m * r) * r ^ (s - 1) := by
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
    simp [pow_succ]; ring
  have h1 : eval z (cyclotomic (r ^ s * m) ℂ) =
      eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) := by
    rw [hk, eval_cyclotomic_mul_pow ℂ r hr (m * r) (dvd_mul_left r m)]
  have h2 : eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) *
      eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ) =
      eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ) := by
    rw [← eval_mul, ← cyclotomic_expand_eq_cyclotomic_mul hr hrm, expand_eval]
  have hy : ‖z ^ (r ^ (s - 1))‖ = ‖z‖ ^ (r ^ (s - 1)) := norm_pow _ _
  have hy1 : 1 ≤ ‖z ^ (r ^ (s - 1))‖ := hy ▸ one_le_pow₀ hz
  have h3 := norm_cyclotomic_ge m hm ((z ^ (r ^ (s - 1))) ^ r)
    (by rw [norm_pow]; exact one_le_pow₀ hy1)
  have h4 := norm_cyclotomic_le m hm (z ^ (r ^ (s - 1)))
  rw [norm_pow, hy] at h3
  rw [hy] at h4
  rw [h1]
  calc _ ≤ ‖eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ)‖ := h3
    _ = ‖eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ)‖ *
        ‖eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ)‖ := by rw [← h2, norm_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

lemma pow_ineq (u A c r : ℝ) (φ : ℕ) (hφ : φ ≠ 0) (hu : 0 < u + 1) (hc : 0 ≤ c)
    (hA : c * (u + 1) < A) (hr : r ≤ c ^ φ) : r * (u + 1) ^ φ < A ^ φ := by
  calc r * (u + 1) ^ φ ≤ c ^ φ * (u + 1) ^ φ := mul_le_mul_of_nonneg_right hr (pow_pos hu _).le
    _ = (c * (u + 1)) ^ φ := (mul_pow _ _ _).symm
    _ < A ^ φ := pow_lt_pow_left₀ hA (by positivity) hφ

lemma grow (u : ℝ) (hu : 14 / 5 ≤ u) : ∀ r : ℕ, 3 ≤ r → (r : ℝ) * (u + 1) < u ^ r - 1 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have h2 : 14 / 5 * u ≤ u * u := mul_le_mul_of_nonneg_right hu (by linarith)
    have h3 : 14 / 5 * (u * u) ≤ u * (u * u) := mul_le_mul_of_nonneg_right hu (by positivity)
    push_cast
    nlinarith
  | succ r hr ih =>
    have hu0 : 0 < u := by linarith
    have h1 := mul_lt_mul_of_pos_left ih hu0
    push_cast
    rw [pow_succ]
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    have h2 : (0:ℝ) ≤ (u + 1) * (u * r - r - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

lemma grow3 : ∀ r : ℕ, 4 ≤ r → 3 * r + 1 < 2 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ]; omega

lemma totient_ge_two (m : ℕ) (hm : 3 ≤ m) : 2 ≤ Nat.totient m := by
  have h1 := Nat.totient_even (by omega : 2 < m)
  have h2 : 0 < Nat.totient m := Nat.totient_pos.2 (by omega)
  obtain ⟨t, ht⟩ := h1
  omega


lemma conclude (X u A r : ℝ) (φ : ℕ) (hu : 0 < u + 1) (LB : A ^ φ ≤ X * (u + 1) ^ φ)
    (key : r * (u + 1) ^ φ < A ^ φ) : r < X :=
  lt_of_mul_lt_mul_right (lt_of_lt_of_le key LB) (pow_pos hu _).le

lemma cyc_two_complex (n : ℕ) :
    ‖eval (2:ℂ) (cyclotomic n ℂ)‖ = ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
  have := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom ℂ)
  simp only [eq_intCast, Int.cast_ofNat] at this
  rw [this, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

lemma zsigmondy (n : ℕ) (hn : 7 ≤ n) : ∃ q, q.Prime ∧ orderOf (2 : ZMod q) = n := by
  have hN1 : 1 < (eval (2:ℤ) (cyclotomic n ℤ)).natAbs := by
    have := sub_one_lt_natAbs_cyclotomic_eval (n := n) (q := 2) (by omega) (by norm_num)
    simpa using this
  have hodd : ¬ (2:ℤ) ∣ eval (2:ℤ) (cyclotomic n ℤ) := by
    have h := sub_dvd_eval_sub (2:ℤ) 0 (cyclotomic n ℤ)
    rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ (by omega)] at h
    intro h2
    have := dvd_sub h2 h
    norm_num at this
  by_contra hcon
  push Not at hcon
  have hall : ∀ q, q.Prime → q ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs → q ∣ n := by
    intro q hq hqN
    by_contra hqn
    apply hcon q hq
    haveI := Fact.mk hq
    haveI : NeZero (n : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqn⟩
    have hroot : IsRoot (cyclotomic n (ZMod q)) (2 : ZMod q) := by
      rw [IsRoot.def]
      have := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom (ZMod q))
      simp only [eq_intCast, Int.cast_ofNat] at this
      rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.2 hqN
    exact ((isRoot_cyclotomic_iff).1 hroot).eq_orderOf.symm
  have hP : ∀ q, q.Prime → q ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs →
      q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧
        (eval (2:ℤ) (cyclotomic n ℤ)).natAbs.factorization q ≤ 1 := by
    intro q hq hqN
    have hqn := hall q hq hqN
    have hqΦ : (q:ℤ) ∣ eval (2:ℤ) (cyclotomic n ℤ) := Int.natCast_dvd.2 hqN
    have hq2 : q ≠ 2 := by rintro rfl; exact hodd (by exact_mod_cast hqΦ)
    obtain ⟨h1, h2⟩ := P_lemma 2 (by norm_num) n q (by omega) hq hq2 hqn hqΦ
    refine ⟨hqn, h1, ?_⟩
    by_contra hf
    push Not at hf
    apply h2
    have : q ^ 2 ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs :=
      (hq.pow_dvd_iff_le_factorization (by omega)).2 hf
    exact Int.natCast_dvd.2 (by exact_mod_cast this)
  have hle := le_of_prime_factors _ n 1 hN1 (by omega) hP
  rw [pow_one] at hle
  obtain ⟨q0, hq0, hq0N⟩ := Nat.exists_prime_and_dvd hN1.ne'
  obtain ⟨hq0n, -, -⟩ := hP q0 hq0 hq0N
  have hq02 : q0 ≠ 2 := by
    rintro rfl; exact hodd (by exact_mod_cast (Int.natCast_dvd.2 hq0N))
  have hrp : (Nat.maxPrimeFac n).Prime := Nat.prime_maxPrimeFac_of_one_lt n (by omega)
  have hr3 : 3 ≤ Nat.maxPrimeFac n := by
    have := Nat.le_maxPrimeFac (by omega) hq0 hq0n
    have := hq0.two_le
    omega
  set r := Nat.maxPrimeFac n with hr
  obtain ⟨s, m, hrm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) r (by omega)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hnm; omega
    · exact h
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exfalso
      have hrn : r ∣ n := hr ▸ Nat.maxPrimeFac_dvd
      rw [h, pow_zero, one_mul] at hnm; rw [hnm] at hrn; exact hrm hrn
    · exact h
  have LB := lower_bound r s m hrp hs hm hrm (2:ℂ) (by norm_num)
  rw [← hnm, cyc_two_complex] at LB
  have h2n : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h2n] at LB
  have hφ : Nat.totient m ≠ 0 := (Nat.totient_pos.2 hm).ne'
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr3
  have key : (r:ℝ) < ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
    apply conclude _ _ _ _ _ (by positivity) LB
    rcases (by omega : s = 1 ∨ 2 ≤ s) with hs1 | hs2
    · subst hs1
      simp only [Nat.sub_self, pow_zero, pow_one]
      rcases (by omega : r = 3 ∨ 4 ≤ r) with hr3' | hr4
      · have hm3 : 3 ≤ m := by rw [hr3', pow_one] at hnm; omega
        have hφ2 := totient_ge_two m hm3
        apply pow_ineq _ _ (23 / 10) _ _ hφ (by norm_num) (by norm_num)
        · rw [hr3']; norm_num
        · rw [hr3']
          calc ((3:ℕ):ℝ) ≤ (23/10) ^ 2 := by norm_num
            _ ≤ _ := pow_le_pow_right₀ (by norm_num) hφ2
      · apply pow_ineq _ _ r _ _ hφ (by norm_num) (by positivity)
        · have := grow3 r hr4
          have : ((3 * r + 1 : ℕ) : ℝ) < ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at this
          linarith
        · exact le_self_pow₀ (by linarith) hφ
    · have hu : (14 / 5 : ℝ) ≤ 2 ^ (r ^ (s - 1)) := by
        have h1 : 3 ≤ r ^ (s - 1) :=
          le_trans hr3 (Nat.le_self_pow (by omega) r)
        calc (14 / 5 : ℝ) ≤ 2 ^ 3 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) h1
      apply pow_ineq _ _ r _ _ hφ (by positivity) (by positivity)
      · exact grow _ hu r hr3
      · exact le_self_pow₀ (by linarith) hφ
  have : ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) ≤ r := by exact_mod_cast hle
  linarith


end Erdos479BangZsigmondy

namespace Erdos479NegativePowers

private theorem seed (i : ℕ) (hi : 1 ≤ i) :
    ∃ m : ℕ, Odd m ∧ 2 * i < 2 ^ i * m ∧ 4 ≤ 2 ^ i * m - i ∧
      m ∣ 2 ^ (2 ^ i * m - i) + 1 := by
  obtain ⟨s, u, hu, hiu⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : i ≠ 0)
  obtain ⟨w, hw⟩ := hu
  let d : ℕ := 2 ^ s
  let m : ℕ := 2 ^ d + 1
  have hd : 0 < d := by positivity
  have hi' : i = d * (2 * w + 1) := by simpa [d, hw] using hiu
  have hdi : d ≤ i := by
    rw [hi']
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hsi : s < i := lt_of_lt_of_le (Nat.lt_two_pow_self) hdi
  have he : i = s + 1 + (i - (s + 1)) := by omega
  let v : ℕ := 2 ^ (i - (s + 1)) * m
  have hn : (2 : ℕ) ^ i * m = d * (2 * v) := by
    conv_lhs => rw [he, pow_add, pow_succ]
    simp [d, v, mul_assoc, mul_left_comm, mul_comm]
  have hm3 : 3 ≤ m := by
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ d by omega)
    simpa [m] using Nat.succ_le_succ hb
  have hi2 : i < (2 : ℕ) ^ i := Nat.lt_two_pow_self
  have hlarge : 3 * (i + 1) ≤ 2 ^ i * m := by
    simpa [mul_comm] using Nat.mul_le_mul (show i + 1 ≤ 2 ^ i by omega) hm3
  have hwv : w < v := by
    by_contra! h
    have hh : 2 * v ≤ 2 * w + 1 := by omega
    have hh' := Nat.mul_le_mul_left d hh
    omega
  let j := v - w - 1
  have hexp : (2 : ℕ) ^ i * m - i = d * (2 * j + 1) := by
    rw [hn, hi', ← Nat.mul_sub_left_distrib]
    congr 1
    dsimp [j]
    omega
  refine ⟨m, ?_, by omega, by omega, ?_⟩
  · rw [Nat.odd_iff]
    change (2 ^ d + 1) % 2 = 1
    have hpow : 2 ∣ (2 : ℕ) ^ d := dvd_pow_self 2 (by omega)
    omega
  · rw [hexp, pow_mul]
    have hmod : ((2 : ZMod m) ^ d) = -1 := by
      have hzero := (ZMod.natCast_eq_zero_iff (2 ^ d + 1) m).2 (dvd_rfl : m ∣ 2 ^ d + 1)
      push_cast at hzero
      exact eq_neg_of_add_eq_zero_left hzero
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, hmod]
    have hj : Odd (2 * j + 1) := ⟨j, rfl⟩
    simp [hj]

private theorem extend (primitive : ∀ e : ℕ, 7 ≤ e →
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = e)
    {i m : ℕ} (hm : Odd m) (hlarge : 2 * i < 2 ^ i * m)
    (hmargin : 4 ≤ 2 ^ i * m - i) (hdiv : m ∣ 2 ^ (2 ^ i * m - i) + 1) :
    ∃ m' : ℕ, m < m' ∧ Odd m' ∧ 2 * i < 2 ^ i * m' ∧ 4 ≤ 2 ^ i * m' - i ∧
      m' ∣ 2 ^ (2 ^ i * m' - i) + 1 := by
  let n : ℕ := 2 ^ i * m
  let e : ℕ := n - i
  change 2 * i < n at hlarge
  change 4 ≤ e at hmargin
  change m ∣ 2 ^ e + 1 at hdiv
  obtain ⟨p, hp, ho⟩ := primitive (2 * e) (by omega)
  haveI : Fact p.Prime := ⟨hp⟩
  have hpowe : (2 : ZMod p) ^ (2 * e) = 1 := by
    rw [← ho, pow_orderOf_eq_one]
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hpowe
    exact zero_ne_one hpowe
  have hpdiv : 2 * e ∣ p - 1 := by
    rw [← ho]
    exact ZMod.orderOf_dvd_card_sub_one htwo
  have hbound := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p - 1) hpdiv
  have hnp : n < p := by dsimp [e] at hbound; omega
  have hm0 : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [n, this] at hlarge
  have hmn : m ≤ n := by
    dsimp [n]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hcop : Nat.Coprime m p := by
    apply (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr _))
    exact fun h => (not_le_of_gt (hmn.trans_lt hnp)) (Nat.le_of_dvd hm0 h)
  have hpneg : (2 : ZMod p) ^ e = -1 := by
    have hsquare : ((2 : ZMod p) ^ e) ^ 2 = 1 := by
      rwa [← pow_mul, mul_comm e 2]
    rcases sq_eq_one_iff.mp hsquare with h | h
    · have := orderOf_dvd_of_pow_eq_one h
      rw [ho] at this
      have := Nat.le_of_dvd (by omega : 0 < e) this
      omega
    · exact h
  have hmneg : (2 : ZMod m) ^ e = -1 := by
    have hzero := (ZMod.natCast_eq_zero_iff (2 ^ e + 1) m).2 hdiv
    push_cast at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hnmul : 2 ^ i * (m * p) = n * p := by simp [n, mul_assoc]
  have hmul : n < n * p := by
    simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (by omega : 0 < n)
  obtain ⟨c, hc⟩ := hpdiv
  have hnew : 2 ^ i * (m * p) - i = e + (2 * e) * (c * n) := by
    have heq : n * p = n * (p - 1) + n := by
      conv_lhs => rw [show p = (p - 1) + 1 by have := hp.two_le; omega, Nat.mul_add, mul_one]
    rw [hnmul, heq, hc, Nat.mul_left_comm n, Nat.mul_comm n c]
    dsimp [e]
    omega
  have hperiod {a : ℕ} (ha : (2 : ZMod a) ^ e = -1) :
      a ∣ 2 ^ (2 ^ i * (m * p) - i) + 1 := by
    have hsquare : (2 : ZMod a) ^ (2 * e) = 1 := by
      rw [mul_comm 2 e, pow_mul, ha]
      simp
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      hnew, pow_add, pow_mul _ (2 * e), ha, hsquare]
    simp
  have hmmul : m < m * p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hm0
  refine ⟨m * p, hmmul, hm.mul ?_, ?_, ?_,
    hcop.mul_dvd_of_dvd_of_dvd (hperiod hmneg) (hperiod hpneg)⟩
  · exact hp.odd_of_ne_two (by omega)
  · omega
  · dsimp [e] at hmargin
    omega

theorem infinite_negative_powers (primitive : ∀ e : ℕ, 7 ≤ e →
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = e)
    (i : ℕ) (hi : 1 ≤ i) :
    {n : ℕ | (2 : ℤ) ^ n ≡ -(2 ^ i) [ZMOD (n : ℤ)]}.Infinite := by
  have hbig (k : ℕ) : ∃ m : ℕ, k ≤ m ∧ Odd m ∧ 2 * i < 2 ^ i * m ∧
      4 ≤ 2 ^ i * m - i ∧ m ∣ 2 ^ (2 ^ i * m - i) + 1 := by
    induction k with
    | zero =>
      obtain ⟨m, hm, hlarge, hmargin, hdiv⟩ := seed i hi
      exact ⟨m, Nat.zero_le _, hm, hlarge, hmargin, hdiv⟩
    | succ k ih =>
      obtain ⟨m, hk, hm, hlarge, hmargin, hdiv⟩ := ih
      obtain ⟨m', hlt, hm', hlarge', hmargin', hdiv'⟩ := extend primitive hm hlarge hmargin hdiv
      exact ⟨m', by omega, hm', hlarge', hmargin', hdiv'⟩
  apply Set.infinite_of_forall_exists_gt
  intro k
  obtain ⟨m, hkm, -, hlarge, -, hdiv⟩ := hbig (k + 1)
  let n : ℕ := 2 ^ i * m
  change 2 * i < n at hlarge
  have hmle : m ≤ n := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨n, ?_, by omega⟩
  have hnat : n ∣ 2 ^ n + 2 ^ i := by
    have he : n = i + (n - i) := by omega
    have hpow : (2 : ℕ) ^ n = 2 ^ i * 2 ^ (n - i) := by
      conv_lhs => rw [he, pow_add]
    rw [hpow]
    simpa only [Nat.mul_add, Nat.mul_one] using Nat.mul_dvd_mul_left (2 ^ i) hdiv
  change (2 : ℤ) ^ n ≡ -(2 ^ i) [ZMOD (n : ℤ)]
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  rw [sub_neg_eq_add]
  exact_mod_cast hnat

end Erdos479NegativePowers

namespace OMA.R_Erdos479_erdos_479_R1_H2_R2_H2_R1

/-- Positive residues other than powers of two. -/
def H1 : Prop := ∀ k : ℤ, 2 ≤ k →
    (¬ ∃ i : ℕ, 1 ≤ i ∧ k = (2 : ℤ) ^ i) →
    {n : ℕ | (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)]}.Infinite

/-- Negative residues below `-2` other than negative powers of two. -/
def H2 : Prop := ∀ k : ℤ, k ≤ -3 →
    (¬ ∃ i : ℕ, 1 ≤ i ∧ k = -((2 : ℤ) ^ i)) →
    {n : ℕ | (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)]}.Infinite

theorem main : H1 → H2 → OMA.R_Erdos479_erdos_479_R1_H2_R2.H2 := by
  intro hpos hneg k hk1 hk
  by_cases hp : 2 ≤ k
  · exact hpos k hp (fun h => hk (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · by_cases hn : ∃ i : ℕ, 1 ≤ i ∧ k = -((2 : ℤ) ^ i)
    · obtain ⟨i, hi, rfl⟩ := hn
      exact Erdos479NegativePowers.infinite_negative_powers Erdos479BangZsigmondy.zsigmondy i hi
    · have hk0 : k ≠ 0 := fun h => hk (Or.inl h)
      have hkm1 : k ≠ -1 := fun h => hk (Or.inr (Or.inl h))
      have hkm2 : k ≠ -2 := fun h => hk (Or.inr (Or.inr (Or.inl h)))
      exact hneg k (by omega) hn

end OMA.R_Erdos479_erdos_479_R1_H2_R2_H2_R1
