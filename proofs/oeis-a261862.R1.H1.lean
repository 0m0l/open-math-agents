import OMAReductions.R_oeis_a261862_R1
import Mathlib

-- Source of the characteristic-two unit-circle argument:
-- open-math-agents main, R_oeis_a261862_R1.
-- Apache-2.0.

open OMA.S_oeis_a261862 Polynomial
open scoped BigOperators

private abbrev H1Field := AlgebraicClosure (ZMod 2)

private theorem h1_twozero
    {F : Type*} [Ring F] [CharP F 2]
    (x : F) : x + x = 0 := by
  rw [← two_mul]
  simpa using congrArg
    (fun z : F => z * x)
    (CharP.cast_eq_zero F 2)

private theorem h1_mod_pow (r k : ℕ) :
    Nat.ModEq r (2 ^ k) 1 ↔
      (2 : ZMod r) ^ k = 1 := by
  simpa using
    (ZMod.natCast_eq_natCast_iff (2 ^ k) 1 r).symm

private theorem h1_dvd_pow_iff (r k : ℕ) :
    r ∣ 2 ^ k - 1 ↔ (2 : ZMod r) ^ k = 1 := by
  have hp : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_two_pow
  constructor
  · intro h
    exact (h1_mod_pow r k).mp
      ((Nat.modEq_iff_dvd' hp).mpr h).symm
  · intro h
    exact (Nat.modEq_iff_dvd' hp).mp
      ((h1_mod_pow r k).mpr h).symm

-- The following base-two Bang theorem and its auxiliary lemmas are taken from
-- Erdos1052.erdos_1052.R1.H2.R6.H3.R1.H2.R1.H1 on open-math-agents main,
-- which credits @zzzfu411 (merged PR #89454). Apache-2.0.
namespace H1Bang

private def maxPF (n : ℕ) : ℕ := n.primeFactors.sup id

private lemma maxPF_mem {n : ℕ} (h : 1 < n) : maxPF n ∈ n.primeFactors := by
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_eq_sup n.primeFactors (Nat.nonempty_primeFactors.2 h) id
  rwa [maxPF, hx']

private lemma prime_maxPF (n : ℕ) (h : 1 < n) : (maxPF n).Prime :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).1

private lemma maxPF_dvd {n : ℕ} (h : 1 < n) : maxPF n ∣ n :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).2.1

private lemma le_maxPF {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) : p ≤ maxPF n :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)

private lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  have := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  have : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one (hprim.ne_zero hm'0)
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by have := hq.pos; positivity
    obtain ⟨c, hc⟩ : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2 : ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le; nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1 : ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q : ℤ) ^ 2 ∣ (q : ℤ) := by simpa using dvd_sub (hsq.trans hS) key
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

private lemma le_of_prime_factors (N n e : ℕ) (hN : 1 < N) (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ N → q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ e) :
    N ≤ (maxPF n) ^ e := by
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqn, hqmax, hqe⟩ := h q hq hqN
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = q := fun {d} hd hdN =>
    le_antisymm (hqmax _ hd (h d hd hdN).1) ((h d hd hdN).2.1 _ hq hqn)
  have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
  have hf : N.factorization q = N.primeFactorsList.length := by
    conv_lhs => rw [hNe]; simp [hq.factorization_pow]
  rw [hNe, ← hf]
  exact (Nat.pow_le_pow_right hq.pos hqe).trans (Nat.pow_le_pow_left (le_maxPF hn.ne' hq hqn) e)

private lemma norm_cyclotomic_le (m : ℕ) (hm : 0 < m) (Y : ℂ) :
    ‖eval Y (cyclotomic m ℂ)‖ ≤ (‖Y‖ + 1) ^ Nat.totient m := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp m hm.ne'), eval_prod,
    norm_prod, ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun μ hμ => ?_
  rw [mem_primitiveRoots hm] at hμ
  simpa [eval_sub, eval_X, eval_C, hμ.norm'_eq_one hm.ne'] using norm_sub_le Y μ

private lemma norm_cyclotomic_ge (m : ℕ) (hm : 0 < m) (Y : ℂ) (hY : 1 ≤ ‖Y‖) :
    (‖Y‖ - 1) ^ Nat.totient m ≤ ‖eval Y (cyclotomic m ℂ)‖ := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp m hm.ne'), eval_prod,
    norm_prod, ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => sub_nonneg.2 hY) fun μ hμ => ?_
  rw [mem_primitiveRoots hm] at hμ
  simpa [eval_sub, eval_X, eval_C, hμ.norm'_eq_one hm.ne'] using norm_sub_norm_le Y μ

private lemma eval_cyclotomic_mul_pow (R : Type*) [CommRing R] (r : ℕ) (hr : r.Prime) (a : ℕ)
    (har : r ∣ a) : ∀ (t : ℕ) (z : R),
    eval z (cyclotomic (a * r ^ t) R) = eval (z ^ (r ^ t)) (cyclotomic a R)
  | 0, _ => by simp
  | t + 1, z => by
    rw [pow_succ, ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic hr (dvd_mul_of_dvd_left har _),
      expand_eval, eval_cyclotomic_mul_pow R r hr a har t, ← pow_mul]
    congr 2; ring

private lemma lower_bound (r s m : ℕ) (hr : r.Prime) (hs : 1 ≤ s) (hm : 0 < m) (hrm : ¬ r ∣ m)
    (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ((‖z‖ ^ (r ^ (s - 1))) ^ r - 1) ^ Nat.totient m ≤
      ‖eval z (cyclotomic (r ^ s * m) ℂ)‖ * (‖z‖ ^ (r ^ (s - 1)) + 1) ^ Nat.totient m := by
  have hk : r ^ s * m = (m * r) * r ^ (s - 1) := by
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs; simp [pow_succ]; ring
  have h1 : eval z (cyclotomic (r ^ s * m) ℂ) =
      eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) := by
    rw [hk, eval_cyclotomic_mul_pow ℂ r hr (m * r) (dvd_mul_left r m)]
  have h2 : eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) *
      eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ) =
      eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ) := by
    rw [← eval_mul, ← cyclotomic_expand_eq_cyclotomic_mul hr hrm, expand_eval]
  have hy : ‖z ^ (r ^ (s - 1))‖ = ‖z‖ ^ (r ^ (s - 1)) := norm_pow _ _
  have h3 := norm_cyclotomic_ge m hm ((z ^ (r ^ (s - 1))) ^ r)
    (by rw [norm_pow, hy]; exact one_le_pow₀ (one_le_pow₀ hz))
  have h4 := norm_cyclotomic_le m hm (z ^ (r ^ (s - 1)))
  rw [norm_pow, hy] at h3; rw [hy] at h4; rw [h1]
  calc _ ≤ ‖eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ)‖ := h3
    _ = ‖eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ)‖ *
        ‖eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ)‖ := by rw [← h2, norm_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

private lemma pow_ineq (u A c r : ℝ) (φ : ℕ) (hφ : φ ≠ 0) (hu : 0 < u + 1) (hc : 0 ≤ c)
    (hA : c * (u + 1) < A) (hr : r ≤ c ^ φ) : r * (u + 1) ^ φ < A ^ φ := by
  calc r * (u + 1) ^ φ ≤ (c * (u + 1)) ^ φ := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hr (pow_pos hu _).le
    _ < A ^ φ := pow_lt_pow_left₀ hA (by positivity) hφ

private lemma grow (u : ℝ) (hu : 14 / 5 ≤ u) : ∀ r : ℕ, 3 ≤ r → (r : ℝ) * (u + 1) < u ^ r - 1 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have h2 : 14 / 5 * u ≤ u * u := mul_le_mul_of_nonneg_right hu (by linarith)
    have h3 : 14 / 5 * (u * u) ≤ u * (u * u) := mul_le_mul_of_nonneg_right hu (by positivity)
    push_cast; nlinarith
  | succ r hr ih =>
    have h1 := mul_lt_mul_of_pos_left ih (by linarith : (0 : ℝ) < u)
    push_cast; rw [pow_succ]
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have h2 : (0 : ℝ) ≤ (u + 1) * (u * r - r - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

private lemma grow3 : ∀ r : ℕ, 4 ≤ r → 3 * r + 1 < 2 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r _ ih => rw [pow_succ]; omega

private lemma totient_ge_two (m : ℕ) (hm : 3 ≤ m) : 2 ≤ Nat.totient m := by
  obtain ⟨t, ht⟩ := Nat.totient_even (by omega : 2 < m)
  have : 0 < Nat.totient m := Nat.totient_pos.2 (by omega)
  omega

private lemma cyc_two_complex (n : ℕ) :
    ‖eval (2 : ℂ) (cyclotomic n ℂ)‖ = ((eval (2 : ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
  have := cyclotomic.eval_apply (2 : ℤ) n (Int.castRingHom ℂ)
  simp only [eq_intCast, Int.cast_ofNat] at this
  rw [this, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

private lemma zsigmondy (n : ℕ) (hn : 7 ≤ n) : ∃ q, q.Prime ∧ orderOf (2 : ZMod q) = n := by
  have hN1 : 1 < (eval (2 : ℤ) (cyclotomic n ℤ)).natAbs := by
    simpa using sub_one_lt_natAbs_cyclotomic_eval (n := n) (q := 2) (by omega) (by norm_num)
  have hodd : ¬ (2 : ℤ) ∣ eval (2 : ℤ) (cyclotomic n ℤ) := by
    have h := sub_dvd_eval_sub (2 : ℤ) 0 (cyclotomic n ℤ)
    rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ (by omega)] at h
    intro h2; have := dvd_sub h2 h; norm_num at this
  by_contra hcon
  push Not at hcon
  have hall : ∀ q, q.Prime → q ∣ (eval (2 : ℤ) (cyclotomic n ℤ)).natAbs → q ∣ n := by
    intro q hq hqN
    by_contra hqn
    apply hcon q hq
    have := Fact.mk hq
    have : NeZero (n : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqn⟩
    have hroot : IsRoot (cyclotomic n (ZMod q)) (2 : ZMod q) := by
      rw [IsRoot.def]
      have := cyclotomic.eval_apply (2 : ℤ) n (Int.castRingHom (ZMod q))
      simp only [eq_intCast, Int.cast_ofNat] at this
      rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.2 hqN
    exact ((isRoot_cyclotomic_iff).1 hroot).eq_orderOf.symm
  have hP : ∀ q, q.Prime → q ∣ (eval (2 : ℤ) (cyclotomic n ℤ)).natAbs →
      q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧
        (eval (2 : ℤ) (cyclotomic n ℤ)).natAbs.factorization q ≤ 1 := by
    intro q hq hqN
    have hqn := hall q hq hqN
    have hqΦ : (q : ℤ) ∣ eval (2 : ℤ) (cyclotomic n ℤ) := Int.natCast_dvd.2 hqN
    have hq2 : q ≠ 2 := by rintro rfl; exact hodd (by exact_mod_cast hqΦ)
    obtain ⟨h1, h2⟩ := P_lemma 2 (by norm_num) n q (by omega) hq hq2 hqn hqΦ
    refine ⟨hqn, h1, ?_⟩
    by_contra hf; push Not at hf; apply h2
    exact Int.natCast_dvd.2 (by exact_mod_cast (hq.pow_dvd_iff_le_factorization (by omega)).2 hf)
  have hle := le_of_prime_factors _ n 1 hN1 (by omega) hP
  rw [pow_one] at hle
  obtain ⟨q0, hq0, hq0N⟩ := Nat.exists_prime_and_dvd hN1.ne'
  obtain ⟨hq0n, -, -⟩ := hP q0 hq0 hq0N
  have hq02 : q0 ≠ 2 := by rintro rfl; exact hodd (by exact_mod_cast (Int.natCast_dvd.2 hq0N))
  have hrp : (maxPF n).Prime := prime_maxPF n (by omega)
  have hr3 : 3 ≤ maxPF n := by
    have := le_maxPF (by omega) hq0 hq0n; have := hq0.two_le; omega
  set r := maxPF n with hr
  obtain ⟨s, m, hrm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) r (by omega)
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h] at hnm; omega
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exfalso; have hrn : r ∣ n := hr ▸ maxPF_dvd (show 1 < n by omega)
      rw [h, pow_zero, one_mul] at hnm; rw [hnm] at hrn; exact hrm hrn
    · exact h
  have LB := lower_bound r s m hrp hs hm hrm (2 : ℂ) (by norm_num)
  rw [← hnm, cyc_two_complex, show ‖(2 : ℂ)‖ = 2 by norm_num] at LB
  have hφ : Nat.totient m ≠ 0 := (Nat.totient_pos.2 hm).ne'
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have key : (r : ℝ) < ((eval (2 : ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
    refine lt_of_mul_lt_mul_right (lt_of_lt_of_le ?_ LB) (pow_pos (by positivity) _).le
    rcases (by omega : s = 1 ∨ 2 ≤ s) with hs1 | hs2
    · subst hs1; simp only [Nat.sub_self, pow_zero, pow_one]
      rcases (by omega : r = 3 ∨ 4 ≤ r) with hr3' | hr4
      · have hm3 : 3 ≤ m := by rw [hr3', pow_one] at hnm; omega
        apply pow_ineq _ _ (23 / 10) _ _ hφ (by norm_num) (by norm_num) (by rw [hr3']; norm_num)
        rw [hr3']
        exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (totient_ge_two m hm3))
      · refine pow_ineq _ _ r _ _ hφ (by norm_num) (by positivity) ?_ (le_self_pow₀ (by linarith) hφ)
        have : ((3 * r + 1 : ℕ) : ℝ) < ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast grow3 r hr4
        push_cast at this; linarith
    · have hu : (14 / 5 : ℝ) ≤ 2 ^ (r ^ (s - 1)) :=
        le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num)
          (le_trans hr3 (Nat.le_self_pow (by omega) r)))
      exact pow_ineq _ _ r _ _ hφ (by positivity) (by positivity) (grow _ hu r hr3)
        (le_self_pow₀ (by linarith) hφ)
  have : ((eval (2 : ℤ) (cyclotomic n ℤ)).natAbs : ℝ) ≤ r := by exact_mod_cast hle
  linarith

end H1Bang

private theorem h1_unit_circle
    {n p : ℕ} (hit : HasCommonFactor n)
    (hdvd : n ∣ 2 ^ p + 1) : 3 ∣ n := by
  obtain ⟨_, f, hf, hfu, hfv⟩ := hit
  obtain ⟨g, hg, hgf⟩ :=
    Polynomial.exists_irreducible_of_natDegree_pos hf
  have : Fact (Irreducible g) := ⟨hg⟩
  have : CharP (AdjoinRoot g) 2 :=
    charP_of_injective_ringHom
      (AdjoinRoot.of g).injective 2
  let x := AdjoinRoot.root g
  have hn : x ^ n = 1 := by
    have h := AdjoinRoot.mk_eq_zero.mpr
      (hgf.trans hfu)
    simp only [map_add, map_one, map_pow,
      AdjoinRoot.mk_X] at h
    change 1 + x ^ n = 0 at h
    linear_combination h -
      h1_twozero (1 : AdjoinRoot g)
  have hm : (1 + x) ^ n = 1 := by
    have h := AdjoinRoot.mk_eq_zero.mpr
      (hgf.trans hfv)
    simp only [map_add, map_one, map_pow,
      AdjoinRoot.mk_X] at h
    change 1 + (1 + x) ^ n = 0 at h
    linear_combination h -
      h1_twozero (1 : AdjoinRoot g)
  have raise {a : AdjoinRoot g}
      (ha : a ^ n = 1) :
      a ^ (2 ^ p + 1) = 1 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul, ha, one_pow]
  have hx := raise hn
  have hy := raise hm
  rw [pow_succ] at hx hy
  rw [add_pow_char_pow _ _ 2, one_pow] at hy
  have hs :
      1 + x + x ^ (2 ^ p) +
        x ^ (2 ^ p) * x = 1 := by
    linear_combination hy
  have he : x ^ (2 ^ p) = 1 + x := by
    linear_combination hs - hx -
      h1_twozero x -
      h1_twozero (1 : AdjoinRoot g)
  have hr : x ^ 2 + x + 1 = 0 := by
    rw [he] at hx
    linear_combination hx +
      h1_twozero (1 : AdjoinRoot g)
  have hx3 : x ^ 3 = 1 := by
    linear_combination (x - 1) * hr
  have hxo : orderOf x ∣ 3 :=
    orderOf_dvd_iff_pow_eq_one.mpr hx3
  have hxne : x ≠ 1 := by
    intro hx1
    rw [hx1, h1_twozero] at hy
    simp at hy
  have hox : orderOf x = 3 :=
    (Nat.dvd_prime
      (by decide : Nat.Prime 3)).mp hxo
      |>.resolve_left
        (fun h => hxne (orderOf_eq_one_iff.mp h))
  simpa only [hox] using
    (orderOf_dvd_iff_pow_eq_one.mpr hn :
      orderOf x ∣ n)

set_option maxHeartbeats 1000000 in
private theorem h1_trace_witness
    {s r : ℕ} (hs : 0 < s)
    (hr : r.Prime) (hr2 : r ≠ 2)
    (hro : orderOf (2 : ZMod r) = s) :
    ∃ t : H1Field, t ^ r = 1 ∧
      (∑ i ∈ Finset.range s,
        t ^ (2 ^ i)) ≠ 0 := by
  classical
  have : CharP H1Field 2 :=
    charP_of_injective_ringHom
      (algebraMap (ZMod 2) H1Field).injective 2
  have hr1 : 1 < r := hr.one_lt
  have hrOdd : Odd r := hr.odd_of_ne_two hr2
  have hcast : (r : H1Field) ≠ 0 := by
    obtain ⟨j, hj⟩ := hrOdd
    rw [hj]
    push_cast
    simp [show (2 : H1Field) = 0 from
        CharP.cast_eq_zero H1Field 2]
  have : NeZero (r : H1Field) := ⟨hcast⟩

  have hcdeg :
      (cyclotomic r H1Field).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic]
    have hh : 0 < r.totient :=
      Nat.totient_pos.mpr hr.pos
    exact_mod_cast hh.ne'

  obtain ⟨z, hzroot⟩ :=
    IsAlgClosed.exists_root
      (cyclotomic r H1Field) hcdeg
  have hz : IsPrimitiveRoot z r :=
    Polynomial.isRoot_cyclotomic_iff.mp hzroot

  let T : Polynomial H1Field :=
    ∑ i ∈ Finset.range s,
      X ^ ((2 : ℕ) ^ i % r)

  have hcoeff : T.coeff 1 = 1 := by
    dsimp [T]
    rw [Polynomial.finsetSum_coeff,
      Finset.sum_eq_single 0]
    · simp [Nat.mod_eq_of_lt hr1]
    · intro i hi hi0
      have hne : (2 : ℕ) ^ i % r ≠ 1 := by
        intro h
        have hmod : Nat.ModEq r (2 ^ i) 1 := by
          change (2 : ℕ) ^ i % r = 1 % r
          rw [h, Nat.mod_eq_of_lt hr1]
        have hp := orderOf_dvd_of_pow_eq_one
          ((h1_mod_pow r i).mp hmod)
        rw [hro] at hp
        have hle := Nat.le_of_dvd
          (Nat.pos_of_ne_zero hi0) hp
        exact (not_lt_of_ge hle)
          (Finset.mem_range.mp hi)
      simp [Polynomial.coeff_X_pow,
        Ne.symm hne]
    · simp [hs]

  have hT : T ≠ 0 := by
    intro hh
    simp [hh] at hcoeff

  have hb : ∀ S : Finset ℕ,
      (∑ i ∈ S, (X : Polynomial H1Field) ^
        ((2 : ℕ) ^ i % r)).natDegree < r := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simpa using hr.pos
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      apply lt_of_le_of_lt
        (Polynomial.natDegree_add_le _ _)
      exact max_lt_iff.mpr
        ⟨by simpa using
            Nat.mod_lt ((2 : ℕ) ^ i) hr.pos,
          ih⟩

  have hdeg : T.natDegree < r := hb _

  have heval (t : H1Field) (ht : t ^ r = 1) :
      T.eval t =
        ∑ i ∈ Finset.range s, t ^ (2 ^ i) := by
    simp only [T, Polynomial.eval_finsetSum,
      Polynomial.eval_pow, Polynomial.eval_X]
    apply Finset.sum_congr rfl
    intro i hi
    apply pow_eq_pow_of_modEq _ ht
    change ((2 : ℕ) ^ i % r) % r =
      (2 : ℕ) ^ i % r
    exact Nat.mod_mod _ _

  by_contra! h
  let S : Finset H1Field :=
    (Finset.range r).image (fun i => z ^ i)

  have hsub : S ⊆ T.roots.toFinset := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    have htr : (z ^ i) ^ r = 1 := by
      rw [← pow_mul, mul_comm i r, pow_mul,
        hz.pow_eq_one, one_pow]
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hT).mpr
    change T.eval (z ^ i) = 0
    rw [heval _ htr]
    exact h _ htr

  have hinj :
      Set.InjOn (fun i : ℕ => z ^ i)
        ↑(Finset.range r) := by
    intro i hi j hj hij
    exact hz.pow_inj
      (Finset.mem_range.mp (by simpa using hi))
      (Finset.mem_range.mp (by simpa using hj))
      hij

  have hcard : S.card = r := by
    dsimp [S]
    rw [Finset.card_image_iff.mpr hinj,
      Finset.card_range]

  have hle : S.card ≤ T.roots.toFinset.card :=
    Finset.card_le_card hsub
  have hm := Multiset.toFinset_card_le T.roots
  have hroot := Polynomial.card_roots' T
  omega

set_option maxHeartbeats 1000000 in
private theorem h1_lift_hit
    {s r : ℕ} (hs : 0 < s)
    (hr : r.Prime) (hr2 : r ≠ 2)
    (hro : orderOf (2 : ZMod r) = s) :
    HasCommonFactor (r * (2 ^ s + 1)) := by
  classical
  have : CharP H1Field 2 :=
    charP_of_injective_ringHom
      (algebraMap (ZMod 2) H1Field).injective 2

  obtain ⟨t, ht, htne⟩ :=
    h1_trace_witness hs hr hr2 hro

  have hpow : (2 : ZMod r) ^ s = 1 := by
    rw [← hro]
    exact pow_orderOf_eq_one _

  have htq : t ^ (2 ^ s) = t := by
    simpa using
      (pow_eq_pow_of_modEq
        ((h1_mod_pow r s).mpr hpow) ht)

  have hdeg :
      (X ^ 2 + X + C t :
        Polynomial H1Field).degree ≠ 0 := by
    have hh :
        (X ^ 2 + X + C t :
          Polynomial H1Field).degree = 2 := by
      compute_degree!
    rw [hh]
    norm_num

  obtain ⟨x, hx⟩ :=
    IsAlgClosed.exists_root
      (X ^ 2 + X + C t) hdeg

  have hx2 : x ^ 2 + x = t := by
    have h := hx.eq_zero
    simp only [eval_add, eval_pow, eval_X,
      eval_C] at h
    linear_combination h - h1_twozero t

  have tel : ∀ j : ℕ,
      (∑ i ∈ Finset.range j, t ^ (2 ^ i)) =
        x ^ (2 ^ j) + x := by
    intro j
    induction j with
    | zero =>
      simpa using (h1_twozero x).symm
    | succ j ih =>
      have hj :
          t ^ (2 ^ j) =
            x ^ (2 ^ (j + 1)) +
            x ^ (2 ^ j) := by
        rw [← hx2, add_pow_char_pow _ _ 2,
          ← pow_mul, pow_succ (2 : ℕ) j,
          mul_comm (2 : ℕ) (2 ^ j)]
      rw [Finset.sum_range_succ, ih, hj]
      linear_combination h1_twozero (x ^ (2 ^ j))

  have hy : x ^ (2 ^ s) + x ≠ 0 := by
    rw [← tel s]
    exact htne

  have hq2 :
      (x ^ (2 ^ s)) ^ 2 + x ^ (2 ^ s) = t := by
    have h := congrArg
      (fun z : H1Field => z ^ (2 ^ s)) hx2
    rw [add_pow_char_pow _ _ 2, htq,
      ← pow_mul] at h
    rw [← pow_mul, mul_comm (2 ^ s) 2]
    exact h

  have hyy :
      (x ^ (2 ^ s) + x) ^ 2 +
        (x ^ (2 ^ s) + x) = 0 := by
    calc
      _ = (x ^ (2 ^ s)) ^ 2 + x ^ (2 ^ s) +
          (x ^ 2 + x) := by
        linear_combination
          h1_twozero (x ^ (2 ^ s) * x)
      _ = t + t := by rw [hq2, hx2]
      _ = 0 := h1_twozero t

  have hprod :
      (x ^ (2 ^ s) + x) *
        (x ^ (2 ^ s) + x + 1) = 0 := by
    linear_combination hyy

  have hone : x ^ (2 ^ s) + x = 1 := by
    have h := (mul_eq_zero.mp hprod).resolve_left hy
    linear_combination h - h1_twozero (1 : H1Field)

  have hxq : x ^ (2 ^ s) = 1 + x := by
    linear_combination hone - h1_twozero x

  have hyq : (1 + x) ^ (2 ^ s) = x := by
    rw [add_pow_char_pow _ _ 2, one_pow, hxq]
    linear_combination h1_twozero (1 : H1Field)

  have hxnorm : x ^ (2 ^ s + 1) = t := by
    rw [pow_succ, hxq]
    linear_combination hx2

  have hynorm : (1 + x) ^ (2 ^ s + 1) = t := by
    rw [pow_succ, hyq]
    linear_combination hx2

  let N := r * (2 ^ s + 1)

  have hNx : x ^ N = 1 := by
    dsimp [N]
    rw [mul_comm r, pow_mul, hxnorm, ht]

  have hNy : (1 + x) ^ N = 1 := by
    dsimp [N]
    rw [mul_comm r, pow_mul, hynorm, ht]

  have he : Even (2 ^ s : ℕ) :=
    even_two.pow_of_ne_zero hs.ne'
  have ho : Odd (2 ^ s + 1 : ℕ) := by
    obtain ⟨k, hk⟩ := he
    exact ⟨k, by omega⟩
  have hNodd : Odd N :=
    (hr.odd_of_ne_two hr2).mul ho

  have hxint : IsIntegral (ZMod 2) x :=
    Algebra.IsIntegral.isIntegral x

  change HasCommonFactor N
  refine ⟨hNodd, minpoly (ZMod 2) x,
    minpoly.natDegree_pos hxint, ?_, ?_⟩
  · apply minpoly.dvd
    simp only [map_add, map_one, map_pow,
      aeval_X, hNx]
    exact h1_twozero (1 : H1Field)
  · apply minpoly.dvd
    simp only [map_add, map_one, map_pow,
      aeval_X, hNy]
    exact h1_twozero (1 : H1Field)

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a261862_R1.H1 := by
  classical
  intro d hd hd4 hd12 hM
  let s := d / 2
  let a := s / 2
  have hs : d = 2 * s := by
    dsimp [s]
    omega
  have ha : s = 2 * a := by
    dsimp [a, s]
    omega
  have hs2 : 2 < s := by
    by_contra! hh
    have hd4' : d = 4 := by omega
    exact hM 2 (by decide) (by omega)
  have hs0 : 0 < s := by omega
  have hs6 : s ≠ 6 := by omega

  have primitive : ∃ r : ℕ, r.Prime ∧ orderOf (2 : ZMod r) = s := by
    by_cases h : 7 ≤ s
    · exact H1Bang.zsigmondy s h
    · rw [show s = 4 by omega]
      refine ⟨5, by decide, (orderOf_eq_iff (by decide)).2 ⟨by decide, ?_⟩⟩
      intro m hm hm0
      interval_cases m <;> decide
  obtain ⟨r, hr, hro⟩ := primitive

  have hr2 : r ≠ 2 := by
    intro hh
    subst r
    rw [show (2 : ZMod 2) = 0 by decide,
      orderOf_zero] at hro
    omega

  have hr3 : r ≠ 3 := by
    intro hh
    subst r
    have hh := orderOf_dvd_of_pow_eq_one
      (show (2 : ZMod 3) ^ 2 = 1 by decide)
    rw [hro] at hh
    have hle := Nat.le_of_dvd
      (by decide : 0 < 2) hh
    omega

  have : Fact r.Prime := ⟨hr⟩

  have hrpow : (2 : ZMod r) ^ s = 1 := by
    rw [← hro]
    exact pow_orderOf_eq_one _

  have hrdiv : r ∣ 2 ^ s - 1 :=
    (h1_dvd_pow_iff r s).mpr hrpow

  have hhalf : (2 : ZMod r) ^ a ≠ 1 := by
    intro hh
    have hh' := orderOf_dvd_of_pow_eq_one hh
    rw [hro] at hh'
    have hap : 0 < a := by omega
    have hle := Nat.le_of_dvd hap hh'
    omega

  have hhalf_sq : ((2 : ZMod r) ^ a) ^ 2 = 1 := by
    rw [← pow_mul, show a * 2 = s by omega,
      hrpow]

  have hhalfneg : (2 : ZMod r) ^ a = -1 := by
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp
      (hhalf_sq.trans (one_pow 2).symm)).resolve_left hhalf

  have hrunit : r ∣ 2 ^ a + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hhalfneg]
    simp

  let q := (2 : ℕ) ^ s
  let N := r * (q + 1)

  have hqpos : 0 < q := by
    dsimp [q]
    positivity

  have hqmod : q % 3 = 1 := by
    dsimp [q]
    rw [ha, pow_mul, Nat.pow_mod]
    norm_num

  have hnot3 : ¬ 3 ∣ q + 1 := by
    intro hh
    have hh' := Nat.mod_eq_zero_of_dvd hh
    rw [Nat.add_mod, hqmod] at hh'
    norm_num at hh'

  have hit : HasCommonFactor N :=
    h1_lift_hit hs0 hr hr2 hro

  have hex : ∃ n : ℕ,
      HasCommonFactor n ∧ n ∣ N :=
    ⟨N, hit, dvd_refl _⟩

  let n := Nat.find hex
  have hnHit : HasCommonFactor n :=
    (Nat.find_spec hex).1
  have hnD : n ∣ N :=
    (Nat.find_spec hex).2

  have hnTerm : IsTerm n := by
    refine ⟨hnHit, ?_⟩
    intro m hlt hdiv hhit
    have hm :
        HasCommonFactor m ∧ m ∣ N :=
      ⟨hhit, hdiv.trans hnD⟩
    exact (not_lt_of_ge
      (Nat.find_min' hex hm)) hlt

  have hrn : r ∣ n := by
    by_contra hh
    have hc : Nat.Coprime n r :=
      ((Nat.coprime_or_dvd_of_prime hr n).resolve_right hh).symm
    have hqdiv : n ∣ q + 1 :=
      hc.dvd_of_dvd_mul_left hnD
    exact hnot3
      ((h1_unit_circle (p := s) hnHit hqdiv).trans hqdiv)

  have hnr : n ≠ r := by
    intro hh
    have hhHit : HasCommonFactor r := hh ▸ hnHit
    have h3 := h1_unit_circle
      (p := a) hhHit hrunit
    exact hr3
      (((Nat.dvd_prime hr).mp h3).resolve_left (by decide)).symm

  have hnnotq : ¬ n ∣ q - 1 := by
    intro hh
    obtain ⟨k, hk⟩ := hrn
    have hkdiv : k ∣ q + 1 := by
      apply Nat.dvd_of_mul_dvd_mul_left hr.pos
      rw [← hk]
      exact hnD
    have hkn : k ∣ n := by
      refine ⟨r, ?_⟩
      rw [hk, mul_comm]
    have hkdiv' : k ∣ q - 1 := hkn.trans hh
    have hk2 : k ∣ 2 := by
      have h := Nat.dvd_sub hkdiv hkdiv'
      rwa [show q + 1 - (q - 1) = 2 by omega] at h
    rcases (Nat.dvd_prime Nat.prime_two).mp hk2
      with hk1 | hk2'
    · exact hnr (by simp [hk, hk1])
    · have h2n : 2 ∣ n := by
        simpa [hk2'] using hkn
      obtain ⟨j, hj⟩ := hnHit.1
      omega

  have hfac : (q - 1) * (q + 1) = 2 ^ d - 1 := by
    have hh : (q - 1) * (q + 1) + 1 = q * q := by
      calc
        _ = (q - 1) * q + (q - 1) + 1 := by ring
        _ = (q - 1) * q + q := by omega
        _ = (q - 1 + 1) * q := by ring
        _ = q * q := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
    have hqpow : (2 : ℕ) ^ d = q * q := by
      simp only [show d = s + s by omega,
        pow_add, q]
    omega

  have hnAll : n ∣ 2 ^ d - 1 := by
    apply hnD.trans
    rw [← hfac]
    exact Nat.mul_dvd_mul hrdiv (dvd_refl _)

  refine ⟨n, hnTerm, ⟨⟨hd, ?_⟩, ?_⟩⟩
  · exact ((Nat.modEq_iff_dvd'
      (Nat.one_le_two_pow : 1 ≤ (2 : ℕ) ^ d)).mpr hnAll).symm
  · intro e he
    have hepos := he.1
    by_contra! hlt
    have heD :=
      (Nat.modEq_iff_dvd'
        (Nat.one_le_two_pow : 1 ≤ (2 : ℕ) ^ e)).mp he.2.symm
    have heR : r ∣ 2 ^ e - 1 :=
      hrn.trans heD
    have hsdvd := orderOf_dvd_of_pow_eq_one
      ((h1_dvd_pow_iff r e).mp heR)
    rw [hro] at hsdvd
    obtain ⟨k, hk⟩ := hsdvd
    have hkpos : 0 < k := by
      by_contra! hh
      have hk0 : k = 0 := by omega
      simp [hk0] at hk
      omega
    have hkle : k < 2 := by
      by_contra! hh
      have hm := Nat.mul_le_mul_left s hh
      omega
    have heq : e = s := by
      have hk1 : k = 1 := by omega
      simpa [hk1] using hk
    exact hnnotq (by simpa [heq, q] using heD)
