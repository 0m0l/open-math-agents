import OMAReductions.R_oeis_a392059_R1
import Mathlib

-- Step oeis-a392059.R1.H2: every period m of the n-th Gaussian binomial residue satisfies a n ≤ m.
-- Credit: @YevhenDiachenko0 (new proof; conjecture and sequence by Rick Zhou, OEIS A392059);
-- statement and reduction oeis-a392059.R1 as merged on main.
--
-- Proof sketch.
-- 1. Finite differences: falling (z + 1) (n + 1) - falling z (n + 1) = (n + 1) * falling z n, so a period
--    for n + 1 is a period for n (cancel n + 1 in the domain ℤ[i]); hence a period for n is one for every
--    N ≤ n.
-- 2. For N ≥ 1 and x = 0, falling 0 N = 0, so N! (1 + i) divides falling (k i) N. Taking norms,
--    2 (N!)^2 divides ∏_{j < N} (j^2 + k^2).
-- 3. Let p = 2 or p ≡ 3 (mod 4) be prime, v = v_p(k) and N = p^(v+1). For 1 ≤ J < N, v_p(J) ≤ v and
--    v_p(J^2 + k^2) ≤ 2 v_p(J) + [J = 2^v] (for p ≡ 3 mod 4, -1 is not a square mod p; for p = 2 only
--    J = 2^v has v_2(J) = v). Summing, v_p(∏) ≤ 2v + 2 v_p((N-1)!) + 1 < v_p(2 (N!)^2), a contradiction.
--    So every such p with p^e ≤ n (e = log_p n) has p^e ∣ m, hence a n ∣ m and a n ≤ m.

namespace OMA.A392059H2

open OMA.S_oeis_a392059

lemma falling_succ_left (z : GaussianInt) (n : ℕ) :
    falling (z + 1) (n + 1) = falling z n * (z + 1) := by
  unfold falling
  rw [Finset.prod_range_succ']
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    push_cast
    ring
  · simp

lemma falling_succ_right (z : GaussianInt) (n : ℕ) :
    falling z (n + 1) = falling z n * (z - n) := by
  unfold falling
  rw [Finset.prod_range_succ]

lemma natCast_ne_zero' (n : ℕ) (hn : n ≠ 0) : (n : GaussianInt) ≠ 0 := by
  intro h
  have := congrArg Zsqrtd.re h
  simp at this
  exact hn this

lemma period_down {n k : ℕ} (h : IsPeriod (n + 1) k) : IsPeriod n k := by
  refine ⟨h.1, fun x => ?_⟩
  have h1 := h.2 (x + 1)
  have h0 := h.2 x
  set w : GaussianInt := (x : GaussianInt) + (k : GaussianInt) * imaginaryUnit with hw
  have e1 : ((x + 1 : ℤ) : GaussianInt) + (k : GaussianInt) * imaginaryUnit = w + 1 := by
    rw [hw]; push_cast; ring
  have e2 : ((x + 1 : ℤ) : GaussianInt) = (x : GaussianInt) + 1 := by push_cast; ring
  rw [e1, e2] at h1
  have key : (falling (w + 1) (n + 1) - falling ((x : GaussianInt) + 1) (n + 1)) -
      (falling w (n + 1) - falling (x : GaussianInt) (n + 1)) =
      ((n + 1 : ℕ) : GaussianInt) * (falling w n - falling (x : GaussianInt) n) := by
    rw [falling_succ_left, falling_succ_left, falling_succ_right, falling_succ_right]
    push_cast
    ring
  have hd := dvd_sub h1 h0
  rw [key, Nat.factorial_succ, Nat.cast_mul, mul_assoc] at hd
  exact (mul_dvd_mul_iff_left (natCast_ne_zero' (n + 1) (Nat.succ_ne_zero n))).mp hd

lemma period_le {n k : ℕ} (h : IsPeriod n k) : ∀ N ≤ n, IsPeriod N k := by
  induction n with
  | zero =>
    intro N hN
    rwa [Nat.le_zero.mp hN]
  | succ n ih =>
    intro N hN
    rcases Nat.lt_or_ge N (n + 1) with h' | h'
    · exact ih (period_down h) N (by omega)
    · rwa [show N = n + 1 by omega]

lemma norm_term (k j : ℕ) :
    Zsqrtd.norm (((0 : ℤ) : GaussianInt) + (k : GaussianInt) * imaginaryUnit - (j : GaussianInt)) =
      (j : ℤ) ^ 2 + (k : ℤ) ^ 2 := by
  simp [Zsqrtd.norm_def, imaginaryUnit]
  try ring

lemma norm_dvd {N k : ℕ} (h : IsPeriod N k) (hN : 1 ≤ N) :
    2 * N.factorial ^ 2 ∣ ∏ j ∈ Finset.range N, (j ^ 2 + k ^ 2) := by
  have h0 := h.2 0
  have hz : falling ((0 : ℤ) : GaussianInt) N = 0 := by
    unfold falling
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hN) (by simp)
  rw [hz, sub_zero] at h0
  obtain ⟨c, hc⟩ := h0
  have hn := congrArg Zsqrtd.norm hc
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_natCast] at hn
  have h1i : Zsqrtd.norm (1 + imaginaryUnit) = 2 := by
    simp [Zsqrtd.norm_def, imaginaryUnit]
    try norm_num
  rw [h1i] at hn
  have hp : Zsqrtd.norm (falling (((0 : ℤ) : GaussianInt) + (k : GaussianInt) * imaginaryUnit) N) =
      ∏ j ∈ Finset.range N, ((j : ℤ) ^ 2 + (k : ℤ) ^ 2) := by
    unfold falling
    rw [show Zsqrtd.norm (∏ j ∈ Finset.range N,
        (((0 : ℤ) : GaussianInt) + (k : GaussianInt) * imaginaryUnit - (j : GaussianInt))) =
        ∏ j ∈ Finset.range N, Zsqrtd.norm
          (((0 : ℤ) : GaussianInt) + (k : GaussianInt) * imaginaryUnit - (j : GaussianInt)) from
      map_prod (Zsqrtd.normMonoidHom (d := -1)) _ _]
    exact Finset.prod_congr rfl fun j _ => norm_term k j
  rw [hp] at hn
  have hdz : ((2 * N.factorial ^ 2 : ℕ) : ℤ) ∣ ((∏ j ∈ Finset.range N, (j ^ 2 + k ^ 2) : ℕ) : ℤ) := by
    push_cast
    rw [hn]
    exact ⟨Zsqrtd.norm c, by ring⟩
  exact Int.natCast_dvd_natCast.mp hdz

lemma decomp {p n : ℕ} [hp : Fact p.Prime] (hn : n ≠ 0) :
    ∃ m, n = p ^ padicValNat p n * m ∧ ¬ p ∣ m := by
  obtain ⟨m, hm⟩ := pow_padicValNat_dvd (p := p) (n := n)
  refine ⟨m, hm, fun hpm => ?_⟩
  have h1 := pow_succ_padicValNat_not_dvd (p := p) hn
  generalize padicValNat p n = e at hm h1
  obtain ⟨r, hr⟩ := hpm
  exact h1 ⟨r, by rw [hm, hr, pow_succ]; ring⟩

lemma padicValNat_prod_range {p : ℕ} [Fact p.Prime] (f : ℕ → ℕ) (hf : ∀ j, f j ≠ 0) (N : ℕ) :
    padicValNat p (∏ j ∈ Finset.range N, f j) = ∑ j ∈ Finset.range N, padicValNat p (f j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ,
      padicValNat.mul (Finset.prod_ne_zero_iff.mpr fun j _ => hf j) (hf N), ih]

lemma term_bound {p k v J : ℕ} [hp : Fact p.Prime] (hp4 : p = 2 ∨ p % 4 = 3) (hk : k ≠ 0)
    (hv : padicValNat p k = v) (hJ0 : J ≠ 0) (hJ : J < p ^ (v + 1)) :
    padicValNat p (J ^ 2 + k ^ 2) ≤ 2 * padicValNat p J + (if J = 2 ^ v then 1 else 0) := by
  obtain ⟨J', hJ', hJp⟩ := decomp (p := p) hJ0
  obtain ⟨k', hk', hkp⟩ := decomp (p := p) hk
  set a := padicValNat p J with ha
  rw [hv] at hk'
  have hpos : 0 < p := hp.out.pos
  have hav : a ≤ v := by
    by_contra hcon
    have hdv : p ^ (v + 1) ∣ J := by
      rw [hJ']
      exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hJ0) hdv
    omega
  have hJ'0 : J' ≠ 0 := by rintro rfl; exact hJp (dvd_zero p)
  have hk'0 : k' ≠ 0 := by rintro rfl; exact hkp (dvd_zero p)
  have hpa : p ^ (2 * a) ≠ 0 := pow_ne_zero _ hpos.ne'
  rcases Nat.lt_or_ge a v with hlt | hge
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    have e : J ^ 2 + k ^ 2 = p ^ (2 * a) * (J' ^ 2 + p ^ (2 * (d + 1)) * k' ^ 2) := by
      rw [hJ', hk', hd]
      ring
    have hM : ¬ p ∣ J' ^ 2 + p ^ (2 * (d + 1)) * k' ^ 2 := by
      intro hdv
      have h2 : p ∣ p ^ (2 * (d + 1)) * k' ^ 2 :=
        dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      have h3 : p ∣ J' ^ 2 := (Nat.dvd_add_right h2).mp (by rwa [add_comm] at hdv)
      exact hJp (hp.out.dvd_of_dvd_pow h3)
    have hM0 : J' ^ 2 + p ^ (2 * (d + 1)) * k' ^ 2 ≠ 0 := by
      intro h0; exact hM (h0 ▸ dvd_zero p)
    rw [e, padicValNat.mul hpa hM0, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hM]
    omega
  · have hav' : a = v := le_antisymm hav hge
    have e : J ^ 2 + k ^ 2 = p ^ (2 * a) * (J' ^ 2 + k' ^ 2) := by
      rw [hJ', hk', hav']
      ring
    rcases hp4 with hp2 | h3
    · subst hp2
      have hJo : J' % 2 = 1 := by omega
      have hko : k' % 2 = 1 := by omega
      obtain ⟨r, hr⟩ : ∃ r, J' = 2 * r + 1 := ⟨J' / 2, by omega⟩
      obtain ⟨s, hs⟩ : ∃ s, k' = 2 * s + 1 := ⟨k' / 2, by omega⟩
      have eM : J' ^ 2 + k' ^ 2 = 2 * (2 * (r ^ 2 + r + s ^ 2 + s) + 1) := by
        rw [hr, hs]
        ring
      have hodd : ¬ 2 ∣ 2 * (r ^ 2 + r + s ^ 2 + s) + 1 := by omega
      have hJeq : J = 2 ^ v := by
        have hlt2 : 2 ^ v * J' < 2 ^ v * 2 := by
          rw [← pow_succ]
          rw [hJ', hav'] at hJ
          exact hJ
        have : J' < 2 := Nat.lt_of_mul_lt_mul_left hlt2
        have hJ1 : J' = 1 := by omega
        rw [hJ', hJ1, mul_one, hav']
      rw [if_pos hJeq, e, eM, ← mul_assoc, ← pow_succ,
        padicValNat.mul (pow_ne_zero (2 * a + 1) (show (2 : ℕ) ≠ 0 by norm_num))
          (show 2 * (r ^ 2 + r + s ^ 2 + s) + 1 ≠ 0 by omega), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd hodd]
    · have hM : ¬ p ∣ J' ^ 2 + k' ^ 2 := by
        intro hdv
        have hk'z : ((k' : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact hkp
        have hsq : ((J' : ℕ) : ZMod p) ^ 2 = -((k' : ℕ) : ZMod p) ^ 2 := by
          have hz : ((J' ^ 2 + k' ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdv
          push_cast at hz
          linear_combination hz
        exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hk'z hsq h3
      have hM0 : J' ^ 2 + k' ^ 2 ≠ 0 := by
        intro h0; exact hM (h0 ▸ dvd_zero p)
      rw [e, padicValNat.mul hpa hM0, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hM]
      omega

lemma val_contra {p k v : ℕ} [hp : Fact p.Prime] (hp4 : p = 2 ∨ p % 4 = 3) (hk : k ≠ 0)
    (hv : padicValNat p k = v) :
    ¬ (2 * (p ^ (v + 1)).factorial ^ 2 ∣ ∏ j ∈ Finset.range (p ^ (v + 1)), (j ^ 2 + k ^ 2)) := by
  intro hdvd
  set N := p ^ (v + 1) with hNdef
  have hpos : 0 < p := hp.out.pos
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ hpos
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hf : ∀ j, j ^ 2 + k ^ 2 ≠ 0 := fun j => by positivity
  have hP0 : (∏ j ∈ Finset.range N, (j ^ 2 + k ^ 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hf j
  have hle : padicValNat p (2 * N.factorial ^ 2) ≤
      padicValNat p (∏ j ∈ Finset.range N, (j ^ 2 + k ^ 2)) :=
    (padicValNat_dvd_iff_le hP0).mp (dvd_trans pow_padicValNat_dvd hdvd)
  -- left side
  have hfac0 : N.factorial ≠ 0 := Nat.factorial_ne_zero N
  have hfac' : padicValNat p (∏ i ∈ Finset.range N, (i + 1)) =
      ∑ i ∈ Finset.range N, padicValNat p (i + 1) :=
    padicValNat_prod_range (fun j => j + 1) (fun j => Nat.succ_ne_zero j) N
  have hfac : padicValNat p N.factorial = ∑ j ∈ Finset.range M, padicValNat p (j + 1) + (v + 1) := by
    rw [← Finset.prod_range_add_one_eq_factorial, hfac', hM, Finset.sum_range_succ, ← hM, hNdef,
      padicValNat.prime_pow]
  have hL : padicValNat p (2 * N.factorial ^ 2) =
      padicValNat p 2 + 2 * (∑ j ∈ Finset.range M, padicValNat p (j + 1) + (v + 1)) := by
    rw [padicValNat.mul (show (2 : ℕ) ≠ 0 by norm_num) (pow_ne_zero 2 hfac0), padicValNat.pow _ _,
      hfac]
  -- right side
  have hR : padicValNat p (∏ j ∈ Finset.range N, (j ^ 2 + k ^ 2)) =
      ∑ j ∈ Finset.range M, padicValNat p ((j + 1) ^ 2 + k ^ 2) + 2 * v := by
    have hprod' : padicValNat p (∏ j ∈ Finset.range N, (j ^ 2 + k ^ 2)) =
        ∑ j ∈ Finset.range N, padicValNat p (j ^ 2 + k ^ 2) :=
      padicValNat_prod_range (fun j => j ^ 2 + k ^ 2) hf N
    rw [hprod', hM, Finset.sum_range_succ']
    congr 1
    rw [show (0 : ℕ) ^ 2 + k ^ 2 = k ^ 2 by ring, padicValNat.pow _ _, hv]
  have hterm : ∀ j ∈ Finset.range M, padicValNat p ((j + 1) ^ 2 + k ^ 2) ≤
      2 * padicValNat p (j + 1) + (if j + 1 = 2 ^ v then 1 else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    exact term_bound hp4 hk hv (Nat.succ_ne_zero j) (by omega)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hcount : ∑ j ∈ Finset.range M, (if j + 1 = 2 ^ v then 1 else 0) ≤ 1 := by
    rw [← Finset.card_filter]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    omega
  have h2 : padicValNat p 2 ≥ 0 := Nat.zero_le _
  rw [hL, hR] at hle
  omega

theorem h2 : OMA.R_oeis_a392059_R1.H2 := by
  intro n hn m hm
  have hper : IsPeriod n m := hm
  have hm0 : m ≠ 0 := hper.1.ne'
  have hdiv : ∀ p ∈ n.primesLE.filter (fun p => p = 2 ∨ p % 4 = 3), p ^ Nat.log p n ∣ m := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primesLE] at hp
    obtain ⟨⟨_, hpp⟩, hp4⟩ := hp
    haveI := Fact.mk hpp
    by_contra hnd
    have hve : padicValNat p m < Nat.log p n := by
      by_contra hcon
      push_neg at hcon
      exact hnd (dvd_trans (pow_dvd_pow p hcon) pow_padicValNat_dvd)
    have hN : p ^ (padicValNat p m + 1) ≤ n :=
      le_trans (Nat.pow_le_pow_right hpp.pos hve) (Nat.pow_log_le_self p hn.ne')
    have hperN := period_le hper _ hN
    exact val_contra hp4 hm0 rfl (norm_dvd hperN (Nat.one_le_pow _ _ hpp.pos))
  have hdz : ((a n : ℕ) : ℤ) ∣ (m : ℤ) := by
    unfold a
    push_cast
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => by exact_mod_cast hdiv p hp
    intro p hp q hq hpq
    have hp' := Finset.mem_coe.mp hp
    have hq' := Finset.mem_coe.mp hq
    rw [Finset.mem_filter, Nat.mem_primesLE] at hp' hq'
    have hc : Nat.Coprime (p ^ Nat.log p n) (q ^ Nat.log q n) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hp'.1.2 hq'.1.2).mpr hpq)
    have := Nat.isCoprime_iff_coprime.mpr hc
    simpa [Function.onFun] using this
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Int.natCast_dvd_natCast.mp hdz)

end OMA.A392059H2

theorem OMA.solution : OMA.R_oeis_a392059_R1.H2 := OMA.A392059H2.h2
