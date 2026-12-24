import OMAStatements.S_oeis_a158361

-- Reduction oeis-a158361.R3 of A158361. Credit: @0thomas
-- For every odd prime p we first rule out ALL nontrivial perfect powers p^4+16.
-- We then reflect the large divisors in the convolution of Moebius and log.
-- Both remaining sums run only up to p^2 and neither needs Moebius at p^4+16.

namespace OMA.R_oeis_a158361_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/proofs/oeis-a255134.lean#L188-L197 (via LTS Wiki)
lemma unit_pow_four (u : GaussianInt) (hu : IsUnit u) : u ^ 4 = 1 := by
  have hn : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) u).mpr hu
  rw [Zsqrtd.norm_def] at hn
  obtain ⟨a, b⟩ := u
  simp only at hn
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> simp_all <;> decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/proofs/oeis-a255134.lean#L331-L333 (via LTS Wiki)
lemma norm_pow' (w : GaussianInt) : ∀ n : ℕ, (w ^ n).norm = w.norm ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, Zsqrtd.norm_mul, norm_pow' w n, pow_succ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/proofs/oeis-a000215.R1.H3.R1.H1.R1.H1.R2.H2.lean#L29-L35 (via LTS Wiki)
lemma gaussian_re_dvd_re_odd_pow (z : GaussianInt) {e : ℕ} (he : Odd e) :
    z.re ∣ (z ^ e).re := by
  obtain ⟨w, hw⟩ := he.add_dvd_pow_add_pow z (star z)
  have h := congrArg (fun v : GaussianInt => v.re) hw
  simp only [← star_pow, Zsqrtd.re_add, Zsqrtd.re_star, Zsqrtd.re_mul,
    Zsqrtd.im_add, Zsqrtd.im_star, add_neg_cancel, mul_zero, zero_mul, add_zero] at h
  exact ⟨w.re, by linarith only [h]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/BealConjecture.beal_conjecture.R1.H2.R2.H2.R1.H1.R1.lean#L142-L151 (via LTS Wiki)
lemma expand (z : GaussianInt) (k : ℕ) : ∃ h j : ℤ,
    (z^(k+1)).re=z.re^(k+1)+z.im^2*h ∧
    (z^(k+1)).im=z.im*((k+1:ℕ)*z.re^k+z.im^2*j) := by
  induction k with
  | zero => exact ⟨0,0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨h,j,hr,hi⟩ := ih
    refine ⟨h*z.re-((k+1:ℕ)*z.re^k+z.im^2*j),h+j*z.re,?_,?_⟩ <;>
      rw [pow_succ z (k+1)] <;> simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,hr,hi] <;>
      push_cast <;> simp only [pow_succ] <;> ring

-- An explicit Bezout identity, using p^2 = 8t+1, makes the two conjugates coprime.
lemma quartic_coprime {p : ℕ} (ho : Odd p) :
    IsCoprime (⟨(p : ℤ)^2, 4⟩ : GaussianInt) (⟨(p : ℤ)^2, -4⟩ : GaussianInt) := by
  obtain ⟨t, ht⟩ := Int.eight_dvd_sq_sub_one_of_odd (k := (p : ℤ)) (by exact_mod_cast ho)
  have he : (p : ℤ)^2 = 8*t+1 := by linarith
  rw [he]
  refine ⟨⟨-4*t, 2+t⟩, ⟨4*t+1, 2-t⟩, ?_⟩
  ext <;> simp <;> ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/proofs/oeis-a255134.lean#L336-L417 (via LTS Wiki)
-- Adapted the extraction of an odd root up to a unit to the conjugates p^2 ± 4i.
lemma quartic_root {p y k : ℕ} (ho : Odd p) (hk : Odd k) (h : p^4+16 = y^k) :
    ∃ w : GaussianInt, w^k = ⟨(p : ℤ)^2, 4⟩ ∧ w.norm = y := by
  have he : (p : ℤ)^4+16 = (y : ℤ)^k := by exact_mod_cast h
  have hz : (⟨(p : ℤ)^2, 4⟩ : GaussianInt) * ⟨(p : ℤ)^2, -4⟩ =
      ((y : ℤ) : GaussianInt)^k := by
    rw [← Int.cast_pow, ← he, Zsqrtd.intCast_val]
    ext <;> simp <;> ring
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' (quartic_coprime ho) hz
  have hu4 : (u : GaussianInt)^4 = 1 := unit_pow_four _ u.isUnit
  obtain ⟨j, hj⟩ := hk
  have huk : (u : GaussianInt) = ((u : GaussianInt)^k)^k := by
    rw [← pow_mul, show k*k = 4*(j*j+j)+1 by rw [hj]; ring, pow_add, pow_mul,
        hu4, one_pow, one_mul, pow_one]
  let w : GaussianInt := d * (u : GaussianInt)^k
  have hw : w^k = ⟨(p : ℤ)^2, 4⟩ := by unfold w; rw [mul_pow, ← huk, hu]
  refine ⟨w, hw, ?_⟩
  apply (pow_left_inj₀ (GaussianInt.norm_nonneg w) (Int.natCast_nonneg y)
    (show k ≠ 0 by omega)).mp
  rw [← norm_pow', hw, Zsqrtd.norm_def, ← he]
  ring

-- For u = 1+4i, the imaginary part of u^n carries exactly the lower power of 2
-- in u^n-1. Odd n starts the induction, and squaring doubles the common factor.
lemma lift_four (n : ℕ) (hn : 0 < n) :
    ∃ d a b : ℤ, 0 < d ∧
      ((⟨1,4⟩ : GaussianInt)^n).re = 1 + 8*d*a ∧
      ((⟨1,4⟩ : GaussianInt)^n).im = 4*d*(2*b+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · obtain ⟨d,a,b,hd,ha,hb⟩ := ih r (by omega) (by omega)
      refine ⟨2*d, a + 4*d*a^2 - d*(2*b+1)^2, b + 4*d*a*(2*b+1), by omega, ?_, ?_⟩ <;>
        rw [hr, pow_add] <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, ha, hb] <;> ring
    · obtain ⟨a,b,ha,hb⟩ := expand (⟨1,4⟩ : GaussianInt) (2*r)
      rw [hr]
      refine ⟨1, 2*a, (r : ℤ) + 8*b, by decide, ?_, ?_⟩
      · rw [ha]; simp; ring
      · rw [hb]; simp; ring

lemma im_ne_four {k : ℕ} (hk : 1 < k) : ((⟨1,4⟩ : GaussianInt)^k).im ≠ 4 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨d,a,b,hd,ha,hb⟩ := lift_four n (by omega)
  rw [pow_succ, Zsqrtd.im_mul, ha, hb]
  intro he
  have hzero : d*(8*a+2*b+1) = 0 := by
    change (1+8*d*a)*4 + 4*d*(2*b+1)*1 = 4 at he
    linarith only [he]
  have := (mul_eq_zero.mp hzero).resolve_left hd.ne'
  omega

lemma quartic_window {p : ℕ} (hp : 3 ≤ p) :
    (p^2)^2 < p^4+16 ∧ p^4+16 < (p^2+1)^2 := by
  constructor <;> nlinarith [Nat.pow_le_pow_left hp 2]

lemma quartic_nonsquare {p : ℕ} (hp : 3 ≤ p) (a : ℕ) : p^4+16 ≠ a^2 := by
  obtain ⟨hl,hu⟩ := quartic_window hp
  rcases le_or_gt a (p^2) with ha | ha
  · exact (lt_of_le_of_lt (Nat.pow_le_pow_left ha 2) hl).ne'
  · exact (lt_of_lt_of_le hu (Nat.pow_le_pow_left ha 2)).ne

lemma quartic_mod_five (p : ℕ) : (p^4+16)%5 = 1 ∨ (p^4+16)%5 = 2 := by
  rw [Nat.add_mod, Nat.pow_mod]
  have h := Nat.mod_lt p (by decide : 0 < 5)
  generalize p % 5 = r at *
  interval_cases r <;> decide

lemma root_real_unit {p y k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : Odd k)
    (hk3 : 3 ≤ k) (h : p^4+16 = y^k) (w : GaussianInt)
    (hw : w^k = ⟨(p : ℤ)^2,4⟩) (hn : w.norm = y) :
    w.re = 1 ∨ w.re = -1 := by
  have hy : y < p^2 := by
    by_contra! hle
    have h9 := Nat.pow_le_pow_left hp3 2
    have h81 := Nat.pow_le_pow_left hp3 4
    have hpow := (Nat.pow_le_pow_left hle 3).trans
      (Nat.pow_le_pow_right (show 0 < y by omega) hk3)
    nlinarith [Nat.mul_le_mul_right (p^4) h9]
  have hreal : w.re ∣ (p : ℤ)^2 := by
    have hr := gaussian_re_dvd_re_odd_pow w hk
    rwa [hw] at hr
  have hd : w.re.natAbs ∣ p^2 := by
    have hd' := Int.natAbs_dvd_natAbs.mpr hreal
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using hd'
  have hlt : w.re.natAbs < p := by
    have hy' : (y : ℤ) < (p : ℤ)^2 := by exact_mod_cast hy
    rw [Zsqrtd.norm_def] at hn
    by_contra! hge
    have hge' : (p : ℤ)^2 ≤ (w.re.natAbs : ℤ)^2 := by
      exact_mod_cast Nat.pow_le_pow_left hge 2
    rw [Int.natAbs_pow_two] at hge'
    nlinarith [sq_nonneg w.im]
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp hd
  have ha0 : a = 0 := by
    by_contra hn0
    have := Nat.pow_le_pow_right hp.pos (show 1 ≤ a by omega)
    rw [pow_one] at this
    omega
  rw [ha0, pow_zero] at ha
  simpa using Int.natAbs_eq_iff.mp ha

lemma norm_seventeen {p y k : ℕ} (ho : Odd p) (hk : 0 < k)
    (h : p^4+16 = y^k) (w : GaussianInt) (hn : w.norm = y)
    (ha : w.re = 1 ∨ w.re = -1) (hd : w.im ∣ 4) :
    y = 17 ∧ (w.im = 4 ∨ w.im = -4) := by
  have hyo : Odd y := by
    apply (Nat.odd_pow_iff hk.ne').mp
    rw [← h]
    exact ho.pow.add_even (by decide : Even (16 : ℕ))
  have hy2 : y ≠ 2 := by intro he; rw [he] at hyo; exact (by decide : ¬ Odd (2 : ℕ)) hyo
  have hy5 : y ≠ 5 := by
    intro he
    have h5 := quartic_mod_five p
    have h0 := Nat.mod_eq_zero_of_dvd (show 5 ∣ p^4+16 by
      rw [h, he]; exact dvd_pow_self 5 hk.ne')
    omega
  have hb : w.im.natAbs ∣ 2^2 :=
    Int.natAbs_dvd_natAbs.mpr hd
  obtain ⟨m, hm, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hb
  have he' := Int.natAbs_eq_iff.mp he
  have hnorm : 1 + w.im^2 = (y : ℤ) := by
    rw [Zsqrtd.norm_def] at hn
    rcases ha with ha | ha <;> rw [ha] at hn <;> nlinarith
  interval_cases m <;> rcases he' with he' | he' <;>
    norm_num at he' <;> rw [he'] at hnorm <;> norm_num at hnorm <;> omega

lemma pow_seventeen_exp {p k : ℕ} (hk : Odd k) (h : p^4+16 = 17^k) :
    ∃ r : ℕ, k = 4*r+1 := by
  obtain ⟨j,hj⟩ := hk
  rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨r, by omega⟩
  · have hm : (17:ℕ)^k % 5 = 3 := by
      rw [show k = 4*r+3 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (17^4),
        show (17:ℕ)^4 % 5 = 1 by decide, one_pow]
      decide
    have hf := quartic_mod_five p
    rw [h] at hf
    omega

lemma odd_power_impossible {p y k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : Odd k)
    (hk3 : 3 ≤ k) (h : p^4+16 = y^k) : False := by
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨w, hw, hn⟩ := quartic_root ho hk h
  have ha := root_real_unit hp hp3 hk hk3 h w hw hn
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨s,t,hr,hi⟩ := expand w j
  rw [Nat.succ_eq_add_one] at hj
  rw [← hj, hw] at hr hi
  change (p : ℤ)^2 = w.re^k + w.im^2*s at hr
  change (4 : ℤ) = w.im * ((k : ℤ)*w.re^j + w.im^2*t) at hi
  obtain ⟨hy,hb⟩ := norm_seventeen ho (by omega) h w hn ha ⟨_,hi⟩
  subst y
  obtain ⟨r,hk4⟩ := pow_seventeen_exp hk h
  have hbs : w.im^2 = 16 := by rcases hb with h' | h' <;> rw [h'] <;> decide
  have hra : w.re = 1 := by
    rcases ha with h' | h'
    · exact h'
    rw [h', hk.neg_one_pow, hbs] at hr
    obtain ⟨z,hz⟩ := Int.eight_dvd_sq_sub_one_of_odd (k := (p : ℤ)) (by exact_mod_cast ho)
    omega
  have hib : w.im = 4 := by
    rw [hra, one_pow, hbs] at hi
    rcases hb with h' | h'
    · exact h'
    rw [h'] at hi
    omega
  have hwe : w = ⟨1,4⟩ := Zsqrtd.ext hra hib
  apply im_ne_four (k := k) (by omega)
  rw [← hwe, hw]

lemma no_nontrivial_power {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (y k : ℕ) (hk : 1 < k) : p^4+16 ≠ y^k := by
  intro h
  rcases Nat.even_or_odd k with ⟨j,hj⟩ | ho
  · rw [hj, pow_add, ← sq] at h
    exact quartic_nonsquare hp3 _ h
  · have h3 : 3 ≤ k := by obtain ⟨j,hj⟩ := ho; omega
    exact odd_power_impossible hp hp3 ho h3 h

lemma prime_power_iff_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    IsPrimePow (p^4+16) ↔ (p^4+16).Prime := by
  refine ⟨fun h => ?_, fun h => h.prime.isPrimePow⟩
  obtain ⟨y,k,hy,hk,he⟩ := (isPrimePow_nat_iff _).mp h
  rcases eq_or_ne k 1 with rfl | hn
  · rwa [← he, pow_one]
  · exact (no_nontrivial_power hp hp3 y k (by omega) he.symm).elim

open Finset ArithmeticFunction

-- The two inequalities express the square-root cutoff without rounding.
lemma divisor_reflection {n m d : ℕ} (hlo : m^2 < n) (hhi : n < (m+1)^2) (hd : d ∣ n) :
    ¬ n/d ≤ m ↔ d ≤ m := by
  have he := Nat.mul_div_cancel' hd
  rw [not_le]
  constructor
  · intro h
    by_contra! h'
    have hmul := Nat.mul_le_mul (Nat.succ_le_of_lt h') (Nat.succ_le_of_lt h)
    rw [he] at hmul
    exact hhi.not_ge (by simpa only [sq] using hmul)
  · intro h
    by_contra! h'
    have hmul := Nat.mul_le_mul h h'
    rw [he] at hmul
    exact hlo.not_ge (by simpa only [sq] using hmul)

lemma reflect_sum {n m : ℕ} (hlo : m^2 < n) (hhi : n < (m+1)^2)
    (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ n.divisors, f d (n/d)) =
      (∑ d ∈ n.divisors with d ≤ m, f d (n/d)) +
      (∑ d ∈ n.divisors with d ≤ m, f (n/d) d) := by
  rw [← sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ m) (fun d => f d (n/d))]
  congr 1
  rw [sum_filter, sum_filter, ← Nat.sum_div_divisors n (fun d => if ¬ d ≤ m then f d (n/d) else 0)]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hdn,hn⟩ := Nat.mem_divisors.mp hd
  rw [Nat.div_div_self hdn hn, if_congr (divisor_reflection hlo hhi hdn) rfl rfl]

lemma mangoldt_reflection {p : ℕ} (hp : 3 ≤ p) :
    let n := p^4+16
    vonMangoldt n =
      (∑ d ∈ n.divisors with d ≤ p^2, (moebius d : ℝ) * Real.log (n/d : ℕ)) +
      (∑ d ∈ n.divisors with 1 < d ∧ d ≤ p^2, (moebius (n/d) : ℝ) * Real.log d) := by
  intro n
  obtain ⟨hl,hu⟩ := quartic_window hp
  have hconv : vonMangoldt n = ∑ d ∈ n.divisors, (moebius d : ℝ) * Real.log (n/d : ℕ) := by
    rw [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
    simp only [intCoe_apply, log_apply]
    exact Nat.sum_divisorsAntidiagonal (fun d e => (moebius d : ℝ) * Real.log e)
  rw [hconv, reflect_sum hl hu (fun d e => (moebius d : ℝ) * Real.log e)]
  congr 1
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun d hd => ?_
  by_cases hd1 : 1 < d
  · simp only [hd1, true_and, n]
  · have hd0 := Nat.pos_of_mem_divisors hd
    have : d = 1 := by omega
    simp [this]

lemma exact_detection {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    let n := p^4+16
    (∑ d ∈ n.divisors with d ≤ p^2, (moebius d : ℝ) * Real.log (n/d : ℕ)) +
    (∑ d ∈ n.divisors with 1 < d ∧ d ≤ p^2, (moebius (n/d) : ℝ) * Real.log d) =
      if n.Prime then Real.log n else 0 := by
  intro n
  rw [← mangoldt_reflection hp3]
  by_cases h : n.Prime
  · rw [if_pos h, vonMangoldt_apply_prime h]
  · rw [if_neg h]
    exact vonMangoldt_eq_zero_iff.mpr (mt (prime_power_iff_prime hp hp3).mp h)

-- H1 concerns the roots of the quartic modulo d, with coefficients depending
-- on the small divisor. H2 concerns cancellation of Moebius on the cofactor.
-- The common threshold makes the two one-sided estimates sufficient.

def H1 : Prop :=
  ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
    let P := (Ioc X (2*X)).filter Nat.Prime
    (P.card : ℝ) * Real.log 17 <
      ∑ p ∈ P, ∑ d ∈ (p^4+16).divisors with d ≤ p^2,
        (moebius d : ℝ) * Real.log ((p^4+16)/d : ℕ)

def H2 : Prop :=
  ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
    let P := (Ioc X (2*X)).filter Nat.Prime
    (-((P.card : ℝ) * Real.log 17)) ≤
      ∑ p ∈ P, ∑ d ∈ (p^4+16).divisors with 1 < d ∧ d ≤ p^2,
        (moebius ((p^4+16)/d) : ℝ) * Real.log d

lemma block_identity (X : ℕ) (hX : 2 ≤ X) :
    let P := (Ioc X (2*X)).filter Nat.Prime
    (∑ p ∈ P, ∑ d ∈ (p^4+16).divisors with d ≤ p^2,
        (moebius d : ℝ) * Real.log ((p^4+16)/d : ℕ)) +
    (∑ p ∈ P, ∑ d ∈ (p^4+16).divisors with 1 < d ∧ d ≤ p^2,
        (moebius ((p^4+16)/d) : ℝ) * Real.log d) =
      ∑ p ∈ P with (p^4+16).Prime, Real.log (p^4+16 : ℕ) := by
  intro P
  rw [← sum_add_distrib]
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpX,hprime⟩ := mem_filter.mp hp
  have := (mem_Ioc.mp hpX).1
  exact exact_detection hprime (by omega)

lemma block_upper (X : ℕ) :
    let P := (Ioc X (2*X)).filter Nat.Prime
    let Q := P.filter (fun p => (p^4+16).Prime)
    ∑ p ∈ Q, Real.log (p^4+16 : ℕ) ≤ (Q.card : ℝ) * Real.log ((2*X)^4+16 : ℕ) := by
  intro P Q
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro p hp
  have hpx := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.add_le_add_right (Nat.pow_le_pow_left hpx 4) 16

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a158361.main := by
  rintro h1 ⟨M,h2⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro K
  obtain ⟨X,hX,hA⟩ := h1 (max 2 (max K M))
  have hB := h2 X (by omega)
  have he := block_identity X (by omega)
  dsimp only at hA hB he
  have hpos := lt_of_lt_of_eq (add_lt_add_of_lt_of_le hA hB) he
  rw [add_neg_cancel] at hpos
  obtain ⟨p,hp,_⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨hm,hq⟩ := mem_filter.mp hp
  obtain ⟨hi,hp'⟩ := mem_filter.mp hm
  have := (mem_Ioc.mp hi).1
  exact ⟨p, ⟨hp', hq⟩, by omega⟩

end OMA.R_oeis_a158361_R3
