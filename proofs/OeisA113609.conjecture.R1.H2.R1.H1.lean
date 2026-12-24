import OMAReductions.R_OeisA113609_conjecture_R1_H2_R1
import Mathlib

-- x^2 + 2 = y^s with s an odd prime, y odd and x^2 >= 10^6 is impossible.
-- Plan:
--  (1) Z[sqrt(-2)] is norm-Euclidean, so x + sqrt(-2) is, up to a unit, an s-th power
--      (a + b sqrt(-2))^s; norms give y = a^2 + 2 b^2 and the sqrt(-2)-coordinate gives
--      b dvd 1, hence y = a^2 + 2.
--  (2) With s = 2m+1 the pair (x, y^m) solves X^2 + 2 = (a^2+2) Z^2.  A descent shows that
--      Z = y^m is the second coordinate of some orbit point (a + theta) eps^k, where
--      theta^2 = y and eps = a^2 + 1 + a theta, so 2^k y^m is the theta-coordinate of
--      (a + theta)^(2k+1).
--  (3) For a suitable prime q dividing y, lifting the exponent in Z[theta] gives
--      q^m dvd 2k+1, so k >= m, while the orbit grows at least like (2a^2+1)^k.
--      This forces a = 1, y = 3, m = 1, s = 3 and x = 5, against x^2 >= 10^6.

namespace OMAH1

-- Part 1: Euclidean division in Z[sqrt(-2)]

def rnd (c n : ℤ) : ℤ := (2 * c + n) / (2 * n)

lemma rnd_spec (c n : ℤ) (hn : 0 < n) : (2 * (c - n * rnd c n)) ^ 2 ≤ n ^ 2 := by
  unfold rnd
  have h1 := Int.emod_add_mul_ediv (2 * c + n) (2 * n)
  have h2 := Int.emod_nonneg (2 * c + n) (show (2 * n) ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (2 * c + n) (show (0:ℤ) < 2 * n by omega)
  have h4 : 2 * (c - n * ((2 * c + n) / (2 * n))) = (2 * c + n) % (2 * n) - n := by linarith
  rw [h4]
  nlinarith

lemma int_key (a1 a2 b1 b2 q1 q2 n : ℤ) (hn : n = b1 ^ 2 + 2 * b2 ^ 2) (hpos : 0 < n)
    (h1 : (2 * (a1 * b1 + 2 * a2 * b2 - n * q1)) ^ 2 ≤ n ^ 2)
    (h2 : (2 * (a2 * b1 - a1 * b2 - n * q2)) ^ 2 ≤ n ^ 2) :
    (a1 - (b1 * q1 - 2 * b2 * q2)) ^ 2 + 2 * (a2 - (b1 * q2 + b2 * q1)) ^ 2 < n := by
  have key : ((a1 - (b1 * q1 - 2 * b2 * q2)) ^ 2 + 2 * (a2 - (b1 * q2 + b2 * q1)) ^ 2) * n
      = (a1 * b1 + 2 * a2 * b2 - n * q1) ^ 2 + 2 * (a2 * b1 - a1 * b2 - n * q2) ^ 2 := by
    subst hn; ring
  by_contra hge
  have h3 := mul_le_mul_of_nonneg_right (not_lt.mp hge) hpos.le
  nlinarith

lemma norm_eq2 (z : ℤ√(-2)) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

lemma norm_pos2 {z : ℤ√(-2)} (hz : z ≠ 0) : 0 < z.norm := by
  have h0 := Zsqrtd.norm_nonneg (by norm_num : (-2:ℤ) ≤ 0) z
  have h1 : z.norm ≠ 0 := fun h => hz ((Zsqrtd.norm_eq_zero_iff (by norm_num) z).1 h)
  omega

def qdiv (x y : ℤ√(-2)) : ℤ√(-2) :=
  ⟨rnd (x.re * y.re + 2 * x.im * y.im) (y.re ^ 2 + 2 * y.im ^ 2),
   rnd (x.im * y.re - x.re * y.im) (y.re ^ 2 + 2 * y.im ^ 2)⟩

lemma qdiv_lt (x : ℤ√(-2)) {y : ℤ√(-2)} (hy : y ≠ 0) :
    (x - y * qdiv x y).norm < y.norm := by
  have hn := norm_pos2 hy
  rw [norm_eq2] at hn ⊢
  rw [norm_eq2]
  have h1 := rnd_spec (x.re * y.re + 2 * x.im * y.im) _ hn
  have h2 := rnd_spec (x.im * y.re - x.re * y.im) _ hn
  have h3 := int_key x.re x.im y.re y.im _ _ _ rfl hn h1 h2
  have hre : (x - y * qdiv x y).re = x.re -
      (y.re * rnd (x.re * y.re + 2 * x.im * y.im) (y.re ^ 2 + 2 * y.im ^ 2) -
        2 * y.im * rnd (x.im * y.re - x.re * y.im) (y.re ^ 2 + 2 * y.im ^ 2)) := by
    simp [qdiv]; ring
  have him : (x - y * qdiv x y).im = x.im -
      (y.re * rnd (x.im * y.re - x.re * y.im) (y.re ^ 2 + 2 * y.im ^ 2) +
        y.im * rnd (x.re * y.re + 2 * x.im * y.im) (y.re ^ 2 + 2 * y.im ^ 2)) := by
    simp [qdiv]
  rw [hre, him]
  exact h3

instance instEuclid : EuclideanDomain (ℤ√(-2)) :=
  { Zsqrtd.commRing, Zsqrtd.nontrivial with
    quotient := qdiv
    remainder := fun x y => x - y * qdiv x y
    quotient_zero := by
      intro a
      ext <;> simp [qdiv, rnd]
    quotient_mul_add_remainder_eq := fun a b => by ring
    r := _
    r_wellFounded := (measure fun z : ℤ√(-2) => z.norm.natAbs).wf
    remainder_lt := fun a b hb => by
      show (a - b * qdiv a b).norm.natAbs < b.norm.natAbs
      exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (Zsqrtd.norm_nonneg (by norm_num) _)
        (qdiv_lt a hb)
    mul_left_not_lt := fun a b hb => by
      show ¬ (a * b).norm.natAbs < a.norm.natAbs
      rw [Zsqrtd.norm_mul, Int.natAbs_mul]
      have h1 : 0 < b.norm.natAbs := Int.natAbs_pos.mpr (norm_pos2 hb).ne'
      exact not_lt.mpr (Nat.le_mul_of_pos_right _ h1) }

lemma im_dvd_pow_im (z : ℤ√(-2)) (n : ℕ) : z.im ∣ (z ^ n).im := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_left _ _) (Dvd.dvd.mul_right ih _)

lemma exists_sq_add_two (x y s : ℕ) (hs : s % 2 = 1) (hy : y % 2 = 1)
    (h : x ^ 2 + 2 = y ^ s) : ∃ a : ℤ, (y : ℤ) = a ^ 2 + 2 := by
  have hx : x % 2 = 1 := by
    have h1 : (y ^ s) % 2 = 1 := by rw [Nat.pow_mod, hy, Nat.one_pow]
    have h2 : (x ^ 2 + 2) % 2 = 1 := by rw [h]; exact h1
    have h3 : x ^ 2 % 2 = 1 := by omega
    rcases Nat.mod_two_eq_zero_or_one x with h4 | h4
    · rw [Nat.pow_mod, h4] at h3; simp at h3
    · exact h4
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (x : ℤ) = 2 * j + 1 := ⟨((x / 2 : ℕ) : ℤ), by omega⟩
  have hcop : IsCoprime (⟨x, 1⟩ : ℤ√(-2)) ⟨x, -1⟩ := by
    refine ⟨⟨3 * x, 3 * (j ^ 2 + j) + 2 - 3⟩, ⟨0, -(3 * (j ^ 2 + j) + 2)⟩, ?_⟩
    ext
    · simp; rw [hj]; ring
    · simp; ring
  have hmul : (⟨x, 1⟩ : ℤ√(-2)) * ⟨x, -1⟩ = ((y : ℤ) : ℤ√(-2)) ^ s := by
    have h1 : ((y : ℤ) : ℤ√(-2)) ^ s = (((x : ℤ) ^ 2 + 2 : ℤ) : ℤ√(-2)) := by
      rw [← Int.cast_pow]
      congr 1
      exact_mod_cast h.symm
    rw [h1]
    ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast]; ring
    · simp only [Zsqrtd.im_mul, Zsqrtd.im_intCast]; ring
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hmul
  have hnu : (u : ℤ√(-2)).norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) _).2 u.isUnit
  rw [norm_eq2] at hnu
  have hu0 : (u : ℤ√(-2)).im = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · nlinarith [sq_nonneg (u : ℤ√(-2)).re]
    · nlinarith [sq_nonneg (u : ℤ√(-2)).re]
  have hnorm : (d ^ s * (u : ℤ√(-2))).norm = (⟨x, 1⟩ : ℤ√(-2)).norm := by rw [hu]
  have hpow : (d ^ s).norm = d.norm ^ s := map_pow (Zsqrtd.normMonoidHom (d := -2)) d s
  rw [Zsqrtd.norm_mul, hpow, norm_eq2 (u : ℤ√(-2)), hnu, mul_one, norm_eq2 ⟨x, 1⟩] at hnorm
  have hys : (d.norm) ^ s = (y : ℤ) ^ s := by
    rw [hnorm]
    have : ((x ^ 2 + 2 : ℕ) : ℤ) = ((y ^ s : ℕ) : ℤ) := by rw [h]
    push_cast at this
    simpa using this
  have hdn : d.norm = (y : ℤ) :=
    (pow_left_inj₀ (Zsqrtd.norm_nonneg (by norm_num) d) (by positivity) (by omega)).mp hys
  have him : (d ^ s * (u : ℤ√(-2))).im = 1 := by rw [hu]
  rw [Zsqrtd.im_mul, hu0, mul_zero, zero_add] at him
  have hdvd : d.im ∣ 1 := by
    have h1 : d.im ∣ (d ^ s).im * (u : ℤ√(-2)).re := Dvd.dvd.mul_right (im_dvd_pow_im d s) _
    rwa [him] at h1
  have hsq : d.im ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with h1 | h1 <;> rw [h1] <;> norm_num
  refine ⟨d.re, ?_⟩
  rw [← hdn, norm_eq2, hsq]; ring

-- Part 2: the orbit of (a, 1) for X^2 + 2 = (a^2+2) Z^2, and the descent

def orb (a : ℤ) : ℕ → ℤ × ℤ
  | 0 => (a, 1)
  | k + 1 => ((a ^ 2 + 1) * (orb a k).1 + a * (a ^ 2 + 2) * (orb a k).2,
              a * (orb a k).1 + (a ^ 2 + 1) * (orb a k).2)

lemma orb_inv (a : ℤ) (k : ℕ) :
    (orb a k).1 ^ 2 + 2 = (a ^ 2 + 2) * (orb a k).2 ^ 2 := by
  induction k with
  | zero => simp [orb]
  | succ k ih => simp only [orb]; linear_combination ih

lemma orb_back (a : ℤ) (k : ℕ) :
    (a ^ 2 + 1) * (orb a (k + 1)).2 - a * (orb a (k + 1)).1 = (orb a k).2 := by
  simp only [orb]; ring

lemma orb_lower (a : ℤ) (ha : 1 ≤ a) (k : ℕ) :
    a * (orb a k).2 ≤ (orb a k).1 ∧ (2 * a ^ 2 + 1) ^ k ≤ (orb a k).2 := by
  induction k with
  | zero => simp [orb]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hZ : 0 < (orb a k).2 := lt_of_lt_of_le (by positivity) h2
    have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℤ) ≤ a)
    have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℤ) ≤ 2 * a ^ 2 + 1)
    simp only [orb]
    constructor
    · nlinarith
    · rw [pow_succ]; nlinarith

lemma descent (a : ℤ) (ha : 1 ≤ a) : ∀ (N : ℕ) (X Z : ℤ), Z ≤ N → 1 ≤ Z →
    X ^ 2 + 2 = (a ^ 2 + 2) * Z ^ 2 → ∃ k, Z = (orb a k).2 := by
  intro N
  induction N with
  | zero => intro X Z h1 h2 _; simp at h1; omega
  | succ N ih =>
    intro X Z hZN hZ1 h
    by_cases hZ : Z = 1
    · exact ⟨0, by simp [orb, hZ]⟩
    have hZ2 : 2 ≤ Z := by omega
    have hX0 : 0 ≤ |X| := abs_nonneg X
    have heq : |X| ^ 2 + 2 = (a ^ 2 + 2) * Z ^ 2 := by rw [sq_abs]; exact h
    -- a * Z < |X|
    have hlt1 : a * Z < |X| := by
      by_contra hge
      have h5 := mul_self_le_mul_self hX0 (not_lt.mp hge)
      nlinarith
    -- a * |X| < (a^2+1) * Z
    have hlt2 : a * |X| < (a ^ 2 + 1) * Z := by
      by_contra hge
      have h5 : 0 ≤ (a ^ 2 + 1) * Z := by positivity
      have h6 := mul_self_le_mul_self h5 (not_lt.mp hge)
      have h7 : (a * |X|) * (a * |X|) = a ^ 2 * ((a ^ 2 + 2) * Z ^ 2 - 2) := by
        rw [← heq]; ring
      nlinarith [sq_nonneg Z, sq_nonneg a]
    have hlt3 : a * (a * Z) < a * |X| := mul_lt_mul_of_pos_left hlt1 (by linarith)
    have hZ' : 1 ≤ (a ^ 2 + 1) * Z - a * |X| := by linarith
    have hZ'N : (a ^ 2 + 1) * Z - a * |X| ≤ N := by
      have : (a ^ 2 + 1) * Z - a * |X| < Z := by nlinarith
      push_cast at hZN
      linarith
    have h' : ((a ^ 2 + 1) * |X| - a * (a ^ 2 + 2) * Z) ^ 2 + 2
        = (a ^ 2 + 2) * ((a ^ 2 + 1) * Z - a * |X|) ^ 2 := by
      linear_combination heq
    obtain ⟨k, hk⟩ := ih _ _ hZ'N hZ' h'
    have hinv := orb_inv a k
    rw [← hk, ← h'] at hinv
    have hsq : (orb a k).1 ^ 2 = ((a ^ 2 + 1) * |X| - a * (a ^ 2 + 2) * Z) ^ 2 := by linarith
    have hZeq : Z = a * ((a ^ 2 + 1) * |X| - a * (a ^ 2 + 2) * Z)
        + (a ^ 2 + 1) * ((a ^ 2 + 1) * Z - a * |X|) := by ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
    · refine ⟨k + 1, ?_⟩
      simp only [orb]
      rw [h1, ← hk]
      exact hZeq
    · rcases k with _ | k
      · exfalso
        have hX' : (a ^ 2 + 1) * |X| - a * (a ^ 2 + 2) * Z = -a := by
          simp only [orb] at h1; linarith
        have hZ'' : (a ^ 2 + 1) * Z - a * |X| = 1 := by
          simp only [orb] at hk; exact hk
        have : Z = 1 := by linear_combination hZeq + a * hX' + (a ^ 2 + 1) * hZ''
        exact hZ this
      · refine ⟨k, ?_⟩
        have hb := orb_back a k
        rw [h1, ← hk] at hb
        linear_combination hZeq + hb

lemma link (a : ℤ) (k : ℕ) :
    ((⟨a, 1⟩ : ℤ√(a ^ 2 + 2)) ^ (2 * k + 1)) =
      ⟨2 ^ k * (orb a k).1, 2 ^ k * (orb a k).2⟩ := by
  induction k with
  | zero => simp [orb]
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
    have h2 : (⟨a, 1⟩ : ℤ√(a ^ 2 + 2)) ^ 2 = ⟨2 * a ^ 2 + 2, 2 * a⟩ := by
      rw [pow_two (⟨a, 1⟩ : ℤ√(a ^ 2 + 2))]
      ext
      · simp only [Zsqrtd.re_mul]; ring
      · simp only [Zsqrtd.im_mul]; ring
    rw [h1, pow_add, ih, h2]
    ext
    · simp only [Zsqrtd.re_mul, orb]; ring
    · simp only [Zsqrtd.im_mul, orb]; ring

-- Part 3: lifting the exponent in Z[theta], theta^2 = d, at a prime q dividing d

lemma pow_expand (d : ℤ) (z : ℤ√d) (r : ℕ) : ∃ c e : ℤ,
    (z ^ (r + 1)).re = z.re ^ (r + 1) + d * z.im ^ 2 * c ∧
    (z ^ (r + 1)).im = ((r : ℤ) + 1) * z.re ^ r * z.im + d * z.im ^ 2 * e := by
  induction r with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨c, e, h1, h2⟩ := ih
    refine ⟨c * z.re + ((r : ℤ) + 1) * z.re ^ r + d * e * z.im, c * z.im + e * z.re, ?_, ?_⟩
    · rw [pow_succ, Zsqrtd.re_mul, h1, h2]; ring
    · rw [pow_succ, Zsqrtd.im_mul, h1, h2]; push_cast; ring

lemma good_pow (d : ℤ) (q : ℕ) (hq : q.Prime) (hqd : (q : ℤ) ∣ d) (z : ℤ√d) (t : ℕ)
    (hu : ¬ (q : ℤ) ∣ z.re) (hv : (q : ℤ) ^ t ∣ z.im)
    (hv' : ¬ (q : ℤ) ^ (t + 1) ∣ z.im)
    (r : ℕ) (hr : ¬ q ∣ (r + 1)) :
    ¬ (q : ℤ) ∣ (z ^ (r + 1)).re ∧ (q : ℤ) ^ t ∣ (z ^ (r + 1)).im ∧
      ¬ (q : ℤ) ^ (t + 1) ∣ (z ^ (r + 1)).im := by
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  obtain ⟨c, e, h1, h2⟩ := pow_expand d z r
  obtain ⟨v', hv'eq⟩ := hv
  obtain ⟨d', hd'⟩ := hqd
  have hqv' : ¬ (q : ℤ) ∣ v' := by
    intro h; apply hv'; rw [hv'eq, pow_succ]; exact mul_dvd_mul_left _ h
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; intro h
    have h4 : (q : ℤ) ∣ d * z.im ^ 2 * c :=
      ⟨d' * z.im ^ 2 * c, by linear_combination (z.im ^ 2 * c) * hd'⟩
    exact hu (hqp.dvd_of_dvd_pow ((dvd_add_left h4).mp h))
  · rw [h2, hv'eq]
    exact ⟨((r : ℤ) + 1) * z.re ^ r * v' + d * (q : ℤ) ^ t * v' ^ 2 * e, by ring⟩
  · rw [h2]; intro h
    have h4 : (q : ℤ) ^ (t + 1) ∣ d * z.im ^ 2 * e :=
      ⟨d' * (q : ℤ) ^ t * v' ^ 2 * e, by
        rw [hv'eq]; linear_combination (((q : ℤ) ^ t * v') ^ 2 * e) * hd'⟩
    have h5 := (dvd_add_left h4).mp h
    rw [hv'eq] at h5
    have h6 : (q : ℤ) ^ t * q ∣ (q : ℤ) ^ t * (((r : ℤ) + 1) * z.re ^ r * v') := by
      have e1 : (q : ℤ) ^ t * (((r : ℤ) + 1) * z.re ^ r * v')
          = ((r : ℤ) + 1) * z.re ^ r * ((q : ℤ) ^ t * v') := by ring
      rw [← pow_succ, e1]; exact h5
    have h7 := (mul_dvd_mul_iff_left (pow_ne_zero t hqp.ne_zero)).mp h6
    rcases hqp.dvd_or_dvd h7 with h8 | h8
    · rcases hqp.dvd_or_dvd h8 with h9 | h9
      · apply hr
        have : (q : ℤ) ∣ ((r + 1 : ℕ) : ℤ) := by push_cast; exact h9
        exact Int.natCast_dvd_natCast.mp this
      · exact hu (hqp.dvd_of_dvd_pow h9)
    · exact hqv' h8

lemma good_pow_prime (d : ℤ) (q : ℕ) (hq : q.Prime) (hqd : (q : ℤ) ∣ d) (z : ℤ√d)
    (t : ℕ)
    (hu : ¬ (q : ℤ) ∣ z.re) (hv : (q : ℤ) ^ (t + 1) ∣ z.im)
    (hv' : ¬ (q : ℤ) ^ (t + 2) ∣ z.im) :
    ¬ (q : ℤ) ∣ (z ^ q).re ∧ (q : ℤ) ^ (t + 2) ∣ (z ^ q).im ∧
      ¬ (q : ℤ) ^ (t + 3) ∣ (z ^ q).im := by
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  have hrq : ((r : ℤ) + 1) = (q : ℤ) := by rw [hr]; push_cast; ring
  obtain ⟨c, e, h1, h2⟩ := pow_expand d z r
  rw [← hr, hrq] at h2
  rw [← hr] at h1
  obtain ⟨v', hv'eq⟩ := hv
  obtain ⟨d', hd'⟩ := hqd
  have hqv' : ¬ (q : ℤ) ∣ v' := by
    intro h; apply hv'; rw [hv'eq, pow_succ (q : ℤ) (t + 1)]; exact mul_dvd_mul_left _ h
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; intro h
    have h4 : (q : ℤ) ∣ d * z.im ^ 2 * c :=
      ⟨d' * z.im ^ 2 * c, by linear_combination (z.im ^ 2 * c) * hd'⟩
    exact hu (hqp.dvd_of_dvd_pow ((dvd_add_left h4).mp h))
  · rw [h2, hv'eq]
    exact ⟨z.re ^ r * v' + d' * (q : ℤ) ^ (t + 1) * v' ^ 2 * e, by
      linear_combination (((q : ℤ) ^ (t + 1) * v') ^ 2 * e) * hd'⟩
  · rw [h2]; intro h
    have h4 : (q : ℤ) ^ (t + 3) ∣ d * z.im ^ 2 * e :=
      ⟨d' * (q : ℤ) ^ t * v' ^ 2 * e, by
        rw [hv'eq]; linear_combination (((q : ℤ) ^ (t + 1) * v') ^ 2 * e) * hd'⟩
    have h5 := (dvd_add_left h4).mp h
    rw [hv'eq] at h5
    have h6 : (q : ℤ) ^ (t + 2) * q ∣ (q : ℤ) ^ (t + 2) * (z.re ^ r * v') := by
      have e1 : (q : ℤ) ^ (t + 2) * (z.re ^ r * v')
          = (q : ℤ) * z.re ^ r * ((q : ℤ) ^ (t + 1) * v') := by ring
      rw [← pow_succ, e1]; exact h5
    have h7 := (mul_dvd_mul_iff_left (pow_ne_zero (t + 2) hqp.ne_zero)).mp h6
    rcases hqp.dvd_or_dvd h7 with h8 | h8
    · exact hu (hqp.dvd_of_dvd_pow h8)
    · exact hqv' h8

lemma lift_main (d : ℤ) (q : ℕ) (hq : q.Prime) (hqd : (q : ℤ) ∣ d) (w : ℤ√d)
    (hw0 : ¬ (q : ℤ) ∣ w.re) (hw1 : ¬ (q : ℤ) ∣ w.im)
    (hb : ¬ (q : ℤ) ^ 2 ∣ (w ^ q).im)
    (n : ℕ) (hn : n ≠ 0) (m : ℕ) (h : (q : ℤ) ^ m ∣ (w ^ n).im) : q ^ m ∣ n := by
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hbase : ¬ (q : ℤ) ∣ (w ^ q).re ∧ (q : ℤ) ∣ (w ^ q).im := by
    obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := hq.pos; omega⟩
    have hrq : ((r : ℤ) + 1) = (q : ℤ) := by rw [hr]; push_cast; ring
    obtain ⟨c, e, h1, h2⟩ := pow_expand d w r
    rw [← hr, hrq] at h2
    rw [← hr] at h1
    obtain ⟨d', hd'⟩ := hqd
    constructor
    · rw [h1]; intro h
      have h4 : (q : ℤ) ∣ d * w.im ^ 2 * c :=
        ⟨d' * w.im ^ 2 * c, by linear_combination (w.im ^ 2 * c) * hd'⟩
      exact hw0 (hqp.dvd_of_dvd_pow ((dvd_add_left h4).mp h))
    · rw [h2]
      exact ⟨w.re ^ r * w.im + d' * w.im ^ 2 * e, by
        linear_combination (w.im ^ 2 * e) * hd'⟩
  have hgood : ∀ T : ℕ, ¬ (q : ℤ) ∣ (w ^ (q ^ (T + 1))).re ∧
      (q : ℤ) ^ (T + 1) ∣ (w ^ (q ^ (T + 1))).im ∧
      ¬ (q : ℤ) ^ (T + 2) ∣ (w ^ (q ^ (T + 1))).im := by
    intro T
    induction T with
    | zero =>
      simp only [zero_add, pow_one]
      exact ⟨hbase.1, hbase.2, hb⟩
    | succ T ih =>
      have h1 : w ^ (q ^ (T + 1 + 1)) = (w ^ (q ^ (T + 1))) ^ q := by
        rw [← pow_mul, ← pow_succ]
      rw [h1]
      exact good_pow_prime d q hq hqd _ T ih.1 ih.2.1 ih.2.2
  have hgood' : ∀ T : ℕ, ¬ (q : ℤ) ∣ (w ^ (q ^ T)).re ∧
      (q : ℤ) ^ T ∣ (w ^ (q ^ T)).im ∧ ¬ (q : ℤ) ^ (T + 1) ∣ (w ^ (q ^ T)).im := by
    intro T
    rcases T with _ | T
    · simp only [pow_zero, pow_one, zero_add]
      exact ⟨hw0, one_dvd _, hw1⟩
    · exact hgood T
  obtain ⟨T, n', hn', hnT⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.ne_one
  obtain ⟨r, hr⟩ : ∃ r, n' = r + 1 := by
    refine ⟨n' - 1, ?_⟩
    have : n' ≠ 0 := by rintro rfl; simp at hnT; exact hn hnT
    omega
  have hg := good_pow d q hq hqd (w ^ (q ^ T)) T (hgood' T).1 (hgood' T).2.1 (hgood' T).2.2 r
    (by rw [← hr]; exact hn')
  rw [← pow_mul, ← hr, ← hnT] at hg
  have hmT : m ≤ T := by
    by_contra hlt
    exact hg.2.2 (dvd_trans (pow_dvd_pow _ (by omega)) h)
  rw [hnT]
  exact Dvd.dvd.mul_right (pow_dvd_pow _ hmT) _

lemma pow_expand2 (d a : ℤ) (r : ℕ) : ∃ c e : ℤ,
    a ^ 3 * ((⟨a, 1⟩ : ℤ√d) ^ r).re
      = a ^ (r + 3) + (r.choose 2 : ℤ) * a ^ (r + 1) * d + d ^ 2 * c ∧
    a ^ 3 * ((⟨a, 1⟩ : ℤ√d) ^ r).im
      = (r : ℤ) * a ^ (r + 2) + (r.choose 3 : ℤ) * a ^ r * d + d ^ 2 * e := by
  induction r with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨c, e, h1, h2⟩ := ih
    have hc2 : ((r + 1).choose 2 : ℤ) = (r : ℤ) + (r.choose 2 : ℤ) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
    have hc3 : ((r + 1).choose 3 : ℤ) = (r.choose 2 : ℤ) + (r.choose 3 : ℤ) := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    have hre : ((⟨a, 1⟩ : ℤ√d) ^ (r + 1)).re
        = ((⟨a, 1⟩ : ℤ√d) ^ r).re * a + d * ((⟨a, 1⟩ : ℤ√d) ^ r).im := by
      rw [pow_succ (⟨a, 1⟩ : ℤ√d) r]; simp only [Zsqrtd.re_mul]; ring
    have him : ((⟨a, 1⟩ : ℤ√d) ^ (r + 1)).im
        = ((⟨a, 1⟩ : ℤ√d) ^ r).re + ((⟨a, 1⟩ : ℤ√d) ^ r).im * a := by
      rw [pow_succ (⟨a, 1⟩ : ℤ√d) r]; simp only [Zsqrtd.im_mul]; ring
    refine ⟨a * c + (r.choose 3 : ℤ) * a ^ r + d * e, c + a * e, ?_, ?_⟩
    · rw [hre, hc2]; linear_combination a * h1 + d * h2
    · rw [him, hc3]; push_cast; linear_combination h1 + a * h2

lemma base_ge5 (d a : ℤ) (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hqd : (q : ℤ) ∣ d)
    (hqa : ¬ (q : ℤ) ∣ a) : ¬ (q : ℤ) ^ 2 ∣ ((⟨a, 1⟩ : ℤ√d) ^ q).im := by
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  obtain ⟨c, e, -, h2⟩ := pow_expand2 d a q
  obtain ⟨d', hd'⟩ := hqd
  obtain ⟨c3, hc3⟩ : (q : ℤ) ∣ (q.choose 3 : ℤ) :=
    Int.natCast_dvd_natCast.mpr (hq.dvd_choose_self (by norm_num) (by omega))
  intro h
  obtain ⟨g, hg⟩ := h
  rw [hg, hc3] at h2
  have h5 : (q : ℤ) * q ∣ (q : ℤ) * a ^ (q + 2) :=
    ⟨a ^ 3 * g - c3 * a ^ q * d' - d' ^ 2 * e, by
      linear_combination (-1 : ℤ) * h2 +
        (-(q : ℤ) * c3 * a ^ q - e * (d + (q : ℤ) * d')) * hd'⟩
  have h6 := (mul_dvd_mul_iff_left hqp.ne_zero).mp h5
  exact hqa (hqp.dvd_of_dvd_pow h6)

lemma base_3 (d a : ℤ) (h9 : ¬ (9 : ℤ) ∣ 3 * a ^ 2 + d) :
    ¬ ((3 : ℕ) : ℤ) ^ 2 ∣ ((⟨a, 1⟩ : ℤ√d) ^ 3).im := by
  have h1 : ((⟨a, 1⟩ : ℤ√d) ^ 3).im = 3 * a ^ 2 + d := by
    simp [pow_succ]; ring
  rw [h1]
  norm_num
  exact h9

lemma three_pow (m : ℕ) : 2 * m + 1 ≤ 3 ^ m ∧ (2 ≤ m → 2 * m + 1 < 3 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [pow_succ]
    constructor
    · omega
    · intro h; omega

end OMAH1

theorem OMA.solution : OMA.R_OeisA113609_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA113609_conjecture_R1_H2_R1.H1
  intro x y s hy2 hsp hs hy8 hx hxy
  obtain ⟨a0, ha0⟩ := OMAH1.exists_sq_add_two x y s hs (by omega) hxy
  have hya : (y : ℤ) = |a0| ^ 2 + 2 := by rw [sq_abs]; exact ha0
  have ha1 : 1 ≤ |a0| := by
    by_contra hlt
    have h0 : |a0| = 0 := by have := abs_nonneg a0; omega
    rw [h0] at hya
    omega
  generalize |a0| = a at hya ha1
  obtain ⟨m, hm⟩ : ∃ m, s = 2 * m + 1 := ⟨s / 2, by omega⟩
  have hm1 : 1 ≤ m := by have := hsp.two_le; omega
  have hpell : (x : ℤ) ^ 2 + 2 = (a ^ 2 + 2) * ((y : ℤ) ^ m) ^ 2 := by
    have h1 : ((x ^ 2 + 2 : ℕ) : ℤ) = ((y ^ s : ℕ) : ℤ) := by rw [hxy]
    push_cast at h1
    rw [h1, hm, ← hya]; ring
  have hZ1 : (1 : ℤ) ≤ (y : ℤ) ^ m :=
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ y))
  obtain ⟨k, hk⟩ := OMAH1.descent a ha1 (y ^ m) x ((y : ℤ) ^ m)
    (by push_cast; exact le_refl _) hZ1 hpell
  have him : ((⟨a, 1⟩ : ℤ√(a ^ 2 + 2)) ^ (2 * k + 1)).im = 2 ^ k * (y : ℤ) ^ m := by
    rw [OMAH1.link a k, hk]
  have hqd_of : ∀ q : ℕ, q ∣ y → (q : ℤ) ∣ a ^ 2 + 2 := fun q h => by
    rw [← hya]; exact Int.natCast_dvd_natCast.mpr h
  have hqa_gen : ∀ q : ℕ, 3 ≤ q → (q : ℤ) ∣ a ^ 2 + 2 → ¬ (q : ℤ) ∣ a := by
    intro q hq3 hqd hqa
    have h1 : (q : ℤ) ∣ a ^ 2 := Dvd.dvd.pow hqa (by norm_num)
    have h2 : (q : ℤ) ∣ ((2 : ℕ) : ℤ) := by
      have := (dvd_add_right h1).mp hqd
      exact_mod_cast this
    have h3 : q ∣ 2 := Int.natCast_dvd_natCast.mp h2
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  have hprime5 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → 5 ≤ q := by
    intro q hq h2 h3
    have h4 := hq.two_le
    by_contra hlt
    have h5 : q = 4 := by omega
    rw [h5] at hq
    exact absurd hq (by norm_num)
  have hq_ex : ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ y ∧
      ¬ (q : ℤ) ^ 2 ∣ ((⟨a, 1⟩ : ℤ√(a ^ 2 + 2)) ^ q).im := by
    by_cases h96 : y % 9 = 6
    · have hy3 : y = 3 * (y / 3) := by omega
      have hne1 : y / 3 ≠ 1 := by omega
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
      have hqy : q ∣ y := by rw [hy3]; exact Dvd.dvd.mul_left hqdvd 3
      have hq2 : q ≠ 2 := by rintro rfl; omega
      have hq3 : q ≠ 3 := by rintro rfl; omega
      have hq5 := hprime5 q hq hq2 hq3
      exact ⟨q, hq, by omega, hqy, OMAH1.base_ge5 _ a q hq hq5 (hqd_of q hqy)
        (hqa_gen q (by omega) (hqd_of q hqy))⟩
    · by_cases h3 : 3 ∣ y
      · refine ⟨3, Nat.prime_three, le_refl _, h3, ?_⟩
        apply OMAH1.base_3
        intro h9
        have h1 : (9 : ℤ) ∣ 4 * (y : ℤ) - 6 := by
          rw [hya]; convert h9 using 1; ring
        omega
      · obtain ⟨q, hq, hqy⟩ := Nat.exists_prime_and_dvd (by omega : y ≠ 1)
        have hq2 : q ≠ 2 := by rintro rfl; omega
        have hq3 : q ≠ 3 := by rintro rfl; exact h3 hqy
        have hq5 := hprime5 q hq hq2 hq3
        exact ⟨q, hq, by omega, hqy, OMAH1.base_ge5 _ a q hq hq5 (hqd_of q hqy)
          (hqa_gen q (by omega) (hqd_of q hqy))⟩
  obtain ⟨q, hq, hq3, hqy, hbase⟩ := hq_ex
  have hqd := hqd_of q hqy
  have hqa := hqa_gen q hq3 hqd
  have hq1 : ¬ (q : ℤ) ∣ 1 := (Nat.prime_iff_prime_int.mp hq).not_dvd_one
  have hdiv : q ^ m ∣ 2 * k + 1 := by
    apply OMAH1.lift_main (a ^ 2 + 2) q hq hqd ⟨a, 1⟩ hqa hq1 hbase (2 * k + 1) (by omega) m
    rw [him]
    exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hqy) m) _
  have hqm : q ^ m ≤ 2 * k + 1 := Nat.le_of_dvd (by omega) hdiv
  have h3m : 3 ^ m ≤ q ^ m := Nat.pow_le_pow_left hq3 m
  obtain ⟨h3a, h3b⟩ := OMAH1.three_pow m
  have hkm : m ≤ k := by omega
  obtain ⟨-, hlow⟩ := OMAH1.orb_lower a ha1 k
  rw [← hk, hya] at hlow
  have ha_eq : a = 1 := by
    by_contra hne
    have ha2 : 2 ≤ a := by omega
    have h1 : a ^ 2 + 2 < 2 * a ^ 2 + 1 := by nlinarith
    have h2 : (a ^ 2 + 2) ^ m < (2 * a ^ 2 + 1) ^ m :=
      pow_lt_pow_left₀ h1 (by positivity) (by omega)
    have h3 : (2 * a ^ 2 + 1) ^ m ≤ (2 * a ^ 2 + 1) ^ k :=
      pow_le_pow_right₀ (by nlinarith) hkm
    linarith
  subst ha_eq
  have e1 : (2 * (1 : ℤ) ^ 2 + 1) = 3 := by norm_num
  have e2 : ((1 : ℤ) ^ 2 + 2) = 3 := by norm_num
  rw [e1, e2] at hlow
  have hk_le : k ≤ m := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℤ) < 3)).mp hlow
  have hy3 : y = 3 := by
    have h1 : (y : ℤ) = 3 := by rw [hya]; norm_num
    exact_mod_cast h1
  subst hy3
  have hq3' : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hqy
  subst hq3'
  have hm_eq : m = 1 := by
    by_contra hne
    have := h3b (by omega)
    omega
  subst hm_eq
  subst hm
  norm_num at hxy
  omega
