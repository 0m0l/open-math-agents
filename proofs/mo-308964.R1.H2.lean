import OMAReductions.R_mo_308964_R1

/-!
# The fifth-power case of mo-308964

The rational normalization, splitting, rounding and imaginary unit arguments
are adapted from FILED_R1_mo-308964.lean in this packet.
The descent below uses only ideals containing an odd integer in ℤ[√5].
-/

namespace OMA.Mo308964.Five

lemma oddCoprime {a : ℤ} (h : ¬ 2 ∣ a) : IsCoprime a 2 :=
  (Int.prime_two.coprime_iff_not_dvd.mpr h).symm

lemma coprimeOdd {a : ℤ} (h : IsCoprime a 2) : ¬ 2 ∣ a :=
  Int.prime_two.coprime_iff_not_dvd.mp h.symm

lemma ratIntegral {q : ℚ} {k : ℕ} {m : ℤ} (hk : k ≠ 0) (h : q ^ k = (m : ℚ)) :
    ∃ u : ℤ, (u : ℚ) = q := by
  have hd := congrArg Rat.den h
  rw [Rat.den_pow, Rat.den_intCast] at hd
  exact ⟨q.num, (Rat.den_eq_one_iff q).mp ((Nat.pow_left_inj hk).mp (hd.trans (one_pow k).symm))⟩

lemma dvdRoot {a b : ℤ} {n : ℕ} (hn : n ≠ 0) (ha : a ≠ 0) (h : a ^ n ∣ b ^ n) :
    a ∣ b := by
  obtain ⟨c, hc⟩ := h
  have he : ((b : ℚ) / a) ^ n = (c : ℚ) := by
    rw [div_pow, div_eq_iff (by exact_mod_cast pow_ne_zero n ha), mul_comm]
    exact_mod_cast hc
  obtain ⟨d, hd⟩ := ratIntegral hn he
  refine ⟨d, ?_⟩
  rw [eq_div_iff (by exact_mod_cast ha), mul_comm] at hd
  exact_mod_cast hd.symm

lemma denReduced {q : ℚ} {a b : ℤ} (hb : 0 < b) (hc : IsCoprime a b)
    (he : q = (a : ℚ) / b) : (q.den : ℤ) = b := by
  rw [he]
  exact Rat.den_div_eq_of_coprime hb (Int.isCoprime_iff_nat_coprime.mp hc)

-- Write y in lowest terms. Its denominator must be even, and then
-- the reduced denominator of y^2 + 1/2 is exactly y.den^2.
lemma normalizePoint {p : ℕ} (hp : 2 ≤ p) {x y : ℚ} (he : x ^ p - 1 / 2 = y ^ 2) :
    ∃ X Y b D : ℤ, 0 < b ∧ 0 < D ∧ IsCoprime Y (2 * b) ∧
      D ^ p = (2 * b) ^ 2 ∧ X ^ p = Y ^ 2 + 2 * b ^ 2 ∧
      X = x.num ∧ Y = y.num ∧ D = x.den ∧ 2 * b = y.den := by
  let Y := y.num
  let B : ℤ := y.den
  let D : ℤ := x.den
  have hB : 0 < B := by unfold B; exact_mod_cast y.den_pos
  have hD : 0 < D := by unfold D; exact_mod_cast x.den_pos
  have cy : IsCoprime Y B := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa [Y, B] using y.reduced
  have ey : y = (Y : ℚ) / B := by simpa [Y, B] using (Rat.num_div_den y).symm
  have ed : ((x ^ p).den : ℤ) = D ^ p := by simp [Rat.den_pow, D]
  have hx : x ^ p = ((Y : ℚ) / B) ^ 2 + 1 / 2 := by rw [← ey]; linarith
  have be : 2 ∣ B := by
    by_contra ho
    have hc : IsCoprime (2 * Y ^ 2 + B ^ 2) (2 * B ^ 2) := by
      apply IsCoprime.mul_right
      · rw [add_comm]
        exact (oddCoprime ho).pow_left.add_mul_left_left _
      · have h1 : IsCoprime (2 * Y ^ 2) (B ^ 2) :=
          (oddCoprime ho).symm.pow_right.mul_left cy.pow_left.pow_right
        simpa using h1.add_mul_left_left 1
    have eb : D ^ p = 2 * B ^ 2 := by
      rw [← ed]
      apply denReduced (by positivity) hc
      rw [hx]
      push_cast
      have hbq : (B : ℚ) ≠ 0 := by positivity
      field_simp
    have hdv : 2 ∣ D := Int.prime_two.dvd_of_dvd_pow
      (show 2 ∣ D ^ p by rw [eb]; exact dvd_mul_right 2 _)
    have h4 : (2 : ℤ) ^ 2 ∣ D ^ p := dvd_trans (pow_dvd_pow_of_dvd hdv 2) (pow_dvd_pow D hp)
    rw [eb] at h4
    have h2 : 2 ∣ B ^ 2 := by norm_num at h4; omega
    exact ho (Int.prime_two.dvd_of_dvd_pow h2)
  obtain ⟨b, hb⟩ := be
  rw [hb] at hB cy hx
  have bpos : 0 < b := by omega
  have hc : IsCoprime (Y ^ 2 + 2 * b ^ 2) ((2 * b) ^ 2) := by
    apply IsCoprime.pow_right
    rw [show 2 * b ^ 2 = 2 * b * b by ring]
    exact cy.pow_left.add_mul_left_left _
  have heq : x ^ p = ((Y ^ 2 + 2 * b ^ 2 : ℤ) : ℚ) / (((2 * b) ^ 2 : ℤ) : ℚ) := by
    rw [hx]
    push_cast
    have hbq : (b : ℚ) ≠ 0 := by positivity
    field_simp
  have ep : D ^ p = (2 * b) ^ 2 := ed.symm.trans (denReduced (by positivity) hc heq)
  refine ⟨x.num, Y, b, D, bpos, hD, cy, ep, ?_, rfl, rfl, rfl, hb.symm⟩
  have ex : x = (x.num : ℚ) / D := by simpa [D] using (Rat.num_div_den x).symm
  rw [← ep, Int.cast_pow, ex, div_pow] at heq
  have hdq : (D : ℚ) ≠ 0 := by positivity
  have hcq := (div_left_inj' (pow_ne_zero p hdq)).mp heq
  exact_mod_cast hcq

-- Splitting a product with a coefficient supported on just one factor.
lemma splitPower {a b z c : ℤ} {n : ℕ} (hn : 0 < n)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (he : a * b = c * z ^ n) :
    ∃ m : ℤ, Associated (m ^ n) a := by
  have h : a * (b * c ^ (n - 1)) = (c * z) ^ n := by
    rw [← mul_assoc, he, mul_pow, mul_right_comm, ← pow_succ', Nat.sub_add_cancel hn]
  exact exists_associated_pow_of_mul_eq_pow' (hab.mul_right hac.pow_right) h

lemma splitRest {m b z c : ℤ} {n : ℕ} (hn : 0 < n) (hm : m ^ n ≠ 0)
    (hc : IsCoprime (m ^ n) c) (he : m ^ n * b = c * z ^ n) :
    ∃ t : ℤ, z = m * t ∧ b = c * t ^ n := by
  have hd : m ^ n ∣ z ^ n := hc.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_right _ _)
  obtain ⟨t, rfl⟩ := dvdRoot hn.ne' (by rintro rfl; simp [hn.ne'] at hm) hd
  refine ⟨t, rfl, mul_left_cancel₀ hm ?_⟩
  rw [he, mul_pow]
  ring

lemma splitFifth {a b z c : ℤ}
    (ha : a ≠ 0) (hab : IsCoprime a b) (hac : IsCoprime a c) (he : a * b = c * z ^ 5) :
    ∃ m t : ℤ, a = m ^ 5 ∧ b = c * t ^ 5 ∧ z = m * t := by
  obtain ⟨m, u, hu⟩ := splitPower (by decide) hab hac he
  have hh : a = (m * (u : ℤ)) ^ 5 := by
    rw [mul_pow, ← hu]
    rcases Int.isUnit_iff.mp u.isUnit with h | h <;> rw [h] <;> ring
  rw [hh] at ha hac he
  obtain ⟨t, ht, hb⟩ := splitRest (by decide) ha hac he
  exact ⟨_, t, hh, hb, ht⟩

lemma splitFourth {a b z c : ℤ}
    (ha : 0 < a) (hz : 0 < z) (hab : IsCoprime a b) (hac : IsCoprime a c) (he : a * b = c * z ^ 4) :
    ∃ m t : ℤ, 0 < m ∧ 0 < t ∧ a = m ^ 4 ∧ b = c * t ^ 4 ∧ z = m * t := by
  obtain ⟨m, u, hu⟩ := splitPower (by decide) hab hac he
  have hh : a = |m| ^ 4 := by
    rw [Even.pow_abs (by decide : Even 4)]
    rcases Int.isUnit_iff.mp u.isUnit with h | h
    · rw [h, mul_one] at hu
      exact hu.symm
    · rw [h, mul_neg_one] at hu
      linarith [show 0 ≤ m ^ 4 by positivity]
  rw [hh] at ha hac he
  obtain ⟨t, ht, hb⟩ := splitRest (by decide) ha.ne' hac he
  have hm : 0 < |m| := lt_of_le_of_ne (abs_nonneg _) (by
    intro h
    rw [← h] at ha
    norm_num at ha)
  exact ⟨_, t, hm, pos_of_mul_pos_right (show 0 < |m| * t by rw [← ht]; exact hz) hm.le, hh, hb, ht⟩

lemma splitTen {a b z c : ℤ}
    (ha : 0 < a) (hab : IsCoprime a b) (hac : IsCoprime a c) (he : a * b = c * z ^ 10) :
    ∃ m t : ℤ, 0 < m ∧ a = m ^ 10 ∧ b = c * t ^ 10 := by
  obtain ⟨m, u, hu⟩ := splitPower (by decide) hab hac he
  have hh : a = |m| ^ 10 := by
    rw [Even.pow_abs (by decide : Even 10)]
    rcases Int.isUnit_iff.mp u.isUnit with h | h
    · rw [h, mul_one] at hu
      exact hu.symm
    · rw [h, mul_neg_one] at hu
      linarith [show 0 ≤ m ^ 10 by positivity]
  rw [hh] at ha hac he
  obtain ⟨t, _, hb⟩ := splitRest (by decide) ha.ne' hac he
  have hm : 0 < |m| := lt_of_le_of_ne (abs_nonneg _) (by
    intro h
    rw [← h] at ha
    norm_num at ha)
  exact ⟨_, t, hm, hh, hb⟩

-- The same integer z clears both denominators, with weights 2 and 5.
lemma weighted {x y : ℚ} (he : x ^ 5 - 1 / 2 = y ^ 2) :
    ∃ X Y z : ℤ, 0 < z ∧ 2 ∣ z ∧ IsCoprime Y z ∧ IsCoprime X z ∧
      (x.den : ℤ) = z ^ 2 ∧ (y.den : ℤ) = z ^ 5 ∧
      x = (X : ℚ) / z ^ 2 ∧ y = (Y : ℚ) / z ^ 5 ∧
      2 * X ^ 5 = 2 * Y ^ 2 + z ^ 10 := by
  obtain ⟨X, Y, b, D, hb, hD, hc, hd, ha, eX, eY, eD, eB⟩ := normalizePoint (by decide) he
  have hq : (((2 * b : ℤ) : ℚ) / (D : ℚ) ^ 2) ^ 2 = (D : ℚ) := by
    rw [div_pow, div_eq_iff (by positivity)]
    exact_mod_cast (show (2 * b) ^ 2 = D * (D ^ 2) ^ 2 by rw [← hd]; ring)
  obtain ⟨z, hz⟩ := ratIntegral (by decide) hq
  have hzpos : 0 < z := by
    have h : (0 : ℚ) < (z : ℚ) := by rw [hz]; positivity
    exact_mod_cast h
  rw [← hz] at hq
  have ez : z ^ 2 = D := by exact_mod_cast hq
  rw [eq_div_iff (by positivity)] at hz
  have h5 : z ^ 5 = 2 * b := by
    have e : z * D ^ 2 = 2 * b := by exact_mod_cast hz
    rw [← e, ← ez]
    ring
  have h2 := Int.prime_two.dvd_of_dvd_pow
    (show 2 ∣ z ^ 5 by rw [h5]; exact dvd_mul_right 2 b)
  have hcy : IsCoprime Y z :=
    hc.of_isCoprime_of_dvd_right (by rw [← h5]; exact dvd_pow_self _ (by decide))
  have hcx : IsCoprime X D := by
    rw [eX, eD]
    exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)
  have hcz := hcx.of_isCoprime_of_dvd_right (show z ∣ D by
    rw [← ez]; exact dvd_pow_self _ (by decide))
  refine ⟨X, Y, z, hzpos, h2, hcy, hcz, eD.symm.trans ez.symm,
    eB.symm.trans h5.symm, ?_, ?_, ?_⟩
  · rw [← Int.cast_pow, ez, eD, eX]
    simpa using (Rat.num_div_den x).symm
  · rw [← Int.cast_pow, h5, eB, eY]
    simpa using (Rat.num_div_den y).symm
  · rw [show z ^ 10 = (z ^ 5) ^ 2 by ring, h5, ha]
    ring

-- Integer rounding with a signed divisor.
lemma nearestInt (x n : ℤ) (hn : n ≠ 0) :
    ∃ a : ℤ, 2 * |x - n * a| ≤ |n| := by
  have aux : ∀ m : ℤ, 0 < m → ∃ a : ℤ, 2 * |x - m * a| ≤ m := by
    intro m hm
    have h0 := Int.emod_nonneg x hm.ne'
    have h1 := Int.emod_lt_of_pos x hm
    have h2 := Int.emod_add_mul_ediv x m
    by_cases he : 2 * (x % m) ≤ m
    · exact ⟨x / m, by rw [show x - m * (x / m) = x % m by omega, abs_of_nonneg h0]; exact he⟩
    · refine ⟨x / m + 1, ?_⟩
      rw [mul_add, mul_one, show x - (m * (x / m) + m) = x % m - m by omega,
        abs_of_nonpos (by omega : x % m - m ≤ 0)]
      omega
  obtain ⟨a, ha⟩ := aux |n| (abs_pos.mpr hn)
  rcases lt_or_gt_of_ne hn with h | h
  · rw [abs_of_neg h] at ha ⊢
    exact ⟨-a, by rw [mul_neg, ← neg_mul]; exact ha⟩
  · rw [abs_of_pos h] at ha ⊢
    exact ⟨a, ha⟩

-- Odd norm excludes the half-integer boundary of this division algorithm.
lemma roundBounds {r w n : ℤ} (hp : 0 < n) (hr : 2 * |r| < n) (hw : 2 * |w| ≤ n) :
    |r ^ 2 - (-2) * w ^ 2| < n ^ 2 ∧
    (|r ^ 2 - 5 * w ^ 2| < n ^ 2 ∨ |(n + |r|) ^ 2 - 5 * w ^ 2| < n ^ 2) := by
  have r2 : 4 * r ^ 2 ≤ n ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
  have w2 : 4 * w ^ 2 ≤ n ^ 2 := by nlinarith [sq_abs w, abs_nonneg w]
  constructor
  · rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg w, sq_nonneg r]
  by_cases he : 5 * w ^ 2 - r ^ 2 < n ^ 2
  · left
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg w]
  right
  rw [abs_lt]
  constructor
  · nlinarith [sq_abs r, mul_nonneg hp.le (abs_nonneg r)]
  · nlinarith [sq_abs r, mul_lt_mul_of_pos_left hr hp]

lemma roundPair (d x y n : ℤ) (hd : d = -2 ∨ d = 5) (hn : n ≠ 0) (ho : ¬ 2 ∣ n) :
    ∃ a b : ℤ, |(x - n * a) ^ 2 - d * (y - n * b) ^ 2| < n ^ 2 := by
  obtain ⟨a, ha⟩ := nearestInt x n hn
  obtain ⟨b, hb⟩ := nearestInt y n hn
  have hs : 2 * |x - n * a| ≠ |n| := by
    intro he
    apply ho
    rcases le_total 0 n with h | h
    · rw [abs_of_nonneg h] at he
      exact ⟨_, he.symm⟩
    · rw [abs_of_nonpos h] at he
      exact ⟨-|x - n * a|, by omega⟩
  have hh := roundBounds (abs_pos.mpr hn) (lt_of_le_of_ne ha hs) hb
  rw [sq_abs] at hh
  rcases hd with rfl | rfl
  · exact ⟨a, b, hh.1⟩
  rcases hh.2 with h | h
  · exact ⟨a, b, h⟩
  have hs : ∃ a' : ℤ, (x - n * a') ^ 2 = (|n| + |x - n * a|) ^ 2 := by
    rcases le_total 0 n with hn' | hn' <;> rcases le_total 0 (x - n * a) with hr | hr
    · exact ⟨a - 1, by rw [abs_of_nonneg hn', abs_of_nonneg hr]; ring⟩
    · exact ⟨a + 1, by rw [abs_of_nonneg hn', abs_of_nonpos hr]; ring⟩
    · exact ⟨a + 1, by rw [abs_of_nonpos hn', abs_of_nonneg hr]; ring⟩
    · exact ⟨a - 1, by rw [abs_of_nonpos hn', abs_of_nonpos hr]; ring⟩
  obtain ⟨a', ha'⟩ := hs
  exact ⟨a', b, by rw [ha']; exact h⟩

lemma noSquare {d : ℤ} (hd : d = -2 ∨ d = 5) (n : ℤ) : d ≠ n * n := by
  rcases hd with rfl | rfl
  · nlinarith
  · rcases (show |n| ≤ 2 ∨ 3 ≤ |n| by omega) with h | h <;>
      nlinarith [sq_abs n, abs_nonneg n]

lemma quadDomain {d : ℤ} (hd : d = -2 ∨ d = 5) : IsDomain (Zsqrtd d) := by
  have : NoZeroDivisors (Zsqrtd d) := by
    constructor
    intro x y h
    have e := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul, show Zsqrtd.norm (0 : Zsqrtd d) = 0 by simp [Zsqrtd.norm_def], mul_eq_zero,
      Zsqrtd.norm_eq_zero (noSquare hd), Zsqrtd.norm_eq_zero (noSquare hd)] at e
    exact e
  exact NoZeroDivisors.to_isDomain _

-- Approximate x/y using the coordinates of x times the conjugate of y.
-- The norm of the scaled remainder is strictly less than the squared norm of y.
lemma quadDivision {d : ℤ} (hd : d = -2 ∨ d = 5) (x y : Zsqrtd d) (hy : y ≠ 0) (ho : ¬ 2 ∣ y.norm) :
    ∃ q : Zsqrtd d, (x - q * y).norm.natAbs < y.norm.natAbs := by
  have hn : y.norm ≠ 0 := mt (Zsqrtd.norm_eq_zero (noSquare hd) y).mp hy
  obtain ⟨a, b, hab⟩ := roundPair d (x * star y).re (x * star y).im y.norm hd hn ho
  let q : Zsqrtd d := ⟨a, b⟩
  have h : |((x - q * y) * star y).norm| < y.norm ^ 2 := by
    rw [sub_mul, mul_assoc q, ← Zsqrtd.norm_eq_mul_conj, Zsqrtd.norm_def,
      Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul q, Zsqrtd.im_mul q,
      Zsqrtd.re_intCast, Zsqrtd.im_intCast]
    change |((x * star y).re - (a * y.norm + d * b * 0)) *
      ((x * star y).re - (a * y.norm + d * b * 0)) - d *
      ((x * star y).im - (a * 0 + b * y.norm)) * ((x * star y).im - (a * 0 + b * y.norm))| < _
    convert hab using 2
    ring
  have hs : (star y).norm = y.norm := by
    cases y
    rw [Zsqrtd.star_mk, Zsqrtd.norm_def, Zsqrtd.norm_def]
    dsimp
    ring
  rw [Zsqrtd.norm_mul, hs, abs_mul, ← sq_abs y.norm, sq] at h
  have hl := lt_of_mul_lt_mul_right h (abs_nonneg _)
  refine ⟨q, ?_⟩
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at hl
  exact_mod_cast hl

lemma paritySq (a : ℤ) : 2 ∣ a * a - a := by
  have : 2 ∣ a ∨ 2 ∣ a - 1 := by omega
  rw [show a * a - a = a * (a - 1) by ring]
  exact this.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)

-- Dividing out an even norm can require a denominator 4, harmless in
-- an ideal containing an odd integer.
lemma four_eq (d : ℤ) : (4 : Zsqrtd d) = ⟨4,0⟩ := by rfl

lemma halveNorm {d : ℤ} (hd : d = -2 ∨ d = 5) (y : Zsqrtd d)
    (hy : 2 ∣ y.norm) :
    ∃ w k : Zsqrtd d, (4 : Zsqrtd d) * w = y * k ∧ 0 < |k.norm| ∧ |k.norm| < 16 := by
  rw [Zsqrtd.norm_def] at hy
  have h1 := paritySq y.re
  have h2 := paritySq y.im
  rcases hd with rfl | rfl
  · rw [show -2 * y.im * y.im = -2 * (y.im * y.im) by ring] at hy
    obtain ⟨r, hr⟩ : 2 ∣ y.re := by omega
    refine ⟨⟨-y.im, r⟩, ⟨0, 2⟩, ?_, by decide, by decide⟩
    apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, four_eq] <;> omega
  · rw [show 5 * y.im * y.im = 5 * (y.im * y.im) by ring] at hy
    by_cases he : 2 ∣ y.re
    · obtain ⟨r, hr⟩ := he
      obtain ⟨s, hs⟩ : 2 ∣ y.im := by omega
      refine ⟨⟨r, s⟩, ⟨2, 0⟩, ?_, by decide, by decide⟩
      apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul,
        four_eq] <;> omega
    by_cases hs : 4 ∣ y.re + y.im
    · obtain ⟨r, hr⟩ : 4 ∣ y.re + 5 * y.im := by omega
      obtain ⟨s, hs⟩ := hs
      refine ⟨⟨r, s⟩, ⟨1, 1⟩, ?_, by decide, by decide⟩
      apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul,
        four_eq] <;> omega
    · obtain ⟨r, hr⟩ : 4 ∣ -y.re + 5 * y.im := by omega
      obtain ⟨s, hs⟩ : 4 ∣ y.re - y.im := by omega
      refine ⟨⟨r, s⟩, ⟨-1, 1⟩, ?_, by decide, by decide⟩
      apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul,
        four_eq] <;> omega

lemma minOdd {d : ℤ} (hd : d = -2 ∨ d = 5) (I : Ideal (Zsqrtd d))
    {N : ℤ} (ho : ¬ 2 ∣ N) (hi : (N : Zsqrtd d) ∈ I)
    (y : Zsqrtd d) (hy : y ∈ I) (hy0 : y ≠ 0)
    (hm : ∀ w ∈ I, w ≠ 0 → y.norm.natAbs ≤ w.norm.natAbs) : ¬ 2 ∣ y.norm := by
  intro h
  obtain ⟨w,k,he,hp,hl⟩ := halveNorm hd y h
  have h4 : IsCoprime N 4 := (oddCoprime ho).pow_right (n := 2)
  obtain ⟨a,b,hab⟩ := h4
  have hab' : (a : Zsqrtd d) * N + b * 4 = 1 := by exact_mod_cast hab
  have hw : w ∈ I := by
    have hkw := I.mul_mem_left k hy
    rw [mul_comm, ← he] at hkw
    have hw' : w = (a * w) * (N : Zsqrtd d) + b * (4 * w) := by
      linear_combination -w * hab'
    rw [hw']
    exact I.add_mem (I.mul_mem_left _ hi) (I.mul_mem_left _ hkw)
  have hn := congrArg Zsqrtd.norm he
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul,
    show Zsqrtd.norm (4 : Zsqrtd d) = 16 by
      rw [four_eq]
      change 4 * 4 - d * 0 * 0 = (16 : ℤ)
      ring] at hn
  have hypos := abs_pos.mpr (mt (Zsqrtd.norm_eq_zero (noSquare hd) y).mp hy0)
  have hne : w ≠ 0 := by
    intro hzero
    rw [hzero] at hn
    rw [show Zsqrtd.norm (0 : Zsqrtd d) = 0 by simp [Zsqrtd.norm_def], mul_zero] at hn
    exact (mul_ne_zero (abs_pos.mp hypos) (abs_pos.mp hp)) hn.symm
  have hwle : |y.norm| ≤ |w.norm| := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact_mod_cast hm w hw hne
  have ha := congrArg abs hn
  rw [abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 16)] at ha
  nlinarith [mul_lt_mul_of_pos_left hl hypos]

lemma oddIdeal {d : ℤ} (hd : d = -2 ∨ d = 5) (I : Ideal (Zsqrtd d))
    {N : ℤ} (ho : ¬ 2 ∣ N) (hi : (N : Zsqrtd d) ∈ I) :
    ∃ w ∈ I, ∀ x ∈ I, w ∣ x := by
  classical
  have h : ∃ n : ℕ, ∃ y : Zsqrtd d, y ∈ I ∧ y ≠ 0 ∧ y.norm.natAbs = n := by
    refine ⟨_, _, hi, ?_, rfl⟩
    intro he
    have hN := congrArg Zsqrtd.re he
    rw [Zsqrtd.re_intCast] at hN
    change N = 0 at hN
    omega
  obtain ⟨y,hy,hy0,he⟩ := Nat.find_spec h
  have hm : ∀ w ∈ I, w ≠ 0 → y.norm.natAbs ≤ w.norm.natAbs := by
    intro w hw hw0
    rw [he]
    exact Nat.find_min' h ⟨w,hw,hw0,rfl⟩
  have hoy := minOdd hd I ho hi y hy hy0 hm
  refine ⟨y,hy,?_⟩
  intro x hx
  obtain ⟨q,hq⟩ := quadDivision hd x y hy0 hoy
  have hz : x - q * y = 0 := by
    by_contra hn
    exact (not_le.mpr hq) (hm _ (I.sub_mem hx (I.mul_mem_left q hy)) hn)
  exact ⟨q, by rw [mul_comm, ← sub_eq_zero]; exact hz⟩

-- If w generates (z,x), then w^5 and z divide one another.
lemma fromGenerator {R : Type} [CommRing R] [IsDomain R] {z t x w : R}
    (hc : IsCoprime z t) (he : z * t = x ^ 5)
    (hm : w ∈ Ideal.span ({z,x} : Set R)) (hz : w ∣ z) (hx : w ∣ x) :
    ∃ u : R, IsUnit u ∧ w ^ 5 * u = z := by
  have h1 : z ∣ w ^ 5 := by
    obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp hm
    rw [← hab]
    refine ⟨a ^ 5 * z ^ 4 + 5 * a ^ 4 * z ^ 3 * (b*x) +
      10 * a ^ 3 * z ^ 2 * (b*x) ^ 2 + 10 * a ^ 2 * z * (b*x) ^ 3 +
      5 * a * (b*x) ^ 4 + b ^ 5 * t, ?_⟩
    linear_combination -b ^ 5 * he
  have h2 : w ^ 5 ∣ z := by
    have hwc : IsCoprime (w ^ 5) t := (hc.of_isCoprime_of_dvd_left hz).pow_left
    apply hwc.dvd_of_dvd_mul_right
    rw [he]
    exact pow_dvd_pow_of_dvd hx _
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd h2 h1
  exact ⟨u,u.isUnit,hu⟩

lemma quadUpToUnit {d A B X : ℤ} (hd : d = -2 ∨ d = 5)
    (ho : ¬ 2 ∣ X ^ 5) (hc : IsCoprime A (d * B)) (he : X ^ 5 = A ^ 2 - d * B ^ 2) :
    ∃ w u : Zsqrtd d, IsUnit u ∧ w ^ 5 * u = (⟨A, B⟩ : Zsqrtd d) := by
  have := quadDomain hd
  let z : Zsqrtd d := ⟨A, B⟩
  have h2 := oddCoprime ho
  have hn : z.norm = X ^ 5 := by
    rw [he, Zsqrtd.norm_def]
    change A * A - d * B * B = _
    ring
  have hs : z + star z = (↑(2 * A) : Zsqrtd d) := by
    unfold z
    rw [Zsqrtd.star_mk]
    apply Zsqrtd.ext <;> simp
    ring
  have hA : IsCoprime (X ^ 5) A := by
    rw [he, show A ^ 2 - d * B ^ 2 = -(d * B * B) + A * A by ring]
    have hg := hc.symm
    exact (hg.mul_left hg.of_mul_left_right).neg_left.add_mul_left_left _
  have hg : IsCoprime (z * star z) (z + star z) := by
    rw [← Zsqrtd.norm_eq_mul_conj, hn, hs]
    obtain ⟨r, s, hh⟩ := h2.mul_right hA
    refine ⟨r, s, ?_⟩
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_one] using
      congrArg (fun a : ℤ => (a : Zsqrtd d)) hh
  obtain ⟨r, s, hb⟩ := hg
  have hzz : IsCoprime z (star z) := by
    refine ⟨r * star z + s, s, ?_⟩
    linear_combination hb
  have e : z * star z = (X : Zsqrtd d) ^ 5 := by
    rw [← Zsqrtd.norm_eq_mul_conj, hn, Int.cast_pow]
  let I : Ideal (Zsqrtd d) := Ideal.span ({z,(X : Zsqrtd d)} : Set (Zsqrtd d))
  have hz : z ∈ I := Ideal.subset_span (by simp)
  have hx : (X : Zsqrtd d) ∈ I := Ideal.subset_span (by simp)
  obtain ⟨w,hw,hgen⟩ := oddIdeal hd I (show ¬ 2 ∣ X from
    fun h => ho (dvd_pow h (by decide))) hx
  exact ⟨w, fromGenerator hzz e hw (hgen _ hz) (hgen _ hx)⟩

lemma imaginaryUnit (u : Zsqrtd (-2)) (hu : IsUnit u) : u = 1 ∨ u = -1 := by
  have h := Int.isUnit_iff.mp ((Zsqrtd.isUnit_iff_norm_isUnit u).mp hu)
  rw [Zsqrtd.norm_def] at h
  have h0 : u.im = 0 := by
    by_contra hh
    have h1 : 1 ≤ u.im ^ 2 := by
      have : 0 < u.im ^ 2 := sq_pos_of_ne_zero hh
      omega
    rcases h with h | h <;> nlinarith
  have h1 : u.re = 1 ∨ u.re = -1 := by
    rw [h0] at h
    have : (u.re - 1) * (u.re + 1) = 0 := by rcases h with h | h <;> nlinarith
    rw [mul_eq_zero] at this
    omega
  rcases h1 with h1 | h1
  · exact Or.inl (Zsqrtd.ext h1 h0)
  · exact Or.inr (Zsqrtd.ext h1 h0)

lemma primeFive : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)

lemma fiveCoprime {a : ℤ} (h : ¬ 5 ∣ a) : IsCoprime a 5 :=
  (primeFive.coprime_iff_not_dvd.mpr h).symm

lemma coprimeFive {a : ℤ} (h : IsCoprime a 5) : ¬ 5 ∣ a :=
  primeFive.coprime_iff_not_dvd.mp h.symm

-- Units of ℤ[√5] modulo fifth powers. We use e = 2 + √5 and
-- its inverse f = -2 + √5. Multiplication changes the index by one.
lemma moveUnit {R : Type} [CommRing R] {u e f : R} (hef : e * f = 1)
    (hu : ∃ w : R, ∃ i : ℕ, i < 5 ∧ u = w ^ 5 * e ^ i) :
    (∃ w : R, ∃ i : ℕ, i < 5 ∧ u * e = w ^ 5 * e ^ i) ∧
    (∃ w : R, ∃ i : ℕ, i < 5 ∧ u * f = w ^ 5 * e ^ i) := by
  obtain ⟨w, i, hi, rfl⟩ := hu
  constructor
  · by_cases h : i = 4
    · subst i
      exact ⟨w * e, 0, by decide, by ring⟩
    exact ⟨w, i+1, by omega, by ring⟩
  · cases i with
    | zero =>
      refine ⟨w * f, 4, by decide, ?_⟩
      calc
        _ = w ^ 5 * f * (e * f) ^ 4 := by rw [hef]; ring
        _ = _ := by ring
    | succ i =>
      exact ⟨w, i, by omega, by rw [pow_succ e, mul_assoc, mul_assoc, hef, mul_one]⟩

lemma pellSmaller {a b : ℤ} (hn : a ^ 2 - 5 * b ^ 2 = 1 ∨ a ^ 2 - 5 * b ^ 2 = -1)
    (hb : b ≠ 0) : (a - 2 * b).natAbs < b.natAbs ∨ (a + 2 * b).natAbs < b.natAbs := by
  have hpos : 1 ≤ b ^ 2 := by have := sq_pos_of_ne_zero hb; omega
  have hab : |b| < |a| := by
    rcases hn with h | h <;> nlinarith [sq_abs b, sq_abs a, abs_nonneg b, abs_nonneg a]
  have hba : |a| < 3 * |b| := by
    rcases hn with h | h <;> nlinarith [sq_abs b, sq_abs a, abs_nonneg b, abs_nonneg a]
  have hh : |a - 2 * b| < |b| ∨ |a + 2 * b| < |b| := by
    simp only [abs_lt]
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb' | hb' <;>
      simp only [abs_of_nonneg, abs_of_nonpos, ha, hb'] at hab hba ⊢ <;> omega
  simp only [← Int.natCast_natAbs] at hh
  exact_mod_cast hh

lemma pellClasses (u : Zsqrtd 5) (hu : IsUnit u) :
    ∃ w : Zsqrtd 5, ∃ i : ℕ, i < 5 ∧ u = w ^ 5 * (⟨2,1⟩ : Zsqrtd 5) ^ i := by
  let e : Zsqrtd 5 := ⟨2, 1⟩
  let f : Zsqrtd 5 := ⟨-2, 1⟩
  have ef : e * f = 1 := by unfold e f; decide
  have eu : IsUnit e := ⟨⟨e, f, ef, by rw [mul_comm, ef]⟩,rfl⟩
  have fu : IsUnit f := ⟨⟨f, e, by rw [mul_comm, ef], ef⟩,rfl⟩
  induction h : u.im.natAbs using Nat.strong_induction_on generalizing u with
  | h n ih =>
    have hn := Int.isUnit_iff.mp ((Zsqrtd.isUnit_iff_norm_isUnit u).mp hu)
    have hn' : u.re ^ 2 - 5 * u.im ^ 2 = 1 ∨ u.re ^ 2 - 5 * u.im ^ 2 = -1 := by
      rw [Zsqrtd.norm_def] at hn
      rcases hn with hh|hh
      · left; linarith
      · right; linarith
    by_cases h0 : u.im = 0
    · rw [h0] at hn'
      have hr : (u.re - 1) * (u.re + 1) = 0 := by rcases hn' with hh|hh <;> nlinarith
      rcases mul_eq_zero.mp hr with h1 | h1
      · refine ⟨1, 0, by decide, ?_⟩
        rw [one_pow, pow_zero, mul_one]
        exact Zsqrtd.ext (show u.re = 1 by omega) h0
      · refine ⟨-1, 0, by decide, ?_⟩
        rw [pow_zero, mul_one, show (-1 : Zsqrtd 5) ^ 5 = -1 by ring]
        exact Zsqrtd.ext (show u.re = -1 by omega) h0
    rcases pellSmaller hn' h0 with hlt | hlt
    · have hm : (u * f).im.natAbs < n := by
        rw [← h, show (u * f).im = u.re - 2 * u.im by
          rw [Zsqrtd.im_mul]; change u.re * 1 + u.im * (-2) = _; ring]
        exact hlt
      have hh := (moveUnit ef (ih _ hm (u * f) (hu.mul fu) rfl)).1
      rw [mul_assoc, mul_comm f, ef, mul_one] at hh
      exact hh
    · have hm : (u * e).im.natAbs < n := by
        rw [← h, show (u * e).im = u.re + 2 * u.im by
          rw [Zsqrtd.im_mul]; change u.re * 1 + u.im * 2 = _; ring]
        exact hlt
      have hh := (moveUnit ef (ih _ hm (u * e) (hu.mul eu) rfl)).2
      rw [mul_assoc, ef, mul_one] at hh
      exact hh

lemma fifthParts {d A B : ℤ} (w : Zsqrtd d)
    (he : w ^ 5 = (⟨A, B⟩ : Zsqrtd d)) :
    A = w.re * (w.re ^ 4 + 10*d*w.re ^ 2*w.im ^ 2 + 5*d^2*w.im^4) ∧
    B = w.im * (5*w.re ^ 4 + 10*d*w.re ^ 2*w.im ^ 2 + d^2*w.im^4) := by
  have hr := congrArg Zsqrtd.re he
  have hi := congrArg Zsqrtd.im he
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at hr hi
  constructor
  · linear_combination -hr
  · linear_combination -hi

lemma realUnitIndex {A B : ℤ} (hA : ¬ 5 ∣ A) (hB : 5 ∣ B)
    (v : Zsqrtd 5) {i : ℕ} (hi : i < 5)
    (he : v ^ 5 * (⟨2,1⟩ : Zsqrtd 5) ^ i = ⟨A,B⟩) : i = 0 := by
  let e := (⟨2,1⟩ : Zsqrtd 5) ^ i
  have hr : (v ^ 5).re * e.re + 5 * (v ^ 5).im * e.im = A := by
    simpa only [Zsqrtd.re_mul] using congrArg Zsqrtd.re he
  have hj : (v ^ 5).re * e.im + (v ^ 5).im * e.re = B := by
    simpa only [Zsqrtd.im_mul] using congrArg Zsqrtd.im he
  have hv : ¬ 5 ∣ (v ^ 5).re := by
    intro h
    apply hA
    rw [← hr, mul_assoc 5]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_right _ _)
  have hd : 5 ∣ (v ^ 5).im := by
    have hh := (fifthParts v (A := (v ^ 5).re) (B := (v ^ 5).im) rfl).2
    rw [hh]
    exact ⟨v.im * (v.re ^ 4 + 10*v.re ^ 2*v.im ^ 2 + 5*v.im ^ 4), by ring⟩
  have h : 5 ∣ e.im := by
    have hh : 5 ∣ (v ^ 5).re * e.im := by
      rw [show (v ^ 5).re * e.im = B - (v ^ 5).im * e.re by linarith]
      exact dvd_sub hB (dvd_mul_of_dvd_left hd _)
    exact (primeFive.dvd_or_dvd hh).resolve_left hv
  unfold e at h
  interval_cases i <;> first | rfl | exact absurd h (by decide)

lemma quadFifth {d A B X : ℤ} (hd : d = -2 ∨ d = 5)
    (ho : ¬ 2 ∣ X ^ 5) (hc : IsCoprime A (d * B)) (he : X ^ 5 = A ^ 2 - d * B ^ 2)
    (hb : d = 5 → 5 ∣ B) : ∃ w : Zsqrtd d, w ^ 5 = (⟨A, B⟩ : Zsqrtd d) := by
  obtain ⟨v, u, hu, heq⟩ := quadUpToUnit hd ho hc he
  rcases hd with rfl | rfl
  · rcases imaginaryUnit u hu with h | h
    · rw [h, mul_one] at heq
      exact ⟨v, heq⟩
    · exact ⟨-v, by rw [← heq, h]; ring⟩
  obtain ⟨w, i, hi, h⟩ := pellClasses u hu
  rw [h, ← mul_assoc, ← mul_pow] at heq
  have hi0 := realUnitIndex (coprimeFive hc.of_mul_right_left) (hb rfl) _ hi heq
  rw [hi0, pow_zero, mul_one] at heq
  exact ⟨_,heq⟩

lemma squareFive (a : ℤ) : a ^ 2 % 5 = 0 ∨ a ^ 2 % 5 = 1 ∨ a ^ 2 % 5 = 4 := by
  have h : a ^ 2 % 5 = (a % 5) ^ 2 % 5 :=
    Int.ModEq.pow _ (show a ≡ a % 5 [ZMOD 5] by simp [Int.ModEq])
  rw [h]
  generalize hk : a % 5 = k
  have h0 : 0 ≤ k := by omega
  have h1 : k < 5 := by omega
  interval_cases k <;> decide

-- First mod 5 and then mod 25. A nonzero b mod 5 would make 2 a square.
lemma fiveDvdParam {a b Z : ℤ}
    (he : 16 * Z ^ 5 = b * (5 * a ^ 4 - 20 * a ^ 2 * b ^ 2 + 4 * b ^ 4)) : 5 ∣ b := by
  have h : 16 * (Z ^ 5 + b ^ 5) = 5 * (b * (a ^ 2 - 2 * b ^ 2) ^ 2) := by linarith
  have hs : 5 ∣ Z ^ 5 + b ^ 5 := by omega
  have hs' : 5 ∣ (Z + b) ^ 5 := by
    obtain ⟨m,hm⟩ := hs
    exact ⟨m + Z^4*b + 2*Z^3*b^2 + 2*Z^2*b^3 + Z*b^4, by linarith⟩
  obtain ⟨k,hk⟩ := primeFive.dvd_of_dvd_pow hs'
  have h25 : 25 ∣ Z ^ 5 + b ^ 5 := by
    rw [show Z = 5*k - b by omega]
    exact ⟨125*k^5 - 125*k^4*b + 50*k^3*b^2 - 10*k^2*b^3 + k*b^4, by ring⟩
  have hp : 5 ∣ b * (a ^ 2 - 2 * b ^ 2) ^ 2 := by omega
  rcases primeFive.dvd_or_dvd hp with hb | ht
  · exact hb
  have hq := primeFive.dvd_of_dvd_pow ht
  have ha := squareFive a
  have hb := squareFive b
  exact primeFive.dvd_of_dvd_pow (show 5 ∣ b ^ 2 by omega)

-- The imaginary factorization and removal of the ramified factor 5.
lemma imaginaryParam {X Y Z : ℤ} (hc : IsCoprime Y (2 * Z))
    (he : X ^ 5 = Y ^ 2 + 512 * Z ^ 10) :
    ∃ a b : ℤ, IsCoprime a (2 * b) ∧
      16 * Z ^ 5 = b * (5 * a ^ 4 - 20 * a ^ 2 * b ^ 2 + 4 * b ^ 4) := by
  have h1 := hc.of_mul_right_left
  have h2 := hc.of_mul_right_right
  have hg : IsCoprime Y ((-2) * (16 * Z ^ 5)) :=
    h1.neg_right.mul_right ((h1.pow_right (n := 4)).mul_right h2.pow_right)
  have ho : ¬ 2 ∣ X ^ 5 := by
    have := coprimeOdd (h1.pow_left (m := 2))
    omega
  have he' : X ^ 5 = Y ^ 2 - (-2) * (16 * Z ^ 5) ^ 2 := by linarith
  obtain ⟨w,hw⟩ := quadFifth (Or.inl rfl) ho hg he' (by omega)
  obtain ⟨ha,hb⟩ := fifthParts w hw
  have hcy : IsCoprime Y (16 * Z ^ 5) := hg.of_mul_right_right
  rw [ha,hb] at hcy
  have hca : IsCoprime Y 2 := h1
  rw [ha] at hca
  exact ⟨w.re,w.im,hca.of_mul_left_left.mul_right
    hcy.of_mul_left_left.of_mul_right_left, by linarith⟩

lemma firstSplit {a b Z : ℤ} (hc : IsCoprime a (2 * b))
    (he : 16 * Z ^ 5 = b * (5 * a ^ 4 - 20 * a ^ 2 * b ^ 2 + 4 * b ^ 4)) :
    ∃ s t : ℤ, b = 10000 * t ^ 5 ∧ Z = 5 * (s*t) ∧
      s ^ 5 = (a ^ 2 - 2 * b ^ 2) ^ 2 - 5 * (2000 * t ^ 5 * (4*b)) ^ 2 := by
  obtain ⟨w, rfl⟩ := fiveDvdParam he
  have h5 : 5 ∣ Z := by
    have hh : 5 ∣ 16 * Z ^ 5 := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact primeFive.dvd_of_dvd_pow (show 5 ∣ Z ^ 5 by omega)
  obtain ⟨z, rfl⟩ := h5
  let P := a ^ 4 - 100 * a ^ 2 * w ^ 2 + 500 * w ^ 4
  have h2 := hc.of_mul_right_left
  have ha5 := hc.of_mul_right_right.of_mul_right_left
  have haw := hc.of_mul_right_right.of_mul_right_right
  have hp2 : IsCoprime P 2 := by
    rw [show P = a ^ 4 + 2 * (-50 * a ^ 2 * w ^ 2 + 250 * w ^ 4) by unfold P; ring]
    exact h2.pow_left.add_mul_left_left _
  have hp5 : IsCoprime P 5 := by
    rw [show P = a ^ 4 + 5 * (-20 * a ^ 2 * w ^ 2 + 100 * w ^ 4) by unfold P; ring]
    exact ha5.pow_left.add_mul_left_left _
  have hpw : IsCoprime P w := by
    rw [show P = a ^ 4 + w * (-100 * a ^ 2 * w + 500 * w ^ 3) by unfold P; ring]
    exact haw.pow_left.add_mul_left_left _
  have hp : IsCoprime P 2000 := (hp2.pow_right (n := 4)).mul_right (hp5.pow_right (n := 3))
  have hne : P ≠ 0 := by have := coprimeOdd hp2; omega
  have ep : P * w = 2000 * z ^ 5 := by unfold P; linarith
  obtain ⟨s,t,hs,ht,hz⟩ := splitFifth hne hpw hp ep
  unfold P at hs
  refine ⟨s,t,by linarith,by rw [hz],?_⟩
  rw [ht] at hs ⊢
  linarith

-- Here B is positive and divisible by 5. The fifth power representation
-- does not require A itself to be odd.
lemma realParam {A B X : ℤ} (hb : 0 < B) (h5 : 5 ∣ B)
    (ho : ¬ 2 ∣ X ^ 5) (ha : IsCoprime A (5 * B)) (he : X ^ 5 = A ^ 2 - 5 * B ^ 2) :
    ∃ c d : ℤ, IsCoprime c (5 * d) ∧ ¬ 2 ∣ c ^ 2 + 5 * d ^ 2 ∧ 0 < d ∧
      B = 5 * d * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) := by
  obtain ⟨w,hw⟩ := quadFifth (Or.inr rfl) ho ha he (fun _ => h5)
  obtain ⟨hr,hi⟩ := fifthParts w hw
  have hcd : IsCoprime w.re (5 * w.im) := by
    rw [hr,hi] at ha
    exact ha.of_mul_left_left.of_isCoprime_of_dvd_right ⟨_, (mul_assoc _ _ _).symm⟩
  have hn : (w.re ^ 2 - 5 * w.im ^ 2) ^ 5 = X ^ 5 := by
    have h := congrArg Zsqrtd.norm hw
    simp only [pow_succ, pow_zero, one_mul, Zsqrtd.norm_mul] at h
    simp only [Zsqrtd.norm_def] at h
    rw [he]
    linear_combination h
  have hodd : ¬ 2 ∣ w.re ^ 2 + 5 * w.im ^ 2 := by
    intro h
    apply ho
    rw [← hn]
    exact dvd_pow (show 2 ∣ w.re ^ 2 - 5 * w.im ^ 2 by omega) (by decide)
  have eq : B = 5 * w.im * (w.re ^ 4 + 10 * w.re ^ 2 * w.im ^ 2 + 5 * w.im ^ 4) := by
    linarith
  have hpos : 0 < w.im := by
    by_contra! h
    have hh : 5 * w.im * (w.re ^ 4 + 10 * w.re ^ 2 * w.im ^ 2 + 5 * w.im ^ 4) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
    omega
  exact ⟨_,_,hcd,hodd,hpos,eq⟩

lemma splitRealParam {c d z : ℤ} {e : ℕ} (hd : 0 < d) (hc : IsCoprime c (5 * d))
    (he : 5 ^ (e+2) * z ^ 10 = 5 * d * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4)) :
    ∃ n m : ℤ, 0 < n ∧ c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4 = n ^ 10 ∧
      d = 5 ^ (e+1) * m ^ 10 := by
  let F := c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4
  have hfd : IsCoprime F d := by
    rw [show F = c ^ 4 + d * (10 * c ^ 2 * d + 5 * d ^ 3) by unfold F; ring]
    exact hc.of_mul_right_right.pow_left.add_mul_left_left _
  have hf5 : IsCoprime F 5 := by
    rw [show F = c ^ 4 + 5 * (2 * c ^ 2 * d ^ 2 + d ^ 4) by unfold F; ring]
    exact hc.of_mul_right_left.pow_left.add_mul_left_left _
  have he' : F * d = 5 ^ (e+1) * z ^ 10 := by
    rw [pow_succ _ (e+1)] at he
    unfold F
    linarith
  exact splitTen (by positivity) hfd hf5.pow_right he'

lemma fiveSides {A Y : ℤ} (ho : ¬ 2 ∣ A) (hy : ¬ 2 ∣ Y) (h5 : ¬ 5 ∣ A) (hc : IsCoprime A Y) :
    ∃ a b : ℤ, A = a + b ∧ (Y = a - b ∨ Y = b - a) ∧ ¬ 5 ∣ a ∧ IsCoprime a b := by
  obtain ⟨r, hr⟩ : 2 ∣ A + Y := by omega
  obtain ⟨s, hs⟩ : 2 ∣ A - Y := by omega
  obtain ⟨u, v, hu⟩ := hc
  have hh : IsCoprime r s := by
    refine ⟨u + v, u - v, ?_⟩
    rw [show A = r + s by omega, show Y = r - s by omega] at hu
    linear_combination hu
  by_cases he : 5 ∣ r
  · exact ⟨s, r, by omega, Or.inr (by omega), by omega, hh.symm⟩
  · exact ⟨r, s, by omega, Or.inl (by omega), he, hh⟩

-- The quartic is simultaneously a tenth power and C² - 20 d⁴.
-- Its square root gives the new fifth power, up to sign.
lemma quarticSplit {C d n : ℤ} (hC : 0 < C) (hd : 0 < d) (ho : ¬ 2 ∣ C)
    (hc : IsCoprime C (5 * d)) (he : C ^ 2 = (n ^ 5) ^ 2 + 20 * d ^ 4) :
    ∃ s t l : ℤ, 0 < s ∧ 0 < t ∧ d = s * t ∧ IsCoprime s (5 * t) ∧
      ¬ 2 ∣ l ^ 5 ∧ l ^ 5 = (s ^ 2) ^ 2 - 5 * (t ^ 2) ^ 2 := by
  have hn : ¬ 2 ∣ n ^ 5 := by
    have hC2 := coprimeOdd ((oddCoprime ho).pow_left (m := 2))
    intro h
    have hh : 2 ∣ (n ^ 5) ^ 2 := dvd_pow h (by decide)
    omega
  have hg : IsCoprime C (n ^ 5) := by
    have h1 : IsCoprime C (20 * d ^ 4) :=
      (((oddCoprime ho).pow_right (n := 2)).mul_right hc.of_mul_right_left).mul_right
        hc.of_mul_right_right.pow_right
    have h2 : IsCoprime C ((n ^ 5) ^ 2) := by
      rw [show (n ^ 5) ^ 2 = -(20 * d ^ 4) + C * C by linarith]
      exact (h1.neg_right.symm.add_mul_left_left _).symm
    exact h2.of_isCoprime_of_dvd_right (dvd_pow_self _ (by decide))
  obtain ⟨a,b,hs,hy,ha,hab⟩ := fiveSides ho hn (coprimeFive hc.of_mul_right_left) hg
  have h : a * b = 5 * d ^ 4 := by
    rw [hs] at he
    rcases hy with h1|h1 <;> rw [h1] at he <;> linarith
  have ap : 0 < a := by
    have hp : 0 < a * b := by rw [h]; positivity
    by_contra! hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle (show 0 ≤ b by omega)]
  obtain ⟨s,t,hsp,htp,rfl,rfl,hst⟩ := splitFourth ap hd hab (fiveCoprime ha) h
  have hst' : IsCoprime s (5 * t) := by
    apply IsCoprime.mul_right
    · exact (fiveCoprime ha).of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide))
    · exact (hab.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide))).of_isCoprime_of_dvd_right
        (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
  rcases hy with hy|hy
  · exact ⟨s,t,n,hsp,htp,hst,hst',hn,by linarith⟩
  · have hneg : ¬ 2 ∣ (-n) ^ 5 := by rw [show (-n) ^ 5 = -(n ^ 5) by ring]; omega
    exact ⟨s,t,-n,hsp,htp,hst,hst',hneg,by linarith⟩

lemma smaller {B c d s t : ℤ} (hd : 0 < d) (ht : 0 < t) (hst : d = s * t)
    (he : B = 5 * d * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4)) : t ^ 2 < B := by
  have htd : t ≤ d := Int.le_of_dvd hd ⟨s, by rw [mul_comm, hst]⟩
  have ht2 : t ^ 2 ≤ d ^ 2 := by nlinarith
  have hd4 : d ≤ d ^ 4 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ d by omega) (show 1 ≤ 4 by decide)
  have hf : d ≤ c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4 := by
    linarith [show 0 ≤ c ^ 4 + 10 * c ^ 2 * d ^ 2 by positivity]
  nlinarith [mul_le_mul_of_nonneg_left hf hd.le]

-- Keep the parameter B = 5^(e+2) z^10. The exponent above the
-- initial two powers of 5 doubles, while B itself decreases strictly.
lemma descent (A B X z : ℤ) (e : ℕ) (hb : 0 < B) (hbz : B = 5 ^ (e+2) * z ^ 10)
    (ho : ¬ 2 ∣ X ^ 5) (ha : IsCoprime A (5 * B)) (he : X ^ 5 = A ^ 2 - 5 * B ^ 2) :
    False := by
  induction h : B.natAbs using Nat.strong_induction_on generalizing A B X z e with
  | h k ih =>
    have hb5 : 5 ∣ B := by
      rw [hbz]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    obtain ⟨c,d,hc,hodd,hd,heq⟩ := realParam hb hb5 ho ha he
    obtain ⟨n,m,hn,hf,hdm⟩ := splitRealParam hd hc (hbz.symm.trans heq)
    have hcd5 : IsCoprime (c ^ 2 + 5 * d ^ 2) 5 :=
      hc.of_mul_right_left.pow_left.add_mul_left_left _
    have hcdd : IsCoprime (c ^ 2 + 5 * d ^ 2) d := by
      rw [show 5 * d ^ 2 = d * (5 * d) by ring]
      exact hc.of_mul_right_right.pow_left.add_mul_left_left _
    have hsquare : (c ^ 2 + 5 * d ^ 2) ^ 2 = (n ^ 5) ^ 2 + 20 * d ^ 4 := by linarith
    obtain ⟨s,t,l,hsp,htp,hst,hg,hlo,hl⟩ :=
      quarticSplit (by positivity) hd hodd (hcd5.mul_right hcdd) hsquare
    obtain ⟨_,r,_,_,htr⟩ := splitTen hsp hg.of_mul_right_right
      hg.of_mul_right_left.pow_right (hst.symm.trans hdm)
    have hnew : t ^ 2 = 5 ^ (2*e+2) * (r ^ 2) ^ 10 := by
      rw [htr, show 2*e+2 = (e+1)*2 by omega, pow_mul]
      ring
    have hg' : IsCoprime (s ^ 2) (5 * t ^ 2) :=
      hg.of_mul_right_left.pow_left.mul_right hg.of_mul_right_right.pow_left.pow_right
    have hlt : (t ^ 2).natAbs < k := by
      rw [← h]
      exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (sq_nonneg _) (smaller hd htp hst heq)
    exact ih _ hlt (s ^ 2) (t ^ 2) l (r ^ 2) (2*e) (by positivity) hnew hlo hg' hl rfl

lemma noFifthInt {X Y Z : ℤ} (hz : 0 < Z) (hc : IsCoprime Y (2 * Z))
    (he : X ^ 5 = Y ^ 2 + 512 * Z ^ 10) : False := by
  obtain ⟨a,b,hab,hef⟩ := imaginaryParam hc he
  obtain ⟨s,t,hb,hst,hs⟩ := firstSplit hab hef
  let B := 2000 * t ^ 5 * (4*b)
  let A := a ^ 2 - 2 * b ^ 2
  have ht : t ≠ 0 := by intro h; rw [h,mul_zero,mul_zero] at hst; omega
  have hbz : B = 5 ^ (5+2) * (2*t) ^ 10 := by unfold B; rw [hb]; ring
  have hB : 0 < B := by rw [hbz]; positivity
  have hdiv : 5 * B = 4 * b ^ 2 := by unfold B; rw [hb]; ring
  have hg : IsCoprime A (5 * B) := by
    rw [hdiv]
    have hA2 : IsCoprime A 2 := by
      rw [show A = a ^ 2 + 2 * (-b ^ 2) by unfold A; ring]
      exact hab.of_mul_right_left.pow_left.add_mul_left_left _
    have hAb : IsCoprime A b := by
      rw [show A = a ^ 2 + b * (-2 * b) by unfold A; ring]
      exact hab.of_mul_right_right.pow_left.add_mul_left_left _
    exact (hA2.pow_right (n := 2)).mul_right hAb.pow_right
  have ho : ¬ 2 ∣ s ^ 5 := by
    have ha := coprimeOdd (hab.of_mul_right_left.pow_left (m := 4))
    have hsf : s ^ 5 = a ^ 4 + 2 * (-2*a^2*b^2 + 2*b^4 - 2*b^2*B) := by
      change s ^ 5 = (a ^ 2 - 2*b^2)^2 - 5*B^2 at hs
      linear_combination hs - B * hdiv
    omega
  exact descent A B s (2*t) 5 hB hbz ho hg hs

/-- The proposition H2 of the filed reduction, with its exact rational constants. -/
theorem noFifth : ¬ ∃ x y : ℚ, x ^ 5 - 1 / 2 = y ^ 2 := by
  rintro ⟨x,y,he⟩
  obtain ⟨X,Y,z,hz,h2,hcy,_,_,_,_,_,hz'⟩ := weighted he
  obtain ⟨Z,rfl⟩ := h2
  exact noFifthInt (by omega : 0 < Z) hcy (by linarith : X ^ 5 = Y ^ 2 + 512 * Z ^ 10)

end OMA.Mo308964.Five

theorem OMA.solution : OMA.R_mo_308964_R1.H2 := OMA.Mo308964.Five.noFifth
