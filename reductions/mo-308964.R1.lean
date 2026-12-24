import OMAStatements.S_mo_308964

namespace OMA.R_mo_308964_R1

def H1 : Prop := ∀ p : ℕ, Nat.Prime p → 7 ≤ p → ¬ ∃ x y : ℚ, x ^ p - 1 / 2 = y ^ 2
def H2 : Prop := ¬ ∃ x y : ℚ, x ^ 5 - 1 / 2 = y ^ 2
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
      D ^ p = (2 * b) ^ 2 ∧ X ^ p = Y ^ 2 + 2 * b ^ 2 := by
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
  refine ⟨x.num, Y, b, D, bpos, hD, cy, ep, ?_⟩
  have ex : x = (x.num : ℚ) / D := by simpa [D] using (Rat.num_div_den x).symm
  rw [← ep, Int.cast_pow, ex, div_pow] at heq
  have hdq : (D : ℚ) ≠ 0 := by positivity
  have hcq := (div_left_inj' (pow_ne_zero p hdq)).mp heq
  exact_mod_cast hcq

-- Since D³ = (2b)², the rational number 2b/D is integral and even.
lemma normalizedCube {x y : ℚ} (he : x ^ 3 - 1 / 2 = y ^ 2) :
    ∃ X Y Z : ℤ, 0 < Z ∧ IsCoprime Y (2 * Z) ∧ X ^ 3 = Y ^ 2 + 32 * Z ^ 6 := by
  obtain ⟨X, Y, b, D, hb, hD, hc, hd, ha⟩ := normalizePoint (by decide) he
  have hq : (((2 * b : ℤ) : ℚ) / D) ^ 3 = ((2 * b : ℤ) : ℚ) := by
    rw [div_pow, div_eq_iff (by positivity)]
    exact_mod_cast (show (2 * b) ^ 3 = (2 * b) * D ^ 3 by rw [hd]; ring)
  obtain ⟨z, hz⟩ := ratIntegral (by decide) hq
  rw [← hz] at hq
  have ez : z ^ 3 = 2 * b := by exact_mod_cast hq
  obtain ⟨Z, hZ⟩ := Int.prime_two.dvd_of_dvd_pow
    (show 2 ∣ z ^ 3 by rw [ez]; exact dvd_mul_right 2 b)
  rw [hZ] at ez
  have eb : b = 4 * Z ^ 3 := by linarith
  have hzpos : 0 < Z := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hh (sq_nonneg Z)]
  refine ⟨X, Y, Z, hzpos,
    hc.of_isCoprime_of_dvd_right (by rw [← ez]; exact dvd_pow_self _ (by decide)), ?_⟩
  rw [ha, eb]
  ring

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

lemma splitCube {a b z c : ℤ}
    (ha : a ≠ 0) (hab : IsCoprime a b) (hac : IsCoprime a c) (he : a * b = c * z ^ 3) :
    ∃ m t : ℤ, a = m ^ 3 ∧ b = c * t ^ 3 ∧ z = m * t := by
  obtain ⟨m, u, hu⟩ := splitPower (by decide) hab hac he
  have hh : a = (m * (u : ℤ)) ^ 3 := by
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

-- Fourth powers. We use the two factorizations with the odd factor first.
lemma oddSquare {u : ℤ} (hu : ¬ 2 ∣ u) : u ^ 2 % 8 = 1 := by
  have h : (u ^ 2) % 8 = (u % 8) ^ 2 % 8 :=
    Int.ModEq.pow _ (show u ≡ u % 8 [ZMOD 8] by simp [Int.ModEq])
  rw [h]
  have hr : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  rcases hr with h1 | h1 | h1 | h1 <;> rw [h1] <;> decide

lemma oddFourth {u : ℤ} (hu : ¬ 2 ∣ u) : u ^ 4 % 8 = 1 := by
  rw [show u ^ 4 = (u ^ 2) ^ 2 by ring]
  exact oddSquare (by have := oddSquare hu; omega)

lemma twoSides {A Y : ℤ} (ho : ¬ 2 ∣ A) (hy : ¬ 2 ∣ Y) (hc : IsCoprime A Y) :
    ∃ a b : ℤ, A = a + b ∧ (Y = a - b ∨ Y = b - a) ∧ ¬ 2 ∣ a ∧ IsCoprime a b := by
  obtain ⟨r, hr⟩ : 2 ∣ A + Y := by omega
  obtain ⟨s, hs⟩ : 2 ∣ A - Y := by omega
  obtain ⟨u, v, hu⟩ := hc
  have hh : IsCoprime r s := by
    refine ⟨u + v, u - v, ?_⟩
    rw [show A = r + s by omega, show Y = r - s by omega] at hu
    linear_combination hu
  by_cases he : 2 ∣ r
  · exact ⟨s, r, by omega, Or.inr (by omega), by omega, hh.symm⟩
  · exact ⟨r, s, by omega, Or.inl (by omega), he, hh⟩

-- The coprime half-sum and half-difference have product c z⁴.
-- The odd factor is a fourth power. The other is c times a fourth power.
lemma factorSides {A Y z c : ℤ} (hA : 0 < A) (hz : 0 < z) (hc : 0 < c)
    (h2 : c = 2 ∨ c = 8) (ho : ¬ 2 ∣ A) (hy : ¬ 2 ∣ Y) (hg : IsCoprime A Y)
    (he : A ^ 2 = Y ^ 2 + 4 * c * z ^ 4) :
    ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ IsCoprime m (2 * n) ∧ z = m * n ∧ A = m ^ 4 + c * n ^ 4 ∧
      (Y = m ^ 4 - c * n ^ 4 ∨ Y = c * n ^ 4 - m ^ 4) := by
  obtain ⟨a, b, hS, hD, ha, hab⟩ := twoSides ho hy hg
  have h : a * b = c * z ^ 4 := by
    rw [hS] at he
    rcases hD with hD|hD <;> rw [hD] at he <;> linarith
  have ap : 0 < a := by
    have hp : 0 < a * b := by rw [h]; positivity
    by_contra! hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle (show 0 ≤ b by omega)]
  have hac : IsCoprime a c := by
    rcases h2 with rfl | rfl
    · exact oddCoprime ha
    · exact (oddCoprime ha).pow_right (n := 3)
  obtain ⟨m, n, hm, hn, rfl, rfl, heq⟩ := splitFourth ap hz hab hac h
  have hmn : IsCoprime m (2 * n) := by
    apply IsCoprime.mul_right
    · exact (oddCoprime ha).of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide))
    · exact (hab.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide))).of_isCoprime_of_dvd_right
        (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
  exact ⟨m, n, hm, hn, hmn, heq, hS, hD⟩

-- Use c = 2 and then c = 8. The two steps give b = mn and n = 2kr.
-- The sign in the last difference is forced modulo 8, so r < b gives descent.
lemma noFourthInt (b A Y : ℤ) (hb : 0 < b) (ha : 0 < A)
    (hg : IsCoprime Y (2 * b)) (he : A ^ 4 = Y ^ 2 + 8 * b ^ 4) : False := by
  induction h : b.natAbs using Nat.strong_induction_on generalizing b A Y with
  | h t ih =>
    have hy := coprimeOdd hg.of_mul_right_left
    have ao : ¬ 2 ∣ A ^ 2 := by
      have := oddSquare hy
      rw [show A ^ 4 = (A ^ 2) ^ 2 by ring] at he
      intro hd
      have : 2 ∣ (A ^ 2) ^ 2 := dvd_pow hd (by decide)
      omega
    have hay : IsCoprime (A ^ 2) Y := by
      have c : IsCoprime (8 * b ^ 4) Y :=
        (hg.of_mul_right_left.symm.pow_left (m := 3)).mul_left hg.of_mul_right_right.symm.pow_left
      have d : IsCoprime (A ^ 4) Y := by
        rw [he, add_comm, sq Y]
        exact c.add_mul_left_left _
      exact d.of_isCoprime_of_dvd_left (pow_dvd_pow _ (by decide))
    obtain ⟨m, n, hm, hn, hmn, hbmn, hs, _⟩ :=
      factorSides (by positivity) hb (by decide) (Or.inl rfl) ao hy hay
        (by linear_combination he : (A ^ 2) ^ 2 = Y ^ 2 + 4 * 2 * b ^ 4)
    have hmo := coprimeOdd hmn.of_mul_right_left
    have aodd : ¬ 2 ∣ A := fun had => ao (dvd_pow had (by decide))
    have evenN : 2 ∣ n := by
      by_contra hno
      have := oddSquare aodd
      have := oddFourth hmo
      have := oddFourth hno
      omega
    obtain ⟨l, hl⟩ := evenN
    have hlp : 0 < l := by omega
    have ham : IsCoprime A (m ^ 2) := by
      have c : IsCoprime (2 * n ^ 4) m := hmn.of_mul_right_left.symm.mul_left
        hmn.of_mul_right_right.symm.pow_left
      have d : IsCoprime (A ^ 2) (m ^ 2) := by
        rw [hs, add_comm, show m ^ 4 = m ^ 2 * m ^ 2 by ring]
        exact c.pow_right.add_mul_left_left _
      exact d.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide))
    have hmo2 : ¬ 2 ∣ m ^ 2 := fun hd => hmo (Int.prime_two.dvd_of_dvd_pow hd)
    rw [hl] at hs
    obtain ⟨k, r, hk, hr, hkr, hlkr, _, hdiff⟩ :=
      factorSides ha hlp (by decide) (Or.inr rfl) aodd hmo2 ham
        (by linear_combination hs : A ^ 2 = (m ^ 2) ^ 2 + 4 * 8 * l ^ 4)
    have hnext : k ^ 4 = m ^ 2 + 8 * r ^ 4 := by
      rcases hdiff with hd | hd
      · linarith
      · have := oddSquare hmo
        have := oddFourth (coprimeOdd hkr.of_mul_right_left)
        omega
    have hmr : IsCoprime m (2 * r) :=
      hmn.of_isCoprime_of_dvd_right (by rw [hl, hlkr]; exact ⟨2 * k, by ring⟩)
    have hlt : r.natAbs < t := by
      rw [← h]
      apply Int.natAbs_lt_natAbs_of_nonneg_of_lt hr.le
      have : r ≤ l := by nlinarith
      nlinarith
    exact ih _ hlt r k m hr hk hmr hnext rfl

lemma noFourth : ¬ ∃ x y : ℚ, x ^ 4 - 1 / 2 = y ^ 2 := by
  rintro ⟨x, y, he⟩
  obtain ⟨X, Y, b, D, hb, hD, hc, hd, ha⟩ := normalizePoint (by decide) he
  have dx : D ^ 2 = 2 * b := (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
    linear_combination hd)
  have hX : X ≠ 0 := by
    intro h
    rw [h] at ha
    nlinarith [sq_nonneg Y]
  obtain ⟨z, hz⟩ := Int.prime_two.dvd_of_dvd_pow
    (show 2 ∣ D ^ 2 by rw [dx]; exact dvd_mul_right 2 b)
  rw [hz] at dx
  have bz : b = 2 * z ^ 2 := by linarith
  have hzpos : 0 < z := by omega
  have hg : IsCoprime Y (2 * z) :=
    hc.of_isCoprime_of_dvd_right (by rw [bz]; exact ⟨2 * z, by ring⟩)
  exact noFourthInt z |X| Y hzpos (abs_pos.mpr hX) hg (by
    rw [Even.pow_abs (by decide : Even 4), ha, bz]
    ring)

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

-- The boundary case in the approximation for √6 would give a rational square root of 30.
lemma noBoundary (n w : ℤ) (hn : n ≠ 0) : 24 * w ^ 2 ≠ 5 * n ^ 2 := by
  intro h
  have hq : (((12 * w : ℤ) : ℚ) / n) ^ 2 = ((30 : ℤ) : ℚ) := by
    rw [div_pow, div_eq_iff (by exact_mod_cast pow_ne_zero 2 hn)]
    exact_mod_cast (show (12 * w) ^ 2 = 30 * n ^ 2 by linarith)
  obtain ⟨z, hz⟩ := ratIntegral (by decide) hq
  rw [← hz] at hq
  have hz2 : z ^ 2 = 30 := by exact_mod_cast hq
  have hh : |z| ≤ 5 ∨ 6 ≤ |z| := by omega
  rcases hh with h1 | h1 <;> nlinarith [sq_abs z, abs_nonneg z]

-- When nearest rounding fails for √6, move the first coordinate
-- one more unit away. Both errors here have been scaled by n.
lemma roundBounds {r w n : ℤ} (hp : 0 < n) (hr : 2 * |r| ≤ n) (hw : 2 * |w| ≤ n) :
    |r ^ 2 - (-2) * w ^ 2| < n ^ 2 ∧
    (|r ^ 2 - 6 * w ^ 2| < n ^ 2 ∨ |(n + |r|) ^ 2 - 6 * w ^ 2| < n ^ 2) := by
  have r2 : 4 * r ^ 2 ≤ n ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
  have w2 : 4 * w ^ 2 ≤ n ^ 2 := by nlinarith [sq_abs w, abs_nonneg w]
  constructor
  · rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg w, sq_nonneg r]
  by_cases he : 6 * w ^ 2 - r ^ 2 < n ^ 2
  · left
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg w]
  right
  have hrn := mul_le_mul_of_nonneg_left hr hp.le
  rw [abs_lt]
  constructor
  · nlinarith [sq_abs r, mul_nonneg hp.le (abs_nonneg r)]
  · have hlt : 2 * |r| < n ∨ n ^ 2 < 6 * w ^ 2 - r ^ 2 := by
      by_contra! h
      have eq : 2 * |r| = n := le_antisymm hr h.1
      have hh : 4 * r ^ 2 = n ^ 2 := by rw [← eq]; nlinarith [sq_abs r]
      exact noBoundary n w hp.ne' (by linarith [h.2])
    rcases hlt with h | h
    · nlinarith [sq_abs r, mul_lt_mul_of_pos_left h hp]
    · nlinarith [sq_abs r]

lemma roundPair (d x y n : ℤ) (hd : d = -2 ∨ d = 6) (hn : n ≠ 0) :
    ∃ a b : ℤ, |(x - n * a) ^ 2 - d * (y - n * b) ^ 2| < n ^ 2 := by
  obtain ⟨a, ha⟩ := nearestInt x n hn
  obtain ⟨b, hb⟩ := nearestInt y n hn
  have hh := roundBounds (abs_pos.mpr hn) ha hb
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

lemma noSquare {d : ℤ} (hd : d = -2 ∨ d = 6) (n : ℤ) : d ≠ n * n := by
  rcases hd with rfl | rfl
  · nlinarith
  · rcases (show |n| ≤ 2 ∨ 3 ≤ |n| by omega) with h | h <;>
      nlinarith [sq_abs n, abs_nonneg n]

lemma quadDomain {d : ℤ} (hd : d = -2 ∨ d = 6) : IsDomain (Zsqrtd d) := by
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
lemma quadDivision {d : ℤ} (hd : d = -2 ∨ d = 6) (x y : Zsqrtd d) (hy : y ≠ 0) :
    ∃ q : Zsqrtd d, (x - q * y).norm.natAbs < y.norm.natAbs := by
  have hn : y.norm ≠ 0 := mt (Zsqrtd.norm_eq_zero (noSquare hd) y).mp hy
  obtain ⟨a, b, hab⟩ := roundPair d (x * star y).re (x * star y).im y.norm hd hn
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

-- An element of least nonzero absolute norm generates the ideal.
lemma quadPID {d : ℤ} (hd : d = -2 ∨ d = 6) : IsPrincipalIdealRing (Zsqrtd d) := by
  classical
  constructor
  intro I
  by_cases h : ∃ n : ℕ, ∃ y : Zsqrtd d, y ∈ I ∧ y ≠ 0 ∧ y.norm.natAbs = n
  · obtain ⟨y, hy, hy0, he⟩ := Nat.find_spec h
    apply (Submodule.isPrincipal_iff I).mpr
    refine ⟨y, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hy)⟩
    intro x hx
    obtain ⟨q, hq⟩ := quadDivision hd x y hy0
    have hz : x - q * y = 0 := by
      by_contra hne
      have hm := Nat.find_min' h
        (show ∃ z : Zsqrtd d, z ∈ I ∧ z ≠ 0 ∧ z.norm.natAbs = (x - q * y).norm.natAbs from
          ⟨x - q * y, I.sub_mem hx (I.mul_mem_left q hy), hne, rfl⟩)
      omega
    exact Ideal.mem_span_singleton.mpr ⟨q, by rw [mul_comm, ← sub_eq_zero]; exact hz⟩
  · apply (Submodule.isPrincipal_iff I).mpr
    refine ⟨0, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr I.zero_mem)⟩
    intro x hx
    have he : x = 0 := by
      by_contra hne
      exact h ⟨_, x, hx, hne, rfl⟩
    rw [he]
    exact Submodule.zero_mem _

-- The trace 2A and norm X³ are coprime, so the two conjugates
-- are coprime. Apply the coprime product lemma in the principal ideal ring.
lemma quadCubeUpToUnit {d A B X : ℤ} (hd : d = -2 ∨ d = 6)
    (hc : IsCoprime A (2 * (d * B))) (he : X ^ 3 = A ^ 2 - d * B ^ 2) :
    ∃ w u : Zsqrtd d, IsUnit u ∧ w ^ 3 * u = (⟨A, B⟩ : Zsqrtd d) := by
  have := quadDomain hd
  have := quadPID hd
  let z : Zsqrtd d := ⟨A, B⟩
  have hn : z.norm = X ^ 3 := by
    rw [he, Zsqrtd.norm_def]
    change A * A - d * B * B = _
    ring
  have hs : z + star z = (↑(2 * A) : Zsqrtd d) := by
    unfold z
    rw [Zsqrtd.star_mk]
    apply Zsqrtd.ext <;> simp
    ring
  have h2 : IsCoprime (X ^ 3) 2 := by
    rw [he]
    obtain ⟨k, hk⟩ : 2 ∣ d := by rcases hd with rfl | rfl <;> norm_num
    rw [hk, show A ^ 2 - 2 * k * B ^ 2 = A ^ 2 + 2 * (-k * B ^ 2) by ring]
    exact hc.of_mul_right_left.pow_left.add_mul_left_left _
  have hA : IsCoprime (X ^ 3) A := by
    rw [he, show A ^ 2 - d * B ^ 2 = -(d * B * B) + A * A by ring]
    have hg := hc.of_mul_right_right.symm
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
  have e : z * star z = (X : Zsqrtd d) ^ 3 := by
    rw [← Zsqrtd.norm_eq_mul_conj, hn, Int.cast_pow]
  obtain ⟨w, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hzz e
  exact ⟨w, u, u.isUnit, hu⟩

lemma cubeParts {d A B : ℤ} (w : Zsqrtd d)
    (he : w ^ 3 = (⟨A, B⟩ : Zsqrtd d)) :
    A = w.re * (w.re ^ 2 + 3 * d * w.im ^ 2) ∧ B = w.im * (3 * w.re ^ 2 + d * w.im ^ 2) := by
  have hr := congrArg Zsqrtd.re he
  have hi := congrArg Zsqrtd.im he
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at hr hi
  constructor
  · linear_combination -hr
  · linear_combination -hi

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

-- Multiplication by either of two inverse units preserves
-- the union of the three indicated classes modulo cubes.
lemma movePell {R : Type} [CommRing R] {u e f : R} (hef : e * f = 1)
    (hu : ∃ w : R, u = w ^ 3 ∨ u = w ^ 3 * e ∨ u = w ^ 3 * f) :
    (∃ w : R, u * e = w ^ 3 ∨ u * e = w ^ 3 * e ∨ u * e = w ^ 3 * f) ∧
    (∃ w : R, u * f = w ^ 3 ∨ u * f = w ^ 3 * e ∨ u * f = w ^ 3 * f) := by
  obtain ⟨w, h | h | h⟩ := hu
  · exact ⟨⟨w, Or.inr (Or.inl (by rw [h]))⟩, ⟨w, Or.inr (Or.inr (by rw [h]))⟩⟩
  · rw [h]
    exact ⟨⟨w * e, Or.inr (Or.inr (by linear_combination -w ^ 3 * e ^ 2 * hef))⟩,
      ⟨w, Or.inl (by rw [mul_assoc, hef, mul_one])⟩⟩
  · rw [h]
    exact ⟨⟨w, Or.inl (by rw [mul_assoc, mul_comm f, hef, mul_one])⟩,
      ⟨w * f, Or.inr (Or.inl (by linear_combination -w ^ 3 * f ^ 2 * hef))⟩⟩

lemma pellSmaller {a b : ℤ} (hn : a ^ 2 - 6 * b ^ 2 = 1) (hb : b ≠ 0) :
    (5 * b - 2 * a).natAbs < b.natAbs ∨ (5 * b + 2 * a).natAbs < b.natAbs := by
  have hpos : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hab : 2 * |b| < |a| := by
    nlinarith [sq_abs b, sq_abs a, abs_nonneg b, abs_nonneg a]
  have hba : |a| < 3 * |b| := by
    nlinarith [sq_abs b, sq_abs a, abs_nonneg b, abs_nonneg a, show 1 ≤ b ^ 2 by omega]
  have hh : |5 * b - 2 * a| < |b| ∨ |5 * b + 2 * a| < |b| := by
    simp only [abs_lt]
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb' | hb' <;>
      simp only [abs_of_nonneg, abs_of_nonpos, ha, hb'] at hab hba ⊢ <;> omega
  simp only [← Int.natCast_natAbs] at hh
  exact_mod_cast hh

-- For norm one, multiply by 5 ± 2√6 to decrease the absolute
-- value of the second coefficient until the element is ±1.
lemma pellClasses (u : Zsqrtd 6) (hn : u.norm = 1) :
    ∃ w : Zsqrtd 6, u = w ^ 3 ∨ u = w ^ 3 * ⟨5, 2⟩ ∨ u = w ^ 3 * ⟨5, -2⟩ := by
  let e : Zsqrtd 6 := ⟨5, 2⟩
  let f : Zsqrtd 6 := ⟨5, -2⟩
  have ef : e * f = 1 := by unfold e f; decide
  have en : e.norm = 1 := by unfold e; decide
  have fn : f.norm = 1 := by unfold f; decide
  induction h : u.im.natAbs using Nat.strong_induction_on generalizing u with
  | h n ih =>
    have hn' : u.re ^ 2 - 6 * u.im ^ 2 = 1 := by rw [Zsqrtd.norm_def] at hn; linarith
    by_cases h0 : u.im = 0
    · rw [h0] at hn'
      have hr : (u.re - 1) * (u.re + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hr with h1 | h1
      · refine ⟨1, Or.inl ?_⟩
        rw [one_pow]
        exact Zsqrtd.ext (show u.re = 1 by omega) h0
      · refine ⟨-1, Or.inl ?_⟩
        rw [show (-1 : Zsqrtd 6) ^ 3 = -1 by ring]
        exact Zsqrtd.ext (show u.re = -1 by omega) h0
    rcases pellSmaller hn' h0 with hlt | hlt
    · have hm : (u * f).im.natAbs < n := by
        rw [← h, show (u * f).im = 5 * u.im - 2 * u.re by
          rw [Zsqrtd.im_mul]; change u.re * (-2) + u.im * 5 = _; ring]
        exact hlt
      have hh := (movePell ef (ih _ hm (u * f) (by rw [Zsqrtd.norm_mul, hn, fn, one_mul]) rfl)).1
      rw [mul_assoc, mul_comm f, ef, mul_one] at hh
      exact hh
    · have hm : (u * e).im.natAbs < n := by
        rw [← h, show (u * e).im = 5 * u.im + 2 * u.re by
          rw [Zsqrtd.im_mul]; change u.re * 2 + u.im * 5 = _; ring]
        exact hlt
      have hh := (movePell ef (ih _ hm (u * e) (by rw [Zsqrtd.norm_mul, hn, en, one_mul]) rfl)).2
      rw [mul_assoc, ef, mul_one] at hh
      exact hh

lemma squareThree (u : ℤ) : u ^ 2 % 3 = 0 ∨ u ^ 2 % 3 = 1 := by
  have h : u ^ 2 % 3 = (u % 3) ^ 2 % 3 :=
    Int.ModEq.pow _ (show u ≡ u % 3 [ZMOD 3] by simp [Int.ModEq])
  rw [h]
  generalize hk : u % 3 = k
  have h1 : 0 ≤ k := by omega
  have h2 : k < 3 := by omega
  interval_cases k <;> decide

lemma cubeNine (u : ℤ) : u ^ 3 % 9 = 0 ∨ u ^ 3 % 9 = 1 ∨ u ^ 3 % 9 = 8 := by
  have h : u ^ 3 % 9 = (u % 9) ^ 3 % 9 :=
    Int.ModEq.pow _ (show u ≡ u % 9 [ZMOD 9] by simp [Int.ModEq])
  rw [h]
  generalize hk : u % 9 = k
  have h1 : 0 ≤ k := by omega
  have h2 : k < 9 := by omega
  interval_cases k <;> decide

lemma realUnitNorm (u : Zsqrtd 6) (hu : IsUnit u) : u.norm = 1 := by
  rcases Int.isUnit_iff.mp ((Zsqrtd.isUnit_iff_norm_isUnit u).mp hu) with h | h
  · exact h
  · rw [Zsqrtd.norm_def] at h
    have hh : u.re ^ 2 - 6 * u.im ^ 2 = -1 := by linarith
    have := squareThree u.re
    omega

-- Modulo 3 a cube is scalar. If multiplication by 5 ± 2√6
-- leaves it scalar, the result must vanish modulo 3.
lemma realObstruction {A B i : ℤ} (hA : ¬ 3 ∣ A) (hB : 3 ∣ B) (hi : i = 2 ∨ i = -2)
    (w : Zsqrtd 6) (he : w ^ 3 * ⟨5, i⟩ = (⟨A, B⟩ : Zsqrtd 6)) : False := by
  have hr := congrArg Zsqrtd.re he
  have hh := congrArg Zsqrtd.im he
  rw [Zsqrtd.re_mul] at hr
  rw [Zsqrtd.im_mul] at hh
  change (w ^ 3).re * 5 + 6 * (w ^ 3).im * i = A at hr
  change (w ^ 3).re * i + (w ^ 3).im * 5 = B at hh
  have hd : 3 ∣ (w ^ 3).im := by
    refine ⟨w.im * (w.re ^ 2 + 2 * w.im ^ 2), ?_⟩
    simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  rcases hi with rfl | rfl <;> omega

lemma quadCube {d A B X : ℤ} (hd : d = -2 ∨ d = 6)
    (hc : IsCoprime A (2 * (d * B))) (he : X ^ 3 = A ^ 2 - d * B ^ 2) (hb : d = 6 → 3 ∣ B) :
    ∃ w : Zsqrtd d, w ^ 3 = (⟨A, B⟩ : Zsqrtd d) := by
  obtain ⟨v, u, hu, heq⟩ := quadCubeUpToUnit hd hc he
  rcases hd with rfl | rfl
  · rcases imaginaryUnit u hu with h | h
    · rw [h, mul_one] at heq
      exact ⟨v, heq⟩
    · exact ⟨-v, by rw [← heq, h]; ring⟩
  have hA : ¬ 3 ∣ A := Int.prime_three.coprime_iff_not_dvd.mp
    (hc.symm.of_isCoprime_of_dvd_left (by exact ⟨4 * B, by ring⟩))
  obtain ⟨w, h | h | h⟩ := pellClasses u (realUnitNorm u hu)
  · exact ⟨v * w, by rw [mul_pow, ← heq, h]⟩
  · rw [h, ← mul_assoc, ← mul_pow] at heq
    exact (realObstruction hA (hb rfl) (Or.inl rfl) _ heq).elim
  · rw [h, ← mul_assoc, ← mul_pow] at heq
    exact (realObstruction hA (hb rfl) (Or.inr rfl) _ heq).elim

lemma cubeParam {d A B X : ℤ} (hd : d = -2 ∨ d = 6)
    (hc : IsCoprime A (2 * (d * B))) (he : X ^ 3 = A ^ 2 - d * B ^ 2) (hb : d = 6 → 3 ∣ B) :
    ∃ u v : ℤ, IsCoprime u (2 * v) ∧ B = v * (3 * u ^ 2 + d * v ^ 2) := by
  obtain ⟨w, hw⟩ := quadCube hd hc he hb
  obtain ⟨ha, hb⟩ := cubeParts w hw
  have hg : IsCoprime A (2 * B) := hc.of_isCoprime_of_dvd_right ⟨d, by ring⟩
  rw [ha, hb] at hg
  exact ⟨w.re, w.im, hg.of_mul_left_left.of_isCoprime_of_dvd_right
    ⟨3 * w.re ^ 2 + d * w.im ^ 2, by ring⟩, hb⟩

lemma cubeResidue {u v s t : ℤ} (hv : ¬ 3 ∣ v) (ht : v = 4 * t ^ 3)
    (hs : 3 * u ^ 2 - 2 * v ^ 2 = s ^ 3) : False := by
  have h := cubeNine t
  have hh : v % 9 = 4 ∨ v % 9 = 5 := by omega
  have he : v ^ 2 % 9 = (v % 9) ^ 2 % 9 :=
    Int.ModEq.pow _ (show v ≡ v % 9 [ZMOD 9] by simp [Int.ModEq])
  have h7 : v ^ 2 % 9 = 7 := by rw [he]; rcases hh with h1 | h1 <;> rw [h1] <;> norm_num
  have hu := squareThree u
  have h9 := cubeNine s
  omega

lemma threeDvdParam {u v Z : ℤ} (hc : IsCoprime u (2 * v))
    (he : 4 * Z ^ 3 = v * (3 * u ^ 2 - 2 * v ^ 2)) : 3 ∣ v := by
  by_contra hv
  have hu := coprimeOdd hc.of_mul_right_left
  have h2 : ¬ 2 ∣ 3 * u ^ 2 - 2 * v ^ 2 := by have := oddSquare hu; omega
  have hg : IsCoprime (3 * u ^ 2 - 2 * v ^ 2) v := by
    rw [show 3 * u ^ 2 - 2 * v ^ 2 = 3 * u ^ 2 + v * (-2 * v) by ring]
    exact ((Int.prime_three.coprime_iff_not_dvd.mpr hv).mul_left
      hc.of_mul_right_right.pow_left).add_mul_left_left _
  have e : (3 * u ^ 2 - 2 * v ^ 2) * v = 4 * Z ^ 3 := by rw [he, mul_comm]
  have hne : 3 * u ^ 2 - 2 * v ^ 2 ≠ 0 := by omega
  obtain ⟨s, t, hs, ht, _⟩ :=
    splitCube hne hg ((oddCoprime h2).pow_right (n := 2)) e
  exact cubeResidue hv ht hs

-- Factor in ℤ[√(-2)]. Modulo 9 we must have 3 ∣ v. With v = 3w
-- and Z = 3z we can split the coprime factors in (u² - 6w²)w = 12z³.
lemma imaginaryStep {X Y Z : ℤ} (hc : IsCoprime Y (2 * Z))
    (he : X ^ 3 = Y ^ 2 + 32 * Z ^ 6) :
    ∃ u t s : ℤ, IsCoprime u (2 * (6 * (12 * t ^ 3))) ∧ s ^ 3 = u ^ 2 - 6 * (12 * t ^ 3) ^ 2 ∧
      Z = 3 * (s * t) := by
  have hg : IsCoprime Y (2 * ((-2) * (4 * Z ^ 3))) := by
    have h1 := hc.of_mul_right_left
    have h2 := hc.of_mul_right_right
    exact h1.mul_right (h1.neg_right.mul_right ((h1.pow_right (n := 2)).mul_right h2.pow_right))
  have he' : X ^ 3 = Y ^ 2 - (-2) * (4 * Z ^ 3) ^ 2 := by linarith
  obtain ⟨u, v, huv, hv⟩ := cubeParam (Or.inl rfl) hg he' (by omega)
  have hv' : 4 * Z ^ 3 = v * (3 * u ^ 2 - 2 * v ^ 2) := by linarith
  obtain ⟨w, hvw⟩ := threeDvdParam huv hv'
  rw [hvw] at hv' huv
  have h3 : 3 ∣ Z := by
    have hd : 3 ∣ 4 * Z ^ 3 := by rw [hv']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    apply Int.prime_three.dvd_of_dvd_pow (n := 3)
    omega
  obtain ⟨z, rfl⟩ := h3
  have hu2 := huv.of_mul_right_left
  have hu3 := huv.of_mul_right_right.of_mul_right_left
  have huw := huv.of_mul_right_right.of_mul_right_right
  have hco : IsCoprime u (2 * (6 * w)) := by
    rw [show (6 : ℤ) = 2 * 3 by norm_num]
    exact hu2.mul_right ((hu2.mul_right hu3).mul_right huw)
  have hf2 : IsCoprime (u ^ 2 - 6 * w ^ 2) 2 := by
    rw [show u ^ 2 - 6 * w ^ 2 = u ^ 2 + 2 * (-3 * w ^ 2) by ring]
    exact hu2.pow_left.add_mul_left_left _
  have hf3 : IsCoprime (u ^ 2 - 6 * w ^ 2) 3 := by
    rw [show u ^ 2 - 6 * w ^ 2 = u ^ 2 + 3 * (-2 * w ^ 2) by ring]
    exact hu3.pow_left.add_mul_left_left _
  have hfw : IsCoprime (u ^ 2 - 6 * w ^ 2) w := by
    rw [show u ^ 2 - 6 * w ^ 2 = u ^ 2 + w * (-6 * w) by ring]
    exact huw.pow_left.add_mul_left_left _
  have hf12 : IsCoprime (u ^ 2 - 6 * w ^ 2) 12 :=
    (hf2.pow_right (n := 2)).mul_right hf3
  have hne : u ^ 2 - 6 * w ^ 2 ≠ 0 := by have := coprimeOdd hf2; omega
  have ep : (u ^ 2 - 6 * w ^ 2) * w = 12 * z ^ 3 := by linarith
  obtain ⟨s, t, hs, ht, hzst⟩ := splitCube hne hfw hf12 ep
  rw [ht] at hco hs
  exact ⟨u, t, s, hco, hs.symm, by rw [hzst]⟩

-- Factor in ℤ[√6]. The coefficient of √6 gives (a² + 2b²)b = 4t³.
-- Splitting this product gives another solution of the original cubic equation.
lemma realStep {u t s : ℤ} (hc : IsCoprime u (2 * (6 * (12 * t ^ 3))))
    (he : s ^ 3 = u ^ 2 - 6 * (12 * t ^ 3) ^ 2) :
    ∃ a d e : ℤ, IsCoprime a (2 * d) ∧ e ^ 3 = a ^ 2 + 32 * d ^ 6 ∧ t = e * d := by
  obtain ⟨a, b, hab, hb⟩ := cubeParam (Or.inr rfl) hc he (fun _ => ⟨4 * t ^ 3, by ring⟩)
  have h2 : IsCoprime (a ^ 2 + 2 * b ^ 2) 2 := hab.of_mul_right_left.pow_left.add_mul_left_left _
  have hg : IsCoprime (a ^ 2 + 2 * b ^ 2) b := by
    rw [show a ^ 2 + 2 * b ^ 2 = a ^ 2 + b * (2 * b) by ring]
    exact hab.of_mul_right_right.pow_left.add_mul_left_left _
  have hne : a ^ 2 + 2 * b ^ 2 ≠ 0 := by have := coprimeOdd h2; omega
  have ep : (a ^ 2 + 2 * b ^ 2) * b = 4 * t ^ 3 := by linarith
  obtain ⟨e, d, he', hd, ht⟩ := splitCube hne hg (h2.pow_right (n := 2)) ep
  rw [hd] at he' hab
  have had : IsCoprime a (2 * d) := hab.of_isCoprime_of_dvd_right ⟨4 * d ^ 2, by ring⟩
  exact ⟨a, d, e, had, by linarith, ht⟩

-- The two factorizations give Z = 3sed, so the new parameter |d| is smaller.
lemma noCubeInt (Z X Y : ℤ) (hz : 0 < Z) (hc : IsCoprime Y (2 * Z))
    (he : X ^ 3 = Y ^ 2 + 32 * Z ^ 6) : False := by
  induction h : Z.natAbs using Nat.strong_induction_on generalizing Z X Y with
  | h n ih =>
    obtain ⟨u, t, s, hu, hs, hzst⟩ := imaginaryStep hc he
    obtain ⟨a, d, e, ha, he', ht⟩ := realStep hu hs
    have hz' : Z = 3 * (s * e) * d := by rw [hzst, ht]; ring
    have hd : d ≠ 0 := by intro h0; rw [h0, mul_zero] at hz'; omega
    have hse : s * e ≠ 0 := by intro h0; rw [h0, mul_zero, zero_mul] at hz'; omega
    have hpos := abs_pos.mpr hd
    have hlt : |d|.natAbs < n := by
      rw [← h]
      apply Int.natAbs_lt_natAbs_of_nonneg_of_lt hpos.le
      have hh : Z = 3 * |s * e| * |d| := by
        calc
          Z = |Z| := (abs_of_pos hz).symm
          _ = _ := by rw [hz', abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 3)]
      have hs1 : 1 ≤ |s * e| := by have := abs_pos.mpr hse; omega
      nlinarith
    have hg : IsCoprime a (2 * |d|) := by
      rcases le_total 0 d with hl | hl
      · rw [abs_of_nonneg hl]
        exact ha
      · rw [abs_of_nonpos hl, mul_neg]
        exact ha.neg_right
    exact ih _ hlt |d| e a hpos hg (by rw [Even.pow_abs (by decide : Even 6)]; exact he') rfl

lemma noCube : ¬ ∃ x y : ℚ, x ^ 3 - 1 / 2 = y ^ 2 := by
  rintro ⟨x, y, he⟩
  obtain ⟨X, Y, Z, hz, hg, hh⟩ := normalizedCube he
  exact noCubeInt Z X Y hz hg hh

-- Any point for n yields a point for every divisor d of n.
lemma divisorPoint {n d : ℕ} (h : d ∣ n) {x y : ℚ}
    (he : x ^ n + (-(1 / 2)) = y ^ 2) : ∃ u v : ℚ, u ^ d - 1 / 2 = v ^ 2 := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨x ^ k, y, by rw [← pow_mul, mul_comm k, sub_eq_add_neg]; exact he⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_308964.main := by
  intro h1 h2
  refine ⟨-(1 / 2), ?_⟩
  rintro n hn ⟨x, y, he⟩
  have oddPrime : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → False := by
    intro p hp hne hd
    have lo := hp.two_le
    have n4 : p ≠ 4 := by rintro rfl; norm_num at hp
    have n6 : p ≠ 6 := by rintro rfl; norm_num at hp
    by_cases p3 : p = 3
    · subst p
      exact noCube (divisorPoint hd he)
    by_cases p5 : p = 5
    · subst p
      exact h2 (divisorPoint hd he)
    exact h1 p hp (by omega) (divisorPoint hd he)
  -- If no odd prime divides n, extract two successive factors of 2.
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have pe : p = 2 := by by_contra h; exact oddPrime p hp h hd
  subst p
  obtain ⟨m, rfl⟩ := hd
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have qe : q = 2 := by by_contra h; exact oddPrime q hq h (dvd_mul_of_dvd_right hd _)
  subst q
  exact noFourth (divisorPoint (show 4 ∣ 2 * m by omega) he)

end OMA.R_mo_308964_R1
