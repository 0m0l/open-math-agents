import OMAReductions.R_mo_415268_R1

namespace OMA.Mo415268Aux

/-- The quartic `2X⁴ - 8X³ - 2X - 1` has no rational root (a 2-adic argument). -/
theorem no_root (X : ℚ) : 2 * X ^ 4 - 8 * X ^ 3 - 2 * X - 1 ≠ 0 := by
  intro h
  set p : ℤ := X.num with hp
  set q : ℤ := (X.den : ℤ) with hq
  have hq0 : (q : ℚ) ≠ 0 := by
    rw [hq]; push_cast; exact_mod_cast X.den_nz
  have hX : X = (p : ℚ) / (q : ℚ) := by
    rw [hp, hq]; push_cast; exact (Rat.num_div_den X).symm
  have e : ((2 * p ^ 4 - 8 * p ^ 3 * q - 2 * p * q ^ 3 - q ^ 4 : ℤ) : ℚ) =
      (q : ℚ) ^ 4 * (2 * X ^ 4 - 8 * X ^ 3 - 2 * X - 1) := by
    rw [hX]; push_cast; field_simp; try ring
  rw [h, mul_zero] at e
  have e' : 2 * p ^ 4 - 8 * p ^ 3 * q - 2 * p * q ^ 3 - q ^ 4 = 0 := by exact_mod_cast e
  have h2q : (2 : ℤ) ∣ q ^ 4 := ⟨p ^ 4 - 4 * p ^ 3 * q - p * q ^ 3, by linear_combination (-1 : ℤ) * e'⟩
  have hq2 : (2 : ℤ) ∣ q := Int.prime_two.dvd_of_dvd_pow h2q
  obtain ⟨r, hr⟩ := hq2
  rw [hr] at e'
  have h3 : (2 : ℤ) * p ^ 4 = 2 * (2 * (4 * (p ^ 3 * r + p * r ^ 3 + r ^ 4))) := by
    linear_combination e'
  have h4 : p ^ 4 = 2 * (4 * (p ^ 3 * r + p * r ^ 3 + r ^ 4)) := mul_left_cancel₀ two_ne_zero h3
  have hp2 : (2 : ℤ) ∣ p := Int.prime_two.dvd_of_dvd_pow ⟨_, h4⟩
  have a1 : 2 ∣ X.num.natAbs := Int.ofNat_dvd_left.mp hp2
  have a2 : 2 ∣ X.den := by
    have : ((2 : ℕ) : ℤ) ∣ (X.den : ℤ) := ⟨r, by rw [← hq, hr]; push_cast; ring⟩
    exact Int.natCast_dvd_natCast.mp this
  have := Nat.dvd_gcd a1 a2
  rw [X.reduced.gcd_eq_one] at this
  omega

/-- The tangent-line doubling never lands on `x³ = 8A`. -/
theorem noeq (A x : ℚ) (hA : 0 < A) (hx : x ^ 3 + A ≠ 0) :
    (x * (x ^ 3 - 8 * A) / (4 * (x ^ 3 + A))) ^ 3 ≠ 8 * A := by
  set u := x * (x ^ 3 - 8 * A) / (4 * (x ^ 3 + A)) with hu_def
  intro hu
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0] at hu; norm_num at hu; linarith
  have hdef : u * (4 * (x ^ 3 + A)) = x * (x ^ 3 - 8 * A) := by
    rw [hu_def]; field_simp
  have e1 : 2 * x ^ 4 - 8 * u * x ^ 3 - 2 * x * u ^ 3 - u ^ 4 = 0 := by
    linear_combination (-2 : ℚ) * hdef - (2 * x + u) * hu
  apply no_root (x / u)
  have : 2 * (x / u) ^ 4 - 8 * (x / u) ^ 3 - 2 * (x / u) - 1 =
      (2 * x ^ 4 - 8 * u * x ^ 3 - 2 * x * u ^ 3 - u ^ 4) / u ^ 4 := by
    field_simp
    try ring
  rw [this, e1, zero_div]

/-- The duplication formula on `v² = u³ + A`. -/
theorem dup (A x y : ℚ) (hy : y ^ 2 = x ^ 3 + A) (hy0 : y ≠ 0) :
    ((x ^ 6 + 20 * A * x ^ 3 - 8 * A ^ 2) / (8 * y ^ 3)) ^ 2 =
      (x * (x ^ 3 - 8 * A) / (4 * (x ^ 3 + A))) ^ 3 + A := by
  have h3 : (y ^ 3) ^ 2 = (x ^ 3 + A) ^ 3 := by rw [← hy]; ring
  have hxa : x ^ 3 + A ≠ 0 := by rw [← hy]; exact pow_ne_zero 2 hy0
  rw [div_pow, mul_pow, h3]
  field_simp
  ring

theorem rootfin (n : ℕ) (hn : 0 < n) (c : ℚ) : {t : ℚ | t ^ n = c}.Finite := by
  have hP : (Polynomial.X ^ n - Polynomial.C c : Polynomial ℚ) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero hn c
  refine (Polynomial.finite_setOf_isRoot hP).subset ?_
  intro t ht
  simp only [Set.mem_setOf_eq] at ht
  simp [Polynomial.IsRoot, ht]

theorem descent (A : ℚ) (hA : 0 < A) (m : ℚ) (hm0 : 0 < m) (hm : m ^ 3 < 8 * A) :
    ∀ n : ℕ, ∀ x y : ℚ, y ^ 2 = x ^ 3 + A → 0 < x → x ^ 3 ≠ 8 * A → x < 4 ^ n * m →
      ∃ u v : ℚ, v ^ 2 = u ^ 3 + A ∧ 0 < u ∧ u ^ 3 < 8 * A := by
  intro n
  induction n with
  | zero =>
    intro x y hy hx _ hxm
    refine ⟨x, y, hy, hx, ?_⟩
    simp only [pow_zero, one_mul] at hxm
    have : x ^ 3 < m ^ 3 := by gcongr
    linarith
  | succ n ih =>
    intro x y hy hx hne hxm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨x, y, hy, hx, hlt⟩
    have hxa : 0 < x ^ 3 + A := by positivity
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0] at hy; linarith
    apply ih (x * (x ^ 3 - 8 * A) / (4 * (x ^ 3 + A)))
      ((x ^ 6 + 20 * A * x ^ 3 - 8 * A ^ 2) / (8 * y ^ 3)) (dup A x y hy hy0)
    · apply div_pos
      · exact mul_pos hx (by linarith)
      · positivity
    · exact noeq A x hA hxa.ne'
    · rw [div_lt_iff₀ (by positivity)]
      have h4 : x < 4 * (4 ^ n * m) := by rw [pow_succ] at hxm; linarith
      have hpos : 0 < 4 ^ n * m := by positivity
      nlinarith [mul_pos hx hA, mul_pos (sub_pos.mpr h4) hxa]

end OMA.Mo415268Aux

open OMA.Mo415268Aux in
theorem OMA.solution : OMA.R_mo_415268_R1.H2 := by
  intro A hA hinf
  set S := {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + A}
  let B : Set (ℚ × ℚ) := ({0} ×ˢ {y : ℚ | y ^ 2 = A}) ∪ ({x : ℚ | x ^ 3 = -A} ×ˢ {0}) ∪
    ({x : ℚ | x ^ 3 = 8 * A} ×ˢ {y : ℚ | y ^ 2 = 9 * A})
  have hB : B.Finite := by
    refine ((Set.Finite.prod (Set.finite_singleton 0) (rootfin 2 (by norm_num) A)).union
      (Set.Finite.prod (rootfin 3 (by norm_num) (-A)) (Set.finite_singleton 0))).union
      (Set.Finite.prod (rootfin 3 (by norm_num) (8 * A)) (rootfin 2 (by norm_num) (9 * A)))
  obtain ⟨⟨x, y⟩, hS, hnB⟩ := (hinf.diff hB).nonempty
  have hy : y ^ 2 = x ^ 3 + A := hS
  have hx0 : x ≠ 0 := by
    intro h; apply hnB; left; left
    exact ⟨h, by simp only [Set.mem_setOf_eq]; rw [hy, h]; ring⟩
  have hy0 : y ≠ 0 := by
    intro h; apply hnB; left; right
    refine ⟨?_, h⟩
    simp only [Set.mem_setOf_eq]
    rw [h] at hy; linarith
  have h8 : x ^ 3 ≠ 8 * A := by
    intro h; apply hnB; right
    exact ⟨h, by simp only [Set.mem_setOf_eq]; rw [hy, h]; ring⟩
  set m : ℚ := A / (A + 1) with hm
  have hm0 : 0 < m := by positivity
  have hm1 : m < 1 := by rw [hm, div_lt_one (by linarith)]; linarith
  have hmA : m < A := by
    rw [hm, div_lt_iff₀ (by linarith)]; nlinarith
  have hm3 : m ^ 3 < 8 * A := by
    have : m ^ 3 ≤ m := by
      have h1 : m ^ 2 ≤ 1 := by nlinarith
      nlinarith
    linarith
  have hxa : 0 < x ^ 3 + A := by rw [← hy]; positivity
  have start : ∀ x y : ℚ, y ^ 2 = x ^ 3 + A → 0 < x → x ^ 3 ≠ 8 * A →
      ∃ u v : ℚ, v ^ 2 = u ^ 3 + A ∧ 0 < u ∧ u ^ 3 < 8 * A := by
    intro x y hy hx hne
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x / m) (by norm_num : (1 : ℚ) < 4)
    exact descent A hA m hm0 hm3 n x y hy hx hne (by rwa [div_lt_iff₀ hm0] at hn)
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · apply start (x * (x ^ 3 - 8 * A) / (4 * (x ^ 3 + A)))
      ((x ^ 6 + 20 * A * x ^ 3 - 8 * A ^ 2) / (8 * y ^ 3)) (dup A x y hy hy0)
    · apply div_pos
      · have : x ^ 3 < 0 := Odd.pow_neg (by decide) hneg
        nlinarith
      · positivity
    · exact noeq A x hA hxa.ne'
  · exact start x y hy hpos h8
