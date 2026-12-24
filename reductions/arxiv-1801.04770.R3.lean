import OMAStatements.S_arxiv_1801_04770

/-!
# A determinant gap and a continued fraction test for Şiar and Keskin's Conjecture 32

Write A = a^n and B = b^n. Removing the full gcd of A-2 and B-2 leaves
coprime squares u² and v². If AB is square, write A = g r² and B = g s²
using the full gcd g. The determinant r v - s u gives an excluded interval
for s and forces b > a³ whenever a divides b.

For a nonsquare product AB, either A-2 has a large square divisor or
v/u is a convergent of √(B/A). The latter test uses only the unshifted
powers to generate candidate numerators and denominators.
-/

namespace OMA.R_arxiv_1801_04770_R3

/-- A reduced square ratio leads to two positive integers q and t.
The equations do not involve the square root of the original product. -/
def H1 : Prop :=
  ∀ a b n g r s d u q t : ℕ, 2 < a → a < b → 6 < n →
    (∀ m : ℕ, m ∣ n → 6 < m → m = n) →
    g = (a.gcd b) ^ n → r.Coprime s → r < s →
    a ^ n = g * r ^ 2 → b ^ n = g * s ^ 2 →
    0 < d → 0 < u → 0 < q → 0 < t → a ^ n = d * u ^ 2 + 2 →
    (a ∣ b → a ^ 3 < b) → d * (a ^ n - 2) < s ^ 2 →
    (s < 2 * r ^ 2 ∨ a ^ n - 2 < s) → r ∣ s * u + q →
    s = d * q * u + t → 2 * s * t ≠ 2 * r ^ 2 + d * q ^ 2

/-- An unusually large square divisor of the smaller shifted power. -/
def H2 : Prop :=
  ∀ a b n d u v : ℕ, 2 < a → a < b → 6 < n →
    (∀ m : ℕ, m ∣ n → 6 < m → m = n) → Odd n → ¬ IsSquare (a * b) →
    0 < d → 0 < u → u < v → u.Coprime v →
    a ^ n - 2 = d * u ^ 2 → (a ^ n - 2) ^ 3 < 4 * (b ^ n - 2) * u ^ 4 →
    b ^ n - 2 ≠ d * v ^ 2

/-- The remaining candidates occur among the convergents of the unshifted ratio. -/
def H3 : Prop :=
  ∀ a b n k : ℕ, 2 < a → a < b → 6 < n →
    (∀ m : ℕ, m ∣ n → 6 < m → m = n) → Odd n → ¬ IsSquare (a * b) →
    let c := (Real.sqrt (((b ^ n : ℕ) : ℝ) / (a ^ n : ℕ))).convergent k
    c.den ^ 2 ∣ a ^ n - 2 → 2 * c.num.natAbs * c.den ≤ a ^ n - 2 →
    (a ^ n - 2) * c.num.natAbs ^ 2 ≠ (b ^ n - 2) * c.den ^ 2

lemma split_product {A B x : ℕ} (hA : 0 < A) (h : A * B = x ^ 2) :
    ∃ r s : ℕ, r.Coprime s ∧ A = A.gcd B * r ^ 2 ∧ B = A.gcd B * s ^ 2 := by
  let g := A.gcd B
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B hA
  have ha : g * (A / g) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
  have hb : g * (B / g) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
  have he : g ^ 2 * (A / g * (B / g)) = x ^ 2 := by
    calc
      _ = g * (A / g) * (g * (B / g)) := by ring
      _ = _ := by rw [ha, hb, h]
  obtain ⟨y, hy⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show g ^ 2 ∣ x ^ 2 from ⟨_, he.symm⟩)
  rw [hy, mul_pow] at he
  have hxy := Nat.mul_left_cancel (pow_pos hg 2) he
  have hc : (A / g).Coprime (B / g) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨r, hr⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) hxy
  rw [mul_comm] at hxy
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm.gcd_eq_one) hxy
  rw [hr, hs] at hc
  refine ⟨r, s, ?_, ha.symm.trans (congrArg (g * ·) hr), hb.symm.trans (congrArg (g * ·) hs)⟩
  simpa only [Nat.coprime_pow_left_iff (by decide : 0 < 2),
    Nat.coprime_pow_right_iff (by decide : 0 < 2)] using hc

lemma shifted {A B x : ℕ} (ha : 2 < A) (hab : A < B)
    (h : ((A : ℤ) - 2) * ((B : ℤ) - 2) = (x : ℤ) ^ 2) :
    ∃ d u v : ℕ, 0 < d ∧ 0 < u ∧ u < v ∧ u.Coprime v ∧
      A = d * u ^ 2 + 2 ∧ B = d * v ^ 2 + 2 := by
  have he : (A - 2) * (B - 2) = x ^ 2 := by
    zify [ha.le, (ha.trans hab).le]
    exact h
  obtain ⟨u, v, hc, hu, hv⟩ := split_product (by omega : 0 < A - 2) he
  let d := (A - 2).gcd (B - 2)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega : 0 < A - 2)
  have h₁ : A = d * u ^ 2 + 2 := by change A - 2 = d * _ at hu; omega
  have h₂ : B = d * v ^ 2 + 2 := by change B - 2 = d * _ at hv; omega
  have hp : 0 < u := Nat.pos_of_ne_zero (by intro hz; simp [hz] at h₁; omega)
  have hlt : u < v := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (Nat.lt_of_mul_lt_mul_left (show d * u ^ 2 < d * v ^ 2 by omega))
  exact ⟨d, u, v, hd, hp, hlt, hc, h₁, h₂⟩

/-- Write the reduced square roots as s/r before the shift and v/u afterwards.
The positive determinant q yields a second positive integer t. -/
lemma determinant {g r s d u v : ℕ} (hrs : r < s)
    (hd : 0 < d) (ha : g * r ^ 2 = d * u ^ 2 + 2)
    (hb : g * s ^ 2 = d * v ^ 2 + 2) :
    ∃ q t : ℕ, 0 < q ∧ 0 < t ∧ s = d * q * u + t ∧
      2 * s * t = 2 * r ^ 2 + d * q ^ 2 ∧ r * v = s * u + q := by
  have hdiff : d * (r * v) ^ 2 + 2 * r ^ 2 = d * (s * u) ^ 2 + 2 * s ^ 2 := by
    calc
      _ = (d * v ^ 2 + 2) * r ^ 2 := by ring
      _ = (d * u ^ 2 + 2) * s ^ 2 := by rw [← ha, ← hb]; ring
      _ = _ := by ring
  have hsq := Nat.pow_lt_pow_left hrs (by decide : 2 ≠ 0)
  have hpos : s * u < r * v := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (Nat.lt_of_mul_lt_mul_left (show d * (s * u) ^ 2 < d * (r * v) ^ 2 by omega))
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hpos.le
  have hq0 : 0 < q := by omega
  rw [hq] at hdiff
  have he : 2 * s * (d * q * u) + (2 * r ^ 2 + d * q ^ 2) = 2 * s * s := by
    nlinarith only [hdiff]
  have hlt : d * q * u < s := Nat.lt_of_mul_lt_mul_left
    (show 2 * s * (d * q * u) < 2 * s * s by
      have : 0 < d * q ^ 2 := by positivity
      omega)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hlt.le
  refine ⟨q, t, hq0, by omega, ht, ?_, hq⟩
  rw [ht] at he ⊢
  nlinarith only [he]

/-- Joint gap in the two gcds, plus an excluded interval for s. -/
lemma gap {r s d q t u : ℕ} (hq : 0 < q) (ht : 0 < t)
    (hs : s = d * q * u + t) (he : 2 * s * t = 2 * r ^ 2 + d * q ^ 2) :
    d * (d * u ^ 2) < s ^ 2 ∧ (s < 2 * r ^ 2 ∨ d * u ^ 2 < s) := by
  have hlt : d * q * u < s := by omega
  have hsq := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
  have hbound : d * q ^ 2 * (d * u ^ 2) < s ^ 2 := by
    convert hsq using 1
    ring
  constructor
  · have hc : d ≤ d * q ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hbound
  · by_cases h : s < 2 * r ^ 2
    · exact Or.inl h
    have hc : s ≤ d * q ^ 2 := by
      have : 2 * s ≤ 2 * s * t := Nat.le_mul_of_pos_right _ ht
      omega
    right
    apply Nat.lt_of_mul_lt_mul_left (a := s)
    rw [← sq]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hbound

/-- When A divides B the reduced denominator is one. In that case the
determinant identity rules out the entire range B ≤ A³ for A ≥ 8. -/
lemma cubic_bound {s d q t u : ℕ} (hq : 0 < q) (ht : 0 < t)
    (hs : s = d * q * u + t) (he : 2 * s * t = 2 * 1 ^ 2 + d * q ^ 2)
    (hl : 6 ≤ d * u ^ 2) (hs1 : 1 < s) : d * u ^ 2 + 2 < s := by
  obtain ⟨_, h | h⟩ := gap hq ht hs he
  · norm_num at h
    omega
  have hlt : d * q * u < s := by omega
  have hb : d * q ^ 2 * (d * u ^ 2) < s ^ 2 := by
    convert Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0) using 1
    ring
  have hc : 2 * s ≤ 2 + d * q ^ 2 := by
    have := Nat.le_mul_of_pos_right (2 * s) ht
    norm_num at he
    omega
  by_contra! hsmall
  have hm := Nat.mul_le_mul_right (d * u ^ 2) hc
  have hn := Nat.mul_le_mul_left s hsmall
  have hp := Nat.mul_le_mul_left (d * u ^ 2) (show 7 ≤ s by omega)
  nlinarith only [hm, hn, hp, hb, hsmall, hl]

lemma divisible_bases {A B x : ℕ} (ha : 8 ≤ A) (hab : A < B) (hdvd : A ∣ B)
    (hsq : IsSquare (A * B))
    (h : ((A : ℤ) - 2) * ((B : ℤ) - 2) = (x : ℤ) ^ 2) : A ^ 3 < B := by
  obtain ⟨d, u, v, hd, _, _, _, ha', hb'⟩ := shifted (by omega : 2 < A) hab h
  obtain ⟨y, hy⟩ := hsq
  rw [← sq] at hy
  obtain ⟨r, s, _, hr, hs⟩ := split_product (by omega : 0 < A) hy
  rw [Nat.gcd_eq_left hdvd] at hr hs
  have hr1 : r ^ 2 = 1 := Nat.mul_left_cancel (by omega : 0 < A) (by rw [mul_one]; exact hr.symm)
  have hr' : r = 1 := by nlinarith
  subst r
  have hrs : 1 < s := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (Nat.lt_of_mul_lt_mul_left (show A * 1 ^ 2 < A * s ^ 2 by omega))
  obtain ⟨q, t, hq, ht, h₁, h₂, _⟩ := determinant hrs hd (hr.symm.trans ha') (hs.symm.trans hb')
  have has : A < s := by rw [ha']; exact cubic_bound hq ht h₁ h₂ (by omega) hrs
  calc
    A ^ 3 = A * A ^ 2 := by ring
    _ < A * s ^ 2 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left has (by decide)) (by omega)
    _ = B := hs.symm

/-- The distance to the reduced ratio lies inside Legendre's bound when d*u ≥ 2*v. -/
lemma distance {A B d u v z : ℝ} (hd : 0 < d) (hu : 1 ≤ u) (hv : u < v)
    (ha : A = d * u ^ 2 + 2) (hb : B = d * v ^ 2 + 2)
    (hz : 0 ≤ z) (he : z ^ 2 = B / A) (hl : 2 * v ≤ d * u) :
    |z - v / u| < 1 / (2 * u ^ 2) := by
  have hp : 0 < u := by linarith
  have hvp : 0 < v := hp.trans hv
  have hap : 0 < A := by rw [ha]; positivity
  have hz2 : A * z ^ 2 = B := by rw [he, mul_div_cancel₀ _ hap.ne']
  have hdiff : A * (v ^ 2 - (z * u) ^ 2) = 2 * (v ^ 2 - u ^ 2) := by
    calc
      _ = A * v ^ 2 - (A * z ^ 2) * u ^ 2 := by ring
      _ = _ := by rw [hz2, ha, hb]; ring
  have hpos : z * u < v := by
    have hs : u ^ 2 < v ^ 2 := by gcongr
    have : 0 < v ^ 2 - (z * u) ^ 2 :=
      pos_of_mul_pos_right (by rw [hdiff]; linarith) hap.le
    nlinarith [mul_nonneg hz hp.le]
  have hlow : 2 * u * v - 1 < 2 * u * (z * u) := by
    have h₁ : 0 < 4 * u * v - 1 := by nlinarith
    have h₂ := mul_le_mul_of_nonneg_right hl (show 0 ≤ u * (4 * u * v - 1) by positivity)
    have h₃ : 0 < A * ((2 * u * (z * u)) ^ 2 - (2 * u * v - 1) ^ 2) := by
      calc
        _ = A * (4 * u * v - 1) - 4 * u ^ 2 * (A * (v ^ 2 - (z * u) ^ 2)) := by ring
        _ > 0 := by
          rw [hdiff, ha]
          nlinarith only [h₂, one_le_mul_of_one_le_of_one_le hu (hu.trans hv.le),
            pow_nonneg hp.le 4]
    have h₄ := pos_of_mul_pos_right h₃ hap.le
    nlinarith only [h₄, show 0 ≤ 2 * u * (z * u) by positivity]
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ((lt_div_iff₀ hp).mpr hpos))]
  field_simp
  linarith

lemma convergent {A B d u v : ℕ} (hd : 0 < d) (hu : 0 < u) (hv : u < v)
    (hc : u.Coprime v) (ha : A = d * u ^ 2 + 2) (hb : B = d * v ^ 2 + 2)
    (hl : 2 * v ≤ d * u) :
    ∃ k : ℕ, (v : ℚ) / u = (Real.sqrt ((B : ℝ) / A)).convergent k := by
  have hden : ((v : ℚ) / u).den = u := by
    have he := Rat.den_div_eq_of_coprime (a := (v : ℤ)) (b := (u : ℤ))
      (by exact_mod_cast hu) (by simpa using hc.symm)
    simpa using he
  apply Real.exists_rat_eq_convergent
  rw [hden, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  exact distance (d := (d : ℝ)) (B := (B : ℝ)) (A := (A : ℝ))
    (by exact_mod_cast hd) (by exact_mod_cast Nat.succ_le_of_lt hu) (by exact_mod_cast hv)
    (by exact_mod_cast ha) (by exact_mod_cast hb) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (by positivity)) (by exact_mod_cast hl)

lemma minimal_exponent {n : ℕ} (hn : 6 < n) :
    ∃ e k : ℕ, n = k * e ∧ 6 < e ∧ (∀ m : ℕ, m ∣ e → 6 < m → m = e) := by
  classical
  have he : ∃ m : ℕ, m ∣ n ∧ 6 < m := ⟨n, dvd_refl _, hn⟩
  have h := Nat.find_spec he
  obtain ⟨k, hk⟩ := h.1
  refine ⟨Nat.find he, k, hk.trans (mul_comm _ _), h.2, ?_⟩
  intro m hm hl
  exact le_antisymm (Nat.le_of_dvd (by omega) hm)
    (Nat.find_min' he ⟨hm.trans h.1, hl⟩)

lemma nonsquare {a b n : ℕ} (hs : ¬ IsSquare (a ^ n * b ^ n)) :
    Odd n ∧ ¬ IsSquare (a * b) := by
  rw [← mul_pow] at hs
  constructor
  · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
    · exact (hs ⟨(a*b)^k, by rw [hk, pow_add]⟩).elim
    · exact ho
  · rintro ⟨z, hz⟩
    exact hs ⟨z^n, by rw [hz, mul_pow]⟩

lemma large_divisor {A B d u v : ℕ} (hu : 0 < u) (ha : A = d * u ^ 2 + 2)
    (hb : B = d * v ^ 2 + 2) (hd : 0 < d) (h : d * u < 2 * v) :
    (A - 2) ^ 3 < 4 * (B - 2) * u ^ 4 := by
  rw [ha, hb, Nat.add_sub_cancel, Nat.add_sub_cancel]
  calc
    _ = (d * u ^ 4) * (d * u) ^ 2 := by ring
    _ < (d * u ^ 4) * (2 * v) ^ 2 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide)) (by positivity)
    _ = _ := by ring

lemma irrational_case (h₂ : H2) (h₃ : H3) {a b n d u v : ℕ}
    (ha : 2 < a) (hab : a < b) (hn : 6 < n)
    (hmin : ∀ m : ℕ, m ∣ n → 6 < m → m = n)
    (hs : ¬ IsSquare (a ^ n * b ^ n))
    (hd : 0 < d) (hu : 0 < u) (hv : u < v) (hc : u.Coprime v)
    (hA : a ^ n = d * u ^ 2 + 2) (hB : b ^ n = d * v ^ 2 + 2) : False := by
  obtain ⟨ho, hns⟩ := nonsquare hs
  have ha' : a ^ n - 2 = d * u ^ 2 := by omega
  have hb' : b ^ n - 2 = d * v ^ 2 := by omega
  rcases lt_or_ge (d * u) (2 * v) with hl | hl
  · exact h₂ a b n d u v ha hab hn hmin ho hns hd hu hv hc ha'
      (large_divisor hu hA hB hd hl) hb'
  obtain ⟨k, hk⟩ := convergent hd hu hv hc hA hB hl
  have hnum : ((v : ℚ) / u).num.natAbs = v := by
    have he := Rat.num_div_eq_of_coprime (a := (v : ℤ)) (b := (u : ℤ))
      (by exact_mod_cast hu) (by simpa using hc.symm)
    simpa using congrArg Int.natAbs he
  have hden : ((v : ℚ) / u).den = u := by
    have he := Rat.den_div_eq_of_coprime (a := (v : ℤ)) (b := (u : ℤ))
      (by exact_mod_cast hu) (by simpa using hc.symm)
    simpa using he
  have htest := h₃ a b n k ha hab hn hmin ho hns
  dsimp only at htest
  rw [← hk, hnum, hden, ha', hb'] at htest
  refine htest (Nat.dvd_mul_left _ _) ?_ (by ring)
  simpa only [sq, mul_assoc] using Nat.mul_le_mul_right u hl

lemma cubic_gap {a b n x : ℕ} (ha : 2 < a) (hab : a < b) (hn : 6 < n)
    (hs : IsSquare (a ^ n * b ^ n))
    (h : ((a : ℤ) ^ n - 2) * ((b : ℤ) ^ n - 2) = (x : ℤ) ^ 2)
    (hdvd : a ∣ b) : a ^ 3 < b := by
  have hn0 : n ≠ 0 := by omega
  have hA : 8 ≤ a ^ n := by
    calc
      8 ≤ 2 ^ 3 := by decide
      _ ≤ a ^ n := by gcongr <;> omega
  have h' : (((a ^ n : ℕ) : ℤ) - 2) * (((b ^ n : ℕ) : ℤ) - 2) = (x : ℤ) ^ 2 := by
    simpa only [Nat.cast_pow] using h
  have hgap := divisible_bases hA (Nat.pow_lt_pow_left hab hn0)
    (pow_dvd_pow_of_dvd hdvd n) hs h'
  rw [← pow_mul, mul_comm n 3, pow_mul] at hgap
  exact (Nat.pow_lt_pow_iff_left hn0).mp hgap

lemma minimal_case (h₁ : H1) (h₂ : H2) (h₃ : H3) {a b n x : ℕ}
    (ha : 2 < a) (hab : a < b) (hn : 6 < n)
    (hmin : ∀ m : ℕ, m ∣ n → 6 < m → m = n)
    (h : ((a : ℤ) ^ n - 2) * ((b : ℤ) ^ n - 2) = (x : ℤ) ^ 2) : False := by
  have hn0 : n ≠ 0 := by omega
  have hA := ha.trans_le (Nat.le_self_pow hn0 a)
  have hAB := Nat.pow_lt_pow_left hab hn0
  have h' : (((a ^ n : ℕ) : ℤ) - 2) * (((b ^ n : ℕ) : ℤ) - 2) = (x : ℤ) ^ 2 := by
    simpa only [Nat.cast_pow] using h
  obtain ⟨d, u, v, hd, hu, hv, hc, ha', hb'⟩ := shifted hA hAB h'
  by_cases hs : IsSquare (a ^ n * b ^ n)
  · have hcub := cubic_gap ha hab hn hs h
    obtain ⟨y, hy⟩ := hs
    rw [← sq] at hy
    obtain ⟨r, s, hcop, hr, hs⟩ := split_product (by omega : 0 < a ^ n) hy
    rw [Nat.pow_gcd_pow] at hr hs
    let g := (a.gcd b) ^ n
    have hrs : r < s := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (Nat.lt_of_mul_lt_mul_left (show g * r ^ 2 < g * s ^ 2 by
        exact hr.symm.trans_lt (hAB.trans_eq hs)))
    obtain ⟨q, t, hq, ht, h₁', h₂', h₃'⟩ :=
      determinant hrs hd (hr.symm.trans ha') (hs.symm.trans hb')
    have hg := gap hq ht h₁' h₂'
    rw [← (show a ^ n - 2 = d * u ^ 2 by omega)] at hg
    exact h₁ a b n g r s d u q t ha hab hn hmin rfl hcop hrs hr hs hd hu hq ht ha'
      hcub hg.1 hg.2 ⟨v, h₃'.symm⟩ h₁' h₂'
  · exact irrational_case h₂ h₃ ha hab hn hmin hs hd hu hv hc ha' hb'

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1801_04770.main := by
  intro h₁ h₂ h₃ a b n x ha hab h
  by_contra! hn
  obtain ⟨e, k, hk, he, hmin⟩ := minimal_exponent hn
  have hk0 : k ≠ 0 := by intro hz; rw [hz, zero_mul] at hk; omega
  apply minimal_case h₁ h₂ h₃ (x := x) (ha.trans_le (Nat.le_self_pow hk0 a))
    (Nat.pow_lt_pow_left hab hk0) he hmin
  simpa only [Nat.cast_pow, ← pow_mul, ← hk] using h

end OMA.R_arxiv_1801_04770_R3
