import OMAReductions.R_oeis_a080262_R1_H1_R1_H2_R1

/-!
Proof of `H3` (Ko Chao 1965, even base), written from scratch following the structure of
Chein's argument (Proc. AMS 56 (1976)).

Let `x ^ 2 = y ^ q + 1` with `y ≥ 2` even and `q ≥ 5` prime; `x = 2k + 1` and
`k (k + 1) = 2 ^ (q - 2) (y / 2) ^ q`, so `x = 2 u ^ q + δ`, `2 ^ (q - 2) v ^ q = u ^ q + δ`
(`δ = ±1`, `u` odd, `u, v` coprime, `v ≠ 0`), and `|v| < |u|` as `2 ^ (q - 2) ≥ 8`.

* `q ∣ x`: otherwise `y + 1` and `Ψ = (y ^ q + 1) / (y + 1)` are coprime (a common divisor divides
  `q y ^ (q - 1)`), so `Ψ = s ^ 2` and `(y + 1) s ^ 2 - y (y ^ m) ^ 2 = 1` (`q = 2m + 1`). Descending
  with the unit `(2y + 1) - 2 √(y (y + 1))` to `(1, ±1)` shows the second coordinate of every
  solution is odd, but `y ^ m` is even.
* `q ∣ x + 3δ`: with `w = 2δv`, `u ^ (2q) + w ^ q = (u ^ q + 2δ) ^ 2`. If `q ∤ u ^ q + 2δ` then
  `u ^ 2 + w` and `(u ^ (2q) + w ^ q) / (u ^ 2 + w)` are coprime, so `u ^ 2 + w` is a square strictly
  between `(|u| - 1) ^ 2` and `(|u| + 1) ^ 2`, forcing `w = 0`.

Hence `q ∣ 3`, contradicting `q ≥ 5`.
-/

namespace OMA.P_oeis_a080262_R1_H1_R1_H2_R1_H3

/-- Coprime factors of a `k`-th power in `ℤ` are `±` `k`-th powers. -/
theorem int_pow_assoc {x y c : ℤ} {k : ℕ} (h : IsCoprime x y) (hxy : x * y = c ^ k) :
    ∃ d, x = d ^ k ∨ x = -d ^ k := by
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' h hxy
  rcases Int.associated_iff.mp hd with h1 | h1
  · exact ⟨d, Or.inl h1.symm⟩
  · exact ⟨d, Or.inr (by rw [h1]; ring)⟩

theorem int_pow_odd {x y c : ℤ} {k : ℕ} (hk : Odd k) (h : IsCoprime x y) (hxy : x * y = c ^ k) :
    ∃ d, x = d ^ k := by
  obtain ⟨d, h1 | h1⟩ := int_pow_assoc h hxy
  · exact ⟨d, h1⟩
  · exact ⟨-d, by rw [h1, hk.neg_pow]⟩

/-- `X - Y` divides `∑ X ^ i Y ^ (n - 1 - i) - n X ^ (n - 1)`. -/
theorem geom_dvd (X Y : ℤ) (n : ℕ) :
    (X - Y) ∣ (∑ i ∈ Finset.range n, X ^ i * Y ^ (n - 1 - i)) - n * X ^ (n - 1) := by
  have hc : ∀ i ∈ Finset.range n, X ^ i * X ^ (n - 1 - i) = X ^ (n - 1) := by
    intro i hi
    rw [← pow_add, show i + (n - 1 - i) = n - 1 by have := Finset.mem_range.mp hi; omega]
  have h2 : ∑ i ∈ Finset.range n, X ^ i * X ^ (n - 1 - i) = n * X ^ (n - 1) := by
    rw [Finset.sum_congr rfl hc]
    simp
  rw [← h2, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← mul_sub]
  apply Dvd.dvd.mul_left
  rw [← neg_sub Y X]
  exact neg_dvd.mpr (sub_dvd_pow_sub_pow Y X _)

/-- If `(X - Y) G = T ^ 2` with `G = (X ^ q - Y ^ q) / (X - Y)`, `X - Y` prime to `X` and
`q ∤ T`, then `X - Y` and `G` are coprime: a common divisor divides `q X ^ (q - 1)`. -/
theorem coprime_of_geom {X Y T : ℤ} {q : ℕ} (hq : q.Prime) (hXY : IsCoprime (X - Y) X)
    (hT : (X - Y) * (∑ i ∈ Finset.range q, X ^ i * Y ^ (q - 1 - i)) = T ^ 2)
    (hqT : ¬ (q : ℤ) ∣ T) :
    IsCoprime (X - Y) (∑ i ∈ Finset.range q, X ^ i * Y ^ (q - 1 - i)) := by
  set G := ∑ i ∈ Finset.range q, X ^ i * Y ^ (q - 1 - i) with hGdef
  rw [Int.isCoprime_iff_gcd_eq_one]
  set g := Int.gcd (X - Y) G with hgdef
  have hg1 : (g : ℤ) ∣ X - Y := by
    exact Int.gcd_dvd_left (X - Y) G
  have hg2 : (g : ℤ) ∣ G := by
    exact Int.gcd_dvd_right (X - Y) G
  have hg3 : (g : ℤ) ∣ q * X ^ (q - 1) := by
    have := dvd_sub hg2 (dvd_trans hg1 (geom_dvd X Y q))
    rw [← hGdef] at this
    simpa using this
  have hgX : IsCoprime (g : ℤ) X := by
    obtain ⟨k, hk⟩ := hg1
    rw [hk] at hXY
    exact hXY.of_mul_left_left
  have hgq : (g : ℤ) ∣ q := (hgX.pow_right (n := q - 1)).dvd_of_dvd_mul_right hg3
  have hgq' : g ∣ q := by exact_mod_cast hgq
  rcases hq.eq_one_or_self_of_dvd g hgq' with h1 | h1
  · exact h1
  · exfalso
    apply hqT
    have hq2 : (q : ℤ) ∣ T ^ 2 := by
      rw [← hT]
      rw [h1] at hg1
      exact dvd_mul_of_dvd_left hg1 _
    exact (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hq2

/-- Every solution of `(y + 1) S ^ 2 - y Z ^ 2 = 1` has `Z` odd: descend with the unit
`(2y + 1) - 2 √(y (y + 1))` down to `(S, Z) = (1, ±1)`; the parity of `Z` never changes. -/
theorem pell_odd (y : ℤ) (hy : 0 < y) : ∀ n : ℕ, ∀ S Z : ℤ, S.natAbs = n → 0 < S →
    (y + 1) * S ^ 2 - y * Z ^ 2 = 1 → Odd Z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S Z hn hS h
    suffices key : ∀ Z' : ℤ, 0 ≤ Z' → (y + 1) * S ^ 2 - y * Z' ^ 2 = 1 → Odd Z' by
      rcases le_or_gt 0 Z with hZ | hZ
      · exact key Z hZ h
      · have := key (-Z) (by linarith) (by rw [neg_sq]; exact h)
        simpa using this
    intro Z hZ h
    rcases eq_or_lt_of_le (show 1 ≤ S by omega) with hS1 | hS1
    · have h0 : y * ((Z - 1) * (Z + 1)) = 0 := by
        rw [← hS1] at h
        linear_combination -h
      rcases mul_eq_zero.mp h0 with h0 | h0
      · omega
      rcases mul_eq_zero.mp h0 with h0 | h0
      · rw [show Z = 1 by linarith]
        exact odd_one
      · omega
    · have h' : (y + 1) * ((2 * y + 1) * S - 2 * y * Z) ^ 2 -
          y * ((2 * y + 1) * Z - 2 * (y + 1) * S) ^ 2 = 1 := by
        linear_combination h
      have hSZ : S < Z := by
        have h2 : S ^ 2 < Z ^ 2 := by nlinarith
        nlinarith
      have hsq : ((2 * y + 1) * S) ^ 2 - (2 * y * Z) ^ 2 = S ^ 2 + 4 * y := by
        linear_combination 4 * y * h
      have h1 : (2 * y * Z) ^ 2 < ((2 * y + 1) * S) ^ 2 := by
        have : 0 < S ^ 2 + 4 * y := by positivity
        linarith
      have h2 : 2 * y * Z < (2 * y + 1) * S :=
        lt_of_pow_lt_pow_left₀ 2 (mul_pos (by linarith) hS).le h1
      have hpos : 0 < (2 * y + 1) * S - 2 * y * Z := by linarith
      have hlt : (2 * y + 1) * S - 2 * y * Z < S := by
        have := mul_lt_mul_of_pos_left hSZ hy
        linarith
      have hZ' := ih _ (hn ▸ Int.natAbs_lt_natAbs_of_nonneg_of_lt hpos.le hlt) _ _ rfl hpos h'
      have hZZ : Z = ((2 * y + 1) * Z - 2 * (y + 1) * S) + 2 * ((y + 1) * S - y * Z) := by ring
      rw [hZZ]
      exact hZ'.add_even (even_two_mul _)

/-- Ko Chao's theorem, even base: `x ^ 2 = y ^ q + 1` has no solution with `y ≥ 2` even and
`q ≥ 5` prime (Chein's proof). -/
theorem ko_chao_int (x y : ℤ) (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hy2 : 2 ≤ y)
    (hye : Even y) (h : x ^ 2 = y ^ q + 1) : False := by
  have hqo : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hqo
  have hqo : Odd q := ⟨m, hm⟩
  obtain ⟨n, hqn⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
  have hn3 : 3 ≤ n := by omega
  have hyq0 : 0 < y ^ q := pow_pos (by omega) q
  obtain ⟨y', hy'⟩ := hye
  -- `x` is odd
  have hxodd : Odd x := by
    rcases Int.even_or_odd x with ⟨r, hr⟩ | hx
    · exfalso
      obtain ⟨t, ht⟩ : (2 : ℤ) ∣ y ^ q := dvd_pow ⟨y', by rw [hy']; ring⟩ (by omega)
      rw [hr] at h
      have : (1 : ℤ) = 2 * (2 * r ^ 2 - t) := by linear_combination -h - ht
      omega
    · exact hx
  obtain ⟨k, hk⟩ := hxodd
  have h2q : (2 : ℤ) ^ q = 4 * 2 ^ n := by rw [hqn, pow_add]; ring
  have hyq : y ^ q = 4 * 2 ^ n * y' ^ q := by
    rw [hy', show y' + y' = 2 * y' by ring, mul_pow, h2q]
  have hkk : k * (k + 1) = 2 ^ n * y' ^ q := by
    have h1 : (4 : ℤ) * (k * (k + 1)) = 4 * (2 ^ n * y' ^ q) := by
      rw [hk, hyq] at h
      linear_combination h
    exact mul_left_cancel₀ (by norm_num) h1
  -- `x ∓ 1 = 2 u ^ q`, `x ± 1 = 2 ^ (q - 1) v ^ q`
  obtain ⟨u, v, δ, hx, hP2, hδ, huv, hu, hv0⟩ : ∃ u v δ : ℤ, x = 2 * u ^ q + δ ∧
      2 ^ n * v ^ q = u ^ q + δ ∧ (δ = 1 ∨ δ = -1) ∧ IsCoprime u v ∧ Odd u ∧ v ≠ 0 := by
    have hcop : IsCoprime k (k + 1) := ⟨-1, 1, by ring⟩
    rcases Int.even_or_odd k with hke | hko
    · have h2 : IsCoprime (k + 1) (2 ^ n) := by
        apply IsCoprime.pow_right
        exact (Int.prime_two.coprime_iff_not_dvd.mpr (by
          rintro ⟨r, hr⟩; obtain ⟨s, hs⟩ := hke; omega)).symm
      obtain ⟨j, hj⟩ : (2 : ℤ) ^ n ∣ k := h2.symm.dvd_of_dvd_mul_right ⟨y' ^ q, hkk⟩
      have hj2 : (k + 1) * j = y' ^ q := by
        have : (2 : ℤ) ^ n * ((k + 1) * j) = 2 ^ n * y' ^ q := by rw [← hkk, hj]; ring
        exact mul_left_cancel₀ (by positivity) this
      have hc2 : IsCoprime (k + 1) j := by
        have : IsCoprime (k + 1) (2 ^ n * j) := by rw [← hj]; exact hcop.symm
        exact this.of_mul_right_right
      obtain ⟨u, hu⟩ := int_pow_odd hqo hc2 hj2
      obtain ⟨v, hv⟩ := int_pow_odd hqo hc2.symm (by rw [← hj2]; ring)
      refine ⟨u, v, -1, ?_, ?_, Or.inr rfl, ?_, ?_, ?_⟩
      · rw [hk, ← hu]; ring
      · rw [← hv, ← hu, hj]; ring
      · have := hc2
        rw [hu, hv] at this
        exact (IsCoprime.pow_iff hq.pos hq.pos).mp this
      · rcases Int.even_or_odd u with hue | huo
        · exfalso
          have hE : Even (u ^ q) := Even.pow_of_ne_zero hue hq.ne_zero
          obtain ⟨r, hr⟩ := hE
          rw [← hu] at hr
          obtain ⟨s, hs⟩ := hke
          omega
        · exact huo
      · rintro rfl
        have hj0 : j = 0 := by rw [hv]; exact zero_pow hq.ne_zero
        rw [hj0, mul_zero] at hj
        rw [hk, hj] at h
        have : y ^ q = 0 := by linarith
        linarith
    · have h2 : IsCoprime k (2 ^ n) := by
        apply IsCoprime.pow_right
        exact (Int.prime_two.coprime_iff_not_dvd.mpr (by
          rintro ⟨r, hr⟩; obtain ⟨s, hs⟩ := hko; omega)).symm
      obtain ⟨j, hj⟩ : (2 : ℤ) ^ n ∣ k + 1 := h2.symm.dvd_of_dvd_mul_left ⟨y' ^ q, hkk⟩
      have hj2 : k * j = y' ^ q := by
        have : (2 : ℤ) ^ n * (k * j) = 2 ^ n * y' ^ q := by rw [← hkk, hj]; ring
        exact mul_left_cancel₀ (by positivity) this
      have hc2 : IsCoprime k j := by
        have := hcop
        rw [hj] at this
        exact this.of_mul_right_right
      obtain ⟨u, hu⟩ := int_pow_odd hqo hc2 hj2
      obtain ⟨v, hv⟩ := int_pow_odd hqo hc2.symm (by rw [← hj2]; ring)
      refine ⟨u, v, 1, ?_, ?_, Or.inl rfl, ?_, ?_, ?_⟩
      · rw [hk, ← hu]
      · rw [← hv, ← hu]; exact hj.symm
      · have := hc2
        rw [hu, hv] at this
        exact (IsCoprime.pow_iff hq.pos hq.pos).mp this
      · rcases Int.even_or_odd u with hue | huo
        · exfalso
          have hE : Even (u ^ q) := Even.pow_of_ne_zero hue hq.ne_zero
          obtain ⟨r, hr⟩ := hE
          rw [← hu] at hr
          obtain ⟨s, hs⟩ := hko
          omega
        · exact huo
      · rintro rfl
        have hj0 : j = 0 := by rw [hv]; exact zero_pow hq.ne_zero
        rw [hj0, mul_zero] at hj
        have hk1 : k = -1 := by linarith
        rw [hk, hk1] at h
        have : y ^ q = 0 := by linarith
        linarith
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact (Int.not_even_iff_odd.mpr hu) ⟨0, by norm_num⟩
  have hδ2 : δ ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hδq : δ ^ q = δ := by
    rcases hδ with rfl | rfl
    · simp
    · exact hqo.neg_one_pow
  have habsδ : |δ| = 1 := by rcases hδ with rfl | rfl <;> simp
  -- `|v| < |u|`
  have hvu : |v| < |u| := by
    by_contra hcon
    replace hcon := not_lt.mp hcon
    have h1 : |(2 : ℤ) ^ n * v ^ q| = |u ^ q + δ| := by rw [hP2]
    rw [abs_mul, abs_pow, abs_pow, abs_two] at h1
    have h2 : |u ^ q + δ| ≤ |u| ^ q + 1 := by
      calc |u ^ q + δ| ≤ |u ^ q| + |δ| := abs_add_le _ _
        _ = |u| ^ q + 1 := by rw [abs_pow, habsδ]
    have h3 : |u| ^ q ≤ |v| ^ q := pow_le_pow_left₀ (abs_nonneg u) hcon q
    have h4 : (8 : ℤ) ≤ 2 ^ n := by
      calc (8 : ℤ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn3
    have h5 : 1 ≤ |u| ^ q := one_le_pow₀ (Int.one_le_abs hu0)
    have h6 : 8 * |u| ^ q ≤ 2 ^ n * |v| ^ q := mul_le_mul h4 h3 (by positivity) (by positivity)
    linarith
  -- Step 1: `q ∣ x`
  have hstep1 : (q : ℤ) ∣ x := by
    by_contra hqx
    have hG := geom_sum₂_mul y (-1 : ℤ) q
    have hG' : (y - -1) * (∑ i ∈ Finset.range q, y ^ i * (-1 : ℤ) ^ (q - 1 - i)) = x ^ 2 := by
      rw [mul_comm, hG, hqo.neg_one_pow, h]; ring
    have hcopY : IsCoprime (y - -1) y := ⟨1, -1, by ring⟩
    have hc := coprime_of_geom hq hcopY hG' hqx
    obtain ⟨s, hs | hs⟩ := int_pow_assoc hc.symm (by rw [← hG']; ring)
    · rw [hs] at hG'
      have hs0 : s ≠ 0 := by
        rintro rfl
        have : x ^ 2 = 0 := by rw [← hG']; ring
        linarith
      have hyq' : y ^ q = y * (y ^ m) ^ 2 := by rw [hm]; ring
      have hpell : (y + 1) * |s| ^ 2 - y * (y ^ m) ^ 2 = 1 := by
        rw [sq_abs]
        linear_combination hG' + h + hyq'
      have hodd := pell_odd y (by omega) _ |s| (y ^ m) rfl (abs_pos.mpr hs0) hpell
      have heven : Even (y ^ m) := Even.pow_of_ne_zero (⟨y', hy'⟩ : Even y) (by omega)
      exact (Int.not_even_iff_odd.mpr hodd) heven
    · rw [hs] at hG'
      have := mul_nonneg (show (0 : ℤ) ≤ y + 1 by omega) (sq_nonneg s)
      nlinarith
  -- Step 2: `q ∣ u ^ q + 2 δ`, i.e. `q ∣ x + 3 δ`
  have hstep2 : (q : ℤ) ∣ u ^ q + 2 * δ := by
    by_contra hqT
    set w := 2 * δ * v with hw
    have hwq : w ^ q = 4 * δ * u ^ q + 4 := by
      calc w ^ q = 2 ^ q * δ ^ q * v ^ q := by rw [hw, mul_pow, mul_pow]
        _ = 4 * δ * (2 ^ n * v ^ q) := by rw [h2q, hδq]; ring
        _ = 4 * δ * u ^ q + 4 := by rw [hP2]; linear_combination 4 * hδ2
    have hG := geom_sum₂_mul (u ^ 2) (-w) q
    have hG' : (u ^ 2 - -w) * (∑ i ∈ Finset.range q, (u ^ 2) ^ i * (-w) ^ (q - 1 - i)) =
        (u ^ q + 2 * δ) ^ 2 := by
      rw [mul_comm, hG, hqo.neg_pow, hwq]
      linear_combination -4 * hδ2
    have hu2 : IsCoprime u 2 := (Int.prime_two.coprime_iff_not_dvd.mpr (by
      rintro ⟨r, hr⟩; obtain ⟨s, hs⟩ := hu; omega)).symm
    have huδ : IsCoprime u δ := by
      rcases hδ with rfl | rfl
      · exact isCoprime_one_right
      · exact isCoprime_one_right.neg_right
    have huw : IsCoprime u w := by
      rw [hw]
      exact (hu2.mul_right huδ).mul_right huv
    have hcopX : IsCoprime (u ^ 2 - -w) (u ^ 2) := by
      have := (huw.symm.pow_right (n := 2)).add_mul_left_left 1
      rw [show u ^ 2 - -w = w + u ^ 2 * 1 by ring]
      exact this
    have hc := coprime_of_geom hq hcopX hG' hqT
    have hwabs : |w| = 2 * |v| := by
      rw [hw, abs_mul, abs_mul, habsδ]; norm_num
    have hv1 : |v| + 1 ≤ |u| := Int.lt_iff_add_one_le.mp hvu
    have hwb := abs_le.mp (show |w| ≤ 2 * |u| - 2 by rw [hwabs]; linarith)
    have hu1 : 1 ≤ |u| := Int.one_le_abs hu0
    have hua := sq_abs u
    have e1 : (|u| - 1) ^ 2 = u ^ 2 - 2 * |u| + 1 := by rw [← hua]; ring
    have e2 : (|u| + 1) ^ 2 = u ^ 2 + 2 * |u| + 1 := by rw [← hua]; ring
    have hpos : 0 < u ^ 2 - -w := by
      have := sq_nonneg (|u| - 1)
      linarith [hwb.1]
    obtain ⟨s, hs | hs⟩ := int_pow_assoc hc hG'
    · have hsq1 : (|u| - 1) ^ 2 < |s| ^ 2 := by
        rw [sq_abs s, ← hs, e1]; linarith [hwb.1]
      have hsq2 : |s| ^ 2 < (|u| + 1) ^ 2 := by
        rw [sq_abs s, ← hs, e2]; linarith [hwb.2]
      have h1 : |u| - 1 < |s| := lt_of_pow_lt_pow_left₀ 2 (abs_nonneg s) hsq1
      have h2 : |s| < |u| + 1 := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq2
      have h3 : |s| = |u| := by
        have := Int.lt_iff_add_one_le.mp h1
        have := Int.lt_iff_add_one_le.mp h2
        linarith
      have hw0 : w = 0 := by
        have h4 : s ^ 2 = u ^ 2 := by rw [← sq_abs s, h3, sq_abs]
        linarith
      apply hv0
      rw [hw] at hw0
      rcases mul_eq_zero.mp hw0 with h5 | h5
      · rcases mul_eq_zero.mp h5 with h6 | h6
        · norm_num at h6
        · rcases hδ with rfl | rfl <;> norm_num at h6
      · exact h5
    · have := sq_nonneg s
      linarith
  -- conclusion: `q ∣ 3`
  have h3 : (q : ℤ) ∣ 3 * δ := by
    have := dvd_sub (dvd_mul_of_dvd_right hstep2 2) hstep1
    have e : 2 * (u ^ q + 2 * δ) - x = 3 * δ := by rw [hx]; ring
    rwa [e] at this
  have h3' : (q : ℤ) ∣ 3 := by
    rcases hδ with rfl | rfl
    · simpa using h3
    · rw [show (3 : ℤ) * -1 = -3 by ring, dvd_neg] at h3
      exact h3
  have := Int.le_of_dvd (by norm_num) h3'
  omega

/-- `a ^ p + 1 = c ^ 2` has no solution with `a ≥ 2` even and `p ≥ 5` prime. -/
theorem H3_holds : OMA.R_oeis_a080262_R1_H1_R1_H2_R1.H3 := by
  intro a c p hp hp5 ha he _ hac
  exact ko_chao_int c a p hp hp5 (by exact_mod_cast ha) ((Int.even_coe_nat a).mpr he)
    (by exact_mod_cast hac.symm)

end OMA.P_oeis_a080262_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_oeis_a080262_R1_H1_R1_H2_R1.H3 :=
  OMA.P_oeis_a080262_R1_H1_R1_H2_R1_H3.H3_holds
