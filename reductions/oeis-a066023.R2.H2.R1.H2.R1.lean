import OMAReductions.R_oeis_a066023_R2_H2_R1

/-!
# Two-cyclotomic-slope obstruction for OEIS A066023

For `50 < n < m < n ^ 2`, no product of two distinct seventh-root
slopes is divisible by the fourteenth cyclotomic factor of `n ^ 7 + 1`.

The proof uses explicit polynomial certificates, bounds between consecutive
multiples, and integer bracketing of increasing quadratic polynomials.
The residual hypothesis retains the parent's prime-power condition and
adds the resulting pair barrier.
-/

namespace OMA.R_oeis_a066023_R2_H2_R1_H2_R1

private def phi14Z (n : ℤ) : ℤ :=
  n ^ 6 - n ^ 5 + n ^ 4 - n ^ 3 + n ^ 2 - n + 1

private def slope (n m : ℤ) (i : Fin 7) : ℤ :=
  m + (-n) ^ i.val

private def pairProduct (n m : ℤ) (i j : Fin 7) : ℤ :=
  slope n m i * slope n m j

private def PairBarrier (n m : ℕ) : Prop :=
  ∀ i j : Fin 7, i < j →
    (phi14Z (n : ℤ) ∣ pairProduct (n : ℤ) (m : ℤ) i j) →
      n ^ 2 ≤ m

section Certificates

/-! ## Divisibility and quadratic comparison lemmas -/

private theorem transfer {n m F : ℤ} {i j : Fin 7} (A Q : ℤ)
    (hid : A * pairProduct n m i j = F + phi14Z n * Q)
    (hF : ¬ phi14Z n ∣ F) :
    ¬ phi14Z n ∣ pairProduct n m i j := by
  intro h
  apply hF
  rcases h with ⟨k, hk⟩
  refine ⟨A * k - Q, ?_⟩
  linear_combination A * hk - hid

private theorem noGap {p z k : ℤ}
    (hlo : k * p < z) (hhi : z < (k + 1) * p) :
    ¬ p ∣ z := by
  have hp : 0 < p := by
    have h := hlo.trans hhi
    rw [add_mul, one_mul] at h
    omega
  rintro ⟨w, hw⟩
  rw [hw, mul_comm p w] at hlo hhi
  rcases le_or_gt w k with h | h
  · exact hlo.not_ge (mul_le_mul_of_nonneg_right h hp.le)
  · exact hhi.not_ge
      (mul_le_mul_of_nonneg_right (show k + 1 ≤ w by omega) hp.le)

private theorem noSmall {p z : ℤ} (hlo : 0 < z) (hhi : z < p) :
    ¬ p ∣ z := by
  apply noGap (k := 0)
  · simpa using hlo
  · simpa using hhi

private def quad (a b c t : ℤ) : ℤ :=
  a * t ^ 2 + b * t + c

private theorem quadMono {a b c l x y : ℤ}
    (ha : 0 < a) (hb : 0 < a * (l + l) + b)
    (hx : l ≤ x) (hxy : x ≤ y) :
    quad a b c x ≤ quad a b c y := by
  have hd : 0 < a * (x + y) + b := by
    apply lt_of_lt_of_le hb
    exact add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hx (hx.trans hxy)) ha.le)
      le_rfl
  apply sub_nonneg.mp
  rw [show quad a b c y - quad a b c x =
      (y - x) * (a * (x + y) + b) by unfold quad; ring]
  exact mul_nonneg (sub_nonneg.mpr hxy) hd.le

private theorem quadSmall {p a b c t : ℤ} (l u : ℤ)
    (hl : l ≤ t) (hu : t ≤ u)
    (ha : 0 < a) (hb : 0 < a * (l + l) + b)
    (hlo : 0 < quad a b c l)
    (hhi : 0 < p - quad a b c u) :
    ¬ p ∣ quad a b c t := by
  apply noSmall
  · exact lt_of_lt_of_le hlo (quadMono ha hb le_rfl hl)
  · exact lt_of_le_of_lt (quadMono ha hb hl hu) (sub_pos.mp hhi)

private theorem quadBracket {p a b c t : ℤ} (l u r k : ℤ)
    (hl : l ≤ t) (hu : t ≤ u)
    (ha : 0 < a) (hb : 0 < a * (l + l) + b)
    (hr : 0 < r - l)
    (hlo : 0 < quad a b c l - k * p)
    (hleft : 0 < (k + 1) * p - quad a b c r)
    (hright : 0 < quad a b c (r + 1) - (k + 1) * p)
    (hhi : 0 < (k + 1 + 1) * p - quad a b c u) :
    ¬ p ∣ quad a b c t := by
  rcases le_or_gt t r with h | h
  · apply noGap (k := k)
    · exact lt_of_lt_of_le (sub_pos.mp hlo) (quadMono ha hb le_rfl hl)
    · exact lt_of_le_of_lt (quadMono ha hb hl h) (sub_pos.mp hleft)
  · apply noGap (k := k + 1)
    · have hrl : l ≤ r + 1 := by omega
      have hrt : r + 1 ≤ t := by omega
      exact lt_of_lt_of_le (sub_pos.mp hright) (quadMono ha hb hrl hrt)
    · exact lt_of_le_of_lt (quadMono ha hb hl hu) (sub_pos.mp hhi)

private theorem doubleArgument {p a b c t : ℤ}
    (h : ¬ 4 * p ∣ quad a (2 * b) (4 * c) (2 * t)) :
    ¬ p ∣ quad a b c t := by
  intro hd
  apply h
  rw [show quad a (2 * b) (4 * c) (2 * t) =
      4 * quad a b c t by unfold quad; ring]
  exact mul_dvd_mul_left 4 hd

/-! ## Small slopes and elementary product bounds -/

private theorem cubeBound {n : ℤ} (hn : 50 < n) :
    0 < n ^ 3 - 2 * n ^ 2 := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n = x + 51 :=
    ⟨n - 51, by omega, by omega⟩
  ring_nf
  positivity

private theorem smallProduct {n a b : ℤ} (hn : 50 < n)
    (ha : 0 < a ∧ a < 2 * n ^ 2)
    (hb : 0 < b ∧ b < n ^ 3) :
    ¬ phi14Z n ∣ a * b := by
  have hbig : 0 < phi14Z n - 2 * n ^ 2 * n ^ 3 := by
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n = x + 51 :=
      ⟨n - 51, by omega, by omega⟩
    unfold phi14Z
    ring_nf
    positivity
  apply noSmall (mul_pos ha.1 hb.1)
  calc
    a * b < 2 * n ^ 2 * b := mul_lt_mul_of_pos_right ha.2 hb.1
    _ < 2 * n ^ 2 * n ^ 3 :=
      mul_lt_mul_of_pos_left hb.2 (ha.1.trans ha.2)
    _ < phi14Z n := sub_pos.mp hbig

private theorem firstSlope {n m : ℤ} (hn : 50 < n)
    (hnm : n < m) (hm : m < n ^ 2)
    (i : Fin 7) (hi : i.val ≤ 2) :
    0 < slope n m i ∧ slope n m i < 2 * n ^ 2 := by
  have hc : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases hc with h | h | h <;>
    rw [slope, h] <;> constructor <;> ring_nf <;> omega

private theorem earlyPair {n m : ℤ} (hn : 50 < n)
    (hnm : n < m) (hm : m < n ^ 2)
    {i j : Fin 7} (hi : i.val ≤ 2) (hj : j.val ≤ 3) :
    ¬ phi14Z n ∣ pairProduct n m i j := by
  have ha := firstSlope hn hnm hm i hi
  have hc := cubeBound hn
  by_cases he : j.val = 3
  · have h3 : slope n m j = -(n ^ 3 - m) := by
      rw [slope, he]
      ring
    rw [pairProduct, h3, mul_neg, dvd_neg]
    exact smallProduct hn ha ⟨by omega, by omega⟩
  · have hb := firstSlope hn hnm hm j (by omega)
    unfold pairProduct
    exact smallProduct hn ha ⟨hb.1, by omega⟩

private theorem sixBounds {n m : ℤ} (hn : 50 < n)
    (hnm : n < m) (hm : m < n ^ 2) :
    0 < n * m - 1 ∧ n * m - 1 < n ^ 3 := by
  have hn0 : 0 < n := by omega
  have hlow : n < n * m := by
    calc
      n = n * 1 := by ring
      _ < n * m := mul_lt_mul_of_pos_left (by omega) hn0
  have hupp : n * m < n ^ 3 := by
    calc
      n * m < n * n ^ 2 := mul_lt_mul_of_pos_left hm hn0
      _ = n ^ 3 := by ring
  constructor <;> omega

private theorem reduceSix {n m : ℤ} (i : Fin 7)
    (hf : ¬ phi14Z n ∣ slope n m i * (n * m - 1)) :
    ¬ phi14Z n ∣ pairProduct n m i 6 := by
  refine transfer (F := slope n m i * (n * m - 1))
    n ((n + 1) * slope n m i) ?_ hf
  change n * (slope n m i * (m + (-n) ^ 6)) = _
  unfold phi14Z
  ring

private theorem earlySix {n m : ℤ} (hn : 50 < n)
    (hnm : n < m) (hm : m < n ^ 2)
    {i : Fin 7} (hi : i.val ≤ 2) :
    ¬ phi14Z n ∣ pairProduct n m i 6 := by
  apply reduceSix
  exact smallProduct hn (firstSlope hn hnm hm i hi) (sixBounds hn hnm hm)

/-! ## Certificates for the four pairs ending in class 4 -/

private theorem pair04 {n m : ℤ} (hn : 50 < n)
    (hnm : n < m) (hm : m < n ^ 2) :
    ¬ phi14Z n ∣ pairProduct n m 0 4 := by
  refine transfer (F := quad 1 (n ^ 4 + 1) (n ^ 4) m) 1 0 ?_ ?_
  · change (1 : ℤ) * ((m + (-n) ^ 0) * (m + (-n) ^ 4)) = _
    unfold quad phi14Z
    ring
  refine quadBracket (n + 1) (n ^ 2 - 1) (n ^ 2 - n - 1) 0
    (by omega) (by omega) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n = x + 51 :=
      ⟨n - 51, by omega, by omega⟩
    try unfold quad
    try unfold phi14Z
    ring_nf
    positivity

private theorem pair14 {n m : ℤ} (hn : 50 < n)
    (hnm : n < m) (hm : m < n ^ 2) :
    ¬ phi14Z n ∣ pairProduct n m 1 4 := by
  refine transfer (F := quad 1 (n ^ 4 - n) (-(n ^ 5)) m) 1 0 ?_ ?_
  · change (1 : ℤ) * ((m + (-n) ^ 1) * (m + (-n) ^ 4)) = _
    unfold quad phi14Z
    ring
  refine quadSmall (n + 1) (n ^ 2 - 1)
    (by omega) (by omega) (by norm_num) ?_ ?_ ?_
  all_goals
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n = x + 51 :=
      ⟨n - 51, by omega, by omega⟩
    try unfold quad
    try unfold phi14Z
    ring_nf
    positivity

private theorem pair24 {n m : ℤ} (hn : 50 < n)
    (hnm : n < m) (hm : m < n ^ 2) :
    ¬ phi14Z n ∣ pairProduct n m 2 4 := by
  refine transfer (F := quad 1 (n ^ 4 + n ^ 2) (n ^ 6) m) 1 0 ?_ ?_
  · change (1 : ℤ) * ((m + (-n) ^ 2) * (m + (-n) ^ 4)) = _
    unfold quad phi14Z
    ring
  refine quadBracket (n + 1) (n ^ 2 - 1) (n ^ 2 - 2 * n) 1
    (by omega) (by omega) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n = x + 51 :=
      ⟨n - 51, by omega, by omega⟩
    try unfold quad
    try unfold phi14Z
    ring_nf
    positivity

private theorem pair34 {n m : ℤ} (hn : 50 < n)
    (hnm : n < m) (hm : m < n ^ 2) :
    ¬ phi14Z n ∣ pairProduct n m 3 4 := by
  refine transfer (F := quad 1 (n ^ 4 - n ^ 3) 1 m)
    1 (-(n + 1)) ?_ ?_
  · change (1 : ℤ) * ((m + (-n) ^ 3) * (m + (-n) ^ 4)) = _
    unfold quad phi14Z
    ring
  refine quadSmall (n + 1) (n ^ 2 - 1)
    (by omega) (by omega) (by norm_num) ?_ ?_ ?_
  all_goals
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n = x + 51 :=
      ⟨n - 51, by omega, by omega⟩
    try unfold quad
    try unfold phi14Z
    ring_nf
    positivity

/-! ## Certificates for the five pairs ending in class 5 -/

private theorem pair05 {n m : ℤ} (hn : 50 < n)
    (hnm : n < m) (hm : m < n ^ 2) :
    ¬ phi14Z n ∣ pairProduct n m 0 5 := by
  refine transfer (F := quad (n ^ 2) (n ^ 2 + 1) 1 m)
    (n ^ 2) (-((n + 1) * (m + 1))) ?_ ?_
  · change n ^ 2 * ((m + (-n) ^ 0) * (m + (-n) ^ 5)) = _
    unfold quad phi14Z
    ring
  apply doubleArgument
  refine quadBracket (2 * (n + 1)) (2 * (n ^ 2 - 1))
    (2 * n ^ 2 - n - 1) 0
    (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n = x + 51 :=
      ⟨n - 51, by omega, by omega⟩
    try unfold quad
    try unfold phi14Z
    ring_nf
    positivity

private theorem pair15 {n m : ℤ} (hn : 50 < n)
    (hnm : n < m) (hm : m < n ^ 2) :
    ¬ phi14Z n ∣ pairProduct n m 1 5 := by
  refine transfer (F := quad (n ^ 2) (1 - n ^ 3) (-n) m)
    (n ^ 2) (-((n + 1) * (m - n))) ?_ ?_
  · change n ^ 2 * ((m + (-n) ^ 1) * (m + (-n) ^ 5)) = _
    unfold quad phi14Z
    ring
  refine quadSmall (n + 1) (n ^ 2 - 1)
    (by omega) (by omega) ?_ ?_ ?_ ?_
  all_goals
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n = x + 51 :=
      ⟨n - 51, by omega, by omega⟩
    try unfold quad
    try unfold phi14Z
    ring_nf
    positivity

private theorem pair25 {n m : ℤ} (hn : 50 < n)
    (hnm : n < m) (hm : m < n ^ 2) :
    ¬ phi14Z n ∣ pairProduct n m 2 5 := by
  refine transfer
    (F := quad (n ^ 2 - n + 1) n (n ^ 2 - n + 1) m)
    (n ^ 2 - n + 1) (-(n * m + n ^ 3 + 1)) ?_ ?_
  · change (n ^ 2 - n + 1) *
      ((m + (-n) ^ 2) * (m + (-n) ^ 5)) = _
    unfold quad phi14Z
    ring
  refine quadSmall (n + 1) (n ^ 2 - 1)
    (by omega) (by omega) ?_ ?_ ?_ ?_
  all_goals
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n = x + 51 :=
      ⟨n - 51, by omega, by omega⟩
    try unfold quad
    try unfold phi14Z
    ring_nf
    positivity

private theorem pair35 {n m : ℤ} (hn : 50 < n)
    (hnm : n < m) (hm : m < n ^ 2) :
    ¬ phi14Z n ∣ pairProduct n m 3 5 := by
  refine transfer
    (F := quad (n ^ 2 - n) (n ^ 3 - n ^ 2 + n)
      (n ^ 2 - n ^ 3) m)
    (n ^ 2 - n) ((n ^ 3 - n ^ 2) * (n + 1) - n * m) ?_ ?_
  · change (n ^ 2 - n) *
      ((m + (-n) ^ 3) * (m + (-n) ^ 5)) = _
    unfold quad phi14Z
    ring
  apply doubleArgument
  refine quadBracket (2 * (n + 1)) (2 * (n ^ 2 - 1))
    (2 * n ^ 2 - n + 1) 0
    (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n = x + 51 :=
      ⟨n - 51, by omega, by omega⟩
    try unfold quad
    try unfold phi14Z
    ring_nf
    positivity

private theorem pair45 {n m : ℤ} (hn : 50 < n)
    (hnm : n < m) (hm : m < n ^ 2) :
    ¬ phi14Z n ∣ pairProduct n m 4 5 := by
  refine transfer
    (F := quad (n ^ 2 + 1) (n ^ 3 - n ^ 2 + n)
      (n ^ 4 + n ^ 2) m)
    (n ^ 2 + 1) (-(n * m + (n ^ 4 + n ^ 2) * (n + 1))) ?_ ?_
  · change (n ^ 2 + 1) *
      ((m + (-n) ^ 4) * (m + (-n) ^ 5)) = _
    unfold quad phi14Z
    ring
  refine quadBracket (n + 1) (n ^ 2 - 1) (n ^ 2 - n - 1) 0
    (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n = x + 51 :=
      ⟨n - 51, by omega, by omega⟩
    try unfold quad
    try unfold phi14Z
    ring_nf
    positivity

/-! ## The three remaining pairs ending in class 6 -/

private theorem pair36 {n m : ℤ} (hn : 50 < n)
    (hnm : n < m) (hm : m < n ^ 2) :
    ¬ phi14Z n ∣ pairProduct n m 3 6 := by
  apply reduceSix
  have he : slope n m 3 = -(n ^ 3 - m) := by
    change m + (-n) ^ 3 = _
    ring
  rw [he, neg_mul, dvd_neg]
  have hc := cubeBound hn
  have hn0 : 0 < n := by omega
  have hpos : 0 < n ^ 3 - m := by omega
  have hbase : 0 < phi14Z n - n ^ 3 * (n ^ 3 - n ^ 2) := by
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n = x + 51 :=
      ⟨n - 51, by omega, by omega⟩
    unfold phi14Z
    ring_nf
    positivity
  have hprod : 0 ≤ n * ((n ^ 2 - m) * (n ^ 3 - n ^ 2 - m)) :=
    mul_nonneg hn0.le
      (mul_nonneg (by omega) (by omega))
  apply noSmall (mul_pos hpos (sixBounds hn hnm hm).1)
  linear_combination hbase + hprod + hpos

private theorem pair46 {n m : ℤ} (hn : 50 < n)
    (hnm : n < m) (hm : m < n ^ 2) :
    ¬ phi14Z n ∣ pairProduct n m 4 6 := by
  refine transfer
    (F := -((n ^ 2 - n) * (m * (n ^ 2 - m) + n ^ 3) + n ^ 2 * m))
    (n ^ 2 - n)
    (n ^ 2 * m + (n ^ 2 - n) * n ^ 3 * (n + 1)) ?_ ?_
  · change (n ^ 2 - n) *
      ((m + (-n) ^ 4) * (m + (-n) ^ 6)) = _
    unfold phi14Z
    ring
  rw [dvd_neg]
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  have hd : 0 < n ^ 2 - m := by omega
  have ha : 0 < n ^ 2 - n := by
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n = x + 51 :=
      ⟨n - 51, by omega, by omega⟩
    ring_nf
    positivity
  have hbase : 0 < 4 * phi14Z n -
      ((n ^ 2 - n) * (n ^ 4 + 4 * n ^ 3) + 4 * n ^ 4) := by
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n = x + 51 :=
      ⟨n - 51, by omega, by omega⟩
    unfold phi14Z
    ring_nf
    positivity
  apply noSmall
  · exact add_pos
      (mul_pos ha (add_pos (mul_pos hm0 hd) (by positivity)))
      (mul_pos (by positivity) hm0)
  · have hs := mul_nonneg ha.le (sq_nonneg (n ^ 2 - 2 * m))
    have ht := mul_nonneg (sq_nonneg n) hd.le
    have h4 : 0 < 4 * phi14Z n -
        4 * ((n ^ 2 - n) * (m * (n ^ 2 - m) + n ^ 3) + n ^ 2 * m) := by
      linear_combination hbase + hs + 4 * ht
    omega

private theorem pair56 {n m : ℤ} (hn : 50 < n)
    (hnm : n < m) (hm : m < n ^ 2) :
    ¬ phi14Z n ∣ pairProduct n m 5 6 := by
  refine transfer
    (F := quad (n ^ 2) (1 - n)
      (n ^ 5 - n ^ 4 + n ^ 3 - n ^ 2 + n - 1) m)
    (n ^ 2) ((n ^ 2 - 1) * m + 1 - (n + 1) * n ^ 6) ?_ ?_
  · change n ^ 2 * ((m + (-n) ^ 5) * (m + (-n) ^ 6)) = _
    unfold quad phi14Z
    ring
  refine quadBracket (n + 1) (n ^ 2 - 1) (n ^ 2 - n) 0
    (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n = x + 51 :=
      ⟨n - 51, by omega, by omega⟩
    try unfold quad
    try unfold phi14Z
    ring_nf
    positivity

end Certificates

/-- No two distinct cyclotomic slopes cover the cyclotomic factor
when `50 < n < m < n ^ 2`. -/
private theorem twoSlopeBarrier (n m : ℤ) (hn : 50 < n) (hnm : n < m)
    (hm : m < n ^ 2) (i j : Fin 7) (hij : i < j) :
    ¬ phi14Z n ∣ pairProduct n m i j := by
  fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
  · exact earlyPair hn hnm hm (by decide) (by decide)
  · exact earlyPair hn hnm hm (by decide) (by decide)
  · exact earlyPair hn hnm hm (by decide) (by decide)
  · exact pair04 hn hnm hm
  · exact pair05 hn hnm hm
  · exact earlySix hn hnm hm (by decide)
  · exact earlyPair hn hnm hm (by decide) (by decide)
  · exact earlyPair hn hnm hm (by decide) (by decide)
  · exact pair14 hn hnm hm
  · exact pair15 hn hnm hm
  · exact earlySix hn hnm hm (by decide)
  · exact earlyPair hn hnm hm (by decide) (by decide)
  · exact pair24 hn hnm hm
  · exact pair25 hn hnm hm
  · exact earlySix hn hnm hm (by decide)
  · exact pair34 hn hnm hm
  · exact pair35 hn hnm hm
  · exact pair36 hn hnm hm
  · exact pair45 hn hnm hm
  · exact pair46 hn hnm hm
  · exact pair56 hn hnm hm

/-- Lower range `n < m < n ^ 2` with the two-cyclotomic-slope barrier supplied. -/
def H1 : Prop :=
  ∀ n : ℕ, 50 < n →
    ∀ m : ℕ, n < m → m < n ^ 2 →
      (∀ p e : ℕ, Nat.Prime p → p ^ e ∣ n ^ 7 + 1 →
        p ^ e ≤ n ^ 4 + m ∨
          (p ^ e + m ≤ n ^ 5 ∧ p ^ e ≤ m * n ^ 2 + 1)) →
      (∀ i j : Fin 7, i < j →
        ¬ ((n : ℤ) ^ 6 - (n : ℤ) ^ 5 + (n : ℤ) ^ 4 - (n : ℤ) ^ 3 + (n : ℤ) ^ 2 - (n : ℤ) + 1 ∣
          ((m : ℤ) + (-(n : ℤ)) ^ i.val) * ((m : ℤ) + (-(n : ℤ)) ^ j.val))) →
      ¬ (n ^ 7 + 1 ∣ m ^ 7 + 1)

/-- Upper range `n ^ 2 ≤ m < n ^ 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 50 < n →
    ∀ m : ℕ, n ^ 2 ≤ m → m < n ^ 3 →
      (∀ p e : ℕ, Nat.Prime p → p ^ e ∣ n ^ 7 + 1 →
        p ^ e ≤ n ^ 4 + m ∨
          (p ^ e + m ≤ n ^ 5 ∧ p ^ e ≤ m * n ^ 2 + 1)) →
      ¬ (n ^ 7 + 1 ∣ m ^ 7 + 1)

theorem main : H1 → H2 → OMA.R_oeis_a066023_R2_H2_R1.H2 := by
  intro h₁ h₂ n hn m hnm hm hp
  rcases lt_or_ge m (n ^ 2) with hlt | hge
  · apply h₁ n hn m hnm hlt hp
    intro i j hij
    exact twoSlopeBarrier (n : ℤ) (m : ℤ)
      (by exact_mod_cast hn)
      (by exact_mod_cast hnm)
      (by exact_mod_cast hlt)
      i j hij
  · exact h₂ n hn m hge hm hp

end OMA.R_oeis_a066023_R2_H2_R1_H2_R1
