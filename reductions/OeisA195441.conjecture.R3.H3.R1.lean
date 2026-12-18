import OMAReductions.R_OeisA195441_conjecture_R3

/-!
# Reduction of `OeisA195441.conjecture.R3.H3` to a finite prime-interval check and Dusart's bound

Pinned Mathlib provides elementary Chebyshev bounds (`log 2` vs `log 4`) rather than an
explicit quantitative Prime Number Theorem. This reduction splits `OeisA195441.conjecture.R3.H3`
at Dusart's threshold `3594641`:

- `H1`: the finite prime-interval count for `10000 ≤ m < 3594641`.
- `H2`: Dusart's explicit Chebyshev `θ` estimate (2018, Theorem 4.2, `k = 2`, `η = 0.2`),
  `|θ(x) - x| ≤ x / (5 * (log x)^2)` for `x ≥ 3594641`.

For `m ≥ 3594641`, taking `L = ⌊m / (6 * log m)⌋₊` converts `H2` directly into the
strict prime-count inequality `3 * L^2 / m + 6 < |{p prime : m + 4 ≤ p ≤ m + L}|`.
-/

namespace OMA.R_OeisA195441_conjecture_R3_H3_R1

private lemma log_bounds {x : ℝ} (hx : 3594641 ≤ x) :
    14 ≤ Real.log x ∧ (Real.log x) ^ 2 ≤ x / 10000 := by
  have hx0 : 0 < x := by linarith
  have hlo : 14 ≤ Real.log x := by
    calc
      (14 : ℝ) ≤ Real.log ((2 : ℝ) ^ 21) := by
        rw [Real.log_pow]
        norm_num
        linarith [Real.log_two_gt_d9]
      _ ≤ Real.log x := Real.log_le_log (by positivity) (by norm_num; linarith)
  have hbase : Real.log (3594641 : ℝ) ≤ 16 := by
    calc
      Real.log (3594641 : ℝ) ≤ Real.log ((2 : ℝ) ^ 22) :=
        Real.log_le_log (by norm_num) (by norm_num)
      _ ≤ 16 := by
        rw [Real.log_pow]
        norm_num
        linarith [Real.log_two_lt_d9]
  let u : ℝ := Real.sqrt (x / 3594641)
  have hu2 : u ^ 2 = x / 3594641 := Real.sq_sqrt (by positivity)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : 1 ≤ u := by
    by_contra! hlt
    have hsq : u ^ 2 < 1 ^ 2 := (sq_lt_sq₀ hu0 zero_le_one).2 hlt
    linarith
  have hlogx : Real.log x = Real.log 3594641 + 2 * Real.log u := by
    have hmul : x = 3594641 * u ^ 2 := by linarith
    conv_lhs => rw [hmul]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  have hle : Real.log x ≤ 16 * u := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < u by linarith)]
  have hsq : (Real.log x) ^ 2 ≤ (16 * u) ^ 2 := by gcongr
  have hmul2 : (16 * u) ^ 2 = 256 * (x / 3594641) := by
    rw [mul_pow, hu2]
    ring
  exact ⟨hlo, by linarith only [hsq, hmul2, hx]⟩

private lemma theta_diff_le_card_mul_log (m L : ℕ) :
    Chebyshev.theta ((m + L : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) ≤
      (((Finset.Icc (m + 4) (m + L)).filter Nat.Prime).card + 3 : ℝ) *
        Real.log ((m + L : ℕ) : ℝ) := by
  classical
  let S := Nat.primesLE (m + L) \ Nat.primesLE m
  have hsub_le : Nat.primesLE m ⊆ Nat.primesLE (m + L) := by
    intro p hp
    obtain ⟨hpm, hpr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega, hpr⟩
  have hdiff : Chebyshev.theta ((m + L : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) =
      ∑ p ∈ S, Real.log p := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    exact (eq_sub_of_add_eq (Finset.sum_sdiff hsub_le)).symm
  have hcover : S ⊆ ((Finset.Icc (m + 4) (m + L)).filter Nat.Prime) ∪
      Finset.Icc (m + 1) (m + 3) := by
    intro p hp
    obtain ⟨hpl, hpm⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpl', hprime⟩ := Nat.mem_primesLE.mp hpl
    have hgt : m < p := by
      by_contra! hle
      exact hpm (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
    by_cases h4 : m + 4 ≤ p
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h4, hpl'⟩, hprime⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hcard : S.card ≤ ((Finset.Icc (m + 4) (m + L)).filter Nat.Prime).card + 3 := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    simp only [Nat.card_Icc] at h1
    omega
  have hcardR : (S.card : ℝ) ≤
      (((Finset.Icc (m + 4) (m + L)).filter Nat.Prime).card : ℝ) + 3 := by
    exact_mod_cast hcard
  rw [hdiff]
  calc
    ∑ p ∈ S, Real.log (p : ℝ)
        ≤ ∑ _p ∈ S, Real.log ((m + L : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hpl', hprime⟩ := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
          exact Real.log_le_log (by exact_mod_cast hprime.pos) (by exact_mod_cast hpl')
    _ = (S.card : ℝ) * Real.log ((m + L : ℕ) : ℝ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcardR (Real.log_natCast_nonneg _)

private lemma tail_of_dusart
    (h2 : ∀ x : ℝ, 3594641 ≤ x → |Chebyshev.theta x - x| ≤ x / (5 * (Real.log x) ^ 2))
    (m : ℕ) (hm : 3594641 ≤ m) :
    ∃ L : ℕ, 3 * L ^ 2 / m + 6 <
      ((Finset.Icc (m + 4) (m + L)).filter Nat.Prime).card := by
  let x : ℝ := m
  let t : ℝ := Real.log x
  let L : ℕ := ⌊x / (6 * t)⌋₊
  let l : ℝ := L
  let y : ℝ := x + l
  have hmx : 3594641 ≤ x := by dsimp [x]; exact_mod_cast hm
  have hx : 0 < x := by linarith
  have hxy : x ≤ y := by dsimp [y, l]; exact le_add_of_nonneg_right (Nat.cast_nonneg L)
  have hy : 0 < y := hx.trans_le hxy
  obtain ⟨ht, htsq⟩ := log_bounds hmx
  change 14 ≤ t at ht
  change t ^ 2 ≤ x / 10000 at htsq
  have ht0 : 0 < t := by linarith
  have hl0 : 0 ≤ l := by dsimp [l]; positivity
  have hl_le : l ≤ x / (6 * t) := Nat.floor_le (by positivity)
  have hl_gt : x / (6 * t) < l + 1 := Nat.lt_floor_add_one _
  have hl_small : l ≤ x / 84 :=
    hl_le.trans (div_le_div_of_nonneg_left hx.le (by norm_num) (by linarith))
  have hlog_lo : t ≤ Real.log y := Real.log_le_log hx hxy
  have hlog_hi : Real.log y ≤ (21 / 20 : ℝ) * t := by
    have hdiv : Real.log (y / x) = Real.log y - t := Real.log_div hy.ne' hx.ne'
    have hrat : y / x ≤ 85 / 84 := (div_le_iff₀ hx).mpr (by dsimp [y]; linarith)
    linarith [Real.log_le_sub_one_of_pos (div_pos hy hx)]
  have herr : x / (5 * t ^ 2) + y / (5 * (Real.log y) ^ 2) ≤ x / (30 * t) := by
    calc
      x / (5 * t ^ 2) + y / (5 * (Real.log y) ^ 2)
          ≤ x / (5 * t ^ 2) + y / (5 * t ^ 2) := by gcongr
      _ = (x + y) / (5 * t ^ 2) := by ring
      _ ≤ ((7 / 3 : ℝ) * x) / (5 * t ^ 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp [y]
        linarith
      _ = (x / (30 * t)) * (14 / t) := by field_simp; ring
      _ ≤ x / (30 * t) :=
        mul_le_of_le_one_right (by positivity) ((div_le_iff₀ ht0).mpr (by simpa using ht))
  have hcost : (3 * l ^ 2 / x + 9) * Real.log y ≤ (7 / 80 : ℝ) * (x / t) + (189 / 20 : ℝ) * t := by
    have hlogy0 : 0 ≤ Real.log y := by linarith
    calc
      (3 * l ^ 2 / x + 9) * Real.log y
          ≤ (3 * (x / (6 * t)) ^ 2 / x + 9) * ((21 / 20 : ℝ) * t) := by gcongr
      _ = (7 / 80 : ℝ) * (x / t) + (189 / 20 : ℝ) * t := by field_simp; ring
  have ht_le : t ≤ x / (10000 * t) := by
    apply (le_div_iff₀ (by positivity : 0 < 10000 * t)).mpr
    linarith only [show t * (10000 * t) = 10000 * t ^ 2 by ring, htsq]
  have hstrict : (3 * l ^ 2 / x + 9) * Real.log y < Chebyshev.theta y - Chebyshev.theta x := by
    have hbx := (abs_le.mp (h2 x hmx)).2
    have hby := (abs_le.mp (h2 y (hmx.trans hxy))).1
    have hgap : l - x / (30 * t) ≤ Chebyshev.theta y - Chebyshev.theta x := by
      change Chebyshev.theta x - x ≤ x / (5 * t ^ 2) at hbx
      dsimp [y] at hby ⊢
      linarith
    have h1 : x / (6 * t) = (x / t) / 6 := by ring
    have h2' : x / (30 * t) = (x / t) / 30 := by ring
    have h3 : x / (10000 * t) = (x / t) / 10000 := by ring
    have hxt : (100000 : ℝ) ≤ x / t := by
      have : (100000 : ℝ) * t ≤ x := by
        have hlt2 : 14 * t ≤ t ^ 2 := by nlinarith only [ht]
        linarith only [hlt2, htsq, ht0]
      exact (le_div_iff₀ ht0).mpr this
    linarith only [hcost, hgap, hl_gt, ht_le, h1, h2', h3, hxt]
  have hcard := theta_diff_le_card_mul_log m L
  rw [Nat.cast_add] at hcard
  change Chebyshev.theta y - Chebyshev.theta x ≤
    (((Finset.Icc (m + 4) (m + L)).filter Nat.Prime).card + 3 : ℝ) * Real.log y at hcard
  have hreal : 3 * l ^ 2 / x + 9 <
      (((Finset.Icc (m + 4) (m + L)).filter Nat.Prime).card : ℝ) + 3 :=
    lt_of_mul_lt_mul_right (hstrict.trans_le hcard) (show 0 ≤ Real.log y by linarith)
  have hdiv_le : ((3 * L ^ 2 / m : ℕ) : ℝ) ≤ 3 * l ^ 2 / x := by
    apply (le_div_iff₀ hx).mpr
    change ((3 * L ^ 2 / m : ℕ) : ℝ) * (m : ℝ) ≤ 3 * (L : ℝ) ^ 2
    exact_mod_cast Nat.div_mul_le_self (3 * L ^ 2) m
  refine ⟨L, ?_⟩
  exact_mod_cast (show ((3 * L ^ 2 / m : ℕ) : ℝ) + 6 <
    (((Finset.Icc (m + 4) (m + L)).filter Nat.Prime).card : ℝ) by linarith)

/-- Finite prime-interval count below Dusart's threshold `3594641`. -/
def H1 : Prop :=
  ∀ m : ℕ, 10000 ≤ m → m < 3594641 →
    ∃ L : ℕ, 3 * L ^ 2 / m + 6 <
      ((Finset.Icc (m + 4) (m + L)).filter Nat.Prime).card

/-- Dusart's explicit Chebyshev theta bound (2018, Theorem 4.2, `k = 2`, `η = 0.2`). -/
def H2 : Prop :=
  ∀ x : ℝ, 3594641 ≤ x →
    |Chebyshev.theta x - x| ≤ x / (5 * (Real.log x) ^ 2)

theorem main : H1 → H2 → OMA.R_OeisA195441_conjecture_R3.H3 := by
  intro h1 h2 m hm
  by_cases hlt : m < 3594641
  · exact h1 m hm hlt
  · exact tail_of_dusart h2 m (by omega)

end OMA.R_OeisA195441_conjecture_R3_H3_R1
