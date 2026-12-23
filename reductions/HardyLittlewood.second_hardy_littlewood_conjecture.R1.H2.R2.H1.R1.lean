import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reduction `HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2.R2.H1.R1`

The balanced prime-endpoint regime of the second Hardy-Littlewood inequality
(`27 ≤ y`, `y + 1 ≤ x ≤ 2 * y - 1`, `(x + y).Prime`) is reduced to two explicit
one-variable prime-counting bounds valid for `n ≥ 347`:

* `H1`: `n / log n * (1 + 0.9 / log n) ≤ π n` (follows from Dusart 1999 for `n ≥ 599`
  together with a direct check on `[347, 598]`);
* `H2`: `π n ≤ n / log n * (1 + 1.3 / log n)` (follows from Dusart's `1.2762` bound).

For `y ≥ 347` the two bounds combine with `log (x + y) - log x ≥ log (3/2) ≥ 2/5` (and the
same for `y`), which is exactly what is needed to absorb the second-order terms. The
remaining range `27 ≤ y < 347` is closed unconditionally by two monotone grid covers of the
prime-counting function: blocks of width `6` on `27 ≤ y < 69` and blocks of width `15` on
`69 ≤ y < 347`, each certified from short prime-counting tables checked segment by segment by trial division.
-/

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R2_H1_R1

open scoped Nat.Prime

private lemma two_fifths_le_log_three_halves : (2 / 5 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h5 : (Real.exp (2 / 5 : ℝ)) ^ (5 : ℕ) ≤ (3 / 2 : ℝ) ^ (5 : ℕ) := by
    rw [← Real.exp_nat_mul]
    have hmul : (5 : ℕ) * (2 / 5 : ℝ) = (2 : ℝ) := by norm_num
    rw [hmul, show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hsq : Real.exp 1 ^ 2 < (2.72 : ℝ) ^ 2 := by nlinarith
    norm_num at hsq ⊢
    linarith
  exact le_of_not_gt fun hlt =>
    not_lt_of_ge h5 (pow_lt_pow_left₀ hlt (by norm_num) (by decide))

private lemma analytic_step
    (h1 : ∀ n : ℕ, 347 ≤ n → (n : ℝ) / Real.log (n : ℝ) * (1 + 9 / (10 * Real.log (n : ℝ))) ≤ (π n : ℝ))
    (h2 : ∀ n : ℕ, 347 ≤ n → (π n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) * (1 + 13 / (10 * Real.log (n : ℝ))))
    (x y : ℕ)
    (hy : 347 ≤ y) (hle : y ≤ x) (h2y : x ≤ 2 * y) :
    π (x + y) ≤ π x + π y := by
  have hx : 347 ≤ x := le_trans hy hle
  have hxy : 347 ≤ x + y := by omega
  have hXpos : (0 : ℝ) < (x : ℝ) := by positivity
  have hYpos : (0 : ℝ) < (y : ℝ) := by positivity
  have hXYpos : (0 : ℝ) < ((x + y : ℕ) : ℝ) := by positivity
  have hXgt1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hYgt1 : (1 : ℝ) < (y : ℝ) := by exact_mod_cast (show 1 < y by omega)
  have hXYgt1 : (1 : ℝ) < ((x + y : ℕ) : ℝ) := by exact_mod_cast (show 1 < x + y by omega)
  have hLx : 0 < Real.log (x : ℝ) := Real.log_pos hXgt1
  have hLy : 0 < Real.log (y : ℝ) := Real.log_pos hYgt1
  have hLxy : 0 < Real.log ((x + y : ℕ) : ℝ) := Real.log_pos hXYgt1
  have hLx_le : Real.log (x : ℝ) ≤ Real.log ((x + y : ℕ) : ℝ) :=
    Real.log_le_log hXpos (by exact_mod_cast (show x ≤ x + y by omega))
  have hLy_le : Real.log (y : ℝ) ≤ Real.log ((x + y : ℕ) : ℝ) :=
    Real.log_le_log hYpos (by exact_mod_cast (show y ≤ x + y by omega))
  have hX_cast : ((x + y : ℕ) : ℝ) = (x : ℝ) + (y : ℝ) := by push_cast; ring
  have hrat_x : (3 / 2 : ℝ) ≤ ((x + y : ℕ) : ℝ) / (x : ℝ) := by
    rw [le_div_iff₀ hXpos, hX_cast]
    have h2y' : (x : ℝ) ≤ 2 * (y : ℝ) := by exact_mod_cast h2y
    linarith
  have hrat_y : (3 / 2 : ℝ) ≤ ((x + y : ℕ) : ℝ) / (y : ℝ) := by
    rw [le_div_iff₀ hYpos, hX_cast]
    have hle' : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hle
    linarith
  have hdiff_x : (2 / 5 : ℝ) ≤ Real.log ((x + y : ℕ) : ℝ) - Real.log (x : ℝ) := by
    rw [← Real.log_div hXYpos.ne' hXpos.ne']
    exact two_fifths_le_log_three_halves.trans (Real.log_le_log (by norm_num) hrat_x)
  have hdiff_y : (2 / 5 : ℝ) ≤ Real.log ((x + y : ℕ) : ℝ) - Real.log (y : ℝ) := by
    rw [← Real.log_div hXYpos.ne' hYpos.ne']
    exact two_fifths_le_log_three_halves.trans (Real.log_le_log (by norm_num) hrat_y)
  have hterm : ∀ {u L Lu : ℝ}, 0 < u → 0 < Lu → 0 < L → Lu ≤ L → (2 / 5 : ℝ) ≤ L - Lu →
      u / L * (1 + 13 / (10 * L)) ≤ u / Lu * (1 + 9 / (10 * Lu)) := by
    intro u L Lu hu hLu hL hleL hgap
    have h1inv : 1 / L + (2 / 5 : ℝ) * (1 / L ^ 2) ≤ 1 / Lu := by
      have hsub : 1 / Lu - 1 / L = (L - Lu) / (Lu * L) := by
        field_simp [hLu.ne', hL.ne']
      have hden : Lu * L ≤ L ^ 2 := by nlinarith
      have hfrac : (2 / 5 : ℝ) / L ^ 2 ≤ (L - Lu) / (Lu * L) := by
        calc
          (2 / 5 : ℝ) / L ^ 2 ≤ (L - Lu) / L ^ 2 := by
            exact div_le_div_of_nonneg_right hgap (by positivity)
          _ ≤ (L - Lu) / (Lu * L) := by
            exact div_le_div_of_nonneg_left (by linarith) (by positivity) hden
      have hrew : (2 / 5 : ℝ) * (1 / L ^ 2) = (2 / 5 : ℝ) / L ^ 2 := by ring
      linarith
    have h2inv : 1 / L ^ 2 ≤ 1 / Lu ^ 2 := by
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    have hcombine : 1 / L + 13 / 10 * (1 / L ^ 2) ≤ 1 / Lu + 9 / 10 * (1 / Lu ^ 2) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcombine hu.le
    calc
      u / L * (1 + 13 / (10 * L)) = u * (1 / L + 13 / 10 * (1 / L ^ 2)) := by
        field_simp [hL.ne']
      _ ≤ u * (1 / Lu + 9 / 10 * (1 / Lu ^ 2)) := hmul
      _ = u / Lu * (1 + 9 / (10 * Lu)) := by
        field_simp [hLu.ne']
  have htx := hterm hXpos hLx hLxy hLx_le hdiff_x
  have hty := hterm hYpos hLy hLxy hLy_le hdiff_y
  have hreal : (π (x + y) : ℝ) ≤ (π x : ℝ) + (π y : ℝ) := by
    calc
      (π (x + y) : ℝ)
        ≤ ((x + y : ℕ) : ℝ) / Real.log ((x + y : ℕ) : ℝ) *
            (1 + 13 / (10 * Real.log ((x + y : ℕ) : ℝ))) := h2 (x + y) hxy
      _ = (x : ℝ) / Real.log ((x + y : ℕ) : ℝ) *
            (1 + 13 / (10 * Real.log ((x + y : ℕ) : ℝ))) +
          (y : ℝ) / Real.log ((x + y : ℕ) : ℝ) *
            (1 + 13 / (10 * Real.log ((x + y : ℕ) : ℝ))) := by
        rw [hX_cast]; ring
      _ ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 9 / (10 * Real.log (x : ℝ))) +
          (y : ℝ) / Real.log (y : ℝ) * (1 + 9 / (10 * Real.log (y : ℝ))) :=
        add_le_add htx hty
      _ ≤ (π x : ℝ) + (π y : ℝ) := add_le_add (h1 x hx) (h1 y hy)
  exact_mod_cast hreal

private lemma small_prime_mem :
    ∀ p : Fin 37, p.val.Prime → p.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
  decide

private lemma small_mem_prime :
    ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), p.Prime := by
  decide

/-- Trial-division primality test by the primes below `37`, correct on `[0, 1368]`. -/
private def pB (m : ℕ) : Bool :=
  Nat.ble 2 m && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).all
    (fun p => Nat.ble m p || !(Nat.beq (m % p) 0))

private lemma pB_iff (m : ℕ) (hm : m ≤ 1051) : pB m = true ↔ m.Prime := by
  have key : pB m = true ↔ 2 ≤ m ∧
      ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), m ≤ p ∨ m % p ≠ 0 := by
    simp only [pB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true']
    constructor
    · rintro ⟨h2, h⟩
      refine ⟨h2, fun p hp => ?_⟩
      rcases h p hp with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Nat.ne_of_beq_eq_false h')
    · rintro ⟨h2, h⟩
      refine ⟨h2, fun p hp => ?_⟩
      rcases h p hp with h' | h'
      · exact Or.inl h'
      · right
        cases hb : (m % p).beq 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) h'
  rw [key]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hmp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hq2 := hmp.two_le
    have hlt : m.minFac < 37 := by nlinarith
    have hltm : m.minFac < m := by nlinarith
    have hmem : m.minFac ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) :=
      small_prime_mem ⟨m.minFac, hlt⟩ hmp
    rcases hall _ hmem with h' | h'
    · omega
    · exact h' (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · intro hp
    refine ⟨hp.two_le, fun p hpL => ?_⟩
    by_cases hmp : m ≤ p
    · exact Or.inl hmp
    · right
      intro hmod
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hmod
      have hpp := small_mem_prime p hpL
      rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | h1
      · exact hpp.ne_one h1
      · omega

private lemma primeCounting_eq_countP_range (n : ℕ) (hn : n ≤ 1051) :
    π n = (List.range (n + 1)).countP pB := by
  induction n with
  | zero =>
    decide
  | succ k ih =>
    have hstep : π (k + 1) = π k + (if (k + 1).Prime then 1 else 0) :=
      Nat.count_succ Nat.Prime (k + 1)
    rw [hstep, ih (by omega)]
    conv_rhs => rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    by_cases hp : (k + 1).Prime
    · rw [if_pos hp, (pB_iff (k + 1) hn).mpr hp]
      simp
    · have hb : pB (k + 1) = false := by
        cases hval : pB (k + 1)
        · rfl
        · exact absurd ((pB_iff (k + 1) hn).mp hval) hp
      rw [if_neg hp, hb]
      simp

/-- `π (69 + 15 * i)` for `i < 42`. -/
private def loT : List ℕ :=
  [19, 23, 25, 30, 31, 34, 37, 40, 42, 46, 47, 51, 53, 56, 59, 62, 63, 66, 68, 71, 73, 76, 78,
    80, 82, 86, 88, 91, 93, 96, 97, 99, 101, 103, 106, 108, 111, 114, 115, 119, 121, 124]

/-- `π (166 + 15 * s)` for `s < 60`. -/
private def hiT : List ℕ :=
  [38, 42, 44, 47, 48, 53, 54, 58, 61, 62, 65, 67, 68, 72, 74, 77, 79, 82, 84, 87, 90, 92, 94,
    97, 99, 100, 101, 105, 106, 110, 112, 115, 117, 121, 122, 125, 126, 128, 130, 133, 135, 137,
    138, 141, 143, 146, 147, 150, 153, 154, 156, 158, 160, 162, 164, 167, 168, 172, 174, 177]

/-- `π (27 + 6 * i)` for `i < 19`. -/
private def loS : List ℕ :=
  [9, 11, 12, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 27, 29, 30, 30, 31, 32]

/-- `π (64 + 6 * s)` for `s < 25`. -/
private def hiS : List ℕ :=
  [18, 19, 21, 22, 23, 24, 25, 27, 29, 30, 30, 31, 32, 34, 34, 36, 37, 38, 39, 40, 42, 42, 44,
    46, 46]

private lemma prime_count_seg (m d : ℕ) (h : m + d ≤ 1051) :
    π (m + d) = π m + (List.range d).countP (fun t => pB (m + 1 + t)) := by
  rw [primeCounting_eq_countP_range _ h, primeCounting_eq_countP_range _ (by omega),
    show m + d + 1 = (m + 1) + d by omega, List.range_add, List.countP_append, List.countP_map]
  rfl

private lemma prog_eq {a d n : ℕ} {T : List ℕ} (hb : a + d * n ≤ 1051)
    (h0 : (List.range (a + 1)).countP pB = T.getD 0 0)
    (h : (List.range n).all (fun k => (List.range d).countP (fun t => pB (a + d * k + 1 + t)) +
      T.getD k 0 == T.getD (k + 1) 0) = true) :
    ∀ k ≤ n, π (a + d * k) = T.getD k 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Nat.mul_zero, Nat.add_zero, primeCounting_eq_countP_range _ (by omega)]
    exact h0
  | succ k ih =>
    intro hk
    have hk' := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
    have hle : a + d * k ≤ a + d * n := by
      have : d * k ≤ d * n := Nat.mul_le_mul_left d (by omega)
      omega
    have hle2 : a + d * k + d ≤ 1051 := by
      have : d * (k + 1) ≤ d * n := Nat.mul_le_mul_left d hk
      rw [Nat.mul_succ] at this
      omega
    rw [show a + d * (k + 1) = (a + d * k) + d by rw [Nat.mul_succ]; omega,
      prime_count_seg _ _ hle2, ih (by omega)]
    simpa [Nat.add_comm] using hk'

private lemma loT_ok : (List.range 41).all (fun k => (List.range 15).countP
    (fun t => pB (69 + 15 * k + 1 + t)) + loT.getD k 0 == loT.getD (k + 1) 0) = true := by
  decide +kernel

private lemma loT_ok0 : (List.range (69 + 1)).countP pB = loT.getD 0 0 := by
  decide +kernel

private lemma hiT_ok : (List.range 59).all (fun k => (List.range 15).countP
    (fun t => pB (166 + 15 * k + 1 + t)) + hiT.getD k 0 == hiT.getD (k + 1) 0) = true := by
  decide +kernel

private lemma hiT_ok0 : (List.range (166 + 1)).countP pB = hiT.getD 0 0 := by
  decide +kernel

private lemma loS_ok : (List.range 18).all (fun k => (List.range 6).countP
    (fun t => pB (27 + 6 * k + 1 + t)) + loS.getD k 0 == loS.getD (k + 1) 0) = true := by
  decide +kernel

private lemma loS_ok0 : (List.range (27 + 1)).countP pB = loS.getD 0 0 := by
  decide +kernel

private lemma hiS_ok : (List.range 24).all (fun k => (List.range 6).countP
    (fun t => pB (64 + 6 * k + 1 + t)) + hiS.getD k 0 == hiS.getD (k + 1) 0) = true := by
  decide +kernel

private lemma hiS_ok0 : (List.range (64 + 1)).countP pB = hiS.getD 0 0 := by
  decide +kernel

private lemma gridT_ok : (List.range 19).all (fun j => (List.range 42).all (fun i =>
    !(decide (j ≤ i) && decide (69 + 15 * i ≤ 2 * (69 + 15 * j + 14))) ||
      decide (hiT.getD (i + j) 0 ≤ loT.getD i 0 + loT.getD j 0))) = true := by
  decide +kernel

private lemma gridS_ok : (List.range 7).all (fun j => (List.range 19).all (fun i =>
    !(decide (j ≤ i) && decide (27 + 6 * i ≤ 2 * (27 + 6 * j + 5))) ||
      decide (hiS.getD (i + j) 0 ≤ loS.getD i 0 + loS.getD j 0))) = true := by
  decide +kernel

private lemma grid_at {J I : ℕ} {lo hi : List ℕ} {c : ℕ → ℕ → Bool}
    (h : (List.range J).all (fun j => (List.range I).all (fun i =>
      !(decide (j ≤ i) && c i j) || decide (hi.getD (i + j) 0 ≤ lo.getD i 0 + lo.getD j 0))) = true)
    (j i : ℕ) (hj : j < J) (hi' : i < I) (hji : j ≤ i) (hc : c i j = true) :
    hi.getD (i + j) 0 ≤ lo.getD i 0 + lo.getD j 0 := by
  have h1 := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  have h2 := List.all_eq_true.mp h1 i (List.mem_range.mpr hi')
  simpa [hji, hc] using h2

private lemma finite_range (x y : ℕ) (hy : 69 ≤ y) (hyu : y < 347)
    (hle : y ≤ x) (h2y : x ≤ 2 * y) :
    π (x + y) ≤ π x + π y := by
  obtain ⟨j, hj_def⟩ : ∃ j, j = (y - 69) / 15 := ⟨_, rfl⟩
  obtain ⟨i, hi_def⟩ : ∃ i, i = (x - 69) / 15 := ⟨_, rfl⟩
  have hj_lt : j < 19 := by omega
  have hi_lt : i < 42 := by omega
  have hji : j ≤ i := by omega
  have hy0 : 69 + 15 * j ≤ y := by omega
  have hx0 : 69 + 15 * i ≤ x := by omega
  have hcond : 69 + 15 * i ≤ 2 * (69 + 15 * j + 14) := by omega
  have hgrid := grid_at (c := fun i j => decide (69 + 15 * i ≤ 2 * (69 + 15 * j + 14)))
    gridT_ok j i hj_lt hi_lt hji (by simpa using hcond)
  have hlo := prog_eq (by norm_num) loT_ok0 loT_ok
  have hhi := prog_eq (by norm_num) hiT_ok0 hiT_ok
  rw [← hhi (i + j) (by omega), ← hlo i (by omega), ← hlo j (by omega)] at hgrid
  have hsum_le : x + y ≤ 166 + 15 * (i + j) := by omega
  calc
    π (x + y) ≤ π (166 + 15 * (i + j)) := Nat.monotone_primeCounting hsum_le
    _ ≤ π (69 + 15 * i) + π (69 + 15 * j) := hgrid
    _ ≤ π x + π y := Nat.add_le_add (Nat.monotone_primeCounting hx0) (Nat.monotone_primeCounting hy0)

private lemma finite_small (x y : ℕ) (hy : 27 ≤ y) (hyu : y < 69)
    (hle : y ≤ x) (h2y : x ≤ 2 * y) :
    π (x + y) ≤ π x + π y := by
  obtain ⟨j, hj_def⟩ : ∃ j, j = (y - 27) / 6 := ⟨_, rfl⟩
  obtain ⟨i, hi_def⟩ : ∃ i, i = (x - 27) / 6 := ⟨_, rfl⟩
  have hj_lt : j < 7 := by omega
  have hi_lt : i < 19 := by omega
  have hji : j ≤ i := by omega
  have hy0 : 27 + 6 * j ≤ y := by omega
  have hx0 : 27 + 6 * i ≤ x := by omega
  have hcond : 27 + 6 * i ≤ 2 * (27 + 6 * j + 5) := by omega
  have hgrid := grid_at (c := fun i j => decide (27 + 6 * i ≤ 2 * (27 + 6 * j + 5)))
    gridS_ok j i hj_lt hi_lt hji (by simpa using hcond)
  have hlo := prog_eq (by norm_num) loS_ok0 loS_ok
  have hhi := prog_eq (by norm_num) hiS_ok0 hiS_ok
  rw [← hhi (i + j) (by omega), ← hlo i (by omega), ← hlo j (by omega)] at hgrid
  have hsum_le : x + y ≤ 64 + 6 * (i + j) := by omega
  calc
    π (x + y) ≤ π (64 + 6 * (i + j)) := Nat.monotone_primeCounting hsum_le
    _ ≤ π (27 + 6 * i) + π (27 + 6 * j) := hgrid
    _ ≤ π x + π y := Nat.add_le_add (Nat.monotone_primeCounting hx0) (Nat.monotone_primeCounting hy0)

/-- Explicit prime-counting lower bound (implied by Dusart 1999 for `n ≥ 599` and a direct check on `[347, 598]`). -/
def H1 : Prop :=
  ∀ n : ℕ, 347 ≤ n → (n : ℝ) / Real.log (n : ℝ) * (1 + 9 / (10 * Real.log (n : ℝ))) ≤ (π n : ℝ)

/-- Explicit prime-counting upper bound (implied by Dusart 1999, which gives `1.2762` for all `n ≥ 2`). -/
def H2 : Prop :=
  ∀ n : ℕ, 347 ≤ n → (π n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) * (1 + 13 / (10 * Real.log (n : ℝ)))

theorem main : H1 → H2 → OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 x y hy hyx hx2 _ _ _ _
  by_cases hbig : 347 ≤ y
  · exact analytic_step h1 h2 x y hbig (by omega) (by omega)
  · by_cases hmid : 69 ≤ y
    · exact finite_range x y hmid (by omega) (by omega) (by omega)
    · exact finite_small x y hy (by omega) (by omega) (by omega)

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R2_H1_R1
