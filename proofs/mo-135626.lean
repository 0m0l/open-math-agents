import OMAStatements.S_mo_135626
import Mathlib

open OMA.S_mo_135626 Filter Topology Polynomial

/-- Elements of ℤ[√2] attached to the unit √2 - 1 and its conjugate. -/
theorem unitPow_135626 (k : ℕ) : ∃ c d : ℤ, (Real.sqrt 2 - 1) ^ k = c + d * Real.sqrt 2 ∧
    (-1 - Real.sqrt 2) ^ k = c - d * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction k with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨c, d, h1, h1'⟩ := ih
    refine ⟨2 * d - c, c - d, ?_, ?_⟩
    · rw [pow_succ, h1]; push_cast; linear_combination d * h2
    · rw [pow_succ, h1']; push_cast; linear_combination d * h2

/-- The quadratic irrational conclusions for `a + b √2` with `b ≠ 0`. -/
theorem quadratic_135626 (a b : ℤ) (hb : b ≠ 0) :
    IsIntegral ℤ ((a : ℝ) + b * Real.sqrt 2) ∧
      (minpoly ℚ ((a : ℝ) + b * Real.sqrt 2)).natDegree = 2 := by
  set α : ℝ := (a : ℝ) + b * Real.sqrt 2 with hα
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : IsIntegral ℤ (Real.sqrt 2) := by
    refine ⟨X ^ 2 - C 2, monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp [h2]
  refine ⟨?_, ?_⟩
  · have ha : IsIntegral ℤ (a : ℝ) := by
      simpa using isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := a)
    have hb' : IsIntegral ℤ (b : ℝ) := by
      simpa using isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := b)
    exact ha.add (hb'.mul hs)
  · have hint : IsIntegral ℤ α := by
      have ha : IsIntegral ℤ (a : ℝ) := by
        simpa using isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := a)
      have hb' : IsIntegral ℤ (b : ℝ) := by
        simpa using isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := b)
      exact ha.add (hb'.mul hs)
    have hintQ : IsIntegral ℚ α := hint.tower_top
    set p : ℚ[X] := X ^ 2 - C (2 * (a : ℚ)) * X + C ((a : ℚ) ^ 2 - 2 * (b : ℚ) ^ 2) with hp
    have hpd : p.natDegree = 2 := by rw [hp]; compute_degree!
    have hp0 : p ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hpd; exact absurd hpd (by norm_num)
    have hpe : aeval α p = 0 := by
      simp only [hp, map_add, map_sub, map_mul, aeval_X_pow, aeval_X, aeval_C,
        eq_ratCast, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_intCast, hα]
      linear_combination (b : ℝ) ^ 2 * h2
    have hdeg : (minpoly ℚ α).degree ≤ 2 := by
      refine (minpoly.degree_le_of_ne_zero ℚ α hp0 hpe).trans ?_
      rw [hp]; compute_degree
    have hle : (minpoly ℚ α).natDegree ≤ 2 := natDegree_le_of_degree_le hdeg
    have hpos := minpoly.natDegree_pos hintQ
    have hne1 : (minpoly ℚ α).natDegree ≠ 1 := by
      intro h1
      obtain ⟨q, hq⟩ := (minpoly.natDegree_eq_one_iff).mp h1
      apply irrational_sqrt_two
      refine ⟨(q - a) / b, ?_⟩
      have hb'' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      rw [eq_ratCast] at hq
      push_cast
      rw [hq, hα]
      field_simp
      ring
    omega

theorem OMA.solution : type_of% @OMA.S_mo_135626.main := by
  intro κ hκ N
  set K : ℕ := ⌈κ⌉₊ with hK
  have hκK : κ ≤ K := Nat.le_ceil κ
  set e : ℕ → ℕ := fun j => (K + 2) ^ (j + 1) with he
  have he_pos : ∀ j, 1 ≤ e j := fun j => Nat.one_le_pow _ _ (by omega)
  have he_succ : ∀ j, K * e j + 2 ≤ e (j + 1) := by
    intro j
    have h1 := he_pos j
    have : e (j + 1) = e j * (K + 2) := by simp only [he]; ring
    rw [this]; nlinarith
  have hK1 : 1 ≤ K := by
    have : (2:ℝ) < K := lt_of_lt_of_le hκ hκK
    exact_mod_cast (by linarith : (1:ℝ) ≤ K)
  have he_step : ∀ j, e j + 1 ≤ e (j + 1) := by
    intro j; have := he_succ j; have := he_pos j; nlinarith
  have he_mono : Monotone e := fun i j hij => Nat.pow_le_pow_right (by omega) (by omega)
  set s : ℕ → ℝ := fun i => ∑ j ∈ Finset.range (i + 1), (1/2 : ℝ) ^ (e j) with hs
  have hs_succ : ∀ i, s (i + 1) = s i + (1/2 : ℝ) ^ (e (i + 1)) := by
    intro i; simp only [hs]; rw [Finset.sum_range_succ]
  have half_le : ∀ m n : ℕ, m ≤ n → (1/2 : ℝ) ^ n ≤ (1/2 : ℝ) ^ m := fun m n h =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have tele : ∀ i m, i ≤ m →
      s m - s i ≤ 2 * (1/2:ℝ) ^ (e (i+1)) - 2 * (1/2:ℝ) ^ (e (m+1)) := by
    intro i m him
    induction m, him using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [hs_succ]
      have h1 : 2 * (1/2:ℝ) ^ (e (m + 1 + 1)) ≤ (1/2 : ℝ) ^ (e (m + 1)) := by
        have := half_le (e (m+1) + 1) (e (m + 1 + 1)) (he_step (m+1))
        rw [pow_succ] at this
        linarith
      linarith
  have hs_pos : ∀ i, 0 < s i := fun i => Finset.sum_pos (fun j _ => by positivity)
    ⟨0, by simp⟩
  have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun i => by
    rw [hs_succ]; have : (0:ℝ) < (1/2) ^ (e (i+1)) := by positivity
    linarith
  set r : ℕ → ℚ := fun i => ∑ j ∈ Finset.range (i + 1), (1/2 : ℚ) ^ (e j) with hr
  have hrs : ∀ i, (r i : ℝ) = s i := by intro i; simp [hr, hs]
  have hden : ∀ i, (r i).den ≤ 2 ^ (e i) := by
    intro i
    set n : ℤ := ∑ j ∈ Finset.range (i + 1), (2 : ℤ) ^ (e i - e j) with hn
    have hri : r i = Rat.divInt n (2 ^ (e i)) := by
      rw [Rat.divInt_eq_div]
      simp only [hr, hn]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : e j ≤ e i := he_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      rw [div_pow, one_pow, eq_div_iff (by positivity), one_div, ← zpow_natCast, ← zpow_natCast,
        ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num)]
      push_cast [hji]
      ring_nf
    have hd := Rat.den_dvd n (2 ^ (e i))
    rw [← hri] at hd
    have := Int.le_of_dvd (by positivity) hd
    exact_mod_cast this
  set η : ℝ := 2 * (1/2:ℝ) ^ (e (N + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hsN1 : s N + η ≤ 1 := by
    have h0 := tele 0 N (Nat.zero_le N)
    have hs0 : s 0 = (1/2:ℝ) ^ (e 0) := by simp [hs]
    have h3 : (1/2:ℝ) ^ (e 0) ≤ 1/2 := by simpa using half_le 1 (e 0) (he_pos 0)
    have h4 : (1/2:ℝ) ^ (e 1) ≤ 1/4 := by
      have := half_le 2 (e 1) (by have := he_succ 0; have := he_pos 0; nlinarith)
      norm_num at this ⊢; linarith
    rw [hη]; linarith
  refine ⟨2 ^ (e N), by positivity, fun T => ?_⟩
  -- an element of ℤ[√2] in (s N, s N + η) with large conjugate
  have hε0 : 0 < Real.sqrt 2 - 1 := by linarith [Real.one_lt_sqrt_two]
  have hε1 : Real.sqrt 2 - 1 < 1 := by
    have : Real.sqrt 2 < 2 := by
      rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, (Real.sqrt 2 - 1) ^ k < η ∧ T < (1 + Real.sqrt 2) ^ k := by
    have t1 := tendsto_pow_atTop_nhds_zero_of_lt_one hε0.le hε1
    have t2 := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 1 + Real.sqrt 2 by
      linarith [Real.one_lt_sqrt_two])
    exact ((t1.eventually (gt_mem_nhds hη0)).and (t2.eventually (eventually_gt_atTop T))).exists
  obtain ⟨c, d, hcd1, hcd2⟩ := unitPow_135626 k
  set εk : ℝ := (Real.sqrt 2 - 1) ^ k with hεk
  have hεk0 : 0 < εk := by positivity
  set j : ℕ := ⌊s N / εk⌋₊ + 1 with hj
  have hj1 : s N < j * εk := by
    have := Nat.lt_floor_add_one (s N / εk)
    rw [div_lt_iff₀ hεk0] at this
    simpa [hj] using this
  have hj2 : (j : ℝ) * εk ≤ s N + εk := by
    have := Nat.floor_le (div_nonneg (hs_pos N).le hεk0.le)
    rw [le_div_iff₀ hεk0] at this
    simp only [hj]; push_cast; linarith
  set a : ℤ := j * c with ha
  set b : ℤ := j * d with hb
  have hαj : (a : ℝ) + b * Real.sqrt 2 = j * εk := by
    rw [hcd1]; simp only [ha, hb]; push_cast; ring
  have hα0 : 0 < (a : ℝ) + b * Real.sqrt 2 := by rw [hαj]; linarith [hs_pos N]
  have hα1 : (a : ℝ) + b * Real.sqrt 2 < 1 := by rw [hαj]; linarith
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0] at hα0 hα1
    simp only [Int.cast_zero, zero_mul, add_zero] at hα0 hα1
    have h1 : (0:ℤ) < a := by exact_mod_cast hα0
    have h2 : a < 1 := by exact_mod_cast hα1
    omega
  obtain ⟨hint, hdeg⟩ := quadratic_135626 a b hb0
  refine ⟨a, b, hb0, hα0, hα1, hint, hdeg, ?_, ?_⟩
  · have hconj : (a : ℝ) - b * Real.sqrt 2 = j * (-1 - Real.sqrt 2) ^ k := by
      simp only [ha, hb, hcd2]; push_cast; ring
    rw [hconj, abs_mul, abs_pow, Nat.abs_cast]
    have : |(-1 - Real.sqrt 2)| = 1 + Real.sqrt 2 := by
      rw [abs_of_neg (by linarith [Real.one_lt_sqrt_two])]; ring
    rw [this]
    have hj1' : (1 : ℝ) ≤ j := by simp [hj]
    have : (0:ℝ) ≤ (1 + Real.sqrt 2) ^ k := by positivity
    nlinarith
  · refine ⟨fun i => r i.val, ?_, fun i => ⟨?_, ?_⟩⟩
    · intro i i' h
      have h' : (r i.val : ℝ) = r i'.val := by simp only at h; rw [h]
      rw [hrs, hrs] at h'
      exact Fin.ext (hs_mono.injective h')
    · exact (hden i.val).trans (Nat.pow_le_pow_right (by norm_num) (he_mono i.isLt.le))
    · -- the approximation inequality
      have hiN : i.val ≤ N := i.isLt.le
      set α : ℝ := (a : ℝ) + b * Real.sqrt 2
      have hαs : s i.val < α := (hs_mono.monotone hiN).trans_lt (by rw [show α = _ from hαj]; exact hj1)
      have hgap : α - s i.val < (1/2 : ℝ) ^ (K * e i.val) := by
        have h1 := tele (i.val + 1) N i.isLt
        have h2 : α - s N < η := by
          rw [hαj]; linarith
        have h3 : s (i.val + 1) = s i.val + (1/2 : ℝ) ^ (e (i.val + 1)) := hs_succ _
        have h4 : 2 * (1/2 : ℝ) ^ (e (i.val + 1 + 1)) ≤ (1/2 : ℝ) ^ (e (i.val + 1)) := by
          have := half_le (e (i.val+1) + 1) (e (i.val + 1 + 1))
            (he_step (i.val+1))
          rw [pow_succ] at this; linarith
        have h5 : 2 * (1/2 : ℝ) ^ (e (i.val + 1)) ≤ (1/2 : ℝ) ^ (K * e i.val) := by
          have := half_le (K * e i.val + 1) (e (i.val + 1)) (by have := he_succ i.val; omega)
          rw [pow_succ] at this; linarith
        rw [hη] at h2
        linarith
      show |α - (r i.val : ℝ)| < ((r i.val).den : ℝ) ^ (-κ)
      rw [hrs, abs_of_pos (sub_pos.mpr hαs)]
      refine hgap.trans_le ?_
      have hden1 : (1 : ℝ) ≤ (r i.val).den := by exact_mod_cast (r i.val).den_pos
      have hdenle : ((r i.val).den : ℝ) ≤ (2 : ℝ) ^ (e i.val) := by exact_mod_cast hden i.val
      calc (1/2 : ℝ) ^ (K * e i.val) = (2 : ℝ) ^ (-((K * e i.val : ℕ) : ℝ)) := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
        _ ≤ (2 : ℝ) ^ ((e i.val : ℝ) * (-κ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            push_cast
            have : (0:ℝ) ≤ e i.val := by positivity
            nlinarith
        _ = ((2 : ℝ) ^ (e i.val)) ^ (-κ) := by
            rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
        _ ≤ ((r i.val).den : ℝ) ^ (-κ) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hdenle (by linarith)
