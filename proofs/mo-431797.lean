import OMAStatements.S_mo_431797
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431797.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Extended GCD and unimodular basis completion
    intro x y hxy
    dsimp only
    set d : ℤ := (Int.gcd x y : ℤ) with hd_def
    have hd_pos : 0 < d := by
      have : 0 < Int.gcd x y := Int.gcd_pos_iff.mpr hxy
      rw [hd_def]; exact_mod_cast this
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    have hdx : d ∣ x := Int.gcd_dvd_left x y
    have hdy : d ∣ y := Int.gcd_dvd_right x y
    have hxd : d * (x / d) = x := Int.mul_ediv_cancel' hdx
    have hyd : d * (y / d) = y := Int.mul_ediv_cancel' hdy
    have hbez : x * Int.gcdA x y + y * Int.gcdB x y = d := (Int.gcd_eq_gcd_ab x y).symm
    refine ⟨Int.gcdA x y, Int.gcdB x y, ?_, ?_, ?_, ?_⟩
    · linarith
    · have h1 : d * (Int.gcdA x y * (x / d) - Int.gcdB x y * -(y / d)) = d * 1 := by
        calc d * (Int.gcdA x y * (x / d) - Int.gcdB x y * -(y / d))
            = Int.gcdA x y * (d * (x / d)) + Int.gcdB x y * (d * (y / d)) := by ring
          _ = Int.gcdA x y * x + Int.gcdB x y * y := by rw [hxd, hyd]
          _ = d := by linarith
          _ = d * 1 := by ring
      exact mul_left_cancel₀ hd_ne h1
    · have h1 : d * (-(y / d) * x + x / d * y) = 0 := by
        calc d * (-(y / d) * x + x / d * y)
            = -(d * (y / d)) * x + (d * (x / d)) * y := by ring
          _ = -y * x + x * y := by rw [hxd, hyd]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h1).resolve_left hd_ne
    · intro u v
      constructor
      · intro huv
        refine ⟨Int.gcdA x y * v - Int.gcdB x y * u, ?_, ?_⟩
        · have h1 : d * u = d * ((Int.gcdA x y * v - Int.gcdB x y * u) * -(y / d)) := by
            calc d * u
                = (x * Int.gcdA x y + y * Int.gcdB x y) * u := by rw [hbez]
              _ = Int.gcdA x y * (u * x + v * y) + (Int.gcdB x y * u - Int.gcdA x y * v) * y := by ring
              _ = (Int.gcdB x y * u - Int.gcdA x y * v) * y := by rw [huv]; ring
              _ = (Int.gcdB x y * u - Int.gcdA x y * v) * (d * (y / d)) := by rw [hyd]
              _ = d * ((Int.gcdA x y * v - Int.gcdB x y * u) * -(y / d)) := by ring
          exact mul_left_cancel₀ hd_ne h1
        · have h1 : d * v = d * ((Int.gcdA x y * v - Int.gcdB x y * u) * (x / d)) := by
            calc d * v
                = (x * Int.gcdA x y + y * Int.gcdB x y) * v := by rw [hbez]
              _ = Int.gcdB x y * (u * x + v * y) + (Int.gcdA x y * v - Int.gcdB x y * u) * x := by ring
              _ = (Int.gcdA x y * v - Int.gcdB x y * u) * x := by rw [huv]; ring
              _ = (Int.gcdA x y * v - Int.gcdB x y * u) * (d * (x / d)) := by rw [hxd]
              _ = d * ((Int.gcdA x y * v - Int.gcdB x y * u) * (x / d)) := by ring
          exact mul_left_cancel₀ hd_ne h1
      · rintro ⟨k, rfl, rfl⟩
        have h1 : d * (k * -(y / d) * x + k * (x / d) * y) = 0 := by
          calc d * (k * -(y / d) * x + k * (x / d) * y)
              = k * (-(d * (y / d)) * x + (d * (x / d)) * y) := by ring
            _ = k * (-y * x + x * y) := by rw [hxd, hyd]
            _ = 0 := by ring
        exact (mul_eq_zero.mp h1).resolve_left hd_ne
  · -- Part 2: Positive definite form realized as lattice norm squared
    intro A B C hA hD
    refine ⟨Real.sqrt A, 0, B / Real.sqrt A, Real.sqrt (A * C - B ^ 2) / Real.sqrt A, ?_, ?_⟩
    · have hsA : Real.sqrt A ^ 2 = A := Real.sq_sqrt (le_of_lt hA)
      have hsD : Real.sqrt (A * C - B ^ 2) ^ 2 = A * C - B ^ 2 := Real.sq_sqrt (le_of_lt hD)
      have hne : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA)
      field_simp [hne]
      simp only [mul_zero, sub_zero, mul_pow, hsD]
    · intro m n
      have hsA : Real.sqrt A ^ 2 = A := Real.sq_sqrt (le_of_lt hA)
      have hsD : Real.sqrt (A * C - B ^ 2) ^ 2 = A * C - B ^ 2 := Real.sq_sqrt (le_of_lt hD)
      have hne : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA)
      field_simp [hne]
      have h1 : (m * Real.sqrt A ^ 2 + n * B) ^ 2 + (m * Real.sqrt A * 0 + n * Real.sqrt (A * C - B ^ 2)) ^ 2 =
          m ^ 2 * (Real.sqrt A ^ 2) ^ 2 + 2 * B * m * n * Real.sqrt A ^ 2 + n ^ 2 * (B ^ 2 + Real.sqrt (A * C - B ^ 2) ^ 2) := by ring
      rw [h1, hsA, hsD]
      ring
  · -- Part 3: Exact 2D SVP and Hermite bound for Gauss-reduced forms
    intro A B C hA hAC hB
    have hB_half : |B| ≤ A / 2 := by linarith
    have hB_lo : -A ≤ 2 * B := by linarith [(abs_le.mp hB_half).1]
    have hB_hi : 2 * B ≤ A := by linarith [(abs_le.mp hB_half).2]
    have hC_ge : ∀ m n : ℤ, n ≠ 0 →
        C ≤ A * (m : ℝ) ^ 2 + 2 * B * (m : ℝ) * (n : ℝ) + C * (n : ℝ) ^ 2 := by
      intro m n hn
      have hbn : |2 * B * (m : ℝ) * (n : ℝ)| ≤ A * |(m : ℝ)| * |(n : ℝ)| := by
        calc |2 * B * (m : ℝ) * (n : ℝ)|
            = (2 * |B|) * |(m : ℝ)| * |(n : ℝ)| := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ A * |(m : ℝ)| * |(n : ℝ)| := by gcongr
      have hQ_ge : A * |(m : ℝ)| ^ 2 - A * |(m : ℝ)| * |(n : ℝ)| + C * |(n : ℝ)| ^ 2 ≤
          A * (m : ℝ) ^ 2 + 2 * B * (m : ℝ) * (n : ℝ) + C * (n : ℝ) ^ 2 := by
        have h1 : - (A * |(m : ℝ)| * |(n : ℝ)|) ≤ 2 * B * (m : ℝ) * (n : ℝ) := (abs_le.mp hbn).1
        rw [sq_abs, sq_abs]
        linarith
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        exact_mod_cast (Int.one_le_abs hn)
      have hQ_ge_C : C ≤ A * |(m : ℝ)| ^ 2 - A * |(m : ℝ)| * |(n : ℝ)| + C * |(n : ℝ)| ^ 2 := by
        by_cases hm : m = 0
        · subst hm; simp; have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
          nlinarith
        · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast (Int.one_le_abs hm)
          by_cases hcmp : |(n : ℝ)| ≤ |(m : ℝ)|
          · have h1 : 0 ≤ A * |(m : ℝ)| * (|(m : ℝ)| - |(n : ℝ)|) := mul_nonneg (mul_nonneg (le_of_lt hA) (abs_nonneg _)) (sub_nonneg.mpr hcmp)
            have h2 : (1 : ℝ) ≤ |(n : ℝ)| ^ 2 := by nlinarith
            nlinarith
          · push Not at hcmp
            have hma : |(m : ℝ)| = (m.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            have hna : |(n : ℝ)| = (n.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            have hdiff : (1 : ℝ) ≤ |(n : ℝ)| - |(m : ℝ)| := by
              have hlt_nat : m.natAbs < n.natAbs := by
                rw [hma, hna] at hcmp; exact_mod_cast hcmp
              have h2 : (m.natAbs : ℝ) + 1 ≤ (n.natAbs : ℝ) := by exact_mod_cast hlt_nat
              rw [hma, hna]; linarith
            have hsq : A * |(m : ℝ)| ^ 2 - A * |(m : ℝ)| * |(n : ℝ)| + C * |(n : ℝ)| ^ 2 =
                (C - A) * |(n : ℝ)| ^ 2 + A * (|(n : ℝ)| - |(m : ℝ)|) ^ 2 + A * |(m : ℝ)| * |(n : ℝ)| := by ring
            rw [hsq]
            have h1 : 0 ≤ (C - A) * (|(n : ℝ)| ^ 2 - 1) := mul_nonneg (sub_nonneg.mpr hAC) (by nlinarith)
            have h2 : (1 : ℝ) ≤ (|(n : ℝ)| - |(m : ℝ)|) ^ 2 := by nlinarith
            have h3 : (1 : ℝ) ≤ |(m : ℝ)| * |(n : ℝ)| := by nlinarith
            nlinarith
      linarith
    refine ⟨?_, hC_ge, ?_⟩
    · intro m n hmn
      by_cases hn : n = 0
      · subst hn
        have hm : m ≠ 0 := hmn.resolve_right (by simp)
        have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast (Int.one_le_abs hm)
        have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
        simp only [Int.cast_zero, mul_zero, zero_pow two_ne_zero, add_zero]
        nlinarith
      · linarith [hC_ge m n hn]
    · have hBsq : 4 * B ^ 2 ≤ A ^ 2 := by
        have := sq_le_sq' (by linarith : -A ≤ 2 * B) hB_hi
        nlinarith
      nlinarith
  · -- Part 4: Existence of Gauss-reduced SL_2(Z)-equivalent basis via minimum + extended GCD
    intro A B C hA hD
    let Q (m n : ℤ) : ℝ := A * (m : ℝ) ^ 2 + 2 * B * (m : ℝ) * (n : ℝ) + C * (n : ℝ) ^ 2
    have hD_pos : 0 < A * C - B ^ 2 := hD
    have hQ_pos : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → 0 < Q m n := by
      intro m n hmn
      have hcomp : A * Q m n = (A * (m : ℝ) + B * (n : ℝ)) ^ 2 + (A * C - B ^ 2) * (n : ℝ) ^ 2 := by
        dsimp [Q]; ring
      have hAQ : 0 < A * Q m n := by
        rw [hcomp]
        by_cases hn : n = 0
        · subst hn
          have hm : m ≠ 0 := hmn.resolve_right (by simp)
          have hmr : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
          simp only [Int.cast_zero, mul_zero, add_zero, zero_pow two_ne_zero]
          exact sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hA) hmr)
        · have hnr : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
          have : 0 < (A * C - B ^ 2) * (n : ℝ) ^ 2 := mul_pos hD (sq_pos_of_ne_zero hnr)
          linarith [sq_nonneg (A * (m : ℝ) + B * (n : ℝ))]
      nlinarith
    -- Discreteness: for any R ≥ 0, {p : ℤ × ℤ | Q p.1 p.2 ≤ A} is finite!
    have hfin : {p : ℤ × ℤ | Q p.1 p.2 ≤ A}.Finite := by
      let Rn : ℕ := Nat.ceil (A ^ 2 / (A * C - B ^ 2))
      let Rm : ℕ := Nat.ceil (Real.sqrt (A ^ 2) / A + |B| * (Rn : ℝ) / A)
      refine ((Set.finite_Icc (-(Rm : ℤ)) Rm).prod (Set.finite_Icc (-(Rn : ℤ)) Rn)).subset ?_
      rintro ⟨m, n⟩ hQle
      have hcomp : A * Q m n = (A * (m : ℝ) + B * (n : ℝ)) ^ 2 + (A * C - B ^ 2) * (n : ℝ) ^ 2 := by
        dsimp [Q]; ring
      have hQle' : Q m n ≤ A := hQle
      have hnsq : (n : ℝ) ^ 2 ≤ (Rn : ℝ) := by
        calc (n : ℝ) ^ 2 ≤ A ^ 2 / (A * C - B ^ 2) := by
              rw [le_div_iff₀ hD]; nlinarith [sq_nonneg (A * (m : ℝ) + B * (n : ℝ))]
          _ ≤ (Rn : ℝ) := Nat.le_ceil _
      have hn_abs : |(n : ℝ)| ≤ (Rn : ℝ) := by
        have : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by
          have : n.natAbs ≤ n.natAbs * n.natAbs := Nat.le_mul_self _
          have : (n.natAbs : ℝ) ≤ ((n.natAbs * n.natAbs : ℕ) : ℝ) := by exact_mod_cast this
          simpa [sq] using this
        have h1 : |(n : ℝ)| = (n.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h1]
        have h2 : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by rw [← h1, sq_abs]
        linarith
      have hn_mem : n ∈ Set.Icc (-(Rn : ℤ)) Rn := by
        have h1 : |(n : ℝ)| ≤ (Rn : ℝ) := hn_abs
        have h2 : |n| ≤ (Rn : ℤ) := by exact_mod_cast h1
        exact abs_le.mp h2
      have ham_sq : (A * (m : ℝ) + B * (n : ℝ)) ^ 2 ≤ A ^ 2 := by
        nlinarith [sq_nonneg (n : ℝ), mul_nonneg (le_of_lt hD) (sq_nonneg (n : ℝ))]
      have ham_abs : |A * (m : ℝ) + B * (n : ℝ)| ≤ A := by
        have := sq_le_sq.mp ham_sq
        simpa [abs_of_pos hA] using this
      have hm_abs : |(m : ℝ)| ≤ (Rm : ℝ) := by
        have h1 : A * |(m : ℝ)| ≤ A + |B| * (Rn : ℝ) := by
          have htri : |A * (m : ℝ)| ≤ |A * (m : ℝ) + B * (n : ℝ)| + |B * (n : ℝ)| := by
            calc |A * (m : ℝ)| = |(A * (m : ℝ) + B * (n : ℝ)) - B * (n : ℝ)| := by ring_nf
              _ ≤ |A * (m : ℝ) + B * (n : ℝ)| + |B * (n : ℝ)| := abs_sub _ _
          rw [abs_mul, abs_of_pos hA, abs_mul] at htri
          nlinarith [abs_nonneg B]
        calc |(m : ℝ)| ≤ (A + |B| * (Rn : ℝ)) / A := by
              rw [le_div_iff₀ hA]; linarith
          _ = Real.sqrt (A ^ 2) / A + |B| * (Rn : ℝ) / A := by
              rw [Real.sqrt_sq (le_of_lt hA)]; ring
          _ ≤ (Rm : ℝ) := Nat.le_ceil _
      have hm_mem : m ∈ Set.Icc (-(Rm : ℤ)) Rm := by
        have : |m| ≤ (Rm : ℤ) := by exact_mod_cast hm_abs
        exact abs_le.mp this
      exact ⟨hm_mem, hn_mem⟩
    -- Pick nonzero (p, r) in the finite nonempty set minimizing Q!
    let S : Set (ℤ × ℤ) := {x | (x.1 ≠ 0 ∨ x.2 ≠ 0) ∧ Q x.1 x.2 ≤ A}
    have hS_fin : S.Finite := hfin.subset (fun _ h => h.2)
    have hS_ne : hS_fin.toFinset.Nonempty := by
      refine ⟨(1, 0), ?_⟩
      rw [Set.Finite.mem_toFinset]
      exact ⟨Or.inl one_ne_zero, by simp [Q]⟩
    obtain ⟨⟨p, r⟩, hpr_mem, hpr_min⟩ := hS_fin.toFinset.exists_min_image (fun x => Q x.1 x.2) hS_ne
    rw [Set.Finite.mem_toFinset] at hpr_mem
    have hpr_ne : p ≠ 0 ∨ r ≠ 0 := hpr_mem.1
    have hmin_all : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → Q p r ≤ Q m n := by
      intro m n hmn
      by_cases hle : Q m n ≤ A
      · exact hpr_min (m, n) (hS_fin.mem_toFinset.mpr ⟨hmn, hle⟩)
      · linarith [hpr_mem.2]
    -- gcd(p, r) = 1 because otherwise dividing by d strictly shrinks Q!
    have hgcd1 : Int.gcd p r = 1 := by
      set g : ℤ := (Int.gcd p r : ℤ) with hg_def
      have hg_pos : 0 < g := by rw [hg_def]; exact_mod_cast (Int.gcd_pos_iff.mpr hpr_ne)
      have hgp : g * (p / g) = p := Int.mul_ediv_cancel' (Int.gcd_dvd_left p r)
      have hgr : g * (r / g) = r := Int.mul_ediv_cancel' (Int.gcd_dvd_right p r)
      have hpr'_ne : p / g ≠ 0 ∨ r / g ≠ 0 := by
        by_contra h
        push Not at h
        have hp0 : p = 0 := by rw [← hgp, h.1, mul_zero]
        have hr0 : r = 0 := by rw [← hgr, h.2, mul_zero]
        exact hpr_ne.elim (fun h1 => h1 hp0) (fun h2 => h2 hr0)
      have hscale : Q p r = (g : ℝ) ^ 2 * Q (p / g) (r / g) := by
        dsimp [Q]
        have hpr1 : (p : ℝ) = (g : ℝ) * ((p / g : ℤ) : ℝ) := by exact_mod_cast hgp.symm
        have hpr2 : (r : ℝ) = (g : ℝ) * ((r / g : ℤ) : ℝ) := by exact_mod_cast hgr.symm
        rw [hpr1, hpr2]; ring
      have hle := hmin_all (p / g) (r / g) hpr'_ne
      have hpos' := hQ_pos (p / g) (r / g) hpr'_ne
      have hgsq : (g : ℝ) ^ 2 ≤ 1 := by nlinarith
      have hg1 : g = 1 := by
        have : g ^ 2 ≤ 1 := by exact_mod_cast hgsq
        nlinarith
      rw [hg_def] at hg1
      exact_mod_cast hg1
    -- Extend (p, r) to SL_2(ℤ) via Bézout!
    have hbez : p * Int.gcdA p r + r * Int.gcdB p r = 1 := by
      have := (Int.gcd_eq_gcd_ab p r).symm
      rw [hgcd1] at this
      simpa using this
    let q0 : ℤ := -Int.gcdB p r
    let s0 : ℤ := Int.gcdA p r
    have hdet0 : p * s0 - q0 * r = 1 := by dsimp [q0, s0]; linarith
    -- Shift (q0, s0) by -k*(p, r) where k = ⌊B0/A' + 1/2⌋ to ensure |2 B'| ≤ A'!
    let A' : ℝ := Q p r
    have hA'_pos : 0 < A' := hQ_pos p r hpr_ne
    let B0 : ℝ := A * (p : ℝ) * (q0 : ℝ) + B * ((p : ℝ) * (s0 : ℝ) + (q0 : ℝ) * (r : ℝ)) + C * (r : ℝ) * (s0 : ℝ)
    let k : ℤ := ⌊B0 / A' + 1 / 2⌋
    refine ⟨p, q0 - k * p, r, s0 - k * r, ?_, ?_⟩
    · have : p * (s0 - k * r) - (q0 - k * p) * r = p * s0 - q0 * r := by ring
      rw [this, hdet0]
    · dsimp only
      let B' : ℝ := A * (p : ℝ) * ((q0 - k * p : ℤ) : ℝ) +
        B * ((p : ℝ) * ((s0 - k * r : ℤ) : ℝ) + ((q0 - k * p : ℤ) : ℝ) * (r : ℝ)) +
        C * (r : ℝ) * ((s0 - k * r : ℤ) : ℝ)
      let C' : ℝ := Q (q0 - k * p) (s0 - k * r)
      have hB'_eq : B' = B0 - (k : ℝ) * A' := by
        dsimp [B', B0, A', Q]
        push_cast
        ring
      have hB'_abs : 2 * |B'| ≤ A' := by
        have hk_lo : (k : ℝ) ≤ B0 / A' + 1 / 2 := Int.floor_le _
        have hk_hi : B0 / A' + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
        suffices h : |B0 - (k : ℝ) * A'| ≤ A' / 2 by rw [hB'_eq]; linarith
        rw [abs_le]
        constructor
        · have : (k : ℝ) * A' ≤ B0 + A' / 2 := by
            have := (mul_le_mul_iff_of_pos_right hA'_pos).mpr hk_lo
            field_simp [ne_of_gt hA'_pos] at this
            linarith
          linarith
        · have : B0 - A' / 2 ≤ (k : ℝ) * A' := by
            have := (mul_le_mul_iff_of_pos_right hA'_pos).mpr (le_of_lt hk_hi)
            field_simp [ne_of_gt hA'_pos] at this
            linarith
          linarith
      have hqs_ne : q0 - k * p ≠ 0 ∨ s0 - k * r ≠ 0 := by
        by_contra h
        push Not at h
        have : p * (s0 - k * r) - (q0 - k * p) * r = 1 := by linarith
        rw [h.1, h.2] at this
        norm_num at this
      have hAC' : A' ≤ C' := hmin_all (q0 - k * p) (s0 - k * r) hqs_ne
      have hdisc : A' * C' - B' ^ 2 = A * C - B ^ 2 := by
        have hd : ((p * (s0 - k * r) - (q0 - k * p) * r : ℤ) : ℝ) = 1 := by
          have : p * (s0 - k * r) - (q0 - k * p) * r = 1 := by linarith
          exact_mod_cast this
        have hident : A' * C' - B' ^ 2 =
            (((p * (s0 - k * r) - (q0 - k * p) * r : ℤ) : ℝ)) ^ 2 * (A * C - B ^ 2) := by
          dsimp [A', B', C', Q]
          push_cast
          ring
        rw [hident, hd]
        ring
      exact ⟨hA'_pos, hAC', hB'_abs, hdisc, hmin_all⟩
