import OMAStatements.S_mo_344844

/-- The infimum over all positive powers is the smoothing of the scaled-power seminorm. -/
private theorem spectral_nonarchimedean {R : Type} [CommRing R] (A₀ : Subring R) (π : Rˣ)
    (hπ : (π : R) ∈ A₀)
    (hexhaust : ∀ x : R, ∃ k : ℕ, (↑(π ^ (k : ℤ)) : R) * x ∈ A₀) :
    IsNonarchimedean (fun x : R => sInf {r : ℝ | ∃ (m : ℕ+) (k : ℤ),
      (↑(π ^ k) : R) * x ^ (m : ℕ) ∈ A₀ ∧ r = Real.exp ((k : ℝ) / (m : ℝ))}) := by
  let S (x : R) : Set ℝ := {r | ∃ k : ℤ, (↑(π ^ k) : R) * x ∈ A₀ ∧ r = Real.exp k}
  let g (x : R) : ℝ := sInf (S x)
  have hne (x : R) : (S x).Nonempty := by
    obtain ⟨k, hk⟩ := hexhaust x
    exact ⟨_, (k : ℤ), hk, rfl⟩
  have hpos {x : R} {r : ℝ} (hr : r ∈ S x) : 0 ≤ r := by
    obtain ⟨k, _, rfl⟩ := hr
    exact (Real.exp_pos k).le
  have hbdd (x : R) : BddBelow (S x) := ⟨0, fun _ hr => hpos hr⟩
  have hglb (x : R) : IsGLB (S x) (g x) := isGLB_csInf (hne x) (hbdd x)
  have hg_nonneg (x : R) : 0 ≤ g x := (hglb x).2 fun _ hr => hpos hr
  have hg_le (x : R) (k : ℤ) (hk : (↑(π ^ k) : R) * x ∈ A₀) : g x ≤ Real.exp k :=
    (hglb x).1 ⟨k, hk, rfl⟩
  have hg_zero : g 0 = 0 := by
    refine le_antisymm (le_of_forall_gt fun ε hε => ?_) (hg_nonneg 0)
    obtain ⟨k, hk⟩ := exists_int_lt (Real.log ε)
    calc
      g 0 ≤ Real.exp k := hg_le 0 k (by simp)
      _ < ε := (Real.exp_lt_exp.mpr hk).trans_eq (Real.exp_log hε)
  have hg_neg (x : R) : g (-x) = g x := by
    have hS : S (-x) = S x := by
      ext r
      simp [S]
    exact congrArg sInf hS
  have hscale {x : R} {i j : ℤ} (hij : i ≤ j)
      (hi : (↑(π ^ i) : R) * x ∈ A₀) : (↑(π ^ j) : R) * x ∈ A₀ := by
    have he : i + ((j - i).toNat : ℤ) = j := by omega
    rw [← he, zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, mul_right_comm]
    exact A₀.mul_mem hi (A₀.pow_mem hπ _)
  have hg_add : IsNonarchimedean g := by
    intro x y
    change g (x + y) ≤ max (g x) (g y)
    refine le_of_forall_gt fun r hr => ?_
    obtain ⟨_, ⟨i, hi, rfl⟩, hir⟩ :=
      (csInf_lt_iff (hbdd x) (hne x)).mp ((le_max_left (g x) (g y)).trans_lt hr)
    obtain ⟨_, ⟨j, hj, rfl⟩, hjr⟩ :=
      (csInf_lt_iff (hbdd y) (hne y)).mp ((le_max_right (g x) (g y)).trans_lt hr)
    have hmem : (↑(π ^ max i j) : R) * (x + y) ∈ A₀ := by
      rw [mul_add]
      exact A₀.add_mem (hscale (le_max_left i j) hi) (hscale (le_max_right i j) hj)
    apply (hg_le _ _ hmem).trans_lt
    rcases le_total i j with hij | hji
    · rwa [max_eq_right hij]
    · rwa [max_eq_left hji]
  have hg_mul (x y : R) : g (x * y) ≤ g x * g y := by
    apply ((hglb x).mul_right (hg_nonneg y)).2
    rintro _ ⟨u, hu, rfl⟩
    apply ((hglb y).mul_left (hpos hu)).2
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hu
    obtain ⟨j, hj, rfl⟩ := hv
    change g (x * y) ≤ Real.exp i * Real.exp j
    rw [← Real.exp_add, ← Int.cast_add]
    apply hg_le
    rw [zpow_add, Units.val_mul, mul_mul_mul_comm]
    exact A₀.mul_mem hi hj
  let μ : RingSeminorm R :=
    { toFun := g
      map_zero' := hg_zero
      neg' := hg_neg
      add_le' := fun _ _ => hg_add.add_le hg_nonneg
      mul_le' := hg_mul }
  have hμ_one : μ 1 ≤ 1 := by
    change g 1 ≤ 1
    simpa using hg_le 1 0 (by simp)
  have hsmoothed : IsNonarchimedean (smoothingFun μ) :=
    isNonarchimedean_smoothingFun μ hμ_one hg_add
  let U (x : R) (m : ℕ+) : Set ℝ := {r | ∃ k : ℤ,
    (↑(π ^ k) : R) * x ^ (m : ℕ) ∈ A₀ ∧ r = Real.exp ((k : ℝ) / (m : ℝ))}
  let T (x : R) : Set ℝ := {r | ∃ m : ℕ+, r ∈ U x m}
  -- Taking an m-th root commutes with the infimum of the admissible values.
  have hroot_inf (x : R) (m : ℕ+) :
      g (x ^ (m : ℕ)) ^ (1 / (m : ℝ)) = sInf (U x m) := by
    have hm : 0 ≤ (1 / (m : ℝ)) := by positivity
    have hexp (k : ℤ) : Real.exp k ^ (1 / (m : ℝ)) = Real.exp ((k : ℝ) / (m : ℝ)) := by
      simp only [← Real.exp_mul, div_eq_mul_inv, one_mul]
    calc
      _ = sInf ((fun r : ℝ => r ^ (1 / (m : ℝ))) '' S (x ^ (m : ℕ))) :=
        MonotoneOn.map_csInf_of_continuousWithinAt
          (Real.continuous_rpow_const hm).continuousAt.continuousWithinAt
          (fun _ ha _ _ hab => Real.rpow_le_rpow (hpos ha) hab hm) (hne _) (hbdd _)
      _ = _ := by
        congr 1
        ext r
        constructor
        · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
          exact ⟨k, hk, hexp k⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨_, ⟨k, hk, rfl⟩, hexp k⟩
  have hU_ne (x : R) (m : ℕ+) : (U x m).Nonempty := by
    obtain ⟨_, ⟨k, hk, _⟩⟩ := hne (x ^ (m : ℕ))
    exact ⟨_, k, hk, rfl⟩
  have hU_pos {x : R} {m : ℕ+} {r : ℝ} (hr : r ∈ U x m) : 0 ≤ r := by
    obtain ⟨k, _, rfl⟩ := hr
    exact (Real.exp_pos _).le
  have heq : (fun x => sInf (T x)) = smoothingFun μ := by
    funext x
    have hT_ne : (T x).Nonempty := by
      obtain ⟨r, hr⟩ := hU_ne x 1
      exact ⟨r, 1, hr⟩
    have hT_bdd : BddBelow (T x) := ⟨0, by rintro _ ⟨m, hr⟩; exact hU_pos hr⟩
    apply le_antisymm
    · apply le_ciInf
      intro m
      change sInf (T x) ≤ g (x ^ (m : ℕ)) ^ (1 / (m : ℝ))
      rw [hroot_inf]
      exact le_csInf (hU_ne x m) fun r hr => csInf_le hT_bdd ⟨m, hr⟩
    · apply le_csInf hT_ne
      rintro r ⟨m, hr⟩
      refine (ciInf_le (smoothingSeminormSeq_bddBelow μ x) m).trans ?_
      change g (x ^ (m : ℕ)) ^ (1 / (m : ℝ)) ≤ r
      rw [hroot_inf]
      exact csInf_le ⟨0, fun _ hs => hU_pos hs⟩ hr
  change IsNonarchimedean (fun x => sInf (T x))
  rwa [heq]

theorem OMA.solution : type_of% @OMA.S_mo_344844.main := by
  intro R _ A₀ π hπ hexhaust hsep
  dsimp only
  constructor
  · exact spectral_nonarchimedean A₀ π hπ hexhaust
  · -- Every uniformizer multiple of a nilpotent is itself nilpotent.
    rintro ⟨x, hx, ⟨m, hm⟩⟩ ⟨B, ⟨N, hbound⟩, hroot⟩
    apply hx
    apply hsep
    intro k
    let j : ℤ := -(k : ℤ) - N
    have hj : (↑(π ^ j) : R) * x ∈ B := by
      apply hroot _ (m + 1) (Nat.succ_pos m)
      rw [mul_pow, pow_succ x m, hm, zero_mul, mul_zero]
      exact B.zero_mem
    have h := hbound _ hj
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add,
      show (N : ℤ) + j = -(k : ℤ) by dsimp [j]; ring] at h
    exact h
