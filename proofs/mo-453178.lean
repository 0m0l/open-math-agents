import OMAStatements.S_mo_453178

private lemma abs_eq_one_of_bounded (G : Subgroup ℝˣ) (M : ℝ)
    (hM : ∀ g : G, |((g : ℝˣ) : ℝ)| ≤ M) (g : G) :
    |((g : ℝˣ) : ℝ)| = 1 := by
  by_contra hne
  have hpos : 0 < |((g : ℝˣ) : ℝ)| := abs_pos.mpr g.1.ne_zero
  have hgt : ∃ y : G, 1 < |((y : ℝˣ) : ℝ)| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨g⁻¹, ?_⟩
      have hinv : ((g⁻¹ : G) : ℝˣ) = (g : ℝˣ)⁻¹ := rfl
      rw [hinv, Units.val_inv_eq_inv_val, abs_inv]
      exact one_lt_inv_iff₀.mpr ⟨hpos, hlt⟩
    · exact ⟨g, hgt⟩
  rcases hgt with ⟨y, hy⟩
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (|((y : ℝˣ) : ℝ)| - 1) ≤ |((y : ℝˣ) : ℝ)| ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [pow_succ]
      have hd : 0 ≤ |((y : ℝˣ) : ℝ)| - 1 := by linarith
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [mul_nonneg hk hd]
  obtain ⟨n, hn⟩ := exists_nat_gt ((M - 1) / (|((y : ℝˣ) : ℝ)| - 1))
  have hle := hM (y ^ n)
  have hpow : |(((y ^ n : G) : ℝˣ) : ℝ)| = |((y : ℝˣ) : ℝ)| ^ n := by
    simp [abs_pow]
  rw [hpow] at hle
  have hd : 0 < |((y : ℝˣ) : ℝ)| - 1 := by linarith
  have hgt' : M < 1 + (n : ℝ) * (|((y : ℝˣ) : ℝ)| - 1) := by
    have := (div_lt_iff₀ hd).mp hn
    linarith
  linarith [hbern n]

theorem OMA.solution : type_of% @OMA.S_mo_453178.main := by
  intro G ⟨H, ⟨p, hp⟩, hHG, hcomp⟩
  by_cases hp0 : p = 0
  · refine ⟨0, fun x => ?_⟩
    simp only [Polynomial.eval_zero, iff_true]
    exact hHG ((hp x).mpr (by simp [hp0]))
  · have hH_abs : ∀ h : ℝˣ, h ∈ H → |(h : ℝ)| = 1 := by
      intro h hh
      by_contra hne
      have hpos : 0 < |(h : ℝ)| := abs_pos.mpr h.ne_zero
      have hgt : ∃ y : ℝˣ, y ∈ H ∧ 1 < |(y : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨h⁻¹, H.inv_mem hh, ?_⟩
          rw [Units.val_inv_eq_inv_val, abs_inv]
          exact one_lt_inv_iff₀.mpr ⟨hpos, hlt⟩
        · exact ⟨h, hh, hgt⟩
      rcases hgt with ⟨y, hyH, hy1⟩
      have hinj : Function.Injective (fun n : ℕ => ((y ^ n : ℝˣ) : ℝ)) := by
        intro m n hmn
        have h1 : |(y : ℝ)| ^ m = |(y : ℝ)| ^ n := by
          have := congrArg abs hmn
          simpa [abs_pow] using this
        exact StrictMono.injective (pow_right_strictMono₀ hy1) h1
      have hroots : ∀ n : ℕ, ((y ^ n : ℝˣ) : ℝ) ∈ p.roots.toFinset := by
        intro n
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
        exact (hp (y ^ n)).mp (H.pow_mem hyH n)
      have hinf : Set.Infinite (Set.range (fun n : ℕ => ((y ^ n : ℝˣ) : ℝ))) :=
        Set.infinite_range_of_injective hinj
      exact hinf (p.roots.toFinset.finite_toSet.subset (by rintro _ ⟨n, rfl⟩; exact hroots n))
    let f : G → ℝ := fun g => |((g : ℝˣ) : ℝ)|
    have hf_cont : Continuous f := by
      exact continuous_abs.comp (Units.continuous_val.comp continuous_subtype_val)
    have hf_resp : ∀ a b : G, (QuotientGroup.leftRel (H.subgroupOf G)) a b → f a = f b := by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab
      have hmem : ((a⁻¹ * b : G) : ℝˣ) ∈ H := hab
      have habs1 := hH_abs _ hmem
      have h1 : |((a : ℝˣ) : ℝ)|⁻¹ * |((b : ℝˣ) : ℝ)| = 1 := by
        simpa [f, abs_mul, Units.val_inv_eq_inv_val, abs_inv] using habs1
      have ha0 : |((a : ℝˣ) : ℝ)| ≠ 0 := abs_ne_zero.mpr a.1.ne_zero
      calc f a = |((a : ℝˣ) : ℝ)| * 1 := (mul_one _).symm
        _ = |((a : ℝˣ) : ℝ)| * (|((a : ℝˣ) : ℝ)|⁻¹ * |((b : ℝˣ) : ℝ)|) := by rw [h1]
        _ = |((b : ℝˣ) : ℝ)| := by field_simp [ha0]
    let f' : G ⧸ H.subgroupOf G → ℝ := Quotient.lift f hf_resp
    have hf'_cont : Continuous f' := hf_cont.quotient_lift hf_resp
    have hbdd : BddAbove (Set.range f') :=
      (isCompact_range hf'_cont).bddAbove
    rcases hbdd with ⟨M, hM⟩
    have hG_abs : ∀ g : G, |((g : ℝˣ) : ℝ)| = 1 := by
      refine abs_eq_one_of_bounded G M (fun g => ?_)
      exact hM ⟨QuotientGroup.mk g, rfl⟩
    by_cases hneg : (-1 : ℝˣ) ∈ G
    · refine ⟨Polynomial.X ^ 2 - 1, fun x => ?_⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      constructor
      · intro hx
        have h1 := hG_abs ⟨x, hx⟩
        have hsq : (x : ℝ) ^ 2 = 1 := by
          rw [← sq_abs, h1, one_pow]
        linarith
      · intro hsq
        have h1 : (x : ℝ) = 1 ∨ (x : ℝ) = -1 := by
          have : ((x : ℝ) - 1) * ((x : ℝ) + 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
        rcases h1 with h1 | h1
        · have hx1 : x = 1 := Units.ext h1
          rw [hx1]
          exact G.one_mem
        · have hx1 : x = -1 := Units.ext h1
          rw [hx1]
          exact hneg
    · refine ⟨Polynomial.X - 1, fun x => ?_⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      constructor
      · intro hx
        have h1 := hG_abs ⟨x, hx⟩
        rcases eq_or_eq_neg_of_abs_eq h1 with h | h
        · linarith
        · exfalso
          exact hneg (by rwa [show (-1 : ℝˣ) = x from Units.ext h.symm])
      · intro h1
        have hx1 : x = 1 := Units.ext (by simpa [sub_eq_zero] using h1)
        rw [hx1]
        exact G.one_mem
