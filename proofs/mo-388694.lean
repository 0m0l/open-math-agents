import OMAStatements.S_mo_388694

open OMA.S_mo_388694

namespace OMA.P_mo_388694

lemma iteratedDeriv_add_apply (f : ℝ → ℝ) (m r : ℕ) :
    iteratedDeriv m (iteratedDeriv r f) = iteratedDeriv (m + r) f := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply]

lemma exists_taylor_lagrange {f : ℝ → ℝ} {n : ℕ}
    (hf : ∀ j : ℕ, j < n + 1 → Differentiable ℝ (iteratedDeriv j f))
    (x₀ t : ℝ) :
    ∃ ξ : ℝ,
      f (x₀ + t) - ∑ k ∈ Finset.range (n + 1), (Nat.factorial k : ℝ)⁻¹ * t ^ k * iteratedDeriv k f x₀ =
        iteratedDeriv (n + 1) f ξ * t ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  by_cases ht : t = 0
  · subst ht
    refine ⟨x₀, ?_⟩
    rw [add_zero, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [zero_pow hk]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.zero_lt_succ n)) h
  · set x := x₀ + t
    have hx : x₀ ≠ x := fun h => ht (by linarith)
    set s := Set.uIcc x₀ x
    have hs : UniqueDiffOn ℝ s := uniqueDiffOn_uIcc hx
    have hcf : ContDiff ℝ (n : ℕ∞) f :=
      contDiff_of_differentiable_iteratedDeriv fun m hm =>
        hf m (Nat.lt_succ_of_le (by exact_mod_cast hm))
    have hcf' : ContDiff ℝ n f := by simpa using hcf
    have heq_within : ∀ k ≤ n, ∀ y ∈ s, iteratedDerivWithin k f s y = iteratedDeriv k f y := by
      intro k hk y hy
      have hck : ContDiff ℝ k f := hcf'.of_le (by exact_mod_cast hk)
      exact iteratedDerivWithin_eq_iteratedDeriv hs hck.contDiffAt hy
    have hf_diff : DifferentiableOn ℝ (iteratedDerivWithin n f s) (Set.uIoo x₀ x) := by
      refine (hf n (Nat.lt_succ_self n)).differentiableOn.congr fun y hy => ?_
      exact heq_within n le_rfl y (Set.Ioo_subset_Icc_self hy)
    obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange hx hcf'.contDiffOn hf_diff
    refine ⟨ξ, ?_⟩
    have htaylor : taylorWithinEval f n s x₀ x =
        ∑ k ∈ Finset.range (n + 1), (Nat.factorial k : ℝ)⁻¹ * t ^ k * iteratedDeriv k f x₀ := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [smul_eq_mul, heq_within k hkn x₀ Set.left_mem_uIcc]
      have hsub : x - x₀ = t := by simp [x]
      rw [hsub]
    have hnhds : s ∈ nhds ξ :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hξ) Set.Ioo_subset_Icc_self
    have hev : iteratedDerivWithin n f s =ᶠ[nhds ξ] iteratedDeriv n f :=
      Filter.eventuallyEq_iff_exists_mem.2
        ⟨Set.uIoo x₀ x, isOpen_Ioo.mem_nhds hξ, fun y hy =>
          heq_within n le_rfl y (Set.Ioo_subset_Icc_self hy)⟩
    have hderiv_eq : iteratedDerivWithin (n + 1) f s ξ = iteratedDeriv (n + 1) f ξ := by
      rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds hnhds, hev.deriv_eq, iteratedDeriv_succ]
    rw [htaylor, hderiv_eq] at hrem
    have hsub : x - x₀ = t := by simp [x]
    simpa [x, hsub] using hrem

lemma bddAbove_iteratedDeriv {p : ℕ} {f : ℝ → ℝ}
    (hf : ∀ j : ℕ, j < p → Differentiable ℝ (iteratedDeriv j f))
    (h0 : BddAbove (Set.range fun x : ℝ => |f x|))
    (hp : BddAbove (Set.range fun x : ℝ => |iteratedDeriv p f x|))
    {k : ℕ} (hkp : k ≤ p) :
    BddAbove (Set.range fun x : ℝ => |iteratedDeriv k f x|) := by
  rcases eq_or_lt_of_le hkp with rfl | hlt
  · exact hp
  · rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le k) hlt)) with
      ⟨n, rfl⟩
    obtain ⟨C₀, hC₀⟩ := h0
    obtain ⟨Cₚ, hCₚ⟩ := hp
    have hC₀_le : ∀ x : ℝ, |f x| ≤ C₀ := fun x => hC₀ ⟨x, rfl⟩
    have hCₚ_le : ∀ x : ℝ, |iteratedDeriv (n + 1) f x| ≤ Cₚ := fun x => hCₚ ⟨x, rfl⟩
    have hC₀_nonneg : 0 ≤ C₀ := le_trans (abs_nonneg (f 0)) (hC₀_le 0)
    have hCₚ_nonneg : 0 ≤ Cₚ := le_trans (abs_nonneg (iteratedDeriv (n + 1) f 0)) (hCₚ_le 0)
    set s : Finset ℕ := Finset.range (n + 1)
    set v : ℕ → ℝ := fun m => (m : ℝ)
    have hvs : Set.InjOn v s := Nat.cast_injective.injOn
    set B : ℝ := C₀ + Cₚ * ((n + 1 : ℝ) ^ (n + 1)) / (Nat.factorial (n + 1) : ℝ)
    have hB_nonneg : 0 ≤ B := by positivity
    refine ⟨(Nat.factorial k : ℝ) * ∑ m ∈ s, B * |(Lagrange.basis s v m).coeff k|, ?_⟩
    rintro _ ⟨x, rfl⟩
    let P : Polynomial ℝ :=
      ∑ j ∈ s, Polynomial.C ((Nat.factorial j : ℝ)⁻¹ * iteratedDeriv j f x) * Polynomial.X ^ j
    have hP_deg_le : P.degree ≤ (n : WithBot ℕ) :=
      (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j hj =>
        (Polynomial.degree_C_mul_X_pow_le j _).trans
          (WithBot.coe_le_coe.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))))
    have hP_deg : P.degree < (s.card : WithBot ℕ) := by
      refine lt_of_le_of_lt hP_deg_le ?_
      rw [show s.card = n + 1 from Finset.card_range (n + 1)]
      exact WithBot.coe_lt_coe.2 (Nat.lt_succ_self n)
    have hP_eval : ∀ m ∈ s, |P.eval (v m)| ≤ B := by
      intro m hm
      have hmn : m < n + 1 := Finset.mem_range.1 hm
      have heval : P.eval (v m) =
          ∑ j ∈ Finset.range (n + 1), (Nat.factorial j : ℝ)⁻¹ * (v m) ^ j * iteratedDeriv j f x := by
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, s]
        refine Finset.sum_congr rfl fun j _ => by ring
      obtain ⟨ξ, hξ⟩ := exists_taylor_lagrange hf x (v m)
      have hrew : P.eval (v m) =
          f (x + v m) - iteratedDeriv (n + 1) f ξ * (v m) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
        linarith [heval, hξ]
      rw [hrew]
      have hvm_nonneg : 0 ≤ v m := Nat.cast_nonneg m
      have hvm_le : v m ≤ (n + 1 : ℝ) := by dsimp [v]; exact_mod_cast le_of_lt hmn
      have hpow_le : (v m) ^ (n + 1) ≤ (n + 1 : ℝ) ^ (n + 1) :=
        pow_le_pow_left₀ hvm_nonneg hvm_le (n + 1)
      have hterm : |iteratedDeriv (n + 1) f ξ * (v m) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)| ≤
          Cₚ * ((n + 1 : ℝ) ^ (n + 1)) / (Nat.factorial (n + 1) : ℝ) := by
        rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hvm_nonneg _),
          abs_of_nonneg (a := (Nat.factorial (n + 1) : ℝ)) (Nat.cast_nonneg _)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul (hCₚ_le ξ) hpow_le (pow_nonneg hvm_nonneg _) hCₚ_nonneg)
          (Nat.cast_nonneg _)
      calc |f (x + v m) - iteratedDeriv (n + 1) f ξ * (v m) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)|
          ≤ |f (x + v m)| + |iteratedDeriv (n + 1) f ξ * (v m) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)| :=
            abs_sub _ _
        _ ≤ C₀ + Cₚ * ((n + 1 : ℝ) ^ (n + 1)) / (Nat.factorial (n + 1) : ℝ) :=
            add_le_add (hC₀_le (x + v m)) hterm
    have hP_interp : P = Lagrange.interpolate s v fun m => P.eval (v m) :=
      Lagrange.eq_interpolate hvs hP_deg
    have hP_coeff_left : P.coeff k = (Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f x := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk.symm]
      · intro hk'
        exact absurd (Finset.mem_range.2 hlt) hk'
    have hP_coeff_right : P.coeff k =
        ∑ m ∈ s, P.eval (v m) * (Lagrange.basis s v m).coeff k := by
      conv_lhs => rw [hP_interp]
      simp [Lagrange.interpolate_apply, Polynomial.coeff_C_mul]
    have hcoeff_bound : |(Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f x| ≤
        ∑ m ∈ s, B * |(Lagrange.basis s v m).coeff k| := by
      rw [← hP_coeff_left, hP_coeff_right]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m hm => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hP_eval m hm) (abs_nonneg _)
    have hk_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    rw [abs_mul, abs_of_pos (inv_pos.2 hk_pos)] at hcoeff_bound
    calc |iteratedDeriv k f x|
        = (Nat.factorial k : ℝ) * ((Nat.factorial k : ℝ)⁻¹ * |iteratedDeriv k f x|) := by field_simp
      _ ≤ (Nat.factorial k : ℝ) * ∑ m ∈ s, B * |(Lagrange.basis s v m).coeff k| :=
          mul_le_mul_of_nonneg_left hcoeff_bound (le_of_lt hk_pos)

lemma M_nonneg (f : ℝ → ℝ) (k : ℕ) : 0 ≤ M f k :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma M_eq_zero_of_le {f : ℝ → ℝ} {j m : ℕ}
    (hbdd : BddAbove (Set.range fun x : ℝ => |iteratedDeriv j f x|))
    (h0 : M f j = 0) (hjm : j ≤ m) : M f m = 0 := by
  have hfj : iteratedDeriv j f = 0 := by
    ext x
    have hle : |iteratedDeriv j f x| ≤ 0 := h0 ▸ le_ciSup hbdd x
    exact abs_nonpos_iff.1 hle
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjm
  have hfm : iteratedDeriv (j + r) f = 0 := by
    rw [add_comm, ← iteratedDeriv_add_apply, hfj]
    ext x
    exact iteratedDeriv_const_zero
  simp [M, hfm]

lemma landau_two {g : ℝ → ℝ}
    (hg0 : Differentiable ℝ g) (hg1 : Differentiable ℝ (deriv g))
    (h0 : BddAbove (Set.range fun x : ℝ => |g x|))
    (h2 : BddAbove (Set.range fun x : ℝ => |iteratedDeriv 2 g x|)) :
    M g 1 ^ 2 ≤ 2 * M g 0 * M g 2 := by
  have hg : ∀ j < 2, Differentiable ℝ (iteratedDeriv j g) := by
    intro j hj
    interval_cases j
    · simpa using hg0
    · simpa using hg1
  have hstep : ∀ h : ℝ, 0 < h → M g 1 ≤ M g 0 / h + M g 2 * h / 2 := by
    intro h hh
    refine ciSup_le fun x => ?_
    obtain ⟨ξ₁, hξ₁⟩ := exists_taylor_lagrange (n := 1) hg x h
    obtain ⟨ξ₂, hξ₂⟩ := exists_taylor_lagrange (n := 1) hg x (-h)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one, one_mul, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one] at hξ₁ hξ₂
    have hfact2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [hfact2] at hξ₁ hξ₂
    have h2h : 2 * h * deriv g x =
        (g (x + h) - g (x + -h)) - (iteratedDeriv 2 g ξ₁ - iteratedDeriv 2 g ξ₂) * h ^ 2 / 2 := by
      linarith
    have hbound : 2 * h * |deriv g x| ≤ 2 * M g 0 + M g 2 * h ^ 2 := by
      have h1 : |g (x + h)| ≤ M g 0 := by simpa [M] using le_ciSup h0 (x + h)
      have h2' : |g (x + -h)| ≤ M g 0 := by simpa [M] using le_ciSup h0 (x + -h)
      have h3 : |iteratedDeriv 2 g ξ₁| ≤ M g 2 := le_ciSup h2 ξ₁
      have h4 : |iteratedDeriv 2 g ξ₂| ≤ M g 2 := le_ciSup h2 ξ₂
      have habs : |2 * h * deriv g x| = 2 * h * |deriv g x| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * h)]
      rw [← habs, h2h]
      have htri1 : |(g (x + h) - g (x + -h)) -
          (iteratedDeriv 2 g ξ₁ - iteratedDeriv 2 g ξ₂) * h ^ 2 / 2| ≤
          |g (x + h) - g (x + -h)| +
          |(iteratedDeriv 2 g ξ₁ - iteratedDeriv 2 g ξ₂) * h ^ 2 / 2| := abs_sub _ _
      have htri2 : |g (x + h) - g (x + -h)| ≤ |g (x + h)| + |g (x + -h)| := abs_sub _ _
      have htri3 : |(iteratedDeriv 2 g ξ₁ - iteratedDeriv 2 g ξ₂) * h ^ 2 / 2| ≤
          (|iteratedDeriv 2 g ξ₁| + |iteratedDeriv 2 g ξ₂|) * h ^ 2 / 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg h), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (abs_sub _ _) (sq_nonneg h)) (by norm_num)
      nlinarith [sq_nonneg h]
    have hdiv : |deriv g x| ≤ M g 0 / h + M g 2 * h / 2 := by
      have hpos : 0 < 2 * h := by linarith
      rw [show M g 0 / h + M g 2 * h / 2 = (2 * M g 0 + M g 2 * h ^ 2) / (2 * h) by
        field_simp]
      exact (le_div_iff₀' hpos).2 hbound
    simpa [iteratedDeriv_one] using hdiv
  have hM1_nn : 0 ≤ M g 1 := M_nonneg g 1
  have hM0_nn : 0 ≤ M g 0 := M_nonneg g 0
  have hM2_nn : 0 ≤ M g 2 := M_nonneg g 2
  rcases eq_or_lt_of_le hM1_nn with hM1_zero | hM1_pos
  · rw [← hM1_zero, zero_pow two_ne_zero]
    positivity
  · rcases eq_or_lt_of_le hM2_nn with hM2_zero | hM2_pos
    · exfalso
      have hh : 0 < (M g 0 + 1) / M g 1 := by positivity
      have hcontra := hstep ((M g 0 + 1) / M g 1) hh
      rw [← hM2_zero, zero_mul, zero_div, add_zero] at hcontra
      have hcalc : M g 0 / ((M g 0 + 1) / M g 1) = M g 0 * M g 1 / (M g 0 + 1) := by field_simp
      rw [hcalc] at hcontra
      have hlt : M g 0 * M g 1 / (M g 0 + 1) < M g 1 := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    · have hh : 0 < M g 1 / M g 2 := div_pos hM1_pos hM2_pos
      have hopt := hstep (M g 1 / M g 2) hh
      have h1 : M g 0 / (M g 1 / M g 2) + M g 2 * (M g 1 / M g 2) / 2 =
          M g 0 * M g 2 / M g 1 + M g 1 / 2 := by
        field_simp
      rw [h1] at hopt
      have h2' : M g 1 / 2 ≤ M g 0 * M g 2 / M g 1 := by linarith
      have h3 := (mul_le_mul_iff_of_pos_right (by linarith : 0 < 2 * M g 1)).2 h2'
      have hL : M g 1 / 2 * (2 * M g 1) = M g 1 ^ 2 := by ring
      have hR : M g 0 * M g 2 / M g 1 * (2 * M g 1) = 2 * M g 0 * M g 2 := by field_simp
      linarith

lemma sum_diff_range (b : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (b (i + 1) - b i) = b k - b 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma sum_diff_shift (b : ℕ → ℝ) (k r : ℕ) :
    ∑ i ∈ Finset.range r, (b (k + i + 1) - b (k + i)) = b (k + r) - b k := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h : k + (m + 1) = k + m + 1 := by omega
    rw [h]
    ring

lemma discrete_convex_bound {p k : ℕ} {b : ℕ → ℝ} (hk1 : 1 ≤ k) (hkp : k < p)
    (hconv : ∀ j : ℕ, 1 ≤ j → j < p → 2 * b j ≤ b (j - 1) + b (j + 1)) :
    (p : ℝ) * b k ≤ ((p : ℝ) - (k : ℝ)) * b 0 + (k : ℝ) * b p := by
  let d : ℕ → ℝ := fun i => b (i + 1) - b i
  have hd_step : ∀ i : ℕ, i + 1 < p → d i ≤ d (i + 1) := by
    intro i hi
    have hc := hconv (i + 1) (by omega) hi
    simp only [Nat.add_sub_cancel] at hc
    dsimp [d]
    linarith
  have hd_mono : ∀ i j : ℕ, i ≤ j → j < p → d i ≤ d j := by
    intro i j hij hjp
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction r with
    | zero => simp
    | succ m ih =>
      have h1 : i + m < p := by omega
      have h2 : i + m + 1 < p := by omega
      exact le_trans (ih (by omega) h1) (hd_step (i + m) h2)
  have hleft : b k - b 0 ≤ (k : ℝ) * d (k - 1) := by
    rw [← sum_diff_range b k]
    calc ∑ i ∈ Finset.range k, d i
        ≤ ∑ _i ∈ Finset.range k, d (k - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : i < k := Finset.mem_range.1 hi
          exact hd_mono i (k - 1) (by omega) (by omega)
      _ = (k : ℝ) * d (k - 1) := by simp
  have hright : ((p - k : ℕ) : ℝ) * d (k - 1) ≤ b p - b k := by
    have hpk : k + (p - k) = p := Nat.add_sub_of_le (le_of_lt hkp)
    conv_rhs => rw [← hpk, ← sum_diff_shift b k (p - k)]
    calc ((p - k : ℕ) : ℝ) * d (k - 1)
        = ∑ _i ∈ Finset.range (p - k), d (k - 1) := by simp
      _ ≤ ∑ i ∈ Finset.range (p - k), d (k + i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hip : i < p - k := Finset.mem_range.1 hi
          exact hd_mono (k - 1) (k + i) (by omega) (by omega)
  have hcast : ((p - k : ℕ) : ℝ) = (p : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hkp)
  rw [hcast] at hright
  have hpk_nn : (0 : ℝ) ≤ (p : ℝ) - (k : ℝ) := by
    have : (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt hkp
    linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : ((p : ℝ) - (k : ℝ)) * (b k - b 0) ≤ ((p : ℝ) - (k : ℝ)) * ((k : ℝ) * d (k - 1)) :=
    mul_le_mul_of_nonneg_left hleft hpk_nn
  have h2 : (k : ℝ) * (((p : ℝ) - (k : ℝ)) * d (k - 1)) ≤ (k : ℝ) * (b p - b k) :=
    mul_le_mul_of_nonneg_left hright hk_nn
  linarith

end OMA.P_mo_388694

theorem OMA.solution : type_of% @OMA.S_mo_388694.main := by
  intro p f hf h0 hp k hk1 hkp
  have hbdd : ∀ j ≤ p, BddAbove (Set.range fun x : ℝ => |iteratedDeriv j f x|) :=
    fun j hjp => OMA.P_mo_388694.bddAbove_iteratedDeriv hf h0 hp hjp
  refine ⟨hbdd k hkp, ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.zero_lt_one) (le_trans hk1 hkp)
  rcases eq_or_lt_of_le hkp with rfl | hlt
  · have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hp_pos
    simp [div_self hk_ne]
  · have hstep : ∀ j : ℕ, 1 ≤ j → j < p → M f j ^ 2 ≤ 2 * M f (j - 1) * M f (j + 1) := by
      intro j hj1 hjp
      let g := iteratedDeriv (j - 1) f
      have hg0 : Differentiable ℝ g := hf (j - 1) (by omega)
      have hg1 : Differentiable ℝ (deriv g) := by
        have hderiv : deriv g = iteratedDeriv j f := by
          dsimp [g]
          rw [← iteratedDeriv_succ, Nat.sub_add_cancel hj1]
        rw [hderiv]
        exact hf j hjp
      have hg_bdd0 : BddAbove (Set.range fun x : ℝ => |g x|) := hbdd (j - 1) (by omega)
      have hg_bdd2 : BddAbove (Set.range fun x : ℝ => |iteratedDeriv 2 g x|) := by
        have h2 : iteratedDeriv 2 g = iteratedDeriv (j + 1) f := by
          dsimp [g]
          rw [OMA.P_mo_388694.iteratedDeriv_add_apply]
          congr 1
          omega
        rw [h2]
        exact hbdd (j + 1) (by omega)
      have hlandau := OMA.P_mo_388694.landau_two hg0 hg1 hg_bdd0 hg_bdd2
      have hMg0 : M g 0 = M f (j - 1) := by simp [M, g]
      have h1 : iteratedDeriv 1 g = iteratedDeriv j f := by
        dsimp [g]
        rw [OMA.P_mo_388694.iteratedDeriv_add_apply]
        congr 1
        omega
      have h2 : iteratedDeriv 2 g = iteratedDeriv (j + 1) f := by
        dsimp [g]
        rw [OMA.P_mo_388694.iteratedDeriv_add_apply]
        congr 1
        omega
      have hMg1 : M g 1 = M f j := by simp [M, h1]
      have hMg2 : M g 2 = M f (j + 1) := by simp [M, h2]
      simpa [hMg0, hMg1, hMg2] using hlandau
    have hrhs_nn : 0 ≤ (2 : ℝ) ^ ((k : ℝ) * ((p : ℝ) - (k : ℝ)) / 2) *
        M f 0 ^ (1 - (k : ℝ) / (p : ℝ)) * M f p ^ ((k : ℝ) / (p : ℝ)) := by
      refine mul_nonneg (mul_nonneg ?_ ?_) ?_
      · exact Real.rpow_nonneg (by norm_num) _
      · exact Real.rpow_nonneg (OMA.P_mo_388694.M_nonneg f 0) _
      · exact Real.rpow_nonneg (OMA.P_mo_388694.M_nonneg f p) _
    rcases eq_or_lt_of_le (OMA.P_mo_388694.M_nonneg f 0) with hM0_zero | hM0_pos
    · have hMk_zero : M f k = 0 :=
        OMA.P_mo_388694.M_eq_zero_of_le (hbdd 0 (Nat.zero_le p)) hM0_zero.symm (Nat.zero_le k)
      rw [hMk_zero]
      exact hrhs_nn
    · rcases eq_or_lt_of_le (OMA.P_mo_388694.M_nonneg f p) with hMp_zero | hMp_pos
      · have hdown : ∀ r : ℕ, r ≤ p - 1 → M f (p - r) = 0 := by
          intro r hr
          induction r with
          | zero => simpa using hMp_zero.symm
          | succ m ih =>
            have hm1 : 1 ≤ p - (m + 1) := by omega
            have hmp : p - (m + 1) < p := by omega
            have hsq := hstep (p - (m + 1)) hm1 hmp
            have hnext : p - (m + 1) + 1 = p - m := by omega
            rw [hnext, ih (by omega), mul_zero] at hsq
            exact sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
        have hMk_zero : M f k = 0 := by
          have hk_eq : p - (p - k) = k := by omega
          rw [← hk_eq]
          exact hdown (p - k) (by omega)
        rw [hMk_zero]
        exact hrhs_nn
      · have hM_pos : ∀ j ≤ p, 0 < M f j := by
          intro j hjp
          rcases eq_or_lt_of_le (OMA.P_mo_388694.M_nonneg f j) with hMj_zero | hMj_pos
          · exfalso
            have := OMA.P_mo_388694.M_eq_zero_of_le (hbdd j hjp) hMj_zero.symm hjp
            linarith
          · exact hMj_pos
        let b : ℕ → ℝ := fun j =>
          Real.log (M f j) - (j : ℝ) * ((p : ℝ) - (j : ℝ)) / 2 * Real.log 2
        have hconv : ∀ j : ℕ, 1 ≤ j → j < p → 2 * b j ≤ b (j - 1) + b (j + 1) := by
          intro j hj1 hjp
          have hsq := hstep j hj1 hjp
          have hlog : Real.log (M f j ^ 2) ≤ Real.log (2 * M f (j - 1) * M f (j + 1)) :=
            Real.log_le_log (sq_pos_of_pos (hM_pos j (le_of_lt hjp))) hsq
          rw [Real.log_pow,
            Real.log_mul (mul_ne_zero (by norm_num) (ne_of_gt (hM_pos (j - 1) (by omega))))
              (ne_of_gt (hM_pos (j + 1) (by omega))),
            Real.log_mul (by norm_num) (ne_of_gt (hM_pos (j - 1) (by omega)))] at hlog
          have hj_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by simpa using Nat.cast_sub hj1
          have hj1_cast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          dsimp [b]
          rw [hj_cast, hj1_cast]
          push_cast at hlog
          linarith
        have hbound := OMA.P_mo_388694.discrete_convex_bound hk1 hlt hconv
        have hb_div : b k ≤ (1 - (k : ℝ) / (p : ℝ)) * b 0 + ((k : ℝ) / (p : ℝ)) * b p := by
          have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
          have h1 : b k ≤ (((p : ℝ) - (k : ℝ)) * b 0 + (k : ℝ) * b p) / (p : ℝ) :=
            (le_div_iff₀' hp_pos).2 hbound
          have h2 : (((p : ℝ) - (k : ℝ)) * b 0 + (k : ℝ) * b p) / (p : ℝ) =
              (1 - (k : ℝ) / (p : ℝ)) * b 0 + ((k : ℝ) / (p : ℝ)) * b p := by
            field_simp
          linarith
        have hb0 : b 0 = Real.log (M f 0) := by simp [b]
        have hbp : b p = Real.log (M f p) := by simp [b]
        rw [hb0, hbp] at hb_div
        have hlog_k : Real.log (M f k) ≤
            (k : ℝ) * ((p : ℝ) - (k : ℝ)) / 2 * Real.log 2 +
            (1 - (k : ℝ) / (p : ℝ)) * Real.log (M f 0) +
            ((k : ℝ) / (p : ℝ)) * Real.log (M f p) := by
          dsimp [b] at hb_div
          linarith
        have hexp := Real.exp_le_exp.2 hlog_k
        rw [Real.exp_log (hM_pos k hkp), Real.exp_add, Real.exp_add] at hexp
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_def_of_pos hM0_pos, Real.rpow_def_of_pos hMp_pos]
        simpa [mul_comm] using hexp
