import OMAStatements.S_mo_307081

open OMA.S_mo_307081

open Asymptotics Filter Finset

lemma esymm_eq_of_psum {σ τ : Type*} [Fintype σ] [Fintype τ] (u : σ → ℂ) (v : τ → ℂ) (n : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ n → ∑ i, u i ^ j = ∑ i, v i ^ j) :
    ∀ k, k ≤ n → (Finset.univ.val.map u).esymm k = (Finset.univ.val.map v).esymm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Multiset.esymm]
    · have eu := congrArg (MvPolynomial.aeval u) (MvPolynomial.mul_esymm_eq_sum σ ℂ k)
      have ev := congrArg (MvPolynomial.aeval v) (MvPolynomial.mul_esymm_eq_sum τ ℂ k)
      simp only [map_mul, map_pow, map_neg, map_one, map_sum, map_natCast,
        MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] at eu ev
      have hs : ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
            (-1 : ℂ) ^ a.1 * (Finset.univ.val.map u).esymm a.1 * ∑ i, u i ^ a.2 =
          ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
            (-1 : ℂ) ^ a.1 * (Finset.univ.val.map v).esymm a.1 * ∑ i, v i ^ a.2 := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
        have h1 : a.1 < k := ha.2
        have h2 : 1 ≤ a.2 := by omega
        have h3 : a.2 ≤ n := by omega
        rw [ih a.1 h1 (by omega), h a.2 h2 h3]
      rw [hs, ← ev] at eu
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      exact mul_left_cancel₀ hk0 eu

lemma finset_eq_of_psum (X Y : Finset ℂ) (hX : ∀ x ∈ X, x ≠ 0) (hY : ∀ y ∈ Y, y ≠ 0)
    (hc : X.card = Y.card)
    (h : ∀ j, 1 ≤ j → j ≤ X.card →
      ∑ x ∈ X, Complex.log x ^ j = ∑ y ∈ Y, Complex.log y ^ j) : X = Y := by
  classical
  set u : X → ℂ := fun x => Complex.log x.1 with hu
  set v : Y → ℂ := fun y => Complex.log y.1 with hv
  have he := esymm_eq_of_psum u v X.card (by
    intro j hj1 hjn
    have := h j hj1 hjn
    rw [← Finset.sum_coe_sort X, ← Finset.sum_coe_sort Y] at this
    exact this)
  have hcs : Multiset.card (Finset.univ.val.map u) = X.card := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_coe]
  have hct : Multiset.card (Finset.univ.val.map v) = X.card := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_coe, hc]
  have hpoly : ((Finset.univ.val.map u).map fun t => Polynomial.X - Polynomial.C t).prod =
      ((Finset.univ.val.map v).map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hcs, hct]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [he j (by simpa [Nat.lt_succ_iff] using hj)]
  have hmul : Finset.univ.val.map u = Finset.univ.val.map v := by
    have := congrArg Polynomial.roots hpoly
    rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this
  have hX' : X.val = (Finset.univ.val.map u).map Complex.exp := by
    rw [Multiset.map_map]
    have : (Complex.exp ∘ u) = fun x : X => x.1 := by
      funext x
      simp [hu, Complex.exp_log (hX x.1 x.2)]
    rw [this, Finset.univ_eq_attach]
    exact (Multiset.attach_map_val X.val).symm
  have hY' : Y.val = (Finset.univ.val.map v).map Complex.exp := by
    rw [Multiset.map_map]
    have : (Complex.exp ∘ v) = fun x : Y => x.1 := by
      funext x
      simp [hv, Complex.exp_log (hY x.1 x.2)]
    rw [this, Finset.univ_eq_attach]
    exact (Multiset.attach_map_val Y.val).symm
  exact Finset.val_inj.mp (by rw [hX', hY', hmul])

noncomputable def Rk (k : ℕ) (w : ℂ) : ℂ :=
  Complex.exp w - ∑ j ∈ Finset.range (k + 1), w ^ j / (j.factorial : ℂ)

lemma Rk_isBigO (k : ℕ) (L : ℂ) :
    (fun t : ℝ => Rk k ((t : ℂ) * L)) =O[nhds 0] (fun t : ℝ => t ^ (k + 1)) := by
  refine Asymptotics.IsBigO.of_bound
    (‖L‖ ^ (k + 1) * (((k + 1).succ : ℝ) * (((k + 1).factorial : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹)) ?_
  have hev : ∀ᶠ t : ℝ in nhds 0, |t| < 1 / (‖L‖ + 1) := by
    have : (0 : ℝ) < 1 / (‖L‖ + 1) := by positivity
    have h2 : Metric.ball (0 : ℝ) (1 / (‖L‖ + 1)) ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds _ this
    filter_upwards [h2] with t ht
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  filter_upwards [hev] with t ht
  have hL : 0 ≤ ‖L‖ := norm_nonneg L
  have hn : ‖(t : ℂ) * L‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |t| * (‖L‖ + 1) < 1 := by
      have := mul_lt_mul_of_pos_right ht (show (0 : ℝ) < ‖L‖ + 1 by positivity)
      rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
    nlinarith [abs_nonneg t]
  have hb := Complex.exp_bound hn (Nat.succ_pos k)
  have hRk : Rk k ((t : ℂ) * L) = Complex.exp ((t : ℂ) * L) -
      ∑ m ∈ Finset.range (k + 1), ((t : ℂ) * L) ^ m / (m.factorial : ℂ) := rfl
  rw [hRk, norm_pow, Real.norm_eq_abs]
  calc ‖Complex.exp ((t : ℂ) * L) - ∑ m ∈ Finset.range (k + 1), ((t : ℂ) * L) ^ m / (m.factorial : ℂ)‖
      ≤ ‖(t : ℂ) * L‖ ^ (k + 1) * (((k + 1).succ : ℝ) * (((k + 1).factorial : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹) := hb
    _ = ‖L‖ ^ (k + 1) * (((k + 1).succ : ℝ) * (((k + 1).factorial : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹)
          * |t| ^ (k + 1) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        ring

lemma pow_succ_isLittleO (k : ℕ) :
    (fun t : ℝ => t ^ (k + 1)) =o[nhds 0] (fun t : ℝ => t ^ k) := by
  refine Asymptotics.IsLittleO.of_bound (fun c hc => ?_)
  have h2 : Metric.ball (0 : ℝ) c ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds _ hc
  filter_upwards [h2] with t ht
  have ht' : |t| < c := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, pow_succ]
  have : 0 ≤ |t| ^ k := by positivity
  nlinarith

lemma cpow_expand (z : ℂ) (hz : z ≠ 0) (k : ℕ) (t : ℝ) :
    z ^ (t : ℂ) = Rk k ((t : ℂ) * Complex.log z) +
      ∑ j ∈ Finset.range (k + 1), (t : ℂ) ^ j / (j.factorial : ℂ) * Complex.log z ^ j := by
  have h : ∀ j : ℕ, (t : ℂ) ^ j / (j.factorial : ℂ) * Complex.log z ^ j =
      ((t : ℂ) * Complex.log z) ^ j / (j.factorial : ℂ) := by
    intro j
    rw [mul_pow]
    ring
  simp only [h, Rk]
  rw [Complex.cpow_def_of_ne_zero hz, mul_comm (Complex.log z) (t : ℂ)]
  ring

lemma expansion (X Y : Finset ℂ) (hX : ∀ x ∈ X, x ≠ 0) (hY : ∀ y ∈ Y, y ≠ 0)
    (hc : X.card = Y.card) (k : ℕ)
    (hS : ∀ j, 1 ≤ j → j < k → ∑ x ∈ X, Complex.log x ^ j = ∑ y ∈ Y, Complex.log y ^ j)
    (t : ℝ) :
    (∑ x ∈ X, x ^ (t : ℂ) - ∑ y ∈ Y, y ^ (t : ℂ)) -
      ((∑ x ∈ X, Complex.log x ^ k - ∑ y ∈ Y, Complex.log y ^ k) / (k.factorial : ℂ))
        * (t : ℂ) ^ k =
    (∑ x ∈ X, Rk k ((t : ℂ) * Complex.log x)) - ∑ y ∈ Y, Rk k ((t : ℂ) * Complex.log y) := by
  have hS0 : ∀ j, j < k → ∑ x ∈ X, Complex.log x ^ j = ∑ y ∈ Y, Complex.log y ^ j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp [hc]
    · exact hS j hpos hj
  rw [Finset.sum_congr rfl (fun x hx => cpow_expand x (hX x hx) k t),
    Finset.sum_congr rfl (fun y hy => cpow_expand y (hY y hy) k t),
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hP : ∑ x ∈ X, ∑ j ∈ Finset.range (k + 1),
        (t : ℂ) ^ j / (j.factorial : ℂ) * Complex.log x ^ j -
      ∑ y ∈ Y, ∑ j ∈ Finset.range (k + 1),
        (t : ℂ) ^ j / (j.factorial : ℂ) * Complex.log y ^ j =
      ((∑ x ∈ X, Complex.log x ^ k - ∑ y ∈ Y, Complex.log y ^ k) / (k.factorial : ℂ))
        * (t : ℂ) ^ k := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Y)]
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · ring
    · intro j hj hjk
      have hjlt : j < k := by
        have := Finset.mem_range.mp hj
        omega
      rw [hS0 j hjlt]
      ring
    · intro hk
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
  linear_combination hP

theorem OMA.solution : type_of% @OMA.S_mo_307081.main := by
  classical
  intro p hp _ X Y hX hY hc hne
  have hp0 : p ≠ 0 := hp.ne_zero
  have hX0 : ∀ x ∈ X, x ≠ 0 := by
    intro x hx h0
    have := hX x hx
    rw [h0, zero_pow hp0] at this
    exact zero_ne_one this
  have hY0 : ∀ y ∈ Y, y ≠ 0 := by
    intro y hy h0
    have := hY y hy
    rw [h0, zero_pow hp0] at this
    exact zero_ne_one this
  have hex : ∃ j, 1 ≤ j ∧ j ≤ X.card ∧
      ∑ x ∈ X, Complex.log x ^ j ≠ ∑ y ∈ Y, Complex.log y ^ j := by
    by_contra hcon
    push Not at hcon
    exact hne (finset_eq_of_psum X Y hX0 hY0 hc (fun j h1 h2 => hcon j h1 h2))
  obtain ⟨hk1, hkn, hkne⟩ := Nat.find_spec hex
  have hmin : ∀ j, 1 ≤ j → j < Nat.find hex →
      ∑ x ∈ X, Complex.log x ^ j = ∑ y ∈ Y, Complex.log y ^ j := by
    intro j hj1 hjk
    have := Nat.find_min hex hjk
    by_contra hne'
    exact this ⟨hj1, by omega, hne'⟩
  refine ⟨Nat.find hex, hk1, hkn, hmin, hkne, ?_⟩
  have hfun : (fun t : ℝ => (∑ x ∈ X, x ^ (t : ℂ) - ∑ y ∈ Y, y ^ (t : ℂ)) -
          ((∑ x ∈ X, Complex.log x ^ Nat.find hex - ∑ y ∈ Y, Complex.log y ^ Nat.find hex) /
            ((Nat.find hex).factorial : ℂ)) * (t : ℂ) ^ Nat.find hex) =
      fun t : ℝ => (∑ x ∈ X, Rk (Nat.find hex) ((t : ℂ) * Complex.log x)) -
        ∑ y ∈ Y, Rk (Nat.find hex) ((t : ℂ) * Complex.log y) := by
    funext t
    exact expansion X Y hX0 hY0 hc (Nat.find hex) hmin t
  rw [hfun]
  have hO : (fun t : ℝ => (∑ x ∈ X, Rk (Nat.find hex) ((t : ℂ) * Complex.log x)) -
        ∑ y ∈ Y, Rk (Nat.find hex) ((t : ℂ) * Complex.log y)) =O[nhds 0]
      (fun t : ℝ => t ^ (Nat.find hex + 1)) := by
    refine Asymptotics.IsBigO.sub ?_ ?_
    · exact Asymptotics.IsBigO.fun_sum (fun x _ => Rk_isBigO _ _)
    · exact Asymptotics.IsBigO.fun_sum (fun y _ => Rk_isBigO _ _)
  exact hO.trans_isLittleO (pow_succ_isLittleO _)
