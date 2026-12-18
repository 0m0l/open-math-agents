import OMAStatements.S_mo_416607

open Complex

namespace OMA.Aux

lemma cpow_diff_bound (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (s : ℂ) (hs : 1/2 < s.re) :
    ‖(b : ℂ) ^ (-s) - (a : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-(3/2 : ℝ)) * (b - a) := by
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun t : ℝ => (t : ℂ) ^ (-s))
    (s := Set.Icc a b) (C := ‖s‖ * a ^ (-(3/2 : ℝ))) (x := a) (y := b) ?_ ?_ (convex_Icc a b)
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  · simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using key
  · intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hs0 : -s ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    exact (hasDerivAt_ofReal_cpow_const hx0 hs0).differentiableAt
  · intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hxpos : 0 < x := by linarith [hx.1]
    have hs0 : -s ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [(hasDerivAt_ofReal_cpow_const hx0 hs0).deriv]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    gcongr
    calc x ^ (-s - 1).re ≤ x ^ (-(3/2 : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith [hx.1])
          simp; linarith
      _ ≤ a ^ (-(3/2 : ℝ)) := by
          apply Real.rpow_le_rpow_of_nonpos (by linarith) hx.1 (by norm_num)

end OMA.Aux


namespace OMA.Aux

noncomputable def chi : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma chi_one (n : ℕ) (h : n % 4 = 1) : chi n = 1 := by
  simp [chi, MulChar.ringHomComp_apply, ZMod.χ₄_nat_one_mod_four h]

lemma chi_three (n : ℕ) (h : n % 4 = 3) : chi n = -1 := by
  simp [chi, MulChar.ringHomComp_apply, ZMod.χ₄_nat_three_mod_four h]

lemma chi_ne_one : chi ≠ 1 := by
  intro h
  have h1 := congrArg (fun χ : DirichletCharacter ℂ 4 => χ ((3 : ℕ) : ZMod 4)) h
  have h2 : (1 : DirichletCharacter ℂ 4) ((3 : ℕ) : ZMod 4) = 1 := MulChar.one_apply (by decide)
  rw [h2, chi_three 3 rfl] at h1
  norm_num at h1

noncomputable abbrev q (n : ℕ) : ℕ := Nat.nth Nat.Prime n

lemma q_prime (n : ℕ) : (q n).Prime := Nat.prime_nth_prime n

lemma q_mod (n : ℕ) (hn : 1 ≤ n) : q n % 4 = 1 ∨ q n % 4 = 3 := by
  have h3 : 3 ≤ q n := by
    have := Nat.add_two_le_nth_prime n; show 3 ≤ Nat.nth Nat.Prime n; omega
  have hodd := (q_prime n).eq_two_or_odd
  rcases hodd with h | h
  · omega
  · omega

lemma alt_step (n₀ : ℕ)
    (h : ∀ n : ℕ, n₀ < n → ((q (n + 1) : ℤ) ≡ -(q n : ℤ) [ZMOD 4])) (n : ℕ) (hn : n₀ < n) :
    chi (q (n + 1)) = - chi (q n) := by
  have hm := h n hn
  have hsum : ((q (n + 1) + q n : ℕ) : ℤ) % 4 = 0 := by
    have := Int.ModEq.add_right (q n : ℤ) hm
    simp only [neg_add_cancel] at this
    push_cast
    exact this
  have hsum' : (q (n + 1) + q n) % 4 = 0 := by omega
  rcases q_mod n (by omega) with h1 | h1 <;> rcases q_mod (n+1) (by omega) with h2 | h2
  · omega
  · rw [chi_one _ h1, chi_three _ h2]
  · rw [chi_three _ h1, chi_one _ h2]; norm_num
  · omega

lemma alt_pairs (n₀ : ℕ)
    (h : ∀ n : ℕ, n₀ < n → ((q (n + 1) : ℤ) ≡ -(q n : ℤ) [ZMOD 4])) :
    ∃ K : ℕ, ∃ e : ℂ, ∀ k, K ≤ k → chi (q (2 * k)) = e ∧ chi (q (2 * k + 1)) = -e := by
  refine ⟨n₀ + 1, chi (q (2 * (n₀ + 1))), ?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact ⟨rfl, alt_step n₀ h _ (by omega)⟩
  | succ k hk ih =>
    have e1 : chi (q (2 * (k + 1))) = chi (q (2 * k)) := by
      have := alt_step n₀ h (2 * k + 1) (by omega)
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, this, alt_step n₀ h (2 * k) (by omega)]
      ring
    refine ⟨by rw [e1, ih.1], ?_⟩
    rw [alt_step n₀ h _ (by omega), e1, ih.1]

end OMA.Aux


namespace OMA.Aux

lemma q_pos (n : ℕ) : 1 ≤ q n := (q_prime n).one_lt.le

lemma q_mono {m n : ℕ} (h : m ≤ n) : q m ≤ q n :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone h

lemma q_succ_le (n : ℕ) : q (n + 1) ≤ 2 * q n := by
  obtain ⟨r, hr, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (q n) (by have := q_pos n; omega)
  by_contra hc
  have : r < Nat.nth Nat.Prime (n + 1) := by push Not at hc; show r < q (n+1); omega
  have := Nat.le_nth_of_lt_nth_succ this hr
  show False
  have : r ≤ q n := this
  omega

lemma rpow_three_halves (a : ℝ) (ha : 0 < a) : a ^ (-(3/2 : ℝ)) = 1 / (Real.sqrt a ^ 3) := by
  rw [Real.rpow_neg ha.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  norm_num

lemma key_ineq (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a) :
    a ^ (-(3/2 : ℝ)) * (b - a) ≤ 4 * (1 / Real.sqrt a - 1 / Real.sqrt b) := by
  rw [rpow_three_halves a (by linarith)]
  set x := Real.sqrt a with hx
  set y := Real.sqrt b with hy
  have hx1 : 1 ≤ x := by rw [hx]; exact Real.one_le_sqrt.mpr ha
  have hxy : x ≤ y := Real.sqrt_le_sqrt hab
  have hxa : x ^ 2 = a := Real.sq_sqrt (by linarith)
  have hyb : y ^ 2 = b := Real.sq_sqrt (by linarith)
  have hy2 : y ^ 2 ≤ 2 * x ^ 2 := by rw [hxa, hyb]; exact hb
  have hy15 : y ≤ 3/2 * x := by nlinarith
  rw [← hxa, ← hyb]
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [div_sub_div _ _ hx0.ne' hy0.ne', one_div_mul_eq_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hy15), mul_pos hx0 hy0,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hy15)) (mul_pos hx0 hy0).le,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hy15)) (mul_pos hx0 hx0).le,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) hx0.le) (mul_pos hx0 hy0).le]

noncomputable def wseq (k : ℕ) : ℝ := 1 / Real.sqrt (q (2 * k)) - 1 / Real.sqrt (q (2 * k + 2))

lemma wseq_nonneg (k : ℕ) : 0 ≤ wseq k := by
  unfold wseq
  have h1 : (1 : ℝ) ≤ q (2 * k) := by exact_mod_cast q_pos _
  have h2 : (q (2 * k) : ℝ) ≤ q (2 * k + 2) := by exact_mod_cast q_mono (by omega)
  have : Real.sqrt (q (2 * k)) ≤ Real.sqrt (q (2 * k + 2)) := Real.sqrt_le_sqrt h2
  have : 0 < Real.sqrt (q (2 * k)) := Real.sqrt_pos.mpr (by linarith)
  rw [sub_nonneg]
  exact one_div_le_one_div_of_le this (by assumption)

lemma wseq_summable : Summable wseq := by
  refine summable_of_sum_range_le (c := 1) wseq_nonneg ?_
  intro n
  have : ∑ i ∈ Finset.range n, wseq i =
      1 / Real.sqrt (q (2 * 0)) - 1 / Real.sqrt (q (2 * n)) := by
    have := Finset.sum_range_sub' (fun k => 1 / Real.sqrt (q (2 * k))) n
    rw [← this]
    apply Finset.sum_congr rfl
    intro i _
    simp only [wseq]
    rw [show 2 * (i + 1) = 2 * i + 2 by ring]
  rw [this]
  have h1 : (1 : ℝ) ≤ q (2 * 0) := by exact_mod_cast q_pos _
  have : 1 / Real.sqrt (q (2 * 0)) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by linarith))]
    exact Real.one_le_sqrt.mpr h1
  have : 0 ≤ 1 / Real.sqrt (q (2 * n)) := by positivity
  linarith

noncomputable def vseq (k : ℕ) : ℝ :=
  4 * ((q (2 * k) : ℝ) ^ (-(3/2 : ℝ)) * ((q (2 * k + 1) : ℝ) - q (2 * k)))

lemma vseq_le (k : ℕ) : vseq k ≤ 16 * wseq k := by
  unfold vseq
  have h1 : (1 : ℝ) ≤ q (2 * k) := by exact_mod_cast q_pos _
  have h2 : (q (2 * k) : ℝ) ≤ q (2 * k + 1) := by exact_mod_cast q_mono (by omega)
  have h3 : (q (2 * k + 1) : ℝ) ≤ 2 * q (2 * k) := by exact_mod_cast q_succ_le _
  have h4 : (q (2 * k + 1) : ℝ) ≤ q (2 * k + 2) := by exact_mod_cast q_mono (by omega)
  have := key_ineq _ _ h1 h2 h3
  have : 1 / Real.sqrt (q (2 * k + 2)) ≤ 1 / Real.sqrt (q (2 * k + 1)) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt h4)
  unfold wseq
  linarith

lemma vseq_nonneg (k : ℕ) : 0 ≤ vseq k := by
  unfold vseq
  have h2 : (q (2 * k) : ℝ) ≤ q (2 * k + 1) := by exact_mod_cast q_mono (by omega)
  have : 0 ≤ (q (2 * k) : ℝ) ^ (-(3/2 : ℝ)) := by positivity
  have : 0 ≤ ((q (2 * k + 1) : ℝ) - q (2 * k)) := by linarith
  positivity

lemma vseq_summable : Summable vseq :=
  Summable.of_nonneg_of_le vseq_nonneg vseq_le (wseq_summable.mul_left 16)

end OMA.Aux


namespace OMA.Aux

noncomputable def term (n : ℕ) (s : ℂ) : ℂ := chi (q n : ZMod 4) * ((q n : ℕ) : ℂ) ^ (-s)

noncomputable def pairT (k : ℕ) (s : ℂ) : ℂ := term (2 * k) s + term (2 * k + 1) s

noncomputable def F (s : ℂ) : ℂ := ∑' k, pairT k s

def U : Set ℂ := {s : ℂ | 1/2 < s.re ∧ s.re < 3 ∧ |s.im| < 1}

lemma U_open : IsOpen U := by
  apply IsOpen.inter (isOpen_lt continuous_const Complex.continuous_re)
  apply IsOpen.inter (isOpen_lt Complex.continuous_re continuous_const)
  exact isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma U_convex : Convex ℝ U := by
  have : U = {c : ℂ | (1/2 : ℝ) < c.re} ∩ ({c : ℂ | c.re < 3} ∩ ({c : ℂ | c.im < 1} ∩ {c : ℂ | -1 < c.im})) := by
    ext c; simp only [U, Set.mem_ofPred_eq, Set.mem_inter_iff, abs_lt]; tauto
  rw [this]
  exact Convex.inter (convex_halfSpace_re_gt _) (Convex.inter (convex_halfSpace_re_lt _)
    (Convex.inter (convex_halfSpace_im_lt _) (convex_halfSpace_im_gt _)))

lemma norm_s_le (s : ℂ) (hs : s ∈ U) : ‖s‖ ≤ 4 := by
  obtain ⟨h1, h2, h3⟩ := hs
  have := Complex.norm_le_abs_re_add_abs_im s
  rw [abs_of_pos (by linarith : (0:ℝ) < s.re)] at this
  linarith

lemma term_norm_le (n : ℕ) (s : ℂ) (hs : 0 ≤ s.re) : ‖term n s‖ ≤ 1 := by
  unfold term
  rw [norm_mul]
  have h1 := DirichletCharacter.norm_le_one chi (q n : ZMod 4)
  have h2 : ‖((q n : ℕ) : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (q_pos n)]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast q_pos n)
    simp; linarith
  have h3 : 0 ≤ ‖((q n : ℕ) : ℂ) ^ (-s)‖ := norm_nonneg _
  nlinarith

lemma term_differentiable (n : ℕ) : Differentiable ℂ (term n) := by
  intro s
  unfold term
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.const_cpow differentiableAt_id.neg
  left; have := q_pos n; exact_mod_cast (by omega : q n ≠ 0)

noncomputable def useq (K : ℕ) (k : ℕ) : ℝ := vseq k + (if k < K then 2 else 0)

lemma useq_summable (K : ℕ) : Summable (useq K) := by
  apply vseq_summable.add
  apply summable_of_ne_finset_zero (s := Finset.range K)
  intro b hb
  simp at hb
  simp [hb]

lemma pair_bound (K : ℕ) (e : ℂ) (he : ‖e‖ ≤ 1)
    (hK : ∀ k, K ≤ k → chi (q (2 * k)) = e ∧ chi (q (2 * k + 1)) = -e)
    (k : ℕ) (s : ℂ) (hs : s ∈ U) : ‖pairT k s‖ ≤ useq K k := by
  unfold useq
  by_cases hk : k < K
  · simp only [hk, if_true]
    have h0 : 0 ≤ s.re := by linarith [hs.1]
    have := vseq_nonneg k
    unfold pairT
    calc _ ≤ ‖term (2 * k) s‖ + ‖term (2 * k + 1) s‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (term_norm_le _ _ h0) (term_norm_le _ _ h0)
      _ ≤ _ := by linarith
  · simp only [hk, if_false, add_zero]
    obtain ⟨h1, h2⟩ := hK k (by omega)
    have heq : pairT k s = -e * (((q (2 * k + 1) : ℝ) : ℂ) ^ (-s) - ((q (2 * k) : ℝ) : ℂ) ^ (-s)) := by
      unfold pairT term
      have c1 : ((q (2 * k) : ℕ) : ZMod 4) = ((q (2 * k) : ℕ) : ZMod 4) := rfl
      simp only [Complex.ofReal_natCast]
      rw [h1, h2]; ring
    rw [heq, norm_mul, norm_neg]
    have hb := cpow_diff_bound (q (2 * k)) (q (2 * k + 1)) (by exact_mod_cast q_pos _)
      (by exact_mod_cast q_mono (by omega)) s hs.1
    have hn := norm_s_le s hs
    have hv : 0 ≤ (q (2 * k) : ℝ) ^ (-(3/2 : ℝ)) * ((q (2 * k + 1) : ℝ) - q (2 * k)) := by
      have := vseq_nonneg k; unfold vseq at this; linarith
    unfold vseq
    calc ‖e‖ * ‖_‖ ≤ 1 * (‖s‖ * (q (2 * k) : ℝ) ^ (-(3/2 : ℝ)) * ((q (2 * k + 1) : ℝ) - q (2 * k))) := by
          gcongr
      _ ≤ _ := by nlinarith

lemma F_props (K : ℕ) (e : ℂ) (he : ‖e‖ ≤ 1)
    (hK : ∀ k, K ≤ k → chi (q (2 * k)) = e ∧ chi (q (2 * k + 1)) = -e) :
    DifferentiableOn ℂ F U ∧ ∀ s ∈ U, ‖F s‖ ≤ ∑' k, useq K k := by
  constructor
  · exact Complex.differentiableOn_tsum_of_summable_norm (useq_summable K)
      (fun k => ((term_differentiable _).add (term_differentiable _)).differentiableOn)
      U_open (fun k w hw => pair_bound K e he hK k w hw)
  · intro s hs
    exact tsum_of_norm_bounded (useq_summable K).hasSum (fun k => pair_bound K e he hK k s hs)

end OMA.Aux


namespace OMA.Aux

noncomputable def zp (p : Nat.Primes) (s : ℂ) : ℂ := chi (p : ZMod 4) * ((p : ℕ) : ℂ) ^ (-s)

noncomputable def R (p : Nat.Primes) (s : ℂ) : ℂ := -log (1 - zp p s) - zp p s

noncomputable def G (s : ℂ) : ℂ := ∑' p : Nat.Primes, R p s

lemma zp_norm_le (p : Nat.Primes) (s : ℂ) : ‖zp p s‖ ≤ (p : ℝ) ^ (-s.re) := by
  unfold zp
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos]
  have h1 := DirichletCharacter.norm_le_one chi (p : ZMod 4)
  have : 0 ≤ (p : ℝ) ^ (-s).re := by positivity
  simp only [Complex.neg_re] at *
  nlinarith

lemma prime_rpow_le (p : Nat.Primes) {r t : ℝ} (h : r ≤ t) : (p : ℝ) ^ (-t) ≤ (p : ℝ) ^ (-r) := by
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast p.prop.one_lt.le
  · linarith

lemma prime_rpow_half (p : Nat.Primes) {r : ℝ} (h : 1/2 ≤ r) : (p : ℝ) ^ (-r) ≤ 3/4 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  calc (p : ℝ) ^ (-r) ≤ (p : ℝ) ^ (-(1/2 : ℝ)) := prime_rpow_le p h
    _ = 1 / Real.sqrt p := by
        rw [Real.rpow_neg (by linarith), Real.sqrt_eq_rpow]; ring
    _ ≤ 3/4 := by
        have : (4/3 : ℝ) ≤ Real.sqrt p := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        rw [div_le_iff₀ (by linarith)]; linarith

lemma R_bound (p : Nat.Primes) (s : ℂ) (hs : 1/2 ≤ s.re) : ‖R p s‖ ≤ 2 * (p : ℝ) ^ (-(2 * s.re)) := by
  have hz := zp_norm_le p s
  have hz2 := prime_rpow_half p hs
  have hz3 : ‖zp p s‖ ≤ 3/4 := le_trans hz hz2
  have hb := Complex.norm_log_one_add_sub_self_le (z := -zp p s) (by rw [norm_neg]; linarith)
  rw [norm_neg] at hb
  have : R p s = -(log (1 + -zp p s) - -zp p s) := by unfold R; ring_nf
  rw [this, norm_neg]
  have h0 : 0 ≤ ‖zp p s‖ := norm_nonneg _
  have hinv : (1 - ‖zp p s‖)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hsq : ‖zp p s‖ ^ 2 ≤ (p : ℝ) ^ (-(2 * s.re)) := by
    have : (p : ℝ) ^ (-(2 * s.re)) = ((p : ℝ) ^ (-s.re)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    rw [this]; gcongr
  calc _ ≤ ‖zp p s‖ ^ 2 * (1 - ‖zp p s‖)⁻¹ / 2 := hb
    _ ≤ ‖zp p s‖ ^ 2 * 4 / 2 := by gcongr
    _ ≤ _ := by linarith

lemma zp_differentiable (p : Nat.Primes) : Differentiable ℂ (zp p) := by
  intro s
  unfold zp
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.const_cpow differentiableAt_id.neg
  left; exact_mod_cast p.prop.ne_zero

lemma R_differentiableAt (p : Nat.Primes) (s : ℂ) (hs : 1/2 ≤ s.re) : DifferentiableAt ℂ (R p) s := by
  unfold R
  apply DifferentiableAt.sub _ (zp_differentiable p s)
  apply DifferentiableAt.neg
  apply DifferentiableAt.clog ((differentiableAt_const _).sub (zp_differentiable p s))
  have hz3 : ‖zp p s‖ ≤ 3/4 := le_trans (zp_norm_le p s) (prime_rpow_half p hs)
  show 0 < (1 - zp p s).re ∨ (1 - zp p s).im ≠ 0
  left
  simp only [Complex.sub_re, Complex.one_re]
  have := Complex.re_le_norm (zp p s)
  linarith

lemma G_diff_half (r : ℝ) (hr : 1/2 < r) : DifferentiableOn ℂ G {s : ℂ | r < s.re} := by
  apply Complex.differentiableOn_tsum_of_summable_norm (u := fun p : Nat.Primes => 2 * (p : ℝ) ^ (-(2 * r)))
  · exact (Nat.Primes.summable_rpow.mpr (by linarith)).mul_left 2
  · intro p s hs
    exact (R_differentiableAt p s (by simp at hs; linarith)).differentiableWithinAt
  · exact isOpen_lt continuous_const Complex.continuous_re
  · intro p w hw
    simp at hw
    refine le_trans (R_bound p w (by linarith)) ?_
    exact mul_le_mul_of_nonneg_left (prime_rpow_le p (by linarith)) (by norm_num)

lemma G_diff : DifferentiableOn ℂ G U := by
  intro s hs
  have h1 : 1/2 < s.re := hs.1
  have hd := G_diff_half ((s.re + 1/2)/2) (by linarith)
  have hmem : {w : ℂ | (s.re + 1/2)/2 < w.re} ∈ nhds s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; linarith)
  exact (hd.differentiableAt hmem).differentiableWithinAt

end OMA.Aux


namespace OMA.Aux

lemma zp_summable (s : ℂ) (hs : 1 < s.re) : Summable (fun p => zp p s) :=
  Summable.of_norm_bounded (Nat.Primes.summable_rpow.mpr (by linarith : -s.re < -1))
    (fun p => zp_norm_le p s)

lemma R_summable (s : ℂ) (hs : 1/2 < s.re) : Summable (fun p => R p s) :=
  Summable.of_norm_bounded ((Nat.Primes.summable_rpow.mpr (by linarith : -(2 * s.re) < -1)).mul_left 2)
    (fun p => R_bound p s hs.le)

noncomputable def gq (n : ℕ) : Nat.Primes := ⟨q n, q_prime n⟩

lemma gq_injective : Function.Injective gq := by
  intro a b h
  have : q a = q b := congrArg Subtype.val h
  exact Nat.nth_injective Nat.infinite_setOfPred_prime this

lemma gq_surj (p : Nat.Primes) : p ∈ Set.range gq := by
  refine ⟨Nat.count Nat.Prime p, ?_⟩
  apply Subtype.ext
  exact Nat.nth_count p.prop

lemma zp_gq (n : ℕ) (s : ℂ) : zp (gq n) s = term n s := by
  unfold zp term gq
  rfl

lemma sum_zp_eq_F (s : ℂ) (hs : 1 < s.re) : ∑' p, zp p s = F s := by
  have h1 : ∑' n, zp (gq n) s = ∑' p, zp p s :=
    gq_injective.tsum_eq (f := fun p => zp p s) (fun p _ => gq_surj p)
  rw [← h1]
  have ht : (fun n => zp (gq n) s) = (fun n => term n s) := funext fun n => zp_gq n s
  rw [ht]
  have hsum : Summable (fun n => term n s) := by
    rw [← ht]
    exact (zp_summable s hs).comp_injective gq_injective
  have he : Summable (fun k => term (2 * k) s) :=
    hsum.comp_injective (f := fun n => term n s) (i := fun k => 2 * k) (fun a b h => by simp only at h; omega)
  have ho : Summable (fun k => term (2 * k + 1) s) :=
    hsum.comp_injective (f := fun n => term n s) (i := fun k => 2 * k + 1) (fun a b h => by simp only at h; omega)
  have h3 := tsum_even_add_odd (f := fun n => term n s) he ho
  rw [← h3, ← he.tsum_add ho]
  rfl

lemma euler_eq (s : ℂ) (hs : 1 < s.re) : exp (F s + G s) = DirichletCharacter.LFunction chi s := by
  rw [DirichletCharacter.LFunction_eq_LSeries chi hs, ← DirichletCharacter.LSeries_eulerProduct_exp_log chi hs]
  congr 1
  have : ∀ p : Nat.Primes, -log (1 - chi (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s)) = zp p s + R p s := by
    intro p; unfold R zp; ring
  simp only [this]
  rw [(zp_summable s hs).tsum_add (R_summable s (by linarith)), sum_zp_eq_F s hs]
  rfl

lemma U_eq (K : ℕ) (e : ℂ) (he : ‖e‖ ≤ 1)
    (hK : ∀ k, K ≤ k → chi (q (2 * k)) = e ∧ chi (q (2 * k + 1)) = -e) :
    Set.EqOn (fun s => exp (F s + G s)) (DirichletCharacter.LFunction chi) U := by
  have hF := (F_props K e he hK).1
  have hA : AnalyticOnNhd ℂ (fun s => exp (F s + G s)) U :=
    ((hF.add G_diff).cexp).analyticOnNhd U_open
  have hB : AnalyticOnNhd ℂ (DirichletCharacter.LFunction chi) U :=
    (DirichletCharacter.differentiable_LFunction chi_ne_one).differentiableOn.analyticOnNhd U_open
  have h2 : (2 : ℂ) ∈ U := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  apply hA.eqOn_of_preconnected_of_eventuallyEq hB U_convex.isPreconnected h2
  have hmem : {w : ℂ | 1 < w.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hmem] with w hw
  exact euler_eq w hw

end OMA.Aux


namespace OMA.Aux

lemma real_log_lb1 (x : ℝ) (hx : |x| ≤ 3/4) : 0 ≤ -Real.log (1 - x) - x := by
  have h1 : 0 < 1 - x := by have := le_abs_self x; linarith
  have := Real.log_le_sub_one_of_pos h1
  linarith

lemma real_log_lb2 (x : ℝ) (hx : |x| ≤ 1/5) : x ^ 2 / 4 ≤ -Real.log (1 - x) - x := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by linarith) 2
  simp [Finset.sum_range_succ] at h
  have h0 : 0 ≤ |x| := abs_nonneg x
  have h2 : |x| ^ 3 / (1 - |x|) ≤ x ^ 2 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have : |x| ^ 3 = x ^ 2 * |x| := by rw [pow_succ, sq_abs]
    rw [this]
    nlinarith [sq_nonneg x]
  have h3 := (abs_le.mp (le_trans h h2)).2
  norm_num at h3
  nlinarith

lemma chi_cast (n : ℕ) : chi (n : ZMod 4) = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) := by
  simp [chi, MulChar.ringHomComp_apply]

lemma R_real (p : Nat.Primes) (σ : ℝ) (hσ : 1/2 ≤ σ) :
    R p (σ : ℂ) = ((-Real.log (1 - (ZMod.χ₄ ((p : ℕ) : ZMod 4) : ℝ) * (p : ℝ) ^ (-σ))
        - (ZMod.χ₄ ((p : ℕ) : ZMod 4) : ℝ) * (p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  set x : ℝ := (ZMod.χ₄ ((p : ℕ) : ZMod 4) : ℝ) * (p : ℝ) ^ (-σ) with hxdef
  have hz : zp p (σ : ℂ) = (x : ℂ) := by
    unfold zp
    rw [hxdef, chi_cast]
    push_cast
    congr 1
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have hxle : |x| ≤ 3/4 := by
    have hn := DirichletCharacter.norm_le_one chi ((p : ℕ) : ZMod 4)
    rw [chi_cast, Complex.norm_intCast] at hn
    rw [hxdef, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast p.prop.pos) _ : (0:ℝ) < (p : ℝ) ^ (-σ))]
    have : |((ZMod.χ₄ ((p : ℕ) : ZMod 4) : ℤ) : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]; exact_mod_cast hn
    have h2 := prime_rpow_half p hσ
    have : 0 ≤ (p : ℝ) ^ (-σ) := by positivity
    calc _ ≤ 1 * (p : ℝ) ^ (-σ) := by gcongr
      _ ≤ 3/4 := by linarith
  have h1 : 0 ≤ 1 - x := by have := le_abs_self x; linarith
  unfold R
  rw [hz]
  push_cast
  rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log h1]

end OMA.Aux


namespace OMA.Aux

lemma xabs (p : Nat.Primes) (σ : ℝ) :
    |(ZMod.χ₄ ((p : ℕ) : ZMod 4) : ℝ) * (p : ℝ) ^ (-σ)| ≤ (p : ℝ) ^ (-σ) := by
  have hn := DirichletCharacter.norm_le_one chi ((p : ℕ) : ZMod 4)
  rw [chi_cast, Complex.norm_intCast] at hn
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast p.prop.pos) _ : (0:ℝ) < (p : ℝ) ^ (-σ))]
  have : |((ZMod.χ₄ ((p : ℕ) : ZMod 4) : ℤ) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]; exact_mod_cast hn
  have : 0 ≤ (p : ℝ) ^ (-σ) := by positivity
  calc _ ≤ 1 * (p : ℝ) ^ (-σ) := by gcongr
    _ = _ := one_mul _

lemma reR_nonneg (p : Nat.Primes) (σ : ℝ) (hσ : 1/2 ≤ σ) : 0 ≤ (R p (σ : ℂ)).re := by
  rw [R_real p σ hσ, Complex.ofReal_re]
  exact real_log_lb1 _ (le_trans (xabs p σ) (prime_rpow_half p hσ))

lemma reR_big (p : Nat.Primes) (hp : 25 ≤ (p : ℕ)) (σ : ℝ) (hσ : 1/2 ≤ σ) :
    (p : ℝ) ^ (-(2 * σ)) / 4 ≤ (R p (σ : ℂ)).re := by
  rw [R_real p σ hσ, Complex.ofReal_re]
  have hp25 : (25 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : |(ZMod.χ₄ ((p : ℕ) : ZMod 4) : ℝ) * (p : ℝ) ^ (-σ)| ≤ 1/5 := by
    refine le_trans (xabs p σ) ?_
    calc (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-(1/2 : ℝ)) := prime_rpow_le p hσ
      _ = 1 / Real.sqrt p := by
          rw [Real.rpow_neg (by linarith), Real.sqrt_eq_rpow]; ring
      _ ≤ 1/5 := by
          have : (5 : ℝ) ≤ Real.sqrt p := by
            rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
          rw [div_le_iff₀ (by linarith)]
          rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
          linarith
  have h := real_log_lb2 _ hx
  have hsq : ((ZMod.χ₄ ((p : ℕ) : ZMod 4) : ℝ) * (p : ℝ) ^ (-σ)) ^ 2 = (p : ℝ) ^ (-(2 * σ)) := by
    have hodd : (p : ℕ) % 2 = 1 := by
      rcases p.prop.eq_two_or_odd with h2 | h2
      · omega
      · exact h2
    have hc : ((ZMod.χ₄ ((p : ℕ) : ZMod 4) : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Nat.odd_mod_four_iff.mp hodd with h4 | h4
      · rw [ZMod.χ₄_nat_one_mod_four h4]; norm_num
      · rw [ZMod.χ₄_nat_three_mod_four h4]; norm_num
    rw [mul_pow, hc, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring_nf
  rw [hsq] at h
  exact h

lemma big_finset (T : ℝ) : ∃ P : Finset Nat.Primes, (∀ p ∈ P, 25 ≤ (p : ℕ)) ∧
    T ≤ ∑ p ∈ P, 1 / (p : ℝ) := by
  by_contra hc
  push Not at hc
  set f : Nat.Primes → ℝ := fun p => if 25 ≤ (p : ℕ) then 1 / (p : ℝ) else 0 with hf
  have hfs : Summable f := by
    refine summable_of_sum_le (c := T) (fun p => by simp only [hf]; split_ifs <;> positivity) ?_
    intro u
    have := hc (u.filter (fun p => 25 ≤ (p : ℕ))) (fun p hp => (Finset.mem_filter.mp hp).2)
    rw [Finset.sum_filter] at this
    exact this.le
  apply Nat.Primes.not_summable_one_div
  have hg : Summable (fun p : Nat.Primes => 625 * (p : ℝ) ^ (-2 : ℝ)) :=
    (Nat.Primes.summable_rpow.mpr (by norm_num)).mul_left 625
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) (hfs.add hg)
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have h2 : (0 : ℝ) ≤ 625 * (p : ℝ) ^ (-2 : ℝ) := by positivity
  simp only [hf]
  split_ifs with h
  · linarith
  · have h25 : (p : ℝ) < 25 := by push Not at h; exact_mod_cast h
    rw [Real.rpow_neg (by linarith), Real.rpow_two]
    rw [zero_add, one_div, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rw [inv_mul_eq_div, div_le_iff₀ (by linarith)]
    nlinarith

end OMA.Aux


theorem OMA.solution : type_of% @OMA.S_mo_416607.main := by
  open OMA.Aux in
  rintro ⟨n₀, h⟩
  obtain ⟨K, e, hK⟩ := alt_pairs n₀ h
  have he : ‖e‖ ≤ 1 := by
    rw [← (hK K le_rfl).1]; exact DirichletCharacter.norm_le_one _ _
  set C := ∑' k, useq K k with hC
  have hFb := (F_props K e he hK).2
  have hEq := U_eq K e he hK
  have hcont : ContinuousAt (DirichletCharacter.LFunction chi) ((1/2 : ℝ) : ℂ) :=
    (DirichletCharacter.differentiable_LFunction chi_ne_one).continuous.continuousAt
  obtain ⟨δ1, hδ1, hL⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
  set M := ‖DirichletCharacter.LFunction chi ((1/2 : ℝ) : ℂ)‖ + 1 with hM
  obtain ⟨P, hP25, hPT⟩ := big_finset (4 * (C + M) + 8)
  set φ : ℝ → ℝ := fun σ => ∑ p ∈ P, (p : ℝ) ^ (-(2 * σ)) with hφ
  have hφc : Continuous φ := by
    apply continuous_finsetSum
    intro p _
    exact (Real.continuous_const_rpow (by exact_mod_cast p.prop.ne_zero)).comp
      (continuous_const.mul continuous_id).neg
  have hφ0 : φ (1/2) = ∑ p ∈ P, 1 / (p : ℝ) := by
    simp only [hφ]
    apply Finset.sum_congr rfl
    intro p _
    rw [show -(2 * (1/2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, one_div]
  obtain ⟨δ2, hδ2, hφd⟩ := Metric.continuousAt_iff.mp hφc.continuousAt 1 one_pos
  set d := min (min δ1 δ2) 1 with hd
  have hdpos : 0 < d := by positivity
  set σ : ℝ := 1/2 + d/2 with hσ
  have hσ1 : 1/2 < σ := by linarith
  have hσ2 : σ < 3 := by have := min_le_right (min δ1 δ2) 1; linarith
  have hsU : ((σ : ℝ) : ℂ) ∈ U := by
    refine ⟨by simpa using hσ1, by simpa using hσ2, by simp⟩
  -- bound on L
  have hLb : ‖DirichletCharacter.LFunction chi (σ : ℂ)‖ < M := by
    have hdist : dist ((σ : ℝ) : ℂ) ((1/2 : ℝ) : ℂ) < δ1 := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      have := min_le_left (min δ1 δ2) 1
      have := min_le_left δ1 δ2
      linarith
    have := hL hdist
    rw [dist_eq_norm] at this
    have h3 := norm_sub_norm_le (DirichletCharacter.LFunction chi (σ : ℂ))
      (DirichletCharacter.LFunction chi ((1/2 : ℝ) : ℂ))
    linarith
  -- φ σ large
  have hφσ : 4 * (C + M) + 7 ≤ φ σ := by
    have hdist : dist σ (1/2) < δ2 := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have := min_le_left (min δ1 δ2) 1
      have := min_le_right δ1 δ2
      linarith
    have := hφd hdist
    rw [Real.dist_eq, hφ0] at this
    have := (abs_lt.mp this).1
    linarith
  -- re G ≥ φ σ / 4
  have hRs := R_summable (σ : ℂ) (by simpa using hσ1)
  have hGre : φ σ / 4 ≤ (G (σ : ℂ)).re := by
    unfold G
    rw [Complex.re_tsum hRs]
    have hres : Summable (fun p => (R p (σ : ℂ)).re) :=
      (Complex.reCLM.summable hRs)
    calc φ σ / 4 = ∑ p ∈ P, (p : ℝ) ^ (-(2 * σ)) / 4 := by
          simp only [hφ]; rw [Finset.sum_div]
      _ ≤ ∑ p ∈ P, (R p (σ : ℂ)).re :=
          Finset.sum_le_sum (fun p hp => reR_big p (hP25 p hp) σ hσ1.le)
      _ ≤ ∑' p, (R p (σ : ℂ)).re :=
          hres.sum_le_tsum P (fun p _ => reR_nonneg p σ hσ1.le)
  have hFre : -C ≤ (F (σ : ℂ)).re := by
    have h1 := hFb _ hsU
    have h2 := Complex.abs_re_le_norm (F (σ : ℂ))
    have := (abs_le.mp (le_trans h2 h1)).1
    linarith
  have hnorm : ‖DirichletCharacter.LFunction chi (σ : ℂ)‖ =
      Real.exp ((F (σ : ℂ)).re + (G (σ : ℂ)).re) := by
    rw [← hEq hsU, Complex.norm_exp, Complex.add_re]
  have hM0 : 0 ≤ M := by positivity
  have hexp := Real.add_one_le_exp ((F (σ : ℂ)).re + (G (σ : ℂ)).re)
  rw [← hnorm] at hexp
  linarith
