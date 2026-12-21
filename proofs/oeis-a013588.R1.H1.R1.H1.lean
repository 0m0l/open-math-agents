import OMAReductions.R_oeis_a013588_R1_H1_R1

-- Credit: @josephabickel
-- Proves the two m ≡ 2 (mod 4) Ehlich orders (n = 9, 13) for OEIS A013588:
--   n = 9:  g = 143, d = 144 (m = 10)
--   n = 13: g = 9476, d = 9477 (m = 14)

namespace OMA.EhlichA013588

open Matrix OMA.S_oeis_a013588

-- ============================================================================
-- Section 1: Elementary Calculus & Real/Integer Matrix Helpers
-- ============================================================================

private lemma log_one_add_gt_sub_half_sq {t : ℝ} (ht : 0 < t) :
    t - t ^ 2 / 2 < Real.log (1 + t) := by
  let p : ℝ → ℝ := fun x => Real.log (1 + x) - x + x ^ 2 / 2
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt p (x ^ 2 / (1 + x)) x := by
    intro x hx
    have h1 : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have d1 : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log h1
    have d2 : HasDerivAt (fun z : ℝ => z) 1 x := hasDerivAt_id x
    have d3 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    exact ((d1.sub d2).add d3).congr_deriv (by field_simp [h1]; ring)
  have hstrict : StrictMonoOn p (Set.Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [interior_Icc] at hx
      rw [(hderiv x hx').deriv]
      have hx0 : 0 < x := hx.1
      positivity
  have h0t := hstrict (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht
  have hp0 : p 0 = 0 := by simp [p]
  rw [hp0] at h0t
  dsimp only [p] at h0t
  linarith

private lemma log_quad_exact {d₀ U c : ℝ} (hd₀ : 0 < d₀) (hU : d₀ < U) (hc0 : 0 < c)
    (hc : c * (U - d₀) ^ 2 ≤ (U - d₀) / d₀ - Real.log (U / d₀))
    {u : ℝ} (hu0 : 0 < u) (huU : u ≤ U) :
    Real.log (u / d₀) ≤ (u - d₀) / d₀ - c * (u - d₀) ^ 2 := by
  have h2c : 2 * c * d₀ ^ 2 < 1 := by
    let t := (U - d₀) / d₀
    have ht : 0 < t := div_pos (by linarith) hd₀
    have h1t : 1 + t = U / d₀ := by dsimp [t]; field_simp [hd₀.ne']; ring
    have hlog := log_one_add_gt_sub_half_sq ht
    rw [h1t] at hlog
    have hsq : (U - d₀) ^ 2 = d₀ ^ 2 * t ^ 2 := by dsimp [t]; field_simp [hd₀.ne']
    rw [hsq] at hc
    have hlt : c * (d₀ ^ 2 * t ^ 2) < t ^ 2 / 2 := by
      have : (U - d₀) / d₀ = t := rfl
      linarith
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    nlinarith
  let h : ℝ → ℝ := fun x => (x - d₀) / d₀ - c * (x - d₀) ^ 2 - Real.log (x / d₀)
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt h ((x - d₀) * (1 - 2 * c * d₀ * x) / (d₀ * x)) x := by
    intro x hx
    have hxd : x / d₀ ≠ 0 := div_ne_zero hx.ne' hd₀.ne'
    have d1 : HasDerivAt (fun z : ℝ => (z - d₀) / d₀) (1 / d₀) x :=
      ((hasDerivAt_id x).sub_const d₀).div_const d₀
    have d2 : HasDerivAt (fun z : ℝ => c * (z - d₀) ^ 2) (2 * c * (x - d₀)) x :=
      (((hasDerivAt_id x).sub_const d₀).pow 2).const_mul c |>.congr_deriv (by dsimp [id]; ring)
    have d3 : HasDerivAt (fun z : ℝ => Real.log (z / d₀)) (1 / x) x :=
      (((hasDerivAt_id x).div_const d₀).log hxd).congr_deriv (by dsimp [id]; field_simp [hx.ne', hd₀.ne'])
    exact ((d1.sub d2).sub d3).congr_deriv (by field_simp [hx.ne', hd₀.ne']; ring)
  have hd0_val : h d₀ = 0 := by simp [h, div_self hd₀.ne']
  have hU_val : 0 ≤ h U := by dsimp [h]; linarith
  let xs : ℝ := 1 / (2 * c * d₀)
  have hxs_gt : d₀ < xs := by
    dsimp [xs]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hnonneg : 0 ≤ h u := by
    rcases le_or_gt u d₀ with h1 | h1
    · have hanti : AntitoneOn h (Set.Ioc 0 d₀) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 d₀)
        · exact fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt
        · exact fun x hx => (hderiv x (interior_subset hx).1).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hderiv x hx'.1).deriv]
          apply div_nonpos_of_nonpos_of_nonneg
          · have hfac : 0 ≤ 1 - 2 * c * d₀ * x := by nlinarith [hx'.1, hx'.2]
            nlinarith [hx'.2]
          · exact mul_nonneg hd₀.le hx'.1.le
      rw [← hd0_val]
      exact hanti ⟨hu0, h1⟩ ⟨hd₀, le_rfl⟩ h1
    · rcases le_or_gt u xs with h2 | h2
      · have hmono : MonotoneOn h (Set.Icc d₀ xs) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc d₀ xs)
          · exact fun x hx => (hderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt
          · exact fun x hx =>
              (hderiv x (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt
          · intro x hx
            have hx' := interior_subset hx
            have hx0 : 0 < x := by linarith [hx'.1]
            rw [(hderiv x hx0).deriv]
            apply div_nonneg
            · have hfac : 0 ≤ 1 - 2 * c * d₀ * x := by
                have hmul : 2 * c * d₀ * x ≤ 2 * c * d₀ * xs :=
                  mul_le_mul_of_nonneg_left hx'.2 (by positivity)
                have hxs_eq : 2 * c * d₀ * xs = 1 := by dsimp [xs]; field_simp [hc0.ne', hd₀.ne']
                linarith
              exact mul_nonneg (by linarith [hx'.1]) hfac
            · exact mul_nonneg hd₀.le hx0.le
        rw [← hd0_val]
        exact hmono ⟨le_rfl, hxs_gt.le⟩ ⟨h1.le, h2⟩ h1.le
      · have hanti : AntitoneOn h (Set.Icc xs U) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc xs U)
          · exact fun x hx => (hderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt
          · exact fun x hx =>
              (hderiv x (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt
          · intro x hx
            have hx' := interior_subset hx
            have hx0 : 0 < x := by linarith [hx'.1]
            rw [(hderiv x hx0).deriv]
            apply div_nonpos_of_nonpos_of_nonneg
            · have hfac : 1 - 2 * c * d₀ * x ≤ 0 := by
                have hmul : 2 * c * d₀ * xs ≤ 2 * c * d₀ * x :=
                  mul_le_mul_of_nonneg_left hx'.1 (by positivity)
                have hxs_eq : 2 * c * d₀ * xs = 1 := by dsimp [xs]; field_simp [hc0.ne', hd₀.ne']
                linarith
              exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx'.1]) hfac
            · exact mul_nonneg hd₀.le hx0.le
        exact hU_val.trans (hanti ⟨h2.le, huU⟩ ⟨by linarith, le_rfl⟩ huU)
  dsimp only [h] at hnonneg
  linarith

private lemma phi_antitone {r : ℕ} (hr : 2 ≤ r) {m U₁ lam : ℝ}
    (hm : m ≤ U₁) (hU : U₁ ≤ lam) (hle : lam ≤ (r : ℝ) * m) :
    lam * (((r : ℝ) * m - lam) / ((r : ℝ) - 1)) ^ (r - 1) ≤
      U₁ * (((r : ℝ) * m - U₁) / ((r : ℝ) - 1)) ^ (r - 1) := by
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  let f : ℝ → ℝ := fun x => x * (((r : ℝ) * m - x) / ((r : ℝ) - 1)) ^ (r - 1)
  have hderiv : ∀ x : ℝ, HasDerivAt f
      (((r : ℝ) * (m - x) / ((r : ℝ) - 1)) *
        (((r : ℝ) * m - x) / ((r : ℝ) - 1)) ^ (r - 2)) x := by
    intro x
    have d1 : HasDerivAt (fun z : ℝ => z) 1 x := hasDerivAt_id x
    have d_in : HasDerivAt (fun z : ℝ => ((r : ℝ) * m - z) / ((r : ℝ) - 1))
        ((-1 : ℝ) / ((r : ℝ) - 1)) x := by
      have h0 := (hasDerivAt_const x ((r : ℝ) * m)).sub (hasDerivAt_id x)
      simpa using h0.div_const ((r : ℝ) - 1)
    have d_pow := d_in.pow (r - 1)
    refine (d1.mul d_pow).congr_deriv ?_
    have hpow : (((r : ℝ) * m - x) / ((r : ℝ) - 1)) ^ (r - 1) =
        (((r : ℝ) * m - x) / ((r : ℝ) - 1)) ^ (r - 2) *
          (((r : ℝ) * m - x) / ((r : ℝ) - 1)) := by
      rw [← pow_succ, show r - 2 + 1 = r - 1 by omega]
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
    have hsub2 : r - 1 - 1 = r - 2 := by omega
    simp only [Pi.pow_apply]
    rw [hsub2, hr1_cast, hpow]
    field_simp [hr1.ne']
    ring
  have hanti : AntitoneOn f (Set.Icc U₁ ((r : ℝ) * m)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc U₁ ((r : ℝ) * m))
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x).deriv]
      apply mul_nonpos_of_nonpos_of_nonneg
      · apply div_nonpos_of_nonpos_of_nonneg _ hr1.le
        have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        nlinarith [hx'.1]
      · exact pow_nonneg (div_nonneg (by linarith [hx'.2]) hr1.le) (r - 2)
  exact hanti ⟨le_rfl, by linarith⟩ ⟨hU, hle⟩ hU

private lemma log_le_of_taylor {y b : ℝ} (hy : 0 < y) (hb : 0 ≤ b) (k : ℕ)
    (h : y ≤ ∑ i ∈ Finset.range k, b ^ i / (i.factorial : ℝ)) :
    Real.log y ≤ b :=
  (Real.log_le_iff_le_exp hy).mpr (h.trans (Real.sum_le_exp_of_nonneg hb k))

private lemma exp_le_of_taylor {x B : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) (hk : 0 < k)
    (h : (∑ i ∈ Finset.range k, x ^ i / (i.factorial : ℝ)) +
      x ^ k * ((k : ℝ) + 1) / ((k.factorial : ℝ) * (k : ℝ)) ≤ B) :
    Real.exp x ≤ B :=
  (Real.exp_bound' hx0 hx1 hk).trans h

private lemma det_smul_one_add_of_const {r : ℕ} (hr : 1 ≤ r) (a b : ℤ) :
    ((a • (1 : Matrix (Fin r) (Fin r) ℤ)) + Matrix.of (fun _ _ => b)).det =
      a ^ (r - 1) * (a + (r : ℤ) * b) := by
  let i0 : Fin r := ⟨0, hr⟩
  let M : Matrix (Fin r) (Fin r) ℤ := a • 1 + Matrix.of (fun _ _ => b)
  let L : Matrix (Fin r) (Fin r) ℤ :=
    Matrix.of fun i j => if i = j then 1 else if j = i0 then -1 else 0
  let R : Matrix (Fin r) (Fin r) ℤ :=
    Matrix.of fun i j => if i = j then 1 else if j = i0 then 1 else 0
  let T : Matrix (Fin r) (Fin r) ℤ :=
    Matrix.of fun i j =>
      if i = i0 then (if j = i0 then a + (r : ℤ) * b else b)
      else if i = j then a else 0
  have hM_apply : ∀ i j : Fin r, M i j = (if i = j then a else 0) + b := fun i j => by
    change (a • (1 : Matrix (Fin r) (Fin r) ℤ)) i j + b = _
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h]
  have hLM : ∀ i j : Fin r, (L * M) i j =
      if i = i0 then (if j = i0 then a + b else b)
      else (if j = i0 then -a else if i = j then a else 0) := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hi : i = i0
    · subst hi
      rw [Finset.sum_eq_single i0]
      · rw [hM_apply]
        by_cases hj : j = i0
        · subst hj; simp [L]
        · simp [L, hj, Ne.symm hj]
      · intro k _ hki; simp [L, hki, hki.symm]
      · intro h; exact absurd (Finset.mem_univ i0) h
    · have hpair : ∑ k : Fin r, L i k * M k j = L i i * M i j + L i i0 * M i0 j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        rw [Finset.sum_eq_single i0]
        · intro k hk hk0
          have hki : k ≠ i := Finset.ne_of_mem_erase hk
          simp [L, hki.symm, hk0]
        · intro h
          exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i0⟩) h
      rw [hpair, hM_apply, hM_apply]
      have hLii : L i i = 1 := by simp [L]
      have hLi0 : L i i0 = -1 := by simp [L, hi]
      rw [hLii, hLi0]
      by_cases hj0 : j = i0
      · subst hj0; simp [hi]
      · by_cases hij : i = j
        · subst hij; simp [hi, Ne.symm hi]
        · simp [hi, hij, hj0, Ne.symm hj0]
  have hLMR : L * M * R = T := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hj : j = i0
    · subst hj
      have hRk : ∀ k : Fin r, R k i0 = 1 := fun k => by
        by_cases hk : k = i0 <;> simp [R, hk]
      simp_rw [hRk, mul_one, hLM]
      by_cases hi : i = i0
      · subst hi
        simp only [if_true]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hrest : ∑ k ∈ Finset.univ.erase i0, (if k = i0 then a + b else b) = ((r : ℤ) - 1) * b := by
          have h1 : ∀ k ∈ Finset.univ.erase i0, (if k = i0 then a + b else b) = b := fun k hk =>
            if_neg (Finset.ne_of_mem_erase hk)
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hr, Nat.cast_one]
        rw [if_pos rfl, hrest]
        simp only [T, Matrix.of_apply, if_true]
        ring
      · simp only [hi, if_false, T, Matrix.of_apply]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), if_pos rfl]
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro k hk hki
          have hk0 : k ≠ i0 := Finset.ne_of_mem_erase hk
          simp [hk0, hki.symm]
        · intro h
          exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) h
    · rw [Finset.sum_eq_single j]
      · simp only [R, Matrix.of_apply, if_true, mul_one, hLM, T, hj, if_false]
      · intro k _ hkj; simp [R, hkj, hj]
      · intro h; exact absurd (Finset.mem_univ j) h
  have hL : L.IsLowerTriangular := by
    intro i j hij
    have hlt : i.1 < j.1 := OrderDual.toDual_lt_toDual.mp hij
    have hne : i ≠ j := fun h => by rw [h] at hlt; omega
    have hj0 : j ≠ i0 := fun h => by rw [h] at hlt; dsimp [i0] at hlt; omega
    simp [L, hne, hj0]
  have hR : R.IsLowerTriangular := by
    intro i j hij
    have hlt : i.1 < j.1 := OrderDual.toDual_lt_toDual.mp hij
    have hne : i ≠ j := fun h => by rw [h] at hlt; omega
    have hj0 : j ≠ i0 := fun h => by rw [h] at hlt; dsimp [i0] at hlt; omega
    simp [R, hne, hj0]
  have hT : T.IsUpperTriangular := by
    intro i j hij
    have hlt : j.1 < i.1 := hij
    have hne : i ≠ j := fun h => by rw [h] at hlt; omega
    have hi0 : i ≠ i0 := fun h => by rw [h] at hlt; dsimp [i0] at hlt; omega
    simp [T, hne, hi0]
  have hdL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    exact Finset.prod_eq_one fun i _ => by simp [L]
  have hdR : R.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular R hR]
    exact Finset.prod_eq_one fun i _ => by simp [R]
  have hdT : T.det = a ^ (r - 1) * (a + (r : ℤ) * b) := by
    rw [Matrix.det_of_isUpperTriangular hT, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    have h0 : T i0 i0 = a + (r : ℤ) * b := by simp [T]
    have hrest : ∏ i ∈ Finset.univ.erase i0, T i i = a ^ (r - 1) := by
      have hterm : ∀ i ∈ Finset.univ.erase i0, T i i = a := fun i hi => by
        simp [T, Finset.ne_of_mem_erase hi]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    rw [h0, hrest, mul_comm]
  have hdet := congrArg Matrix.det hLMR
  rw [det_mul, det_mul, hdL, hdR, one_mul, mul_one, hdT] at hdet
  exact hdet

-- ============================================================================
-- Section 2: Bordering, Mod-4 Partition, and Quantitative Fischer Inequality
-- ============================================================================

private lemma border_mat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
      (∀ i j, B i j = 1 ∨ B i j = -1) ∧ B.det ^ 2 = (2 ^ n * M.det) ^ 2 := by
  let U : Matrix (Fin 1) (Fin n) ℤ := fun _ _ => 1
  let V : Matrix (Fin n) (Fin 1) ℤ := fun _ _ => 1
  let W : Matrix (Fin n) (Fin n) ℤ := fun i j => 1 - 2 * M i j
  let B := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) U V W
  let e : (Fin 1 ⊕ Fin n) ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (by omega))
  refine ⟨B.reindex e e, ?_, ?_⟩
  · intro i j
    change B (e.symm i) (e.symm j) = 1 ∨ B (e.symm i) (e.symm j) = -1
    generalize e.symm i = ii
    generalize e.symm j = jj
    rcases ii with a | a <;> rcases jj with c | c
    · exact Or.inl (by simp [B, one_apply, Subsingleton.elim a c])
    · exact Or.inl rfl
    · exact Or.inl rfl
    · change 1 - 2 * M a c = 1 ∨ 1 - 2 * M a c = -1
      rcases hM a c with h | h <;> norm_num [h]
  · have hw : W - V * U = (-2 : ℤ) • M := by
      ext i j
      change 1 - 2 * M i j - (∑ _ : Fin 1, (1 : ℤ) * 1) = (-2 : ℤ) * M i j
      simp
    simp only [Matrix.det_reindex_self, B, det_fromBlocks_one₁₁, hw, det_smul, Fintype.card_fin]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2, pow_mul, pow_mul]
    norm_num

private lemma isDet01_of_sq {n : ℕ} (hn : 2 ≤ n) {d : ℤ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (hsq : M.det ^ 2 = d ^ 2) :
    IsDet01 n d := by
  have hpm : M.det = d ∨ M.det = -d := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  rcases hpm with h | h
  · exact ⟨M, hM, h⟩
  · let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    refine ⟨M.submatrix σ id, fun i j => hM (σ i) j, ?_⟩
    rw [Matrix.det_permute, Equiv.Perm.sign_swap (by simp [Fin.ext_iff]), h]
    simp

private lemma mod4_two_block {m : ℕ} (hm : m % 4 = 2)
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : ∀ i j, B i j = 1 ∨ B i j = -1) :
    let G : Matrix (Fin m) (Fin m) ℤ := B * Bᵀ
    ∃ (r s : ℕ) (e : Fin r ⊕ Fin s ≃ Fin m),
      1 ≤ r ∧ r + s = m ∧
      (∀ i j : Fin r, G (e (Sum.inl i)) (e (Sum.inl j)) % 4 = 2) ∧
      (∀ i j : Fin s, G (e (Sum.inr i)) (e (Sum.inr j)) % 4 = 2) ∧
      (∀ (i : Fin r) (j : Fin s), G (e (Sum.inl i)) (e (Sum.inr j)) % 4 = 0) := by
  classical
  intro G
  have hm_pos : 0 < m := by omega
  have hG_diag : ∀ i : Fin m, G i i = (m : ℤ) := by
    intro i
    have hsq (k : Fin m) : B i k * B i k = 1 := by rcases hB i k with h | h <;> simp [h]
    simp [G, Matrix.mul_apply, hsq]
  have hG_even : ∀ i j : Fin m, G i j % 2 = 0 := by
    intro i j
    have ht (k : Fin m) : (B i k * B j k) % 2 = 1 := by
      rcases hB i k with hi | hi <;> rcases hB j k with hj | hj <;> simp [hi, hj]
    have hmod : G i j % 2 = (∑ _k : Fin m, (1 : ℤ)) % 2 := by
      change (∑ k : Fin m, B i k * B j k) % 2 = _
      rw [Finset.sum_int_mod]
      simp_rw [ht]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hmod
    omega
  have hG_tri : ∀ i j k : Fin m, (G i j + G j k + G i k) % 4 = 2 := by
    intro i j k
    have h4 : (4 : ℤ) ∣ (3 * (m : ℤ) - G i j - G j k - G i k) := by
      have hsum_eq : 3 * (m : ℤ) - G i j - G j k - G i k =
          ∑ t : Fin m, ((1 - B i t * B j t) + (1 - B j t * B k t) + (1 - B i t * B k t)) := by
        simp [G, Matrix.mul_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        omega
      have h4each : ∀ t : Fin m,
          (4 : ℤ) ∣ ((1 - B i t * B j t) + (1 - B j t * B k t) + (1 - B i t * B k t)) := by
        intro t
        rcases hB i t with hi | hi <;> rcases hB j t with hj | hj <;> rcases hB k t with hk | hk <;>
          simp [hi, hj, hk]
      rw [hsum_eq]
      exact Finset.dvd_sum fun t _ => h4each t
    obtain ⟨q, hq⟩ := h4
    omega
  let i0 : Fin m := ⟨0, hm_pos⟩
  let A : Finset (Fin m) := Finset.univ.filter fun i => G i0 i % 4 = 2
  let C : Finset (Fin m) := Finset.univ.filter fun i => G i0 i % 4 = 0
  have h0A : i0 ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hG_diag]
    omega
  have hdisj : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro i hiA hiC
    simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiC
    omega
  have hunion : A ∪ C = Finset.univ := by
    ext i
    simp only [A, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hev := hG_even i0 i
    omega
  have hcard : A.card + C.card = m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hApos : 1 ≤ A.card := Finset.one_le_card.mpr ⟨i0, h0A⟩
  let eA : Fin A.card ≃ {x : Fin m // x ∈ A} := (Fintype.equivFinOfCardEq (by simp)).symm
  let eC : Fin C.card ≃ {x : Fin m // x ∈ C} := (Fintype.equivFinOfCardEq (by simp)).symm
  let e : Fin A.card ⊕ Fin C.card ≃ Fin m :=
    { toFun := fun x => match x with | Sum.inl i => (eA i).1 | Sum.inr j => (eC j).1
      invFun := fun x =>
        if hx : x ∈ A then Sum.inl (eA.symm ⟨x, hx⟩)
        else Sum.inr (eC.symm ⟨x, by
          have hmem : x ∈ A ∪ C := by rw [hunion]; exact Finset.mem_univ x
          exact (Finset.mem_union.mp hmem).resolve_left hx⟩)
      left_inv := fun x => by
        cases x with
        | inl i =>
          have hi : (eA i).1 ∈ A := (eA i).2
          simp [hi]
        | inr j =>
          have hjC : (eC j).1 ∈ C := (eC j).2
          have hjA : (eC j).1 ∉ A := Finset.disjoint_right.mp hdisj hjC
          simp [hjA]
      right_inv := fun x => by
        by_cases hx : x ∈ A
        · simp [hx]
        · simp [hx] }
  refine ⟨A.card, C.card, e, hApos, hcard, ?_, ?_, ?_⟩
  · intro i j
    have hi : G i0 (eA i).1 % 4 = 2 := (Finset.mem_filter.mp (eA i).2).2
    have hj : G i0 (eA j).1 % 4 = 2 := (Finset.mem_filter.mp (eA j).2).2
    have ht := hG_tri i0 (eA i).1 (eA j).1
    change G (eA i).1 (eA j).1 % 4 = 2
    omega
  · intro i j
    have hi : G i0 (eC i).1 % 4 = 0 := (Finset.mem_filter.mp (eC i).2).2
    have hj : G i0 (eC j).1 % 4 = 0 := (Finset.mem_filter.mp (eC j).2).2
    have ht := hG_tri i0 (eC i).1 (eC j).1
    change G (eC i).1 (eC j).1 % 4 = 2
    omega
  · intro i j
    have hi : G i0 (eA i).1 % 4 = 2 := (Finset.mem_filter.mp (eA i).2).2
    have hj : G i0 (eC j).1 % 4 = 0 := (Finset.mem_filter.mp (eC j).2).2
    have ht := hG_tri i0 (eA i).1 (eC j).1
    change G (eA i).1 (eC j).1 % 4 = 0
    omega

private lemma herm_eigenvalues_pos_of_det_pos {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℝ} (hH : H.IsHermitian) (hpsd : H.PosSemidef) (hdet : 0 < H.det) :
    ∀ i : α, 0 < hH.eigenvalues i := by
  intro i
  have hnn := hpsd.eigenvalues_nonneg i
  have hne : hH.eigenvalues i ≠ 0 := by
    intro h0
    have hd : H.det = ∏ j : α, hH.eigenvalues j := by
      simpa using hH.det_eq_prod_eigenvalues
    have hz : ∏ j : α, hH.eigenvalues j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
    rw [hz] at hd
    linarith
  exact lt_of_le_of_ne hnn hne.symm

private lemma quad_pos_of_posdef {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℝ} (hH : H.IsHermitian) (hpsd : H.PosSemidef) (hdet : 0 < H.det)
    {v : α → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (H *ᵥ v) := by
  have hpos := herm_eigenvalues_pos_of_det_pos hH hpsd hdet
  let lam : α → ℝ := hH.eigenvalues
  let U : Matrix α α ℝ := (hH.eigenvectorUnitary : Matrix α α ℝ)
  have hspec : H = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hu : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_mul_star_self hH.eigenvectorUnitary)
  let w : α → ℝ := Uᵀ *ᵥ v
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv
    have : v = U *ᵥ w := by simp [w, Matrix.mulVec_mulVec, hu]
    rw [hw0, Matrix.mulVec_zero] at this
    exact this
  have hq : dotProduct v (H *ᵥ v) = ∑ i : α, lam i * w i ^ 2 := by
    rw [hspec]
    have h1 : (U * Matrix.diagonal lam * Uᵀ) *ᵥ v = U *ᵥ (Matrix.diagonal lam *ᵥ w) := by
      simp [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change dotProduct w (Matrix.diagonal lam *ᵥ w) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hq]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : α, w i₀ ≠ 0 := Function.ne_iff.mp hw_ne
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hpos i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hpos i₀) (sq_pos_of_ne_zero hi₀)⟩

private lemma det_pos_of_quad_pos {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.IsHermitian) (hpsd : H.PosSemidef)
    (hq : ∀ v : Fin k → ℝ, v ≠ 0 → 0 < dotProduct v (H *ᵥ v)) :
    0 < H.det := by
  have hd : H.det = ∏ i : Fin k, hH.eigenvalues i := by
    simpa using hH.det_eq_prod_eigenvalues
  rw [hd]
  apply Finset.prod_pos
  intro i _
  have hnn := hpsd.eigenvalues_nonneg i
  have hne : hH.eigenvalues i ≠ 0 := by
    intro h0
    let lam : Fin k → ℝ := hH.eigenvalues
    let U : Matrix (Fin k) (Fin k) ℝ := (hH.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
    let v : Fin k → ℝ := fun j => U j i
    have htu : Uᵀ * U = 1 := by
      simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        (Unitary.coe_star_mul_self hH.eigenvectorUnitary)
    have hv_norm : dotProduct v v = 1 := by
      have hii := congr_fun (congr_fun htu i) i
      simpa [v, Matrix.mul_apply, dotProduct] using hii
    have hv_ne : v ≠ 0 := by intro hv0; rw [hv0] at hv_norm; simp at hv_norm
    have hspec : H = U * Matrix.diagonal lam * Uᵀ := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
    have hUv : Uᵀ *ᵥ v = Pi.single i (1 : ℝ) := by
      ext j
      have hji := congr_fun (congr_fun htu j) i
      simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
        eq_comm] using hji
    have hHv : H *ᵥ v = 0 := by
      calc
        H *ᵥ v = (U * Matrix.diagonal lam * Uᵀ) *ᵥ v := by rw [hspec]
        _ = U *ᵥ (Matrix.diagonal lam *ᵥ (Uᵀ *ᵥ v)) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = U *ᵥ (Matrix.diagonal lam *ᵥ Pi.single i (1 : ℝ)) := by rw [hUv]
        _ = U *ᵥ 0 := by
          congr 1; ext j
          simp [Matrix.mulVec_diagonal, Pi.single_apply]
          intro hj; subst hj; simp [lam, h0]
        _ = 0 := Matrix.mulVec_zero U
    have hpos := hq v hv_ne
    rw [hHv, dotProduct_zero] at hpos
    linarith
  exact lt_of_le_of_ne hnn hne.symm

private lemma fischer_quantitative {r s : ℕ}
    (GA : Matrix (Fin r) (Fin r) ℝ) (X : Matrix (Fin r) (Fin s) ℝ) (GC : Matrix (Fin s) (Fin s) ℝ)
    (hG_herm : (Matrix.fromBlocks GA X Xᵀ GC).IsHermitian)
    (hG_psd : (Matrix.fromBlocks GA X Xᵀ GC).PosSemidef)
    (hG_det : 0 < (Matrix.fromBlocks GA X Xᵀ GC).det) :
    ∃ (hGA : GA.IsHermitian) (_ : GA.PosSemidef) (_ : 0 < GA.det)
      (hGC : GC.IsHermitian) (_ : GC.PosSemidef) (_ : 0 < GC.det),
      (Matrix.fromBlocks GA X Xᵀ GC).det ≤ GA.det * GC.det ∧
      (∀ (LA LC : ℝ), 0 < LA → 0 < LC →
        (∀ i : Fin r, hGA.eigenvalues i ≤ LA) →
        (∀ j : Fin s, hGC.eigenvalues j ≤ LC) →
        (Matrix.fromBlocks GA X Xᵀ GC).det ≤
          GA.det * GC.det * Real.exp (-(∑ i : Fin r, ∑ j : Fin s, X i j ^ 2) / (LA * LC))) := by
  let G := Matrix.fromBlocks GA X Xᵀ GC
  have hG_quad : ∀ w : Fin r ⊕ Fin s → ℝ, 0 ≤ dotProduct w (G *ᵥ w) := fun w => by
    simpa [star_trivial] using Matrix.posSemidef_iff_dotProduct_mulVec.mp hG_psd |>.2 w
  have hGA : GA.IsHermitian := by
    ext i j
    have h := congr_fun (congr_fun hG_herm (Sum.inl i)) (Sum.inl j)
    simpa [G, Matrix.conjTranspose_apply] using h
  have hGC : GC.IsHermitian := by
    ext i j
    have h := congr_fun (congr_fun hG_herm (Sum.inr i)) (Sum.inr j)
    simpa [G, Matrix.conjTranspose_apply] using h
  have hGA_quad : ∀ v : Fin r → ℝ, dotProduct v (GA *ᵥ v) =
      dotProduct (Sum.elim v (0 : Fin s → ℝ)) (G *ᵥ Sum.elim v (0 : Fin s → ℝ)) := by
    intro v
    simp [G, Matrix.fromBlocks_mulVec, dotProduct]
  have hGC_quad : ∀ v : Fin s → ℝ, dotProduct v (GC *ᵥ v) =
      dotProduct (Sum.elim (0 : Fin r → ℝ) v) (G *ᵥ Sum.elim (0 : Fin r → ℝ) v) := by
    intro v
    simp [G, Matrix.fromBlocks_mulVec, dotProduct]
  have hGA_psd : GA.PosSemidef :=
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨hGA, fun v => by simpa [star_trivial, hGA_quad v] using hG_quad (Sum.elim v 0)⟩
  have hGC_psd : GC.PosSemidef :=
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨hGC, fun v => by simpa [star_trivial, hGC_quad v] using hG_quad (Sum.elim 0 v)⟩
  have hGA_det : 0 < GA.det := det_pos_of_quad_pos hGA hGA_psd fun v hv => by
    rw [hGA_quad v]
    apply quad_pos_of_posdef hG_herm hG_psd hG_det
    intro hw; exact hv (funext fun i => by simpa using congr_fun hw (Sum.inl i))
  have hGC_det : 0 < GC.det := det_pos_of_quad_pos hGC hGC_psd fun v hv => by
    rw [hGC_quad v]
    apply quad_pos_of_posdef hG_herm hG_psd hG_det
    intro hw; exact hv (funext fun j => by simpa using congr_fun hw (Sum.inr j))
  have hlamA_pos := herm_eigenvalues_pos_of_det_pos hGA hGA_psd hGA_det
  have hlamC_pos := herm_eigenvalues_pos_of_det_pos hGC hGC_psd hGC_det
  let lamA : Fin r → ℝ := hGA.eigenvalues
  let lamC : Fin s → ℝ := hGC.eigenvalues
  let UA : Matrix (Fin r) (Fin r) ℝ := (hGA.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  let UC : Matrix (Fin s) (Fin s) ℝ := (hGC.eigenvectorUnitary : Matrix (Fin s) (Fin s) ℝ)
  have hUA_spec : GA = UA * Matrix.diagonal lamA * UAᵀ := by
    simpa [UA, lamA, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hGA.spectral_theorem
  have hUC_spec : GC = UC * Matrix.diagonal lamC * UCᵀ := by
    simpa [UC, lamC, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hGC.spectral_theorem
  have hUA_tu : UAᵀ * UA = 1 := by
    simpa [UA, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_star_mul_self hGA.eigenvectorUnitary)
  have hUA_ut : UA * UAᵀ = 1 := by
    simpa [UA, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_mul_star_self hGA.eigenvectorUnitary)
  have hUC_tu : UCᵀ * UC = 1 := by
    simpa [UC, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_star_mul_self hGC.eigenvectorUnitary)
  have hUC_ut : UC * UCᵀ = 1 := by
    simpa [UC, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_mul_star_self hGC.eigenvectorUnitary)
  let DA_nh : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun i => (Real.sqrt (lamA i))⁻¹
  let DC_nh : Matrix (Fin s) (Fin s) ℝ := Matrix.diagonal fun j => (Real.sqrt (lamC j))⁻¹
  let RA : Matrix (Fin r) (Fin r) ℝ := UA * DA_nh * UAᵀ
  let RC : Matrix (Fin s) (Fin s) ℝ := UC * DC_nh * UCᵀ
  let GA_inv : Matrix (Fin r) (Fin r) ℝ := RA * RA
  have hRA_symm : RAᵀ = RA := by
    simp [RA, DA_nh, Matrix.transpose_mul, Matrix.mul_assoc]
  have hRC_symm : RCᵀ = RC := by
    simp [RC, DC_nh, Matrix.transpose_mul, Matrix.mul_assoc]
  have hGA_inv_mul : GA * GA_inv = 1 := by
    have hdiag : Matrix.diagonal lamA * (DA_nh * DA_nh) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i
      have hp : 0 < lamA i := hlamA_pos i
      have hsq : Real.sqrt (lamA i) * Real.sqrt (lamA i) = lamA i := Real.mul_self_sqrt hp.le
      have hne : Real.sqrt (lamA i) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      field_simp [hne]
      linarith
    calc
      GA * GA_inv = (UA * Matrix.diagonal lamA * UAᵀ) *
          ((UA * DA_nh * UAᵀ) * (UA * DA_nh * UAᵀ)) := by rw [hUA_spec]
      _ = UA * (Matrix.diagonal lamA * (DA_nh * DA_nh)) * UAᵀ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc UAᵀ UA, hUA_tu, Matrix.one_mul,
          ← Matrix.mul_assoc UAᵀ UA, hUA_tu, Matrix.one_mul]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hUA_ut]
  have hGA_mul_inv : GA_inv * GA = 1 := by
    have h1 := congrArg Matrix.transpose hGA_inv_mul
    have hinv_symm : GA_invᵀ = GA_inv := by simp [GA_inv, Matrix.transpose_mul, hRA_symm]
    have hGA_symm : GAᵀ = GA := by simpa [conjTranspose_eq_transpose_of_trivial] using hGA.eq
    rw [Matrix.transpose_mul, hinv_symm, hGA_symm, Matrix.transpose_one] at h1
    exact h1
  have hRC_GC_RC : RC * GC * RC = 1 := by
    have hdiag : DC_nh * Matrix.diagonal lamC * DC_nh = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext j
      have hp : 0 < lamC j := hlamC_pos j
      have hsq : Real.sqrt (lamC j) * Real.sqrt (lamC j) = lamC j := Real.mul_self_sqrt hp.le
      have hne : Real.sqrt (lamC j) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      field_simp [hne]
      linarith
    calc
      RC * GC * RC = (UC * DC_nh * UCᵀ) * (UC * Matrix.diagonal lamC * UCᵀ) *
          (UC * DC_nh * UCᵀ) := by rw [hUC_spec]
      _ = UC * (DC_nh * Matrix.diagonal lamC * DC_nh) * UCᵀ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc UCᵀ UC, hUC_tu, Matrix.one_mul,
          ← Matrix.mul_assoc UCᵀ UC, hUC_tu, Matrix.one_mul]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hUC_ut]
  let S : Matrix (Fin s) (Fin s) ℝ := GC - Xᵀ * GA_inv * X
  have hG_det_eq : G.det = GA.det * S.det := by
    let E : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℝ := Matrix.fromBlocks 1 0 (-(Xᵀ * GA_inv)) 1
    have hE_det : E.det = 1 := by simp [E]
    have hEG : E * G = Matrix.fromBlocks GA X 0 S := by
      simp only [E, G, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero,
        Matrix.mul_one, Matrix.neg_mul, Matrix.mul_assoc, hGA_mul_inv, neg_add_cancel, S]
      congr 1
      abel
    have hd := congrArg Matrix.det hEG
    rw [Matrix.det_mul, hE_det, one_mul, Matrix.det_fromBlocks_zero₂₁] at hd
    exact hd
  have hS_quad : ∀ v : Fin s → ℝ, 0 ≤ dotProduct v (S *ᵥ v) := by
    intro v
    let u : Fin r → ℝ := -(GA_inv *ᵥ (X *ᵥ v))
    let w : Fin r ⊕ Fin s → ℝ := Sum.elim u v
    have hw_eval : dotProduct w (G *ᵥ w) = dotProduct v (S *ᵥ v) := by
      have h1 : GA *ᵥ u + X *ᵥ v = 0 := by
        dsimp only [u]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hGA_inv_mul, Matrix.one_mulVec, neg_add_cancel]
      have h2 : Xᵀ *ᵥ u + GC *ᵥ v = S *ᵥ v := by
        simp only [S, Matrix.sub_mulVec, u, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        abel
      change dotProduct (Sum.elim u v) (Matrix.fromBlocks GA X Xᵀ GC *ᵥ Sum.elim u v) = _
      rw [Matrix.fromBlocks_mulVec]
      simp [Sum.elim_comp_inl, Sum.elim_comp_inr, h1, h2, dotProduct]
    rw [← hw_eval]
    exact hG_quad w
  let Y : Matrix (Fin r) (Fin s) ℝ := RA * X * RC
  let M : Matrix (Fin s) (Fin s) ℝ := Yᵀ * Y
  have h1M : RC * S * RC = 1 - M := by
    have hM_eq : M = RC * (Xᵀ * GA_inv * X) * RC := by
      simp [M, Y, GA_inv, Matrix.transpose_mul, hRA_symm, hRC_symm, Matrix.mul_assoc]
    rw [hM_eq]
    calc
      RC * (GC - Xᵀ * GA_inv * X) * RC = RC * GC * RC - RC * (Xᵀ * GA_inv * X) * RC := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = 1 - RC * (Xᵀ * GA_inv * X) * RC := by rw [hRC_GC_RC]
  have h1M_herm : (1 - M).IsHermitian := by
    change (1 - M)ᵀ = 1 - M
    simp [M, Matrix.transpose_sub, Matrix.transpose_mul]
  have h1M_psd : (1 - M).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨h1M_herm, fun v => ?_⟩
    simp only [star_trivial]
    rw [← h1M]
    have hq : dotProduct v ((RC * S * RC) *ᵥ v) = dotProduct (RC *ᵥ v) (S *ᵥ (RC *ᵥ v)) := by
      calc
        dotProduct v ((RC * S * RC) *ᵥ v) = dotProduct v (RC *ᵥ (S *ᵥ (RC *ᵥ v))) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct (RCᵀ *ᵥ v) (S *ᵥ (RC *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct (RC *ᵥ v) (S *ᵥ (RC *ᵥ v)) := by rw [hRC_symm]
    rw [hq]
    exact hS_quad (RC *ᵥ v)
  have hRC_det : RC.det ^ 2 * GC.det = 1 := by
    have h := congrArg Matrix.det hRC_GC_RC
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h
    linarith [show RC.det * GC.det * RC.det = RC.det ^ 2 * GC.det by ring]
  have h1M_det : (1 - M).det = G.det / (GA.det * GC.det) := by
    have h := congrArg Matrix.det h1M
    rw [Matrix.det_mul, Matrix.det_mul] at h
    have hS_eq : S.det = G.det / GA.det := by
      rw [hG_det_eq, mul_div_cancel_left₀ _ hGA_det.ne']
    have hRC2 : RC.det * S.det * RC.det = RC.det ^ 2 * S.det := by ring
    rw [hRC2, hS_eq] at h
    have hRC_inv : RC.det ^ 2 = 1 / GC.det := by
      rw [eq_div_iff hGC_det.ne']; exact hRC_det
    rw [hRC_inv] at h
    rw [← h]
    field_simp [hGA_det.ne', hGC_det.ne']
  have h1M_det_pos : 0 < (1 - M).det := by rw [h1M_det]; positivity
  have hmu_pos := herm_eigenvalues_pos_of_det_pos h1M_herm h1M_psd h1M_det_pos
  have hexp_bound : G.det ≤ GA.det * GC.det * Real.exp (-M.trace) := by
    have hprod : ∏ j : Fin s, h1M_herm.eigenvalues j ≤
        ∏ j : Fin s, Real.exp (h1M_herm.eigenvalues j - 1) := by
      apply Finset.prod_le_prod (fun j _ => (hmu_pos j).le)
      intro j _
      have := Real.add_one_le_exp (h1M_herm.eigenvalues j - 1)
      linarith
    rw [← Real.exp_sum] at hprod
    have htr1M : (1 - M).trace = ∑ j : Fin s, h1M_herm.eigenvalues j := by
      simpa using h1M_herm.trace_eq_sum_eigenvalues
    have hdet1M : (1 - M).det = ∏ j : Fin s, h1M_herm.eigenvalues j := by
      simpa using h1M_herm.det_eq_prod_eigenvalues
    have hsum : ∑ j : Fin s, (h1M_herm.eigenvalues j - 1) = -M.trace := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← htr1M]
      simp [Matrix.trace_sub, Matrix.trace_one]
    rw [hsum, ← hdet1M, h1M_det] at hprod
    exact (div_le_iff₀ (mul_pos hGA_det hGC_det)).mp hprod |>.trans_eq (mul_comm _ _)
  have hM_trace_nonneg : 0 ≤ M.trace := by
    have heq : M.trace = ∑ i : Fin r, ∑ j : Fin s, Y i j ^ 2 := by
      simp only [M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨hGA, hGA_psd, hGA_det, hGC, hGC_psd, hGC_det, ?_, ?_⟩
  · calc
      G.det ≤ GA.det * GC.det * Real.exp (-M.trace) := hexp_bound
      _ ≤ GA.det * GC.det * Real.exp 0 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_pos hGA_det hGC_det).le
      _ = GA.det * GC.det := by simp
  · intro LA LC hLA hLC hleA hleC
    let Z : Matrix (Fin r) (Fin s) ℝ := UAᵀ * X * UC
    have hZ_norm : ∑ i : Fin r, ∑ j : Fin s, Z i j ^ 2 = ∑ i : Fin r, ∑ j : Fin s, X i j ^ 2 := by
      have h1 : (Zᵀ * Z).trace = ∑ i : Fin r, ∑ j : Fin s, Z i j ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 : (Xᵀ * X).trace = ∑ i : Fin r, ∑ j : Fin s, X i j ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [← h1, ← h2]
      have hZZ : Zᵀ * Z = UCᵀ * (Xᵀ * X) * UC := by
        calc
          Zᵀ * Z = (UCᵀ * Xᵀ * UA) * (UAᵀ * X * UC) := by
            simp [Z, Matrix.transpose_mul, Matrix.mul_assoc]
          _ = UCᵀ * Xᵀ * (UA * UAᵀ) * X * UC := by simp only [Matrix.mul_assoc]
          _ = UCᵀ * (Xᵀ * X) * UC := by rw [hUA_ut, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hZZ, Matrix.trace_mul_cycle, hUC_ut, Matrix.one_mul]
    let W : Matrix (Fin r) (Fin s) ℝ := UAᵀ * Y * UC
    have hW_eq : W = DA_nh * Z * DC_nh := by
      calc
        W = UAᵀ * ((UA * DA_nh * UAᵀ) * X * (UC * DC_nh * UCᵀ)) * UC := rfl
        _ = (UAᵀ * UA) * DA_nh * (UAᵀ * X * UC) * DC_nh * (UCᵀ * UC) := by
          simp only [Matrix.mul_assoc]
        _ = DA_nh * Z * DC_nh := by rw [hUA_tu, hUC_tu, Matrix.one_mul, Matrix.mul_one]
    have hM_tr : M.trace = ∑ i : Fin r, ∑ j : Fin s, W i j ^ 2 := by
      have h1 : (Wᵀ * W).trace = ∑ i : Fin r, ∑ j : Fin s, W i j ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [← h1]
      have hWW : Wᵀ * W = UCᵀ * M * UC := by
        calc
          Wᵀ * W = (UCᵀ * Yᵀ * UA) * (UAᵀ * Y * UC) := by
            simp [W, Matrix.transpose_mul, Matrix.mul_assoc]
          _ = UCᵀ * Yᵀ * (UA * UAᵀ) * Y * UC := by simp only [Matrix.mul_assoc]
          _ = UCᵀ * M * UC := by rw [hUA_ut, Matrix.mul_one]; simp only [M, Matrix.mul_assoc]
      rw [hWW, Matrix.trace_mul_cycle, hUC_ut, Matrix.one_mul]
    have hM_lb : (∑ i : Fin r, ∑ j : Fin s, X i j ^ 2) / (LA * LC) ≤ M.trace := by
      rw [← hZ_norm, hM_tr, Finset.sum_div]
      apply Finset.sum_le_sum; intro i _
      rw [Finset.sum_div]
      apply Finset.sum_le_sum; intro j _
      have hWij : W i j = (Real.sqrt (hGA.eigenvalues i))⁻¹ * Z i j *
          (Real.sqrt (hGC.eigenvalues j))⁻¹ := by
        rw [hW_eq]
        simp [DA_nh, DC_nh, lamA, lamC, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [hWij, mul_pow, mul_pow, inv_pow, inv_pow,
        Real.sq_sqrt (hlamA_pos i).le, Real.sq_sqrt (hlamC_pos j).le]
      have heq : (hGA.eigenvalues i)⁻¹ * Z i j ^ 2 * (hGC.eigenvalues j)⁻¹ =
          Z i j ^ 2 / (hGA.eigenvalues i * hGC.eigenvalues j) := by
        field_simp [(hlamA_pos i).ne', (hlamC_pos j).ne']
      rw [heq]
      exact div_le_div_of_nonneg_left (sq_nonneg _)
        (mul_pos (hlamA_pos i) (hlamC_pos j))
        (mul_le_mul (hleA i) (hleC j) (hlamC_pos j).le hLA.le)
    calc
      G.det ≤ GA.det * GC.det * Real.exp (-M.trace) := hexp_bound
      _ ≤ GA.det * GC.det * Real.exp (-(∑ i : Fin r, ∑ j : Fin s, X i j ^ 2) / (LA * LC)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_pos hGA_det hGC_det).le
        apply Real.exp_le_exp.mpr
        rw [neg_div]
        linarith

-- ============================================================================
-- Section 3: Universal Ehlich Block Bounds, Frustrated Triangles & Coherence
-- ============================================================================

private lemma herm_sum_sq_eq {r : ℕ} {H : Matrix (Fin r) (Fin r) ℝ} (hH : H.IsHermitian) :
    ∑ i : Fin r, hH.eigenvalues i ^ 2 = ∑ u : Fin r, ∑ v : Fin r, H u v ^ 2 := by
  let lam : Fin r → ℝ := hH.eigenvalues
  let U : Matrix (Fin r) (Fin r) ℝ := (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  have hspec : H = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have htu : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_star_mul_self hH.eigenvectorUnitary)
  have hsym : ∀ u v, H v u = H u v := fun u v => by
    have := congr_fun (congr_fun hH.eq u) v
    simpa [Matrix.conjTranspose_apply] using this
  have h1 : (H * H).trace = ∑ i : Fin r, lam i ^ 2 := by
    have hm : H * H = U * (Matrix.diagonal lam * Matrix.diagonal lam) * Uᵀ := by
      calc
        H * H = (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) := by rw [hspec]
        _ = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ := by
          simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lam * Matrix.diagonal lam) * Uᵀ := by
          rw [htu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hm, Matrix.trace_mul_cycle, htu, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diagonal_mul_diagonal, pow_two]
  have h2 : (H * H).trace = ∑ u : Fin r, ∑ v : Fin r, H u v ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hsym u v, sq]
  exact h1.symm.trans h2

private lemma herm_shifted_sum_sq {r : ℕ} {H : Matrix (Fin r) (Fin r) ℝ} (hH : H.IsHermitian)
    {m : ℝ} (hdiag : ∀ i : Fin r, H i i = m) :
    ∑ i : Fin r, (hH.eigenvalues i - (m - 2)) ^ 2 =
      4 * (r : ℝ) + ∑ u : Fin r, ∑ v : Fin r, if u = v then 0 else H u v ^ 2 := by
  have hsum : ∑ i : Fin r, hH.eigenvalues i = (r : ℝ) * m := by
    have htr : H.trace = (r : ℝ) * m := by
      simp [Matrix.trace, hdiag]
    have htr' : H.trace = ∑ i : Fin r, hH.eigenvalues i := by
      simpa using hH.trace_eq_sum_eigenvalues
    exact htr'.symm.trans htr
  have hsq : ∑ i : Fin r, hH.eigenvalues i ^ 2 =
      (r : ℝ) * m ^ 2 + ∑ u : Fin r, ∑ v : Fin r, if u = v then 0 else H u v ^ 2 := by
    rw [herm_sum_sq_eq hH]
    have hsplit : ∀ u : Fin r, ∑ v : Fin r, H u v ^ 2 =
        m ^ 2 + ∑ v : Fin r, if u = v then 0 else H u v ^ 2 := by
      intro u
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hdiag u]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), if_pos rfl, zero_add]
      exact Finset.sum_congr rfl fun v hv => by rw [if_neg (Finset.ne_of_mem_erase hv).symm]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hexp : ∑ i : Fin r, (hH.eigenvalues i - (m - 2)) ^ 2 =
      (∑ i : Fin r, hH.eigenvalues i ^ 2) - 2 * (m - 2) * (∑ i : Fin r, hH.eigenvalues i) +
        (r : ℝ) * (m - 2) ^ 2 := by
    have h1 : ∀ i : Fin r, (hH.eigenvalues i - (m - 2)) ^ 2 =
        hH.eigenvalues i ^ 2 - 2 * (m - 2) * hH.eigenvalues i + (m - 2) ^ 2 := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hexp, hsum, hsq]
  ring

private lemma block_det_le_of_upper {r : ℕ} {H : Matrix (Fin r) (Fin r) ℝ}
    (hH : H.IsHermitian) (hpsd : H.PosSemidef) (hdet : 0 < H.det)
    {m U c S2 : ℝ} (hm : 2 < m) (hU : m - 2 < U) (hc0 : 0 < c)
    (hc : c * (U - (m - 2)) ^ 2 ≤ (U - (m - 2)) / (m - 2) - Real.log (U / (m - 2)))
    (hdiag : ∀ i : Fin r, H i i = m)
    (hleU : ∀ i : Fin r, hH.eigenvalues i ≤ U)
    (hS2 : S2 ≤ ∑ i : Fin r, (hH.eigenvalues i - (m - 2)) ^ 2) :
    H.det ≤ (m - 2) ^ r * Real.exp (2 * (r : ℝ) / (m - 2) - c * S2) := by
  have hd0 : 0 < m - 2 := by linarith
  have hpos := herm_eigenvalues_pos_of_det_pos hH hpsd hdet
  have hsum : ∑ i : Fin r, hH.eigenvalues i = (r : ℝ) * m := by
    have htr : H.trace = (r : ℝ) * m := by simp [Matrix.trace, hdiag]
    have htr' : H.trace = ∑ i : Fin r, hH.eigenvalues i := by
      simpa using hH.trace_eq_sum_eigenvalues
    exact htr'.symm.trans htr
  have hlog_sum : ∑ i : Fin r, Real.log (hH.eigenvalues i / (m - 2)) ≤
      2 * (r : ℝ) / (m - 2) - c * S2 := by
    have hpt : ∀ i : Fin r, Real.log (hH.eigenvalues i / (m - 2)) ≤
        (hH.eigenvalues i - (m - 2)) / (m - 2) - c * (hH.eigenvalues i - (m - 2)) ^ 2 :=
      fun i => log_quad_exact hd0 hU hc0 hc (hpos i) (hleU i)
    calc
      ∑ i : Fin r, Real.log (hH.eigenvalues i / (m - 2))
          ≤ ∑ i : Fin r, ((hH.eigenvalues i - (m - 2)) / (m - 2) -
              c * (hH.eigenvalues i - (m - 2)) ^ 2) := Finset.sum_le_sum fun i _ => hpt i
      _ = (∑ i : Fin r, (hH.eigenvalues i - (m - 2))) / (m - 2) -
            c * ∑ i : Fin r, (hH.eigenvalues i - (m - 2)) ^ 2 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ 2 * (r : ℝ) / (m - 2) - c * S2 := by
        have hdiff : ∑ i : Fin r, (hH.eigenvalues i - (m - 2)) = 2 * (r : ℝ) := by
          rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
        rw [hdiff]
        nlinarith
  have hprod_div : ∏ i : Fin r, (hH.eigenvalues i / (m - 2)) = H.det / (m - 2) ^ r := by
    have hdet' : H.det = ∏ i : Fin r, hH.eigenvalues i := by
      simpa using hH.det_eq_prod_eigenvalues
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hdet']
  have hdiv_le : H.det / (m - 2) ^ r ≤ Real.exp (2 * (r : ℝ) / (m - 2) - c * S2) := by
    rw [← hprod_div, ← Real.log_le_iff_le_exp (Finset.prod_pos fun i _ => div_pos (hpos i) hd0),
      Real.log_prod fun i _ => div_ne_zero (hpos i).ne' hd0.ne']
    exact hlog_sum
  exact (div_le_iff₀ (pow_pos hd0 r)).mp hdiv_le |>.trans_eq (mul_comm _ _)

private lemma block_det_le_of_large_eig {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℝ}
    (hH : H.IsHermitian) (hpsd : H.PosSemidef) (hdet : 0 < H.det)
    {m U₁ : ℝ} (hm : m ≤ U₁) (hdiag : ∀ i : Fin r, H i i = m)
    {k : Fin r} (hk : U₁ ≤ hH.eigenvalues k) :
    H.det ≤ U₁ * (((r : ℝ) * m - U₁) / ((r : ℝ) - 1)) ^ (r - 1) := by
  have hpos := herm_eigenvalues_pos_of_det_pos hH hpsd hdet
  have hsum : ∑ i : Fin r, hH.eigenvalues i = (r : ℝ) * m := by
    have htr : H.trace = (r : ℝ) * m := by simp [Matrix.trace, hdiag]
    have htr' : H.trace = ∑ i : Fin r, hH.eigenvalues i := by
      simpa using hH.trace_eq_sum_eigenvalues
    exact htr'.symm.trans htr
  let S := Finset.univ.erase k
  have hS_card : S.card = r - 1 := by simp [S]
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hS_sum : ∑ j ∈ S, hH.eigenvalues j = (r : ℝ) * m - hH.eigenvalues k := by
    have := Finset.add_sum_erase Finset.univ hH.eigenvalues (Finset.mem_univ k)
    change hH.eigenvalues k + ∑ j ∈ S, hH.eigenvalues j = ∑ j, hH.eigenvalues j at this
    linarith
  have hS_nonneg : 0 ≤ ∑ j ∈ S, hH.eigenvalues j := Finset.sum_nonneg fun j _ => (hpos j).le
  have hk_le : hH.eigenvalues k ≤ (r : ℝ) * m := by linarith
  have hwt_sum : ∑ _j ∈ S, (1 : ℝ) / ((r : ℝ) - 1) = 1 := by
    rw [Finset.sum_const, hS_card, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    field_simp [hr1.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted S (fun _ => (1 : ℝ) / ((r : ℝ) - 1))
    hH.eigenvalues (fun _ _ => by positivity) hwt_sum (fun j _ => (hpos j).le)
  have hpow_le : ∏ j ∈ S, hH.eigenvalues j ≤
      (((r : ℝ) * m - hH.eigenvalues k) / ((r : ℝ) - 1)) ^ (r - 1) := by
    have hlhs : (∏ j ∈ S, hH.eigenvalues j ^ ((1 : ℝ) / ((r : ℝ) - 1))) ^ (r - 1) =
        ∏ j ∈ S, hH.eigenvalues j := by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro j _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos j).le,
        Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have h1 : (1 : ℝ) / ((r : ℝ) - 1) * ((r : ℝ) - 1) = 1 := by field_simp [hr1.ne']
      rw [h1, Real.rpow_one]
    have hrhs : ∑ j ∈ S, ((1 : ℝ) / ((r : ℝ) - 1)) * hH.eigenvalues j =
        ((r : ℝ) * m - hH.eigenvalues k) / ((r : ℝ) - 1) := by
      rw [← Finset.mul_sum, hS_sum]; ring
    rw [hrhs] at hamgm
    rw [← hlhs]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hpos j).le _) hamgm (r - 1)
  have hprod_k : H.det ≤ hH.eigenvalues k *
      (((r : ℝ) * m - hH.eigenvalues k) / ((r : ℝ) - 1)) ^ (r - 1) := by
    have hdet' : H.det = ∏ i : Fin r, hH.eigenvalues i := by
      simpa using hH.det_eq_prod_eigenvalues
    rw [hdet', ← Finset.mul_prod_erase Finset.univ hH.eigenvalues (Finset.mem_univ k)]
    exact mul_le_mul_of_nonneg_left hpow_le (hpos k).le
  exact hprod_k.trans (phi_antitone hr hm hk hk_le)

private lemma ehlich_block_bound {r : ℕ} (hr : 1 ≤ r) {H : Matrix (Fin r) (Fin r) ℝ}
    (hH : H.IsHermitian) (hpsd : H.PosSemidef) (hdet : 0 < H.det)
    {m : ℝ} (hm : 2 < m) (hdiag : ∀ i : Fin r, H i i = m)
    (hoff : ∀ u v : Fin r, u ≠ v → 4 ≤ H u v ^ 2) :
    H.det ≤ (m - 2) ^ (r - 1) * (m + 2 * (r : ℝ) - 2) := by
  by_cases hr1 : r = 1
  · subst hr1
    have hH1 : H = Matrix.of (fun _ _ : Fin 1 => m) := by
      ext i j; rw [Subsingleton.elim i j]; exact hdiag j
    rw [hH1, Matrix.det_fin_one]
    simp
  · have hr2 : 2 ≤ r := by omega
    let U₀ : ℝ := m + 2 * (r : ℝ) - 2
    by_cases hex : ∃ k : Fin r, U₀ ≤ hH.eigenvalues k
    · obtain ⟨k, hk⟩ := hex
      have hUge : m ≤ U₀ := by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        dsimp [U₀]; linarith
      have hle := block_det_le_of_large_eig hr2 hH hpsd hdet hUge hdiag hk
      have hsimp : ((r : ℝ) * m - U₀) / ((r : ℝ) - 1) = m - 2 := by
        have hr1_ne : (r : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          linarith
        dsimp [U₀]; field_simp [hr1_ne]; ring
      rw [hsimp, mul_comm] at hle
      exact hle
    · push Not at hex
      have hS2 : 4 * (r : ℝ) ^ 2 ≤ ∑ i : Fin r, (hH.eigenvalues i - (m - 2)) ^ 2 := by
        rw [herm_shifted_sum_sq hH hdiag]
        have hoff_sum : 4 * (r : ℝ) * ((r : ℝ) - 1) ≤
            ∑ u : Fin r, ∑ v : Fin r, if u = v then 0 else H u v ^ 2 := by
          have h1 : ∀ u : Fin r, 4 * ((r : ℝ) - 1) ≤
              ∑ v : Fin r, if u = v then 0 else H u v ^ 2 := by
            intro u
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), if_pos rfl, zero_add]
            have h2 : ∑ _v ∈ Finset.univ.erase u, (4 : ℝ) ≤
                ∑ v ∈ Finset.univ.erase u, if u = v then 0 else H u v ^ 2 := by
              apply Finset.sum_le_sum
              intro v hv
              have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
              rw [if_neg huv]
              exact hoff u v huv
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_sub hr, Nat.cast_one] at h2
            linarith
          have hsum_all := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => h1 u
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_all
          linarith
        linarith
      have hd0 : 0 < m - 2 := by linarith
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hU_gt : m - 2 < U₀ := by dsimp [U₀]; linarith
      have hdiff_eq : U₀ - (m - 2) = 2 * (r : ℝ) := by dsimp [U₀]; ring
      let c : ℝ := ((U₀ - (m - 2)) / (m - 2) - Real.log (U₀ / (m - 2))) / (U₀ - (m - 2)) ^ 2
      have hc0 : 0 < c := by
        dsimp [c]
        apply div_pos _ (sq_pos_of_pos (by linarith))
        have hlt := Real.log_lt_sub_one_of_pos (x := U₀ / (m - 2)) (div_pos (by linarith) hd0) (by
          rw [ne_eq, div_eq_one_iff_eq hd0.ne']; linarith)
        have : U₀ / (m - 2) - 1 = (U₀ - (m - 2)) / (m - 2) := by field_simp [hd0.ne']
        linarith
      have hc_eq : c * (U₀ - (m - 2)) ^ 2 = (U₀ - (m - 2)) / (m - 2) - Real.log (U₀ / (m - 2)) := by
        dsimp [c]; field_simp [(show U₀ - (m - 2) ≠ 0 by linarith)]
      have hle := block_det_le_of_upper hH hpsd hdet hm hU_gt hc0 hc_eq.le hdiag
        (fun i => (hex i).le) hS2
      have hexp_eq : 2 * (r : ℝ) / (m - 2) - c * (4 * (r : ℝ) ^ 2) = Real.log (U₀ / (m - 2)) := by
        have h4r : 4 * (r : ℝ) ^ 2 = (U₀ - (m - 2)) ^ 2 := by rw [hdiff_eq]; ring
        rw [h4r, hc_eq, hdiff_eq]; ring
      rw [hexp_eq, Real.exp_log (div_pos (by linarith) hd0)] at hle
      have hrhs : (m - 2) ^ r * (U₀ / (m - 2)) = (m - 2) ^ (r - 1) * U₀ := by
        have hpow : (m - 2) ^ r = (m - 2) ^ (r - 1) * (m - 2) := by
          rw [← pow_succ, Nat.sub_add_cancel hr]
        rw [hpow]; field_simp [hd0.ne']
      rw [hrhs] at hle
      exact hle

private lemma frustrated_eig_le {r : ℕ} (hr : 3 ≤ r) {H : Matrix (Fin r) (Fin r) ℝ}
    (hH : H.IsHermitian) {m Mr : ℝ} (hdiag : ∀ i : Fin r, H i i = m)
    (hpm : ∀ u v : Fin r, u ≠ v → H u v = 2 ∨ H u v = -2)
    (hfrust : ∃ i j k : Fin r, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ H i j * H j k * H i k = -8)
    (hMr : ∀ a y : ℝ, 0 ≤ a → 0 ≤ y → y ^ 2 = ((r : ℝ) - 1) * (1 - a ^ 2) →
      (a + y) ^ 2 - 4 * a ^ 2 ≤ Mr) :
    ∀ q : Fin r, hH.eigenvalues q ≤ (m - 2) + 2 * Mr := by
  intro q
  let lam : Fin r → ℝ := hH.eigenvalues
  let U : Matrix (Fin r) (Fin r) ℝ := (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  let v : Fin r → ℝ := fun u => U u q
  have htu : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_star_mul_self hH.eigenvectorUnitary)
  have hspec : H = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hnorm : ∑ u : Fin r, v u ^ 2 = 1 := by
    have hqq := congr_fun (congr_fun htu q) q
    simpa [v, Matrix.mul_apply, sq] using hqq
  have heig_eq : dotProduct v (H *ᵥ v) = hH.eigenvalues q := by
    have hUv : Uᵀ *ᵥ v = Pi.single q (1 : ℝ) := by
      ext j
      have hjq := congr_fun (congr_fun htu j) q
      simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
        eq_comm] using hjq
    calc
      dotProduct v (H *ᵥ v) = dotProduct v ((U * Matrix.diagonal lam * Uᵀ) *ᵥ v) := by
        rw [hspec]
      _ = dotProduct v (U *ᵥ (Matrix.diagonal lam *ᵥ (Uᵀ *ᵥ v))) := by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct (Uᵀ *ᵥ v) (Matrix.diagonal lam *ᵥ (Uᵀ *ᵥ v)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct (Pi.single q (1 : ℝ)) (Matrix.diagonal lam *ᵥ Pi.single q (1 : ℝ)) := by
        rw [hUv]
      _ = hH.eigenvalues q := by
        simp [lam, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
  -- Define S = (H - (m - 2) • 1) / 2, with S u u = 1 and S u w ∈ {±1}
  let S : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun u w => if u = w then 1 else H u w / 2
  have hS_sym : ∀ u w, S u w = S w u := by
    intro u w
    have hHsym : H u w = H w u := by
      have := congr_fun (congr_fun hH.eq w) u
      simpa [Matrix.conjTranspose_apply] using this
    by_cases h : u = w
    · subst h; rfl
    · simp [S, h, Ne.symm h, hHsym]
  have hS_pm : ∀ u w, S u w = 1 ∨ S u w = -1 := by
    intro u w
    by_cases h : u = w
    · simp [S, h]
    · simp only [S, Matrix.of_apply, h, if_false]
      rcases hpm u w h with h2 | h2 <;> [left; right] <;> linarith
  have hquad_S : hH.eigenvalues q = (m - 2) + 2 * ∑ u : Fin r, ∑ w : Fin r, S u w * v u * v w := by
    rw [← heig_eq]
    have hH_eq : ∀ u w, H u w = (if u = w then m - 2 else 0) + 2 * S u w := by
      intro u w
      by_cases h : u = w
      · subst h; simp [S, hdiag u]
      · simp [S, h]; ring
    simp only [dotProduct, Matrix.mulVec]
    have hstep : ∑ u : Fin r, v u * ∑ w : Fin r, H u w * v w =
        (m - 2) * ∑ u : Fin r, v u ^ 2 + 2 * ∑ u : Fin r, ∑ w : Fin r, S u w * v u * v w := by
      simp_rw [Finset.mul_sum, hH_eq]
      have hterm : ∀ u w : Fin r, v u * (((if u = w then m - 2 else 0) + 2 * S u w) * v w) =
          (if u = w then (m - 2) * v u ^ 2 else 0) + 2 * (S u w * v u * v w) := by
        intro u w
        by_cases h : u = w
        · subst h; simp; ring
        · simp [h]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      simp [Finset.mul_sum]
    rw [hstep, hnorm, mul_one]
  -- Pick a nonpositive pair (p, t) from the frustrated triangle
  obtain ⟨i, j, k, hij, hjk, hik, hijk⟩ := hfrust
  have hSijk : S i j * S j k * S i k = -1 := by
    simp only [S, Matrix.of_apply, hij, hjk, hik, if_false]
    linarith
  have hneg_pair : ∃ p t : Fin r, p ≠ t ∧ S p t * v p * v t ≤ 0 := by
    have hprod : (S i j * v i * v j) * (S j k * v j * v k) * (S i k * v i * v k) ≤ 0 := by
      have heq : (S i j * v i * v j) * (S j k * v j * v k) * (S i k * v i * v k) =
          (S i j * S j k * S i k) * (v i * v j * v k) ^ 2 := by ring
      rw [heq, hSijk]
      nlinarith [sq_nonneg (v i * v j * v k)]
    by_contra! hall
    have h1 := hall i j hij
    have h2 := hall j k hjk
    have h3 := hall i k hik
    nlinarith [mul_pos h1 h2]
  obtain ⟨p, t, hpt, hSpt_le⟩ := hneg_pair
  have hSpt_eq : S p t * v p * v t = -(|v p| * |v t|) := by
    have habs : |S p t * v p * v t| = |v p| * |v t| := by
      rw [abs_mul, abs_mul]
      rcases hS_pm p t with h1 | h1 <;> simp [h1]
    rw [← habs, abs_of_nonpos hSpt_le, neg_neg]
  have hS_bound : ∑ u : Fin r, ∑ w : Fin r, S u w * v u * v w ≤
      (∑ u : Fin r, |v u|) ^ 2 - 4 * (|v p| * |v t|) := by
    have hpair : ∑ u : Fin r, ∑ w : Fin r, (|v u| * |v w| - S u w * v u * v w) ≥
        4 * (|v p| * |v t|) := by
      let f : Fin r × Fin r → ℝ := fun x => |v x.1| * |v x.2| - S x.1 x.2 * v x.1 * v x.2
      have hf_nn : ∀ x : Fin r × Fin r, 0 ≤ f x := by
        intro x
        dsimp [f]
        have habs : |S x.1 x.2 * v x.1 * v x.2| = |v x.1| * |v x.2| := by
          rw [abs_mul, abs_mul]
          rcases hS_pm x.1 x.2 with h1 | h1 <;> simp [h1]
        linarith [le_abs_self (S x.1 x.2 * v x.1 * v x.2)]
      have hsub : ({(p, t), (t, p)} : Finset (Fin r × Fin r)) ⊆ Finset.univ := Finset.subset_univ _
      have hne_pair : (p, t) ≠ (t, p) := fun h => hpt (Prod.mk.inj h).1
      have hsum_pair : ∑ x ∈ ({(p, t), (t, p)} : Finset (Fin r × Fin r)), f x =
          4 * (|v p| * |v t|) := by
        rw [Finset.sum_pair hne_pair]
        dsimp [f]
        rw [hS_sym t p, mul_comm (S p t * v t) (v p)]
        have htp : S p t * v t * v p = S p t * v p * v t := by ring
        rw [show v p * (S p t * v t) = S p t * v p * v t by ring, hSpt_eq]
        ring
      have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hf_nn x)
      rw [hsum_pair, Fintype.sum_prod_type] at hge
      exact hge
    have hsq : (∑ u : Fin r, |v u|) ^ 2 = ∑ u : Fin r, ∑ w : Fin r, |v u| * |v w| := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
    simp_rw [Finset.sum_sub_distrib] at hpair
    linarith
  -- Choose u₀ ∈ {p, t} minimizing |v u₀|
  let u₀ : Fin r := if |v p| ≤ |v t| then p else t
  let a : ℝ := |v u₀|
  have ha0 : 0 ≤ a := abs_nonneg _
  have ha_sq_le : a ^ 2 ≤ |v p| * |v t| := by
    dsimp [a, u₀]
    split_ifs with hle
    · nlinarith [abs_nonneg (v p)]
    · nlinarith [abs_nonneg (v t)]
  let y : ℝ := ∑ u ∈ Finset.univ.erase u₀, |v u|
  have hy0 : 0 ≤ y := Finset.sum_nonneg fun u _ => abs_nonneg _
  have hy_sq_le : y ^ 2 ≤ ((r : ℝ) - 1) * (1 - a ^ 2) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase u₀) (f := fun u => |v u|)
    have hcard : ((Finset.univ.erase u₀).card : ℝ) = (r : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hsum_sq : ∑ u ∈ Finset.univ.erase u₀, |v u| ^ 2 = 1 - a ^ 2 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun u => v u ^ 2) (Finset.mem_univ u₀)
      have h2 : ∑ u ∈ Finset.univ.erase u₀, |v u| ^ 2 = ∑ u ∈ Finset.univ.erase u₀, v u ^ 2 :=
        Finset.sum_congr rfl fun u _ => sq_abs _
      rw [h2]
      have ha2 : a ^ 2 = v u₀ ^ 2 := sq_abs _
      linarith
    rw [hcard, hsum_sq] at hcs
    exact hcs
  have h1a : 0 ≤ 1 - a ^ 2 := by
    have h1 : a ^ 2 ≤ ∑ u : Fin r, v u ^ 2 := by
      rw [show a ^ 2 = v u₀ ^ 2 from sq_abs _]
      exact Finset.single_le_sum (fun u _ => sq_nonneg _) (Finset.mem_univ u₀)
    linarith
  let y₀ : ℝ := Real.sqrt (((r : ℝ) - 1) * (1 - a ^ 2))
  have hy₀_nn : 0 ≤ y₀ := Real.sqrt_nonneg _
  have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hy₀_sq : y₀ ^ 2 = ((r : ℝ) - 1) * (1 - a ^ 2) :=
    Real.sq_sqrt (mul_nonneg hr1_nn h1a)
  have hy_le : y ≤ y₀ := by
    nlinarith [hy0, hy₀_nn, hy_sq_le, hy₀_sq]
  have hsum_abs : ∑ u : Fin r, |v u| = a + y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
  have hfinal : ∑ u : Fin r, ∑ w : Fin r, S u w * v u * v w ≤ Mr := by
    calc
      ∑ u : Fin r, ∑ w : Fin r, S u w * v u * v w
          ≤ (a + y) ^ 2 - 4 * (|v p| * |v t|) := by rw [← hsum_abs]; exact hS_bound
      _ ≤ (a + y₀) ^ 2 - 4 * a ^ 2 := by nlinarith
      _ ≤ Mr := hMr a y₀ ha0 hy₀_nn hy₀_sq
  rw [hquad_S]
  linarith

private lemma coherent_block_det {r : ℕ} (hr : 1 ≤ r) {H : Matrix (Fin r) (Fin r) ℤ}
    {m : ℤ} (hH_sym : ∀ i j, H i j = H j i) (hdiag : ∀ i, H i i = m)
    (hpm : ∀ i j, i ≠ j → H i j = 2 ∨ H i j = -2)
    (hcoh : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → H i j * H j k * H i k ≠ -8) :
    H.det = (m - 2) ^ (r - 1) * (m + 2 * (r : ℤ) - 2) := by
  let i0 : Fin r := ⟨0, hr⟩
  let s : Fin r → ℤ := fun i => if i = i0 then 1 else H i0 i / 2
  have hs_pm : ∀ i, s i = 1 ∨ s i = -1 := by
    intro i
    by_cases hi : i = i0
    · simp [s, hi]
    · simp only [s, hi, if_false]
      rcases hpm i0 i (Ne.symm hi) with h2 | h2 <;> simp [h2]
  have hH_rank1 : ∀ i j : Fin r, i ≠ j → H i j = 2 * s i * s j := by
    intro i j hij
    by_cases hi : i = i0
    · subst hi
      simp only [s, if_true, if_neg hij.symm, mul_one]
      rcases hpm i0 j hij with h2 | h2 <;> norm_num [h2]
    · by_cases hj : j = i0
      · subst hj
        rw [hH_sym i i0]
        simp only [s, if_true, if_neg hi, mul_one]
        rcases hpm i0 i (Ne.symm hi) with h2 | h2 <;> norm_num [h2]
      · have hne := hcoh i0 i j (Ne.symm hi) hij (Ne.symm hj)
        simp only [s, hi, hj, if_false]
        rcases hpm i0 i (Ne.symm hi) with a | a <;>
          rcases hpm i j hij with b | b <;>
          rcases hpm i0 j (Ne.symm hj) with c | c <;>
          simp_all
  let D : Matrix (Fin r) (Fin r) ℤ := Matrix.diagonal s
  have hD_prod : D * H * D = (m - 2) • (1 : Matrix (Fin r) (Fin r) ℤ) + Matrix.of (fun _ _ => 2) := by
    ext i j
    simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
    by_cases hij : i = j
    · subst j
      rcases hs_pm i with hs1 | hs1 <;> simp [hdiag i, hs1]
    · rw [hH_rank1 i j hij]
      rcases hs_pm i with hi | hi <;> rcases hs_pm j with hj | hj <;> simp [hij, hi, hj]
  have hD_det : D.det ^ 2 = 1 := by
    dsimp only [D]
    rw [Matrix.det_diagonal, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => by rcases hs_pm i with h | h <;> simp [h]
  have hdet_eq := congrArg Matrix.det hD_prod
  rw [det_mul, det_mul, det_smul_one_add_of_const hr (m - 2) 2] at hdet_eq
  have h1 : D.det ^ 2 * H.det = (m - 2) ^ (r - 1) * (m + 2 * (r : ℤ) - 2) := by
    linear_combination hdet_eq
  rw [hD_det, one_mul] at h1
  exact h1

-- ============================================================================
-- Section 4: Block Dichotomy, Surviving-Split Elimination, Witnesses & Main
-- ============================================================================

private lemma frustrated_quad_bound {r Mr a y : ℝ} (hMr_gt : r - 1 ≤ Mr)
    (hdisc : (2 * (Mr - r + 1) * (r + 2) - 4 * (r - 1)) ^ 2 ≤
      4 * ((r + 2) ^ 2 + 4 * (r - 1)) * (Mr - r + 1) ^ 2)
    (hr : 1 ≤ r) (hy2 : y ^ 2 = (r - 1) * (1 - a ^ 2)) :
    (a + y) ^ 2 - 4 * a ^ 2 ≤ Mr := by
  let A : ℝ := (r + 2) ^ 2 + 4 * (r - 1)
  let B : ℝ := 2 * (Mr - r + 1) * (r + 2) - 4 * (r - 1)
  have hA : 0 < A := by dsimp [A]; nlinarith
  have hsq_ge : (2 * a * y) ^ 2 ≤ (Mr - (r - 1) + (r + 2) * a ^ 2) ^ 2 := by
    have hid : 4 * A * ((Mr - (r - 1) + (r + 2) * a ^ 2) ^ 2 -
        4 * a ^ 2 * ((r - 1) * (1 - a ^ 2))) =
        (2 * A * a ^ 2 + B) ^ 2 + (4 * A * (Mr - r + 1) ^ 2 - B ^ 2) := by
      dsimp [A, B]; ring
    have h4 : 0 ≤ (Mr - (r - 1) + (r + 2) * a ^ 2) ^ 2 - 4 * a ^ 2 * ((r - 1) * (1 - a ^ 2)) := by
      nlinarith [sq_nonneg (2 * A * a ^ 2 + B)]
    have h2ay : (2 * a * y) ^ 2 = 4 * a ^ 2 * ((r - 1) * (1 - a ^ 2)) := by
      calc
        (2 * a * y) ^ 2 = 4 * a ^ 2 * y ^ 2 := by ring
        _ = 4 * a ^ 2 * ((r - 1) * (1 - a ^ 2)) := by rw [hy2]
    linarith
  have hrhs_nn : 0 ≤ Mr - (r - 1) + (r + 2) * a ^ 2 := by nlinarith [sq_nonneg a]
  have h2ay_le : 2 * a * y ≤ Mr - (r - 1) + (r + 2) * a ^ 2 := by nlinarith
  nlinarith [hy2]

private lemma ehlich_block_not_coherent_bound {r : ℕ} (hr : 3 ≤ r)
    {H : Matrix (Fin r) (Fin r) ℤ} {m : ℤ} (hm : 2 < (m : ℝ))
    (hH_sym : ∀ i j, H i j = H j i)
    (hH_diag : ∀ i, H i i = m)
    (hH_mod : ∀ i j, H i j % 4 = 2)
    (hH_herm : (H.map (Int.cast : ℤ → ℝ)).IsHermitian)
    (hH_psd : (H.map (Int.cast : ℤ → ℝ)).PosSemidef)
    (hH_det : 0 < (H.map (Int.cast : ℤ → ℝ)).det)
    {U₁ b_big c_big x_big Mr b_fr c_fr x_fr bound : ℝ}
    (hU₁_ge : (m : ℝ) ≤ U₁)
    (hphi_le : U₁ * (((r : ℝ) * (m : ℝ) - U₁) / ((r : ℝ) - 1)) ^ (r - 1) ≤ bound)
    (hb_big0 : 0 ≤ b_big)
    (hlog_big : U₁ / ((m : ℝ) - 2) ≤ ∑ i ∈ Finset.range 9, b_big ^ i / (i.factorial : ℝ))
    (hc_big0 : 0 < c_big)
    (hc_big : c_big * (U₁ - ((m : ℝ) - 2)) ^ 2 ≤ (U₁ - ((m : ℝ) - 2)) / ((m : ℝ) - 2) - b_big)
    (hx_big_ge : 2 * (r : ℝ) / ((m : ℝ) - 2) - c_big * (4 * (r : ℝ) ^ 2 + 64) ≤ x_big)
    (hx_big0 : 0 ≤ x_big) (hx_big1 : x_big ≤ 1)
    (hbig_le : ((m : ℝ) - 2) ^ r *
      ((∑ i ∈ Finset.range 8, x_big ^ i / (i.factorial : ℝ)) +
        x_big ^ 8 * 9 / ((Nat.factorial 8 : ℝ) * 8)) ≤ bound)
    (hMr_ge : (r : ℝ) - 1 ≤ Mr)
    (hMr_disc : (2 * (Mr - (r : ℝ) + 1) * ((r : ℝ) + 2) - 4 * ((r : ℝ) - 1)) ^ 2 ≤
      4 * (((r : ℝ) + 2) ^ 2 + 4 * ((r : ℝ) - 1)) * (Mr - (r : ℝ) + 1) ^ 2)
    (hb_fr0 : 0 ≤ b_fr)
    (hlog_fr : (((m : ℝ) - 2) + 2 * Mr) / ((m : ℝ) - 2) ≤
      ∑ i ∈ Finset.range 9, b_fr ^ i / (i.factorial : ℝ))
    (hc_fr0 : 0 < c_fr)
    (hc_fr : c_fr * (2 * Mr) ^ 2 ≤ (2 * Mr) / ((m : ℝ) - 2) - b_fr)
    (hx_fr_ge : 2 * (r : ℝ) / ((m : ℝ) - 2) - c_fr * (4 * (r : ℝ) ^ 2) ≤ x_fr)
    (hx_fr0 : 0 ≤ x_fr) (hx_fr1 : x_fr ≤ 1)
    (hfr_le : ((m : ℝ) - 2) ^ r *
      ((∑ i ∈ Finset.range 8, x_fr ^ i / (i.factorial : ℝ)) +
        x_fr ^ 8 * 9 / ((Nat.factorial 8 : ℝ) * 8)) ≤ bound) :
    (H.map (Int.cast : ℤ → ℝ)).det ≤ bound ∨
      ((∀ i : Fin r, hH_herm.eigenvalues i ≤ U₁) ∧
        H.det = (m - 2) ^ (r - 1) * (m + 2 * (r : ℤ) - 2)) := by
  let HR : Matrix (Fin r) (Fin r) ℝ := H.map (Int.cast : ℤ → ℝ)
  have hHR_diag : ∀ i : Fin r, HR i i = (m : ℝ) := fun i => by simp [HR, hH_diag i]
  have hd0 : 0 < (m : ℝ) - 2 := by linarith
  have hmod_sq : ∀ u v : Fin r, (4 : ℝ) ≤ HR u v ^ 2 := by
    intro u v
    have hmod := hH_mod u v
    have hint : (4 : ℤ) ≤ H u v ^ 2 := by
      have hne : H u v ≤ -2 ∨ 2 ≤ H u v := by omega
      rcases hne with h | h <;> nlinarith
    have : ((4 : ℤ) : ℝ) ≤ ((H u v ^ 2 : ℤ) : ℝ) := by exact_mod_cast hint
    simpa [HR] using this
  by_cases hbig_eig : ∃ k : Fin r, U₁ ≤ hH_herm.eigenvalues k
  · left
    obtain ⟨k, hk⟩ := hbig_eig
    exact (block_det_le_of_large_eig (by omega) hH_herm hH_psd hH_det hU₁_ge hHR_diag hk).trans
      hphi_le
  · push Not at hbig_eig
    have hleU₁ : ∀ i : Fin r, hH_herm.eigenvalues i ≤ U₁ := fun i => (hbig_eig i).le
    by_cases hbig_off : ∃ i j : Fin r, i ≠ j ∧ H i j ≠ 2 ∧ H i j ≠ -2
    · left
      obtain ⟨i, j, hij, hne2, hnem2⟩ := hbig_off
      have hge36 : (36 : ℝ) ≤ HR i j ^ 2 := by
        have hmod := hH_mod i j
        have h6 : H i j ≤ -6 ∨ 6 ≤ H i j := by omega
        have hint : (36 : ℤ) ≤ H i j ^ 2 := by rcases h6 with h | h <;> nlinarith
        have : ((36 : ℤ) : ℝ) ≤ ((H i j ^ 2 : ℤ) : ℝ) := by exact_mod_cast hint
        simpa [HR] using this
      have hge36' : (36 : ℝ) ≤ HR j i ^ 2 := by
        have hji : HR j i = HR i j := by simp [HR, hH_sym j i]
        rw [hji]; exact hge36
      have hS2 : 4 * (r : ℝ) ^ 2 + 64 ≤ ∑ q : Fin r, (hH_herm.eigenvalues q - ((m : ℝ) - 2)) ^ 2 := by
        rw [herm_shifted_sum_sq hH_herm hHR_diag]
        let f : Fin r × Fin r → ℝ := fun p =>
          if p.1 = p.2 then 0 else HR p.1 p.2 ^ 2 - 4
        have hf_nn : ∀ p : Fin r × Fin r, 0 ≤ f p := by
          intro p; dsimp [f]
          split_ifs with h
          · exact le_rfl
          · linarith [hmod_sq p.1 p.2]
        have hsub : ({(i, j), (j, i)} : Finset (Fin r × Fin r)) ⊆ Finset.univ := Finset.subset_univ _
        have hne_pair : (i, j) ≠ (j, i) := fun h => hij (Prod.mk.inj h).1
        have hexcess : (64 : ℝ) ≤ ∑ u : Fin r, ∑ v : Fin r,
            (if u = v then 0 else HR u v ^ 2 - 4) := by
          have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf_nn p)
          rw [Finset.sum_pair hne_pair, Fintype.sum_prod_type] at hge
          dsimp [f] at hge
          rw [if_neg hij, if_neg hij.symm] at hge
          linarith
        have hbase : ∑ u : Fin r, ∑ v : Fin r, (if u = v then (0 : ℝ) else 4) =
            4 * (r : ℝ) * ((r : ℝ) - 1) := by
          have hrow : ∀ u : Fin r, ∑ v : Fin r, (if u = v then (0 : ℝ) else 4) =
              4 * ((r : ℝ) - 1) := by
            intro u
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), if_pos rfl, zero_add]
            have h1 : ∀ v ∈ Finset.univ.erase u, (if u = v then (0 : ℝ) else 4) = 4 := fun v hv =>
              if_neg (Finset.ne_of_mem_erase hv).symm
            rw [Finset.sum_congr rfl h1, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
            ring
          simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        have hsplit : ∑ u : Fin r, ∑ v : Fin r, (if u = v then (0 : ℝ) else HR u v ^ 2) =
            (∑ u : Fin r, ∑ v : Fin r, (if u = v then (0 : ℝ) else HR u v ^ 2 - 4)) +
            (∑ u : Fin r, ∑ v : Fin r, (if u = v then (0 : ℝ) else 4)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> ring
        rw [hsplit, hbase]
        linarith
      have hlog : Real.log (U₁ / ((m : ℝ) - 2)) ≤ b_big :=
        log_le_of_taylor (div_pos (by linarith) hd0) hb_big0 9 hlog_big
      have hdet_le := block_det_le_of_upper hH_herm hH_psd hH_det hm (by linarith) hc_big0
        (by linarith) hHR_diag hleU₁ hS2
      have hexp_le : Real.exp (2 * (r : ℝ) / ((m : ℝ) - 2) - c_big * (4 * (r : ℝ) ^ 2 + 64)) ≤
          (∑ i ∈ Finset.range 8, x_big ^ i / (i.factorial : ℝ)) +
            x_big ^ 8 * 9 / ((Nat.factorial 8 : ℝ) * 8) := by
        calc
          Real.exp (2 * (r : ℝ) / ((m : ℝ) - 2) - c_big * (4 * (r : ℝ) ^ 2 + 64))
              ≤ Real.exp x_big := Real.exp_le_exp.mpr hx_big_ge
          _ ≤ (∑ i ∈ Finset.range 8, x_big ^ i / (i.factorial : ℝ)) +
                x_big ^ 8 * 9 / ((Nat.factorial 8 : ℝ) * 8) := by
            have hb := exp_le_of_taylor hx_big0 hx_big1 8 (by decide) le_rfl
            have h9 : (8 : ℝ) + 1 = 9 := by norm_num
            simpa [h9] using hb
      calc
        HR.det ≤ ((m : ℝ) - 2) ^ r *
            Real.exp (2 * (r : ℝ) / ((m : ℝ) - 2) - c_big * (4 * (r : ℝ) ^ 2 + 64)) := hdet_le
        _ ≤ ((m : ℝ) - 2) ^ r *
            ((∑ i ∈ Finset.range 8, x_big ^ i / (i.factorial : ℝ)) +
              x_big ^ 8 * 9 / ((Nat.factorial 8 : ℝ) * 8)) :=
          mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hd0.le r)
        _ ≤ bound := hbig_le
    · push Not at hbig_off
      have hpm_int : ∀ i j : Fin r, i ≠ j → H i j = 2 ∨ H i j = -2 := by
        intro i j hij
        by_cases h2 : H i j = 2
        · exact Or.inl h2
        · exact Or.inr (hbig_off i j hij h2)
      by_cases hfrust : ∃ i j k : Fin r, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ H i j * H j k * H i k = -8
      · left
        obtain ⟨i, j, k, hij, hjk, hik, hijk⟩ := hfrust
        have hpm_real : ∀ u v : Fin r, u ≠ v → HR u v = 2 ∨ HR u v = -2 := fun u v huv => by
          rcases hpm_int u v huv with h | h <;> [left; right] <;> simp [HR, h]
        have hfrust_real : ∃ i j k : Fin r, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
            HR i j * HR j k * HR i k = -8 := by
          refine ⟨i, j, k, hij, hjk, hik, ?_⟩
          have : ((H i j * H j k * H i k : ℤ) : ℝ) = ((-8 : ℤ) : ℝ) := by exact_mod_cast hijk
          simpa [HR] using this
        have hle_fr : ∀ q : Fin r, hH_herm.eigenvalues q ≤ ((m : ℝ) - 2) + 2 * Mr :=
          frustrated_eig_le hr hH_herm hHR_diag hpm_real hfrust_real fun a y _ _ hy2 =>
            frustrated_quad_bound hMr_ge hMr_disc (by exact_mod_cast (by omega : 1 ≤ r)) hy2
        have hS2 : 4 * (r : ℝ) ^ 2 ≤ ∑ q : Fin r, (hH_herm.eigenvalues q - ((m : ℝ) - 2)) ^ 2 := by
          rw [herm_shifted_sum_sq hH_herm hHR_diag]
          have hrow : ∀ u : Fin r, 4 * ((r : ℝ) - 1) ≤
              ∑ v : Fin r, if u = v then 0 else HR u v ^ 2 := by
            intro u
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), if_pos rfl, zero_add]
            have h1 : ∑ _v ∈ Finset.univ.erase u, (4 : ℝ) ≤
                ∑ v ∈ Finset.univ.erase u, if u = v then 0 else HR u v ^ 2 := by
              refine Finset.sum_le_sum fun v hv => ?_
              rw [if_neg (Finset.ne_of_mem_erase hv).symm]
              exact hmod_sq u v
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h1
            linarith
          have hall := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hrow u
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hall
          linarith
        have hMr_pos : 0 < Mr := by
          have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          linarith
        have hUfr_gt : (m : ℝ) - 2 < ((m : ℝ) - 2) + 2 * Mr := by linarith
        have hlog : Real.log ((((m : ℝ) - 2) + 2 * Mr) / ((m : ℝ) - 2)) ≤ b_fr :=
          log_le_of_taylor (div_pos (by linarith) hd0) hb_fr0 9 hlog_fr
        have hdet_le := block_det_le_of_upper hH_herm hH_psd hH_det hm hUfr_gt hc_fr0
          (by
            have hsub : ((m : ℝ) - 2) + 2 * Mr - ((m : ℝ) - 2) = 2 * Mr := by ring
            rw [hsub]; linarith)
          hHR_diag hle_fr hS2
        have hexp_le : Real.exp (2 * (r : ℝ) / ((m : ℝ) - 2) - c_fr * (4 * (r : ℝ) ^ 2)) ≤
            (∑ i ∈ Finset.range 8, x_fr ^ i / (i.factorial : ℝ)) +
              x_fr ^ 8 * 9 / ((Nat.factorial 8 : ℝ) * 8) := by
          calc
            Real.exp (2 * (r : ℝ) / ((m : ℝ) - 2) - c_fr * (4 * (r : ℝ) ^ 2))
                ≤ Real.exp x_fr := Real.exp_le_exp.mpr hx_fr_ge
            _ ≤ (∑ i ∈ Finset.range 8, x_fr ^ i / (i.factorial : ℝ)) +
                  x_fr ^ 8 * 9 / ((Nat.factorial 8 : ℝ) * 8) := by
              have hb := exp_le_of_taylor hx_fr0 hx_fr1 8 (by decide) le_rfl
              have h9 : (8 : ℝ) + 1 = 9 := by norm_num
              simpa [h9] using hb
        calc
          HR.det ≤ ((m : ℝ) - 2) ^ r *
              Real.exp (2 * (r : ℝ) / ((m : ℝ) - 2) - c_fr * (4 * (r : ℝ) ^ 2)) := hdet_le
          _ ≤ ((m : ℝ) - 2) ^ r *
              ((∑ i ∈ Finset.range 8, x_fr ^ i / (i.factorial : ℝ)) +
                x_fr ^ 8 * 9 / ((Nat.factorial 8 : ℝ) * 8)) :=
            mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hd0.le r)
          _ ≤ bound := hfr_le
      · push Not at hfrust
        exact Or.inr ⟨hleU₁, coherent_block_det (by omega) hH_sym hH_diag hpm_int hfrust⟩

private lemma not_isDet01_ehlich_split {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) {m target_int : ℤ}
    (hm : 2 < (m : ℝ))
    {GA : Matrix (Fin r) (Fin r) ℤ} {X : Matrix (Fin r) (Fin s) ℤ} {GC : Matrix (Fin s) (Fin s) ℤ}
    (hG_det : (Matrix.fromBlocks GA X Xᵀ GC).det = target_int)
    (hGA_diag : ∀ i, GA i i = m) (hGC_diag : ∀ j, GC j j = m)
    (hGA_mod : ∀ i j, GA i j % 4 = 2) (hGC_mod : ∀ i j, GC i j % 4 = 2)
    (hX_mod : ∀ i j, X i j % 4 = 0)
    (hGA_herm : (GA.map (Int.cast : ℤ → ℝ)).IsHermitian)
    (hGA_psd : (GA.map (Int.cast : ℤ → ℝ)).PosSemidef)
    (hGA_det : 0 < (GA.map (Int.cast : ℤ → ℝ)).det)
    (hGC_herm : (GC.map (Int.cast : ℤ → ℝ)).IsHermitian)
    (hGC_psd : (GC.map (Int.cast : ℤ → ℝ)).PosSemidef)
    (hGC_det : 0 < (GC.map (Int.cast : ℤ → ℝ)).det)
    (hFisch_plain : (Matrix.fromBlocks (GA.map (Int.cast : ℤ → ℝ)) (X.map (Int.cast : ℤ → ℝ))
      (X.map (Int.cast : ℤ → ℝ))ᵀ (GC.map (Int.cast : ℤ → ℝ))).det ≤
      (GA.map (Int.cast : ℤ → ℝ)).det * (GC.map (Int.cast : ℤ → ℝ)).det)
    (hFisch_quant : ∀ LA LC : ℝ, 0 < LA → 0 < LC →
      (∀ i : Fin r, hGA_herm.eigenvalues i ≤ LA) →
      (∀ j : Fin s, hGC_herm.eigenvalues j ≤ LC) →
      (Matrix.fromBlocks (GA.map (Int.cast : ℤ → ℝ)) (X.map (Int.cast : ℤ → ℝ))
        (X.map (Int.cast : ℤ → ℝ))ᵀ (GC.map (Int.cast : ℤ → ℝ))).det ≤
        (GA.map (Int.cast : ℤ → ℝ)).det * (GC.map (Int.cast : ℤ → ℝ)).det *
          Real.exp (-(∑ i : Fin r, ∑ j : Fin s, (X.map (Int.cast : ℤ → ℝ)) i j ^ 2) / (LA * LC)))
    {boundA boundC U₁A U₁C : ℝ} (hU₁A : 0 < U₁A) (hU₁C : 0 < U₁C)
    (hA : (GA.map (Int.cast : ℤ → ℝ)).det ≤ boundA ∨
      ((∀ i : Fin r, hGA_herm.eigenvalues i ≤ U₁A) ∧
        GA.det = (m - 2) ^ (r - 1) * (m + 2 * (r : ℤ) - 2)))
    (hC : (GC.map (Int.cast : ℤ → ℝ)).det ≤ boundC ∨
      ((∀ j : Fin s, hGC_herm.eigenvalues j ≤ U₁C) ∧
        GC.det = (m - 2) ^ (s - 1) * (m + 2 * (s : ℤ) - 2)))
    (hnumA : boundA * (((m : ℝ) - 2) ^ (s - 1) * ((m : ℝ) + 2 * (s : ℝ) - 2)) < (target_int : ℝ))
    (hnumC : (((m : ℝ) - 2) ^ (r - 1) * ((m : ℝ) + 2 * (r : ℝ) - 2)) * boundC < (target_int : ℝ))
    (hnumX : (((m : ℝ) - 2) ^ (r - 1) * ((m : ℝ) + 2 * (r : ℝ) - 2)) *
      (((m : ℝ) - 2) ^ (s - 1) * ((m : ℝ) + 2 * (s : ℝ) - 2)) *
      (U₁A * U₁C / (U₁A * U₁C + 16)) < (target_int : ℝ))
    (hnum_pure : ((m - 2) ^ (r - 1) * (m + 2 * (r : ℤ) - 2)) *
      ((m - 2) ^ (s - 1) * (m + 2 * (s : ℤ) - 2)) ≠ target_int) :
    False := by
  have hGR_eq : (Matrix.fromBlocks (GA.map (Int.cast : ℤ → ℝ)) (X.map (Int.cast : ℤ → ℝ))
      (X.map (Int.cast : ℤ → ℝ))ᵀ (GC.map (Int.cast : ℤ → ℝ))).det = (target_int : ℝ) := by
    have hmap : Matrix.fromBlocks (GA.map (Int.cast : ℤ → ℝ)) (X.map (Int.cast : ℤ → ℝ))
        (X.map (Int.cast : ℤ → ℝ))ᵀ (GC.map (Int.cast : ℤ → ℝ)) =
        (Matrix.fromBlocks GA X Xᵀ GC).map (Int.cast : ℤ → ℝ) := by
      ext (i | i) (j | j) <;> simp
    rw [hmap, ← Int.cast_det, hG_det]
  have hGA_eh : (GA.map (Int.cast : ℤ → ℝ)).det ≤
      ((m : ℝ) - 2) ^ (r - 1) * ((m : ℝ) + 2 * (r : ℝ) - 2) := by
    apply ehlich_block_bound hr hGA_herm hGA_psd hGA_det hm (fun i => by simp [hGA_diag i])
    intro u v _
    have hmod := hGA_mod u v
    have hint : (4 : ℤ) ≤ GA u v ^ 2 := by
      have h : GA u v ≤ -2 ∨ 2 ≤ GA u v := by omega
      rcases h with h | h <;> nlinarith
    have : ((4 : ℤ) : ℝ) ≤ ((GA u v ^ 2 : ℤ) : ℝ) := by exact_mod_cast hint
    simpa using this
  have hGC_eh : (GC.map (Int.cast : ℤ → ℝ)).det ≤
      ((m : ℝ) - 2) ^ (s - 1) * ((m : ℝ) + 2 * (s : ℝ) - 2) := by
    apply ehlich_block_bound hs hGC_herm hGC_psd hGC_det hm (fun j => by simp [hGC_diag j])
    intro u v _
    have hmod := hGC_mod u v
    have hint : (4 : ℤ) ≤ GC u v ^ 2 := by
      have h : GC u v ≤ -2 ∨ 2 ≤ GC u v := by omega
      rcases h with h | h <;> nlinarith
    have : ((4 : ℤ) : ℝ) ≤ ((GC u v ^ 2 : ℤ) : ℝ) := by exact_mod_cast hint
    simpa using this
  rcases hA with hAb | ⟨hAeig, hAdet⟩
  · have hmul : (GA.map (Int.cast : ℤ → ℝ)).det * (GC.map (Int.cast : ℤ → ℝ)).det ≤
        boundA * (((m : ℝ) - 2) ^ (s - 1) * ((m : ℝ) + 2 * (s : ℝ) - 2)) :=
      mul_le_mul hAb hGC_eh hGC_det.le (hGA_det.le.trans hAb)
    linarith [hFisch_plain, hGR_eq]
  · rcases hC with hCb | ⟨hCeig, hCdet⟩
    · have hpA_nn : 0 ≤ ((m : ℝ) - 2) ^ (r - 1) * ((m : ℝ) + 2 * (r : ℝ) - 2) :=
        hGA_det.le.trans hGA_eh
      have hmul : (GA.map (Int.cast : ℤ → ℝ)).det * (GC.map (Int.cast : ℤ → ℝ)).det ≤
          (((m : ℝ) - 2) ^ (r - 1) * ((m : ℝ) + 2 * (r : ℝ) - 2)) * boundC :=
        mul_le_mul hGA_eh hCb hGC_det.le hpA_nn
      linarith [hFisch_plain, hGR_eq]
    · by_cases hX0 : ∀ i j, X i j = 0
      · have hX_eq : X = 0 := by ext i j; exact hX0 i j
        rw [hX_eq, Matrix.transpose_zero, Matrix.det_fromBlocks_zero₁₂, hAdet, hCdet] at hG_det
        exact hnum_pure hG_det
      · push Not at hX0
        obtain ⟨i₀, j₀, hXne⟩ := hX0
        have hX16 : (16 : ℝ) ≤ ∑ i : Fin r, ∑ j : Fin s, (X.map (Int.cast : ℤ → ℝ)) i j ^ 2 := by
          have hmod := hX_mod i₀ j₀
          have hint : (16 : ℤ) ≤ X i₀ j₀ ^ 2 := by
            have h : X i₀ j₀ ≤ -4 ∨ 4 ≤ X i₀ j₀ := by omega
            rcases h with h | h <;> nlinarith
          have hr16 : (16 : ℝ) ≤ (X.map (Int.cast : ℤ → ℝ)) i₀ j₀ ^ 2 := by
            have : ((16 : ℤ) : ℝ) ≤ ((X i₀ j₀ ^ 2 : ℤ) : ℝ) := by exact_mod_cast hint
            simpa using this
          have hle1 : (X.map (Int.cast : ℤ → ℝ)) i₀ j₀ ^ 2 ≤
              ∑ j : Fin s, (X.map (Int.cast : ℤ → ℝ)) i₀ j ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ j₀)
          have hle2 : (∑ j : Fin s, (X.map (Int.cast : ℤ → ℝ)) i₀ j ^ 2) ≤
              ∑ i : Fin r, ∑ j : Fin s, (X.map (Int.cast : ℤ → ℝ)) i j ^ 2 :=
            Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
              (Finset.mem_univ i₀)
          linarith
        have hq := hFisch_quant U₁A U₁C hU₁A hU₁C hAeig hCeig
        have hprod_pos : 0 < U₁A * U₁C := mul_pos hU₁A hU₁C
        have hexp_le : Real.exp (-(∑ i : Fin r, ∑ j : Fin s, (X.map (Int.cast : ℤ → ℝ)) i j ^ 2) /
            (U₁A * U₁C)) ≤ U₁A * U₁C / (U₁A * U₁C + 16) := by
          have h1 : Real.exp (-(∑ i : Fin r, ∑ j : Fin s, (X.map (Int.cast : ℤ → ℝ)) i j ^ 2) /
              (U₁A * U₁C)) ≤ Real.exp (-(16 / (U₁A * U₁C))) := by
            apply Real.exp_le_exp.mpr
            rw [neg_div]
            exact neg_le_neg (div_le_div_of_nonneg_right hX16 hprod_pos.le)
          have h2 : Real.exp (-(16 / (U₁A * U₁C))) ≤ U₁A * U₁C / (U₁A * U₁C + 16) := by
            rw [Real.exp_neg]
            have hadd := Real.add_one_le_exp (16 / (U₁A * U₁C))
            have hpos_lhs : 0 < 16 / (U₁A * U₁C) + 1 := by positivity
            have hinv : (Real.exp (16 / (U₁A * U₁C)))⁻¹ ≤ (16 / (U₁A * U₁C) + 1)⁻¹ :=
              inv_anti₀ hpos_lhs hadd
            have heq : (16 / (U₁A * U₁C) + 1)⁻¹ = U₁A * U₁C / (U₁A * U₁C + 16) := by
              field_simp [hprod_pos.ne', (show U₁A * U₁C + 16 ≠ 0 by positivity)]
              ring
            linarith
          exact h1.trans h2
        have hGA_val : (GA.map (Int.cast : ℤ → ℝ)).det =
            ((m : ℝ) - 2) ^ (r - 1) * ((m : ℝ) + 2 * (r : ℝ) - 2) := by
          rw [← Int.cast_det, hAdet]; push_cast; rfl
        have hGC_val : (GC.map (Int.cast : ℤ → ℝ)).det =
            ((m : ℝ) - 2) ^ (s - 1) * ((m : ℝ) + 2 * (s : ℝ) - 2) := by
          rw [← Int.cast_det, hCdet]; push_cast; rfl
        rw [hGR_eq, hGA_val, hGC_val] at hq
        have hprod_nn : 0 ≤ (((m : ℝ) - 2) ^ (r - 1) * ((m : ℝ) + 2 * (r : ℝ) - 2)) *
            (((m : ℝ) - 2) ^ (s - 1) * ((m : ℝ) + 2 * (s : ℝ) - 2)) := by
          rw [← hGA_val, ← hGC_val]; exact mul_nonneg hGA_det.le hGC_det.le
        have hfinal := hq.trans (mul_le_mul_of_nonneg_left hexp_le hprod_nn)
        linarith

private lemma mod4_two_decompose {n m : ℕ} (hnm : n + 1 = m) (hm2 : 2 < m) (hm4 : m % 4 = 2)
    (g : ℕ) (hg : 0 < g) (hdet_01 : IsDet01 n g)
    (hs0_lt : (((m : ℝ) - 2) ^ (m - 1) * (3 * (m : ℝ) - 2)) < (((2 : ℝ) ^ n * (g : ℝ)) ^ 2)) :
    ∃ (r s : ℕ) (_ : 1 ≤ r) (_ : 1 ≤ s) (_ : r + s = m)
      (GA : Matrix (Fin r) (Fin r) ℤ) (X : Matrix (Fin r) (Fin s) ℤ)
      (GC : Matrix (Fin s) (Fin s) ℤ)
      (hGA : (GA.map (Int.cast : ℤ → ℝ)).IsHermitian)
      (_ : (GA.map (Int.cast : ℤ → ℝ)).PosSemidef)
      (_ : 0 < (GA.map (Int.cast : ℤ → ℝ)).det)
      (hGC : (GC.map (Int.cast : ℤ → ℝ)).IsHermitian)
      (_ : (GC.map (Int.cast : ℤ → ℝ)).PosSemidef)
      (_ : 0 < (GC.map (Int.cast : ℤ → ℝ)).det),
      (Matrix.fromBlocks GA X Xᵀ GC).det = ((2 : ℤ) ^ n * (g : ℤ)) ^ 2 ∧
      (∀ i j, GA i j = GA j i) ∧ (∀ i j, GC i j = GC j i) ∧
      (∀ i, GA i i = (m : ℤ)) ∧ (∀ j, GC j j = (m : ℤ)) ∧
      (∀ i j, GA i j % 4 = 2) ∧ (∀ i j, GC i j % 4 = 2) ∧ (∀ i j, X i j % 4 = 0) ∧
      (Matrix.fromBlocks (GA.map (Int.cast : ℤ → ℝ)) (X.map (Int.cast : ℤ → ℝ))
        (X.map (Int.cast : ℤ → ℝ))ᵀ (GC.map (Int.cast : ℤ → ℝ))).det ≤
        (GA.map (Int.cast : ℤ → ℝ)).det * (GC.map (Int.cast : ℤ → ℝ)).det ∧
      (∀ LA LC : ℝ, 0 < LA → 0 < LC →
        (∀ i : Fin r, hGA.eigenvalues i ≤ LA) →
        (∀ j : Fin s, hGC.eigenvalues j ≤ LC) →
        (Matrix.fromBlocks (GA.map (Int.cast : ℤ → ℝ)) (X.map (Int.cast : ℤ → ℝ))
          (X.map (Int.cast : ℤ → ℝ))ᵀ (GC.map (Int.cast : ℤ → ℝ))).det ≤
          (GA.map (Int.cast : ℤ → ℝ)).det * (GC.map (Int.cast : ℤ → ℝ)).det *
            Real.exp (-(∑ i : Fin r, ∑ j : Fin s, (X.map (Int.cast : ℤ → ℝ)) i j ^ 2) / (LA * LC))) := by
  subst hnm
  obtain ⟨M, hM, hMdet⟩ := hdet_01
  obtain ⟨B, hB, hBdet⟩ := border_mat M hM
  let G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := B * Bᵀ
  have hG_sym : ∀ i j, G i j = G j i := fun i j => by
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hG_diag : ∀ i, G i i = ((n + 1 : ℕ) : ℤ) := fun i => by
    have hsq (k : Fin (n + 1)) : B i k * B i k = 1 := by rcases hB i k with h | h <;> simp [h]
    simp [G, Matrix.mul_apply, hsq]
  have hG_det : G.det = ((2 : ℤ) ^ n * (g : ℤ)) ^ 2 := by
    simp [G, Matrix.det_mul, Matrix.det_transpose, ← sq, hBdet, hMdet]
  obtain ⟨r, s, e, hr1, hrs, hAA, hCC, hAC⟩ := mod4_two_block hm4 B hB
  by_cases hs0 : s = 0
  · exfalso
    have hG_all2 : ∀ i j : Fin (n + 1), G i j % 4 = 2 := by
      intro i j
      rcases h1 : e.symm i with i' | i'
      · rcases h2 : e.symm j with j' | j'
        · have hi : e (Sum.inl i') = i := by rw [← h1, e.apply_symm_apply]
          have hj : e (Sum.inl j') = j := by rw [← h2, e.apply_symm_apply]
          rw [← hi, ← hj]; exact hAA i' j'
        · exact absurd j'.2 (by omega)
      · exact absurd i'.2 (by omega)
    let BR : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := B.map Int.cast
    let GR : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := G.map Int.cast
    have hGR_eq : GR = BR * BRᵀ := by ext i j; simp [GR, BR, G, Matrix.mul_apply]
    have hGR_herm : GR.IsHermitian := by ext i j; simp [GR, hG_sym j i]
    have hGR_psd : GR.PosSemidef := by
      rw [hGR_eq, ← Matrix.conjTranspose_eq_transpose_of_trivial BR]
      exact Matrix.posSemidef_self_mul_conjTranspose BR
    have hGR_det : GR.det = ((2 : ℝ) ^ n * (g : ℝ)) ^ 2 := by
      rw [← Int.cast_det, hG_det]; push_cast; ring
    have hGR_det_pos : 0 < GR.det := by
      rw [hGR_det]
      have hg' : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
      positivity
    have hm_gt2 : (2 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hm2
    have heh := ehlich_block_bound (by omega : 1 ≤ n + 1) hGR_herm hGR_psd hGR_det_pos hm_gt2
      (fun i => by simp [GR, hG_diag i]) (fun u v _ => by
        have hmod := hG_all2 u v
        have hint : (4 : ℤ) ≤ G u v ^ 2 := by
          have h : G u v ≤ -2 ∨ 2 ≤ G u v := by omega
          rcases h with h | h <;> nlinarith
        have : ((4 : ℤ) : ℝ) ≤ ((G u v ^ 2 : ℤ) : ℝ) := by exact_mod_cast hint
        simpa [GR] using this)
    have h3m : ((n + 1 : ℕ) : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) - 2 = 3 * ((n + 1 : ℕ) : ℝ) - 2 := by ring
    rw [h3m, hGR_det] at heh
    linarith
  · have hs1 : 1 ≤ s := by omega
    let G' : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℤ := G.reindex e.symm e.symm
    let GA : Matrix (Fin r) (Fin r) ℤ := G'.toBlocks₁₁
    let X : Matrix (Fin r) (Fin s) ℤ := G'.toBlocks₁₂
    let GC : Matrix (Fin s) (Fin s) ℤ := G'.toBlocks₂₂
    have hG'_blocks : G' = Matrix.fromBlocks GA X Xᵀ GC := by
      ext (i | i) (j | j)
      · rfl
      · rfl
      · change G (e (Sum.inr i)) (e (Sum.inl j)) = G (e (Sum.inl j)) (e (Sum.inr i))
        exact hG_sym _ _
      · rfl
    have hG'_det : (Matrix.fromBlocks GA X Xᵀ GC).det = ((2 : ℤ) ^ n * (g : ℤ)) ^ 2 := by
      rw [← hG'_blocks, Matrix.det_reindex_self, hG_det]
    let B' : Matrix (Fin r ⊕ Fin s) (Fin (n + 1)) ℤ := B.submatrix e id
    have hG'_BB : G' = B' * B'ᵀ := by
      ext x y
      simp [G', B', G, Matrix.mul_apply]
    let B'R : Matrix (Fin r ⊕ Fin s) (Fin (n + 1)) ℝ := B'.map Int.cast
    let G'R : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℝ :=
      Matrix.fromBlocks (GA.map Int.cast) (X.map Int.cast) (X.map Int.cast)ᵀ (GC.map Int.cast)
    have hG'R_map : G'R = G'.map Int.cast := by
      rw [hG'_blocks]
      ext (i | i) (j | j) <;> simp [G'R]
    have hG'R_eq : G'R = B'R * B'Rᵀ := by
      rw [hG'R_map, hG'_BB]
      ext x y; simp [B'R, Matrix.mul_apply]
    have hG'R_herm : G'R.IsHermitian := by
      rw [hG'R_map]
      ext x y
      simp [G', hG_sym (e y) (e x)]
    have hG'R_psd : G'R.PosSemidef := by
      rw [hG'R_eq, ← Matrix.conjTranspose_eq_transpose_of_trivial B'R]
      exact Matrix.posSemidef_self_mul_conjTranspose B'R
    have hG'R_det_pos : 0 < G'R.det := by
      rw [hG'R_map, ← Int.cast_det, hG'_blocks, hG'_det]
      have hg' : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
      push_cast; positivity
    obtain ⟨hGA, hGA_psd, hGA_det, hGC, hGC_psd, hGC_det, hFp, hFq⟩ :=
      fischer_quantitative (GA.map Int.cast) (X.map Int.cast) (GC.map Int.cast)
        hG'R_herm hG'R_psd hG'R_det_pos
    refine ⟨r, s, hr1, hs1, hrs, GA, X, GC, hGA, hGA_psd, hGA_det, hGC, hGC_psd, hGC_det,
      hG'_det, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFp, hFq⟩
    · intro i j; exact hG_sym (e (Sum.inl i)) (e (Sum.inl j))
    · intro i j; exact hG_sym (e (Sum.inr i)) (e (Sum.inr j))
    · intro i; exact hG_diag (e (Sum.inl i))
    · intro j; exact hG_diag (e (Sum.inr j))
    · intro i j; exact hAA i j
    · intro i j; exact hCC i j
    · intro i j; exact hAC i j

private lemma sum_fin_eq_list_range (n : ℕ) (f : ℕ → ℤ) :
    (∑ i : Fin n, f i.1) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append]
    simp [ih]

private lemma ehlich_isDet01_of_list (r : ℕ) (hr : 2 ≤ r) (d : ℤ)
    (rows : List (List ℤ)) (r_sign : List ℤ)
    (hok01 : (List.range (2 * r - 1)).all (fun i => (List.range (2 * r - 1)).all (fun j =>
      let x := (rows.getD i []).getD j 0
      x == 0 || x == 1)) = true)
    (hok_sign : (List.range (2 * r)).all (fun i =>
      let si := r_sign.getD i 0
      si == 1 || si == -1) = true)
    (hok_ehlich : (List.range (2 * r)).all (fun i => (List.range (2 * r)).all (fun j =>
      let entry : ℕ → ℕ → ℤ := fun a b =>
        if a == 0 || b == 0 then 1 else 1 - 2 * (rows.getD (a - 1) []).getD (b - 1) 0
      let si := r_sign.getD i 0
      let sj := r_sign.getD j 0
      let gij := ((List.range (2 * r)).map (fun k => entry i k * entry j k)).sum
      si * gij * sj ==
        if i == j then (2 * r : ℤ)
        else if (i < r && j < r) || (r ≤ i && r ≤ j) then 2 else 0)) = true)
    (hd_eq : ((2 * (r : ℤ) - 2) ^ (r - 1) * (4 * (r : ℤ) - 2)) ^ 2 =
      ((2 : ℤ) ^ (2 * r - 1) * d) ^ 2) :
    IsDet01 (2 * r - 1) d := by
  let n : ℕ := 2 * r - 1
  let m : ℕ := 2 * r
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => (rows.getD i.1 []).getD j.1 0
  have hM : ∀ i j, M i j = 0 ∨ M i j = 1 := by
    intro i j
    have hi := List.all_eq_true.mp hok01 i.1 (List.mem_range.mpr i.2)
    have hj := List.all_eq_true.mp hi j.1 (List.mem_range.mpr j.2)
    simpa [M] using hj
  let entry : ℕ → ℕ → ℤ := fun a b =>
    if a == 0 || b == 0 then 1 else 1 - 2 * (rows.getD (a - 1) []).getD (b - 1) 0
  let U : Matrix (Fin 1) (Fin n) ℤ := fun _ _ => 1
  let V : Matrix (Fin n) (Fin 1) ℤ := fun _ _ => 1
  let W : Matrix (Fin n) (Fin n) ℤ := fun i j => 1 - 2 * M i j
  let B := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) U V W
  let e : (Fin 1 ⊕ Fin n) ≃ Fin m := finSumFinEquiv.trans (finCongr (by omega))
  let H : Matrix (Fin m) (Fin m) ℤ := B.reindex e e
  have hH_entry : ∀ i j : Fin m, H i j = entry i.1 j.1 := by
    intro i j
    have hi := e.apply_symm_apply i
    have hj := e.apply_symm_apply j
    cases hi_s : e.symm i with
    | inl a =>
      have hi0 : i.1 = 0 := by
        have := congrArg Fin.val hi
        rw [hi_s] at this
        have ha : a = 0 := Subsingleton.elim a 0
        subst ha
        simpa [e, finSumFinEquiv] using this.symm
      cases hj_s : e.symm j with
      | inl c =>
        change B (e.symm i) (e.symm j) = entry i.1 j.1
        rw [hi_s, hj_s]
        change (1 : Matrix (Fin 1) (Fin 1) ℤ) a c = entry i.1 j.1
        rw [Subsingleton.elim a c, Matrix.one_apply_eq]
        simp [hi0, entry]
      | inr c =>
        change B (e.symm i) (e.symm j) = entry i.1 j.1
        rw [hi_s, hj_s]
        change U a c = entry i.1 j.1
        simp [U, hi0, entry]
    | inr a =>
      have hi_val : 1 + a.1 = i.1 := by
        have := congrArg Fin.val hi
        rw [hi_s] at this
        simpa [e, finSumFinEquiv, Fin.natAdd] using this
      have hi0' : i.1 ≠ 0 := by omega
      cases hj_s : e.symm j with
      | inl c =>
        have hj0 : j.1 = 0 := by
          have := congrArg Fin.val hj
          rw [hj_s] at this
          have hc : c = 0 := Subsingleton.elim c 0
          subst hc
          simpa [e, finSumFinEquiv] using this.symm
        change B (e.symm i) (e.symm j) = entry i.1 j.1
        rw [hi_s, hj_s]
        change V a c = entry i.1 j.1
        simp [V, hj0, entry]
      | inr c =>
        have hj_val : 1 + c.1 = j.1 := by
          have := congrArg Fin.val hj
          rw [hj_s] at this
          simpa [e, finSumFinEquiv, Fin.natAdd] using this
        have hj0' : j.1 ≠ 0 := by omega
        have ha_eq : a = ⟨i.1 - 1, by omega⟩ := Fin.ext (show a.1 = i.1 - 1 by omega)
        have hc_eq : c = ⟨j.1 - 1, by omega⟩ := Fin.ext (show c.1 = j.1 - 1 by omega)
        change B (e.symm i) (e.symm j) = entry i.1 j.1
        rw [hi_s, hj_s]
        change W a c = entry i.1 j.1
        simp [W, M, entry, hi0', hj0', ha_eq, hc_eq]
  let D : Matrix (Fin m) (Fin m) ℤ := Matrix.diagonal fun i => r_sign.getD i.1 0
  let K : Matrix (Fin r) (Fin r) ℤ := (2 * (r : ℤ) - 2) • 1 + Matrix.of (fun _ _ => 2)
  let e₂ : Fin r ⊕ Fin r ≃ Fin m := finSumFinEquiv.trans (finCongr (by omega))
  have hD_gram : (D * (H * Hᵀ) * D).reindex e₂.symm e₂.symm = Matrix.fromBlocks K 0 0 K := by
    have hK_apply : ∀ a c : Fin r, K a c = if a = c then (2 * r : ℤ) else 2 := fun a c => by
      change ((2 * (r : ℤ) - 2) • (1 : Matrix (Fin r) (Fin r) ℤ)) a c + 2 = _
      rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h : a = c <;> simp [h]
    have hval : ∀ i j : Fin m, (D * (H * Hᵀ) * D) i j =
        if i.1 == j.1 then (2 * r : ℤ)
        else if (i.1 < r && j.1 < r) || (r ≤ i.1 && r ≤ j.1) then 2 else 0 := by
      intro i j
      have hi := List.all_eq_true.mp hok_ehlich i.1 (List.mem_range.mpr i.2)
      have hj := List.all_eq_true.mp hi j.1 (List.mem_range.mpr j.2)
      have hdot : (H * Hᵀ) i j = ((List.range m).map (fun k => entry i.1 k * entry j.1 k)).sum := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        have hsub : (∑ k : Fin m, H i k * H j k) = ∑ k : Fin m, entry i.1 k.1 * entry j.1 k.1 :=
          Finset.sum_congr rfl fun k _ => by rw [hH_entry i k, hH_entry j k]
        rw [hsub, sum_fin_eq_list_range m (fun k => entry i.1 k * entry j.1 k)]
      have hlhs : (D * (H * Hᵀ) * D) i j =
          (r_sign.getD i.1 0) * (H * Hᵀ) i j * (r_sign.getD j.1 0) := by
        simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hlhs, hdot]
      simpa [entry, m] using hj
    ext (a | a) (c | c)
    · change (D * (H * Hᵀ) * D) (e₂ (Sum.inl a)) (e₂ (Sum.inl c)) = K a c
      rw [hval, hK_apply]
      have ha : (e₂ (Sum.inl a)).1 = a.1 := by simp [e₂, finSumFinEquiv]
      have hc : (e₂ (Sum.inl c)).1 = c.1 := by simp [e₂, finSumFinEquiv]
      rw [ha, hc]
      by_cases h : a = c
      · subst h; simp
      · have hne : a.1 ≠ c.1 := Fin.val_ne_of_ne h
        simp [h, hne, a.2, c.2]
    · change (D * (H * Hᵀ) * D) (e₂ (Sum.inl a)) (e₂ (Sum.inr c)) = 0
      rw [hval]
      have ha : (e₂ (Sum.inl a)).1 = a.1 := by simp [e₂, finSumFinEquiv]
      have hc : (e₂ (Sum.inr c)).1 = r + c.1 := by simp [e₂, finSumFinEquiv, Fin.natAdd]
      rw [ha, hc]
      have hne : a.1 ≠ r + c.1 := by omega
      have hlt : ¬ (r + c.1 < r) := by omega
      have hge : ¬ (r ≤ a.1) := by omega
      simp [hne, hlt, hge]
    · change (D * (H * Hᵀ) * D) (e₂ (Sum.inr a)) (e₂ (Sum.inl c)) = 0
      rw [hval]
      have ha : (e₂ (Sum.inr a)).1 = r + a.1 := by simp [e₂, finSumFinEquiv, Fin.natAdd]
      have hc : (e₂ (Sum.inl c)).1 = c.1 := by simp [e₂, finSumFinEquiv]
      rw [ha, hc]
      have hne : r + a.1 ≠ c.1 := by omega
      have hlt : ¬ (r + a.1 < r) := by omega
      have hge : ¬ (r ≤ c.1) := by omega
      simp [hne, hlt, hge]
    · change (D * (H * Hᵀ) * D) (e₂ (Sum.inr a)) (e₂ (Sum.inr c)) = K a c
      rw [hval, hK_apply]
      have ha : (e₂ (Sum.inr a)).1 = r + a.1 := by simp [e₂, finSumFinEquiv, Fin.natAdd]
      have hc : (e₂ (Sum.inr c)).1 = r + c.1 := by simp [e₂, finSumFinEquiv, Fin.natAdd]
      rw [ha, hc]
      by_cases h : a = c
      · subst h; simp
      · have hne : a.1 ≠ c.1 := Fin.val_ne_of_ne h
        simp [h, hne]
  have hD_det : D.det ^ 2 = 1 := by
    dsimp only [D]
    rw [Matrix.det_diagonal, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ => ?_
    have hi := List.all_eq_true.mp hok_sign i.1 (List.mem_range.mpr i.2)
    have hpm : r_sign.getD i.1 0 = 1 ∨ r_sign.getD i.1 0 = -1 := by simpa using hi
    rcases hpm with h | h <;> (rw [h]; norm_num)
  have hK_det : K.det = (2 * (r : ℤ) - 2) ^ (r - 1) * (4 * (r : ℤ) - 2) := by
    have h1 := det_smul_one_add_of_const (by omega : 1 ≤ r) (2 * (r : ℤ) - 2) 2
    have h2 : (2 * (r : ℤ) - 2) + (r : ℤ) * 2 = 4 * (r : ℤ) - 2 := by ring
    rw [h2] at h1
    exact h1
  have hH_det : H.det ^ 2 = ((2 * (r : ℤ) - 2) ^ (r - 1) * (4 * (r : ℤ) - 2)) ^ 2 := by
    have hd := congrArg Matrix.det hD_gram
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, hK_det,
      det_mul, det_mul, det_mul, det_transpose] at hd
    have h1 : D.det ^ 2 * H.det ^ 2 =
        ((2 * (r : ℤ) - 2) ^ (r - 1) * (4 * (r : ℤ) - 2)) ^ 2 := by
      linear_combination hd
    rw [hD_det, one_mul] at h1
    exact h1
  have hH_border : H.det ^ 2 = ((2 : ℤ) ^ n * M.det) ^ 2 := by
    have hw : W - V * U = (-2 : ℤ) • M := by
      ext i j; change 1 - 2 * M i j - (∑ _ : Fin 1, (1 : ℤ) * 1) = (-2 : ℤ) * M i j; simp
    dsimp only [H]
    rw [Matrix.det_reindex_self]
    simp only [B, det_fromBlocks_one₁₁, hw, det_smul, Fintype.card_fin]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2, pow_mul, pow_mul]
    norm_num
  have hsq : M.det ^ 2 = d ^ 2 := by
    have hpow : ((2 : ℤ) ^ n) ^ 2 * M.det ^ 2 = ((2 : ℤ) ^ n) ^ 2 * d ^ 2 := by
      calc
        _ = ((2 : ℤ) ^ n * M.det) ^ 2 := by ring
        _ = H.det ^ 2 := hH_border.symm
        _ = ((2 * (r : ℤ) - 2) ^ (r - 1) * (4 * (r : ℤ) - 2)) ^ 2 := hH_det
        _ = ((2 : ℤ) ^ n * d) ^ 2 := hd_eq
        _ = _ := by ring
    exact mul_left_cancel₀ (by positivity) hpow
  exact isDet01_of_sq (by omega) M hM hsq

private lemma case_9 : ∃ g : ℕ, ∃ d : ℤ,
    0 < g ∧ ¬ IsDet01 9 g ∧ IsDet01 9 d ∧ (g : ℤ) < d := by
  refine ⟨143, 144, by decide, ?_, ?_, by decide⟩
  · intro h143
    obtain ⟨r, s, hr1, hs1, hrs, GA, X, GC, hGA, hGA_psd, hGA_det, hGC, hGC_psd, hGC_det,
      hGdet, hGA_sym, hGC_sym, hGA_diag, hGC_diag, hGA_mod, hGC_mod, hX_mod, hFp, hFq⟩ :=
      mod4_two_decompose (n := 9) (m := 10) rfl (by decide) (by decide) 143 (by decide) h143 (by norm_num)
    have hGR_eq : (Matrix.fromBlocks (GA.map (Int.cast : ℤ → ℝ)) (X.map (Int.cast : ℤ → ℝ))
        (X.map (Int.cast : ℤ → ℝ))ᵀ (GC.map (Int.cast : ℤ → ℝ))).det =
        (((2 : ℤ) ^ 9 * (143 : ℤ)) ^ 2 : ℤ) := by
      have hmap : Matrix.fromBlocks (GA.map (Int.cast : ℤ → ℝ)) (X.map (Int.cast : ℤ → ℝ))
          (X.map (Int.cast : ℤ → ℝ))ᵀ (GC.map (Int.cast : ℤ → ℝ)) =
          (Matrix.fromBlocks GA X Xᵀ GC).map (Int.cast : ℤ → ℝ) := by
        ext (i | i) (j | j) <;> simp
      rw [hmap, ← Int.cast_det, hGdet]; push_cast; rfl
    have hGA_eh : (GA.map (Int.cast : ℤ → ℝ)).det ≤
        ((10 : ℝ) - 2) ^ (r - 1) * ((10 : ℝ) + 2 * (r : ℝ) - 2) := by
      apply ehlich_block_bound hr1 hGA hGA_psd hGA_det (by norm_num) (fun i => by simp [hGA_diag i])
      intro u v _
      have hmod := hGA_mod u v
      have hint : (4 : ℤ) ≤ GA u v ^ 2 := by
        have h : GA u v ≤ -2 ∨ 2 ≤ GA u v := by omega
        rcases h with h | h <;> nlinarith
      have : ((4 : ℤ) : ℝ) ≤ ((GA u v ^ 2 : ℤ) : ℝ) := by exact_mod_cast hint
      simpa using this
    have hGC_eh : (GC.map (Int.cast : ℤ → ℝ)).det ≤
        ((10 : ℝ) - 2) ^ (s - 1) * ((10 : ℝ) + 2 * (s : ℝ) - 2) := by
      apply ehlich_block_bound hs1 hGC hGC_psd hGC_det (by norm_num) (fun j => by simp [hGC_diag j])
      intro u v _
      have hmod := hGC_mod u v
      have hint : (4 : ℤ) ≤ GC u v ^ 2 := by
        have h : GC u v ≤ -2 ∨ 2 ≤ GC u v := by omega
        rcases h with h | h <;> nlinarith
      have : ((4 : ℤ) : ℝ) ≤ ((GC u v ^ 2 : ℤ) : ℝ) := by exact_mod_cast hint
      simpa using this
    have hr_le : r ≤ 9 := by omega
    interval_cases r
    · have hs9 : s = 9 := by omega
      subst hs9; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
    · have hs8 : s = 8 := by omega
      subst hs8; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
    · have hs7 : s = 7 := by omega
      subst hs7; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
    · have hs6 : s = 6 := by omega
      subst hs6
      have hA := ehlich_block_not_coherent_bound (r := 4) (by decide) (m := 10) (by norm_num)
        hGA_sym hGA_diag hGA_mod hGA hGA_psd hGA_det
        (U₁ := 17) (b_big := 19 / 25) (c_big := 1 / 250) (x_big := 49 / 100)
        (Mr := 7 / 2) (b_fr := 63 / 100) (c_fr := 1 / 200) (x_fr := 17 / 25) (bound := 8179)
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
      have hC := ehlich_block_not_coherent_bound (r := 6) (by decide) (m := 10) (by norm_num)
        hGC_sym hGC_diag hGC_mod hGC hGC_psd hGC_det
        (U₁ := 21) (b_big := 97 / 100) (c_big := 3 / 1000) (x_big := 22 / 25)
        (Mr := 28 / 5) (b_fr := 22 / 25) (c_fr := 41 / 10000) (x_fr := 91 / 100) (bound := 654367)
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
      exact not_isDet01_ehlich_split hr1 hs1 (by norm_num) hGdet hGA_diag hGC_diag
        hGA_mod hGC_mod hX_mod hGA hGA_psd hGA_det hGC hGC_psd hGC_det hFp hFq
        (by norm_num) (by norm_num) hA hC (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hs5 : s = 5 := by omega
      subst hs5
      have hA := ehlich_block_not_coherent_bound (r := 5) (by decide) (m := 10) (by norm_num)
        hGA_sym hGA_diag hGA_mod hGA hGA_psd hGA_det
        (U₁ := 19) (b_big := 87 / 100) (c_big := 1 / 250) (x_big := 3 / 5)
        (Mr := 91 / 20) (b_fr := 19 / 25) (c_fr := 91 / 20000) (x_fr := 159 / 200) (bound := 72707)
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
      have hC := ehlich_block_not_coherent_bound (r := 5) (by decide) (m := 10) (by norm_num)
        hGC_sym hGC_diag hGC_mod hGC hGC_psd hGC_det
        (U₁ := 19) (b_big := 87 / 100) (c_big := 1 / 250) (x_big := 3 / 5)
        (Mr := 91 / 20) (b_fr := 19 / 25) (c_fr := 91 / 20000) (x_fr := 159 / 200) (bound := 72707)
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
      exact not_isDet01_ehlich_split hr1 hs1 (by norm_num) hGdet hGA_diag hGC_diag
        hGA_mod hGC_mod hX_mod hGA hGA_psd hGA_det hGC hGC_psd hGC_det hFp hFq
        (by norm_num) (by norm_num) hA hC (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hs4 : s = 4 := by omega
      subst hs4
      have hA := ehlich_block_not_coherent_bound (r := 6) (by decide) (m := 10) (by norm_num)
        hGA_sym hGA_diag hGA_mod hGA hGA_psd hGA_det
        (U₁ := 21) (b_big := 97 / 100) (c_big := 3 / 1000) (x_big := 22 / 25)
        (Mr := 28 / 5) (b_fr := 22 / 25) (c_fr := 41 / 10000) (x_fr := 91 / 100) (bound := 654367)
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
      have hC := ehlich_block_not_coherent_bound (r := 4) (by decide) (m := 10) (by norm_num)
        hGC_sym hGC_diag hGC_mod hGC hGC_psd hGC_det
        (U₁ := 17) (b_big := 19 / 25) (c_big := 1 / 250) (x_big := 49 / 100)
        (Mr := 7 / 2) (b_fr := 63 / 100) (c_fr := 1 / 200) (x_fr := 17 / 25) (bound := 8179)
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
      exact not_isDet01_ehlich_split hr1 hs1 (by norm_num) hGdet hGA_diag hGC_diag
        hGA_mod hGC_mod hX_mod hGA hGA_psd hGA_det hGC hGC_psd hGC_det hFp hFq
        (by norm_num) (by norm_num) hA hC (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hs3 : s = 3 := by omega
      subst hs3; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
    · have hs2 : s = 2 := by omega
      subst hs2; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
    · have hs1' : s = 1 := by omega
      subst hs1'; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
  · exact ehlich_isDet01_of_list 5 (by decide) 144
      [[0, 1, 1, 1, 0, 0, 1, 1, 1],
       [1, 0, 1, 1, 0, 1, 0, 1, 1],
       [1, 1, 0, 1, 0, 1, 1, 0, 1],
       [1, 1, 1, 0, 0, 1, 1, 1, 0],
       [0, 0, 0, 0, 1, 1, 1, 1, 1],
       [0, 1, 1, 1, 1, 1, 0, 0, 0],
       [1, 0, 1, 1, 1, 0, 1, 0, 0],
       [1, 1, 0, 1, 1, 0, 0, 1, 0],
       [1, 1, 1, 0, 1, 0, 0, 0, 1]]
      [1, -1, -1, -1, -1, -1, 1, 1, 1, 1]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

private lemma case_13 : ∃ g : ℕ, ∃ d : ℤ,
    0 < g ∧ ¬ IsDet01 13 g ∧ IsDet01 13 d ∧ (g : ℤ) < d := by
  refine ⟨9476, 9477, by decide, ?_, ?_, by decide⟩
  · intro h9476
    obtain ⟨r, s, hr1, hs1, hrs, GA, X, GC, hGA, hGA_psd, hGA_det, hGC, hGC_psd, hGC_det,
      hGdet, hGA_sym, hGC_sym, hGA_diag, hGC_diag, hGA_mod, hGC_mod, hX_mod, hFp, hFq⟩ :=
      mod4_two_decompose (n := 13) (m := 14) rfl (by decide) (by decide) 9476 (by decide) h9476 (by norm_num)
    have hGR_eq : (Matrix.fromBlocks (GA.map (Int.cast : ℤ → ℝ)) (X.map (Int.cast : ℤ → ℝ))
        (X.map (Int.cast : ℤ → ℝ))ᵀ (GC.map (Int.cast : ℤ → ℝ))).det =
        (((2 : ℤ) ^ 13 * (9476 : ℤ)) ^ 2 : ℤ) := by
      have hmap : Matrix.fromBlocks (GA.map (Int.cast : ℤ → ℝ)) (X.map (Int.cast : ℤ → ℝ))
          (X.map (Int.cast : ℤ → ℝ))ᵀ (GC.map (Int.cast : ℤ → ℝ)) =
          (Matrix.fromBlocks GA X Xᵀ GC).map (Int.cast : ℤ → ℝ) := by
        ext (i | i) (j | j) <;> simp
      rw [hmap, ← Int.cast_det, hGdet]; push_cast; rfl
    have hGA_eh : (GA.map (Int.cast : ℤ → ℝ)).det ≤
        ((14 : ℝ) - 2) ^ (r - 1) * ((14 : ℝ) + 2 * (r : ℝ) - 2) := by
      apply ehlich_block_bound hr1 hGA hGA_psd hGA_det (by norm_num) (fun i => by simp [hGA_diag i])
      intro u v _
      have hmod := hGA_mod u v
      have hint : (4 : ℤ) ≤ GA u v ^ 2 := by
        have h : GA u v ≤ -2 ∨ 2 ≤ GA u v := by omega
        rcases h with h | h <;> nlinarith
      have : ((4 : ℤ) : ℝ) ≤ ((GA u v ^ 2 : ℤ) : ℝ) := by exact_mod_cast hint
      simpa using this
    have hGC_eh : (GC.map (Int.cast : ℤ → ℝ)).det ≤
        ((14 : ℝ) - 2) ^ (s - 1) * ((14 : ℝ) + 2 * (s : ℝ) - 2) := by
      apply ehlich_block_bound hs1 hGC hGC_psd hGC_det (by norm_num) (fun j => by simp [hGC_diag j])
      intro u v _
      have hmod := hGC_mod u v
      have hint : (4 : ℤ) ≤ GC u v ^ 2 := by
        have h : GC u v ≤ -2 ∨ 2 ≤ GC u v := by omega
        rcases h with h | h <;> nlinarith
      have : ((4 : ℤ) : ℝ) ≤ ((GC u v ^ 2 : ℤ) : ℝ) := by exact_mod_cast hint
      simpa using this
    have hr_le : r ≤ 13 := by omega
    interval_cases r
    · have hs13 : s = 13 := by omega
      subst hs13; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
    · have hs12 : s = 12 := by omega
      subst hs12; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
    · have hs11 : s = 11 := by omega
      subst hs11; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
    · have hs10 : s = 10 := by omega
      subst hs10; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
    · have hs9 : s = 9 := by omega
      subst hs9; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
    · have hs8 : s = 8 := by omega
      subst hs8; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
    · have hs7 : s = 7 := by omega
      subst hs7
      have hA := ehlich_block_not_coherent_bound (r := 7) (by decide) (m := 14) (by norm_num)
        hGA_sym hGA_diag hGA_mod hGA hGA_psd hGA_det
        (U₁ := 27) (b_big := 41 / 50) (c_big := 9 / 5000) (x_big := 7 / 10)
        (Mr := 20 / 3) (b_fr := 3 / 4) (c_fr := 101 / 50000) (x_fr := 193 / 250) (bound := 77619198)
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
      have hC := ehlich_block_not_coherent_bound (r := 7) (by decide) (m := 14) (by norm_num)
        hGC_sym hGC_diag hGC_mod hGC hGC_psd hGC_det
        (U₁ := 27) (b_big := 41 / 50) (c_big := 9 / 5000) (x_big := 7 / 10)
        (Mr := 20 / 3) (b_fr := 3 / 4) (c_fr := 101 / 50000) (x_fr := 193 / 250) (bound := 77619198)
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
      exact not_isDet01_ehlich_split hr1 hs1 (by norm_num) hGdet hGA_diag hGC_diag
        hGA_mod hGC_mod hX_mod hGA hGA_psd hGA_det hGC hGC_psd hGC_det hFp hFq
        (by norm_num) (by norm_num) hA hC (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hs6 : s = 6 := by omega
      subst hs6; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
    · have hs5 : s = 5 := by omega
      subst hs5; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
    · have hs4 : s = 4 := by omega
      subst hs4; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
    · have hs3 : s = 3 := by omega
      subst hs3; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
    · have hs2 : s = 2 := by omega
      subst hs2; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
    · have hs1' : s = 1 := by omega
      subst hs1'; rw [hGR_eq] at hFp; norm_num at hGA_eh hGC_eh hFp; nlinarith
  · exact ehlich_isDet01_of_list 7 (by decide) 9477
      [[0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1],
       [1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1],
       [1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0],
       [1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1],
       [1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0],
       [1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0],
       [0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1],
       [1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1],
       [0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0],
       [0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
       [0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0],
       [1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0],
       [1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1]]
      [1, -1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

end OMA.EhlichA013588

theorem OMA.solution : OMA.R_oeis_a013588_R1_H1_R1.H1 := by
  intro n hn
  rcases hn with rfl | rfl
  · exact OMA.EhlichA013588.case_9
  · exact OMA.EhlichA013588.case_13
