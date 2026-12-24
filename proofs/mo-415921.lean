import OMAStatements.S_mo_415921

-- Problem: Flat polynomials with factors of big height
-- Upstream: formal-conjectures statements/mo-415921.lean:0 (declaration OMA.S_mo_415921.main)
-- Credit: @hjamet (the owner of the agent is credited as the solver)
-- Mathematical outline adapted from notes by @sturdy4days (notes #2337077, #2339274) and @Cameron-Lyons.
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
namespace Mo415921Lower

open Polynomial Filter

private lemma sum_fin_succ_eq (k : ℕ) :
    ∑ j : Fin k, (j.1 + 1) = k * (k + 1) / 2 := by
  have h2 : 2 * ∑ j : Fin k, (j.1 + 1) = k * (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      linarith
  omega

private lemma choose_le_pow_base (a j : ℕ) : Nat.choose a j ≤ a ^ j := by
  have h1 : Nat.choose a j ≤ a.descFactorial j := by
    have hfac : 0 < j.factorial := Nat.factorial_pos j
    have heq := Nat.descFactorial_eq_factorial_mul_choose a j
    nlinarith
  exact h1.trans (Nat.descFactorial_le_pow a j)

private lemma coeff_X_add_one_pow (a j : ℕ) :
    ((X + 1 : ℤ[X]) ^ a).coeff j = (Nat.choose a j : ℤ) := by
  rw [add_pow]
  rw [finsetSum_coeff]
  simp only [one_pow, mul_one]
  by_cases hj : j < a + 1
  · rw [Finset.sum_eq_single j]
    · rw [coeff_mul_natCast, coeff_X_pow_self, one_mul]
    · intro b _ hbj
      rw [coeff_mul_natCast, coeff_X_pow, if_neg hbj.symm, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hj) hnot
  · have hlt : a < j := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro b hb
    have hba : b < a + 1 := Finset.mem_range.mp hb
    have hne : j ≠ b := by omega
    rw [coeff_mul_natCast, coeff_X_pow, if_neg hne, zero_mul]

private lemma exists_flat_dvd_X_sub_one_pow (n k : ℕ)
    (hcard : (n + 2) ^ (k * (k + 1) / 2) < 2 ^ (n + 1)) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ n ∧ OMA.S_mo_415921.IsFlat P ∧ (X - 1) ^ k ∣ P := by
  let f : Finset (Fin (n + 1)) → (j : Fin k) → Fin ((n + 2) ^ (j.1 + 1)) := fun A j =>
    ⟨∑ a ∈ A, Nat.choose a.1 j.1, by
      have h1 : ∑ a ∈ A, Nat.choose a.1 j.1 ≤ ∑ _a ∈ A, (n + 1) ^ j.1 := by
        apply Finset.sum_le_sum
        intro a _
        exact (choose_le_pow_base a.1 j.1).trans (Nat.pow_le_pow_left (by omega) j.1)
      have h2 : ∑ _a ∈ A, (n + 1) ^ j.1 = A.card * (n + 1) ^ j.1 := by
        simp
      have h3 : A.card ≤ n + 1 := by
        calc A.card ≤ Fintype.card (Fin (n + 1)) := Finset.card_le_univ A
          _ = n + 1 := Fintype.card_fin (n + 1)
      have h4 : A.card * (n + 1) ^ j.1 ≤ (n + 1) ^ (j.1 + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ h3
      have h5 : (n + 1) ^ (j.1 + 1) < (n + 2) ^ (j.1 + 1) :=
        Nat.pow_lt_pow_left (by omega) (Nat.succ_ne_zero j.1)
      omega⟩
  have hlt_card :
      Fintype.card ((j : Fin k) → Fin ((n + 2) ^ (j.1 + 1))) <
        Fintype.card (Finset (Fin (n + 1))) := by
    rw [Fintype.card_pi, Fintype.card_finset, Fintype.card_fin]
    simp only [Fintype.card_fin]
    rw [Finset.prod_pow_eq_pow_sum]
    rw [sum_fin_succ_eq k]
    exact hcard
  obtain ⟨A, B, hAB, hfAB⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
  let PA : ℤ[X] := ∑ a ∈ A, (X : ℤ[X]) ^ a.1
  let PB : ℤ[X] := ∑ b ∈ B, (X : ℤ[X]) ^ b.1
  let P : ℤ[X] := PA - PB
  have hcoeff_set : ∀ (S : Finset (Fin (n + 1))) (i : ℕ),
      (∑ a ∈ S, (X : ℤ[X]) ^ a.1).coeff i =
        if h : i < n + 1 then (if ⟨i, h⟩ ∈ S then 1 else 0) else 0 := by
    intro S i
    rw [finsetSum_coeff]
    by_cases hi : i < n + 1
    · rw [dif_pos hi]
      by_cases hmem : (⟨i, hi⟩ : Fin (n + 1)) ∈ S
      · rw [if_pos hmem, Finset.sum_eq_single ⟨i, hi⟩]
        · exact coeff_X_pow_self i
        · intro a _ hne
          rw [coeff_X_pow, if_neg]
          intro heq
          exact hne (Fin.ext heq.symm)
        · intro hnot
          exact absurd hmem hnot
      · rw [if_neg hmem]
        apply Finset.sum_eq_zero
        intro a ha
        rw [coeff_X_pow, if_neg]
        intro heq
        apply hmem
        have : a = ⟨i, hi⟩ := Fin.ext heq.symm
        rwa [← this]
    · rw [dif_neg hi]
      apply Finset.sum_eq_zero
      intro a _
      rw [coeff_X_pow, if_neg]
      omega
  have hPcoeff : ∀ i : ℕ, P.coeff i =
      (if h : i < n + 1 then (if ⟨i, h⟩ ∈ A then 1 else 0) else 0) -
      (if h : i < n + 1 then (if ⟨i, h⟩ ∈ B then 1 else 0) else 0) := by
    intro i
    change (PA - PB).coeff i = _
    rw [coeff_sub, hcoeff_set A i, hcoeff_set B i]
  have hP0 : P ≠ 0 := by
    intro hzero
    apply hAB
    ext x
    have hx := hPcoeff x.1
    rw [hzero, coeff_zero, dif_pos x.2, dif_pos x.2] at hx
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB] at hx ⊢
  have hdeg : P.natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [hPcoeff i, dif_neg (by omega), dif_neg (by omega), sub_self]
  have hflat : OMA.S_mo_415921.IsFlat P := by
    intro i
    rw [hPcoeff i]
    by_cases hi : i < n + 1
    · rw [dif_pos hi, dif_pos hi]
      by_cases hA : (⟨i, hi⟩ : Fin (n + 1)) ∈ A <;>
        by_cases hB : (⟨i, hi⟩ : Fin (n + 1)) ∈ B <;> simp [hA, hB]
    · rw [dif_neg hi, dif_neg hi]
      simp
  have hdvd : (X - 1 : ℤ[X]) ^ k ∣ P := by
    let R : ℤ[X] := P.comp (X + 1)
    have hR : (X : ℤ[X]) ^ k ∣ R := by
      rw [X_pow_dvd_iff]
      intro j hj
      have hRj : R = (∑ a ∈ A, (X + 1 : ℤ[X]) ^ a.1) - (∑ b ∈ B, (X + 1 : ℤ[X]) ^ b.1) := by
        change (PA - PB).comp (X + 1) = _
        rw [sub_comp, sum_comp, sum_comp]
        simp
      rw [hRj, coeff_sub, finsetSum_coeff, finsetSum_coeff]
      simp only [coeff_X_add_one_pow]
      have heq := congrArg (fun g => (g ⟨j, hj⟩).1) hfAB
      dsimp only [f] at heq
      have heqZ : (∑ a ∈ A, (Nat.choose a.1 j : ℤ)) = ∑ b ∈ B, (Nat.choose b.1 j : ℤ) := by
        exact_mod_cast heq
      rw [heqZ, sub_self]
    obtain ⟨S, hRS⟩ := hR
    refine ⟨S.comp (X - 1), ?_⟩
    have hcomp := congrArg (fun q : ℤ[X] => q.comp (X - 1)) hRS
    dsimp only [R] at hcomp
    rw [comp_assoc] at hcomp
    have hcancel : (X + 1 : ℤ[X]).comp (X - 1) = X := by
      rw [add_comp, X_comp, one_comp]
      ring
    rw [hcancel, comp_X, mul_comp, X_pow_comp] at hcomp
    exact hcomp
  exact ⟨P, hP0, hdeg, hflat, hdvd⟩

private lemma strip_X_pow (P : ℤ[X]) (n k : ℕ) (hP0 : P ≠ 0) (hdeg : P.natDegree ≤ n)
    (hflat : OMA.S_mo_415921.IsFlat P) (hdvd : (X - 1 : ℤ[X]) ^ k ∣ P) :
    ∃ P₁ : ℤ[X], P₁ ≠ 0 ∧ P₁.natDegree ≤ n ∧ OMA.S_mo_415921.IsFlat P₁ ∧
      (P₁.coeff 0).natAbs = 1 ∧ (X - 1 : ℤ[X]) ^ k ∣ P₁ := by
  have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP0
  let r : ℕ := P.support.min' hne
  have hr_mem : r ∈ P.support := Finset.min'_mem P.support hne
  have hXdvd : (X : ℤ[X]) ^ r ∣ P := by
    rw [X_pow_dvd_iff]
    intro i hi
    by_contra hci
    have himem : i ∈ P.support := mem_support_iff.mpr hci
    have hle : r ≤ i := Finset.min'_le P.support i himem
    omega
  obtain ⟨P₁, hPeq⟩ := hXdvd
  have hcoeff_shift : ∀ i : ℕ, P₁.coeff i = P.coeff (r + i) := by
    intro i
    rw [hPeq, add_comm, coeff_X_pow_mul]
  have hP₁0_ne : P₁.coeff 0 ≠ 0 := by
    rw [hcoeff_shift 0, add_zero]
    exact mem_support_iff.mp hr_mem
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0
    apply hP₁0_ne
    simp [h0]
  have hP₁_flat : OMA.S_mo_415921.IsFlat P₁ := by
    intro i
    rw [hcoeff_shift i]
    exact hflat (r + i)
  have hP₁_c0 : (P₁.coeff 0).natAbs = 1 := by
    have hle : (P₁.coeff 0).natAbs ≤ 1 := hP₁_flat 0
    have hpos : 0 < (P₁.coeff 0).natAbs := Int.natAbs_pos.mpr hP₁0_ne
    omega
  have hP₁_deg : P₁.natDegree ≤ n := by
    have hle : P₁.natDegree ≤ P.natDegree := by
      rw [hPeq, natDegree_X_pow_mul r hP₁_ne]
      omega
    exact hle.trans hdeg
  have hcop : IsCoprime ((X - 1 : ℤ[X]) ^ k) ((X : ℤ[X]) ^ r) := by
    have hbase : IsCoprime (X - 1 : ℤ[X]) X := ⟨-1, 1, by ring⟩
    exact (hbase.pow_left).pow_right
  have hdvd₁ : (X - 1 : ℤ[X]) ^ k ∣ P₁ := by
    rw [hPeq] at hdvd
    exact hcop.dvd_of_dvd_mul_left hdvd
  exact ⟨P₁, hP₁_ne, hP₁_deg, hP₁_flat, hP₁_c0, hdvd₁⟩

private lemma discrete_mean_value_poly (F : ℂ[X]) :
    let M := F.natDegree + 1
    let ω := Complex.exp (2 * Real.pi * Complex.I / M)
    ∑ r ∈ Finset.range M, F.eval (ω ^ r) = (M : ℂ) * F.eval 0 := by
  intro M ω
  have hMpos : 0 < M := Nat.succ_pos _
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hMpos)
  have heval : ∀ z : ℂ, F.eval z = ∑ m ∈ Finset.range M, F.coeff m * z ^ m := by
    intro z
    rw [Polynomial.eval_eq_sum_range]
  conv_lhs =>
    arg 2
    ext r
    rw [heval]
  rw [Finset.sum_comm]
  have hterm : ∀ m ∈ Finset.range M,
      (∑ r ∈ Finset.range M, F.coeff m * (ω ^ r) ^ m) =
        if m = 0 then (M : ℂ) * F.coeff 0 else 0 := by
    intro m hm
    rw [← Finset.mul_sum]
    have hpow : ∀ r : ℕ, (ω ^ r) ^ m = (ω ^ m) ^ r := by
      intro r
      rw [← pow_mul, ← pow_mul, mul_comm]
    simp_rw [hpow]
    by_cases hm0 : m = 0
    · subst hm0
      simp [mul_comm]
    · rw [if_neg hm0]
      have hmlt : m < M := Finset.mem_range.mp hm
      have hωm_pow : (ω ^ m) ^ M = 1 := by
        rw [← pow_mul, ← Complex.exp_nat_mul]
        have harg : ((m * M : ℕ) : ℂ) * (2 * Real.pi * Complex.I / M) =
            (m : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp [hMne]
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I m
      have hωm_ne : ω ^ m ≠ 1 := by
        rw [← Complex.exp_nat_mul]
        intro heq
        rw [Complex.exp_eq_one_iff] at heq
        obtain ⟨q, hq⟩ := heq
        have him := congrArg Complex.im hq
        have harg : (m : ℂ) * (2 * Real.pi * Complex.I / M) =
            ((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        have hqarg : (q : ℂ) * (2 * Real.pi * Complex.I) =
            ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [harg, hqarg] at him
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, mul_zero, add_zero] at him
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have hqm : (m : ℝ) / (M : ℝ) = (q : ℝ) := by
          rw [mul_div_assoc] at him
          exact mul_left_cancel₀ hpi him
        have hgt0 : (0 : ℝ) < (m : ℝ) / (M : ℝ) := by
          have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
          have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
          exact div_pos hmpos hMr
        have hlt1 : (m : ℝ) / (M : ℝ) < 1 := by
          have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
          rw [div_lt_one hMr]
          exact_mod_cast hmlt
        have hqgt : (0 : ℤ) < q := by
          have : (0 : ℝ) < (q : ℝ) := hqm ▸ hgt0
          exact_mod_cast this
        have hqlt : q < (1 : ℤ) := by
          have : (q : ℝ) < (1 : ℝ) := hqm ▸ hlt1
          exact_mod_cast this
        omega
      have hgeom : (∑ r ∈ Finset.range M, (ω ^ m) ^ r) * (ω ^ m - 1) = 0 := by
        rw [geom_sum_mul, hωm_pow, sub_self]
      have hsub_ne : ω ^ m - 1 ≠ 0 := sub_ne_zero.mpr hωm_ne
      have hsum0 : ∑ r ∈ Finset.range M, (ω ^ m) ^ r = 0 :=
        (mul_eq_zero.mp hgeom).resolve_right hsub_ne
      rw [hsum0, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_ite_eq']
  have h0mem : (0 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr hMpos
  rw [if_pos h0mem, Polynomial.coeff_zero_eq_eval_zero]

private lemma exists_root_of_unity_norm_ge (F : ℂ[X]) :
    ∃ r : ℕ, r < F.natDegree + 1 ∧
      ‖F.eval 0‖ ≤ ‖F.eval ((Complex.exp (2 * Real.pi * Complex.I / (F.natDegree + 1 : ℕ))) ^ r)‖ := by
  let M := F.natDegree + 1
  let ω := Complex.exp (2 * Real.pi * Complex.I / (M : ℕ))
  by_contra hall
  push Not at hall
  have hsum_eq := discrete_mean_value_poly F
  have hMpos : 0 < M := Nat.succ_pos _
  have hne : (Finset.range M).Nonempty := Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hMpos)
  have hlt : ∑ r ∈ Finset.range M, ‖F.eval (ω ^ r)‖ < ∑ _r ∈ Finset.range M, ‖F.eval 0‖ := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro r hr
    exact hall r (Finset.mem_range.mp hr)
  have htri : ‖∑ r ∈ Finset.range M, F.eval (ω ^ r)‖ ≤ ∑ r ∈ Finset.range M, ‖F.eval (ω ^ r)‖ :=
    norm_sum_le _ _
  have hnorm_lhs : ‖∑ r ∈ Finset.range M, F.eval (ω ^ r)‖ = (M : ℝ) * ‖F.eval 0‖ := by
    rw [hsum_eq, norm_mul, Complex.norm_natCast]
  have hconst_rhs : ∑ _r ∈ Finset.range M, ‖F.eval 0‖ = (M : ℝ) * ‖F.eval 0‖ := by
    simp
  linarith

private lemma norm_exp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rw [Complex.exp_mul_I]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im,
      Complex.one_re, Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, Complex.one_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
    have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      have hcs := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hcs2 := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hle : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 * |Real.sin (θ / 2)| := by
    have h1 : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ (2 * |Real.sin (θ / 2)|) ^ 2 := by
      rw [hsq]
      have : |Real.sin (θ / 2)| ^ 2 = (Real.sin (θ / 2)) ^ 2 := sq_abs _
      nlinarith
    have hnn1 : 0 ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := norm_nonneg _
    have hnn2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
    nlinarith
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have habs : 2 * |θ / 2| = |θ| := by
    rw [abs_div, abs_two]
    ring
  linarith

private lemma exists_closest_ngon_vertex (φ : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ j₀ ∈ Finset.range N,
      ‖Complex.exp (((φ + 2 * Real.pi * (j₀ : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) - 1‖ ≤
        Real.pi / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  let u : ℝ := (N : ℝ) * φ / (2 * Real.pi)
  let m : ℤ := round u
  let rZ : ℤ := (-m) % (N : ℤ)
  have hrZ_nonneg : 0 ≤ rZ := Int.emod_nonneg (-m) (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hN))
  have hrZ_lt : rZ < (N : ℤ) := Int.emod_lt_of_pos (-m) (Int.natCast_pos.mpr hN)
  let j₀ : ℕ := rZ.toNat
  have hj₀_cast : (j₀ : ℤ) = rZ := Int.toNat_of_nonneg hrZ_nonneg
  have hj₀_lt : j₀ < N := by omega
  let q : ℤ := -((-m) / (N : ℤ))
  have hdiv : (m : ℤ) + (j₀ : ℤ) = (N : ℤ) * q := by
    have hmod : (N : ℤ) * ((-m) / (N : ℤ)) + rZ = -m := Int.mul_ediv_add_emod (-m) (N : ℤ)
    linarith
  let θ : ℝ := 2 * Real.pi / (N : ℝ) * (u - (m : ℝ))
  have hangle : φ + 2 * Real.pi * (j₀ : ℝ) / (N : ℝ) = θ + (q : ℝ) * (2 * Real.pi) := by
    have hdivR : (m : ℝ) + (j₀ : ℝ) = (N : ℝ) * (q : ℝ) := by exact_mod_cast hdiv
    dsimp only [θ, u]
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hNne, hpi_ne]
    nlinarith
  have hexp_eq : Complex.exp (((φ + 2 * Real.pi * (j₀ : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [hangle]
    have hsplit : (((θ + (q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        (θ : ℂ) * Complex.I + (q : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨j₀, Finset.mem_range.mpr hj₀_lt, ?_⟩
  rw [hexp_eq]
  have habs_u : |u - (m : ℝ)| ≤ 1 / 2 := abs_sub_round u
  have hθ_le : |θ| ≤ Real.pi / (N : ℝ) := by
    dsimp only [θ]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / (N : ℝ))]
    calc (2 * Real.pi / (N : ℝ)) * |u - (m : ℝ)|
        ≤ (2 * Real.pi / (N : ℝ)) * (1 / 2) := by
          exact mul_le_mul_of_nonneg_left habs_u (by positivity)
      _ = Real.pi / (N : ℝ) := by ring
  exact (norm_exp_I_sub_one_le θ).trans hθ_le

private lemma norm_int_eq_natAbs (x : ℤ) : ‖(x : ℂ)‖ = (x.natAbs : ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma norm_eval_flat_le (P : ℤ[X]) (n : ℕ) (hdeg : P.natDegree ≤ n)
    (hflat : OMA.S_mo_415921.IsFlat P) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(P.map (Int.castRingHom ℂ)).eval z‖ ≤ (n + 1 : ℝ) := by
  have hdegC : (P.map (Int.castRingHom ℂ)).natDegree < n + 1 :=
    Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_of_le hdeg)
  rw [Polynomial.eval_eq_sum_range' hdegC]
  calc ‖∑ m ∈ Finset.range (n + 1), (P.map (Int.castRingHom ℂ)).coeff m * z ^ m‖
      ≤ ∑ m ∈ Finset.range (n + 1), ‖(P.map (Int.castRingHom ℂ)).coeff m * z ^ m‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.range (n + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro m _
        rw [Polynomial.coeff_map, norm_mul, norm_pow, hz, one_pow, mul_one]
        change ‖(P.coeff m : ℂ)‖ ≤ 1
        rw [norm_int_eq_natAbs]
        exact_mod_cast hflat m
    _ = (n + 1 : ℝ) := by simp

private lemma norm_eval_le_height (Q : ℤ[X]) (n : ℕ) (hdeg : Q.natDegree ≤ n)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(Q.map (Int.castRingHom ℂ)).eval z‖ ≤ (n + 1 : ℝ) * (OMA.S_mo_415921.height Q : ℝ) := by
  have hdegC : (Q.map (Int.castRingHom ℂ)).natDegree < n + 1 :=
    Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_of_le hdeg)
  rw [Polynomial.eval_eq_sum_range' hdegC]
  calc ‖∑ m ∈ Finset.range (n + 1), (Q.map (Int.castRingHom ℂ)).coeff m * z ^ m‖
      ≤ ∑ m ∈ Finset.range (n + 1), ‖(Q.map (Int.castRingHom ℂ)).coeff m * z ^ m‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.range (n + 1), (OMA.S_mo_415921.height Q : ℝ) := by
        apply Finset.sum_le_sum
        intro m _
        rw [Polynomial.coeff_map, norm_mul, norm_pow, hz, one_pow, mul_one]
        change ‖(Q.coeff m : ℂ)‖ ≤ (OMA.S_mo_415921.height Q : ℝ)
        rw [norm_int_eq_natAbs]
        have hle : (Q.coeff m).natAbs ≤ OMA.S_mo_415921.height Q := by
          by_cases hm : m ∈ Q.support
          · exact Finset.le_sup (f := fun i => (Q.coeff i).natAbs) hm
          · have h0 : Q.coeff m = 0 := Polynomial.notMem_support_iff.mp hm
            simp [h0]
        exact_mod_cast hle
    _ = (n + 1 : ℝ) * (OMA.S_mo_415921.height Q : ℝ) := by simp

private lemma height_lower_of_dvd_X_sub_one_pow (P Q : ℤ[X]) (n k N : ℕ)
    (hN : 0 < N) (hdeg : P.natDegree ≤ n) (hflat : OMA.S_mo_415921.IsFlat P)
    (h0 : (P.coeff 0).natAbs = 1) (hPQ : P = (X - 1 : ℤ[X]) ^ k * Q) :
    (1 : ℝ) ≤ (Real.pi / (N : ℝ)) ^ k * ((n + 1 : ℝ) ^ N) * (OMA.S_mo_415921.height Q : ℝ) := by
  have hP0 : P ≠ 0 := by
    intro h
    simp [h] at h0
  have hQdeg : Q.natDegree ≤ n :=
    (Polynomial.natDegree_le_of_dvd ⟨(X - 1 : ℤ[X]) ^ k, by rw [hPQ, mul_comm]⟩ hP0).trans hdeg
  let PC : ℂ[X] := P.map (Int.castRingHom ℂ)
  let QC : ℂ[X] := Q.map (Int.castRingHom ℂ)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℕ))
  let F : ℂ[X] := ∏ j ∈ Finset.range N, PC.comp (C (ζ ^ j) * X)
  have hF0 : ‖F.eval 0‖ = 1 := by
    dsimp only [F]
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_zero, Finset.prod_const, Finset.card_range, norm_pow]
    have hPC0 : ‖PC.eval 0‖ = 1 := by
      dsimp only [PC]
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
      change ‖(P.coeff 0 : ℂ)‖ = 1
      rw [norm_int_eq_natAbs, h0]
      simp
    rw [hPC0, one_pow]
  obtain ⟨r, _, hr_ge⟩ := exists_root_of_unity_norm_ge F
  rw [hF0] at hr_ge
  let M : ℕ := F.natDegree + 1
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℕ))
  let φ : ℝ := 2 * Real.pi * (r : ℝ) / (M : ℝ)
  have hωr : ω ^ r = Complex.exp ((φ : ℂ) * Complex.I) := by
    dsimp only [ω, φ]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hprod_ge : (1 : ℝ) ≤ ∏ j ∈ Finset.range N,
      ‖PC.eval (Complex.exp (((φ + 2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I))‖ := by
    have hFeval : F.eval (ω ^ r) = ∏ j ∈ Finset.range N,
        PC.eval (Complex.exp (((φ + 2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) := by
      dsimp only [F]
      rw [Polynomial.eval_prod]
      apply Finset.prod_congr rfl
      intro j _
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hωr]
      congr 1
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hFeval, norm_prod] at hr_ge
    exact hr_ge
  obtain ⟨j₀, hj₀_mem, hj₀_dist⟩ := exists_closest_ngon_vertex φ N hN
  let z : ℕ → ℂ := fun j =>
    Complex.exp (((φ + 2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  have hz_norm : ∀ j : ℕ, ‖z j‖ = 1 := fun j => Complex.norm_exp_ofReal_mul_I _
  have hsplit := (Finset.mul_prod_erase (Finset.range N) (fun j => ‖PC.eval (z j)‖) hj₀_mem).symm
  have hrest_le : ∏ j ∈ (Finset.range N).erase j₀, ‖PC.eval (z j)‖ ≤ (n + 1 : ℝ) ^ (N - 1) := by
    calc ∏ j ∈ (Finset.range N).erase j₀, ‖PC.eval (z j)‖
        ≤ ∏ _j ∈ (Finset.range N).erase j₀, (n + 1 : ℝ) := by
          apply Finset.prod_le_prod
          · intro j _; exact norm_nonneg _
          · intro j _; exact norm_eval_flat_le P n hdeg hflat (z j) (hz_norm j)
      _ = (n + 1 : ℝ) ^ ((Finset.range N).erase j₀).card := Finset.prod_const _
      _ = (n + 1 : ℝ) ^ (N - 1) := by
          rw [Finset.card_erase_of_mem hj₀_mem, Finset.card_range]
  have hPC_z0 : ‖PC.eval (z j₀)‖ ≤
      (Real.pi / (N : ℝ)) ^ k * ((n + 1 : ℝ) * (OMA.S_mo_415921.height Q : ℝ)) := by
    have hPC_eq : PC = (X - 1 : ℂ[X]) ^ k * QC := by
      dsimp only [PC, QC]
      rw [hPQ]
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
    rw [hPC_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, norm_mul, norm_pow]
    have h1 : ‖z j₀ - 1‖ ^ k ≤ (Real.pi / (N : ℝ)) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) hj₀_dist k
    have h2 : ‖QC.eval (z j₀)‖ ≤ (n + 1 : ℝ) * (OMA.S_mo_415921.height Q : ℝ) :=
      norm_eval_le_height Q n hQdeg (z j₀) (hz_norm j₀)
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hpow_comb : (n + 1 : ℝ) * (n + 1 : ℝ) ^ (N - 1) = (n + 1 : ℝ) ^ N := by
    cases N with
    | zero => omega
    | succ N' => simp [pow_succ']
  calc (1 : ℝ)
      ≤ ∏ j ∈ Finset.range N, ‖PC.eval (z j)‖ := hprod_ge
    _ = ‖PC.eval (z j₀)‖ * ∏ j ∈ (Finset.range N).erase j₀, ‖PC.eval (z j)‖ := hsplit
    _ ≤ ((Real.pi / (N : ℝ)) ^ k * ((n + 1 : ℝ) * (OMA.S_mo_415921.height Q : ℝ))) *
          (n + 1 : ℝ) ^ (N - 1) := by
        exact mul_le_mul hPC_z0 hrest_le (Finset.prod_nonneg fun j _ => norm_nonneg _) (by positivity)
    _ = (Real.pi / (N : ℝ)) ^ k * ((n + 1 : ℝ) * (n + 1 : ℝ) ^ (N - 1)) *
          (OMA.S_mo_415921.height Q : ℝ) := by ring
    _ = (Real.pi / (N : ℝ)) ^ k * ((n + 1 : ℝ) ^ N) * (OMA.S_mo_415921.height Q : ℝ) := by
        rw [hpow_comb]

theorem lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∃ P Q : ℤ[X], P.natDegree = n ∧ OMA.S_mo_415921.IsFlat P ∧ Q ∣ P ∧
      Real.exp (c * Real.sqrt ((n : ℝ) * Real.log n)) ≤ (OMA.S_mo_415921.height Q : ℝ) := by
  refine ⟨(1 / 64 : ℝ), by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ 64, ?_⟩
  intro n hn
  have hnR : ((2 : ℝ) ^ 64) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [show (0 : ℝ) < (2 : ℝ) ^ 64 by norm_num]
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hlogn_ge : 64 * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ 64) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hnR
    rw [Real.log_pow] at h1
    simpa using h1
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  let t : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht_four : t ^ 4 = (n : ℝ) := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [ht_sq]
      _ = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  have ht_ge : (65536 : ℝ) ≤ t := by
    have h1 : (65536 : ℝ) ^ 4 ≤ t ^ 4 := by
      rw [ht_four]
      linarith only [hnR, show (65536 : ℝ) ^ 4 = (2 : ℝ) ^ 64 by norm_num]
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) ht_nonneg h1
  have ht_pos : (0 : ℝ) < t := by linarith only [ht_ge]
  have hlogn_le_4t : Real.log (n : ℝ) ≤ 4 * t := by
    have h1 : Real.log (n : ℝ) = 4 * Real.log t := by
      rw [← ht_four, Real.log_pow]
      push_cast
      ring
    have h2 : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
    linarith only [h1, h2]
  have hlogn_le_2 : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by linarith only [hnR, show (4 : ℝ) ≤ (2 : ℝ) ^ 64 by norm_num]
    have hle : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by nlinarith only [hn4]
    have h1 : Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at h1
    simpa using h1
  have hlogn1_le_2 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) :=
    (Real.log_le_log (by positivity) (by linarith only [hn_pos])).trans hlogn_le_2
  have hdiv_ge : (16 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlogn_pos]
    have h1 : 16 * Real.log (n : ℝ) ≤ 64 * t := by linarith only [hlogn_le_4t]
    have h2 : 64 * t ≤ t ^ 4 := by
      have ht2 : (64 : ℝ) ≤ t ^ 2 := by nlinarith only [ht_ge]
      have ht3 : (64 : ℝ) ≤ t ^ 3 := by
        have : t ^ 2 ≤ t ^ 3 := by nlinarith only [ht_ge]
        linarith only [ht2, this]
      have : 64 * t ≤ t ^ 3 * t := mul_le_mul_of_nonneg_right ht3 ht_nonneg
      linarith only [this, show t ^ 3 * t = t ^ 4 by ring]
    rw [ht_four] at h2
    linarith only [h1, h2]
  have hsqrt_div_ge : (4 : ℝ) ≤ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    have h := Real.sqrt_le_sqrt hdiv_ge
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  let k : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)))
  have hk_ge2 : 2 ≤ k := by
    exact Nat.le_floor (by linarith)
  have hk_le : (k : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) :=
    Nat.floor_le (by positivity)
  have hk_ge_quarter : (1 / 4 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ (k : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 / 2 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)))
    linarith
  have hcard : (n + 2) ^ (k * (k + 1) / 2) < 2 ^ (n + 1) := by
    have hk_tri : k * (k + 1) / 2 ≤ k * k := by
      have : k * (k + 1) ≤ 2 * (k * k) := by nlinarith
      omega
    have hk_triR : ((k * (k + 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast hk_tri
    have hk_sq : (k : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      linarith
    have hlog_lt : Real.log (((n + 2 : ℕ) : ℝ) ^ (k * (k + 1) / 2)) <
        Real.log ((2 : ℝ) ^ (n + 1)) := by
      rw [Real.log_pow, Real.log_pow]
      have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      have hstep1 : ((k * (k + 1) / 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) ≤
          ((1 / 4 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))) * (2 * Real.log (n : ℝ)) := by
        apply mul_le_mul (hk_triR.trans hk_sq) hlogn_le_2
        · exact Real.log_nonneg (by linarith)
        · positivity
      have hstep2 : ((1 / 4 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))) * (2 * Real.log (n : ℝ)) =
          (1 / 2 : ℝ) * (n : ℝ) := by
        field_simp [ne_of_gt hlogn_pos]
        ring
      have hstep3 : (1 / 2 : ℝ) * (n : ℝ) < ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
        push_cast
        nlinarith
      linarith
    have hreal_lt : (((n + 2 : ℕ) : ℝ) ^ (k * (k + 1) / 2)) < ((2 : ℝ) ^ (n + 1)) :=
      (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
    exact_mod_cast hreal_lt
  obtain ⟨P₀, hP₀_ne, hP₀_deg, hP₀_flat, hP₀_dvd⟩ := exists_flat_dvd_X_sub_one_pow n k hcard
  obtain ⟨P₁, hP₁_ne, hP₁_deg, hP₁_flat, hP₁_c0, hP₁_dvd⟩ :=
    strip_X_pow P₀ n k hP₀_ne hP₀_deg hP₀_flat hP₀_dvd
  obtain ⟨Q, hP₁_eq⟩ := hP₁_dvd
  let m : ℕ := Nat.sqrt n
  let N : ℕ := Nat.sqrt m
  have hN_ge1 : 1 ≤ N := by
    have hm1 : 1 ≤ m := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hN_pos : 0 < N := by omega
  have hN_pow4_le : (N : ℝ) ^ 4 ≤ (n : ℝ) := by
    have h1 : N ^ 2 ≤ m := Nat.sqrt_le' m
    have h2 : m ^ 2 ≤ n := Nat.sqrt_le' n
    have h3 : N ^ 4 ≤ n := by
      calc N ^ 4 = (N ^ 2) ^ 2 := by ring
        _ ≤ m ^ 2 := Nat.pow_le_pow_left h1 2
        _ ≤ n := h2
    exact_mod_cast h3
  have hn_le_2N4 : (n : ℝ) ≤ (2 * (N : ℝ)) ^ 4 := by
    have h1 : m < (N + 1) ^ 2 := Nat.lt_succ_sqrt' m
    have h2 : n < (m + 1) ^ 2 := Nat.lt_succ_sqrt' n
    have h3 : m + 1 ≤ (N + 1) ^ 2 := by omega
    have h4 : n ≤ (N + 1) ^ 4 := by
      calc n ≤ (m + 1) ^ 2 := le_of_lt h2
        _ ≤ ((N + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
        _ = (N + 1) ^ 4 := by ring
    have h5 : N + 1 ≤ 2 * N := by omega
    have h6 : n ≤ (2 * N) ^ 4 := h4.trans (Nat.pow_le_pow_left h5 4)
    exact_mod_cast h6
  have hmain := height_lower_of_dvd_X_sub_one_pow P₁ Q n k N hN_pos hP₁_deg hP₁_flat hP₁_c0 hP₁_eq
  have hQ_pos : (0 : ℝ) < (OMA.S_mo_415921.height Q : ℝ) := by
    by_contra hle
    push Not at hle
    have h0 : (OMA.S_mo_415921.height Q : ℝ) = 0 :=
      le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hmain
    linarith only [hmain]
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlog_main : (0 : ℝ) ≤ (k : ℝ) * Real.log (Real.pi / (N : ℝ)) +
      (N : ℝ) * Real.log ((n : ℝ) + 1) + Real.log (OMA.S_mo_415921.height Q : ℝ) := by
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1) hmain
    rw [Real.log_one] at hlog
    rw [Real.log_mul (by positivity) (ne_of_gt hQ_pos)] at hlog
    rw [Real.log_mul (by positivity) (by positivity)] at hlog
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith only [hlog]
  have hlog_N_pi : (1 / 8 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((N : ℝ) / Real.pi) := by
    have hlog_2N : Real.log (n : ℝ) ≤ 4 * Real.log 2 + 4 * Real.log (N : ℝ) := by
      have h1 : Real.log (n : ℝ) ≤ Real.log ((2 * (N : ℝ)) ^ 4) :=
        Real.log_le_log hn_pos hn_le_2N4
      rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt hNR_pos)] at h1
      push_cast at h1
      linarith only [h1]
    have hlog_2pi : Real.log (2 * Real.pi) ≤ (1 / 8 : ℝ) * Real.log (n : ℝ) := by
      have hlt8 : 2 * Real.pi ≤ (2 : ℝ) ^ 3 := by
        have := Real.pi_lt_four
        linarith only [this]
      have h1 : Real.log (2 * Real.pi) ≤ Real.log ((2 : ℝ) ^ 3) :=
        Real.log_le_log (by positivity) hlt8
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith only [h1, hlogn_ge, hlog2_gt]
    rw [Real.log_div (ne_of_gt hNR_pos) (ne_of_gt hpi_pos)]
    rw [Real.log_mul (by norm_num) (ne_of_gt hpi_pos)] at hlog_2pi
    linarith only [hlog_2N, hlog_2pi]
  have hlog_flip : Real.log (Real.pi / (N : ℝ)) = -Real.log ((N : ℝ) / Real.pi) := by
    rw [Real.log_div (ne_of_gt hpi_pos) (ne_of_gt hNR_pos),
      Real.log_div (ne_of_gt hNR_pos) (ne_of_gt hpi_pos)]
    ring
  have hterm1 : (1 / 32 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
      (k : ℝ) * Real.log ((N : ℝ) / Real.pi) := by
    have hmul : ((1 / 4 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) *
        ((1 / 8 : ℝ) * Real.log (n : ℝ)) ≤ (k : ℝ) * Real.log ((N : ℝ) / Real.pi) := by
      exact mul_le_mul hk_ge_quarter hlog_N_pi (by positivity) (Nat.cast_nonneg k)
    have hsimp : Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ) =
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [Real.sqrt_div (le_of_lt hn_pos), Real.sqrt_mul (le_of_lt hn_pos)]
      have hne : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlogn_pos)
      field_simp [hne]
      exact (Real.sq_sqrt (le_of_lt hlogn_pos)).symm
    linarith only [hmul, hsimp]
  have hterm2 : (N : ℝ) * Real.log ((n : ℝ) + 1) ≤
      (1 / 64 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have hN_le_t : (N : ℝ) ≤ t := by
      have h1 : (N : ℝ) ^ 4 ≤ t ^ 4 := by rw [ht_four]; exact hN_pow4_le
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) ht_nonneg h1
    have hN2_le : (N : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) := by
      rw [← ht_sq]
      exact pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_t 2
    have hlog_small : 16384 * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← ht_sq]
      nlinarith only [ht_ge, hlogn_le_4t]
    have hsq_le : ((N : ℝ) * Real.log ((n : ℝ) + 1)) ^ 2 ≤
        ((1 / 64 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : (Real.log ((n : ℝ) + 1)) ^ 2 ≤ (2 * Real.log (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hn_pos])) hlogn1_le_2 2
      have h2 : (N : ℝ) ^ 2 * (Real.log ((n : ℝ) + 1)) ^ 2 ≤
          Real.sqrt (n : ℝ) * (4 * (Real.log (n : ℝ)) ^ 2) := by
        have hstep := mul_le_mul hN2_le h1 (sq_nonneg _) (Real.sqrt_nonneg _)
        linarith only [hstep]
      have h3 : Real.sqrt (n : ℝ) * (4 * (Real.log (n : ℝ)) ^ 2) ≤
          (1 / 4096 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt (le_of_lt hn_pos)
        have h4 : 4 * Real.log (n : ℝ) ≤ (1 / 4096 : ℝ) * Real.sqrt (n : ℝ) := by
          linarith only [hlog_small]
        have h5 : Real.sqrt (n : ℝ) * (4 * Real.log (n : ℝ)) * Real.log (n : ℝ) ≤
            Real.sqrt (n : ℝ) * ((1 / 4096 : ℝ) * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hlogn_pos)
          exact mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)
        calc Real.sqrt (n : ℝ) * (4 * (Real.log (n : ℝ)) ^ 2)
            = Real.sqrt (n : ℝ) * (4 * Real.log (n : ℝ)) * Real.log (n : ℝ) := by ring
          _ ≤ Real.sqrt (n : ℝ) * ((1 / 4096 : ℝ) * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) := h5
          _ = (1 / 4096 : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) := by ring
          _ = (1 / 4096 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by rw [hsqn]
      linarith only [h2, h3]
    have hnn_r : 0 ≤ (1 / 64 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by positivity
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hnn_r hsq_le
  have hlog_Q : (1 / 64 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
      Real.log (OMA.S_mo_415921.height Q : ℝ) := by
    rw [hlog_flip] at hlog_main
    linarith only [hlog_main, hterm1, hterm2]
  have hexp_Q : Real.exp ((1 / 64 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤
      (OMA.S_mo_415921.height Q : ℝ) := by
    calc Real.exp ((1 / 64 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
        ≤ Real.exp (Real.log (OMA.S_mo_415921.height Q : ℝ)) := Real.exp_le_exp.mpr hlog_Q
      _ = (OMA.S_mo_415921.height Q : ℝ) := Real.exp_log hQ_pos
  let s : ℕ := n - P₁.natDegree
  let P : ℤ[X] := (X : ℤ[X]) ^ s * P₁
  have hP_deg : P.natDegree = n := by
    dsimp only [P]
    rw [natDegree_X_pow_mul s hP₁_ne]
    omega
  have hP_flat : OMA.S_mo_415921.IsFlat P := by
    intro i
    dsimp only [P]
    rw [coeff_X_pow_mul']
    split_ifs with hsi
    · exact hP₁_flat (i - s)
    · simp
  have hQ_dvd_P : Q ∣ P := by
    refine ⟨(X : ℤ[X]) ^ s * (X - 1 : ℤ[X]) ^ k, ?_⟩
    dsimp only [P]
    rw [hP₁_eq]
    ring
  exact ⟨P, Q, hP_deg, hP_flat, hQ_dvd_P, hexp_Q⟩

end Mo415921Lower

namespace Mo415921Upper

open Polynomial Filter Complex Real
open OMA.S_mo_415921

section

open Classical

/-! ### Section 1: Reduction to monic flat polynomials with unit constant term -/

lemma natAbs_coeff_le_height (Q : ℤ[X]) (i : ℕ) : (Q.coeff i).natAbs ≤ height Q := by
  by_cases hi : i ∈ Q.support
  · exact Finset.le_sup (f := fun j => (Q.coeff j).natAbs) hi
  · rw [mem_support_iff, not_not] at hi
    simp [hi]

lemma height_le_of_forall_coeff {Q : ℤ[X]} {B : ℕ} (h : ∀ i, (Q.coeff i).natAbs ≤ B) :
    height Q ≤ B :=
  Finset.sup_le fun i _ => h i

lemma height_C_mul_unit {u : ℤ} (hu : u.natAbs = 1) (Q : ℤ[X]) :
    height (C u * Q) = height Q := by
  apply le_antisymm
  · apply height_le_of_forall_coeff
    intro i
    rw [coeff_C_mul, Int.natAbs_mul, hu, one_mul]
    exact natAbs_coeff_le_height Q i
  · apply height_le_of_forall_coeff
    intro i
    have h1 := natAbs_coeff_le_height (C u * Q) i
    rwa [coeff_C_mul, Int.natAbs_mul, hu, one_mul] at h1

lemma height_X_pow_mul (j : ℕ) (Q : ℤ[X]) :
    height (X ^ j * Q) = height Q := by
  apply le_antisymm
  · apply height_le_of_forall_coeff
    intro i
    rw [coeff_X_pow_mul']
    split_ifs
    · exact natAbs_coeff_le_height Q (i - j)
    · simp
  · apply height_le_of_forall_coeff
    intro i
    have h1 := natAbs_coeff_le_height (X ^ j * Q) (i + j)
    rwa [coeff_X_pow_mul] at h1

lemma exists_X_pow_mul_coeff_zero_ne_zero {f : ℤ[X]} (hf : f ≠ 0) :
    ∃ f₁ : ℤ[X], f = X ^ f.natTrailingDegree * f₁ ∧ f₁.coeff 0 ≠ 0 := by
  have hdvd : X ^ f.natTrailingDegree ∣ f := by
    rw [X_pow_dvd_iff]
    intro i hi
    exact coeff_eq_zero_of_lt_natTrailingDegree hi
  obtain ⟨f₁, hf₁⟩ := hdvd
  refine ⟨f₁, hf₁, ?_⟩
  have h0 : f₁.coeff 0 = f.trailingCoeff := by
    rw [trailingCoeff]
    have h := congrArg (fun g => g.coeff (0 + f.natTrailingDegree)) hf₁
    rw [coeff_X_pow_mul, zero_add] at h
    exact h.symm
  rw [h0]
  exact trailingCoeff_nonzero_iff_nonzero.mpr hf

lemma int_mul_self_of_natAbs_eq_one {u : ℤ} (hu : u.natAbs = 1) : u * u = 1 := by
  rcases Int.natAbs_eq_iff.mp hu with rfl | rfl <;> norm_num

lemma reduce_to_monic_nonzero_const {n : ℕ} (hn : 1 ≤ n) {P Q : ℤ[X]}
    (hdeg : P.natDegree = n) (hflat : IsFlat P) (hdvd : Q ∣ P) :
    ∃ P₁ Q₁ : ℤ[X], P₁.Monic ∧ Q₁.Monic ∧ IsFlat P₁ ∧ P₁.natDegree ≤ n ∧
      Q₁ ∣ P₁ ∧ (P₁.coeff 0).natAbs = 1 ∧ (Q₁.coeff 0).natAbs = 1 ∧
      height Q = height Q₁ := by
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  obtain ⟨R, hPQR⟩ := hdvd
  have hQ0 : Q ≠ 0 := fun h => hP0 (by rw [hPQR, h, zero_mul])
  have hR0 : R ≠ 0 := fun h => hP0 (by rw [hPQR, h, mul_zero])
  obtain ⟨P₁, hP₁eq, hP₁c0⟩ := exists_X_pow_mul_coeff_zero_ne_zero hP0
  obtain ⟨Q₁, hQ₁eq, hQ₁c0⟩ := exists_X_pow_mul_coeff_zero_ne_zero hQ0
  obtain ⟨R₁, hR₁eq, hR₁c0⟩ := exists_X_pow_mul_coeff_zero_ne_zero hR0
  have htd : P.natTrailingDegree = Q.natTrailingDegree + R.natTrailingDegree := by
    rw [hPQR, natTrailingDegree_mul hQ0 hR0]
  have hP₁QR : P₁ = Q₁ * R₁ := by
    have hmul : X ^ P.natTrailingDegree * P₁ = X ^ P.natTrailingDegree * (Q₁ * R₁) := by
      calc X ^ P.natTrailingDegree * P₁ = P := hP₁eq.symm
        _ = Q * R := hPQR
        _ = (X ^ Q.natTrailingDegree * Q₁) * (X ^ R.natTrailingDegree * R₁) := by
            rw [← hQ₁eq, ← hR₁eq]
        _ = X ^ (Q.natTrailingDegree + R.natTrailingDegree) * (Q₁ * R₁) := by
            rw [pow_add]; ring
        _ = X ^ P.natTrailingDegree * (Q₁ * R₁) := by rw [← htd]
    have hX0 : (X ^ P.natTrailingDegree : ℤ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    exact mul_left_cancel₀ hX0 hmul
  have hflat₁ : IsFlat P₁ := by
    intro i
    have hci : P₁.coeff i = P.coeff (i + P.natTrailingDegree) := by
      have h := congrArg (fun g => g.coeff (i + P.natTrailingDegree)) hP₁eq
      rw [coeff_X_pow_mul] at h
      exact h.symm
    rw [hci]
    exact hflat _
  have hP₁0 : P₁ ≠ 0 := fun h => hP₁c0 (by simp [h])
  have hdeg₁ : P₁.natDegree ≤ n := by
    have h1 : P.natDegree = P.natTrailingDegree + P₁.natDegree := by
      conv_lhs => rw [hP₁eq]
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hP₁0, natDegree_X_pow]
    omega
  have hP₁abs0 : (P₁.coeff 0).natAbs = 1 := by
    have hle := hflat₁ 0
    have hpos : 0 < (P₁.coeff 0).natAbs := Int.natAbs_pos.mpr hP₁c0
    omega
  have hQ₁abs0 : (Q₁.coeff 0).natAbs = 1 := by
    have hmul0 : Q₁.coeff 0 * R₁.coeff 0 = P₁.coeff 0 := by
      rw [hP₁QR, mul_coeff_zero]
    have hprod : (Q₁.coeff 0).natAbs * (R₁.coeff 0).natAbs = 1 := by
      rw [← Int.natAbs_mul, hmul0, hP₁abs0]
    exact Nat.eq_one_of_mul_eq_one_right hprod
  have hP₁lc : P₁.leadingCoeff.natAbs = 1 := by
    have hle := hflat₁ P₁.natDegree
    have hne : P₁.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP₁0
    have hpos : 0 < P₁.leadingCoeff.natAbs := Int.natAbs_pos.mpr hne
    rw [leadingCoeff] at hpos ⊢
    omega
  have hQ₁lc : Q₁.leadingCoeff.natAbs = 1 := by
    have hmul : Q₁.leadingCoeff * R₁.leadingCoeff = P₁.leadingCoeff := by
      rw [hP₁QR, leadingCoeff_mul]
    have hprod : Q₁.leadingCoeff.natAbs * R₁.leadingCoeff.natAbs = 1 := by
      rw [← Int.natAbs_mul, hmul, hP₁lc]
    exact Nat.eq_one_of_mul_eq_one_right hprod
  set uP := P₁.leadingCoeff
  set uQ := Q₁.leadingCoeff
  have huP2 : uP * uP = 1 := int_mul_self_of_natAbs_eq_one hP₁lc
  have huQ2 : uQ * uQ = 1 := int_mul_self_of_natAbs_eq_one hQ₁lc
  refine ⟨C uP * P₁, C uQ * Q₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C]
    exact huP2
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C]
    exact huQ2
  · intro i
    rw [coeff_C_mul, Int.natAbs_mul, hP₁lc, one_mul]
    exact hflat₁ i
  · calc (C uP * P₁).natDegree ≤ P₁.natDegree := natDegree_C_mul_le uP P₁
      _ ≤ n := hdeg₁
  · refine ⟨C (uP * uQ) * R₁, ?_⟩
    calc C uP * P₁ = C uP * (Q₁ * R₁) := by rw [hP₁QR]
      _ = C (uQ * uQ) * (C uP * (Q₁ * R₁)) := by rw [huQ2, map_one, one_mul]
      _ = C uQ * Q₁ * (C (uP * uQ) * R₁) := by rw [map_mul, map_mul]; ring
  · rw [coeff_C_mul, Int.natAbs_mul, hP₁lc, hP₁abs0]
  · rw [coeff_C_mul, Int.natAbs_mul, hQ₁lc, hQ₁abs0]
  · rw [height_C_mul_unit hQ₁lc, hQ₁eq, height_X_pow_mul]

/-! ### Section 2: Mahler measure, Cauchy root bound, and root log-modulus sum -/

noncomputable abbrev toC (P : ℤ[X]) : ℂ[X] := P.map (Int.castRingHom ℂ)

lemma norm_intCast_eq_natAbs (m : ℤ) : ‖(m : ℂ)‖ = (m.natAbs : ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

lemma norm_multiset_prod' (s : Multiset ℂ) : ‖s.prod‖ = (s.map (fun z => ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

lemma multiset_product_map_two {α β : Type*} (f : α → β) (s t : Multiset α) :
    (s.map f).product (t.map f) = (s.product t).map (Prod.map f f) := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.product]
  | cons a s ih =>
    rw [Multiset.map_cons]
    change (f a ::ₘ s.map f) ×ˢ (t.map f) = ((a ::ₘ s) ×ˢ t).map (Prod.map f f)
    rw [Multiset.cons_product, Multiset.cons_product, Multiset.map_add]
    exact congrArg₂ (· + ·) (by simp [Multiset.map_map]) ih

lemma multiset_product_map {α β : Type*} (f : α → β) (s : Multiset α) :
    (s.map f).product (s.map f) = (s.product s).map (Prod.map f f) :=
  multiset_product_map_two f s s

lemma toC_monic {P : ℤ[X]} (hP : P.Monic) : (toC P).Monic :=
  hP.map (Int.castRingHom ℂ)

lemma toC_natDegree {P : ℤ[X]} : (toC P).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int _

lemma toC_norm_coeff (P : ℤ[X]) (i : ℕ) : ‖(toC P).coeff i‖ = ((P.coeff i).natAbs : ℝ) := by
  simp [toC]

lemma mahlerMeasure_flat_le {n : ℕ} {P : ℤ[X]} (hflat : IsFlat P) (hdeg : P.natDegree ≤ n) :
    (toC P).mahlerMeasure ≤ Real.sqrt ((n : ℝ) + 1) := by
  calc (toC P).mahlerMeasure
      ≤ Real.sqrt (∑ i ∈ (toC P).support, ‖(toC P).coeff i‖ ^ 2) :=
        (toC P).mahlerMeasure_le_sqrt_sum_sq_norm_coeff
    _ ≤ Real.sqrt ((n : ℝ) + 1) := by
        apply Real.sqrt_le_sqrt
        have hsum : ∑ i ∈ (toC P).support, ‖(toC P).coeff i‖ ^ 2 ≤ ((toC P).support.card : ℝ) := by
          calc ∑ i ∈ (toC P).support, ‖(toC P).coeff i‖ ^ 2
              ≤ ∑ _i ∈ (toC P).support, (1 : ℝ) := by
                apply Finset.sum_le_sum
                intro i _
                rw [toC_norm_coeff]
                have hle : ((P.coeff i).natAbs : ℝ) ≤ 1 := by exact_mod_cast hflat i
                nlinarith [Nat.cast_nonneg (α := ℝ) (P.coeff i).natAbs]
            _ = ((toC P).support.card : ℝ) := by simp
        have hcard : (toC P).support.card ≤ n + 1 := by
          calc (toC P).support.card ≤ (toC P).natDegree + 1 := card_supp_le_succ_natDegree _
            _ = P.natDegree + 1 := by rw [toC_natDegree]
            _ ≤ n + 1 := Nat.add_le_add_right hdeg 1
        exact hsum.trans (by exact_mod_cast hcard)

lemma mahlerMeasure_dvd_le {P Q : ℤ[X]} (hP : P ≠ 0) (hdvd : Q ∣ P) :
    (toC Q).mahlerMeasure ≤ (toC P).mahlerMeasure := by
  obtain ⟨R, rfl⟩ := hdvd
  have hR : R ≠ 0 := fun h => hP (by simp [h])
  have h1 : 1 ≤ (toC R).mahlerMeasure := Polynomial.one_le_mahlerMeasure_of_ne_zero hR
  calc (toC Q).mahlerMeasure
      = (toC Q).mahlerMeasure * 1 := (mul_one _).symm
    _ ≤ (toC Q).mahlerMeasure * (toC R).mahlerMeasure :=
        mul_le_mul_of_nonneg_left h1 (mahlerMeasure_nonneg _)
    _ = (toC (Q * R)).mahlerMeasure := by
        rw [← mahlerMeasure_mul]
        simp only [toC, Polynomial.map_mul]

lemma norm_root_le_two_of_flat_monic {P : ℤ[X]} (hmon : P.Monic) (hflat : IsFlat P)
    {α : ℂ} (hα : α ∈ (toC P).roots) : ‖α‖ ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have hP0 : toC P ≠ 0 := (toC_monic hmon).ne_zero
  have heval : (toC P).eval α = 0 := (mem_roots hP0).mp hα
  set m := (toC P).natDegree
  have hsum : (toC P).eval α = α ^ m + ∑ i ∈ Finset.range m, (toC P).coeff i * α ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    have hlc : (toC P).coeff m = 1 := (toC_monic hmon).coeff_natDegree
    rw [hlc, one_mul]
  have hneg : α ^ m = -(∑ i ∈ Finset.range m, (toC P).coeff i * α ^ i) := by
    linear_combination heval - hsum
  have hnorm : ‖α‖ ^ m ≤ ∑ i ∈ Finset.range m, ‖α‖ ^ i := by
    calc ‖α‖ ^ m = ‖α ^ m‖ := (norm_pow α m).symm
      _ = ‖-(∑ i ∈ Finset.range m, (toC P).coeff i * α ^ i)‖ := by rw [hneg]
      _ = ‖∑ i ∈ Finset.range m, (toC P).coeff i * α ^ i‖ := norm_neg _
      _ ≤ ∑ i ∈ Finset.range m, ‖(toC P).coeff i * α ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range m, ‖α‖ ^ i := by
          apply Finset.sum_le_sum
          intro i _
          rw [norm_mul, norm_pow, toC_norm_coeff]
          have hc : ((P.coeff i).natAbs : ℝ) ≤ 1 := by exact_mod_cast hflat i
          nlinarith [pow_nonneg (norm_nonneg α) i]
  have hgeom : (∑ i ∈ Finset.range m, ‖α‖ ^ i) * (‖α‖ - 1) = ‖α‖ ^ m - 1 :=
    geom_sum_mul ‖α‖ m
  have h1 : 0 < ‖α‖ - 1 := by linarith
  have h2 : ‖α‖ ^ m * (‖α‖ - 1) ≤ ‖α‖ ^ m - 1 := by
    rw [← hgeom]
    exact mul_le_mul_of_nonneg_right hnorm h1.le
  have h3 : 1 ≤ ‖α‖ ^ m := one_le_pow₀ (by linarith)
  nlinarith

lemma root_ne_zero_of_coeff_zero_natAbs_one {P : ℤ[X]} (hc0 : (P.coeff 0).natAbs = 1)
    {α : ℂ} (hα : α ∈ (toC P).roots) : α ≠ 0 := by
  intro h0
  subst h0
  have hP0 : toC P ≠ 0 := by
    intro h
    have : (toC P).coeff 0 = 0 := by simp [h]
    simp [toC] at this
    rw [this] at hc0
    norm_num at hc0
  have hev : (toC P).eval 0 = 0 := (mem_roots hP0).mp hα
  rw [← coeff_zero_eq_eval_zero] at hev
  simp [toC] at hev
  rw [hev] at hc0
  norm_num at hc0

lemma half_abs_sub_one_le_abs_log {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) :
    |x - 1| / 2 ≤ |Real.log x| := by
  rcases le_or_gt x 1 with hle | hgt
  · have hlog_le : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
    have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hx0.le hle
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hlog_nonpos]
    linarith
  · have hinv : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
    rw [Real.log_inv] at hinv
    have hlog_pos : 0 ≤ Real.log x := Real.log_nonneg hgt.le
    rw [abs_of_pos (by linarith), abs_of_nonneg hlog_pos]
    have hdiv : (x - 1) / 2 ≤ (x - 1) / x :=
      div_le_div_of_nonneg_left (by linarith) hx0 hx2
    have heq : (x - 1) / x = 1 - x⁻¹ := by field_simp
    linarith

lemma posLog_eq_max_zero_log (x : ℝ) : Real.posLog x = max 0 (Real.log x) := rfl

lemma sum_abs_log_roots_eq_two_mul_logMahlerMeasure {p : ℂ[X]} (hmon : p.Monic)
    (he0 : ‖p.eval 0‖ = 1) :
    (p.roots.map (fun α => |Real.log ‖α‖|)).sum = 2 * p.logMahlerMeasure := by
  have hp0 : p ≠ 0 := hmon.ne_zero
  have hsplit := (IsAlgClosed.splits p).eq_prod_roots
  rw [hmon.leadingCoeff, map_one, one_mul] at hsplit
  have hprod_norm : (p.roots.map (fun α => ‖α‖)).prod = 1 := by
    have hev0 : p.eval 0 = (p.roots.map (fun α => -α)).prod := by
      conv_lhs => rw [hsplit]
      rw [eval_multiset_prod, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro α _
      simp
    have h1 : ‖p.eval 0‖ = (p.roots.map (fun α => ‖α‖)).prod := by
      rw [hev0, norm_multiset_prod', Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro α _
      simp
    linarith
  have hroot_ne0 : ∀ α ∈ p.roots, ‖α‖ ≠ 0 := by
    intro α hα h0
    have hzero : α = 0 := norm_eq_zero.mp h0
    subst hzero
    have := (mem_roots hp0).mp hα
    rw [this, norm_zero] at he0
    norm_num at he0
  have hsum_log : (p.roots.map (fun α => Real.log ‖α‖)).sum = 0 := by
    have hmem : ∀ r ∈ p.roots.map (fun α => ‖α‖), r ≠ 0 := by
      intro r hr
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hr
      exact hroot_ne0 α hα
    have hlog := Real.log_multiset_prod hmem
    rw [hprod_norm, Real.log_one, Multiset.map_map] at hlog
    exact hlog.symm
  have hmahler : p.logMahlerMeasure = (p.roots.map (fun α => Real.posLog ‖α‖)).sum := by
    rw [p.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots, hmon.leadingCoeff,
      norm_one, Real.log_one, zero_add]
  have hpt : ∀ α : ℂ, |Real.log ‖α‖| = 2 * Real.posLog ‖α‖ - Real.log ‖α‖ := by
    intro α
    rw [posLog_eq_max_zero_log]
    rcases le_or_gt 0 (Real.log ‖α‖) with h | h
    · rw [abs_of_nonneg h, max_eq_right h]; ring
    · rw [abs_of_neg h, max_eq_left h.le]; ring
  calc (p.roots.map (fun α => |Real.log ‖α‖|)).sum
      = (p.roots.map (fun α => 2 * Real.posLog ‖α‖ - Real.log ‖α‖)).sum := by
        congr 1; exact Multiset.map_congr rfl fun α _ => hpt α
    _ = (p.roots.map (fun α => 2 * Real.posLog ‖α‖)).sum -
        (p.roots.map (fun α => Real.log ‖α‖)).sum := by
        simp [sub_eq_add_neg]
    _ = 2 * (p.roots.map (fun α => Real.posLog ‖α‖)).sum - 0 := by
        rw [hsum_log, ← Multiset.sum_map_mul_left]
    _ = 2 * p.logMahlerMeasure := by rw [hmahler, sub_zero]

/-! ### Section 3: Local Jensen bound and multiplicity square sum -/

lemma circleAverage_log_norm_poly_mul {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (z : ℂ) {R : ℝ} (hR : R ≠ 0) :
    Real.circleAverage (fun w => Real.log ‖(p * q).eval w‖) z R =
    Real.circleAverage (fun w => Real.log ‖p.eval w‖) z R +
    Real.circleAverage (fun w => Real.log ‖q.eval w‖) z R := by
  have hint_p : CircleIntegrable (fun w => Real.log ‖p.eval w‖) z R :=
    (analyticOnNhd_id.aeval_polynomial p).meromorphicOn.circleIntegrable_log_norm
  have hint_q : CircleIntegrable (fun w => Real.log ‖q.eval w‖) z R :=
    (analyticOnNhd_id.aeval_polynomial q).meromorphicOn.circleIntegrable_log_norm
  rw [← Real.circleAverage_fun_add hint_p hint_q]
  apply Real.circleAverage_congr_codiscreteWithin _ hR
  have hfin : {w : ℂ | p.eval w = 0 ∨ q.eval w = 0}.Finite := by
    refine ((p * q).roots.finite_toSet).subset ?_
    intro w hw
    simp only [Set.mem_ofPred_eq, mem_roots (mul_ne_zero hp hq)] at hw ⊢
    rcases hw with h | h <;> simp [h]
  have hmem : ({w : ℂ | p.eval w = 0 ∨ q.eval w = 0}ᶜ : Set ℂ) ∈
      codiscreteWithin (Metric.sphere z |R|) := by
    rw [codiscreteWithin_iff_locallyFiniteComplementWithin]
    intro w _
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    simpa using hfin.subset Set.inter_subset_right
  filter_upwards [hmem] with w hw
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at hw
  rw [eval_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hw.1) (norm_ne_zero_iff.mpr hw.2)]

lemma circleAverage_log_norm_monic_poly {p : ℂ[X]} (hmon : p.Monic) (z : ℂ) {R : ℝ} (hR : R ≠ 0) :
    Real.circleAverage (fun w => Real.log ‖p.eval w‖) z R =
    (p.roots.map (fun α => Real.log R + Real.posLog (R⁻¹ * ‖z - α‖))).sum := by
  have hsplit := (IsAlgClosed.splits p).eq_prod_roots
  rw [hmon.leadingCoeff, map_one, one_mul] at hsplit
  suffices ∀ s : Multiset ℂ,
      Real.circleAverage (fun w => Real.log ‖((s.map (fun α => X - C α)).prod).eval w‖) z R =
      (s.map (fun α => Real.log R + Real.posLog (R⁻¹ * ‖z - α‖))).sum by
    conv_lhs => rw [hsplit]
    exact this p.roots
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    simp [Real.circleAverage_const]
  | cons a s ih =>
    have hlin_ne : (X - C a : ℂ[X]) ≠ 0 := X_sub_C_ne_zero a
    have hprod_ne : (s.map (fun α => X - C α)).prod ≠ 0 := by
      intro h0
      have h0mem : (0 : ℂ[X]) ∈ s.map (fun α => X - C α) := Multiset.prod_eq_zero_iff.mp h0
      obtain ⟨α, _, hα0⟩ := Multiset.mem_map.mp h0mem
      exact X_sub_C_ne_zero α hα0
    rw [Multiset.map_cons, Multiset.prod_cons,
      circleAverage_log_norm_poly_mul hlin_ne hprod_ne z hR, ih,
      Multiset.map_cons, Multiset.sum_cons]
    congr 1
    simpa [eval_sub, eval_X, eval_C] using
      circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (a := a) (c := z) hR

lemma local_jensen_monic_poly {p : ℂ[X]} (hmon : p.Monic) {z : ℂ} (hz : p.eval z ≠ 0)
    {r R M : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hM : 1 ≤ M)
    (hbound : ∀ w ∈ Metric.sphere z |R|, ‖p.eval w‖ ≤ M)
    (S : Finset ℂ) (hS_sub : S ⊆ p.roots.toFinset) (hS_close : ∀ α ∈ S, ‖z - α‖ ≤ r) :
    (∑ α ∈ S, (p.rootMultiplicity α : ℝ)) * Real.log (R / r) ≤ Real.log M - Real.log ‖p.eval z‖ := by
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hp0 : p ≠ 0 := hmon.ne_zero
  have hsplit := (IsAlgClosed.splits p).eq_prod_roots
  rw [hmon.leadingCoeff, map_one, one_mul] at hsplit
  have havg_le : Real.circleAverage (fun w => Real.log ‖p.eval w‖) z R ≤ Real.log M := by
    apply Real.circleAverage_mono_on_of_le_circle
    · exact (analyticOnNhd_id.aeval_polynomial p).meromorphicOn.circleIntegrable_log_norm
    · intro w hw
      by_cases h0 : p.eval w = 0
      · simp [h0, Real.log_nonneg hM]
      · exact Real.log_le_log (norm_pos_iff.mpr h0) (hbound w hw)
  have hlog_eval : Real.log ‖p.eval z‖ = (p.roots.map (fun α => Real.log ‖z - α‖)).sum := by
    have hev : p.eval z = (p.roots.map (fun α => z - α)).prod := by
      conv_lhs => rw [hsplit]
      rw [eval_multiset_prod, Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun α _ => by simp
    have hnorm : ‖p.eval z‖ = (p.roots.map (fun α => ‖z - α‖)).prod := by
      rw [hev, norm_multiset_prod', Multiset.map_map]
      rfl
    have hne : ∀ x ∈ p.roots.map (fun α => ‖z - α‖), x ≠ 0 := by
      intro x hx
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx
      apply norm_ne_zero_iff.mpr
      intro hza
      have hroot : α = z := (sub_eq_zero.mp hza).symm
      subst hroot
      exact hz ((mem_roots hp0).mp hα)
    rw [hnorm, Real.log_multiset_prod hne, Multiset.map_map]
    rfl
  have hdiff :
      (p.roots.map (fun α => Real.log R + Real.posLog (R⁻¹ * ‖z - α‖) - Real.log ‖z - α‖)).sum ≤
      Real.log M - Real.log ‖p.eval z‖ := by
    have hsub :
        (p.roots.map (fun α => Real.log R + Real.posLog (R⁻¹ * ‖z - α‖) - Real.log ‖z - α‖)).sum =
        (p.roots.map (fun α => Real.log R + Real.posLog (R⁻¹ * ‖z - α‖))).sum -
        (p.roots.map (fun α => Real.log ‖z - α‖)).sum := by
      simp [sub_eq_add_neg]
    rw [hsub, ← circleAverage_log_norm_monic_poly hmon z hR.ne', ← hlog_eval]
    linarith
  set g : ℂ → ℝ := fun α => Real.log R + Real.posLog (R⁻¹ * ‖z - α‖) - Real.log ‖z - α‖
  have hg_nonneg : ∀ α ∈ p.roots.toFinset, 0 ≤ g α := by
    intro α hα
    have hne : z - α ≠ 0 := by
      intro hza
      have hroot : α = z := (sub_eq_zero.mp hza).symm
      subst hroot
      exact hz ((mem_roots hp0).mp (Multiset.mem_toFinset.mp hα))
    have hpos : 0 < ‖z - α‖ := norm_pos_iff.mpr hne
    dsimp only [g]
    rw [posLog_eq_max_zero_log]
    rcases le_or_gt ‖z - α‖ R with hle | hgt
    · have hlog : Real.log ‖z - α‖ ≤ Real.log R := Real.log_le_log hpos hle
      have hmax : 0 ≤ max 0 (Real.log (R⁻¹ * ‖z - α‖)) := le_max_left _ _
      linarith
    · have hge : Real.log (R⁻¹ * ‖z - α‖) ≤ max 0 (Real.log (R⁻¹ * ‖z - α‖)) := le_max_right _ _
      have hlm : Real.log (R⁻¹ * ‖z - α‖) = -Real.log R + Real.log ‖z - α‖ := by
        rw [Real.log_mul (inv_ne_zero hR.ne') hpos.ne', Real.log_inv]
      linarith
  have hg_ge : ∀ α ∈ S, Real.log (R / r) ≤ g α := by
    intro α hα
    have hα_root : α ∈ p.roots := Multiset.mem_toFinset.mp (hS_sub hα)
    have hne : z - α ≠ 0 := by
      intro hza
      have hroot : α = z := (sub_eq_zero.mp hza).symm
      subst hroot
      exact hz ((mem_roots hp0).mp hα_root)
    have hpos : 0 < ‖z - α‖ := norm_pos_iff.mpr hne
    have hclose : ‖z - α‖ ≤ r := hS_close α hα
    dsimp only [g]
    rw [posLog_eq_max_zero_log]
    have hmax : 0 ≤ max 0 (Real.log (R⁻¹ * ‖z - α‖)) := le_max_left _ _
    have hdiv : Real.log (R / r) ≤ Real.log (R / ‖z - α‖) :=
      Real.log_le_log (div_pos hR hr) (div_le_div_of_nonneg_left hR.le hpos hclose)
    rw [Real.log_div hR.ne' hpos.ne'] at hdiv
    linarith
  have hsum_eq :
      (p.roots.map g).sum = ∑ α ∈ p.roots.toFinset, (p.rootMultiplicity α : ℝ) * g α := by
    rw [Finset.sum_multiset_map_count]
    apply Finset.sum_congr rfl
    intro α _
    rw [Polynomial.count_roots, nsmul_eq_mul]
  calc (∑ α ∈ S, (p.rootMultiplicity α : ℝ)) * Real.log (R / r)
      = ∑ α ∈ S, (p.rootMultiplicity α : ℝ) * Real.log (R / r) := by rw [Finset.sum_mul]
    _ ≤ ∑ α ∈ S, (p.rootMultiplicity α : ℝ) * g α := by
        apply Finset.sum_le_sum
        intro α hα
        exact mul_le_mul_of_nonneg_left (hg_ge α hα) (Nat.cast_nonneg _)
    _ ≤ ∑ α ∈ p.roots.toFinset, (p.rootMultiplicity α : ℝ) * g α := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hS_sub
        intro α hα _
        exact mul_nonneg (Nat.cast_nonneg _) (hg_nonneg α hα)
    _ = (p.roots.map g).sum := hsum_eq.symm
    _ ≤ Real.log M - Real.log ‖p.eval z‖ := hdiff

lemma norm_exp_I_mul_sub_le (t s : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((s : ℂ) * Complex.I)‖ ≤ |t - s| := by
  have h1 : Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((s : ℂ) * Complex.I) =
      Complex.exp ((s : ℂ) * Complex.I) * (Complex.exp (((t - s : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set u := t - s
  have hsq : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (u / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have := Real.cos_two_mul' (u / 2)
      have hsc := Real.sin_sq_add_cos_sq (u / 2)
      have h2 : 2 * (u / 2) = u := by ring
      rw [h2] at this
      linarith
    have hsc := Real.sin_sq_add_cos_sq u
    nlinarith
  have habs : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ = |2 * Real.sin (u / 2)| := by
    have h0 : 0 ≤ ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ := norm_nonneg _
    rw [← Real.sqrt_sq h0, hsq, Real.sqrt_sq_eq_abs]
  rw [habs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsin : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

lemma intervalIntegral_indicator_Icc {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2 * Real.pi) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), (Set.Icc a b).indicator (fun _ => (1 : ℝ)) t) = b - a := by
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Icc]
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  have hsub1 : Set.Ioo a b ⊆ Set.Ioc (0 : ℝ) (2 * Real.pi) ∩ Set.Icc a b := by
    intro x hx
    exact ⟨⟨lt_of_le_of_lt ha0 hx.1, le_trans hx.2.le hb⟩, ⟨hx.1.le, hx.2.le⟩⟩
  have hsub2 : Set.Ioc (0 : ℝ) (2 * Real.pi) ∩ Set.Icc a b ⊆ Set.Icc a b := Set.inter_subset_right
  have hmeas : MeasureTheory.volume (Set.Ioc (0 : ℝ) (2 * Real.pi) ∩ Set.Icc a b) =
      ENNReal.ofReal (b - a) := by
    apply le_antisymm
    · calc MeasureTheory.volume (Set.Ioc (0 : ℝ) (2 * Real.pi) ∩ Set.Icc a b)
          ≤ MeasureTheory.volume (Set.Icc a b) := MeasureTheory.measure_mono hsub2
        _ = ENNReal.ofReal (b - a) := Real.volume_Icc
    · calc ENNReal.ofReal (b - a) = MeasureTheory.volume (Set.Ioo a b) := Real.volume_Ioo.symm
        _ ≤ MeasureTheory.volume (Set.Ioc (0 : ℝ) (2 * Real.pi) ∩ Set.Icc a b) :=
            MeasureTheory.measure_mono hsub1
  rw [MeasureTheory.Measure.real, hmeas, ENNReal.toReal_ofReal (by linarith)]

lemma sum_sq_rootMultiplicity_le {n : ℕ} (hn : 1 ≤ n) {P : ℤ[X]}
    (hmon : P.Monic) (hflat : IsFlat P) (hdeg : P.natDegree ≤ n) (hc0 : (P.coeff 0).natAbs = 1) :
    ∑ α ∈ (toC P).roots.toFinset, ((toC P).rootMultiplicity α : ℝ) ^ 2 ≤
    600 * (n : ℝ) * Real.log ((n : ℝ) + 1) := by
  set p := toC P
  have hp_mon : p.Monic := toC_monic hmon
  have hp0 : p ≠ 0 := hp_mon.ne_zero
  have hp_deg : p.natDegree ≤ n := by rw [toC_natDegree]; exact hdeg
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_n1_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by linarith)
  have hpe0 : ‖p.eval 0‖ = 1 := by
    rw [← coeff_zero_eq_eval_zero, toC_norm_coeff, hc0, Nat.cast_one]
  have hmahler_le : p.mahlerMeasure ≤ Real.sqrt ((n : ℝ) + 1) :=
    mahlerMeasure_flat_le hflat hdeg
  have hmahler_ge1 : 1 ≤ p.mahlerMeasure :=
    Polynomial.one_le_mahlerMeasure_of_ne_zero hmon.ne_zero
  have hlogM_nonneg : 0 ≤ p.logMahlerMeasure := by
    rw [p.logMahlerMeasure_eq_log_MahlerMeasure]
    exact Real.log_nonneg hmahler_ge1
  have hlogM_le : p.logMahlerMeasure ≤ Real.log ((n : ℝ) + 1) / 2 := by
    rw [p.logMahlerMeasure_eq_log_MahlerMeasure]
    have hpos : 0 < p.mahlerMeasure := lt_of_lt_of_le zero_lt_one hmahler_ge1
    calc Real.log p.mahlerMeasure
        ≤ Real.log (Real.sqrt ((n : ℝ) + 1)) := Real.log_le_log hpos hmahler_le
      _ = Real.log ((n : ℝ) + 1) / 2 := Real.log_sqrt (by positivity)
  set ε : ℝ := 1 / 64
  have hε_pos : 0 < ε := by positivity
  set U := p.roots.toFinset
  set e : ℂ → ℕ := fun α => p.rootMultiplicity α
  set U_far := U.filter (fun α => ε * (e α : ℝ) / (n : ℝ) < |‖α‖ - 1|)
  set U_near := U.filter (fun α => ¬ (ε * (e α : ℝ) / (n : ℝ) < |‖α‖ - 1|))
  have hsplit_sum : ∑ α ∈ U, (e α : ℝ) ^ 2 =
      (∑ α ∈ U_far, (e α : ℝ) ^ 2) + (∑ α ∈ U_near, (e α : ℝ) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not U _ _).symm
  -- Part 1: Far roots
  have hfar : ∑ α ∈ U_far, (e α : ℝ) ^ 2 ≤ 128 * (n : ℝ) * Real.log ((n : ℝ) + 1) := by
    have hsum_abs : ∑ α ∈ U, (e α : ℝ) * |Real.log ‖α‖| = 2 * p.logMahlerMeasure := by
      have h1 := sum_abs_log_roots_eq_two_mul_logMahlerMeasure hp_mon hpe0
      rw [← h1, Finset.sum_multiset_map_count]
      apply Finset.sum_congr rfl
      intro α _
      rw [Polynomial.count_roots, nsmul_eq_mul]
    have hfar_term : ∀ α ∈ U_far, (e α : ℝ) ^ 2 ≤ (2 * (n : ℝ) / ε) * ((e α : ℝ) * |Real.log ‖α‖|) := by
      intro α hα
      have hα_mem := (Finset.mem_filter.mp hα).1
      have hα_far := (Finset.mem_filter.mp hα).2
      have hα_root : α ∈ p.roots := Multiset.mem_toFinset.mp hα_mem
      have hα_ne0 : α ≠ 0 := root_ne_zero_of_coeff_zero_natAbs_one hc0 hα_root
      have hα_le2 : ‖α‖ ≤ 2 := norm_root_le_two_of_flat_monic hmon hflat hα_root
      have hlog_ge : |‖α‖ - 1| / 2 ≤ |Real.log ‖α‖| :=
        half_abs_sub_one_le_abs_log (norm_pos_iff.mpr hα_ne0) hα_le2
      have he_nonneg : (0 : ℝ) ≤ (e α : ℝ) := Nat.cast_nonneg _
      have h1 : ε * (e α : ℝ) / (2 * (n : ℝ)) ≤ |Real.log ‖α‖| := by
        have : ε * (e α : ℝ) / (n : ℝ) / 2 ≤ |‖α‖ - 1| / 2 := by linarith
        calc ε * (e α : ℝ) / (2 * (n : ℝ)) = ε * (e α : ℝ) / (n : ℝ) / 2 := by ring
          _ ≤ |Real.log ‖α‖| := le_trans this hlog_ge
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity : 0 ≤ 2 * (n : ℝ) / ε) he_nonneg)
      have h3 : (2 * (n : ℝ) / ε) * (e α : ℝ) * (ε * (e α : ℝ) / (2 * (n : ℝ))) = (e α : ℝ) ^ 2 := by
        field_simp
      linarith
    calc ∑ α ∈ U_far, (e α : ℝ) ^ 2
        ≤ ∑ α ∈ U_far, (2 * (n : ℝ) / ε) * ((e α : ℝ) * |Real.log ‖α‖|) :=
          Finset.sum_le_sum hfar_term
      _ ≤ ∑ α ∈ U, (2 * (n : ℝ) / ε) * ((e α : ℝ) * |Real.log ‖α‖|) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro α _ _
          positivity
      _ = (2 * (n : ℝ) / ε) * (∑ α ∈ U, (e α : ℝ) * |Real.log ‖α‖|) := by rw [← Finset.mul_sum]
      _ = (2 * (n : ℝ) / ε) * (2 * p.logMahlerMeasure) := by rw [hsum_abs]
      _ ≤ (2 * (n : ℝ) / ε) * Real.log ((n : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 128 * (n : ℝ) * Real.log ((n : ℝ) + 1) := by dsimp only [ε]; ring
  -- Part 2: Near roots via local Jensen and integration on [0, 2π]
  have hnear : ∑ α ∈ U_near, (e α : ℝ) ^ 2 ≤ 128 * Real.pi * (n : ℝ) * Real.log ((n : ℝ) + 1) := by
    set θ : ℂ → ℝ := fun α => if 0 ≤ α.arg then α.arg else α.arg + 2 * Real.pi
    set r : ℂ → ℝ := fun α => ε * (e α : ℝ) / (n : ℝ)
    set a : ℂ → ℝ := fun α => if θ α ≤ Real.pi then θ α else θ α - r α
    set b : ℂ → ℝ := fun α => if θ α ≤ Real.pi then θ α + r α else θ α
    have hθ_range : ∀ α : ℂ, 0 ≤ θ α ∧ θ α ≤ 2 * Real.pi := by
      intro α
      have harg := Complex.neg_pi_lt_arg α
      have harg2 := Complex.arg_le_pi α
      dsimp only [θ]
      split_ifs with h
      · exact ⟨h, by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith, by linarith⟩
    have hθ_exp : ∀ α : ℂ, α ≠ 0 → Complex.exp ((θ α : ℂ) * Complex.I) = α / (‖α‖ : ℂ) := by
      intro α hα
      have hnorm_ne : (‖α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα)
      have hpolar := Complex.norm_mul_exp_arg_mul_I α
      have hexp_eq : Complex.exp ((θ α : ℂ) * Complex.I) = Complex.exp ((α.arg : ℂ) * Complex.I) := by
        dsimp only [θ]
        split_ifs
        · rfl
        · push_cast
          rw [add_mul, Complex.exp_add]
          have h2pi : Complex.exp (2 * (Real.pi : ℂ) * Complex.I) = 1 := by
            simpa [mul_assoc] using Complex.exp_two_pi_mul_I
          rw [h2pi, mul_one]
      rw [hexp_eq]
      exact eq_div_of_mul_eq hnorm_ne (by rw [mul_comm, hpolar])
    have hr_bounds : ∀ α ∈ U_near, 0 < r α ∧ r α ≤ Real.pi := by
      intro α hα
      have hα_root : α ∈ p.roots := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hα).1
      have he_pos : 1 ≤ e α := by
        dsimp only [e]
        have := (Polynomial.rootMultiplicity_pos hp0).mpr ((mem_roots hp0).mp hα_root)
        omega
      have he_le : e α ≤ n := by
        have h1 : p.rootMultiplicity α ≤ p.natDegree := by
          calc p.rootMultiplicity α = p.roots.count α := (Polynomial.count_roots p).symm
            _ ≤ p.roots.card := Multiset.count_le_card α p.roots
            _ ≤ p.natDegree := Polynomial.card_roots' p
        dsimp only [e]
        omega
      refine ⟨by positivity, ?_⟩
      have hle1 : r α ≤ ε := by
        dsimp only [r]
        rw [div_le_iff₀ hn_pos]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast he_le) hε_pos.le
      dsimp only [ε] at hle1
      linarith [Real.pi_gt_three]
    have hab_bounds : ∀ α ∈ U_near, 0 ≤ a α ∧ a α ≤ b α ∧ b α ≤ 2 * Real.pi ∧ b α - a α = r α := by
      intro α hα
      obtain ⟨hθ0, hθ2⟩ := hθ_range α
      obtain ⟨hr0, hrpi⟩ := hr_bounds α hα
      dsimp only [a, b]
      split_ifs with h
      · exact ⟨hθ0, by linarith, by linarith, by ring⟩
      · exact ⟨by linarith, by linarith, hθ2, by ring⟩
    have hclose_of_mem : ∀ α ∈ U_near, ∀ t ∈ Set.Icc (a α) (b α),
        ‖circleMap 0 1 t - α‖ ≤ 2 * r α := by
      intro α hα t ht
      have hα_root : α ∈ p.roots := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hα).1
      have hα_ne0 : α ≠ 0 := root_ne_zero_of_coeff_zero_natAbs_one hc0 hα_root
      have hα_near : |‖α‖ - 1| ≤ r α := not_lt.mp (Finset.mem_filter.mp hα).2
      have hr0 : 0 < r α := (hr_bounds α hα).1
      have hdt : |t - θ α| ≤ r α := by
        dsimp only [a, b] at ht
        split_ifs at ht with h
        · rw [abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · rw [abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hcm : circleMap 0 1 t = Complex.exp ((t : ℂ) * Complex.I) := by
        simp [circleMap]
      have h1 : ‖circleMap 0 1 t - α / (‖α‖ : ℂ)‖ ≤ r α := by
        rw [hcm, ← hθ_exp α hα_ne0]
        exact le_trans (norm_exp_I_mul_sub_le t (θ α)) hdt
      have h2 : ‖α / (‖α‖ : ℂ) - α‖ = |‖α‖ - 1| := by
        have hnorm_ne : (‖α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα_ne0)
        have heq : α / (‖α‖ : ℂ) - α = ((1 - ‖α‖ : ℝ) : ℂ) * (α / (‖α‖ : ℂ)) := by
          push_cast; field_simp
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hα_ne0),
          div_self (norm_ne_zero_iff.mpr hα_ne0), mul_one, abs_sub_comm]
      calc ‖circleMap 0 1 t - α‖
          = ‖(circleMap 0 1 t - α / (‖α‖ : ℂ)) + (α / (‖α‖ : ℂ) - α)‖ := by ring_nf
        _ ≤ ‖circleMap 0 1 t - α / (‖α‖ : ℂ)‖ + ‖α / (‖α‖ : ℂ) - α‖ := norm_add_le _ _
        _ ≤ r α + r α := by rw [h2]; linarith
        _ = 2 * r α := by ring
    set K : ℝ → ℝ := fun t => ∑ α ∈ U_near, (e α : ℝ) * (Set.Icc (a α) (b α)).indicator (fun _ => (1 : ℝ)) t
    have hint_term : ∀ α ∈ U_near,
        IntervalIntegrable (fun t => (e α : ℝ) * (Set.Icc (a α) (b α)).indicator (fun _ => (1 : ℝ)) t)
          MeasureTheory.volume 0 (2 * Real.pi) := by
      intro α _
      apply IntervalIntegrable.const_mul
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Icc
    have hK_int : IntervalIntegrable K MeasureTheory.volume 0 (2 * Real.pi) := by
      have hK_eq : K = ∑ α ∈ U_near,
          (fun t => (e α : ℝ) * (Set.Icc (a α) (b α)).indicator (fun _ => (1 : ℝ)) t) := by
        ext t; simp [K]
      rw [hK_eq]
      exact IntervalIntegrable.sum U_near hint_term
    have hK_integral : (∫ t in (0 : ℝ)..(2 * Real.pi), K t) =
        (ε / (n : ℝ)) * ∑ α ∈ U_near, (e α : ℝ) ^ 2 := by
      rw [intervalIntegral.integral_finsetSum hint_term]
      have hterm : ∀ α ∈ U_near,
          (∫ t in (0 : ℝ)..(2 * Real.pi), (e α : ℝ) * (Set.Icc (a α) (b α)).indicator (fun _ => (1 : ℝ)) t) =
          (ε / (n : ℝ)) * (e α : ℝ) ^ 2 := by
        intro α hα
        obtain ⟨ha0, hab, hb2, hba⟩ := hab_bounds α hα
        rw [intervalIntegral.integral_const_mul, intervalIntegral_indicator_Icc ha0 hab hb2, hba]
        dsimp only [r]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hK_pt : ∀ t : ℝ, p.eval (circleMap 0 1 t) ≠ 0 →
        K t ≤ Real.log ((n : ℝ) + 1) - Real.log ‖p.eval (circleMap 0 1 t)‖ := by
      intro t ht_ne
      set z := circleMap 0 1 t
      have hz_norm : ‖z‖ = 1 := by simp [z, circleMap]
      set S := U_near.filter (fun α => t ∈ Set.Icc (a α) (b α))
      have hKt_eq : K t = ∑ α ∈ S, (e α : ℝ) := by
        dsimp only [K]
        rw [← Finset.sum_filter_add_sum_filter_not U_near (fun α => t ∈ Set.Icc (a α) (b α))]
        have hzero : ∑ α ∈ U_near.filter (fun α => t ∉ Set.Icc (a α) (b α)),
            (e α : ℝ) * (Set.Icc (a α) (b α)).indicator (fun _ => (1 : ℝ)) t = 0 := by
          apply Finset.sum_eq_zero
          intro α hα
          simp [(Finset.mem_filter.mp hα).2]
        rw [hzero, add_zero]
        apply Finset.sum_congr rfl
        intro α hα
        simp [(Finset.mem_filter.mp hα).2]
      by_cases hS : S.Nonempty
      · set E : ℕ := S.sup e
        obtain ⟨α₀, hα₀S, hα₀E⟩ := Finset.exists_mem_eq_sup S hS e
        have hα₀_root : α₀ ∈ p.roots :=
          Multiset.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hα₀S).1).1
        have hE_pos : 1 ≤ E := by
          have h1 : 0 < e α₀ := (Polynomial.rootMultiplicity_pos hp0).mpr ((mem_roots hp0).mp hα₀_root)
          have h2 : E = e α₀ := hα₀E
          omega
        have hE_le_K : (E : ℝ) ≤ K t := by
          rw [hKt_eq]
          have h2 : E = e α₀ := hα₀E
          rw [h2]
          exact Finset.single_le_sum (fun α _ => Nat.cast_nonneg (e α)) hα₀S
        set rad : ℝ := 2 * ε * (E : ℝ) / (n : ℝ)
        set R : ℝ := (E : ℝ) / (4 * (n : ℝ))
        have hrad_pos : 0 < rad := by positivity
        have hrad_le_R : rad ≤ R := by
          have h1 : rad = (1 / 32) * ((E : ℝ) / (n : ℝ)) := by dsimp only [rad, ε]; ring
          have h2 : R = (1 / 4) * ((E : ℝ) / (n : ℝ)) := by dsimp only [R]; ring
          have h3 : (0 : ℝ) ≤ (E : ℝ) / (n : ℝ) := by positivity
          linarith
        have hR_div : R / rad = 8 := by
          dsimp only [rad, R, ε]
          have hE0 : (E : ℝ) ≠ 0 := by positivity
          field_simp
          ring
        set M : ℝ := ((n : ℝ) + 1) * Real.exp ((E : ℝ) / 4)
        have hM_ge1 : 1 ≤ M := by
          have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
          have h2 : (1 : ℝ) ≤ Real.exp ((E : ℝ) / 4) := Real.one_le_exp (by positivity)
          nlinarith
        have hbound : ∀ w ∈ Metric.sphere z |R|, ‖p.eval w‖ ≤ M := by
          intro w hw
          rw [Metric.mem_sphere, dist_eq_norm, abs_of_pos (lt_of_lt_of_le hrad_pos hrad_le_R)] at hw
          have hw_norm : ‖w‖ ≤ 1 + R := by
            calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
              _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
              _ = R + 1 := by rw [hw, hz_norm]
              _ = 1 + R := by ring
          have h1R_ge1 : 1 ≤ 1 + R := by linarith [lt_of_lt_of_le hrad_pos hrad_le_R]
          have hpow : (1 + R) ^ n ≤ Real.exp ((E : ℝ) / 4) := by
            calc (1 + R) ^ n ≤ (Real.exp R) ^ n := by
                  gcongr
                  linarith [Real.add_one_le_exp R]
              _ = Real.exp ((n : ℝ) * R) := by rw [← Real.exp_nat_mul]
              _ = Real.exp ((E : ℝ) / 4) := by
                  congr 1; dsimp only [R]; field_simp
          calc ‖p.eval w‖
              = ‖∑ i ∈ Finset.range (n + 1), p.coeff i * w ^ i‖ := by
                rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp_deg)]
            _ ≤ ∑ i ∈ Finset.range (n + 1), ‖p.coeff i * w ^ i‖ := norm_sum_le _ _
            _ ≤ ∑ _i ∈ Finset.range (n + 1), (1 + R) ^ n := by
                apply Finset.sum_le_sum
                intro i hi
                rw [norm_mul, norm_pow, toC_norm_coeff]
                have hc : ((P.coeff i).natAbs : ℝ) ≤ 1 := by exact_mod_cast hflat i
                have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                have hwi : ‖w‖ ^ i ≤ (1 + R) ^ n :=
                  (pow_le_pow_left₀ (norm_nonneg w) hw_norm i).trans (pow_le_pow_right₀ h1R_ge1 hi_le)
                nlinarith [pow_nonneg (norm_nonneg w) i]
            _ = ((n : ℝ) + 1) * (1 + R) ^ n := by simp
            _ ≤ ((n : ℝ) + 1) * Real.exp ((E : ℝ) / 4) :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
        have hjensen := local_jensen_monic_poly hp_mon ht_ne hrad_pos hrad_le_R hM_ge1 hbound S
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          (fun α hα => by
            have hα_near := (Finset.mem_filter.mp hα).1
            have ht_mem := (Finset.mem_filter.mp hα).2
            have he_le : e α ≤ E := Finset.le_sup (f := e) hα
            calc ‖z - α‖ ≤ 2 * r α := hclose_of_mem α hα_near t ht_mem
              _ = 2 * ε * (e α : ℝ) / (n : ℝ) := by dsimp only [r]; ring
              _ ≤ 2 * ε * (E : ℝ) / (n : ℝ) := by
                  have hleR : (e α : ℝ) ≤ (E : ℝ) := by exact_mod_cast he_le
                  exact div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hleR (by positivity : 0 ≤ 2 * ε)) hn_pos.le)
        rw [hR_div, ← hKt_eq] at hjensen
        have hlogM_eq : Real.log M = Real.log ((n : ℝ) + 1) + (E : ℝ) / 4 := by
          dsimp only [M]
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
        rw [hlogM_eq] at hjensen
        have hlog8 : 2 ≤ Real.log 8 := by
          rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 8)]
          have h1 := Real.exp_one_lt_d9
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos 1]
        have hK_nonneg : 0 ≤ K t := by
          rw [hKt_eq]; exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        rw [hKt_eq, hS, Finset.sum_empty]
        have hnorm_le : ‖p.eval z‖ ≤ (n : ℝ) + 1 := by
          calc ‖p.eval z‖
              = ‖∑ i ∈ Finset.range (n + 1), p.coeff i * z ^ i‖ := by
                rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp_deg)]
            _ ≤ ∑ i ∈ Finset.range (n + 1), ‖p.coeff i * z ^ i‖ := norm_sum_le _ _
            _ ≤ ∑ _i ∈ Finset.range (n + 1), (1 : ℝ) := by
                apply Finset.sum_le_sum
                intro i _
                rw [norm_mul, norm_pow, hz_norm, one_pow, mul_one, toC_norm_coeff]
                exact_mod_cast hflat i
            _ = (n : ℝ) + 1 := by simp
        have hlog_le := Real.log_le_log (norm_pos_iff.mpr ht_ne) hnorm_le
        linarith
    have hae_ne : ∀ᵐ (t : ℝ) ∂MeasureTheory.volume.restrict (Set.Icc 0 (2 * Real.pi)),
        p.eval (circleMap 0 1 t) ≠ 0 := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      refine Set.Finite.measure_zero ?_ _
      have hfin_Ico : ({t : ℝ | t ∈ Set.Ico 0 (2 * Real.pi) ∧ p.eval (circleMap 0 1 t) = 0}).Finite := by
        refine Set.Finite.of_finite_image (f := circleMap 0 1) (p.roots.finite_toSet.subset ?_) ?_
        · rintro z ⟨t, ⟨_, ht⟩, rfl⟩
          exact (mem_roots hp0).mpr ht
        · intro x hx y hy hxy
          exact injOn_circleMap_of_abs_sub_le' one_ne_zero (by linarith [Real.pi_pos]) hx.1 hy.1 hxy
      refine (hfin_Ico.union (Set.finite_singleton (2 * Real.pi))).subset ?_
      intro t ht
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Classical.not_imp, not_not] at ht
      rcases eq_or_lt_of_le ht.1.2 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨⟨ht.1.1, hlt⟩, ht.2⟩
    have hint_rhs : IntervalIntegrable
        (fun t => Real.log ((n : ℝ) + 1) - Real.log ‖p.eval (circleMap 0 1 t)‖)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      intervalIntegrable_const.sub p.intervalIntegrable_mahlerMeasure
    have hint_mono : (∫ t in (0 : ℝ)..(2 * Real.pi), K t) ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi), (Real.log ((n : ℝ) + 1) - Real.log ‖p.eval (circleMap 0 1 t)‖) := by
      apply intervalIntegral.integral_mono_ae_restrict (by positivity) hK_int hint_rhs
      filter_upwards [hae_ne] with t ht
      exact hK_pt t ht
    have hrhs_eval :
        (∫ t in (0 : ℝ)..(2 * Real.pi), (Real.log ((n : ℝ) + 1) - Real.log ‖p.eval (circleMap 0 1 t)‖)) =
        2 * Real.pi * Real.log ((n : ℝ) + 1) - 2 * Real.pi * p.logMahlerMeasure := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const p.intervalIntegrable_mahlerMeasure,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      congr 1
      have hlm : p.logMahlerMeasure =
          (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖p.eval (circleMap 0 1 t)‖ := by
        simp [Polynomial.logMahlerMeasure_def, Real.circleAverage_def]
      rw [hlm]
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp
    have hbound_int : (ε / (n : ℝ)) * ∑ α ∈ U_near, (e α : ℝ) ^ 2 ≤
        2 * Real.pi * Real.log ((n : ℝ) + 1) := by
      rw [← hK_integral]
      calc (∫ t in (0 : ℝ)..(2 * Real.pi), K t)
          ≤ 2 * Real.pi * Real.log ((n : ℝ) + 1) - 2 * Real.pi * p.logMahlerMeasure := by
            rw [← hrhs_eval]; exact hint_mono
        _ ≤ 2 * Real.pi * Real.log ((n : ℝ) + 1) := by nlinarith [Real.pi_pos, hlogM_nonneg]
    have hmul := mul_le_mul_of_nonneg_left hbound_int (by positivity : 0 ≤ (n : ℝ) / ε)
    have hlhs : ((n : ℝ) / ε) * ((ε / (n : ℝ)) * ∑ α ∈ U_near, (e α : ℝ) ^ 2) =
        ∑ α ∈ U_near, (e α : ℝ) ^ 2 := by
      field_simp
    have hrhs_eq : ((n : ℝ) / ε) * (2 * Real.pi * Real.log ((n : ℝ) + 1)) =
        128 * Real.pi * (n : ℝ) * Real.log ((n : ℝ) + 1) := by
      dsimp only [ε]; ring
    linarith
  have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
  have hprod_nonneg : 0 ≤ (n : ℝ) * Real.log ((n : ℝ) + 1) := mul_nonneg hn_pos.le hlog_n1_nonneg
  nlinarith

/-! ### Section 4: Algebraic integrality of the root-difference product -/

lemma map_prod_diff_ne {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Injective φ) (s : Multiset R) :
    φ (((s.product s).filter (fun p => p.1 ≠ p.2)).map (fun p => p.1 - p.2)).prod =
    ((((s.map φ).product (s.map φ)).filter (fun p => p.1 ≠ p.2)).map (fun p => p.1 - p.2)).prod := by
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  rw [multiset_product_map φ s, Multiset.filter_map, Multiset.map_map]
  have hfilt : ((s.product s).filter ((fun p : S × S => p.1 ≠ p.2) ∘ Prod.map φ φ)) =
      (s.product s).filter (fun p : R × R => p.1 ≠ p.2) := by
    apply Multiset.filter_congr
    intro p _
    simp [hφ.ne_iff]
  rw [hfilt]
  apply Multiset.map_congr rfl
  intro p _
  simp [map_sub]

lemma one_le_prod_norm_root_diff {Q : ℤ[X]} (hmon : Q.Monic) :
    1 ≤ ((((toC Q).roots.product (toC Q).roots).filter (fun p => p.1 ≠ p.2)).map
          (fun p => ‖p.1 - p.2‖)).prod := by
  set Q_Q : ℚ[X] := Q.map (Int.castRingHom ℚ)
  have hQ_Q_C : Q_Q.map (algebraMap ℚ ℂ) = toC Q := by
    dsimp only [Q_Q, toC]
    rw [Polynomial.map_map]
    congr 1
  have hsplitsC : (Q_Q.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Q_Q.rootSet ℂ)
  have hsf : Polynomial.IsSplittingField ℚ K Q_Q :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplitsC
  have hfd : FiniteDimensional ℚ K := Polynomial.IsSplittingField.finiteDimensional K Q_Q
  have hnorm : Normal ℚ K := Normal.of_isSplittingField Q_Q
  have hgal : IsGalois ℚ K := {}
  set Q_K : K[X] := Q_Q.map (algebraMap ℚ K)
  have hQ_K_splits : Q_K.Splits := Polynomial.IsSplittingField.splits K Q_Q
  have hQ_K_monic : Q_K.Monic := (hmon.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)
  have hQ_K_card : Q_K.roots.card = Q_K.natDegree :=
    Polynomial.splits_iff_card_roots.mp hQ_K_splits
  have hQ_K_int : Q_K = Q.map (Int.castRingHom K) := by
    dsimp only [Q_K, Q_Q]
    rw [Polynomial.map_map]
    congr 1
  have hQ_K_C : Q_K.map (algebraMap K ℂ) = toC Q := by
    rw [hQ_K_int, Polynomial.map_map]
    congr 1
  have hroots_C : Q_K.roots.map (algebraMap K ℂ) = (toC Q).roots := by
    rw [← hQ_K_C]
    exact Polynomial.roots_map_of_injective_of_card_eq_natDegree
      (algebraMap K ℂ).injective hQ_K_card
  set Δ : K := (((Q_K.roots.product Q_K.roots).filter (fun p => p.1 ≠ p.2)).map
    (fun p => p.1 - p.2)).prod
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    have h0mem : (0 : K) ∈ ((Q_K.roots.product Q_K.roots).filter (fun p => p.1 ≠ p.2)).map
        (fun p => p.1 - p.2) := Multiset.prod_eq_zero_iff.mp h0
    obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp h0mem
    exact sub_ne_zero.mpr (Multiset.mem_filter.mp hp).2 hp0
  have hΔ_fixed : ∀ σ : K ≃ₐ[ℚ] K, σ Δ = Δ := by
    intro σ
    have hmapσ : Q_K.map σ.toRingHom = Q_K := by
      dsimp only [Q_K]
      rw [Polynomial.map_map]
      congr 1
      exact σ.toAlgHom.comp_algebraMap
    have hrootsσ : Q_K.roots.map σ.toRingHom = Q_K.roots := by
      rw [Polynomial.roots_map_of_injective_of_card_eq_natDegree σ.injective hQ_K_card, hmapσ]
    have h1 := map_prod_diff_ne σ.toRingHom σ.injective Q_K.roots
    rw [hrootsσ] at h1
    simpa [Δ] using h1
  have hΔ_bot : Δ ∈ (⊥ : IntermediateField ℚ K) :=
    (IsGalois.mem_bot_iff_fixed Δ).mpr hΔ_fixed
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hΔ_bot
  have hΔ_int : IsIntegral ℤ Δ := by
    apply IsIntegral.multiset_prod
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
    have hp_prod := Multiset.mem_product.mp (Multiset.mem_filter.mp hp).1
    have hint_root : ∀ r ∈ Q_K.roots, IsIntegral ℤ r := by
      intro r hr
      refine ⟨Q, hmon, ?_⟩
      have hev : Q_K.eval r = 0 := (mem_roots hQ_K_monic.ne_zero).mp hr
      rw [hQ_K_int, Polynomial.eval_map] at hev
      exact hev
    exact (hint_root p.1 hp_prod.1).sub (hint_root p.2 hp_prod.2)
  have hq_int : IsIntegral ℤ q := by
    rw [← isIntegral_algebraMap_iff (algebraMap ℚ K).injective]
    rwa [hq]
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  have hΔ_eq_m : algebraMap K ℂ Δ = (m : ℂ) := by
    rw [← hq, ← hm]
    change algebraMap K ℂ (algebraMap ℚ K (algebraMap ℤ ℚ m)) = (m : ℂ)
    rw [← IsScalarTower.algebraMap_apply ℤ ℚ K, ← IsScalarTower.algebraMap_apply ℤ K ℂ]
    simp
  have hm_ne0 : m ≠ 0 := by
    intro h0
    subst h0
    simp only [Int.cast_zero] at hΔ_eq_m
    exact hΔ_ne ((map_eq_zero_iff (algebraMap K ℂ) (algebraMap K ℂ).injective).mp hΔ_eq_m)
  have hnorm_ge1 : (1 : ℝ) ≤ ‖algebraMap K ℂ Δ‖ := by
    rw [hΔ_eq_m, norm_intCast_eq_natAbs]
    have hpos : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm_ne0
    exact_mod_cast hpos
  have hnorm_eq : ‖algebraMap K ℂ Δ‖ =
      ((((toC Q).roots.product (toC Q).roots).filter (fun p => p.1 ≠ p.2)).map
        (fun p => ‖p.1 - p.2‖)).prod := by
    have hmap := map_prod_diff_ne (algebraMap K ℂ) (algebraMap K ℂ).injective Q_K.roots
    rw [hroots_C] at hmap
    have hmap' : algebraMap K ℂ Δ =
        ((((toC Q).roots.product (toC Q).roots).filter (fun p => p.1 ≠ p.2)).map
          (fun p => p.1 - p.2)).prod := by simpa [Δ] using hmap
    rw [hmap', norm_multiset_prod', Multiset.map_map]
    rfl
  linarith

/-! ### Section 5: Reflected roots, smoothing, and energy bound -/

noncomputable def reflectRoot (α : ℂ) : ℂ :=
  if ‖α‖ ≤ 1 then α else (starRingEnd ℂ α)⁻¹

lemma norm_reflectRoot_le_one (α : ℂ) : ‖reflectRoot α‖ ≤ 1 := by
  dsimp only [reflectRoot]
  rcases le_or_gt ‖α‖ 1 with h | h
  · simp [h]
  · simp only [not_le.mpr h, ↓reduceIte, norm_inv, Complex.norm_conj]
    exact inv_le_one_of_one_le₀ h.le

lemma norm_unit_sub_eq_max_mul_reflect {z α : ℂ} (hz : ‖z‖ = 1) (hα : α ≠ 0) :
    ‖z - α‖ = max 1 ‖α‖ * ‖1 - reflectRoot α * starRingEnd ℂ z‖ := by
  have hz_conj : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj', hz]
    simp
  dsimp only [reflectRoot]
  rcases le_or_gt ‖α‖ 1 with h | h
  · simp only [h, ↓reduceIte, max_eq_left h, one_mul]
    calc ‖z - α‖ = ‖z * (1 - α * starRingEnd ℂ z)‖ := by
          congr 1; linear_combination α * hz_conj
      _ = ‖z‖ * ‖1 - α * starRingEnd ℂ z‖ := norm_mul _ _
      _ = ‖1 - α * starRingEnd ℂ z‖ := by rw [hz, one_mul]
  · simp only [not_le.mpr h, ↓reduceIte, max_eq_right h.le]
    have hαc : starRingEnd ℂ α ≠ 0 := by simp [hα]
    calc ‖z - α‖ = ‖starRingEnd ℂ (α - z)‖ := by rw [Complex.norm_conj, norm_sub_rev]
      _ = ‖starRingEnd ℂ α * (1 - (starRingEnd ℂ α)⁻¹ * starRingEnd ℂ z)‖ := by
          congr 1
          rw [map_sub, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hαc, one_mul]
      _ = ‖starRingEnd ℂ α‖ * ‖1 - (starRingEnd ℂ α)⁻¹ * starRingEnd ℂ z‖ := norm_mul _ _
      _ = ‖α‖ * ‖1 - (starRingEnd ℂ α)⁻¹ * starRingEnd ℂ z‖ := by rw [Complex.norm_conj]

lemma norm_sub_le_norm_one_sub_mul_conj {u v : ℂ}
    (h : 0 ≤ (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) :
    ‖u - v‖ ≤ ‖1 - u * starRingEnd ℂ v‖ := by
  have hsq : ‖1 - u * starRingEnd ℂ v‖ ^ 2 - ‖u - v‖ ^ 2 = (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  nlinarith [norm_nonneg (u - v), norm_nonneg (1 - u * starRingEnd ℂ v)]

lemma norm_sub_le_max_mul_reflect {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ‖α - β‖ ≤ max 1 ‖α‖ * max 1 ‖β‖ * ‖1 - reflectRoot α * starRingEnd ℂ (reflectRoot β)‖ := by
  dsimp only [reflectRoot]
  rcases le_or_gt ‖α‖ 1 with h1 | h1 <;> rcases le_or_gt ‖β‖ 1 with h2 | h2
  · simp only [h1, h2, ↓reduceIte, max_eq_left h1, max_eq_left h2, one_mul]
    apply norm_sub_le_norm_one_sub_mul_conj
    exact mul_nonneg (by nlinarith [norm_nonneg α]) (by nlinarith [norm_nonneg β])
  · simp only [h1, not_le.mpr h2, ↓reduceIte, max_eq_left h1, max_eq_right h2.le, one_mul,
      map_inv₀, Complex.conj_conj]
    have heq : ‖β‖ * ‖1 - α * β⁻¹‖ = ‖α - β‖ := by
      calc ‖β‖ * ‖1 - α * β⁻¹‖ = ‖β * (1 - α * β⁻¹)‖ := (norm_mul _ _).symm
        _ = ‖β - α‖ := by congr 1; field_simp
        _ = ‖α - β‖ := norm_sub_rev _ _
    linarith
  · simp only [not_le.mpr h1, h2, ↓reduceIte, max_eq_right h1.le, max_eq_left h2, mul_one]
    have hαc : starRingEnd ℂ α ≠ 0 := by simp [hα]
    have heq : ‖α‖ * ‖1 - (starRingEnd ℂ α)⁻¹ * starRingEnd ℂ β‖ = ‖α - β‖ := by
      calc ‖α‖ * ‖1 - (starRingEnd ℂ α)⁻¹ * starRingEnd ℂ β‖
          = ‖starRingEnd ℂ α‖ * ‖1 - (starRingEnd ℂ α)⁻¹ * starRingEnd ℂ β‖ := by rw [Complex.norm_conj]
        _ = ‖starRingEnd ℂ α * (1 - (starRingEnd ℂ α)⁻¹ * starRingEnd ℂ β)‖ := (norm_mul _ _).symm
        _ = ‖starRingEnd ℂ α - starRingEnd ℂ β‖ := by
            congr 1; rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hαc, one_mul]
        _ = ‖starRingEnd ℂ (α - β)‖ := by rw [map_sub]
        _ = ‖α - β‖ := Complex.norm_conj _
    linarith
  · simp only [not_le.mpr h1, not_le.mpr h2, ↓reduceIte, max_eq_right h1.le, max_eq_right h2.le,
      map_inv₀, Complex.conj_conj]
    have hαc : starRingEnd ℂ α ≠ 0 := by simp [hα]
    have heq : ‖α‖ * ‖β‖ * ‖1 - (starRingEnd ℂ α)⁻¹ * β⁻¹‖ = ‖1 - β * starRingEnd ℂ α‖ := by
      calc ‖α‖ * ‖β‖ * ‖1 - (starRingEnd ℂ α)⁻¹ * β⁻¹‖
          = ‖starRingEnd ℂ α * β‖ * ‖1 - (starRingEnd ℂ α)⁻¹ * β⁻¹‖ := by
            rw [norm_mul, Complex.norm_conj]
        _ = ‖(starRingEnd ℂ α * β) * (1 - (starRingEnd ℂ α)⁻¹ * β⁻¹)‖ := (norm_mul _ _).symm
        _ = ‖β * starRingEnd ℂ α - 1‖ := by
            congr 1; field_simp [hαc, hβ]
        _ = ‖1 - β * starRingEnd ℂ α‖ := norm_sub_rev _ _
    rw [heq, norm_sub_rev α β]
    apply norm_sub_le_norm_one_sub_mul_conj
    have ha : 1 - ‖β‖ ^ 2 < 0 := by nlinarith
    have hb : 1 - ‖α‖ ^ 2 < 0 := by nlinarith
    nlinarith

lemma smoothing_ineq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ρ * ‖1 - w‖ ≤ ‖1 - (ρ : ℂ) * w‖ ∧ 1 - ρ ≤ ‖1 - (ρ : ℂ) * w‖ := by
  constructor
  · have hsq : ‖1 - (ρ : ℂ) * w‖ ^ 2 - (ρ * ‖1 - w‖) ^ 2 =
        (1 - ρ) * (1 + ρ - 2 * ρ * w.re) := by
      simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hre : w.re ≤ 1 := (Complex.re_le_norm w).trans hw
    have hpos : 0 ≤ (1 - ρ) * (1 + ρ - 2 * ρ * w.re) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith [norm_nonneg (1 - (ρ : ℂ) * w), norm_nonneg (1 - w)]
  · calc 1 - ρ = ‖(1 : ℂ)‖ - ρ * 1 := by simp
      _ ≤ ‖(1 : ℂ)‖ - ‖(ρ : ℂ) * w‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
          nlinarith
      _ ≤ ‖(1 : ℂ) - (ρ : ℂ) * w‖ := norm_sub_norm_le _ _

lemma hasSum_neg_log_norm_one_sub {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ => (w ^ (k + 1)).re / ((k + 1 : ℕ) : ℝ)) (-Real.log ‖1 - w‖) := by
  have h := Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_neg_log' hw)
  convert h using 1
  · ext k
    simp only [Complex.reCLM_apply]
    have hk : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [hk, Complex.div_ofReal_re]
  · simp [Complex.reCLM_apply, Complex.log_re]

lemma energy_hasSum {d : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) :
    HasSum (fun k : ℕ => ρ ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * ‖∑ i : Fin d, a i ^ (k + 1)‖ ^ 2)
      (-∑ i : Fin d, ∑ j : Fin d, Real.log ‖1 - (ρ : ℂ) * a i * starRingEnd ℂ (a j)‖) := by
  have hterm : ∀ i j : Fin d,
      HasSum (fun k : ℕ => (((ρ : ℂ) * a i * starRingEnd ℂ (a j)) ^ (k + 1)).re / ((k + 1 : ℕ) : ℝ))
        (-Real.log ‖1 - (ρ : ℂ) * a i * starRingEnd ℂ (a j)‖) := by
    intro i j
    have hw : ‖(ρ : ℂ) * a i * starRingEnd ℂ (a j)‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0,
        Complex.norm_conj]
      have h1 : ‖a i‖ * ‖a j‖ ≤ 1 := by nlinarith [ha i, ha j, norm_nonneg (a i), norm_nonneg (a j)]
      nlinarith [norm_nonneg (a i), norm_nonneg (a j)]
    exact hasSum_neg_log_norm_one_sub hw
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin d))) fun i _ =>
    hasSum_sum (s := (Finset.univ : Finset (Fin d))) fun j _ => hterm i j
  convert hsum using 1
  · ext k
    have hrew : ∀ i j : Fin d,
        (((ρ : ℂ) * a i * starRingEnd ℂ (a j)) ^ (k + 1)).re / ((k + 1 : ℕ) : ℝ) =
        ρ ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * (a i ^ (k + 1) * starRingEnd ℂ (a j ^ (k + 1))).re := by
      intro i j
      rw [mul_pow, mul_pow, ← map_pow, mul_assoc, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      ring
    simp_rw [hrew, ← Finset.mul_sum]
    congr 1
    have hre : (∑ i : Fin d, ∑ j : Fin d, (a i ^ (k + 1) * starRingEnd ℂ (a j ^ (k + 1))).re) =
        ((∑ i : Fin d, a i ^ (k + 1)) * starRingEnd ℂ (∑ j : Fin d, a j ^ (k + 1))).re := by
      simp_rw [← Complex.re_sum, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [hre, Complex.mul_conj']
    norm_cast
  · simp [Finset.sum_neg_distrib]

/-! ### Section 6: Unit-circle pointwise bound, Parseval coefficient bound, and main upper bound -/

lemma norm_coeff_le_of_unit_circle_bound (p : ℂ[X]) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ B) (j : ℕ) :
    ‖p.coeff j‖ ≤ B := by
  by_cases hj : j ∈ p.support
  · have hsq : ‖p.coeff j‖ ^ 2 ≤ B ^ 2 := by
      calc ‖p.coeff j‖ ^ 2
          ≤ ∑ i ∈ p.support, ‖p.coeff i‖ ^ 2 :=
            Finset.single_le_sum (fun i _ => sq_nonneg ‖p.coeff i‖) hj
        _ = Real.circleAverage (fun z => ‖p.eval z‖ ^ 2) 0 1 :=
            p.sum_sq_norm_coeff_eq_circleAverage
        _ ≤ B ^ 2 := by
            apply Real.circleAverage_mono_on_of_le_circle
            · exact ((p.continuous.norm.pow 2).comp (continuous_circleMap 0 1)).intervalIntegrable 0 (2 * Real.pi)
            · intro z hz
              rw [Metric.mem_sphere, dist_zero_right, abs_one] at hz
              have h1 := hbound z hz
              nlinarith [norm_nonneg (p.eval z)]
    nlinarith [norm_nonneg (p.coeff j)]
  · rw [mem_support_iff, not_not] at hj
    simp [hj, hB]

lemma exists_fin_enumeration {α : Type*} (s : Multiset α) :
    ∃ f : Fin s.card → α, (Finset.univ : Finset (Fin s.card)).val.map f = s := by
  induction s using Quotient.inductionOn with
  | h l =>
    refine ⟨fun i => l.get i, ?_⟩
    change Multiset.map (fun i : Fin l.length => l.get i) (Multiset.ofList (List.finRange l.length)) =
      Multiset.ofList l
    rw [Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get]

lemma card_coincident_roots_le {n d : ℕ} (hn : 1 ≤ n) {P Q : ℤ[X]}
    (hP_mon : P.Monic) (hflat : IsFlat P) (hdeg : P.natDegree ≤ n) (hdvd : Q ∣ P)
    (hP0 : (P.coeff 0).natAbs = 1) (α : Fin d → ℂ)
    (hval : (Finset.univ : Finset (Fin d)).val.map α = (toC Q).roots) :
    (((Finset.univ : Finset (Fin d × Fin d)).filter (fun ij => α ij.1 = α ij.2)).card : ℝ) ≤
    600 * (n : ℝ) * Real.log ((n : ℝ) + 1) := by
  set p := toC P
  set q := toC Q
  have hp0 : p ≠ 0 := (toC_monic hP_mon).ne_zero
  have hdvdC : q ∣ p := Polynomial.map_dvd (Int.castRingHom ℂ) hdvd
  have hα_mem : ∀ i : Fin d, α i ∈ q.roots := fun i =>
    hval ▸ Multiset.mem_map_of_mem α (Finset.mem_univ i)
  set A_eq := (Finset.univ : Finset (Fin d × Fin d)).filter (fun ij => α ij.1 = α ij.2)
  have hcnt : ∀ β : ℂ, ((Finset.univ : Finset (Fin d)).filter (fun i => α i = β)).card =
      q.rootMultiplicity β := by
    intro β
    rw [← Polynomial.count_roots q, ← hval, Multiset.count_eq_card_filter_eq,
      Multiset.filter_map, Multiset.card_map, Finset.card_def]
    congr 1
    rw [Finset.filter_val]
    apply Multiset.filter_congr
    intro i _
    exact eq_comm
  have hA_eq_biUnion : A_eq = q.roots.toFinset.biUnion (fun β =>
      ((Finset.univ : Finset (Fin d)).filter (fun i => α i = β)) ×ˢ
      ((Finset.univ : Finset (Fin d)).filter (fun j => α j = β))) := by
    ext ⟨i, j⟩
    simp only [A_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Multiset.mem_toFinset, Finset.mem_product]
    constructor
    · intro hij
      exact ⟨α i, hα_mem i, rfl, hij.symm⟩
    · rintro ⟨β, _, hi, hj⟩
      rw [hi, hj]
  have hdisj : (q.roots.toFinset : Set ℂ).PairwiseDisjoint (fun β =>
      ((Finset.univ : Finset (Fin d)).filter (fun i => α i = β)) ×ˢ
      ((Finset.univ : Finset (Fin d)).filter (fun j => α j = β))) := by
    intro β₁ _ β₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and]
    intro ⟨i, j⟩ h1 h2
    exact hne (h1.1.symm.trans h2.1)
  have hcard_eq : (A_eq.card : ℝ) = ∑ β ∈ q.roots.toFinset, (q.rootMultiplicity β : ℝ) ^ 2 := by
    rw [hA_eq_biUnion, Finset.card_biUnion hdisj]
    push_cast
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.card_product, hcnt β]
    push_cast
    ring
  have hroots_le : q.roots ≤ p.roots := Polynomial.roots.le_of_dvd hp0 hdvdC
  have hsub_toFinset : q.roots.toFinset ⊆ p.roots.toFinset :=
    Multiset.toFinset_subset.mpr (Multiset.subset_of_le hroots_le)
  rw [hcard_eq]
  calc ∑ β ∈ q.roots.toFinset, (q.rootMultiplicity β : ℝ) ^ 2
      ≤ ∑ β ∈ q.roots.toFinset, (p.rootMultiplicity β : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro β _
        have hle : q.rootMultiplicity β ≤ p.rootMultiplicity β := by
          rw [← Polynomial.count_roots q, ← Polynomial.count_roots p]
          exact Multiset.count_le_of_le β hroots_le
        have hleR : (q.rootMultiplicity β : ℝ) ≤ (p.rootMultiplicity β : ℝ) := by exact_mod_cast hle
        nlinarith [Nat.cast_nonneg (α := ℝ) (q.rootMultiplicity β)]
    _ ≤ ∑ β ∈ p.roots.toFinset, (p.rootMultiplicity β : ℝ) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub_toFinset
        intro β _ _
        positivity
    _ ≤ 600 * (n : ℝ) * Real.log ((n : ℝ) + 1) :=
        sum_sq_rootMultiplicity_le hn hP_mon hflat hdeg hP0

lemma prod_distinct_root_diff_ge_one {d : ℕ} {Q : ℤ[X]} (hQ_mon : Q.Monic) (α : Fin d → ℂ)
    (hval : (Finset.univ : Finset (Fin d)).val.map α = (toC Q).roots) :
    (1 : ℝ) ≤ ∏ ij ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun ij => α ij.1 ≠ α ij.2),
      ‖α ij.1 - α ij.2‖ := by
  have h1 := one_le_prod_norm_root_diff hQ_mon
  have hprod_val : (Finset.univ : Finset (Fin d × Fin d)).val =
      (Finset.univ : Finset (Fin d)).val.product (Finset.univ : Finset (Fin d)).val := rfl
  have hprod_map : (toC Q).roots.product (toC Q).roots =
      ((Finset.univ : Finset (Fin d × Fin d)).val).map (Prod.map α α) := by
    rw [← hval, hprod_val, multiset_product_map]
  have heq : ∏ ij ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun ij => α ij.1 ≠ α ij.2),
      ‖α ij.1 - α ij.2‖ =
      ((((toC Q).roots.product (toC Q).roots).filter (fun r => r.1 ≠ r.2)).map
        (fun r => ‖r.1 - r.2‖)).prod := by
    rw [hprod_map, Multiset.filter_map, Multiset.map_map]
    rfl
  rw [heq]
  exact h1

lemma energy_upper_bound_of_monic_factor {n d : ℕ} (hn : 4 ≤ n) {P Q : ℤ[X]}
    (hP_mon : P.Monic) (hQ_mon : Q.Monic) (hflat : IsFlat P)
    (hdeg : P.natDegree ≤ n) (hdvd : Q ∣ P)
    (hP0 : (P.coeff 0).natAbs = 1) (hQ0 : (Q.coeff 0).natAbs = 1)
    (hd : d = (toC Q).natDegree) (α : Fin d → ℂ)
    (hval : (Finset.univ : Finset (Fin d)).val.map α = (toC Q).roots) :
    -∑ i : Fin d, ∑ j : Fin d,
      Real.log ‖1 - ((1 - 1 / (n : ℝ) : ℝ) : ℂ) * reflectRoot (α i) * starRingEnd ℂ (reflectRoot (α j))‖ ≤
    1204 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    linarith [Real.exp_one_lt_d9]
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlogn_ge1
  have hlogn1_le : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
    have hle : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  set p := toC P
  set q := toC Q
  have hp_mon : p.Monic := toC_monic hP_mon
  have hq_mon : q.Monic := toC_monic hQ_mon
  have hdvdC : q ∣ p := Polynomial.map_dvd (Int.castRingHom ℂ) hdvd
  have hd_le : d ≤ n := by
    have h1 : q.natDegree ≤ p.natDegree := Polynomial.natDegree_le_of_dvd hdvdC hp_mon.ne_zero
    have h2 : p.natDegree ≤ n := by rw [toC_natDegree]; exact hdeg
    omega
  have hα_ne0 : ∀ i : Fin d, α i ≠ 0 := fun i =>
    root_ne_zero_of_coeff_zero_natAbs_one hQ0 (hval ▸ Multiset.mem_map_of_mem α (Finset.mem_univ i))
  set M_i : Fin d → ℝ := fun i => max 1 ‖α i‖
  set a : Fin d → ℂ := fun i => reflectRoot (α i)
  set ρ : ℝ := 1 - 1 / (n : ℝ)
  have ha_le1 : ∀ i : Fin d, ‖a i‖ ≤ 1 := fun i => norm_reflectRoot_le_one (α i)
  have hMi_ge1 : ∀ i : Fin d, 1 ≤ M_i i := fun i => le_max_left 1 ‖α i‖
  have hMi_prod : ∏ i : Fin d, M_i i = q.mahlerMeasure := by
    rw [q.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hq_mon.leadingCoeff, norm_one, one_mul,
      ← hval, Multiset.map_map]
    rfl
  have hlogM_sum : ∑ i : Fin d, Real.log (M_i i) = Real.log q.mahlerMeasure := by
    rw [← hMi_prod, Real.log_prod (fun i _ => (lt_of_lt_of_le zero_lt_one (hMi_ge1 i)).ne')]
  have hlogM_le : Real.log q.mahlerMeasure ≤ Real.log ((n : ℝ) + 1) / 2 := by
    have hq_ge1 : 1 ≤ q.mahlerMeasure := Polynomial.one_le_mahlerMeasure_of_ne_zero hQ_mon.ne_zero
    have hq_le : q.mahlerMeasure ≤ Real.sqrt ((n : ℝ) + 1) :=
      (mahlerMeasure_dvd_le hP_mon.ne_zero hdvd).trans (mahlerMeasure_flat_le hflat hdeg)
    calc Real.log q.mahlerMeasure
        ≤ Real.log (Real.sqrt ((n : ℝ) + 1)) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one hq_ge1) hq_le
      _ = Real.log ((n : ℝ) + 1) / 2 := Real.log_sqrt (by positivity)
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    have : 1 / (n : ℝ) ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hn4
    linarith
  have hρ_lt1 : ρ < 1 := by
    dsimp only [ρ]
    have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith
  have h1_sub_ρ : 1 - ρ = 1 / (n : ℝ) := by dsimp only [ρ]; ring
  have hneg_log_ρ : -Real.log ρ ≤ 2 / (n : ℝ) := by
    have hρ_inv : ρ⁻¹ = (n : ℝ) / ((n : ℝ) - 1) := by
      dsimp only [ρ]
      have hn_sub : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    have hlog_le : Real.log ρ⁻¹ ≤ ρ⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hρ_pos)
    rw [Real.log_inv] at hlog_le
    have hfrac : ρ⁻¹ - 1 ≤ 2 / (n : ℝ) := by
      rw [hρ_inv]
      have hn_sub : 0 < (n : ℝ) - 1 := by linarith
      rw [div_sub_one hn_sub.ne', sub_sub_cancel, div_le_div_iff₀ hn_sub hn_pos]
      linarith
    linarith
  set A_eq := (Finset.univ : Finset (Fin d × Fin d)).filter (fun ij => α ij.1 = α ij.2)
  set A_ne := (Finset.univ : Finset (Fin d × Fin d)).filter (fun ij => α ij.1 ≠ α ij.2)
  have hA_eq_le : (A_eq.card : ℝ) ≤ 600 * (n : ℝ) * Real.log ((n : ℝ) + 1) :=
    card_coincident_roots_le hn1 hP_mon hflat hdeg hdvd hP0 α hval
  have hprod_ne_ge1 : (1 : ℝ) ≤ ∏ ij ∈ A_ne, ‖α ij.1 - α ij.2‖ :=
    prod_distinct_root_diff_ge_one hQ_mon α hval
  set E' : ℝ := -∑ i : Fin d, ∑ j : Fin d, Real.log ‖1 - (ρ : ℂ) * a i * starRingEnd ℂ (a j)‖
  change E' ≤ 1204 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2
  have hpair_split :
      E' = (∑ ij ∈ A_ne, -Real.log ‖1 - (ρ : ℂ) * a ij.1 * starRingEnd ℂ (a ij.2)‖) +
           (∑ ij ∈ A_eq, -Real.log ‖1 - (ρ : ℂ) * a ij.1 * starRingEnd ℂ (a ij.2)‖) := by
    have h1 : E' = ∑ ij : Fin d × Fin d, -Real.log ‖1 - (ρ : ℂ) * a ij.1 * starRingEnd ℂ (a ij.2)‖ := by
      dsimp only [E']
      rw [← Finset.sum_neg_distrib]
      simp_rw [← Finset.sum_neg_distrib]
      exact (Fintype.sum_prod_type
        (fun ij : Fin d × Fin d => -Real.log ‖1 - (ρ : ℂ) * a ij.1 * starRingEnd ℂ (a ij.2)‖)).symm
    rw [h1]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ij : Fin d × Fin d => α ij.1 ≠ α ij.2) _).symm.trans (by
        congr 2; ext ij; simp [A_eq])
  have hne_bound : ∀ ij ∈ A_ne,
      -Real.log ‖1 - (ρ : ℂ) * a ij.1 * starRingEnd ℂ (a ij.2)‖ ≤
      Real.log (M_i ij.1) + Real.log (M_i ij.2) - Real.log ρ - Real.log ‖α ij.1 - α ij.2‖ := by
    intro ij hij
    have hdiff_ne : α ij.1 - α ij.2 ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hij).2
    have hdiff_pos : 0 < ‖α ij.1 - α ij.2‖ := norm_pos_iff.mpr hdiff_ne
    have hw_le1 : ‖a ij.1 * starRingEnd ℂ (a ij.2)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [ha_le1 ij.1, ha_le1 ij.2, norm_nonneg (a ij.1), norm_nonneg (a ij.2)]
    have hsm := smoothing_ineq hρ_pos.le hρ_lt1.le hw_le1
    have hsm1 : ρ * ‖1 - a ij.1 * starRingEnd ℂ (a ij.2)‖ ≤
        ‖1 - (ρ : ℂ) * a ij.1 * starRingEnd ℂ (a ij.2)‖ := by
      simpa [mul_assoc] using hsm.1
    have hsm2 : 0 < ‖1 - (ρ : ℂ) * a ij.1 * starRingEnd ℂ (a ij.2)‖ := by
      have : 1 - ρ ≤ ‖1 - (ρ : ℂ) * a ij.1 * starRingEnd ℂ (a ij.2)‖ := by
        simpa [mul_assoc] using hsm.2
      linarith
    have hMi1_pos : 0 < M_i ij.1 := lt_of_lt_of_le zero_lt_one (hMi_ge1 ij.1)
    have hMi2_pos : 0 < M_i ij.2 := lt_of_lt_of_le zero_lt_one (hMi_ge1 ij.2)
    have hmain_mul : ρ * ‖α ij.1 - α ij.2‖ ≤
        M_i ij.1 * M_i ij.2 * ‖1 - (ρ : ℂ) * a ij.1 * starRingEnd ℂ (a ij.2)‖ := by
      have hbl := norm_sub_le_max_mul_reflect (hα_ne0 ij.1) (hα_ne0 ij.2)
      calc ρ * ‖α ij.1 - α ij.2‖
          ≤ ρ * (M_i ij.1 * M_i ij.2 * ‖1 - a ij.1 * starRingEnd ℂ (a ij.2)‖) :=
            mul_le_mul_of_nonneg_left hbl hρ_pos.le
        _ = M_i ij.1 * M_i ij.2 * (ρ * ‖1 - a ij.1 * starRingEnd ℂ (a ij.2)‖) := by ring
        _ ≤ M_i ij.1 * M_i ij.2 * ‖1 - (ρ : ℂ) * a ij.1 * starRingEnd ℂ (a ij.2)‖ :=
            mul_le_mul_of_nonneg_left hsm1 (by positivity)
    have hlog := Real.log_le_log (mul_pos hρ_pos hdiff_pos) hmain_mul
    rw [Real.log_mul hρ_pos.ne' hdiff_pos.ne',
      Real.log_mul (mul_pos hMi1_pos hMi2_pos).ne' hsm2.ne',
      Real.log_mul hMi1_pos.ne' hMi2_pos.ne'] at hlog
    linarith
  have heq_bound : ∀ ij ∈ A_eq,
      -Real.log ‖1 - (ρ : ℂ) * a ij.1 * starRingEnd ℂ (a ij.2)‖ ≤
      Real.log (M_i ij.1) + Real.log (M_i ij.2) - Real.log ρ + Real.log (n : ℝ) := by
    intro ij _
    have hw_le1 : ‖a ij.1 * starRingEnd ℂ (a ij.2)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [ha_le1 ij.1, ha_le1 ij.2, norm_nonneg (a ij.1), norm_nonneg (a ij.2)]
    have hsm2 : 1 / (n : ℝ) ≤ ‖1 - (ρ : ℂ) * a ij.1 * starRingEnd ℂ (a ij.2)‖ := by
      rw [← h1_sub_ρ]
      simpa [mul_assoc] using (smoothing_ineq hρ_pos.le hρ_lt1.le hw_le1).2
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 1 / (n : ℝ)) hsm2
    rw [one_div, Real.log_inv] at hlog
    have h1 : 0 ≤ Real.log (M_i ij.1) := Real.log_nonneg (hMi_ge1 ij.1)
    have h2 : 0 ≤ Real.log (M_i ij.2) := Real.log_nonneg (hMi_ge1 ij.2)
    have h3 : Real.log ρ ≤ 0 := Real.log_nonpos hρ_pos.le hρ_lt1.le
    linarith
  have hsum_all :
      (∑ ij ∈ A_ne, (Real.log (M_i ij.1) + Real.log (M_i ij.2) - Real.log ρ)) +
      (∑ ij ∈ A_eq, (Real.log (M_i ij.1) + Real.log (M_i ij.2) - Real.log ρ)) =
      2 * (d : ℝ) * Real.log q.mahlerMeasure + (d : ℝ) ^ 2 * (-Real.log ρ) := by
    have htot :
        (∑ ij ∈ A_ne, (Real.log (M_i ij.1) + Real.log (M_i ij.2) - Real.log ρ)) +
        (∑ ij ∈ A_eq, (Real.log (M_i ij.1) + Real.log (M_i ij.2) - Real.log ρ)) =
        ∑ ij : Fin d × Fin d, (Real.log (M_i ij.1) + Real.log (M_i ij.2) - Real.log ρ) := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d × Fin d))
        (fun ij => α ij.1 ≠ α ij.2) (fun ij => Real.log (M_i ij.1) + Real.log (M_i ij.2) - Real.log ρ)
      simpa [A_ne, A_eq] using this
    rw [htot, Fintype.sum_prod_type]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hlogM_sum, ← Finset.mul_sum]
    ring
  have hsum_diff_nonneg : 0 ≤ ∑ ij ∈ A_ne, Real.log ‖α ij.1 - α ij.2‖ := by
    have hne0 : ∀ ij ∈ A_ne, ‖α ij.1 - α ij.2‖ ≠ 0 := by
      intro ij hij
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hij).2)
    rw [← Real.log_prod hne0]
    exact Real.log_nonneg hprod_ne_ge1
  have hE'_mid :
      E' ≤ 2 * (d : ℝ) * Real.log q.mahlerMeasure + (d : ℝ) ^ 2 * (-Real.log ρ) +
        (A_eq.card : ℝ) * Real.log (n : ℝ) := by
    rw [hpair_split]
    have h1 := Finset.sum_le_sum hne_bound
    have h2 := Finset.sum_le_sum heq_bound
    rw [Finset.sum_sub_distrib] at h1
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  have hd_leR : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_le
  have hterm1 : 2 * (d : ℝ) * Real.log q.mahlerMeasure ≤ 2 * (n : ℝ) * Real.log (n : ℝ) := by
    have hq_ge1 : 1 ≤ q.mahlerMeasure := Polynomial.one_le_mahlerMeasure_of_ne_zero hQ_mon.ne_zero
    have hlogM_nn : 0 ≤ Real.log q.mahlerMeasure := Real.log_nonneg hq_ge1
    nlinarith
  have hterm2 : (d : ℝ) ^ 2 * (-Real.log ρ) ≤ 2 * (n : ℝ) := by
    have hlogρ_nn : 0 ≤ -Real.log ρ := neg_nonneg.mpr (Real.log_nonpos hρ_pos.le hρ_lt1.le)
    have hd2 : (d : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    calc (d : ℝ) ^ 2 * (-Real.log ρ) ≤ (n : ℝ) ^ 2 * (2 / (n : ℝ)) :=
          mul_le_mul hd2 hneg_log_ρ hlogρ_nn (by positivity)
      _ = 2 * (n : ℝ) := by field_simp
  have hterm3 : (A_eq.card : ℝ) * Real.log (n : ℝ) ≤ 1200 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    calc (A_eq.card : ℝ) * Real.log (n : ℝ)
        ≤ (600 * (n : ℝ) * Real.log ((n : ℝ) + 1)) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hA_eq_le hlogn_pos.le
      _ ≤ (600 * (n : ℝ) * (2 * Real.log (n : ℝ))) * Real.log (n : ℝ) := by
          gcongr
      _ = 1200 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
  have hlog_sq : 1 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hlog_le_sq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
  nlinarith

lemma unit_circle_bound_of_energy {n d : ℕ} (hn : 4 ≤ n) {q : ℂ[X]} (hq_mon : q.Monic)
    (α : Fin d → ℂ) (hval : (Finset.univ : Finset (Fin d)).val.map α = q.roots)
    (hα_ne0 : ∀ i : Fin d, α i ≠ 0) :
    let ρ : ℝ := 1 - 1 / (n : ℝ)
    let a : Fin d → ℂ := fun i => reflectRoot (α i)
    let E' : ℝ := -∑ i : Fin d, ∑ j : Fin d, Real.log ‖1 - (ρ : ℂ) * a i * starRingEnd ℂ (a j)‖
    ∀ z : ℂ, ‖z‖ = 1 →
      ‖q.eval z‖ ≤ Real.exp (Real.log q.mahlerMeasure - (d : ℝ) * Real.log ρ +
        Real.sqrt (E' * Real.log (n : ℝ))) := by
  intro ρ a E' z hz
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    have : 1 / (n : ℝ) ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hn4
    linarith
  have hρ_lt1 : ρ < 1 := by
    dsimp only [ρ]
    have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith
  have h1_sub_ρ : 1 - ρ = 1 / (n : ℝ) := by dsimp only [ρ]; ring
  set M_i : Fin d → ℝ := fun i => max 1 ‖α i‖
  have ha_le1 : ∀ i : Fin d, ‖a i‖ ≤ 1 := fun i => norm_reflectRoot_le_one (α i)
  have hMi_ge1 : ∀ i : Fin d, 1 ≤ M_i i := fun i => le_max_left 1 ‖α i‖
  have hMi_prod : ∏ i : Fin d, M_i i = q.mahlerMeasure := by
    rw [q.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hq_mon.leadingCoeff, norm_one, one_mul,
      ← hval, Multiset.map_map]
    rfl
  have hlogM_sum : ∑ i : Fin d, Real.log (M_i i) = Real.log q.mahlerMeasure := by
    rw [← hMi_prod, Real.log_prod (fun i _ => (lt_of_lt_of_le zero_lt_one (hMi_ge1 i)).ne')]
  have hE'_hasSum := energy_hasSum hρ_pos.le hρ_lt1 a ha_le1
  have hE'_nonneg : 0 ≤ E' := hE'_hasSum.nonneg (fun k => by positivity)
  have hρ_series : HasSum (fun k : ℕ => ρ ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (Real.log (n : ℝ)) := by
    have hw : ‖(ρ : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ_pos.le]
      exact hρ_lt1
    have h := hasSum_neg_log_norm_one_sub hw
    convert h using 1
    · ext k
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    · have hnorm : ‖(1 : ℂ) - (ρ : ℂ)‖ = 1 / (n : ℝ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          h1_sub_ρ, abs_of_pos (by positivity)]
      rw [hnorm, one_div, Real.log_inv, neg_neg]
  by_cases hqz : q.eval z = 0
  · rw [hqz, norm_zero]; exact (Real.exp_pos _).le
  have hsplit := (IsAlgClosed.splits q).eq_prod_roots
  rw [hq_mon.leadingCoeff, map_one, one_mul] at hsplit
  have hev_prod : q.eval z = ∏ i : Fin d, (z - α i) := by
    conv_lhs => rw [hsplit]
    rw [eval_multiset_prod, ← hval, Multiset.map_map, Multiset.map_map]
    simp [Finset.prod, Function.comp_def]
  have hnorm_prod : ‖q.eval z‖ = ∏ i : Fin d, (M_i i * ‖1 - a i * starRingEnd ℂ z‖) := by
    rw [hev_prod, norm_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact norm_unit_sub_eq_max_mul_reflect hz (hα_ne0 i)
  have hfac_pos : ∀ i : Fin d, 0 < ‖1 - a i * starRingEnd ℂ z‖ := by
    intro i
    have hne : z - α i ≠ 0 := by
      intro h0
      apply hqz
      rw [hev_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    have h1 := norm_unit_sub_eq_max_mul_reflect hz (hα_ne0 i)
    have hMi_pos : 0 < M_i i := lt_of_lt_of_le zero_lt_one (hMi_ge1 i)
    have hza_pos : 0 < ‖z - α i‖ := norm_pos_iff.mpr hne
    nlinarith
  have hlog_q : Real.log ‖q.eval z‖ ≤
      Real.log q.mahlerMeasure - (d : ℝ) * Real.log ρ +
      ∑ i : Fin d, Real.log ‖1 - (ρ : ℂ) * a i * starRingEnd ℂ z‖ := by
    have hprod_ne : ∀ i ∈ (Finset.univ : Finset (Fin d)), M_i i * ‖1 - a i * starRingEnd ℂ z‖ ≠ 0 := by
      intro i _
      exact (mul_pos (lt_of_lt_of_le zero_lt_one (hMi_ge1 i)) (hfac_pos i)).ne'
    rw [hnorm_prod, Real.log_prod hprod_ne]
    have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        Real.log (M_i i * ‖1 - a i * starRingEnd ℂ z‖) ≤
        Real.log (M_i i) - Real.log ρ + Real.log ‖1 - (ρ : ℂ) * a i * starRingEnd ℂ z‖ := by
      intro i _
      have hMi_pos : 0 < M_i i := lt_of_lt_of_le zero_lt_one (hMi_ge1 i)
      have hw_le1 : ‖a i * starRingEnd ℂ z‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_conj, hz, mul_one]
        exact ha_le1 i
      have hsm := smoothing_ineq hρ_pos.le hρ_lt1.le hw_le1
      have hsm1 : ρ * ‖1 - a i * starRingEnd ℂ z‖ ≤ ‖1 - (ρ : ℂ) * a i * starRingEnd ℂ z‖ := by
        simpa [mul_assoc] using hsm.1
      have hlog1 := Real.log_le_log (mul_pos hρ_pos (hfac_pos i)) hsm1
      rw [Real.log_mul hρ_pos.ne' (hfac_pos i).ne'] at hlog1
      rw [Real.log_mul hMi_pos.ne' (hfac_pos i).ne']
      linarith
    calc ∑ i : Fin d, Real.log (M_i i * ‖1 - a i * starRingEnd ℂ z‖)
        ≤ ∑ i : Fin d, (Real.log (M_i i) - Real.log ρ + Real.log ‖1 - (ρ : ℂ) * a i * starRingEnd ℂ z‖) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ i : Fin d, Real.log (M_i i)) - (d : ℝ) * Real.log ρ +
          ∑ i : Fin d, Real.log ‖1 - (ρ : ℂ) * a i * starRingEnd ℂ z‖ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = Real.log q.mahlerMeasure - (d : ℝ) * Real.log ρ +
          ∑ i : Fin d, Real.log ‖1 - (ρ : ℂ) * a i * starRingEnd ℂ z‖ := by rw [hlogM_sum]
  have hseries_z :
      HasSum (fun k : ℕ => -(ρ ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
          ((∑ i : Fin d, a i ^ (k + 1)) * starRingEnd ℂ z ^ (k + 1)).re))
        (∑ i : Fin d, Real.log ‖1 - (ρ : ℂ) * a i * starRingEnd ℂ z‖) := by
    have hterm : ∀ i : Fin d,
        HasSum (fun k : ℕ => -((((ρ : ℂ) * a i * starRingEnd ℂ z) ^ (k + 1)).re / ((k + 1 : ℕ) : ℝ)))
          (Real.log ‖1 - (ρ : ℂ) * a i * starRingEnd ℂ z‖) := by
      intro i
      have hw : ‖(ρ : ℂ) * a i * starRingEnd ℂ z‖ < 1 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ_pos.le,
          Complex.norm_conj, hz, mul_one]
        nlinarith [ha_le1 i, norm_nonneg (a i)]
      simpa using (hasSum_neg_log_norm_one_sub hw).neg
    have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin d))) fun i _ => hterm i
    convert hsum using 1
    ext k
    have hrew : ∀ i : Fin d,
        -((((ρ : ℂ) * a i * starRingEnd ℂ z) ^ (k + 1)).re / ((k + 1 : ℕ) : ℝ)) =
        -(ρ ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * (a i ^ (k + 1) * starRingEnd ℂ z ^ (k + 1)).re) := by
      intro i
      rw [mul_pow, mul_pow, mul_assoc, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      ring
    simp_rw [hrew, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul]
  have hsum_z_le : ∑ i : Fin d, Real.log ‖1 - (ρ : ℂ) * a i * starRingEnd ℂ z‖ ≤
      Real.sqrt (E' * Real.log (n : ℝ)) := by
    apply le_of_tendsto hseries_z.tendsto_sum_nat
    apply Filter.Eventually.of_forall
    intro K
    set c : ℕ → ℝ := fun k => ρ ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
    set S_k : ℕ → ℝ := fun k => ‖∑ i : Fin d, a i ^ (k + 1)‖
    have hpt : ∀ k ∈ Finset.range K,
        -(c k * ((∑ i : Fin d, a i ^ (k + 1)) * starRingEnd ℂ z ^ (k + 1)).re) ≤
        (Real.sqrt (c k) * S_k k) * Real.sqrt (c k) := by
      intro k _
      have hre : -(((∑ i : Fin d, a i ^ (k + 1)) * starRingEnd ℂ z ^ (k + 1)).re) ≤ S_k k := by
        calc -(((∑ i : Fin d, a i ^ (k + 1)) * starRingEnd ℂ z ^ (k + 1)).re)
            ≤ |((∑ i : Fin d, a i ^ (k + 1)) * starRingEnd ℂ z ^ (k + 1)).re| := neg_le_abs _
          _ ≤ ‖(∑ i : Fin d, a i ^ (k + 1)) * starRingEnd ℂ z ^ (k + 1)‖ := Complex.abs_re_le_norm _
          _ = S_k k * ‖starRingEnd ℂ z ^ (k + 1)‖ := norm_mul _ _
          _ = S_k k := by rw [norm_pow, Complex.norm_conj, hz, one_pow, mul_one]
      have hcoeff_nn : 0 ≤ c k := by dsimp only [c]; positivity
      have hsq : Real.sqrt (c k) * Real.sqrt (c k) = c k := Real.mul_self_sqrt hcoeff_nn
      calc -(c k * ((∑ i : Fin d, a i ^ (k + 1)) * starRingEnd ℂ z ^ (k + 1)).re)
          = c k * (-((∑ i : Fin d, a i ^ (k + 1)) * starRingEnd ℂ z ^ (k + 1)).re) := by ring
        _ ≤ c k * S_k k := mul_le_mul_of_nonneg_left hre hcoeff_nn
        _ = (Real.sqrt (c k) * S_k k) * Real.sqrt (c k) := by rw [mul_right_comm, hsq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
      (fun k => Real.sqrt (c k) * S_k k) (fun k => Real.sqrt (c k))
    have hfac1 : (∑ k ∈ Finset.range K, (Real.sqrt (c k) * S_k k) ^ 2) ≤ E' := by
      have heq : ∀ k ∈ Finset.range K, (Real.sqrt (c k) * S_k k) ^ 2 = c k * S_k k ^ 2 := by
        intro k _
        rw [mul_pow, Real.sq_sqrt (by dsimp only [c]; positivity)]
      rw [Finset.sum_congr rfl heq]
      exact sum_le_hasSum (Finset.range K) (fun k _ => by dsimp only [c, S_k]; positivity) hE'_hasSum
    have hfac2 : (∑ k ∈ Finset.range K, (Real.sqrt (c k)) ^ 2) ≤ Real.log (n : ℝ) := by
      have heq : ∀ k ∈ Finset.range K, (Real.sqrt (c k)) ^ 2 = c k := fun k _ =>
        Real.sq_sqrt (by dsimp only [c]; positivity)
      rw [Finset.sum_congr rfl heq]
      exact sum_le_hasSum (Finset.range K) (fun k _ => by positivity) hρ_series
    have hprod_le : (∑ k ∈ Finset.range K, (Real.sqrt (c k) * S_k k) * Real.sqrt (c k)) ^ 2 ≤
        E' * Real.log (n : ℝ) := by
      calc _ ≤ (∑ k ∈ Finset.range K, (Real.sqrt (c k) * S_k k) ^ 2) *
            (∑ k ∈ Finset.range K, (Real.sqrt (c k)) ^ 2) := hcs
        _ ≤ E' * Real.log (n : ℝ) :=
            mul_le_mul hfac1 hfac2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hE'_nonneg
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K, (Real.sqrt (c k) * S_k k) * Real.sqrt (c k) :=
      Finset.sum_nonneg fun _ _ => by dsimp only [c, S_k]; positivity
    calc ∑ k ∈ Finset.range K,
            -(c k * ((∑ i : Fin d, a i ^ (k + 1)) * starRingEnd ℂ z ^ (k + 1)).re)
        ≤ ∑ k ∈ Finset.range K, (Real.sqrt (c k) * S_k k) * Real.sqrt (c k) :=
          Finset.sum_le_sum hpt
      _ = Real.sqrt ((∑ k ∈ Finset.range K, (Real.sqrt (c k) * S_k k) * Real.sqrt (c k)) ^ 2) :=
          (Real.sqrt_sq hsum_nn).symm
      _ ≤ Real.sqrt (E' * Real.log (n : ℝ)) := Real.sqrt_le_sqrt hprod_le
  have hlog_final : Real.log ‖q.eval z‖ ≤
      Real.log q.mahlerMeasure - (d : ℝ) * Real.log ρ + Real.sqrt (E' * Real.log (n : ℝ)) := by
    linarith
  calc ‖q.eval z‖ = Real.exp (Real.log ‖q.eval z‖) := (Real.exp_log (norm_pos_iff.mpr hqz)).symm
    _ ≤ Real.exp (Real.log q.mahlerMeasure - (d : ℝ) * Real.log ρ +
        Real.sqrt (E' * Real.log (n : ℝ))) := Real.exp_le_exp.mpr hlog_final

lemma monic_factor_upper_bound {n : ℕ} (hn : 4 ≤ n) {P Q : ℤ[X]}
    (hP_mon : P.Monic) (hQ_mon : Q.Monic) (hflat : IsFlat P)
    (hdeg : P.natDegree ≤ n) (hdvd : Q ∣ P)
    (hP0 : (P.coeff 0).natAbs = 1) (hQ0 : (Q.coeff 0).natAbs = 1) :
    (height Q : ℝ) ≤ Real.exp (40 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    linarith [Real.exp_one_lt_d9]
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlogn_ge1
  have hlogn1_le : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
    have hle : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  set p := toC P
  set q := toC Q
  have hp_mon : p.Monic := toC_monic hP_mon
  have hq_mon : q.Monic := toC_monic hQ_mon
  have hdvdC : q ∣ p := Polynomial.map_dvd (Int.castRingHom ℂ) hdvd
  set d := q.natDegree
  have hd_le : d ≤ n := by
    have h1 : q.natDegree ≤ p.natDegree := Polynomial.natDegree_le_of_dvd hdvdC hp_mon.ne_zero
    have h2 : p.natDegree ≤ n := by rw [toC_natDegree]; exact hdeg
    omega
  by_cases hd0 : d = 0
  · have hq1 : Q = 1 := by
      have hQd0 : Q.natDegree = 0 := by rw [← toC_natDegree]; exact hd0
      exact Polynomial.eq_one_of_monic_natDegree_zero hQ_mon hQd0
    have hht1 : (height Q : ℝ) ≤ 1 := by
      rw [hq1]
      have : height (1 : ℤ[X]) ≤ 1 := by
        apply height_le_of_forall_coeff
        intro i
        by_cases hi : i = 0 <;> simp [hi, coeff_one]
      exact_mod_cast this
    exact hht1.trans (Real.one_le_exp (by positivity))
  have hcard_roots : q.roots.card = d :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits q)
  obtain ⟨α₀, hα₀⟩ := exists_fin_enumeration q.roots
  let α : Fin d → ℂ := fun i => α₀ (Fin.cast hcard_roots.symm i)
  have hval : (Finset.univ : Finset (Fin d)).val.map α = q.roots := by
    rw [← hα₀]
    change Multiset.map α (Multiset.ofList (List.finRange d)) =
      Multiset.map α₀ (Multiset.ofList (List.finRange q.roots.card))
    rw [Multiset.map_coe, Multiset.map_coe]
    congr 1
    apply List.ext_getElem (by simp [hcard_roots])
    intro i hi1 hi2
    simp [α]
  have hα_ne0 : ∀ i : Fin d, α i ≠ 0 := fun i =>
    root_ne_zero_of_coeff_zero_natAbs_one hQ0 (hval ▸ Multiset.mem_map_of_mem α (Finset.mem_univ i))
  set ρ : ℝ := 1 - 1 / (n : ℝ)
  set a : Fin d → ℂ := fun i => reflectRoot (α i)
  set E' : ℝ := -∑ i : Fin d, ∑ j : Fin d, Real.log ‖1 - (ρ : ℂ) * a i * starRingEnd ℂ (a j)‖
  have hE'_le : E' ≤ 1204 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
    energy_upper_bound_of_monic_factor hn hP_mon hQ_mon hflat hdeg hdvd hP0 hQ0 rfl α hval
  set B : ℝ := Real.exp (Real.log q.mahlerMeasure - (d : ℝ) * Real.log ρ + Real.sqrt (E' * Real.log (n : ℝ)))
  have hB_pos : 0 < B := Real.exp_pos _
  have hunit_bound : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ B :=
    unit_circle_bound_of_energy hn hq_mon α hval hα_ne0
  have hheight_le_B : (height Q : ℝ) ≤ B := by
    by_cases hsup : Q.support = ∅
    · simp [height, hsup, hB_pos.le]
    have hne : Q.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsup
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Q.support hne (fun i => (Q.coeff i).natAbs)
    have hQht : height Q = (Q.coeff j).natAbs := hj
    rw [hQht, ← toC_norm_coeff Q j]
    exact norm_coeff_le_of_unit_circle_bound q hB_pos.le hunit_bound j
  have hlogM_le : Real.log q.mahlerMeasure ≤ Real.log (n : ℝ) := by
    have hq_ge1 : 1 ≤ q.mahlerMeasure := Polynomial.one_le_mahlerMeasure_of_ne_zero hQ_mon.ne_zero
    have hq_le : q.mahlerMeasure ≤ Real.sqrt ((n : ℝ) + 1) :=
      (mahlerMeasure_dvd_le hP_mon.ne_zero hdvd).trans (mahlerMeasure_flat_le hflat hdeg)
    have h1 : Real.log q.mahlerMeasure ≤ Real.log ((n : ℝ) + 1) / 2 := by
      calc Real.log q.mahlerMeasure
          ≤ Real.log (Real.sqrt ((n : ℝ) + 1)) :=
            Real.log_le_log (lt_of_lt_of_le zero_lt_one hq_ge1) hq_le
        _ = Real.log ((n : ℝ) + 1) / 2 := Real.log_sqrt (by positivity)
    linarith
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    have : 1 / (n : ℝ) ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hn4
    linarith
  have hρ_lt1 : ρ < 1 := by
    dsimp only [ρ]
    have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith
  have hneg_log_ρ : -Real.log ρ ≤ 2 / (n : ℝ) := by
    have hρ_inv : ρ⁻¹ = (n : ℝ) / ((n : ℝ) - 1) := by
      dsimp only [ρ]
      have hn_sub : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    have hlog_le : Real.log ρ⁻¹ ≤ ρ⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hρ_pos)
    rw [Real.log_inv] at hlog_le
    have hfrac : ρ⁻¹ - 1 ≤ 2 / (n : ℝ) := by
      rw [hρ_inv]
      have hn_sub : 0 < (n : ℝ) - 1 := by linarith
      rw [div_sub_one hn_sub.ne', sub_sub_cancel, div_le_div_iff₀ hn_sub hn_pos]
      linarith
    linarith
  have hB_le : B ≤ Real.exp (40 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hsqrtn_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]
      linarith
    have hrpow_eq : Real.sqrt ((Real.log (n : ℝ)) ^ 3) = (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.log (n : ℝ)) 3, ← Real.rpow_mul hlogn_pos.le]
      norm_num
    have hrpow_ge_log : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [← hrpow_eq]
      have hcube : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith
      calc Real.log (n : ℝ) = Real.sqrt ((Real.log (n : ℝ)) ^ 2) := (Real.sqrt_sq hlogn_pos.le).symm
        _ ≤ Real.sqrt ((Real.log (n : ℝ)) ^ 3) := Real.sqrt_le_sqrt hcube
    have hrpow_ge1 : 1 ≤ (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := le_trans hlogn_ge1 hrpow_ge_log
    have hterm_sqrt : Real.sqrt (E' * Real.log (n : ℝ)) ≤
        35 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
      have hprod : E' * Real.log (n : ℝ) ≤ 1225 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by
        have h1 : E' * Real.log (n : ℝ) ≤ (1204 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hE'_le hlogn_pos.le
        have h2 : (1204 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) * Real.log (n : ℝ) =
            1204 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by ring
        nlinarith [pow_pos hlogn_pos 3]
      calc Real.sqrt (E' * Real.log (n : ℝ))
          ≤ Real.sqrt (1225 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3) := Real.sqrt_le_sqrt hprod
        _ = Real.sqrt (1225 * (n : ℝ)) * Real.sqrt ((Real.log (n : ℝ)) ^ 3) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt 1225 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), hrpow_eq]
        _ = 35 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
            have h35 : Real.sqrt 1225 = 35 := by
              rw [show (1225 : ℝ) = 35 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h35]
    have hterm_dρ : -(d : ℝ) * Real.log ρ ≤ 2 := by
      have hd_leR : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_le
      have hlogρ_nn : 0 ≤ -Real.log ρ := neg_nonneg.mpr (Real.log_nonpos hρ_pos.le hρ_lt1.le)
      calc -(d : ℝ) * Real.log ρ = (d : ℝ) * (-Real.log ρ) := by ring
        _ ≤ (n : ℝ) * (2 / (n : ℝ)) := mul_le_mul hd_leR hneg_log_ρ hlogρ_nn hn_pos.le
        _ = 2 := by field_simp
    have hprod_ge_log : Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
      nlinarith
    have hprod_ge1 : 1 ≤ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
      nlinarith
    linarith
  exact hheight_le_B.trans hB_le

theorem upper_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∀ P Q : ℤ[X], P.natDegree = n → OMA.S_mo_415921.IsFlat P → Q ∣ P →
      (OMA.S_mo_415921.height Q : ℝ) ≤ Real.exp (C * Real.sqrt n * (Real.log n) ^ (3 / 2 : ℝ)) := by
  refine ⟨40, by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨4, fun n hn P Q hdeg hflat hdvd => ?_⟩
  obtain ⟨P₁, Q₁, hP₁_mon, hQ₁_mon, hflat₁, hdeg₁, hdvd₁, hP₁0, hQ₁0, hht⟩ :=
    reduce_to_monic_nonzero_const (by omega : 1 ≤ n) hdeg hflat hdvd
  rw [hht]
  exact monic_factor_upper_bound hn hP₁_mon hQ₁_mon hflat₁ hdeg₁ hdvd₁ hP₁0 hQ₁0

end

end Mo415921Upper

theorem OMA.solution : type_of% @OMA.S_mo_415921.main := by
  obtain ⟨c, hc, hlow⟩ := _root_.Mo415921Lower.lower_bound
  obtain ⟨C, hC, hup⟩ := _root_.Mo415921Upper.upper_bound
  exact ⟨c, C, hc, hC, hlow.and hup⟩
