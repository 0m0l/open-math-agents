import OMAStatements.S_arxiv_1911_10590

-- Credit: @dynamicwebpaige

/-!
# Reduction of Lehmer's number is the smallest Salem number

Reduction of `OMA.S_arxiv_1911_10590.main` (arXiv:1911.10590).

Unconditional structural and localization theorems proved here:
* For any Salem number `τ` with minimal polynomial `P := minpoly ℤ τ`:
  - `salem_minpoly_monic`, `salem_minpoly_irreducible`, `salem_minpoly_map_rat_irreducible`:
    `P` is monic and irreducible over `ℤ` and over `ℚ`.
  - `salem_minpoly_eval_int_ne_zero`, `salem_minpoly_eval_zero_ne`, `salem_minpoly_eval_one_ne`,
    `salem_minpoly_eval_neg_one_ne`: `P.eval k ≠ 0` for every `k : ℤ` with `(k : ℝ) ≠ τ`, in
    particular at `0`, `1`, and `-1`.
  - `salem_minpoly_coeff_zero` and `salem_minpoly_reverse`: `P.coeff 0 = 1` and `P.reverse = P`
    (self-reciprocity).
  - `salem_minpoly_even_ge_four`: `Even P.natDegree ∧ 4 ≤ P.natDegree`.
* For Lehmer's number `L > 1` with `Polynomial.aeval L lehmerPoly = 0`:
  - `lehmer_trace_lt`: `L + L⁻¹ < 689 / 340`, deduced from the exact trace polynomial identity
    in `u := L + L⁻¹ - 2`.

Because `P.natDegree` is even, every Salem number has either `P.natDegree ≤ 8` or
`10 ≤ P.natDegree`. The reduction splits `OMA.S_arxiv_1911_10590.main` into:
* `H1`: every Salem number of degree `≤ 8` satisfies `L ≤ τ`.
* `H2`: every Salem number of degree `≥ 10` satisfies `L ≤ τ`.
-/

namespace OMA.R_arxiv_1911_10590_R1

open Polynomial OMA.S_arxiv_1911_10590

/-- Every Salem number of degree at most 8 is at least Lehmer's number `L`. -/
def H1 : Prop :=
  ∀ L : ℝ, 1 < L → Polynomial.aeval L OMA.S_arxiv_1911_10590.lehmerPoly = 0 →
    ∀ τ : ℝ, OMA.S_arxiv_1911_10590.IsSalem τ → (minpoly ℤ τ).natDegree ≤ 8 → L ≤ τ

/-- Every Salem number of degree at least 10 is at least Lehmer's number `L`. -/
def H2 : Prop :=
  ∀ L : ℝ, 1 < L → Polynomial.aeval L OMA.S_arxiv_1911_10590.lehmerPoly = 0 →
    ∀ τ : ℝ, OMA.S_arxiv_1911_10590.IsSalem τ → 10 ≤ (minpoly ℤ τ).natDegree → L ≤ τ

section SalemStructure

theorem salem_minpoly_monic {τ : ℝ} (hτ : IsSalem τ) : (minpoly ℤ τ).Monic :=
  minpoly.monic hτ.2.1

theorem salem_minpoly_irreducible {τ : ℝ} (hτ : IsSalem τ) : Irreducible (minpoly ℤ τ) :=
  minpoly.irreducible hτ.2.1

theorem salem_minpoly_ne_zero {τ : ℝ} (hτ : IsSalem τ) : minpoly ℤ τ ≠ 0 :=
  (salem_minpoly_monic hτ).ne_zero

theorem salem_minpoly_map_rat_irreducible {τ : ℝ} (hτ : IsSalem τ) :
    Irreducible ((minpoly ℤ τ).map (Int.castRingHom ℚ)) :=
  ((salem_minpoly_monic hτ).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    (salem_minpoly_irreducible hτ)

theorem salem_minpoly_eval_int_ne_zero {τ : ℝ} (hτ : IsSalem τ) {k : ℤ}
    (hk : (k : ℝ) ≠ τ) : (minpoly ℤ τ).eval k ≠ 0 := by
  intro heval
  have hdvd : X - C k ∣ minpoly ℤ τ := Polynomial.dvd_iff_isRoot.mpr heval
  obtain ⟨q, hq⟩ := hdvd
  rcases (salem_minpoly_irreducible hτ).isUnit_or_isUnit hq with hlin | hqunit
  · have hdeg0 : (X - C k : ℤ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hlin
    have hdeg1 : (X - C k : ℤ[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C k
    omega
  · obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp hqunit
    have haeval : (τ - (k : ℝ)) * (c : ℝ) = 0 := by
      have h0 : Polynomial.aeval τ (minpoly ℤ τ) = 0 := minpoly.aeval ℤ τ
      rw [hq, ← hc_eq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Polynomial.aeval_C] at h0
      simpa using h0
    have hc0 : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc_unit.ne_zero
    have hsub : τ - (k : ℝ) = 0 := (mul_eq_zero.mp haeval).resolve_right hc0
    exact hk (by linarith)

theorem salem_minpoly_eval_zero_ne {τ : ℝ} (hτ : IsSalem τ) : (minpoly ℤ τ).eval 0 ≠ 0 :=
  salem_minpoly_eval_int_ne_zero hτ (by have := hτ.1; norm_num; linarith)

theorem salem_minpoly_eval_one_ne {τ : ℝ} (hτ : IsSalem τ) : (minpoly ℤ τ).eval 1 ≠ 0 :=
  salem_minpoly_eval_int_ne_zero hτ (by have := hτ.1; norm_num; linarith)

theorem salem_minpoly_eval_neg_one_ne {τ : ℝ} (hτ : IsSalem τ) : (minpoly ℤ τ).eval (-1) ≠ 0 :=
  salem_minpoly_eval_int_ne_zero hτ (by have := hτ.1; norm_num; linarith)

theorem salem_minpoly_coeff_zero_and_reverse {τ : ℝ} (hτ : IsSalem τ) :
    (minpoly ℤ τ).coeff 0 = 1 ∧ (minpoly ℤ τ).reverse = minpoly ℤ τ := by
  set P : ℤ[X] := minpoly ℤ τ
  have hmon : P.Monic := salem_minpoly_monic hτ
  have hirrQ : Irreducible (P.map (Int.castRingHom ℚ)) := salem_minpoly_map_rat_irreducible hτ
  obtain ⟨z₀, hz₀_root, hz₀_norm⟩ := hτ.2.2.2
  have hz₀_aeval : Polynomial.eval₂ (algebraMap ℤ ℂ) z₀ P = 0 := by
    simpa [Polynomial.aeval_def] using hz₀_root
  have hz₀_ne : z₀ ≠ 0 := by
    intro h
    simp [h] at hz₀_norm
  have hz₀_mul : z₀ * starRingEnd ℂ z₀ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz₀_norm]
    norm_num
  have hz₀_conj : starRingEnd ℂ z₀ = z₀⁻¹ := eq_inv_of_mul_eq_one_right hz₀_mul
  have heval_inv : Polynomial.eval₂ (algebraMap ℤ ℂ) z₀⁻¹ P = 0 := by
    rw [← hz₀_conj]
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℤ ℂ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    have hmap : starRingEnd ℂ (Polynomial.eval₂ (algebraMap ℤ ℂ) z₀ P) =
        Polynomial.eval₂ (algebraMap ℤ ℂ) (starRingEnd ℂ z₀) P := by
      rw [Polynomial.hom_eval₂, hcomp]
    rw [← hmap, hz₀_aeval, map_zero]
  have heval_rev : Polynomial.eval₂ (algebraMap ℤ ℂ) z₀ P.reverse = 0 := by
    let invz : Invertible z₀⁻¹ := ⟨z₀, mul_inv_cancel₀ hz₀_ne, inv_mul_cancel₀ hz₀_ne⟩
    exact (@Polynomial.eval₂_reverse_eq_zero_iff _ _ _ _ (algebraMap ℤ ℂ) z₀⁻¹ invz P).mpr
      heval_inv
  set PQ : ℚ[X] := P.map (Int.castRingHom ℚ)
  set RQ : ℚ[X] := P.reverse.map (Int.castRingHom ℚ)
  have hcompQC : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ :=
    RingHom.ext_int _ _
  have hPQ_zero : Polynomial.eval₂ (algebraMap ℚ ℂ) z₀ PQ = 0 := by
    rw [Polynomial.eval₂_map, hcompQC]
    exact hz₀_aeval
  have hRQ_zero : Polynomial.eval₂ (algebraMap ℚ ℂ) z₀ RQ = 0 := by
    rw [Polynomial.eval₂_map, hcompQC]
    exact heval_rev
  have hdvdQ : PQ ∣ RQ := by
    let g : ℚ[X] := EuclideanDomain.gcd PQ RQ
    have hgP : g ∣ PQ := EuclideanDomain.gcd_dvd_left PQ RQ
    have hgR : g ∣ RQ := EuclideanDomain.gcd_dvd_right PQ RQ
    obtain ⟨u, hu⟩ := hgP
    rcases hirrQ.isUnit_or_isUnit hu with hg_unit | hu_unit
    · exfalso
      obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp hg_unit
      have hbez : g = PQ * EuclideanDomain.gcdA PQ RQ + RQ * EuclideanDomain.gcdB PQ RQ :=
        EuclideanDomain.gcd_eq_gcd_ab PQ RQ
      have hval := congrArg (Polynomial.eval₂ (algebraMap ℚ ℂ) z₀) hbez
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hPQ_zero, hRQ_zero,
        zero_mul, add_zero] at hval
      rw [← hc_eq, Polynomial.eval₂_C] at hval
      exact hc_unit.ne_zero ((algebraMap ℚ ℂ).injective (by simpa using hval))
    · obtain ⟨v, hv⟩ := hu_unit.exists_right_inv
      have hPQ_dvd_g : PQ ∣ g := ⟨v, by rw [hu, mul_assoc, hv, mul_one]⟩
      exact hPQ_dvd_g.trans hgR
  obtain ⟨qQ, hqQ⟩ := hdvdQ
  have hRQ_ne : RQ ≠ 0 := by
    intro h
    have h0 := congrArg (fun f : ℚ[X] => f.coeff 0) h
    simp [RQ, Polynomial.coeff_zero_reverse, hmon.leadingCoeff] at h0
  have hPQ_ne : PQ ≠ 0 := hirrQ.ne_zero
  have hqQ_ne : qQ ≠ 0 := by
    rintro rfl
    simp at hqQ
    exact hRQ_ne hqQ
  have hdeg_RQ : RQ.natDegree ≤ P.natDegree :=
    Polynomial.natDegree_map_le.trans P.reverse_natDegree_le
  have hdeg_PQ : PQ.natDegree = P.natDegree := hmon.natDegree_map (Int.castRingHom ℚ)
  have hdeg_mul : RQ.natDegree = PQ.natDegree + qQ.natDegree := by
    rw [hqQ, Polynomial.natDegree_mul hPQ_ne hqQ_ne]
  have hqQ_deg : qQ.natDegree = 0 := by omega
  have hqQ_C : qQ = C (qQ.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqQ_deg
  have hqQ_val : qQ.coeff 0 = (P.coeff 0 : ℚ) := by
    have hcoeff := congrArg (fun f : ℚ[X] => f.coeff P.natDegree) hqQ
    rw [hqQ_C] at hcoeff
    simp only [RQ, PQ, Polynomial.coeff_map, Polynomial.coeff_mul_C,
      Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self,
      show P.coeff P.natDegree = 1 from hmon.leadingCoeff, map_one, one_mul] at hcoeff
    exact hcoeff.symm
  have hmap_eq :
      P.reverse.map (Int.castRingHom ℚ) = (C (P.coeff 0) * P).map (Int.castRingHom ℚ) := by
    change RQ = (C (P.coeff 0) * P).map (Int.castRingHom ℚ)
    rw [hqQ, hqQ_C, hqQ_val, Polynomial.map_mul, Polynomial.map_C, mul_comm]
    rfl
  have hrev_eq : P.reverse = C (P.coeff 0) * P :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hmap_eq
  have hsq : P.coeff 0 * P.coeff 0 = 1 := by
    have h0 := congrArg (fun f : ℤ[X] => f.coeff 0) hrev_eq
    simpa [Polynomial.coeff_zero_reverse, hmon.leadingCoeff] using h0.symm
  have hc0_pm : P.coeff 0 = 1 ∨ P.coeff 0 = -1 := by
    have hfac : (P.coeff 0 - 1) * (P.coeff 0 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hc0_pm with hc1 | hcm1
  · refine ⟨hc1, ?_⟩
    rw [hrev_eq, hc1, map_one, one_mul]
  · exfalso
    have hrev_neg : P.reverse = -P := by
      rw [hrev_eq, hcm1, map_neg, map_one, neg_one_mul]
    have heval1 : P.reverse.eval 1 = P.eval 1 := by
      have h := @Polynomial.eval₂_reverse_mul_pow _ _ _ _ (RingHom.id ℤ) (1 : ℤ) invertibleOne P
      change P.reverse.eval 1 * (1 : ℤ) ^ P.natDegree = P.eval 1 at h
      simpa using h
    rw [hrev_neg, Polynomial.eval_neg] at heval1
    have hzero1 : P.eval 1 = 0 := by linarith
    exact salem_minpoly_eval_one_ne hτ hzero1

theorem salem_minpoly_coeff_zero {τ : ℝ} (hτ : IsSalem τ) : (minpoly ℤ τ).coeff 0 = 1 :=
  (salem_minpoly_coeff_zero_and_reverse hτ).1

theorem salem_minpoly_reverse {τ : ℝ} (hτ : IsSalem τ) : (minpoly ℤ τ).reverse = minpoly ℤ τ :=
  (salem_minpoly_coeff_zero_and_reverse hτ).2

theorem salem_minpoly_even_ge_four {τ : ℝ} (hτ : IsSalem τ) :
    Even (minpoly ℤ τ).natDegree ∧ 4 ≤ (minpoly ℤ τ).natDegree := by
  set P : ℤ[X] := minpoly ℤ τ
  have hmon : P.Monic := salem_minpoly_monic hτ
  have hrev : P.reverse = P := salem_minpoly_reverse hτ
  have hc0 : P.coeff 0 = 1 := salem_minpoly_coeff_zero hτ
  have heven : Even P.natDegree := by
    by_contra hnot
    have hodd : Odd P.natDegree := Nat.not_even_iff_odd.mp hnot
    let invNegOne : Invertible (-1 : ℤ) := ⟨-1, by norm_num, by norm_num⟩
    have h := @Polynomial.eval₂_reverse_mul_pow _ _ _ _ (RingHom.id ℤ) (-1 : ℤ) invNegOne P
    change P.reverse.eval (-1) * (-1 : ℤ) ^ P.natDegree = P.eval (-1) at h
    rw [hrev, hodd.neg_one_pow] at h
    have hzero : P.eval (-1) = 0 := by linarith
    exact salem_minpoly_eval_neg_one_ne hτ hzero
  refine ⟨heven, ?_⟩
  by_contra hlt
  obtain ⟨m, hm⟩ := heven
  have hcases : P.natDegree = 0 ∨ P.natDegree = 2 := by omega
  rcases hcases with h0 | h2
  · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon h0
    have haeval : Polynomial.aeval τ P = 0 := minpoly.aeval ℤ τ
    rw [hP1, map_one] at haeval
    exact one_ne_zero haeval
  · have hP_eq : P = X ^ 2 + C (P.coeff 1) * X + 1 := by
      ext n
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_one]
      match n with
      | 0 => simp [hc0]
      | 1 => simp
      | 2 =>
        have hlc : P.coeff 2 = 1 := by rw [← h2]; exact hmon.leadingCoeff
        simp [hlc]
      | n + 3 =>
        have hgt : P.natDegree < n + 3 := by omega
        have h0' : P.coeff (n + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
        have hne2 : n + 3 ≠ 2 := by omega
        simp [h0', hne2]
    have hτ_pos : 0 < τ := by linarith [hτ.1]
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
    have hτ_root : τ ^ 2 + (P.coeff 1 : ℝ) * τ + 1 = 0 := by
      have haeval : Polynomial.aeval τ P = 0 := minpoly.aeval ℤ τ
      rw [hP_eq] at haeval
      simpa using haeval
    have hc1R : (P.coeff 1 : ℝ) = -(τ + τ⁻¹) := by
      have h1 : (P.coeff 1 : ℝ) * τ = -(τ ^ 2 + 1) := by linarith
      field_simp [hτ_ne]
      linarith
    have hPC_fac : P.map (algebraMap ℤ ℂ) =
        (X - C (τ : ℂ)) * (X - C ((τ⁻¹ : ℝ) : ℂ)) := by
      have hc1C : (algebraMap ℤ ℂ) (P.coeff 1) = -((τ : ℂ) + ((τ⁻¹ : ℝ) : ℂ)) := by
        have h := congrArg Complex.ofReal hc1R
        simpa using h
      have hmul1 : (τ : ℂ) * ((τ⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hτ_ne, Complex.ofReal_one]
      rw [hP_eq]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_one, hc1C]
      have hring : (X - C (τ : ℂ)) * (X - C ((τ⁻¹ : ℝ) : ℂ)) =
          X ^ 2 + C (-((τ : ℂ) + ((τ⁻¹ : ℝ) : ℂ))) * X +
            C ((τ : ℂ) * ((τ⁻¹ : ℝ) : ℂ)) := by
        simp only [map_neg, map_add, map_mul]
        ring
      rw [hring, hmul1, map_one]
    obtain ⟨z₀, hz₀_aeval, hz₀_norm⟩ := hτ.2.2.2
    have hz₀_root : (P.map (algebraMap ℤ ℂ)).eval z₀ = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hz₀_aeval
    rw [hPC_fac] at hz₀_root
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hz₀_root
    rcases mul_eq_zero.mp hz₀_root with hz1 | hz2
    · have hz_eq : z₀ = (τ : ℂ) := sub_eq_zero.mp hz1
      rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ_pos] at hz₀_norm
      linarith [hτ.1]
    · have hz_eq : z₀ = ((τ⁻¹ : ℝ) : ℂ) := sub_eq_zero.mp hz2
      rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ_pos)] at hz₀_norm
      have hlt1 : τ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ.1
      linarith

end SalemStructure

section LehmerLocalization

theorem lehmer_trace_lt {L : ℝ} (hL1 : 1 < L) (hLroot : Polynomial.aeval L lehmerPoly = 0) :
    L + L⁻¹ < 689 / 340 := by
  have hLpos : 0 < L := by linarith
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have heval : L ^ 10 + L ^ 9 - L ^ 7 - L ^ 6 - L ^ 5 - L ^ 4 - L ^ 3 + L + 1 = 0 := by
    simpa [lehmerPoly] using hLroot
  set u : ℝ := L + L⁻¹ - 2
  have hu_pos : 0 < u := by
    have hsq : 0 < (L - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hid : u = (L - 1) ^ 2 / L := by
      simp only [u]
      field_simp [hLne]
      ring
    rw [hid]
    exact div_pos hsq hLpos
  have hpoly : L ^ 10 + L ^ 9 - L ^ 7 - L ^ 6 - L ^ 5 - L ^ 4 - L ^ 3 + L + 1 =
      L ^ 5 * (u ^ 5 + 11 * u ^ 4 + 43 * u ^ 3 + 69 * u ^ 2 + 36 * u - 1) := by
    simp only [u]
    field_simp [hLne]
    ring
  rw [hpoly] at heval
  have hu_eq : u ^ 5 + 11 * u ^ 4 + 43 * u ^ 3 + 69 * u ^ 2 + 36 * u = 1 := by
    have h0 : u ^ 5 + 11 * u ^ 4 + 43 * u ^ 3 + 69 * u ^ 2 + 36 * u - 1 = 0 :=
      (mul_eq_zero.mp heval).resolve_left (pow_ne_zero 5 hLne)
    linarith
  have hu_lt : u < 9 / 340 := by
    by_contra hnot
    have hle : (9 / 340 : ℝ) ≤ u := le_of_not_gt hnot
    have hlow : 69 * (9 / 340 : ℝ) ^ 2 + 36 * (9 / 340 : ℝ) ≤
        u ^ 5 + 11 * u ^ 4 + 43 * u ^ 3 + 69 * u ^ 2 + 36 * u := by
      have h5 : 0 ≤ u ^ 5 := by positivity
      have h4 : 0 ≤ 11 * u ^ 4 := by positivity
      have h3 : 0 ≤ 43 * u ^ 3 := by positivity
      have h2 : (9 / 340 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith
      linarith
    rw [hu_eq] at hlow
    norm_num at hlow
  linarith

end LehmerLocalization

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1911_10590.main := by
  intro h1 h2 L hL1 hLroot τ hτ
  by_cases h8 : (minpoly ℤ τ).natDegree ≤ 8
  · exact h1 L hL1 hLroot τ hτ h8
  · obtain ⟨m, hm⟩ := (salem_minpoly_even_ge_four hτ).1
    have h10 : 10 ≤ (minpoly ℤ τ).natDegree := by omega
    exact h2 L hL1 hLroot τ hτ h10

end OMA.R_arxiv_1911_10590_R1
