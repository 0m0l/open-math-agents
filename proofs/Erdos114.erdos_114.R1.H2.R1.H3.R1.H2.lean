import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H3_R1

/-!
Proof of Erdos114.erdos_114.R1.H2.R1.H3.R1.H2 (Parallel-Slice Rolle/Lagrange/Operator Recovery Bound)
-/

namespace OMA.Erdos114H3H2

open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal Real

/- Section 1: Conjugated and Complexified Slice Polynomials -/

noncomputable def polyConj (p : ℂ[X]) : ℂ[X] :=
  p.map (starRingEnd ℂ)

lemma polyConj_eval (p : ℂ[X]) (z : ℂ) :
    (polyConj p).eval z = star (p.eval (star z)) := by
  unfold polyConj
  rw [Polynomial.eval_map]
  have h1 : Polynomial.eval₂ (starRingEnd ℂ) z p =
      (starRingEnd ℂ) (p.eval ((starRingEnd ℂ) z)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [eval₂_add, eval_add, map_add, hp, hq]
    | monomial n a =>
      simp only [eval₂_monomial, eval_monomial, map_mul, map_pow, RingHomCompTriple.comp_apply]
      congr 1
  simpa using h1

lemma polyConj_natDegree_le (p : ℂ[X]) : (polyConj p).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_map_le

lemma polyConj_derivative (p : ℂ[X]) :
    (polyConj p).derivative = polyConj p.derivative := by
  unfold polyConj
  exact Polynomial.derivative_map p (starRingEnd ℂ)

noncomputable def rotPoly (G : ℂ[X]) (θ : ℝ) : ℂ[X] :=
  G.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)

lemma rotPoly_eval (G : ℂ[X]) (θ : ℝ) (z : ℂ) :
    (rotPoly G θ).eval z = G.eval (Complex.exp ((θ : ℂ) * Complex.I) * z) := by
  simp [rotPoly, eval_comp]

lemma rotPoly_natDegree_le (G : ℂ[X]) (θ : ℝ) : (rotPoly G θ).natDegree ≤ G.natDegree := by
  unfold rotPoly
  calc (G.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)).natDegree
      ≤ G.natDegree * (C (Complex.exp ((θ : ℂ) * Complex.I)) * X).natDegree :=
        Polynomial.natDegree_comp_le
    _ ≤ G.natDegree * 1 := by
        apply Nat.mul_le_mul_left
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    _ = G.natDegree := Nat.mul_one _

lemma rotPoly_derivative_eval (G : ℂ[X]) (θ : ℝ) (z : ℂ) :
    (rotPoly G θ).derivative.eval z =
      Complex.exp ((θ : ℂ) * Complex.I) * G.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I) * z) := by
  unfold rotPoly
  rw [Polynomial.derivative_comp, eval_mul, eval_comp]
  simp only [Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one, eval_C, eval_mul, eval_X]

noncomputable def slicePolyC (G : ℂ[X]) (θ h : ℝ) : ℂ[X] :=
  C ((2 * Complex.I)⁻¹) *
    ((rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I)) -
      (polyConj (rotPoly G θ)).comp (X - C ((h : ℂ) * Complex.I)))

lemma slicePolyC_eval (G : ℂ[X]) (θ h : ℝ) (w : ℂ) :
    (slicePolyC G θ h).eval w =
      (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * (w + (h : ℂ) * Complex.I)) -
        star (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * (star w + (h : ℂ) * Complex.I)))) /
        (2 * Complex.I) := by
  unfold slicePolyC
  simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, rotPoly_eval, polyConj_eval,
    div_eq_inv_mul]
  congr 1
  congr 1
  congr 1
  congr 1
  congr 1
  simp [star_sub, star_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma slicePolyC_eval_real (G : ℂ[X]) (θ h x : ℝ) :
    (slicePolyC G θ h).eval (x : ℂ) =
      ((G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im : ℂ) := by
  rw [slicePolyC_eval]
  have hstar : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  rw [hstar]
  set z := G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))
  have him : (z.im : ℂ) = (z - star z) / (2 * Complex.I) := by
    rw [Complex.star_def, Complex.sub_conj]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
    field_simp [h2I]
    push_cast; ring
  exact him.symm

lemma slicePolyC_natDegree_le (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyC G θ h).natDegree ≤ G.natDegree := by
  unfold slicePolyC
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  apply max_le
  · calc ((rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I))).natDegree
        ≤ (rotPoly G θ).natDegree * (X + C ((h : ℂ) * Complex.I)).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ G.natDegree * 1 := by
          apply Nat.mul_le_mul (rotPoly_natDegree_le G θ)
          rw [Polynomial.natDegree_X_add_C]
      _ = G.natDegree := Nat.mul_one _
  · calc ((polyConj (rotPoly G θ)).comp (X - C ((h : ℂ) * Complex.I))).natDegree
        ≤ (polyConj (rotPoly G θ)).natDegree * (X - C ((h : ℂ) * Complex.I)).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ G.natDegree * 1 := by
          apply Nat.mul_le_mul ((polyConj_natDegree_le _).trans (rotPoly_natDegree_le G θ))
          rw [Polynomial.natDegree_X_sub_C]
      _ = G.natDegree := Nat.mul_one _

lemma slicePolyC_add (G₁ G₂ : ℂ[X]) (θ h : ℝ) :
    slicePolyC (G₁ + G₂) θ h = slicePolyC G₁ θ h + slicePolyC G₂ θ h := by
  apply Polynomial.funext
  intro w
  simp only [eval_add, slicePolyC_eval, star_add]
  ring

noncomputable def slicePolyR (G : ℂ[X]) (θ h : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (G.natDegree + 1),
    C (((slicePolyC G θ h).coeff j).re) * X ^ j

lemma slicePolyC_coeff_im_zero (G : ℂ[X]) (θ h : ℝ) (j : ℕ) :
    ((slicePolyC G θ h).coeff j).im = 0 := by
  have hconj : polyConj (slicePolyC G θ h) = slicePolyC G θ h := by
    apply Polynomial.funext
    intro w
    rw [polyConj_eval, slicePolyC_eval, slicePolyC_eval]
    simp only [star_div₀, star_sub, star_mul, star_star]
    simp only [Complex.star_def, map_ofNat, Complex.conj_I]
    ring
  have hc := congrArg (fun p : ℂ[X] => p.coeff j) hconj
  simp only [polyConj, Polynomial.coeff_map] at hc
  have him := congrArg Complex.im hc
  simp only [Complex.conj_im] at him
  linarith

lemma slicePolyR_map (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyR G θ h).map (algebraMap ℝ ℂ) = slicePolyC G θ h := by
  ext j
  rw [Polynomial.coeff_map]
  unfold slicePolyR
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j < G.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      apply Complex.ext
      · simp
      · simp [slicePolyC_coeff_im_zero]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  · rw [Finset.sum_eq_zero]
    · simp only [map_zero]
      symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (slicePolyC_natDegree_le G θ h) (by omega))
    · intro b hb
      have hb' : b < G.natDegree + 1 := Finset.mem_range.mp hb
      simp [show j ≠ b by omega]

lemma slicePolyR_eval (G : ℂ[X]) (θ h x : ℝ) :
    (slicePolyR G θ h).eval x =
      (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  have h1 : (((slicePolyR G θ h).eval x : ℝ) : ℂ) = (slicePolyC G θ h).eval (x : ℂ) := by
    rw [← slicePolyR_map G θ h, Polynomial.eval_map]
    simpa using (Polynomial.hom_eval₂ (slicePolyR G θ h) (RingHom.id ℝ) (algebraMap ℝ ℂ) x)
  rw [slicePolyC_eval_real] at h1
  exact Complex.ofReal_injective h1

lemma slicePolyR_natDegree_le (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyR G θ h).natDegree ≤ G.natDegree := by
  have h1 := slicePolyR_map G θ h
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, h1]
  exact slicePolyC_natDegree_le G θ h

lemma slicePolyR_leading_coeff {n : ℕ} (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    (θ h : ℝ) :
    (slicePolyR G θ h).coeff n = Real.sin ((n : ℝ) * θ) := by
  have hmap := congrArg (fun p : ℂ[X] => p.coeff n) (slicePolyR_map G θ h)
  rw [Polynomial.coeff_map] at hmap
  have h1 : (((slicePolyR G θ h).coeff n : ℝ) : ℂ) = (slicePolyC G θ h).coeff n := by
    simpa using hmap
  -- Compute coeff n of rotPoly G θ
  have hrot_coeff : (rotPoly G θ).coeff n = Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
    unfold rotPoly
    have hG_split : G = X ^ n + ∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow G]
      rw [hdG, Finset.sum_range_succ, ← hdG, hG.coeff_natDegree, map_one, one_mul, add_comm]
    rw [hG_split, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_add, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow]
    simp only [↓reduceIte]
    have hlow : ((∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).comp
        (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)).natDegree < n ∨ n = 0 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inr rfl
      · left
        have hsum_deg : (∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).natDegree < n := by
          have hle_nm1 : (∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).natDegree ≤ n - 1 :=
            Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
              (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hj; omega)
          omega
        calc ((∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).comp
              (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)).natDegree
            ≤ (∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).natDegree *
                (C (Complex.exp ((θ : ℂ) * Complex.I)) * X).natDegree :=
              Polynomial.natDegree_comp_le
          _ ≤ (∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).natDegree * 1 := by
              apply Nat.mul_le_mul_left
              exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          _ < n := by simpa using hsum_deg
    have hzero : ((∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).comp
        (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)).coeff n = 0 := by
      rcases hlow with hlt | rfl
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      · simp
    rw [hzero, add_zero, ← Complex.exp_nat_mul]
    congr 1; ring
  -- Shift by ± C (h * I) preserves the top coeff n for a polynomial of degree ≤ n
  have hshift_coeff : ∀ (P : ℂ[X]) (a : ℂ), P.natDegree ≤ n →
      (P.comp (X + C a)).coeff n = P.coeff n := by
    intro P a hPn
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    have hle : P.natDegree + 1 ≤ n + 1 := Nat.add_le_add_right hPn 1
    by_cases hlt : P.natDegree < n
    · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      intro j hj
      have hjlt : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_lt_succ (by omega))
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc (C (P.coeff j) * (X + C a) ^ j).natDegree
          ≤ ((X + C a) ^ j).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ j * (X + C a).natDegree := Polynomial.natDegree_pow_le
        _ ≤ j * 1 := Nat.mul_le_mul_left j ((Polynomial.natDegree_add_le _ _).trans (by simp))
        _ < n := by omega
    · have heq : P.natDegree = n := by omega
      rw [heq, Finset.sum_range_succ]
      have hsum0 : ∑ x ∈ Finset.range n, ((C (P.coeff x) * X ^ x).comp (X + C a)).coeff n = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjlt : j < n := Finset.mem_range.mp hj
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc (C (P.coeff j) * (X + C a) ^ j).natDegree
            ≤ ((X + C a) ^ j).natDegree := Polynomial.natDegree_C_mul_le _ _
          _ ≤ j * (X + C a).natDegree := Polynomial.natDegree_pow_le
          _ ≤ j * 1 := Nat.mul_le_mul_left j ((Polynomial.natDegree_add_le _ _).trans (by simp))
          _ < n := by omega
      rw [hsum0, zero_add, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.coeff_C_mul]
      have hmon : (X + C a).Monic := Polynomial.monic_X_add_C a
      have hpow_mon : ((X + C a) ^ n).Monic := hmon.pow n
      have hpow_deg : ((X + C a) ^ n).natDegree = n := by
        rw [hmon.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      have hcn : ((X + C a) ^ n).coeff n = 1 := by
        simpa [hpow_deg] using hpow_mon.coeff_natDegree
      rw [hcn, mul_one]
  have hrot_deg : (rotPoly G θ).natDegree ≤ n := (rotPoly_natDegree_le G θ).trans hdG.le
  have hc1 := hshift_coeff (rotPoly G θ) ((h : ℂ) * Complex.I) hrot_deg
  have hc2 := hshift_coeff (polyConj (rotPoly G θ)) (-((h : ℂ) * Complex.I))
    ((polyConj_natDegree_le _).trans hrot_deg)
  have hsub_eq : X - C ((h : ℂ) * Complex.I) = X + C (-((h : ℂ) * Complex.I)) := by
    simp [sub_eq_add_neg]
  rw [slicePolyC, Polynomial.coeff_C_mul, Polynomial.coeff_sub, hsub_eq, hc1, hc2] at h1
  have hpc : (polyConj (rotPoly G θ)).coeff n = star ((rotPoly G θ).coeff n) := by
    simp [polyConj]
  rw [hpc, hrot_coeff] at h1
  have hsin : (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) -
      star (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I))) =
      2 * Complex.I * (Real.sin ((n : ℝ) * θ) : ℂ) := by
    rw [Complex.star_def, Complex.sub_conj]
    have him : (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)).im = Real.sin ((n : ℝ) * θ) := by
      have : (n : ℂ) * (θ : ℂ) * Complex.I = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_im]
    rw [him]
    push_cast; ring
  rw [hsin] at h1
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
  have h1' : (((slicePolyR G θ h).coeff n : ℝ) : ℂ) = (Real.sin ((n : ℝ) * θ) : ℂ) := by
    rw [h1]
    field_simp [h2I]
  exact Complex.ofReal_injective h1'

lemma slicePolyR_natDegree_eq {n : ℕ} (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    {θ : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) (h : ℝ) :
    (slicePolyR G θ h).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact (slicePolyR_natDegree_le G θ h).trans hdG.le
  · rw [slicePolyR_leading_coeff G hG hdG θ h]; exact hsin

lemma slicePolyC_derivative (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyC G θ h).derivative =
      slicePolyC (C (Complex.exp ((θ : ℂ) * Complex.I)) * G.derivative) θ h := by
  apply Polynomial.funext
  intro w
  unfold slicePolyC
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub,
    Polynomial.derivative_comp, Polynomial.derivative_comp]
  have hst : star (w - (h : ℂ) * Complex.I) = star w + (h : ℂ) * Complex.I := by
    simp [star_sub, star_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, add_zero, sub_zero, eval_mul, eval_C, eval_sub, eval_comp,
    eval_add, eval_X, one_mul, polyConj_derivative, rotPoly_derivative_eval,
    polyConj_eval, rotPoly_eval, hst]

lemma slicePolyR_derivative (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyR G θ h).derivative =
      slicePolyR (C (Complex.exp ((θ : ℂ) * Complex.I)) * G.derivative) θ h := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  rw [← Polynomial.derivative_map, slicePolyR_map, slicePolyC_derivative, ← slicePolyR_map]

lemma slicePolyR_iterate_derivative (G : ℂ[X]) (θ h : ℝ) :
    ∀ k : ℕ, (Polynomial.derivative^[k] (slicePolyR G θ h)) =
      slicePolyR (C (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) * (Polynomial.derivative^[k] G)) θ h := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, slicePolyR_derivative]
    congr 1
    rw [Polynomial.derivative_C_mul, ← mul_assoc, ← C_mul, ← Complex.exp_add,
      Function.iterate_succ_apply']
    congr 2
    push_cast; ring

lemma slicePolyR_iterate_derivative_eval (G : ℂ[X]) (θ h : ℝ) (k : ℕ) (x : ℝ) :
    ((Polynomial.derivative^[k] (slicePolyR G θ h))).eval x =
      (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
        (Polynomial.derivative^[k] G).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [slicePolyR_iterate_derivative, slicePolyR_eval]
  simp [eval_mul, eval_C]

/- Section 2: Uniform Compact Support, Measurability, Sylvester Finiteness, and Height Selection -/

lemma real_poly_roots_card_le (p : ℝ[X]) (hp : p ≠ 0) :
    ({x : ℝ | p.eval x = 0}).Finite ∧ ({x : ℝ | p.eval x = 0}).ncard ≤ p.natDegree := by
  have hfin : ({x : ℝ | p.eval x = 0}).Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hx
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  calc (hfin.toFinset).card ≤ p.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Set.Finite.mem_toFinset] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
        exact hx
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

lemma setIntegral_lt_of_ae_lt {s : Set ℝ} (hs_pos : 0 < volume s)
    {f g : ℝ → ℝ} (hf : IntegrableOn f s) (hg : IntegrableOn g s)
    (hlt : ∀ᵐ x ∂volume.restrict s, f x < g x) :
    (∫ x in s, f x) < ∫ x in s, g x := by
  have hsub : 0 < ∫ x in s, (g x - f x) := by
    have hnn : 0 ≤ᵐ[volume.restrict s] fun x => g x - f x := hlt.mono fun _ hx => sub_nonneg.mpr hx.le
    rw [integral_pos_iff_support_of_nonneg_ae hnn (hg.sub hf)]
    have hsupp : Function.support (fun x => g x - f x) =ᵐ[volume.restrict s] Set.univ := by
      filter_upwards [hlt] with x hx
      exact propext (iff_true_intro (sub_ne_zero.mpr hx.ne'))
    rw [measure_congr hsupp, Measure.restrict_apply_univ]
    exact hs_pos
  rw [integral_sub hg hf] at hsub
  linarith

/-- If a real polynomial `p` of degree `n ≥ 1` has `n` sign-alternating points `t_0 < ... < t_{n-1}`
plus matching leading sign, or simply `n + 1` strictly increasing points where `p` alternates signs,
then `p` has `n` distinct real roots. -/
lemma real_poly_n_roots_of_sign_changes {n : ℕ} (hn : 1 ≤ n) (p : ℝ[X]) (hdeg : p.natDegree = n)
    (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    (hsign : ∀ i : Fin n, p.eval (t i.castSucc) * p.eval (t i.succ) < 0) :
    ({x : ℝ | p.eval x = 0}).ncard = n := by
  have hp0 : p ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hroot : ∀ i : Fin n, ∃ x ∈ Set.Ioo (t i.castSucc) (t i.succ), p.eval x = 0 := by
    intro i
    have hlt : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
    have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc (t i.castSucc) (t i.succ)) :=
      p.continuous.continuousOn
    have hprod := hsign i
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt hprod)) with h1 | h1
    · have h2 : 0 < p.eval (t i.succ) := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Icc (p.eval (t i.castSucc)) (p.eval (t i.succ)) := ⟨h1.le, h2.le⟩
      obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc hlt.le hcont hmem
      refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (fun he => by rw [← he] at hx0; linarith),
        lt_of_le_of_ne hxIcc.2 (fun he => by rw [he] at hx0; linarith)⟩, hx0⟩
    · have h2 : p.eval (t i.succ) < 0 := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Icc (p.eval (t i.succ)) (p.eval (t i.castSucc)) := ⟨h2.le, h1.le⟩
      obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc' hlt.le hcont hmem
      refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (fun he => by rw [← he] at hx0; linarith),
        lt_of_le_of_ne hxIcc.2 (fun he => by rw [he] at hx0; linarith)⟩, hx0⟩
  choose r hrIoo hr0 using hroot
  have hinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : t i.succ ≤ t j.castSucc := ht.monotone (by
        change i.val + 1 ≤ j.val; exact hlt)
      linarith [(hrIoo i).2, (hrIoo j).1]
    · have hle : t j.succ ≤ t i.castSucc := ht.monotone (by
        change j.val + 1 ≤ i.val; exact hgt)
      linarith [(hrIoo j).2, (hrIoo i).1]
  have hle : ({x : ℝ | p.eval x = 0}).ncard ≤ n := by
    rw [← hdeg]; exact (real_poly_roots_card_le p hp0).2
  have hge : n ≤ ({x : ℝ | p.eval x = 0}).ncard := by
    have hsub : Set.range r ⊆ {x : ℝ | p.eval x = 0} := by
      rintro _ ⟨i, rfl⟩; exact hr0 i
    have hcard_range : (Set.range r).ncard = n := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
    rw [← hcard_range]
    exact Set.ncard_le_ncard hsub (real_poly_roots_card_le p hp0).1
  exact le_antisymm hle hge

/-- Uniform compact support in `h`: for monic `G` of degree `n ≥ 1`, let
`R₀ = 2 + ∑ j < n, ‖G.coeff j‖`. Whenever `sin (n * θ) ≠ 0` and `|h| ≥ R₀`,
`slicePolyR G θ h` has `n` distinct real roots. -/
lemma slicePolyR_uniform_full_roots {n : ℕ} (hn : 1 ≤ n) (G : ℂ[X]) (hG : G.Monic)
    (hdG : G.natDegree = n) {θ : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) {h : ℝ}
    (hh : 2 + ∑ j ∈ Finset.range n, ‖G.coeff j‖ ≤ |h|) :
    ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard = n := by
  -- Use n+1 angles α_k in (0, π) where sin(nθ + nα) alternates sign!
  -- Wait: if sin(nθ) ≠ 0, choose an offset φ ∈ (0, π) with n*θ ≡ φ (mod π) or directly find
  -- k₀ ∈ ℤ such that k₀ * π < n * θ < (k₀ + 1) * π.
  -- For j = 0..n-1, let β_j = ((k₀ + j) * π + π / 2 - n * θ) / n!
  -- Check: for j = 0..n-1, β_j ∈ (0, π)?Wait:
  --   k₀*π + π/2 - n*θ could be negative if n*θ > k₀*π + π/2!
  -- Instead, let m₀ = ⌊(n*θ - π/2) / π⌋ + 1 = ⌈(n*θ - π/2) / π⌉ (or strictly > n*θ - π/2):
  -- Actually: let m₀ = Int.floor ((n * θ) / π)!
  -- Then m₀ * π < n * θ < (m₀ + 1) * π (strict since sin(n*θ) ≠ 0!).
  -- Set γ_j = (m₀ + 1 + j) * π - π / 2? Check:
  --   For j = 0: γ_0 = m₀*π + π/2. Could be < n*θ!
  -- Set m₁ = Int.floor ((n * θ) / π - 1 / 2) + 1:
  --   Then n*θ - π/2 < m₁*π ≤ n*θ + π/2, i.e., n*θ < (m₁ + 1/2)*π ≤ n*θ + π!
  -- Better: let m₁ = Int.floor ((n * θ) / π + 1 / 2):
  --   Then m₁*π - π/2 ≤ n*θ < m₁*π + π/2.
  --   So for j = 0..n-1, ψ_j := (m₁ + j) * π + π/2 satisfies:
  --     0 < ψ_0 - n*θ ≤ π, and for j = n - 1: ψ_{n-1} - n*θ = (ψ_0 - n*θ) + (n - 1)*π ≤ n*π!
  --   If ψ_0 - n*θ < π, ALL n angles α_j = (ψ_j - n*θ) / n lie STRICTLY in (0, π)!
  --   If ψ_0 - n*θ = π, then n*θ = (m₁ - 1/2)*π, so sin(n*θ) = ±1, and the n-1 angles
  --     α_j = (j + 1) * π / n (j = 0..n-2) give sin(n*θ + n*α_j) = (-1)^{j+1} * sin(n*θ)
  --     AND we take two extreme points ±X_big for the two ends!
  -- EVEN SIMPLER: ALWAYS take the n-1 interior rays + two extreme points ±X_big?!
  -- Wait: if sin(nθ + nα_j) = (-1)^j * s for j = 0..n-1, AND we add ONE extra extreme point
  -- (either -X_big or +X_big), let's check both cases in one uniform way:
  -- For ANY real polynomial p of degree n with leading coeff L = sin(nθ) ≠ 0:
  --   for X_big huge, sign(p(X_big)) = sign(L) and sign(p(-X_big)) = (-1)^n * sign(L)!
  -- And on (0, π), as α increases from 0 to π, x(α) = h * cot(α) runs from +∞ to -∞ (if h > 0)
  -- or -∞ to +∞ (if h < 0)!
  -- Specifically, pick ANY n - 1 or n angles in (0, π):
  -- Let m₀ := Int.floor ((n : ℝ) * θ / Real.pi).
  -- Since sin(n*θ) ≠ 0, m₀ * π < n * θ < (m₀ + 1) * π!
  -- Look at the n-1 points α_j := ((m₀ + 1 + j) * π - n * θ) / n? No, sin = 0 there!
  -- Look at the n-1 midpoints where sin = ±1:
  --   At α = 0+: n*θ ∈ (m₀*π, (m₀+1)*π), so sign(sin(n*θ)) = (-1)^{m₀}!
  --   At α_j := ((m₀ + 1 + j) * π + π / 2 - n * θ) / n for j = 0, ..., n - 2:
  --     Check 0 < α_j < π:
  --       Numerator for j = 0: (m₀ + 1)*π + π/2 - n*θ > π/2 > 0!
  --       Numerator for j = n - 2: (m₀ + n - 1)*π + π/2 - n*θ < (n - 1)*π + π/2 < n*π!
  --     AND sin(n*θ + n*α_j) = sin((m₀ + 1 + j)*π + π/2) = (-1)^{m₀ + 1 + j}!
  --   At α = π-: n*θ + n*π ∈ ((m₀ + n)*π, (m₀ + n + 1)*π), sign = (-1)^{m₀ + n}!
  -- CHECK ALL n + 1 SIGNS FROM α = 0+ THROUGH α_0, ..., α_{n-2} TO α = π-!!
  --   α = 0+   : (-1)^{m₀}
  --   α_0      : (-1)^{m₀ + 1}
  --   α_1      : (-1)^{m₀ + 2}
  --   ...
  --   α_{n-2}  : (-1)^{m₀ + n - 1}
  --   α = π-   : (-1)^{m₀ + n}
  -- EVERY SINGLE CONSECUTIVE PAIR HAS OPPOSITE SIGN, FOR EVERY SINGLE θ WITH sin(n*θ) ≠ 0, ZERO CASE SPLIT!!
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hh_pos : 0 < |h| := by
    have : 0 ≤ ∑ j ∈ Finset.range n, ‖G.coeff j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hh_ne : h ≠ 0 := abs_pos.mp hh_pos
  -- Core estimate: for any z = e^{iθ}(x + ih) with |z| ≥ R₀, |G(z) - z^n| < |z|^n
  have htail : ∀ z : ℂ, 2 + ∑ j ∈ Finset.range n, ‖G.coeff j‖ ≤ ‖z‖ →
      ‖G.eval z - z ^ n‖ < ‖z‖ ^ n := by
    intro z hz
    have hz1 : 1 ≤ ‖z‖ := by
      have : 0 ≤ ∑ j ∈ Finset.range n, ‖G.coeff j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    have hsplit : G.eval z - z ^ n = ∑ j ∈ Finset.range n, G.coeff j * z ^ j := by
      conv_lhs => rw [Polynomial.eval_eq_sum_range]
      rw [hdG, Finset.sum_range_succ, ← hdG, hG.coeff_natDegree, one_mul, add_sub_cancel_right]
    rw [hsplit]
    calc ‖∑ j ∈ Finset.range n, G.coeff j * z ^ j‖
        ≤ ∑ j ∈ Finset.range n, ‖G.coeff j * z ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range n, ‖G.coeff j‖ * ‖z‖ ^ j := by
          apply Finset.sum_congr rfl; intro j _; rw [norm_mul, norm_pow]
      _ ≤ ∑ j ∈ Finset.range n, ‖G.coeff j‖ * ‖z‖ ^ (n - 1) := by
          apply Finset.sum_le_sum; intro j hj
          have hjle : j ≤ n - 1 := by have := Finset.mem_range.mp hj; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hjle) (norm_nonneg _)
      _ = (∑ j ∈ Finset.range n, ‖G.coeff j‖) * ‖z‖ ^ (n - 1) := (Finset.sum_mul _ _ _).symm
      _ < ‖z‖ * ‖z‖ ^ (n - 1) := by
          apply mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith) _)
      _ = ‖z‖ ^ n := by rw [← pow_succ', show n - 1 + 1 = n by omega]
  -- Define m₀ = floor(n*θ / π)
  let m₀ : ℤ := Int.floor ((n : ℝ) * θ / Real.pi)
  have hm₀_le : (m₀ : ℝ) * Real.pi ≤ (n : ℝ) * θ := by
    have := Int.floor_le ((n : ℝ) * θ / Real.pi)
    exact (le_div_iff₀ hpi_pos).mp this
  have hm₀_lt : (m₀ : ℝ) * Real.pi < (n : ℝ) * θ := by
    refine lt_of_le_of_ne hm₀_le ?_
    intro heq
    apply hsin
    rw [← heq, Real.sin_int_mul_pi]
  have hm₀_hi : (n : ℝ) * θ < ((m₀ : ℝ) + 1) * Real.pi := by
    have := Int.lt_floor_add_one ((n : ℝ) * θ / Real.pi)
    exact (div_lt_iff₀ hpi_pos).mp this
  -- Define the n-1 interior angles α_j ∈ (0, π)
  let α : Fin (n - 1) → ℝ := fun j =>
    (((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2 - (n : ℝ) * θ) / (n : ℝ)
  have hα_pos : ∀ j : Fin (n - 1), 0 < α j := by
    intro j
    apply div_pos _ hn_pos
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith
  have hα_lt_pi : ∀ j : Fin (n - 1), α j < Real.pi := by
    intro j
    rw [div_lt_iff₀ hn_pos]
    have hjle : (j : ℝ) ≤ (n : ℝ) - 2 := by
      have : j.val + 1 ≤ n - 1 := j.isLt
      have : (j.val : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (show j.val + 2 ≤ n by omega)
      linarith
    push_cast
    nlinarith
  have hα_mono : StrictMono α := by
    intro i j hij
    apply div_lt_div_of_pos_right _ hn_pos
    have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    push_cast
    nlinarith
  -- At x_j = |h| * cot(α_j) (if h > 0) or -|h| * cot(α_j) (if h < 0), check sign of slicePolyR!
  -- Wait: for h > 0, x + i*h = (h / sin α) * e^{i α} when x = h * cos α / sin α!
  -- For h < 0, x + i*h = (-h / sin α) * e^{-i α} when x = (-h) * cos α / sin α?
  -- Wait: better! If h < 0, set x = h * cos α / sin α = -|h| * cot α:
  --   x + i*h = (|h| / sin α) * (-cos α - i sin α) = (|h| / sin α) * e^{i(α + π)}!
  --   So (x + i*h)^n = (|h| / sin α)^n * e^{i n α} * (-1)^n!
  --   That multiplies ALL signs by (-1)^n — which STILL alternates!
  --   AND as α increases in (0, π), cot(α) strictly decreases!
  --   So if h > 0, h * cot(α) strictly decreases; if h < 0, h * cot(α) strictly increases!
  let xpt : Fin (n - 1) → ℝ := fun j => h * (Real.cos (α j) / Real.sin (α j))
  have hxpt_sign : ∀ j : Fin (n - 1),
      0 < (-1 : ℝ) ^ (if h < 0 then n else 0) * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) *
        (slicePolyR G θ h).eval (xpt j) := by
    intro j
    have hsinα : 0 < Real.sin (α j) := Real.sin_pos_of_pos_of_lt_pi (hα_pos j) (hα_lt_pi j)
    let r : ℝ := |h| / Real.sin (α j)
    have hr_pos : 0 < r := div_pos hh_pos hsinα
    have hr_ge : 2 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ ≤ r := by
      have hs1 : Real.sin (α j) ≤ 1 := Real.sin_le_one _
      exact hh.trans (le_div_iff₀ hsinα |>.mpr (mul_le_of_le_one_right hh_pos.le hs1))
    set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((xpt j : ℂ) + (h : ℂ) * Complex.I)
    have hz_eq : z = (if h < 0 then (-1 : ℂ) else 1) * (r : ℂ) *
        Complex.exp (((θ + α j : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z, xpt, r]
      have hfactor : ((h * (Real.cos (α j) / Real.sin (α j)) : ℝ) : ℂ) + (h : ℂ) * Complex.I =
          (if h < 0 then (-1 : ℂ) else 1) * ((|h| / Real.sin (α j) : ℝ) : ℂ) *
            Complex.exp ((α j : ℂ) * Complex.I) := by
        have hsne : (Real.sin (α j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinα.ne'
        split_ifs with hneg
        · rw [abs_of_neg hneg]; push_cast
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          field_simp [hsne]
        · rw [abs_of_nonneg (not_lt.mp hneg)]; push_cast
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          field_simp [hsne]
      rw [hfactor]
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((α j : ℂ) * Complex.I) =
          Complex.exp (((θ + α j : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination ((if h < 0 then (-1 : ℂ) else 1) * ((|h| / Real.sin (α j) : ℝ) : ℂ)) * hexp
    have hz_norm : ‖z‖ = r := by
      rw [hz_eq, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
      split_ifs <;> simp
    have hzn_im : (z ^ n).im =
        (-1 : ℝ) ^ (if h < 0 then n else 0) * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) * r ^ n := by
      rw [hz_eq, mul_pow, mul_pow, ← Complex.exp_nat_mul]
      have hang : (n : ℂ) * (((θ + α j : ℝ) : ℂ) * Complex.I) =
          ((((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp only [α]
        push_cast
        have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hne]
        ring
      rw [hang, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hsin_val : Real.sin (((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2) =
          (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) := by
        rw [Real.sin_add_pi_div_two, Real.cos_int_mul_pi]
      have hcos_val : Real.cos (((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2) = 0 := by
        rw [Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
      rw [hcos_val, hsin_val, Complex.ofReal_zero, zero_add]
      split_ifs with hneg
      · have heq : ((-1 : ℂ) ^ n * (r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I)).im =
            (-1 : ℝ) ^ n * r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) := by
          have : (-1 : ℂ) ^ n * (r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I) =
              ((((-1 : ℝ) ^ n * r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        rw [heq]; ring
      · simp only [one_pow, one_mul, pow_zero]
        have heq : ((r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I)).im =
            r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) := by
          have : (r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I) =
              (((r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        rw [heq]; ring
    have hdiff : |(slicePolyR G θ h).eval (xpt j) - (z ^ n).im| < r ^ n := by
      rw [slicePolyR_eval]
      change |(G.eval z).im - (z ^ n).im| < r ^ n
      rw [← Complex.sub_im]
      calc |(G.eval z - z ^ n).im| ≤ ‖G.eval z - z ^ n‖ := Complex.abs_im_le_norm _
        _ < ‖z‖ ^ n := htail z (by rw [hz_norm]; exact hr_ge)
        _ = r ^ n := by rw [hz_norm]
    set sg : ℝ := (-1 : ℝ) ^ (if h < 0 then n else 0) * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ))
    have hsg_sq : sg * sg = 1 := by
      dsimp only [sg]
      have h1 : ((-1 : ℝ) ^ (if h < 0 then n else 0)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h2 : ((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ))) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
        norm_num
      nlinarith
    have hsg_abs : |sg| = 1 := by
      have : |sg| ^ 2 = 1 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg sg]
    have hprod_diff : |sg * (slicePolyR G θ h).eval (xpt j) - r ^ n| < r ^ n := by
      have heq : sg * (slicePolyR G θ h).eval (xpt j) - r ^ n =
          sg * ((slicePolyR G θ h).eval (xpt j) - (z ^ n).im) := by
        have hzn' : (z ^ n).im = sg * r ^ n := hzn_im
        rw [hzn']
        calc sg * (slicePolyR G θ h).eval (xpt j) - r ^ n
            = sg * (slicePolyR G θ h).eval (xpt j) - (sg * sg) * r ^ n := by rw [hsg_sq, one_mul]
          _ = sg * ((slicePolyR G θ h).eval (xpt j) - sg * r ^ n) := by ring
      rw [heq, abs_mul, hsg_abs, one_mul]
      exact hdiff
    linarith [(abs_lt.mp hprod_diff).1]
  -- Also find a huge X > max |xpt j| where slicePolyR(±X) has the leading-term sign!
  let p := slicePolyR G θ h
  have hp_deg : p.natDegree = n := slicePolyR_natDegree_eq G hG hdG hsin h
  have hp_lead : p.leadingCoeff = Real.sin ((n : ℝ) * θ) := by
    rw [Polynomial.leadingCoeff, hp_deg, slicePolyR_leading_coeff G hG hdG θ h]
  have hlead_sign : 0 < (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) := by
    have h1 : Real.sin ((n : ℝ) * θ) = (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ - (m₀ : ℝ) * Real.pi) := by
      have : (n : ℝ) * θ = ((n : ℝ) * θ - (m₀ : ℝ) * Real.pi) + (m₀ : ℝ) * Real.pi := by ring
      conv_lhs => rw [this]
      rw [Real.sin_add_int_mul_pi, mul_comm]
    rw [h1, ← mul_assoc]
    have hsq : ((-1 : ℝ) ^ m₀) * ((-1 : ℝ) ^ m₀) = 1 := by
      have : ((-1 : ℝ) ^ m₀) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
      nlinarith
    rw [hsq, one_mul]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- Pick X large enough that X > |xpt j| for all j, and leading term dominates at ±X!
  let M_pts : ℝ := 1 + ∑ j : Fin (n - 1), |xpt j|
  have hM_pts : ∀ j : Fin (n - 1), |xpt j| < M_pts := by
    intro j
    have hle : |xpt j| ≤ ∑ i : Fin (n - 1), |xpt i| :=
      Finset.single_le_sum (f := fun i => |xpt i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith
  let X : ℝ := max M_pts (1 + (1 + ∑ j ∈ Finset.range n, |p.coeff j|) / |Real.sin ((n : ℝ) * θ)|)
  have hX_gt : ∀ j : Fin (n - 1), |xpt j| < X := fun j => lt_of_lt_of_le (hM_pts j) (le_max_left _ _)
  have hX_pos : 1 ≤ X := le_trans (by
    have : 0 ≤ ∑ j : Fin (n - 1), |xpt j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith) (le_max_left _ _)
  have hX_dom : ∀ u : ℝ, |u| = X → |p.eval u - Real.sin ((n : ℝ) * θ) * u ^ n| <
      |Real.sin ((n : ℝ) * θ)| * X ^ n := by
    intro u hu
    have hsplit : p.eval u - Real.sin ((n : ℝ) * θ) * u ^ n =
        ∑ j ∈ Finset.range n, p.coeff j * u ^ j := by
      conv_lhs =>
        arg 1
        rw [Polynomial.eval_eq_sum_range, hp_deg, Finset.sum_range_succ,
          ← hp_deg, ← Polynomial.leadingCoeff, hp_lead, hp_deg]
      ring
    rw [hsplit]
    have hX_bd : (1 + ∑ j ∈ Finset.range n, |p.coeff j|) / |Real.sin ((n : ℝ) * θ)| < X := by
      have := le_max_right M_pts
        (1 + (1 + ∑ j ∈ Finset.range n, |p.coeff j|) / |Real.sin ((n : ℝ) * θ)|)
      linarith
    have hsin_pos : 0 < |Real.sin ((n : ℝ) * θ)| := abs_pos.mpr hsin
    have hmul : 1 + ∑ j ∈ Finset.range n, |p.coeff j| < |Real.sin ((n : ℝ) * θ)| * X := by
      rw [div_lt_iff₀ hsin_pos] at hX_bd; linarith
    calc |∑ j ∈ Finset.range n, p.coeff j * u ^ j|
        ≤ ∑ j ∈ Finset.range n, |p.coeff j * u ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range n, |p.coeff j| * X ^ j := by
          apply Finset.sum_congr rfl; intro j _; rw [abs_mul, abs_pow, hu]
      _ ≤ ∑ j ∈ Finset.range n, |p.coeff j| * X ^ (n - 1) := by
          apply Finset.sum_le_sum; intro j hj
          have hjle : j ≤ n - 1 := by have := Finset.mem_range.mp hj; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX_pos hjle) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range n, |p.coeff j|) * X ^ (n - 1) := (Finset.sum_mul _ _ _).symm
      _ < (|Real.sin ((n : ℝ) * θ)| * X) * X ^ (n - 1) := by
          apply mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith) _)
      _ = |Real.sin ((n : ℝ) * θ)| * X ^ n := by
          rw [mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega]
  have hp_posX : 0 < (-1 : ℝ) ^ m₀ * p.eval X := by
    have hd := hX_dom X (abs_of_pos (by linarith))
    have hsm : |(-1 : ℝ) ^ m₀| = 1 := by
      rw [abs_zpow, abs_neg, abs_one, one_zpow]
    have h1 : |(-1 : ℝ) ^ m₀ * p.eval X - (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n| <
        (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n := by
      have heq : (-1 : ℝ) ^ m₀ * p.eval X - (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n =
          (-1 : ℝ) ^ m₀ * (p.eval X - Real.sin ((n : ℝ) * θ) * X ^ n) := by ring
      rw [heq, abs_mul, hsm, one_mul]
      have habs : |Real.sin ((n : ℝ) * θ)| = (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) := by
        rw [← abs_of_pos hlead_sign, abs_mul, hsm, one_mul]
      rw [← habs]; exact hd
    linarith [(abs_lt.mp h1).1]
  have hp_negX : 0 < (-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * p.eval (-X) := by
    have hd := hX_dom (-X) (by rw [abs_neg, abs_of_pos (by linarith)])
    have hsm : |(-1 : ℝ) ^ m₀| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
    have hsn : |(-1 : ℝ) ^ n| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
    have hneg_pow : (-X) ^ n = (-1 : ℝ) ^ n * X ^ n := by rw [neg_eq_neg_one_mul, mul_pow]
    have hsqn : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    have h1 : |(-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * p.eval (-X) -
        (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n| <
        (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n := by
      have heq : (-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * p.eval (-X) -
          (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n =
          (-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * (p.eval (-X) - Real.sin ((n : ℝ) * θ) * (-X) ^ n) := by
        rw [hneg_pow]; linear_combination (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n * hsqn
      rw [heq, abs_mul, abs_mul, hsm, hsn, one_mul, one_mul]
      have habs : |Real.sin ((n : ℝ) * θ)| = (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) := by
        rw [← abs_of_pos hlead_sign, abs_mul, hsm, one_mul]
      rw [← habs]; exact hd
    linarith only [(abs_lt.mp h1).1]
  -- Assemble the n + 1 strictly increasing points t : Fin (n + 1) → ℝ!
  have hcot_anti : StrictAnti (fun j : Fin (n - 1) => Real.cos (α j) / Real.sin (α j)) := by
    intro i j hij
    have hlt := hα_mono hij
    have hi_pos := Real.sin_pos_of_pos_of_lt_pi (hα_pos i) (hα_lt_pi i)
    have hj_pos := Real.sin_pos_of_pos_of_lt_pi (hα_pos j) (hα_lt_pi j)
    rw [div_lt_div_iff₀ hj_pos hi_pos]
    have hsub : Real.cos (α j) * Real.sin (α i) - Real.cos (α i) * Real.sin (α j) =
        -Real.sin (α j - α i) := by
      rw [Real.sin_sub]; ring
    have hdiff_pos : 0 < Real.sin (α j - α i) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα_pos i, hα_lt_pi j])
    linarith
  rcases lt_or_gt_of_ne hh_ne with hneg | hpos
  · -- h < 0: xpt is strictly INCREASING! Order: -X < xpt 0 < ... < xpt (n-2) < X
    let t : Fin (n + 1) → ℝ := fun i =>
      if h0 : i.val = 0 then -X
      else if hlast : i.val = n then X
      else xpt ⟨i.val - 1, by omega⟩
    have ht_mono : StrictMono t := by
      intro i j hij
      dsimp only [t]
      split_ifs with h1 h2 h3 h4 h5 h6
      · omega
      · linarith
      · have := hX_gt ⟨j.val - 1, by omega⟩; linarith [(abs_lt.mp this).1]
      · omega
      · omega
      · omega
      · omega
      · have := hX_gt ⟨i.val - 1, by omega⟩; linarith [(abs_lt.mp this).2]
      · dsimp only [xpt]
        exact mul_lt_mul_of_neg_left (hcot_anti (show (⟨i.val - 1, by omega⟩ : Fin (n - 1)) <
          ⟨j.val - 1, by omega⟩ by change i.val - 1 < j.val - 1; omega)) hneg
    apply real_poly_n_roots_of_sign_changes hn p hp_deg t ht_mono
    intro i
    -- Sign at t i is (-1)^(m₀ + n + i)!!
    have hts : ∀ r : Fin (n + 1), 0 < (-1 : ℝ) ^ (m₀ + (n : ℤ) + (r : ℤ)) * p.eval (t r) := by
      intro r
      dsimp only [t]
      split_ifs with h0 hlast
      · rw [h0]; simp only [Nat.cast_zero, add_zero]
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
        exact hp_negX
      · rw [hlast]
        have heven : (-1 : ℝ) ^ (m₀ + (n : ℤ) + (n : ℤ)) = (-1 : ℝ) ^ m₀ := by
          rw [show m₀ + (n : ℤ) + (n : ℤ) = m₀ + (2 : ℤ) * (n : ℤ) by ring,
            zpow_add₀ (by norm_num), zpow_mul]
          norm_num
        rw [heven]; exact hp_posX
      · have hx := hxpt_sign ⟨r.val - 1, by omega⟩
        rw [if_pos hneg] at hx
        have heq : (-1 : ℝ) ^ (m₀ + (n : ℤ) + (r : ℤ)) =
            (-1 : ℝ) ^ n * (-1 : ℝ) ^ (m₀ + 1 + ((r.val - 1 : ℕ) : ℤ)) := by
          rw [← zpow_natCast (-1 : ℝ) n, ← zpow_add₀ (by norm_num)]
          congr 1; omega
        rw [heq]; exact hx
    have h1 := hts i.castSucc
    have h2 := hts i.succ
    have hflip : (-1 : ℝ) ^ (m₀ + (n : ℤ) + (i.succ : ℤ)) =
        -((-1 : ℝ) ^ (m₀ + (n : ℤ) + (i.castSucc : ℤ))) := by
      have : (m₀ + (n : ℤ) + (i.succ : ℤ)) = (m₀ + (n : ℤ) + (i.castSucc : ℤ)) + 1 := by
        simp; ring
      rw [this, zpow_add_one₀ (by norm_num)]; ring
    rw [hflip] at h2
    have hsq : ((-1 : ℝ) ^ (m₀ + (n : ℤ) + (i.castSucc : ℤ))) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    nlinarith
  · -- h > 0: xpt is strictly DECREASING! Order: -X < xpt (n-2) < ... < xpt 0 < X
    let t : Fin (n + 1) → ℝ := fun i =>
      if h0 : i.val = 0 then -X
      else if hlast : i.val = n then X
      else xpt ⟨n - 1 - i.val, by omega⟩
    have ht_mono : StrictMono t := by
      intro i j hij
      dsimp only [t]
      split_ifs with h1 h2 h3 h4 h5 h6
      · omega
      · linarith
      · have := hX_gt ⟨n - 1 - j.val, by omega⟩; linarith [(abs_lt.mp this).1]
      · omega
      · omega
      · omega
      · omega
      · have := hX_gt ⟨n - 1 - i.val, by omega⟩; linarith [(abs_lt.mp this).2]
      · dsimp only [xpt]
        exact mul_lt_mul_of_pos_left (hcot_anti (show (⟨n - 1 - j.val, by omega⟩ : Fin (n - 1)) <
          ⟨n - 1 - i.val, by omega⟩ by change n - 1 - j.val < n - 1 - i.val; omega)) hpos
    apply real_poly_n_roots_of_sign_changes hn p hp_deg t ht_mono
    intro i
    have hts : ∀ r : Fin (n + 1), 0 < (-1 : ℝ) ^ (m₀ + (n : ℤ) - (r : ℤ)) * p.eval (t r) := by
      intro r
      dsimp only [t]
      split_ifs with h0 hlast
      · rw [h0]; simp only [Nat.cast_zero, sub_zero]
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
        exact hp_negX
      · rw [hlast]; simp only [add_sub_cancel_right]
        exact hp_posX
      · have hx := hxpt_sign ⟨n - 1 - r.val, by omega⟩
        rw [if_neg (not_lt.mpr hpos.le), pow_zero, one_mul] at hx
        have heq : (-1 : ℝ) ^ (m₀ + (n : ℤ) - (r : ℤ)) =
            (-1 : ℝ) ^ (m₀ + 1 + ((n - 1 - r.val : ℕ) : ℤ)) := by
          congr 1; omega
        rw [heq]; exact hx
    have h1 := hts i.castSucc
    have h2 := hts i.succ
    have hflip : (-1 : ℝ) ^ (m₀ + (n : ℤ) - (i.succ : ℤ)) =
        -((-1 : ℝ) ^ (m₀ + (n : ℤ) - (i.castSucc : ℤ))) := by
      have : (m₀ + (n : ℤ) - (i.castSucc : ℤ)) = (m₀ + (n : ℤ) - (i.succ : ℤ)) + 1 := by
        simp; ring
      rw [this, zpow_add_one₀ (by norm_num)]; ring
    rw [hflip] at h2
    have hsq : ((-1 : ℝ) ^ (m₀ + (n : ℤ) - (i.castSucc : ℤ))) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    nlinarith

/-- Borel measurability of root count `y ↦ ({x : ℝ | F y x = 0}).ncard` for continuous `F`
whose zero sets are finite of size `≤ n` (away from a null set, or everywhere on `U`). -/
lemma measurableSet_ncard_ge {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Y → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) (m : ℕ) :
    MeasurableSet {y : Y | ∃ x : Fin m → ℝ, Function.Injective x ∧ ∀ i, F y (x i) = 0} := by
  have heq : {y : Y | ∃ x : Fin m → ℝ, Function.Injective x ∧ ∀ i, F y (x i) = 0} =
      ⋃ (M : ℕ) (q : ℕ), {y : Y | ∃ x : Fin m → ℝ,
        (∀ i, x i ∈ Set.Icc (-(M : ℝ)) (M : ℝ)) ∧
        (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |x i - x j|) ∧
        ∀ i, F y (x i) = 0} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hinj, hx0⟩
      -- Choose M ≥ max |x i| and q large enough that 1/(q+1) ≤ min_{i≠j} |x i - x j|
      obtain ⟨M, hM⟩ := exists_nat_gt (∑ i : Fin m, |x i|)
      have hmin : ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin m, i ≠ j → δ ≤ |x i - x j| := by
        by_cases hemp : (Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2)).Nonempty
        · obtain ⟨p₀, hp₀, hminp⟩ := Finset.exists_min_image _ (fun p : Fin m × Fin m => |x p.1 - x p.2|) hemp
          have hpne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
          refine ⟨|x p₀.1 - x p₀.2|, abs_pos.mpr (sub_ne_zero.mpr fun h => hpne (hinj h)), ?_⟩
          intro i j hij
          exact hminp (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
        · refine ⟨1, zero_lt_one, fun i j hij => absurd ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩ hemp⟩
      obtain ⟨δ, hδpos, hδ⟩ := hmin
      obtain ⟨q, hq⟩ := exists_nat_gt (1 / δ)
      refine ⟨M, q, x, fun i => ?_, fun i j hij => ?_, hx0⟩
      · have hle : |x i| ≤ ∑ k : Fin m, |x k| :=
          Finset.single_le_sum (f := fun k => |x k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        have habs : |x i| ≤ (M : ℝ) := le_trans hle hM.le
        exact abs_le.mp habs
      · have h1 : 1 / ((q : ℝ) + 1) ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          have h2 : 1 < (q : ℝ) * δ := (div_lt_iff₀ hδpos).mp hq
          nlinarith
        exact h1.trans (hδ i j hij)
    · rintro ⟨M, q, x, _, hsep, hx0⟩
      refine ⟨x, fun i j hij => ?_, hx0⟩
      by_contra hne
      have h1 := hsep i j hne
      rw [hij, sub_self, abs_zero] at h1
      have h2 : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
      linarith
  rw [heq]
  refine MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun q => ?_
  apply IsClosed.measurableSet
  -- Projection of a closed subset of Y × K onto Y where K = (Icc (-M) M)^m is compact!
  let K : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-(M : ℝ)) (M : ℝ)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let Cset : Set (Y × (Fin m → ℝ)) :=
    {p | p.2 ∈ K ∧ (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |p.2 i - p.2 j|) ∧
      ∀ i : Fin m, F p.1 (p.2 i) = 0}
  have hC_closed : IsClosed Cset := by
    have h1 : IsClosed {p : Y × (Fin m → ℝ) | p.2 ∈ K} :=
      hK.isClosed.preimage continuous_snd
    have h2 : IsClosed {p : Y × (Fin m → ℝ) | ∀ i j : Fin m, i ≠ j →
        (1 : ℝ) / ((q : ℝ) + 1) ≤ |p.2 i - p.2 j|} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const
        (((continuous_apply i).comp continuous_snd).sub ((continuous_apply j).comp continuous_snd)).abs
    have h3 : IsClosed {p : Y × (Fin m → ℝ) | ∀ i : Fin m, F p.1 (p.2 i) = 0} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => ?_
      exact isClosed_eq (hF.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
        continuous_const
    exact h1.inter (h2.inter h3)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let emb : Y × K → Y × (Fin m → ℝ) := fun p => (p.1, p.2.1)
  have hemb_cont : Continuous emb :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hS_closed : IsClosed (emb ⁻¹' Cset) := hC_closed.preimage hemb_cont
  have hproj : {y : Y | ∃ x : Fin m → ℝ,
      (∀ i, x i ∈ Set.Icc (-(M : ℝ)) (M : ℝ)) ∧
      (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |x i - x j|) ∧
      ∀ i, F y (x i) = 0} = Prod.fst '' (emb ⁻¹' Cset) := by
    ext y
    constructor
    · rintro ⟨x, h1, h2, h3⟩
      have hxK : x ∈ K := fun i _ => h1 i
      exact ⟨(y, ⟨x, hxK⟩), ⟨hxK, h2, h3⟩, rfl⟩
    · rintro ⟨⟨y', ⟨x, hxK⟩⟩, ⟨_, h2, h3⟩, hfst⟩
      dsimp at hfst; subst hfst
      exact ⟨x, fun i => hxK i (Set.mem_univ i), h2, h3⟩
  rw [hproj]
  exact isClosedMap_fst_of_compactSpace _ hS_closed



/- Section 3: Phase-Drop Integral Average -/

noncomputable def phaseDrop1 (s θ h : ℝ) (ξ : ℂ) : ℝ :=
  let w := Complex.exp (-(θ : ℂ) * Complex.I) * ξ
  if h = w.im then 1
  else (Real.arctan ((s - w.re) / (h - w.im)) + Real.arctan ((s + w.re) / (h - w.im))) / Real.pi

lemma phaseDrop1_le_one (s θ h : ℝ) (ξ : ℂ) : phaseDrop1 s θ h ξ ≤ 1 := by
  unfold phaseDrop1
  dsimp only
  split_ifs
  · exact le_rfl
  · have h1 := Real.arctan_lt_pi_div_two ((s - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).re) /
      (h - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im))
    have h2 := Real.arctan_lt_pi_div_two ((s + (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).re) /
      (h - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im))
    rw [div_le_one Real.pi_pos]
    linarith

lemma phaseDrop1_ge_neg_one (s θ h : ℝ) (ξ : ℂ) : -1 ≤ phaseDrop1 s θ h ξ := by
  unfold phaseDrop1
  dsimp only
  split_ifs
  · norm_num
  · have h1 := Real.neg_pi_div_two_lt_arctan ((s - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).re) /
      (h - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im))
    have h2 := Real.neg_pi_div_two_lt_arctan ((s + (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).re) /
      (h - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im))
    rw [le_div_iff₀ Real.pi_pos]
    linarith

lemma phaseDrop1_measurable (s : ℝ) (ξ : ℂ) :
    Measurable (fun p : ℝ × ℝ => phaseDrop1 s p.1 p.2 ξ) := by
  unfold phaseDrop1
  have hw_cont : Continuous (fun p : ℝ × ℝ => Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ) := by
    fun_prop
  have hre : Measurable (fun p : ℝ × ℝ => (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ).re) :=
    (Complex.continuous_re.comp hw_cont).measurable
  have him : Measurable (fun p : ℝ × ℝ => (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ).im) :=
    (Complex.continuous_im.comp hw_cont).measurable
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 = (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ).im} :=
    (isClosed_eq continuous_snd (Complex.continuous_im.comp hw_cont)).measurableSet
  refine Measurable.ite hset measurable_const ?_
  have hd : Measurable (fun p : ℝ × ℝ => p.2 - (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ).im) :=
    measurable_snd.sub him
  have h1 : Measurable (fun p : ℝ × ℝ => Real.arctan ((s - (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ).re) /
      (p.2 - (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ).im))) :=
    Real.continuous_arctan.measurable.comp ((measurable_const.sub hre).div hd)
  have h2 : Measurable (fun p : ℝ × ℝ => Real.arctan ((s + (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ).re) /
      (p.2 - (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ).im))) :=
    Real.continuous_arctan.measurable.comp ((measurable_const.add hre).div hd)
  exact (h1.add h2).div_const Real.pi

lemma integral_poisson_Ioo {s a d : ℝ} (hs : 0 < s) (hd : d ≠ 0) :
    ∫ x in Set.Ioo (-s) s, d / ((x - a) ^ 2 + d ^ 2) =
      Real.arctan ((s - a) / d) + Real.arctan ((s + a) / d) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have hderiv : ∀ x ∈ Set.uIcc (-s) s,
      HasDerivAt (fun t => Real.arctan ((t - a) / d)) (d / ((x - a) ^ 2 + d ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => (t - a) / d) (1 / d) x := by
      simpa using ((hasDerivAt_id x).sub_const a).div_const d
    have h2 := h1.arctan
    convert h2 using 1
    have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
    have hpos : (x - a) ^ 2 + d ^ 2 ≠ 0 := by positivity
    field_simp [hd, hpos]
    ring
  have hcont : ContinuousOn (fun x => d / ((x - a) ^ 2 + d ^ 2)) (Set.uIcc (-s) s) := by
    refine Continuous.continuousOn ?_
    refine continuous_const.div (by fun_prop) fun x => ?_
    have : 0 < d ^ 2 := sq_pos_of_ne_zero hd
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  have hneg : (-s - a) / d = -((s + a) / d) := by ring
  rw [hneg, Real.arctan_neg, sub_neg_eq_add]

lemma phaseDrop1_eq_integral {s θ h : ℝ} (hs : 0 < s) (ξ : ℂ)
    (hne : h ≠ (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im) :
    phaseDrop1 s θ h ξ =
      (1 / Real.pi) * ∫ x in Set.Ioo (-s) s,
        (h - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im) /
          ((x - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).re) ^ 2 +
           (h - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im) ^ 2) := by
  unfold phaseDrop1
  simp only [hne, ↓reduceIte]
  rw [integral_poisson_Ioo hs (sub_ne_zero.mpr hne)]
  ring

lemma integral_exp_int_mul_I {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) = 0 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hkI : (k : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) / ((k : ℂ) * Complex.I))
        (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => (k : ℂ) * (t : ℂ) * Complex.I) ((k : ℂ) * Complex.I) θ := by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
      simpa [mul_assoc, mul_comm] using (h0.const_mul (k : ℂ)).mul_const Complex.I
    have h2 := (h1.cexp).div_const ((k : ℂ) * Complex.I)
    simpa [mul_div_cancel_right₀ _ hkI] using h2
  have hcont : Continuous (fun t : ℝ => Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hexp : Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I) = 1 := by
    have : (k : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  push_cast
  rw [hexp]
  simp

lemma circular_mean_cauchy_kernel {z ξ : ℂ} (hne : ‖z‖ ≠ ‖ξ‖) :
    (1 / (2 * Real.pi) : ℂ) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      (z - Complex.exp (-(θ : ℂ) * Complex.I) * ξ)⁻¹ =
    if ‖ξ‖ < ‖z‖ then z⁻¹ else 0 := by
  have hpi2 : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [if_neg (not_lt.mpr hlt.le)]
    have hξ0 : ξ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hlt; exact not_lt.mpr (norm_nonneg z) hlt
    have hq_lt : ‖z / ξ‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hξ0)]
      exact hlt
    let f : ℕ → ℝ → ℂ := fun n θ => (-ξ⁻¹ * (z / ξ) ^ n) * Complex.exp (((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)
    have hsum : ∀ θ : ℝ, HasSum (fun n => f n θ) (z - Complex.exp (-(θ : ℂ) * Complex.I) * ξ)⁻¹ := by
      intro θ
      have hnorm : ‖(z / ξ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hq_lt
      have hgeom := hasSum_geometric_of_norm_lt_one hnorm
      have hmul := hgeom.mul_left (-ξ⁻¹ * Complex.exp ((θ : ℂ) * Complex.I))
      have heq_fn : (fun n : ℕ => (-ξ⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((z / ξ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n) = fun n => f n θ := by
        ext n
        simp only [f, mul_pow, ← Complex.exp_nat_mul]
        have hexp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) =
            Complex.exp (((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc (-ξ⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)) * ((z / ξ) ^ n * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)))
            = (-ξ⁻¹ * (z / ξ) ^ n) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))) := by ring
          _ = (-ξ⁻¹ * (z / ξ) ^ n) * Complex.exp (((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by rw [hexp]
      have hval : -ξ⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) * (1 - z / ξ * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
          (z - Complex.exp (-(θ : ℂ) * Complex.I) * ξ)⁻¹ := by
        have hexp0 : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add]; simp
        have h1 : z - Complex.exp (-(θ : ℂ) * Complex.I) * ξ =
            (-Complex.exp (-(θ : ℂ) * Complex.I) * ξ) * (1 - (z / ξ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          have : Complex.exp (-(θ : ℂ) * Complex.I) * ξ * ((z / ξ) * Complex.exp ((θ : ℂ) * Complex.I)) = z := by
            calc Complex.exp (-(θ : ℂ) * Complex.I) * ξ * ((z / ξ) * Complex.exp ((θ : ℂ) * Complex.I))
                = (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) * (ξ * (z / ξ)) := by ring
              _ = 1 * z := by rw [hexp0, mul_div_cancel₀ _ hξ0]
              _ = z := one_mul z
          linear_combination -this
        have hinv_exp : (Complex.exp (-(θ : ℂ) * Complex.I))⁻¹ = Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [← Complex.exp_neg]; congr 1; ring
        rw [h1, mul_inv, mul_inv, inv_neg, hinv_exp]
        ring
      rwa [heq_fn, hval] at hmul
    have htsum : (fun θ : ℝ => (z - Complex.exp (-(θ : ℂ) * Complex.I) * ξ)⁻¹) =
        fun θ => ∑' n, f n θ := by
      ext θ; exact (hsum θ).tsum_eq.symm
    rw [htsum]
    have hint_tsum : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∑' n, f n θ =
        ∑' n, ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), f n θ := by
      refine MeasureTheory.integral_tsum (fun n => ?_) ?_
      · exact (Continuous.aestronglyMeasurable (by unfold f; fun_prop))
      · refine ne_of_lt ?_
        have hbd : ∀ n : ℕ, ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f n θ‖ₑ ≤
            ENNReal.ofReal (2 * Real.pi * ‖ξ‖⁻¹ * ‖z / ξ‖ ^ n) := by
          intro n
          have hnorm_eq : ∀ θ : ℝ, ‖f n θ‖ = ‖ξ‖⁻¹ * ‖z / ξ‖ ^ n := by
            intro θ
            simp only [f, norm_mul, norm_neg, norm_inv, norm_pow]
            have : Complex.exp (((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) =
                Complex.exp ((((n + 1 : ℕ) * θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
          simp_rw [← ofReal_norm, hnorm_eq]
          rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
          apply le_of_eq; congr 1; ring
        refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hbd) ?_
        have hsumm : Summable (fun n : ℕ => 2 * Real.pi * ‖ξ‖⁻¹ * ‖z / ξ‖ ^ n) :=
          (summable_geometric_of_lt_one (norm_nonneg _) hq_lt).mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm]
        exact ENNReal.ofReal_lt_top
    rw [hint_tsum]
    have hterm0 : ∀ n : ℕ, ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), f n θ = 0 := by
      intro n
      dsimp only [f]
      rw [MeasureTheory.integral_const_mul]
      have h0 := integral_exp_int_mul_I (k := (n + 1 : ℤ)) (by omega)
      have heq : (fun θ : ℝ => Complex.exp (((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) =
          (fun θ : ℝ => Complex.exp ((((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I))) := by
        ext θ; push_cast; ring_nf
      rw [heq, h0, mul_zero]
    simp [hterm0]
  · rw [if_pos hgt]
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hgt; exact not_lt.mpr (norm_nonneg ξ) hgt
    have hq_lt : ‖ξ / z‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hz0)]
      exact hgt
    let f : ℕ → ℝ → ℂ := fun n θ => (z⁻¹ * (ξ / z) ^ n) * Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
    have hsum : ∀ θ : ℝ, HasSum (fun n => f n θ) (z - Complex.exp (-(θ : ℂ) * Complex.I) * ξ)⁻¹ := by
      intro θ
      have hnorm : ‖(ξ / z) * Complex.exp (-(θ : ℂ) * Complex.I)‖ < 1 := by
        rw [norm_mul]
        have : Complex.exp (-(θ : ℂ) * Complex.I) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hq_lt
      have hgeom := hasSum_geometric_of_norm_lt_one hnorm
      have hmul := hgeom.mul_left z⁻¹
      have heq_fn : (fun n : ℕ => z⁻¹ * ((ξ / z) * Complex.exp (-(θ : ℂ) * Complex.I)) ^ n) = fun n => f n θ := by
        ext n
        simp only [f, mul_pow, ← Complex.exp_nat_mul]
        have hexp : Complex.exp ((n : ℂ) * (-(θ : ℂ) * Complex.I)) =
            Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
          congr 1; push_cast; ring
        rw [hexp]; ring
      have hval : z⁻¹ * (1 - ξ / z * Complex.exp (-(θ : ℂ) * Complex.I))⁻¹ =
          (z - Complex.exp (-(θ : ℂ) * Complex.I) * ξ)⁻¹ := by
        have h1 : z - Complex.exp (-(θ : ℂ) * Complex.I) * ξ =
            z * (1 - (ξ / z) * Complex.exp (-(θ : ℂ) * Complex.I)) := by
          rw [mul_sub, mul_one]
          congr 1
          calc Complex.exp (-(θ : ℂ) * Complex.I) * ξ
              = ξ * Complex.exp (-(θ : ℂ) * Complex.I) := mul_comm _ _
            _ = (z * (ξ / z)) * Complex.exp (-(θ : ℂ) * Complex.I) := by rw [mul_div_cancel₀ _ hz0]
            _ = z * (ξ / z * Complex.exp (-(θ : ℂ) * Complex.I)) := by ring
        rw [h1, mul_inv]
      rwa [heq_fn, hval] at hmul
    have htsum : (fun θ : ℝ => (z - Complex.exp (-(θ : ℂ) * Complex.I) * ξ)⁻¹) =
        fun θ => ∑' n, f n θ := by
      ext θ; exact (hsum θ).tsum_eq.symm
    rw [htsum]
    have hint_tsum : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∑' n, f n θ =
        ∑' n, ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), f n θ := by
      refine MeasureTheory.integral_tsum (fun n => ?_) ?_
      · exact (Continuous.aestronglyMeasurable (by unfold f; fun_prop))
      · refine ne_of_lt ?_
        have hbd : ∀ n : ℕ, ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f n θ‖ₑ ≤
            ENNReal.ofReal (2 * Real.pi * ‖z‖⁻¹ * ‖ξ / z‖ ^ n) := by
          intro n
          have hnorm_eq : ∀ θ : ℝ, ‖f n θ‖ = ‖z‖⁻¹ * ‖ξ / z‖ ^ n := by
            intro θ
            simp only [f, norm_mul, norm_inv, norm_pow]
            have : Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
                Complex.exp (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
          simp_rw [← ofReal_norm, hnorm_eq]
          rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
          apply le_of_eq; congr 1; ring
        refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hbd) ?_
        have hsumm : Summable (fun n : ℕ => 2 * Real.pi * ‖z‖⁻¹ * ‖ξ / z‖ ^ n) :=
          (summable_geometric_of_lt_one (norm_nonneg _) hq_lt).mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm]
        exact ENNReal.ofReal_lt_top
    rw [hint_tsum]
    have hterm_eq : ∀ n : ℕ, ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), f n θ =
        if n = 0 then ((2 * Real.pi : ℝ) : ℂ) * z⁻¹ else 0 := by
      intro n
      by_cases hn0 : n = 0
      · subst hn0
        have hf0 : (fun θ : ℝ => f 0 θ) = fun _ => z⁻¹ := by
          ext θ; simp [f]
        rw [if_pos rfl, hf0, MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioo,
          sub_zero, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        simp [Complex.real_smul]
      · rw [if_neg hn0]
        dsimp only [f]
        rw [MeasureTheory.integral_const_mul]
        have h0 := integral_exp_int_mul_I (k := -(n : ℤ)) (by omega)
        have heq : (fun θ : ℝ => Complex.exp ((-(n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
            (fun θ : ℝ => Complex.exp (((-(n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
          ext θ; simp [Int.cast_neg]
        rw [heq, h0, mul_zero]
    simp_rw [hterm_eq, tsum_ite_eq]
    push_cast
    field_simp [hpi2]

lemma circular_mean_im_kernel {x h : ℝ} (ξ : ℂ) (hne : x ^ 2 + h ^ 2 ≠ ‖ξ‖ ^ 2) :
    (1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      (h - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im) /
        ((x - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).re) ^ 2 +
         (h - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im) ^ 2) =
    if ‖ξ‖ ^ 2 < x ^ 2 + h ^ 2 then h / (x ^ 2 + h ^ 2) else 0 := by
  let z : ℂ := (x : ℂ) + (h : ℂ) * Complex.I
  have hznorm : ‖z‖ ^ 2 = x ^ 2 + h ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z]; ring
  have hne' : ‖z‖ ≠ ‖ξ‖ := by
    intro heq; apply hne; rw [← hznorm, heq]
  have hcm := circular_mean_cauchy_kernel (z := z) (ξ := ξ) hne'
  have hint_im : IntegrableOn (fun θ : ℝ => (z - Complex.exp (-(θ : ℂ) * Complex.I) * ξ)⁻¹)
      (Set.Ioo (0 : ℝ) (2 * Real.pi)) volume := by
    have hcont : ContinuousOn (fun θ : ℝ => (z - Complex.exp (-(θ : ℂ) * Complex.I) * ξ)⁻¹)
        (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      refine Continuous.continuousOn ?_
      refine Continuous.inv₀ (by fun_prop) fun θ => ?_
      intro h0
      have hz_eq : z = Complex.exp (-(θ : ℂ) * Complex.I) * ξ := sub_eq_zero.mp h0
      apply hne'
      rw [hz_eq, norm_mul]
      have : Complex.exp (-(θ : ℂ) * Complex.I) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have him_eq := congrArg (fun c : ℂ => -c.im) hcm
  have hlhs : -(((1 / (2 * Real.pi) : ℂ) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      (z - Complex.exp (-(θ : ℂ) * Complex.I) * ξ)⁻¹).im) =
      (1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        (h - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im) /
          ((x - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).re) ^ 2 +
           (h - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im) ^ 2) := by
    have hc : ((1 / (2 * Real.pi) : ℂ) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        (z - Complex.exp (-(θ : ℂ) * Complex.I) * ξ)⁻¹).im =
        (1 / (2 * Real.pi)) * (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (z - Complex.exp (-(θ : ℂ) * Complex.I) * ξ)⁻¹).im := by
      have : (1 / (2 * Real.pi) : ℂ) = (((1 / (2 * Real.pi) : ℝ) : ℂ)) := by push_cast; rfl
      rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [hc, ← mul_neg]
    congr 1
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_im,
      ← MeasureTheory.integral_neg]
    congr 1; ext θ
    simp only [Complex.imCLM_apply, Complex.inv_im, Complex.normSq_apply, neg_div, neg_neg,
      Complex.sub_re, Complex.sub_im, z, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [hlhs] at him_eq
  rw [him_eq]
  have hiff : ‖ξ‖ < ‖z‖ ↔ ‖ξ‖ ^ 2 < x ^ 2 + h ^ 2 := by
    rw [← hznorm]
    exact (sq_lt_sq₀ (norm_nonneg ξ) (norm_nonneg z)).symm
  by_cases hlt : ‖ξ‖ < ‖z‖
  · rw [if_pos hlt, if_pos (hiff.mp hlt)]
    simp only [Complex.inv_im, Complex.normSq_apply, neg_div, neg_neg, z,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  · rw [if_neg hlt, if_neg (mt hiff.mpr hlt)]
    simp

lemma finite_im_eq_const {h : ℝ} (hh : 0 < h) (ξ : ℂ) :
    {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im = h}.Finite := by
  by_cases hξ : ξ = 0
  · subst hξ
    have : {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | (Complex.exp (-(θ : ℂ) * Complex.I) * 0).im = h} = ∅ := by
      ext θ; simp [hh.ne]
    rw [this]; exact Set.finite_empty
  · let p : ℂ[X] := C (star ξ) * X ^ 2 + C (2 * Complex.I * (h : ℂ)) * X - C ξ
    have hp0 : p ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun q : ℂ[X] => q.coeff 0) h0
      simp [p] at hc0
      exact hξ hc0
    have hsub : Set.InjOn (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) (Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      rw [Complex.exp_eq_exp_iff_exists_int] at heq
      obtain ⟨k, hk⟩ := heq
      have him := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
      have hre : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by linarith
      have hk0 : k = 0 := by
        have hlt1 : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [hθ₁.1, hθ₂.2]
        have hlt2 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hθ₁.2, hθ₂.1]
        have h1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
        have h2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have h1z : (-1 : ℤ) < k := by exact_mod_cast h1
        have h2z : k < (1 : ℤ) := by exact_mod_cast h2
        omega
      rw [hk0] at hre; simp at hre; exact hre
    refine Set.Finite.of_finite_image ?_ (hsub.mono fun θ hθ => hθ.1)
    refine (p.roots.toFinset.finite_toSet).subset ?_
    rintro u ⟨θ, ⟨_, him⟩, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot]
    have hconj : star (Complex.exp (-(θ : ℂ) * Complex.I)) = Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp
    have hprod : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have him2 : (Complex.exp (-(θ : ℂ) * Complex.I) * ξ) - star (Complex.exp (-(θ : ℂ) * Complex.I) * ξ) =
        2 * Complex.I * (h : ℂ) := by
      rw [Complex.star_def, Complex.sub_conj, him]; push_cast; ring
    rw [star_mul', hconj] at him2
    have hmul := congrArg (fun c : ℂ => -Complex.exp ((θ : ℂ) * Complex.I) * c) him2
    simp only [p, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination hmul + ξ * hprod

lemma phaseDrop1_avg_theta {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (ξ : ℂ) :
    (1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), phaseDrop1 s θ h ξ =
    (1 / Real.pi) * ∫ x in Set.Ioo (-s) s,
      if ‖ξ‖ ^ 2 < x ^ 2 + h ^ 2 then h / (x ^ 2 + h ^ 2) else 0 := by
  let K : ℝ → ℝ → ℝ := fun θ x =>
    (h - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im) /
      ((x - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).re) ^ 2 +
       (h - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im) ^ 2)
  have hbad_null : volume {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
      (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im = h} = 0 :=
    (finite_im_eq_const hh ξ).measure_zero _
  have hK_meas : Measurable (Function.uncurry K) := by
    unfold Function.uncurry K
    have hw : Continuous (fun p : ℝ × ℝ => Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ) := by fun_prop
    have hre : Measurable (fun p : ℝ × ℝ => (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ).re) :=
      (Complex.continuous_re.comp hw).measurable
    have him : Measurable (fun p : ℝ × ℝ => (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ).im) :=
      (Complex.continuous_im.comp hw).measurable
    exact (measurable_const.sub him).div (((measurable_snd.sub hre).pow_const 2).add ((measurable_const.sub him).pow_const 2))
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Set.Ioo (-s) s))) := by
    rw [MeasureTheory.integrable_prod_iff hK_meas.aestronglyMeasurable]
    have hae_θ : ∀ᵐ (θ : ℝ) ∂(volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))),
        h ≠ (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
      have hsub : {θ : ℝ | ¬(θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) → h ≠ (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im)} ⊆
          {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im = h} := by
        intro θ hθ; simp only [Set.mem_ofPred_eq, Classical.not_imp, not_ne_iff] at hθ; exact ⟨hθ.1, hθ.2.symm⟩
      exact measure_mono_null hsub hbad_null
    have hrow : ∀ θ : ℝ, h ≠ (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im →
        Integrable (K θ) (volume.restrict (Set.Ioo (-s) s)) ∧
        ∫ x in Set.Ioo (-s) s, ‖K θ x‖ ≤ Real.pi := by
      intro θ hne
      set a := (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).re
      set d := h - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im
      have hd : d ≠ 0 := sub_ne_zero.mpr hne
      have hcont : ContinuousOn (K θ) (Set.Icc (-s) s) := by
        refine Continuous.continuousOn ?_
        refine continuous_const.div (by fun_prop) fun x => ?_
        have : 0 < d ^ 2 := sq_pos_of_ne_zero hd
        positivity
      have hint : Integrable (K θ) (volume.restrict (Set.Ioo (-s) s)) :=
        (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      refine ⟨hint, ?_⟩
      have habs : ∀ x, ‖K θ x‖ = |d| / ((x - a) ^ 2 + |d| ^ 2) := by
        intro x
        simp only [K, Real.norm_eq_abs, abs_div]
        rw [abs_of_pos (by have : 0 < d ^ 2 := sq_pos_of_ne_zero hd; positivity : 0 < (x - a) ^ 2 + d ^ 2),
          sq_abs]
      simp_rw [habs]
      rw [integral_poisson_Ioo hs (abs_ne_zero.mpr hd)]
      have h1 := Real.arctan_lt_pi_div_two ((s - a) / |d|)
      have h2 := Real.arctan_lt_pi_div_two ((s + a) / |d|)
      linarith
    refine ⟨hae_θ.mono fun θ hne => (hrow θ hne).1, ?_⟩
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := Real.pi)) ?_ ?_
    · exact hK_meas.norm.aestronglyMeasurable.integral_prod_right'
    · exact hae_θ.mono fun θ hne => by
        rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
        exact (hrow θ hne).2
  have hphase_ae : (fun θ => phaseDrop1 s θ h ξ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))]
      fun θ => (1 / Real.pi) * ∫ x in Set.Ioo (-s) s, K θ x := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    have hsub : {θ : ℝ | ¬(θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) →
        phaseDrop1 s θ h ξ = (1 / Real.pi) * ∫ x in Set.Ioo (-s) s, K θ x)} ⊆
        {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | (Complex.exp (-(θ : ℂ) * Complex.I) * ξ).im = h} := by
      intro θ hθ
      simp only [Set.mem_ofPred_eq, Classical.not_imp] at hθ
      refine ⟨hθ.1, ?_⟩
      by_contra hne
      exact hθ.2 (phaseDrop1_eq_integral hs ξ (Ne.symm hne))
    exact measure_mono_null hsub hbad_null
  rw [MeasureTheory.integral_congr_ae hphase_ae, MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_integral_swap hK_int]
  have hx_ae : (fun x => (1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), K θ x) =ᵐ[volume.restrict (Set.Ioo (-s) s)]
      fun x => if ‖ξ‖ ^ 2 < x ^ 2 + h ^ 2 then h / (x ^ 2 + h ^ 2) else 0 := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    have hfin : {x : ℝ | x ^ 2 + h ^ 2 = ‖ξ‖ ^ 2}.Finite := by
      have hsub : {x : ℝ | x ^ 2 + h ^ 2 = ‖ξ‖ ^ 2} ⊆ {Real.sqrt (‖ξ‖ ^ 2 - h ^ 2), -Real.sqrt (‖ξ‖ ^ 2 - h ^ 2)} := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx
        have hx2 : x ^ 2 = ‖ξ‖ ^ 2 - h ^ 2 := by linarith
        have hnn : 0 ≤ ‖ξ‖ ^ 2 - h ^ 2 := by rw [← hx2]; positivity
        have hsq : x ^ 2 = (Real.sqrt (‖ξ‖ ^ 2 - h ^ 2)) ^ 2 := by rw [Real.sq_sqrt hnn, hx2]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
      exact (Set.toFinite _).subset hsub
    have hsub : {x : ℝ | ¬(x ∈ Set.Ioo (-s) s →
        (1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), K θ x =
        if ‖ξ‖ ^ 2 < x ^ 2 + h ^ 2 then h / (x ^ 2 + h ^ 2) else 0)} ⊆
        {x : ℝ | x ^ 2 + h ^ 2 = ‖ξ‖ ^ 2} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, Classical.not_imp] at hx
      by_contra hne
      exact hx.2 (circular_mean_im_kernel ξ hne)
    exact measure_mono_null hsub (hfin.measure_zero _)
  calc (1 / (2 * Real.pi)) * ((1 / Real.pi) * ∫ x in Set.Ioo (-s) s, ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), K θ x)
      = (1 / Real.pi) * ((1 / (2 * Real.pi)) * ∫ x in Set.Ioo (-s) s, ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), K θ x) := by ring
    _ = (1 / Real.pi) * ∫ x in Set.Ioo (-s) s, (1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), K θ x := by
        rw [← MeasureTheory.integral_const_mul]
    _ = (1 / Real.pi) * ∫ x in Set.Ioo (-s) s, if ‖ξ‖ ^ 2 < x ^ 2 + h ^ 2 then h / (x ^ 2 + h ^ 2) else 0 := by
        rw [MeasureTheory.integral_congr_ae hx_ae]

lemma integral_arctan_div_Ioo {s H : ℝ} (hs : 0 < s) (hH : 0 < H) :
    ∫ h in Set.Ioo (0 : ℝ) H, (2 / Real.pi) * Real.arctan (h / s) =
      H * ((2 * (H / s) * Real.arctan (H / s) - Real.log (1 + (H / s) ^ 2)) / (Real.pi * (H / s))) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hH.le]
  let F : ℝ → ℝ := fun h => (2 / Real.pi) * (h * Real.arctan (h / s) - (s / 2) * Real.log (1 + (h / s) ^ 2))
  have hderiv : ∀ h ∈ Set.uIcc (0 : ℝ) H, HasDerivAt F ((2 / Real.pi) * Real.arctan (h / s)) h := by
    intro h _
    have h1 : HasDerivAt (fun t => t / s) (1 / s) h := by simpa using (hasDerivAt_id h).div_const s
    have h2 := (hasDerivAt_id h).mul h1.arctan
    have h3 : HasDerivAt (fun t => 1 + (t / s) ^ 2) (2 * (h / s) * (1 / s)) h := by
      simpa [pow_one] using (h1.pow 2).const_add 1
    have hpos : 1 + (h / s) ^ 2 ≠ 0 := by positivity
    have h4 : HasDerivAt (fun t => (s / 2) * Real.log (1 + (t / s) ^ 2))
        ((s / 2) * (2 * (h / s) * (1 / s) / (1 + (h / s) ^ 2))) h :=
      (h3.log hpos).const_mul (s / 2)
    have h5 := (h2.sub h4).const_mul (2 / Real.pi)
    refine h5.congr_deriv ?_
    dsimp only [id]
    field_simp [hs.ne', hpos]
    ring
  have hcont : Continuous (fun h => (2 / Real.pi) * Real.arctan (h / s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [F, zero_div, Real.arctan_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
    Real.log_one, sub_self, sub_zero]
  have hHs : H / s ≠ 0 := div_ne_zero hH.ne' hs.ne'
  field_simp [Real.pi_pos.ne', hs.ne', hH.ne', hHs]

lemma integral_arccos_div_Ioo {b : ℝ} (hb : 0 < b) :
    ∫ h in Set.Ioo (0 : ℝ) b, (2 / Real.pi) * Real.arccos (h / b) = 2 * b / Real.pi := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le]
  let F : ℝ → ℝ := fun h => (2 / Real.pi) * (h * Real.arccos (h / b) - b * Real.sqrt (1 - (h / b) ^ 2))
  have hcontF : ContinuousOn F (Set.Icc 0 b) := by
    refine Continuous.continuousOn ?_
    unfold F; fun_prop
  have hderiv : ∀ h ∈ Set.Ioo (0 : ℝ) b, HasDerivAt F ((2 / Real.pi) * Real.arccos (h / b)) h := by
    intro h ⟨hh0, hhb⟩
    have hhb1 : h / b < 1 := (div_lt_one hb).mpr hhb
    have hhb0 : 0 < h / b := div_pos hh0 hb
    have hne1 : h / b ≠ 1 := hhb1.ne
    have hne_neg1 : h / b ≠ -1 := by linarith
    have h1 : HasDerivAt (fun t => t / b) (1 / b) h := by simpa using (hasDerivAt_id h).div_const b
    have h2 := (Real.hasDerivAt_arccos hne_neg1 hne1).comp h h1
    have h3 := (hasDerivAt_id h).mul h2
    have hpos : 0 < 1 - (h / b) ^ 2 := by nlinarith
    have h4 : HasDerivAt (fun t => 1 - (t / b) ^ 2) (-(2 * (h / b) * (1 / b))) h := by
      simpa [pow_one] using ((h1.pow 2).const_sub 1)
    have h5 : HasDerivAt (fun t => b * Real.sqrt (1 - (t / b) ^ 2))
        (b * (-(2 * (h / b) * (1 / b)) / (2 * Real.sqrt (1 - (h / b) ^ 2)))) h :=
      (h4.sqrt hpos.ne').const_mul b
    have h6 := (h3.sub h5).const_mul (2 / Real.pi)
    refine h6.congr_deriv ?_
    dsimp only [id, Function.comp_apply]
    have hsq_ne : Real.sqrt (1 - (h / b) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hb.ne', hsq_ne]
    ring
  have hint : IntervalIntegrable (fun h => (2 / Real.pi) * Real.arccos (h / b)) volume 0 b := by
    exact (Continuous.intervalIntegrable (by fun_prop) 0 b)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hcontF hderiv hint]
  simp only [F, div_self hb.ne', Real.arccos_one, mul_zero, one_pow, sub_self, Real.sqrt_zero,
    zero_div, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_one, mul_one]
  ring

lemma phaseDrop1_double_integral_le {s H : ℝ} (hs : 0 < s) (hH : 0 < H) (ξ : ℂ) :
    ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) H, (1 - phaseDrop1 s θ h ξ) ≤
      2 * Real.pi * H * ((2 * (H / s) * Real.arctan (H / s) - Real.log (1 + (H / s) ^ 2)) /
        (Real.pi * (H / s))) + 4 * ‖ξ‖ := by
  have hfin1 : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hfin2 : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) H)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hint_prod : Integrable (fun p : ℝ × ℝ => 1 - phaseDrop1 s p.1 p.2 ξ)
      ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Set.Ioo (0 : ℝ) H))) := by
    have hmeas : Measurable (fun p : ℝ × ℝ => 1 - phaseDrop1 s p.1 p.2 ξ) :=
      measurable_const.sub (phaseDrop1_measurable s ξ)
    refine Integrable.of_bound hmeas.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h1 := phaseDrop1_le_one s p.1 p.2 ξ
    have h2 := phaseDrop1_ge_neg_one s p.1 p.2 ξ
    constructor <;> linarith
  rw [MeasureTheory.integral_integral_swap hint_prod]
  let g : ℝ → ℝ := fun h =>
    2 * Real.pi * ((2 / Real.pi) * Real.arctan (h / s) +
      if h < ‖ξ‖ then (2 / Real.pi) * Real.arccos (h / ‖ξ‖) else 0)
  have hpoint : ∀ h ∈ Set.Ioo (0 : ℝ) H,
      ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), (1 - phaseDrop1 s θ h ξ) ≤ g h := by
    intro h ⟨hh0, _⟩
    have hint_θ : IntegrableOn (fun θ => phaseDrop1 s θ h ξ) (Set.Ioo (0 : ℝ) (2 * Real.pi)) volume := by
      have hm : Measurable (fun θ => phaseDrop1 s θ h ξ) :=
        (phaseDrop1_measurable s ξ).comp (measurable_id.prodMk measurable_const)
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun θ => ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨phaseDrop1_ge_neg_one s θ h ξ, phaseDrop1_le_one s θ h ξ⟩
    rw [MeasureTheory.integral_sub (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)) hint_θ,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have havg := phaseDrop1_avg_theta hs hh0 ξ
    have hθ_eq : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), phaseDrop1 s θ h ξ =
        2 * Real.pi * ((1 / Real.pi) * ∫ x in Set.Ioo (-s) s,
          if ‖ξ‖ ^ 2 < x ^ 2 + h ^ 2 then h / (x ^ 2 + h ^ 2) else 0) := by
      rw [← havg]; field_simp [Real.pi_pos.ne']
    rw [hθ_eq]
    have hfull : ∫ x in Set.Ioo (-s) s, h / (x ^ 2 + h ^ 2) = 2 * Real.arctan (s / h) := by
      have h0 := integral_poisson_Ioo (a := 0) hs hh0.ne'
      simp only [sub_zero, add_zero] at h0
      linarith
    have hint_full : IntegrableOn (fun x => h / (x ^ 2 + h ^ 2)) (Set.Ioo (-s) s) volume := by
      have hc : Continuous (fun x : ℝ => h / (x ^ 2 + h ^ 2)) :=
        continuous_const.div (by fun_prop) fun x => by positivity
      exact (hc.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hmeas_set : MeasurableSet {x : ℝ | ‖ξ‖ ^ 2 < x ^ 2 + h ^ 2} :=
      (isOpen_lt continuous_const (by fun_prop)).measurableSet
    have hint_gt : IntegrableOn (fun x => if ‖ξ‖ ^ 2 < x ^ 2 + h ^ 2 then h / (x ^ 2 + h ^ 2) else 0)
        (Set.Ioo (-s) s) volume :=
      hint_full.indicator hmeas_set |>.congr (Filter.Eventually.of_forall fun x => by simp [Set.indicator])
    have hint_le : IntegrableOn (fun x => if x ^ 2 + h ^ 2 ≤ ‖ξ‖ ^ 2 then h / (x ^ 2 + h ^ 2) else 0)
        (Set.Ioo (-s) s) volume :=
      hint_full.indicator hmeas_set.compl |>.congr (Filter.Eventually.of_forall fun x => by simp [Set.indicator])
    have hsplit : (fun x => h / (x ^ 2 + h ^ 2)) =
        (fun x => (if ‖ξ‖ ^ 2 < x ^ 2 + h ^ 2 then h / (x ^ 2 + h ^ 2) else 0) +
                  (if x ^ 2 + h ^ 2 ≤ ‖ξ‖ ^ 2 then h / (x ^ 2 + h ^ 2) else 0)) := by
      ext x; split_ifs with h1 h2 <;> linarith
    have hsub_eq : ∫ x in Set.Ioo (-s) s, (if ‖ξ‖ ^ 2 < x ^ 2 + h ^ 2 then h / (x ^ 2 + h ^ 2) else 0) =
        2 * Real.arctan (s / h) -
        ∫ x in Set.Ioo (-s) s, (if x ^ 2 + h ^ 2 ≤ ‖ξ‖ ^ 2 then h / (x ^ 2 + h ^ 2) else 0) := by
      have := congrArg (fun f => ∫ x in Set.Ioo (-s) s, f x) hsplit
      rw [hfull, MeasureTheory.integral_add hint_gt hint_le] at this
      linarith
    have harctan_comp : 1 - (2 / Real.pi) * Real.arctan (s / h) = (2 / Real.pi) * Real.arctan (h / s) := by
      have hinv := Real.arctan_inv_of_pos (div_pos hh0 hs)
      rw [inv_div] at hinv
      field_simp [Real.pi_pos.ne']
      linarith
    have hloss : (1 / Real.pi) * ∫ x in Set.Ioo (-s) s,
        (if x ^ 2 + h ^ 2 ≤ ‖ξ‖ ^ 2 then h / (x ^ 2 + h ^ 2) else 0) ≤
        if h < ‖ξ‖ then (2 / Real.pi) * Real.arccos (h / ‖ξ‖) else 0 := by
      by_cases hlt : h < ‖ξ‖
      · rw [if_pos hlt]
        set L := Real.sqrt (‖ξ‖ ^ 2 - h ^ 2)
        have hLpos : 0 < L := Real.sqrt_pos.mpr (by nlinarith)
        have hL2 : L ^ 2 = ‖ξ‖ ^ 2 - h ^ 2 := Real.sq_sqrt (by nlinarith)
        have hdom : ∀ x ∈ Set.Ioo (-s) s,
            (if x ^ 2 + h ^ 2 ≤ ‖ξ‖ ^ 2 then h / (x ^ 2 + h ^ 2) else 0) ≤
            (Set.Icc (-L) L).indicator (fun x => h / (x ^ 2 + h ^ 2)) x := by
          intro x _
          split_ifs with hx
          · have hxL : x ∈ Set.Icc (-L) L := by
              have : x ^ 2 ≤ L ^ 2 := by linarith
              rw [Set.mem_Icc, ← abs_le]
              exact le_of_sq_le_sq (by simpa [sq_abs] using this) hLpos.le
            simp [hxL]
          · exact Set.indicator_nonneg (fun _ _ => by positivity) x
        have hint_L : IntegrableOn (fun x => h / (x ^ 2 + h ^ 2)) (Set.Icc (-L) L) volume :=
          (Continuous.continuousOn (continuous_const.div (by fun_prop) fun x => by positivity)).integrableOn_Icc
        have hle1 : ∫ x in Set.Ioo (-s) s, (if x ^ 2 + h ^ 2 ≤ ‖ξ‖ ^ 2 then h / (x ^ 2 + h ^ 2) else 0) ≤
            ∫ x in Set.Ioo (-s) s, (Set.Icc (-L) L).indicator (fun x => h / (x ^ 2 + h ^ 2)) x := by
          refine MeasureTheory.setIntegral_mono_on hint_le ?_ measurableSet_Ioo hdom
          exact (hint_full.indicator measurableSet_Icc)
        have hle2 : ∫ x in Set.Ioo (-s) s, (Set.Icc (-L) L).indicator (fun x => h / (x ^ 2 + h ^ 2)) x ≤
            ∫ x in Set.Icc (-L) L, h / (x ^ 2 + h ^ 2) := by
          rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
            ← MeasureTheory.integral_indicator measurableSet_Icc]
          refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_) ?_
            (Filter.Eventually.of_forall fun x => ?_)
          · exact Set.indicator_nonneg (fun _ _ => Set.indicator_nonneg (fun _ _ => by positivity) _) _
          · exact hint_L.integrable_indicator measurableSet_Icc
          · by_cases hx : x ∈ Set.Ioo (-s) s <;> simp [hx, Set.indicator_nonneg, show ∀ y : ℝ, 0 ≤ h / (y ^ 2 + h ^ 2) by intro y; positivity]
        have hIL : ∫ x in Set.Icc (-L) L, h / (x ^ 2 + h ^ 2) = 2 * Real.arctan (L / h) := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Ioc_eq_integral_Ioo]
          have h0 := integral_poisson_Ioo (a := 0) hLpos hh0.ne'
          simp only [sub_zero, add_zero] at h0
          linarith
        have harc : Real.arctan (L / h) = Real.arccos (h / ‖ξ‖) := by
          rw [← Real.arccos_cos (Real.arctan_nonneg.mpr (div_nonneg hLpos.le hh0.le))
            ((Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos]))]
          congr 1
          rw [Real.cos_arctan]
          have h1 : 1 + (L / h) ^ 2 = (‖ξ‖ / h) ^ 2 := by
            field_simp [hh0.ne']; linarith
          rw [h1, Real.sqrt_sq (div_nonneg (norm_nonneg ξ) hh0.le), one_div, inv_div]
        have hcomb := hle1.trans (hle2.trans hIL.le)
        rw [harc] at hcomb
        have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 1 / Real.pi)
        have hring : 1 / Real.pi * (2 * Real.arccos (h / ‖ξ‖)) = 2 / Real.pi * Real.arccos (h / ‖ξ‖) := by ring
        linarith
      · rw [if_neg hlt]
        have hge : ‖ξ‖ ≤ h := not_lt.mp hlt
        have h0ae : (fun x => if x ^ 2 + h ^ 2 ≤ ‖ξ‖ ^ 2 then h / (x ^ 2 + h ^ 2) else 0) =ᵐ[volume.restrict (Set.Ioo (-s) s)]
            fun _ => (0 : ℝ) := by
          rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
          have hsub : {x : ℝ | ¬(x ∈ Set.Ioo (-s) s →
              (if x ^ 2 + h ^ 2 ≤ ‖ξ‖ ^ 2 then h / (x ^ 2 + h ^ 2) else 0) = 0)} ⊆ {0} := by
            intro x hx
            simp only [Set.mem_ofPred_eq, Classical.not_imp, ] at hx
            by_contra hx0
            have hlt2 : ‖ξ‖ ^ 2 < x ^ 2 + h ^ 2 := by
              have : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
              nlinarith [norm_nonneg ξ]
            exact hx.2 (if_neg (not_le.mpr hlt2))
          exact measure_mono_null hsub (Set.finite_singleton 0 |>.measure_zero _)
        rw [MeasureTheory.integral_congr_ae h0ae, MeasureTheory.integral_zero, mul_zero]
    rw [hsub_eq]
    dsimp only [g]
    have hsimp : 2 * Real.pi - 2 * Real.pi * ((1 / Real.pi) * (2 * Real.arctan (s / h) -
        ∫ x in Set.Ioo (-s) s, if x ^ 2 + h ^ 2 ≤ ‖ξ‖ ^ 2 then h / (x ^ 2 + h ^ 2) else 0)) =
        2 * Real.pi * ((1 - (2 / Real.pi) * Real.arctan (s / h)) +
          (1 / Real.pi) * ∫ x in Set.Ioo (-s) s, if x ^ 2 + h ^ 2 ≤ ‖ξ‖ ^ 2 then h / (x ^ 2 + h ^ 2) else 0) := by
      field_simp [Real.pi_pos.ne']; ring
    rw [hsimp, harctan_comp]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hloss) (by positivity)
  have h1 : IntegrableOn (fun h => (2 / Real.pi) * Real.arctan (h / s)) (Set.Ioo (0 : ℝ) H) volume :=
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have h2 : IntegrableOn (fun h => if h < ‖ξ‖ then (2 / Real.pi) * Real.arccos (h / ‖ξ‖) else 0)
      (Set.Ioo (0 : ℝ) H) volume := by
    have hc : IntegrableOn (fun h => (2 / Real.pi) * Real.arccos (h / ‖ξ‖)) (Set.Ioo (0 : ℝ) H) volume :=
      ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    exact (hc.indicator (isOpen_Iio (a := ‖ξ‖)).measurableSet).congr
      (Filter.Eventually.of_forall fun h => by simp [Set.indicator])
  have hint_g : IntegrableOn g (Set.Ioo (0 : ℝ) H) volume := (h1.add h2).const_mul (2 * Real.pi)
  have hint_lhs : IntegrableOn (fun h => ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), (1 - phaseDrop1 s θ h ξ))
      (Set.Ioo (0 : ℝ) H) volume :=
    hint_prod.integral_prod_right
  have hle_g : ∫ h in Set.Ioo (0 : ℝ) H, ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), (1 - phaseDrop1 s θ h ξ) ≤
      ∫ h in Set.Ioo (0 : ℝ) H, g h :=
    MeasureTheory.setIntegral_mono_on hint_lhs hint_g measurableSet_Ioo hpoint
  refine hle_g.trans ?_
  dsimp only [g]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add h1 h2, integral_arctan_div_Ioo hs hH]
  have harc_le : ∫ h in Set.Ioo (0 : ℝ) H, (if h < ‖ξ‖ then (2 / Real.pi) * Real.arccos (h / ‖ξ‖) else 0) ≤
      2 * ‖ξ‖ / Real.pi := by
    by_cases hξ0 : ‖ξ‖ = 0
    · have h0 : ∀ h ∈ Set.Ioo (0 : ℝ) H, (if h < ‖ξ‖ then (2 / Real.pi) * Real.arccos (h / ‖ξ‖) else 0) = 0 := by
        intro h hh; rw [if_neg (by linarith [hh.1, hξ0])]
      rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero h0, hξ0]; norm_num
    · have hξpos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hξ0)
      have hdom : ∫ h in Set.Ioo (0 : ℝ) H, (if h < ‖ξ‖ then (2 / Real.pi) * Real.arccos (h / ‖ξ‖) else 0) ≤
          ∫ h in Set.Ioo (0 : ℝ) ‖ξ‖, (2 / Real.pi) * Real.arccos (h / ‖ξ‖) := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
          ← MeasureTheory.integral_indicator measurableSet_Ioo]
        have hint_arc : IntegrableOn (fun h : ℝ => (2 / Real.pi) * Real.arccos (h / ‖ξ‖)) (Set.Ioo (0 : ℝ) ‖ξ‖) volume :=
          ((Continuous.continuousOn (by fun_prop : Continuous (fun h : ℝ => (2 / Real.pi) * Real.arccos (h / ‖ξ‖)))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
        refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun h => ?_) ?_
          (Filter.Eventually.of_forall fun h => ?_)
        · exact Set.indicator_nonneg (fun _ _ => by split_ifs; exact mul_nonneg (by positivity) (Real.arccos_nonneg _); exact le_rfl) _
        · exact hint_arc.integrable_indicator measurableSet_Ioo
        · by_cases hh1 : h ∈ Set.Ioo (0 : ℝ) H
          · simp only [Set.indicator_of_mem hh1]
            split_ifs with hh2
            · have hh3 : h ∈ Set.Ioo (0 : ℝ) ‖ξ‖ := ⟨hh1.1, hh2⟩
              simp [hh3]
            · exact Set.indicator_nonneg (fun _ _ => mul_nonneg (by positivity) (Real.arccos_nonneg _)) _
          · simp only [Set.indicator_of_notMem hh1]
            exact Set.indicator_nonneg (fun _ _ => mul_nonneg (by positivity) (Real.arccos_nonneg _)) _
      exact hdom.trans (integral_arccos_div_Ioo hξpos).le
  calc 2 * Real.pi * (H * ((2 * (H / s) * Real.arctan (H / s) - Real.log (1 + (H / s) ^ 2)) /
        (Real.pi * (H / s))) + ∫ h in Set.Ioo (0 : ℝ) H, if h < ‖ξ‖ then (2 / Real.pi) * Real.arccos (h / ‖ξ‖) else 0)
      ≤ 2 * Real.pi * (H * ((2 * (H / s) * Real.arctan (H / s) - Real.log (1 + (H / s) ^ 2)) /
        (Real.pi * (H / s))) + 2 * ‖ξ‖ / Real.pi) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl harc_le) (by positivity)
    _ = 2 * Real.pi * H * ((2 * (H / s) * Real.arctan (H / s) - Real.log (1 + (H / s) ^ 2)) /
        (Real.pi * (H / s))) + 4 * ‖ξ‖ := by
        field_simp [Real.pi_pos.ne']
        ring



/- Section 4: IVT Phase Lift and General Rolle Counting -/

lemma natDegree_iterate_derivative_le {R : Type*} [Semiring R] (p : R[X]) :
    ∀ k : ℕ, (Polynomial.derivative^[k] p).natDegree ≤ p.natDegree - k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 := Polynomial.natDegree_derivative_le (Polynomial.derivative^[k] p)
    omega

lemma complex_polar_arctan (u v : ℝ) (hv : v ≠ 0) :
    ((u : ℂ) + (v : ℂ) * Complex.I) =
      ((Real.sqrt (u ^ 2 + v ^ 2) : ℝ) : ℂ) *
        Complex.exp (((if 0 < v then Real.pi / 2 - Real.arctan (u / v)
                       else -(Real.pi / 2) - Real.arctan (u / v) : ℝ) : ℂ) * Complex.I) := by
  have hsq : Real.sqrt (1 + (u / v) ^ 2) = Real.sqrt (u ^ 2 + v ^ 2) / |v| := by
    have h1 : 1 + (u / v) ^ 2 = (u ^ 2 + v ^ 2) / v ^ 2 := by field_simp [hv]; ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
  have hsq_pos : 0 < Real.sqrt (u ^ 2 + v ^ 2) := Real.sqrt_pos.mpr (by have : 0 < v ^ 2 := sq_pos_of_ne_zero hv; positivity)
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, Complex.exp_ofReal_mul_I_re]
    split_ifs with hvpos
    · rw [Real.cos_pi_div_two_sub, Real.sin_arctan, hsq, abs_of_pos hvpos]
      field_simp [hvpos.ne', hsq_pos.ne']; ring
    · have hvneg : v < 0 := lt_of_le_of_ne (not_lt.mp hvpos) hv
      have hcos : Real.cos (-(Real.pi / 2) - Real.arctan (u / v)) = -Real.sin (Real.arctan (u / v)) := by
        rw [show -(Real.pi / 2) - Real.arctan (u / v) = -(Real.pi / 2 + Real.arctan (u / v)) by ring,
          Real.cos_neg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      rw [hcos, Real.sin_arctan, hsq, abs_of_neg hvneg]
      field_simp [hvneg.ne, hsq_pos.ne']
      ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, mul_one, zero_add, add_zero, Complex.exp_ofReal_mul_I_im, mul_zero]
    split_ifs with hvpos
    · rw [Real.sin_pi_div_two_sub, Real.cos_arctan, hsq, abs_of_pos hvpos]
      field_simp [hvpos.ne', hsq_pos.ne']; ring
    · have hvneg : v < 0 := lt_of_le_of_ne (not_lt.mp hvpos) hv
      have hsin : Real.sin (-(Real.pi / 2) - Real.arctan (u / v)) = -Real.cos (Real.arctan (u / v)) := by
        rw [show -(Real.pi / 2) - Real.arctan (u / v) = -(Real.pi / 2 + Real.arctan (u / v)) by ring,
          Real.sin_neg, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
      rw [hsin, Real.cos_arctan, hsq, abs_of_neg hvneg]
      field_simp [hvneg.ne, hsq_pos.ne']
      ring

lemma poly_roots_finite (p : ℝ[X]) (hp : p ≠ 0) :
    {x : ℝ | p.eval x = 0}.Finite ∧ ({x : ℝ | p.eval x = 0}).ncard ≤ p.natDegree := by
  have hsub : {x : ℝ | p.eval x = 0} ⊆ (p.roots.toFinset : Set ℝ) := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hx))
  have hfin : {x : ℝ | p.eval x = 0}.Finite := (p.roots.toFinset.finite_toSet).subset hsub
  refine ⟨hfin, ?_⟩
  calc ({x : ℝ | p.eval x = 0}).ncard ≤ (p.roots.toFinset : Set ℝ).ncard :=
        Set.ncard_le_ncard hsub (p.roots.toFinset.finite_toSet)
    _ = p.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

lemma poly_rolle_step_on_convex {p : ℝ[X]} (hp : p ≠ 0) {I : Set ℝ} (hI : Convex ℝ I) :
    ({x ∈ I | p.eval x = 0}).ncard ≤ ({x ∈ I | p.derivative.eval x = 0}).ncard + 1 := by
  by_cases hd0 : p.derivative = 0
  · have hdeg0 : p.natDegree = 0 := Polynomial.derivative_eq_zero.mp hd0
    have hle : ({x ∈ I | p.eval x = 0}).ncard ≤ ({x : ℝ | p.eval x = 0}).ncard :=
      Set.ncard_le_ncard (fun x hx => hx.2) (poly_roots_finite p hp).1
    have h0 : ({x : ℝ | p.eval x = 0}).ncard = 0 := by
      have := (poly_roots_finite p hp).2; omega
    omega
  · have hfinS : ({x ∈ I | p.eval x = 0}).Finite :=
      (poly_roots_finite p hp).1.subset (fun x hx => hx.2)
    have hfinD : ({x ∈ I | p.derivative.eval x = 0}).Finite :=
      (poly_roots_finite p.derivative hd0).1.subset (fun x hx => hx.2)
    set r := ({x ∈ I | p.eval x = 0}).ncard
    by_cases hr : r ≤ 1
    · omega
    · push Not at hr
      have hcard : hfinS.toFinset.card = r := (Set.ncard_eq_toFinset_card _ hfinS).symm
      let f : Fin r ↪o ℝ := hfinS.toFinset.orderEmbOfFin hcard
      have hf_mem : ∀ i : Fin r, f i ∈ I ∧ p.eval (f i) = 0 := by
        intro i
        exact (Set.Finite.mem_toFinset hfinS).mp (Finset.orderEmbOfFin_mem hfinS.toFinset hcard i)
      have hex : ∀ i : Fin (r - 1), ∃ y ∈ Set.Ioo (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩),
          p.derivative.eval y = 0 := by
        intro i
        have hlt : f ⟨i.1, by omega⟩ < f ⟨i.1 + 1, by omega⟩ :=
          f.strictMono (by simp [Fin.lt_def])
        have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)) :=
          p.continuous.continuousOn
        have hval : p.eval (f ⟨i.1, by omega⟩) = p.eval (f ⟨i.1 + 1, by omega⟩) := by
          rw [(hf_mem _).2, (hf_mem _).2]
        obtain ⟨y, hy, hdy⟩ := exists_deriv_eq_zero hlt hcont hval
        refine ⟨y, hy, ?_⟩
        rwa [Polynomial.deriv] at hdy
      choose y hy_ioo hy_zero using hex
      have hy_mem : ∀ i : Fin (r - 1), y i ∈ {x ∈ I | p.derivative.eval x = 0} := by
        intro i
        refine ⟨?_, hy_zero i⟩
        have hsub : Set.Ioo (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩) ⊆ I :=
          Set.Ioo_subset_Icc_self.trans (hI.ordConnected.out (hf_mem _).1 (hf_mem _).1)
        exact hsub (hy_ioo i)
      have hy_inj : Function.Injective y := by
        intro i j hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : f ⟨i.1 + 1, by omega⟩ ≤ f ⟨j.1, by omega⟩ :=
            f.monotone (by simp only [Fin.le_def]; omega)
          have : y i < y j := lt_trans (hy_ioo i).2 (lt_of_le_of_lt hle (hy_ioo j).1)
          linarith
        · have hle : f ⟨j.1 + 1, by omega⟩ ≤ f ⟨i.1, by omega⟩ :=
            f.monotone (by simp only [Fin.le_def]; omega)
          have : y j < y i := lt_trans (hy_ioo j).2 (lt_of_le_of_lt hle (hy_ioo i).1)
          linarith
      have hle_ncard : r - 1 ≤ ({x ∈ I | p.derivative.eval x = 0}).ncard := by
        calc r - 1 = Nat.card (Fin (r - 1)) := (Nat.card_fin _).symm
          _ = (Set.range y).ncard := (Set.ncard_range_of_injective hy_inj).symm
          _ ≤ ({x ∈ I | p.derivative.eval x = 0}).ncard :=
              Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact hy_mem i) hfinD
      omega

lemma poly_rolle_iterate_on_convex {p : ℝ[X]} (hp : p ≠ 0) {I : Set ℝ} (hI : Convex ℝ I) :
    ∀ d : ℕ, ({x ∈ I | p.eval x = 0}).ncard ≤
      ({x ∈ I | (Polynomial.derivative^[d] p).eval x = 0}).ncard + d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases hpd : Polynomial.derivative^[d] p = 0
    · have hlt : p.natDegree < d := by
        by_contra hge; push Not at hge
        have hlc : (Polynomial.derivative^[d] p).coeff (p.natDegree - d) =
            ((p.natDegree.descFactorial d : ℕ) : ℝ) * p.leadingCoeff := by
          rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hge, Polynomial.leadingCoeff,
            nsmul_eq_mul]
        rw [hpd, Polynomial.coeff_zero] at hlc
        have hlc0 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
        have hdf0 : ((p.natDegree.descFactorial d : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hge).ne'
        exact mul_ne_zero hdf0 hlc0 hlc.symm
      have hle : ({x ∈ I | p.eval x = 0}).ncard ≤ p.natDegree :=
        (Set.ncard_le_ncard (fun x hx => hx.2) (poly_roots_finite p hp).1).trans (poly_roots_finite p hp).2
      omega
    · have hstep := poly_rolle_step_on_convex hpd hI
      rw [Function.iterate_succ_apply']
      omega

lemma poly_roots_in_Icc_ge_succ {n k j : ℕ} (hjk : j < k) (h2k : 2 * k + 1 ≤ n) {s V : ℝ} (hs : 0 < s)
    (p : ℝ[X]) (hdeg : p.natDegree = n)
    (hKin : V - 1 ≤ (({x ∈ Set.Ioo (-s) s | (Polynomial.derivative^[k] p).eval x = 0}).ncard : ℝ))
    (hdeficit : ((n : ℝ) - (({x : ℝ | p.eval x = 0}).ncard : ℝ)) + (((n - k : ℕ) : ℝ) - V) <
      ((n - 2 * k - 1 : ℕ) : ℝ)) :
    j + 1 ≤ ({x ∈ Set.Icc (-s) s | (Polynomial.derivative^[j] p).eval x = 0}).ncard := by
  have hkn : k ≤ n := by omega
  have hp0 : p ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hpk_ne : Polynomial.derivative^[k] p ≠ 0 := by
    intro h0
    have hc : (Polynomial.derivative^[k] p).coeff (n - k) = ((n.descFactorial k : ℕ) : ℝ) * p.leadingCoeff := by
      rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hkn, ← hdeg, Polynomial.leadingCoeff,
        nsmul_eq_mul]
    rw [h0, Polynomial.coeff_zero] at hc
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkn).ne')
      (Polynomial.leadingCoeff_ne_zero.mpr hp0) hc.symm
  have hpj_ne : Polynomial.derivative^[j] p ≠ 0 := by
    intro h0
    have hkj : k = (k - j) + j := by omega
    rw [hkj, Function.iterate_add_apply, h0] at hpk_ne
    have hiter0 : ∀ r : ℕ, Polynomial.derivative^[r] (0 : ℝ[X]) = 0 := by
      intro r; induction r with | zero => rfl | succ r ih => simp [Function.iterate_succ_apply', ih]
    exact hpk_ne (hiter0 (k - j))
  have hpk_deg : (Polynomial.derivative^[k] p).natDegree ≤ n - k := by
    rw [← hdeg]; exact natDegree_iterate_derivative_le p k
  have hrolle_univ : ({x : ℝ | p.eval x = 0}).ncard ≤
      ({x : ℝ | (Polynomial.derivative^[j] p).eval x = 0}).ncard + j := by
    have h := poly_rolle_iterate_on_convex hp0 convex_univ j
    simpa using h
  have hrolle_left : ({x ∈ Set.Iio (-s) | (Polynomial.derivative^[j] p).eval x = 0}).ncard ≤
      ({x ∈ Set.Iio (-s) | (Polynomial.derivative^[k] p).eval x = 0}).ncard + (k - j) := by
    have h := poly_rolle_iterate_on_convex hpj_ne (convex_Iio (-s)) (k - j)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hjk.le] at h
  have hrolle_right : ({x ∈ Set.Ioi s | (Polynomial.derivative^[j] p).eval x = 0}).ncard ≤
      ({x ∈ Set.Ioi s | (Polynomial.derivative^[k] p).eval x = 0}).ncard + (k - j) := by
    have h := poly_rolle_iterate_on_convex hpj_ne (convex_Ioi s) (k - j)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hjk.le] at h
  have hfin_j := (poly_roots_finite _ hpj_ne).1
  have hfin_k := (poly_roots_finite _ hpk_ne).1
  have hpart_j : ({x : ℝ | (Polynomial.derivative^[j] p).eval x = 0}).ncard ≤
      ({x ∈ Set.Iio (-s) | (Polynomial.derivative^[j] p).eval x = 0}).ncard +
      ({x ∈ Set.Icc (-s) s | (Polynomial.derivative^[j] p).eval x = 0}).ncard +
      ({x ∈ Set.Ioi s | (Polynomial.derivative^[j] p).eval x = 0}).ncard := by
    have hunion : {x : ℝ | (Polynomial.derivative^[j] p).eval x = 0} ⊆
        ({x ∈ Set.Iio (-s) | (Polynomial.derivative^[j] p).eval x = 0} ∪
         {x ∈ Set.Icc (-s) s | (Polynomial.derivative^[j] p).eval x = 0}) ∪
        {x ∈ Set.Ioi s | (Polynomial.derivative^[j] p).eval x = 0} := by
      intro x hx
      by_cases h1 : x < -s
      · exact Or.inl (Or.inl ⟨h1, hx⟩)
      · by_cases h2 : x ≤ s
        · exact Or.inl (Or.inr ⟨⟨not_lt.mp h1, h2⟩, hx⟩)
        · exact Or.inr ⟨not_le.mp h2, hx⟩
    have h1 := Set.ncard_le_ncard hunion
      (((hfin_j.subset fun _ h => h.2).union (hfin_j.subset fun _ h => h.2)).union (hfin_j.subset fun _ h => h.2))
    have h2 := Set.ncard_union_le
      ({x ∈ Set.Iio (-s) | (Polynomial.derivative^[j] p).eval x = 0} ∪
       {x ∈ Set.Icc (-s) s | (Polynomial.derivative^[j] p).eval x = 0})
      {x ∈ Set.Ioi s | (Polynomial.derivative^[j] p).eval x = 0}
    have h3 := Set.ncard_union_le
      {x ∈ Set.Iio (-s) | (Polynomial.derivative^[j] p).eval x = 0}
      {x ∈ Set.Icc (-s) s | (Polynomial.derivative^[j] p).eval x = 0}
    omega
  have hpart_k : ({x ∈ Set.Iio (-s) | (Polynomial.derivative^[k] p).eval x = 0}).ncard +
      ({x ∈ Set.Ioo (-s) s | (Polynomial.derivative^[k] p).eval x = 0}).ncard +
      ({x ∈ Set.Ioi s | (Polynomial.derivative^[k] p).eval x = 0}).ncard ≤ n - k := by
    let A := {x ∈ Set.Iio (-s) | (Polynomial.derivative^[k] p).eval x = 0}
    let B := {x ∈ Set.Ioo (-s) s | (Polynomial.derivative^[k] p).eval x = 0}
    let C := {x ∈ Set.Ioi s | (Polynomial.derivative^[k] p).eval x = 0}
    have hAB : Disjoint A B := Set.disjoint_left.mpr fun x hA hB => not_lt.mpr hA.1.le hB.1.1
    have hABC : Disjoint (A ∪ B) C := Set.disjoint_left.mpr fun x hABx hCx => by
      rcases hABx with hA | hB
      · linarith [Set.mem_Iio.mp hA.1, Set.mem_Ioi.mp hCx.1, hs]
      · linarith [(Set.mem_Ioo.mp hB.1).2, Set.mem_Ioi.mp hCx.1]
    have hfA : A.Finite := hfin_k.subset fun _ h => h.2
    have hfB : B.Finite := hfin_k.subset fun _ h => h.2
    have hfC : C.Finite := hfin_k.subset fun _ h => h.2
    have hcard_eq : (A ∪ B ∪ C).ncard = A.ncard + B.ncard + C.ncard := by
      rw [Set.ncard_union_eq hABC (hfA.union hfB) hfC, Set.ncard_union_eq hAB hfA hfB]
    have hsub : A ∪ B ∪ C ⊆ {x : ℝ | (Polynomial.derivative^[k] p).eval x = 0} := by
      rintro x ((hA | hB) | hC)
      · exact hA.2
      · exact hB.2
      · exact hC.2
    calc A.ncard + B.ncard + C.ncard = (A ∪ B ∪ C).ncard := hcard_eq.symm
      _ ≤ ({x : ℝ | (Polynomial.derivative^[k] p).eval x = 0}).ncard := Set.ncard_le_ncard hsub hfin_k
      _ ≤ (Polynomial.derivative^[k] p).natDegree := (poly_roots_finite _ hpk_ne).2
      _ ≤ n - k := hpk_deg
  have h1r : (({x : ℝ | p.eval x = 0}).ncard : ℝ) ≤
      (({x ∈ Set.Iio (-s) | (Polynomial.derivative^[k] p).eval x = 0}).ncard : ℝ) +
      (({x ∈ Set.Ioi s | (Polynomial.derivative^[k] p).eval x = 0}).ncard : ℝ) +
      (({x ∈ Set.Icc (-s) s | (Polynomial.derivative^[j] p).eval x = 0}).ncard : ℝ) +
      2 * ((k - j : ℕ) : ℝ) + (j : ℝ) := by
    exact_mod_cast (show ({x : ℝ | p.eval x = 0}).ncard ≤
      ({x ∈ Set.Iio (-s) | (Polynomial.derivative^[k] p).eval x = 0}).ncard +
      ({x ∈ Set.Ioi s | (Polynomial.derivative^[k] p).eval x = 0}).ncard +
      ({x ∈ Set.Icc (-s) s | (Polynomial.derivative^[j] p).eval x = 0}).ncard +
      2 * (k - j) + j by omega)
  have h2r : (({x ∈ Set.Iio (-s) | (Polynomial.derivative^[k] p).eval x = 0}).ncard : ℝ) +
      (({x ∈ Set.Ioo (-s) s | (Polynomial.derivative^[k] p).eval x = 0}).ncard : ℝ) +
      (({x ∈ Set.Ioi s | (Polynomial.derivative^[k] p).eval x = 0}).ncard : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
    exact_mod_cast hpart_k
  have hkj_cast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hjk.le
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
  have hn2k_cast : ((n - 2 * k - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) - 1 := by
    have : n - 2 * k - 1 = n - (2 * k + 1) := by omega
    rw [this, Nat.cast_sub h2k]; push_cast; ring
  have hgt : (j : ℝ) < (({x ∈ Set.Icc (-s) s | (Polynomial.derivative^[j] p).eval x = 0}).ncard : ℝ) := by
    linarith
  have hgt_nat : j < ({x ∈ Set.Icc (-s) s | (Polynomial.derivative^[j] p).eval x = 0}).ncard := by
    exact_mod_cast hgt
  omega

/- Section 5: Centering, AM-GM, Interpolation Remainder, Iterated Rolle, Maclaurin -/

lemma prod_X_sub_C_coeff_sub_one {ι : Type*} (s : Finset ι) (ξ : ι → ℂ) (hs : s.Nonempty) :
    (∏ i ∈ s, (X - C (ξ i))).coeff (s.card - 1) = - ∑ i ∈ s, ξ i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    by_cases hs0 : s = ∅
    · subst hs0; simp
    · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
      have hscard : 1 ≤ s.card := Finset.one_le_card.mpr hsne
      have hmonic : (∏ i ∈ s, (X - C (ξ i))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
      have hdeg : (∏ i ∈ s, (X - C (ξ i))).natDegree = s.card := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
        simp []
      have hlead : (∏ i ∈ s, (X - C (ξ i))).coeff s.card = 1 := by
        rw [← hdeg]; exact hmonic.leadingCoeff
      simp only [Nat.add_sub_cancel, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hX : (X * ∏ i ∈ s, (X - C (ξ i))).coeff s.card = (∏ i ∈ s, (X - C (ξ i))).coeff (s.card - 1) := by
        cases h : s.card with
        | zero => omega
        | succ m => simp [Polynomial.coeff_X_mul]
      rw [hX, ih hsne, hlead, mul_one]; ring

lemma roots_sum_eq_zero {n k : ℕ} (hkn : k + 1 ≤ n)
    (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n) (hc1 : G.coeff (n - 1) = 0)
    (ξ : Fin (n - k) → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) =
      (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots) :
    ∑ i : Fin (n - k), ξ i = 0 := by
  let P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)
  have hP_deg : P.natDegree = n - k := by
    have hcoeff : P.coeff (n - k) = 1 := by
      simp only [P, Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative,
        Nat.sub_add_cancel (by omega : k ≤ n), nsmul_eq_mul]
      have hgn : G.coeff n = 1 := by rw [← hdG]; exact hG.leadingCoeff
      rw [hgn, mul_one]
      have hdf : (n.descFactorial k : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
      rw [inv_mul_cancel₀ hdf]
    have hle : P.natDegree ≤ n - k :=
      (Polynomial.natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative_le G k).trans (by omega))
    have hge : n - k ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
    exact le_antisymm hle hge
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg]
    simp only [P, Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative,
      Nat.sub_add_cancel (by omega : k ≤ n), nsmul_eq_mul]
    have hgn : G.coeff n = 1 := by rw [← hdG]; exact hG.leadingCoeff
    rw [hgn, mul_one]
    have hdf : (n.descFactorial k : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
    rw [inv_mul_cancel₀ hdf]
  have hP_prod : P = ∏ i : Fin (n - k), (X - C (ξ i)) := by
    have hcard : P.roots.card = P.natDegree := by
      rw [← hξ, hP_deg]; simp
    have heq := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP_monic hcard
    rw [← hξ] at heq
    rw [← heq]
    simp only [Fin.prod_univ_def, List.ofFn_eq_map, Multiset.map_coe, Multiset.prod_coe, List.map_map]
    rfl
  have hP_c1 : P.coeff (n - k - 1) = 0 := by
    simp only [P, Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
    have hidx : n - k - 1 + k = n - 1 := by omega
    rw [hidx, hc1, mul_zero, mul_zero]
  have hnext : P.coeff (n - k - 1) = - ∑ i : Fin (n - k), ξ i := by
    rw [hP_prod]
    have hne : (Finset.univ : Finset (Fin (n - k))).Nonempty := by
      exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have h := prod_X_sub_C_coeff_sub_one Finset.univ ξ hne
    simpa [Finset.card_univ, Fintype.card_fin] using h
  rw [hP_c1] at hnext
  exact neg_eq_zero.mp hnext.symm

lemma am_gm_prod_norm_sq_le {m : ℕ} (hm : 1 ≤ m) (ξ : Fin m → ℂ) (hsum : ∑ i : Fin m, ξ i = 0)
    (z : ℂ) :
    (∏ i : Fin m, ‖z - ξ i‖) ^ 2 ≤ (‖z‖ ^ 2 + (∑ i : Fin m, ‖ξ i‖ ^ 2) / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_sq : ∑ i : Fin m, ‖z - ξ i‖ ^ 2 = (m : ℝ) * ‖z‖ ^ 2 + ∑ i : Fin m, ‖ξ i‖ ^ 2 := by
    have hterm : ∀ i : Fin m, ‖z - ξ i‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * star (ξ i)).re + ‖ξ i‖ ^ 2 := by
      intro i
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hcross : ∑ i : Fin m, (z * star (ξ i)).re = 0 := by
      rw [← Complex.re_sum, ← Finset.mul_sum, ← star_sum, hsum, star_zero, mul_zero, Complex.zero_re]
    rw [hcross]; ring
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin m => (m : ℝ)⁻¹)
    (fun i : Fin m => ‖z - ξ i‖ ^ 2)
    (fun _ _ => by positivity)
    (by simp [Finset.card_univ, Fintype.card_fin, hm_pos.ne'])
    (fun _ _ => by positivity)
  have hrhs : ∑ i : Fin m, (m : ℝ)⁻¹ * ‖z - ξ i‖ ^ 2 = ‖z‖ ^ 2 + (∑ i : Fin m, ‖ξ i‖ ^ 2) / (m : ℝ) := by
    rw [← Finset.mul_sum, hsum_sq]
    field_simp [hm_pos.ne']
  rw [hrhs] at hamgm
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (sq_nonneg _) _) hamgm m
  have hlhs : (∏ i : Fin m, (‖z - ξ i‖ ^ 2) ^ (m : ℝ)⁻¹) ^ m = (∏ i : Fin m, ‖z - ξ i‖) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    congr 1; ext i
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg _), inv_mul_cancel₀ hm_pos.ne', Real.rpow_one]
  rwa [hlhs] at hpow

lemma poly_eval_le_of_roots {f : ℝ[X]} {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) {l : ℕ} (_hl : 1 ≤ l)
    (xr : Fin l → ℝ) (hinj : Function.Injective xr)
    (hxr_mem : ∀ i, xr i ∈ Set.Icc (-s) s) (hxr_root : ∀ i, f.eval (xr i) = 0)
    (hderiv : ∀ t ∈ Set.Icc (-s) s, |(Polynomial.derivative^[l] f).eval t| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (-s) s) :
    |f.eval x| ≤ (∏ i : Fin l, |x - xr i|) / (l.factorial : ℝ) * M := by
  by_cases hex : ∃ i : Fin l, x = xr i
  · obtain ⟨i, rfl⟩ := hex
    rw [hxr_root i, abs_zero]
    positivity
  · push Not at hex
    let w : ℝ[X] := ∏ i : Fin l, (X - C (xr i))
    have hw_eval : ∀ t, w.eval t = ∏ i : Fin l, (t - xr i) := by
      intro t; simp [w, Polynomial.eval_prod]
    have hwx_ne : w.eval x ≠ 0 := by
      rw [hw_eval, Finset.prod_ne_zero_iff]
      intro i _; exact sub_ne_zero.mpr (hex i)
    have hw_monic : w.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
    have hw_deg : w.natDegree = l := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
      simp []
    have hw_dl : Polynomial.derivative^[l] w = C (l.factorial : ℝ) := by
      ext d
      rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_C, nsmul_eq_mul]
      by_cases hd : d = 0
      · subst hd
        simp only [zero_add, ↓reduceIte, ← hw_deg, Nat.descFactorial_self]
        rw [show w.coeff w.natDegree = 1 from hw_monic.leadingCoeff, mul_one]
      · simp only [hd, ↓reduceIte]
        have hgt : w.natDegree < d + l := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
    let c₀ : ℝ := f.eval x / w.eval x
    let g : ℝ[X] := f - C c₀ * w
    have hg_dl : Polynomial.derivative^[l] g = Polynomial.derivative^[l] f - C (c₀ * (l.factorial : ℝ)) := by
      have hlin : ∀ r : ℕ, Polynomial.derivative^[r] (f - C c₀ * w) =
          Polynomial.derivative^[r] f - C c₀ * Polynomial.derivative^[r] w := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
            ih, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
      rw [hlin l, hw_dl, ← map_mul]
    have hex_c : ∃ c ∈ Set.Icc (-s) s, (Polynomial.derivative^[l] g).eval c = 0 := by
      by_cases hg0 : g = 0
      · refine ⟨0, ⟨by linarith, by linarith⟩, ?_⟩
        have hiter0 : ∀ r : ℕ, Polynomial.derivative^[r] (0 : ℝ[X]) = 0 := by
          intro r; induction r with | zero => rfl | succ r ih => simp [Function.iterate_succ_apply', ih]
        rw [hg0, hiter0 l, Polynomial.eval_zero]
      · have hrolle := poly_rolle_iterate_on_convex hg0 (convex_Icc (-s) s) l
        have hroots_g : l + 1 ≤ ({t ∈ Set.Icc (-s) s | g.eval t = 0}).ncard := by
          let pts : Fin (l + 1) → ℝ := Fin.cons x xr
          have hpts_inj : Function.Injective pts := by
            intro a b
            refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
            · intro _; rfl
            · intro h; exact absurd h (hex j)
            · intro h; exact absurd h.symm (hex i)
            · intro h; exact congrArg Fin.succ (hinj h)
          have hpts_mem : ∀ a : Fin (l + 1), pts a ∈ {t ∈ Set.Icc (-s) s | g.eval t = 0} := by
            intro a
            refine Fin.cases ?_ (fun i => ?_) a
            · refine ⟨hx, ?_⟩
              simp [pts, g, c₀, div_mul_cancel₀ _ hwx_ne]
            · refine ⟨hxr_mem i, ?_⟩
              have hwi : w.eval (xr i) = 0 := by
                rw [hw_eval]; exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
              simp [pts, g, hxr_root i, hwi]
          have hfin : {t ∈ Set.Icc (-s) s | g.eval t = 0}.Finite := (poly_roots_finite g hg0).1.subset (fun _ h => h.2)
          calc l + 1 = Nat.card (Fin (l + 1)) := (Nat.card_fin _).symm
            _ = (Set.range pts).ncard := (Set.ncard_range_of_injective hpts_inj).symm
            _ ≤ ({t ∈ Set.Icc (-s) s | g.eval t = 0}).ncard :=
                Set.ncard_le_ncard (by rintro _ ⟨a, rfl⟩; exact hpts_mem a) hfin
        have hpos : 0 < ({t ∈ Set.Icc (-s) s | (Polynomial.derivative^[l] g).eval t = 0}).ncard := by omega
        obtain ⟨c, hc⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
        exact ⟨c, hc.1, hc.2⟩
    obtain ⟨c, hc_mem, hgc⟩ := hex_c
    rw [hg_dl, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hgc
    have hfact_pos : (0 : ℝ) < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
    have hfx : f.eval x = w.eval x * (Polynomial.derivative^[l] f).eval c / (l.factorial : ℝ) := by
      have : f.eval x = c₀ * w.eval x := (div_mul_cancel₀ _ hwx_ne).symm
      rw [this]
      have : c₀ = (Polynomial.derivative^[l] f).eval c / (l.factorial : ℝ) := by
        rw [hgc, mul_div_cancel_right₀ _ hfact_pos.ne']
      rw [this]; ring
    rw [hfx, abs_div, abs_mul, abs_of_pos hfact_pos, hw_eval, Finset.abs_prod]
    calc (∏ i : Fin l, |x - xr i|) * |(Polynomial.derivative^[l] f).eval c| / (l.factorial : ℝ)
        = (∏ i : Fin l, |x - xr i|) / (l.factorial : ℝ) * |(Polynomial.derivative^[l] f).eval c| := by ring
      _ ≤ (∏ i : Fin l, |x - xr i|) / (l.factorial : ℝ) * M :=
          mul_le_mul_of_nonneg_left (hderiv c hc_mem) (by positivity)

lemma poly_eval_zero_le_of_roots {f : ℝ[X]} {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) {l : ℕ} (hl : 1 ≤ l)
    (hroots : l ≤ ({t ∈ Set.Icc (-s) s | f.eval t = 0}).ncard)
    (hderiv : ∀ t ∈ Set.Icc (-s) s, |(Polynomial.derivative^[l] f).eval t| ≤ M) :
    |f.eval 0| ≤ s ^ l / (l.factorial : ℝ) * M := by
  by_cases hf0 : f = 0
  · rw [hf0, Polynomial.eval_zero, abs_zero]; positivity
  · have hfin : {t ∈ Set.Icc (-s) s | f.eval t = 0}.Finite := (poly_roots_finite f hf0).1.subset (fun _ h => h.2)
    rw [Set.ncard_eq_toFinset_card _ hfin] at hroots
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hroots
    let e := t.equivFinOfCardEq ht_card
    let xr : Fin l → ℝ := fun i => (e.symm i).1
    have hinj : Function.Injective xr := fun i j hij => e.symm.injective (Subtype.ext hij)
    have hmem : ∀ i, xr i ∈ Set.Icc (-s) s ∧ f.eval (xr i) = 0 := fun i =>
      (Set.Finite.mem_toFinset hfin).mp (ht_sub (e.symm i).2)
    have h := poly_eval_le_of_roots (x := 0) hs hM hl xr hinj (fun i => (hmem i).1) (fun i => (hmem i).2)
      hderiv ⟨by linarith, by linarith⟩
    refine h.trans ?_
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) hM
    calc ∏ i : Fin l, |0 - xr i| ≤ ∏ _i : Fin l, s := by
          refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
          rw [zero_sub, abs_neg, abs_le]; exact (hmem i).1
      _ = s ^ l := by simp

lemma poly_eval_Icc_le_of_roots {f : ℝ[X]} {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) {l : ℕ} (hl : 1 ≤ l)
    (hroots : l ≤ ({t ∈ Set.Icc (-s) s | f.eval t = 0}).ncard)
    (hderiv : ∀ t ∈ Set.Icc (-s) s, |(Polynomial.derivative^[l] f).eval t| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (-s) s) :
    |f.eval x| ≤ (2 * s) ^ l / (l.factorial : ℝ) * M := by
  by_cases hf0 : f = 0
  · rw [hf0, Polynomial.eval_zero, abs_zero]; positivity
  · have hfin : {t ∈ Set.Icc (-s) s | f.eval t = 0}.Finite := (poly_roots_finite f hf0).1.subset (fun _ h => h.2)
    rw [Set.ncard_eq_toFinset_card _ hfin] at hroots
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hroots
    let e := t.equivFinOfCardEq ht_card
    let xr : Fin l → ℝ := fun i => (e.symm i).1
    have hinj : Function.Injective xr := fun i j hij => e.symm.injective (Subtype.ext hij)
    have hmem : ∀ i, xr i ∈ Set.Icc (-s) s ∧ f.eval (xr i) = 0 := fun i =>
      (Set.Finite.mem_toFinset hfin).mp (ht_sub (e.symm i).2)
    have h := poly_eval_le_of_roots hs hM hl xr hinj (fun i => (hmem i).1) (fun i => (hmem i).2)
      hderiv hx
    refine h.trans ?_
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) hM
    calc ∏ i : Fin l, |x - xr i| ≤ ∏ _i : Fin l, (2 * s) := by
          refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
          have h1 : |x| ≤ s := abs_le.mpr hx
          have h2 : |xr i| ≤ s := abs_le.mpr (hmem i).1
          calc |x - xr i| ≤ |x| + |xr i| := abs_sub x (xr i)
            _ ≤ 2 * s := by linarith
      _ = (2 * s) ^ l := by simp

lemma iterated_rolle_coeff_bound {k j : ℕ} (hjk : j < k) (hk255 : k ≤ 255) {s M : ℝ}
    (hs : 0 < s) (hM : 0 ≤ M) (p : ℝ[X])
    (hroots : ∀ r < k, r + 1 ≤ ({t ∈ Set.Icc (-s) s | (Polynomial.derivative^[r] p).eval t = 0}).ncard)
    (hMk : ∀ t ∈ Set.Icc (-s) s, |(Polynomial.derivative^[k] p).eval t| ≤ M) :
    |p.coeff j| ≤ (1 / (j.factorial : ℝ)) *
      (s ^ min (1 + j) (k - j) * (2 * s) ^ (k - j - min (1 + j) (k - j)) /
        ((∏ i ∈ Finset.range 5, (min ((j + 1) * 2 ^ i) (k + 1 - (j + 1) * 2 ^ i)).factorial : ℕ) : ℝ)) * M := by
  let a : ℕ → ℕ := fun i => (j + 1) * 2 ^ i
  let r : ℕ → ℕ := fun i => min (a i - 1) k
  let l : ℕ → ℕ := fun i => min (a i) (k + 1 - a i)
  have hr_step : ∀ i : ℕ, r i + l i = r (i + 1) := by
    intro i
    have hai : 1 ≤ a i := Nat.mul_pos (Nat.succ_pos j) (Nat.two_pow_pos i)
    have ha_next : a (i + 1) = 2 * a i := by simp only [a, pow_succ]; ring
    simp only [r, l, ha_next]
    omega
  have hr8 : r 8 = k := by
    simp only [r, a]
    have : 256 ≤ (j + 1) * 2 ^ 8 := by nlinarith
    omega
  have hr0 : r 0 = j := by simp only [r, a, pow_zero, mul_one]; omega
  have hback : ∀ d : ℕ, d ≤ 7 →
      ∀ t ∈ Set.Icc (-s) s, |(Polynomial.derivative^[r (8 - d)] p).eval t| ≤
        (2 * s) ^ (k - r (8 - d)) / ((∏ i ∈ Finset.Ico (8 - d) 8, (l i).factorial : ℕ) : ℝ) * M := by
    intro d
    induction d with
    | zero =>
      intro _ t ht
      simp only [Nat.sub_zero, hr8, Nat.sub_self, pow_zero, Finset.Ico_self, Finset.prod_empty,
        Nat.cast_one, div_one, one_mul]
      exact hMk t ht
    | succ d ih =>
      intro hd t ht
      have hih := ih (by omega)
      set idx := 8 - (d + 1)
      have hidx1 : idx + 1 = 8 - d := by omega
      have hIco : Finset.Ico idx 8 = insert idx (Finset.Ico (idx + 1) 8) := by
        ext x; simp; omega
      have hnotmem : idx ∉ Finset.Ico (idx + 1) 8 := by simp
      have hprod : (∏ i ∈ Finset.Ico idx 8, (l i).factorial) =
          (l idx).factorial * ∏ i ∈ Finset.Ico (idx + 1) 8, (l i).factorial := by
        rw [hIco, Finset.prod_insert hnotmem]
      have hr_le : r (idx + 1) ≤ k := min_le_right _ _
      have hsum_exp : l idx + (k - r (idx + 1)) = k - r idx := by
        have := hr_step idx; omega
      by_cases hl0 : l idx = 0
      · have hreq : r idx = r (idx + 1) := by have := hr_step idx; omega
        rw [hprod, hl0, Nat.factorial_zero, one_mul, hreq, hidx1]
        exact hih t ht
      · have hlpos : 1 ≤ l idx := by omega
        have hr_lt : r idx < k := by
          simp only [r, l] at hl0 ⊢; omega
        have hroots_idx : l idx ≤ ({u ∈ Set.Icc (-s) s | (Polynomial.derivative^[r idx] p).eval u = 0}).ncard := by
          have h1 := hroots (r idx) hr_lt
          have h2 : l idx ≤ r idx + 1 := by
            have hai : 1 ≤ a idx := Nat.mul_pos (Nat.succ_pos j) (Nat.two_pow_pos idx)
            simp only [r, l] at hr_lt ⊢; omega
          omega
        have hstep := poly_eval_Icc_le_of_roots (M := (2 * s) ^ (k - r (8 - d)) / ((∏ i ∈ Finset.Ico (8 - d) 8, (l i).factorial : ℕ) : ℝ) * M) hs (by positivity) hlpos hroots_idx
          (fun u hu => by
            rw [← Function.iterate_add_apply, Nat.add_comm, hr_step idx, hidx1]
            exact hih u hu) ht
        refine hstep.trans (le_of_eq ?_)
        rw [hprod, Nat.cast_mul, ← hidx1]
        have hpow_eq : (2 * s) ^ l idx * (2 * s) ^ (k - r (idx + 1)) = (2 * s) ^ (k - r idx) := by
          rw [← pow_add, hsum_exp]
        calc (2 * s) ^ l idx / ((l idx).factorial : ℝ) *
              ((2 * s) ^ (k - r (idx + 1)) / ((∏ i ∈ Finset.Ico (idx + 1) 8, (l i).factorial : ℕ) : ℝ) * M)
            = ((2 * s) ^ l idx * (2 * s) ^ (k - r (idx + 1))) /
              (((l idx).factorial : ℝ) * ((∏ i ∈ Finset.Ico (idx + 1) 8, (l i).factorial : ℕ) : ℝ)) * M := by ring
          _ = (2 * s) ^ (k - r idx) /
              (((l idx).factorial : ℝ) * ((∏ i ∈ Finset.Ico (idx + 1) 8, (l i).factorial : ℕ) : ℝ)) * M := by rw [hpow_eq]
  have hr1_bd := hback 7 le_rfl
  simp only [show 8 - 7 = 1 by norm_num] at hr1_bd
  have hl0_eq : l 0 = min (1 + j) (k - j) := by
    simp only [l, a, pow_zero, mul_one]; omega
  have hl0_pos : 1 ≤ l 0 := by rw [hl0_eq]; omega
  have hroots0 : l 0 ≤ ({u ∈ Set.Icc (-s) s | (Polynomial.derivative^[j] p).eval u = 0}).ncard := by
    have := hroots j hjk; rw [hl0_eq]; omega
  have hzero := poly_eval_zero_le_of_roots (M := (2 * s) ^ (k - r 1) / ((∏ i ∈ Finset.Ico 1 8, (l i).factorial : ℕ) : ℝ) * M) hs (by positivity) hl0_pos hroots0
    (fun u hu => by
      rw [← Function.iterate_add_apply, Nat.add_comm, ← hr0, hr_step 0]
      exact hr1_bd u hu)
  have hcoeff_eq : p.coeff j = (Polynomial.derivative^[j] p).eval 0 / (j.factorial : ℝ) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul]
    have hfj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos j).ne'
    field_simp [hfj]
  have hr1_eq : k - r 1 = k - j - min (1 + j) (k - j) := by
    have h1 := hr_step 0; rw [hr0, hl0_eq] at h1; rw [← h1]; omega
  have hprod8 : (l 0).factorial * ∏ i ∈ Finset.Ico 1 8, (l i).factorial =
      ∏ i ∈ Finset.range 8, (l i).factorial := by
    have hset : Finset.range 8 = insert 0 (Finset.Ico 1 8) := by ext x; simp; omega
    rw [hset, Finset.prod_insert (by simp)]
  have hprod5_le : (∏ i ∈ Finset.range 5, (l i).factorial) ≤ ∏ i ∈ Finset.range 8, (l i).factorial := by
    have hsplit : Finset.range 8 = Finset.range 5 ∪ Finset.Ico 5 8 := by
      ext x; simp; omega
    have hdisj : Disjoint (Finset.range 5) (Finset.Ico 5 8) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
    rw [hsplit, Finset.prod_union hdisj]
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ _ => Nat.factorial_pos _)
  rw [hcoeff_eq, abs_div, abs_of_pos (a := (j.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos j))]
  calc |(Polynomial.derivative^[j] p).eval 0| / (j.factorial : ℝ)
      = (1 / (j.factorial : ℝ)) * |(Polynomial.derivative^[j] p).eval 0| := by ring
    _ ≤ (1 / (j.factorial : ℝ)) *
        (s ^ l 0 / ((l 0).factorial : ℝ) *
          ((2 * s) ^ (k - r 1) / ((∏ i ∈ Finset.Ico 1 8, (l i).factorial : ℕ) : ℝ) * M)) :=
        mul_le_mul_of_nonneg_left hzero (by positivity)
    _ = (1 / (j.factorial : ℝ)) *
        (s ^ min (1 + j) (k - j) * (2 * s) ^ (k - j - min (1 + j) (k - j)) /
          ((∏ i ∈ Finset.range 8, (l i).factorial : ℕ) : ℝ)) * M := by
        rw [← hprod8, hl0_eq, hr1_eq, Nat.cast_mul]; ring
    _ ≤ (1 / (j.factorial : ℝ)) *
        (s ^ min (1 + j) (k - j) * (2 * s) ^ (k - j - min (1 + j) (k - j)) /
          ((∏ i ∈ Finset.range 5, (l i).factorial : ℕ) : ℝ)) * M := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hM
        refine div_le_div_of_nonneg_left (by positivity)
          (Nat.cast_pos.mpr (Finset.prod_pos fun _ _ => Nat.factorial_pos _)) ?_
        exact_mod_cast hprod5_le

lemma maclaurin_esymm_le {m : ℕ} (x : Fin m → ℝ) (hx : ∀ r, 0 ≤ x r) {S : ℝ}
    (hS : ∑ r : Fin m, x r ≤ S) (i : ℕ) :
    ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard i, ∏ r ∈ A, x r ≤
      (m.choose i : ℝ) * (S / (m : ℝ)) ^ i := by
  by_cases hm0 : m = 0
  · subst hm0
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have hemp : (Finset.univ : Finset (Fin 0)).powersetCard i = ∅ := by
        ext A; simp only [Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
        intro hsub hcard
        have : A.card ≤ 0 := by
          have := Finset.card_le_card hsub; simpa using this
        omega
      rw [hemp, Finset.sum_empty, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi0)]; simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    set T := ∑ r : Fin m, x r
    have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun r _ => hx r
    have hT_step : (m.choose i : ℝ) * (T / (m : ℝ)) ^ i ≤ (m.choose i : ℝ) * (S / (m : ℝ)) ^ i :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hT_nonneg hm_pos.le)
        (div_le_div_of_nonneg_right hS hm_pos.le) i) (by positivity)
    refine le_trans ?_ hT_step
    let E : (Fin m → ℝ) → ℝ := fun y =>
      ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard i, ∏ r ∈ A, y r
    let Q : (Fin m → ℝ) → ℝ := fun y => ∑ r : Fin m, (y r) ^ 2
    let K : Set (Fin m → ℝ) := {y | (∀ r, 0 ≤ y r) ∧ ∑ r : Fin m, y r = T}
    have hK_sub : K ⊆ Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) T) := by
      intro y ⟨hy0, hysum⟩ r _
      refine ⟨hy0 r, ?_⟩
      rw [← hysum]
      exact Finset.single_le_sum (fun a _ => hy0 a) (Finset.mem_univ r)
    have hK_closed : IsClosed K := by
      have h1 : IsClosed {y : Fin m → ℝ | ∀ r, 0 ≤ y r} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun r => isClosed_le continuous_const (continuous_apply r)
      have h2 : IsClosed {y : Fin m → ℝ | ∑ r : Fin m, y r = T} :=
        isClosed_eq (continuous_finsetSum _ fun r _ => continuous_apply r) continuous_const
      exact h1.inter h2
    have hK_compact : IsCompact K :=
      (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hK_closed hK_sub
    have hK_nonempty : K.Nonempty := ⟨x, hx, rfl⟩
    have hE_cont : Continuous E :=
      continuous_finsetSum _ fun A _ => continuous_finsetProd _ fun r _ => continuous_apply r
    have hQ_cont : Continuous Q :=
      continuous_finsetSum _ fun r _ => (continuous_apply r).pow 2
    obtain ⟨y₀, hy₀K, hy₀max⟩ := hK_compact.exists_isMaxOn hK_nonempty hE_cont.continuousOn
    let Kmax : Set (Fin m → ℝ) := {y ∈ K | E y = E y₀}
    have hKmax_compact : IsCompact Kmax :=
      hK_compact.of_isClosed_subset (hK_closed.inter (isClosed_eq hE_cont continuous_const)) (fun _ h => h.1)
    have hKmax_nonempty : Kmax.Nonempty := ⟨y₀, hy₀K, rfl⟩
    obtain ⟨y, hy_mem, hy_minQ⟩ := hKmax_compact.exists_isMinOn hKmax_nonempty hQ_cont.continuousOn
    have hy_const : ∀ a b : Fin m, y a = y b := by
      intro a b
      by_contra hne
      have hab : a ≠ b := fun h => hne (by rw [h])
      let avg : ℝ := (y a + y b) / 2
      let y' : Fin m → ℝ := fun r => if r = a ∨ r = b then avg else y r
      have hy'K : y' ∈ K := by
        refine ⟨fun r => ?_, ?_⟩
        · dsimp only [y']; split_ifs
          · dsimp only [avg]; linarith [hy_mem.1.1 a, hy_mem.1.1 b]
          · exact hy_mem.1.1 r
        · have hsum_eq : ∑ r : Fin m, y' r = ∑ r : Fin m, y r := by
            have h1 := Finset.add_sum_erase Finset.univ y' (Finset.mem_univ a)
            have h2 := Finset.add_sum_erase (Finset.univ.erase a) y' (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
            have h3 := Finset.add_sum_erase Finset.univ y (Finset.mem_univ a)
            have h4 := Finset.add_sum_erase (Finset.univ.erase a) y (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
            have hrest : ∑ r ∈ (Finset.univ.erase a).erase b, y' r = ∑ r ∈ (Finset.univ.erase a).erase b, y r := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hrb : r ≠ b := (Finset.mem_erase.mp hr).1
              have hra : r ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              simp [y', hra, hrb]
            have hya : y' a = (y a + y b) / 2 := by simp [y', avg]
            have hyb : y' b = (y a + y b) / 2 := by simp [y', avg]
            linarith [h1, h2, h3, h4, hrest, hya, hyb]
          rw [hsum_eq, hy_mem.1.2]
      have hE_le : E y ≤ E y' := by
        let S := (Finset.univ : Finset (Fin m)).powersetCard i
        let S00 := S.filter fun A => a ∉ A ∧ b ∉ A
        let S11 := S.filter fun A => a ∈ A ∧ b ∈ A
        let S10 := S.filter fun A => a ∈ A ∧ b ∉ A
        let S01 := S.filter fun A => a ∉ A ∧ b ∈ A
        have hsplit : ∀ f : Finset (Fin m) → ℝ,
            ∑ A ∈ S, f A = ∑ A ∈ S00, f A + ∑ A ∈ S11, f A + (∑ A ∈ S10, f A + ∑ A ∈ S01, f A) := by
          intro f
          have h1 := (Finset.sum_filter_add_sum_filter_not S (fun A => a ∈ A) f).symm
          have h2 := (Finset.sum_filter_add_sum_filter_not (S.filter fun A => a ∈ A) (fun A => b ∈ A) f).symm
          have h3 := (Finset.sum_filter_add_sum_filter_not (S.filter fun A => a ∉ A) (fun A => b ∈ A) f).symm
          simp only [Finset.filter_filter] at h2 h3
          have e11 : (S.filter fun A => a ∈ A ∧ b ∈ A) = S11 := rfl
          have e10 : (S.filter fun A => a ∈ A ∧ b ∉ A) = S10 := rfl
          have e01 : (S.filter fun A => a ∉ A ∧ b ∈ A) = S01 := rfl
          have e00 : (S.filter fun A => a ∉ A ∧ b ∉ A) = S00 := rfl
          linarith
        dsimp only [E]
        rw [hsplit, hsplit]
        have h00 : ∑ A ∈ S00, ∏ r ∈ A, y r = ∑ A ∈ S00, ∏ r ∈ A, y' r := by
          refine Finset.sum_congr rfl fun A hA => Finset.prod_congr rfl fun r hr => ?_
          have hmemA := (Finset.mem_filter.mp hA).2
          have hra : r ≠ a := fun h => hmemA.1 (h ▸ hr)
          have hrb : r ≠ b := fun h => hmemA.2 (h ▸ hr)
          simp [y', hra, hrb]
        have h11 : ∑ A ∈ S11, ∏ r ∈ A, y r ≤ ∑ A ∈ S11, ∏ r ∈ A, y' r := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hmemA := (Finset.mem_filter.mp hA).2
          have hp1 : ∏ r ∈ A, y r = y a * (y b * ∏ r ∈ (A.erase a).erase b, y r) := by
            rw [← Finset.mul_prod_erase A y hmemA.1,
              ← Finset.mul_prod_erase (A.erase a) y (Finset.mem_erase.mpr ⟨hab.symm, hmemA.2⟩)]
          have hp2 : ∏ r ∈ A, y' r = y' a * (y' b * ∏ r ∈ (A.erase a).erase b, y' r) := by
            rw [← Finset.mul_prod_erase A y' hmemA.1,
              ← Finset.mul_prod_erase (A.erase a) y' (Finset.mem_erase.mpr ⟨hab.symm, hmemA.2⟩)]
          have hrest : ∏ r ∈ (A.erase a).erase b, y' r = ∏ r ∈ (A.erase a).erase b, y r := by
            refine Finset.prod_congr rfl fun r hr => ?_
            have hrb : r ≠ b := (Finset.mem_erase.mp hr).1
            have hra : r ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            simp [y', hra, hrb]
          rw [hp1, hp2, hrest]
          have hya : y' a = avg := by simp [y']
          have hyb : y' b = avg := by simp [y']
          rw [hya, hyb]
          have hnn : 0 ≤ ∏ r ∈ (A.erase a).erase b, y r := Finset.prod_nonneg fun r _ => hy_mem.1.1 r
          have havg_ge : y a * y b ≤ avg * avg := by
            dsimp only [avg]; nlinarith [sq_nonneg (y a - y b)]
          nlinarith
        have h1001 : ∑ A ∈ S10, ∏ r ∈ A, y r + ∑ A ∈ S01, ∏ r ∈ A, y r =
            ∑ A ∈ S10, ∏ r ∈ A, y' r + ∑ A ∈ S01, ∏ r ∈ A, y' r := by
          have hbij : ∀ f : Fin m → ℝ, ∑ A ∈ S01, ∏ r ∈ A, f r =
              ∑ A ∈ S10, f b * ∏ r ∈ A.erase a, f r := by
            intro f
            refine Finset.sum_bij (fun A _ => insert a (A.erase b)) ?_ ?_ ?_ ?_
            · intro A hA
              have ⟨hAS, haA, hbA⟩ := Finset.mem_filter.mp hA
              have hcardA := (Finset.mem_powersetCard.mp hAS).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
                Finset.mem_insert_self _ _, fun h => ?_⟩
              · rw [Finset.card_insert_of_notMem (fun h => haA (Finset.mem_erase.mp h).2),
                  Finset.card_erase_of_mem hbA]
                have : 1 ≤ A.card := Finset.one_le_card.mpr ⟨b, hbA⟩
                omega
              · rcases Finset.mem_insert.mp h with hba | hmem
                · exact hab hba.symm
                · exact (Finset.mem_erase.mp hmem).1 rfl
            · intro A₁ hA₁ A₂ hA₂ heq
              have ⟨_, ha1, hb1⟩ := Finset.mem_filter.mp hA₁
              have ⟨_, ha2, hb2⟩ := Finset.mem_filter.mp hA₂
              have her := congrArg (fun X => X.erase a) heq
              rw [Finset.erase_insert (fun h => ha1 (Finset.mem_erase.mp h).2),
                Finset.erase_insert (fun h => ha2 (Finset.mem_erase.mp h).2)] at her
              have hins := congrArg (fun X => insert b X) her
              rwa [Finset.insert_erase hb1, Finset.insert_erase hb2] at hins
            · intro B hB
              have ⟨hBS, haB, hbB⟩ := Finset.mem_filter.mp hB
              have hcardB := (Finset.mem_powersetCard.mp hBS).2
              refine ⟨insert b (B.erase a), ?_, ?_⟩
              · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
                  fun h => ?_, Finset.mem_insert_self _ _⟩
                · rw [Finset.card_insert_of_notMem (fun h => hbB (Finset.mem_erase.mp h).2),
                    Finset.card_erase_of_mem haB]
                  have : 1 ≤ B.card := Finset.one_le_card.mpr ⟨a, haB⟩
                  omega
                · rcases Finset.mem_insert.mp h with hab' | hmem
                  · exact hab hab'
                  · exact (Finset.mem_erase.mp hmem).1 rfl
              · rw [Finset.erase_insert (fun h => hbB (Finset.mem_erase.mp h).2),
                  Finset.insert_erase haB]
            · intro A hA
              have ⟨_, haA, hbA⟩ := Finset.mem_filter.mp hA
              rw [Finset.erase_insert (fun h => haA (Finset.mem_erase.mp h).2),
                Finset.mul_prod_erase A f hbA]
          rw [hbij y, hbij y']
          have h10 : ∀ f : Fin m → ℝ, ∑ A ∈ S10, ∏ r ∈ A, f r = ∑ A ∈ S10, f a * ∏ r ∈ A.erase a, f r := by
            intro f
            refine Finset.sum_congr rfl fun A hA => ?_
            rw [Finset.mul_prod_erase A f (Finset.mem_filter.mp hA).2.1]
          rw [h10 y, h10 y', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun A hA => ?_
          have hrest : ∏ r ∈ A.erase a, y' r = ∏ r ∈ A.erase a, y r := by
            refine Finset.prod_congr rfl fun r hr => ?_
            have hra : r ≠ a := (Finset.mem_erase.mp hr).1
            have hrb : r ≠ b := fun h => (Finset.mem_filter.mp hA).2.2 (h ▸ (Finset.mem_erase.mp hr).2)
            simp [y', hra, hrb]
          have hya : y' a = avg := by simp [y']
          have hyb : y' b = avg := by simp [y']
          rw [hrest, hya, hyb]; dsimp only [avg]; ring
        linarith
      have hy'Kmax : y' ∈ Kmax := ⟨hy'K, le_antisymm (hy₀max hy'K) (hy_mem.2.symm ▸ hE_le)⟩
      have hQ_lt : Q y' < Q y := by
        dsimp only [Q]
        have h1 := Finset.add_sum_erase Finset.univ (fun r => (y' r) ^ 2) (Finset.mem_univ a)
        have h2 := Finset.add_sum_erase (Finset.univ.erase a) (fun r => (y' r) ^ 2)
          (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
        have h3 := Finset.add_sum_erase Finset.univ (fun r => (y r) ^ 2) (Finset.mem_univ a)
        have h4 := Finset.add_sum_erase (Finset.univ.erase a) (fun r => (y r) ^ 2)
          (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
        have hrest : ∑ r ∈ (Finset.univ.erase a).erase b, (y' r) ^ 2 =
            ∑ r ∈ (Finset.univ.erase a).erase b, (y r) ^ 2 := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrb : r ≠ b := (Finset.mem_erase.mp hr).1
          have hra : r ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [y', hra, hrb]
        have hya : y' a = (y a + y b) / 2 := by simp [y', avg]
        have hyb : y' b = (y a + y b) / 2 := by simp [y', avg]
        rw [hya] at h1; rw [hyb] at h2
        have hsq : 0 < (y a - y b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        nlinarith [h1, h2, h3, h4, hrest, hsq]
      exact not_lt.mpr (hy_minQ hy'Kmax) hQ_lt
    have hy_val : ∀ r : Fin m, y r = T / (m : ℝ) := by
      intro r
      have hsum := hy_mem.1.2
      have hconst : ∑ s : Fin m, y s = (m : ℝ) * y r := by
        calc ∑ s : Fin m, y s = ∑ _s : Fin m, y r := Finset.sum_congr rfl fun s _ => hy_const s r
          _ = (m : ℝ) * y r := by simp [Finset.card_univ, Fintype.card_fin]
      rw [hconst] at hsum
      field_simp [hm_pos.ne']; linarith
    have hEx_le : E x ≤ E y := by rw [hy_mem.2]; exact hy₀max ⟨hx, rfl⟩
    refine hEx_le.trans (le_of_eq ?_)
    dsimp only [E]
    calc ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard i, ∏ r ∈ A, y r
        = ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard i, (T / (m : ℝ)) ^ i := by
          refine Finset.sum_congr rfl fun A hA => ?_
          rw [Finset.prod_congr rfl fun r _ => hy_val r, Finset.prod_const,
            (Finset.mem_powersetCard.mp hA).2]
      _ = (m.choose i : ℝ) * (T / (m : ℝ)) ^ i := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/- Section 6: Operator Inversion and Coefficient Bound |α_m| ≤ 6 / 4^m -/

noncomputable def alpha : ℕ → ℝ
  | 0 => 1
  | m + 1 => - ∑ q : Fin (m + 1),
      ((-1 : ℝ) ^ (q.1 + 1) / ((2 * (q.1 + 1) + 1).factorial : ℝ)) * alpha (m - q.1)

noncomputable def beta : ℕ → ℝ
  | 0 => 1
  | m + 1 => ∑ q : Fin (m + 1),
      (1 / ((2 * (q.1 + 1) + 1).factorial : ℝ)) * beta (m - q.1)

lemma beta_nonneg : ∀ m : ℕ, 0 ≤ beta m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [beta]
    | succ m =>
      simp only [beta]
      exact Finset.sum_nonneg fun q _ => mul_nonneg (by positivity) (ih (m - q.1) (by omega))

lemma abs_alpha_le_beta : ∀ m : ℕ, |alpha m| ≤ beta m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [alpha, beta]
    | succ m =>
      simp only [alpha, beta, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      exact mul_le_mul_of_nonneg_left (ih (m - q.1) (by omega)) (by positivity)

lemma alpha_conv : ∀ M : ℕ, 1 ≤ M →
    ∑ q ∈ Finset.range (M + 1), ((-1 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ)) * alpha (M - q) = 0 := by
  intro M hM
  cases M with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ', pow_zero, Nat.mul_zero, zero_add, Nat.factorial_one,
      Nat.cast_one, div_one, one_mul, Nat.sub_zero]
    simp only [alpha]
    rw [← Fin.sum_univ_eq_sum_range]
    have hsub : ∀ q : Fin (m + 1), m + 1 - (q.1 + 1) = m - q.1 := fun q => by omega
    simp_rw [hsub]
    ring

lemma four_pow_div_fact_tail (q : ℕ) (hq : 4 ≤ q) :
    (4 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ) ≤
      (4 : ℝ) ^ 4 / ((9 : ℕ).factorial : ℝ) * ((1 / 4 : ℝ) ^ (q - 4)) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (4 : ℝ) ^ (k + 1) / ((2 * (k + 1) + 1).factorial : ℝ) =
        (4 : ℝ) / (((2 * k + 2) * (2 * k + 3) : ℕ) : ℝ) * ((4 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) := by
      have hf : (2 * (k + 1) + 1).factorial = (2 * k + 3) * ((2 * k + 2) * (2 * k + 1).factorial) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
          show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
      rw [hf, pow_succ]
      push_cast
      have h1 : ((2 * k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      have h2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      have h3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
      field_simp [h1, h2, h3]
    have hratio : (4 : ℝ) / (((2 * k + 2) * (2 * k + 3) : ℕ) : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 16 ≤ (2 * k + 2) * (2 * k + 3) := by nlinarith
      exact_mod_cast (show 4 * 4 ≤ 1 * ((2 * k + 2) * (2 * k + 3)) by omega)
    rw [hstep, show k + 1 - 4 = (k - 4) + 1 by omega, pow_succ]
    calc (4 : ℝ) / (((2 * k + 2) * (2 * k + 3) : ℕ) : ℝ) * ((4 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ))
        ≤ (1 / 4 : ℝ) * ((4 : ℝ) ^ 4 / ((9 : ℕ).factorial : ℝ) * (1 / 4 : ℝ) ^ (k - 4)) :=
          mul_le_mul hratio ih (by positivity) (by norm_num)
      _ = (4 : ℝ) ^ 4 / ((9 : ℕ).factorial : ℝ) * ((1 / 4 : ℝ) ^ (k - 4) * (1 / 4 : ℝ)) := by ring

lemma sum_four_pow_div_fact_le (M : ℕ) :
    ∑ q ∈ Finset.Icc 1 M, (4 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ) ≤ 5 / 6 := by
  by_cases hM : M ≤ 3
  · have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 3 := Finset.Icc_subset_Icc_right hM
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    norm_num [Finset.sum_Icc_succ_top, Nat.factorial]
  · push Not at hM
    have hsplit : Finset.Icc 1 M = Finset.Icc 1 3 ∪ Finset.Icc 4 M := by
      ext x; simp; omega
    have hdisj : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 M) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhead : ∑ q ∈ Finset.Icc 1 3, (4 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ) = 256 / 315 := by
      norm_num [Finset.sum_Icc_succ_top, Nat.factorial]
    have htail : ∑ q ∈ Finset.Icc 4 M, (4 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ) ≤
        (4 : ℝ) ^ 4 / ((9 : ℕ).factorial : ℝ) * (4 / 3) := by
      calc ∑ q ∈ Finset.Icc 4 M, (4 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ)
          ≤ ∑ q ∈ Finset.Icc 4 M, (4 : ℝ) ^ 4 / ((9 : ℕ).factorial : ℝ) * ((1 / 4 : ℝ) ^ (q - 4)) :=
            Finset.sum_le_sum fun q hq => four_pow_div_fact_tail q (Finset.mem_Icc.mp hq).1
        _ = (4 : ℝ) ^ 4 / ((9 : ℕ).factorial : ℝ) * ∑ q ∈ Finset.Icc 4 M, (1 / 4 : ℝ) ^ (q - 4) := by
            rw [← Finset.mul_sum]
        _ = (4 : ℝ) ^ 4 / ((9 : ℕ).factorial : ℝ) * ∑ r ∈ Finset.range (M - 3), (1 / 4 : ℝ) ^ r := by
            congr 1
            refine Finset.sum_bij (fun q _ => q - 4) ?_ ?_ ?_ ?_
            · intro q hq; simp at hq ⊢; omega
            · intro q₁ hq₁ q₂ hq₂ h; simp at hq₁ hq₂; omega
            · intro r hr; refine ⟨r + 4, ?_, by omega⟩; simp at hr ⊢; omega
            · intro q _; rfl
        _ ≤ (4 : ℝ) ^ 4 / ((9 : ℕ).factorial : ℝ) * (4 / 3) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
            have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (M - 3) := by positivity
            have hden : (1 / 4 : ℝ) - 1 = -(3 / 4) := by norm_num
            rw [hden]
            linarith
    rw [hhead]
    have hnum : (256 / 315 : ℝ) + (4 : ℝ) ^ 4 / ((9 : ℕ).factorial : ℝ) * (4 / 3) ≤ 5 / 6 := by
      norm_num [Nat.factorial]
    linarith

lemma sum_beta_mul_four_pow_le : ∀ M : ℕ, ∑ r ∈ Finset.range (M + 1), beta r * (4 : ℝ) ^ r ≤ 6 := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    cases M with
    | zero => simp [beta]
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [beta, pow_zero, mul_one]
      have hswap : ∑ r ∈ Finset.range (m + 1),
          (∑ q : Fin (r + 1), (1 / ((2 * (q.1 + 1) + 1).factorial : ℝ)) * beta (r - q.1)) * (4 : ℝ) ^ (r + 1) =
          ∑ q ∈ Finset.Icc 1 (m + 1),
            ((4 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ)) *
              (∑ s ∈ Finset.range (m + 2 - q), beta s * (4 : ℝ) ^ s) := by
        have h1 : ∀ r ∈ Finset.range (m + 1),
            (∑ q : Fin (r + 1), (1 / ((2 * (q.1 + 1) + 1).factorial : ℝ)) * beta (r - q.1)) * (4 : ℝ) ^ (r + 1) =
            ∑ q ∈ Finset.Icc 1 (r + 1), ((4 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ)) * (beta (r + 1 - q) * (4 : ℝ) ^ (r + 1 - q)) := by
          intro r _
          rw [Finset.sum_mul]
          refine Finset.sum_bij (fun q _ => q.1 + 1) ?_ ?_ ?_ ?_
          · intro q _; simp; omega
          · intro q₁ _ q₂ _ h; ext; omega
          · intro q hq; simp at hq; refine ⟨⟨q - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
          · intro q _
            have hq2 := q.2
            have hexp : (4 : ℝ) ^ (r + 1) = (4 : ℝ) ^ (q.1 + 1) * (4 : ℝ) ^ (r - q.1) := by
              rw [← pow_add]; congr 1; omega
            have hsub : r + 1 - (q.1 + 1) = r - q.1 := by omega
            rw [hsub, hexp]; ring
        rw [Finset.sum_congr rfl h1]
        have h2 : ∀ r ∈ Finset.range (m + 1),
            ∑ q ∈ Finset.Icc 1 (r + 1), ((4 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ)) * (beta (r + 1 - q) * (4 : ℝ) ^ (r + 1 - q)) =
            ∑ q ∈ Finset.Icc 1 (m + 1), if q ≤ r + 1 then
              ((4 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ)) * (beta (r + 1 - q) * (4 : ℝ) ^ (r + 1 - q)) else 0 := by
          intro r hr
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext q; simp at hr ⊢; omega
        rw [Finset.sum_congr rfl h2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_bij (fun r _ => r + 1 - q) ?_ ?_ ?_ ?_
        · intro r hr; simp at hr hq ⊢; omega
        · intro r₁ hr₁ r₂ hr₂ h; simp at hr₁ hr₂ hq; omega
        · intro s hs; simp at hs hq; refine ⟨s + q - 1, ?_, by omega⟩; simp; omega
        · intro r _; rfl
      rw [hswap]
      have hle : ∑ q ∈ Finset.Icc 1 (m + 1),
          ((4 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ)) *
            (∑ s ∈ Finset.range (m + 2 - q), beta s * (4 : ℝ) ^ s) ≤
          ∑ q ∈ Finset.Icc 1 (m + 1), ((4 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ)) * 6 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 := (Finset.mem_Icc.mp hq).1
        have hqm := (Finset.mem_Icc.mp hq).2
        have hih := ih (m + 1 - q) (by omega)
        rw [show m + 1 - q + 1 = m + 2 - q by omega] at hih
        exact mul_le_mul_of_nonneg_left hih (by positivity)
      rw [← Finset.sum_mul] at hle
      have h56 := sum_four_pow_div_fact_le (m + 1)
      linarith

lemma abs_alpha_le (m : ℕ) : |alpha m| ≤ 6 / (4 : ℝ) ^ m := by
  have h1 : |alpha m| * (4 : ℝ) ^ m ≤ 6 := by
    calc |alpha m| * (4 : ℝ) ^ m ≤ beta m * (4 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (abs_alpha_le_beta m) (by positivity)
      _ ≤ ∑ r ∈ Finset.range (m + 1), beta r * (4 : ℝ) ^ r :=
          Finset.single_le_sum (fun r _ => mul_nonneg (beta_nonneg r) (by positivity))
            (Finset.mem_range.mpr (Nat.lt_succ_self m))
      _ ≤ 6 := sum_beta_mul_four_pow_le m
  exact (le_div_iff₀ (by positivity)).mpr h1

lemma poly_taylor_shift (A : ℂ[X]) (c : ℂ) :
    A.comp (X + C c) =
      ∑ r ∈ Finset.range (A.natDegree + 1),
        C (c ^ r / (r.factorial : ℂ)) * (Polynomial.derivative^[r] A) := by
  ext j
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ r ∈ Finset.range (A.natDegree + 1),
      (C (c ^ r / (r.factorial : ℂ)) * (Polynomial.derivative^[r] A)).coeff j =
        A.coeff (j + r) * ((j + r).choose j : ℂ) * c ^ r := by
    intro r _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
    have hch : (((j + r).descFactorial r : ℕ) : ℂ) / (r.factorial : ℂ) = (((j + r).choose j : ℕ) : ℂ) := by
      have h1 : (j + r).descFactorial r = r.factorial * (j + r).choose r := Nat.descFactorial_eq_factorial_mul_choose (j + r) r
      have h2 : (j + r).choose j = (j + r).choose r := by
        rw [← Nat.choose_symm_add, Nat.add_comm]
      rw [h2, h1, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos r).ne')]
    calc c ^ r / (r.factorial : ℂ) * ((((j + r).descFactorial r : ℕ) : ℂ) * A.coeff (j + r))
        = A.coeff (j + r) * ((((j + r).descFactorial r : ℕ) : ℂ) / (r.factorial : ℂ)) * c ^ r := by ring
      _ = A.coeff (j + r) * ((j + r).choose j : ℂ) * c ^ r := by rw [hch]
  rw [Finset.sum_congr rfl hterm]
  conv_lhs => rw [Polynomial.as_sum_range A]
  simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  have hcomp : ∀ d ∈ Finset.range (A.natDegree + 1),
      ((C (A.coeff d) * X ^ d).comp (X + C c)).coeff j =
        if j ≤ d then A.coeff d * (d.choose j : ℂ) * c ^ (d - j) else 0 := by
    intro d _
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul, add_pow, Polynomial.finsetSum_coeff]
    have hinner : ∀ i ∈ Finset.range (d + 1),
        (X ^ i * C c ^ (d - i) * ((d.choose i : ℕ) : ℂ[X])).coeff j =
          if i = j then (d.choose j : ℂ) * c ^ (d - j) else 0 := by
      intro i _
      rw [← map_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul, mul_comm (X ^ i),
        Polynomial.coeff_C_mul_X_pow]
      by_cases h : i = j
      · subst h; simp [mul_comm]
      · rw [if_neg (Ne.symm h), if_neg h]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    split_ifs with hj1 hj2
    · ring
    · simp at hj1; omega
    · simp at hj1; omega
    · simp
  rw [Finset.sum_congr rfl hcomp, ← Finset.sum_filter]
  have hzero_hi : ∑ r ∈ Finset.range (A.natDegree + 1), A.coeff (j + r) * ((j + r).choose j : ℂ) * c ^ r =
      ∑ r ∈ (Finset.range (A.natDegree + 1)).filter (fun r => j + r ≤ A.natDegree),
        A.coeff (j + r) * ((j + r).choose j : ℂ) * c ^ r := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (A.natDegree + 1)) (fun r => j + r ≤ A.natDegree)]
    have h0 : ∑ r ∈ (Finset.range (A.natDegree + 1)).filter (fun r => ¬(j + r ≤ A.natDegree)),
        A.coeff (j + r) * ((j + r).choose j : ℂ) * c ^ r = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hlt : A.natDegree < j + r := not_le.mp (Finset.mem_filter.mp hr).2
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul, zero_mul]
    rw [h0, add_zero]
  rw [hzero_hi]
  refine Finset.sum_bij (fun d _ => d - j) ?_ ?_ ?_ ?_
  · intro d hd; simp at hd ⊢; omega
  · intro d₁ hd₁ d₂ hd₂ h; simp at hd₁ hd₂; omega
  · intro r hr; simp at hr; refine ⟨j + r, ?_, by omega⟩; simp; omega
  · intro d hd; simp at hd; rw [Nat.add_sub_cancel' hd.2]

lemma poly_operator_inversion {k : ℕ} (A₀ D : ℂ[X]) (hdeg : A₀.natDegree < k) {η : ℝ} (hη : η ≠ 0)
    (hdiff : A₀.comp (X + C (Complex.I * (η : ℂ))) - A₀.comp (X - C (Complex.I * (η : ℂ))) =
      C (2 * Complex.I) * D) :
    A₀.derivative =
      ∑ m ∈ Finset.range k, C ((alpha m : ℂ) * (η : ℂ) ^ (2 * m)) *
        (Polynomial.derivative^[2 * m] (C ((η : ℂ)⁻¹) * D)) := by
  have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hshift : C ((η : ℂ)⁻¹) * D =
      ∑ q ∈ Finset.range k,
        C (((-1 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ) : ℂ) * (η : ℂ) ^ (2 * q)) *
          (Polynomial.derivative^[2 * q] A₀.derivative) := by
    have ht1 := poly_taylor_shift A₀ (Complex.I * (η : ℂ))
    have ht2 := poly_taylor_shift A₀ (-(Complex.I * (η : ℂ)))
    rw [show X - C (Complex.I * (η : ℂ)) = X + C (-(Complex.I * (η : ℂ))) by simp [sub_eq_add_neg]] at hdiff
    rw [ht1, ht2, ← Finset.sum_sub_distrib] at hdiff
    have hmul : C (2 * Complex.I * (η : ℂ)) * (C ((η : ℂ)⁻¹) * D) = C (2 * Complex.I) * D := by
      rw [← mul_assoc, ← map_mul]
      congr 1; field_simp [hηC]
    have hmul_rhs : C (2 * Complex.I * (η : ℂ)) *
        ∑ q ∈ Finset.range k,
          C (((-1 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ) : ℂ) * (η : ℂ) ^ (2 * q)) *
            (Polynomial.derivative^[2 * q] A₀.derivative) =
        ∑ r ∈ Finset.range (A₀.natDegree + 1),
          (C ((Complex.I * (η : ℂ)) ^ r / (r.factorial : ℂ)) * (Polynomial.derivative^[r] A₀) -
           C ((-(Complex.I * (η : ℂ))) ^ r / (r.factorial : ℂ)) * (Polynomial.derivative^[r] A₀)) := by
      have hterm_sub : ∀ r : ℕ,
          C ((Complex.I * (η : ℂ)) ^ r / (r.factorial : ℂ)) * (Polynomial.derivative^[r] A₀) -
          C ((-(Complex.I * (η : ℂ))) ^ r / (r.factorial : ℂ)) * (Polynomial.derivative^[r] A₀) =
          if r % 2 = 1 then
            C (2 * Complex.I * (η : ℂ) * (((-1 : ℝ) ^ (r / 2) / (r.factorial : ℝ) : ℂ) * (η : ℂ) ^ (2 * (r / 2)))) *
              (Polynomial.derivative^[r] A₀)
          else 0 := by
        intro r
        rw [← sub_mul, ← map_sub]
        rcases Nat.even_or_odd r with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · rw [if_neg (by omega), show q + q = 2 * q by omega, neg_pow,
            show (-1 : ℂ) ^ (2 * q) = 1 by rw [pow_mul]; norm_num, one_mul, sub_self, map_zero, zero_mul]
        · have hodd : (2 * q + 1) % 2 = 1 := by omega
          have hdiv : (2 * q + 1) / 2 = q := by omega
          rw [if_pos hodd, hdiv]
          congr 2
          have hI : (Complex.I : ℂ) ^ (2 * q + 1) = (-1 : ℂ) ^ q * Complex.I := by
            rw [pow_succ, pow_mul, Complex.I_sq]
          rw [neg_pow, show (-1 : ℂ) ^ (2 * q + 1) = -1 by rw [pow_succ, pow_mul]; norm_num,
            mul_pow, hI]
          push_cast; ring
      simp_rw [hterm_sub]
      rw [Finset.mul_sum]
      have hsum_k : ∑ q ∈ Finset.range k,
          C (2 * Complex.I * (η : ℂ)) *
            (C (((-1 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ) : ℂ) * (η : ℂ) ^ (2 * q)) *
              (Polynomial.derivative^[2 * q] A₀.derivative)) =
          ∑ r ∈ Finset.range (2 * k),
            if r % 2 = 1 then
              C (2 * Complex.I * (η : ℂ) * (((-1 : ℝ) ^ (r / 2) / (r.factorial : ℝ) : ℂ) * (η : ℂ) ^ (2 * (r / 2)))) *
                (Polynomial.derivative^[r] A₀)
            else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun q _ => 2 * q + 1) ?_ ?_ ?_ ?_
        · intro q hq; simp at hq ⊢; omega
        · intro q₁ _ q₂ _ h; omega
        · intro r hr; simp at hr; refine ⟨r / 2, ?_, by omega⟩; simp; omega
        · intro q _
          rw [show (2 * q + 1) / 2 = q by omega, ← mul_assoc, ← map_mul,
            ← Function.iterate_succ_apply Polynomial.derivative (2 * q) A₀]
      rw [hsum_k]
      have hzero_hi : ∀ r : ℕ, A₀.natDegree < r → Polynomial.derivative^[r] A₀ = 0 := by
        intro r hr
        ext d
        rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, Polynomial.coeff_zero]
      have hsub : Finset.range (A₀.natDegree + 1) ⊆ Finset.range (2 * k) :=
        Finset.range_mono (by omega)
      refine (Finset.sum_subset hsub fun r hr hnot => ?_).symm
      simp only [Finset.mem_range, not_lt] at hnot
      split_ifs
      · rw [hzero_hi r (by omega), mul_zero]
      · rfl
    have heq : C (2 * Complex.I * (η : ℂ)) * (C ((η : ℂ)⁻¹) * D) =
        C (2 * Complex.I * (η : ℂ)) *
          ∑ q ∈ Finset.range k,
            C (((-1 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ) : ℂ) * (η : ℂ) ^ (2 * q)) *
              (Polynomial.derivative^[2 * q] A₀.derivative) := by
      rw [hmul, hmul_rhs, hdiff]
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (mul_ne_zero h2I hηC)) heq
  rw [hshift]
  have hlin_sum : ∀ (l : ℕ) (S : Finset ℕ) (f : ℕ → ℂ[X]),
      Polynomial.derivative^[l] (∑ q ∈ S, f q) = ∑ q ∈ S, Polynomial.derivative^[l] (f q) := by
    intro l S f
    induction l with
    | zero => simp
    | succ l ih => rw [Function.iterate_succ_apply', ih, map_sum]; simp [Function.iterate_succ_apply']
  have hlin_C : ∀ (l : ℕ) (c : ℂ) (P : ℂ[X]),
      Polynomial.derivative^[l] (C c * P) = C c * Polynomial.derivative^[l] P := by
    intro l c P
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Function.iterate_succ_apply']
  simp_rw [hlin_sum, hlin_C, Finset.mul_sum, ← mul_assoc, ← map_mul, ← Function.iterate_add_apply]
  have hzero_hi : ∀ M : ℕ, k ≤ 2 * M → Polynomial.derivative^[2 * M] A₀.derivative = 0 := by
    intro M hM
    ext d
    rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul, Polynomial.coeff_zero]
    have hlt : A₀.derivative.natDegree < d + 2 * M :=
      lt_of_le_of_lt (Polynomial.natDegree_derivative_le A₀) (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  have hgroup : ∑ m ∈ Finset.range k, ∑ q ∈ Finset.range k,
      C ((alpha m : ℂ) * (η : ℂ) ^ (2 * m) *
        ((((-1 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ) : ℂ)) * (η : ℂ) ^ (2 * q))) *
        (Polynomial.derivative^[2 * m + 2 * q] A₀.derivative) =
      ∑ M ∈ Finset.range k,
        C (((∑ q ∈ Finset.range (M + 1), ((-1 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ)) * alpha (M - q) : ℝ) : ℂ) *
          (η : ℂ) ^ (2 * M)) * (Polynomial.derivative^[2 * M] A₀.derivative) := by
    have htrim : ∀ m ∈ Finset.range k,
        ∑ q ∈ Finset.range k,
          C ((alpha m : ℂ) * (η : ℂ) ^ (2 * m) *
            ((((-1 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ) : ℂ)) * (η : ℂ) ^ (2 * q))) *
            (Polynomial.derivative^[2 * m + 2 * q] A₀.derivative) =
        ∑ q ∈ Finset.range (k - m),
          C ((alpha m : ℂ) * (η : ℂ) ^ (2 * m) *
            ((((-1 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ) : ℂ)) * (η : ℂ) ^ (2 * q))) *
            (Polynomial.derivative^[2 * (m + q)] A₀.derivative) := by
      intro m hm
      have hsub : Finset.range (k - m) ⊆ Finset.range k := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun q _ => by rw [mul_add]
      · intro q hqk hnot
        simp only [Finset.mem_range, not_lt] at hnot
        rw [show 2 * m + 2 * q = 2 * (m + q) by ring, hzero_hi (m + q) (by omega), mul_zero]
    rw [Finset.sum_congr rfl htrim]
    rw [Finset.sum_sigma']
    have hrhs_expand : ∑ M ∈ Finset.range k,
        C (((∑ q ∈ Finset.range (M + 1), ((-1 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ)) * alpha (M - q) : ℝ) : ℂ) *
          (η : ℂ) ^ (2 * M)) * (Polynomial.derivative^[2 * M] A₀.derivative) =
        ∑ p ∈ (Finset.range k).sigma (fun M => Finset.range (M + 1)),
          C ((((-1 : ℝ) ^ p.2 / ((2 * p.2 + 1).factorial : ℝ) : ℂ)) * (alpha (p.1 - p.2) : ℂ) * (η : ℂ) ^ (2 * p.1)) *
            (Polynomial.derivative^[2 * p.1] A₀.derivative) := by
      symm
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_mul, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      push_cast; rfl
    rw [hrhs_expand]
    refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp; simp at hp ⊢; omega
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨m₁, q₁⟩; rcases p₂ with ⟨m₂, q₂⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      refine Sigma.ext ?_ (heq_of_eq h.2)
      dsimp; omega
    · intro p hp
      rcases p with ⟨M, q⟩; simp at hp
      refine ⟨⟨M - q, q⟩, ?_, ?_⟩
      · simp; omega
      · refine Sigma.ext ?_ (heq_of_eq rfl)
        dsimp; omega
    · intro p _
      rcases p with ⟨m, q⟩
      simp only [Nat.add_sub_cancel]
      congr 2
      rw [show 2 * (m + q) = 2 * m + 2 * q by ring, pow_add]
      ring
  rw [hgroup]
  cases k with
  | zero => omega
  | succ k' =>
    rw [Finset.sum_range_succ']
    have htail : ∑ M ∈ Finset.range k',
        C (((∑ q ∈ Finset.range (M + 1 + 1), ((-1 : ℝ) ^ q / ((2 * q + 1).factorial : ℝ)) * alpha (M + 1 - q) : ℝ) : ℂ) *
          (η : ℂ) ^ (2 * (M + 1))) * (Polynomial.derivative^[2 * (M + 1)] A₀.derivative) = 0 := by
      refine Finset.sum_eq_zero fun M _ => ?_
      rw [alpha_conv (M + 1) (by omega), Complex.ofReal_zero, zero_mul, map_zero, zero_mul]
    rw [htail, zero_add]
    simp [alpha]



/- Section 7: Assembly of H2 -/

lemma descFactorial_mul_factorial_sub {a b : ℕ} (h : b ≤ a) :
    a.descFactorial b * (a - b).factorial = a.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm b.factorial]
  exact Nat.choose_mul_factorial_mul_factorial h

lemma monic_deriv_eq_prod {n k : ℕ} (hkn : k ≤ n)
    (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    (ξ : Fin (n - k) → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) =
      (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots) :
    C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G) =
      ∏ i : Fin (n - k), (X - C (ξ i)) := by
  let P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)
  have hP_deg : P.natDegree = n - k := by
    have hcoeff : P.coeff (n - k) = 1 := by
      simp only [P, Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative,
        Nat.sub_add_cancel hkn, nsmul_eq_mul]
      have hgn : G.coeff n = 1 := by rw [← hdG]; exact hG.leadingCoeff
      rw [hgn, mul_one]
      have hdf : (n.descFactorial k : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkn).ne'
      rw [inv_mul_cancel₀ hdf]
    have hle : P.natDegree ≤ n - k :=
      (Polynomial.natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative_le G k).trans (by omega))
    have hge : n - k ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
    exact le_antisymm hle hge
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg]
    simp only [P, Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative,
      Nat.sub_add_cancel hkn, nsmul_eq_mul]
    have hgn : G.coeff n = 1 := by rw [← hdG]; exact hG.leadingCoeff
    rw [hgn, mul_one]
    have hdf : (n.descFactorial k : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkn).ne'
    rw [inv_mul_cancel₀ hdf]
  have hcard : P.roots.card = P.natDegree := by
    rw [← hξ, hP_deg]; simp
  have heq := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP_monic hcard
  rw [← hξ] at heq
  change P = _
  rw [← heq]
  simp only [Fin.prod_univ_def, List.ofFn_eq_map, Multiset.map_coe, Multiset.prod_coe, List.map_map]
  rfl

lemma phase_lift_roots_in_Ioo {n k : ℕ} (hkn : k ≤ n) {s θ h : ℝ} (hs : 0 < s)
    (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    (ξ : Fin (n - k) → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) =
      (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots)
    (hne : ∀ i : Fin (n - k), h ≠ (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i).im) :
    (∑ i : Fin (n - k), phaseDrop1 s θ h (ξ i)) - 1 ≤
      (({x ∈ Set.Ioo (-s) s | (Polynomial.derivative^[k] (slicePolyR G θ h)).eval x = 0}).ncard : ℝ) := by
  by_cases hV1 : ∑ i : Fin (n - k), phaseDrop1 s θ h (ξ i) ≤ 1
  · linarith [Nat.cast_nonneg (α := ℝ) ({x ∈ Set.Ioo (-s) s | (Polynomial.derivative^[k] (slicePolyR G θ h)).eval x = 0}).ncard]
  · push Not at hV1
    let w : Fin (n - k) → ℂ := fun i => Complex.exp (-(θ : ℂ) * Complex.I) * ξ i
    let φi : Fin (n - k) → ℝ → ℝ := fun i x =>
      if 0 < h - (w i).im then Real.pi / 2 - Real.arctan ((x - (w i).re) / (h - (w i).im))
      else -(Real.pi / 2) - Real.arctan ((x - (w i).re) / (h - (w i).im))
    let φ : ℝ → ℝ := fun x => (n : ℝ) * θ + ∑ i : Fin (n - k), φi i x
    let R : ℝ → ℝ := fun x =>
      (n.descFactorial k : ℝ) * ∏ i : Fin (n - k), Real.sqrt ((x - (w i).re) ^ 2 + (h - (w i).im) ^ 2)
    have hR_pos : ∀ x : ℝ, 0 < R x := by
      intro x
      refine mul_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hkn)) ?_
      refine Finset.prod_pos fun i _ => Real.sqrt_pos.mpr ?_
      have hd : (h - (w i).im) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr (hne i))
      positivity
    have heval_sin : ∀ x : ℝ, (Polynomial.derivative^[k] (slicePolyR G θ h)).eval x = R x * Real.sin (φ x) := by
      intro x
      rw [slicePolyR_iterate_derivative_eval]
      have hP := monic_deriv_eq_prod hkn G hG hdG ξ hξ
      have hdf : (n.descFactorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkn).ne'
      have hGk : Polynomial.derivative^[k] G = C (n.descFactorial k : ℂ) * ∏ i : Fin (n - k), (X - C (ξ i)) := by
        rw [← hP, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hdf, map_one, one_mul]
      rw [hGk, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hfac : ∀ i : Fin (n - k),
          (X - C (ξ i)).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) =
          Complex.exp ((θ : ℂ) * Complex.I) *
            (((Real.sqrt ((x - (w i).re) ^ 2 + (h - (w i).im) ^ 2) : ℝ) : ℂ) *
              Complex.exp ((φi i x : ℂ) * Complex.I)) := by
        intro i
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        have h1 : Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ i =
            Complex.exp ((θ : ℂ) * Complex.I) * (((x : ℂ) + (h : ℂ) * Complex.I) - w i) := by
          rw [mul_sub]
          congr 1
          dsimp only [w]
          rw [← mul_assoc, ← Complex.exp_add]
          simp
        rw [h1]
        congr 1
        have h2 : ((x : ℂ) + (h : ℂ) * Complex.I) - w i =
            ((x - (w i).re : ℝ) : ℂ) + ((h - (w i).im : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        rw [h2]
        exact complex_polar_arctan (x - (w i).re) (h - (w i).im) (sub_ne_zero.mpr (hne i))
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Complex.exp_nat_mul, ← Complex.exp_sum]
      have hbig : Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) *
          ((n.descFactorial k : ℂ) *
            (Complex.exp (((n - k : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) *
              ((∏ i : Fin (n - k), ((Real.sqrt ((x - (w i).re) ^ 2 + (h - (w i).im) ^ 2) : ℝ) : ℂ)) *
                Complex.exp (∑ i : Fin (n - k), (φi i x : ℂ) * Complex.I)))) =
          ((R x : ℝ) : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I) := by
        have hRcast : ((R x : ℝ) : ℂ) = (n.descFactorial k : ℂ) *
            ∏ i : Fin (n - k), ((Real.sqrt ((x - (w i).re) ^ 2 + (h - (w i).im) ^ 2) : ℝ) : ℂ) := by
          simp [R]
        have hexp_eq : Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) *
            Complex.exp (((n - k : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) *
            Complex.exp (∑ i : Fin (n - k), (φi i x : ℂ) * Complex.I) =
            Complex.exp ((φ x : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          simp only [φ, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
            Complex.ofReal_sum, ← Finset.sum_mul]
          have hnk : ((n - k : ℕ) : ℂ) + (k : ℂ) = (n : ℂ) := by exact_mod_cast Nat.sub_add_cancel hkn
          linear_combination hnk * ((θ : ℂ) * Complex.I)
        rw [hRcast, ← hexp_eq]
        ring
      have hmul_eq : Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) = Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) := by
        congr 1; ring
      rw [hmul_eq, hbig, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    have hφ_cont : Continuous φ := by
      refine continuous_const.add (continuous_finsetSum _ fun i _ => ?_)
      dsimp only [φi]
      split_ifs <;> fun_prop
    have hφ_diff : φ (-s) - φ s = Real.pi * ∑ i : Fin (n - k), phaseDrop1 s θ h (ξ i) := by
      simp only [φ]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [φi, phaseDrop1, w]
      rw [if_neg (hne i)]
      have hneg : (-s - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i).re) /
          (h - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i).im) =
          -((s + (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i).re) /
          (h - (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i).im)) := by ring
      split_ifs
      · rw [hneg, Real.arctan_neg]; field_simp [Real.pi_pos.ne']; ring
      · rw [hneg, Real.arctan_neg]; field_simp [Real.pi_pos.ne']; ring
    let a : ℤ := ⌊φ s / Real.pi⌋ + 1
    let b : ℤ := ⌈φ (-s) / Real.pi⌉ - 1
    have hab : a ≤ b + 1 := by
      have h1 : (⌊φ s / Real.pi⌋ : ℝ) ≤ φ s / Real.pi := Int.floor_le _
      have h2 : φ (-s) / Real.pi ≤ (⌈φ (-s) / Real.pi⌉ : ℝ) := Int.le_ceil _
      have hdiff_div : (φ (-s) - φ s) / Real.pi > 1 := by
        rw [hφ_diff, mul_div_cancel_left₀ _ Real.pi_pos.ne']; exact hV1
      have h3 : (a : ℝ) < (b : ℝ) + 2 := by
        simp only [a, b, Int.cast_add, Int.cast_sub, Int.cast_one]
        linarith [div_sub_div_same (φ (-s)) (φ s) Real.pi]
      have h3z : a < b + 2 := by exact_mod_cast h3
      omega
    have hpts : ∀ r : ℤ, r ∈ Finset.Icc a b → ∃ x ∈ Set.Ioo (-s) s, φ x = (r : ℝ) * Real.pi := by
      intro r hr
      have ⟨hra, hrb⟩ := Finset.mem_Icc.mp hr
      have hlo : φ s < (r : ℝ) * Real.pi := by
        have h1 : φ s / Real.pi < (⌊φ s / Real.pi⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have h2 : (a : ℝ) ≤ (r : ℝ) := by exact_mod_cast hra
        have h3 : φ s / Real.pi < (r : ℝ) := by simp only [a, Int.cast_add, Int.cast_one] at h2; linarith
        exact (div_lt_iff₀ Real.pi_pos).mp h3
      have hhi : (r : ℝ) * Real.pi < φ (-s) := by
        have h1 : (⌈φ (-s) / Real.pi⌉ : ℝ) - 1 < φ (-s) / Real.pi := by linarith [Int.ceil_lt_add_one (φ (-s) / Real.pi)]
        have h2 : (r : ℝ) ≤ (b : ℝ) := by exact_mod_cast hrb
        have h3 : (r : ℝ) < φ (-s) / Real.pi := by simp only [b, Int.cast_sub, Int.cast_one] at h2; linarith
        exact (lt_div_iff₀ Real.pi_pos).mp h3
      exact intermediate_value_Ioo' (by linarith : -s ≤ s) hφ_cont.continuousOn ⟨hlo, hhi⟩
    choose xf hxf_mem hxf_eq using hpts
    have hpk_ne : Polynomial.derivative^[k] (slicePolyR G θ h) ≠ 0 := by
      intro h0
      have hzero : ∀ x : ℝ, R x * Real.sin (φ x) = 0 := fun x => by rw [← heval_sin, h0, Polynomial.eval_zero]
      have hsin0 : ∀ x : ℝ, Real.sin (φ x) = 0 := fun x =>
        (mul_eq_zero.mp (hzero x)).resolve_left (hR_pos x).ne'
      have hmid : (φ s + Real.pi / 2) ∈ Set.Ioo (φ s) (φ (-s)) := by
        have : Real.pi < φ (-s) - φ s := by rw [hφ_diff]; nlinarith [Real.pi_pos]
        constructor <;> linarith [Real.pi_pos]
      obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Ioo' (by linarith : -s ≤ s) hφ_cont.continuousOn hmid
      have h1 : Real.sin (φ s) = 0 := hsin0 s
      have h2 : Real.sin (φ x₀) = 0 := hsin0 x₀
      rw [hx₀, Real.sin_add_pi_div_two] at h2
      have hcs := Real.sin_sq_add_cos_sq (φ s)
      rw [h1, h2] at hcs; norm_num at hcs
    have hfin : {x ∈ Set.Ioo (-s) s | (Polynomial.derivative^[k] (slicePolyR G θ h)).eval x = 0}.Finite :=
      (poly_roots_finite _ hpk_ne).1.subset (fun _ h => h.2)
    have hcard_le : (Finset.Icc a b).card ≤
        ({x ∈ Set.Ioo (-s) s | (Polynomial.derivative^[k] (slicePolyR G θ h)).eval x = 0}).ncard := by
      let f : {r : ℤ // r ∈ Finset.Icc a b} → ℝ := fun r => xf r.1 r.2
      have hf_inj : Function.Injective f := by
        intro r₁ r₂ heq
        have h1 := hxf_eq r₁.1 r₁.2
        have h2 := hxf_eq r₂.1 r₂.2
        rw [show xf r₁.1 r₁.2 = xf r₂.1 r₂.2 from heq] at h1
        have h3 : (r₁.1 : ℝ) = (r₂.1 : ℝ) := mul_right_cancel₀ Real.pi_pos.ne' (h1.symm.trans h2)
        exact Subtype.ext (by exact_mod_cast h3)
      have hf_sub : Set.range f ⊆ {x ∈ Set.Ioo (-s) s | (Polynomial.derivative^[k] (slicePolyR G θ h)).eval x = 0} := by
        rintro _ ⟨r, rfl⟩
        refine ⟨hxf_mem r.1 r.2, ?_⟩
        rw [heval_sin, hxf_eq r.1 r.2, Real.sin_int_mul_pi, mul_zero]
      calc (Finset.Icc a b).card = Nat.card {r : ℤ // r ∈ Finset.Icc a b} := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        _ = (Set.range f).ncard := (Set.ncard_range_of_injective hf_inj).symm
        _ ≤ ({x ∈ Set.Ioo (-s) s | (Polynomial.derivative^[k] (slicePolyR G θ h)).eval x = 0}).ncard :=
            Set.ncard_le_ncard hf_sub hfin
    have hcard_ge : (∑ i : Fin (n - k), phaseDrop1 s θ h (ξ i)) - 1 ≤ ((Finset.Icc a b).card : ℝ) := by
      rw [Int.card_Icc]
      have hcast : ((b + 1 - a).toNat : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
        have hnn : 0 ≤ b + 1 - a := by omega
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hcast]
      have h1 : (⌊φ s / Real.pi⌋ : ℝ) ≤ φ s / Real.pi := Int.floor_le _
      have h2 : φ (-s) / Real.pi ≤ (⌈φ (-s) / Real.pi⌉ : ℝ) := Int.le_ceil _
      have hdiff_div : (φ (-s) - φ s) / Real.pi = ∑ i : Fin (n - k), phaseDrop1 s θ h (ξ i) := by
        rw [hφ_diff, mul_div_cancel_left₀ _ Real.pi_pos.ne']
      simp only [a, b, Int.cast_add, Int.cast_sub, Int.cast_one]
      linarith [div_sub_div_same (φ (-s)) (φ s) Real.pi]
    exact hcard_ge.trans (by exact_mod_cast hcard_le)

lemma norm_coeff_prod_X_sub_C_le {ι : Type*} (s : Finset ι) (ξ : ι → ℂ) :
    ∀ d ≤ s.card, ‖(∏ r ∈ s, (X - C (ξ r))).coeff d‖ ≤
      ∑ A ∈ s.powersetCard (s.card - d), ∏ r ∈ A, ‖ξ r‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d hd
    have hd0 : d = 0 := by simp at hd; omega
    subst hd0; simp
  | insert a s ha ih =>
    intro d hd
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hcoeff : ((X - C (ξ a)) * ∏ r ∈ s, (X - C (ξ r))).coeff d =
        (if 1 ≤ d then (∏ r ∈ s, (X - C (ξ r))).coeff (d - 1) else 0) -
        ξ a * (∏ r ∈ s, (X - C (ξ r))).coeff d := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      congr 1
      cases d with
      | zero => simp
      | succ d' => simp [Polynomial.coeff_X_mul]
    rw [hcoeff]
    have htri : ‖(if 1 ≤ d then (∏ r ∈ s, (X - C (ξ r))).coeff (d - 1) else 0) -
        ξ a * (∏ r ∈ s, (X - C (ξ r))).coeff d‖ ≤
        (if 1 ≤ d then ‖(∏ r ∈ s, (X - C (ξ r))).coeff (d - 1)‖ else 0) +
        ‖ξ a‖ * ‖(∏ r ∈ s, (X - C (ξ r))).coeff d‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      split_ifs <;> simp
    -- Split (insert a s).powersetCard (s.card + 1 - d) into a ∉ A and a ∈ A
    let S := (insert a s).powersetCard (s.card + 1 - d)
    have hsplit : ∑ A ∈ S, ∏ r ∈ A, ‖ξ r‖ =
        ∑ A ∈ S.filter (fun A => a ∉ A), ∏ r ∈ A, ‖ξ r‖ +
        ∑ A ∈ S.filter (fun A => a ∈ A), ∏ r ∈ A, ‖ξ r‖ := by
      rw [add_comm, Finset.sum_filter_add_sum_filter_not]
    rw [hsplit]
    refine htri.trans (add_le_add ?_ ?_)
    · -- a ∉ A part
      by_cases hd1 : 1 ≤ d
      · rw [if_pos hd1]
        have hsub_eq : S.filter (fun A => a ∉ A) = s.powersetCard (s.card - (d - 1)) := by
          ext A
          simp only [S, Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hsub, hcard⟩, hna⟩
            refine ⟨fun x hx => ?_, by omega⟩
            rcases Finset.mem_insert.mp (hsub hx) with rfl | hxs
            · exact absurd hx hna
            · exact hxs
          · rintro ⟨hsub, hcard⟩
            exact ⟨⟨hsub.trans (Finset.subset_insert a s), by omega⟩, fun h => ha (hsub h)⟩
        rw [hsub_eq]
        exact ih (d - 1) (by rw [Finset.card_insert_of_notMem ha] at hd; omega)
      · rw [if_neg hd1]
        exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _
    · -- a ∈ A part
      by_cases hds : d ≤ s.card
      · have hbij : ∑ A ∈ S.filter (fun A => a ∈ A), ∏ r ∈ A, ‖ξ r‖ =
            ‖ξ a‖ * ∑ B ∈ s.powersetCard (s.card - d), ∏ r ∈ B, ‖ξ r‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun A _ => A.erase a) ?_ ?_ ?_ ?_
          · intro A hA
            simp only [S, Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
            refine ⟨fun x hx => ?_, ?_⟩
            · have hxne := (Finset.mem_erase.mp hx).1
              rcases Finset.mem_insert.mp (hA.1.1 (Finset.mem_erase.mp hx).2) with rfl | hxs
              · exact absurd rfl hxne
              · exact hxs
            · rw [Finset.card_erase_of_mem hA.2]; omega
          · intro A₁ hA₁ A₂ hA₂ heq
            have h1 := (Finset.mem_filter.mp hA₁).2
            have h2 := (Finset.mem_filter.mp hA₂).2
            have := congrArg (insert a) heq
            rwa [Finset.insert_erase h1, Finset.insert_erase h2] at this
          · intro B hB
            simp only [Finset.mem_powersetCard] at hB
            have hna : a ∉ B := fun h => ha (hB.1 h)
            refine ⟨insert a B, ?_, Finset.erase_insert hna⟩
            simp only [S, Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.insert_subset_insert a hB.1, ?_⟩, Finset.mem_insert_self a B⟩
            rw [Finset.card_insert_of_notMem hna]; omega
          · intro A hA
            rw [Finset.mul_prod_erase A (fun r => ‖ξ r‖) (Finset.mem_filter.mp hA).2]
        rw [hbij]
        exact mul_le_mul_of_nonneg_left (ih d hds) (norm_nonneg _)
      · have hdeg : (∏ r ∈ s, (X - C (ξ r))).natDegree ≤ s.card := by
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          simp
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, mul_zero]
        exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _

lemma high_part_slice_coeff_le {n k j : ℕ} (hjk : j < k) (hkn : k + 1 ≤ n)
    (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    (ξ : Fin (n - k) → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) =
      (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots)
    {θ h H S : ℝ} (hh0 : 0 < h) (hhH : h < H)
    (hS : ∑ i : Fin (n - k), ‖ξ i‖ ≤ S) :
    |(slicePolyR (∑ i ∈ Finset.range (n - k + 1), C (G.coeff (n - i)) * X ^ (n - i)) θ h).coeff j| ≤
      (n.choose j : ℝ) * (H + S / ((n - k : ℕ) : ℝ)) ^ (n - j) := by
  let T : ℂ[X] := ∑ i ∈ Finset.range (n - k + 1), C (G.coeff (n - i)) * X ^ (n - i)
  have hS_nn : 0 ≤ S := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hS
  have hH_nn : 0 ≤ H := le_trans hh0.le hhH.le
  have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Bound ‖G.coeff (n - i)‖ ≤ (n.choose i) * (S / (n - k))^i for i ≤ n - k
  have hG_coeff : ∀ i ≤ n - k, ‖G.coeff (n - i)‖ ≤ (n.choose i : ℝ) * (S / ((n - k : ℕ) : ℝ)) ^ i := by
    intro i hi
    have hP := monic_deriv_eq_prod (by omega : k ≤ n) G hG hdG ξ hξ
    have hcP := congrArg (fun p : ℂ[X] => p.coeff (n - k - i)) hP
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative, nsmul_eq_mul] at hcP
    have hidx : n - k - i + k = n - i := by omega
    rw [hidx] at hcP
    have hnormP : ‖(∏ r : Fin (n - k), (X - C (ξ r))).coeff (n - k - i)‖ ≤
        ((n - k).choose i : ℝ) * (S / ((n - k : ℕ) : ℝ)) ^ i := by
      have h1 := norm_coeff_prod_X_sub_C_le Finset.univ ξ (n - k - i) (by simp)
      simp only [Finset.card_univ, Fintype.card_fin, show n - k - (n - k - i) = i by omega] at h1
      exact h1.trans (maclaurin_esymm_le (fun r => ‖ξ r‖) (fun _ => norm_nonneg _) hS i)
    rw [← hcP, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast] at hnormP
    have hbinom_nat : (n - k).choose i * n.descFactorial k = n.choose i * (n - i).descFactorial k := by
      have h1 : (n - k).choose i * i.factorial * (n - k - i).factorial = (n - k).factorial :=
        Nat.choose_mul_factorial_mul_factorial hi
      have h2 : n.choose i * i.factorial * (n - i).factorial = n.factorial :=
        Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ n)
      have h3 : n.descFactorial k * (n - k).factorial = n.factorial := descFactorial_mul_factorial_sub (by omega)
      have h4 : (n - i).descFactorial k * (n - k - i).factorial = (n - i).factorial := by
        rw [show n - k - i = (n - i) - k by omega]
        exact descFactorial_mul_factorial_sub (by omega)
      have hpos : 0 < i.factorial * (n - k - i).factorial * (n - k).factorial :=
        Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc (n - k).choose i * n.descFactorial k * (i.factorial * (n - k - i).factorial * (n - k).factorial)
          = ((n - k).choose i * i.factorial * (n - k - i).factorial) * (n.descFactorial k * (n - k).factorial) := by ring
        _ = (n - k).factorial * n.factorial := by rw [h1, h3]
        _ = (n - k).factorial * (n.choose i * i.factorial * (n - i).factorial) := by rw [h2]
        _ = (n - k).factorial * (n.choose i * i.factorial * ((n - i).descFactorial k * (n - k - i).factorial)) := by rw [h4]
        _ = n.choose i * (n - i).descFactorial k * (i.factorial * (n - k - i).factorial * (n - k).factorial) := by ring
    have hdn : (0 : ℝ) < (n.descFactorial k : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
    have hdni : (0 : ℝ) < ((n - i).descFactorial k : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
    have hmul := mul_le_mul_of_nonneg_left hnormP (show (0 : ℝ) ≤ (n.descFactorial k : ℝ) / ((n - i).descFactorial k : ℝ) by positivity)
    have hlhs : (n.descFactorial k : ℝ) / ((n - i).descFactorial k : ℝ) *
        ((n.descFactorial k : ℝ)⁻¹ * (((n - i).descFactorial k : ℝ) * ‖G.coeff (n - i)‖)) = ‖G.coeff (n - i)‖ := by
      field_simp [hdn.ne', hdni.ne']
    have hrhs : (n.descFactorial k : ℝ) / ((n - i).descFactorial k : ℝ) *
        (((n - k).choose i : ℝ) * (S / ((n - k : ℕ) : ℝ)) ^ i) = (n.choose i : ℝ) * (S / ((n - k : ℕ) : ℝ)) ^ i := by
      have hbr : ((n - k).choose i : ℝ) * (n.descFactorial k : ℝ) = (n.choose i : ℝ) * ((n - i).descFactorial k : ℝ) := by
        exact_mod_cast hbinom_nat
      field_simp [hdni.ne']
      linear_combination hbr * (S / ((n - k : ℕ) : ℝ)) ^ i
    linarith
  -- Step 2: Linearity of slicePolyR and monomial coefficient bound
  have hslice_sum : ∀ (S₀ : Finset ℕ) (f : ℕ → ℂ[X]),
      slicePolyR (∑ i ∈ S₀, f i) θ h = ∑ i ∈ S₀, slicePolyR (f i) θ h := by
    intro S₀ f
    classical
    induction S₀ using Finset.induction_on with
    | empty =>
      apply Polynomial.funext; intro x
      simp [slicePolyR_eval]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      apply Polynomial.funext; intro x
      simp [slicePolyR_eval]
  have hmono_coeff : ∀ (a : ℂ) (d : ℕ), j ≤ d →
      |(slicePolyR (C a * X ^ d) θ h).coeff j| ≤ ‖a‖ * (d.choose j : ℝ) * H ^ (d - j) := by
    intro a d hjd
    let q : ℝ[X] := ∑ r ∈ Finset.range (d + 1),
      Polynomial.C ((a * Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) * ((d.choose r : ℕ) : ℂ) *
        ((h : ℂ) * Complex.I) ^ (d - r)).im) * X ^ r
    have hq_eq : slicePolyR (C a * X ^ d) θ h = q := by
      apply Polynomial.funext; intro x
      rw [slicePolyR_eval]
      simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [mul_pow, ← Complex.exp_nat_mul, add_pow]
      have hmul : a * (Complex.exp ((d : ℂ) * ((θ : ℂ) * Complex.I)) *
          ∑ r ∈ Finset.range (d + 1), (x : ℂ) ^ r * ((h : ℂ) * Complex.I) ^ (d - r) * (d.choose r : ℂ)) =
          ∑ r ∈ Finset.range (d + 1),
            (a * Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) * ((d.choose r : ℕ) : ℂ) *
              ((h : ℂ) * Complex.I) ^ (d - r)) * ((x ^ r : ℝ) : ℂ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        push_cast; ring_nf
      rw [hmul, Complex.im_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rw [hq_eq, Polynomial.finsetSum_coeff]
    have hterm : ∀ r ∈ Finset.range (d + 1),
        (Polynomial.C ((a * Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) * ((d.choose r : ℕ) : ℂ) *
          ((h : ℂ) * Complex.I) ^ (d - r)).im) * X ^ r).coeff j =
        if r = j then (a * Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) * ((d.choose j : ℕ) : ℂ) *
          ((h : ℂ) * Complex.I) ^ (d - j)).im else 0 := by
      intro r _
      rw [Polynomial.coeff_C_mul_X_pow]
      by_cases hrj : r = j
      · subst hrj; simp
      · rw [if_neg (Ne.symm hrj), if_neg hrj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
    calc |(a * Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) * ((d.choose j : ℕ) : ℂ) *
            ((h : ℂ) * Complex.I) ^ (d - j)).im|
        ≤ ‖a * Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) * ((d.choose j : ℕ) : ℂ) *
            ((h : ℂ) * Complex.I) ^ (d - j)‖ := Complex.abs_im_le_norm _
      _ = ‖a‖ * (d.choose j : ℝ) * h ^ (d - j) := by
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg hh0.le, Complex.norm_natCast]
          have hexp1 : ‖Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
            have : (d : ℂ) * (θ : ℂ) * Complex.I = (((d : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hexp1, mul_one]
      _ ≤ ‖a‖ * (d.choose j : ℝ) * H ^ (d - j) := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh0.le hhH.le _) (by positivity)
  -- Step 3: Sum over i ∈ range (n - k + 1) and apply binomial identity
  rw [hslice_sum, Polynomial.finsetSum_coeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range (n - k + 1), |(slicePolyR (C (G.coeff (n - i)) * X ^ (n - i)) θ h).coeff j|
      ≤ ∑ i ∈ Finset.range (n - k + 1), ‖G.coeff (n - i)‖ * ((n - i).choose j : ℝ) * H ^ (n - i - j) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ n - k := by simp at hi; omega
        exact hmono_coeff (G.coeff (n - i)) (n - i) (by omega)
    _ ≤ ∑ i ∈ Finset.range (n - k + 1),
          ((n.choose i : ℝ) * (S / ((n - k : ℕ) : ℝ)) ^ i) * ((n - i).choose j : ℝ) * H ^ (n - i - j) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ n - k := by simp at hi; omega
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hG_coeff i hi_le) (by positivity)) (by positivity)
    _ = (n.choose j : ℝ) * ∑ i ∈ Finset.range (n - k + 1),
          ((n - j).choose i : ℝ) * (S / ((n - k : ℕ) : ℝ)) ^ i * H ^ (n - j - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ n - k := by simp at hi; omega
        have hch : n.choose i * (n - i).choose j = n.choose j * (n - j).choose i := by
          have h1 := Nat.choose_mul (n := n) (k := n - i) (s := j) (by omega)
          -- n.choose (n - i) * (n - i).choose j = n.choose j * (n - j).choose (n - i - j)
          rw [Nat.choose_symm (by omega : i ≤ n)] at h1
          have h2 : (n - j).choose (n - i - j) = (n - j).choose i := by
            rw [show n - i - j = (n - j) - i by omega]
            exact Nat.choose_symm (by omega)
          rwa [h2] at h1
        have hchr : (n.choose i : ℝ) * ((n - i).choose j : ℝ) = (n.choose j : ℝ) * ((n - j).choose i : ℝ) := by
          exact_mod_cast hch
        rw [show n - i - j = n - j - i by omega]
        linear_combination hchr * (S / ((n - k : ℕ) : ℝ)) ^ i * H ^ (n - j - i)
    _ ≤ (n.choose j : ℝ) * ∑ i ∈ Finset.range (n - j + 1),
          ((n - j).choose i : ℝ) * (S / ((n - k : ℕ) : ℝ)) ^ i * H ^ (n - j - i) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity
    _ = (n.choose j : ℝ) * (H + S / ((n - k : ℕ) : ℝ)) ^ (n - j) := by
        congr 1
        rw [add_comm H, add_pow]
        refine Finset.sum_congr rfl fun i _ => by ring

lemma arctan_log_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 2 * t * Real.arctan t - Real.log (1 + t ^ 2) := by
  let f : ℝ → ℝ := fun u => 2 * u * Real.arctan u - Real.log (1 + u ^ 2)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt f (2 * Real.arctan u) u := by
    intro u _
    have h1 := ((hasDerivAt_id u).const_mul 2).mul (Real.hasDerivAt_arctan u)
    have hpos : 1 + u ^ 2 ≠ 0 := by positivity
    have h2 : HasDerivAt (fun x => Real.log (1 + x ^ 2)) (2 * u / (1 + u ^ 2)) u := by
      have hp : HasDerivAt (fun x => 1 + x ^ 2) (2 * u) u := by
        simpa [pow_one] using ((hasDerivAt_id u).pow 2).const_add 1
      exact hp.log hpos
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [id]
    field_simp [hpos]; ring
  have hcont_f : Continuous f :=
    Continuous.sub (by fun_prop) (Continuous.log (by fun_prop) fun u => by positivity)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      hcont_f.continuousOn
      (fun u hu => by
        rw [interior_Ici] at hu
        exact (hderiv u (Set.Ioi_subset_Ici_self hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Ici] at hu
        rw [(hderiv u (Set.Ioi_subset_Ici_self hu)).deriv]
        exact mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr (Set.mem_Ioi.mp hu).le))
  have h0 : f 0 = 0 := by simp [f]
  have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  rwa [h0] at this

lemma two_slice_deriv_bound {k : ℕ} (hk : 1 ≤ k) (Q : ℂ[X]) (hQ_deg : Q.natDegree < k)
    {θ h₀ h₁ H γ r : ℝ} (hH : 0 < H) (hγ0 : 0 < γ) (hr : 0 < r)
    (hh₀ : 0 < h₀) (hh₁ : h₁ < H) (hsep : γ * H ≤ h₁ - h₀)
    (K : ℕ → ℝ) (hK_nn : ∀ j < k, 0 ≤ K j)
    (hK₀ : ∀ j < k, |(slicePolyR Q θ h₀).coeff j| ≤ K j)
    (hK₁ : ∀ j < k, |(slicePolyR Q θ h₁).coeff j| ≤ K j)
    (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖Q.derivative.eval z‖ ≤
      2 * ∑ j ∈ Finset.range k, K j *
        ((r + H) ^ j / (γ * H) +
          ∑ m ∈ Finset.range (j / 2), 6 / (4 : ℝ) ^ (m + 1) *
            ((j.factorial : ℝ) / ((j - 2 * (m + 1)).factorial : ℝ)) *
            H ^ (2 * m + 1) * (r + H) ^ (j - 2 * (m + 1))) := by
  let η : ℝ := h₁ - h₀
  have hη_pos : 0 < η := lt_of_lt_of_le (mul_pos hγ0 hH) hsep
  have hη_le : η ≤ H := by linarith
  let A₀ : ℂ[X] := Q.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + C ((h₀ : ℂ) * Complex.I)))
  let P₀ : ℂ[X] := slicePolyC Q θ h₀
  let P₁ : ℂ[X] := slicePolyC Q θ h₁
  let D : ℂ[X] := P₁ - P₀.comp (X - C (Complex.I * (η : ℂ)))
  have hA₀_deg : A₀.natDegree < k := by
    have hlin_deg : (C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + C ((h₀ : ℂ) * Complex.I))).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      exact (Polynomial.natDegree_add_le _ _).trans (by rw [Polynomial.natDegree_X, Polynomial.natDegree_C]; simp)
    have hle := Polynomial.natDegree_comp_le (p := Q) (q := C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + C ((h₀ : ℂ) * Complex.I)))
    exact lt_of_le_of_lt (hle.trans (Nat.mul_le_mul_left _ hlin_deg)) (by simpa using hQ_deg)
  have hdiff : A₀.comp (X + C (Complex.I * (η : ℂ))) - A₀.comp (X - C (Complex.I * (η : ℂ))) =
      C (2 * Complex.I) * D := by
    apply Polynomial.funext; intro w
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, A₀, D, P₀, P₁, slicePolyC_eval]
    have h1 : w + Complex.I * (η : ℂ) + (h₀ : ℂ) * Complex.I = w + (h₁ : ℂ) * Complex.I := by
      dsimp only [η]; push_cast; ring
    have h2 : w - Complex.I * (η : ℂ) + (h₀ : ℂ) * Complex.I = w + (h₀ : ℂ) * Complex.I - Complex.I * (η : ℂ) := by ring
    have h3 : star (w - Complex.I * (η : ℂ)) + (h₀ : ℂ) * Complex.I = star w + (h₁ : ℂ) * Complex.I := by
      simp only [star_sub, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      dsimp only [η]; push_cast; ring
    rw [h1, h3]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [h2I]
    ring
  have hinv := poly_operator_inversion A₀ D hA₀_deg hη_pos.ne' hdiff
  let w : ℂ := Complex.exp (-(θ : ℂ) * Complex.I) * z - (h₀ : ℂ) * Complex.I
  have hA₀'_eval : A₀.derivative.eval w = Complex.exp ((θ : ℂ) * Complex.I) * Q.derivative.eval z := by
    have hdA : A₀.derivative = (Q.derivative.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + C ((h₀ : ℂ) * Complex.I)))) *
        C (Complex.exp ((θ : ℂ) * Complex.I)) := by
      dsimp only [A₀]
      rw [Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
        zero_add, Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one]
      exact mul_comm _ _
    rw [hdA, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hwz : Complex.exp ((θ : ℂ) * Complex.I) * (w + (h₀ : ℂ) * Complex.I) = z := by
      dsimp only [w]
      rw [sub_add_cancel, ← mul_assoc, ← Complex.exp_add]
      simp
    rw [hwz, mul_comm]
  have hnorm_Q' : ‖Q.derivative.eval z‖ = ‖A₀.derivative.eval w‖ := by
    rw [hA₀'_eval, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hw_norm : ‖w‖ ≤ r + H := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hh₀.le]
    have hexp1 : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
      have : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, one_mul]; linarith
  have hwη_norm : ‖w - Complex.I * (η : ℂ)‖ ≤ r + H := by
    have heq : w - Complex.I * (η : ℂ) = Complex.exp (-(θ : ℂ) * Complex.I) * z - (h₁ : ℂ) * Complex.I := by
      dsimp only [w, η]; push_cast; ring
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hexp1 : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
      have : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, one_mul]; linarith
  -- Bound ‖(derivative^[l] P).eval u‖ for P ∈ {P₀, P₁} and ‖u‖ ≤ r + H
  have hP_deriv_bd : ∀ (h' : ℝ) (hKh' : ∀ j < k, |(slicePolyR Q θ h').coeff j| ≤ K j)
      (l : ℕ) (u : ℂ), ‖u‖ ≤ r + H →
      ‖(Polynomial.derivative^[l] (slicePolyC Q θ h')).eval u‖ ≤
        ∑ j ∈ Finset.range k,
          if l ≤ j then K j * ((j.factorial : ℝ) / ((j - l).factorial : ℝ)) * (r + H) ^ (j - l) else 0 := by
    intro h' hKh' l u hu
    let Ph := slicePolyC Q θ h'
    have hPh_deg : Ph.natDegree < k := lt_of_le_of_lt (slicePolyC_natDegree_le Q θ h') hQ_deg
    have hDl_deg : (Polynomial.derivative^[l] Ph).natDegree < k :=
      lt_of_le_of_lt (natDegree_iterate_derivative_le Ph l) (by omega)
    rw [Polynomial.eval_eq_sum_range' hDl_deg]
    refine (norm_sum_le _ _).trans ?_
    -- Reindex d = j - l
    have hcoeff_bd : ∀ d : ℕ, d < k →
        ‖(Polynomial.derivative^[l] Ph).coeff d * u ^ d‖ ≤
          if d + l < k then K (d + l) * (((d + l).factorial : ℝ) / (d.factorial : ℝ)) * (r + H) ^ d else 0 := by
      intro d hd
      rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      by_cases hdl : d + l < k
      · rw [if_pos hdl]
        have hPh_c : ‖Ph.coeff (d + l)‖ ≤ K (d + l) := by
          have hmap := slicePolyR_map Q θ h'
          have hc : Ph.coeff (d + l) = (((slicePolyR Q θ h').coeff (d + l) : ℝ) : ℂ) := by
            dsimp only [Ph]; rw [← hmap, Polynomial.coeff_map]; rfl
          rw [hc, Complex.norm_real, Real.norm_eq_abs]
          exact hKh' (d + l) hdl
        have hdf_eq : (((d + l).descFactorial l : ℕ) : ℝ) = ((d + l).factorial : ℝ) / (d.factorial : ℝ) := by
          have h1 : (d + l).descFactorial l * d.factorial = (d + l).factorial := by
            simpa [Nat.add_sub_cancel] using descFactorial_mul_factorial_sub (Nat.le_add_left l d)
          have hfd : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
          field_simp [hfd]
          exact_mod_cast h1
        rw [hdf_eq]
        have hKdl : 0 ≤ K (d + l) := hK_nn (d + l) hdl
        have h1 : ((d + l).factorial : ℝ) / (d.factorial : ℝ) * ‖Ph.coeff (d + l)‖ * ‖u‖ ^ d ≤
            ((d + l).factorial : ℝ) / (d.factorial : ℝ) * K (d + l) * (r + H) ^ d := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hPh_c (by positivity))
            (pow_le_pow_left₀ (norm_nonneg u) hu d) (by positivity) (by positivity)
        linarith
      · rw [if_neg hdl]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, mul_zero, zero_mul]
    calc ∑ d ∈ Finset.range k, ‖(Polynomial.derivative^[l] Ph).coeff d * u ^ d‖
        ≤ ∑ d ∈ Finset.range k, if d + l < k then K (d + l) * (((d + l).factorial : ℝ) / (d.factorial : ℝ)) * (r + H) ^ d else 0 :=
          Finset.sum_le_sum fun d hd => hcoeff_bd d (Finset.mem_range.mp hd)
      _ = ∑ j ∈ Finset.range k, if l ≤ j then K j * ((j.factorial : ℝ) / ((j - l).factorial : ℝ)) * (r + H) ^ (j - l) else 0 := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun d _ => d + l) ?_ ?_ ?_ ?_
          · intro d hd; simp at hd ⊢; omega
          · intro d₁ _ d₂ _ h; omega
          · intro j hj; simp at hj; refine ⟨j - l, ?_, by omega⟩; simp; omega
          · intro d _; rw [Nat.add_sub_cancel]
  -- Evaluate hinv at w
  have hD_deriv_eval : ∀ l : ℕ,
      (Polynomial.derivative^[l] D).eval w =
        (Polynomial.derivative^[l] P₁).eval w - (Polynomial.derivative^[l] P₀).eval (w - Complex.I * (η : ℂ)) := by
    intro l
    have hcomp_deriv : ∀ r : ℕ, Polynomial.derivative^[r] (P₀.comp (X - C (Complex.I * (η : ℂ)))) =
        (Polynomial.derivative^[r] P₀).comp (X - C (Complex.I * (η : ℂ))) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Polynomial.derivative_comp,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
    have hsub_deriv : ∀ r : ℕ, Polynomial.derivative^[r] (P₁ - P₀.comp (X - C (Complex.I * (η : ℂ)))) =
        Polynomial.derivative^[r] P₁ - Polynomial.derivative^[r] (P₀.comp (X - C (Complex.I * (η : ℂ)))) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
          ih, Polynomial.derivative_sub]
    dsimp only [D]
    rw [hsub_deriv l, hcomp_deriv l, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hlin_C : ∀ (l : ℕ) (c : ℂ) (P : ℂ[X]),
      Polynomial.derivative^[l] (C c * P) = C c * Polynomial.derivative^[l] P := by
    intro l c P
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Function.iterate_succ_apply']
  rw [hnorm_Q', hinv, Polynomial.eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  have hterm_m : ∀ m ∈ Finset.range k,
      ‖(C ((alpha m : ℂ) * (η : ℂ) ^ (2 * m)) * (Polynomial.derivative^[2 * m] (C ((η : ℂ)⁻¹) * D))).eval w‖ ≤
      2 * ∑ j ∈ Finset.range k,
        if 2 * m ≤ j then
          K j * ((if m = 0 then (r + H) ^ j / (γ * H)
                  else 6 / (4 : ℝ) ^ m * ((j.factorial : ℝ) / ((j - 2 * m).factorial : ℝ)) *
                    H ^ (2 * m - 1) * (r + H) ^ (j - 2 * m)))
        else 0 := by
    intro m _
    rw [hlin_C, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      hD_deriv_eval (2 * m)]
    have hD_bd : ‖(Polynomial.derivative^[2 * m] P₁).eval w - (Polynomial.derivative^[2 * m] P₀).eval (w - Complex.I * (η : ℂ))‖ ≤
        2 * ∑ j ∈ Finset.range k,
          if 2 * m ≤ j then K j * ((j.factorial : ℝ) / ((j - 2 * m).factorial : ℝ)) * (r + H) ^ (j - 2 * m) else 0 := by
      refine (norm_sub_le _ _).trans ?_
      have h1 := hP_deriv_bd h₁ hK₁ (2 * m) w hw_norm
      have h2 := hP_deriv_bd h₀ hK₀ (2 * m) (w - Complex.I * (η : ℂ)) hwη_norm
      linarith
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hη_pos.le]
    have hcoeff_bd : |alpha m| * η ^ (2 * m) * η⁻¹ ≤
        if m = 0 then 1 / (γ * H) else 6 / (4 : ℝ) ^ m * H ^ (2 * m - 1) := by
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, alpha, abs_one, Nat.mul_zero, pow_zero, one_mul]
        rw [one_div]
        exact inv_anti₀ (mul_pos hγ0 hH) hsep
      · rw [if_neg hm0]
        have hexp : η ^ (2 * m) * η⁻¹ = η ^ (2 * m - 1) := by
          cases h2m : 2 * m with
          | zero => omega
          | succ d => rw [pow_succ, mul_inv_cancel_right₀ hη_pos.ne']; simp
        rw [mul_assoc, hexp]
        exact mul_le_mul (abs_alpha_le m) (pow_le_pow_left₀ hη_pos.le hη_le _) (by positivity) (by positivity)
    calc |alpha m| * η ^ (2 * m) * (η⁻¹ *
            ‖(Polynomial.derivative^[2 * m] P₁).eval w - (Polynomial.derivative^[2 * m] P₀).eval (w - Complex.I * (η : ℂ))‖)
        = (|alpha m| * η ^ (2 * m) * η⁻¹) *
            ‖(Polynomial.derivative^[2 * m] P₁).eval w - (Polynomial.derivative^[2 * m] P₀).eval (w - Complex.I * (η : ℂ))‖ := by ring
      _ ≤ (if m = 0 then 1 / (γ * H) else 6 / (4 : ℝ) ^ m * H ^ (2 * m - 1)) *
            (2 * ∑ j ∈ Finset.range k,
              if 2 * m ≤ j then K j * ((j.factorial : ℝ) / ((j - 2 * m).factorial : ℝ)) * (r + H) ^ (j - 2 * m) else 0) :=
          mul_le_mul hcoeff_bd hD_bd (norm_nonneg _) (by split_ifs <;> positivity)
      _ = 2 * ∑ j ∈ Finset.range k,
            if 2 * m ≤ j then
              K j * (if m = 0 then (r + H) ^ j / (γ * H)
                     else 6 / (4 : ℝ) ^ m * ((j.factorial : ℝ) / ((j - 2 * m).factorial : ℝ)) *
                       H ^ (2 * m - 1) * (r + H) ^ (j - 2 * m))
            else 0 := by
          rw [← mul_assoc, mul_comm _ 2, mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hm0 : m = 0
          · subst hm0
            have hfj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos j).ne'
            simp only [↓reduceIte, Nat.zero_le, Nat.mul_zero, Nat.sub_zero]
            field_simp [hfj]
          · rw [if_neg hm0]
            by_cases h2mj : 2 * m ≤ j
            · rw [if_pos h2mj, if_pos h2mj, if_neg hm0]; ring
            · rw [if_neg h2mj, if_neg h2mj]; ring
  calc ∑ m ∈ Finset.range k,
        ‖(C ((alpha m : ℂ) * (η : ℂ) ^ (2 * m)) * (Polynomial.derivative^[2 * m] (C ((η : ℂ)⁻¹) * D))).eval w‖
      ≤ ∑ m ∈ Finset.range k, 2 * ∑ j ∈ Finset.range k,
          if 2 * m ≤ j then
            K j * (if m = 0 then (r + H) ^ j / (γ * H)
                   else 6 / (4 : ℝ) ^ m * ((j.factorial : ℝ) / ((j - 2 * m).factorial : ℝ)) *
                     H ^ (2 * m - 1) * (r + H) ^ (j - 2 * m))
          else 0 := Finset.sum_le_sum hterm_m
    _ = 2 * ∑ j ∈ Finset.range k, ∑ m ∈ Finset.range k,
          if 2 * m ≤ j then
            K j * (if m = 0 then (r + H) ^ j / (γ * H)
                   else 6 / (4 : ℝ) ^ m * ((j.factorial : ℝ) / ((j - 2 * m).factorial : ℝ)) *
                     H ^ (2 * m - 1) * (r + H) ^ (j - 2 * m))
          else 0 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ = 2 * ∑ j ∈ Finset.range k, K j *
          ((r + H) ^ j / (γ * H) +
            ∑ m ∈ Finset.range (j / 2), 6 / (4 : ℝ) ^ (m + 1) *
              ((j.factorial : ℝ) / ((j - 2 * (m + 1)).factorial : ℝ)) *
              H ^ (2 * m + 1) * (r + H) ^ (j - 2 * (m + 1))) := by
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        cases k with
        | zero => omega
        | succ k' =>
          rw [Finset.sum_range_succ', if_pos (Nat.zero_le j), if_pos rfl, add_comm]
          rw [mul_add]
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_filter]
          have hfilt : (Finset.range k').filter (fun m => 2 * (m + 1) ≤ j) = Finset.range (j / 2) := by
            ext m; simp; omega
          rw [hfilt]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [if_neg (Nat.succ_ne_zero m), show 2 * (m + 1) - 1 = 2 * m + 1 by omega]

lemma exists_good_angle_and_two_heights_H2 {n k : ℕ} (hn : 28 ≤ n) (hk : 7 ≤ k) (hkn : k + 21 ≤ n)
    (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    (hD : (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
      (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤ (4 : ℝ) / 5)
    (ξ : Fin (n - k) → ℂ)
    {s H γ S : ℝ} (hs : 0 < s) (hH : 0 < H) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hS : ∑ i : Fin (n - k), ‖ξ i‖ ≤ S)
    (hc : (((n - k : ℕ) : ℝ) * ((2 * (H / s) * Real.arctan (H / s) - Real.log (1 + (H / s) ^ 2)) /
      (Real.pi * (H / s))) + (2 * S + 4 / 5) / (Real.pi * H)) / (1 - γ) < ((n - 2 * k - 1 : ℕ) : ℝ)) :
    2 * k + 1 ≤ n ∧
    ∃ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), Real.sin ((n : ℝ) * θ) ≠ 0 ∧
      ∃ h₀ h₁ : ℝ, 0 < h₀ ∧ h₁ < H ∧ γ * H ≤ h₁ - h₀ ∧
        (∀ i : Fin (n - k), h₀ ≠ (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i).im) ∧
        (∀ i : Fin (n - k), h₁ ≠ (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i).im) ∧
        ((n : ℝ) - (({x : ℝ | (slicePolyR G θ h₀).eval x = 0}).ncard : ℝ)) +
          (((n - k : ℕ) : ℝ) - ∑ i : Fin (n - k), phaseDrop1 s θ h₀ (ξ i)) < ((n - 2 * k - 1 : ℕ) : ℝ) ∧
        ((n : ℝ) - (({x : ℝ | (slicePolyR G θ h₁).eval x = 0}).ncard : ℝ)) +
          (((n - k : ℕ) : ℝ) - ∑ i : Fin (n - k), phaseDrop1 s θ h₁ (ξ i)) < ((n - 2 * k - 1 : ℕ) : ℝ) := by
  have hS_nn : 0 ≤ S := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hS
  have h1γ_pos : 0 < 1 - γ := by linarith
  have hT_pos : (0 : ℝ) < ((n - 2 * k - 1 : ℕ) : ℝ) := by
    have h1 : 0 ≤ 2 * (H / s) * Real.arctan (H / s) - Real.log (1 + (H / s) ^ 2) :=
      arctan_log_nonneg (div_nonneg hH.le hs.le)
    have h2 : 0 ≤ ((n - k : ℕ) : ℝ) * ((2 * (H / s) * Real.arctan (H / s) - Real.log (1 + (H / s) ^ 2)) /
      (Real.pi * (H / s))) := by positivity
    have h3 : 0 < (2 * S + 4 / 5) / (Real.pi * H) := by positivity
    have h4 : 0 < (((n - k : ℕ) : ℝ) * ((2 * (H / s) * Real.arctan (H / s) - Real.log (1 + (H / s) ^ 2)) /
      (Real.pi * (H / s))) + (2 * S + 4 / 5) / (Real.pi * H)) / (1 - γ) := by positivity
    linarith
  have h2k : 2 * k + 1 ≤ n := by
    have : 0 < n - 2 * k - 1 := by exact_mod_cast hT_pos
    omega
  refine ⟨h2k, ?_⟩
  let R₀ : ℝ := 2 + ∑ j ∈ Finset.range n, ‖G.coeff j‖
  have hR₀_pos : 0 < R₀ := by
    have : 0 ≤ ∑ j ∈ Finset.range n, ‖G.coeff j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  let D : ℝ → ℝ → ℝ := fun θ h =>
    (n : ℝ) - (({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard : ℝ)
  have hD_eq : ∀ θ h, D θ h = (n : ℝ) -
      (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ) := by
    intro θ h; simp only [D, slicePolyR_eval]
  let goodAng : Set ℝ := {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0}
  have hgoodAng_meas : MeasurableSet goodAng :=
    (isClosed_eq (Real.continuous_sin.comp (continuous_const.mul continuous_id)) continuous_const).isOpen_compl.measurableSet
  have hbadAng_null2 : volume (goodAngᶜ ∩ Set.Ioo (0 : ℝ) (2 * Real.pi)) = 0 := by
    have hfin : (goodAngᶜ ∩ Set.Ioo (0 : ℝ) (2 * Real.pi)).Finite := by
      have hsub : goodAngᶜ ∩ Set.Ioo (0 : ℝ) (2 * Real.pi) ⊆
          (fun j : ℕ => (j : ℝ) * Real.pi / (n : ℝ)) '' (Finset.range (2 * n + 1) : Set ℕ) := by
        intro θ ⟨hsin0, h0, h2pi⟩
        simp only [goodAng, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hsin0
        rw [Real.sin_eq_zero_iff] at hsin0
        obtain ⟨m, hm⟩ := hsin0
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hm_pos : 0 < m := by
          by_contra hle; push Not at hle
          have : (m : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) Real.pi_pos.le
          nlinarith only [hm, h0, this, hn_pos]
        have hm_lt : m < (2 * n : ℤ) := by
          by_contra hge; push Not at hge
          have : (2 * n : ℝ) * Real.pi ≤ (m : ℝ) * Real.pi :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hge) Real.pi_pos.le
          nlinarith only [hm, h2pi, this, hn_pos]
        refine ⟨m.toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
        have hm_cast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
        dsimp only
        rw [hm_cast, hm, mul_div_cancel_left₀ _ hn_pos.ne']
      exact ((Finset.finite_toSet _).image _).subset hsub
    exact hfin.measure_zero _
  have hbadAng_null : volume (goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi) = 0 :=
    measure_mono_null (Set.inter_subset_inter_right _ (Set.Ioo_subset_Ioo_right (by linarith [Real.pi_pos]))) hbadAng_null2
  let D_good : ℝ × ℝ → ℝ := fun p => if p.1 ∈ goodAng then D p.1 p.2 else 0
  have hD_good_meas : Measurable D_good := by
    have hF_cont : Continuous (Function.uncurry fun p : ℝ × ℝ => fun x : ℝ =>
        (G.eval (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))).im) := by
      have hc1 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
          Complex.exp ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I)) := by fun_prop
      exact Complex.continuous_im.comp (G.continuous.comp hc1)
    have hncard_meas : ∀ m : ℕ, MeasurableSet
        {p : ℝ × ℝ | p.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard} := by
      intro m
      have heq : {p : ℝ × ℝ | p.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard} =
          (goodAng ×ˢ Set.univ) ∩ {p : ℝ × ℝ | ∃ x : Fin m → ℝ, Function.Injective x ∧
            ∀ i, (G.eval (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x i : ℂ) + (p.2 : ℂ) * Complex.I))).im = 0} := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, ← slicePolyR_eval]
        constructor
        · rintro ⟨hg, hge⟩
          refine ⟨hg, ?_⟩
          have hp_ne : slicePolyR G p.1 p.2 ≠ 0 := by
            intro h0; have := slicePolyR_leading_coeff G hG hdG p.1 p.2
            rw [h0, Polynomial.coeff_zero] at this; exact hg this.symm
          have hfin := (real_poly_roots_card_le _ hp_ne).1
          rw [Set.ncard_eq_toFinset_card _ hfin] at hge
          obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hge
          let e := t.equivFinOfCardEq ht_card
          refine ⟨fun i => (e.symm i).1, fun i j hij => e.symm.injective (Subtype.ext hij), fun i => ?_⟩
          exact (Set.Finite.mem_toFinset hfin).mp (ht_sub (e.symm i).2)
        · rintro ⟨hg, x, hinj, hx0⟩
          refine ⟨hg, ?_⟩
          have hp_ne : slicePolyR G p.1 p.2 ≠ 0 := by
            intro h0; have := slicePolyR_leading_coeff G hG hdG p.1 p.2
            rw [h0, Polynomial.coeff_zero] at this; exact hg this.symm
          have hfin := (real_poly_roots_card_le _ hp_ne).1
          have hsub : Set.range x ⊆ {r : ℝ | (slicePolyR G p.1 p.2).eval r = 0} := by
            rintro _ ⟨i, rfl⟩; exact hx0 i
          calc m = Nat.card (Fin m) := (Nat.card_fin m).symm
            _ = (Set.range x).ncard := (Set.ncard_range_of_injective hinj).symm
            _ ≤ ({r : ℝ | (slicePolyR G p.1 p.2).eval r = 0}).ncard := Set.ncard_le_ncard hsub hfin
      rw [heq]
      exact (hgoodAng_meas.prod MeasurableSet.univ).inter (measurableSet_ncard_ge hF_cont m)
    have hD_sum : D_good = fun p =>
        (goodAng ×ˢ Set.univ).indicator (fun _ => (n : ℝ)) p -
        ∑ m ∈ Finset.Icc 1 n,
          {p : ℝ × ℝ | p.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard}.indicator
            (fun _ => (1 : ℝ)) p := by
      ext p
      by_cases hg : p.1 ∈ goodAng
      · simp only [D_good, D, if_pos hg, Set.indicator_of_mem (show p ∈ goodAng ×ˢ Set.univ from ⟨hg, trivial⟩)]
        have hle_n : ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard ≤ n := by
          have hp_ne : slicePolyR G p.1 p.2 ≠ 0 := by
            intro h0; have := slicePolyR_leading_coeff G hG hdG p.1 p.2
            rw [h0, Polynomial.coeff_zero] at this; exact hg this.symm
          exact (real_poly_roots_card_le _ hp_ne).2.trans (slicePolyR_natDegree_le G p.1 p.2 |>.trans hdG.le)
        have hsum_eq : ∑ m ∈ Finset.Icc 1 n,
            {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G q.1 q.2).eval x = 0}).ncard}.indicator
              (fun _ => (1 : ℝ)) p =
            (({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard : ℝ) := by
          set c := ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard
          have h1 : ∀ m ∈ Finset.Icc 1 n,
              {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G q.1 q.2).eval x = 0}).ncard}.indicator
                (fun _ => (1 : ℝ)) p = if m ≤ c then (1 : ℝ) else 0 := by
            intro m _; by_cases hm : m ≤ c
            · rw [if_pos hm]; exact Set.indicator_of_mem (show p ∈ {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G q.1 q.2).eval x = 0}).ncard} from ⟨hg, hm⟩) _
            · rw [if_neg hm]; exact Set.indicator_of_notMem (show p ∉ {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G q.1 q.2).eval x = 0}).ncard} from fun h => hm h.2) _
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
          have hfilt : (Finset.Icc 1 n).filter (fun m => m ≤ c) = Finset.Icc 1 c := by
            ext m; simp; omega
          rw [hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          simp
        rw [hsum_eq]
      · simp only [D_good, if_neg hg, Set.indicator_of_notMem (show p ∉ goodAng ×ˢ Set.univ from fun h => hg h.1)]
        have h0 : ∑ m ∈ Finset.Icc 1 n,
            {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G q.1 q.2).eval x = 0}).ncard}.indicator
              (fun _ => (1 : ℝ)) p = 0 :=
          Finset.sum_eq_zero fun m _ => Set.indicator_of_notMem (fun h => hg h.1) _
        rw [h0, sub_zero]
    rw [hD_sum]
    exact (measurable_const.indicator (hgoodAng_meas.prod MeasurableSet.univ)).sub
      (Finset.measurable_sum _ fun m _ => measurable_const.indicator (hncard_meas m))
  have hD_good_bounds : ∀ p : ℝ × ℝ, 0 ≤ D_good p ∧ D_good p ≤ (n : ℝ) := by
    intro p
    dsimp only [D_good]
    split_ifs with hg
    · have hp_ne : slicePolyR G p.1 p.2 ≠ 0 := by
        intro h0; have := slicePolyR_leading_coeff G hG hdG p.1 p.2
        rw [h0, Polynomial.coeff_zero] at this; exact hg this.symm
      have hle_n : ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard ≤ n :=
        (real_poly_roots_card_le _ hp_ne).2.trans ((slicePolyR_natDegree_le G p.1 p.2).trans hdG.le)
      dsimp only [D]
      constructor
      · have : (({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard : ℝ) ≤ n := by exact_mod_cast hle_n
        linarith
      · linarith [Nat.cast_nonneg (α := ℝ) ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard]
    · exact ⟨le_rfl, Nat.cast_nonneg n⟩
  have hD_good_supp : ∀ θ h, R₀ ≤ |h| → D_good (θ, h) = 0 := by
    intro θ h hh
    dsimp only [D_good]
    split_ifs with hg
    · dsimp only [D]
      rw [slicePolyR_uniform_full_roots (by omega) G hG hdG hg hh, sub_self]
    · rfl
  -- Symmetry: D (θ + π) (-h) = D θ h
  have hD_symm : ∀ θ h, D (θ + Real.pi) (-h) = D θ h := by
    intro θ h
    rw [hD_eq, hD_eq]
    congr 2
    have hbij : {x : ℝ | (G.eval (Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) *
        ((x : ℂ) + ((-h : ℝ) : ℂ) * Complex.I))).im = 0} =
        Neg.neg '' {x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hx
        refine ⟨-x, ?_, neg_neg x⟩
        have hexp : Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) = -Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
        have harg : Complex.exp ((θ : ℂ) * Complex.I) * (((-x : ℝ) : ℂ) + (h : ℂ) * Complex.I) =
            Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) := by
          rw [hexp]; push_cast; ring
        rw [harg]; exact hx
      · rintro ⟨y, hy, rfl⟩
        have hexp : Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) = -Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
        have harg : Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) * (((-y : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((θ : ℂ) * Complex.I) * ((y : ℂ) + (h : ℂ) * Complex.I) := by
          rw [hexp]; push_cast; ring
        rw [harg]; exact hy
    rw [hbij, Set.ncard_image_of_injective _ neg_injective]
  have hD_good_symm : ∀ θ h, D_good (θ + Real.pi, -h) = D_good (θ, h) := by
    intro θ h
    dsimp only [D_good]
    have hsin_iff : θ + Real.pi ∈ goodAng ↔ θ ∈ goodAng := by
      simp only [goodAng, Set.mem_ofPred_eq]
      rw [mul_add, Real.sin_add_nat_mul_pi]
      simp
    by_cases hg : θ ∈ goodAng
    · rw [if_pos (hsin_iff.mpr hg), if_pos hg, hD_symm]
    · rw [if_neg (mt hsin_iff.mp hg), if_neg hg]
  -- Bound double integral of D_good over Ioo 0 (2*π) × Ioo 0 H by 8/5
  have hD_int_2pi : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) H, D_good (θ, h) ≤ 8 / 5 := by
    have hfin_Ioo_2pi : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    have hfin_Ioo_pi : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    have hfin_Ioo_H : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) H)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    have hfin_Ioo_nH : IsFiniteMeasure (volume.restrict (Set.Ioo (-H) 0)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    have hD_int_row : ∀ θ : ℝ, Integrable (fun h => D_good (θ, h)) volume := by
      intro θ
      have hm : Measurable (fun h => D_good (θ, h)) := hD_good_meas.comp (measurable_const.prodMk measurable_id)
      have hfin_Icc : IsFiniteMeasure (volume.restrict (Set.Icc (-R₀) R₀)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
      have hint_Icc : IntegrableOn (fun h => D_good (θ, h)) (Set.Icc (-R₀) R₀) volume :=
        Integrable.of_bound hm.aestronglyMeasurable (n : ℝ) (Filter.Eventually.of_forall fun h => by
          rw [Real.norm_of_nonneg (hD_good_bounds _).1]; exact (hD_good_bounds _).2)
      rw [← MeasureTheory.integrable_indicator_iff measurableSet_Icc] at hint_Icc
      refine hint_Icc.congr (Filter.Eventually.of_forall fun h => ?_)
      by_cases hh : h ∈ Set.Icc (-R₀) R₀
      · simp [hh]
      · simp only [Set.indicator_of_notMem hh]
        have habs : R₀ ≤ |h| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hh
          rcases hh with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact (hD_good_supp θ h habs).symm
    have hD_int_2pi_prod : Integrable (fun p : ℝ × ℝ => D_good p)
        ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Set.Ioo (0 : ℝ) H))) :=
      Integrable.of_bound hD_good_meas.aestronglyMeasurable (n : ℝ) (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (hD_good_bounds _).1]; exact (hD_good_bounds _).2)
    have hsplit_2pi : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) H, D_good (θ, h) =
        (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h in Set.Ioo (0 : ℝ) H, D_good (θ, h)) +
        (∫ θ in Set.Ioo Real.pi (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) H, D_good (θ, h)) := by
      have hfin_Ioc_2pi : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      have hD_int_Ioc_prod : Integrable (fun p : ℝ × ℝ => D_good p)
          ((volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Set.Ioo (0 : ℝ) H))) :=
        Integrable.of_bound hD_good_meas.aestronglyMeasurable (n : ℝ) (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (hD_good_bounds _).1]; exact (hD_good_bounds _).2)
      have hint_outer : IntegrableOn (fun θ => ∫ h in Set.Ioo (0 : ℝ) H, D_good (θ, h)) (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume :=
        hD_int_Ioc_prod.integral_prod_left
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
      rw [← Set.Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos]),
        MeasureTheory.setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2 h2.1)
          measurableSet_Ioc
          (hint_outer.mono_set (Set.Ioc_subset_Ioc_right (by linarith [Real.pi_pos])))
          (hint_outer.mono_set (Set.Ioc_subset_Ioc_left Real.pi_pos.le))]
    rw [hsplit_2pi]
    -- Substitute θ = θ' + π and h = -h' on the second half
    have hshift_half : ∫ θ in Set.Ioo Real.pi (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) H, D_good (θ, h) =
        ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h in Set.Ioo (-H) 0, D_good (θ, h) := by
      have h1 : ∫ θ in Set.Ioo Real.pi (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) H, D_good (θ, h) =
          ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h in Set.Ioo (0 : ℝ) H, D_good (θ + Real.pi, h) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          ← intervalIntegral.integral_of_le Real.pi_pos.le,
          ]
        have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi) (d := Real.pi)
          (f := fun θ => ∫ h in Set.Ioo (0 : ℝ) H, D_good (θ, h))
        rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
        exact hcomp.symm
      rw [h1]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hH.le, ← intervalIntegral.integral_of_le (by linarith : -H ≤ 0)]
      have hneg := intervalIntegral.integral_comp_neg (a := -H) (b := 0) (f := fun h => D_good (θ + Real.pi, h))
      simp only [neg_zero, neg_neg] at hneg
      rw [← hneg]
      refine intervalIntegral.integral_congr fun h _ => ?_
      exact hD_good_symm θ h
    rw [hshift_half]
    have hint1 : IntegrableOn (fun θ => ∫ h in Set.Ioo (0 : ℝ) H, D_good (θ, h)) (Set.Ioo (0 : ℝ) Real.pi) volume :=
      IntegrableOn.mono_set (hD_int_2pi_prod.integral_prod_left) (Set.Ioo_subset_Ioo_right (by linarith [Real.pi_pos]))
    have hint2 : IntegrableOn (fun θ => ∫ h in Set.Ioo (-H) 0, D_good (θ, h)) (Set.Ioo (0 : ℝ) Real.pi) volume := by
      have hp : Integrable (fun p : ℝ × ℝ => D_good p)
          ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Set.Ioo (-H) 0))) :=
        Integrable.of_bound hD_good_meas.aestronglyMeasurable (n : ℝ) (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (hD_good_bounds _).1]; exact (hD_good_bounds _).2)
      exact hp.integral_prod_left
    rw [← MeasureTheory.integral_add hint1 hint2]
    have hint_full_outer : IntegrableOn (fun θ => ∫ h : ℝ, D_good (θ, h)) (Set.Ioo (0 : ℝ) Real.pi) volume := by
      have hfin_Icc : IsFiniteMeasure (volume.restrict (Set.Icc (-R₀) R₀)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
      have hp : Integrable (fun p : ℝ × ℝ => D_good p)
          ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Set.Icc (-R₀) R₀))) :=
        Integrable.of_bound hD_good_meas.aestronglyMeasurable (n : ℝ) (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (hD_good_bounds _).1]; exact (hD_good_bounds _).2)
      refine hp.integral_prod_left.congr (Filter.Eventually.of_forall fun θ => ?_)
      dsimp only
      rw [← MeasureTheory.integral_indicator measurableSet_Icc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
      by_cases hh : h ∈ Set.Icc (-R₀) R₀
      · simp [hh]
      · simp only [Set.indicator_of_notMem hh]
        have habs : R₀ ≤ |h| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hh
          rcases hh with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact (hD_good_supp θ h habs).symm
    have hle_full : ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
        ((∫ h in Set.Ioo (0 : ℝ) H, D_good (θ, h)) + (∫ h in Set.Ioo (-H) 0, D_good (θ, h))) ≤
        ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, D_good (θ, h) := by
      refine MeasureTheory.setIntegral_mono_on (hint1.add hint2) hint_full_outer measurableSet_Ioo fun θ _ => ?_
      rw [← MeasureTheory.setIntegral_union
        (Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.1.le h2.2)
        measurableSet_Ioo (hD_int_row θ).integrableOn (hD_int_row θ).integrableOn]
      exact MeasureTheory.setIntegral_le_integral (hD_int_row θ)
        (Filter.Eventually.of_forall fun h => (hD_good_bounds (θ, h)).1)
    have hae_eq : (fun θ => ∫ h : ℝ, D_good (θ, h)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
        fun θ => ∫ h : ℝ, ((n : ℝ) - (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
      have hsub : {θ : ℝ | ¬(θ ∈ Set.Ioo (0 : ℝ) Real.pi →
          ∫ h : ℝ, D_good (θ, h) = ∫ h : ℝ, ((n : ℝ) - (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)))} ⊆ goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi := by
        intro θ hθ
        simp only [Set.mem_ofPred_eq, Classical.not_imp] at hθ
        refine ⟨?_, hθ.1⟩
        intro hg
        apply hθ.2
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        simp only [D_good, if_pos hg, hD_eq]
      exact measure_mono_null hsub hbadAng_null
    refine hle_full.trans ?_
    rw [MeasureTheory.integral_congr_ae hae_eq]
    linarith
  -- Combine phase-drop and D_good double integrals
  let W : ℝ → ℝ → ℝ := fun θ h => (∑ i : Fin (n - k), (1 - phaseDrop1 s θ h (ξ i))) + D_good (θ, h)
  have hW_nn : ∀ θ h, 0 ≤ W θ h := fun θ h =>
    add_nonneg (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (phaseDrop1_le_one s θ h (ξ i)))
      (hD_good_bounds (θ, h)).1
  have hW_meas : Measurable (Function.uncurry W) := by
    unfold Function.uncurry W
    exact (Finset.measurable_sum _ fun i _ => measurable_const.sub (phaseDrop1_measurable s (ξ i))).add hD_good_meas
  have hfin_Ioo_2pi : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hfin_Ioo_H : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) H)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hW_int : Integrable (Function.uncurry W)
      ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Set.Ioo (0 : ℝ) H))) := by
    refine Integrable.of_bound hW_meas.aestronglyMeasurable (2 * ((n - k : ℕ) : ℝ) + (n : ℝ))
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (hW_nn p.1 p.2)]
    have h1 : ∑ i : Fin (n - k), (1 - phaseDrop1 s p.1 p.2 (ξ i)) ≤ 2 * ((n - k : ℕ) : ℝ) := by
      calc ∑ i : Fin (n - k), (1 - phaseDrop1 s p.1 p.2 (ξ i))
          ≤ ∑ _i : Fin (n - k), (2 : ℝ) := Finset.sum_le_sum fun i _ => by linarith [phaseDrop1_ge_neg_one s p.1 p.2 (ξ i)]
        _ = 2 * ((n - k : ℕ) : ℝ) := by simp [Finset.card_univ, Fintype.card_fin]; ring
    linarith [(hD_good_bounds p).2]
  have hW_double_lt : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) H, W θ h <
      2 * Real.pi * H * (1 - γ) * ((n - 2 * k - 1 : ℕ) : ℝ) := by
    have hP_int : ∀ i : Fin (n - k), Integrable (fun p : ℝ × ℝ => 1 - phaseDrop1 s p.1 p.2 (ξ i))
        ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Set.Ioo (0 : ℝ) H))) := fun i =>
      Integrable.of_bound (measurable_const.sub (phaseDrop1_measurable s (ξ i))).aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [phaseDrop1_le_one s p.1 p.2 (ξ i)], by linarith [phaseDrop1_ge_neg_one s p.1 p.2 (ξ i)]⟩)
    have hD_prod : Integrable (fun p : ℝ × ℝ => D_good p)
        ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Set.Ioo (0 : ℝ) H))) :=
      Integrable.of_bound hD_good_meas.aestronglyMeasurable (n : ℝ) (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (hD_good_bounds _).1]; exact (hD_good_bounds _).2)
    have hsplitW : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) H, W θ h =
        (∑ i : Fin (n - k), ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) H, (1 - phaseDrop1 s θ h (ξ i))) +
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) H, D_good (θ, h) := by
      have hinner : ∀ θ : ℝ, ∫ h in Set.Ioo (0 : ℝ) H, W θ h =
          (∑ i : Fin (n - k), ∫ h in Set.Ioo (0 : ℝ) H, (1 - phaseDrop1 s θ h (ξ i))) +
          ∫ h in Set.Ioo (0 : ℝ) H, D_good (θ, h) := by
        intro θ
        have hi_row : ∀ i : Fin (n - k), IntegrableOn (fun h => 1 - phaseDrop1 s θ h (ξ i)) (Set.Ioo (0 : ℝ) H) volume := fun i =>
          Integrable.of_bound ((measurable_const.sub (phaseDrop1_measurable s (ξ i))).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 2
            (Filter.Eventually.of_forall fun h => by
              rw [Real.norm_eq_abs, abs_le]
              exact ⟨by linarith [phaseDrop1_le_one s θ h (ξ i)], by linarith [phaseDrop1_ge_neg_one s θ h (ξ i)]⟩)
        have hD_row : IntegrableOn (fun h => D_good (θ, h)) (Set.Ioo (0 : ℝ) H) volume :=
          Integrable.of_bound (hD_good_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (n : ℝ)
            (Filter.Eventually.of_forall fun h => by rw [Real.norm_of_nonneg (hD_good_bounds _).1]; exact (hD_good_bounds _).2)
        dsimp only [W]
        rw [MeasureTheory.integral_add (integrable_finsetSum _ fun i _ => hi_row i) hD_row,
          MeasureTheory.integral_finsetSum _ fun i _ => hi_row i]
      simp_rw [hinner]
      rw [MeasureTheory.integral_add
        (integrable_finsetSum _ fun i _ => (hP_int i).integral_prod_left)
        hD_prod.integral_prod_left,
        MeasureTheory.integral_finsetSum _ fun i _ => (hP_int i).integral_prod_left]
    rw [hsplitW]
    have hsum_le : ∑ i : Fin (n - k), ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) H, (1 - phaseDrop1 s θ h (ξ i)) ≤
        ((n - k : ℕ) : ℝ) * (2 * Real.pi * H * ((2 * (H / s) * Real.arctan (H / s) - Real.log (1 + (H / s) ^ 2)) /
          (Real.pi * (H / s)))) + 4 * S := by
      calc ∑ i : Fin (n - k), ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) H, (1 - phaseDrop1 s θ h (ξ i))
          ≤ ∑ i : Fin (n - k), (2 * Real.pi * H * ((2 * (H / s) * Real.arctan (H / s) - Real.log (1 + (H / s) ^ 2)) /
              (Real.pi * (H / s))) + 4 * ‖ξ i‖) := Finset.sum_le_sum fun i _ => phaseDrop1_double_integral_le hs hH (ξ i)
        _ = ((n - k : ℕ) : ℝ) * (2 * Real.pi * H * ((2 * (H / s) * Real.arctan (H / s) - Real.log (1 + (H / s) ^ 2)) /
              (Real.pi * (H / s)))) + 4 * ∑ i : Fin (n - k), ‖ξ i‖ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
        _ ≤ _ := by linarith
    have hc_mul : 2 * Real.pi * H * (((n - k : ℕ) : ℝ) * ((2 * (H / s) * Real.arctan (H / s) - Real.log (1 + (H / s) ^ 2)) /
          (Real.pi * (H / s))) + (2 * S + 4 / 5) / (Real.pi * H)) <
        2 * Real.pi * H * (1 - γ) * ((n - 2 * k - 1 : ℕ) : ℝ) := by
      have hc' := (div_lt_iff₀ h1γ_pos).mp hc
      have h1 := mul_lt_mul_of_pos_left hc' (by positivity : (0 : ℝ) < 2 * Real.pi * H)
      linarith
    have hsimp_lhs : 2 * Real.pi * H * (((n - k : ℕ) : ℝ) * ((2 * (H / s) * Real.arctan (H / s) - Real.log (1 + (H / s) ^ 2)) /
          (Real.pi * (H / s))) + (2 * S + 4 / 5) / (Real.pi * H)) =
        ((n - k : ℕ) : ℝ) * (2 * Real.pi * H * ((2 * (H / s) * Real.arctan (H / s) - Real.log (1 + (H / s) ^ 2)) /
          (Real.pi * (H / s)))) + 4 * S + 8 / 5 := by
      field_simp [Real.pi_pos.ne', hH.ne']
      ring
    linarith
  -- Find θ ∈ Ioo 0 (2*π) with θ ∈ goodAng and ∫ h in Ioo 0 H, W θ h < H * (1 - γ) * T
  have hex_θ : ∃ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), θ ∈ goodAng ∧
      ∫ h in Set.Ioo (0 : ℝ) H, W θ h < H * (1 - γ) * ((n - 2 * k - 1 : ℕ) : ℝ) := by
    by_contra hall
    push Not at hall
    have hae_ge : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))),
        H * (1 - γ) * ((n - 2 * k - 1 : ℕ) : ℝ) ≤ ∫ h in Set.Ioo (0 : ℝ) H, W θ h := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
      have hsub : {θ : ℝ | ¬(θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) →
          H * (1 - γ) * ((n - 2 * k - 1 : ℕ) : ℝ) ≤ ∫ h in Set.Ioo (0 : ℝ) H, W θ h)} ⊆
          goodAngᶜ ∩ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
        intro θ hθ
        simp only [Set.mem_ofPred_eq, Classical.not_imp] at hθ
        exact ⟨fun hg => hθ.2 (hall θ hθ.1 hg), hθ.1⟩
      exact measure_mono_null hsub hbadAng_null2
    have hint_c : IntegrableOn (fun _ : ℝ => H * (1 - γ) * ((n - 2 * k - 1 : ℕ) : ℝ))
        (Set.Ioo (0 : ℝ) (2 * Real.pi)) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hge := MeasureTheory.integral_mono_ae hint_c hW_int.integral_prod_left hae_ge
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hge
    dsimp only [Function.uncurry] at hge
    linarith
  obtain ⟨θ, hθ_mem, hθ_good, hθ_int⟩ := hex_θ
  -- Markov on h ∈ Ioo 0 H
  let T : ℝ := ((n - 2 * k - 1 : ℕ) : ℝ)
  let B : Set ℝ := {h ∈ Set.Ioo (0 : ℝ) H | T ≤ W θ h}
  let badH : Set ℝ := Set.range (fun i : Fin (n - k) => (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i).im)
  let Hgood : Set ℝ := {h ∈ Set.Ioo (0 : ℝ) H | (∀ i, h ≠ (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i).im) ∧ W θ h < T}
  have hW_row_meas : Measurable (W θ) := hW_meas.comp (measurable_const.prodMk measurable_id)
  have hW_row_int : IntegrableOn (W θ) (Set.Ioo (0 : ℝ) H) volume :=
    Integrable.of_bound hW_row_meas.aestronglyMeasurable (2 * ((n - k : ℕ) : ℝ) + (n : ℝ))
      (Filter.Eventually.of_forall fun h => by
        rw [Real.norm_of_nonneg (hW_nn θ h)]
        have h1 : ∑ i : Fin (n - k), (1 - phaseDrop1 s θ h (ξ i)) ≤ 2 * ((n - k : ℕ) : ℝ) := by
          calc ∑ i : Fin (n - k), (1 - phaseDrop1 s θ h (ξ i))
              ≤ ∑ _i : Fin (n - k), (2 : ℝ) := Finset.sum_le_sum fun i _ => by linarith [phaseDrop1_ge_neg_one s θ h (ξ i)]
            _ = 2 * ((n - k : ℕ) : ℝ) := by simp [Finset.card_univ, Fintype.card_fin]; ring
        linarith [(hD_good_bounds (θ, h)).2])
  have hB_meas : MeasurableSet B := measurableSet_Ioo.inter (hW_row_meas measurableSet_Ici)
  have hB_le : T * (volume B).toReal ≤ ∫ h in Set.Ioo (0 : ℝ) H, W θ h := by
    have h1 : T * (volume B).toReal = ∫ _h in B, T := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    rw [h1]
    have h2 : ∫ _h in B, T ≤ ∫ h in B, W θ h :=
      MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := (measure_mono (fun _ h => h.1) |>.trans_lt measure_Ioo_lt_top).ne))
        (hW_row_int.mono_set (fun _ h => h.1)) hB_meas (fun h hh => hh.2)
    have h3 : ∫ h in B, W θ h ≤ ∫ h in Set.Ioo (0 : ℝ) H, W θ h :=
      MeasureTheory.setIntegral_mono_set hW_row_int
        (Filter.Eventually.of_forall fun h => hW_nn θ h)
        (Filter.Eventually.of_forall fun h hh => hh.1)
    exact h2.trans h3
  have hB_vol : (volume B).toReal < (1 - γ) * H := by
    have : T * (volume B).toReal < T * ((1 - γ) * H) := by linarith
    exact lt_of_mul_lt_mul_left this hT_pos.le
  have hHgood_meas : MeasurableSet Hgood := by
    have heq : Hgood = (Set.Ioo (0 : ℝ) H \ B) \ badH := by
      ext h; simp only [Hgood, B, badH, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_range, not_exists,
        not_and, not_le]
      tauto
    rw [heq]
    exact (measurableSet_Ioo.diff hB_meas).diff (Set.finite_range _).measurableSet
  have hvol_Hgood : γ * H < (volume Hgood).toReal := by
    have hsub : Set.Ioo (0 : ℝ) H ⊆ Hgood ∪ B ∪ badH := by
      intro h hh
      by_cases hbad : h ∈ badH
      · exact Or.inr hbad
      · by_cases hBmem : T ≤ W θ h
        · exact Or.inl (Or.inr ⟨hh, hBmem⟩)
        · refine Or.inl (Or.inl ⟨hh, fun i => ?_, not_le.mp hBmem⟩)
          intro heq; exact hbad ⟨i, heq.symm⟩
    have hmeas_le : volume (Set.Ioo (0 : ℝ) H) ≤ volume Hgood + volume B := by
      calc volume (Set.Ioo (0 : ℝ) H) ≤ volume (Hgood ∪ B ∪ badH) := measure_mono hsub
        _ ≤ volume (Hgood ∪ B) + volume badH := measure_union_le _ _
        _ = volume (Hgood ∪ B) + 0 := by rw [(Set.finite_range _).measure_zero]
        _ ≤ volume Hgood + volume B := by rw [add_zero]; exact measure_union_le _ _
    have hfinH : volume Hgood ≠ ⊤ := ((measure_mono (fun _ h => h.1)).trans_lt measure_Ioo_lt_top).ne
    have hfinB : volume B ≠ ⊤ := ((measure_mono (fun _ h => h.1)).trans_lt measure_Ioo_lt_top).ne
    have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinH, hfinB⟩) hmeas_le
    rw [ENNReal.toReal_add hfinH hfinB, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hH.le] at htoReal
    linarith
  have hHgood_ne : Hgood.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty, ENNReal.toReal_zero] at hvol_Hgood
    linarith [mul_pos hγ0 hH]
  have hHgood_bddB : BddBelow Hgood := ⟨0, fun h hh => hh.1.1.le⟩
  have hHgood_bddA : BddAbove Hgood := ⟨H, fun h hh => hh.1.2.le⟩
  let a := sInf Hgood
  let b := sSup Hgood
  have hsub_Icc : Hgood ⊆ Set.Icc a b := fun h hh => ⟨csInf_le hHgood_bddB hh, le_csSup hHgood_bddA hh⟩
  have hba : γ * H < b - a := by
    have h1 : (volume Hgood).toReal ≤ (volume (Set.Icc a b)).toReal :=
      ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono hsub_Icc)
    have hab_le : a ≤ b := by
      obtain ⟨h, hh⟩ := hHgood_ne
      exact (hsub_Icc hh).1.trans (hsub_Icc hh).2
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab_le)] at h1
    linarith
  let ε := (b - a - γ * H) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨h₀, hh₀_mem, hh₀_lt⟩ := Real.lt_sInf_add_pos hHgood_ne hε
  obtain ⟨h₁, hh₁_mem, hh₁_gt⟩ := exists_lt_of_lt_csSup hHgood_ne (by linarith : b - ε < b)
  refine ⟨θ, hθ_mem, hθ_good, h₀, h₁, hh₀_mem.1.1, hh₁_mem.1.2, by dsimp only [ε] at hh₀_lt hh₁_gt; linarith,
    hh₀_mem.2.1, hh₁_mem.2.1, ?_, ?_⟩
  · have hW0 := hh₀_mem.2.2
    dsimp only [W, D_good, D] at hW0
    rw [if_pos hθ_good] at hW0
    have hsum_eq : ∑ i : Fin (n - k), (1 - phaseDrop1 s θ h₀ (ξ i)) =
        ((n - k : ℕ) : ℝ) - ∑ i : Fin (n - k), phaseDrop1 s θ h₀ (ξ i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  · have hW1 := hh₁_mem.2.2
    dsimp only [W, D_good, D] at hW1
    rw [if_pos hθ_good] at hW1
    have hsum_eq : ∑ i : Fin (n - k), (1 - phaseDrop1 s θ h₁ (ξ i)) =
        ((n - k : ℕ) : ℝ) - ∑ i : Fin (n - k), phaseDrop1 s θ h₁ (ξ i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith

end OMA.Erdos114H3H2

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1.H2 := by
  intro n k hn28 hn255 hk7 hkn G hG hdG hc1 hD ξ hξ r s H γ A S D uB B V₀
    hr hs hH hγ0 hγ1 huB hS hS2 hc huB2 hB hV₀ z hz
  open Polynomial OMA.Erdos114H3H2 in
  obtain ⟨h2k, θ, _, hsin, h₀, h₁, hh₀_pos, hh₁_lt, hsep, hne₀, hne₁, hdef₀, hdef₁⟩ :=
    exists_good_angle_and_two_heights_H2 hn28 hk7 hkn G hG hdG hD ξ hs hH hγ0 hγ1 hS hc
  have hsum_ξ : ∑ i : Fin (n - k), ξ i = 0 :=
    roots_sum_eq_zero (by omega) G hG hdG hc1 ξ hξ
  have hP_eq : C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G) =
      ∏ i : Fin (n - k), (X - C (ξ i)) :=
    monic_deriv_eq_prod (by omega) G hG hdG ξ hξ
  have hB_nn : 0 ≤ B := le_trans (pow_nonneg huB _) hB
  let T : ℂ[X] := ∑ j ∈ Finset.range (n - k + 1), C (G.coeff (n - j)) * X ^ (n - j)
  let Q : ℂ[X] := G - T
  have hQ_deg : Q.natDegree < k := by
    by_cases hQ0 : Q = 0
    · rw [hQ0, Polynomial.natDegree_zero]; omega
    · refine (Polynomial.natDegree_lt_iff_degree_lt hQ0).mpr ?_
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro d hd
      simp only [Q, T, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hdn : d ≤ n
      · have hsum_d : ∑ j ∈ Finset.range (n - k + 1), (if d = n - j then G.coeff (n - j) else 0) = G.coeff d := by
          have h1 : ∀ j ∈ Finset.range (n - k + 1),
              (if d = n - j then G.coeff (n - j) else 0) = if j = n - d then G.coeff d else 0 := by
            intro j hj
            simp only [Finset.mem_range] at hj
            by_cases hjd : j = n - d
            · subst hjd; rw [if_pos (by omega), if_pos rfl, show n - (n - d) = d by omega]
            · rw [if_neg (by omega), if_neg hjd]
          rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
        rw [hsum_d, sub_self]
      · have hG0 : G.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hT0 : ∑ j ∈ Finset.range (n - k + 1), (if d = n - j then G.coeff (n - j) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => if_neg (by omega)
        rw [hG0, hT0, sub_zero]
  let K : ℕ → ℝ := fun j =>
    (n.factorial : ℝ) / (((n - k).factorial * j.factorial : ℕ) : ℝ) *
      (s ^ min (1 + j) (k - j) * (2 * s) ^ (k - j - min (1 + j) (k - j)) /
        ((∏ i ∈ Finset.range 5, (min ((j + 1) * 2 ^ i) (k + 1 - (j + 1) * 2 ^ i)).factorial : ℕ) : ℝ)) * B +
    (n.choose j : ℝ) * (H + S / ((n - k : ℕ) : ℝ)) ^ (n - j)
  have hK_nn : ∀ j < k, 0 ≤ K j := fun j _ => by
    have hS_nn : 0 ≤ S := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hS
    dsimp only [K]; positivity
  -- Helper: bound |(slicePolyR Q θ h).coeff j| ≤ K j for any good height h ∈ (0, H)
  have hslice_Q_bd : ∀ h : ℝ, 0 < h → h < H →
      (∀ i : Fin (n - k), h ≠ (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i).im) →
      ((n : ℝ) - (({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard : ℝ)) +
        (((n - k : ℕ) : ℝ) - ∑ i : Fin (n - k), phaseDrop1 s θ h (ξ i)) < ((n - 2 * k - 1 : ℕ) : ℝ) →
      ∀ j < k, |(slicePolyR Q θ h).coeff j| ≤ K j := by
    intro h hh0 hhH hne hdef j hjk
    have hdeg_p : (slicePolyR G θ h).natDegree = n := slicePolyR_natDegree_eq G hG hdG hsin h
    have hKin := phase_lift_roots_in_Ioo (by omega : k ≤ n) hs G hG hdG ξ hξ hne
    have hroots : ∀ r < k, r + 1 ≤ ({t ∈ Set.Icc (-s) s | (Polynomial.derivative^[r] (slicePolyR G θ h)).eval t = 0}).ncard :=
      fun r hr => poly_roots_in_Icc_ge_succ hr h2k hs (slicePolyR G θ h) hdeg_p hKin hdef
    have hMk : ∀ t ∈ Set.Icc (-s) s,
        |(Polynomial.derivative^[k] (slicePolyR G θ h)).eval t| ≤ (n.descFactorial k : ℝ) * B := by
      intro t ht
      rw [slicePolyR_iterate_derivative_eval]
      have hdf : (n.descFactorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
      have hGk : Polynomial.derivative^[k] G = C (n.descFactorial k : ℂ) * ∏ i : Fin (n - k), (X - C (ξ i)) := by
        rw [← hP_eq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hdf, map_one, one_mul]
      let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((t : ℂ) + (h : ℂ) * Complex.I)
      have hw_sq : ‖w‖ ^ 2 ≤ s ^ 2 + H ^ 2 := by
        have h1 : ‖w‖ = ‖(t : ℂ) + (h : ℂ) * Complex.I‖ := by
          dsimp only [w]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        rw [h1, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add]
        have ht2 : t ^ 2 ≤ s ^ 2 := by
          have h1 : |t| ≤ s := abs_le.mpr ht
          have h2 : |t| ^ 2 ≤ s ^ 2 := by nlinarith [abs_nonneg t]
          rwa [sq_abs] at h2
        nlinarith [hh0, hhH]
      have hprod_sq : (∏ i : Fin (n - k), ‖w - ξ i‖) ^ 2 ≤ (uB ^ (n - k)) ^ 2 := by
        have h1 := am_gm_prod_norm_sq_le (by omega : 1 ≤ n - k) ξ hsum_ξ w
        have h2 : ‖w‖ ^ 2 + (∑ i : Fin (n - k), ‖ξ i‖ ^ 2) / ((n - k : ℕ) : ℝ) ≤ uB ^ 2 := by
          have hdiv : (∑ i : Fin (n - k), ‖ξ i‖ ^ 2) / ((n - k : ℕ) : ℝ) ≤ (A ^ 2 + (S - A) * D) / ((n - k : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hS2 (by positivity)
          linarith
        calc (∏ i : Fin (n - k), ‖w - ξ i‖) ^ 2
            ≤ (‖w‖ ^ 2 + (∑ i : Fin (n - k), ‖ξ i‖ ^ 2) / ((n - k : ℕ) : ℝ)) ^ (n - k) := h1
          _ ≤ (uB ^ 2) ^ (n - k) := pow_le_pow_left₀ (by positivity) h2 _
          _ = (uB ^ (n - k)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      have hprod_le : ∏ i : Fin (n - k), ‖w - ξ i‖ ≤ B :=
        (le_of_sq_le_sq hprod_sq (pow_nonneg huB _)).trans hB
      calc |(Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * (Polynomial.derivative^[k] G).eval w).im|
          ≤ ‖Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * (Polynomial.derivative^[k] G).eval w‖ :=
            Complex.abs_im_le_norm _
        _ = (n.descFactorial k : ℝ) * ∏ i : Fin (n - k), ‖w - ξ i‖ := by
            rw [hGk, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_mul, norm_mul,
              Complex.norm_natCast, norm_prod]
            have hexp1 : ‖Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
              have : (k : ℂ) * (θ : ℂ) * Complex.I = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [hexp1, one_mul]
            congr 1; refine Finset.prod_congr rfl fun i _ => by simp
        _ ≤ (n.descFactorial k : ℝ) * B := mul_le_mul_of_nonneg_left hprod_le (by positivity)
    have hG_bd := iterated_rolle_coeff_bound hjk (by omega : k ≤ 255) hs (by positivity) (slicePolyR G θ h) hroots hMk
    have hT_bd := high_part_slice_coeff_le (θ := θ) hjk (by omega) G hG hdG ξ hξ hh0 hhH hS
    have hQ_sub : slicePolyR Q θ h = slicePolyR G θ h - slicePolyR T θ h := by
      apply Polynomial.funext; intro x
      simp [Q, slicePolyR_eval]
    rw [hQ_sub, Polynomial.coeff_sub]
    refine (abs_sub _ _).trans (add_le_add ?_ hT_bd)
    refine hG_bd.trans (le_of_eq ?_)
    have hdf_eq : (n.descFactorial k : ℝ) = (n.factorial : ℝ) / ((n - k).factorial : ℝ) := by
      have h1 : n.descFactorial k * (n - k).factorial = n.factorial := descFactorial_mul_factorial_sub (by omega)
      have h2 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      field_simp [h2]; exact_mod_cast h1
    rw [hdf_eq, Nat.cast_mul]
    ring
  have hK₀ : ∀ j < k, |(slicePolyR Q θ h₀).coeff j| ≤ K j :=
    hslice_Q_bd h₀ hh₀_pos (by linarith [mul_pos hγ0 hH]) hne₀ hdef₀
  have hK₁ : ∀ j < k, |(slicePolyR Q θ h₁).coeff j| ≤ K j :=
    hslice_Q_bd h₁ (by linarith [mul_pos hγ0 hH]) hh₁_lt hne₁ hdef₁
  have hbound := two_slice_deriv_bound (by omega : 1 ≤ k) Q hQ_deg hH hγ0 hr hh₀_pos hh₁_lt hsep K hK_nn hK₀ hK₁ z hz
  exact hbound.trans hV₀
