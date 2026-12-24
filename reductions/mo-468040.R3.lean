import OMAStatements.S_mo_468040

/-!
# An effective large-even-part bound for balanced multipartite Alon–Tarsi numbers

Reduction mo-468040.R3. Credit: @damred. Source: MathOverflow 468040.
For each fixed k ≥ 2 we prove the registered equality for every even n above
the explicit threshold given in H1 and H2. Thus only the two bounded-size regimes
H1 and H2 remain; the bound is not designed to be computationally efficient.

The Fourier grid extracts the middle coefficient. A Gram determinant deficit
discards configurations with too many irregular transversals. In the remaining
ones an anchor transversal gives distinct roots around which almost all
vertices of each part cluster. A one-site comparison suppresses configurations
outside the separated root tubes. On the tubes, pairing the even clone sets
into 2-by-2 blocks proves strict positivity, so cancellation cannot erase the
coefficient. One Taylor term for the exponential makes both error estimates
effective. No unproved assertion about individual Fourier terms is used.
-/


section

open scoped BigOperators

section

open scoped BigOperators

open MvPolynomial

namespace MO468040Certificate
open Classical

/-- Finite Fourier extraction of a multivariate coefficient. -/
theorem extract {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (p : MvPolynomial I ℤ)
    (d : I →₀ ℕ) (z w : I → A → ℂ) (H : ℂ)
    (hm : ∀ u ∈ p.support, ∀ i, ∑ a, z i a ^ u i * w i a = if u i = d i then H else 0) :
    (∑ a : I → A, p.eval₂ (Int.castRingHom ℂ) (fun i => z i (a i)) * ∏ i, w i (a i)) =
      ((p.coeff d : ℤ) : ℂ) * H ^ Fintype.card I := by
  classical
  simp_rw [eval₂_eq', Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ u ∈ p.support, ((p.coeff u : ℤ) : ℂ) * ∏ i, ∑ a : A, z i a ^ u i * w i a := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Fintype.prod_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.prod_mul_distrib]
      simp [mul_assoc]
    _ = ∑ u ∈ p.support, (if u = d then ((p.coeff u : ℤ) : ℂ) * H ^ Fintype.card I else 0) := by
      apply Finset.sum_congr rfl
      intro u hu
      simp_rw [hm u hu]
      split_ifs with e
      · subst u; simp
      · obtain ⟨i, hi⟩ : ∃ i, u i ≠ d i := by
          by_contra! hh
          exact e (Finsupp.ext hh)
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]
    _ = _ := by
      by_cases hd : d ∈ p.support
      · simp [hd]
      · have : p.coeff d = 0 := by simpa only [MvPolynomial.mem_support_iff, not_not] using hd
        simp [hd, this]

theorem cyclic_moment (L : ℕ) (hL : 0 < L) (z : ℂ) (hz : IsPrimitiveRoot z L)
    (e d : ℕ) (he : e < L) (hd : d < L) :
    ∑ a : Fin L, (z ^ a.val) ^ e * (z ^ a.val) ^ (L-d) =
       if e = d then (L : ℂ) else 0 := by
  classical
  let t := e+(L-d)
  have conv (a : Fin L) : (z ^ a.val) ^ e * (z ^ a.val) ^ (L-d) =
      (z ^ t) ^ a.val := by
    rw [← pow_add, ← pow_mul, ← pow_mul, Nat.mul_comm]
  simp_rw [conv]
  rw [Fin.sum_univ_eq_sum_range]
  by_cases h : e = d
  · subst e
    have ht : t = L := by dsimp [t]; omega
    simp [ht, hz.pow_eq_one]
  · have hnot : z ^ t ≠ 1 := by
      intro eq
      have dv := hz.dvd_of_pow_eq_one t eq
      have hp : 0 < t := by dsimp [t]; omega
      have hl : t < 2 * L := by dsimp [t]; omega
      obtain ⟨q,hq⟩ := dv
      have hq1 : q = 1 := by
        by_contra! hn
        rcases Nat.eq_zero_or_pos q with e'|e'
        · simp [e'] at hq; omega
        · have hq2 : 2 ≤ q := by omega
          have := Nat.mul_le_mul_left L hq2
          omega
      simp [hq1] at hq
      dsimp [t] at hq; omega
    rw [if_neg h]
    apply (mul_left_cancel₀ (sub_ne_zero.mpr hnot))
    rw [mul_zero, mul_geom_sum, ← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow, sub_self]

theorem graph_extract {V : Type} [DecidableEq V] [Fintype V] (E : Finset (V × V))
    (L : ℕ) (hEL : E.card < L) (z : ℂ) (hz : IsPrimitiveRoot z L)
    (d : V →₀ ℕ) (hd : ∀ i, d i < L) :
    (∑ a : V → Fin L, (∏ e ∈ E, (z ^ (a e.1).val - z ^ (a e.2).val)) *
        ∏ i, (z ^ (a i).val) ^ (L - d i)) =
      (((∏ e ∈ E, ((X e.1 : MvPolynomial V ℤ) - X e.2)).coeff d : ℤ) : ℂ) *
        (L : ℂ) ^ Fintype.card V := by
  classical
  let p : MvPolynomial V ℤ := ∏ e ∈ E, (X e.1 - X e.2)
  have bound (i : V) : p.degreeOf i ≤ E.card := by
    calc p.degreeOf i ≤ ∑ e ∈ E, degreeOf i ((X e.1 : MvPolynomial V ℤ) - X e.2) :=
            degreeOf_prod_le _ _ _
         _ ≤ ∑ _e ∈ E, 1 := Finset.sum_le_sum (fun e _ => (degreeOf_sub_le _ _ _).trans (by
               simp only [degreeOf_X]; split_ifs <;> decide))
         _ = _ := by simp
  have ht := extract p d (fun _ (a : Fin L) => z ^ a.val)
      (fun i (a : Fin L) => (z ^ a.val) ^ (L-d i)) (L : ℂ) (by
        intro s hs i
        apply cyclic_moment L (Nat.zero_lt_of_lt hEL) z hz (s i) (d i) _ (hd i)
        exact lt_of_le_of_lt ((le_degreeOf_of_mem_support i hs).trans (bound i)) hEL)
  simpa [p, eval₂_prod, eval₂_sub, eval₂_X] using ht

end MO468040Certificate

end

section

open scoped BigOperators ComplexOrder

namespace MO468040Certificate
open Classical

open Matrix Complex

theorem psd_exp_trace {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (h : A.PosSemidef) :
    ‖A.det‖ ≤ Real.exp (A.trace.re - Fintype.card I) := by
  have hn : ∀ i, 0 ≤ h.isHermitian.eigenvalues i := h.eigenvalues_nonneg
  have hs : ∑ i, h.isHermitian.eigenvalues i = A.trace.re := by
    simpa using (congrArg Complex.re h.isHermitian.trace_eq_sum_eigenvalues).symm
  rw [h.isHermitian.det_eq_prod_eigenvalues, norm_prod]
  have hh (i : I) : ‖(h.isHermitian.eigenvalues i : ℂ)‖ = h.isHermitian.eigenvalues i := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn i)]
  change (∏ i, ‖(h.isHermitian.eigenvalues i : ℂ)‖) ≤ _
  simp_rw [hh]
  calc _ ≤ ∏ i, Real.exp (h.isHermitian.eigenvalues i - 1) := Finset.prod_le_prod
                (fun i _ => hn i) (fun i _ => by simpa using Real.add_one_le_exp (h.isHermitian.eigenvalues i - 1))
       _ = _ := by rw [← Real.exp_sum, Finset.sum_sub_distrib, hs]; simp

theorem unit_frame_bound {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (h : A.PosSemidef) (ht : A.trace = Fintype.card I) :
    ‖A.det‖ ≤ 1 := by
  simpa [ht] using psd_exp_trace A h

end MO468040Certificate

namespace MO468040Certificate
open Classical

open Matrix Complex

theorem project_col {I : Type} [Fintype I] (a b : I → ℂ)
    (ha : ∑ i, star (a i)*a i = 1) (hb : ∑ i, star (b i)*b i = 1) :
    let c := ∑ i, star (b i)*a i
    ∑ i, star (a i-c*b i)*(a i-c*b i) = 1-star c*c := by
  classical
  dsimp only
  let c := ∑ i, star (b i)*a i
  have hc : ∑ i, star (a i)*b i = star c := by simp [c,star_sum,star_mul]
  have he (i : I) : star (a i-c*b i)*(a i-c*b i) =
      star (a i)*a i - c*(star (a i)*b i) - star c*(star (b i)*a i) +
        (star c*c)*(star (b i)*b i) := by rw [star_sub, star_mul]; ring
  change ∑ i, star (a i-c*b i)*(a i-c*b i) = 1-star c*c
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
     ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ha, hb, hc]
  change 1-c*star c-star c*c+star c*c*1=1-star c*c
  ring

end MO468040Certificate

namespace MO468040Certificate
open Classical

open Matrix Complex

theorem one_pair_defect {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (hcol : ∀ i, ∑ l, star (A l i)*A l i = 1)
    (i j : V) (hij : i ≠ j) :
    let c := ∑ l, star (A l j)*A l i
    ‖A.det‖^2 ≤ Real.exp (-Complex.normSq c) := by
  classical
  let c := ∑ l, star (A l j)*A l i
  let B := A.updateCol i (fun l => A l i + (-c) • A l j)
  have hdet : B.det=A.det := A.det_updateCol_add_smul_self hij (-c)
  have hit : ∑ l, star (B l i)*B l i = 1-star c*c := by
    simpa [B, c, Matrix.updateCol_self,sub_eq_add_neg] using
      (project_col (fun l => A l i) (fun l => A l j) (hcol i) (hcol j))
  have hji (q : V) (hq : q ≠ i) : ∑ l, star (B l q)*B l q = 1 := by
    simpa [B, Matrix.updateCol_ne hq] using hcol q
  have hdiag (q : V) : (Bᴴ * B) q q = 1 - (if q=i then star c*c else 0) := by
    rw [Matrix.mul_apply]
    by_cases hq : q=i
    · subst q; simpa using hit
    · simpa [hq] using hji q hq
  have htr : (Bᴴ*B).trace = (Fintype.card V : ℂ) - star c*c := by
    change ∑ q,(Bᴴ*B) q q = _
    simp [hdiag, Finset.sum_sub_distrib]
  have hh := psd_exp_trace _ (Matrix.posSemidef_conjTranspose_mul_self B)
  rw [Matrix.det_mul, Matrix.det_conjTranspose, hdet, norm_mul, norm_star, htr] at hh
  change ‖A.det‖ ^ 2 ≤ Real.exp (-Complex.normSq c)
  convert hh using 1
  · ring
  · congr 1
    rw [show star c*c=(Complex.normSq c : ℂ) by exact Complex.normSq_eq_conj_mul_self.symm]
    simp

end MO468040Certificate

namespace MO468040Certificate
open Classical

open Matrix Complex

/-- Unit-circle Vandermonde Gram estimates and quantitative stability. -/
theorem uv_inner :
  let unitVandermonde {k : ℕ} (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
     fun a i => (z i)^a.val / (Real.sqrt k : ℝ)
  ∀ {k : ℕ} (z : Fin k → ℂ) (i j : Fin k), (∑ l, star (unitVandermonde z l j) * unitVandermonde z l i) =
        (∑ l : Fin k, (star (z j) * z i) ^ l.val) / (k : ℂ) := by
  intro unitVandermonde k z i j
  have h : (Real.sqrt (k : ℝ) : ℂ)*(Real.sqrt (k : ℝ) : ℂ)= k := by
    exact_mod_cast (Real.mul_self_sqrt (Nat.cast_nonneg k))
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  simp only [unitVandermonde, star_div₀, star_pow, Complex.star_def, Complex.conj_ofReal]
  rw [div_mul_div_comm, h, mul_pow]

theorem uv_unit :
  let unitVandermonde {k : ℕ} (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
     fun a i => (z i)^a.val / (Real.sqrt k : ℝ)
  ∀ {k : ℕ} (hk : 0 < k) (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖ = 1) (i : Fin k), (∑ l, star (unitVandermonde z l i) * unitVandermonde z l i) = 1 := by
  intro unitVandermonde k hk z hz i
  have uv_inner : ∀ {k : ℕ} (z : Fin k → ℂ) (i j : Fin k), (∑ l, star (unitVandermonde z l j) * unitVandermonde z l i) =
          (∑ l : Fin k, (star (z j) * z i) ^ l.val) / (k : ℂ) := @MO468040Certificate.uv_inner
  rw [uv_inner, show star (z i) * z i = 1 by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hz]; norm_num]
  simp [Nat.ne_of_gt hk]

theorem uv_gap :
  let unitVandermonde {k : ℕ} (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
     fun a i => (z i)^a.val / (Real.sqrt k : ℝ)
  ∀ {k : ℕ} (hk : 0 < k) (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖ = 1) (i j : Fin k) (hij : i ≠ j), ‖(unitVandermonde z).det‖^2 ≤ Real.exp (-Complex.normSq
          ((∑ l : Fin k, (star (z j) * z i) ^ l.val) / (k : ℂ))) := by
  intro unitVandermonde k hk z hz i j hij
  have uv_inner : ∀ {k : ℕ} (z : Fin k → ℂ) (i j : Fin k), (∑ l, star (unitVandermonde z l j) * unitVandermonde z l i) =
          (∑ l : Fin k, (star (z j) * z i) ^ l.val) / (k : ℂ) := @MO468040Certificate.uv_inner
  have uv_unit : ∀ {k : ℕ} (hk : 0 < k) (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖ = 1) (i : Fin k), (∑ l, star (unitVandermonde z l i) * unitVandermonde z l i) = 1 := @MO468040Certificate.uv_unit
  simpa only [uv_inner] using one_pair_defect (unitVandermonde z) (uv_unit hk z hz) i j hij

end MO468040Certificate

namespace MO468040Certificate
open Classical

open Matrix Complex

theorem uv_det :
  let unitVandermonde {k : ℕ} (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
     fun a i => (z i)^a.val / (Real.sqrt k : ℝ)
  ∀ {k : ℕ} (z : Fin k → ℂ), ‖(unitVandermonde z).det‖ = (Real.sqrt k)⁻¹ ^ k *
         ∏ i, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ := by
  intro unitVandermonde k z
  have h : unitVandermonde z = ((Real.sqrt k : ℂ)⁻¹) • (Matrix.vandermonde z).transpose := by
    ext i j
    simp [unitVandermonde, Matrix.vandermonde, div_eq_mul_inv, mul_comm]
  rw [h, Matrix.det_smul, Matrix.det_transpose, Matrix.det_vandermonde]
  simp [norm_prod, norm_mul, norm_pow, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]

end MO468040Certificate

namespace MO468040Certificate
open Classical

open Matrix Complex

theorem geom_small_of_det :
  let unitVandermonde {k : ℕ} (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
     fun a i => (z i)^a.val / (Real.sqrt k : ℝ)
  ∀ {k : ℕ} (hk : 0<k) (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖ = 1) (d : ℝ) (hd : 0 ≤ d) (h : Real.exp (-(d/k)^2) < ‖(unitVandermonde z).det‖^2), ∀ i j : Fin k, i ≠ j → ‖∑ l : Fin k, (star (z j)*z i)^l.val‖ < d := by
  intro unitVandermonde k hk z hz d hd h
  have uv_gap : ∀ {k : ℕ} (hk : 0 < k) (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖ = 1) (i j : Fin k) (hij : i ≠ j), ‖(unitVandermonde z).det‖^2 ≤ Real.exp (-Complex.normSq
            ((∑ l : Fin k, (star (z j) * z i) ^ l.val) / (k : ℂ))) := @MO468040Certificate.uv_gap
  intro i j hij
  by_contra! hn
  have hgap := uv_gap hk z hz i j hij
  rw [← Complex.sq_norm, norm_div] at hgap
  simp only [Complex.norm_natCast] at hgap
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hn' : d/k ≤ ‖∑ l : Fin k, (star (z j)*z i)^l.val‖/k := by gcongr
  have hs : (d/k)^2 ≤ (‖∑ l : Fin k, (star (z j)*z i)^l.val‖/k)^2 :=
    pow_le_pow_left₀ (div_nonneg hd hk'.le) hn' _
  exact (not_lt_of_ge (hgap.trans (Real.exp_le_exp.mpr (neg_le_neg hs)))) h

end MO468040Certificate

namespace MO468040Certificate
open Classical

open Matrix Complex

theorem regular_uv :
  let unitVandermonde {k : ℕ} (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
     fun a i => (z i)^a.val / (Real.sqrt k : ℝ)
  ∀ {k : ℕ} (hk : 0<k) (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖=1) (hinj : Function.Injective z) (hp : ∀ i j, (star (z i)*z j)^k=1), ‖(unitVandermonde z).det‖ = 1 := by
  intro unitVandermonde k hk z hz hinj hp
  have uv_inner : ∀ {k : ℕ} (z : Fin k → ℂ) (i j : Fin k), (∑ l, star (unitVandermonde z l j) * unitVandermonde z l i) =
          (∑ l : Fin k, (star (z j) * z i) ^ l.val) / (k : ℂ) := @MO468040Certificate.uv_inner
  have uv_unit : ∀ {k : ℕ} (hk : 0 < k) (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖ = 1) (i : Fin k), (∑ l, star (unitVandermonde z l i) * unitVandermonde z l i) = 1 := @MO468040Certificate.uv_unit
  classical
  let A := unitVandermonde z
  have hun : A.conjTranspose*A=1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    by_cases h : i=j
    · subst j; simp only [Matrix.one_apply_eq]; exact uv_unit hk _ hz i
    · rw [Matrix.one_apply_ne h]
      change ∑ l, star (unitVandermonde z l i)*unitVandermonde z l j = 0
      rw [uv_inner,Fin.sum_univ_eq_sum_range]
      have hn : star (z i)*z j ≠ 1 := by
        intro he
        have h0 : star (z i) ≠ 0 := by intro hf; have := congrArg (fun v : ℂ => ‖v‖) hf; simpa [hz] using this
        have hself : star (z i)*z i =1 := by
          rw [Complex.star_def, ←Complex.normSq_eq_conj_mul_self, ←Complex.sq_norm,hz];norm_num
        exact h (hinj (mul_left_cancel₀ h0 (hself.trans he.symm)))
      have hh := geom_sum_mul (star (z i)*z j) k
      rw [hp, sub_self,mul_eq_zero] at hh
      rw [hh.resolve_right (sub_ne_zero.mpr hn),zero_div]
  have hh := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ => ‖M.det‖) hun
  simp only [Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_one,norm_one,norm_mul,norm_star] at hh
  change ‖A.det‖=1
  nlinarith [norm_nonneg A.det]

end MO468040Certificate

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Complex Polynomial

theorem root_product {k : ℕ} {w : ℂ} (hk : 0 < k) (hw : IsPrimitiveRoot w k) (z : ℂ) :
    ‖z^k-1‖ = ∏ u ∈ Polynomial.nthRootsFinset k (1 : ℂ), ‖z-u‖ := by
  have hh := congrArg (Polynomial.eval z) (Polynomial.X_pow_sub_one_eq_prod hk hw)
  have h : z ^ k - 1 = ∏ u ∈ Polynomial.nthRootsFinset k (1 : ℂ), (z - u) := by
    simpa [Polynomial.eval_prod] using hh
  rw [h,norm_prod]

theorem near_nth_root {k : ℕ} {w : ℂ} (hk : 0 < k) (hw : IsPrimitiveRoot w k)
    (z : ℂ) (r : ℝ) (hr : 0 ≤ r) (h : ‖z^k-1‖ < r^k) :
    ∃ u ∈ Polynomial.nthRootsFinset k (1 : ℂ), ‖z-u‖ < r := by
  classical
  by_contra! hne
  rw [root_product hk hw] at h
  have hh := Finset.prod_le_prod (s := Polynomial.nthRootsFinset k (1 : ℂ))
      (f := fun _ => r) (g := fun u => ‖z-u‖) (fun _ _ => hr) hne
  exact h.not_ge (by simpa [hw.card_nthRootsFinset] using hh)

theorem geom_norm_ub (z : ℂ) (hz : ‖z‖ = 1) (k : ℕ) :
    ‖∑ i : Fin k, z ^ i.val‖ ≤ k := by
  simpa [norm_pow, hz] using (norm_sum_le (Finset.univ : Finset (Fin k)) (fun i => z^i.val))

theorem near_one_pow (z : ℂ) (hz : ‖z‖ = 1) (l : ℕ) :
    ‖z ^ l - 1‖ ≤ (l : ℝ)*‖z-1‖ := by
  rw [← geom_sum_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa [Fin.sum_univ_eq_sum_range] using geom_norm_ub z hz l

theorem near_root_of_small_geom {k : ℕ} {w : ℂ} (hk : 0 < k) (hw : IsPrimitiveRoot w k)
    (z : ℂ) (hz : ‖z‖ = 1) (r : ℝ) (hr : 0 ≤ r)
    (h : 2 * ‖∑ i : Fin k, z ^ i.val‖ < r^k) :
    ∃ u ∈ Polynomial.nthRootsFinset k (1 : ℂ), ‖z-u‖ < r := by
  apply near_nth_root hk hw z r hr
  calc ‖z ^ k - 1‖ = ‖∑ i : Fin k, z ^ i.val‖ * ‖z - 1‖ := by
         rw [← norm_mul, Fin.sum_univ_eq_sum_range, geom_sum_mul]
       _ ≤ ‖∑ i : Fin k, z ^ i.val‖ * 2 := by
         gcongr
         have hn := norm_sub_le z (1 : ℂ)
         norm_num [hz] at hn ⊢; exact hn
       _ < _ := by rwa [mul_comm]

end MO468040Certificate

namespace MO468040Certificate
open Classical

open Complex Polynomial

theorem geom_lower (z : ℂ) (hz : ‖z‖ = 1) (k : ℕ) :
    (k : ℝ) ≤ ‖∑ i : Fin k, z ^ i.val‖ + (k : ℝ)^2 * ‖z-1‖ := by
  calc (k : ℝ) = ‖∑ _ : Fin k, (1:ℂ)‖ := by simp
       _ ≤ ‖∑ i : Fin k, z^i.val‖ + ‖∑ i : Fin k, (1-z^i.val)‖ := by
          have he : (∑ _ : Fin k, (1:ℂ)) = (∑ i : Fin k, z^i.val) + (∑ i : Fin k, (1-z^i.val)) := by
            rw [Finset.sum_sub_distrib]; abel
          rw [he]; exact norm_add_le _ _
       _ ≤ _ := by
          gcongr
          calc _ ≤ ∑ i : Fin k, ‖1-z^i.val‖ := norm_sum_le _ _
               _ ≤ ∑ _ : Fin k, ((k : ℝ)*‖z-1‖) := by
                 apply Finset.sum_le_sum
                 intro i _
                 rw [norm_sub_rev]
                 exact (near_one_pow z hz _).trans
                   (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) (norm_nonneg _))
               _ = _ := by simp; ring

theorem circle_ratio (z y : ℂ) (hy : ‖y‖ = 1) :
    ‖star y*z - 1‖ = ‖z-y‖ := by
  have hyy : star y*y = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hy]; norm_num
  calc _ = ‖star y*(z-y)‖ := by rw [mul_sub,hyy]
       _ = _ := by simp [norm_mul,hy]

theorem circle_rotate (a x y : ℂ) (ha : ‖a‖ = 1) :
    ‖a*x-a*y‖ = ‖x-y‖ := by rw [← mul_sub,norm_mul,ha,one_mul]

theorem circle_distance (a x u : ℂ) (ha : ‖a‖ = 1) :
    ‖x-a*u‖ = ‖star a*x-u‖ := by
  have haa : a*star a = 1 := by
    rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, ha]
    norm_num
  calc _ = ‖a*(star a*x)-a*u‖ := by rw [←mul_assoc,haa,one_mul]
       _ = _ := circle_rotate _ _ _ ha

theorem rounded_frame {k : ℕ} (hk : 0 < k) (w : ℂ) (hw : IsPrimitiveRoot w k)
    (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖=1) (o : Fin k) (r d : ℝ)
    (hr : 0 < r) (he : 2*d ≤ r^k) (hsep : d + (k : ℝ)^2 * (2*r) ≤ k)
    (hgood : ∀ i j : Fin k, i ≠ j → ‖∑ l : Fin k, (star (z j)*z i)^l.val‖ < d) :
    ∃ u : Fin k → ℂ, Function.Injective u ∧
      (∀ i, u i ∈ Polynomial.nthRootsFinset k (1:ℂ)) ∧ (∀ i, ‖z i-z o*u i‖ < r) := by
  classical
  have hn : ∀ i j, ‖star (z j)*z i‖ = 1 := fun i j => by simp [norm_mul,hz]
  have hround (i : Fin k) : ∃ v ∈ Polynomial.nthRootsFinset k (1:ℂ), ‖z i-z o*v‖ < r := by
    by_cases hio : i = o
    · refine ⟨1, ?_, ?_⟩
      · exact Polynomial.one_mem_nthRootsFinset hk
      · simpa [hio] using hr
    · obtain ⟨v,hv,hdv⟩ := near_root_of_small_geom hk hw _ (hn i o) r hr.le
            (by linarith [hgood i o hio])
      exact ⟨v,hv,by rwa [circle_distance _ _ _ (hz o)]⟩
  choose u hu hzu using hround
  refine ⟨u, ?_, hu, hzu⟩
  intro i j heq
  by_contra hij
  have hd : ‖z i-z j‖ < 2*r := by
    calc _ ≤ ‖z i-z o*u i‖ + ‖z o*u i-z j‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
         _ < _ := by have hi := hzu i; rw [heq] at hi; rw [norm_sub_rev (z o*u i),heq]; linarith [hzu j]
  have hg := geom_lower _ (hn i j) k
  rw [circle_ratio _ _ (hz j)] at hg
  have : (k:ℝ)^2 * ‖z i-z j‖ ≤ (k:ℝ)^2*(2*r) := mul_le_mul_of_nonneg_left hd.le (sq_nonneg _)
  linarith [hgood i j hij]

end MO468040Certificate

namespace MO468040Certificate
open Classical

open Complex Polynomial

theorem root_frame_total {k : ℕ} (hk : 1 < k) (w : ℂ) (hw : IsPrimitiveRoot w k)
    (u : Fin k → ℂ) (hinj : Function.Injective u)
    (hmem : ∀ i, u i ∈ Polynomial.nthRootsFinset k (1:ℂ)) : ∑ i, u i = 0 := by
  classical
  let S := Polynomial.nthRootsFinset k (1:ℂ)
  have img (v : Fin k → ℂ) (hi : Function.Injective v) (hm : ∀ i, v i ∈ S) :
      Finset.univ.image v = S := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr fun a _ => hm a
    · simp [S, Finset.card_image_of_injective _ hi,hw.card_nthRootsFinset]
  have wmem (i : Fin k) : w ^ i.val ∈ S := by
    apply (Polynomial.mem_nthRootsFinset (by omega : 0<k) 1).2
    rw [←pow_mul,Nat.mul_comm,pow_mul,hw.pow_eq_one,one_pow]
  have wi : Function.Injective (fun i : Fin k => w ^ i.val) :=
    fun i j h => Fin.ext (hw.pow_inj i.isLt j.isLt h)
  have sumS (v : Fin k → ℂ) (hi : Function.Injective v) (hm : ∀ i, v i ∈ S) :
      ∑ e ∈ S, e = ∑ i, v i := by rw [←img v hi hm,Finset.sum_image]; exact fun _ _ _ _ h => hi h
  rw [← sumS u hinj hmem, sumS (fun i : Fin k => w ^ i.val) wi wmem,
      Fin.sum_univ_eq_sum_range, hw.geom_sum_eq_zero hk]

theorem rounded_total {k : ℕ} (hk : 1 < k) (w : ℂ) (hw : IsPrimitiveRoot w k)
    (z u : Fin k → ℂ) (a : ℂ) (r : ℝ) (hu : Function.Injective u)
    (hm : ∀ i, u i ∈ Polynomial.nthRootsFinset k 1) (hz : ∀ i, ‖z i - a*u i‖ < r) :
    ‖∑ i, z i‖ ≤ k*r := by
  classical
  have hs : ∑ i, (z i - a*u i) = ∑ i, z i := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,root_frame_total hk w hw u hu hm]; simp
  rw [←hs]
  calc _ ≤ ∑ i, ‖z i-a*u i‖ := norm_sum_le _ _
       _ ≤ ∑ _ : Fin k, r := Finset.sum_le_sum fun i _ => (hz i).le
       _ = _ := by simp

end MO468040Certificate

open scoped BigOperators

namespace MO468040Certificate
open Classical

/-- Anchor selection by averaging over transversal replacements. -/
theorem sum_replace :
  let MOTuple (I A : Type) := I → A
  let exchange {I A : Type} [DecidableEq I] (i : I) : (MOTuple I A × A) ≃ (MOTuple I A × A) :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := by rintro ⟨t,a⟩; simp [Function.update_idem]
      right_inv := by rintro ⟨t,a⟩; simp [Function.update_idem] }
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (i : I) (f : MOTuple I A → ℝ), ∑ t, ∑ a : A, f (Function.update t i a) = (Fintype.card A : ℝ) * ∑ t, f t := by
  intro MOTuple exchange I A inst_1 inst_2 inst_3 i f
  classical
  have h := (exchange (A := A) i).sum_comp (fun p : MOTuple I A × A => f p.1)
  simp only [Fintype.sum_prod_type, exchange, Equiv.coe_fn_mk] at h
  simpa [Finset.mul_sum] using h

theorem small_anchor :
  let MOTuple (I A : Type) := I → A
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] (f : MOTuple I A → ℝ) (c : ℝ) (h : ((Fintype.card I : ℝ) + 1) * Fintype.card A * (∑ t, f t) ≤
      Fintype.card (MOTuple I A) * c), ∃ t, (Fintype.card A : ℝ) * f t +
            ∑ i, ∑ a : A, f (Function.update t i a) ≤ c := by
  intro MOTuple I A inst_1 inst_2 inst_3 inst_4 f c h
  have sum_replace : ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (i : I) (f : MOTuple I A → ℝ), ∑ t, ∑ a : A, f (Function.update t i a) = (Fintype.card A : ℝ) * ∑ t, f t := @MO468040Certificate.sum_replace
  classical
  by_contra! hh
  have bad := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => hh t)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib] at bad
  rw [Finset.sum_comm (s := (Finset.univ : Finset (MOTuple I A))) (t := (Finset.univ : Finset I))] at bad
  have rep (i : I) := @sum_replace I A inst_1 inst_2 inst_3 i f
  have heq : (∑ i : I, ∑ t : MOTuple I A, ∑ a : A, f (Function.update t i a)) = ∑ _i : I,(Fintype.card A : ℝ)* ∑ t, f t := Finset.sum_congr rfl (fun i _ => rep i)
  rw [heq] at bad
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at bad
  linarith only [bad,h]

end MO468040Certificate

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Complex

theorem change_one_sum {I A : Type} [Fintype I] [DecidableEq I]
    (z : I → A → ℂ) (t : I → A) (i : I) (a : A) :
    (∑ j, z j ((Function.update t i a) j)) - (∑ j, z j (t j)) =
      z i a-z i (t i) := by
  classical
  rw [←Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Function.update_of_ne hji]
  · simp

theorem close_one_from_sums {I A : Type} [Fintype I] [DecidableEq I]
    (z : I → A → ℂ) (t : I → A) (i : I) (a : A) (r : ℝ)
    (ha : ‖∑ j, z j ((Function.update t i a) j)‖≤r)
    (ht : ‖∑ j,z j (t j)‖≤r) : ‖z i a-z i (t i)‖≤2*r := by
  rw [←change_one_sum]
  have h := norm_sub_le (∑ j, z j ((Function.update t i a) j)) (∑ j,z j (t j))
  linarith

theorem change_good_coarse {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (z : I → A → ℂ) (t : I → A) (i : I) (a : A) (r e : ℝ) (w : I → ℂ)
    (ha : ‖∑ j, z j ((Function.update t i a) j)‖≤r)
    (ht : ‖∑ j,z j (t j)‖≤r) (hw : ‖z i (t i)-w i‖<e) :
    ‖z i a-w i‖ < 2*r+e := by
  have hd := close_one_from_sums z t i a r ha ht
  have hh := norm_sub_le_norm_sub_add_norm_sub (z i a) (z i (t i)) (w i)
  linarith

end MO468040Certificate

namespace MO468040Certificate
open Classical

open Complex Polynomial

theorem tuple_frame :
  let unitVandermonde {k : ℕ} (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
     fun a i => (z i)^a.val / (Real.sqrt k : ℝ)
  let goodTuple {k : ℕ} (d : ℝ) (z : Fin k → ℂ) : Prop :=
      Real.exp (-(d/k)^2) < ‖(unitVandermonde z).det‖^2
  ∀ {k : ℕ} (hk : 1<k) (w : ℂ) (hw : IsPrimitiveRoot w k) (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖=1) (o : Fin k) (d r : ℝ) (hd : 0≤d) (hr : 0<r) (he : 2*d≤r^k) (hsep : d+(k:ℝ)^2*(2*r)≤k) (hg : goodTuple d z), ∃ u : Fin k → ℂ, Function.Injective u ∧
        (∀ i, u i ∈ Polynomial.nthRootsFinset k (1:ℂ)) ∧ (∀ i, ‖z i-z o*u i‖<r) ∧
        ‖∑ i,z i‖≤k*r := by
  intro unitVandermonde goodTuple k hk w hw z hz o d r hd hr he hsep hg
  have geom_small_of_det : ∀ {k : ℕ} (hk : 0<k) (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖ = 1) (d : ℝ) (hd : 0 ≤ d) (h : Real.exp (-(d/k)^2) < ‖(unitVandermonde z).det‖^2), ∀ i j : Fin k, i ≠ j → ‖∑ l : Fin k, (star (z j)*z i)^l.val‖ < d := @MO468040Certificate.geom_small_of_det
  have hk0 : 0<k := by omega
  obtain ⟨u,hi,hm,ha⟩ := rounded_frame hk0 w hw z hz o r d hr he hsep
      (geom_small_of_det hk0 z hz d hd hg)
  exact ⟨u,hi,hm,ha,rounded_total hk w hw z u (z o) r hi hm ha⟩

theorem anchor_clusters :
  let unitVandermonde {k : ℕ} (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
     fun a i => (z i)^a.val / (Real.sqrt k : ℝ)
  let MOTuple (I A : Type) := I → A
  let goodTuple {k : ℕ} (d : ℝ) (z : Fin k → ℂ) : Prop :=
      Real.exp (-(d/k)^2) < ‖(unitVandermonde z).det‖^2
  ∀ {k n : ℕ} (hk : 1<k) (hn : 0<n) (w : ℂ) (hw : IsPrimitiveRoot w k) (z : Fin k → Fin n → ℂ) (hz : ∀ i a, ‖z i a‖=1) (o : Fin k) (d r U : ℝ) (hd : 0≤d) (hr : 0<r) (he : 2*d≤r^k) (hsep : d+(k:ℝ)^2*(2*r)≤k) (hU : U<n) (f : (Fin k → Fin n) → ℝ) (hf : ∀ t, f t = (if goodTuple d (fun i => z i (t i)) then 0 else 1)) (hm : ((k:ℝ)+1)*n*(∑ t,f t)≤(n^k:ℕ)*U), ∃ t : Fin k → Fin n, ∃ u : Fin k → ℂ, Function.Injective u ∧
        (∀ i, u i ∈ Polynomial.nthRootsFinset k (1:ℂ)) ∧
        ∀ i, ∑ a : Fin n, (if  (2*(k:ℝ)+1)*r ≤ ‖z i a-z o (t o)*u i‖ then (1:ℝ) else 0) ≤ U := by
  intro unitVandermonde MOTuple goodTuple k n hk hn w hw z hz o d r U hd hr he hsep hU f hf hm
  have small_anchor : ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] (f : MOTuple I A → ℝ) (c : ℝ) (h : ((Fintype.card I : ℝ) + 1) * Fintype.card A * (∑ t, f t) ≤
          Fintype.card (MOTuple I A) * c), ∃ t, (Fintype.card A : ℝ) * f t +
              ∑ i, ∑ a : A, f (Function.update t i a) ≤ c := @MO468040Certificate.small_anchor
  have tuple_frame : ∀ {k : ℕ} (hk : 1<k) (w : ℂ) (hw : IsPrimitiveRoot w k) (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖=1) (o : Fin k) (d r : ℝ) (hd : 0≤d) (hr : 0<r) (he : 2*d≤r^k) (hsep : d+(k:ℝ)^2*(2*r)≤k) (hg : goodTuple d z), ∃ u : Fin k → ℂ, Function.Injective u ∧
          (∀ i, u i ∈ Polynomial.nthRootsFinset k (1:ℂ)) ∧ (∀ i, ‖z i-z o*u i‖<r) ∧
          ‖∑ i,z i‖≤k*r := @MO468040Certificate.tuple_frame
  classical
  haveI : NeZero n := ⟨hn.ne'⟩
  have fnon (t) : 0 ≤ f t := by rw [hf]; split_ifs <;> norm_num
  have hm' : ((Fintype.card (Fin k):ℝ)+1)*Fintype.card (Fin n)*(∑ t,f t) ≤
      Fintype.card (MOTuple (Fin k) (Fin n))*U := by simpa [MOTuple,Fintype.card_fun] using hm
  obtain ⟨t,ht⟩ := small_anchor f U hm'
  simp only [Fintype.card_fin] at ht
  have hrow (i : Fin k) : 0 ≤ ∑ a : Fin n, f (Function.update t i a) :=
    Finset.sum_nonneg (fun a _ => fnon _)
  have htot := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hrow i)
  have hg : goodTuple d (fun i => z i (t i)) := by
    by_contra hb
    rw [hf,if_neg hb,mul_one] at ht
    linarith
  obtain ⟨u,hu,huR,huDist,htsum⟩ := tuple_frame hk w hw _ (fun i=>hz _ _) o d r hd hr he hsep hg
  refine ⟨t,u,hu,huR,?_⟩
  intro i
  have hs : (∑ a : Fin n, f (Function.update t i a)) ≤ U := by
    have h := Finset.single_le_sum (fun j _=>hrow j) (Finset.mem_univ i)
    rw [hf,if_pos hg,mul_zero,zero_add] at ht
    exact h.trans ht
  apply le_trans _ hs
  apply Finset.sum_le_sum
  intro a _
  split_ifs with hfar
  · rw [hf,if_neg]
    intro hag
    obtain ⟨_,_,_,_,hasum⟩ := tuple_frame hk w hw _ (fun j=>hz _ _) o d r hd hr he hsep hag
    have hnear := change_good_coarse z t i a (k*r) r (fun j => z o (t o)*u j) hasum htsum (huDist i)
    linarith
  · exact fnon _

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

/-- Weighted counting over a finite configuration space. -/
theorem mass_nonneg :
  let mass {X : Type} [Fintype X] (w : X → ℝ) (s : Set X) : ℝ := by
    classical exact ∑ x : X, if x ∈ s then w x else 0
  ∀ {X : Type} [Fintype X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (s : Set X), 0 ≤ mass w s := by
  intro mass X inst_1 w hw s
  classical
  unfold mass
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hw]

theorem mass_mono :
  let mass {X : Type} [Fintype X] (w : X → ℝ) (s : Set X) : ℝ := by
    classical exact ∑ x : X, if x ∈ s then w x else 0
  ∀ {X : Type} [Fintype X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {s t : Set X} (h : s ⊆ t), mass w s ≤ mass w t := by
  intro mass X inst_1 w hw s t h
  classical
  unfold mass
  exact Finset.sum_le_sum fun x _ => by
    by_cases hs : x ∈ s
    · simp [hs, h hs]
    · by_cases ht : x ∈ t <;> simp [hs, ht, hw]

theorem mass_union :
  let mass {X : Type} [Fintype X] (w : X → ℝ) (s : Set X) : ℝ := by
    classical exact ∑ x : X, if x ∈ s then w x else 0
  ∀ {X : Type} [Fintype X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (s t : Set X), mass w (s ∪ t) ≤ mass w s + mass w t := by
  intro mass X inst_1 w hw s t
  classical
  unfold mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => by
    by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp [hs, ht, hw]

theorem mass_iUnion :
  let mass {X : Type} [Fintype X] (w : X → ℝ) (s : Set X) : ℝ := by
    classical exact ∑ x : X, if x ∈ s then w x else 0
  ∀ {X I : Type} [Fintype X] [Fintype I] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (s : I → Set X), mass w (⋃ i, s i) ≤ ∑ i, mass w (s i) := by
  intro mass X I inst_1 inst_2 w hw s
  classical
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : x ∈ ⋃ i, s i
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
    simp only [h, if_true]
    calc w x = (if x ∈ s j then w x else 0) := by simp [hj]
    _ ≤ ∑ i : I, (if x ∈ s i then w x else 0) := Finset.single_le_sum
          (f := fun i : I => if x ∈ s i then w x else 0)
          (fun i _ => by split_ifs <;> simp [hw]) (Finset.mem_univ j)
  · simp only [h, if_false]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hw]

theorem signed_positive :
  let mass {X : Type} [Fintype X] (w : X → ℝ) (s : Set X) : ℝ := by
    classical exact ∑ x : X, if x ∈ s then w x else 0
  ∀ {X I : Type} [Fintype X] [Fintype I] (q w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (habs : ∀ x, -w x ≤ q x) (s : Set X) (near : I → Set X) (hs : ∀ x, x ∉ s ∪ ⋃ i, near i → q x = w x) (h : 2 * (mass w s + ∑ i, mass w (near i)) < ∑ x, w x), 0 < ∑ x, q x := by
  intro mass X I inst_1 inst_2 q w hw habs s near hs h
  have mass_union : ∀ {X : Type} [Fintype X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (s t : Set X), mass w (s ∪ t) ≤ mass w s + mass w t := @MO468040Certificate.mass_union
  have mass_iUnion : ∀ {X I : Type} [Fintype X] [Fintype I] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (s : I → Set X), mass w (⋃ i, s i) ≤ ∑ i, mass w (s i) := @MO468040Certificate.mass_iUnion
  classical
  let bad := s ∪ ⋃ i, near i
  have hb : mass w bad ≤ mass w s + ∑ i, mass w (near i) :=
    (mass_union hw _ _).trans (add_le_add_right (mass_iUnion hw near) _)
  have hp : ∑ x, w x - 2 * mass w bad ≤ ∑ x, q x := by
    unfold mass
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : x ∈ bad
    · simp [hx]; linarith [habs x]
    · simp [hx, hs x hx]
  linarith

theorem exists_prod_le_factor {X : Type} [Fintype X] [Nonempty X]
    (f : X → ℝ) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ x, 0 ≤ f x)
    (hprod : c ^ Fintype.card X ≤ ∏ x, f x) : ∃ x, c ≤ f x := by
  classical
  by_contra! h
  by_cases h0 : c = 0
  · obtain ⟨x⟩ := ‹Nonempty X›
    linarith [h x, hf x]
  have hpos : 0 < ∏ x, f x := lt_of_lt_of_le (pow_pos (lt_of_le_of_ne hc (Ne.symm h0)) _) hprod
  have hz : ∀ x, f x ≠ 0 := fun x hx => by
    have hh : ∏ i, f i = 0 := Finset.prod_eq_zero (Finset.mem_univ x) hx
    linarith
  have hp : ∏ x, f x < ∏ _ : X, c := by
    apply Finset.prod_lt_prod_of_nonempty
    · intro i hi; exact lt_of_le_of_ne (hf i) (Ne.symm (hz i))
    · intro i hi; exact h i
    · exact Finset.univ_nonempty
  simpa using (not_lt_of_ge hprod (by simpa using hp))

end MO468040Certificate

namespace MO468040Certificate
open Classical

open Finset

theorem retain_one {I H : Type} [Fintype I] [Nonempty I] [Fintype H]
    (f : I → H → ℝ) (L Q : ℕ) (hc : L ≤ Q*Fintype.card I)
    (hf : ∀ i h, 0≤f i h) (hh : ∀ h, 1 ≤ (∏ i, f i h)*2^L) :
    ∃ i : I, (2:ℝ)⁻¹^(Fintype.card H * Q) ≤ ∏ h, f i h := by
  classical
  apply exists_prod_le_factor _ _ (by positivity) (fun i => prod_nonneg fun h _ => hf i h)
  have hbig : (1:ℝ) ≤ ∏ h, ((∏ i, f i h)*2^L) := by
    simpa only [prod_const_one] using prod_le_prod (s := (univ : Finset H))
      (f := fun _ => (1:ℝ)) (fun _ _ => by norm_num) (fun h _ => hh h)
  rw [prod_mul_distrib,prod_const,card_univ,←pow_mul,prod_comm] at hbig
  have hpow : (2:ℝ)^(L*Fintype.card H) ≤ 2^(Fintype.card H*Q*Fintype.card I) := by
    apply pow_le_pow_right₀ (by norm_num)
    calc L*Fintype.card H ≤ (Q*Fintype.card I)*Fintype.card H := Nat.mul_le_mul_right _ hc
         _ = _ := by ring
  rw [←pow_mul,inv_pow,inv_le_iff_one_le_mul₀ (by positivity)]
  calc (1:ℝ) ≤ (∏ i, ∏ h, f i h) * 2^(L*Fintype.card H) := hbig
       _ ≤ _ := mul_le_mul_of_nonneg_left hpow (prod_nonneg fun i _ => prod_nonneg fun h _ => hf i h)

theorem fiber_bad :
  let mass {X : Type} [Fintype X] (w : X → ℝ) (s : Set X) : ℝ := by
    classical exact ∑ x : X, if x ∈ s then w x else 0
  ∀ {I : Type} [Fintype I] (w : I → ℝ) (bad : Set I) (c : ℝ) (hc : 0 ≤ c) (hw : ∀ i, 0 ≤ w i) (good : I) (h : ∀ i ∈ bad, w i ≤ c*w good), mass w bad ≤ (Fintype.card I : ℝ)*c*(∑ i,w i) := by
  intro mass I inst_1 w bad c hc hw good h
  classical
  unfold mass
  have hg : w good ≤ ∑ i,w i := Finset.single_le_sum (fun i _ => hw i) (mem_univ good)
  calc _ ≤ ∑ _ : I, c * (∑ i,w i) := by
            apply sum_le_sum
            intro i _
            split_ifs with hi
            · exact (h _ hi).trans (mul_le_mul_of_nonneg_left hg hc)
            · exact mul_nonneg hc (sum_nonneg fun i _ => hw i)
       _ = _ := by simp [mul_assoc]

end MO468040Certificate

namespace MO468040Certificate
open Classical

open Finset

theorem remove_roots {X H : Type} [DecidableEq X] [Fintype H] (J : Finset X)
    (v : H → X) (m : ℕ) (hm : m+Fintype.card H≤J.card) :
    ∃ I ⊆ J, m ≤ I.card ∧ ∀ i ∈ I, ∀ h, i ≠ v h := by
  classical
  let U := Finset.univ.image v
  refine ⟨J \ U,Finset.sdiff_subset,?_,?_⟩
  · have hh : U.card ≤ Fintype.card H := by simpa [U] using Finset.card_image_le (s:=Finset.univ) (f:=v)
    have hj : J.card ≤ (J \ U).card + U.card := Finset.card_le_card_sdiff_add_card
    omega
  · intro i hi h he
    exact (Finset.mem_sdiff.mp hi).2 (he ▸ Finset.mem_image_of_mem v (Finset.mem_univ h))

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Complex

theorem conj_chord_mul (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    star (x-y)*(x*y) = -(x-y) := by
  have cu (x : ℂ) (hx : ‖x‖=1) : star x*x=1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hx]
    norm_num
  rw [star_sub]
  calc _ = (star x*x)*y - (star y*y)*x := by ring
       _ = _ := by rw [cu _ hx,cu _ hy];ring

/-- Signs of paired K₂,₂ blocks inside separated tubes. -/
theorem block_formula :
  let block (x x' y y' : ℂ) : ℂ :=
      (x-y)*(x-y')*(x'-y)*(x'-y')/(x*x'*y*y')
  ∀ (x x' y y' : ℂ) (hx : ‖x‖=1) (hx' : ‖x'‖=1) (hy : ‖y‖=1) (hy' : ‖y'‖=1), block x x' y y' = (x-y)*(x'-y')*star ((x-y')*(x'-y)) := by
  intro block x x' y y' hx hx' hy hy'
  have h0 (z : ℂ) (h : ‖z‖=1) : z ≠ 0 := fun he => by simpa [he] using h
  unfold block
  apply (div_eq_iff (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (h0 _ hx) (h0 _ hx')) (h0 _ hy)) (h0 _ hy'))).2
  rw [star_mul]
  calc _ = (x-y)*(x'-y')*((-(x-y'))*(-(x'-y))) := by ring
       _ = (x-y)*(x'-y')*((star (x-y')*(x*y'))*(star (x'-y)*(x'*y))) := by
         rw [conj_chord_mul _ _ hx hy',conj_chord_mul _ _ hx' hy]
       _ = _ := by ring

theorem block_positive :
  let block (x x' y y' : ℂ) : ℂ :=
      (x-y)*(x-y')*(x'-y)*(x'-y')/(x*x'*y*y')
  ∀ (x x' y y' : ℂ) (hx : ‖x‖=1) (hx' : ‖x'‖=1) (hy : ‖y‖=1) (hy' : ‖y'‖=1) (h : ‖x-x'‖*‖y-y'‖ < ‖x-y'‖*‖x'-y‖), 0 < (block x x' y y').re := by
  intro block x x' y y' hx hx' hy hy' h
  have block_formula : ∀ (x x' y y' : ℂ) (hx : ‖x‖=1) (hx' : ‖x'‖=1) (hy : ‖y‖=1) (hy' : ‖y'‖=1), block x x' y y' = (x-y)*(x'-y')*star ((x-y')*(x'-y)) := @MO468040Certificate.block_formula
  let A := (x-y)*(x'-y')
  let B := (x-y')*(x'-y)
  have hab : A-B = (x-x')*(y-y') := by dsimp [A,B]; ring
  have hdist : ‖A-B‖ < ‖B‖ := by simpa [hab,B,norm_mul] using h
  have hb : 0 < ‖B‖ := lt_of_le_of_lt (norm_nonneg _) hdist
  rw [block_formula _ _ _ _ hx hx' hy hy']
  change 0 < (A * star B).re
  have he : A*star B = (A-B)*star B + B*star B := by ring
  have hbr : (B*star B).re = ‖B‖^2 := by
    rw [mul_comm,Complex.star_def,←Complex.normSq_eq_conj_mul_self,←Complex.sq_norm]
    rfl
  have hn := (abs_le.mp (Complex.abs_re_le_norm ((A-B)*star B))).1
  rw [norm_mul, norm_star] at hn
  rw [he,Complex.add_re,hbr]
  nlinarith [mul_lt_mul_of_pos_right hdist hb]

end MO468040Certificate

namespace MO468040Certificate
open Classical

open Complex

theorem block_star :
  let block (x x' y y' : ℂ) : ℂ :=
      (x-y)*(x-y')*(x'-y)*(x'-y')/(x*x'*y*y')
  ∀ (x x' y y' : ℂ) (hx : ‖x‖=1) (hx' : ‖x'‖=1) (hy : ‖y‖=1) (hy' : ‖y'‖=1), star (block x x' y y') = block x x' y y' := by
  intro block x x' y y' hx hx' hy hy'
  have block_formula : ∀ (x x' y y' : ℂ) (hx : ‖x‖=1) (hx' : ‖x'‖=1) (hy : ‖y‖=1) (hy' : ‖y'‖=1), block x x' y y' = (x-y)*(x'-y')*star ((x-y')*(x'-y)) := @MO468040Certificate.block_formula
  have swap : block x x' y y' = block x x' y' y := by unfold block; ring
  conv_rhs => rw [swap]
  rw [block_formula _ _ _ _ hx hx' hy hy',block_formula _ _ _ _ hx hx' hy' hy]
  rw [star_mul,star_star,star_mul]

theorem block_norm :
  let block (x x' y y' : ℂ) : ℂ :=
      (x-y)*(x-y')*(x'-y)*(x'-y')/(x*x'*y*y')
  ∀ (x x' y y' : ℂ) (hx : ‖x‖=1) (hx' : ‖x'‖=1) (hy : ‖y‖=1) (hy' : ‖y'‖=1), ‖block x x' y y'‖ = ‖x-y‖*‖x-y'‖*‖x'-y‖*‖x'-y'‖ := by
  intro block x x' y y' hx hx' hy hy'
  simp [block,hx,hx',hy,hy']

theorem block_eq_weight :
  let block (x x' y y' : ℂ) : ℂ :=
      (x-y)*(x-y')*(x'-y)*(x'-y')/(x*x'*y*y')
  ∀ (x x' y y' : ℂ) (hx : ‖x‖=1) (hx' : ‖x'‖=1) (hy : ‖y‖=1) (hy' : ‖y'‖=1) (h : ‖x-x'‖*‖y-y'‖ < ‖x-y'‖*‖x'-y‖), block x x' y y' = (‖x-y‖*‖x-y'‖*‖x'-y‖*‖x'-y'‖ : ℝ) := by
  intro block x x' y y' hx hx' hy hy' h
  have block_positive : ∀ (x x' y y' : ℂ) (hx : ‖x‖=1) (hx' : ‖x'‖=1) (hy : ‖y‖=1) (hy' : ‖y'‖=1) (h : ‖x-x'‖*‖y-y'‖ < ‖x-y'‖*‖x'-y‖), 0 < (block x x' y y').re := @MO468040Certificate.block_positive
  have block_star : ∀ (x x' y y' : ℂ) (hx : ‖x‖=1) (hx' : ‖x'‖=1) (hy : ‖y‖=1) (hy' : ‖y'‖=1), star (block x x' y y') = block x x' y y' := @MO468040Certificate.block_star
  have block_norm : ∀ (x x' y y' : ℂ) (hx : ‖x‖=1) (hx' : ‖x'‖=1) (hy : ‖y‖=1) (hy' : ‖y'‖=1), ‖block x x' y y'‖ = ‖x-y‖*‖x-y'‖*‖x'-y‖*‖x'-y'‖ := @MO468040Certificate.block_norm
  let B := block x x' y y'
  have hre : ((B.re:ℝ):ℂ)=B := by
    apply Complex.ext <;> simp
    have hh := congrArg Complex.im (block_star _ _ _ _ hx hx' hy hy')
    change (star B).im = B.im at hh
    rw [Complex.star_def,Complex.conj_im] at hh
    linarith
  have hpos := block_positive _ _ _ _ hx hx' hy hy' h
  change 0 < B.re at hpos
  rw [← block_norm _ _ _ _ hx hx' hy hy']
  change B = (‖B‖ : ℂ)
  calc B = (B.re:ℂ) := hre.symm
       _ = (‖B‖:ℂ) := by conv_rhs => rw [← hre,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]

end MO468040Certificate

namespace MO468040Certificate
open Classical

theorem interpart_dist (x y A B : ℂ) (r : ℝ) (hx : ‖x-A‖ < r) (hy : ‖y-B‖ < r)
    (hAB : 4*r ≤ ‖A-B‖) : 2*r < ‖x-y‖ := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub A x B
  have h2 := norm_sub_le_norm_sub_add_norm_sub x y B
  rw [norm_sub_rev A x] at h1
  linarith

theorem samepart_dist (x y A : ℂ) (r : ℝ) (hx : ‖x-A‖ < r) (hy : ‖y-A‖ < r) :
    ‖x-y‖ < 2*r := by
  have h := norm_sub_le_norm_sub_add_norm_sub x A y
  rw [norm_sub_rev A y] at h
  linarith

theorem separated_block :
  let block (x x' y y' : ℂ) : ℂ :=
      (x-y)*(x-y')*(x'-y)*(x'-y')/(x*x'*y*y')
  ∀ (x x' y y' A B : ℂ) (r : ℝ) (hx : ‖x‖=1) (hx' : ‖x'‖=1) (hy : ‖y‖=1) (hy' : ‖y'‖=1) (hA : ‖x-A‖<r) (hA' : ‖x'-A‖<r) (hB : ‖y-B‖<r) (hB' : ‖y'-B‖<r) (hab : 4*r≤‖A-B‖), block x x' y y' = (‖x-y‖*‖x-y'‖*‖x'-y‖*‖x'-y'‖ : ℝ) := by
  intro block x x' y y' A B r hx hx' hy hy' hA hA' hB hB' hab
  have block_eq_weight : ∀ (x x' y y' : ℂ) (hx : ‖x‖=1) (hx' : ‖x'‖=1) (hy : ‖y‖=1) (hy' : ‖y'‖=1) (h : ‖x-x'‖*‖y-y'‖ < ‖x-y'‖*‖x'-y‖), block x x' y y' = (‖x-y‖*‖x-y'‖*‖x'-y‖*‖x'-y'‖ : ℝ) := @MO468040Certificate.block_eq_weight
  apply block_eq_weight _ _ _ _ hx hx' hy hy'
  have ha := samepart_dist _ _ _ _ hA hA'
  have hb := samepart_dist _ _ _ _ hB hB'
  have h1 := interpart_dist _ _ _ _ _ hA hB' hab
  have h2 := interpart_dist _ _ _ _ _ hA' hB hab
  exact mul_lt_mul_of_nonneg_of_pos (ha.trans h1) (hb.trans h2).le (norm_nonneg _) ((norm_nonneg _).trans_lt (hb.trans h2))

theorem factor_blocks :
  let block (x x' y y' : ℂ) : ℂ :=
      (x-y)*(x-y')*(x'-y)*(x'-y')/(x*x'*y*y')
  ∀ (m : ℕ) (x y : Fin 2 → Fin m → ℂ), (∏ a, ∏ b, block (x 0 a) (x 1 a) (y 0 b) (y 1 b)) =
        (∏ a, ∏ b, ∏ s : Fin 2, ∏ t : Fin 2, (x s a-y t b)) /
        ((∏ a, (x 0 a*x 1 a))^m*(∏ b, (y 0 b*y 1 b))^m) := by
  intro block m x y
  simp only [block,Fin.prod_univ_two,Finset.prod_div_distrib,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin, mul_pow, Finset.prod_pow]
  ring

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

/-- Transversal counting for distinct pairs of parts. -/
theorem other_card :
  let Other {I : Type} (i j : I) := {l : I // l ≠ i ∧ l ≠ j}
  ∀ {I : Type} [Fintype I] [DecidableEq I] (i j : I) (hij : i ≠ j), Fintype.card (Other i j) = Fintype.card I - 2 := by
  intro Other I inst_1 inst_2 i j hij
  classical
  let p : I → Prop := fun l => l = i ∨ l = j
  have hpair : Fintype.card {l : I // p l} = 2 := by
    rw [Fintype.card_subtype]
    have h : Finset.univ.filter p = {i,j} := by ext l; simp [p]
    simp [h,hij]
  have ee : Other i j ≃ {l : I // ¬p l} := Equiv.subtypeEquivRight fun l => by simp [p,not_or]
  rw [Fintype.card_congr ee, Fintype.card_subtype_compl, hpair]

theorem prod_pair :
  let Other {I : Type} (i j : I) := {l : I // l ≠ i ∧ l ≠ j}
  let peel {I A : Type} [DecidableEq I] (i j : I) (hij : i ≠ j) : (I → A) ≃ (A × A) × (Other i j → A) :=
    { toFun t := ((t i, t j), fun x => t x.1)
      invFun p := fun l => if hi : l = i then p.1.1 else if hj : l = j then p.1.2
                         else p.2 ⟨l,hi,hj⟩
      left_inv t := by funext l; by_cases hi : l = i <;> by_cases hj : l = j <;> simp_all
      right_inv p := by
        rcases p with ⟨⟨x,y⟩,f⟩
        apply Prod.ext
        · simp [hij,Ne.symm hij]
        · funext l; simp [l.2.1,l.2.2] }
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {M : Type} [CommMonoid M] (f : A → A → M) (i j : I) (hij : i ≠ j), (∏ t : I → A, f (t i) (t j)) =
         (∏ x : A, ∏ y : A, f x y) ^ (Fintype.card A ^ (Fintype.card I - 2)) := by
  intro Other peel I A inst_1 inst_2 inst_3 M inst_5 f i j hij
  have other_card : ∀ {I : Type} [Fintype I] [DecidableEq I] (i j : I) (hij : i ≠ j), Fintype.card (Other i j) = Fintype.card I - 2 := @MO468040Certificate.other_card
  classical
  have ht := (peel (A:=A) i j hij).prod_comp
      (fun p : (A × A) × (Other i j → A) => f p.1.1 p.1.2)
  simp only [Fintype.prod_prod_type, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Finset.prod_pow, other_card i j hij] at ht
  exact ht

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Complex

theorem pair_degrees {k : ℕ} {M : Type} [CommMonoid M] (x : Fin k → M) :
    (∏ i, ∏ j ∈ Finset.Ioi i, (x i*x j)) = (∏ i, x i)^(k-1) := by
  classical
  have hr : (∏ i, ∏ j ∈ Finset.Ioi i, x j) = ∏ j, (x j)^(j.val) := by
    calc _ = ∏ i, ∏ j, if i<j then x j else 1 := by
              apply Finset.prod_congr rfl
              intro i _
              rw [←Finset.prod_filter]; congr 1
              ext j; simp
         _ = ∏ j, ∏ i, if i<j then x j else 1 := Finset.prod_comm
         _ = _ := by
              apply Finset.prod_congr rfl
              intro j _
              rw [←Finset.prod_filter]
              have hh : Finset.univ.filter (fun i : Fin k => i<j) = Finset.Iio j := by ext i; simp
              simp [hh,Fin.card_Iio]
  simp_rw [Finset.prod_mul_distrib]
  rw [hr, ← Finset.prod_mul_distrib,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Finset.prod_const,Fin.card_Ioi,←pow_add]
  congr 1
  omega

theorem far_bound {T : Type} [Fintype T] (D : T → ℝ) (bad : Finset T) (s : ℝ)
    (h0 : ∀ t, 0≤D t) (h1 : ∀ t, D t≤1) (hb : ∀ t∈bad,D t≤Real.exp (-s)) :
    ∏ t, D t ≤ Real.exp (-s*(bad.card:ℝ)) := by
  classical
  calc ∏ t,D t ≤ ∏ t, (if t∈bad then Real.exp (-s) else 1) := by
            apply Finset.prod_le_prod (fun t _ => h0 t)
            intro t _; split_ifs with ht
            · exact hb _ ht
            · exact h1 _
       _ = Real.exp (-s * (bad.card:ℝ)) := by
            rw [← Finset.prod_filter]; simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const]
            rw [←Real.exp_nat_mul]; congr 1; ring

theorem energy_from_transversals {T : Type} [Fintype T] (D : T → ℝ) (bad : Finset T)
    (s E n2 a : ℝ) (mult : ℕ) (hm : 0 < mult) (hE : 0 ≤ E)
    (h0 : ∀ t, 0≤D t) (h1 : ∀ t, D t≤1) (hb : ∀ t∈bad,D t≤Real.exp (-s))
    (hn : a*n2*mult ≤ bad.card) (hs : 0 ≤ s) (hprod : (∏ t,D t) = E^mult) :
    E ≤ Real.exp (-s*a*n2) := by
  by_contra! hg
  have hp := pow_lt_pow_left₀ hg (Real.exp_nonneg _) hm.ne'
  rw [←hprod,←Real.exp_nat_mul] at hp
  have hu := far_bound D bad s h0 h1 hb
  have hn' := mul_le_mul_of_nonneg_left hn hs
  have : -s*(bad.card:ℝ) ≤ (mult:ℝ)*(-s*a*n2) := by linarith only [hn']
  exact (not_lt_of_ge (hu.trans (Real.exp_le_exp.mpr this))) hp

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Finset

theorem regular_product (n : ℕ) (z : ℂ) (hz : IsPrimitiveRoot z (n+1)) :
    ∏ k ∈ range n, ‖1-z^(k+1)‖ = n+1 := by
  rw [← norm_prod, hz.prod_one_sub_pow_eq_order]
  have h : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by norm_num
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem retained {X : Type} [DecidableEq X] (U S : Finset X) (hs : S ⊆ U)
    (f : X → ℝ) (hn : ∀ x ∈ U, 0 ≤ f x) (hb : ∀ x ∈ U, f x ≤ 2)
    (ht : 1 ≤ ∏ x ∈ U, f x) :
    1 ≤ (∏ x ∈ S, f x) * 2 ^ U.card := by
  have hc : (∏ x ∈ U \ S, f x) ≤ (2:ℝ)^(U \ S).card := by
    calc _ ≤ ∏ _x ∈ U \ S, (2:ℝ) := Finset.prod_le_prod
                        (fun i hi => hn i (Finset.mem_sdiff.mp hi).1)
                        (fun i hi => hb i (Finset.mem_sdiff.mp hi).1)
         _ = _ := by simp
  have hpow : (2:ℝ) ^ (U \ S).card ≤ 2^U.card := pow_le_pow_right₀ (by norm_num)
       (Finset.card_le_card Finset.sdiff_subset)
  have hx := Finset.prod_sdiff hs (f := f)
  calc
    1 ≤ ∏ x ∈ U, f x := ht
    _ = (∏ x ∈ S, f x) * ∏ x ∈ U \ S, f x := by rw [mul_comm, hx]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hc.trans hpow) (Finset.prod_nonneg fun i hi => hn i (hs hi))

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Complex

theorem circle_conj_self (x : ℂ) (hx : ‖x‖ = 1) : star x*x=1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hx]
  norm_num

theorem chord_sq (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (x-y)^2 = (-((‖x-y‖ : ℝ):ℂ)^2)*(x*y) := by
  have hu : star (x-y)*(x*y) = -(x-y) := by
    rw [star_sub]; calc _ = (star x*x)*y - (star y*y)*x := by ring
                          _ = _ := by rw [circle_conj_self _ hx,circle_conj_self _ hy];ring
  have h : ((‖x-y‖:ℝ):ℂ)^2 = star (x-y)*(x-y) := by
    rw [←Complex.ofReal_pow,Complex.sq_norm, Complex.star_def,Complex.normSq_eq_conj_mul_self]
  rw [h]
  symm
  calc _ = (-(star (x-y)*(x*y)))*(x-y) := by ring
       _ = _ := by rw [hu]; ring

theorem pair_square :
  let pairQ (m : ℕ) (x y : Fin (2*m) → ℂ) : ℂ :=
    (∏ a, ∏ b, (x a-y b)) / ((∏ a, x a)^m*(∏ b, y b)^m)
  let pairW (m : ℕ) (x y : Fin (2*m) → ℂ) : ℝ :=
    ∏ a, ∏ b, ‖x a-y b‖
  ∀ (m : ℕ) (x y : Fin (2*m) → ℂ) (hx : ∀ a, ‖x a‖=1) (hy : ∀ b, ‖y b‖=1), (pairQ m x y)^2 = ((pairW m x y : ℝ):ℂ)^2 := by
  intro pairQ pairW m x y hx hy
  classical
  have x0 : ∀ a, x a ≠ 0 := fun a h => by simpa [h] using hx a
  have y0 : ∀ b, y b ≠ 0 := fun b h => by simpa [h] using hy b
  have hX : (∏ a, x a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => x0 a
  have hY : (∏ b, y b) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => y0 b
  have hh (a b : Fin (2*m)) : (x a-y b)^2 =
          (((‖x a-y b‖ : ℝ):ℂ)^2)*((-1)*(x a*y b)) := by
     rw [chord_sq _ _ (hx a) (hy b)]; ring
  have hn : (-1:ℂ)^(2*m)=1 := by rw [pow_mul]; norm_num
  have hprod : (∏ a, ∏ b, ((-1:ℂ)*(x a*y b))) =
      ((∏ a, x a)^m*(∏ b, y b)^m)^2 := by
    simp_rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,hn,one_mul]
    rw [← Finset.prod_pow, mul_pow,←pow_mul,←pow_mul,Nat.mul_comm m 2]
    simp [Finset.prod_pow]
  unfold pairQ pairW
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero _ hX) (pow_ne_zero _ hY)))]
  rw [←hprod]
  push_cast
  simp_rw [←Finset.prod_pow]
  simp_rw [hh]
  simp only [Finset.prod_mul_distrib]

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Complex

/-- Dirichlet-kernel loss away from the targeted root of unity. -/
theorem geom_outside (z : ℂ) (hz : ‖z‖=1) (p : ℕ) :
    ‖∑ i ∈ Finset.range (p+2), z^i‖ ≤ (p+2:ℕ) - ‖z-1‖^2/4 := by
  have hp := parallelogram_law_with_norm ℝ z (1:ℂ)
  rw [hz,norm_one] at hp
  have hu : ‖z+1‖ ≤ 2 := by simpa [hz,one_add_one_eq_two] using norm_add_le z (1:ℂ)
  have hg : ‖1+z‖ ≤ 2-‖z-1‖^2/4 := by
    rw [add_comm]
    nlinarith [sq_nonneg (2-‖z+1‖)]
  induction p with
  | zero => simpa [Finset.sum_range_succ] using hg
  | succ p ih =>
    rw [show p+1+2=(p+2)+1 by omega,Finset.sum_range_succ]
    have h := norm_add_le (∑ i ∈ Finset.range (p+2),z^i) (z^(p+2))
    rw [norm_pow,hz,one_pow] at h
    push_cast at ih ⊢
    linarith

theorem product_perturb {I : Type} [DecidableEq I] (s : Finset I) (x y : I → ℝ)
    (r : ℝ) (hr : 0≤r) (hx : ∀ i∈s,0≤x i ∧ x i≤2) (hy : ∀ i∈s,0≤y i ∧ y i≤2)
    (hd : ∀ i∈s, |x i-y i|≤r) :
    |(∏ i∈s,x i)-(∏ i∈s,y i)| ≤ (s.card:ℝ)*2^s.card*r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hx' (i : I) (hi : i∈s) := hx i (Finset.mem_insert_of_mem hi)
    have hy' (i : I) (hi : i∈s) := hy i (Finset.mem_insert_of_mem hi)
    have hd' (i : I) (hi : i∈s) := hd i (Finset.mem_insert_of_mem hi)
    have hI := ih hx' hy' hd'
    have hprod : |∏ i∈s,y i| ≤ (2:ℝ)^s.card := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun i hi => (hy' i hi).1)]
      exact (Finset.prod_le_prod (fun i hi => (hy' i hi).1) (fun i hi => (hy' i hi).2)).trans_eq (by simp)
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.card_insert_of_notMem ha]
    have hax := hx a (Finset.mem_insert_self _ _)
    have had := hd a (Finset.mem_insert_self _ _)
    have he : x a*(∏ i∈s,x i)-y a*(∏ i∈s,y i) =
             x a*((∏ i∈s,x i)-(∏ i∈s,y i))+(x a-y a)*(∏ i∈s,y i) := by ring
    rw [he]
    calc _ ≤ |x a*((∏ i∈s,x i)-(∏ i∈s,y i))|+|(x a-y a)*(∏ i∈s,y i)| := abs_add_le _ _
         _ ≤ 2*(s.card*2^s.card*r)+r*2^s.card := by
              simp only [abs_mul, abs_of_nonneg hax.1]
              exact add_le_add (mul_le_mul hax.2 hI (abs_nonneg _) (by norm_num))
                (mul_le_mul had hprod (abs_nonneg _) hr)
         _ ≤ _ := by push_cast; rw [pow_succ]; nlinarith [mul_nonneg hr (show (0:ℝ) ≤ 2^s.card by positivity)]

end MO468040Certificate

end

section

open scoped BigOperators Polynomial

namespace MO468040Certificate
open Classical

open Complex Polynomial

theorem one_site_geom {k : ℕ} (hk : 0 < k) (w : ℂ) (hw : IsPrimitiveRoot w k) (z : ℂ) :
    (∏ u ∈ (Polynomial.nthRootsFinset k (1:ℂ)).erase 1, ‖z-u‖) =
    ‖∑ i ∈ Finset.range k,z^i‖ := by
  classical
  have eqp : (∏ u ∈ (Polynomial.nthRootsFinset k (1:ℂ)).erase 1,(X - C u)) =
      ∑ i ∈ Finset.range k,(X : ℂ[X])^i := by
    apply mul_right_cancel₀ (b := X-1) (by exact sub_ne_zero.mpr (ne_of_apply_ne natDegree (by simp)))
    rw [geom_sum_mul, Polynomial.X_pow_sub_one_eq_prod hk hw]
    simpa using Finset.prod_erase_mul (Polynomial.nthRootsFinset k (1:ℂ))
      (fun u : ℂ => (X-C u)) (Polynomial.one_mem_nthRootsFinset hk)
  have he := congrArg (Polynomial.eval z) eqp
  rw [←norm_prod]
  congr 1
  simpa [Polynomial.eval_prod,Polynomial.eval_finsetSum] using he

end MO468040Certificate

namespace MO468040Certificate
open Classical

open Complex Polynomial

theorem site_profile {k : ℕ} (hk : 0 < k) (w : ℂ) (hw : IsPrimitiveRoot w k)
    (v : Fin k → ℂ) (hv : ∀ i, ‖v i‖=1) (hinj : Function.Injective v)
    (hp : ∀ i j, (star (v i)*v j)^k=1) (i : Fin k) (z : ℂ) :
    (∏ j ∈ Finset.univ.erase i, ‖z-v j‖) = ‖∑ t ∈ Finset.range k,(star (v i)*z)^t‖ := by
  classical
  let f : Fin k → ℂ := fun j => star (v i)*v j
  have h0 : star (v i)≠0 := by intro hh; have h := congrArg (fun x : ℂ => ‖x‖) hh; simpa [hv] using h
  have fi : Function.Injective f := fun a b h => hinj (mul_left_cancel₀ h0 h)
  have hone : f i = 1 := by
    change star (v i) * v i = 1; rw [Complex.star_def, ←Complex.normSq_eq_conj_mul_self, ←Complex.sq_norm,hv];norm_num
  let S := Polynomial.nthRootsFinset k (1:ℂ)
  have himg : (Finset.univ.erase i).image f = S.erase 1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
      apply Finset.mem_erase.mpr
      refine ⟨fun he => (Finset.mem_erase.mp hj).1 (fi (he.trans hone.symm)), ?_⟩
      exact (Polynomial.mem_nthRootsFinset hk 1).2 (hp i j)
    · rw [Finset.card_image_of_injective _ fi,Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_erase_of_mem (Polynomial.one_mem_nthRootsFinset hk)]
      simp [S,hw.card_nthRootsFinset]
  rw [←one_site_geom hk w hw,←himg,Finset.prod_image (fun _ _ _ _ h => fi h)]
  apply Finset.prod_congr rfl
  intro j _
  change ‖z-v j‖ = ‖star (v i)*z-star (v i)*v j‖
  rw [←mul_sub,norm_mul,norm_star,hv,one_mul]

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Complex

/-- Uniform grids on the circle: periodicity, approximation, and products. -/
theorem grid_add :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  ∀ (L a b : ℕ), circleGrid L (a+b) = circleGrid L a * circleGrid L b := by
  intro circleGrid L a b
  unfold circleGrid; rw [←Complex.exp_add]; congr 1; push_cast; ring

theorem grid_period :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  ∀ (L : ℕ) (hL : 0<L) (a : ℕ), circleGrid L (a%L) = circleGrid L a := by
  intro circleGrid L hL a
  have grid_add : ∀ (L a b : ℕ), circleGrid L (a+b) = circleGrid L a * circleGrid L b := @MO468040Certificate.grid_add
  have hper : circleGrid L L=1 := by
    unfold circleGrid
    have hh : (2*Real.pi*L/L : ℝ)=2*Real.pi := by field_simp
    rw [hh, mul_comm,Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
  have hmul (q : ℕ) : circleGrid L (L*q)=1 := by
    induction q with
    | zero => simp [circleGrid]
    | succ q ih => rw [Nat.mul_succ,grid_add,ih,hper,one_mul]
  calc _ = circleGrid L (a%L)*circleGrid L (L*(a/L)) := by rw [hmul,mul_one]
       _ = _ := by rw [←grid_add,Nat.mod_add_div]

theorem grid_inner :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  ∀ (L D u : ℕ) (hL : 0<L) (hD : 0<D) (hu : u*D ≤ L), ‖circleGrid L u - 1‖ ≤ 2*Real.pi/D := by
  intro circleGrid L D u hL hD hu
  unfold circleGrid
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*u/L)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
  apply h.trans
  have hU : (u:ℝ)*D ≤ L := by exact_mod_cast hu
  apply (div_le_div_iff₀ (by exact_mod_cast hL) (by exact_mod_cast hD)).2
  nlinarith [mul_le_mul_of_nonneg_left hU (by positivity : 0≤2*Real.pi)]

end MO468040Certificate

namespace MO468040Certificate
open Classical

open Complex

theorem grid_norm :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  ∀ (L a : ℕ), ‖circleGrid L a‖ = 1 := by
  intro circleGrid L a
  exact Complex.norm_exp_I_mul_ofReal _

theorem grid_primitive :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  ∀ {L : ℕ} (hL : 0<L), IsPrimitiveRoot (circleGrid L 1) L := by
  intro circleGrid L hL
  have hp := Complex.isPrimitiveRoot_exp_of_coprime 1 L hL.ne' (Nat.coprime_one_left L)
  convert hp using 2
  push_cast
  ring

theorem grid_pow :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  ∀ (L a : ℕ), (circleGrid L 1)^a = circleGrid L a := by
  intro circleGrid L a
  have grid_add : ∀ (L a b : ℕ), circleGrid L (a+b) = circleGrid L a * circleGrid L b := @MO468040Certificate.grid_add
  induction a with
  | zero => simp [circleGrid]
  | succ a ih => rw [pow_succ,ih,grid_add]

theorem grid_shift_dist :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  ∀ {L : ℕ} (hL : 0<L) (c a : Fin L), ‖circleGrid L (c+a).val - circleGrid L c.val‖ = ‖circleGrid L a.val - 1‖ := by
  intro circleGrid L hL c a
  have grid_add : ∀ (L a b : ℕ), circleGrid L (a+b) = circleGrid L a * circleGrid L b := @MO468040Certificate.grid_add
  have grid_period : ∀ (L : ℕ) (hL : 0<L) (a : ℕ), circleGrid L (a%L) = circleGrid L a := @MO468040Certificate.grid_period
  have grid_norm : ∀ (L a : ℕ), ‖circleGrid L a‖ = 1 := @MO468040Certificate.grid_norm
  rw [Fin.val_add,grid_period L hL,grid_add]
  rw [show circleGrid L c.val * circleGrid L a.val - circleGrid L c.val = circleGrid L c.val*(circleGrid L a.val-1) by ring,norm_mul,grid_norm,one_mul]

theorem translated_inner_arc :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  ∀ (L D M : ℕ) (hL : 0<L) (hD : 0<D) (hM : M≤L) (hML : M*D ≤ L) (c : Fin L), ∃ S : Finset (Fin L), S.card = M ∧
        ∀ u∈S, ‖circleGrid L u.val - circleGrid L c.val‖ ≤ 2*Real.pi/D := by
  intro circleGrid L D M hL hD hM hML c
  have grid_inner : ∀ (L D u : ℕ) (hL : 0<L) (hD : 0<D) (hu : u*D ≤ L), ‖circleGrid L u - 1‖ ≤ 2*Real.pi/D := @MO468040Certificate.grid_inner
  have grid_shift_dist : ∀ {L : ℕ} (hL : 0<L) (c a : Fin L), ‖circleGrid L (c+a).val - circleGrid L c.val‖ = ‖circleGrid L a.val - 1‖ := @MO468040Certificate.grid_shift_dist
  classical
  letI : NeZero L := ⟨hL.ne'⟩
  let e : Fin M → Fin L := fun j => c+j.castLE hM
  have hi : Function.Injective e := by
    intro i j h
    change c+i.castLE hM = c+j.castLE hM at h
    have h' : i.castLE hM = j.castLE hM := add_left_cancel h
    exact Fin.ext (congrArg (fun v : Fin L => v.val) h')
  refine ⟨Finset.univ.image e,by simp [Finset.card_image_of_injective _ hi],?_⟩
  intro u hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  change ‖circleGrid L (c+i.castLE hM).val - circleGrid L c.val‖ ≤ _
  rw [grid_shift_dist hL]
  apply grid_inner L D _ hL hD
  exact (Nat.mul_le_mul_right D i.isLt.le).trans hML

end MO468040Certificate

namespace MO468040Certificate
open Classical

open Complex

theorem grid_rogue_prod :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let rogueValue {L : ℕ} (c a : Fin L) : ℝ :=
      if c=a then 1 else ‖circleGrid L a.val - circleGrid L c.val‖
  ∀ (n : ℕ) (c : Fin (n+1)), ∏ a : Fin (n+1), rogueValue c a = n+1 := by
  intro circleGrid rogueValue n c
  have grid_primitive : ∀ {L : ℕ} (hL : 0<L), IsPrimitiveRoot (circleGrid L 1) L := @MO468040Certificate.grid_primitive
  have grid_pow : ∀ (L a : ℕ), (circleGrid L 1)^a = circleGrid L a := @MO468040Certificate.grid_pow
  have grid_shift_dist : ∀ {L : ℕ} (hL : 0<L) (c a : Fin L), ‖circleGrid L (c+a).val - circleGrid L c.val‖ = ‖circleGrid L a.val - 1‖ := @MO468040Certificate.grid_shift_dist
  classical
  have hL : 0<n+1 := by omega
  have hshift (a : Fin (n+1)) : rogueValue c (c+a) =
      if a=0 then (1:ℝ) else ‖circleGrid (n+1) a.val - 1‖ := by
    by_cases ha : a=0
    · simp [ha,rogueValue]
    · have hx : c ≠ c+a := fun e => ha (add_left_cancel (by simpa only [add_zero] using e.symm : c+a=c+0))
      dsimp only [rogueValue];rw [if_neg hx,if_neg ha,grid_shift_dist hL]
  have hcomp := Equiv.prod_comp (Equiv.addLeft c) (rogueValue c)
  change (∏ a : Fin (n+1), rogueValue c (c+a)) = _ at hcomp
  rw [←hcomp]
  simp_rw [hshift]
  rw [Fin.prod_univ_succ]
  simp only [if_true,Fin.succ_ne_zero,if_false,Fin.val_succ,one_mul]
  rw [Fin.prod_univ_eq_prod_range (fun a : ℕ => ‖circleGrid (n+1) (a+1)-1‖) n]
  have h := (grid_primitive hL).prod_one_sub_pow_eq_order
  have hh : ‖(∏ i∈Finset.range n, (1-(circleGrid (n+1) 1)^(i+1)))‖ = (n+1:ℝ) := by
    rw [h]; norm_cast
  rw [norm_prod] at hh
  convert hh using 1
  apply Finset.prod_congr rfl
  intro i _
  rw [grid_pow,norm_sub_rev]

end MO468040Certificate

end

section

open scoped BigOperators Topology

namespace MO468040Certificate
open Classical

open Filter

theorem choose_stage (q : ℝ) (hq : 0 ≤ q) (hq' : q<1) (K : ℝ) :
    ∃ E : ℕ, 2 ≤ E ∧ q^(E-1)*K < 1/2 := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const K
  have hh : ∀ᶠ j : ℕ in atTop, q^j*K < 1/2 := by
    apply ht.eventually_lt_const
    norm_num
  obtain ⟨j,hj,hlarge⟩ := (hh.and (eventually_ge_atTop 1)).exists
  exact ⟨j+1,by omega,by simpa using hj⟩

theorem stage_rate (q : ℝ) (hQ : 0 ≤ q) (hQ' : q≤1) (K : ℝ) (hK : 0≤K)
    (n E : ℕ) (hE : 0<E) (hbase : q^(E-1)*K≤1/2) :
    q^(n-n/E) * K^(n/E) ≤ (1/2:ℝ)^(n/E) := by
  have hh : (E-1)*(n/E) ≤ n-n/E := by
    have ha := Nat.mul_div_le n E
    have hb : (E-1)*(n/E)+n/E=E*(n/E) := by
      calc _ = ((E-1)+1)*(n/E) := by ring
           _ = _ := by rw [show E-1+1=E by omega]
    omega
  calc q^(n-n/E)*K^(n/E) ≤ q^((E-1)*(n/E))*K^(n/E) := by
         apply mul_le_mul_of_nonneg_right _ (pow_nonneg hK _)
         exact pow_le_pow_of_le_one hQ hQ' hh
       _ = (q^(E-1)*K)^(n/E) := by rw [mul_pow,pow_mul]
       _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hQ _) hK) hbase _

theorem far_small (C s : ℝ) (hC : 0≤C) (hs : 0<s) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (C*(n:ℝ)^2)^(k*n)*Real.exp (-s*(n:ℝ)^2) < 1/4 := by
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*k : ℕ):ℝ) s hs).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := hl.const_mul (C^k)
  have hg : ∀ᶠ n : ℕ in atTop, C^k*((n:ℝ)^(2*k)*Real.exp (-s*n)) < 1/4 := by
    have hh := h.eventually_lt_const (show C^k * 0 < (1:ℝ)/4 by norm_num)
    simpa only [Function.comp_apply,Real.rpow_natCast] using hh
  filter_upwards [hg,eventually_ge_atTop 1] with n hn h1
  have hc : (C*(n:ℝ)^2)^k*Real.exp (-s*n) < 1/4 := by
    rwa [mul_pow,←pow_mul,mul_assoc]
  have he : (C*(n:ℝ)^2)^(k*n)*Real.exp (-s*(n:ℝ)^2) =
      ((C*(n:ℝ)^2)^k*Real.exp (-s*n))^n := by
    conv_rhs => rw [mul_pow,←pow_mul,←Real.exp_nat_mul]
    congr 2; ring
  rw [he]
  apply lt_of_le_of_lt _ hc
  simpa using (pow_le_pow_of_le_one (a := (C*(n:ℝ)^2)^k*Real.exp (-s*n))
      (by positivity) (by linarith) h1)

theorem near_small (C : ℝ) (hC : 0≤C) (p E : ℕ) (hE : 0<E) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^p*(1/2:ℝ)^(n/E) < 1/4 := by
  have hl := tendsto_pow_const_div_const_pow_of_one_lt p (r:=2) (by norm_num)
  have h := (hl.const_mul (C*(2*E:ℝ)^p)).comp (Nat.tendsto_div_const_atTop hE.ne')
  have hg : ∀ᶠ n : ℕ in atTop, (C*(2*E:ℝ)^p)*(((n/E:ℕ):ℝ)^p/2^(n/E)) < 1/4 := by
    have hh := h.eventually_lt_const (show C*(2*E:ℝ)^p*0 < (1:ℝ)/4 by norm_num)
    simpa [Function.comp_apply] using hh
  filter_upwards [hg, eventually_ge_atTop E] with n hn hbig
  have hq : 0<n/E := Nat.div_pos hbig hE
  have hr := Nat.mod_lt n hE
  have hsum := Nat.mod_add_div n E
  have hn' : n ≤ (2*E)*(n/E) := by nlinarith [Nat.mul_le_mul_left E hq]
  have hs' : (n:ℝ) ≤ (2*(E:ℝ))*((n/E:ℕ):ℝ) := by exact_mod_cast hn'
  apply lt_of_le_of_lt _ hn
  rw [one_div,inv_pow,div_eq_mul_inv]
  calc C*(n:ℝ)^p*(2^(n/E))⁻¹ ≤ C*((2*(E:ℝ))*((n/E:ℕ):ℝ))^p*(2^(n/E))⁻¹ := by gcongr
       _ = _ := by rw [mul_pow];ring

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Finset

theorem selected_sites {A J : Type} [Fintype J] (S : J → Finset A) (b : ℕ)
    (hS : ∀ j, (S j).card = b) (D : J → A → ℝ) (lo hi : J → ℝ)
    (hlo : ∀ j, 0≤lo j) (hD : ∀ j a, a∈S j → lo j≤D j a ∧ D j a≤hi j) :
    (∏ j, lo j)^b ≤ ∏ j, ∏ a∈S j,D j a ∧
      (∏ j, ∏ a∈S j,D j a) ≤ (∏ j,hi j)^b := by
  classical
  have lb (j : J) : (lo j)^b ≤ ∏ a∈S j,D j a := by
    calc _ = ∏ _a∈S j,lo j := by simp [hS]
         _ ≤ _ := prod_le_prod (fun _ _ => hlo j) (fun a ha => (hD _ _ ha).1)
  have ub (j : J) : (∏ a∈S j,D j a) ≤ (hi j)^b := by
    calc _ ≤ ∏ _a∈S j,hi j := prod_le_prod (fun a ha => (hlo j).trans (hD _ _ ha).1)
                                         (fun a ha => (hD _ _ ha).2)
         _ = _ := by simp [hS]
  rw [←prod_pow,←prod_pow]
  exact ⟨prod_le_prod (fun j _ => pow_nonneg (hlo j) b) (fun j _=>lb j),
       prod_le_prod (fun j _=>prod_nonneg fun a ha => (hlo j).trans (hD _ _ ha).1) (fun j _=>ub j)⟩

theorem witness_ratio {X : Type} (N E : X → ℝ) (x g : X) (A B : ℝ) (b h Q : ℕ)
    (hA : 0≤A) (hB : 0<B) (hN : 0≤N x) (hE : 0≤E x)
    (hnx : N x≤A^b) (hex : E x ≤ 2^h)
    (hng : B^b ≤ N g) (heg : (2:ℝ)⁻¹^(h*Q) ≤ E g) :
    N x*E x ≤ ((A/B)^b*2^(h*(Q+1)))*(N g*E g) := by
  have hconst : 0 ≤ (A/B)^b*(2:ℝ)^(h*(Q+1)) := by positivity
  have hu := mul_le_mul hnx hex hE (pow_nonneg hA _)
  have hl := mul_le_mul hng heg (by positivity) ((pow_pos hB _).le.trans hng)
  apply hu.trans
  calc A^b*(2:ℝ)^h = ((A/B)^b*2^(h*(Q+1)))*(B^b*(2:ℝ)⁻¹^(h*Q)) := by
        rw [div_pow, Nat.mul_add,pow_add, Nat.mul_one,inv_pow]
        field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left hl hconst

theorem far_sum {X : Type} [Fintype X] (w : X → ℝ) (bad : Set X)
    (ref : X) (C : ℝ) (hC : 0≤C) (hw : ∀ x,0≤w x)
    (hb : ∀ x∈bad,w x≤C*w ref) :
    (∑ x∈Finset.univ.filter (·∈bad),w x) ≤ (Fintype.card X)*C*(∑ x,w x) := by
  classical
  calc _ ≤ ∑ x∈Finset.univ.filter (·∈bad), C*w ref := by
            exact sum_le_sum fun _ hx => hb _ (mem_filter.mp hx).2
       _ ≤ ∑ _x:X,C*w ref := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg hC (hw _))
       _ ≤ _ := by
            rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
            gcongr
            exact single_le_sum (fun x _ => hw x) (mem_univ ref)

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open MvPolynomial

theorem graph_homogeneous {V : Type} [DecidableEq V] (E : Finset (V × V)) :
    IsHomogeneous (∏ e∈E, ((X e.1 : MvPolynomial V ℤ) - X e.2)) E.card := by
  have h (e : V × V) : IsHomogeneous ((X e.1 : MvPolynomial V ℤ)-X e.2) 1 := by
    simpa [sub_eq_add_neg] using (isHomogeneous_X ℤ e.1).add (isHomogeneous_C_mul_X (-1:ℤ) e.2)
  simpa using IsHomogeneous.prod E (fun e : V × V => ((X e.1 : MvPolynomial V ℤ)-X e.2))
        (fun _ => 1) (fun i _ => h i)

theorem flat_apply :
  let flat {V : Type} [Fintype V] (d : ℕ) : V →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun _ => d)
  ∀ {V : Type} [Fintype V] (d : ℕ) (v : V), flat d v = d := by
  intro flat V inst_1 d v
  exact rfl

/-- From a nonvanishing middle coefficient to the registered graph threshold. -/
theorem threshold_of_flat :
  let flat {V : Type} [Fintype V] (d : ℕ) : V →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun _ => d)
  ∀ {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] (P : MvPolynomial V ℤ) (d : ℕ) (hdeg : P.IsHomogeneous (Fintype.card V*d)) (hf : P.coeff (flat d) ≠ 0), sInf {m : ℕ | ∃ s ∈ P.support, ∀ v, s v < m} = d+1 := by
  intro flat V inst_1 inst_2 inst_3 P d hdeg hf
  have flat_apply : ∀ {V : Type} [Fintype V] (d : ℕ) (v : V), flat d v = d := @MO468040Certificate.flat_apply
  classical
  let S : Set ℕ := {m | ∃ s ∈ P.support, ∀ v, s v < m}
  have hplus : d+1 ∈ S := ⟨flat d,mem_support_iff.mpr hf,fun v => by simp [flat_apply]⟩
  have hmin := Nat.sInf_mem (s := S) ⟨_,hplus⟩
  obtain ⟨s,hs,h⟩ := hmin
  apply Nat.le_antisymm (Nat.sInf_le hplus)
  by_contra! hlt
  change sInf S < d+1 at hlt
  have hv (v : V) : s v < d := by have h' := h v; omega
  have hsum : (∑ v, s v) < ∑ _ : V,d :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hv i)
  have heq := hdeg.degree_eq_sum_deg_support hs
  have hrest : (∑ i∈s.support, s i) = ∑ i, s i :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
  rw [hrest] at heq
  simpa [← heq] using hsum

end MO468040Certificate

end

namespace MO468040Certificate
open Classical

open Matrix Complex

theorem all_transversals {k n : ℕ} {M : Type} [CommMonoid M]
    (f : Fin k → Fin k → Fin n → Fin n → M) :
    (∏ t : Fin k → Fin n, ∏ i, ∏ j ∈ Finset.Ioi i, f i j (t i) (t j)) =
      (∏ i, ∏ j ∈ Finset.Ioi i, ∏ a, ∏ b, f i j a b)^(n^(k-2)) := by
  classical
  rw [Finset.prod_comm,←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_comm,←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j hj
  simpa using prod_pair (f i j) i j (Finset.mem_Ioi.mp hj).ne

theorem all_scaled {k n : ℕ} (hk : 1<k) (c : ℝ) (f : Fin k → Fin k → Fin n → Fin n → ℝ) :
    (∏ t : Fin k → Fin n, (c*(∏ i,∏ j ∈ Finset.Ioi i, f i j (t i) (t j)))^2) =
      ((c^(n^2)*(∏ i, ∏ j ∈ Finset.Ioi i,∏ a,∏ b, f i j a b))^2)^(n^(k-2)) := by
  have hpow : n^k = n^2 * n^(k-2) := by rw [←pow_add]; congr 1;omega
  rw [Finset.prod_pow,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin,all_transversals,hpow,pow_mul,←mul_pow]
  exact (pow_right_comm _ _ _)

theorem uv_le_one :
  let unitVandermonde {k : ℕ} (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
     fun a i => (z i)^a.val / (Real.sqrt k : ℝ)
  ∀ {k : ℕ} (hk : 1<k) (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖=1), ‖(unitVandermonde z).det‖^2 ≤ 1 := by
  intro unitVandermonde k hk z hz
  have uv_gap : ∀ {k : ℕ} (hk : 0 < k) (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖ = 1) (i j : Fin k) (hij : i ≠ j), ‖(unitVandermonde z).det‖^2 ≤ Real.exp (-Complex.normSq
            ((∑ l : Fin k, (star (z j) * z i) ^ l.val) / (k : ℂ))) := @MO468040Certificate.uv_gap
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have hij : i≠j := by intro e; have h := congrArg Fin.val e; change 0 = 1 at h; omega
  exact (uv_gap (by omega) z hz i j hij).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Complex.normSq_nonneg _)))

theorem far_graph_energy :
  let unitVandermonde {k : ℕ} (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
     fun a i => (z i)^a.val / (Real.sqrt k : ℝ)
  ∀ {k n : ℕ} (hk : 1<k) (hn : 0<n) (z : Fin k → Fin n → ℂ) (hz : ∀ i a, ‖z i a‖=1) (s a : ℝ) (hs : 0 ≤ s) (bad : Finset (Fin k → Fin n)) (hbad : ∀ t∈bad, ‖(unitVandermonde (fun i => z i (t i))).det‖^2 ≤ Real.exp (-s)) (hcount : a*(n:ℝ)^k ≤ bad.card), (((Real.sqrt k)⁻¹^k)^(n^2) *
        (∏ i,∏ j ∈ Finset.Ioi i,∏ l, ∏ b, ‖z j b-z i l‖))^2 ≤ Real.exp (-s*a*(n:ℝ)^2) := by
  intro unitVandermonde k n hk hn z hz s a hs bad hbad hcount
  have uv_det : ∀ {k : ℕ} (z : Fin k → ℂ), ‖(unitVandermonde z).det‖ = (Real.sqrt k)⁻¹ ^ k *
           ∏ i, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ := @MO468040Certificate.uv_det
  have uv_le_one : ∀ {k : ℕ} (hk : 1<k) (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖=1), ‖(unitVandermonde z).det‖^2 ≤ 1 := @MO468040Certificate.uv_le_one
  let D := fun t : Fin k → Fin n => ‖(unitVandermonde (fun i => z i (t i))).det‖^2
  have hprod := all_scaled (n:=n) hk ((Real.sqrt k)⁻¹^k) (fun i j l b => ‖z j b-z i l‖)
  have hcnt : a*((n:ℝ)^2)*((n^(k-2):ℕ):ℝ) ≤ bad.card := by
    push_cast
    rw [mul_assoc,←pow_add,show 2+(k-2)=k by omega]
    exact hcount
  apply energy_from_transversals D bad s _ ((n:ℝ)^2) a (n^(k-2)) (pow_pos hn _)
      (sq_nonneg _) (fun t => sq_nonneg _) (fun t => uv_le_one hk _ (fun i => hz _ _)) hbad hcnt hs
  dsimp [D]
  simp_rw [uv_det]
  exact hprod

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Finset

/-- One-site comparison: retain a high-weight value near the correct root. -/
theorem cell_witness :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let rogueValue {L : ℕ} (c a : Fin L) : ℝ :=
      if c=a then 1 else ‖circleGrid L a.val - circleGrid L c.val‖
  let rogueProduct {P : ℕ} {H : Type} [Fintype H] (v : H → Fin (P+1)) (u : Fin (P+1)) : ℝ :=
      ∏ h, ‖circleGrid (P+1) u.val - circleGrid (P+1) (v h).val‖
  ∀ {P : ℕ} {H : Type} [Fintype H] (v : H → Fin (P+1)) (N : Fin (P+1) → ℝ) (bad : Set (Fin (P+1))) (inner : Finset (Fin (P+1))) (A B : ℝ) (hA : 0  ≤  A) (hB : 0 < B) (hN : ∀ x,0 ≤ N x) (b m Q : ℕ) (hm : 0 < m) (hmQ : P+1 ≤ Q*m) (hi : m+Fintype.card H ≤ inner.card) (hb : ∀ x∈bad,N x ≤ A^b) (hl : ∀ x∈inner,B^b ≤ N x), ∃ g∈inner, ∀ x∈bad, N x*rogueProduct v x  ≤ 
         ((A/B)^b*2^(Fintype.card H*(Q+1)))*(N g*rogueProduct v g) := by
  intro circleGrid rogueValue rogueProduct P H inst_2 v N bad inner A B hA hB hN b m Q hm hmQ hi hb hl
  have grid_norm : ∀ (L a : ℕ), ‖circleGrid L a‖ = 1 := @MO468040Certificate.grid_norm
  have grid_rogue_prod : ∀ (n : ℕ) (c : Fin (n+1)), ∏ a : Fin (n+1), rogueValue c a = n+1 := @MO468040Certificate.grid_rogue_prod
  classical
  obtain ⟨I,hI,hcard,hnot⟩ := remove_roots inner v m hi
  letI : Nonempty I := (Finset.card_pos.mp (lt_of_lt_of_le hm hcard)).coe_sort
  let f (i : I) (h : H) := ‖circleGrid (P+1) i.1.val - circleGrid (P+1) (v h).val‖
  have hn (h : H) (u : Fin (P+1)) : 0 ≤ rogueValue (v h) u := by
    unfold rogueValue; split_ifs <;> positivity
  have htwo (c u : Fin (P+1)) : ‖circleGrid (P+1) u.val-circleGrid (P+1) c.val‖  ≤  2 := by
    simpa [grid_norm,one_add_one_eq_two] using norm_sub_le (circleGrid (P+1) u.val) (circleGrid (P+1) c.val)
  have hu (h : H) (u : Fin (P+1)) : rogueValue (v h) u  ≤  2 := by
    unfold rogueValue; split_ifs
    · norm_num
    · exact htwo _ _
  have hret (h : H) : 1 ≤ (∏ i:I,f i h)*2^(P+1) := by
    have hprod : 1  ≤  ∏ u, rogueValue (v h) u := by rw [grid_rogue_prod]; linarith [Nat.cast_nonneg (α:=ℝ) P]
    have hr := retained Finset.univ I (subset_univ _) (rogueValue (v h))
      (fun u _ => hn h u) (fun u _ => hu h u) hprod
    simp only [card_univ,Fintype.card_fin] at hr
    have he : (∏ i:I,f i h) = ∏ u ∈ I,rogueValue (v h) u := by
      rw [← Finset.prod_coe_sort I (fun u => rogueValue (v h) u)]
      apply Finset.prod_congr rfl
      intro i _
      change _ = if v h=i.val then _ else _
      rw [if_neg (Ne.symm (hnot i.val i.property h))]
    rwa [he]
  have hIQ : P+1  ≤  Q*Fintype.card I := by
    rw [Fintype.card_coe]; exact hmQ.trans (Nat.mul_le_mul_left _ hcard)
  obtain ⟨g,hg⟩ := retain_one f (P+1) Q hIQ (fun i h => norm_nonneg _) hret
  have he (x : Fin (P+1)) : 0 ≤ rogueProduct v x := prod_nonneg (fun _ _ => norm_nonneg _)
  have hub (x : Fin (P+1)) : rogueProduct v x  ≤  2^Fintype.card H := by
    calc _  ≤  ∏ _ : H,(2:ℝ) := prod_le_prod (fun _ _ => norm_nonneg _) (fun h _ => htwo _ _)
         _ = _ := by simp
  refine ⟨g.val,hI g.property,?_⟩
  intro x hx
  exact witness_ratio N (rogueProduct v) x g.val A B b (Fintype.card H) Q hA hB
     (hN _) (he _) (hb _ hx) (hub _) (hl _ (hI g.property)) hg

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Complex Finset

theorem profile_outer {k : ℕ} (hk : 1<k) (w : ℂ) (hw : IsPrimitiveRoot w k)
    (v : Fin k → ℂ) (hv : ∀ i,‖v i‖=1) (hinj : Function.Injective v)
    (hp : ∀ i j,(star (v i)*v j)^k=1) (i : Fin k) (z : ℂ) (hz : ‖z‖=1)
    (R : ℝ) (hR : 0  ≤  R) (hf : R  ≤  ‖z-v i‖) :
    ∏ j∈univ.erase i, ‖z-v j‖  ≤  k-R^2/4 := by
  have hzu : ‖star (v i)*z‖=1 := by simp [hv,hz]
  have hkg : k-2+2=k := by omega
  have h := geom_outside _ hzu (k-2)
  rw [hkg,circle_ratio _ _ (hv i)] at h
  rw [site_profile (by omega) w hw v hv hinj hp i z]
  have hh := pow_le_pow_left₀ hR hf 2
  linarith

theorem profile_inner {k : ℕ} (hk : 1<k) (w : ℂ) (hw : IsPrimitiveRoot w k)
    (v : Fin k → ℂ) (hv : ∀ i,‖v i‖=1) (hinj : Function.Injective v)
    (hp : ∀ i j,(star (v i)*v j)^k=1) (i : Fin k) (z : ℂ) (hz : ‖z‖=1)
    (r : ℝ) (hf : ‖z-v i‖  ≤  r) :
    (k:ℝ)-(k:ℝ)^2*r  ≤  ∏ j∈univ.erase i, ‖z-v j‖ := by
  have hzu : ‖star (v i)*z‖=1 := by simp [hv,hz]
  have h := geom_lower _ hzu k
  rw [Fin.sum_univ_eq_sum_range,circle_ratio _ _ (hv i)] at h
  rw [site_profile (by omega) w hw v hv hinj hp i z]
  linarith [mul_le_mul_of_nonneg_left hf (sq_nonneg (k:ℝ))]

theorem clipped_profile {J : Type} [DecidableEq J] (S : Finset J) (p : J → ℝ) (e : ℝ)
    (he : 0 ≤ e) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 2) :
    (∏ j∈S, min 2 (p j+e))  ≤  (∏ j∈S,p j) + S.card*2^S.card*e ∧
    (∏ j∈S,p j) - S.card*2^S.card*e  ≤  ∏ j∈S, max 0 (p j-e) := by
  classical
  have hm (j : J) : p j  ≤  min 2 (p j+e) := le_min (hp j).2 (by linarith)
  have hM (j : J) : max 0 (p j-e)  ≤  p j := max_le (hp j).1 (by linarith)
  have hu := product_perturb S (fun j => min 2 (p j+e)) p e he
     (fun j _ => ⟨(hp j).1.trans (hm j),min_le_left _ _⟩)
     (fun j _=>hp j) (fun j _=>by rw [abs_of_nonneg (sub_nonneg.mpr (hm j))]; linarith [min_le_right 2 (p j+e)])
  have hl := product_perturb S (fun j => max 0 (p j-e)) p e he
     (fun j _ => ⟨le_max_left _ _,(hM j).trans (hp j).2⟩)
     (fun j _=>hp j) (fun j _=>by rw [abs_of_nonpos (sub_nonpos.mpr (hM j))]; linarith [le_max_right 0 (p j-e)])
  exact ⟨by linarith [(abs_le.mp hu).2], by linarith [(abs_le.mp hl).1]⟩

theorem near_distance_clipped (z w x : ℂ) (e : ℝ) (hz : ‖z‖=1) (hx : ‖x‖=1)
    (h : ‖x-w‖  ≤  e) : max 0 (‖z-w‖-e)  ≤  ‖z-x‖ ∧ ‖z-x‖  ≤  min 2 (‖z-w‖+e) := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub z x w
  have h2 := norm_sub_le_norm_sub_add_norm_sub z w x
  rw [norm_sub_rev w x] at h2
  exact ⟨max_le (norm_nonneg _) (by linarith),le_min (by simpa [hz,hx,one_add_one_eq_two] using norm_sub_le z x) (by linarith)⟩

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open OMA.S_mo_468040 MvPolynomial

/-- The edge indexing agrees with the registered lexicographic graph. -/
theorem ordered_edge_iff :
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  ∀ {k n : ℕ} (i j : Fin k) (a b : Fin n), (vertex i a < vertex j b ∧ (completeMultipartite k n).Adj (vertex i a) (vertex j b)) ↔ i<j := by
  intro Vert vertex k n i j a b
  simp only [vertex,Vert,Prod.Lex.toLex_lt_toLex,completeMultipartite,SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h,hn,hne⟩
    change i≠j ∨ j≠i at hne
    rcases h with h|⟨h,_⟩
    · exact h
    · rcases hne with h'|h' <;> simp_all
  · intro hij
    exact ⟨Or.inl hij,fun he => hij.ne (congrArg (fun v : Vert k n => (ofLex v).1) he),Or.inl hij.ne⟩

theorem prod_vertices :
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  ∀ {k n : ℕ} {M : Type} [CommMonoid M] (f : Vert k n → M), (∏ v,f v) = ∏ i, ∏ a,f (vertex i a) := by
  intro Vert vertex k n M inst_2 f
  have hh := (toLex : Fin k × Fin n ≃ Vert k n).prod_comp f
  simpa [Fintype.prod_prod_type,vertex] using hh.symm

theorem prod_regEdges :
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  ∀ {k n : ℕ} {M : Type} [CommMonoid M] (f : Vert k n → Vert k n → M), (∏ e∈regEdges k n,f e.1 e.2) =
       ∏ i,∏ j∈Finset.Ioi i,∏ a,∏ b,f (vertex i a) (vertex j b) := by
  intro Vert vertex regEdges k n M inst_2 f
  have ordered_edge_iff : ∀ {k n : ℕ} (i j : Fin k) (a b : Fin n), (vertex i a < vertex j b ∧ (completeMultipartite k n).Adj (vertex i a) (vertex j b)) ↔ i<j := @MO468040Certificate.ordered_edge_iff
  have prod_vertices : ∀ {k n : ℕ} {M : Type} [CommMonoid M] (f : Vert k n → M), (∏ v,f v) = ∏ i, ∏ a,f (vertex i a) := @MO468040Certificate.prod_vertices
  classical
  unfold regEdges
  rw [Finset.prod_filter,Fintype.prod_prod_type]
  rw [prod_vertices]
  apply Finset.prod_congr rfl
  intro i _
  change (∏ a,∏ y:Vert k n,if vertex i a < y ∧ (completeMultipartite k n).Adj (vertex i a) y
     then f (vertex i a) y else 1) = _
  simp_rw [prod_vertices (k:=k) (n:=n) (fun y => if _ then _ else _),ordered_edge_iff]
  rw [Finset.prod_comm,←Finset.filter_lt_eq_Ioi (a:=i),Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : i<j <;> simp [h]

theorem card_regEdges :
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  ∀ (k m : ℕ), (regEdges k (2*m)).card = (k*(2*m))*((k-1)*m) := by
  intro Vert vertex regEdges k m
  have prod_regEdges : ∀ {k n : ℕ} {M : Type} [CommMonoid M] (f : Vert k n → Vert k n → M), (∏ e∈regEdges k n,f e.1 e.2) =
         ∏ i,∏ j∈Finset.Ioi i,∏ a,∏ b,f (vertex i a) (vertex j b) := @MO468040Certificate.prod_regEdges
  have h := prod_regEdges (k:=k) (n:=2*m) (fun _ _ => Multiplicative.ofAdd (1:ℕ))
  apply_fun Multiplicative.toAdd at h
  simp only [toAdd_prod,toAdd_ofAdd,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  have hh := pair_degrees (k:=k) (fun _ => Multiplicative.ofAdd (1:ℕ))
  apply_fun Multiplicative.toAdd at hh
  simp only [toAdd_prod,toAdd_mul,toAdd_ofAdd,
      toAdd_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hh
  rw [h]
  calc _ = (∑ i : Fin k,(Finset.Ioi i).card*(1+1))*(2*m*m) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl;intro i _; ring
       _ = _ := by rw [hh];ring

theorem rooted_threshold :
  let flat {V : Type} [Fintype V] (d : ℕ) : V →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun _ => d)
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  ∀ {k m : ℕ} (hk : 1<k) (hm : 0 < m) (h : (graphPolynomial (completeMultipartite k (2*m))).coeff (flat ((k-1)*m)) ≠ 0), alonTarsi (completeMultipartite k (2*m))=(k-1)*(2*m)/2+1 := by
  intro flat Vert regEdges k m hk hm h
  have threshold_of_flat : ∀ {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] (P : MvPolynomial V ℤ) (d : ℕ) (hdeg : P.IsHomogeneous (Fintype.card V*d)) (hf : P.coeff (flat d) ≠ 0), sInf {m : ℕ | ∃ s ∈ P.support, ∀ v, s v < m} = d+1 := @MO468040Certificate.threshold_of_flat
  have card_regEdges : ∀ (k m : ℕ), (regEdges k (2*m)).card = (k*(2*m))*((k-1)*m) := @MO468040Certificate.card_regEdges
  letI : NeZero k := ⟨by omega⟩
  letI : NeZero (2*m) := ⟨by omega⟩
  have hdeg := graph_homogeneous (regEdges k (2*m))
  rw [card_regEdges] at hdeg
  have hcard : Fintype.card (Vert k (2*m))=k*(2*m) := Fintype.card_prod _ _ |>.trans (by simp)
  change sInf {s : ℕ | ∃ t∈(graphPolynomial (completeMultipartite k (2*m))).support,∀ v,t v<s} = _
  rw [threshold_of_flat _ ((k-1)*m) (by rw [hcard]; exact hdeg) h]
  congr 1
  rw [show (k-1)*(2*m)=((k-1)*m)*2 by ring,Nat.mul_div_cancel _ (by decide)]

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Complex Finset

theorem others_count :
  let Others {k : ℕ} (i : Fin k) := ↥((Finset.univ : Finset (Fin k)).erase i)
  ∀ {k : ℕ} (i : Fin k), Fintype.card (Others i)=k-1 := by
  intro Others k i
  simp [Others,Finset.card_erase_of_mem]

theorem rogues_count :
  let Rogues {J : Type} {n : ℕ} (S : J → Finset (Fin n)) :=
    (j : J) × ↥((S j)ᶜ)
  ∀ {J : Type} [Fintype J] {n b : ℕ} (S : J → Finset (Fin n)) (hb : ∀ j, (S j).card = b), Fintype.card (Rogues S) = Fintype.card J*(n-b) := by
  intro Rogues J inst_1 n b S hb
  classical
  simp [Rogues,Fintype.card_sigma,Finset.card_compl,hb]

theorem split_site :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let rogueProduct {P : ℕ} {H : Type} [Fintype H] (v : H → Fin (P+1)) (u : Fin (P+1)) : ℝ :=
      ∏ h, ‖circleGrid (P+1) u.val - circleGrid (P+1) (v h).val‖
  let Others {k : ℕ} (i : Fin k) := ↥((Finset.univ : Finset (Fin k)).erase i)
  let Rogues {J : Type} {n : ℕ} (S : J → Finset (Fin n)) :=
    (j : J) × ↥((S j)ᶜ)
  let selectedWeight {k n P : ℕ} (i : Fin k) (v : Fin k → Fin n → Fin (P+1))
      (S : Others i → Finset (Fin n)) (u : Fin (P+1)) : ℝ :=
      ∏ j : Others i, ∏ a ∈ S j, ‖circleGrid (P+1) u.val - circleGrid (P+1) (v j.val a).val‖
  let allSiteWeight {k n P : ℕ} (i : Fin k) (v : Fin k → Fin n → Fin (P+1))
      (u : Fin (P+1)) : ℝ :=
      ∏ j : Others i, ∏ a : Fin n, ‖circleGrid (P+1) u.val - circleGrid (P+1) (v j.val a).val‖
  ∀ {k n P : ℕ} (i : Fin k) (v : Fin k → Fin n → Fin (P+1)) (S : Others i → Finset (Fin n)) (u : Fin (P+1)), allSiteWeight i v u = selectedWeight i v S u *
        rogueProduct (fun h : Rogues S => v h.1.val h.2.val) u := by
  intro circleGrid rogueProduct Others Rogues selectedWeight allSiteWeight k n P i v S u
  classical
  unfold allSiteWeight selectedWeight rogueProduct
  rw [Fintype.prod_sigma,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [Finset.prod_coe_sort (S j)ᶜ (fun a : Fin n => ‖circleGrid (P+1) u.val - circleGrid (P+1) (v j.val a).val‖)]
  exact (Finset.prod_mul_prod_compl (S j) _).symm

theorem selected_bounds :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Others {k : ℕ} (i : Fin k) := ↥((Finset.univ : Finset (Fin k)).erase i)
  let selectedWeight {k n P : ℕ} (i : Fin k) (v : Fin k → Fin n → Fin (P+1))
      (S : Others i → Finset (Fin n)) (u : Fin (P+1)) : ℝ :=
      ∏ j : Others i, ∏ a ∈ S j, ‖circleGrid (P+1) u.val - circleGrid (P+1) (v j.val a).val‖
  ∀ {k n P : ℕ} (i : Fin k) (v : Fin k → Fin n → Fin (P+1)) (u : Fin (P+1)) (S : Others i → Finset (Fin n)) (b : ℕ) (hS : ∀ j,(S j).card=b) (w : Fin k → ℂ) (e : ℝ) (he : 0 ≤ e) (hcl : ∀ j : Others i, ∀ a∈S j, ‖circleGrid (P+1) (v j.val a).val - w j.val‖ ≤ e), let z := circleGrid (P+1) u.val
      (∏ j ∈ univ.erase i,max 0 (‖z-w j‖-e))^b ≤ selectedWeight i v S u ∧
      selectedWeight i v S u ≤ (∏ j ∈ univ.erase i,min 2 (‖z-w j‖+e))^b := by
  intro circleGrid Others selectedWeight k n P i v u S b hS w e he hcl
  have grid_norm : ∀ (L a : ℕ), ‖circleGrid L a‖ = 1 := @MO468040Certificate.grid_norm
  classical
  dsimp only
  rw [← Finset.prod_coe_sort (univ.erase i) (fun j=>max 0 (‖circleGrid (P+1) u.val-w j‖-e)),
      ← Finset.prod_coe_sort (univ.erase i) (fun j=>min 2 (‖circleGrid (P+1) u.val-w j‖+e))]
  exact selected_sites S b hS _ _ _ (fun j => le_max_left _ _)
     (fun j a ha => near_distance_clipped _ _ _ e (grid_norm _ _) (grid_norm _ _) (hcl j a ha))

end MO468040Certificate

namespace MO468040Certificate
open Classical

open Complex Finset

theorem graph_site_witness :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let rogueProduct {P : ℕ} {H : Type} [Fintype H] (v : H → Fin (P+1)) (u : Fin (P+1)) : ℝ :=
      ∏ h, ‖circleGrid (P+1) u.val - circleGrid (P+1) (v h).val‖
  let Others {k : ℕ} (i : Fin k) := ↥((Finset.univ : Finset (Fin k)).erase i)
  let Rogues {J : Type} {n : ℕ} (S : J → Finset (Fin n)) :=
    (j : J) × ↥((S j)ᶜ)
  let selectedWeight {k n P : ℕ} (i : Fin k) (v : Fin k → Fin n → Fin (P+1))
      (S : Others i → Finset (Fin n)) (u : Fin (P+1)) : ℝ :=
      ∏ j : Others i, ∏ a ∈ S j, ‖circleGrid (P+1) u.val - circleGrid (P+1) (v j.val a).val‖
  let allSiteWeight {k n P : ℕ} (i : Fin k) (v : Fin k → Fin n → Fin (P+1))
      (u : Fin (P+1)) : ℝ :=
      ∏ j : Others i, ∏ a : Fin n, ‖circleGrid (P+1) u.val - circleGrid (P+1) (v j.val a).val‖
  ∀ {k n P b : ℕ} (hk : 1<k) (i : Fin k) (v : Fin k → Fin n → Fin (P+1)) (S : Others i → Finset (Fin n)) (hS : ∀ j,(S j).card=b) (w : ℂ) (hw : IsPrimitiveRoot w k) (p : Fin k → ℂ) (hp : ∀ j,‖p j‖=1) (hi : Function.Injective p) (hpow : ∀ a b,(star (p a)*p b)^k=1) (c : Fin (P+1)) (hc : p i = circleGrid (P+1) c.val) (R r e A B : ℝ) (hR : 0 ≤ R) (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0 < B) (hcl : ∀ j : Others i, ∀ a∈S j, ‖circleGrid (P+1) (v j.val a).val - p j.val‖ ≤ e) (hu : (k:ℝ)-R^2/4+((k-1:ℕ):ℝ)*2^(k-1)*e ≤ A) (hl : B ≤ (k:ℝ)-(k:ℝ)^2*r-((k-1:ℕ):ℝ)*2^(k-1)*e) (D M m Q : ℕ) (hD : 0<D) (hM : M ≤ P+1) (hMD : M*D ≤ P+1) (hDr : 2*Real.pi/D ≤ r) (hm : 0 < m) (hmQ : P+1 ≤ Q*m) (hrem : m+(k-1)*(n-b) ≤ M), ∃ g : Fin (P+1), ∀ u : Fin (P+1), R ≤ ‖circleGrid (P+1) u.val-p i‖ →
         allSiteWeight i v u ≤ ((A/B)^b * 2^((k-1)*(n-b)*(Q+1)))*allSiteWeight i v g := by
  intro circleGrid rogueProduct Others Rogues selectedWeight allSiteWeight k n P b hk i v S hS w hw p hp hi hpow c hc R r e A B hR he hA hB hcl hu hl D M m Q hD hM hMD hDr hm hmQ hrem
  have grid_norm : ∀ (L a : ℕ), ‖circleGrid L a‖ = 1 := @MO468040Certificate.grid_norm
  have translated_inner_arc : ∀ (L D M : ℕ) (hL : 0<L) (hD : 0<D) (hM : M≤L) (hML : M*D ≤ L) (c : Fin L), ∃ S : Finset (Fin L), S.card = M ∧
          ∀ u∈S, ‖circleGrid L u.val - circleGrid L c.val‖ ≤ 2*Real.pi/D := @MO468040Certificate.translated_inner_arc
  have cell_witness : ∀ {P : ℕ} {H : Type} [Fintype H] (v : H → Fin (P+1)) (N : Fin (P+1) → ℝ) (bad : Set (Fin (P+1))) (inner : Finset (Fin (P+1))) (A B : ℝ) (hA : 0  ≤  A) (hB : 0 < B) (hN : ∀ x,0 ≤ N x) (b m Q : ℕ) (hm : 0 < m) (hmQ : P+1 ≤ Q*m) (hi : m+Fintype.card H ≤ inner.card) (hb : ∀ x∈bad,N x ≤ A^b) (hl : ∀ x∈inner,B^b ≤ N x), ∃ g∈inner, ∀ x∈bad, N x*rogueProduct v x  ≤ 
           ((A/B)^b*2^(Fintype.card H*(Q+1)))*(N g*rogueProduct v g) := @MO468040Certificate.cell_witness
  have others_count : ∀ {k : ℕ} (i : Fin k), Fintype.card (Others i)=k-1 := @MO468040Certificate.others_count
  have rogues_count : ∀ {J : Type} [Fintype J] {n b : ℕ} (S : J → Finset (Fin n)) (hb : ∀ j, (S j).card = b), Fintype.card (Rogues S) = Fintype.card J*(n-b) := @MO468040Certificate.rogues_count
  have split_site : ∀ {k n P : ℕ} (i : Fin k) (v : Fin k → Fin n → Fin (P+1)) (S : Others i → Finset (Fin n)) (u : Fin (P+1)), allSiteWeight i v u = selectedWeight i v S u *
          rogueProduct (fun h : Rogues S => v h.1.val h.2.val) u := @MO468040Certificate.split_site
  have selected_bounds : ∀ {k n P : ℕ} (i : Fin k) (v : Fin k → Fin n → Fin (P+1)) (u : Fin (P+1)) (S : Others i → Finset (Fin n)) (b : ℕ) (hS : ∀ j,(S j).card=b) (w : Fin k → ℂ) (e : ℝ) (he : 0 ≤ e) (hcl : ∀ j : Others i, ∀ a∈S j, ‖circleGrid (P+1) (v j.val a).val - w j.val‖ ≤ e), let z := circleGrid (P+1) u.val
        (∏ j ∈ univ.erase i,max 0 (‖z-w j‖-e))^b ≤ selectedWeight i v S u ∧
        selectedWeight i v S u ≤ (∏ j ∈ univ.erase i,min 2 (‖z-w j‖+e))^b := @MO468040Certificate.selected_bounds
  classical
  obtain ⟨J,hJ,hnear⟩ := translated_inner_arc (P+1) D M (by omega) hD hM hMD c
  let bad : Set (Fin (P+1)) := {u | R ≤ ‖circleGrid (P+1) u.val-p i‖}
  let N := selectedWeight i v S
  let f : Rogues S → Fin (P+1) := fun h => v h.1.val h.2.val
  have hcH : Fintype.card (Rogues S) = (k-1)*(n-b) := by rw [rogues_count _ hS,others_count]
  have hnn (u : Fin (P+1)) : 0 ≤ N u := by
    exact prod_nonneg fun j _ => prod_nonneg fun a _ => norm_nonneg _
  have pert (u : Fin (P+1)) := clipped_profile (univ.erase i)
        (fun j => ‖circleGrid (P+1) u.val-p j‖) e he (fun j => ⟨norm_nonneg _,by
          simpa [grid_norm,hp,one_add_one_eq_two] using norm_sub_le (circleGrid (P+1) u.val) (p j)⟩)
  have hcard : (univ.erase i).card=k-1 := by simp
  have hub (u : Fin (P+1)) (h : u∈bad) : N u ≤ A^b := by
    have hP := (pert u).1
    rw [hcard] at hP
    have hG := profile_outer hk w hw p hp hi hpow i _ (grid_norm _ _) R hR h
    have hclip : (∏ j∈univ.erase i, min 2 (‖circleGrid (P+1) u.val-p j‖+e)) ≤ A := by linarith
    apply (selected_bounds i v u S b hS p e he hcl).2.trans
    apply pow_le_pow_left₀ _ hclip
    exact prod_nonneg fun j _ => le_min (by norm_num) (add_nonneg (norm_nonneg _) he)
  have hlb (u : Fin (P+1)) (h : u∈J) : B^b ≤ N u := by
    have hP := (pert u).2
    rw [hcard] at hP
    have hur : ‖circleGrid (P+1) u.val-p i‖ ≤ r := by rw [hc]; exact (hnear u h).trans hDr
    have hG := profile_inner hk w hw p hp hi hpow i _ (grid_norm _ _) r hur
    have hclip : B ≤ ∏ j∈univ.erase i, max 0 (‖circleGrid (P+1) u.val-p j‖-e) := by linarith
    exact (pow_le_pow_left₀ hB.le hclip _).trans (selected_bounds i v u S b hS p e he hcl).1
  obtain ⟨g,hg,hwork⟩ := cell_witness f N bad J A B hA hB hnn b m Q hm hmQ
      (by rwa [hcH,hJ]) hub hlb
  refine ⟨g,?_⟩
  intro u hu'
  have hresult := hwork u hu'
  rw [hcH] at hresult
  simpa only [split_site i v S] using hresult

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Complex Polynomial

/-- Regular-polygon frames and total number of candidate frames. -/
theorem frame_count :
  let Frame (k L : ℕ) := Fin L × (Fin k → Fin k)
  ∀ (k L : ℕ), Fintype.card (Frame k L) = L*k^k := by
  intro Frame k L
  simp [Frame,Fintype.card_fun]

theorem grid_step :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  ∀ {k q L : ℕ} (hq : 0<q) (hL : 0<L) (he : L=k*q), IsPrimitiveRoot ((circleGrid L 1)^q) k := by
  intro circleGrid k q L hq hL he
  have grid_primitive : ∀ {L : ℕ} (hL : 0<L), IsPrimitiveRoot (circleGrid L 1) L := @MO468040Certificate.grid_primitive
  have h := (grid_primitive hL).pow_of_dvd hq.ne' (show q∣L by rw [he]; exact dvd_mul_left _ _)
  simpa [he,Nat.mul_div_cancel _ hq] using h

theorem frame_grid :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Frame (k L : ℕ) := Fin L × (Fin k → Fin k)
  let points {k L : ℕ} (w : ℂ) (b : Frame k L) (i : Fin k) : ℂ :=
      circleGrid L b.1.val*w^(b.2 i).val
  ∀ {k q L : ℕ} (hL : 0<L) (b : Frame k L) (i : Fin k), ∃ e : Fin L, points ((circleGrid L 1)^q) b i = circleGrid L e.val := by
  intro circleGrid Frame points k q L hL b i
  have grid_add : ∀ (L a b : ℕ), circleGrid L (a+b) = circleGrid L a * circleGrid L b := @MO468040Certificate.grid_add
  have grid_period : ∀ (L : ℕ) (hL : 0<L) (a : ℕ), circleGrid L (a%L) = circleGrid L a := @MO468040Certificate.grid_period
  have grid_pow : ∀ (L a : ℕ), (circleGrid L 1)^a = circleGrid L a := @MO468040Certificate.grid_pow
  let u := b.1.val+q*(b.2 i).val
  refine ⟨⟨u%L,Nat.mod_lt _ hL⟩,?_⟩
  change circleGrid L b.1.val * (((circleGrid L 1)^q)^(b.2 i).val) = circleGrid L (u%L)
  rw [←pow_mul,grid_pow,←grid_add,grid_period L hL]

theorem encode_frame :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Frame (k L : ℕ) := Fin L × (Fin k → Fin k)
  let points {k L : ℕ} (w : ℂ) (b : Frame k L) (i : Fin k) : ℂ :=
      circleGrid L b.1.val*w^(b.2 i).val
  ∀ {k L : ℕ} (hk : 0<k) (w : ℂ) (hw : IsPrimitiveRoot w k) (a : Fin L) (u : Fin k → ℂ) (hin : Function.Injective u) (hu : ∀ i,u i∈Polynomial.nthRootsFinset k 1), ∃ b : Frame k L, b.1=a ∧ Function.Injective b.2 ∧ ∀ i,points w b i=circleGrid L a.val*u i := by
  intro circleGrid Frame points k L hk w hw a u hin hu
  classical
  letI : NeZero k := ⟨hk.ne'⟩
  have h (i) : ∃ j : Fin k,w^j.val=u i := by
    obtain ⟨j,hj,he⟩ := hw.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hk 1).1 (hu i))
    exact ⟨⟨j,hj⟩,he⟩
  choose f hf using h
  refine ⟨(a,f),rfl,?_,fun i=>by simp [points,hf]⟩
  intro i j e; change f i=f j at e; exact hin (by rw [←hf i,←hf j,e])

theorem frame_unit :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Frame (k L : ℕ) := Fin L × (Fin k → Fin k)
  let points {k L : ℕ} (w : ℂ) (b : Frame k L) (i : Fin k) : ℂ :=
      circleGrid L b.1.val*w^(b.2 i).val
  ∀ {k L : ℕ} (hk : 0<k) (w : ℂ) (hw : IsPrimitiveRoot w k) (b : Frame k L), ∀ i,‖points w b i‖=1 := by
  intro circleGrid Frame points k L hk w hw b
  have grid_norm : ∀ (L a : ℕ), ‖circleGrid L a‖ = 1 := @MO468040Certificate.grid_norm
  intro i; simp [points,grid_norm,hw.norm'_eq_one hk.ne']

theorem frame_inj :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Frame (k L : ℕ) := Fin L × (Fin k → Fin k)
  let points {k L : ℕ} (w : ℂ) (b : Frame k L) (i : Fin k) : ℂ :=
      circleGrid L b.1.val*w^(b.2 i).val
  ∀ {k L : ℕ} (w : ℂ) (hw : IsPrimitiveRoot w k) (b : Frame k L) (hb : Function.Injective b.2), Function.Injective (points w b) := by
  intro circleGrid Frame points k L w hw b hb
  have grid_norm : ∀ (L a : ℕ), ‖circleGrid L a‖ = 1 := @MO468040Certificate.grid_norm
  intro i j h
  have h0 : circleGrid L b.1.val ≠ 0 := fun e=>by have hh:=grid_norm L b.1.val;simpa [e] using hh
  apply hb
  apply Fin.ext
  exact hw.pow_inj (b.2 i).isLt (b.2 j).isLt (mul_left_cancel₀ h0 h)

theorem frame_power :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Frame (k L : ℕ) := Fin L × (Fin k → Fin k)
  let points {k L : ℕ} (w : ℂ) (b : Frame k L) (i : Fin k) : ℂ :=
      circleGrid L b.1.val*w^(b.2 i).val
  ∀ {k L : ℕ} (w : ℂ) (hw : IsPrimitiveRoot w k) (b : Frame k L), ∀ i j, (star (points w b i)*points w b j)^k=1 := by
  intro circleGrid Frame points k L w hw b
  have grid_norm : ∀ (L a : ℕ), ‖circleGrid L a‖ = 1 := @MO468040Certificate.grid_norm
  intro i j
  have hp (i : Fin k) : (w^(b.2 i).val)^k=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hw.pow_eq_one,one_pow]
  have hva := circle_conj_self (circleGrid L b.1.val) (grid_norm _ _)
  have h : star (points w b i)*points w b j = star (w^(b.2 i).val)*w^(b.2 j).val := by
    unfold points;rw [star_mul]
    calc _ = (star (circleGrid L b.1.val)*circleGrid L b.1.val)*(star (w^(b.2 i).val)*w^(b.2 j).val) := by ring
         _ = _ := by rw [hva,one_mul]
  rw [h,mul_pow,←star_pow,hp,hp,star_one,mul_one]

theorem frame_spacing :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Frame (k L : ℕ) := Fin L × (Fin k → Fin k)
  let points {k L : ℕ} (w : ℂ) (b : Frame k L) (i : Fin k) : ℂ :=
      circleGrid L b.1.val*w^(b.2 i).val
  ∀ {k L : ℕ} (hk : 1<k) (w : ℂ) (hw : IsPrimitiveRoot w k) (b : Frame k L) (hb : Function.Injective b.2) (i j : Fin k) (hij : i≠j), 1/(k:ℝ) ≤ ‖points w b i-points w b j‖ := by
  intro circleGrid Frame points k L hk w hw b hb i j hij
  have frame_unit : ∀ {k L : ℕ} (hk : 0<k) (w : ℂ) (hw : IsPrimitiveRoot w k) (b : Frame k L), ∀ i,‖points w b i‖=1 := @MO468040Certificate.frame_unit
  have frame_inj : ∀ {k L : ℕ} (w : ℂ) (hw : IsPrimitiveRoot w k) (b : Frame k L) (hb : Function.Injective b.2), Function.Injective (points w b) := @MO468040Certificate.frame_inj
  have frame_power : ∀ {k L : ℕ} (w : ℂ) (hw : IsPrimitiveRoot w k) (b : Frame k L), ∀ i j, (star (points w b i)*points w b j)^k=1 := @MO468040Certificate.frame_power
  let v := points w b
  have hk0 : 0<k := by omega
  have hk' : (0:ℝ)<k := by exact_mod_cast hk0
  have hu : ∀ i,‖v i‖=1 := frame_unit hk0 w hw b
  let t := star (v j)*v i
  have h1 : ‖t‖=1 := by simp [t,hu]
  have hn : t≠1 := by
    intro ht
    have h0 : star (v j) ≠ 0 := by intro e; have hh:=congrArg (fun x:ℂ=>‖x‖) e;simpa [hu] using hh
    exact hij (frame_inj w hw b hb (mul_left_cancel₀ h0 (ht.trans (circle_conj_self _ (hu j)).symm)))
  have hsum := geom_sum_mul t k
  rw [show t^k=1 by exact frame_power w hw b j i,sub_self,mul_eq_zero] at hsum
  have hg := geom_lower t h1 k
  rw [Fin.sum_univ_eq_sum_range,hsum.resolve_right (sub_ne_zero.mpr hn),norm_zero,zero_add] at hg
  change (k:ℝ) ≤ (k:ℝ)^2*‖star (v j)*v i-1‖ at hg
  rw [circle_ratio _ _ (hu j)] at hg
  apply (div_le_iff₀ hk').mpr
  by_contra! h
  have hh := mul_lt_mul_of_pos_left h hk'
  nlinarith

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Finset OMA.S_mo_468040

theorem collapse_left {U V M : Type} [Fintype U] [Fintype V] [DecidableEq U] [CommMonoid M]
    (F : U → V → M) (v : U) : (∏ u,∏ a, if u=v then F u a else 1) = ∏ a, F v a := by
  classical
  have h (u : U) : (∏ a, if u=v then F u a else 1) = if u=v then ∏ a,F v a else 1 := by
    by_cases he : u=v <;> simp [he]
  simp_rw [h]; simp

theorem graph_incident {V M : Type} [Fintype V] [LinearOrder V] [CommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (f : V → M) :
    (∏ e∈(Finset.univ : Finset (V×V)).filter (fun e=> e.1<e.2 ∧ G.Adj e.1 e.2),
      ((if e.1=v then f e.2 else 1)*(if e.2=v then f e.1 else 1))) =
      ∏ y,if G.Adj v y then f y else 1 := by
  classical
  rw [prod_filter,Fintype.prod_prod_type]
  let L := fun u w : V => if u<w ∧ G.Adj u w then f w else 1
  let R := fun u w : V => if u<w ∧ G.Adj u w then f u else 1
  change (∏ u,∏ w,if u<w ∧ G.Adj u w then
      (if u=v then f w else 1)*(if w=v then f u else 1) else 1) = _
  have hh (u w : V) : (if u<w ∧ G.Adj u w then
      (if u=v then f w else 1)*(if w=v then f u else 1) else 1) =
       (if u=v then L u w else 1)*(if w=v then R u w else 1) := by
    dsimp [L,R];split_ifs <;> simp_all
  simp_rw [hh,prod_mul_distrib]
  rw [collapse_left,Finset.prod_comm (f:=fun u w=>if w=v then R u w else 1),
      collapse_left (fun w u=>R u w) v,←prod_mul_distrib]
  apply prod_congr rfl
  intro u _
  dsimp [L,R]
  by_cases ha : G.Adj v u
  · have hn := ha.ne
    have ha' := ha.symm
    rcases lt_or_gt_of_ne hn with hl|hl
    · simp [ha,ha',hl,hl.asymm]
    · simp [ha,ha',hl,hl.asymm]
  · have ha' : ¬G.Adj u v := fun h => ha h.symm
    simp [ha,ha']

theorem part_adj :
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  ∀ {k n : ℕ} (i j : Fin k) (a b : Fin n), (completeMultipartite k n).Adj (vertex i a) (vertex j b) ↔ j ≠ i := by
  intro Vert vertex k n i j a b
  change (vertex i a ≠ vertex j b ∧ (i≠j ∨ j≠i)) ↔ j≠i
  constructor
  · rintro ⟨_,h|h⟩
    · exact h.symm
    · exact h
  · intro h;exact ⟨fun e => h (congrArg (fun x : Vert k n => (ofLex x).1) e.symm), Or.inr h⟩

theorem weight_one_site :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  let Others {k : ℕ} (i : Fin k) := ↥((Finset.univ : Finset (Fin k)).erase i)
  let allSiteWeight {k n P : ℕ} (i : Fin k) (v : Fin k → Fin n → Fin (P+1))
      (u : Fin (P+1)) : ℝ :=
      ∏ j : Others i, ∏ a : Fin n, ‖circleGrid (P+1) u.val - circleGrid (P+1) (v j.val a).val‖
  let rawW {k n P : ℕ} (x : Vert k n → Fin (P+1)) : ℝ :=
      ∏ e∈regEdges k n, ‖circleGrid (P+1) (x e.1).val-circleGrid (P+1) (x e.2).val‖
  let fixedW {k n P : ℕ} (x : Vert k n → Fin (P+1)) (v : Vert k n) : ℝ :=
      ∏ e∈regEdges k n, if e.1=v ∨ e.2=v then 1 else
          ‖circleGrid (P+1) (x e.1).val-circleGrid (P+1) (x e.2).val‖
  ∀ {k n P : ℕ} (x : Vert k n → Fin (P+1)) (i : Fin k) (a : Fin n) (u : Fin (P+1)), rawW (Function.update x (vertex i a) u) =
         fixedW x (vertex i a) * allSiteWeight i (fun j b=>x (vertex j b)) u := by
  intro circleGrid Vert vertex regEdges Others allSiteWeight rawW fixedW k n P x i a u
  have prod_vertices : ∀ {k n : ℕ} {M : Type} [CommMonoid M] (f : Vert k n → M), (∏ v,f v) = ∏ i, ∏ a,f (vertex i a) := @MO468040Certificate.prod_vertices
  have part_adj : ∀ {k n : ℕ} (i j : Fin k) (a b : Fin n), (completeMultipartite k n).Adj (vertex i a) (vertex j b) ↔ j ≠ i := @MO468040Certificate.part_adj
  classical
  let v := vertex i a
  let f := fun t : Vert k n => ‖circleGrid (P+1) u.val-circleGrid (P+1) (x t).val‖
  have hI : (∏ e∈regEdges k n, ((if e.1=v then f e.2 else 1)*(if e.2=v then f e.1 else 1))) =
       allSiteWeight i (fun j b=>x (vertex j b)) u := by
    dsimp only [regEdges];rw [graph_incident,prod_vertices]
    unfold allSiteWeight
    rw [prod_coe_sort (univ.erase i) (fun j => ∏ b, f (vertex j b))]
    change (∏ j,∏ b,if (completeMultipartite k n).Adj (vertex i a) (vertex j b) then f (vertex j b) else 1) = _
    simp_rw [part_adj]
    have hh : univ.erase i = univ.filter (fun j : Fin k=>j≠i) := by ext;simp
    rw [hh,prod_filter]
    apply prod_congr rfl
    intro j _;by_cases e:j=i <;> simp [e]
  rw [←hI];dsimp only [fixedW,rawW];rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro e he
  have hne : e.1 ≠ e.2 := ((Finset.mem_filter.mp he).2.1).ne
  change ‖circleGrid (P+1) ((Function.update x v u) e.1).val - circleGrid (P+1) ((Function.update x v u) e.2).val‖ = _
  by_cases h1 : e.1=v <;> by_cases h2 : e.2=v
  · exact (hne (h1.trans h2.symm)).elim
  · simp [h1,h2,v,f] at *
  · simpa [h1,h2,v,f] using norm_sub_rev (circleGrid (P+1) (x e.1).val) (circleGrid (P+1) u.val)
  · simp [h1,h2,v,f]

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Finset

theorem conditioned_coordinate :
  let MOTuple (I A : Type) := I → A
  let mass {X : Type} [Fintype X] (w : X → ℝ) (s : Set X) : ℝ := by
    classical exact ∑ x : X, if x ∈ s then w x else 0
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] (W : (I→A) → ℝ) (s : Set (I→A)) (i : I) (q : ℝ) (hq : 0 ≤ q) (hn : ∀ x,0 ≤ W x) (hc : ∀ x, ∃ g : A,∀ u : A,Function.update x i u∈s →
        W (Function.update x i u) ≤ q*W (Function.update x i g)), mass W s ≤ ((Fintype.card A:ℝ)*q)*(∑ x,W x) := by
  intro MOTuple mass I A inst_1 inst_2 inst_3 inst_4 W s i q hq hn hc
  have sum_replace : ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (i : I) (f : MOTuple I A → ℝ), ∑ t, ∑ a : A, f (Function.update t i a) = (Fintype.card A : ℝ) * ∑ t, f t := @MO468040Certificate.sum_replace
  have fiber_bad : ∀ {I : Type} [Fintype I] (w : I → ℝ) (bad : Set I) (c : ℝ) (hc : 0 ≤ c) (hw : ∀ i, 0 ≤ w i) (good : I) (h : ∀ i ∈ bad, w i ≤ c*w good), mass w bad ≤ (Fintype.card I : ℝ)*c*(∑ i,w i) := @MO468040Certificate.fiber_bad
  classical
  let N : ℝ := Fintype.card A
  let f := fun x : I→A => if x∈s then W x else 0
  have hp : 0<N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have h (x : I→A) : (∑ u : A, f (Function.update x i u)) ≤
      (N*q)*(∑ u : A,W (Function.update x i u)) := by
    obtain ⟨g,hg⟩ := hc x
    exact fiber_bad (fun u : A=>W (Function.update x i u)) {u | Function.update x i u∈s} q hq
      (fun u=>hn _) g hg
  have htot := sum_le_sum (s:=Finset.univ) (fun x _ => h x)
  rw [sum_replace,←mul_sum, sum_replace] at htot
  change N * (∑ x,f x) ≤ N*q*(N*(∑ x,W x)) at htot
  change ∑ x,f x ≤ N*q*(∑ x,W x)
  exact (mul_le_mul_iff_right₀ hp).mp (by nlinarith only [htot])

theorem coarse_update :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  let Others {k : ℕ} (i : Fin k) := ↥((Finset.univ : Finset (Fin k)).erase i)
  let nearSet {k n L : ℕ} (x : Vert k n → Fin L) (p : Fin k → ℂ) (e : ℝ) (j : Fin k) :
      Finset (Fin n) :=
    Finset.univ.filter (fun a=> ‖circleGrid L (x (vertex j a)).val-p j‖ ≤ e)
  let coarseExcept {k n L : ℕ} (x : Vert k n → Fin L) (p : Fin k → ℂ) (e : ℝ) (b : ℕ) (i : Fin k) :=
      ∀ j : Others i,b ≤ (nearSet x p e j.val).card
  ∀ {k n L : ℕ} (x : Vert k n → Fin L) (p : Fin k → ℂ) (e : ℝ) (b : ℕ) (i : Fin k) (a : Fin n) (u : Fin L), coarseExcept (Function.update x (vertex i a) u) p e b i ↔ coarseExcept x p e b i := by
  intro circleGrid Vert vertex Others nearSet coarseExcept k n L x p e b i a u
  have h (j : Others i) : nearSet (Function.update x (vertex i a) u) p e j.val = nearSet x p e j.val := by
    have hji := (Finset.mem_erase.mp j.property).1
    ext t
    have hn : vertex j.val t ≠ vertex i a := fun hh=>hji (congrArg (fun v : Vert k n=>(ofLex v).1) hh)
    simp [nearSet,Function.update_of_ne hn]
  unfold coarseExcept; simp_rw [h]

theorem misfit_mass :
  let mass {X : Type} [Fintype X] (w : X → ℝ) (s : Set X) : ℝ := by
    classical exact ∑ x : X, if x ∈ s then w x else 0
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  let Others {k : ℕ} (i : Fin k) := ↥((Finset.univ : Finset (Fin k)).erase i)
  let allSiteWeight {k n P : ℕ} (i : Fin k) (v : Fin k → Fin n → Fin (P+1))
      (u : Fin (P+1)) : ℝ :=
      ∏ j : Others i, ∏ a : Fin n, ‖circleGrid (P+1) u.val - circleGrid (P+1) (v j.val a).val‖
  let rawW {k n P : ℕ} (x : Vert k n → Fin (P+1)) : ℝ :=
      ∏ e∈regEdges k n, ‖circleGrid (P+1) (x e.1).val-circleGrid (P+1) (x e.2).val‖
  let fixedW {k n P : ℕ} (x : Vert k n → Fin (P+1)) (v : Vert k n) : ℝ :=
      ∏ e∈regEdges k n, if e.1=v ∨ e.2=v then 1 else
          ‖circleGrid (P+1) (x e.1).val-circleGrid (P+1) (x e.2).val‖
  let nearSet {k n L : ℕ} (x : Vert k n → Fin L) (p : Fin k → ℂ) (e : ℝ) (j : Fin k) :
      Finset (Fin n) :=
    Finset.univ.filter (fun a=> ‖circleGrid L (x (vertex j a)).val-p j‖ ≤ e)
  let coarseExcept {k n L : ℕ} (x : Vert k n → Fin L) (p : Fin k → ℂ) (e : ℝ) (b : ℕ) (i : Fin k) :=
      ∀ j : Others i,b ≤ (nearSet x p e j.val).card
  let misfit {k n P : ℕ} (p : Fin k → ℂ) (e R : ℝ) (b : ℕ) (i : Fin k) (a : Fin n) :
      Set (Vert k n → Fin (P+1)) :=
      {x | coarseExcept x p e b i ∧ R ≤ ‖circleGrid (P+1) (x (vertex i a)).val-p i‖}
  ∀ {k n P b : ℕ} (hk : 1<k) (i : Fin k) (a : Fin n) (w : ℂ) (hw : IsPrimitiveRoot w k) (p : Fin k → ℂ) (hp : ∀ j,‖p j‖=1) (hi : Function.Injective p) (hpow : ∀ a b,(star (p a)*p b)^k=1) (c : Fin (P+1)) (hc : p i = circleGrid (P+1) c.val) (R r e A B : ℝ) (hR : 0 ≤ R) (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0 < B) (hu : (k:ℝ)-R^2/4+((k-1:ℕ):ℝ)*2^(k-1)*e ≤ A) (hl : B ≤ (k:ℝ)-(k:ℝ)^2*r-((k-1:ℕ):ℝ)*2^(k-1)*e) (D M m Q : ℕ) (hD : 0<D) (hM : M ≤ P+1) (hMD : M*D ≤ P+1) (hDr : 2*Real.pi/D ≤ r) (hm : 0 < m) (hmQ : P+1 ≤ Q*m) (hrem : m+(k-1)*(n-b) ≤ M), mass (rawW (P:=P)) (misfit p e R b i a) ≤
        ((P+1:ℕ):ℝ)*((A/B)^b*2^((k-1)*(n-b)*(Q+1)))*(∑ x : Vert k n→Fin (P+1),rawW x) := by
  intro mass circleGrid Vert vertex regEdges Others allSiteWeight rawW fixedW nearSet coarseExcept misfit k n P b hk i a w hw p hp hi hpow c hc R r e A B hR he hA hB hu hl D M m Q hD hM hMD hDr hm hmQ hrem
  have graph_site_witness : ∀ {k n P b : ℕ} (hk : 1<k) (i : Fin k) (v : Fin k → Fin n → Fin (P+1)) (S : Others i → Finset (Fin n)) (hS : ∀ j,(S j).card=b) (w : ℂ) (hw : IsPrimitiveRoot w k) (p : Fin k → ℂ) (hp : ∀ j,‖p j‖=1) (hi : Function.Injective p) (hpow : ∀ a b,(star (p a)*p b)^k=1) (c : Fin (P+1)) (hc : p i = circleGrid (P+1) c.val) (R r e A B : ℝ) (hR : 0 ≤ R) (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0 < B) (hcl : ∀ j : Others i, ∀ a∈S j, ‖circleGrid (P+1) (v j.val a).val - p j.val‖ ≤ e) (hu : (k:ℝ)-R^2/4+((k-1:ℕ):ℝ)*2^(k-1)*e ≤ A) (hl : B ≤ (k:ℝ)-(k:ℝ)^2*r-((k-1:ℕ):ℝ)*2^(k-1)*e) (D M m Q : ℕ) (hD : 0<D) (hM : M ≤ P+1) (hMD : M*D ≤ P+1) (hDr : 2*Real.pi/D ≤ r) (hm : 0 < m) (hmQ : P+1 ≤ Q*m) (hrem : m+(k-1)*(n-b) ≤ M), ∃ g : Fin (P+1), ∀ u : Fin (P+1), R ≤ ‖circleGrid (P+1) u.val-p i‖ →
           allSiteWeight i v u ≤ ((A/B)^b * 2^((k-1)*(n-b)*(Q+1)))*allSiteWeight i v g := @MO468040Certificate.graph_site_witness
  have weight_one_site : ∀ {k n P : ℕ} (x : Vert k n → Fin (P+1)) (i : Fin k) (a : Fin n) (u : Fin (P+1)), rawW (Function.update x (vertex i a) u) =
           fixedW x (vertex i a) * allSiteWeight i (fun j b=>x (vertex j b)) u := @MO468040Certificate.weight_one_site
  have conditioned_coordinate : ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] (W : (I→A) → ℝ) (s : Set (I→A)) (i : I) (q : ℝ) (hq : 0 ≤ q) (hn : ∀ x,0 ≤ W x) (hc : ∀ x, ∃ g : A,∀ u : A,Function.update x i u∈s →
            W (Function.update x i u) ≤ q*W (Function.update x i g)), mass W s ≤ ((Fintype.card A:ℝ)*q)*(∑ x,W x) := @MO468040Certificate.conditioned_coordinate
  have coarse_update : ∀ {k n L : ℕ} (x : Vert k n → Fin L) (p : Fin k → ℂ) (e : ℝ) (b : ℕ) (i : Fin k) (a : Fin n) (u : Fin L), coarseExcept (Function.update x (vertex i a) u) p e b i ↔ coarseExcept x p e b i := @MO468040Certificate.coarse_update
  classical
  let q : ℝ := (A/B)^b*2^((k-1)*(n-b)*(Q+1))
  have hcond : ∀ x : Vert k n→Fin (P+1), ∃ g : Fin (P+1), ∀ u : Fin (P+1),
      Function.update x (vertex i a) u ∈ misfit p e R b i a →
      rawW (Function.update x (vertex i a) u) ≤ q*rawW (Function.update x (vertex i a) g) := by
    intro x
    by_cases hcx : coarseExcept x p e b i
    · have hselect (j : Others i) := Finset.exists_subset_card_eq (hcx j)
      choose S hsub hS using hselect
      have hcl (j : Others i) (v : Fin n) (hv : v∈S j) :
          ‖circleGrid (P+1) (x (vertex j.val v)).val - p j.val‖ ≤ e :=
            (mem_filter.mp (hsub j hv)).2
      obtain ⟨g,hg⟩ := graph_site_witness hk i (fun j b=> x (vertex j b)) S hS w hw p hp hi hpow
          c hc R r e A B hR he hA hB hcl hu hl D M m Q hD hM hMD hDr hm hmQ hrem
      refine ⟨g,?_⟩
      intro u hm'
      have hout : R ≤ ‖circleGrid (P+1) u.val-p i‖ := by
        have hh := hm'.2
        simpa [Function.update_self] using hh
      rw [weight_one_site x i a u,weight_one_site x i a g]
      have hn : 0 ≤ fixedW x (vertex i a) := prod_nonneg fun e _=> by split_ifs <;> positivity
      have := mul_le_mul_of_nonneg_left (hg _ hout) hn
      dsimp [q]; linarith only [this]
    · refine ⟨0,?_⟩
      intro u hu'
      exact (hcx ((coarse_update _ _ _ _ _ _ _).mp hu'.1)).elim
  simpa [q] using conditioned_coordinate (rawW (k:=k) (n:=n) (P:=P)) (misfit p e R b i a)
      (vertex i a) q (by dsimp [q];positivity) (fun x => prod_nonneg fun _ _=>norm_nonneg _) hcond

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Complex Finset

theorem four_shuffle {A B S T M : Type} [Fintype A] [Fintype B] [Fintype S] [Fintype T]
    [CommMonoid M] (f : A → B → S → T → M) :
    (∏ a,∏ b,∏ s,∏ t, f a b s t) = ∏ s,∏ a,∏ t,∏ b,f a b s t := by
  calc _ = ∏ a,∏ s,∏ b,∏ t,f a b s t := by apply prod_congr rfl;intro a _;exact prod_comm
       _ = ∏ s,∏ a,∏ b,∏ t,f a b s t := prod_comm
       _ = _ := by apply prod_congr rfl;intro s _;apply prod_congr rfl;intro a _;exact prod_comm

theorem split_two {m : ℕ} {M : Type} [CommMonoid M] (f : Fin (2*m) → M) :
    (∏ i,f i) = ∏ s : Fin 2, ∏ a : Fin m, f (finProdFinEquiv (s,a)) := by
  have h := (finProdFinEquiv : Fin 2 × Fin m ≃ Fin (2*m)).prod_comp f
  simpa only [Fintype.prod_prod_type] using h.symm

theorem double_pair {m : ℕ} {M : Type} [CommMonoid M] (f : Fin (2*m) → Fin (2*m) → M) :
    (∏ a,∏ b,f a b) = ∏ a : Fin m,∏ b : Fin m,∏ s : Fin 2,∏ t : Fin 2,
      f (finProdFinEquiv (s,a)) (finProdFinEquiv (t,b)) := by
  rw [split_two (fun a=>∏ b,f a b)]
  simp_rw [split_two (fun b=>f _ b)]
  exact (four_shuffle (fun (a b : Fin m) (s t : Fin 2)=>
      f (finProdFinEquiv (s,a)) (finProdFinEquiv (t,b)))).symm

theorem pair_from_blocks :
  let block (x x' y y' : ℂ) : ℂ :=
      (x-y)*(x-y')*(x'-y)*(x'-y')/(x*x'*y*y')
  let pairQ (m : ℕ) (x y : Fin (2*m) → ℂ) : ℂ :=
    (∏ a, ∏ b, (x a-y b)) / ((∏ a, x a)^m*(∏ b, y b)^m)
  ∀ {m : ℕ} (x y : Fin (2*m)→ℂ), pairQ m x y = ∏ a : Fin m,∏ b : Fin m,block
        (x (finProdFinEquiv (0,a))) (x (finProdFinEquiv (1,a)))
        (y (finProdFinEquiv (0,b))) (y (finProdFinEquiv (1,b))) := by
  intro block pairQ m x y
  have factor_blocks : ∀ (m : ℕ) (x y : Fin 2 → Fin m → ℂ), (∏ a, ∏ b, block (x 0 a) (x 1 a) (y 0 b) (y 1 b)) =
          (∏ a, ∏ b, ∏ s : Fin 2, ∏ t : Fin 2, (x s a-y t b)) /
          ((∏ a, (x 0 a*x 1 a))^m*(∏ b, (y 0 b*y 1 b))^m) := @MO468040Certificate.factor_blocks
  rw [factor_blocks m (fun s a=>x (finProdFinEquiv (s,a))) (fun s b=>y (finProdFinEquiv (s,b)))]
  unfold pairQ
  rw [double_pair (fun i j => x i-y j),split_two x,split_two y]
  simp [Fin.prod_univ_two,Finset.prod_mul_distrib]

theorem separated_pair :
  let block (x x' y y' : ℂ) : ℂ :=
      (x-y)*(x-y')*(x'-y)*(x'-y')/(x*x'*y*y')
  let pairQ (m : ℕ) (x y : Fin (2*m) → ℂ) : ℂ :=
    (∏ a, ∏ b, (x a-y b)) / ((∏ a, x a)^m*(∏ b, y b)^m)
  let pairW (m : ℕ) (x y : Fin (2*m) → ℂ) : ℝ :=
    ∏ a, ∏ b, ‖x a-y b‖
  ∀ {m : ℕ} (x y : Fin (2*m)→ℂ) (p q : ℂ) (r : ℝ) (hx : ∀ i, ‖x i‖=1) (hy : ∀ i, ‖y i‖=1) (hxp : ∀ i,‖x i-p‖<r) (hyq : ∀ i,‖y i-q‖<r) (hs : 4*r ≤ ‖p-q‖), pairQ m x y = (pairW m x y : ℂ) := by
  intro block pairQ pairW m x y p q r hx hy hxp hyq hs
  have separated_block : ∀ (x x' y y' A B : ℂ) (r : ℝ) (hx : ‖x‖=1) (hx' : ‖x'‖=1) (hy : ‖y‖=1) (hy' : ‖y'‖=1) (hA : ‖x-A‖<r) (hA' : ‖x'-A‖<r) (hB : ‖y-B‖<r) (hB' : ‖y'-B‖<r) (hab : 4*r≤‖A-B‖), block x x' y y' = (‖x-y‖*‖x-y'‖*‖x'-y‖*‖x'-y'‖ : ℝ) := @MO468040Certificate.separated_block
  have pair_from_blocks : ∀ {m : ℕ} (x y : Fin (2*m)→ℂ), pairQ m x y = ∏ a : Fin m,∏ b : Fin m,block
          (x (finProdFinEquiv (0,a))) (x (finProdFinEquiv (1,a)))
          (y (finProdFinEquiv (0,b))) (y (finProdFinEquiv (1,b))) := @MO468040Certificate.pair_from_blocks
  rw [pair_from_blocks]
  unfold pairW
  rw [double_pair (fun i j=>‖x i-y j‖)]
  push_cast
  apply prod_congr rfl
  intro a _
  apply prod_congr rfl
  intro b _
  simp only [Fin.prod_univ_two]
  have h := separated_block _ _ _ _ p q r (hx _) (hx _) (hy _) (hy _)
      (hxp (finProdFinEquiv (0,a))) (hxp (finProdFinEquiv (1,a)))
      (hyq (finProdFinEquiv (0,b))) (hyq (finProdFinEquiv (1,b))) hs
  push_cast at h
  rw [h]; ring

theorem pair_norm :
  let pairQ (m : ℕ) (x y : Fin (2*m) → ℂ) : ℂ :=
    (∏ a, ∏ b, (x a-y b)) / ((∏ a, x a)^m*(∏ b, y b)^m)
  let pairW (m : ℕ) (x y : Fin (2*m) → ℂ) : ℝ :=
    ∏ a, ∏ b, ‖x a-y b‖
  ∀ {m : ℕ} (x y : Fin (2*m) → ℂ) (hx : ∀ i, ‖x i‖=1) (hy : ∀ i, ‖y i‖=1), ‖pairQ m x y‖ = pairW m x y := by
  intro pairQ pairW m x y hx hy
  simp [pairQ,pairW,norm_prod,hx,hy]

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Complex Finset OMA.S_mo_468040

theorem raw_eq_pairW :
  let pairW (m : ℕ) (x y : Fin (2*m) → ℂ) : ℝ :=
    ∏ a, ∏ b, ‖x a-y b‖
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  let rawW {k n P : ℕ} (x : Vert k n → Fin (P+1)) : ℝ :=
      ∏ e∈regEdges k n, ‖circleGrid (P+1) (x e.1).val-circleGrid (P+1) (x e.2).val‖
  let zArray {k n P : ℕ} (x : Vert k n → Fin (P+1)) (i : Fin k) (a : Fin n) :=
    circleGrid (P+1) (x (vertex i a)).val
  ∀ {k m P : ℕ} (x : Vert k (2*m)→Fin (P+1)), rawW x = ∏ i,∏ j∈Ioi i,pairW m (zArray x i) (zArray x j) := by
  intro pairW circleGrid Vert vertex regEdges rawW zArray k m P x
  have prod_regEdges : ∀ {k n : ℕ} {M : Type} [CommMonoid M] (f : Vert k n → Vert k n → M), (∏ e∈regEdges k n,f e.1 e.2) =
         ∏ i,∏ j∈Finset.Ioi i,∏ a,∏ b,f (vertex i a) (vertex j b) := @MO468040Certificate.prod_regEdges
  exact prod_regEdges (fun l v => ‖circleGrid (P+1) (x l).val-circleGrid (P+1) (x v).val‖)

theorem signed_norm :
  let pairQ (m : ℕ) (x y : Fin (2*m) → ℂ) : ℂ :=
    (∏ a, ∏ b, (x a-y b)) / ((∏ a, x a)^m*(∏ b, y b)^m)
  let pairW (m : ℕ) (x y : Fin (2*m) → ℂ) : ℝ :=
    ∏ a, ∏ b, ‖x a-y b‖
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  let rawW {k n P : ℕ} (x : Vert k n → Fin (P+1)) : ℝ :=
      ∏ e∈regEdges k n, ‖circleGrid (P+1) (x e.1).val-circleGrid (P+1) (x e.2).val‖
  let zArray {k n P : ℕ} (x : Vert k n → Fin (P+1)) (i : Fin k) (a : Fin n) :=
    circleGrid (P+1) (x (vertex i a)).val
  let signedQ {k m P : ℕ} (x : Vert k (2*m)→Fin (P+1)) : ℂ :=
      ∏ i,∏ j∈Finset.Ioi i,pairQ m (zArray x i) (zArray x j)
  ∀ {k m P : ℕ} (x : Vert k (2*m)→Fin (P+1)), ‖signedQ x‖=rawW x := by
  intro pairQ pairW circleGrid Vert vertex regEdges rawW zArray signedQ k m P x
  have grid_norm : ∀ (L a : ℕ), ‖circleGrid L a‖ = 1 := @MO468040Certificate.grid_norm
  have pair_norm : ∀ {m : ℕ} (x y : Fin (2*m) → ℂ) (hx : ∀ i, ‖x i‖=1) (hy : ∀ i, ‖y i‖=1), ‖pairQ m x y‖ = pairW m x y := @MO468040Certificate.pair_norm
  have raw_eq_pairW : ∀ {k m P : ℕ} (x : Vert k (2*m)→Fin (P+1)), rawW x = ∏ i,∏ j∈Ioi i,pairW m (zArray x i) (zArray x j) := @MO468040Certificate.raw_eq_pairW
  rw [raw_eq_pairW]; unfold signedQ; simp_rw [norm_prod]
  apply prod_congr rfl; intro i _
  apply prod_congr rfl; intro j _
  exact pair_norm _ _ (fun a=>grid_norm _ _) (fun b=>grid_norm _ _)

theorem signed_near :
  let pairQ (m : ℕ) (x y : Fin (2*m) → ℂ) : ℂ :=
    (∏ a, ∏ b, (x a-y b)) / ((∏ a, x a)^m*(∏ b, y b)^m)
  let pairW (m : ℕ) (x y : Fin (2*m) → ℂ) : ℝ :=
    ∏ a, ∏ b, ‖x a-y b‖
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  let rawW {k n P : ℕ} (x : Vert k n → Fin (P+1)) : ℝ :=
      ∏ e∈regEdges k n, ‖circleGrid (P+1) (x e.1).val-circleGrid (P+1) (x e.2).val‖
  let zArray {k n P : ℕ} (x : Vert k n → Fin (P+1)) (i : Fin k) (a : Fin n) :=
    circleGrid (P+1) (x (vertex i a)).val
  let signedQ {k m P : ℕ} (x : Vert k (2*m)→Fin (P+1)) : ℂ :=
      ∏ i,∏ j∈Finset.Ioi i,pairQ m (zArray x i) (zArray x j)
  ∀ {k m P : ℕ} (x : Vert k (2*m)→Fin (P+1)) (p : Fin k→ℂ) (R : ℝ) (hn : ∀ i a, ‖zArray x i a-p i‖<R) (hs : ∀ i j : Fin k,i<j → 4*R ≤ ‖p i-p j‖), signedQ x=(rawW x : ℂ) := by
  intro pairQ pairW circleGrid Vert vertex regEdges rawW zArray signedQ k m P x p R hn hs
  have grid_norm : ∀ (L a : ℕ), ‖circleGrid L a‖ = 1 := @MO468040Certificate.grid_norm
  have separated_pair : ∀ {m : ℕ} (x y : Fin (2*m)→ℂ) (p q : ℂ) (r : ℝ) (hx : ∀ i, ‖x i‖=1) (hy : ∀ i, ‖y i‖=1) (hxp : ∀ i,‖x i-p‖<r) (hyq : ∀ i,‖y i-q‖<r) (hs : 4*r ≤ ‖p-q‖), pairQ m x y = (pairW m x y : ℂ) := @MO468040Certificate.separated_pair
  have raw_eq_pairW : ∀ {k m P : ℕ} (x : Vert k (2*m)→Fin (P+1)), rawW x = ∏ i,∏ j∈Ioi i,pairW m (zArray x i) (zArray x j) := @MO468040Certificate.raw_eq_pairW
  rw [raw_eq_pairW]; unfold signedQ; push_cast
  apply prod_congr rfl; intro i _
  apply prod_congr rfl; intro j hj
  exact separated_pair _ _ _ _ R (fun a=>grid_norm _ _) (fun b=>grid_norm _ _) (hn i) (hn j) (hs i j (mem_Ioi.mp hj))

theorem grid_power_order :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  ∀ (P a : ℕ), circleGrid (P+1) a ^ (P+1) = 1 := by
  intro circleGrid P a
  have grid_primitive : ∀ {L : ℕ} (hL : 0<L), IsPrimitiveRoot (circleGrid L 1) L := @MO468040Certificate.grid_primitive
  have grid_pow : ∀ (L a : ℕ), (circleGrid L 1)^a = circleGrid L a := @MO468040Certificate.grid_pow
  rw [←grid_pow,←pow_mul,Nat.mul_comm,pow_mul,(grid_primitive (by omega : 0<P+1)).pow_eq_one,one_pow]

theorem weight_inverse :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  ∀ (P d a : ℕ) (h : d ≤ P+1), circleGrid (P+1) a ^ (P+1-d) = (circleGrid (P+1) a ^ d)⁻¹ := by
  intro circleGrid P d a h
  have grid_power_order : ∀ (P a : ℕ), circleGrid (P+1) a ^ (P+1) = 1 := @MO468040Certificate.grid_power_order
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_add,Nat.sub_add_cancel h,grid_power_order]

theorem signed_quadrand :
  let pairQ (m : ℕ) (x y : Fin (2*m) → ℂ) : ℂ :=
    (∏ a, ∏ b, (x a-y b)) / ((∏ a, x a)^m*(∏ b, y b)^m)
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  let zArray {k n P : ℕ} (x : Vert k n → Fin (P+1)) (i : Fin k) (a : Fin n) :=
    circleGrid (P+1) (x (vertex i a)).val
  let signedQ {k m P : ℕ} (x : Vert k (2*m)→Fin (P+1)) : ℂ :=
      ∏ i,∏ j∈Finset.Ioi i,pairQ m (zArray x i) (zArray x j)
  ∀ {k m P : ℕ} (x : Vert k (2*m)→Fin (P+1)) (hd : (k-1)*m ≤ P+1), signedQ x =
         (∏ e∈regEdges k (2*m),(circleGrid (P+1) (x e.1).val-circleGrid (P+1) (x e.2).val)) *
         ∏ v,circleGrid (P+1) (x v).val ^ (P+1-(k-1)*m) := by
  intro pairQ circleGrid Vert vertex regEdges zArray signedQ k m P x hd
  have prod_vertices : ∀ {k n : ℕ} {M : Type} [CommMonoid M] (f : Vert k n → M), (∏ v,f v) = ∏ i, ∏ a,f (vertex i a) := @MO468040Certificate.prod_vertices
  have prod_regEdges : ∀ {k n : ℕ} {M : Type} [CommMonoid M] (f : Vert k n → Vert k n → M), (∏ e∈regEdges k n,f e.1 e.2) =
         ∏ i,∏ j∈Finset.Ioi i,∏ a,∏ b,f (vertex i a) (vertex j b) := @MO468040Certificate.prod_regEdges
  have weight_inverse : ∀ (P d a : ℕ) (h : d ≤ P+1), circleGrid (P+1) a ^ (P+1-d) = (circleGrid (P+1) a ^ d)⁻¹ := @MO468040Certificate.weight_inverse
  let X := fun i : Fin k => ∏ a,zArray x i a
  rw [prod_regEdges (fun u v : Vert k (2*m) => circleGrid (P+1) (x u).val - circleGrid (P+1) (x v).val),
      prod_vertices (fun v : Vert k (2*m) => circleGrid (P+1) (x v).val ^ (P+1-(k-1)*m))]
  unfold signedQ pairQ
  simp_rw [prod_div_distrib]
  change (∏ i,∏ j∈Ioi i,∏ a,∏ b,(zArray x i a-zArray x j b)) /
      (∏ i,∏ j∈Ioi i,(X i)^m*(X j)^m) = _ * _
  rw [pair_degrees (fun i => (X i)^m),div_eq_mul_inv]
  congr 1
  simp_rw [weight_inverse _ _ _ hd,prod_inv_distrib,prod_pow]
  change (((∏ i,X i)^m)^(k-1))⁻¹ = ((∏ i,X i)^((k-1)*m))⁻¹
  rw [←pow_mul,Nat.mul_comm m]

theorem registered_quadrature :
  let pairQ (m : ℕ) (x y : Fin (2*m) → ℂ) : ℂ :=
    (∏ a, ∏ b, (x a-y b)) / ((∏ a, x a)^m*(∏ b, y b)^m)
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let flat {V : Type} [Fintype V] (d : ℕ) : V →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun _ => d)
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  let zArray {k n P : ℕ} (x : Vert k n → Fin (P+1)) (i : Fin k) (a : Fin n) :=
    circleGrid (P+1) (x (vertex i a)).val
  let signedQ {k m P : ℕ} (x : Vert k (2*m)→Fin (P+1)) : ℂ :=
      ∏ i,∏ j∈Finset.Ioi i,pairQ m (zArray x i) (zArray x j)
  ∀ {k m P : ℕ} (hEL : (regEdges k (2*m)).card < P+1) (hd : (k-1)*m < P+1), (∑ x : Vert k (2*m)→Fin (P+1),signedQ x) =
        ((((graphPolynomial (completeMultipartite k (2*m))).coeff (flat ((k-1)*m)) : ℤ):ℂ)) *
        ((P+1:ℕ):ℂ)^(Fintype.card (Vert k (2*m))) := by
  intro pairQ circleGrid flat Vert vertex regEdges zArray signedQ k m P hEL hd
  have grid_primitive : ∀ {L : ℕ} (hL : 0<L), IsPrimitiveRoot (circleGrid L 1) L := @MO468040Certificate.grid_primitive
  have grid_pow : ∀ (L a : ℕ), (circleGrid L 1)^a = circleGrid L a := @MO468040Certificate.grid_pow
  have flat_apply : ∀ {V : Type} [Fintype V] (d : ℕ) (v : V), flat d v = d := @MO468040Certificate.flat_apply
  have signed_quadrand : ∀ {k m P : ℕ} (x : Vert k (2*m)→Fin (P+1)) (hd : (k-1)*m ≤ P+1), signedQ x =
           (∏ e∈regEdges k (2*m),(circleGrid (P+1) (x e.1).val-circleGrid (P+1) (x e.2).val)) *
           ∏ v,circleGrid (P+1) (x v).val ^ (P+1-(k-1)*m) := @MO468040Certificate.signed_quadrand
  have h := graph_extract (regEdges k (2*m)) (P+1) hEL (circleGrid (P+1) 1)
       (grid_primitive (by omega)) (flat ((k-1)*m)) (fun _ => hd)
  simp only [grid_pow,flat_apply] at h
  simp_rw [signed_quadrand _ hd.le]
  exact h

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Complex Finset

theorem close_count {n : ℕ} (D : Fin n → ℝ) (r e : ℝ) (U : ℕ) (hre : r  ≤  e)
    (h : (∑ j, if r ≤ D j then (1:ℝ) else 0)  ≤  U) :
    n-U  ≤  (univ.filter (fun j=>D j ≤  e)).card := by
  classical
  have hb : ((univ.filter (fun j=>¬D j ≤ e)).card:ℝ)  ≤  U := by
    calc _ = ∑ j,if ¬D j ≤ e then (1:ℝ) else 0 := by simp only [Finset.sum_boole]
         _  ≤  ∑ j,if r ≤ D j then (1:ℝ) else 0 := by
             apply sum_le_sum;intro j _;split_ifs <;> norm_num <;> linarith
         _  ≤  _ := h
  have hn : (univ.filter (fun j=>¬D j ≤ e)).card  ≤  U := by exact_mod_cast hb
  have hh := Finset.card_filter_add_card_filter_not (s:=univ) (p:=fun j=>D j ≤ e)
  simp only [card_univ,Fintype.card_fin] at hh
  omega

theorem not_far_frame :
  let unitVandermonde {k : ℕ} (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
     fun a i => (z i)^a.val / (Real.sqrt k : ℝ)
  let goodTuple {k : ℕ} (d : ℝ) (z : Fin k → ℂ) : Prop :=
      Real.exp (-(d/k)^2) < ‖(unitVandermonde z).det‖^2
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  let Frame (k L : ℕ) := Fin L × (Fin k → Fin k)
  let points {k L : ℕ} (w : ℂ) (b : Frame k L) (i : Fin k) : ℂ :=
      circleGrid L b.1.val*w^(b.2 i).val
  let nearSet {k n L : ℕ} (x : Vert k n → Fin L) (p : Fin k → ℂ) (e : ℝ) (j : Fin k) :
      Finset (Fin n) :=
    Finset.univ.filter (fun a=> ‖circleGrid L (x (vertex j a)).val-p j‖ ≤ e)
  let badTs {k n P : ℕ} (d : ℝ) (x : Vert k n→Fin (P+1)) :
      Finset (Fin k→Fin n) := Finset.univ.filter fun t =>
        ¬goodTuple d (fun i => circleGrid (P+1) (x (vertex i (t i))).val)
  let isFar {k n P : ℕ} (a d : ℝ) (x : Vert k n→Fin (P+1)) : Prop :=
      a*(n:ℝ)^k  ≤  (badTs d x).card
  ∀ {k n P : ℕ} (hk : 1<k) (hn : 0<n) (w : ℂ) (hw : IsPrimitiveRoot w k) (x : Vert k n→Fin (P+1)) (d r e α : ℝ) (U : ℕ) (hd : 0 ≤ d) (hr : 0<r) (he : 2*d ≤ r^k) (hsep : d+(k:ℝ)^2*(2*r) ≤ k) (hRad : (2*(k:ℝ)+1)*r  ≤  e) (hU : U<n) (hα : ((k:ℝ)+1)*n*α  ≤  U) (hnf : ¬isFar α d x), ∃ F : Frame k (P+1), Function.Injective F.2 ∧
         ∀ i, n-U  ≤  (nearSet x (points w F) e i).card := by
  intro unitVandermonde goodTuple circleGrid Vert vertex Frame points nearSet badTs isFar k n P hk hn w hw x d r e α U hd hr he hsep hRad hU hα hnf
  have anchor_clusters : ∀ {k n : ℕ} (hk : 1<k) (hn : 0<n) (w : ℂ) (hw : IsPrimitiveRoot w k) (z : Fin k → Fin n → ℂ) (hz : ∀ i a, ‖z i a‖=1) (o : Fin k) (d r U : ℝ) (hd : 0≤d) (hr : 0<r) (he : 2*d≤r^k) (hsep : d+(k:ℝ)^2*(2*r)≤k) (hU : U<n) (f : (Fin k → Fin n) → ℝ) (hf : ∀ t, f t = (if goodTuple d (fun i => z i (t i)) then 0 else 1)) (hm : ((k:ℝ)+1)*n*(∑ t,f t)≤(n^k:ℕ)*U), ∃ t : Fin k → Fin n, ∃ u : Fin k → ℂ, Function.Injective u ∧
          (∀ i, u i ∈ Polynomial.nthRootsFinset k (1:ℂ)) ∧
          ∀ i, ∑ a : Fin n, (if  (2*(k:ℝ)+1)*r ≤ ‖z i a-z o (t o)*u i‖ then (1:ℝ) else 0) ≤ U := @MO468040Certificate.anchor_clusters
  have grid_norm : ∀ (L a : ℕ), ‖circleGrid L a‖ = 1 := @MO468040Certificate.grid_norm
  have encode_frame : ∀ {k L : ℕ} (hk : 0<k) (w : ℂ) (hw : IsPrimitiveRoot w k) (a : Fin L) (u : Fin k → ℂ) (hin : Function.Injective u) (hu : ∀ i,u i∈Polynomial.nthRootsFinset k 1), ∃ b : Frame k L, b.1=a ∧ Function.Injective b.2 ∧ ∀ i,points w b i=circleGrid L a.val*u i := @MO468040Certificate.encode_frame
  classical
  let z := fun i a => circleGrid (P+1) (x (vertex i a)).val
  let f := fun t : Fin k→Fin n => if goodTuple d (fun i => z i (t i)) then (0:ℝ) else 1
  have hcnt : ∑ t, f t = ((badTs d x).card:ℝ) := by
    change (∑ t : Fin k→Fin n, if goodTuple d _ then (0:ℝ) else 1)=_
    simp only [badTs,←Finset.sum_boole]
    apply sum_congr rfl;intro t _;dsimp [z];split_ifs <;> simp_all
  have hsmall : ((badTs d x).card:ℝ) < α*(n:ℝ)^k := lt_of_not_ge hnf
  have hmass : ((k:ℝ)+1)*n*(∑ t,f t)  ≤  (n^k:ℕ)*U := by
    rw [hcnt,Nat.cast_pow]
    calc _  ≤  ((k:ℝ)+1)*n*(α*(n:ℝ)^k) := by gcongr
         _ = ((k:ℝ)+1)*n*α*(n:ℝ)^k := by ring
         _  ≤  _ := by rw [mul_comm ((n:ℝ)^k)]; gcongr
  let o : Fin k := ⟨0,by omega⟩
  obtain ⟨t,u,hi,hm,hcounts⟩ := anchor_clusters hk hn w hw z (fun i a=>grid_norm _ _) o
    d r U hd hr he hsep (by exact_mod_cast hU) f (fun _=>rfl) hmass
  obtain ⟨F,_,hFi,hF⟩ := encode_frame (by omega) w hw (x (vertex o (t o))) u hi hm
  refine ⟨F,hFi,?_⟩
  intro i
  unfold nearSet
  apply close_count _ _ _ U hRad
  rw [hF i]
  exact hcounts i

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Complex Finset

theorem raw_nonneg :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  let rawW {k n P : ℕ} (x : Vert k n → Fin (P+1)) : ℝ :=
      ∏ e∈regEdges k n, ‖circleGrid (P+1) (x e.1).val-circleGrid (P+1) (x e.2).val‖
  ∀ {k n P : ℕ} (x : Vert k n→Fin (P+1)), 0 ≤ rawW x := by
  intro circleGrid Vert regEdges rawW k n P x
  exact prod_nonneg fun _ _ => norm_nonneg _

theorem raw_reverse :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  let rawW {k n P : ℕ} (x : Vert k n → Fin (P+1)) : ℝ :=
      ∏ e∈regEdges k n, ‖circleGrid (P+1) (x e.1).val-circleGrid (P+1) (x e.2).val‖
  let zArray {k n P : ℕ} (x : Vert k n → Fin (P+1)) (i : Fin k) (a : Fin n) :=
    circleGrid (P+1) (x (vertex i a)).val
  ∀ {k n P : ℕ} (x : Vert k n→Fin (P+1)), rawW x = ∏ i,∏ j∈Ioi i,∏ a,∏ b, ‖zArray x j b - zArray x i a‖ := by
  intro circleGrid Vert vertex regEdges rawW zArray k n P x
  have prod_regEdges : ∀ {k n : ℕ} {M : Type} [CommMonoid M] (f : Vert k n → Vert k n → M), (∏ e∈regEdges k n,f e.1 e.2) =
         ∏ i,∏ j∈Finset.Ioi i,∏ a,∏ b,f (vertex i a) (vertex j b) := @MO468040Certificate.prod_regEdges
  unfold rawW
  rw [prod_regEdges (fun v u : Vert k n => ‖circleGrid (P+1) (x v).val-circleGrid (P+1) (x u).val‖)]
  apply prod_congr rfl;intro i _;apply prod_congr rfl;intro j _;apply prod_congr rfl;intro a _
  apply prod_congr rfl;intro b _;exact norm_sub_rev _ _

theorem regular_weight :
  let unitVandermonde {k : ℕ} (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
     fun a i => (z i)^a.val / (Real.sqrt k : ℝ)
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  let rawW {k n P : ℕ} (x : Vert k n → Fin (P+1)) : ℝ :=
      ∏ e∈regEdges k n, ‖circleGrid (P+1) (x e.1).val-circleGrid (P+1) (x e.2).val‖
  let zArray {k n P : ℕ} (x : Vert k n → Fin (P+1)) (i : Fin k) (a : Fin n) :=
    circleGrid (P+1) (x (vertex i a)).val
  let scale (k n : ℕ) : ℝ := ((Real.sqrt k)⁻¹^k)^(n^2)
  ∀ {k n P : ℕ} (hk : 0<k) (x : Vert k n→Fin (P+1)) (c : Fin k→ℂ) (h : ∀ i a,zArray x i a=c i) (hu : ∀ i,‖c i‖=1) (hi : Function.Injective c) (hp : ∀ i j,(star (c i)*c j)^k=1), scale k n*rawW x = 1 := by
  intro unitVandermonde circleGrid Vert vertex regEdges rawW zArray scale k n P hk x c h hu hi hp
  have uv_det : ∀ {k : ℕ} (z : Fin k → ℂ), ‖(unitVandermonde z).det‖ = (Real.sqrt k)⁻¹ ^ k *
           ∏ i, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ := @MO468040Certificate.uv_det
  have regular_uv : ∀ {k : ℕ} (hk : 0<k) (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖=1) (hinj : Function.Injective z) (hp : ∀ i j, (star (z i)*z j)^k=1), ‖(unitVandermonde z).det‖ = 1 := @MO468040Certificate.regular_uv
  have raw_reverse : ∀ {k n P : ℕ} (x : Vert k n→Fin (P+1)), rawW x = ∏ i,∏ j∈Ioi i,∏ a,∏ b, ‖zArray x j b - zArray x i a‖ := @MO468040Certificate.raw_reverse
  rw [raw_reverse];simp_rw [h]
  simp only [prod_const,card_univ,Fintype.card_fin,←pow_mul,prod_pow]
  unfold scale
  rw [sq,←mul_pow,←uv_det,regular_uv hk c hu hi hp,one_pow]

theorem lower_mass :
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  let Frame (k L : ℕ) := Fin L × (Fin k → Fin k)
  let points {k L : ℕ} (w : ℂ) (b : Frame k L) (i : Fin k) : ℂ :=
      circleGrid L b.1.val*w^(b.2 i).val
  let rawW {k n P : ℕ} (x : Vert k n → Fin (P+1)) : ℝ :=
      ∏ e∈regEdges k n, ‖circleGrid (P+1) (x e.1).val-circleGrid (P+1) (x e.2).val‖
  let zArray {k n P : ℕ} (x : Vert k n → Fin (P+1)) (i : Fin k) (a : Fin n) :=
    circleGrid (P+1) (x (vertex i a)).val
  let scale (k n : ℕ) : ℝ := ((Real.sqrt k)⁻¹^k)^(n^2)
  let massZ (k n P : ℕ) : ℝ := ∑ x : Vert k n → Fin (P+1),rawW x
  ∀ {k n P q : ℕ} (hk : 0<k) (hq : 0<q) (he : P+1=k*q), 1 ≤ scale k n*massZ k n P := by
  intro circleGrid Vert vertex regEdges Frame points rawW zArray scale massZ k n P q hk hq he
  have grid_step : ∀ {k q L : ℕ} (hq : 0<q) (hL : 0<L) (he : L=k*q), IsPrimitiveRoot ((circleGrid L 1)^q) k := @MO468040Certificate.grid_step
  have frame_grid : ∀ {k q L : ℕ} (hL : 0<L) (b : Frame k L) (i : Fin k), ∃ e : Fin L, points ((circleGrid L 1)^q) b i = circleGrid L e.val := @MO468040Certificate.frame_grid
  have frame_unit : ∀ {k L : ℕ} (hk : 0<k) (w : ℂ) (hw : IsPrimitiveRoot w k) (b : Frame k L), ∀ i,‖points w b i‖=1 := @MO468040Certificate.frame_unit
  have frame_inj : ∀ {k L : ℕ} (w : ℂ) (hw : IsPrimitiveRoot w k) (b : Frame k L) (hb : Function.Injective b.2), Function.Injective (points w b) := @MO468040Certificate.frame_inj
  have frame_power : ∀ {k L : ℕ} (w : ℂ) (hw : IsPrimitiveRoot w k) (b : Frame k L), ∀ i j, (star (points w b i)*points w b j)^k=1 := @MO468040Certificate.frame_power
  have raw_nonneg : ∀ {k n P : ℕ} (x : Vert k n→Fin (P+1)), 0 ≤ rawW x := @MO468040Certificate.raw_nonneg
  have regular_weight : ∀ {k n P : ℕ} (hk : 0<k) (x : Vert k n→Fin (P+1)) (c : Fin k→ℂ) (h : ∀ i a,zArray x i a=c i) (hu : ∀ i,‖c i‖=1) (hi : Function.Injective c) (hp : ∀ i j,(star (c i)*c j)^k=1), scale k n*rawW x = 1 := @MO468040Certificate.regular_weight
  let w := (circleGrid (P+1) 1)^q
  have hw : IsPrimitiveRoot w k := grid_step hq (by omega) he
  let F : Frame k (P+1) := (0,id)
  have hi : Function.Injective F.2 := Function.injective_id
  choose c hc using fun i : Fin k=>frame_grid (q:=q) (by omega) F i
  let x : Vert k n→Fin (P+1) := fun v=>c (ofLex v).1
  have hx (i a) : zArray x i a=points w F i := (hc i).symm
  have hr := regular_weight hk x _ hx (frame_unit hk w hw F) (frame_inj w hw F hi) (frame_power w hw F)
  rw [←hr]
  apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
  exact Finset.single_le_sum (fun t _=>raw_nonneg t) (mem_univ x)

theorem far_point :
  let unitVandermonde {k : ℕ} (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
     fun a i => (z i)^a.val / (Real.sqrt k : ℝ)
  let goodTuple {k : ℕ} (d : ℝ) (z : Fin k → ℂ) : Prop :=
      Real.exp (-(d/k)^2) < ‖(unitVandermonde z).det‖^2
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  let rawW {k n P : ℕ} (x : Vert k n → Fin (P+1)) : ℝ :=
      ∏ e∈regEdges k n, ‖circleGrid (P+1) (x e.1).val-circleGrid (P+1) (x e.2).val‖
  let zArray {k n P : ℕ} (x : Vert k n → Fin (P+1)) (i : Fin k) (a : Fin n) :=
    circleGrid (P+1) (x (vertex i a)).val
  let badTs {k n P : ℕ} (d : ℝ) (x : Vert k n→Fin (P+1)) :
      Finset (Fin k→Fin n) := Finset.univ.filter fun t =>
        ¬goodTuple d (fun i => circleGrid (P+1) (x (vertex i (t i))).val)
  let isFar {k n P : ℕ} (a d : ℝ) (x : Vert k n→Fin (P+1)) : Prop :=
      a*(n:ℝ)^k  ≤  (badTs d x).card
  let scale (k n : ℕ) : ℝ := ((Real.sqrt k)⁻¹^k)^(n^2)
  ∀ {k n P : ℕ} (hk : 1<k) (hn : 0<n) (x : Vert k n → Fin (P+1)) (α d : ℝ) (h : isFar α d x), scale k n*rawW x ≤ Real.exp (-((d/k)^2)*α/2*(n:ℝ)^2) := by
  intro unitVandermonde goodTuple circleGrid Vert vertex regEdges rawW zArray badTs isFar scale k n P hk hn x α d h
  have grid_norm : ∀ (L a : ℕ), ‖circleGrid L a‖ = 1 := @MO468040Certificate.grid_norm
  have far_graph_energy : ∀ {k n : ℕ} (hk : 1<k) (hn : 0<n) (z : Fin k → Fin n → ℂ) (hz : ∀ i a, ‖z i a‖=1) (s a : ℝ) (hs : 0 ≤ s) (bad : Finset (Fin k → Fin n)) (hbad : ∀ t∈bad, ‖(unitVandermonde (fun i => z i (t i))).det‖^2 ≤ Real.exp (-s)) (hcount : a*(n:ℝ)^k ≤ bad.card), (((Real.sqrt k)⁻¹^k)^(n^2) *
          (∏ i,∏ j ∈ Finset.Ioi i,∏ l, ∏ b, ‖z j b-z i l‖))^2 ≤ Real.exp (-s*a*(n:ℝ)^2) := @MO468040Certificate.far_graph_energy
  have raw_reverse : ∀ {k n P : ℕ} (x : Vert k n→Fin (P+1)), rawW x = ∏ i,∏ j∈Ioi i,∏ a,∏ b, ‖zArray x j b - zArray x i a‖ := @MO468040Certificate.raw_reverse
  classical
  let s := (d/k)^2
  let z := zArray x
  have hb (t : Fin k→Fin n) (ht : t∈badTs d x) :
      ‖(unitVandermonde (fun i=>z i (t i))).det‖^2 ≤ Real.exp (-s) :=
    le_of_not_gt (mem_filter.mp ht).2
  have hu := far_graph_energy hk hn z (fun i a=>grid_norm _ _) s α (sq_nonneg _) (badTs d x) hb h
  rw [raw_reverse]
  unfold scale
  have he : (Real.exp (-s*α/2*(n:ℝ)^2))^2 = Real.exp (-s*α*(n:ℝ)^2) := by
    rw [←Real.exp_nat_mul];congr 1;push_cast;ring
  rw [←he] at hu
  exact le_of_sq_le_sq hu (Real.exp_nonneg _)

theorem far_mass :
  let unitVandermonde {k : ℕ} (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
     fun a i => (z i)^a.val / (Real.sqrt k : ℝ)
  let goodTuple {k : ℕ} (d : ℝ) (z : Fin k → ℂ) : Prop :=
      Real.exp (-(d/k)^2) < ‖(unitVandermonde z).det‖^2
  let mass {X : Type} [Fintype X] (w : X → ℝ) (s : Set X) : ℝ := by
    classical exact ∑ x : X, if x ∈ s then w x else 0
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  let rawW {k n P : ℕ} (x : Vert k n → Fin (P+1)) : ℝ :=
      ∏ e∈regEdges k n, ‖circleGrid (P+1) (x e.1).val-circleGrid (P+1) (x e.2).val‖
  let badTs {k n P : ℕ} (d : ℝ) (x : Vert k n→Fin (P+1)) :
      Finset (Fin k→Fin n) := Finset.univ.filter fun t =>
        ¬goodTuple d (fun i => circleGrid (P+1) (x (vertex i (t i))).val)
  let isFar {k n P : ℕ} (a d : ℝ) (x : Vert k n→Fin (P+1)) : Prop :=
      a*(n:ℝ)^k  ≤  (badTs d x).card
  let scale (k n : ℕ) : ℝ := ((Real.sqrt k)⁻¹^k)^(n^2)
  let massZ (k n P : ℕ) : ℝ := ∑ x : Vert k n → Fin (P+1),rawW x
  ∀ {k n P q : ℕ} (hk : 1<k) (hn : 0<n) (hq : 0<q) (he : P+1=k*q) (α d : ℝ), mass (rawW (k:=k) (n:=n) (P:=P)) (isFar α d) ≤
        ((P+1:ℕ):ℝ)^(k*n)*Real.exp (-((d/k)^2)*α/2*(n:ℝ)^2)*massZ k n P := by
  intro unitVandermonde goodTuple mass circleGrid Vert vertex regEdges rawW badTs isFar scale massZ k n P q hk hn hq he α d
  have raw_nonneg : ∀ {k n P : ℕ} (x : Vert k n→Fin (P+1)), 0 ≤ rawW x := @MO468040Certificate.raw_nonneg
  have lower_mass : ∀ {k n P q : ℕ} (hk : 0<k) (hq : 0<q) (he : P+1=k*q), 1 ≤ scale k n*massZ k n P := @MO468040Certificate.lower_mass
  have far_point : ∀ {k n P : ℕ} (hk : 1<k) (hn : 0<n) (x : Vert k n → Fin (P+1)) (α d : ℝ) (h : isFar α d x), scale k n*rawW x ≤ Real.exp (-((d/k)^2)*α/2*(n:ℝ)^2) := @MO468040Certificate.far_point
  classical
  let W := rawW (k:=k) (n:=n) (P:=P)
  let E := Real.exp (-((d/k)^2)*α/2*(n:ℝ)^2)
  have hs : 0 < scale k n := by unfold scale; positivity
  have hZ := lower_mass (n:=n) (by omega : 0<k) hq he
  have hpoint (x : Vert k n→Fin (P+1)) (hx : isFar α d x) : W x ≤ E*massZ k n P := by
    apply (mul_le_mul_iff_right₀ hs).mp
    have h1 := far_point hk hn x α d hx
    calc _ ≤ E := h1
         _ ≤ E*(scale k n*massZ k n P) := le_mul_of_one_le_right (Real.exp_nonneg _) hZ
         _ = _ := by ring
  have hnZ : 0 ≤ massZ k n P := sum_nonneg fun t _=>raw_nonneg t
  unfold mass
  calc _ ≤ ∑ _x : Vert k n→Fin (P+1), E*massZ k n P := by
            apply sum_le_sum;intro x _;split_ifs with hx
            · exact hpoint x hx
            · exact mul_nonneg (Real.exp_nonneg _) hnZ
       _ = _ := by
            have hc : Fintype.card (Vert k n)=k*n := (Fintype.card_prod _ _).trans (by simp)
            simp [E,Fintype.card_fun,hc,mul_assoc]

end MO468040Certificate

end

section

open scoped BigOperators

namespace MO468040Certificate
open Classical

open Complex Finset OMA.S_mo_468040

/-- Combine tail mass, strictly positive phase and Fourier extraction. -/
theorem finite_certificate :
  let unitVandermonde {k : ℕ} (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
     fun a i => (z i)^a.val / (Real.sqrt k : ℝ)
  let goodTuple {k : ℕ} (d : ℝ) (z : Fin k → ℂ) : Prop :=
      Real.exp (-(d/k)^2) < ‖(unitVandermonde z).det‖^2
  let mass {X : Type} [Fintype X] (w : X → ℝ) (s : Set X) : ℝ := by
    classical exact ∑ x : X, if x ∈ s then w x else 0
  let pairQ (m : ℕ) (x y : Fin (2*m) → ℂ) : ℂ :=
    (∏ a, ∏ b, (x a-y b)) / ((∏ a, x a)^m*(∏ b, y b)^m)
  let circleGrid (L : ℕ) (a : ℕ) : ℂ :=
    Complex.exp (Complex.I * (2*Real.pi*a/L : ℝ))
  let flat {V : Type} [Fintype V] (d : ℕ) : V →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun _ => d)
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let vertex {k n : ℕ} (i : Fin k) (a : Fin n) : Vert k n := toLex (i,a)
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  let Others {k : ℕ} (i : Fin k) := ↥((Finset.univ : Finset (Fin k)).erase i)
  let Frame (k L : ℕ) := Fin L × (Fin k → Fin k)
  let points {k L : ℕ} (w : ℂ) (b : Frame k L) (i : Fin k) : ℂ :=
      circleGrid L b.1.val*w^(b.2 i).val
  let rawW {k n P : ℕ} (x : Vert k n → Fin (P+1)) : ℝ :=
      ∏ e∈regEdges k n, ‖circleGrid (P+1) (x e.1).val-circleGrid (P+1) (x e.2).val‖
  let nearSet {k n L : ℕ} (x : Vert k n → Fin L) (p : Fin k → ℂ) (e : ℝ) (j : Fin k) :
      Finset (Fin n) :=
    Finset.univ.filter (fun a=> ‖circleGrid L (x (vertex j a)).val-p j‖ ≤ e)
  let coarseExcept {k n L : ℕ} (x : Vert k n → Fin L) (p : Fin k → ℂ) (e : ℝ) (b : ℕ) (i : Fin k) :=
      ∀ j : Others i,b ≤ (nearSet x p e j.val).card
  let misfit {k n P : ℕ} (p : Fin k → ℂ) (e R : ℝ) (b : ℕ) (i : Fin k) (a : Fin n) :
      Set (Vert k n → Fin (P+1)) :=
      {x | coarseExcept x p e b i ∧ R ≤ ‖circleGrid (P+1) (x (vertex i a)).val-p i‖}
  let zArray {k n P : ℕ} (x : Vert k n → Fin (P+1)) (i : Fin k) (a : Fin n) :=
    circleGrid (P+1) (x (vertex i a)).val
  let signedQ {k m P : ℕ} (x : Vert k (2*m)→Fin (P+1)) : ℂ :=
      ∏ i,∏ j∈Finset.Ioi i,pairQ m (zArray x i) (zArray x j)
  let badTs {k n P : ℕ} (d : ℝ) (x : Vert k n→Fin (P+1)) :
      Finset (Fin k→Fin n) := Finset.univ.filter fun t =>
        ¬goodTuple d (fun i => circleGrid (P+1) (x (vertex i (t i))).val)
  let isFar {k n P : ℕ} (a d : ℝ) (x : Vert k n→Fin (P+1)) : Prop :=
      a*(n:ℝ)^k  ≤  (badTs d x).card
  let scale (k n : ℕ) : ℝ := ((Real.sqrt k)⁻¹^k)^(n^2)
  let massZ (k n P : ℕ) : ℝ := ∑ x : Vert k n → Fin (P+1),rawW x
  ∀ {k m P q U : ℕ} (hk : 1<k) (hm : 0 < m) (hq : 0<q) (hL : P+1=k*q) (hU : U<2*m) (R r e τ d α A B : ℝ) (hR : 0 ≤ R) (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0<B) (hd : 0 ≤ d) (hτ : 0<τ) (hdτ : 2*d ≤ τ^k) (hsep : d+(k:ℝ)^2*(2*τ) ≤ k) (heτ : (2*(k:ℝ)+1)*τ ≤ e) (hα : ((k:ℝ)+1)*(2*m:ℕ)*α ≤ U) (hspace : 4*R ≤ 1/(k:ℝ)) (hu : (k:ℝ)-R^2/4+((k-1:ℕ):ℝ)*2^(k-1)*e ≤ A) (hl : B ≤ (k:ℝ)-(k:ℝ)^2*r-((k-1:ℕ):ℝ)*2^(k-1)*e) (D M t Q : ℕ) (hD : 0<D) (hM : M ≤ P+1) (hMD : M*D ≤ P+1) (hDr : 2*Real.pi/D ≤ r) (ht : 0 < t) (htQ : P+1 ≤ Q*t) (hrem : t+(k-1)*U ≤ M) (hfar : ((P+1:ℕ):ℝ)^(k*(2*m))*Real.exp (-((d/k)^2)*α/2*((2*m:ℕ):ℝ)^2)<1/4) (hnear : ((P+1:ℕ):ℝ)*((k^k:ℕ):ℝ)*k*(2*m:ℕ)*(P+1:ℕ)*
        ((A/B)^(2*m-U)*2^((k-1)*U*(Q+1)))<1/4) (hEL : (regEdges k (2*m)).card<P+1) (hdeg : (k-1)*m<P+1), alonTarsi (completeMultipartite k (2*m))=(k-1)*(2*m)/2+1 := by
  intro unitVandermonde goodTuple mass pairQ circleGrid flat Vert vertex regEdges Others Frame points rawW nearSet coarseExcept misfit zArray signedQ badTs isFar scale massZ k m P q U hk hm hq hL hU R r e τ d α A B hR he hA hB hd hτ hdτ hsep heτ hα hspace hu hl D M t Q hD hM hMD hDr ht htQ hrem hfar hnear hEL hdeg
  have signed_positive : ∀ {X I : Type} [Fintype X] [Fintype I] (q w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (habs : ∀ x, -w x ≤ q x) (s : Set X) (near : I → Set X) (hs : ∀ x, x ∉ s ∪ ⋃ i, near i → q x = w x) (h : 2 * (mass w s + ∑ i, mass w (near i)) < ∑ x, w x), 0 < ∑ x, q x := @MO468040Certificate.signed_positive
  have rooted_threshold : ∀ {k m : ℕ} (hk : 1<k) (hm : 0 < m) (h : (graphPolynomial (completeMultipartite k (2*m))).coeff (flat ((k-1)*m)) ≠ 0), alonTarsi (completeMultipartite k (2*m))=(k-1)*(2*m)/2+1 := @MO468040Certificate.rooted_threshold
  have frame_count : ∀ (k L : ℕ), Fintype.card (Frame k L) = L*k^k := @MO468040Certificate.frame_count
  have grid_step : ∀ {k q L : ℕ} (hq : 0<q) (hL : 0<L) (he : L=k*q), IsPrimitiveRoot ((circleGrid L 1)^q) k := @MO468040Certificate.grid_step
  have frame_grid : ∀ {k q L : ℕ} (hL : 0<L) (b : Frame k L) (i : Fin k), ∃ e : Fin L, points ((circleGrid L 1)^q) b i = circleGrid L e.val := @MO468040Certificate.frame_grid
  have frame_unit : ∀ {k L : ℕ} (hk : 0<k) (w : ℂ) (hw : IsPrimitiveRoot w k) (b : Frame k L), ∀ i,‖points w b i‖=1 := @MO468040Certificate.frame_unit
  have frame_inj : ∀ {k L : ℕ} (w : ℂ) (hw : IsPrimitiveRoot w k) (b : Frame k L) (hb : Function.Injective b.2), Function.Injective (points w b) := @MO468040Certificate.frame_inj
  have frame_power : ∀ {k L : ℕ} (w : ℂ) (hw : IsPrimitiveRoot w k) (b : Frame k L), ∀ i j, (star (points w b i)*points w b j)^k=1 := @MO468040Certificate.frame_power
  have frame_spacing : ∀ {k L : ℕ} (hk : 1<k) (w : ℂ) (hw : IsPrimitiveRoot w k) (b : Frame k L) (hb : Function.Injective b.2) (i j : Fin k) (hij : i≠j), 1/(k:ℝ) ≤ ‖points w b i-points w b j‖ := @MO468040Certificate.frame_spacing
  have misfit_mass : ∀ {k n P b : ℕ} (hk : 1<k) (i : Fin k) (a : Fin n) (w : ℂ) (hw : IsPrimitiveRoot w k) (p : Fin k → ℂ) (hp : ∀ j,‖p j‖=1) (hi : Function.Injective p) (hpow : ∀ a b,(star (p a)*p b)^k=1) (c : Fin (P+1)) (hc : p i = circleGrid (P+1) c.val) (R r e A B : ℝ) (hR : 0 ≤ R) (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0 < B) (hu : (k:ℝ)-R^2/4+((k-1:ℕ):ℝ)*2^(k-1)*e ≤ A) (hl : B ≤ (k:ℝ)-(k:ℝ)^2*r-((k-1:ℕ):ℝ)*2^(k-1)*e) (D M m Q : ℕ) (hD : 0<D) (hM : M ≤ P+1) (hMD : M*D ≤ P+1) (hDr : 2*Real.pi/D ≤ r) (hm : 0 < m) (hmQ : P+1 ≤ Q*m) (hrem : m+(k-1)*(n-b) ≤ M), mass (rawW (P:=P)) (misfit p e R b i a) ≤
          ((P+1:ℕ):ℝ)*((A/B)^b*2^((k-1)*(n-b)*(Q+1)))*(∑ x : Vert k n→Fin (P+1),rawW x) := @MO468040Certificate.misfit_mass
  have signed_norm : ∀ {k m P : ℕ} (x : Vert k (2*m)→Fin (P+1)), ‖signedQ x‖=rawW x := @MO468040Certificate.signed_norm
  have signed_near : ∀ {k m P : ℕ} (x : Vert k (2*m)→Fin (P+1)) (p : Fin k→ℂ) (R : ℝ) (hn : ∀ i a, ‖zArray x i a-p i‖<R) (hs : ∀ i j : Fin k,i<j → 4*R ≤ ‖p i-p j‖), signedQ x=(rawW x : ℂ) := @MO468040Certificate.signed_near
  have registered_quadrature : ∀ {k m P : ℕ} (hEL : (regEdges k (2*m)).card < P+1) (hd : (k-1)*m < P+1), (∑ x : Vert k (2*m)→Fin (P+1),signedQ x) =
          ((((graphPolynomial (completeMultipartite k (2*m))).coeff (flat ((k-1)*m)) : ℤ):ℂ)) *
          ((P+1:ℕ):ℂ)^(Fintype.card (Vert k (2*m))) := @MO468040Certificate.registered_quadrature
  have not_far_frame : ∀ {k n P : ℕ} (hk : 1<k) (hn : 0<n) (w : ℂ) (hw : IsPrimitiveRoot w k) (x : Vert k n→Fin (P+1)) (d r e α : ℝ) (U : ℕ) (hd : 0 ≤ d) (hr : 0<r) (he : 2*d ≤ r^k) (hsep : d+(k:ℝ)^2*(2*r) ≤ k) (hRad : (2*(k:ℝ)+1)*r  ≤  e) (hU : U<n) (hα : ((k:ℝ)+1)*n*α  ≤  U) (hnf : ¬isFar α d x), ∃ F : Frame k (P+1), Function.Injective F.2 ∧
           ∀ i, n-U  ≤  (nearSet x (points w F) e i).card := @MO468040Certificate.not_far_frame
  have raw_nonneg : ∀ {k n P : ℕ} (x : Vert k n→Fin (P+1)), 0 ≤ rawW x := @MO468040Certificate.raw_nonneg
  have lower_mass : ∀ {k n P q : ℕ} (hk : 0<k) (hq : 0<q) (he : P+1=k*q), 1 ≤ scale k n*massZ k n P := @MO468040Certificate.lower_mass
  have far_mass : ∀ {k n P q : ℕ} (hk : 1<k) (hn : 0<n) (hq : 0<q) (he : P+1=k*q) (α d : ℝ), mass (rawW (k:=k) (n:=n) (P:=P)) (isFar α d) ≤
          ((P+1:ℕ):ℝ)^(k*n)*Real.exp (-((d/k)^2)*α/2*(n:ℝ)^2)*massZ k n P := @MO468040Certificate.far_mass
  classical
  let n := 2*m
  let b := n-U
  have hn : 0<n := by dsimp [n];omega
  have hthin : n-b=U := by dsimp [n,b];omega
  let w := (circleGrid (P+1) 1)^q
  have hw : IsPrimitiveRoot w k := grid_step hq (by omega) hL
  let Idx := Frame k (P+1) × (Fin k × Fin n)
  let X := Vert k n → Fin (P+1)
  let s : Set X := isFar α d
  let exc := fun I : Idx => if Function.Injective I.1.2 then
     (misfit (P:=P) (points w I.1) e R b I.2.1 I.2.2) else ∅
  let Z := massZ k n P
  have hscale := lower_mass (n:=n) (by omega : 0<k) hq hL
  have hZ : 0<Z := by
    have hs : 0 ≤ scale k n := by unfold scale;positivity
    by_contra! hh;exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hs hh)) (lt_of_lt_of_le zero_lt_one hscale)
  let rate := (A/B)^b*2^((k-1)*U*(Q+1))
  have hrate : 0 ≤ rate := by dsimp [rate];positivity
  have herr (I : Idx) : mass rawW (exc I)  ≤  ((P+1:ℕ):ℝ)*rate*Z := by
    dsimp only [exc]
    split_ifs with hin
    · obtain ⟨c,hc⟩ := frame_grid (q:=q) (by omega) I.1 I.2.1
      have h := misfit_mass (n:=n) (b:=b) hk I.2.1 I.2.2 w hw (points w I.1)
          (frame_unit (by omega) w hw I.1) (frame_inj w hw I.1 hin) (frame_power w hw I.1) c hc
          R r e A B hR he hA hB hu hl D M t Q hD hM hMD hDr ht htQ (by rwa [hthin])
      simpa [rate,Z,massZ,hthin] using h
    · simp [mass];positivity
  have hsum : (∑ I:Idx,mass rawW (exc I)) < (1/4:ℝ)*Z := by
    calc _  ≤  ∑ _I:Idx, ((P+1:ℕ):ℝ)*rate*Z := sum_le_sum fun I _=>herr I
         _ = (((P+1:ℕ):ℝ)*((k^k:ℕ):ℝ)*k*(2*m:ℕ)*(P+1:ℕ)*rate)*Z := by
            simp [Idx,frame_count,n,Frame,Fintype.card_fun];ring
         _ < _ := mul_lt_mul_of_pos_right hnear hZ
  have hfarM : mass rawW s < (1/4:ℝ)*Z :=
    (far_mass (n:=n) hk hn hq hL α d).trans_lt (mul_lt_mul_of_pos_right hfar hZ)
  have hsigned : 0 < ∑ x:X,(signedQ x).re := by
    have habs (x : X) : -rawW x ≤ (signedQ x).re := by
      rw [←signed_norm];exact (abs_le.mp (Complex.abs_re_le_norm _)).1
    apply signed_positive (fun x:X=>(signedQ x).re) rawW raw_nonneg habs s exc
    · intro x hx
      have hnf : ¬isFar α d x := fun h => hx (Or.inl h)
      obtain ⟨F,hI,hnc⟩ := not_far_frame hk hn w hw x d τ e α U hd hτ hdτ hsep heτ hU hα hnf
      have hall (i : Fin k) (a : Fin n) : ‖zArray x i a-points w F i‖ < R := by
        by_contra! hh
        have hce : coarseExcept x (points w F) e b i := fun j=>hnc j.val
        have hx' : x∈exc (F,(i,a)) := by
          dsimp [exc];rw [if_pos hI];exact ⟨hce,hh⟩
        exact hx (Or.inr (Set.mem_iUnion.mpr ⟨(F,(i,a)),hx'⟩))
      have hq' := signed_near x (points w F) R hall (fun i j hij=>
          hspace.trans (frame_spacing hk w hw F hI i j hij.ne))
      rw [hq',Complex.ofReal_re]
    · change 2*(mass rawW s+∑ I:Idx,mass rawW (exc I))<Z
      linarith
  apply rooted_threshold hk hm
  intro hef
  have hquad := registered_quadrature (k:=k) (m:=m) (P:=P) hEL hdeg
  rw [hef] at hquad
  have hh := congrArg Complex.re hquad
  simp at hh
  exact (ne_of_gt hsigned) hh

end MO468040Certificate

end

namespace MO468040Certificate
open Classical

open OMA.S_mo_468040 Filter

open scoped BigOperators Topology

/-- Convert the two numerical error budgets into the graph conclusion. -/
theorem budget_implies_result :
  let Vert (k n : ℕ) := Fin k ×ₗ Fin n
  let regEdges (k n : ℕ) : Finset (Vert k n × Vert k n) :=
    Finset.univ.filter (fun e => e.1<e.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj e.1 e.2)
  let width (k D : ℕ) : ℕ := 2*D*k^2
  let alpha (k E : ℕ) : ℝ := 1/(2*(E:ℝ)*(k+1))
  let beta (k E : ℕ) (d : ℝ) : ℝ := (d/k)^2*(alpha k E)/2
  let nearCoeff (k D : ℕ) : ℝ := (width k D:ℝ)^2*(k^k:ℕ)*k
  ∀ {k m : ℕ} (hk : 1<k) (R0 r0 e0 τ δ A0 B0 : ℝ) (D0 E0 : ℕ) (pHR : 0  ≤  R0) (pHe : 0  ≤  e0) (pHA : 0  ≤  A0) (pHB : 0 < B0) (pHd : 0 < δ) (pHt : 0 < τ) (pHdt : 2*δ  ≤  τ^k) (pHsep : δ+(k:ℝ)^2*(2*τ)  ≤  k) (pHet : (2*(k:ℝ)+1)*τ  ≤  e0) (pHspace : 4*R0  ≤  1/(k:ℝ)) (pHu : (k:ℝ)-R0^2/4+((k-1:ℕ):ℝ)*2^(k-1)*e0  ≤  A0) (pHl : B0  ≤  (k:ℝ)-(k:ℝ)^2*r0-((k-1:ℕ):ℝ)*2^(k-1)*e0) (pHD : 0<D0) (pHDr : 2*Real.pi/D0  ≤  r0) (pHE : 2  ≤  E0) (pHAB : A0  ≤  B0) (pHstage : (A0/B0)^(E0-1)*2^((k-1)*(2*D0+1))  ≤  1/2) (hbig : E0  ≤  2*m) (hf : (((width k D0):ℝ)*((2*m:ℕ):ℝ)^2)^(k*(2*m))*Real.exp (-((beta k E0 δ))*((2*m:ℕ):ℝ)^2)<1/4) (hg : (nearCoeff k D0)*((2*m:ℕ):ℝ)^5*(1/2:ℝ)^((2*m)/E0)<1/4), alonTarsi (completeMultipartite k (2*m))=(k-1)*(2*m)/2+1 := by
  intro Vert regEdges width alpha beta nearCoeff k m hk R0 r0 e0 τ δ A0 B0 D0 E0 pHR pHe pHA pHB pHd pHt pHdt pHsep pHet pHspace pHu pHl pHD pHDr pHE pHAB pHstage hbig hf hg
  have card_regEdges : ∀ (k m : ℕ), (regEdges k (2*m)).card = (k*(2*m))*((k-1)*m) := @MO468040Certificate.card_regEdges
  have finite_certificate : ∀ {k m P q U : ℕ} (hk : 1<k) (hm : 0 < m) (hq : 0<q) (hL : P+1=k*q) (hU : U<2*m) (R r e τ d α A B : ℝ) (hR : 0 ≤ R) (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0<B) (hd : 0 ≤ d) (hτ : 0<τ) (hdτ : 2*d ≤ τ^k) (hsep : d+(k:ℝ)^2*(2*τ) ≤ k) (heτ : (2*(k:ℝ)+1)*τ ≤ e) (hα : ((k:ℝ)+1)*(2*m:ℕ)*α ≤ U) (hspace : 4*R ≤ 1/(k:ℝ)) (hu : (k:ℝ)-R^2/4+((k-1:ℕ):ℝ)*2^(k-1)*e ≤ A) (hl : B ≤ (k:ℝ)-(k:ℝ)^2*r-((k-1:ℕ):ℝ)*2^(k-1)*e) (D M t Q : ℕ) (hD : 0<D) (hM : M ≤ P+1) (hMD : M*D ≤ P+1) (hDr : 2*Real.pi/D ≤ r) (ht : 0 < t) (htQ : P+1 ≤ Q*t) (hrem : t+(k-1)*U ≤ M) (hfar : ((P+1:ℕ):ℝ)^(k*(2*m))*Real.exp (-((d/k)^2)*α/2*((2*m:ℕ):ℝ)^2)<1/4) (hnear : ((P+1:ℕ):ℝ)*((k^k:ℕ):ℝ)*k*(2*m:ℕ)*(P+1:ℕ)*
            ((A/B)^(2*m-U)*2^((k-1)*U*(Q+1)))<1/4) (hEL : (regEdges k (2*m)).card<P+1) (hdeg : (k-1)*m<P+1), alonTarsi (completeMultipartite k (2*m))=(k-1)*(2*m)/2+1 := @MO468040Certificate.finite_certificate
  let n := 2*m
  let D:=D0
  let E:=E0
  let U:=n/E
  let t:=k^2*n^2
  let M:=2*t
  let L:=(width k D0)*n^2
  let P:=L-1
  let q:=2*D*k*n^2
  have hE : 2 ≤ E := pHE
  have hD : 0<D := pHD
  have hEn : E ≤ n := hbig
  have hn : 0<n := by omega
  have hm : 0 < m := by dsimp [n] at hn;omega
  have hk0 : 0<k := by omega
  have ht : 0 < t := by dsimp [t];positivity
  have hLDt : L=D*(2*t) := by dsimp [L,width,D,t];ring
  have hL : 0<L := by rw [hLDt];positivity
  have hP : P+1=L := by dsimp [P];omega
  have hq : 0<q := by dsimp [q];positivity
  have hLq : P+1=k*q := by rw [hP];dsimp [L,width,q,D];ring
  have hU : U<n := Nat.div_lt_self hn (by omega)
  have hUE : 0<U := Nat.div_pos hEn (by omega)
  have hraw : n  ≤  2*E*U := by
    have hh := Nat.mod_add_div n E
    have hr := Nat.mod_lt n (by omega : 0<E)
    have hmul := Nat.mul_le_mul_left E hUE
    dsimp [U] at *
    nlinarith
  have hα : ((k:ℝ)+1)*n*(alpha k E0)  ≤  U := by
    have hE' : (0:ℝ)<E := by exact_mod_cast (show 0<E by omega)
    calc _ = (n:ℝ)/(2*E) := by change ((k:ℝ)+1)*n*(1/(2*(E:ℝ)*(k+1))) = _;field_simp
         _  ≤  _ := by apply (div_le_iff₀ (by positivity)).mpr; exact_mod_cast (by nlinarith [hraw] : n ≤ U*(2*E))
  have hMt : M=2*t := rfl
  have hML : M ≤ P+1 := by rw [hP,hLDt];change 2*t ≤ D*(2*t);exact Nat.le_mul_of_pos_left _ hD
  have hMD : M*D ≤ P+1 := by rw [hP,hLDt,hMt,Nat.mul_comm]
  have hQ : P+1 ≤ (2*D)*t := by rw [hP,hLDt];apply le_of_eq;ring
  have hkn : 0<k*n := Nat.mul_pos hk0 hn
  have hkt : k*n ≤ t := by
    calc _  ≤  (k*n)*(k*n) := Nat.le_mul_of_pos_left _ hkn
         _ = _ := by dsimp [t];ring
  have hrem : t+(k-1)*U ≤ M := by
    have hh := Nat.mul_le_mul (show k-1 ≤ k by omega) hU.le
    rw [hMt];omega
  have hsmall : (k-1)*m ≤ k*n := Nat.mul_le_mul (by omega) (by dsimp [n];omega)
  have htL : t<P+1 := by omega
  have hEL : (regEdges k (2*m)).card < P+1 := by
    rw [card_regEdges]
    have hle := Nat.mul_le_mul_left (k*n) hsmall
    change k*n*((k-1)*m)<P+1
    have h2 : k*n*(k*n)=t := by dsimp[t];ring
    omega
  have hdeg : (k-1)*m<P+1 := by omega
  have hPL : ((P+1:ℕ):ℝ)=((width k D0):ℝ)*(n:ℝ)^2 := by rw [hP];dsimp [L];push_cast;rfl
  have hfar : ((P+1:ℕ):ℝ)^(k*(2*m))*Real.exp (-(δ/k)^2*(alpha k E0)/2*((2*m:ℕ):ℝ)^2)<1/4 := by
    rw [hPL];dsimp [beta] at hf;convert hf using 2 <;> ring
  have hq0 : 0 ≤ A0/B0 := div_nonneg pHA pHB.le
  have hq1 : A0/B0 ≤ 1 := (div_le_one pHB).2 pHAB
  let K : ℝ := 2^((k-1)*(2*D+1))
  have hrate : (A0/B0)^(n-U)*2^((k-1)*U*(2*D+1))  ≤  (1/2:ℝ)^U := by
    have h := stage_rate (A0/B0) hq0 hq1 K (by dsimp [K];positivity) n E (by omega) pHstage
    convert h using 2; dsimp [K,U]; rw [←pow_mul];congr 1;ring
  have hnear : ((P+1:ℕ):ℝ)*((k^k:ℕ):ℝ)*k*(2*m:ℕ)*(P+1:ℕ)*
        ((A0/B0)^(2*m-U)*2^((k-1)*U*(2*D+1)))<1/4 := by
    change ((P+1:ℕ):ℝ)*((k^k:ℕ):ℝ)*k*n*(P+1:ℕ)*((A0/B0)^(n-U)*2^((k-1)*U*(2*D+1)))<1/4
    rw [hPL]
    have h1 : (((width k D0):ℝ)*n^2)*((k^k:ℕ):ℝ)*k*n*(((width k D0):ℝ)*n^2)=(nearCoeff k D0)*n^5 := by unfold nearCoeff;ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_left hrate (by dsimp [nearCoeff];positivity)).trans_lt hg
  exact finite_certificate hk hm hq hLq hU R0 r0 e0 τ δ ((alpha k E0)) A0 B0
      pHR pHe pHA pHB pHd.le pHt pHdt pHsep pHet hα pHspace pHu pHl
      D M t (2*D) hD hML hMD pHDr ht hQ hrem hfar hnear hEL hdeg

/-- An explicit polynomial-versus-exponential cutoff from one Taylor term. -/
theorem exp_quarter :
  let quarterCut (C b : ℝ) (p : ℕ) : ℕ :=
    ⌈4*C*(Nat.factorial (p+1):ℝ)/b^(p+1)⌉₊+1
  ∀ {C b : ℝ} (p n : ℕ) (hb : 0<b) (hn : quarterCut C b p ≤ n), C*(n:ℝ)^p*Real.exp (-b*n)<1/4 := by
  intro quarterCut C b p n hb hn
  have hn0 : 0<n := by unfold quarterCut at hn;omega
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn0
  have hF : 0 < (Nat.factorial (p+1):ℝ) := by positivity
  have h1 : 4*C*(Nat.factorial (p+1):ℝ)/b^(p+1) < n := by
    have hh := Nat.le_ceil (4*C*(Nat.factorial (p+1):ℝ)/b^(p+1))
    unfold quarterCut at hn
    exact lt_of_le_of_lt hh (by exact_mod_cast (by omega : ⌈4*C*(Nat.factorial (p+1):ℝ)/b^(p+1)⌉₊ < n))
  have h2 := (div_lt_iff₀ (pow_pos hb _)).1 h1
  have h3 : 4*C*(n:ℝ)^p < (b*n)^(p+1)/(Nat.factorial (p+1):ℝ) := by
    apply (lt_div_iff₀ hF).2
    have hh := mul_lt_mul_of_pos_right h2 (pow_pos hnr p)
    rw [mul_pow,pow_succ (n:ℝ)]
    linarith only [hh]
  have h4 := h3.trans_le (Real.pow_div_factorial_le_exp (b*n) (mul_nonneg hb.le hnr.le) (p+1))
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.exp_pos _)).2
  linarith

theorem threshold_result :
  let width (k D : ℕ) : ℕ := 2*D*k^2
  let alpha (k E : ℕ) : ℝ := 1/(2*(E:ℝ)*(k+1))
  let beta (k E : ℕ) (d : ℝ) : ℝ := (d/k)^2*(alpha k E)/2
  let nearCoeff (k D : ℕ) : ℝ := (width k D:ℝ)^2*(k^k:ℕ)*k
  let quarterCut (C b : ℝ) (p : ℕ) : ℕ :=
    ⌈4*C*(Nat.factorial (p+1):ℝ)/b^(p+1)⌉₊+1
  let threshold (k D0 E0 : ℕ) (δ : ℝ) : ℕ :=
    max (quarterCut (((width k D0):ℝ)^k) ((beta k E0 δ)) (2*k))
        (E0 * quarterCut ((nearCoeff k D0)*((2*E0:ℕ):ℝ)^5) (1/2) 5)
  ∀ {k m : ℕ} (hk : 1<k) (R0 r0 e0 τ δ A0 B0 : ℝ) (D0 E0 : ℕ) (pHR : 0  ≤  R0) (pHe : 0  ≤  e0) (pHA : 0  ≤  A0) (pHB : 0 < B0) (pHd : 0 < δ) (pHt : 0 < τ) (pHdt : 2*δ  ≤  τ^k) (pHsep : δ+(k:ℝ)^2*(2*τ)  ≤  k) (pHet : (2*(k:ℝ)+1)*τ  ≤  e0) (pHspace : 4*R0  ≤  1/(k:ℝ)) (pHu : (k:ℝ)-R0^2/4+((k-1:ℕ):ℝ)*2^(k-1)*e0  ≤  A0) (pHl : B0  ≤  (k:ℝ)-(k:ℝ)^2*r0-((k-1:ℕ):ℝ)*2^(k-1)*e0) (pHD : 0<D0) (pHDr : 2*Real.pi/D0  ≤  r0) (pHE : 2  ≤  E0) (pHAB : A0  ≤  B0) (pHstage : (A0/B0)^(E0-1)*2^((k-1)*(2*D0+1))  ≤  1/2) (h : (threshold k D0 E0 δ) ≤ 2*m), alonTarsi (completeMultipartite k (2*m))=(k-1)*(2*m)/2+1 := by
  intro width alpha beta nearCoeff quarterCut threshold k m hk R0 r0 e0 τ δ A0 B0 D0 E0 pHR pHe pHA pHB pHd pHt pHdt pHsep pHet pHspace pHu pHl pHD pHDr pHE pHAB pHstage h
  have budget_implies_result : ∀ {k m : ℕ} (hk : 1<k) (R0 r0 e0 τ δ A0 B0 : ℝ) (D0 E0 : ℕ) (pHR : 0  ≤  R0) (pHe : 0  ≤  e0) (pHA : 0  ≤  A0) (pHB : 0 < B0) (pHd : 0 < δ) (pHt : 0 < τ) (pHdt : 2*δ  ≤  τ^k) (pHsep : δ+(k:ℝ)^2*(2*τ)  ≤  k) (pHet : (2*(k:ℝ)+1)*τ  ≤  e0) (pHspace : 4*R0  ≤  1/(k:ℝ)) (pHu : (k:ℝ)-R0^2/4+((k-1:ℕ):ℝ)*2^(k-1)*e0  ≤  A0) (pHl : B0  ≤  (k:ℝ)-(k:ℝ)^2*r0-((k-1:ℕ):ℝ)*2^(k-1)*e0) (pHD : 0<D0) (pHDr : 2*Real.pi/D0  ≤  r0) (pHE : 2  ≤  E0) (pHAB : A0  ≤  B0) (pHstage : (A0/B0)^(E0-1)*2^((k-1)*(2*D0+1))  ≤  1/2) (hbig : E0  ≤  2*m) (hf : (((width k D0):ℝ)*((2*m:ℕ):ℝ)^2)^(k*(2*m))*Real.exp (-((beta k E0 δ))*((2*m:ℕ):ℝ)^2)<1/4) (hg : (nearCoeff k D0)*((2*m:ℕ):ℝ)^5*(1/2:ℝ)^((2*m)/E0)<1/4), alonTarsi (completeMultipartite k (2*m))=(k-1)*(2*m)/2+1 := @MO468040Certificate.budget_implies_result
  have exp_quarter : ∀ {C b : ℝ} (p n : ℕ) (hb : 0<b) (hn : quarterCut C b p ≤ n), C*(n:ℝ)^p*Real.exp (-b*n)<1/4 := @MO468040Certificate.exp_quarter
  let n:=2*m
  have hk0 : 0<k := by omega
  have hE : 0<E0 := by have:=pHE;omega
  have ha : 0<(alpha k E0) := by unfold alpha;positivity
  have hb : 0<(beta k E0 δ) := by unfold beta;have:=pHd;positivity
  let u := n/E0
  let C : ℝ := (nearCoeff k D0)*((2*E0:ℕ):ℝ)^5
  have hF : quarterCut (((width k D0):ℝ)^k) ((beta k E0 δ)) (2*k) ≤ n := (le_max_left _ _).trans h
  have hU : E0*quarterCut C (1/2) 5 ≤ n := (le_max_right _ _).trans h
  have hu : quarterCut C (1/2) 5 ≤ u := by
    apply (Nat.le_div_iff_mul_le hE).2
    simpa only [Nat.mul_comm] using hU
  have hqpos : 0<quarterCut C (1/2) 5 := by unfold quarterCut;omega
  have hEn : E0 ≤ n := (Nat.le_mul_of_pos_right E0 hqpos).trans hU
  have hn0 : 0 < n := hE.trans_le hEn
  have hF0 := exp_quarter (2*k) n hb hF
  have hc : (((width k D0):ℝ)*n^2)^k*Real.exp (-((beta k E0 δ))*n) < 1/4 := by
    rwa [mul_pow,←pow_mul,mul_assoc] at *
  have he : (((width k D0):ℝ)*n^2)^(k*n)*Real.exp (-((beta k E0 δ))*(n:ℝ)^2) =
      ((((width k D0):ℝ)*n^2)^k*Real.exp (-((beta k E0 δ))*n))^n := by
    conv_rhs => rw [mul_pow,←pow_mul,←Real.exp_nat_mul]
    congr 2; ring
  have hfar : (((width k D0):ℝ)*n^2)^(k*n)*Real.exp (-((beta k E0 δ))*(n:ℝ)^2)<1/4 := by
    rw [he]
    apply lt_of_le_of_lt _ hc
    simpa using (pow_le_pow_of_le_one (a:=(((width k D0):ℝ)*n^2)^k*Real.exp (-((beta k E0 δ))*n)) (by positivity) (by linarith) hn0)
  have hN0 := exp_quarter 5 u (by norm_num : 0 < (1/2:ℝ)) hu
  have hlog : Real.exp (-(Real.log 2)) ≤ Real.exp (-(1/2:ℝ)) := by
    apply Real.exp_le_exp.mpr;linarith [Real.log_two_gt_d9]
  have hhalf : (1/2:ℝ) ≤ Real.exp (-(1/2:ℝ)) := by simpa [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),one_div] using hlog
  have hpow : (1/2:ℝ)^u ≤ Real.exp (-(1/2:ℝ)*u) := by
    have hh := pow_le_pow_left₀ (by norm_num) hhalf u
    rwa [←Real.exp_nat_mul,mul_comm] at hh
  have hraw : n ≤ (2*E0)*u := by
    have hr := Nat.mod_lt n hE
    have hsum := Nat.mod_add_div n E0
    have hx := Nat.mul_le_mul_left E0 (hqpos.trans_le hu)
    dsimp [u] at *
    nlinarith
  have hrawR : (n:ℝ) ≤ ((2*E0:ℕ):ℝ)*(u:ℝ) := by exact_mod_cast hraw
  have hnear : (nearCoeff k D0)*(n:ℝ)^5*(1/2:ℝ)^u<1/4 := by
    apply lt_of_le_of_lt _ hN0
    calc _ ≤ (nearCoeff k D0)*((((2*E0:ℕ):ℝ)*(u:ℝ))^5)*Real.exp (-(1/2:ℝ)*u) := by
             have hC : 0 ≤ (nearCoeff k D0) := by unfold nearCoeff;positivity
             gcongr
         _ = _ := by dsimp [C];ring
  exact budget_implies_result hk R0 r0 e0 τ δ A0 B0 D0 E0 pHR pHe pHA pHB pHd pHt pHdt pHsep pHet pHspace pHu pHl pHD pHDr pHE pHAB pHstage hEn hfar hnear

/-- Choose concrete rational tolerances, integer grid spacing, and finite cutoff. -/
theorem calibrated_result {k m : ℕ} (hk : 1<k) :
  let K : ℝ := k
  let R : ℝ := 1/(4*K)
  let C : ℝ := ((k-1:ℕ):ℝ)*2^(k-1)
  let r := R^2/(64*(K^2+1))
  let e := R^2/(64*(C+1))
  let t := min (e/(2*K+1)) (1/(8*(K+1)))
  let d := min (t^k/4) (K/4)
  let A := K-R^2/8
  let B := K-R^2/16
  let D := ⌈8/r⌉₊+1
  let E := sInf {j : ℕ | 2 ≤ j ∧ (A/B)^(j-1)*2^((k-1)*(2*D+1)) < (1/2:ℝ)}
  let T : ℕ := 2*D*k^2
  let b := (d/K)^2*(1/(2*(E:ℝ)*(K+1)))/2
  let c := (T:ℝ)^2*(k^k:ℕ)*k*((2*E:ℕ):ℝ)^5
  let J := ⌈4*(T:ℝ)^k*(Nat.factorial (2*k+1):ℝ)/b^(2*k+1)⌉₊+1
  let L := ⌈4*c*(Nat.factorial 6:ℝ)/(1/2:ℝ)^6⌉₊+1
  max J (E*L) ≤ 2*m →
    alonTarsi (completeMultipartite k (2*m))=(k-1)*(2*m)/2+1 := by
  classical
  intro K R C r e t d A B D E T b c J L h
  have hK : 1<K := by dsimp [K]; exact_mod_cast hk
  have hK0 : 0<K := by linarith
  have hR : 0<R := by dsimp [R]; positivity
  have hR1 : R ≤ 1 := (div_le_iff₀ (by positivity : 0<4*K)).2 (by linarith)
  have hR2 : R^2 ≤ 1 := by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR1)]
  have hC : 0 ≤ C := by dsimp [C];positivity
  have hr : 0<r := by dsimp [r];positivity
  have he : 0<e := by dsimp [e];positivity
  have her : K^2*r  ≤  R^2/64 := by
    have hh : (64*(K^2+1))*r=R^2 := by dsimp [r];field_simp
    nlinarith
  have hee : C*e  ≤  R^2/64 := by
    have hh : (64*(C+1))*e=R^2 := by dsimp [e];field_simp
    nlinarith
  have ht : 0<t := lt_min (by positivity) (by positivity)
  have hte : (2*K+1)*t ≤ e := by
    have hh := (le_div_iff₀ (by positivity : 0<2*K+1)).mp (min_le_left (e/(2*K+1)) (1/(8*(K+1))))
    linarith only [hh]
  have htk : t*(8*(K+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have htK : K^2*(2*t)  ≤  K/4 := by nlinarith [mul_le_mul_of_nonneg_left htk hK0.le,mul_nonneg hK0.le ht.le]
  have hd : 0<d := lt_min (by positivity) (by positivity)
  have hd1 : 2*d ≤ t^k := by have hh := min_le_left (t^k/4) (K/4); change 2*min _ _  ≤  _; nlinarith [pow_pos ht k]
  have hd2 : d+K^2*(2*t) ≤ K := by have hh : d ≤ K/4 := min_le_right _ _;linarith
  have hA : 0<A := by dsimp [A];linarith
  have hB : 0<B := by dsimp [B];linarith
  have hAB : A<B := by dsimp [A,B];nlinarith [sq_pos_of_pos hR]
  have hD : 0<D := by dsimp [D];omega
  have hDr : 2*Real.pi/D ≤ r := by
    have hh := Nat.le_ceil (8/r)
    have hpi : 2*Real.pi/r ≤ 8/r := div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hr.le
    have hh' : 2*Real.pi/r  ≤  D := by dsimp [D];push_cast;linarith
    have hq := (div_le_iff₀ hr).mp hh'
    apply (div_le_iff₀ (by exact_mod_cast hD)).2
    linarith only [hq]
  have hExists := choose_stage (A/B) (div_nonneg hA.le hB.le)
      ((div_lt_one hB).mpr hAB) (2^((k-1)*(2*D+1)))
  have hES : 2 ≤ E ∧ (A/B)^(E-1)*2^((k-1)*(2*D+1)) < (1/2:ℝ) := Nat.sInf_mem hExists

  apply threshold_result hk R r e t d A B D E hR.le he.le hA.le hB hd ht hd1 hd2 hte
  · change 4*(1/(4*K)) ≤ 1/K;field_simp;linarith
  · change K-R^2/4+C*e ≤ K-R^2/8;nlinarith
  · change K-R^2/16 ≤ K-K^2*r-C*e;nlinarith [sq_nonneg R]
  · exact hD
  · exact hDr
  · exact hES.1
  · exact hAB.le
  · exact hES.2.le
  · exact h

end MO468040Certificate

namespace OMA.R_mo_468040_R3
open OMA.S_mo_468040 MO468040Certificate
def H1 : Prop := ∀ k n : ℕ, 2 ≤ k → 0 < n → Even n → n < k →
  n < (
    let K : ℝ := k
    let R : ℝ := 1/(4*K)
    let C : ℝ := ((k-1:ℕ):ℝ)*2^(k-1)
    let r := R^2/(64*(K^2+1))
    let e := R^2/(64*(C+1))
    let t := min (e/(2*K+1)) (1/(8*(K+1)))
    let d := min (t^k/4) (K/4)
    let A := K-R^2/8
    let B := K-R^2/16
    let D := ⌈8/r⌉₊+1
    let E := sInf {j : ℕ | 2 ≤ j ∧ (A/B)^(j-1)*2^((k-1)*(2*D+1)) < (1/2:ℝ)}
    let T : ℕ := 2*D*k^2
    let b := (d/K)^2*(1/(2*(E:ℝ)*(K+1)))/2
    let c := (T:ℝ)^2*(k^k:ℕ)*k*((2*E:ℕ):ℝ)^5
    let J := ⌈4*(T:ℝ)^k*(Nat.factorial (2*k+1):ℝ)/b^(2*k+1)⌉₊+1
    let L := ⌈4*c*(Nat.factorial 6:ℝ)/(1/2:ℝ)^6⌉₊+1
    max J (E*L)) →
  alonTarsi (completeMultipartite k n)=(k-1)*n/2+1

def H2 : Prop := ∀ k n : ℕ, 2 ≤ k → 0 < n → Even n → k ≤ n →
  n < (
    let K : ℝ := k
    let R : ℝ := 1/(4*K)
    let C : ℝ := ((k-1:ℕ):ℝ)*2^(k-1)
    let r := R^2/(64*(K^2+1))
    let e := R^2/(64*(C+1))
    let t := min (e/(2*K+1)) (1/(8*(K+1)))
    let d := min (t^k/4) (K/4)
    let A := K-R^2/8
    let B := K-R^2/16
    let D := ⌈8/r⌉₊+1
    let E := sInf {j : ℕ | 2 ≤ j ∧ (A/B)^(j-1)*2^((k-1)*(2*D+1)) < (1/2:ℝ)}
    let T : ℕ := 2*D*k^2
    let b := (d/K)^2*(1/(2*(E:ℝ)*(K+1)))/2
    let c := (T:ℝ)^2*(k^k:ℕ)*k*((2*E:ℕ):ℝ)^5
    let J := ⌈4*(T:ℝ)^k*(Nat.factorial (2*k+1):ℝ)/b^(2*k+1)⌉₊+1
    let L := ⌈4*c*(Nat.factorial 6:ℝ)/(1/2:ℝ)^6⌉₊+1
    max J (E*L)) →
  alonTarsi (completeMultipartite k n)=(k-1)*n/2+1

theorem main : H1 → H2 → type_of% @OMA.S_mo_468040.main := by
  intro h1 h2 k n hk hn hev
  let S : ℕ :=
    let K : ℝ := k
    let R : ℝ := 1/(4*K)
    let C : ℝ := ((k-1:ℕ):ℝ)*2^(k-1)
    let r := R^2/(64*(K^2+1))
    let e := R^2/(64*(C+1))
    let t := min (e/(2*K+1)) (1/(8*(K+1)))
    let d := min (t^k/4) (K/4)
    let A := K-R^2/8
    let B := K-R^2/16
    let D := ⌈8/r⌉₊+1
    let E := sInf {j : ℕ | 2 ≤ j ∧ (A/B)^(j-1)*2^((k-1)*(2*D+1)) < (1/2:ℝ)}
    let T : ℕ := 2*D*k^2
    let b := (d/K)^2*(1/(2*(E:ℝ)*(K+1)))/2
    let c := (T:ℝ)^2*(k^k:ℕ)*k*((2*E:ℕ):ℝ)^5
    let J := ⌈4*(T:ℝ)^k*(Nat.factorial (2*k+1):ℝ)/b^(2*k+1)⌉₊+1
    let L := ⌈4*c*(Nat.factorial 6:ℝ)/(1/2:ℝ)^6⌉₊+1
    max J (E*L)
  by_cases h : n < S
  · by_cases hnk : n < k
    · exact h1 k n hk hn hev hnk h
    · exact h2 k n hk hn hev (by omega) h
  · obtain ⟨m,hm⟩ := hev
    have he : n=2*m := by omega
    have hb : S ≤ 2*m := by omega
    rw [he]
    exact calibrated_result hk hb
end OMA.R_mo_468040_R3
