import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
import Mathlib

/-
A simple tangent eigenvalue of an Osserman curvature tensor on R^8 with a homogeneous polynomial
eigenprojection. The minors of the projection vanish and its trace is a power of the squared norm,
so unique factorization gives a polynomial eigenvector field P with |P| = 1 on the unit sphere. The
first order variation of the eigenvalue equation gives duality: P(P(u)) = u or -u. If P is even, the
sign changes on a half circle from u to -u, which continuity excludes. So the degree is odd.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1

section B1
open MvPolynomial


/-- The squared norm is irreducible over the complex numbers. -/
lemma irrC : Irreducible (∑ i, X i * X i : MvPolynomial (Fin 8) ℂ) := by
  have h1 : Irreducible (sumSMulXSMulY (Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => (1 : ℂ)))) := by
    refine irreducible_sumSMulXSMulY _ ?_ ?_
    · exact ⟨0, by simp, 1, by simp, by decide⟩
    · intro r hr
      exact isUnit_of_dvd_one (by simpa using hr 0)
  have h2 : sumSMulXSMulY (Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => (1 : ℂ))) =
      ∑ k : Fin 4, X (Sum.inl k) * X (Sum.inr k) := by
    rw [sumSMulXSMulY, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [h2] at h1
  have hI : (C Complex.I * C Complex.I : MvPolynomial (Fin 8) ℂ) = -1 := by
    rw [← C_mul, Complex.I_mul_I]; simp
  have hI' : (C Complex.I * C Complex.I : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ) = -1 := by
    rw [← C_mul, Complex.I_mul_I]; simp
  have hh : (C (1 / 2) : MvPolynomial (Fin 8) ℂ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin 8) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
  have hh' : (C (1 / 2) : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]
    norm_num
  let a : Fin 4 → Fin 8 := ![0, 2, 4, 6]
  let b : Fin 4 → Fin 8 := ![1, 3, 5, 7]
  let P : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 4) ℂ :=
    fun k => C (1 / 2) * (X (Sum.inl k) + X (Sum.inr k))
  let Q : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 4) ℂ :=
    fun k => C (1 / 2) * (C Complex.I * (X (Sum.inr k) - X (Sum.inl k)))
  let φ : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 8) ℂ :=
    aeval (Sum.elim (fun k => X (a k) + C Complex.I * X (b k))
      (fun k => X (a k) - C Complex.I * X (b k)))
  let ψ : MvPolynomial (Fin 8) ℂ →ₐ[ℂ] MvPolynomial (Fin 4 ⊕ Fin 4) ℂ :=
    aeval ![P 0, Q 0, P 1, Q 1, P 2, Q 2, P 3, Q 3]
  have hφC : ∀ c, φ (C c) = C c := fun c => φ.commutes c
  have hψC : ∀ c, ψ (C c) = C c := fun c => ψ.commutes c
  have hφl : ∀ k, φ (X (Sum.inl k)) = X (a k) + C Complex.I * X (b k) := fun k => by simp [φ]
  have hφr : ∀ k, φ (X (Sum.inr k)) = X (a k) - C Complex.I * X (b k) := fun k => by simp [φ]
  have hφP : ∀ k, φ (P k) = X (a k) := fun k => by
    simp only [P, map_mul, map_add, hφC, hφl, hφr]
    linear_combination X (a k) * hh
  have hφQ : ∀ k, φ (Q k) = X (b k) := fun k => by
    simp only [Q, map_mul, map_sub, hφC, hφl, hφr]
    linear_combination X (b k) * hh - 2 * C (1 / 2) * X (b k) * hI
  have hψa : ∀ k, ψ (X (a k)) = P k := fun k => by fin_cases k <;> simp [ψ, a]
  have hψb : ∀ k, ψ (X (b k)) = Q k := fun k => by fin_cases k <;> simp [ψ, b]
  let e : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 8) ℂ := by
    refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
    · refine MvPolynomial.algHom_ext fun i => ?_
      show φ (ψ (X i)) = X i
      fin_cases i
      · exact (congrArg φ (hψa 0)).trans (hφP 0)
      · exact (congrArg φ (hψb 0)).trans (hφQ 0)
      · exact (congrArg φ (hψa 1)).trans (hφP 1)
      · exact (congrArg φ (hψb 1)).trans (hφQ 1)
      · exact (congrArg φ (hψa 2)).trans (hφP 2)
      · exact (congrArg φ (hψb 2)).trans (hφQ 2)
      · exact (congrArg φ (hψa 3)).trans (hφP 3)
      · exact (congrArg φ (hψb 3)).trans (hφQ 3)
    · refine MvPolynomial.algHom_ext fun i => ?_
      show ψ (φ (X i)) = X i
      rcases i with k | k
      · rw [hφl, map_add, map_mul, hψC, hψa, hψb]
        simp only [P, Q]
        linear_combination X (Sum.inl k) * hh' + C (1 / 2) * (X (Sum.inr k) - X (Sum.inl k)) * hI'
      · rw [hφr, map_sub, map_mul, hψC, hψa, hψb]
        simp only [P, Q]
        linear_combination X (Sum.inr k) * hh' - C (1 / 2) * (X (Sum.inr k) - X (Sum.inl k)) * hI'
  have h3 := (MulEquiv.irreducible_iff (e : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ ≃* MvPolynomial (Fin 8) ℂ)).2 h1
  have h4 : e (∑ k : Fin 4, X (Sum.inl k) * X (Sum.inr k)) = ∑ i, X i * X i := by
    show φ _ = _
    simp only [map_sum, map_mul, hφl, hφr]
    simp only [Fin.sum_univ_four, Fin.sum_univ_eight, a, b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -(X 1 * X 1 + X 3 * X 3 + X 5 * X 5 + X 7 * X 7) * hI
  rw [← h4]
  exact h3

/-- A real polynomial that is a unit over the complex numbers is a unit. -/
lemma unit_of_map {p : MvPolynomial (Fin 8) ℝ} (h : IsUnit (map Complex.ofRealHom p)) :
    IsUnit p := by
  obtain ⟨r, hr, hp⟩ := (isUnit_iff_eq_C_of_isReduced).1 h
  have hp2 : p = C (coeff 0 p) := by
    ext m
    have h1 := congrArg (coeff m) hp
    rw [coeff_map, coeff_C] at h1
    rw [coeff_C]
    split_ifs with hm
    · rw [hm]
    · rw [if_neg hm] at h1
      simpa using h1
  have h0 : coeff 0 p ≠ 0 := by
    intro h0
    rw [hp2, h0] at h
    simp at h
  rw [hp2]
  exact (isUnit_iff_ne_zero.2 h0).map C

/-- The squared norm is irreducible over the real numbers. -/
lemma irrR : Irreducible (∑ i, X i * X i : MvPolynomial (Fin 8) ℝ) := by
  have hm : map Complex.ofRealHom (∑ i, X i * X i : MvPolynomial (Fin 8) ℝ) = ∑ i, X i * X i := by
    simp
  refine ⟨fun h => irrC.not_isUnit (hm ▸ h.map _), fun {a b} hab => ?_⟩
  rcases irrC.isUnit_or_isUnit (a := map Complex.ofRealHom a) (b := map Complex.ofRealHom b)
    (by rw [← hm, hab, map_mul]) with h | h
  · exact Or.inl (unit_of_map h)
  · exact Or.inr (unit_of_map h)

end B1

section B2

open MvPolynomial

/-- Every nonzero element of a factorial domain is a square times a squarefree element. -/
lemma sq_free {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R] (q : R) (hq : q ≠ 0) :
    ∃ s q0 : R, q = s ^ 2 * q0 ∧ Squarefree q0 := by
  induction q using (wellFounded_dvdNotUnit (α := R)).induction with
  | _ q ih =>
    by_cases h : Squarefree q
    · exact ⟨1, q, by ring, h⟩
    · unfold Squarefree at h
      push Not at h
      obtain ⟨x, ⟨y, hy⟩, hx⟩ := h
      have hy0 : y ≠ 0 := by rintro rfl; exact hq (by rw [hy, mul_zero])
      have hx0 : x ≠ 0 := by rintro rfl; exact hq (by rw [hy]; ring)
      obtain ⟨s, q0, h1, h2⟩ := ih y ⟨hy0, x * x, fun hu => hx (isUnit_of_mul_isUnit_left hu),
        by rw [hy]; ring⟩ hy0
      exact ⟨x * s, q0, by rw [hy, h1]; ring, h2⟩

/-- If a common multiplier turns every minor into a square and the minors generate a power of an
irreducible element, then the multiplier is a square up to that element. -/
lemma sq_class {R ι : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (S : Finset ι)
    (q N : R) (hN : Irreducible N) (hq : q ≠ 0) (m z : ι → R) (h : ∀ i, q * m i = z i ^ 2)
    (k : ℕ) (hk : k ≠ 0) (c : R) (hc : IsUnit c) (hs : ∑ i ∈ S, m i = c * N ^ k) :
    ∃ s c : R, IsUnit c ∧ (q = c * s ^ 2 ∨ q = c * N * s ^ 2) := by
  obtain ⟨s, q0, h1, h2⟩ := sq_free q hq
  have hs0 : s ≠ 0 := by rintro rfl; exact hq (by rw [h1]; ring)
  have hq0 : q0 ≠ 0 := by rintro rfl; exact hq (by rw [h1]; ring)
  have hd : ∀ i, q0 ∣ m i := by
    intro i
    have h3 : s ^ 2 ∣ z i ^ 2 := ⟨q0 * m i, by rw [← h i, h1]; ring⟩
    obtain ⟨y, hy⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 h3
    have h4 : q0 * m i = y ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hs0)
      rw [← mul_assoc, ← h1, h i, hy]; ring
    obtain ⟨w, hw⟩ := (h2.dvd_pow_iff_dvd two_ne_zero).1 (Dvd.intro _ h4)
    refine ⟨w ^ 2, ?_⟩
    apply mul_left_cancel₀ hq0
    rw [h4, hw]; ring
  have h5 : q0 ∣ N := by
    have : q0 ∣ c * N ^ k := hs ▸ Finset.dvd_sum fun i _ => hd i
    exact (h2.dvd_pow_iff_dvd hk).1 ((hc.dvd_mul_left).1 this)
  obtain ⟨e, he⟩ := h5
  rcases hN.isUnit_or_isUnit he with hu | hu
  · exact ⟨s, q0, hu, Or.inl (by rw [h1]; ring)⟩
  · obtain ⟨u, rfl⟩ := hu
    refine ⟨s, ↑u⁻¹, u⁻¹.isUnit, Or.inr ?_⟩
    rw [h1, he]
    linear_combination -(s ^ 2 * q0) * u.inv_mul

end B2

open OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1 (eval_scale sph hom_ext N_hom N_eval div_hom)

section B3
open MvPolynomial

/-- The minors of a symmetric projection of trace one vanish. -/
lemma rank1 {W : Matrix (Fin 8) (Fin 8) ℝ} (h1 : W.transpose = W) (h2 : W * W = W) (h3 : W.trace = 1)
    (k i j : Fin 8) : W k k * W i j = W k i * W k j := by
  have sy : ∀ a b, W a b = W b a := fun a b => congrFun (congrFun h1 b) a
  have sq : ∀ a b, ∑ c, W a c * W c b = W a b := fun a b => by
    have := congrFun (congrFun h2 a) b
    rwa [Matrix.mul_apply] at this
  have e1 : ∑ i, ∑ j, W i j * W i j = 1 := by
    rw [← h3, Matrix.trace]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, ← sq a a]
    exact Finset.sum_congr rfl fun b _ => by rw [sy b a]
  have e2 : ∑ i, ∑ j, W i j * (W k i * W k j) = W k k := by
    have : ∀ i, ∑ j, W i j * (W k i * W k j) = W k i * W i k := fun i => by
      rw [← sq i k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [sy b k]; ring
    simp only [this]
    exact sq k k
  have e3 : ∑ i, ∑ j, (W k i * W k j) * (W k i * W k j) = W k k * W k k := by
    have h5 : ∑ i, W k i * W k i = W k k := by
      conv_rhs => rw [← sq k k]
      exact Finset.sum_congr rfl fun b _ => by rw [sy b k]
    conv_rhs => rw [← h5]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have e4 : ∑ i, ∑ j, (W k k * W i j - W k i * W k j) ^ 2 = 0 := by
    have : ∀ i j, (W k k * W i j - W k i * W k j) ^ 2 = W k k * W k k * (W i j * W i j) -
        2 * W k k * (W i j * (W k i * W k j)) + (W k i * W k j) * (W k i * W k j) := fun i j => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, e2, e3]
    ring
  have e5 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)).1 e4 i
    (Finset.mem_univ i)
  have e6 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).1 e5 j (Finset.mem_univ j)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e6)

/-- A real polynomial that scales like a homogeneous one is homogeneous. -/
lemma homog_of_eval {p : MvPolynomial (Fin 8) ℝ} {d : ℕ}
    (h : ∀ (t : ℝ) (x : Fin 8 → ℝ), eval (fun i => t * x i) p = t ^ d * eval x p) : p.IsHomogeneous d := by
  have h0 : ∀ k, k ≠ d → homogeneousComponent k p = 0 := by
    intro k hk
    refine MvPolynomial.funext fun x => ?_
    let f : Polynomial ℝ := ∑ k ∈ Finset.range (p.totalDegree + 1),
      Polynomial.C (eval x (homogeneousComponent k p)) * Polynomial.X ^ k -
      Polynomial.C (eval x p) * Polynomial.X ^ d
    have hf : f = 0 := by
      refine Polynomial.funext fun t => ?_
      simp only [f, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
      have h1 := h t x
      conv_lhs at h1 => rw [← sum_homogeneousComponent p]
      rw [map_sum] at h1
      simp only [eval_scale (homogeneousComponent_isHomogeneous _ p)] at h1
      rw [sub_eq_zero, mul_comm (eval x p), ← h1]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have h2 := congrArg (fun q => Polynomial.coeff q k) hf
    simp only [f, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      if_neg hk, mul_zero, sub_zero, mul_ite, mul_one, Polynomial.coeff_zero, Finset.sum_ite_eq] at h2
    rw [map_zero]
    by_cases h3 : k ∈ Finset.range (p.totalDegree + 1)
    · rwa [if_pos h3] at h2
    · rw [homogeneousComponent_eq_zero k p (by simpa using h3), map_zero]
  have h1 : p = homogeneousComponent d p := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    by_cases h3 : d ∈ Finset.range (p.totalDegree + 1)
    · exact Finset.sum_eq_single_of_mem d h3 fun k _ hk => h0 k hk
    · rw [homogeneousComponent_eq_zero d p (by simpa using h3)]
      exact Finset.sum_eq_zero fun k hk => h0 k fun h => h3 (h ▸ hk)
  rw [h1]
  exact homogeneousComponent_isHomogeneous _ _

/-- A square root of a homogeneous polynomial is homogeneous. -/
lemma homog_sqrt {p : MvPolynomial (Fin 8) ℝ} {d : ℕ} (h : (p * p).IsHomogeneous (2 * d)) :
    p.IsHomogeneous d := by
  refine homog_of_eval fun t x => ?_
  let f : Polynomial ℝ := aeval (fun i => Polynomial.C (x i) * Polynomial.X) p
  have hf : ∀ t : ℝ, f.eval t = eval (fun i => t * x i) p := by
    intro t
    have := MvPolynomial.map_aeval (fun i => Polynomial.C (x i) * Polynomial.X)
      (Polynomial.evalRingHom t) p
    show Polynomial.evalRingHom t f = _
    rw [this, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    congr 1
    · ext c; simp
    · funext i
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
  have h1 : f ^ 2 = (Polynomial.C (eval x p) * Polynomial.X ^ d) ^ 2 := by
    refine Polynomial.funext fun t => ?_
    have h2 := eval_scale h t x
    rw [map_mul, map_mul, ← hf t] at h2
    rw [Polynomial.eval_pow, sq, h2, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hf1 : f.eval 1 = eval x p := by rw [hf]; simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
  · rw [← hf, h2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  · have h3 : eval x p = 0 := by
      have := hf1
      rw [h2] at this
      simp at this
      linarith
    rw [← hf, h2, h3]; simp

/-- A rank-one homogeneous projection is the square of a homogeneous polynomial field. -/
lemma root {d : ℕ} {w : Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 8) ℝ)}
    (hw : ∀ l i, (w l i).IsHomogeneous (2 * d))
    (hW : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (Matrix.of fun l i => eval u (w l i)).transpose =
        (Matrix.of fun l i => eval u (w l i)) ∧ (Matrix.of fun l i => eval u (w l i)) *
        (Matrix.of fun l i => eval u (w l i)) = (Matrix.of fun l i => eval u (w l i)) ∧
      (Matrix.of fun l i => eval u (w l i)).trace = 1) (hd : d ≠ 0) :
    ∃ (s : ℕ) (P : Fin 8 → MvPolynomial (Fin 8) ℝ), (∀ i, (P i).IsHomogeneous s) ∧
      ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => eval u (w l i)) = Matrix.vecMulVec (fun i => eval u (P i)) (fun i => eval u (P i)) := by
  obtain ⟨N, hN⟩ : ∃ N : MvPolynomial (Fin 8) ℝ, N = ∑ i, X i * X i := ⟨_, rfl⟩
  have hNh : N.IsHomogeneous 2 := hN ▸ N_hom
  have hNe : ∀ x, eval x N = ∑ i, x i * x i := fun x => by rw [hN, N_eval]
  have hNi : Irreducible N := hN ▸ irrR
  have hN0 : N ≠ 0 := hNi.ne_zero
  have hNp : Prime N := hNi.prime
  have hT : ∑ i, w i i = 1 * N ^ d := by
    refine hom_ext (n := 2 * d) (IsHomogeneous.sum _ _ _ fun i _ => hw i i) ?_ fun u hu => ?_
    · rw [one_mul]; exact hNh.pow d
    · rw [one_mul, map_pow, hNe, hu, one_pow, map_sum]
      exact (hW u hu).2.2
  have hm : ∀ k i j, w k k * w i j = w k i * w k j := fun k i j =>
    hom_ext (n := 2 * d + 2 * d) ((hw k k).mul (hw i j)) ((hw k i).mul (hw k j)) fun u hu => by
      rw [map_mul, map_mul]
      exact rank1 (hW u hu).1 (hW u hu).2.1 (hW u hu).2.2 k i j
  obtain ⟨k, hk⟩ : ∃ k, w k k ≠ 0 := by
    by_contra h
    push Not at h
    simp only [h, Finset.sum_const_zero, one_mul] at hT
    exact pow_ne_zero d hN0 hT.symm
  obtain ⟨x, hx⟩ : ∃ x, eval x (w k k) ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (MvPolynomial.funext fun x => by rw [h x, map_zero])
  have hxp : 0 < eval x (w k k) := by
    refine lt_of_le_of_ne ?_ (Ne.symm hx)
    have hx0 : x ≠ 0 := by
      rintro rfl
      have := eval_scale (hw k k) 0 0
      simp only [zero_mul] at this
      rw [zero_pow (by omega), zero_mul] at this
      exact hx this
    obtain ⟨r, hr, u, hu, rfl⟩ := sph hx0
    rw [eval_scale (hw k k)]
    refine mul_nonneg (by positivity) ?_
    have h1 := congrFun (congrFun (hW u hu).2.1 k) k
    rw [Matrix.mul_apply] at h1
    simp only [Matrix.of_apply] at h1
    rw [← h1]
    refine Finset.sum_nonneg fun j _ => ?_
    have h2 : eval u (w j k) = eval u (w k j) := congrFun (congrFun (hW u hu).1 k) j
    rw [h2]; exact mul_self_nonneg _
  obtain ⟨s, c, hc, h⟩ := sq_class Finset.univ (w k k) N hNi hk (fun i => w i i) (fun i => w k i)
    (fun i => by rw [hm, sq]) d hd 1 isUnit_one hT
  obtain ⟨c0, hc0, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).1 hc
  have hc0' : c0 ≠ 0 := hc0.ne_zero
  have hCC : ∀ {c : ℝ}, 0 < c → C (√c)⁻¹ * C (√c)⁻¹ * C c = (1 : MvPolynomial (Fin 8) ℝ) := by
    intro c hc
    rw [← C_mul, ← C_mul, ← C_1]
    congr 1
    rw [← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  have fin : ∀ (y : Fin 8 → MvPolynomial (Fin 8) ℝ) (e s : ℕ), 2 * d = 2 * e + 2 * s → 0 < c0 →
      (∀ i j, C c0 * w i j = N ^ e * (y i * y j)) → ∃ (s : ℕ) (P : Fin 8 → MvPolynomial (Fin 8) ℝ),
      (∀ i, (P i).IsHomogeneous s) ∧ ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => eval u (w l i)) = Matrix.vecMulVec (fun i => eval u (P i)) (fun i => eval u (P i)) := by
    intro y e s hes hcp hy
    have hP : ∀ i j, w i j = N ^ e * ((C (√c0)⁻¹ * y i) * (C (√c0)⁻¹ * y j)) := fun i j => by
      linear_combination (C (√c0)⁻¹ * C (√c0)⁻¹) * hy i j - w i j * hCC hcp
    refine ⟨s, fun i => C (√c0)⁻¹ * y i, fun i => ?_, fun u hu => ?_⟩
    · have h1 : ∀ e, (N ^ e * ((C (√c0)⁻¹ * y i) * (C (√c0)⁻¹ * y i))).IsHomogeneous (2 * e + 2 * s) →
          ((C (√c0)⁻¹ * y i) * (C (√c0)⁻¹ * y i)).IsHomogeneous (2 * s) := by
        intro e
        induction e with
        | zero => intro h; simpa using h
        | succ e ih =>
          intro h
          obtain ⟨Q, hQ, hQ2⟩ := div_hom (s := 2 * e + 2 * s) (P := N ^ (e + 1) * _)
            (by rwa [show 2 * e + 2 * s + 2 = 2 * (e + 1) + 2 * s by ring])
            (by rw [← hN, pow_succ']; exact Dvd.intro _ (mul_assoc _ _ _).symm)
          rw [← hN, pow_succ', mul_assoc] at hQ2
          exact ih (mul_left_cancel₀ hN0 hQ2 ▸ hQ)
      exact homog_sqrt (h1 e (hP i i ▸ hes ▸ hw i i))
    · ext i j
      rw [Matrix.of_apply, hP, map_mul, map_pow, hNe, hu, one_pow, one_mul, map_mul, Matrix.vecMulVec_apply]
  rcases h with h | h
  · have hcp : 0 < c0 := by
      rw [h, map_mul, map_pow, eval_C] at hxp
      exact pos_of_mul_pos_left hxp (sq_nonneg _)
    have hs0 : s ≠ 0 := by rintro rfl; exact hk (by rw [h]; ring)
    have hdv : ∀ i, s ∣ w k i := fun i =>
      (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1
        ⟨C c0 * w i i, by linear_combination -(hm k i i) + w i i * h⟩
    choose y hy using hdv
    refine fin y 0 d (by ring) hcp fun i j => ?_
    apply mul_left_cancel₀ (pow_ne_zero 2 hs0)
    have := hm k i j
    rw [h, hy i, hy j] at this
    linear_combination this
  · have hcp : 0 < c0 := by
      rw [h, map_mul, map_mul, map_pow, eval_C, hNe] at hxp
      have h1 : 0 ≤ (∑ i, x i * x i) * eval x s ^ 2 :=
        mul_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (sq_nonneg _)
      rw [mul_assoc] at hxp
      exact pos_of_mul_pos_left hxp h1
    have hs0 : s ≠ 0 := by rintro rfl; exact hk (by rw [h]; ring)
    have hdv : ∀ i, s ∣ w k i := fun i =>
      (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1
        ⟨C c0 * N * w i i, by linear_combination -(hm k i i) + w i i * h⟩
    choose y hy using hdv
    have h2 : ∀ i j, C c0 * N * w i j = y i * y j := fun i j => by
      apply mul_left_cancel₀ (pow_ne_zero 2 hs0)
      have := hm k i j
      rw [h, hy i, hy j] at this
      linear_combination this
    have h3 : ∀ i, N ∣ y i := fun i => by
      have : N ∣ y i * y i := ⟨C c0 * w i i, by linear_combination -(h2 i i)⟩
      exact (hNp.dvd_or_dvd this).elim id id
    choose z hz using h3
    refine fin z 1 (d - 1) (by omega) hcp fun i j => ?_
    apply mul_left_cancel₀ hN0
    have := h2 i j
    rw [hz i, hz j] at this
    linear_combination this

end B3

section B4
open MvPolynomial (eval)
open Matrix (mulVec)
open OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1 (jac_self jac_symm)

variable {Jac : (Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) → (Fin 8 → ℝ) → Matrix (Fin 8) (Fin 8) ℝ}
  {R : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ}

/-- Pair symmetry of the sectional form. -/
lemma sec (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k) (p x : Fin 8 → ℝ) :
    p ⬝ᵥ (Jac R x).mulVec p = x ⬝ᵥ (Jac R p).mulVec x := by
  have e : ∀ p x : Fin 8 → ℝ, p ⬝ᵥ (Jac R x).mulVec p =
      ∑ l, ∑ i, ∑ j, ∑ k, p l * p i * x j * x k * R i j k l := by
    intro p x
    simp only [hJ, mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [e, e]
  calc ∑ l, ∑ i, ∑ j, ∑ k, p l * p i * x j * x k * R i j k l
      = ∑ l, ∑ j, ∑ i, ∑ k, p l * p i * x j * x k * R i j k l :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ l, ∑ j, ∑ k, ∑ i, p l * p i * x j * x k * R i j k l :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ l, ∑ k, ∑ j, ∑ i, p l * p i * x j * x k * R i j k l :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ j, ∑ i, p l * p i * x j * x k * R i j k l := Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ l, ∑ i, p l * p i * x j * x k * R i j k l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, ∑ l, p l * p i * x j * x k * R i j k l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun l _ => by rw [h1 i j k l, h2 j i k l]; ring

/-- The Jacobi operator on a line. -/
lemma jac_line (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) (u w : Fin 8 → ℝ)
    (t : ℝ) : Jac R (u + t • w) = Jac R u + t • (Jac R (u + w) - Jac R u - Jac R w) + (t * t) • Jac R w := by
  ext l i
  simp only [hJ, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- Duality for an eigenvector field: first order variation. -/
lemma duality (hJ : ∀ S u, Jac S u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l)
    (hR : ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))) {t : ℝ} {P : Fin 8 → MvPolynomial (Fin 8) ℝ}
    (hP : ∀ x : Fin 8 → ℝ, (Jac R x).mulVec (fun i => eval x (P i)) = (t * (x ⬝ᵥ x)) • fun i => eval x (P i))
    {u : Fin 8 → ℝ} (hu : u ⬝ᵥ u = 1) (hn : (fun i => eval u (P i)) ⬝ᵥ (fun i => eval u (P i)) = 1) :
    (Jac R fun i => eval u (P i)).mulVec u = t • u := by
  set p := fun i => eval u (P i) with hp
  have hq : ∀ w : Fin 8 → ℝ, ∃ q : ℝ → Fin 8 → ℝ, Continuous q ∧
      ∀ s : ℝ, (fun i => eval (u + s • w) (P i)) = p + s • q s := by
    intro w
    have h1 : ∀ i, ∃ f : Polynomial ℝ, ∀ s : ℝ, eval (u + s • w) (P i) = p i + s * f.eval s := by
      intro i
      let f : Polynomial ℝ := MvPolynomial.aeval (fun i => Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) (P i)
      have hf : ∀ s : ℝ, f.eval s = eval (u + s • w) (P i) := by
        intro s
        have := MvPolynomial.map_aeval (fun i => Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X)
          (Polynomial.evalRingHom s) (P i)
        show Polynomial.evalRingHom s f = _
        rw [this, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
        congr 1
        · ext c; simp
        · funext i
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      obtain ⟨g, hg⟩ := Polynomial.X_dvd_sub_C (p := f)
      refine ⟨g, fun s => ?_⟩
      have h2 := congrArg (Polynomial.eval s) hg
      have h3 : f.coeff 0 = p i := by
        rw [Polynomial.coeff_zero_eq_eval_zero, hf]; simp [hp]
      rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, h3, hf] at h2
      linarith
    choose f hf using h1
    exact ⟨fun s i => (f i).eval s, continuous_pi fun i => (f i).continuous, fun s => by
      funext i; rw [hf]; rfl⟩
  have key : ∀ w : Fin 8 → ℝ, w ⬝ᵥ (Jac R p).mulVec u = w ⬝ᵥ (t • u) := by
    intro w
    obtain ⟨q, hqc, hq⟩ := hq w
    set A := Jac R u with hA
    set B := Jac R (u + w) - Jac R u - Jac R w with hB
    set C := Jac R w with hC
    have hAp : A.mulVec p = t • p := by
      have := hP u
      rw [hu, mul_one] at this
      exact this
    have hsy : ∀ v, p ⬝ᵥ A.mulVec v = t * (p ⬝ᵥ v) := fun v => by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, jac_symm hJ hR u, hAp, smul_dotProduct, smul_eq_mul]
    have hline : ∀ s : ℝ, s * ((p ⬝ᵥ B.mulVec p - 2 * t * (u ⬝ᵥ w)) + s * (p ⬝ᵥ B.mulVec (q s) +
        p ⬝ᵥ C.mulVec p + s * (p ⬝ᵥ C.mulVec (q s)) - 2 * t * (u ⬝ᵥ w) * (p ⬝ᵥ q s) - t * (w ⬝ᵥ w) -
        s * t * (w ⬝ᵥ w) * (p ⬝ᵥ q s))) = 0 := by
      intro s
      have h1 := congrArg (fun v => p ⬝ᵥ v) (hP (u + s • w))
      simp only [hq, jac_line hJ] at h1
      rw [← hA, ← hB, ← hC] at h1
      have hwu : w ⬝ᵥ u = u ⬝ᵥ w := dotProduct_comm _ _
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, hsy, hn, hu, hwu] at h1
      linear_combination h1
    have hz : p ⬝ᵥ B.mulVec p - 2 * t * (u ⬝ᵥ w) = 0 := by
      let φ : ℝ → ℝ := fun s => (p ⬝ᵥ B.mulVec p - 2 * t * (u ⬝ᵥ w)) + s * (p ⬝ᵥ B.mulVec (q s) +
        p ⬝ᵥ C.mulVec p + s * (p ⬝ᵥ C.mulVec (q s)) - 2 * t * (u ⬝ᵥ w) * (p ⬝ᵥ q s) - t * (w ⬝ᵥ w) -
        s * t * (w ⬝ᵥ w) * (p ⬝ᵥ q s))
      have hd : ∀ v : Fin 8 → ℝ, Continuous fun s => v ⬝ᵥ q s := fun v => by
        unfold dotProduct
        exact continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hqc)
      have hdm : ∀ M : Matrix (Fin 8) (Fin 8) ℝ, Continuous fun s => p ⬝ᵥ M.mulVec (q s) := fun M => by
        simp only [Matrix.dotProduct_mulVec]
        exact hd _
      have hφ : Continuous φ := by
        have a1 := hd p
        have a2 := hdm B
        have a3 := hdm C
        simp only [φ]
        fun_prop
      have h0 : φ = fun _ => 0 := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hφ continuous_const
        fun s hs => (mul_eq_zero.1 (hline s)).resolve_left hs
      have := congrFun h0 0
      simpa [φ] using this
    have h3 : p ⬝ᵥ B.mulVec p = 2 * (w ⬝ᵥ (Jac R p).mulVec u) := by
      rw [hB, hC, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub,
        sec hJ hR.1 hR.2.1 p (u + w), sec hJ hR.1 hR.2.1 p u, sec hJ hR.1 hR.2.1 p w, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
      have : u ⬝ᵥ (Jac R p).mulVec w = w ⬝ᵥ (Jac R p).mulVec u := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, jac_symm hJ hR p, dotProduct_comm]
      rw [this]; ring
    rw [dotProduct_smul, dotProduct_comm w u, smul_eq_mul]
    linarith
  funext i
  have := key (Pi.single i 1)
  simpa using this

end B4

section B5
open MvPolynomial (eval)
open OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1 (jac_self jac_symm)

theorem main : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro R t d w hR hw hW
  obtain ⟨Jac, hJ⟩ : ∃ Jac : (Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ) → (Fin 8 → ℝ) →
      Matrix (Fin 8) (Fin 8) ℝ, ∀ S u, Jac S u =
        Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l := ⟨_, fun _ _ => rfl⟩
  have hd : d ≠ 0 := by
    rintro rfl
    have hc : ∀ u l i, eval u (w l i) = eval (0 : Fin 8 → ℝ) (w l i) := fun u l i => by
      have h := eval_scale (hw l i) 0 u
      simp only [zero_mul, mul_zero, pow_zero, one_mul] at h
      exact h.symm
    have hz : ∀ i, eval (0 : Fin 8 → ℝ) (w i i) = 0 := fun i => by
      have h := congrFun (hW (Pi.single i 1) (by simp [Pi.single_apply])).2.2.1 i
      simpa [hc] using h
    have h := (hW (Pi.single 0 1) (by simp [Pi.single_apply])).2.2.2.1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, hc, hz, Finset.sum_const_zero] at h
    exact zero_ne_one h
  obtain ⟨s, P, hP, hPE⟩ := root hw (fun u hu => ⟨(hW u hu).1, (hW u hu).2.1, (hW u hu).2.2.2.1⟩) hd
  refine ⟨s, P, ?_, hP, hPE⟩
  have hvv : ∀ x y : Fin 8 → ℝ, (Matrix.vecMulVec x x).mulVec y = (x ⬝ᵥ y) • x := by
    intro x y
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- the unit field
  have hn : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (fun i => eval u (P i)) ⬝ᵥ (fun i => eval u (P i)) = 1 := by
    intro u hu
    have h := (hW u hu).2.2.2.1
    rw [hPE u hu, Matrix.trace_vecMulVec] at h
    exact h
  have ht : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → (fun i => eval u (P i)) ⬝ᵥ u = 0 := by
    intro u hu
    have h := (hW u hu).2.2.1
    rw [hPE u hu, hvv] at h
    refine (smul_eq_zero.1 h).resolve_right fun h0 => ?_
    have := hn u hu
    rw [h0] at this
    simp at this
  have he : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (Jac R u).mulVec (fun i => eval u (P i)) = t • fun i => eval u (P i) := by
    intro u hu
    have h := (hW u hu).2.2.2.2.1
    rw [← hJ, hPE u hu] at h
    have h2 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M.mulVec (fun i => eval u (P i))) h
    simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hvv, hn u hu, one_smul] at h2
    exact h2
  have hall : ∀ x : Fin 8 → ℝ, (Jac R x).mulVec (fun i => eval x (P i)) = (t * (x ⬝ᵥ x)) • fun i => eval x (P i) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have : Jac R 0 = 0 := by rw [hJ]; ext; simp
      rw [this]; simp
    · obtain ⟨r, hr, u, hu, hxu⟩ := sph hx
      have h1 : Jac R x = (r * r) • Jac R u := by
        rw [hJ, hJ, hxu]; ext l i
        simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      have h2 : (fun i => eval x (P i)) = r ^ s • fun i => eval u (P i) := by
        funext i
        rw [hxu, eval_scale (hP i)]; rfl
      have h3 : x ⬝ᵥ x = r * r := by
        rw [hxu, ← mul_one (r * r), ← hu]
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, h2, h3, Matrix.smul_mulVec, Matrix.mulVec_smul, he u hu]
      module
  -- the second iterate
  have hit : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      ((fun i => eval (fun i => eval u (P i)) (P i)) ⬝ᵥ u) ^ 2 = 1 := by
    intro u hu
    set p := fun i => eval u (P i) with hp
    have hpu : ∑ i, p i * p i = 1 := hn u hu
    have h1 : (Jac R p).mulVec u = t • u := duality hJ hR hall hu (hn u hu)
    have h2 := (hW p hpu).2.2.2.2.2 u (ht u hu) (by rw [← hJ]; exact h1)
    rw [hPE p hpu, hvv] at h2
    have h3 := congrArg (fun v => v ⬝ᵥ u) h2
    simp only [smul_dotProduct, smul_eq_mul] at h3
    rw [sq, h3]
    exact hu
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  let v : ℝ → Fin 8 → ℝ := fun s => ![Real.cos s, Real.sin s, 0, 0, 0, 0, 0, 0]
  have hv : ∀ s, ∑ i, v s i * v s i = 1 := fun s => by
    simp only [Fin.sum_univ_eight, v, Matrix.cons_val]
    nlinarith [Real.sin_sq_add_cos_sq s]
  have hvc : Continuous v := continuous_pi fun i => by
    fin_cases i <;> simp [v] <;> fun_prop
  let g : ℝ → ℝ := fun s => (fun i => eval (fun i => eval (v s) (P i)) (P i)) ⬝ᵥ v s
  have hPc : ∀ i, Continuous fun x : Fin 8 → ℝ => eval x (P i) := fun i => MvPolynomial.continuous_eval (P i)
  have hg : Continuous g := by
    simp only [g, dotProduct]
    refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ((continuous_apply i).comp hvc)
    exact (hPc i).comp (continuous_pi fun j => (hPc j).comp hvc)
  have hpi : v Real.pi = -v 0 := by
    funext i
    fin_cases i <;> simp [v]
  have hgp : g Real.pi = -g 0 := by
    have h1 : (fun i => eval (v Real.pi) (P i)) = fun i => eval (v 0) (P i) := by
      funext i
      have h2 := eval_scale (hP i) (-1) (v 0)
      rw [hodd.neg_one_pow, one_mul] at h2
      rw [← h2, hpi]
      congr 2
      funext j; simp
    simp only [g, h1]
    rw [hpi, dotProduct_neg]
  have h0 : ∃ s, g s = 0 := by
    have h1 := hg.continuousOn (s := Set.uIcc 0 Real.pi)
    have h2 := intermediate_value_uIcc h1
    have h3 : (0 : ℝ) ∈ Set.uIcc (g 0) (g Real.pi) := by
      rw [hgp, Set.mem_uIcc]
      rcases le_total (g 0) 0 with h | h
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    obtain ⟨s, -, hs⟩ := h2 h3
    exact ⟨s, hs⟩
  obtain ⟨s, hs⟩ := h0
  have := hit (v s) (hv s)
  change (g s) ^ 2 = 1 at this
  rw [hs] at this
  norm_num at this

end B5

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 :=
  OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1.main
