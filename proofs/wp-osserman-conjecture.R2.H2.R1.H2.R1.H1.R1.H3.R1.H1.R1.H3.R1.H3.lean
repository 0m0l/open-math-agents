import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-
Factorial descent for a homogeneous rank-two tangent projection on R^8 spanned by two odd polynomial
fields. The product of the squared norms is a square, so the projection is the real part of F F^*
with F a complex polynomial vector. Conjugate prime pairs are removed over the complex numbers. The
degree-two outcome is excluded by a zero of an odd complex function on a two-sphere, and the
degree-one outcome gives the two linear fields.
-/

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3

section Part1

open MvPolynomial

/-- A continuous odd complex function on punctured `R^8` has a zero (lifting on a hemisphere
of a two-sphere). -/
lemma odd_zero (f : (Fin 8 → ℝ) → ℂ) (hc : Continuous f)
    (odd : ∀ x, x ≠ 0 → f (-x) = -f x) : ∃ x, x ≠ 0 ∧ f x = 0 := by
  by_contra! hnone
  let v : ℂ → Fin 8 → ℝ := fun z => ![2 * z.re, 2 * z.im, 1 - Complex.normSq z, 0, 0, 0, 0, 0]
  have hv0 : ∀ z, v z ≠ 0 := by
    intro z h
    have h0 : 2 * z.re = 0 := congrFun h 0
    have h1 : 2 * z.im = 0 := congrFun h 1
    have h2 : 1 - Complex.normSq z = 0 := congrFun h 2
    rw [Complex.normSq_apply, show z.re = 0 by linarith, show z.im = 0 by linarith] at h2
    norm_num at h2
  have hvc : Continuous v := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [v, Complex.normSq_apply] <;> fun_prop
  have hve : ∀ z, Complex.normSq z = 1 → v (-z) = -v z := by
    intro z hz
    funext i
    fin_cases i <;> simp [v, Complex.normSq_neg, hz]
  let g : ℂ → ℂ := fun z => f (v z)
  have hg : Continuous g := hc.comp hvc
  have hnonzero (z : ℂ) : g z ≠ 0 := hnone _ (hv0 z)
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) := by
    change SimplyConnectedSpace (Set.univ : Set ℂ)
    let _ : ContractibleSpace (Set.univ : Set ℂ) :=
      (convex_univ : Convex ℝ (Set.univ : Set ℂ)).contractibleSpace Set.univ_nonempty
    infer_instance
  obtain ⟨L, hL, hLift⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    hg.continuousOn (by simpa [Set.mem_image] using hnonzero)
  have hLc : Continuous L := continuousOn_univ.mp hL
  have he (z : ℂ) : Complex.exp (L z) = g z := hLift (Set.mem_univ z)
  let ζ (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hζc : Continuous ζ := by unfold ζ; fun_prop
  have hζ (t : ℝ) : Complex.normSq (ζ t) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hex (t : ℝ) : Complex.exp (L (-ζ t) - L (ζ t)) = -1 := by
    have h : g (-ζ t) = -g (ζ t) := by
      show f (v (-ζ t)) = -f (v (ζ t))
      rw [hve _ (hζ t), odd _ (hv0 _)]
    rw [Complex.exp_sub, he, he, h, neg_div, div_self (hnonzero _)]
  let d (t : ℝ) : ℝ := (L (-ζ t) - L (ζ t)).im
  have hd : Continuous d := Complex.continuous_im.comp ((hLc.comp hζc.neg).sub (hLc.comp hζc))
  have h0 : ζ 0 = 1 := by simp [ζ]
  have hπ : ζ Real.pi = -1 := Complex.exp_pi_mul_I
  have flip : d Real.pi = -d 0 := by
    simp only [d, hπ, h0, neg_neg, Complex.sub_im]
    ring
  have hz : ∃ t, d t = 0 := by
    by_cases hh : d 0 ≤ 0
    · exact intermediate_value_univ 0 Real.pi hd (show (0 : ℝ) ∈ Set.Icc (d 0) (d Real.pi) from
        ⟨hh, by rw [flip]; linarith⟩)
    · exact intermediate_value_univ Real.pi 0 hd (show (0 : ℝ) ∈ Set.Icc (d Real.pi) (d 0) from
        ⟨by rw [flip]; linarith, by linarith⟩)
  obtain ⟨t, ht⟩ := hz
  have h := congrArg Complex.re (hex t)
  rw [Complex.exp_re, show (L (-ζ t) - L (ζ t)).im = 0 from ht,
    Real.cos_zero, mul_one, Complex.neg_re, Complex.one_re] at h
  linarith [Real.exp_pos (L (-ζ t) - L (ζ t)).re]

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

/-- A complex polynomial whose modulus is homogeneous along a real line is homogeneous there. -/
lemma scal (F : MvPolynomial (Fin 8) ℂ) (s : ℕ) (x : Fin 8 → ℝ)
    (h : ∀ t : ℝ, t ≠ 0 → Complex.normSq (eval (fun i => ((t * x i : ℝ) : ℂ)) F) =
      t ^ (2 * s) * Complex.normSq (eval (fun i => ((x i : ℝ) : ℂ)) F)) (t : ℝ) :
    eval (fun i => ((t * x i : ℝ) : ℂ)) F = (t : ℂ) ^ s * eval (fun i => ((x i : ℝ) : ℂ)) F := by
  let f : Polynomial ℂ := aeval (fun i => Polynomial.C (x i : ℂ) * Polynomial.X) F
  have hf : ∀ t : ℝ, f.eval (t : ℂ) = eval (fun i => ((t * x i : ℝ) : ℂ)) F := by
    intro t
    have := MvPolynomial.map_aeval (fun i => Polynomial.C (x i : ℂ) * Polynomial.X)
      (Polynomial.evalRingHom (t : ℂ)) F
    show Polynomial.evalRingHom (t : ℂ) f = _
    rw [this, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    congr 1
    · ext c; simp
    · funext i
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Complex.ofReal_mul]
      ring
  set κ := eval (fun i => ((x i : ℝ) : ℂ)) F with hκ
  have hf1 : f.eval 1 = κ := by
    have := hf 1
    simpa using this
  have key : f * f.map (starRingEnd ℂ) =
      Polynomial.C ((Complex.normSq κ : ℝ) : ℂ) * Polynomial.X ^ (2 * s) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.Infinite.mono (s := (fun t : ℝ => (t : ℂ)) '' (Set.Ioi (0 : ℝ))) ?_
      ((Set.Ioi_infinite 0).image (Complex.ofReal_injective.injOn))
    rintro _ ⟨t, ht, rfl⟩
    have h2 : (f.map (starRingEnd ℂ)).eval (t : ℂ) = starRingEnd ℂ (f.eval (t : ℂ)) := by
      have := Polynomial.eval₂_at_apply (p := f) (starRingEnd ℂ) (t : ℂ)
      rwa [Complex.conj_ofReal, ← Polynomial.eval_map] at this
    show (f * f.map (starRingEnd ℂ)).eval (t : ℂ) = _
    rw [Polynomial.eval_mul, h2, Complex.mul_conj, hf, h t (ne_of_gt ht)]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
  rw [← hf]
  by_cases h0 : κ = 0
  · have : f = 0 := by
      rw [h0] at key
      simp only [map_zero, Complex.ofReal_zero, zero_mul, mul_eq_zero] at key
      rcases key with h | h
      · exact h
      · exact (Polynomial.map_eq_zero_iff (starRingEnd ℂ).injective).1 h
    rw [this, h0]; simp
  · have hκ0 : ((Complex.normSq κ : ℝ) : ℂ) ≠ 0 := by
      simpa using h0
    have hd : f ∣ Polynomial.X ^ (2 * s) := by
      have h1 : f ∣ Polynomial.C ((Complex.normSq κ : ℝ) : ℂ) * Polynomial.X ^ (2 * s) :=
        ⟨_, key.symm⟩
      exact ((Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hκ0)).dvd_mul_left).1 h1
    obtain ⟨j, -, u, hu⟩ := (dvd_prime_pow Polynomial.prime_X _).1 hd
    obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.1 u.isUnit
    have hev : ∀ z : ℂ, f.eval z * c = z ^ j := fun z => by
      have := congrArg (Polynomial.eval z) hu
      rwa [Polynomial.eval_mul, ← hcu, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        at this
    have hc0 : c ≠ 0 := hc.ne_zero
    have h1 : κ * c = 1 := by rw [← hf1, hev, one_pow]
    have hev2 : ∀ z : ℂ, f.eval z = z ^ j * κ := fun z => by
      apply mul_right_cancel₀ hc0
      rw [hev, mul_assoc, h1, mul_one]
    have hj : j = s := by
      have h2 := h 2 two_ne_zero
      rw [← hf, hev2, map_mul, map_pow] at h2
      have h3 := mul_right_cancel₀ (Complex.normSq_pos.2 h0).ne' h2
      have h4 : Complex.normSq ((2 : ℝ) : ℂ) = 2 ^ 2 := by rw [Complex.normSq_ofReal]; norm_num
      rw [h4, ← pow_mul] at h3
      have := pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h3
      omega
    rw [hev2, hj]

end Part1

section Part2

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

/-- The division step of the descent. -/
lemma dstep {R : Type*} [CommRing R] [IsDomain R] (σ : R →+* R)
    {w : Fin 8 → Fin 8 → R} {F : Fin 8 → R} {d r : R} (hr : Prime r) (hrd : r ∣ d)
    (h : ∀ i j, F i * σ (F j) + σ (F i) * F j = d * w i j) (h2 : IsUnit (2 : R)) :
    ∃ G : Fin 8 → R, (∀ i, F i = r * G i) ∨ (∀ i, σ (F i) = r * G i) := by
  have hii : ∀ i, r ∣ F i ∨ r ∣ σ (F i) := by
    intro i
    have h1 : r ∣ 2 * (F i * σ (F i)) := by
      rw [show 2 * (F i * σ (F i)) = d * w i i by rw [← h i i]; ring]
      exact hrd.mul_right _
    exact hr.dvd_or_dvd ((h2.dvd_mul_left).1 h1)
  have key : (∀ i, r ∣ F i) ∨ (∀ i, r ∣ σ (F i)) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨i, hi⟩, j, hj⟩ := hc
    have h1 := (hii i).resolve_left hi
    have h3 : r ∣ F i * σ (F j) + σ (F i) * F j := h i j ▸ hrd.mul_right _
    have h4 : r ∣ F i * σ (F j) := (dvd_add_left (h1.mul_right _)).1 h3
    rcases hr.dvd_or_dvd h4 with h5 | h5
    · exact hi h5
    · exact hj h5
  rcases key with hk | hk
  · choose G hG using hk
    exact ⟨G, Or.inl hG⟩
  · choose G hG using hk
    exact ⟨G, Or.inr hG⟩

/-- Descent for primes that do not divide all entries. -/
lemma descD {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (σ : R →+* R) (hσ : ∀ x, σ (σ x) = x) (h2 : IsUnit (2 : R))
    {w : Fin 8 → Fin 8 → R} (d : R) :
    d ≠ 0 → σ d = d → (∀ r, Prime r → r ∣ d → ¬ ∀ i j, r ∣ w i j) →
    ∀ F : Fin 8 → R, (∀ i j, F i * σ (F j) + σ (F i) * F j = d * w i j) →
    ∃ (G : Fin 8 → R) (c : R), IsUnit c ∧ σ c = c ∧
      ∀ i j, G i * σ (G j) + σ (G i) * G j = c * w i j := by
  induction d using (wellFounded_dvdNotUnit (α := R)).induction with
  | _ d ih =>
    intro hd0 hdσ hp F hF
    by_cases hu : IsUnit d
    · exact ⟨F, d, hu, hdσ, hF⟩
    obtain ⟨r, hr, hrd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd0
    have hrp : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.1 hr
    let e : R ≃+* R := RingEquiv.ofRingHom σ σ (RingHom.ext hσ) (RingHom.ext hσ)
    have hrp' : Prime (σ r) := (MulEquiv.prime_iff (e : R ≃* R)).2 hrp
    have hrd' : σ r ∣ d := by rw [← hdσ]; exact map_dvd σ hrd
    have hr0 : r ≠ 0 := hrp.ne_zero
    have hr0' : σ r ≠ 0 := hrp'.ne_zero
    obtain ⟨d1, hd1⟩ := hrd
    obtain ⟨G, hG⟩ : ∃ G : Fin 8 → R, ∀ i j,
        r * σ r * (G i * σ (G j) + σ (G i) * G j) = d * w i j := by
      obtain ⟨G, hG | hG⟩ := dstep σ hrp ⟨d1, hd1⟩ hF h2
      · refine ⟨G, fun i j => ?_⟩
        rw [← hF i j, hG i, hG j, map_mul, map_mul]; ring
      · refine ⟨G, fun i j => ?_⟩
        have hG' : ∀ i, F i = σ r * σ (G i) := fun i => by rw [← map_mul, ← hG i, hσ]
        rw [← hF i j, hG i, hG j, hG' i, hG' j]; ring
    have h3 : ∀ i j, σ r * (G i * σ (G j) + σ (G i) * G j) = d1 * w i j := fun i j => by
      apply mul_left_cancel₀ hr0
      rw [← mul_assoc, hG i j, hd1]; ring
    have h4 : σ r ∣ d1 := by
      by_contra hn
      exact hp _ hrp' hrd' fun i j =>
        (hrp'.dvd_or_dvd (Dvd.intro _ (h3 i j))).resolve_left hn
    obtain ⟨d2, hd2⟩ := h4
    have hdd : d = r * σ r * d2 := by rw [hd1, hd2]; ring
    have hd20 : d2 ≠ 0 := by rintro rfl; exact hd0 (by rw [hdd, mul_zero])
    refine ih d2 ⟨hd20, r * σ r, fun h => hrp.not_isUnit (isUnit_of_mul_isUnit_left h),
      by rw [hdd]; ring⟩ hd20 ?_ ?_ G ?_
    · apply mul_left_cancel₀ (mul_ne_zero hr0 hr0')
      rw [← hdd]
      conv_rhs => rw [← hdσ, hdd]
      rw [map_mul, map_mul, hσ]; ring
    · intro p hpp hpd
      exact hp p hpp (hdd ▸ hpd.mul_left _)
    · intro i j
      apply mul_left_cancel₀ hr0'
      rw [h3 i j, hd2]; ring

/-- Descent with one real prime `N` that may divide all entries. -/
lemma descN {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (σ : R →+* R) (hσ : ∀ x, σ (σ x) = x) (h2 : IsUnit (2 : R))
    {w : Fin 8 → Fin 8 → R} {N : R} (hN : Prime N) (hNσ : σ N = N)
    (hw : ∀ r, Prime r → (∀ i j, r ∣ w i j) → N ∣ r) (d : R) (hd0 : d ≠ 0) (hdσ : σ d = d)
    (hNd : ¬ N ∣ d) : ∀ (k : ℕ) (F : Fin 8 → R),
    (∀ i j, F i * σ (F j) + σ (F i) * F j = N ^ k * d * w i j) →
    ∃ (G : Fin 8 → R) (c : R), IsUnit c ∧ σ c = c ∧
      ((∀ i j, G i * σ (G j) + σ (G i) * G j = c * w i j) ∨
        ∃ w' : Fin 8 → Fin 8 → R, (∀ i j, w i j = N * w' i j) ∧
          ∀ i j, G i * σ (G j) + σ (G i) * G j = c * w' i j) := by
  have step : ∀ (k : ℕ) (F : Fin 8 → R),
      (∀ i j, F i * σ (F j) + σ (F i) * F j = N ^ (k + 1) * d * w i j) →
      ∃ G : Fin 8 → R, ∀ i j, N * (G i * σ (G j) + σ (G i) * G j) = N ^ k * d * w i j := by
    intro k F hF
    have hq : ∀ G : Fin 8 → R, (∀ i j, N * N * (G i * σ (G j) + σ (G i) * G j) =
        N ^ (k + 1) * d * w i j) →
        ∃ G : Fin 8 → R, ∀ i j, N * (G i * σ (G j) + σ (G i) * G j) = N ^ k * d * w i j :=
      fun G hG => ⟨G, fun i j => by
        apply mul_left_cancel₀ hN.ne_zero
        rw [← mul_assoc, hG i j]; ring⟩
    obtain ⟨G, hG | hG⟩ := dstep σ hN ⟨N ^ k * d, by ring⟩ hF h2
    · refine hq G fun i j => ?_
      rw [← hF i j, hG i, hG j, map_mul, map_mul, hNσ]; ring
    · refine hq G fun i j => ?_
      have hG' : ∀ i, F i = N * σ (G i) := fun i => by rw [← hNσ, ← map_mul, ← hG i, hσ]
      rw [← hF i j, hG i, hG j, hG' i, hG' j]; ring
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    intro F hF
    obtain ⟨G, c, hc, hcσ, hG⟩ := descD σ hσ h2 d hd0 hdσ
      (fun r hr hrd hrw => hNd ((hw r hr hrw).trans hrd)) F (by simpa using hF)
    exact ⟨G, c, hc, hcσ, Or.inl hG⟩
  | one =>
    intro F hF
    obtain ⟨G, hG⟩ := step 0 F hF
    have hdv : ∀ i j, N ∣ w i j := fun i j => by
      have : N ∣ d * w i j := ⟨_, by rw [hG i j]; ring⟩
      exact (hN.dvd_or_dvd this).resolve_left hNd
    choose w' hw' using hdv
    obtain ⟨G', c, hc, hcσ, hG'⟩ := descD σ hσ h2 (w := w') d hd0 hdσ
      (fun r hr hrd hrw => hNd ((hw r hr fun i j => by
        rw [hw' i j]; exact (hrw i j).mul_left _).trans hrd)) G (fun i j => by
        apply mul_left_cancel₀ hN.ne_zero
        rw [hG i j, hw' i j]; ring)
    exact ⟨G', c, hc, hcσ, Or.inr ⟨w', hw', hG'⟩⟩
  | more k ih _ =>
    intro F hF
    obtain ⟨G, hG⟩ := step (k + 1) F hF
    exact ih G fun i j => by
      apply mul_left_cancel₀ hN.ne_zero
      rw [hG i j]; ring

end Part2

section Part3

open MvPolynomial Matrix

lemma eval_scale {P : MvPolynomial (Fin 8) ℝ} {n : ℕ} (h : P.IsHomogeneous n) (t : ℝ)
    (x : Fin 8 → ℝ) : eval (fun i => t * x i) P = t ^ n * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = n := by
    have := h (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

lemma sph {x : Fin 8 → ℝ} (hx : x ≠ 0) : ∃ r : ℝ, 0 < r ∧ ∃ u : Fin 8 → ℝ,
    ∑ i, u i * u i = 1 ∧ x = fun i => r * u i := by
  have hp : 0 < ∑ i, x i * x i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
  have hr := Real.sqrt_pos.2 hp
  refine ⟨_, hr, fun i => (√(∑ i, x i * x i))⁻¹ * x i, ?_, ?_⟩
  · have : ∀ i, (√(∑ i, x i * x i))⁻¹ * x i * ((√(∑ i, x i * x i))⁻¹ * x i) =
        (√(∑ i, x i * x i) * √(∑ i, x i * x i))⁻¹ * (x i * x i) := fun i => by
      rw [mul_inv]; ring
    simp only [this, ← Finset.mul_sum]
    rw [Real.mul_self_sqrt hp.le]
    exact inv_mul_cancel₀ hp.ne'
  · funext i
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

lemma hom_ext {f g : MvPolynomial (Fin 8) ℝ} {n : ℕ} (hf : f.IsHomogeneous n)
    (hg : g.IsHomogeneous n) (h : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → eval u f = eval u g) :
    f = g := by
  have h1 : X 0 * f = X 0 * g := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_mul, map_mul, eval_X]
    by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨r, -, u, hu, rfl⟩ := sph hx
      rw [eval_scale hf, eval_scale hg, h u hu]
  exact mul_left_cancel₀ (X_ne_zero 0) h1

lemma vv (a b c d : Fin 8 → ℝ) :
    vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A rank-two orthogonal projection written with two orthogonal vectors of its image. -/
lemma proj_two {Q : Matrix (Fin 8) (Fin 8) ℝ} (h1 : Q.transpose = Q) (h2 : Q * Q = Q)
    (h3 : Q.trace = 2) {p q : Fin 8 → ℝ} (hp : Q.mulVec p = p) (hq : Q.mulVec q = q)
    (hpq : p ⬝ᵥ q = 0) (i j : Fin 8) :
    (q ⬝ᵥ q) * (p i * p j) + (p ⬝ᵥ p) * (q i * q j) = (p ⬝ᵥ p) * (q ⬝ᵥ q) * Q i j := by
  have hqp : q ⬝ᵥ p = 0 := by rw [dotProduct_comm]; exact hpq
  have e1 : ∀ v : Fin 8 → ℝ, Q.mulVec v = v → Q * vecMulVec v v = vecMulVec v v := fun v hv => by
    rw [Matrix.mul_vecMulVec, hv]
  have e2 : ∀ v : Fin 8 → ℝ, Q.mulVec v = v → vecMulVec v v * Q = vecMulVec v v := fun v hv => by
    rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, h1, hv]
  have ht : ∀ v : Fin 8 → ℝ, (vecMulVec v v).trace = v ⬝ᵥ v := fun v => by
    simp [Matrix.trace, vecMulVec_apply, dotProduct]
  obtain ⟨D, hD⟩ : ∃ D, D = ((p ⬝ᵥ p) * (q ⬝ᵥ q)) • Q - (q ⬝ᵥ q) • vecMulVec p p -
    (p ⬝ᵥ p) • vecMulVec q q := ⟨_, rfl⟩
  have hDt : D.transpose = D := by
    rw [hD]
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, h1, Matrix.transpose_vecMulVec]
  have hDD : D * D = ((p ⬝ᵥ p) * (q ⬝ᵥ q)) • D := by
    rw [hD]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, h2, e1 p hp,
      e1 q hq, e2 p hp, e2 q hq, vv, hpq, hqp, zero_smul, smul_zero]
    module
  have hDtr : D.trace = 0 := by
    rw [hD]
    simp only [Matrix.trace_sub, Matrix.trace_smul, h3, ht, smul_eq_mul]
    ring
  have hz : ∑ i, ∑ j, D i j * D i j = 0 := by
    have : (D * D.transpose).trace = 0 := by rw [hDt, hDD, Matrix.trace_smul, hDtr, smul_zero]
    simpa [Matrix.trace, Matrix.mul_apply] using this
  have h0 : D i j = 0 := by
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_self_nonneg (D i j)).1 hz i (Finset.mem_univ i)
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_self_nonneg (D i j)).1 h4 j (Finset.mem_univ j))
  rw [hD] at h0
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul] at h0
  linarith

lemma ev_real (p : MvPolynomial (Fin 8) ℝ) (x : Fin 8 → ℝ) :
    eval (fun i => ((x i : ℝ) : ℂ)) (map Complex.ofRealHom p) = ((eval x p : ℝ) : ℂ) :=
  (MvPolynomial.map_eval Complex.ofRealHom x p).symm

lemma ev_conj (p : MvPolynomial (Fin 8) ℂ) (x : Fin 8 → ℝ) :
    eval (fun i => ((x i : ℝ) : ℂ)) (map (starRingEnd ℂ) p) =
      starRingEnd ℂ (eval (fun i => ((x i : ℝ) : ℂ)) p) := by
  rw [MvPolynomial.map_eval]
  congr 2
  funext i
  simp

lemma ev_diff (p : MvPolynomial (Fin 8) ℂ) :
    Differentiable ℝ (fun x : Fin 8 → ℝ => eval (fun i => ((x i : ℝ) : ℂ)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (Complex.ofRealCLM.differentiable.comp (differentiable_apply i))

/-- A polynomial that is homogeneous of degree one on real lines is a linear form. -/
lemma lin (p : MvPolynomial (Fin 8) ℂ)
    (h : ∀ x : Fin 8 → ℝ, x ≠ 0 → ∀ t : ℝ, eval (fun i => ((t * x i : ℝ) : ℂ)) p =
      (t : ℂ) * eval (fun i => ((x i : ℝ) : ℂ)) p) :
    ∃ M : Fin 8 → ℂ, ∀ x : Fin 8 → ℝ, x ≠ 0 →
      eval (fun i => ((x i : ℝ) : ℂ)) p = ∑ j, (x j : ℂ) * M j := by
  set f := fun x : Fin 8 → ℝ => eval (fun i => ((x i : ℝ) : ℂ)) p with hf
  let L := fderiv ℝ f 0
  refine ⟨fun j => L (Pi.single j 1), fun x hx => ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
  have h2 : HasFDerivAt f L ((0 : ℝ) • x) := by
    rw [zero_smul]; exact (ev_diff p 0).hasFDerivAt
  have h3 : HasDerivAt (f ∘ fun t : ℝ => t • x) (L x) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) h2 h1
  have h4 : (f ∘ fun t : ℝ => t • x) = fun t : ℝ => (t : ℂ) * f x := by
    funext t; exact h x hx t
  have h5 : HasDerivAt (fun t : ℝ => (t : ℂ) * f x) (1 * f x) 0 :=
    (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (f x)
  rw [h4] at h3
  have h6 : f x = L x := by rw [← one_mul (f x)]; exact h5.unique h3
  show f x = _
  rw [h6]
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (x j) : Fin 8 → ℝ) = x j • Pi.single j 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, Complex.real_smul]

end Part3

section Part4

open MvPolynomial Matrix

/-- The product of the two squared norms is a square. -/
lemma prod_sq {w : Fin 8 → Fin 8 → MvPolynomial (Fin 8) ℝ} {P₁ P₂ : Fin 8 → MvPolynomial (Fin 8) ℝ}
    {a b N : MvPolynomial (Fin 8) ℝ} {d : ℕ} (hd : Odd d) (hNi : Irreducible N)
    (hN2 : N.IsHomogeneous 2) (habh : (a * b).IsHomogeneous (4 * d))
    (hpos : ∀ x : Fin 8 → ℝ, x ≠ 0 → 0 < eval x (a * b)) (hNpos : ∀ x : Fin 8 → ℝ, x ≠ 0 → 0 < eval x N)
    (hI : ∀ i j, N ^ 2 * (b * (P₁ i * P₁ j) + a * (P₂ i * P₂ j)) = a * b * w i j)
    (hT : ∑ i, w i i = 2 * N ^ 2) (hS : ∀ i j, ∑ k, w i k * w k j = N ^ 2 * w i j)
    (hsym : ∀ i j, w i j = w j i) : ∃ T : MvPolynomial (Fin 8) ℝ, a * b = T ^ 2 := by
  have hne : (fun _ : Fin 8 => (1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hab0 : a * b ≠ 0 := by
    intro h
    have := hpos _ hne
    rw [h, map_zero] at this
    exact lt_irrefl _ this
  have h2u : IsUnit (2 : MvPolynomial (Fin 8) ℝ) := by
    rw [show (2 : MvPolynomial (Fin 8) ℝ) = C 2 from (map_ofNat C 2).symm]
    exact (isUnit_iff_ne_zero.2 two_ne_zero).map C
  have hm : ∀ p : Fin 8 × Fin 8, a * b * (w p.1 p.1 * w p.2 p.2 - w p.1 p.2 * w p.1 p.2) =
      (N ^ 2 * (P₁ p.1 * P₂ p.2 - P₁ p.2 * P₂ p.1)) ^ 2 := by
    rintro ⟨i, j⟩
    apply mul_left_cancel₀ hab0
    calc a * b * (a * b * (w i i * w j j - w i j * w i j))
        = (a * b * w i i) * (a * b * w j j) - (a * b * w i j) * (a * b * w i j) := by ring
      _ = _ := by rw [← hI i i, ← hI j j, ← hI i j]; ring
  have hs : ∑ p : Fin 8 × Fin 8, (w p.1 p.1 * w p.2 p.2 - w p.1 p.2 * w p.1 p.2) = 2 * N ^ 4 := by
    rw [Finset.sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have e1 : ∑ i, ∑ j, w i i * w j j = (∑ i, w i i) * ∑ j, w j j := by
      rw [Finset.sum_mul_sum]
    have e2 : ∑ i, ∑ j, w i j * w i j = N ^ 2 * ∑ i, w i i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hS i i]
      exact Finset.sum_congr rfl fun j _ => by rw [hsym j i]
    show ∑ i, ∑ j, w i i * w j j - ∑ i, ∑ j, w i j * w i j = _
    rw [e1, e2, hT]; ring
  obtain ⟨s, c, hc, h⟩ := sq_class Finset.univ (a * b) N hNi hab0 _ _ hm 4 (by norm_num) 2 h2u hs
  obtain ⟨c0, hc0, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).1 hc
  have hc0' : c0 ≠ 0 := hc0.ne_zero
  rcases h with h | h
  · have hcp : 0 < c0 := by
      have h1 := hpos _ hne
      rw [h, map_mul, map_pow, eval_C] at h1
      exact pos_of_mul_pos_left h1 (sq_nonneg _)
    refine ⟨C (√c0) * s, ?_⟩
    rw [h, mul_pow, ← C_pow, Real.sq_sqrt hcp.le]
  · exfalso
    obtain ⟨e, he⟩ := hd
    have hodd : ∀ x : Fin 8 → ℝ, x ≠ 0 → ((eval (-x) s : ℝ) : ℂ) = -((eval x s : ℝ) : ℂ) := by
      intro x hx
      have h1 := scal (map Complex.ofRealHom s) (2 * d - 1) x (fun t ht => by
        have h2 := ev_real s (fun i => t * x i)
        rw [h2, ev_real s x, Complex.normSq_ofReal, Complex.normSq_ofReal]
        have h3 := eval_scale habh t x
        rw [h] at h3
        simp only [map_mul, map_pow, eval_C, eval_scale hN2] at h3
        have h4 : c0 * eval x N * t ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero hc0' (hNpos x hx).ne') (pow_ne_zero 2 ht)
        apply mul_left_cancel₀ h4
        have h5 : t ^ (4 * d) = t ^ 2 * t ^ (2 * (2 * d - 1)) := by
          rw [← pow_add]; congr 1; omega
        rw [h5] at h3
        linear_combination h3) (-1)
      have h2 := ev_real s (fun i => -1 * x i)
      rw [h2, ev_real s x] at h1
      have h3 : (fun i => -1 * x i) = -x := by funext i; simp
      rw [h3] at h1
      have h6 : ((-1 : ℝ) : ℂ) ^ (2 * d - 1) = -1 := by
        rw [Complex.ofReal_neg, Complex.ofReal_one]
        exact Odd.neg_one_pow ⟨2 * e, by omega⟩
      rw [h1, h6]
      ring
    obtain ⟨x, hx, h0⟩ := odd_zero (fun x => ((eval x s : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp (MvPolynomial.continuous_eval s)) hodd
    have h1 := hpos x hx
    rw [h, map_mul, map_pow, Complex.ofReal_eq_zero.1 h0] at h1
    simp at h1

end Part4

section Part5

open MvPolynomial Matrix

/-- Real form of the complex factorization. -/
lemma re_form {v : Fin 8 → Fin 8 → MvPolynomial (Fin 8) ℝ} {G : Fin 8 → MvPolynomial (Fin 8) ℂ}
    {γ : ℝ} (h : ∀ i j, G i * map (starRingEnd ℂ) (G j) + map (starRingEnd ℂ) (G i) * G j =
      C (γ : ℂ) * map Complex.ofRealHom (v i j)) (x : Fin 8 → ℝ) (i j : Fin 8) :
    γ * eval x (v i j) = 2 * ((eval (fun i => ((x i : ℝ) : ℂ)) (G i)).re *
        (eval (fun i => ((x i : ℝ) : ℂ)) (G j)).re +
      (eval (fun i => ((x i : ℝ) : ℂ)) (G i)).im * (eval (fun i => ((x i : ℝ) : ℂ)) (G j)).im) := by
  have h1 := congrArg (eval (fun i => ((x i : ℝ) : ℂ))) (h i j)
  simp only [map_add, map_mul, ev_conj, ev_real, eval_C] at h1
  have h2 := congrArg Complex.re h1
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im] at h2
  linarith

/-- The complex vector field that starts the descent and the outcome of the descent. -/
lemma factor {w : Fin 8 → Fin 8 → MvPolynomial (Fin 8) ℝ} {P₁ P₂ : Fin 8 → MvPolynomial (Fin 8) ℝ}
    {a b T : MvPolynomial (Fin 8) ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = T ^ 2)
    (hI : ∀ i j, (∑ i, X i * X i) ^ 2 * (b * (P₁ i * P₁ j) + a * (P₂ i * P₂ j)) = a * b * w i j)
    (hT : ∑ i, w i i = 2 * (∑ i, X i * X i) ^ 2) :
    ∃ (G : Fin 8 → MvPolynomial (Fin 8) ℂ) (γ : ℝ), γ ≠ 0 ∧
      ((∀ i j, G i * map (starRingEnd ℂ) (G j) + map (starRingEnd ℂ) (G i) * G j =
        C (γ : ℂ) * map Complex.ofRealHom (w i j)) ∨
      ∃ v : Fin 8 → Fin 8 → MvPolynomial (Fin 8) ℝ, (∀ i j, w i j = (∑ i, X i * X i) * v i j) ∧
        ∀ i j, G i * map (starRingEnd ℂ) (G j) + map (starRingEnd ℂ) (G i) * G j =
          C (γ : ℂ) * map Complex.ofRealHom (v i j)) := by
  obtain ⟨NR, hNR⟩ : ∃ NR : MvPolynomial (Fin 8) ℝ, NR = ∑ i, X i * X i := ⟨_, rfl⟩
  rw [← hNR] at hI hT ⊢
  obtain ⟨ι, hι⟩ : ∃ ι, ι = (map Complex.ofRealHom : MvPolynomial (Fin 8) ℝ →+* _) := ⟨_, rfl⟩
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = (map (starRingEnd ℂ) : MvPolynomial (Fin 8) ℂ →+* _) := ⟨_, rfl⟩
  have hιinj : Function.Injective ι := hι ▸ map_injective _ Complex.ofReal_injective
  have hσ : ∀ x, σ (σ x) = x := fun x => by
    rw [hσd, MvPolynomial.map_map]
    have : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by ext z; simp
    rw [this, MvPolynomial.map_id]
  have hσι : ∀ p, σ (ι p) = ι p := fun p => by
    have : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom :=
      RingHom.ext fun z => Complex.conj_ofReal z
    rw [hσd, hι, MvPolynomial.map_map, this]
  have hσI : σ (C Complex.I) = -C Complex.I := by rw [hσd, map_C]; simp
  have hII : (C Complex.I * C Complex.I : MvPolynomial (Fin 8) ℂ) = -1 := by
    rw [← C_mul, Complex.I_mul_I]; simp
  have h2u : IsUnit (2 : MvPolynomial (Fin 8) ℂ) := by
    rw [show (2 : MvPolynomial (Fin 8) ℂ) = C 2 from (map_ofNat C 2).symm]
    exact (isUnit_iff_ne_zero.2 two_ne_zero).map C
  have hNi : Irreducible (ι NR) := by
    have : ι NR = ∑ i, X i * X i := by rw [hι, hNR]; simp
    rw [this]; exact irrC
  have hNp : Prime (ι NR) := UniqueFactorizationMonoid.irreducible_iff_prime.1 hNi
  have hd0 : ι (2 * (a * b ^ 2)) ≠ 0 := by
    rw [Ne, map_eq_zero_iff ι hιinj]
    exact mul_ne_zero two_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hb))
  obtain ⟨k, d, hNd, hdk⟩ := WfDvdMonoid.max_power_factor hd0 hNi
  have hd : d ≠ 0 := by rintro rfl; exact hNd (dvd_zero _)
  have hdσ : σ d = d := by
    apply mul_left_cancel₀ (pow_ne_zero k hNp.ne_zero)
    rw [← hdk]
    conv_rhs => rw [← hσι, hdk]
    rw [map_mul, map_pow, hσι]
  have hw : ∀ r, Prime r → (∀ i j, r ∣ ι (w i j)) → ι NR ∣ r := by
    intro r hr h
    have h1 : r ∣ ι (∑ i, w i i) := by
      rw [map_sum]; exact Finset.dvd_sum fun i _ => h i i
    rw [hT, map_mul, map_pow, map_ofNat] at h1
    exact hr.irreducible.dvd_symm hNi (hr.dvd_of_dvd_pow ((h2u.dvd_mul_left).1 h1))
  obtain ⟨G, c, hc, hcσ, hG⟩ := descN σ hσ h2u (w := fun i j => ι (w i j)) hNp (hσι NR) hw d hd hdσ
    hNd k (fun i => ι (NR * b * P₁ i) + C Complex.I * ι (NR * T * P₂ i)) (by
      intro i j
      rw [← hdk]
      simp only [map_add, map_mul, hσι, hσI]
      have e := congrArg ι (congrArg (fun p => 2 * b * p) (hI i j))
      have e2 := congrArg ι hab
      simp only [map_add, map_mul, map_pow, map_ofNat] at e e2 ⊢
      linear_combination e - 2 * ι NR ^ 2 * ι (P₂ i) * ι (P₂ j) * e2 -
        2 * ι NR ^ 2 * ι T ^ 2 * ι (P₂ i) * ι (P₂ j) * hII)
  obtain ⟨c0, hc0, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).1 hc
  have hcr : starRingEnd ℂ c0 = c0 := by
    rw [hσd, map_C] at hcσ
    exact C_injective _ _ hcσ
  obtain ⟨γ, rfl⟩ := Complex.conj_eq_iff_real.1 hcr
  refine ⟨G, γ, fun h => hc0.ne_zero (by rw [h]; simp), ?_⟩
  rw [← hι, ← hσd]
  rcases hG with hG | ⟨w', hw', hG⟩
  · exact Or.inl hG
  · right
    -- the quotient is real
    have hre : ∀ i j, ∃ v, w' i j = ι v := by
      intro i j
      have hf : σ (w' i j) = w' i j := by
        apply mul_left_cancel₀ hNp.ne_zero
        rw [← hw' i j]
        conv_lhs => rw [← hσι NR, ← map_mul, ← hw' i j]
        exact hσι _
      have hc : ∀ m, coeff m (w' i j) = ((coeff m (w' i j)).re : ℂ) := by
        intro m
        have := congrArg (coeff m) hf
        rw [hσd, coeff_map] at this
        exact (Complex.conj_eq_iff_re.1 this).symm
      have hr : w' i j ∈ Set.range (map Complex.ofRealHom : MvPolynomial (Fin 8) ℝ →+* _) := by
        rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
        intro z hz
        obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
        exact ⟨_, (hc m).symm⟩
      obtain ⟨v, hv⟩ := hr
      exact ⟨v, by rw [hι, hv]⟩
    choose v hv using hre
    refine ⟨v, fun i j => hιinj ?_, fun i j => by rw [hG i j, hv i j]⟩
    rw [map_mul, ← hv i j]
    exact hw' i j

theorem main : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro w d P₁ P₂ hw4 hW hd hP1 hP2 hP
  obtain ⟨N, hN⟩ : ∃ N : MvPolynomial (Fin 8) ℝ, N = ∑ i, X i * X i := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ i, P₁ i * P₁ i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ i, P₂ i * P₂ i := ⟨_, rfl⟩
  have hNe : ∀ x, eval x N = ∑ i, x i * x i := fun x => by rw [hN]; simp
  have hae : ∀ x, eval x a = ∑ i, eval x (P₁ i) * eval x (P₁ i) := fun x => by rw [ha]; simp
  have hbe : ∀ x, eval x b = ∑ i, eval x (P₂ i) * eval x (P₂ i) := fun x => by rw [hb]; simp
  have hNh : N.IsHomogeneous 2 := by
    rw [hN]
    exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ i)
  have hah : a.IsHomogeneous (d + d) := by
    rw [ha]; exact IsHomogeneous.sum _ _ _ fun i _ => (hP1 i).mul (hP1 i)
  have hbh : b.IsHomogeneous (d + d) := by
    rw [hb]; exact IsHomogeneous.sum _ _ _ fun i _ => (hP2 i).mul (hP2 i)
  have hN2h : (N ^ 2).IsHomogeneous 4 := hNh.pow 2
  have hu1 : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 → eval u N = 1 := fun u hu => by rw [hNe, hu]
  have hNpos : ∀ x : Fin 8 → ℝ, x ≠ 0 → 0 < eval x N := by
    intro x hx
    obtain ⟨r, hr, u, hu, rfl⟩ := sph hx
    rw [eval_scale hNh, hu1 u hu]; positivity
  have hapos : ∀ x : Fin 8 → ℝ, x ≠ 0 → 0 < eval x a := by
    intro x hx
    obtain ⟨r, hr, u, hu, rfl⟩ := sph hx
    have : 0 < eval u a := by rw [hae]; exact (hP u hu).1
    rw [eval_scale hah]; positivity
  have hbpos : ∀ x : Fin 8 → ℝ, x ≠ 0 → 0 < eval x b := by
    intro x hx
    obtain ⟨r, hr, u, hu, rfl⟩ := sph hx
    have : 0 < eval u b := by rw [hbe]; exact (hP u hu).2.1
    rw [eval_scale hbh]; positivity
  have hI : ∀ i j, N ^ 2 * (b * (P₁ i * P₁ j) + a * (P₂ i * P₂ j)) = a * b * w i j := by
    intro i j
    have h1 : (b * (P₁ i * P₁ j) + a * (P₂ i * P₂ j)).IsHomogeneous (d + d + (d + d)) :=
      (hbh.mul ((hP1 i).mul (hP1 j))).add (hah.mul ((hP2 i).mul (hP2 j)))
    refine hom_ext (n := 4 + (d + d + (d + d))) (hN2h.mul h1) ?_ fun u hu => ?_
    · rw [add_comm]; exact (hah.mul hbh).mul (hw4 i j)
    · obtain ⟨-, -, h3, h4, h5⟩ := hP u hu
      obtain ⟨k1, k2, -, k4⟩ := hW u hu
      have := proj_two k1 k2 k4 h4 h5 h3 i j
      simp only [map_mul, map_add, map_pow, hu1 u hu, one_pow, one_mul, hae, hbe]
      exact this
  have hsym : ∀ i j, w i j = w j i := fun i j =>
    hom_ext (hw4 i j) (hw4 j i) fun u hu => congrFun (congrFun (hW u hu).1 j) i
  have h2C : (2 : MvPolynomial (Fin 8) ℝ) = C 2 := (map_ofNat C 2).symm
  have hT : ∑ i, w i i = 2 * N ^ 2 := by
    refine hom_ext (n := 4) (IsHomogeneous.sum _ _ _ fun i _ => hw4 i i) ?_ fun u hu => ?_
    · rw [h2C]; exact hN2h.C_mul 2
    · rw [map_mul, map_pow, hu1 u hu, map_sum, h2C, eval_C, one_pow, mul_one]
      exact (hW u hu).2.2.2
  have hS : ∀ i j, ∑ k, w i k * w k j = N ^ 2 * w i j := by
    intro i j
    refine hom_ext (n := 4 + 4) (IsHomogeneous.sum _ _ _ fun k _ => (hw4 i k).mul (hw4 k j))
      (hN2h.mul (hw4 i j)) fun u hu => ?_
    rw [map_mul, map_pow, hu1 u hu, map_sum, one_pow, one_mul]
    have := congrFun (congrFun (hW u hu).2.1 i) j
    simp only [Matrix.mul_apply, Matrix.of_apply] at this
    simpa only [map_mul] using this
  have hWP : ∀ i, ∑ j, w i j * P₁ j = N ^ 2 * P₁ i := by
    intro i
    refine hom_ext (n := 4 + d) (IsHomogeneous.sum _ _ _ fun k _ => (hw4 i k).mul (hP1 k))
      (hN2h.mul (hP1 i)) fun u hu => ?_
    rw [map_mul, map_pow, hu1 u hu, map_sum, one_pow, one_mul]
    have := congrFun (hP u hu).2.2.2.1 i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at this
    simpa only [map_mul] using this
  have hNi : Irreducible N := hN ▸ irrR
  have habh : (a * b).IsHomogeneous (4 * d) := by
    have := hah.mul hbh
    rwa [show d + d + (d + d) = 4 * d by ring] at this
  obtain ⟨T, hTT⟩ := prod_sq hd hNi hNh habh
    (fun x hx => by rw [map_mul]; exact mul_pos (hapos x hx) (hbpos x hx)) hNpos hI hT hS hsym
  have hne : (fun _ : Fin 8 => (1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have ha0 : a ≠ 0 := by
    intro h; have := hapos _ hne; rw [h, map_zero] at this; exact lt_irrefl _ this
  have hb0 : b ≠ 0 := by
    intro h; have := hbpos _ hne; rw [h, map_zero] at this; exact lt_irrefl _ this
  have hfac := factor (w := w) (P₁ := P₁) (P₂ := P₂) ha0 hb0 hTT
    (by rw [← hN]; exact hI) (by rw [← hN]; exact hT)
  rw [← hN] at hfac
  obtain ⟨G, γ, hγ0, hG | ⟨v, hwv, hG⟩⟩ := hfac
  · -- degree two is excluded by parity
    exfalso
    have hre := re_form hG
    have hev : ∀ x : Fin 8 → ℝ, ∀ i, eval (fun i => (((-x) i : ℝ) : ℂ)) (G i) =
        eval (fun i => ((x i : ℝ) : ℂ)) (G i) := by
      intro x i
      have h1 := scal (G i) 2 x (fun t _ => by
        have e1 := hre (fun i => t * x i) i i
        have e2 := hre x i i
        rw [eval_scale (hw4 i i)] at e1
        rw [Complex.normSq_apply, Complex.normSq_apply]
        linear_combination (1 / 2) * t ^ 4 * e2 - (1 / 2) * e1) (-1)
      have h3 : (fun i => ((-1 * x i : ℝ) : ℂ)) = fun i => (((-x) i : ℝ) : ℂ) := by
        funext i; simp
      rw [h3] at h1
      rw [h1]; simp
    have hPodd : ∀ x : Fin 8 → ℝ, ∀ i, eval (-x) (P₁ i) = -eval x (P₁ i) := by
      intro x i
      have h1 := eval_scale (hP1 i) (-1) x
      rw [hd.neg_one_pow, show (fun i => -1 * x i) = -x by funext i; simp] at h1
      rw [h1]; ring
    obtain ⟨x, hx, h0⟩ := odd_zero
      (fun x => ∑ i, ((eval x (P₁ i) : ℝ) : ℂ) * eval (fun i => ((x i : ℝ) : ℂ)) (G i))
      (continuous_finsetSum _ fun i _ =>
        (Complex.continuous_ofReal.comp (MvPolynomial.continuous_eval (P₁ i))).mul
          (ev_diff (G i)).continuous)
      (fun x _ => by
        simp only [hev, hPodd]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by push_cast; ring)
    have hr0 := congrArg Complex.re h0
    have hi0 := congrArg Complex.im h0
    simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.zero_re, Complex.zero_im] at hr0 hi0
    have hz : ∀ i, eval x (P₁ i) = 0 := by
      intro i
      have h1 := congrArg (eval x) (hWP i)
      rw [map_sum, map_mul, map_pow] at h1
      have h2 : γ * (eval x N ^ 2 * eval x (P₁ i)) = 0 := by
        rw [← h1, Finset.mul_sum]
        have h3 : ∀ j, γ * eval x (w i j * P₁ j) =
            2 * (eval (fun i => ((x i : ℝ) : ℂ)) (G i)).re *
              (eval x (P₁ j) * (eval (fun i => ((x i : ℝ) : ℂ)) (G j)).re) +
            2 * (eval (fun i => ((x i : ℝ) : ℂ)) (G i)).im *
              (eval x (P₁ j) * (eval (fun i => ((x i : ℝ) : ℂ)) (G j)).im) := fun j => by
          rw [map_mul]
          linear_combination eval x (P₁ j) * hre x i j
        simp only [h3]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr0, hi0]
        ring
      have h4 := (mul_eq_zero.1 h2).resolve_left hγ0
      exact (mul_eq_zero.1 h4).resolve_left (pow_ne_zero 2 (hNpos x hx).ne')
    have := hapos x hx
    rw [hae] at this
    simp [hz] at this
  · have hre := re_form hG
    have hvs : ∀ x : Fin 8 → ℝ, x ≠ 0 → ∀ t : ℝ, t ≠ 0 → ∀ i,
        eval (fun i => t * x i) (v i i) = t ^ 2 * eval x (v i i) := by
      intro x hx t ht i
      have h1 := eval_scale (hw4 i i) t x
      rw [hwv i i, map_mul, map_mul, eval_scale hNh] at h1
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ht) (hNpos x hx).ne')
      linear_combination h1
    have hlin : ∀ i, ∃ M : Fin 8 → ℂ, ∀ x : Fin 8 → ℝ, x ≠ 0 →
        eval (fun i => ((x i : ℝ) : ℂ)) (G i) = ∑ j, (x j : ℂ) * M j := by
      intro i
      refine lin (G i) fun x hx t => ?_
      have h1 := scal (G i) 1 x (fun t ht => by
        have e1 := hre (fun i => t * x i) i i
        have e2 := hre x i i
        rw [hvs x hx t ht i] at e1
        rw [Complex.normSq_apply, Complex.normSq_apply]
        linear_combination (1 / 2) * t ^ 2 * e2 - (1 / 2) * e1) t
      rwa [pow_one] at h1
    choose M hM using hlin
    -- the sign of the constant
    have hγ : 0 < γ := by
      have h1 := congrArg (eval (fun _ : Fin 8 => (1 : ℝ))) hT
      have h2 : ∑ i, eval (fun _ : Fin 8 => (1 : ℝ)) (v i i) = 2 * eval (fun _ => 1) N := by
        apply mul_left_cancel₀ (hNpos _ hne).ne'
        rw [map_sum, h2C, map_mul, map_pow, eval_C] at h1
        rw [Finset.mul_sum]
        simp only [hwv, map_mul] at h1
        rw [h1]; ring
      have h3 : 0 ≤ γ * (2 * eval (fun _ : Fin 8 => (1 : ℝ)) N) := by
        rw [← h2, Finset.mul_sum]
        refine Finset.sum_nonneg fun i _ => ?_
        rw [hre]
        have := mul_self_nonneg (eval (fun i : Fin 8 => ((1 : ℝ) : ℂ)) (G i)).re
        have := mul_self_nonneg (eval (fun i : Fin 8 => ((1 : ℝ) : ℂ)) (G i)).im
        linarith
      have h4 : 0 < 2 * eval (fun _ : Fin 8 => (1 : ℝ)) N := by
        have := hNpos _ hne; linarith
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left h3 h4) (Ne.symm hγ0)
    refine ⟨Matrix.of fun i j => √(2 / γ) * (M i j).re, Matrix.of fun i j => √(2 / γ) * (M i j).im,
      fun u hu => ?_⟩
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    ext i j
    have hA : ∀ i, (Matrix.of fun i j => √(2 / γ) * (M i j).re).mulVec u i =
        √(2 / γ) * (eval (fun i => ((u i : ℝ) : ℂ)) (G i)).re := fun i => by
      rw [hM i u hu0, Complex.re_sum, Finset.mul_sum]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Complex.re_ofReal_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hB : ∀ i, (Matrix.of fun i j => √(2 / γ) * (M i j).im).mulVec u i =
        √(2 / γ) * (eval (fun i => ((u i : ℝ) : ℂ)) (G i)).im := fun i => by
      rw [hM i u hu0, Complex.im_sum, Finset.mul_sum]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Complex.im_ofReal_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hsq : √(2 / γ) * √(2 / γ) = 2 / γ := Real.mul_self_sqrt (by positivity)
    rw [Matrix.add_apply, vecMulVec_apply, vecMulVec_apply, hA, hA, hB, hB, Matrix.of_apply, hwv,
      map_mul, hu1 u hu, one_mul]
    have h5 := hre u i j
    have h6 : 2 / γ * γ = 2 := by field_simp
    apply mul_left_cancel₀ hγ0
    rw [h5]
    linear_combination -(((eval (fun i => ((u i : ℝ) : ℂ)) (G i)).re *
        (eval (fun i => ((u i : ℝ) : ℂ)) (G j)).re +
      (eval (fun i => ((u i : ℝ) : ℂ)) (G i)).im * (eval (fun i => ((u i : ℝ) : ℂ)) (G j)).im)) *
      (γ * hsq + h6)

end Part5

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 :=
  OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3.main
