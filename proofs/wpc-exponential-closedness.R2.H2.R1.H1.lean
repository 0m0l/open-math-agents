import OMAReductions.R_wpc_exponential_closedness_R2_H2_R1

-- Credit: @longvvy

/-!
In the plane the prime ideal is principal. If its generator were zero-free on
the exponential graph, its restriction would be a zero-free entire function of
exponential type, hence an exponential of an affine function. Translation by
the exponential period would then multiply the restriction by a constant.
On any fixed nonzero horizontal fiber this gives a polynomial identity, so
one zero on that fiber would give infinitely many.
-/

open Set Metric MvPolynomial OMA.S_wpc_exponential_closedness

namespace ExponentialPlane

noncomputable section

private abbrev Index := Fin 1 ⊕ Fin 1

private def pt (x y : ℂ) : Index → ℂ := Sum.elim (fun _ => x) (fun _ => y)

private def graph (p : PolyRing 1) (z : ℂ) : ℂ := eval (pt z (Complex.exp z)) p

private lemma graph_growth (p : PolyRing 1) :
    Differentiable ℂ (graph p) ∧ ∃ A : ℝ, 0 < A ∧
      ∀ z : ℂ, ‖graph p z‖ ≤ Real.exp (A * (1 + ‖z‖)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show graph (C c) = fun _ => c by funext z; simp [graph]]
    refine ⟨differentiable_const _, ‖c‖ + 1, by positivity, fun z => ?_⟩
    exact le_trans (by nlinarith [norm_nonneg c, norm_nonneg z])
      (Real.add_one_le_exp ((‖c‖ + 1) * (1 + ‖z‖)))
  | add p q hp hq =>
    obtain ⟨dp, A, ha, bp⟩ := hp
    obtain ⟨dq, B, hb, bq⟩ := hq
    have eq : graph (p + q) = graph p + graph q := by ext z; simp [graph]
    rw [eq]
    refine ⟨dp.add dq, A + B + 1, by positivity, fun z => ?_⟩
    let t := 1 + ‖z‖
    have ht : 1 ≤ t := by simp [t]
    have h : ‖graph p z‖ ≤ Real.exp ((A+B)*t) :=
      (bp z).trans (Real.exp_le_exp.mpr (by change A * t ≤ _; nlinarith))
    have k : ‖graph q z‖ ≤ Real.exp ((A+B)*t) :=
      (bq z).trans (Real.exp_le_exp.mpr (by change B * t ≤ _; nlinarith))
    have ht' : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    change ‖graph p z + graph q z‖ ≤ Real.exp ((A + B + 1) * t)
    rw [add_mul, one_mul, Real.exp_add]
    exact (norm_add_le _ _).trans (by nlinarith [Real.exp_pos ((A+B)*t)])
  | mul_X p i hp =>
    obtain ⟨dp, A, ha, bp⟩ := hp
    let v := fun z => pt z (Complex.exp z) i
    have dv : Differentiable ℂ v := by
      cases i
      · exact differentiable_id
      · exact Complex.differentiable_exp
    have eq : graph (p * X i) = graph p * v := by ext z; simp [graph, v]
    rw [eq]
    refine ⟨dp.mul dv, A + 1, by positivity, fun z => ?_⟩
    have hv : ‖v z‖ ≤ Real.exp ‖z‖ := by
      cases i
      · change ‖z‖ ≤ _
        linarith [Real.add_one_le_exp ‖z‖]
      · exact Complex.norm_exp_le_exp_norm z
    rw [Pi.mul_apply, norm_mul, add_mul, one_mul, Real.exp_add]
    exact mul_le_mul (bp z) (hv.trans (Real.exp_le_exp.mpr (by linarith)))
      (norm_nonneg _) (Real.exp_pos _).le

/-- A linear upper bound on the real part gives a bounded derivative. -/
private lemma derivative_constant (g : ℂ → ℂ) (dg : Differentiable ℂ g) (h0 : g 0 = 0)
    (A : ℝ) (ha : 0 < A) (b : ∀ z, (g z).re ≤ A * (1 + ‖z‖)) :
    ∀ z, deriv g z = deriv g 0 := by
  have bd : Bornology.IsBounded (range (deriv g)) := by
    apply (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : ℂ) (10 * A))).subset
    rintro _ ⟨x, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    let R := 1 + ‖x‖
    have hr : 1 ≤ R := by simp [R]
    have hr' : 0 < R := by linarith
    have hb : MapsTo g (ball 0 (4 * R)) {z | z.re ≤ 5 * A * R} := by
      intro z hz
      rw [mem_ball, dist_zero_right] at hz
      exact (b z).trans (by nlinarith)
    have hs : ∀ z ∈ sphere x R, ‖g z‖ ≤ 10 * A * R := by
      intro z hz
      have hn : ‖z‖ ≤ 2 * R := by
        rw [mem_sphere, dist_eq_norm] at hz
        have hx : ‖x‖ ≤ R := by dsimp [R]; linarith
        linarith [norm_sub_norm_le z x]
      have hz' : z ∈ ball (0 : ℂ) (4 * R) := by
        rw [mem_ball, dist_zero_right]; linarith
      apply (Complex.borelCaratheodory_zero (by positivity : 0 < 5 * A * R) dg.differentiableOn hb
        (by positivity) hz' h0).trans
      rw [div_le_iff₀ (by linarith : 0 < 4 * R - ‖z‖)]
      nlinarith [mul_nonneg (by positivity : 0 ≤ 10 * A * R) (show 0 ≤ 2*R - ‖z‖ by linarith)]
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr' dg.diffContOnCl hs
    rwa [mul_div_cancel_right₀ _ hr'.ne'] at h
  exact fun z => dg.deriv.apply_eq_apply_of_bounded bd z 0

/-- Integrate the logarithmic derivative, then apply the growth estimate. -/
private lemma exponential_form (f : ℂ → ℂ) (df : Differentiable ℂ f) (nf : ∀ z, f z ≠ 0)
    (A : ℝ) (ha : 0 < A) (b : ∀ z, ‖f z‖ ≤ Real.exp (A * (1 + ‖z‖))) :
    ∃ a : ℂ, ∀ z : ℂ, f z = f 0 * Complex.exp (a * z) := by
  have d : Differentiable ℂ (fun z => deriv f z / f z) := df.deriv.div df nf
  obtain ⟨g, h0, h⟩ := d.isExactOn_univ.with_val_at 0 0
  have dg : Differentiable ℂ g := fun z => (h z trivial).differentiableAt
  have he (z : ℂ) : f z = f 0 * Complex.exp (g z) := by
    have hder (x : ℂ) : HasDerivAt (fun w => f w * Complex.exp (-g w)) 0 x := by
      have dh := (df x).hasDerivAt.mul (h x trivial).neg.cexp
      have e : deriv f x * Complex.exp (-g x) +
          f x * (Complex.exp (-g x) * -(deriv f x / f x)) = 0 := by
        field_simp [nf x]
        ring
      simp only [Pi.neg_apply] at dh
      rw [e] at dh
      exact dh
    have hh := is_const_of_deriv_eq_zero (fun x => (hder x).differentiableAt)
      (fun x => (hder x).deriv) z 0
    simp only [h0, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg] at hh
    exact (div_eq_iff (Complex.exp_ne_zero _)).mp (by rwa [div_eq_mul_inv])
  have bg (z : ℂ) : (g z).re ≤ (A + |Real.log ‖f 0‖|) * (1 + ‖z‖) := by
    have e := b z
    rw [he z, norm_mul, Complex.norm_exp] at e
    have r : Real.log ‖f 0‖ + (g z).re ≤ A * (1 + ‖z‖) := by
      rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log (norm_pos_iff.mpr (nf 0))]
      exact e
    nlinarith [neg_le_abs (Real.log ‖f 0‖), mul_nonneg (abs_nonneg (Real.log ‖f 0‖)) (norm_nonneg z)]
  have dc := derivative_constant g dg h0 _ (by positivity : 0 < A + |Real.log ‖f 0‖|) bg
  refine ⟨deriv g 0, fun z => ?_⟩
  have lin (x : ℂ) : HasDerivAt (fun w => g w - deriv g 0 * w) 0 x := by
    have dh := (dg x).hasDerivAt.sub ((hasDerivAt_id' x).const_mul (deriv g 0))
    rw [dc x, mul_one, sub_self] at dh
    exact dh
  have e := is_const_of_deriv_eq_zero (fun x => (lin x).differentiableAt)
    (fun x => (lin x).deriv) z 0
  simp only [h0, mul_zero, sub_zero, sub_eq_zero] at e
  rw [he z, e]

private lemma specialize (p : PolyRing 1) (y : ℂ) :
    ∃ q : Polynomial ℂ, ∀ x, q.eval x = eval (pt x y) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, by simp⟩
  | add p r hp hr =>
    obtain ⟨q, hq⟩ := hp
    obtain ⟨s, hs⟩ := hr
    exact ⟨q + s, fun x => by simp [hq, hs]⟩
  | mul_X p i hp =>
    obtain ⟨q, hq⟩ := hp
    cases i with
    | inl i => exact ⟨q * Polynomial.X, fun x => by simp [hq, pt]⟩
    | inr i => exact ⟨q * Polynomial.C y, fun x => by simp [hq, pt]⟩

private lemma translates (z t : ℂ) (ht : t ≠ 0) :
    (range (fun n : ℕ => z + n * t)).Infinite := by
  apply Set.infinite_range_of_injective
  intro m n h
  have e : (m : ℂ) = n := mul_right_cancel₀ ht (add_left_cancel h)
  exact_mod_cast e

private lemma zero_on_graph (p : PolyRing 1) (x y : ℂ)
    (hy : y ≠ 0) (hp : eval (pt x y) p = 0) :
    ∃ z, graph p z = 0 := by
  by_contra! hn
  obtain ⟨df, A, ha, b⟩ := graph_growth p
  obtain ⟨a, h⟩ := exponential_form _ df hn A ha b
  obtain ⟨q, hq⟩ := specialize p y
  let t : ℂ := 2 * Real.pi * Complex.I
  have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  let u := Complex.exp (a * t)
  have shift (w : ℂ) (hw : Complex.exp w = y) : q.eval (w + t) = u * q.eval w := by
    have e : graph p (w + t) = u * graph p w := by
      rw [h (w + t), h w, mul_add, Complex.exp_add]
      unfold u
      ring
    rw [hq, hq]
    simpa only [graph, show Complex.exp (w+t) = Complex.exp w from Complex.exp_periodic w,
      hw] using e
  have iden : q.comp (Polynomial.X + Polynomial.C t) = Polynomial.C u * q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (translates (Complex.log y) t ht).mono
    rintro _ ⟨n, rfl⟩
    simp only [mem_ofPred_eq, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_mul]
    apply shift
    rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_log hy,
      show Complex.exp t = 1 from Complex.exp_two_pi_mul_I, one_pow, mul_one]
  have step (w : ℂ) : q.eval (w + t) = u * q.eval w := by
    simpa using congrArg (Polynomial.eval w) iden
  have hzero : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (translates x t ht).mono
    rintro _ ⟨n, rfl⟩
    change q.eval (x + n * t) = 0
    induction n with
    | zero => simpa [hq] using hp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, step, ih, mul_zero]
  apply hn (Complex.log y)
  rw [graph, Complex.exp_log hy, ← hq, hzero, Polynomial.eval_zero]

/-- The point ideal is generated by the two coordinate differences. -/
private lemma point_height (v : Index → ℂ) :
    (RingHom.ker (eval v)).height ≤ 1 + 1 := by
  classical
  let s := Finset.univ.image (fun i : Index => X i - C (v i))
  let J : Ideal (PolyRing 1) := Ideal.span (s : Set (PolyRing 1))
  let π := Ideal.Quotient.mk J
  have he : π = (π.comp C).comp (eval v) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i
      simp only [RingHom.comp_apply, eval_X]
      apply Ideal.Quotient.eq.mpr
      exact Ideal.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hk : RingHom.ker (eval v) = J := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      apply (Ideal.Quotient.eq_zero_iff_mem).mp
      change π p = 0
      rw [he]
      simp [hp]
    · apply Ideal.span_le.mpr
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      simp [RingHom.mem_ker]
  have hkprime : (RingHom.ker (eval v)).IsPrime := RingHom.ker_isPrime _
  have hm : RingHom.ker (eval v) ∈ (Ideal.span (s : Set (PolyRing 1))).minimalPrimes := by
    change RingHom.ker (eval v) ∈ J.minimalPrimes
    rw [← hk, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  apply (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm).trans
  have hc : s.card ≤ 2 := Finset.card_image_le.trans (by simp [Index])
  exact_mod_cast hc

/-- Additive freeness makes the inclusion in a point ideal strict. -/
private lemma principal (I : Ideal (PolyRing 1)) [I.IsPrime] (free : IsAdditivelyFree I)
    (v : Index → ℂ) (hv : v ∈ zeroLocus ℂ I) : I.IsPrincipal := by
  have hkprime : (RingHom.ker (eval v)).IsPrime := RingHom.ker_isPrime _
  have hlt : I < RingHom.ker (eval v) := by
    refine lt_of_le_of_ne ?_ ?_
    · intro p hp
      rw [RingHom.mem_ker, ← aeval_eq_eval]
      exact mem_zeroLocus_iff.mp hv p hp
    · intro he
      have hm : (∑ i : Fin 1, C (((1 : Fin 1 → ℤ) i) : ℂ) * X (Sum.inl i)) -
          C (v (Sum.inl 0)) ∈ I := by
        rw [he, RingHom.mem_ker]
        simp
      exact one_ne_zero (free 1 _ hm)
  have hle : I.height ≤ 1 := by
    apply (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
    exact (Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans (point_height v)
  rcases eq_or_ne I ⊥ with hi | hi
  · rw [hi]; infer_instance
  apply UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
  exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr
    (fun h => hi (Ideal.height_eq_zero_iff_eq_bot.mp h)))

end

end ExponentialPlane

open ExponentialPlane

theorem OMA.solution : OMA.R_wpc_exponential_closedness_R2_H2_R1.H1 := by
  intro I hI hy free _ _ _
  have hex : ∃ v ∈ zeroLocus ℂ I, v (Sum.inr 0) ≠ 0 := by
    by_contra! h
    apply hy
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) I]
    exact mem_vanishingIdeal_iff.mpr fun v hv => by simpa using h v hv
  obtain ⟨v, hv, hn⟩ := hex
  obtain ⟨p, hp⟩ := (principal I free v hv).principal
  have hi : I = Ideal.span {p} := hp
  have hpv : eval v p = 0 := by
    rw [← aeval_eq_eval]
    exact mem_zeroLocus_iff.mp hv p (by rw [hi]; exact Ideal.subset_span (by simp))
  have he : pt (v (Sum.inl 0)) (v (Sum.inr 0)) = v := by
    funext i
    rcases i with i | i <;> rw [Subsingleton.elim i 0] <;> rfl
  obtain ⟨z, hz⟩ := zero_on_graph p (v (Sum.inl 0)) (v (Sum.inr 0)) hn (by rwa [he])
  refine ⟨fun _ => z, ?_⟩
  intro q hq
  rw [hi, Ideal.mem_span_singleton] at hq
  obtain ⟨r, rfl⟩ := hq
  change eval (pt z (Complex.exp z)) (p * r) = 0
  rw [map_mul, show eval (pt z (Complex.exp z)) p = 0 from hz, zero_mul]
