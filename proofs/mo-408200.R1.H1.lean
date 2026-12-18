import OMAReductions.R_mo_408200_R1


open scoped Polynomial
open Set Polynomial Filter

namespace AlgebraicDensity

noncomputable section

private abbrev Coeff (n : ℕ) := MvPolynomial (Fin n) ℚ

private abbrev CoordField {n : ℕ} (x : Fin n → ℝ) :=
  IntermediateField.adjoin ℚ (Set.range x)

private noncomputable def evaluate {n : ℕ} (x : Fin n → ℝ) : Coeff n →ₐ[ℚ] CoordField x :=
  MvPolynomial.aeval (fun i => ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩)

private lemma evaluate_real {n : ℕ} (x : Fin n → ℝ) (p : Coeff n) :
    (↑(evaluate x p) : ℝ) = MvPolynomial.aeval x p := by
  change ((CoordField x).val.comp (evaluate x)) p = MvPolynomial.aeval x p
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  change ((↑(evaluate x (MvPolynomial.X i)) : ℝ)) = _
  simp [evaluate]

private lemma divide_representation {n : ℕ} (x : Fin n → ℝ) (c : CoordField x) :
    ∃ a b : Coeff n, evaluate x b ≠ 0 ∧ c = evaluate x a / evaluate x b := by
  by_cases hc : c = 0
  · exact ⟨0, 1, by simp, by simp [hc]⟩
  obtain ⟨a, b, eq⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x (c : ℝ)).mp c.property
  have eq' : c = evaluate x a / evaluate x b := by
    apply Subtype.ext
    simpa only [IntermediateField.coe_div, evaluate_real] using eq
  refine ⟨a, b, ?_, eq'⟩
  intro zero
  exact hc (by simpa only [zero, div_zero] using eq')

private lemma clear_denominator {n : ℕ} (x : Fin n → ℝ) (p : (CoordField x)[X]) :
    ∃ a : (Coeff n)[X], ∃ b : Coeff n, evaluate x b ≠ 0 ∧
      a.map (evaluate x).toRingHom = C (evaluate x b) * p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨a, b, hb, ha⟩ := hp
      obtain ⟨c, d, hd, hc⟩ := hq
      refine ⟨C d * a + C b * c, b * d, by simpa using mul_ne_zero hb hd, ?_⟩
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_C, ha, hc]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
      ring
  | monomial k c =>
      obtain ⟨a, b, hb, hc⟩ := divide_representation x c
      refine ⟨monomial k a, b, hb, ?_⟩
      have prod : evaluate x a = evaluate x b * c := by rw [hc, mul_div_cancel₀ _ hb]
      simp only [Polynomial.map_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, prod]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← mul_assoc, ← Polynomial.C_mul]

private lemma continuous_mv {n : ℕ} (p : Coeff n) :
    Continuous (fun x : Fin n → ℝ => MvPolynomial.aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.aeval_C] using continuous_const
  | add p q hp hq =>
      convert hp.add hq using 1
      funext x
      simp
  | mul_X p i hp =>
      convert hp.mul (continuous_apply i) using 1
      funext x
      simp

private noncomputable def specialize {n : ℕ} (x : Fin n → ℝ) (p : (Coeff n)[X]) : ℝ[X] :=
  p.map (MvPolynomial.aeval x).toRingHom

private lemma specialize_eq {n : ℕ} (x : Fin n → ℝ) (p : (Coeff n)[X]) :
    specialize x p = (p.map (evaluate x).toRingHom).map (algebraMap (CoordField x) ℝ) := by
  rw [specialize, Polynomial.map_map]
  congr 1
  apply RingHom.ext
  intro q
  exact (evaluate_real x q).symm

private lemma continuous_specialize {n : ℕ} (p : (Coeff n)[X]) (t : ℝ) :
    Continuous (fun x : Fin n → ℝ => (specialize x p).eval t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      convert hp.add hq using 1
      funext x
      simp [specialize]
  | monomial k c =>
      simp only [specialize, Polynomial.map_monomial, Polynomial.eval_monomial,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact (continuous_mv c).mul continuous_const

private lemma polynomial_root_algebraic {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, IsAlgebraic ℚ (x i)) (p : (Coeff n)[X]) {t : ℝ}
    (root : (specialize x p).eval t = 0) (nonzero : specialize x p ≠ 0) :
    IsAlgebraic ℚ t := by
  let F := algebraicClosure ℚ ℝ
  let _ : Algebra.IsAlgebraic ℚ F := algebraicClosure.isAlgebraic ℚ ℝ
  let xF (i : Fin n) : F := ⟨x i, mem_algebraicClosure_iff.mpr (hx i)⟩
  let g := p.map (MvPolynomial.aeval xF).toRingHom
  have eq : g.map (algebraMap F ℝ) = specialize x p := by
    rw [specialize]
    dsimp only [g]
    rw [Polynomial.map_map]
    congr 1
    have comp : F.val.comp (MvPolynomial.aeval xF) = MvPolynomial.aeval x := by
      apply MvPolynomial.algHom_ext
      intro i
      change ((↑(MvPolynomial.aeval xF (MvPolynomial.X i)) : ℝ)) = _
      simp [xF]
    exact congrArg AlgHom.toRingHom comp
  have alg : IsAlgebraic F t := by
    refine ⟨g, ?_, ?_⟩
    · intro hz
      exact nonzero (by rw [← eq, hz, Polynomial.map_zero])
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, eq]
      exact root
  exact alg.restrictScalars ℚ

private lemma sign_change_near (p : ℝ[X]) (t ε : ℝ) (positive : 0 < ε)
    (root : p.eval t = 0) (simple : p.derivative.eval t ≠ 0) :
    ∃ a b, t - ε < a ∧ a < t ∧ t < b ∧ b < t + ε ∧ p.eval a * p.eval b < 0 := by
  obtain ⟨q, hq⟩ := (Polynomial.dvd_iff_isRoot.mpr root : X - C t ∣ p)
  have qs : q.eval t ≠ 0 := by
    simpa [hq, Polynomial.derivative_mul] using simple
  have cont : Continuous (fun u : ℝ => q.eval t * q.eval u) :=
    continuous_const.mul q.continuous
  have close : ∀ᶠ u in nhds t, 0 < q.eval t * q.eval u :=
    continuousAt_const.eventually_lt cont.continuousAt (mul_self_pos.mpr qs)
  obtain ⟨δ, hp, near⟩ := Metric.eventually_nhds_iff.mp close
  let k := min δ ε / 2
  have kp : 0 < k := half_pos (lt_min hp positive)
  have kd : k < δ := (half_lt_self (lt_min hp positive)).trans_le (min_le_left _ _)
  have ke : k < ε := (half_lt_self (lt_min hp positive)).trans_le (min_le_right _ _)
  have nearL : dist (t - k) t < δ := by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith
  have nearR : dist (t + k) t < δ := by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith
  have same : 0 < q.eval (t - k) * q.eval (t + k) := by
    rcases mul_pos_iff.mp (near nearL) with h | h
    · exact mul_pos h.2 ((mul_pos_iff.mp (near nearR)).resolve_right
        (fun h' => h'.1.not_gt h.1)).2
    · exact mul_pos_of_neg_of_neg h.2 ((mul_pos_iff.mp (near nearR)).resolve_left
        (fun h' => h.1.not_gt h'.1)).2
  refine ⟨t - k, t + k, by linarith, by linarith, by linarith, by linarith, ?_⟩
  simp only [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  calc
    (t - k - t) * q.eval (t - k) * ((t + k - t) * q.eval (t + k)) =
        (t - k - t) * (t + k - t) * (q.eval (t - k) * q.eval (t + k)) := by ring
    _ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) same

private lemma simple_root_lifts {n : ℕ} (p : (Coeff n)[X]) (x : Fin n → ℝ) (t ε : ℝ)
    (positive : 0 < ε) (root : (specialize x p).eval t = 0)
    (simple : (specialize x p).derivative.eval t ≠ 0) :
    ∃ δ > 0, ∀ y : Fin n → ℝ, dist y x < δ → (∀ i, IsAlgebraic ℚ (y i)) →
      ∃ s : ℝ, IsAlgebraic ℚ s ∧ dist s t < ε ∧ (specialize y p).eval s = 0 := by
  obtain ⟨a, b, low, left, right, high, sign⟩ :=
    sign_change_near (specialize x p) t ε positive root simple
  have remains : ∀ᶠ y in nhds x, (specialize y p).eval a * (specialize y p).eval b < 0 :=
    ((continuous_specialize p a).mul (continuous_specialize p b)).continuousAt.eventually_lt
      continuousAt_const sign
  obtain ⟨δ, pos, near⟩ := Metric.eventually_nhds_iff.mp remains
  refine ⟨δ, pos, fun y close alg => ?_⟩
  have opposite := near close
  have hab : a ≤ b := (left.trans right).le
  have cont := (specialize y p).continuous.continuousOn (s := Icc a b)
  have witness : ∃ s ∈ Icc a b, (specialize y p).eval s = 0 := by
    rcases mul_neg_iff.mp opposite with h | h
    · exact intermediate_value_Icc' hab cont ⟨h.2.le, h.1.le⟩
    · exact intermediate_value_Icc hab cont ⟨h.1.le, h.2.le⟩
  obtain ⟨s, hs, root⟩ := witness
  have nonzero : specialize y p ≠ 0 := by
    intro eq
    simp [eq] at opposite
  refine ⟨s, polynomial_root_algebraic y alg p root nonzero, ?_, root⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

open scoped Classical in
private def coefficients {n : ℕ} (s : Finset ((Coeff n)[X])) : Finset (Coeff n) :=
  s.biUnion fun p => p.support.image p.coeff

private lemma coefficients_zero {n : ℕ} (s : Finset ((Coeff n)[X])) (x : Fin n → ℝ)
    (hp : ∀ p ∈ coefficients s, MvPolynomial.aeval x p = 0) :
    ∀ p ∈ s, specialize x p = 0 := by
  intro p h
  apply Polynomial.ext
  intro k
  rw [specialize, Polynomial.coeff_map, Polynomial.coeff_zero]
  by_cases hk : k ∈ p.support
  · exact hp _ (Finset.mem_biUnion.mpr ⟨p, h, Finset.mem_image_of_mem _ hk⟩)
  · simp [Polynomial.notMem_support_iff.mp hk]

private lemma coefficients_of_zeros {n : ℕ} (s : Finset ((Coeff n)[X])) (x : Fin n → ℝ)
    (hz : ∀ p ∈ s, specialize x p = 0) :
    ∀ p ∈ coefficients s, MvPolynomial.aeval x p = 0 := by
  intro p hp
  obtain ⟨g, hg, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
  have h := congrArg (fun q : ℝ[X] => q.coeff k) (hz g hg)
  simpa [specialize] using h

private lemma eval_split {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (p : Coeff (n + 1)) :
    MvPolynomial.aeval (Fin.cons t x) p =
      (specialize x (MvPolynomial.finSuccEquiv ℚ n p)).eval t := by
  let mapCoeffs : (Coeff n)[X] →ₐ[ℚ] ℝ[X] :=
    { Polynomial.mapRingHom (MvPolynomial.aeval x).toRingHom with
      commutes' := fun r => by
        change (C (MvPolynomial.C r)).map (MvPolynomial.aeval x).toRingHom = C (algebraMap ℚ ℝ r)
        simp }
  change MvPolynomial.aeval (Fin.cons t x) p =
    ((Polynomial.aeval t).restrictScalars ℚ |>.comp
      (mapCoeffs.comp (MvPolynomial.finSuccEquiv ℚ n).toAlgHom)) p
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [mapCoeffs, AlgHom.comp_apply, MvPolynomial.finSuccEquiv_X_zero]
  · simp [mapCoeffs, AlgHom.comp_apply, MvPolynomial.finSuccEquiv_X_succ]

private lemma gather_specialization {n : ℕ} (x : Fin n → ℝ)
    (s : Finset ((Coeff n)[X])) (t : ℝ) (root : ∀ p ∈ s, (specialize x p).eval t = 0)
    (alg : IsAlgebraic (CoordField x) t) :
    ∃ g : (Coeff n)[X], (specialize x g).eval t = 0 ∧
      (specialize x g).derivative.eval t ≠ 0 ∧
      ∃ s₀ : Finset (Coeff n), (∀ p ∈ s₀, MvPolynomial.aeval x p = 0) ∧
        ∃ δ > 0, ∀ y : Fin n → ℝ, dist y x < δ →
          (∀ p ∈ s₀, MvPolynomial.aeval y p = 0) →
          ∀ u : ℝ, (specialize y g).eval u = 0 →
            ∀ p ∈ s, (specialize y p).eval u = 0 := by
  classical
  let F := CoordField x
  let m := minpoly F t
  obtain ⟨g, b, hb, hg⟩ := clear_denominator x m
  have hgReal : specialize x g = C ((evaluate x b : F) : ℝ) * m.map (algebraMap F ℝ) := by
    rw [specialize_eq, hg, Polynomial.map_mul, Polynomial.map_C]
    rfl
  have minRoot : (m.map (algebraMap F ℝ)).eval t = 0 := by
    rw [Polynomial.eval_map_algebraMap]
    exact minpoly.aeval F t
  have simple : (m.map (algebraMap F ℝ)).derivative.eval t ≠ 0 := by
    rw [Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact (minpoly.irreducible alg.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval F t)
  have each (p : s) : ∃ q : F[X], p.val.map (evaluate x).toRingHom = m * q := by
    apply minpoly.dvd F t
    have h := root p p.property
    rwa [specialize_eq, Polynomial.eval_map_algebraMap] at h
  choose q hq using each
  choose numerator denominator nonzero scale using fun p => clear_denominator x (q p)
  let factor (p : s) := b * denominator p
  let residual (p : s) := C (factor p) * p.val - g * numerator p
  have resid (p : s) : specialize x (residual p) = 0 := by
    rw [specialize_eq]
    have rel : (residual p).map (evaluate x).toRingHom = 0 := by
      unfold residual
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        hq p, hg, scale p]
      simp only [factor, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
      ring
    rw [rel, Polynomial.map_zero]
  let tests : Finset ((Coeff n)[X]) := s.attach.image residual
  have localNonzero : ∀ᶠ y in nhds x, ∀ p : s, MvPolynomial.aeval y (factor p) ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro p
    have atPoint : MvPolynomial.aeval x (factor p) ≠ 0 := by
      rw [← evaluate_real]
      have prod : evaluate x (factor p) ≠ 0 := by
        simpa [factor] using mul_ne_zero hb (nonzero p)
      exact fun eq => prod (Subtype.ext eq)
    exact (continuous_mv (factor p)).continuousAt.eventually_ne atPoint
  obtain ⟨δ, pos, near⟩ := Metric.eventually_nhds_iff.mp localNonzero
  refine ⟨g, ?_, ?_, coefficients tests, ?_, δ, pos, ?_⟩
  · rw [hgReal, Polynomial.eval_mul, minRoot, mul_zero]
  · rw [hgReal, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (fun eq => hb (Subtype.ext eq)) simple
  · apply coefficients_of_zeros
    intro p hp
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp
    exact resid r
  · intro y close hy u hu p hp
    let r : s := ⟨p, hp⟩
    have zero := coefficients_zero tests y hy (residual r)
      (Finset.mem_image.mpr ⟨r, Finset.mem_attach _ _, rfl⟩)
    have value := congrArg (Polynomial.eval u) zero
    simp only [residual, specialize, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at value
    change _ * (specialize y p).eval u - (specialize y g).eval u * _ = 0 at value
    rw [hu, zero_mul, sub_zero] at value
    exact (mul_eq_zero.mp value).resolve_left (near close r)

/-- Every real point on a finite rational polynomial zero set is the
limit of points on that same zero set with real algebraic coordinates. -/
theorem algebraic_near_zero_set (n : ℕ) (system : Finset (MvPolynomial (Fin n) ℚ))
    (point : Fin n → ℝ) (solution : ∀ p ∈ system, MvPolynomial.aeval point p = 0)
    (ε : ℝ) (positive : 0 < ε) :
    ∃ y : Fin n → ℝ, (∀ i, IsAlgebraic ℚ (y i)) ∧ dist y point < ε ∧
      ∀ p ∈ system, MvPolynomial.aeval y p = 0 := by
  classical
  induction n generalizing ε with
  | zero =>
      refine ⟨point, fun i => Fin.elim0 i, ?_, solution⟩
      simpa using positive
  | succ n ih =>
      let x : Fin n → ℝ := point ∘ Fin.succ
      let t := point 0
      have split : Fin.cons t x = point := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [t, x]
      let s := system.image (MvPolynomial.finSuccEquiv ℚ n)
      have root : ∀ p ∈ s, (specialize x p).eval t = 0 := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        rw [← eval_split, split]
        exact solution q hq
      suffices lift : ∃ (y : Fin n → ℝ) (u : ℝ), (∀ i, IsAlgebraic ℚ (y i)) ∧
          IsAlgebraic ℚ u ∧ dist y x < ε ∧ dist u t < ε ∧
          ∀ p ∈ s, (specialize y p).eval u = 0 by
        obtain ⟨y, u, hy, hu, near, hnear, heq⟩ := lift
        refine ⟨Fin.cons u y, ?_, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using hu
          · simpa using hy j
        · rw [dist_pi_lt_iff positive]
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [t] using hnear
          · simpa [x] using (dist_pi_lt_iff positive).mp near j
        · intro p hp
          rw [eval_split]
          exact heq _ (Finset.mem_image_of_mem _ hp)
      by_cases alg : IsAlgebraic (CoordField x) t
      · obtain ⟨g, hg, simple, eqs, heqs, δ, dpos, transfer⟩ :=
          gather_specialization x s t root alg
        obtain ⟨ρ, rpos, lift⟩ := simple_root_lifts g x t ε positive hg simple
        obtain ⟨y, hy, near, hold⟩ := ih eqs x heqs (min ε (min δ ρ)) (lt_min positive (lt_min dpos rpos))
        have nε := near.trans_le (min_le_left _ _)
        have nδ := near.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have nρ := near.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        obtain ⟨u, hu, nu, hroot⟩ := lift y nρ hy
        exact ⟨y, u, hy, hu, nε, nu, transfer y nδ hold u hroot⟩
      · have zero (p : (Coeff n)[X]) (hp : p ∈ s) : specialize x p = 0 := by
          have zp : p.map (evaluate x).toRingHom = 0 := by
            by_contra nz
            apply alg
            refine ⟨_, nz, ?_⟩
            have eq := root p hp
            rwa [specialize_eq, Polynomial.eval_map_algebraMap] at eq
          rw [specialize_eq, zp, Polynomial.map_zero]
        obtain ⟨y, hy, near, hold⟩ := ih _ x (coefficients_of_zeros s x zero) ε positive
        obtain ⟨r, low, high⟩ := exists_rat_btwn (show t - ε < t + ε by linarith)
        refine ⟨y, r, hy, isAlgebraic_algebraMap r, near, ?_, fun p hp => ?_⟩
        · rw [Real.dist_eq, abs_lt]
          constructor <;> linarith
        · rw [coefficients_zero s y hold p hp, Polynomial.eval_zero]


/-- Finitely many rational polynomial signs can be preserved simultaneously
by algebraic points arbitrarily close to the given real point. -/
theorem algebraic_near_same_signs (n : ℕ) (tests : Finset (MvPolynomial (Fin n) ℚ))
    (x : Fin n → ℝ) (ε : ℝ) (positive : 0 < ε) :
    ∃ y : Fin n → ℝ, (∀ i, IsAlgebraic ℚ (y i)) ∧ dist y x < ε ∧
      ∀ p ∈ tests, (MvPolynomial.aeval y p = 0 ↔ MvPolynomial.aeval x p = 0) ∧
        (0 < MvPolynomial.aeval y p ↔ 0 < MvPolynomial.aeval x p) ∧
        (MvPolynomial.aeval y p < 0 ↔ MvPolynomial.aeval x p < 0) := by
  classical
  let zeros := tests.filter (fun p => MvPolynomial.aeval x p = 0)
  have zeroTest (p : Coeff n) (hp : p ∈ zeros) := (Finset.mem_filter.mp hp).2
  have signs : ∀ᶠ y in nhds x, ∀ p ∈ tests, MvPolynomial.aeval x p ≠ 0 →
      0 < MvPolynomial.aeval x p * MvPolynomial.aeval y p := by
    rw [Filter.eventually_all_finset]
    intro p _
    by_cases hz : MvPolynomial.aeval x p = 0
    · exact Filter.Eventually.of_forall (fun _ h => (h hz).elim)
    · have hcont : Continuous fun y => MvPolynomial.aeval x p * MvPolynomial.aeval y p :=
        continuous_const.mul (continuous_mv p)
      exact (continuousAt_const.eventually_lt hcont.continuousAt (mul_self_pos.mpr hz)).mono
        (fun _ h _ => h)
  obtain ⟨δ, dpos, near⟩ := Metric.eventually_nhds_iff.mp signs
  obtain ⟨y, hy, close, solved⟩ :=
    algebraic_near_zero_set n zeros x zeroTest (min ε δ) (lt_min positive dpos)
  refine ⟨y, hy, close.trans_le (min_le_left _ _), fun p hp => ?_⟩
  by_cases hz : MvPolynomial.aeval x p = 0
  · have hyz := solved p (Finset.mem_filter.mpr ⟨hp, hz⟩)
    simp [hz, hyz]
  · rcases mul_pos_iff.mp (near (close.trans_le (min_le_right _ _)) p hp hz) with h | h
    · simp [h.1.ne', h.2.ne', h.1, h.2, h.1.not_gt, h.2.not_gt]
    · simp [h.1.ne, h.2.ne, h.1, h.2, h.1.not_gt, h.2.not_gt]


end

end AlgebraicDensity

open scoped BigOperators

namespace LinearProjection

noncomputable section

/-- A weak bound, or a strict bound when the flag is true. -/
def Bound (strict : Bool) (a b : ℝ) : Prop :=
  a ≤ b ∧ (strict = true → a < b)

private lemma bound_trans {l u : Bool} {a b c : ℝ} (ab : Bound l a b) (bc : Bound u b c) :
    Bound (l || u) a c := by
  refine ⟨ab.1.trans bc.1, ?_⟩
  intro strict
  have flag : l = true ∨ u = true := by cases l <;> cases u <;> simp_all
  rcases flag with hl | hu
  · exact (ab.2 hl).trans_le bc.1
  · exact ab.1.trans_lt (bc.2 hu)

private lemma bounds_interval {A B : Type*} (lower : Finset A) (upper : Finset B)
    (lo : A → ℝ) (hi : B → ℝ) (ls : A → Bool) (us : B → Bool) :
    (∃ t : ℝ, (∀ a ∈ lower, Bound (ls a) (lo a) t) ∧ (∀ b ∈ upper, Bound (us b) t (hi b))) ↔
      ∀ a ∈ lower, ∀ b ∈ upper, Bound (ls a || us b) (lo a) (hi b) := by
  classical
  constructor
  · rintro ⟨t, l, u⟩ a ha b hb
    exact bound_trans (l a ha) (u b hb)
  intro paired
  by_cases hasL : lower.Nonempty
  · obtain ⟨a, ha, maximal⟩ := Finset.exists_max_image lower lo hasL
    by_cases hasU : upper.Nonempty
    · obtain ⟨b, hb, minimal⟩ := Finset.exists_min_image upper hi hasU
      rcases (paired a ha b hb).1.lt_or_eq with gap | meet
      · let t := (lo a + hi b) / 2
        have left : lo a < t := by dsimp [t]; linarith
        have right : t < hi b := by dsimp [t]; linarith
        refine ⟨t, fun i h => ?_, fun j h => ?_⟩
        · exact ⟨(maximal i h).trans left.le, fun _ => (maximal i h).trans_lt left⟩
        · exact ⟨right.le.trans (minimal j h), fun _ => right.trans_le (minimal j h)⟩
      · refine ⟨lo a, fun i h => ⟨maximal i h, ?_⟩,
          fun j h => ⟨meet.le.trans (minimal j h), ?_⟩⟩
        · intro strict
          rw [meet]
          exact (paired i h b hb).2 (by simp [strict])
        · intro strict
          exact (paired a ha j h).2 (by simp [strict])
    · refine ⟨lo a + 1, fun i h => ?_, fun j h => (hasU ⟨j, h⟩).elim⟩
      have strict : lo i < lo a + 1 := (maximal i h).trans_lt (by linarith)
      exact ⟨strict.le, fun _ => strict⟩
  · by_cases hasU : upper.Nonempty
    · obtain ⟨b, hb, minimal⟩ := Finset.exists_min_image upper hi hasU
      refine ⟨hi b - 1, fun i h => (hasL ⟨i, h⟩).elim, fun j h => ?_⟩
      have strict : hi b - 1 < hi j := (show hi b - 1 < hi b by linarith).trans_le (minimal j h)
      exact ⟨strict.le, fun _ => strict⟩
    · exact ⟨0, fun i h => (hasL ⟨i, h⟩).elim, fun j h => (hasU ⟨j, h⟩).elim⟩

private abbrev Poly (σ : Type*) := MvPolynomial σ ℚ

/-- A linear inequality in the unknowns, with rational polynomial
coefficients in the parameters. -/
structure Row (σ : Type*) (d : ℕ) where
  constant : Poly σ
  slope : Fin d → Poly σ
  strict : Bool

private def value {σ : Type*} {d : ℕ} (r : Row σ d) (x : σ → ℝ) (z : Fin d → ℝ) : ℝ :=
  MvPolynomial.aeval x r.constant + ∑ i, MvPolynomial.aeval x (r.slope i) * z i

def Feasible {σ : Type*} {d : ℕ} (rows : Finset (Row σ d)) (x : σ → ℝ) : Prop :=
  ∃ z : Fin d → ℝ, ∀ r ∈ rows, Bound r.strict (value r x z) 0

private def Row.tail {σ : Type*} {d : ℕ} (r : Row σ (d+1)) : Row σ d :=
  ⟨r.constant, r.slope ∘ Fin.succ, r.strict⟩

private def Row.combine {σ : Type*} {d : ℕ} (l u : Row σ (d+1)) : Row σ d :=
  ⟨u.slope 0 * l.constant - l.slope 0 * u.constant,
    fun k => u.slope 0 * l.slope k.succ - l.slope 0 * u.slope k.succ, l.strict || u.strict⟩

private lemma split_value {σ : Type*} {d : ℕ} (r : Row σ (d+1)) (x : σ → ℝ)
    (z : Fin d → ℝ) (t : ℝ) :
    value r x (Fin.cons t z) = MvPolynomial.aeval x (r.slope 0) * t + value r.tail x z := by
  simp only [value, Row.tail, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
  ring

private lemma combine_value {σ : Type*} {d : ℕ} (l u : Row σ (d+1)) (x : σ → ℝ) (z : Fin d → ℝ) :
    value (l.combine u) x z =
      MvPolynomial.aeval x (u.slope 0) * value l.tail x z -
      MvPolynomial.aeval x (l.slope 0) * value u.tail x z := by
  simp only [value, Row.combine, Row.tail, map_sub, map_mul, Function.comp_apply, mul_add,
    Finset.mul_sum]
  have distribute (i : Fin d) :
      (MvPolynomial.aeval x (u.slope 0) * MvPolynomial.aeval x (l.slope i.succ) -
        MvPolynomial.aeval x (l.slope 0) * MvPolynomial.aeval x (u.slope i.succ)) * z i =
      MvPolynomial.aeval x (u.slope 0) * (MvPolynomial.aeval x (l.slope i.succ) * z i) -
        MvPolynomial.aeval x (l.slope 0) * (MvPolynomial.aeval x (u.slope i.succ) * z i) := by ring
  simp_rw [distribute]
  rw [Finset.sum_sub_distrib]
  ring

private lemma negative_bound {strict : Bool} {a c t : ℝ} (negative : a < 0) :
    Bound strict (a * t + c) 0 ↔ Bound strict (-c / a) t := by
  simp only [Bound, div_le_iff_of_neg negative, div_lt_iff_of_neg negative]
  constructor <;> rintro ⟨le, lt⟩ <;> exact ⟨by linarith [mul_comm a t], fun hs => by linarith [lt hs, mul_comm a t]⟩

private lemma positive_bound {strict : Bool} {a c t : ℝ} (positive : 0 < a) :
    Bound strict (a * t + c) 0 ↔ Bound strict t (-c / a) := by
  simp only [Bound, le_div_iff₀ positive, lt_div_iff₀ positive]
  constructor <;> rintro ⟨le, lt⟩ <;> exact ⟨by linarith [mul_comm a t], fun hs => by linarith [lt hs, mul_comm a t]⟩

private lemma compare_bounds {a b c d : ℝ} (negative : a < 0) (positive : 0 < b) (strict : Bool) :
    Bound strict (-c / a) (-d / b) ↔ Bound strict (b * c - a * d) 0 := by
  have scale : 0 < -a * b := mul_pos (neg_pos.mpr negative) positive
  have cleared : (-c / a - -d / b) * (-a * b) = b * c - a * d := by
    field_simp [negative.ne, positive.ne']
    ring
  have weak (v : ℝ) : v * (-a * b) ≤ 0 ↔ v ≤ 0 := by
    constructor
    · intro h
      by_contra! positive
      exact (not_lt_of_ge h) (mul_pos positive scale)
    · exact fun h => mul_nonpos_of_nonpos_of_nonneg h scale.le
  have strong (v : ℝ) : v * (-a * b) < 0 ↔ v < 0 := by
    constructor
    · intro h
      by_contra! nonnegative
      exact h.not_ge (mul_nonneg nonnegative scale.le)
    · exact fun h => mul_neg_of_neg_of_pos h scale
  rw [← cleared]
  simp only [Bound, weak, strong, sub_nonpos, sub_neg]

private lemma eliminate_numeric {ι : Type*} (rows : Finset ι) (a c : ι → ℝ) (s : ι → Bool) :
    (∃ t : ℝ, ∀ i ∈ rows, Bound (s i) (a i * t + c i) 0) ↔
      (∀ i ∈ rows, a i = 0 → Bound (s i) (c i) 0) ∧
      (∀ i ∈ rows, ∀ j ∈ rows, a i < 0 → 0 < a j →
        Bound (s i || s j) (a j * c i - a i * c j) 0) := by
  classical
  constructor
  · rintro ⟨t, h⟩
    refine ⟨fun i hi eq => ?_, fun i hi j hj neg pos => ?_⟩
    · simpa [eq] using h i hi
    · exact (compare_bounds neg pos _).mp
        (bound_trans ((negative_bound neg).mp (h i hi)) ((positive_bound pos).mp (h j hj)))
  rintro ⟨zero, paired⟩
  let lower := rows.filter (fun i => a i < 0)
  let upper := rows.filter (fun i => 0 < a i)
  have between : ∀ i ∈ lower, ∀ j ∈ upper, Bound (s i || s j) (-c i / a i) (-c j / a j) := by
    intro i hi j hj
    obtain ⟨hi, neg⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, pos⟩ := Finset.mem_filter.mp hj
    exact (compare_bounds neg pos _).mpr (paired i hi j hj neg pos)
  obtain ⟨t, low, high⟩ := (bounds_interval lower upper (fun i => -c i / a i)
    (fun j => -c j / a j) s s).mpr between
  refine ⟨t, fun i hi => ?_⟩
  rcases lt_trichotomy (a i) 0 with neg | eq | pos
  · exact (negative_bound neg).mpr (low i (Finset.mem_filter.mpr ⟨hi, neg⟩))
  · simpa [eq] using zero i hi eq
  · exact (positive_bound pos).mpr (high i (Finset.mem_filter.mpr ⟨hi, pos⟩))

private def eliminate {σ : Type*} {d : ℕ} (rows : Finset (Row σ (d+1))) (x : σ → ℝ) :
    Finset (Row σ d) := by
  classical
  exact (rows.filter (fun r => MvPolynomial.aeval x (r.slope 0) = 0)).image Row.tail ∪
    ((rows.filter (fun r => MvPolynomial.aeval x (r.slope 0) < 0)) ×ˢ
      (rows.filter (fun r => 0 < MvPolynomial.aeval x (r.slope 0)))).image
        (fun p => p.1.combine p.2)

/-- Agreement of the zero, positive, and negative cases of the sign. -/
def SameSign (a b : ℝ) : Prop :=
  (a = 0 ↔ b = 0) ∧ (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)

private lemma eliminate_correct {σ : Type*} {d : ℕ} (rows : Finset (Row σ (d+1)))
    (x y : σ → ℝ) (h : ∀ r ∈ rows,
      SameSign (MvPolynomial.aeval x (r.slope 0)) (MvPolynomial.aeval y (r.slope 0))) :
    Feasible rows y ↔ Feasible (eliminate rows x) y := by
  classical
  have atTail (z : Fin d → ℝ) :
      (∃ t : ℝ, ∀ r ∈ rows, Bound r.strict (value r y (Fin.cons t z)) 0) ↔
        ∀ r ∈ eliminate rows x, Bound r.strict (value r y z) 0 := by
    simp only [split_value]
    rw [eliminate_numeric]
    constructor
    · rintro ⟨zero, combine⟩ r hr
      rcases Finset.mem_union.mp hr with single | pair
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp single
        obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hi
        exact zero i mem ((h i mem).1.mp eq)
      · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp pair
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
        obtain ⟨mi, neg⟩ := Finset.mem_filter.mp hi
        obtain ⟨mj, pos⟩ := Finset.mem_filter.mp hj
        rw [combine_value]
        exact combine i mi j mj ((h i mi).2.2.mp neg) ((h j mj).2.1.mp pos)
    · intro hold
      refine ⟨fun i hi eq => ?_, fun i hi j hj neg pos => ?_⟩
      · exact hold i.tail (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi, (h i hi).1.mpr eq⟩)))
      · have member : i.combine j ∈ eliminate rows x := by
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hi, (h i hi).2.2.mpr neg⟩,
              Finset.mem_filter.mpr ⟨hj, (h j hj).2.1.mpr pos⟩⟩, rfl⟩
        have row := hold _ member
        rwa [combine_value] at row
  constructor
  · rintro ⟨v, hv⟩
    let z := v ∘ Fin.succ
    have eq : Fin.cons (v 0) z = v := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [z]
    exact ⟨z, (atTail z).mp ⟨v 0, eq.symm ▸ hv⟩⟩
  · rintro ⟨z, hz⟩
    obtain ⟨t, ht⟩ := (atTail z).mpr hz
    exact ⟨Fin.cons t z, ht⟩

/-- Feasibility of a parametric finite linear system is locally determined
by the signs of finitely many rational polynomials in its parameters. -/
theorem finite_sign_tests {σ : Type*} (d : ℕ) (rows : Finset (Row σ d)) (x : σ → ℝ) :
    ∃ tests : Finset (MvPolynomial σ ℚ), ∀ y : σ → ℝ,
      (∀ p ∈ tests, SameSign (MvPolynomial.aeval x p) (MvPolynomial.aeval y p)) →
      (Feasible rows x ↔ Feasible rows y) := by
  classical
  induction d with
  | zero =>
      refine ⟨rows.image Row.constant, fun y h => ?_⟩
      have constraint (r : Row σ 0) (hr : r ∈ rows) (u v : Fin 0 → ℝ) :
          Bound r.strict (value r x u) 0 ↔ Bound r.strict (value r y v) 0 := by
        have signs := h r.constant (Finset.mem_image_of_mem _ hr)
        simpa only [value, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Bound, ← not_lt] using
          and_congr signs.2.1.not (imp_congr_right (fun _ => signs.2.2))
      exact ⟨fun ⟨u, hu⟩ => ⟨u, fun r hr => (constraint r hr u u).mp (hu r hr)⟩,
        fun ⟨v, hv⟩ => ⟨v, fun r hr => (constraint r hr v v).mpr (hv r hr)⟩⟩
  | succ d ih =>
      obtain ⟨rest, compatible⟩ := ih (eliminate rows x)
      let pivot := rows.image (fun r => r.slope 0)
      refine ⟨pivot ∪ rest, fun y h => ?_⟩
      have hx : ∀ r ∈ rows, SameSign (MvPolynomial.aeval x (r.slope 0)) (MvPolynomial.aeval x (r.slope 0)) :=
        fun _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
      have hy : ∀ r ∈ rows, SameSign (MvPolynomial.aeval x (r.slope 0)) (MvPolynomial.aeval y (r.slope 0)) :=
        fun r hr => h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr))
      exact (eliminate_correct rows x x hx).trans
        ((compatible y (fun p hp => h p (Finset.mem_union_right _ hp))).trans
          (eliminate_correct rows x y hy).symm)


end

end LinearProjection

open OMA.S_mo_408200
open Set
open scoped Topology

namespace RectangleLinearConstraints

noncomputable section

private def side (R : Rectangle) : Fin 2 → Plane := ![R.firstSide, R.secondSide]

private def basis (R : Rectangle) : Module.Basis (Fin 2) ℝ Plane := by
  apply basisOfLinearIndependentOfCardEqFinrank (b := side R) ?_ (by simp)
  apply linearIndependent_of_ne_zero_of_inner_eq_zero
  · intro i
    fin_cases i
    · exact R.firstSide_ne
    · exact R.secondSide_ne
  · intro i j neq
    have swapped : inner ℝ R.secondSide R.firstSide = 0 := by
      rw [real_inner_comm]
      exact R.perpendicular
    fin_cases i <;> fin_cases j <;> simp [side, R.perpendicular, swapped] at neq ⊢

private def position (R : Rectangle) (a b : ℝ) : Plane :=
  R.origin + a • R.firstSide + b • R.secondSide

private def parameterization (R : Rectangle) : (Fin 2 → ℝ) ≃ₜ Plane :=
  (basis R).equivFunL.symm.toHomeomorph.trans (Homeomorph.addLeft R.origin)

private lemma basis_apply (R : Rectangle) (i : Fin 2) : basis R i = side R i := by
  unfold basis
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

private lemma parameterization_apply (R : Rectangle) (a : Fin 2 → ℝ) :
    parameterization R a = position R (a 0) (a 1) := by
  change R.origin + (basis R).equivFun.symm a = _
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, basis_apply, basis_apply]
  simp [position, side, add_assoc]

private def twoCoordinates : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toHomeomorph

private lemma unit_square_interior :
    interior (twoCoordinates ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) =
      twoCoordinates ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  rw [← Homeomorph.preimage_interior, interior_prod_eq, interior_Icc]

private lemma points_image (R : Rectangle) :
    R.points = parameterization R '' (twoCoordinates ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
  ext p
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨![a,b], ⟨ha,hb⟩, parameterization_apply R _⟩
  · rintro ⟨x, ⟨ha,hb⟩, rfl⟩
    exact ⟨x 0, ha, x 1, hb, parameterization_apply R x⟩

private lemma points_interior (R : Rectangle) (p : Plane) :
    p ∈ interior R.points ↔ ∃ a ∈ Ioo (0 : ℝ) 1, ∃ b ∈ Ioo (0 : ℝ) 1,
      p = position R a b := by
  rw [points_image, ← Homeomorph.image_interior, unit_square_interior]
  constructor
  · rintro ⟨x, ⟨ha,hb⟩, rfl⟩
    exact ⟨x 0, ha, x 1, hb, parameterization_apply R x⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨![a,b], ⟨ha,hb⟩, parameterization_apply R _⟩


section PolynomialModel

private abbrev Poly (σ : Type*) := MvPolynomial σ ℚ

private structure Shape (σ : Type*) where
  origin : Fin 2 → Poly σ
  first : Fin 2 → Poly σ
  second : Fin 2 → Poly σ

private def asVector {σ : Type*} (x : σ → ℝ) (f : Fin 2 → Poly σ) : Plane :=
  WithLp.toLp 2 (fun k => MvPolynomial.aeval x (f k))

private def dot {σ : Type*} (u v : Fin 2 → Poly σ) : Poly σ :=
  u 0 * v 0 + u 1 * v 1

private lemma eval_dot {σ : Type*} (x : σ → ℝ) (u v : Fin 2 → Poly σ) :
    MvPolynomial.aeval x (dot u v) = inner ℝ (asVector x u) (asVector x v) := by
  simp [dot, asVector, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]

private def Shape.Valid {σ : Type*} (s : Shape σ) (x : σ → ℝ) : Prop :=
  MvPolynomial.aeval x (dot s.first s.first) ≠ 0 ∧
    MvPolynomial.aeval x (dot s.second s.second) ≠ 0 ∧
    MvPolynomial.aeval x (dot s.first s.second) = 0

private def Shape.rectangle {σ : Type*} (s : Shape σ) (x : σ → ℝ) (h : s.Valid x) : Rectangle :=
  ⟨asVector x s.origin, asVector x s.first, asVector x s.second,
    fun eq => h.1 (by rw [eval_dot, eq]; simp),
    fun eq => h.2.1 (by rw [eval_dot, eq]; simp), (eval_dot x _ _).symm.trans h.2.2⟩

private structure Expression (σ : Type*) (d : ℕ) where
  constant : Poly σ
  coeff : Fin d → Poly σ

private def Expression.row {σ : Type*} {d : ℕ} (e : Expression σ d) (strict : Bool) :
    LinearProjection.Row σ d := ⟨e.constant, e.coeff, strict⟩

private def Expression.sub {σ : Type*} {d : ℕ} (a b : Expression σ d) : Expression σ d :=
  ⟨a.constant - b.constant, fun j => a.coeff j - b.coeff j⟩

private lemma eval_sub_expr {σ : Type*} {d : ℕ} (a b : Expression σ d)
    (x : σ → ℝ) (v : Fin d → ℝ) (strict : Bool) :
    LinearProjection.value ((a.sub b).row strict) x v =
      LinearProjection.value (a.row strict) x v - LinearProjection.value (b.row strict) x v := by
  simp only [LinearProjection.value, Expression.row, Expression.sub, map_sub, sub_mul,
    Finset.sum_sub_distrib]
  ring

private def atPosition {σ : Type*} {d : ℕ} (s : Shape σ) (a b : Fin d) (k : Fin 2) :
    Expression σ d :=
  ⟨s.origin k, fun j => (if j = a then s.first k else 0) + (if j = b then s.second k else 0)⟩

private lemma eval_atPosition {σ : Type*} {d : ℕ} (s : Shape σ) (a b : Fin d) (k : Fin 2)
    (x : σ → ℝ) (h : s.Valid x) (v : Fin d → ℝ) (strict : Bool) :
    LinearProjection.value ((atPosition s a b k).row strict) x v =
      position (s.rectangle x h) (v a) (v b) k := by
  have summand (j : Fin d) :
      MvPolynomial.aeval x ((if j = a then s.first k else 0) +
        (if j = b then s.second k else 0)) * v j =
      (if j = a then MvPolynomial.aeval x (s.first k) * v j else 0) +
        (if j = b then MvPolynomial.aeval x (s.second k) * v j else 0) := by
    rw [map_add, add_mul]
    congr 1 <;> split <;> simp
  simp only [LinearProjection.value, Expression.row, atPosition, summand,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [position, Shape.rectangle, asVector, mul_comm, add_assoc]

private def Satisfies {σ : Type*} {d : ℕ} (rows : Finset (LinearProjection.Row σ d))
    (x : σ → ℝ) (v : Fin d → ℝ) : Prop :=
  ∀ r ∈ rows, LinearProjection.Bound r.strict (LinearProjection.value r x v) 0

private lemma satisfies_union {σ : Type*} {d : ℕ} [DecidableEq (LinearProjection.Row σ d)]
    (a b : Finset (LinearProjection.Row σ d)) (x : σ → ℝ) (v : Fin d → ℝ) :
    Satisfies (a ∪ b) x v ↔ Satisfies a x v ∧ Satisfies b x v := by
  simp only [Satisfies, Finset.mem_union, or_imp, forall_and]

private def Equation {σ : Type*} {d : ℕ} (l r : Expression σ d) :
    Finset (LinearProjection.Row σ d) := by
  classical
  exact {(l.sub r).row false, (r.sub l).row false}

private lemma satisfies_equation {σ : Type*} {d : ℕ} (l r : Expression σ d)
    (x : σ → ℝ) (v : Fin d → ℝ) :
    Satisfies (Equation l r) x v ↔
      LinearProjection.value (l.row false) x v = LinearProjection.value (r.row false) x v := by
  classical
  simp only [Equation, Satisfies, Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and,
    forall_eq, Expression.row, LinearProjection.Bound, Bool.false_eq_true, false_implies, and_true]
  change (LinearProjection.value ((l.sub r).row false) x v ≤ 0 ∧
      LinearProjection.value ((r.sub l).row false) x v ≤ 0) ↔ _
  rw [eval_sub_expr, eval_sub_expr, sub_nonpos, sub_nonpos, le_antisymm_iff]
  rfl

private def slot {σ : Type*} {d : ℕ} (a : Fin d) : Expression σ d :=
  ⟨0, fun j => if j = a then 1 else 0⟩

private def constantExpr {σ : Type*} {d : ℕ} (c : Poly σ) : Expression σ d :=
  ⟨c, fun _ => 0⟩

private lemma eval_slot {σ : Type*} {d : ℕ} (a : Fin d) (x : σ → ℝ) (v : Fin d → ℝ) (strict : Bool) :
    LinearProjection.value ((slot a).row strict) x v = v a := by
  simp only [LinearProjection.value, Expression.row, slot, map_zero, apply_ite, map_one,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add]

private lemma eval_constant {σ : Type*} {d : ℕ} (c : Poly σ) (x : σ → ℝ) (v : Fin d → ℝ) (strict : Bool) :
    LinearProjection.value ((constantExpr c).row strict) x v = MvPolynomial.aeval x c := by
  simp [LinearProjection.value, Expression.row, constantExpr]

private def intervalConstraints {σ : Type*} {d : ℕ} (strict : Bool) (a : Fin d) :
    Finset (LinearProjection.Row σ d) := by
  classical
  exact {((constantExpr 0).sub (slot a)).row strict, ((slot a).sub (constantExpr 1)).row strict}

private lemma satisfies_interval {σ : Type*} {d : ℕ} (strict : Bool) (a : Fin d)
    (x : σ → ℝ) (v : Fin d → ℝ) :
    Satisfies (intervalConstraints strict a) x v ↔
      v a ∈ (if strict then Ioo (0 : ℝ) 1 else Icc 0 1) := by
  classical
  simp only [intervalConstraints, Satisfies, Finset.mem_insert, Finset.mem_singleton, or_imp,
    forall_and, forall_eq]
  change (LinearProjection.Bound strict (LinearProjection.value
      (((constantExpr 0).sub (slot a)).row strict) x v) 0 ∧
    LinearProjection.Bound strict (LinearProjection.value
      (((slot a).sub (constantExpr 1)).row strict) x v) 0) ↔ _
  simp only [eval_sub_expr, eval_constant, eval_slot]
  cases strict <;> simp only [map_zero, map_one, Bool.false_eq_true,
    if_false, if_true, LinearProjection.Bound, false_implies, true_implies, and_true,
    mem_Icc, mem_Ioo] <;> constructor <;> rintro ⟨h₁, h₂⟩ <;>
    repeat' first | constructor | linarith

private def meetConstraints {σ : Type*} {d : ℕ} (r s : Shape σ)
    (strict : Bool) (a b c e : Fin d) : Finset (LinearProjection.Row σ d) := by
  classical
  exact (intervalConstraints strict a ∪ intervalConstraints strict b) ∪
    (intervalConstraints strict c ∪ intervalConstraints strict e) ∪
    (Equation (atPosition r a b 0) (atPosition s c e 0) ∪
      Equation (atPosition r a b 1) (atPosition s c e 1))

private lemma satisfies_meet {σ : Type*} {d : ℕ} (r s : Shape σ)
    (strict : Bool) (a b c e : Fin d) (x : σ → ℝ) (v : Fin d → ℝ)
    (hr : r.Valid x) (hs : s.Valid x) :
    Satisfies (meetConstraints r s strict a b c e) x v ↔
      ((v a ∈ (if strict then Ioo (0 : ℝ) 1 else Icc 0 1) ∧
        v b ∈ (if strict then Ioo (0 : ℝ) 1 else Icc 0 1)) ∧
      (v c ∈ (if strict then Ioo (0 : ℝ) 1 else Icc 0 1) ∧
        v e ∈ (if strict then Ioo (0 : ℝ) 1 else Icc 0 1))) ∧
      position (r.rectangle x hr) (v a) (v b) = position (s.rectangle x hs) (v c) (v e) := by
  classical
  simp only [meetConstraints, satisfies_union, satisfies_interval, satisfies_equation,
    eval_atPosition r a b _ x hr, eval_atPosition s c e _ x hs]
  apply and_congr_right
  intro _
  constructor
  · intro equality
    ext k
    fin_cases k
    · exact equality.1
    · exact equality.2
  · intro equality
    exact ⟨congrArg (fun p : Plane => p 0) equality, congrArg (fun p : Plane => p 1) equality⟩

private lemma packing_test {σ : Type*} (r s : Shape σ) (x : σ → ℝ)
    (hr : r.Valid x) (hs : s.Valid x) :
    LinearProjection.Feasible
      (meetConstraints r s true (0 : Fin 4) 1 2 3) x ↔
      ¬ Disjoint (interior (r.rectangle x hr).points) (interior (s.rectangle x hs).points) := by
  rw [Set.not_disjoint_iff]
  constructor
  · rintro ⟨v, h⟩
    change Satisfies _ x v at h
    obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, eq⟩ := (satisfies_meet r s true 0 1 2 3 x v hr hs).mp h
    exact ⟨position (r.rectangle x hr) (v 0) (v 1),
      (points_interior _ _).mpr ⟨v 0, a, v 1, b, rfl⟩,
      (points_interior _ _).mpr ⟨v 2, c, v 3, d, eq⟩⟩
  · rintro ⟨p, hrp, hsp⟩
    obtain ⟨a, ha, b, hb, eqr⟩ := (points_interior _ _).mp hrp
    obtain ⟨c, hc, d, hd, eqs⟩ := (points_interior _ _).mp hsp
    refine ⟨![a,b,c,d], ?_⟩
    apply (satisfies_meet r s true 0 1 2 3 _ _ hr hs).mpr
    exact ⟨⟨⟨ha,hb⟩,⟨hc,hd⟩⟩, eqr.symm.trans eqs⟩

private def distinctConstraints {σ : Type*} (r s : Shape σ) (axis : Fin 2) :
    Finset (LinearProjection.Row σ 8) := by
  classical
  exact (meetConstraints r s false 0 1 2 3 ∪ meetConstraints r s false 4 5 6 7) ∪
    {((atPosition r 0 1 axis).sub (atPosition r 4 5 axis)).row true}

private lemma satisfies_distinct {σ : Type*} (r s : Shape σ) (x : σ → ℝ)
    (hr : r.Valid x) (axis : Fin 2) (v : Fin 8 → ℝ) :
    Satisfies (distinctConstraints r s axis) x v ↔
      (Satisfies (meetConstraints r s false 0 1 2 3) x v ∧
        Satisfies (meetConstraints r s false 4 5 6 7) x v) ∧
      position (r.rectangle x hr) (v 0) (v 1) axis <
        position (r.rectangle x hr) (v 4) (v 5) axis := by
  classical
  simp only [distinctConstraints, satisfies_union]
  apply and_congr_right
  intro _
  simp only [Satisfies, Finset.mem_singleton, forall_eq]
  rw [eval_sub_expr, eval_atPosition r 0 1 _ _ hr, eval_atPosition r 4 5 _ _ hr]
  constructor
  · exact fun h => sub_neg.mp (h.2 rfl)
  · intro h
    exact ⟨(sub_neg.mpr h).le, fun _ => sub_neg.mpr h⟩

private lemma positive_length_test {σ : Type*} (r s : Shape σ) (x : σ → ℝ)
    (hr : r.Valid x) (hs : s.Valid x) :
    (∃ axis : Fin 2, LinearProjection.Feasible (distinctConstraints r s axis) x) ↔
      ∃ p ∈ (r.rectangle x hr).points ∩ (s.rectangle x hs).points,
        ∃ q ∈ (r.rectangle x hr).points ∩ (s.rectangle x hs).points, p ≠ q := by
  constructor
  · rintro ⟨axis, v, sat⟩
    change Satisfies _ x v at sat
    obtain ⟨⟨hp, hq⟩, order⟩ := (satisfies_distinct r s x hr axis v).mp sat
    obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, first⟩ :=
      (satisfies_meet r s false 0 1 2 3 _ _ hr hs).mp hp
    obtain ⟨⟨⟨e, f⟩, ⟨g, h⟩⟩, second⟩ :=
      (satisfies_meet r s false 4 5 6 7 _ _ hr hs).mp hq
    refine ⟨position (r.rectangle x hr) (v 0) (v 1), ⟨⟨v 0, a, v 1, b, rfl⟩,
      ⟨v 2, c, v 3, d, first⟩⟩, position (r.rectangle x hr) (v 4) (v 5),
      ⟨⟨v 4, e, v 5, f, rfl⟩, ⟨v 6, g, v 7, h, second⟩⟩, ?_⟩
    exact fun eq => order.ne (congrArg (fun p : Plane => p axis) eq)
  · rintro ⟨p, hp, q, hq, different⟩
    have ordered (p q : Plane)
        (hp : p ∈ (r.rectangle x hr).points ∩ (s.rectangle x hs).points)
        (hq : q ∈ (r.rectangle x hr).points ∩ (s.rectangle x hs).points)
        (axis : Fin 2) (lt : p axis < q axis) :
        LinearProjection.Feasible (distinctConstraints r s axis) x := by
      obtain ⟨⟨a, ha, b, hb, eqr⟩, ⟨c, hc, d, hd, eqs⟩⟩ := hp
      obtain ⟨⟨e, he, f, hf, fqr⟩, ⟨g, hg, h, hh, fqs⟩⟩ := hq
      let v : Fin 8 → ℝ := ![a,b,c,d,e,f,g,h]
      refine ⟨v, (satisfies_distinct r s x hr axis v).mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
      · exact (satisfies_meet r s false 0 1 2 3 _ _ hr hs).mpr
          ⟨⟨⟨ha,hb⟩,⟨hc,hd⟩⟩, eqr.symm.trans eqs⟩
      · exact (satisfies_meet r s false 4 5 6 7 _ _ hr hs).mpr
          ⟨⟨⟨he,hf⟩,⟨hg,hh⟩⟩, fqr.symm.trans fqs⟩
      · rwa [eqr, fqr] at lt
    have axisDiff : ∃ axis : Fin 2, p axis ≠ q axis := by
      by_contra! same
      apply different
      ext i
      exact same i
    obtain ⟨axis, haxis⟩ := axisDiff
    exact ⟨axis, haxis.lt_or_gt.elim (ordered p q hp hq axis) (ordered q p hq hp axis)⟩

private def corner {σ : Type*} (r : Shape σ) (i : Fin 4) (k : Fin 2) : Poly σ :=
  ![r.origin k, r.origin k + r.first k, r.origin k + r.second k,
    r.origin k + r.first k + r.second k] i

private lemma corners_range {σ : Type*} (r : Shape σ) (x : σ → ℝ) (hr : r.Valid x) :
    (r.rectangle x hr).corners = Set.range (fun i => asVector x (corner r i)) := by
  have forms : (fun i => asVector x (corner r i)) =
      ![(r.rectangle x hr).origin, (r.rectangle x hr).origin + (r.rectangle x hr).firstSide,
        (r.rectangle x hr).origin + (r.rectangle x hr).secondSide,
        (r.rectangle x hr).origin + (r.rectangle x hr).firstSide + (r.rectangle x hr).secondSide] := by
    funext i
    ext k
    fin_cases i <;> simp [corner, asVector, Shape.rectangle]
  rw [forms]
  ext p
  simp only [Rectangle.corners, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
    Fin.exists_fin_succ]
  simp [eq_comm]

private lemma common_corner_test {σ : Type*} (r s : Shape σ) (x : σ → ℝ)
    (hr : r.Valid x) (hs : s.Valid x) :
    ((r.rectangle x hr).corners ∩ (s.rectangle x hs).corners).Nonempty ↔
      ∃ (i j : Fin 4), ∀ k : Fin 2, MvPolynomial.aeval x (corner r i k - corner s j k) = 0 := by
  rw [corners_range r x hr, corners_range s x hs]
  constructor
  · rintro ⟨p, ⟨i, hi⟩, ⟨j, hj⟩⟩
    refine ⟨i, j, fun k => ?_⟩
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun q : Plane => q k) (hi.trans hj.symm)
  · rintro ⟨i, j, eq⟩
    refine ⟨asVector x (corner r i), ⟨i, rfl⟩, ⟨j, ?_⟩⟩
    ext k
    change MvPolynomial.aeval x (corner s j k) = MvPolynomial.aeval x (corner r i k)
    exact (sub_eq_zero.mp (by simpa only [map_sub] using eq k)).symm

private lemma algebraic_signs {σ : Type*} [Fintype σ] (tests : Finset (Poly σ)) (x : σ → ℝ) :
    ∃ y : σ → ℝ, (∀ i, IsAlgebraic ℚ (y i)) ∧
      ∀ p ∈ tests, LinearProjection.SameSign (MvPolynomial.aeval x p) (MvPolynomial.aeval y p) := by
  classical
  let e := Fintype.equivFin σ
  let xt (i : Fin (Fintype.card σ)) := x (e.symm i)
  let equations := tests.image (MvPolynomial.rename e)
  obtain ⟨yt, alg, _, same⟩ := AlgebraicDensity.algebraic_near_same_signs
    (Fintype.card σ) equations xt 1 (by norm_num)
  refine ⟨yt ∘ e, fun i => alg (e i), fun p hp => ?_⟩
  have obs := same _ (Finset.mem_image_of_mem (MvPolynomial.rename e) hp)
  have back : xt ∘ e = x := by funext i; simp [xt]
  simp only [MvPolynomial.aeval_rename, back] at obs
  exact ⟨obs.1.symm, obs.2.1.symm, obs.2.2.symm⟩

private lemma realize_shapes {σ : Type*} [Fintype σ] {n : ℕ} (r : Fin n → Shape σ)
    (x : σ → ℝ) (valid : ∀ i, (r i).Valid x) :
    ∃ (y : σ → ℝ) (valid' : ∀ i, (r i).Valid y), (∀ k, IsAlgebraic ℚ (y k)) ∧
      (∀ i j,
        Disjoint (interior ((r i).rectangle x (valid i)).points)
            (interior ((r j).rectangle x (valid j)).points) ↔
          Disjoint (interior ((r i).rectangle y (valid' i)).points)
            (interior ((r j).rectangle y (valid' j)).points)) ∧
      ∀ i j, Touch ((r i).rectangle x (valid i)) ((r j).rectangle x (valid j)) ↔
        Touch ((r i).rectangle y (valid' i)) ((r j).rectangle y (valid' j)) := by
  classical
  choose P hP using fun i j : Fin n => LinearProjection.finite_sign_tests 4
    (meetConstraints (r i) (r j) true 0 1 2 3) x
  choose E hE using fun (i j : Fin n) (k : Fin 2) => LinearProjection.finite_sign_tests 8
    (distinctConstraints (r i) (r j) k) x
  let vals (i : Fin n) : Finset (Poly σ) :=
    {dot (r i).first (r i).first, dot (r i).second (r i).second, dot (r i).first (r i).second}
  let C (i j : Fin n) : Finset (Poly σ) :=
    Finset.univ.image fun k : Fin 4 × Fin 4 × Fin 2 => corner (r i) k.1 k.2.2 - corner (r j) k.2.1 k.2.2
  let all (i j : Fin n) : Finset (Poly σ) := (P i j ∪ C i j) ∪ Finset.univ.biUnion (E i j)
  let tests : Finset (Poly σ) := Finset.univ.biUnion vals ∪
    Finset.univ.biUnion (fun i : Fin n => Finset.univ.biUnion (all i))
  obtain ⟨y, alg, signs⟩ := algebraic_signs tests x
  have valMatch (i : Fin n) (p : Poly σ) (hp : p ∈ vals i) :=
    signs p (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩))
  have pairMatch (i j : Fin n) (p : Poly σ) (hp : p ∈ all i j) :=
    signs p (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hp⟩⟩))
  have valid' (i : Fin n) : (r i).Valid y := by
    obtain ⟨a,b,c⟩ := valid i
    refine ⟨(valMatch i _ (by simp [vals])).1.not.mp a, (valMatch i _ (by simp [vals])).1.not.mp b,
      (valMatch i _ (by simp [vals])).1.mp c⟩
  refine ⟨y, valid', alg, ?_, ?_⟩
  · intro i j
    have same := hP i j y (fun p hp => pairMatch i j p
      (Finset.mem_union_left _ (Finset.mem_union_left _ hp)))
    rw [packing_test (r i) (r j) x (valid i) (valid j),
      packing_test (r i) (r j) y (valid' i) (valid' j)] at same
    exact not_iff_not.mp same
  · intro i j
    unfold Touch
    rw [common_corner_test (r i) (r j) x (valid i) (valid j),
      common_corner_test (r i) (r j) y (valid' i) (valid' j),
      ← positive_length_test (r i) (r j) x (valid i) (valid j),
      ← positive_length_test (r i) (r j) y (valid' i) (valid' j)]
    apply or_congr
    · apply exists_congr
      intro a
      apply exists_congr
      intro b
      apply forall_congr'
      intro k
      exact (pairMatch i j _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(a,b,k), Finset.mem_univ _, rfl⟩)))).1
    · apply exists_congr
      intro k
      exact hE i j k y (fun p hp => pairMatch i j p
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hp⟩)))

private abbrev Coordinates (n : ℕ) := Fin n × Fin 3 × Fin 2

private def symbolic {n : ℕ} (i : Fin n) : Shape (Coordinates n) :=
  ⟨fun k => MvPolynomial.X (i,0,k), fun k => MvPolynomial.X (i,1,k),
    fun k => MvPolynomial.X (i,2,k)⟩

private def original {n : ℕ} (r : Fin n → Rectangle) (c : Coordinates n) : ℝ :=
  (![ (r c.1).origin, (r c.1).firstSide, (r c.1).secondSide ] : Fin 3 → Plane) c.2.1 c.2.2

private lemma original_fields {n : ℕ} (r : Fin n → Rectangle) (i : Fin n) :
    asVector (original r) (symbolic i).origin = (r i).origin ∧
    asVector (original r) (symbolic i).first = (r i).firstSide ∧
    asVector (original r) (symbolic i).second = (r i).secondSide := by
  constructor
  · ext k
    simp [asVector, symbolic, original]
  constructor <;> ext k <;> simp [asVector, symbolic, original]

private lemma valid_original {n : ℕ} (r : Fin n → Rectangle) (i : Fin n) :
    (symbolic i).Valid (original r) := by
  obtain ⟨orig, first, second⟩ := original_fields r i
  simp only [Shape.Valid, eval_dot, first, second]
  exact ⟨fun z => (r i).firstSide_ne (inner_self_eq_zero.mp z),
    fun z => (r i).secondSide_ne (inner_self_eq_zero.mp z), (r i).perpendicular⟩

private lemma original_rectangle {n : ℕ} (r : Fin n → Rectangle) (i : Fin n) :
    (symbolic i).rectangle (original r) (valid_original r i) = r i := by
  obtain ⟨orig, first, second⟩ := original_fields r i
  generalize r i = R at orig first second ⊢
  cases R
  simp_all [Shape.rectangle]

/-- Every finite rectangle family has an algebraic realization preserving
its contact relation and every pairwise interior disjointness condition. -/
theorem algebraic_rectangle_model (n : ℕ) (r : Fin n → Rectangle) :
    ∃ s : Fin n → Rectangle,
      (∀ i k, IsAlgebraic ℚ ((s i).origin k) ∧ IsAlgebraic ℚ ((s i).firstSide k) ∧
        IsAlgebraic ℚ ((s i).secondSide k)) ∧
      (∀ i j, Disjoint (interior (r i).points) (interior (r j).points) ↔
        Disjoint (interior (s i).points) (interior (s j).points)) ∧
      ∀ i j, Touch (r i) (r j) ↔ Touch (s i) (s j) := by
  obtain ⟨y, valid, alg, packed, contacts⟩ :=
    realize_shapes symbolic (original r) (valid_original r)
  let s (i : Fin n) := (symbolic i).rectangle y (valid i)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i k
    simp [s, Shape.rectangle, asVector, symbolic, alg]
  · intro i j
    simpa only [s, original_rectangle] using packed i j
  · intro i j
    simpa only [s, original_rectangle] using contacts i j


end PolynomialModel

end

end RectangleLinearConstraints

theorem OMA.solution : OMA.R_mo_408200_R1.H1 := by
  intro n R packed
  obtain ⟨S, coords, samePacking, sameTouch⟩ :=
    RectangleLinearConstraints.algebraic_rectangle_model n R
  exact ⟨S, coords, fun i j ne => (samePacking i j).mp (packed i j ne),
    fun i j _ => sameTouch i j⟩
