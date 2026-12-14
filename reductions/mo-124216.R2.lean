import OMAStatements.S_mo_124216

/-!
# Critical recurrence at the outer endpoints of Mandelbrot slices

A point of an algebraic line with a neutral periodic orbit or a repeated
critical iterate has algebraic line parameter. For a transcendental parameter,
one can translate it by a large natural number via a complex field embedding
fixing all algebraic numbers. At the translated parameter every periodic
multiplier has norm greater than one, and the critical orbit is injective.
For a neutral multiplier, apply the embedding to the product of the multiplier
and its complex conjugate. Both factors become periodic multipliers at large
parameters, so their product cannot be one.

The remaining cases differ according to whether the critical orbit stays away
from zero eventually or returns arbitrarily close to zero arbitrarily late.
-/

open scoped IntermediateField.algebraAdjoinAdjoin

namespace OMA.R_mo_124216_R2

open OMA.S_mo_124216

private theorem shift_transcendental (K : IntermediateField ℚ ℂ) {x : ℂ}
    (hx : Transcendental K x) (d : K) :
    ∃ f : ℂ →ₐ[K] ℂ, f x = x + algebraMap K ℂ d := by
  classical
  have hsingle : AlgebraicIndepOn K id ({x} : Set ℂ) := by
    exact (algebraicIndependent_singleton_iff (R := K)
      (x := fun i : ({x} : Set ℂ) => (i : ℂ)) ⟨x, rfl⟩).mpr hx
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset hsingle
  let i₀ : s := ⟨x, hs (Set.mem_singleton x)⟩
  let v : s → ℂ := Subtype.val
  change IsTranscendenceBasis K v at hb
  let c (i : s) : K := if i = i₀ then d else 0
  let p : MvPolynomial s K →ₐ[K] MvPolynomial s K :=
    MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (c i)
  let q : MvPolynomial s K →ₐ[K] MvPolynomial s K :=
    MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (c i)
  have hp : q.comp p = AlgHom.id K _ := by
    ext i
    simp [q, p]
  have hp' : Function.Injective p := by
    have hleft : Function.LeftInverse q p := fun a => DFunLike.congr_fun hp a
    exact hleft.injective
  let g : Algebra.adjoin K (Set.range v) →ₐ[K] ℂ :=
    ((MvPolynomial.aeval v).comp p).comp hb.1.aevalEquiv.symm.toAlgHom
  have hg : Function.Injective g :=
    ((algebraicIndependent_iff_injective_aeval.mp hb.1).comp hp').comp hb.1.aevalEquiv.symm.injective
  let L := IntermediateField.adjoin K (Set.range v)
  let G : L →ₐ[K] ℂ := IsFractionRing.liftAlgHom hg
  let : Algebra.IsAlgebraic L ℂ := hb.isAlgebraic_field
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := K) (L := L) (M := ℂ) (E := ℂ) G
  let a := hb.1.aevalEquiv (MvPolynomial.X i₀)
  have ha : ((algebraMap (Algebra.adjoin K (Set.range v)) L) a : ℂ) = x := by
    change (a : ℂ) = x
    simp [a, v, i₀]
  refine ⟨f, ?_⟩
  rw [← ha]
  have hg₀ := DFunLike.congr_fun hf (algebraMap (Algebra.adjoin K (Set.range v)) L a)
  change f (((algebraMap (Algebra.adjoin K (Set.range v)) L) a : L) : ℂ) =
    G (algebraMap (Algebra.adjoin K (Set.range v)) L a) at hg₀
  rw [hg₀, ha]
  change G (algebraMap (Algebra.adjoin K (Set.range v)) L a) = _
  rw [show G (algebraMap (Algebra.adjoin K (Set.range v)) L a) = g a from
    IsFractionRing.lift_algebraMap (K := L) hg a]
  simp [g, a, p, c, v, i₀]

private def orbit (c z : ℂ) (n : ℕ) : ℂ := (fun w : ℂ => w ^ 2 + c)^[n] z

private theorem orbit_succ (c z : ℂ) (n : ℕ) :
    orbit c z (n + 1) = orbit c z n ^ 2 + c :=
  Function.iterate_succ_apply' _ _ _

private theorem orbit_periodic {c z : ℂ} {n : ℕ} (h : orbit c z n = z) :
    Function.Periodic (orbit c z) n := by
  intro i
  change (fun w : ℂ => w ^ 2 + c)^[i+n] z = _
  rw [Function.iterate_add_apply]
  change orbit c (orbit c z n) i = orbit c z i
  rw [h]

private theorem norm_orbit_lt_of_periodic {c z : ℂ} {n : ℕ} (hc : 4 < ‖c‖)
    (hn : 0 < n) (hp : orbit c z n = z) (i : ℕ) :
    ‖orbit c z i‖ < ‖c‖ - 1 := by
  have hnonempty : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range n) (fun j => ‖orbit c z j‖) hnonempty
  let R := ‖orbit c z j‖
  have hbound (k : ℕ) : ‖orbit c z k‖ ≤ R := by
    rw [← (orbit_periodic hp).map_mod_nat k]
    exact hmax _ (Finset.mem_range.mpr (Nat.mod_lt _ hn))
  have hsq : R ^ 2 ≤ R + ‖c‖ := by
    have h := norm_sub_le (orbit c z (j+1)) c
    rw [orbit_succ, add_sub_cancel_right, norm_pow] at h
    rw [← orbit_succ] at h
    exact h.trans (add_le_add_left (hbound (j+1)) _)
  have hR : R < ‖c‖ - 1 := by
    by_contra! h
    have hprod := mul_nonneg (show 0 ≤ R - (‖c‖ - 1) by linarith)
      (show 0 ≤ R + (‖c‖ - 1) - 1 by linarith)
    nlinarith
  exact (hbound i).trans_lt hR

private theorem norm_orbit_gt_one {c z : ℂ} {n : ℕ} (hc : 4 < ‖c‖)
    (hn : 0 < n) (hp : orbit c z n = z) (i : ℕ) :
    1 < ‖orbit c z i‖ := by
  have hi : ‖c‖ ≤ ‖orbit c z (i+1)‖ + ‖orbit c z i‖ ^ 2 := by
    have h := norm_sub_le (orbit c z (i+1)) (orbit c z i ^ 2)
    rw [orbit_succ, add_sub_cancel_left, norm_pow] at h
    rw [← orbit_succ] at h
    exact h
  by_contra! h
  have hpow : ‖orbit c z i‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (orbit c z i)]
  linarith [norm_orbit_lt_of_periodic hc hn hp (i+1)]

private def multiplier (c z : ℂ) (n : ℕ) : ℂ :=
  ∏ i ∈ Finset.range n, (2 * orbit c z i)

private theorem norm_multiplier_gt_one {c z : ℂ} {n : ℕ} (hc : 4 < ‖c‖)
    (hn : 0 < n) (hp : orbit c z n = z) : 1 < ‖multiplier c z n‖ := by
  rw [multiplier, norm_prod]
  have hproduct := Finset.prod_lt_prod_of_nonempty
    (s := Finset.range n) (f := fun _ => (1 : ℝ))
    (g := fun i => ‖2 * orbit c z i‖) (fun _ _ => zero_lt_one)
  have hentries (i : ℕ) : 1 < ‖2 * orbit c z i‖ := by
    rw [norm_mul, Complex.norm_ofNat]
    linarith [norm_orbit_gt_one hc hn hp i]
  simpa using hproduct (fun i _ => hentries i) (Finset.nonempty_range_iff.mpr hn.ne')

private theorem map_orbit {K : IntermediateField ℚ ℂ} (f : ℂ →ₐ[K] ℂ)
    (c z : ℂ) (n : ℕ) : f (orbit c z n) = orbit (f c) (f z) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [orbit_succ, ih]

private theorem map_multiplier {K : IntermediateField ℚ ℂ} (f : ℂ →ₐ[K] ℂ)
    (c z : ℂ) (n : ℕ) :
    f (multiplier c z n) = multiplier (f c) (f z) n := by
  simp [multiplier, map_orbit, map_ofNat]

private theorem shift_large_on_line {lam mu : ℂ} {t : ℝ}
    (hlam : IsAlgebraic ℚ lam) (hmu : IsAlgebraic ℚ mu) (hm : mu ≠ 0)
    (ht : Transcendental ℚ t) :
    ∃ f : ℂ →ₐ[algebraicClosure ℚ ℂ] ℂ,
      4 < ‖f (lam + (t : ℂ) * mu)‖ ∧
      f (starRingEnd ℂ (lam + (t : ℂ) * mu)) = starRingEnd ℂ (f (lam + (t : ℂ) * mu)) := by
  let K := algebraicClosure ℚ ℂ
  let c := lam + (t : ℂ) * mu
  let : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℂ
  have htc : Transcendental K (t : ℂ) := by
    apply (Algebra.IsAlgebraic.transcendental_iff (R := ℚ) (S := K)).mp
    exact (transcendental_algebraMap_iff Complex.ofReal_injective).mpr ht
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 + ‖lam‖) / ‖mu‖ - t)
  obtain ⟨f, hf⟩ := shift_transcendental K htc (N : K)
  have hf_fix {w : ℂ} (hw : IsAlgebraic ℚ w) : f w = w :=
    f.commutes (⟨w, (mem_algebraicClosure_iff).mpr hw⟩ : K)
  have hft : f (t : ℂ) = ((t + (N : ℝ) : ℝ) : ℂ) := by
    rw [hf, Complex.ofReal_add, Complex.ofReal_natCast, map_natCast]
  have hfc : f c = lam + ((t + (N : ℝ) : ℝ) : ℂ) * mu := by
    simp only [c, map_add, map_mul, hf_fix hlam, hf_fix hmu, hft]
  have hfc_conj : f (starRingEnd ℂ c) = starRingEnd ℂ (f c) := by
    have hla : IsAlgebraic ℚ (starRingEnd ℂ lam) :=
      hlam.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
    have hma : IsAlgebraic ℚ (starRingEnd ℂ mu) :=
      hmu.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
    simp [c, hfc, hft, hf_fix hla, hf_fix hma]
  refine ⟨f, ?_, hfc_conj⟩
  change 4 < ‖f c‖
  have hnorm : 0 < ‖mu‖ := norm_pos_iff.mpr hm
  have hdiv : (4 + ‖lam‖) / ‖mu‖ < t + (N : ℝ) := by linarith
  have hpos : 0 ≤ t + (N : ℝ) := by
    have : 0 ≤ (4 + ‖lam‖) / ‖mu‖ := by positivity
    linarith
  have hlarge := (div_lt_iff₀ hnorm).mp hdiv
  have hrev := norm_sub_le (f c) lam
  rw [hfc, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hpos, ← hfc] at hrev
  linarith

theorem algebraic_of_neutral_on_line {lam mu : ℂ} {t : ℝ} {z : ℂ} {n : ℕ}
    (hlam : IsAlgebraic ℚ lam) (hmu : IsAlgebraic ℚ mu) (hm : mu ≠ 0)
    (hn : 0 < n) (hp : orbit (lam + (t : ℂ) * mu) z n = z)
    (hunit : ‖multiplier (lam + (t : ℂ) * mu) z n‖ = 1) :
    IsAlgebraic ℚ t := by
  let c := lam + (t : ℂ) * mu
  change orbit c z n = z at hp
  by_contra ht
  obtain ⟨f, hbig, hfc_conj⟩ := shift_large_on_line hlam hmu hm ht
  change 4 < ‖f c‖ at hbig
  change f (starRingEnd ℂ c) = starRingEnd ℂ (f c) at hfc_conj
  have hp₀ : orbit (f c) (f z) n = f z := by
    simpa only [map_orbit] using congrArg f hp
  have hconj_orbit (k : ℕ) : starRingEnd ℂ (orbit c z k) =
      orbit (starRingEnd ℂ c) (starRingEnd ℂ z) k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [orbit_succ, ih]
  have hconj_mult : starRingEnd ℂ (multiplier c z n) =
      multiplier (starRingEnd ℂ c) (starRingEnd ℂ z) n := by
    simp [multiplier, hconj_orbit, map_ofNat]
  have hp₁ : orbit (f (starRingEnd ℂ c)) (f (starRingEnd ℂ z)) n = f (starRingEnd ℂ z) := by
    simpa only [hconj_orbit, map_orbit] using congrArg (fun w => f (starRingEnd ℂ w)) hp
  have hbig₁ : 4 < ‖f (starRingEnd ℂ c)‖ := by simpa [hfc_conj] using hbig
  have hprod : multiplier c z n * starRingEnd ℂ (multiplier c z n) = 1 := by
    change ‖multiplier c z n‖ = 1 at hunit
    simpa [hunit] using RCLike.mul_conj (multiplier c z n)
  have hmapped := congrArg f hprod
  simp only [map_mul, map_one, hconj_mult, map_multiplier] at hmapped
  have hnorm := congrArg (fun w : ℂ => ‖w‖) hmapped
  simp only [norm_mul, norm_one] at hnorm
  have h0 := norm_multiplier_gt_one hbig hn hp₀
  have h1 := norm_multiplier_gt_one hbig₁ hn hp₁
  nlinarith

private theorem norm_critical_orbit_ge {c : ℂ} (hc : 4 < ‖c‖) (k : ℕ) :
    ‖c‖ ≤ ‖orbit c 0 (k+1)‖ := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    have h := norm_sub_le (orbit c 0 (k+1+1)) c
    rw [orbit_succ, add_sub_cancel_right, norm_pow, ← orbit_succ] at h
    have hsq := mul_nonneg (sub_nonneg.mpr ih)
      (add_nonneg (norm_nonneg (orbit c 0 (k+1))) (norm_nonneg c))
    nlinarith

private theorem critical_orbit_ne_of_large {c : ℂ} (hc : 4 < ‖c‖) {a b : ℕ}
    (hab : a < b) : orbit c 0 a ≠ orbit c 0 b := by
  intro heq
  cases a with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hab.ne'
    change (0 : ℂ) = orbit c 0 (k+1) at heq
    have hk := norm_critical_orbit_ge hc k
    rw [← heq, norm_zero] at hk
    linarith
  | succ a =>
    have hper : orbit c (orbit c 0 (a+1)) (b-(a+1)) = orbit c 0 (a+1) := by
      change (fun w : ℂ => w^2+c)^[(b-(a+1))] ((fun w : ℂ => w^2+c)^[a+1] 0) = _
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le]
      exact heq.symm
    have h := norm_orbit_lt_of_periodic hc (Nat.sub_pos_of_lt hab) hper 0
    change ‖orbit c 0 (a+1)‖ < ‖c‖ - 1 at h
    linarith [norm_critical_orbit_ge hc a]

theorem algebraic_of_finite_critical_orbit_on_line {lam mu : ℂ} {t : ℝ} {i j : ℕ}
    (hlam : IsAlgebraic ℚ lam) (hmu : IsAlgebraic ℚ mu) (hm : mu ≠ 0)
    (hij : i < j) (h : orbit (lam + (t : ℂ) * mu) 0 i = orbit (lam + (t : ℂ) * mu) 0 j) :
    IsAlgebraic ℚ t := by
  by_contra ht
  obtain ⟨f, hf, _⟩ := shift_large_on_line hlam hmu hm ht
  apply critical_orbit_ne_of_large hf hij
  simpa only [map_orbit, map_zero] using congrArg f h

/-- Endpoint algebraicity in the absence of neutral cycles, with an injective
critical orbit that eventually stays away from zero. -/
def H1 : Prop :=
  ∀ lam mu : ℂ, IsAlgebraic ℚ lam → IsAlgebraic ℚ mu →
    lam ∈ mandelbrot → mu ≠ 0 →
    let t := sSup {t : ℝ | lam + (t : ℂ) * mu ∈ mandelbrot}
    let f := fun z : ℂ => z ^ 2 + (lam + (t : ℂ) * mu)
    Function.Injective (fun n : ℕ => f^[n] 0) →
    (∀ (n : ℕ) (z : ℂ), 0 < n → f^[n] z = z →
      ‖∏ i ∈ Finset.range n, (2 * f^[i] z)‖ ≠ 1) →
    (∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N, ε ≤ ‖f^[n] 0‖) →
    IsAlgebraic ℚ t

/-- Endpoint algebraicity in the absence of neutral cycles, with an injective
critical orbit that returns arbitrarily close to zero. -/
def H2 : Prop :=
  ∀ lam mu : ℂ, IsAlgebraic ℚ lam → IsAlgebraic ℚ mu →
    lam ∈ mandelbrot → mu ≠ 0 →
    let t := sSup {t : ℝ | lam + (t : ℂ) * mu ∈ mandelbrot}
    let f := fun z : ℂ => z ^ 2 + (lam + (t : ℂ) * mu)
    Function.Injective (fun n : ℕ => f^[n] 0) →
    (∀ (n : ℕ) (z : ℂ), 0 < n → f^[n] z = z →
      ‖∏ i ∈ Finset.range n, (2 * f^[i] z)‖ ≠ 1) →
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ‖f^[n] 0‖ < ε) →
    IsAlgebraic ℚ t

theorem main : H1 → H2 → type_of% @OMA.S_mo_124216.main := by
  intro haway hreturn lam mu hlam hmu hmem hm
  let t := sSup {t : ℝ | lam + (t : ℂ) * mu ∈ mandelbrot}
  let c := lam + (t : ℂ) * mu
  change IsAlgebraic ℚ t
  by_contra ht
  have hinj : Function.Injective (orbit c 0) := by
    intro i j h
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (ht (algebraic_of_finite_critical_orbit_on_line hlam hmu hm hlt h)).elim
    · rfl
    · exact (ht (algebraic_of_finite_critical_orbit_on_line hlam hmu hm hgt h.symm)).elim
  have hneutral (n : ℕ) (z : ℂ) (hn : 0 < n) (hp : orbit c z n = z) :
      ‖multiplier c z n‖ ≠ 1 :=
    fun hu => ht (algebraic_of_neutral_on_line hlam hmu hm hn hp hu)
  by_cases hrec : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ‖orbit c 0 n‖ < ε
  · exact ht (hreturn lam mu hlam hmu hmem hm hinj hneutral hrec)
  · push_neg at hrec
    exact ht (haway lam mu hlam hmu hmem hm hinj hneutral hrec)

end OMA.R_mo_124216_R2
