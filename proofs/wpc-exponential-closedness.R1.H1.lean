import OMAReductions.R_wpc_exponential_closedness_R1
import Mathlib

namespace ExpAnalytic

open Complex Metric Set Filter Topology

/-- If `f : ℂ → ℂ` is entire and nowhere vanishing, then `f = exp ∘ g` for some entire `g : ℂ → ℂ`. -/
lemma exists_differentiable_exp_eq (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hne : ∀ z, f z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z : ℂ, Complex.exp (g z) = f z := by
  have hU : IsSimplyConnected (Set.univ : Set ℂ) :=
    (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  have h0 : (0 : ℂ) ∉ f '' Set.univ := by
    rintro ⟨z, -, hz⟩; exact hne z hz
  obtain ⟨g, hgc, hgf⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hU isOpen_univ hf.continuous.continuousOn h0
  have hgc' : Continuous g := continuousOn_univ.mp hgc
  have hgf' : ∀ z : ℂ, Complex.exp (g z) = f z := fun z => hgf (Set.mem_univ z)
  refine ⟨g, fun z₀ => ?_, hgf'⟩
  -- Local inverse of `Complex.exp` at `g z₀` is differentiable, and agrees with `g` near `z₀`!
  let e := (Complex.hasStrictDerivAt_exp (g z₀)).localInverse Complex.exp (Complex.exp (g z₀)) (g z₀)
    (Complex.exp_ne_zero (g z₀))
  have he_deriv : HasStrictDerivAt e (Complex.exp (g z₀))⁻¹ (Complex.exp (g z₀)) :=
    (Complex.hasStrictDerivAt_exp (g z₀)).to_localInverse (Complex.exp_ne_zero (g z₀))
  have he_left : ∀ᶠ w in 𝓝 (g z₀), e (Complex.exp w) = w :=
    (Complex.hasStrictDerivAt_exp (g z₀)).eventually_left_inverse (Complex.exp_ne_zero (g z₀))
  have hg_eq : g =ᶠ[𝓝 z₀] fun z => e (f z) := by
    have h1 : ∀ᶠ z in 𝓝 z₀, e (Complex.exp (g z)) = g z :=
      (hgc'.continuousAt.tendsto).eventually he_left
    filter_upwards [h1] with z hz
    rw [← hz, hgf' z]
  have hcomp : DifferentiableAt ℂ (fun z => e (f z)) z₀ := by
    have he_diff : DifferentiableAt ℂ e (f z₀) := by
      rw [← hgf' z₀]; exact he_deriv.hasDerivAt.differentiableAt
    exact he_diff.comp z₀ (hf z₀)
  exact hcomp.congr_of_eventuallyEq hg_eq

/-- **Hadamard / Borel–Carathéodory Order-1 Theorem:**
If `f : ℂ → ℂ` is entire, nowhere vanishing, and satisfies `‖f z‖ ≤ Real.exp (A + B * ‖z‖)` for all `z`,
then `f z = Complex.exp (a * z + b)` for some `a b : ℂ`. -/
theorem entire_ne_zero_exp_growth_eq_exp_linear
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hne : ∀ z, f z ≠ 0)
    (hgrowth : ∃ A B : ℝ, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (A + B * ‖z‖)) :
    ∃ a b : ℂ, ∀ z : ℂ, f z = Complex.exp (a * z + b) := by
  obtain ⟨g, hg, hgf⟩ := exists_differentiable_exp_eq f hf hne
  obtain ⟨A, B, hAB⟩ := hgrowth
  have hre : ∀ z : ℂ, (g z).re ≤ A + B * ‖z‖ := fun z => by
    have h1 : Real.exp (g z).re ≤ Real.exp (A + B * ‖z‖) := by
      rw [← Complex.norm_exp, hgf z]; exact hAB z
    exact Real.exp_le_exp.mp h1
  -- Set nonnegative constants `A' ≥ 1` and `B' ≥ 0` so `M(R) = A' + B' * (2 * R) > 0`.
  let A' : ℝ := max A 0 + 1
  let B' : ℝ := max B 0
  have hA'_pos : 0 < A' := by dsimp [A']; linarith [le_max_right A (0 : ℝ)]
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  -- Linear growth bound on `‖g z‖` via Borel–Carathéodory on `ball 0 (2 * r)` for any `r ≥ ‖z‖, r > 0`:
  have hg_lin : ∀ z : ℂ, ‖g z‖ ≤ (2 * A' + 3 * ‖g 0‖) + (4 * B') * (‖z‖ + 1) := by
    intro z
    let r : ℝ := ‖z‖ + 1
    have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
    have h2r_pos : 0 < 2 * r := by linarith
    have hz_ball : z ∈ ball (0 : ℂ) (2 * r) := by
      rw [mem_ball_zero_iff]; dsimp [r]; linarith [norm_nonneg z]
    let M : ℝ := A' + B' * (2 * r)
    have hM_pos : 0 < M := by dsimp [M]; nlinarith
    have hmaps : Set.MapsTo g (ball (0 : ℂ) (2 * r)) {w | w.re ≤ M} := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      show (g w).re ≤ A' + B' * (2 * r)
      have h1 := hre w
      have h2 : A ≤ A' := by dsimp [A']; linarith [le_max_left A (0 : ℝ)]
      have h3 : B * ‖w‖ ≤ B' * (2 * r) := by
        calc B * ‖w‖ ≤ B' * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg w)
          _ ≤ B' * (2 * r) := mul_le_mul_of_nonneg_left hw.le hB'_nn
      linarith
    have hbc := Complex.borelCaratheodory hM_pos hg.differentiableOn hmaps h2r_pos hz_ball
    have hden : r ≤ 2 * r - ‖z‖ := by dsimp [r]; linarith
    have hden_pos : 0 < 2 * r - ‖z‖ := by linarith
    have hterm1 : 2 * M * ‖z‖ / (2 * r - ‖z‖) ≤ 2 * M := by
      rw [div_le_iff₀ hden_pos]
      have hz_le_r : ‖z‖ ≤ r := by dsimp [r]; linarith
      nlinarith
    have hterm2 : ‖g 0‖ * (2 * r + ‖z‖) / (2 * r - ‖z‖) ≤ 3 * ‖g 0‖ := by
      rw [div_le_iff₀ hden_pos]
      have hz_le_r : ‖z‖ ≤ r := by dsimp [r]; linarith
      nlinarith [norm_nonneg (g 0)]
    have hsum : 2 * M + 3 * ‖g 0‖ = (2 * A' + 3 * ‖g 0‖) + (4 * B') * r := by
      dsimp [M]; ring
    linarith
  -- Cauchy's estimate for `iteratedDeriv 2 g c` gives `deriv (deriv g) c = 0` for all `c : ℂ`!
  let C₀ : ℝ := 2 * A' + 3 * ‖g 0‖ + 4 * B'
  let C₁ : ℝ := 4 * B'
  have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; linarith [norm_nonneg (g 0)]
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; linarith
  have hg_lin' : ∀ z : ℂ, ‖g z‖ ≤ C₀ + C₁ * ‖z‖ := fun z => by
    have h1 := hg_lin z
    dsimp [C₀, C₁]
    linarith
  have hd2_zero : ∀ c : ℂ, deriv (deriv g) c = 0 := by
    intro c
    have hit2 : iteratedDeriv 2 g c = deriv (deriv g) c := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [← hit2, ← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    let K : ℝ := C₀ + C₁ * ‖c‖ + C₁
    have hK_nn : 0 ≤ K := by dsimp [K]; positivity
    let R : ℝ := max 1 (2 * (K + 1) / ε)
    have hR_ge1 : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := by linarith
    have hR_ge : 2 * (K + 1) / ε ≤ R := le_max_right _ _
    have hbound : ∀ z ∈ sphere c R, ‖g z‖ ≤ K * R := by
      intro z hz
      rw [mem_sphere_iff_norm] at hz
      have hzn : ‖z‖ ≤ ‖c‖ + R := by
        calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
          _ = R + ‖c‖ := by rw [hz]
          _ = ‖c‖ + R := add_comm _ _
      have h1 := hg_lin' z
      have h2 : C₀ + C₁ * ‖z‖ ≤ (C₀ + C₁ * ‖c‖) + C₁ * R := by nlinarith
      have h3 : (C₀ + C₁ * ‖c‖) * 1 ≤ (C₀ + C₁ * ‖c‖) * R :=
        mul_le_mul_of_nonneg_left hR_ge1 (by positivity)
      dsimp [K]
      nlinarith
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR_pos
      hg.diffContOnCl hbound
    have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hfac] at hcauchy
    have hstep : 2 * (K * R) / R ^ 2 ≤ ε := by
      have hsq : R ^ 2 = R * R := sq R
      rw [hsq, show 2 * (K * R) / (R * R) = 2 * K / R by field_simp]
      rw [div_le_iff₀ hR_pos]
      have h1 : 2 * (K + 1) ≤ ε * R := by
        have := (div_le_iff₀ hε).mp hR_ge
        linarith
      linarith
    exact hcauchy.trans hstep
  -- Integrate `deriv (deriv g) = 0` twice to get `g z = a * z + b`!
  have hdg_diff : Differentiable ℂ (deriv g) := hg.deriv
  have hdg_const : ∀ z : ℂ, deriv g z = deriv g 0 := fun z =>
    is_const_of_deriv_eq_zero hdg_diff hd2_zero z 0
  let a : ℂ := deriv g 0
  let b : ℂ := g 0
  have hlin_zero : ∀ z : ℂ, deriv (fun w => g w - a * w) z = 0 := by
    intro z
    have h1 : HasDerivAt (fun w => g w - a * w) (deriv g z - a) z := by
      have hg' : HasDerivAt g (deriv g z) z := (hg z).hasDerivAt
      have ha' : HasDerivAt (fun w => a * w) a z := by
        simpa using (hasDerivAt_id z).const_mul a
      exact hg'.sub ha'
    rw [h1.deriv, hdg_const z, sub_self]
  have hdiff_lin : Differentiable ℂ (fun w => g w - a * w) :=
    hg.sub (differentiable_id.const_mul a)
  refine ⟨a, b, fun z => ?_⟩
  have hgz : g z - a * z = g 0 - a * 0 :=
    is_const_of_deriv_eq_zero hdiff_lin hlin_zero z 0
  have hgz' : g z = a * z + b := by
    simp only [mul_zero, sub_zero] at hgz
    dsimp [b]
    linear_combination hgz
  rw [← hgf z, hgz']

end ExpAnalytic

namespace ExpClosedAlg

open Polynomial MvPolynomial

/-- Ring equivalence `ℂ[x, y] ≃+* ℂ[x][y]`, sending `Sum.inl 0 ↦ C X` and `Sum.inr 0 ↦ X`. -/
noncomputable def toPolyPoly : MvPolynomial (Fin 1 ⊕ Fin 1) ℂ ≃+* Polynomial (Polynomial ℂ) :=
  let e1 : (Fin 1 ⊕ Fin 1) ≃ Option (Fin 1) :=
    { toFun := fun s => match s with | Sum.inl i => some i | Sum.inr _ => none
      invFun := fun o => match o with | some i => Sum.inl i | none => Sum.inr 0
      left_inv := fun s => by cases s with | inl i => rfl | inr i => simp [Subsingleton.elim i 0]
      right_inv := fun o => by cases o <;> rfl }
  (((MvPolynomial.renameEquiv ℂ e1).trans (MvPolynomial.optionEquivLeft ℂ (Fin 1))).toRingEquiv).trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv)

lemma toPolyPoly_X_inl : toPolyPoly (MvPolynomial.X (Sum.inl 0)) = Polynomial.C Polynomial.X := by
  simp [toPolyPoly]

lemma toPolyPoly_X_inr : toPolyPoly (MvPolynomial.X (Sum.inr 0)) = Polynomial.X := by
  simp [toPolyPoly]

lemma toPolyPoly_C (c : ℂ) : toPolyPoly (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  simp [toPolyPoly]

lemma eval_eq_toPolyPoly_eval (q : MvPolynomial (Fin 1 ⊕ Fin 1) ℂ) (z w : ℂ) :
    MvPolynomial.eval (Sum.elim (fun _ => z) (fun _ => w)) q =
      ((toPolyPoly q).map (Polynomial.evalRingHom z)).eval w := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp [toPolyPoly_C]
  | add p₁ p₂ ih₁ ih₂ =>
    simp [ih₁, ih₂]
  | mul_X p i ih =>
    rcases i with i | i
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [toPolyPoly_X_inl, ih]
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [toPolyPoly_X_inr, ih]

/-- Every nonzero prime ideal `I ⊆ ℂ[x, y]` with `y ∉ I` and `x - c ∉ I` for all `c : ℂ`
    is contained in `(P)` (in fact equals `(P)`) for a polynomial `P ∈ ℂ[x][y]` with
    `1 ≤ P.natDegree` and `P.coeff 0 ≠ 0`. -/
theorem ideal_principal_of_prime
    (I : Ideal (MvPolynomial (Fin 1 ⊕ Fin 1) ℂ))
    (hne : I ≠ ⊥)
    (hprime : I.IsPrime)
    (hy : MvPolynomial.X (Sum.inr 0) ∉ I)
    (hx : ∀ c : ℂ, MvPolynomial.X (Sum.inl 0) - MvPolynomial.C c ∉ I) :
    ∃ P : Polynomial (Polynomial ℂ),
      1 ≤ P.natDegree ∧
      P.coeff 0 ≠ 0 ∧
      ∀ q ∈ I, P ∣ toPolyPoly q := by
  classical
  let J : Ideal (Polynomial (Polynomial ℂ)) := I.map toPolyPoly.toRingHom
  have hJ_mem : ∀ f : Polynomial (Polynomial ℂ), f ∈ J ↔ toPolyPoly.symm f ∈ I := by
    intro f
    rw [show J = I.map toPolyPoly.toRingHom from rfl,
        Ideal.mem_map_iff_of_surjective toPolyPoly.toRingHom toPolyPoly.surjective]
    constructor
    · rintro ⟨q, hq, rfl⟩; simpa using hq
    · intro h; exact ⟨toPolyPoly.symm f, h, by simp⟩
  have hJ_prime : J.IsPrime := Ideal.map_isPrime_of_equiv toPolyPoly
  have hJ_ne_bot : J ≠ ⊥ := by
    intro hbot
    apply hne
    rw [eq_bot_iff]
    intro q hq
    have : toPolyPoly q ∈ J := Ideal.mem_map_of_mem _ hq
    rw [hbot, Ideal.mem_bot] at this
    exact (map_eq_zero_iff toPolyPoly toPolyPoly.injective).mp this
  have hJ_X : Polynomial.X ∉ J := by
    rw [hJ_mem]; simpa [← toPolyPoly_X_inr] using hy
  have hJ_lin : ∀ c : ℂ, Polynomial.C (Polynomial.X - Polynomial.C c) ∉ J := by
    intro c
    rw [hJ_mem]
    have h1 : toPolyPoly.symm (Polynomial.C (Polynomial.X - Polynomial.C c)) =
        MvPolynomial.X (Sum.inl 0) - MvPolynomial.C c := by
      apply toPolyPoly.injective
      simp [toPolyPoly_X_inl, toPolyPoly_C]
    rw [h1]
    exact hx c
  -- Step 1: `J` contains no nonzero constant polynomial `C r` (`r : ℂ[x]`).
  have hJ_const : ∀ r : Polynomial ℂ, Polynomial.C r ∈ J → r = 0 := by
    intro r hr
    by_contra hr0
    induction hn : r.natDegree using Nat.strong_induction_on generalizing r with
    | h d ih =>
      by_cases hd : d = 0
      · -- `r` is a nonzero scalar in `ℂ`, so `C r` is a unit, contradicting `J.IsPrime`!
        have hr_eq : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
        have hc0 : r.coeff 0 ≠ 0 := by
          intro h0; rw [hr_eq, h0, map_zero] at hr0; exact hr0 rfl
        have hunit : IsUnit (Polynomial.C r) := by
          rw [hr_eq]
          exact (IsUnit.mk0 (r.coeff 0) hc0).map Polynomial.C |>.map Polynomial.C
        exact hJ_prime.ne_top (Ideal.eq_top_of_isUnit_mem J hr hunit)
      · -- `r` has degree `≥ 1`, so over algebraically closed `ℂ` it has a root `c`!
        have hdeg_pos : r.degree ≠ 0 := by
          intro h0; exact hd (by rw [← hn, Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)])
        obtain ⟨c, hc⟩ := IsAlgClosed.exists_root r hdeg_pos
        have hdvd : Polynomial.X - Polynomial.C c ∣ r := Polynomial.dvd_iff_isRoot.mpr hc
        obtain ⟨r', hr'⟩ := hdvd
        have hr'0 : r' ≠ 0 := fun h => hr0 (by rw [hr', h, mul_zero])
        have hmul : Polynomial.C (Polynomial.X - Polynomial.C c) * Polynomial.C r' ∈ J := by
          rw [← map_mul, ← hr']; exact hr
        rcases hJ_prime.mem_or_mem hmul with h1 | h2
        · exact hJ_lin c h1
        · have hdeg_lt : r'.natDegree < d := by
            have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hr'0
            rw [← hr', Polynomial.natDegree_X_sub_C] at this
            omega
          exact ih r'.natDegree hdeg_lt r' h2 hr'0 rfl
  -- Step 2: Pick a nonzero element of `J` and extract a prime (irreducible) factor `P ∈ J`.
  have hex_mem : ∃ f ∈ J, f ≠ 0 := by
    by_contra h
    push Not at h
    apply hJ_ne_bot
    rw [eq_bot_iff]
    exact fun f hf => Ideal.mem_bot.mpr (h f hf)
  obtain ⟨f, hfJ, hf0⟩ := hex_mem
  have hf_nu : ¬ IsUnit f := fun hu => hJ_prime.ne_top (Ideal.eq_top_of_isUnit_mem J hfJ hu)
  -- In the UFD `Polynomial (Polynomial ℂ)`, every nonunit nonzero element is a product of primes (up to unit).
  have hex_prime_in_J : ∃ P : Polynomial (Polynomial ℂ), Prime P ∧ P ∈ J := by
    obtain ⟨factors, hfactors_irr, hfactors_prod⟩ :=
      UniqueFactorizationMonoid.exists_prime_factors f hf0
    -- `factors.prod` is associated to `f`, so `factors.prod ∈ J`.
    obtain ⟨u, hu⟩ := hfactors_prod
    have hprodJ : factors.prod ∈ J := by
      have : factors.prod = f * (u⁻¹ : (Polynomial (Polynomial ℂ))ˣ) := by
        rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [this]
      exact J.mul_mem_right _ hfJ
    -- A prime ideal containing a multiset product must contain one of its elements!
    have hmem_of_prod : ∀ s : Multiset (Polynomial (Polynomial ℂ)),
        s.prod ∈ J → ∃ p ∈ s, p ∈ J := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro h1; exact absurd (Ideal.eq_top_of_isUnit_mem J h1 isUnit_one) hJ_prime.ne_top
      | cons a t ih =>
        rw [Multiset.prod_cons]
        intro h
        rcases hJ_prime.mem_or_mem h with ha | ht
        · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
        · obtain ⟨p, hp, hpJ⟩ := ih ht
          exact ⟨p, Multiset.mem_cons_of_mem hp, hpJ⟩
    obtain ⟨P, hPs, hPJ⟩ := hmem_of_prod factors hprodJ
    exact ⟨P, hfactors_irr P hPs, hPJ⟩
  obtain ⟨P, hP_prime, hPJ⟩ := hex_prime_in_J
  have hP0 : P ≠ 0 := hP_prime.ne_zero
  have hP_deg : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : P.natDegree = 0 := by omega
    have hPeq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc0 : P.coeff 0 = 0 := hJ_const (P.coeff 0) (hPeq ▸ hPJ)
    exact hP0 (by rw [hPeq, hc0, map_zero])
  have hP_c0 : P.coeff 0 ≠ 0 := by
    intro hc0
    have hdvd : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr hc0
    obtain ⟨P', hP'⟩ := hdvd
    have hmul : Polynomial.X * P' ∈ J := hP' ▸ hPJ
    rcases hJ_prime.mem_or_mem hmul with hX | hP'J
    · exact hJ_X hX
    · -- Since `P` is prime (irreducible) and `X` is not a unit, `P'` must be a unit, contradicting `P' ∈ J`!
      have hX_nu : ¬ IsUnit (Polynomial.X : Polynomial (Polynomial ℂ)) := Polynomial.not_isUnit_X
      rcases hP_prime.irreducible.isUnit_or_isUnit hP' with hXu | hP'u
      · exact hX_nu hXu
      · exact hJ_prime.ne_top (Ideal.eq_top_of_isUnit_mem J hP'J hP'u)
  -- Step 3: For every `q ∈ J`, `P ∣ q` via `Polynomial (FractionRing (Polynomial ℂ))`!
  refine ⟨P, hP_deg, hP_c0, fun q hq => ?_⟩
  have hqJ : toPolyPoly q ∈ J := Ideal.mem_map_of_mem _ hq
  let ι : Polynomial (Polynomial ℂ) →+* Polynomial (FractionRing (Polynomial ℂ)) :=
    Polynomial.mapRingHom (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))
  have hι_inj : Function.Injective (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))) :=
    IsFractionRing.injective (Polynomial ℂ) (FractionRing (Polynomial ℂ))
  -- 10-line denominator clearing for any polynomial over `FractionRing (Polynomial ℂ)`.
  have clear_denom : ∀ Q : Polynomial (FractionRing (Polynomial ℂ)),
      ∃ (d : Polynomial ℂ) (Q₀ : Polynomial (Polynomial ℂ)),
        d ≠ 0 ∧ Q₀.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))) =
          Polynomial.C (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) d) * Q := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨d₁, Q₁, hd₁, hQ₁⟩ := ih₁
      obtain ⟨d₂, Q₂, hd₂, hQ₂⟩ := ih₂
      refine ⟨d₁ * d₂, Polynomial.C d₂ * Q₁ + Polynomial.C d₁ * Q₂, mul_ne_zero hd₁ hd₂, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hQ₁, hQ₂, map_mul]
      ring
    | monomial n a =>
      obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℂ)) a
      refine ⟨den.1, Polynomial.monomial n num, nonZeroDivisors.ne_zero den.2, ?_⟩
      simp only [Polynomial.map_monomial, Polynomial.C_mul_monomial]
      congr 1
      simpa [mul_comm] using hden.symm
  -- `P` is primitive (since `P` is irreducible of degree `≥ 1`), so `ι P` is irreducible in `K[y]`!
  have hP_prim : P.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    obtain ⟨Q, hQ⟩ := hr
    rcases hP_prime.irreducible.isUnit_or_isUnit hQ with hru | hQu
    · exact (Polynomial.isUnit_C (x := r)).mp hru
    · have hQ0 : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hQu
      have hPdeg0 : P.natDegree = 0 := by
        rw [hQ]
        have := Polynomial.natDegree_mul_le (p := Polynomial.C r) (q := Q)
        simp [hQ0] at this
        omega
      omega
  have hιP_irr : Irreducible (ι P) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hP_prim).mp hP_prime.irreducible
  by_cases hdvdK : ι P ∣ ι (toPolyPoly q)
  · obtain ⟨QK, hQK⟩ := hdvdK
    obtain ⟨d, Q₀, hd0, hQ₀⟩ := clear_denom QK
    have hmulK : ι (Polynomial.C d * toPolyPoly q) = ι (P * Q₀) := by
      simp only [map_mul, ι, Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [show (toPolyPoly q).map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))) =
            P.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))) * QK from hQK,
          hQ₀]
      ring
    have hmul : Polynomial.C d * toPolyPoly q = P * Q₀ :=
      Polynomial.map_injective (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))) hι_inj hmulK
    have hPdvd_mul : P ∣ Polynomial.C d * toPolyPoly q := ⟨Q₀, hmul⟩
    rcases hP_prime.dvd_or_dvd hPdvd_mul with hPdvd_d | hPdvd_q
    · exfalso
      have hCd0 : Polynomial.C d ≠ (0 : Polynomial (Polynomial ℂ)) := by simp [hd0]
      have hle := Polynomial.natDegree_le_of_dvd hPdvd_d hCd0
      simp at hle
      omega
    · exact hPdvd_q
  · exfalso
    -- In the Euclidean domain `(FractionRing ℂ[X])[X]`, `gcd (ι P) (ι q)` is a unit since `ι P` is irreducible and `¬ ι P ∣ ι q`.
    let g := EuclideanDomain.gcd (ι P) (ι (toPolyPoly q))
    have hg_unit : IsUnit g := by
      obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_left (ι P) (ι (toPolyPoly q))
      rcases hιP_irr.isUnit_or_isUnit hr with hgu | hru
      · exact hgu
      · exfalso
        have hdvd1 : ι P ∣ g := by
          obtain ⟨u, hu⟩ := hru
          exact ⟨(u⁻¹ : (Polynomial (FractionRing (Polynomial ℂ)))ˣ), by
            rw [hr, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
        exact hdvdK (dvd_trans hdvd1 (EuclideanDomain.gcd_dvd_right (ι P) (ι (toPolyPoly q))))
    obtain ⟨u, hu⟩ := hg_unit
    let AK := (u⁻¹ : (Polynomial (FractionRing (Polynomial ℂ)))ˣ) * EuclideanDomain.gcdA (ι P) (ι (toPolyPoly q))
    let BK := (u⁻¹ : (Polynomial (FractionRing (Polynomial ℂ)))ˣ) * EuclideanDomain.gcdB (ι P) (ι (toPolyPoly q))
    have hAB : AK * ι P + BK * ι (toPolyPoly q) = 1 := by
      have hgcd := EuclideanDomain.gcd_eq_gcd_ab (ι P) (ι (toPolyPoly q))
      calc AK * ι P + BK * ι (toPolyPoly q)
          = (u⁻¹ : (Polynomial (FractionRing (Polynomial ℂ)))ˣ) *
              (ι P * EuclideanDomain.gcdA (ι P) (ι (toPolyPoly q)) +
               ι (toPolyPoly q) * EuclideanDomain.gcdB (ι P) (ι (toPolyPoly q))) := by
            dsimp only [AK, BK]; ring
        _ = (u⁻¹ : (Polynomial (FractionRing (Polynomial ℂ)))ˣ) * g := by rw [← hgcd]
        _ = 1 := by rw [← hu, Units.inv_mul]
    obtain ⟨d₁, A₀, hd₁0, hA₀⟩ := clear_denom AK
    obtain ⟨d₂, B₀, hd₂0, hB₀⟩ := clear_denom BK
    have hbezK : ι (Polynomial.C d₂ * A₀ * P + Polynomial.C d₁ * B₀ * toPolyPoly q) =
        ι (Polynomial.C (d₁ * d₂)) := by
      simp only [map_add, map_mul, ι, Polynomial.coe_mapRingHom, Polynomial.map_C, hA₀, hB₀]
      have h1 : Polynomial.C (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) d₂) *
          (Polynomial.C (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) d₁) * AK) *
            P.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))) +
          Polynomial.C (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) d₁) *
          (Polynomial.C (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) d₂) * BK) *
            (toPolyPoly q).map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))) =
          Polynomial.C (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) (d₁ * d₂)) *
            (AK * ι P + BK * ι (toPolyPoly q)) := by
        simp only [map_mul, ι, Polynomial.coe_mapRingHom]; ring
      rw [h1, hAB, mul_one, map_mul, Polynomial.C_mul]
    have hbez : Polynomial.C d₂ * A₀ * P + Polynomial.C d₁ * B₀ * toPolyPoly q =
        Polynomial.C (d₁ * d₂) :=
      Polynomial.map_injective (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))) hι_inj hbezK
    have hCdJ : Polynomial.C (d₁ * d₂) ∈ J := by
      rw [← hbez]
      exact J.add_mem (J.mul_mem_left _ hPJ) (J.mul_mem_left _ hqJ)
    exact mul_ne_zero hd₁0 hd₂0 (hJ_const (d₁ * d₂) hCdJ)

/-! ## Part 2: Linear Independence of Distinct Exponentials over `ℂ[z]` -/

/-- Derivative of `p(z) * exp(c * z)` is `(p'(z) + c * p(z)) * exp(c * z)`. -/
lemma hasDerivAt_poly_mul_exp (p : Polynomial ℂ) (c z : ℂ) :
    HasDerivAt (fun w : ℂ => p.eval w * Complex.exp (c * w))
      ((p.derivative + Polynomial.C c * p).eval z * Complex.exp (c * z)) z := by
  have h1 : HasDerivAt (fun w : ℂ => p.eval w) (p.derivative.eval z) z := p.hasDerivAt z
  have h2 : HasDerivAt (fun w : ℂ => Complex.exp (c * w)) (Complex.exp (c * z) * (c * 1)) z :=
    ((hasDerivAt_id z).const_mul c).cexp
  refine (h1.fun_mul h2).congr_deriv ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- The differential operator `D_c(p) = p' + c * p` preserves nonzeroness when `c ≠ 0`. -/
lemma deriv_add_C_mul_ne_zero {p : Polynomial ℂ} {c : ℂ} (hp : p ≠ 0) (hc : c ≠ 0) :
    p.derivative + Polynomial.C c * p ≠ 0 := by
  intro heq
  have hlead : (p.derivative + Polynomial.C c * p).coeff p.natDegree = 0 := by
    rw [heq, Polynomial.coeff_zero]
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul] at hlead
  have hderiv : p.derivative.coeff p.natDegree = 0 := by
    by_cases h0 : p.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C, Polynomial.coeff_zero]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have := Polynomial.natDegree_derivative_le p
      omega
  rw [hderiv, zero_add] at hlead
  exact mul_ne_zero hc (Polynomial.leadingCoeff_ne_zero.mpr hp) hlead

/-- Linear independence of distinct exponentials `exp(λ * z)` over `ℂ[z]`. -/
theorem exp_poly_linear_indep :
    ∀ (s : Finset ℂ) (q : ℂ → Polynomial ℂ),
      (∀ z : ℂ, ∑ l ∈ s, (q l).eval z * Complex.exp (l * z) = 0) →
      ∀ l ∈ s, q l = 0 := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _ l hl; exact absurd hl (Finset.notMem_empty l)
  | @insert μ t hμ ih =>
    intro q hzero
    -- Multiply by `exp(-μ * z)` so the `μ` term becomes the pure polynomial `(q μ).eval z`!
    have hshift : ∀ z : ℂ,
        (q μ).eval z + ∑ l ∈ t, (q l).eval z * Complex.exp ((l - μ) * z) = 0 := by
      intro z
      have h1 := hzero z
      rw [Finset.sum_insert hμ] at h1
      have h2 := congrArg (· * Complex.exp (-μ * z)) h1
      simp only [zero_mul, add_mul, Finset.sum_mul] at h2
      rw [mul_assoc, ← Complex.exp_add] at h2
      have hcancel : μ * z + -μ * z = 0 := by ring
      rw [hcancel, Complex.exp_zero, mul_one] at h2
      rw [← h2]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; ring
    -- Apply differentiation `m` times: for any `m`, `p_m(z) + ∑_{l ∈ t} (D^m q_l)(z) exp((l-μ)z) = 0`!
    have hiter : ∀ m : ℕ, ∃ (p : Polynomial ℂ) (q' : ℂ → Polynomial ℂ),
        (∀ z : ℂ, p.eval z + ∑ l ∈ t, (q' l).eval z * Complex.exp ((l - μ) * z) = 0) ∧
        (p.natDegree ≤ (q μ).natDegree - m ∧ (m > (q μ).natDegree → p = 0)) ∧
        (∀ l ∈ t, q' l = 0 → q l = 0) := by
      intro m
      induction m with
      | zero =>
        exact ⟨q μ, q, hshift, ⟨by simp, by omega⟩, fun _ _ h => h⟩
      | succ m ihm =>
        obtain ⟨p, q', hsum, ⟨hdeg, hvan⟩, hnz⟩ := ihm
        refine ⟨p.derivative, fun l => (q' l).derivative + Polynomial.C (l - μ) * q' l, ?_, ?_, ?_⟩
        · intro z
          have hd_p : HasDerivAt (fun w : ℂ => p.eval w) (p.derivative.eval z) z := p.hasDerivAt z
          have hd_s : HasDerivAt (fun w : ℂ => ∑ l ∈ t, (q' l).eval w * Complex.exp ((l - μ) * w))
              (∑ l ∈ t, ((q' l).derivative + Polynomial.C (l - μ) * q' l).eval z * Complex.exp ((l - μ) * z)) z :=
            HasDerivAt.fun_sum fun l _ => hasDerivAt_poly_mul_exp (q' l) (l - μ) z
          have hd_tot := hd_p.fun_add hd_s
          have hconst : (fun w : ℂ => p.eval w + ∑ l ∈ t, (q' l).eval w * Complex.exp ((l - μ) * w)) = fun _ => 0 :=
            funext hsum
          rw [hconst] at hd_tot
          exact hd_tot.unique (hasDerivAt_const z (0 : ℂ))
        · refine ⟨?_, fun hm => ?_⟩
          · have := Polynomial.natDegree_derivative_le p; omega
          · by_cases hm' : m > (q μ).natDegree
            · rw [hvan hm', Polynomial.derivative_zero]
            · have hp0 : p.natDegree = 0 := by omega
              rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.derivative_C]
        · intro l hl h0
          apply hnz l hl
          by_contra hne
          exact deriv_add_C_mul_ne_zero hne (sub_ne_zero.mpr fun (h : l = μ) => hμ (h ▸ hl)) h0
    obtain ⟨p, q', hsum, ⟨_, hvan⟩, hnz⟩ := hiter ((q μ).natDegree + 1)
    have hp0 : p = 0 := hvan (by omega)
    have hsum_t : ∀ z : ℂ, ∑ l ∈ t, (q' l).eval z * Complex.exp ((l - μ) * z) = 0 := by
      intro z; have := hsum z; rw [hp0, Polynomial.eval_zero, zero_add] at this; exact this
    -- Multiply back by `exp(μ * z)` to apply IH on `t`!
    have hsum_t' : ∀ z : ℂ, ∑ l ∈ t, (q' l).eval z * Complex.exp (l * z) = 0 := by
      intro z
      have h1 := congrArg (· * Complex.exp (μ * z)) (hsum_t z)
      simp only [zero_mul, Finset.sum_mul] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; ring
    have ht_zero : ∀ l ∈ t, q l = 0 := fun l hl => hnz l hl (ih q' hsum_t' l hl)
    intro l hl
    rcases Finset.mem_insert.mp hl with hlμ | hlt
    · rw [hlμ]
      have hqμ : ∀ z : ℂ, (q μ).eval z = 0 := by
        intro z
        have h1 := hshift z
        have h2 : ∑ x ∈ t, (q x).eval z * Complex.exp ((x - μ) * z) = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [ht_zero x hx, Polynomial.eval_zero, zero_mul]
        rw [h2, add_zero] at h1
        exact h1
      exact Polynomial.funext fun z => by simp [hqμ z]
    · exact ht_zero l hlt

/-- A polynomial `P(z, e^z)` with `deg_y P ≥ 1` and `P.coeff 0 ≠ 0` cannot equal `exp(a * z + b)`
    for all `z : ℂ`. -/
theorem exp_poly_ne_exp (P : Polynomial (Polynomial ℂ))
    (hdeg : 1 ≤ P.natDegree) (hc0 : P.coeff 0 ≠ 0) (a b : ℂ) :
    ¬ ∀ z : ℂ, ((P.map (Polynomial.evalRingHom z)).eval (Complex.exp z)) =
        Complex.exp (a * z + b) := by
  intro hall
  let d := P.natDegree
  let s : Finset ℂ := insert a ((Finset.range (d + 1)).image (Nat.cast : ℕ → ℂ))
  let q : ℂ → Polynomial ℂ := fun l =>
    (∑ j ∈ Finset.range (d + 1), if (j : ℂ) = l then P.coeff j else 0) -
    (if a = l then Polynomial.C (Complex.exp b) else 0)
  have hzero : ∀ z : ℂ, ∑ l ∈ s, (q l).eval z * Complex.exp (l * z) = 0 := by
    intro z
    have heval : (P.map (Polynomial.evalRingHom z)).eval (Complex.exp z) =
        ∑ j ∈ Finset.range (d + 1), (P.coeff j).eval z * Complex.exp ((j : ℂ) * z) := by
      rw [Polynomial.eval_eq_sum_range' (n := d + 1) (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self d))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, ← Complex.exp_nat_mul]
    have hsum1 : ∑ l ∈ s, (∑ j ∈ Finset.range (d + 1), if (j : ℂ) = l then P.coeff j else 0).eval z *
        Complex.exp (l * z) =
        ∑ j ∈ Finset.range (d + 1), (P.coeff j).eval z * Complex.exp ((j : ℂ) * z) := by
      simp_rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjmem : (j : ℂ) ∈ s := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)
      rw [Finset.sum_eq_single (j : ℂ)]
      · simp
      · intro l _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hjmem hnot
    have hsum2 : ∑ l ∈ s, (if a = l then Polynomial.C (Complex.exp b) else 0).eval z *
        Complex.exp (l * z) = Complex.exp (a * z + b) := by
      rw [Finset.sum_eq_single a]
      · simp [Complex.exp_add, mul_comm]
      · intro l _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_insert_self a _) hnot
    have hsub : ∑ l ∈ s, (q l).eval z * Complex.exp (l * z) =
        (∑ l ∈ s, (∑ j ∈ Finset.range (d + 1), if (j : ℂ) = l then P.coeff j else 0).eval z *
          Complex.exp (l * z)) -
        (∑ l ∈ s, (if a = l then Polynomial.C (Complex.exp b) else 0).eval z * Complex.exp (l * z)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [q, Polynomial.eval_sub, sub_mul]
    rw [hsub, hsum1, hsum2, ← heval, hall z, sub_self]
  have hall0 := exp_poly_linear_indep s q hzero
  by_cases ha0 : a = 0
  · -- Then `(d : ℂ) ≠ a` (since `d ≥ 1`), so `q (d : ℂ) = P.leadingCoeff = 0`, contradiction!
    have hda : a ≠ (d : ℂ) := by
      rw [ha0]; intro h; have : d = 0 := Nat.cast_eq_zero.mp h.symm; omega
    have hdmem : (d : ℂ) ∈ s :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self d)))
    have hqd := hall0 (d : ℂ) hdmem
    have hqd_eq : q (d : ℂ) = P.coeff d := by
      simp only [q, hda, ↓reduceIte, sub_zero]
      rw [Finset.sum_eq_single d]
      · simp
      · intro j _ hne; simp [Nat.cast_inj, hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
    rw [hqd_eq] at hqd
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hdeg) hqd
  · -- Then `0 ≠ a`, so `q 0 = P.coeff 0 = 0`, contradiction!
    have h0mem : (0 : ℂ) ∈ s :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ d), by simp⟩)
    have hq0 := hall0 0 h0mem
    have hq0_eq : q 0 = P.coeff 0 := by
      simp only [q, ha0, ↓reduceIte, sub_zero]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hne; simp [Nat.cast_eq_zero, hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) hnot
    rw [hq0_eq] at hq0
    exact hc0 hq0

/-- Every `f(z) = P(z, e^z)` is entire (`Differentiable ℂ`) and satisfies an exponential growth bound
    `‖f z‖ ≤ exp(A + B * ‖z‖)`. -/
theorem exp_poly_diff_and_growth (P : Polynomial (Polynomial ℂ)) :
    Differentiable ℂ (fun z : ℂ => (P.map (Polynomial.evalRingHom z)).eval (Complex.exp z)) ∧
    ∃ A B : ℝ, ∀ z : ℂ, ‖(P.map (Polynomial.evalRingHom z)).eval (Complex.exp z)‖ ≤
      Real.exp (A + B * ‖z‖) := by
  let d := P.natDegree
  have heval : ∀ z : ℂ, (P.map (Polynomial.evalRingHom z)).eval (Complex.exp z) =
      ∑ j ∈ Finset.range (d + 1), (P.coeff j).eval z * Complex.exp ((j : ℂ) * z) := by
    intro z
    rw [Polynomial.eval_eq_sum_range' (n := d + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self d))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, ← Complex.exp_nat_mul]
  constructor
  · have hfn : (fun z : ℂ => (P.map (Polynomial.evalRingHom z)).eval (Complex.exp z)) =
        fun z => ∑ j ∈ Finset.range (d + 1), (P.coeff j).eval z * Complex.exp ((j : ℂ) * z) :=
      funext heval
    rw [hfn]
    intro z
    exact (HasDerivAt.fun_sum fun j _ => hasDerivAt_poly_mul_exp (P.coeff j) (j : ℂ) z).differentiableAt
  · -- For each `j ≤ d`, `‖(P.coeff j).eval z‖ ≤ C_j * (1 + ‖z‖)^m_j ≤ C_j * exp(m_j * ‖z‖)`
    -- and `‖exp(j * z)‖ = exp(Re(j * z)) ≤ exp(j * ‖z‖)`!
    let M : ℕ := (Finset.range (d + 1)).sup (fun j => (P.coeff j).natDegree)
    let C : ℝ := 1 + ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range ((P.coeff j).natDegree + 1),
      ‖(P.coeff j).coeff k‖
    have hC_pos : 0 < C := by
      have h0 : 0 ≤ ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range ((P.coeff j).natDegree + 1),
          ‖(P.coeff j).coeff k‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    refine ⟨Real.log C, (M : ℝ) + (d : ℝ), fun z => ?_⟩
    rw [heval z, Real.exp_add, Real.exp_log hC_pos]
    have hterm : ∀ j ∈ Finset.range (d + 1),
        ‖(P.coeff j).eval z * Complex.exp ((j : ℂ) * z)‖ ≤
          (∑ k ∈ Finset.range ((P.coeff j).natDegree + 1), ‖(P.coeff j).coeff k‖) *
            Real.exp (((M : ℝ) + (d : ℝ)) * ‖z‖) := by
      intro j hj
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hdeg_le : (P.coeff j).natDegree ≤ M := Finset.le_sup (f := fun j => (P.coeff j).natDegree) hj
      rw [norm_mul, Complex.norm_exp]
      have hexp1 : Real.exp ((j : ℂ) * z).re ≤ Real.exp ((d : ℝ) * ‖z‖) := by
        apply Real.exp_le_exp.mpr
        have h1 : ((j : ℂ) * z).re = (j : ℝ) * z.re := by simp
        rw [h1]
        have h2 : z.re ≤ ‖z‖ := Complex.re_le_norm z
        have h3 : (j : ℝ) * z.re ≤ (j : ℝ) * ‖z‖ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg j)
        have h4 : (j : ℝ) * ‖z‖ ≤ (d : ℝ) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj_le) (norm_nonneg z)
        linarith
      have hpoly : ‖(P.coeff j).eval z‖ ≤
          (∑ k ∈ Finset.range ((P.coeff j).natDegree + 1), ‖(P.coeff j).coeff k‖) *
            Real.exp ((M : ℝ) * ‖z‖) := by
        rw [Polynomial.eval_eq_sum_range]
        calc ‖∑ k ∈ Finset.range ((P.coeff j).natDegree + 1), (P.coeff j).coeff k * z ^ k‖
            ≤ ∑ k ∈ Finset.range ((P.coeff j).natDegree + 1), ‖(P.coeff j).coeff k * z ^ k‖ :=
              norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range ((P.coeff j).natDegree + 1),
                ‖(P.coeff j).coeff k‖ * Real.exp ((M : ℝ) * ‖z‖) := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [norm_mul, norm_pow]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              have hk_le : k ≤ M := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hdeg_le
              calc ‖z‖ ^ k ≤ (1 + ‖z‖) ^ k := pow_le_pow_left₀ (norm_nonneg z) (by linarith) k
                _ ≤ (1 + ‖z‖) ^ M := pow_le_pow_right₀ (by linarith [norm_nonneg z]) hk_le
                _ ≤ (Real.exp ‖z‖) ^ M := pow_le_pow_left₀ (by linarith [norm_nonneg z])
                    (by linarith [Real.add_one_le_exp ‖z‖]) M
                _ = Real.exp ((M : ℝ) * ‖z‖) := by rw [← Real.exp_nat_mul]
          _ = (∑ k ∈ Finset.range ((P.coeff j).natDegree + 1), ‖(P.coeff j).coeff k‖) *
                Real.exp ((M : ℝ) * ‖z‖) := (Finset.sum_mul _ _ _).symm
      calc ‖(P.coeff j).eval z‖ * Real.exp ((j : ℂ) * z).re
          ≤ ((∑ k ∈ Finset.range ((P.coeff j).natDegree + 1), ‖(P.coeff j).coeff k‖) *
              Real.exp ((M : ℝ) * ‖z‖)) * Real.exp ((d : ℝ) * ‖z‖) :=
            mul_le_mul hpoly hexp1 (Real.exp_nonneg _) (mul_nonneg
              (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Real.exp_nonneg _))
        _ = (∑ k ∈ Finset.range ((P.coeff j).natDegree + 1), ‖(P.coeff j).coeff k‖) *
              Real.exp (((M : ℝ) + (d : ℝ)) * ‖z‖) := by
            rw [mul_assoc, ← Real.exp_add, ← add_mul]
    calc ‖∑ j ∈ Finset.range (d + 1), (P.coeff j).eval z * Complex.exp ((j : ℂ) * z)‖
        ≤ ∑ j ∈ Finset.range (d + 1), ‖(P.coeff j).eval z * Complex.exp ((j : ℂ) * z)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (d + 1),
            (∑ k ∈ Finset.range ((P.coeff j).natDegree + 1), ‖(P.coeff j).coeff k‖) *
              Real.exp (((M : ℝ) + (d : ℝ)) * ‖z‖) := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range ((P.coeff j).natDegree + 1),
            ‖(P.coeff j).coeff k‖) * Real.exp (((M : ℝ) + (d : ℝ)) * ‖z‖) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ C * Real.exp (((M : ℝ) + (d : ℝ)) * ‖z‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          dsimp only [C]; linarith

end ExpClosedAlg


theorem OMA.solution : OMA.R_wpc_exponential_closedness_R1.H1 := by
  intro I hne hprime hprod hx _hy _hadd _hmul _hrot
  have hy0 : MvPolynomial.X (Sum.inr (0 : Fin 1)) ∉ I := by
    simpa [Fin.prod_univ_one] using hprod
  obtain ⟨P, hP_deg, hP_c0, hP_dvd⟩ :=
    ExpClosedAlg.ideal_principal_of_prime I hne hprime hy0 (fun c => hx 0 c)
  let f : ℂ → ℂ := fun z => (P.map (Polynomial.evalRingHom z)).eval (Complex.exp z)
  obtain ⟨hf_diff, hf_growth⟩ := ExpClosedAlg.exp_poly_diff_and_growth P
  have hex_zero : ∃ z₀ : ℂ, f z₀ = 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨a, b, hab⟩ :=
      ExpAnalytic.entire_ne_zero_exp_growth_eq_exp_linear f hf_diff hno hf_growth
    exact ExpClosedAlg.exp_poly_ne_exp P hP_deg hP_c0 a b hab
  obtain ⟨z₀, hz₀⟩ := hex_zero
  refine ⟨fun _ => z₀, fun q hq => ?_⟩
  rw [ExpClosedAlg.eval_eq_toPolyPoly_eval q z₀ (Complex.exp z₀)]
  obtain ⟨r, hr⟩ := hP_dvd q hq
  rw [hr, Polynomial.map_mul, Polynomial.eval_mul]
  change f z₀ * _ = 0
  rw [hz₀, zero_mul]
