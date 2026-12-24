import OMAReductions.R_wp_varieties_R1
import Mathlib

open Filter OMA.S_wp_varieties
open scoped Topology

private lemma analyticAt_mvpoly_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) :
    AnalyticAt ℂ (fun x : Fin n → ℂ => MvPolynomial.eval x P) z := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using analyticAt_const
  | add p q hp hq =>
    have : (fun x : Fin n → ℂ => MvPolynomial.eval x (p + q)) =
        (fun x => MvPolynomial.eval x p) + (fun x => MvPolynomial.eval x q) := by ext x; simp
    exact this ▸ hp.add hq
  | mul_X p i hp =>
    have : (fun x : Fin n → ℂ => MvPolynomial.eval x (p * MvPolynomial.X i)) =
        (fun x => MvPolynomial.eval x p) * (fun x => x i) := by ext x; simp
    exact this ▸ hp.mul ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt z)

private lemma polynomial_eq_zero_of_eventually_zero (p : Polynomial ℂ)
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), Polynomial.eval t p = 0) : p = 0 := by
  by_contra hp
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
  let f : ℕ → ℂ := fun k => ((ε / ((k : ℝ) + 2) : ℝ) : ℂ)
  have hf_inj : Function.Injective f := fun a b hab => by
    have hre : ε / ((a : ℝ) + 2) = ε / ((b : ℝ) + 2) := Complex.ofReal_injective hab
    have hmul : (a : ℝ) + 2 = (b : ℝ) + 2 :=
      mul_left_cancel₀ (ne_of_gt hε) ((div_eq_div_iff (by positivity) (by positivity)).mp hre).symm
    exact Nat.cast_injective (add_right_cancel hmul)
  have hsub : Set.range f ⊆ (p.roots.toFinset : Set ℂ) := by
    rintro _ ⟨k, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    apply hball
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_lt_self hε (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact (Set.infinite_range_of_injective hf_inj).not_finite
    ((p.roots.toFinset.finite_toSet).subset hsub)

private lemma mvpoly_eval_smul_eq_aeval {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (z : Fin m → ℂ)
    (t : ℂ) :
    Polynomial.eval t (MvPolynomial.aeval (fun i => Polynomial.C (z i) * Polynomial.X) P) =
      MvPolynomial.eval (t • z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p₁ i h₁ =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, h₁]; ring

private lemma mvpoly_eq_zero_of_eventually_zero {m : ℕ} (P : MvPolynomial (Fin m) ℂ)
    (h : ∀ᶠ z in 𝓝 (0 : Fin m → ℂ), MvPolynomial.eval z P = 0) : P = 0 := by
  apply MvPolynomial.funext; intro z; rw [map_zero]
  let q : Polynomial ℂ := MvPolynomial.aeval (fun i => Polynomial.C (z i) * Polynomial.X) P
  have hcont : Continuous (fun t : ℂ => t • z) := continuous_id.smul continuous_const
  have htend : Tendsto (fun t : ℂ => t • z) (𝓝 (0 : ℂ)) (𝓝 (0 : Fin m → ℂ)) := by
    simpa using (hcont.continuousAt (x := (0 : ℂ))).tendsto
  have hq0 : ∀ᶠ t in 𝓝 (0 : ℂ), Polynomial.eval t q = 0 := by
    filter_upwards [htend h] with t ht; rw [mvpoly_eval_smul_eq_aeval P z t]; exact ht
  have h1 : Polynomial.eval 1 q = MvPolynomial.eval ((1 : ℂ) • z) P :=
    mvpoly_eval_smul_eq_aeval P z 1
  rw [polynomial_eq_zero_of_eventually_zero q hq0, Polynomial.eval_zero, one_smul] at h1
  exact h1.symm

private lemma squarefree_map_equiv {α β : Type*} [Monoid α] [Monoid β]
    (e : α ≃* β) {a : α} (ha : Squarefree a) : Squarefree (e a) := fun y ⟨c, hc⟩ => by
  have hpre : e.symm y * e.symm y ∣ a :=
    ⟨e.symm c, by simpa [map_mul] using congrArg e.symm hc⟩
  simpa using (ha (e.symm y) hpre).map e.toMonoidHom

private lemma exists_linear_coord_change {m : ℕ} (v : Fin (m + 1) → ℂ) (hv : v ≠ 0) :
    ∃ (L : (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ))
      (Φ : MvPolynomial (Fin (m + 1)) ℂ ≃+* MvPolynomial (Fin (m + 1)) ℂ),
      L (Pi.single 0 1) = v ∧
      ∀ (P : MvPolynomial (Fin (m + 1)) ℂ) (x : Fin (m + 1) → ℂ),
        MvPolynomial.eval x (Φ P) = MvPolynomial.eval (L x) P := by
  have hi : ∃ i₀ : Fin (m + 1), v i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hi
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
  let w : Fin (m + 1) → ℂ := fun j => v (σ j)
  have hw0 : w 0 ≠ 0 := by simpa [w, σ] using hi₀
  have hσ2 : ∀ k, σ (σ k) = k := fun k => Equiv.swap_apply_self 0 i₀ k
  let Llin : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ) :=
    { toFun := fun x k => if σ k = 0 then w 0 * x 0 else x (σ k) + w (σ k) * x 0
      map_add' := fun x y => by ext k; by_cases hk : σ k = 0 <;> simp [hk] <;> ring
      map_smul' := fun c x => by ext k; by_cases hk : σ k = 0 <;> simp [hk] <;> ring }
  let L : (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ) := Llin.toContinuousLinearMap
  let φ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ :=
    MvPolynomial.aeval fun k =>
      if σ k = 0 then MvPolynomial.C (w 0) * MvPolynomial.X 0
      else MvPolynomial.X (σ k) + MvPolynomial.C (w (σ k)) * MvPolynomial.X 0
  let ψ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ :=
    MvPolynomial.aeval fun j =>
      if j = 0 then MvPolynomial.C (w 0)⁻¹ * MvPolynomial.X (σ 0)
      else MvPolynomial.X (σ j) - MvPolynomial.C (w j * (w 0)⁻¹) * MvPolynomial.X (σ 0)
  have hφψ : φ.comp ψ = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, ψ, MvPolynomial.aeval_X]
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte, map_mul, φ, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq, hσ2]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hw0, map_one, one_mul]
    · simp only [hj, ↓reduceIte, map_sub, map_mul, φ, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq, hσ2]
      have hinv : MvPolynomial.C (w 0)⁻¹ * MvPolynomial.C (w 0) =
          (1 : MvPolynomial (Fin (m + 1)) ℂ) := by rw [← map_mul, inv_mul_cancel₀ hw0, map_one]
      linear_combination -MvPolynomial.C (w j) * MvPolynomial.X 0 * hinv
  have hψφ : ψ.comp φ = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext; intro k
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, MvPolynomial.aeval_X]
    by_cases hk : σ k = 0
    · simp only [hk, ↓reduceIte, map_mul, ψ, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hw0, map_one, one_mul, show σ 0 = k by rw [← hk, hσ2]]
    · simp only [hk, ↓reduceIte, map_add, map_mul, ψ, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq, hσ2]
      rw [← mul_assoc, ← map_mul, sub_add_cancel]
  refine ⟨L, (AlgEquiv.ofAlgHom φ ψ hφψ hψφ).toRingEquiv, ?_, ?_⟩
  · ext k
    let e0 : Fin (m + 1) → ℂ := Pi.single 0 1
    change (if σ k = 0 then w 0 * e0 0 else e0 (σ k) + w (σ k) * e0 0) = v k
    by_cases hk : σ k = 0
    · simp only [hk, ↓reduceIte, e0, Pi.single_eq_same, mul_one, w, show σ 0 = k by rw [← hk, hσ2]]
    · simp only [hk, ↓reduceIte, e0, Pi.single_eq_of_ne hk, Pi.single_eq_same, zero_add, mul_one, w, hσ2]
  · intro P x
    induction P using MvPolynomial.induction_on with
    | C a =>
      change MvPolynomial.eval x (φ (MvPolynomial.C a)) = MvPolynomial.eval (L x) (MvPolynomial.C a)
      simp [φ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k hp =>
      simp only [map_mul, hp, MvPolynomial.eval_X]; congr 1
      change MvPolynomial.eval x (φ (MvPolynomial.X k)) = L x k
      by_cases hk : σ k = 0 <;> simp [φ, L, Llin, hk]

private lemma exists_clear_denom_poly {R : Type*} [CommRing R] [IsDomain R]
    (p : Polynomial (FractionRing R)) :
    ∃ (r : R) (q : Polynomial R), r ≠ 0 ∧
      q.map (algebraMap R (FractionRing R)) = Polynomial.C (algebraMap R (FractionRing R) r) * p := by
  classical
  obtain ⟨⟨r, hr⟩, hmul⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) (p.support.image p.coeff)
  have hex : ∀ i ∈ p.support, ∃ c : R, algebraMap R (FractionRing R) c =
      algebraMap R (FractionRing R) r * p.coeff i := fun i hi => by
    obtain ⟨c, hc⟩ := hmul (p.coeff i) (Finset.mem_image_of_mem _ hi)
    exact ⟨c, by simpa [Algebra.smul_def] using hc⟩
  choose c hc using hex
  refine ⟨r, ∑ i ∈ p.support.attach, Polynomial.monomial i.1 (c i.1 i.2), nonZeroDivisors.ne_zero hr, ?_⟩
  rw [Polynomial.map_sum, Finset.sum_congr rfl (fun i _ => by rw [Polynomial.map_monomial, hc i.1 i.2]),
    Finset.sum_attach (f := fun i => Polynomial.monomial i (algebraMap R (FractionRing R) r * p.coeff i))]
  ext n; rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n (fun b _ hbn => by simp [Polynomial.coeff_monomial, hbn])
      (fun h => absurd hn h)]; simp
  · rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
    exact Finset.sum_eq_zero fun b hb => by
      simp [Polynomial.coeff_monomial, show b ≠ n from fun h => hn (h ▸ hb)]

private lemma exists_bezout_derivative {m : ℕ} (Q : Polynomial (MvPolynomial (Fin m) ℂ))
    (hQ : Squarefree Q) :
    ∃ (A B : Polynomial (MvPolynomial (Fin m) ℂ)) (r : MvPolynomial (Fin m) ℂ),
      r ≠ 0 ∧ A * Q + B * Q.derivative = Polynomial.C r := by
  let R := MvPolynomial (Fin m) ℂ
  let K := FractionRing R
  have hι_inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let _ : NormalizationMonoid R :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)).toNormalizationMonoid
  let _ : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  have hQK_sq : Squarefree (Q.map (algebraMap R K)) := fun g hg => by
    by_cases hg0 : g = 0
    · rw [hg0, mul_zero, zero_dvd_iff] at hg
      exact absurd (Polynomial.map_injective _ hι_inj (by simpa using hg)) hQ.ne_zero
    · obtain ⟨d, g₀, hd_ne, hg₀⟩ := exists_clear_denom_poly g
      change g₀.map (algebraMap R K) = Polynomial.C (algebraMap R K d) * g at hg₀
      let g₁ : Polynomial R := g₀.primPart
      have hιd_ne : algebraMap R K d ≠ 0 := fun h => hd_ne (hι_inj (by simpa using h))
      have hg₀_ne : g₀ ≠ 0 := fun h => by
        rw [h, Polynomial.map_zero] at hg₀
        rcases mul_eq_zero.mp hg₀.symm with hC | hg'
        · exact hιd_ne (Polynomial.C_eq_zero.mp hC)
        · exact hg0 hg'
      have hιc_ne : algebraMap R K g₀.content ≠ 0 := fun h =>
        (Polynomial.content_eq_zero_iff.not.mpr hg₀_ne) (hι_inj (by simpa using h))
      have hrel : Polynomial.C (algebraMap R K g₀.content) * g₁.map (algebraMap R K) =
          Polynomial.C (algebraMap R K d) * g := by
        have h := congrArg (Polynomial.map (algebraMap R K)) (Polynomial.eq_C_content_mul_primPart g₀)
        simpa [hg₀, g₁] using h.symm
      have hg_eq : g = Polynomial.C ((algebraMap R K d)⁻¹ * algebraMap R K g₀.content) *
          g₁.map (algebraMap R K) := by
        rw [map_mul, mul_assoc, hrel, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hιd_ne, map_one, one_mul]
      have hg₁_dvd_g : g₁.map (algebraMap R K) ∣ g :=
        ⟨Polynomial.C ((algebraMap R K d)⁻¹ * algebraMap R K g₀.content), by rw [hg_eq, mul_comm]⟩
      have hg₁_unit : IsUnit g₁ := hQ g₁ <|
        (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map K
          ((Polynomial.isPrimitive_primPart g₀).mul (Polynomial.isPrimitive_primPart g₀))).mpr
          (by rw [Polynomial.map_mul]; exact (mul_dvd_mul hg₁_dvd_g hg₁_dvd_g).trans hg)
      have hconst_unit : IsUnit (Polynomial.C ((algebraMap R K d)⁻¹ * algebraMap R K g₀.content)) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero hιd_ne) hιc_ne))
      rw [hg_eq]; exact hconst_unit.mul (hg₁_unit.map (Polynomial.mapRingHom (algebraMap R K)))
  obtain ⟨a, b, hab⟩ := PerfectField.separable_iff_squarefree.mpr hQK_sq
  obtain ⟨r₁, A₀, hr₁, hA₀⟩ := exists_clear_denom_poly a
  obtain ⟨r₂, B₀, hr₂, hB₀⟩ := exists_clear_denom_poly b
  change A₀.map (algebraMap R K) = Polynomial.C (algebraMap R K r₁) * a at hA₀
  change B₀.map (algebraMap R K) = Polynomial.C (algebraMap R K r₂) * b at hB₀
  refine ⟨Polynomial.C r₂ * A₀, Polynomial.C r₁ * B₀, r₁ * r₂, mul_ne_zero hr₁ hr₂, ?_⟩
  apply Polynomial.map_injective (algebraMap R K) hι_inj
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  rw [hA₀, hB₀, ← Polynomial.derivative_map]
  calc _ = Polynomial.C (algebraMap R K (r₁ * r₂)) *
        (a * Q.map (algebraMap R K) + b * (Q.map (algebraMap R K)).derivative) := by
          rw [map_mul, map_mul]; ring
    _ = Polynomial.C (algebraMap R K (r₁ * r₂)) := by rw [hab, mul_one]

private lemma norm_fin_cons_le {m : ℕ} (t : ℂ) (w : Fin m → ℂ) :
    ‖(Fin.cons t w : Fin (m + 1) → ℂ)‖ ≤ max ‖t‖ ‖w‖ := by
  rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg t))]
  intro i
  refine Fin.cases (by simp [le_max_left ‖t‖ ‖w‖]) ?_ i
  intro j; simpa using (norm_le_pi_norm w j).trans (le_max_right ‖t‖ ‖w‖)

private lemma reducedAtOrigin_of_mvpoly_succ {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℂ)
    (hPne : P ≠ 0) (hPsq : Squarefree P) (hP0 : MvPolynomial.eval 0 P = 0) :
    ReducedAtOrigin (fun z : Space (m + 1) => MvPolynomial.eval z P) := by
  refine ⟨analyticAt_mvpoly_eval P 0, hP0, fun h => hPne (mvpoly_eq_zero_of_eventually_zero P h), ?_⟩
  intro h k hh hk hfk hh0
  have hv_ex : ∃ v : Space (m + 1), MvPolynomial.eval v P ≠ 0 := by
    by_contra hall; push Not at hall
    exact hPne (MvPolynomial.funext fun z => by simpa using hall z)
  obtain ⟨v, hvP⟩ := hv_ex
  obtain ⟨L, Φ, hLe0, hΦeval⟩ := exists_linear_coord_change v (fun h0 => hvP (h0 ▸ hP0))
  let P₁ : MvPolynomial (Fin (m + 1)) ℂ := Φ P
  let h₁ : Space (m + 1) → ℂ := fun z => h (L z)
  let k₁ : Space (m + 1) → ℂ := fun z => k (L z)
  have hL0 : L 0 = 0 := map_zero L
  have hh₁ : AnalyticAt ℂ h₁ 0 := (hL0.symm ▸ hh).comp (L.analyticAt 0)
  have hk₁ : AnalyticAt ℂ k₁ 0 := (hL0.symm ▸ hk).comp (L.analyticAt 0)
  have hh₁0 : h₁ 0 = 0 := by simp [h₁, hL0, hh0]
  have hP₁e0 : MvPolynomial.eval (Pi.single 0 1) P₁ ≠ 0 := by rw [hΦeval, hLe0]; exact hvP
  have hfk₁ : ∀ᶠ z in 𝓝 (0 : Space (m + 1)), MvPolynomial.eval z P₁ = h₁ z ^ 2 * k₁ z := by
    have htend : Tendsto L (𝓝 (0 : Space (m + 1))) (𝓝 (0 : Space (m + 1))) := by
      simpa [hL0] using (L.continuous.continuousAt (x := (0 : Space (m + 1)))).tendsto
    filter_upwards [htend hfk] with z hz; rw [hΦeval]; exact hz
  let Q : Polynomial (MvPolynomial (Fin m) ℂ) := MvPolynomial.finSuccEquiv ℂ m P₁
  have hQsq : Squarefree Q :=
    squarefree_map_equiv (MvPolynomial.finSuccEquiv ℂ m).toRingEquiv.toMulEquiv
      (squarefree_map_equiv Φ.toMulEquiv hPsq)
  obtain ⟨A, B, r, hr_ne, hbez⟩ := exists_bezout_derivative Q hQsq
  have hcons_eval : ∀ (t : ℂ) (w : Fin m → ℂ),
      MvPolynomial.eval (Fin.cons t w : Space (m + 1)) P₁ =
        Polynomial.eval t (Q.map (MvPolynomial.eval w)) := fun t w =>
    MvPolynomial.eval_eq_eval_mv_eval' w t P₁
  have hcons_cont : ∀ (w : Fin m → ℂ), Continuous (fun t : ℂ => (Fin.cons t w : Space (m + 1))) :=
    fun w => continuous_pi fun i => Fin.cases continuous_id (fun _ => continuous_const) i
  have hcons_diff : ∀ (w : Fin m → ℂ) (t : ℂ),
      HasDerivAt (fun s : ℂ => (Fin.cons s w : Space (m + 1))) (Pi.single 0 1) t := fun w t => by
    rw [hasDerivAt_pi]; intro i
    refine Fin.cases ?_ (fun j => by simpa [Pi.single_eq_of_ne (Fin.succ_ne_zero j)] using hasDerivAt_const t (w j)) i
    have hid : HasDerivAt (fun s : ℂ => s) 1 t := hasDerivAt_id t; simpa using hid
  let g₀ : ℂ → ℂ := fun t => h₁ (Fin.cons t (0 : Fin m → ℂ))
  have hg₀_an : AnalyticAt ℂ g₀ 0 := by
    let e0 : ℂ →L[ℂ] Space (m + 1) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (Pi.single 0 1)
    have hg₀_eq : g₀ = h₁ ∘ e0 := by
      ext t; change h₁ (Fin.cons t (0 : Fin m → ℂ)) = h₁ (e0 t); congr 1; funext i
      exact Fin.cases (by simp [e0]) (fun j => by simp [e0]) i
    rw [hg₀_eq]; have h0 : e0 0 = 0 := map_zero e0; exact (h0.symm ▸ hh₁).comp (e0.analyticAt 0)
  have hcons00 : (Fin.cons (0 : ℂ) (0 : Fin m → ℂ) : Space (m + 1)) = 0 := by
    ext i; exact Fin.cases rfl (fun _ => rfl) i
  have hg₀_not_zero : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), g₀ t = 0 := fun hg0 => by
    have htend : Tendsto (fun t : ℂ => (Fin.cons t (0 : Fin m → ℂ) : Space (m + 1)))
        (𝓝 (0 : ℂ)) (𝓝 (0 : Space (m + 1))) := by
      simpa [hcons00] using ((hcons_cont 0).continuousAt (x := (0 : ℂ))).tendsto
    have hq0 : ∀ᶠ t in 𝓝 (0 : ℂ), Polynomial.eval t (Q.map (MvPolynomial.eval 0)) = 0 := by
      filter_upwards [htend hfk₁, hg0] with t ht hgt; rw [← hcons_eval, ht]; simp [g₀, hgt]
    have hQ0 : Q.map (MvPolynomial.eval 0) = 0 := polynomial_eq_zero_of_eventually_zero _ hq0
    have hcons1 : (Fin.cons (1 : ℂ) (0 : Fin m → ℂ) : Space (m + 1)) = Pi.single 0 1 := by
      ext i; exact Fin.cases (by simp) (fun j => by simp) i
    exact hP₁e0 (by rw [← hcons1, hcons_eval, hQ0, Polynomial.eval_zero])
  have hg₀_ne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), g₀ t ≠ 0 :=
    hg₀_an.eventually_eq_zero_or_eventually_ne_zero.resolve_left hg₀_not_zero
  obtain ⟨R₁, hR₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    ((hh₁.eventually_analyticAt.and hk₁.eventually_analyticAt).and hfk₁)
  rw [eventually_nhdsWithin_iff] at hg₀_ne
  obtain ⟨R₂, hR₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hg₀_ne
  let R₀ : ℝ := min R₁ R₂; have hR₀ : 0 < R₀ := lt_min hR₁ hR₂
  let ρ : ℝ := R₀ / 2; have hρ : 0 < ρ := half_pos hR₀
  have hcons_in_ball : ∀ (t : ℂ) (w : Fin m → ℂ), ‖t‖ ≤ ρ → ‖w‖ ≤ ρ →
      dist (Fin.cons t w : Space (m + 1)) 0 < R₁ := fun t w ht hw => by
    rw [dist_zero_right]
    exact (norm_fin_cons_le t w).trans_lt
      ((max_le ht hw).trans_lt ((half_lt_self hR₀).trans_le (min_le_left R₁ R₂)))
  have hsph_ne : (Metric.sphere (0 : ℂ) ρ).Nonempty :=
    ⟨(ρ : ℂ), by simp [Real.norm_of_nonneg (le_of_lt hρ)]⟩
  have hg₀_cont : ContinuousOn (fun t : ℂ => ‖g₀ t‖) (Metric.sphere (0 : ℂ) ρ) := fun t ht => by
    have htn : ‖t‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using ht
    have han := (hball₁ (hcons_in_ball t 0 (le_of_eq htn) (by simp [le_of_lt hρ]))).1.1
    exact (ContinuousAt.comp (f := fun s : ℂ => (Fin.cons s (0 : Fin m → ℂ) : Space (m + 1)))
      (g := h₁) han.continuousAt (hcons_cont 0).continuousAt).norm.continuousWithinAt
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_isMinOn hsph_ne hg₀_cont
  let m₀ : ℝ := ‖g₀ t_min‖
  have hm₀ : 0 < m₀ := by
    have ht_norm : ‖t_min‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using ht_min_mem
    have ht_ne0 : t_min ≠ 0 := fun h0 => by rw [h0, norm_zero] at ht_norm; linarith
    have ht_R₂ : dist t_min 0 < R₂ := by
      rw [dist_zero_right, ht_norm]; exact (half_lt_self hR₀).trans_le (min_le_right R₁ R₂)
    exact norm_pos_iff.mpr (hball₂ ht_R₂ ht_ne0)
  let K_prod : Set (ℂ × (Fin m → ℂ)) :=
    Metric.closedBall (0 : ℂ) ρ ×ˢ Metric.closedBall (0 : Fin m → ℂ) (ρ / 2)
  have hpair_cont : ContinuousOn (fun p : ℂ × (Fin m → ℂ) => h₁ (Fin.cons p.1 p.2)) K_prod := by
    intro p hp
    have h1 : ‖p.1‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1
    have h2 : ‖p.2‖ ≤ ρ / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2
    have han := (hball₁ (hcons_in_ball p.1 p.2 h1 (h2.trans (by linarith)))).1.1
    have hc_cons : Continuous (fun q : ℂ × (Fin m → ℂ) => (Fin.cons q.1 q.2 : Space (m + 1))) :=
      continuous_pi fun i =>
        Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
    exact (ContinuousAt.comp (f := fun q : ℂ × (Fin m → ℂ) => (Fin.cons q.1 q.2 : Space (m + 1)))
      (g := h₁) han.continuousAt hc_cons.continuousAt).continuousWithinAt
  have huc := ((isCompact_closedBall (0 : ℂ) ρ).prod
    (isCompact_closedBall (0 : Fin m → ℂ) (ρ / 2))).uniformContinuousOn_of_continuous hpair_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁, huc_δ⟩ := huc (m₀ / 2) (half_pos hm₀)
  let δ : ℝ := min δ₁ (ρ / 2); have hδ : 0 < δ := lt_min hδ₁ (half_pos hρ)
  have hr_ev : ∀ᶠ w in 𝓝 (0 : Fin m → ℂ), MvPolynomial.eval w r = 0 := by
    rw [Metric.eventually_nhds_iff]; refine ⟨δ, hδ, fun w hw => ?_⟩
    have hw_norm : ‖w‖ < δ := by simpa [dist_zero_right] using hw
    have hw_ρ2 : ‖w‖ ≤ ρ / 2 := le_of_lt (hw_norm.trans_le (min_le_right _ _))
    have hdiff_close : ∀ t ∈ Metric.closedBall (0 : ℂ) ρ,
        ‖h₁ (Fin.cons t w) - g₀ t‖ < m₀ / 2 := fun t ht => by
      have hp1 : (t, w) ∈ K_prod := ⟨ht, by simpa [Metric.mem_closedBall, dist_zero_right] using hw_ρ2⟩
      have hp2 : (t, (0 : Fin m → ℂ)) ∈ K_prod :=
        ⟨ht, by simp [Metric.mem_closedBall, le_of_lt (half_pos hρ)]⟩
      have hdist_p : dist (t, w) (t, (0 : Fin m → ℂ)) < δ₁ := by
        rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg w)]
        exact hw_norm.trans_le (min_le_left _ _)
      simpa [dist_eq_norm, g₀] using huc_δ (t, w) hp1 (t, 0) hp2 hdist_p
    have hex_root : ∃ t₀ ∈ Metric.closedBall (0 : ℂ) ρ, h₁ (Fin.cons t₀ w) = 0 := by
      by_contra hno; push Not at hno
      let invh : ℂ → ℂ := fun t => (h₁ (Fin.cons t w))⁻¹
      have hdiff_cl : ∀ t ∈ Metric.closedBall (0 : ℂ) ρ, DifferentiableAt ℂ invh t := fun t ht => by
        have ht_norm : ‖t‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
        have hd_h₁ := (hball₁ (hcons_in_ball t w ht_norm (hw_ρ2.trans (by linarith)))).1.1.differentiableAt
        exact (hd_h₁.comp t (hcons_diff w t).differentiableAt).inv (hno t ht)
      have hdcc : DiffContOnCl ℂ invh (Metric.ball (0 : ℂ) ρ) :=
        ⟨fun t ht => (hdiff_cl t (Metric.ball_subset_closedBall ht)).differentiableWithinAt,
         fun t ht => (hdiff_cl t (Metric.closure_ball_subset_closedBall ht)).continuousAt.continuousWithinAt⟩
      have hfront : ∀ t ∈ frontier (Metric.ball (0 : ℂ) ρ), ‖invh t‖ ≤ (m₀ / 2)⁻¹ := fun t ht => by
        have ht_sph : t ∈ Metric.sphere (0 : ℂ) ρ := Metric.frontier_ball_subset_sphere ht
        have hclose := hdiff_close t (Metric.sphere_subset_closedBall ht_sph)
        have hge_m0 : m₀ ≤ ‖g₀ t‖ := ht_min ht_sph
        have htri : ‖g₀ t‖ ≤ ‖h₁ (Fin.cons t w)‖ + ‖h₁ (Fin.cons t w) - g₀ t‖ := by
          simpa [sub_sub_cancel] using norm_sub_le (h₁ (Fin.cons t w)) (h₁ (Fin.cons t w) - g₀ t)
        simp only [invh, norm_inv]
        exact inv_anti₀ (half_pos hm₀) (by linarith)
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
        Metric.isBounded_ball hdcc hfront (subset_closure (Metric.mem_ball_self hρ))
      have h0_cb : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ := Metric.mem_closedBall_self (le_of_lt hρ)
      have h0_lt : ‖h₁ (Fin.cons 0 w)‖ < m₀ / 2 := by
        simpa [g₀, hcons00, hh₁0] using hdiff_close 0 h0_cb
      have h0_gt : (m₀ / 2)⁻¹ < ‖invh 0‖ := by
        simp only [invh, norm_inv]; exact inv_strictAnti₀ (norm_pos_iff.mpr (hno 0 h0_cb)) h0_lt
      linarith
    obtain ⟨t₀, ht₀_cb, ht₀_zero⟩ := hex_root
    have ht₀_norm : ‖t₀‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using ht₀_cb
    have hdist₀ := hcons_in_ball t₀ w ht₀_norm (hw_ρ2.trans (by linarith))
    have heq_ev : ∀ᶠ s in 𝓝 t₀,
        Polynomial.eval s (Q.map (MvPolynomial.eval w)) =
          h₁ (Fin.cons s w) ^ 2 * k₁ (Fin.cons s w) := by
      filter_upwards [(hcons_cont w).continuousAt.eventually (Metric.isOpen_ball.mem_nhds hdist₀)]
        with s hs; rw [← hcons_eval]; exact (hball₁ hs).2
    have hQ_zero : Polynomial.eval t₀ (Q.map (MvPolynomial.eval w)) = 0 := by
      rw [← hcons_eval, (hball₁ hdist₀).2, ht₀_zero]; simp
    have hd_lhs : HasDerivAt (fun s => Polynomial.eval s (Q.map (MvPolynomial.eval w)))
        (Polynomial.eval t₀ (Q.derivative.map (MvPolynomial.eval w))) t₀ := by
      simpa [Polynomial.derivative_map] using (Q.map (MvPolynomial.eval w)).hasDerivAt t₀
    have hd_h : DifferentiableAt ℂ (fun s : ℂ => h₁ (Fin.cons s w)) t₀ :=
      DifferentiableAt.comp (g := h₁) (f := fun s : ℂ => (Fin.cons s w : Space (m + 1))) t₀
        (hball₁ hdist₀).1.1.differentiableAt (hcons_diff w t₀).differentiableAt
    have hd_k : DifferentiableAt ℂ (fun s : ℂ => k₁ (Fin.cons s w)) t₀ :=
      DifferentiableAt.comp (g := k₁) (f := fun s : ℂ => (Fin.cons s w : Space (m + 1))) t₀
        (hball₁ hdist₀).1.2.differentiableAt (hcons_diff w t₀).differentiableAt
    have hd_rhs : HasDerivAt (fun s : ℂ => h₁ (Fin.cons s w) ^ 2 * k₁ (Fin.cons s w)) 0 t₀ := by
      have hprod := (hd_h.hasDerivAt.mul hd_h.hasDerivAt).mul hd_k.hasDerivAt
      simp only [Pi.mul_apply, ht₀_zero, mul_zero, zero_mul, add_zero] at hprod
      exact hprod.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [sq])
    have hQd_zero : Polynomial.eval t₀ (Q.derivative.map (MvPolynomial.eval w)) = 0 :=
      hd_lhs.unique (hd_rhs.congr_of_eventuallyEq heq_ev)
    have hbez_eval := congrArg (fun p => Polynomial.eval t₀ (p.map (MvPolynomial.eval w))) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, hQ_zero, hQd_zero, mul_zero, add_zero] at hbez_eval
    exact hbez_eval.symm
  exact hr_ne (mvpoly_eq_zero_of_eventually_zero r hr_ev)

theorem OMA.solution : OMA.R_wp_varieties_R1.H1 := by
  intro n P hn hPne hPsq hP0
  cases n with
  | zero => omega
  | succ m => exact reducedAtOrigin_of_mvpoly_succ P hPne hPsq hP0
