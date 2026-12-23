import OMAStatements.S_mo_370031
import Mathlib

-- Problem: mo-370031
-- Upstream: https://mathoverflow.net/questions/370031
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux370031

open OMA.S_mo_370031 Set Metric Function Topology

noncomputable def Der : TF →L[ℝ] TF := TestFunction.lineDerivCLM ℝ (1 : ℝ)

lemma Der_apply (φ : TF) : ⇑(Der φ) = deriv ⇑φ := by
  funext x
  have hd : DifferentiableAt ℝ (⇑φ) x := (φ.contDiff.differentiable (by simp)).differentiableAt
  simp [Der, hd.lineDeriv_eq_fderiv]

lemma iter_eq (j : ℕ) (φ : TF) : iteratedDeriv j ⇑φ = ⇑((Der ^ j) φ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, pow_succ']
    exact (Der_apply _).symm

lemma iter_zero (m : ℕ) (f : ℝ → ℝ) (x : ℝ) (hx : x ∉ tsupport f) : iteratedDeriv m f x = 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at hx
  rw [hx.iteratedDeriv_eq m]
  simp

lemma supp_bound (φ : TF) (R : ℝ) (h : tsupport ⇑φ ⊆ closedBall 0 R) :
    support (fun n : ℕ => ((Der ^ n) φ) (n : ℝ)) ⊆ ↑(Finset.range (⌊R⌋₊ + 1)) := by
  intro n hn
  rw [mem_support, ← iter_eq] at hn
  have h1 : (n : ℝ) ∈ tsupport ⇑φ := by
    by_contra h2
    exact hn (iter_zero n _ _ h2)
  have h2 := h h1
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, Nat.abs_cast] at h2
  have := Nat.le_floor h2
  simp only [Finset.coe_range, mem_Iio]
  omega

lemma supp_fin (φ : TF) : (support (fun n : ℕ => ((Der ^ n) φ) (n : ℝ))).Finite := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  exact (Finset.finite_toSet _).subset (supp_bound φ R hR)

noncomputable def T : TF →ₗ[ℝ] ℝ where
  toFun φ := ∑ᶠ n : ℕ, ((Der ^ n) φ) (n : ℝ)
  map_add' φ ψ := by
    rw [← finsum_add_distrib (supp_fin φ) (supp_fin ψ)]
    simp
  map_smul' c φ := by
    have : ∀ n : ℕ, ((Der ^ n) (c • φ)) (n : ℝ) = c * ((Der ^ n) φ) (n : ℝ) := by
      intro n
      simp
    simp only [this]
    rw [RingHom.id_apply, smul_eq_mul]
    exact (mul_finsum _ _).symm

lemma T_cont : Continuous T := by
  rw [TestFunction.continuous_iff_continuous_comp]
  intro K hK
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
  have : (T ∘ TestFunction.ofSupportedIn hK : _ → ℝ) = fun f =>
      ∑ n ∈ Finset.range (⌊R⌋₊ + 1), ((Der ^ n) (TestFunction.ofSupportedIn hK f)) (n : ℝ) := by
    funext f
    exact finsum_eq_sum_of_support_subset _
      (supp_bound _ R (f.tsupport_subset.trans hR))
  rw [this]
  refine continuous_finsetSum _ fun n _ => ?_
  exact (continuous_eval_const (n : ℝ)).comp
    ((Der ^ n).continuous.comp (TestFunction.continuous_ofSupportedIn hK))

lemma scal (h ψ : TF) (a l c : ℝ) (hψ : ∀ x, ψ x = a * h (l * (x - c))) (j : ℕ) (x : ℝ) :
    iteratedDeriv j ⇑ψ x = a * (l ^ j * iteratedDeriv j ⇑h (l * (x - c))) := by
  have e : ⇑ψ = fun x => a * (fun z => (fun y => h (l * y)) (z - c)) x := funext hψ
  have hc : ContDiff ℝ j ⇑h := h.contDiff.of_le (by exact_mod_cast le_top)
  rw [e, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_sub_const (n := j) (f := fun y => h (l * y)) (s := c),
    iteratedDeriv_comp_const_mul hc]

lemma vanish (g : ℝ → ℝ) (R : ℝ) (hR : tsupport g ⊆ closedBall 0 R) (l : ℝ) (hl : 1 ≤ l)
    (c x : ℝ) (hx : R < |x - c|) : l * (x - c) ∉ tsupport g := by
  intro h
  have := hR h
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith)] at this
  nlinarith [abs_nonneg (x - c)]

lemma est (g p : TF) (F : ℝ → ℝ) (hF : Continuous F) (hp : ∀ x, |p x| < F x) (c : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ l ≥ L, 1 ≤ l → ∀ b : ℝ, |b| ≤ 1 / l → ∀ x,
      |b * g (l * (x - c)) - p x| < F x := by
  obtain ⟨R0, hR0⟩ := g.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := g.continuous.bounded_above_of_compact_support g.hasCompactSupport
  have hR : tsupport ⇑g ⊆ closedBall 0 (max R0 0) :=
    hR0.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hcont : Continuous fun x => F x - |p x| := hF.sub p.continuous.abs
  obtain ⟨x0, hx0, hmin⟩ := (isCompact_closedBall c (max R0 0)).exists_isMinOn
    ⟨c, mem_closedBall_self (le_max_right _ _)⟩ hcont.continuousOn
  have hδ : 0 < F x0 - |p x0| := sub_pos.mpr (hp x0)
  set δ := F x0 - |p x0| with hδdef
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M / δ + 1, by positivity, ?_⟩
  intro l hl hl1 b hb x
  have hlpos : 0 < l := by linarith
  by_cases hx : x ∈ closedBall c (max R0 0)
  · have h1 : δ ≤ F x - |p x| := hmin hx
    have h2 : |b * g (l * (x - c))| ≤ 1 / l * M := by
      rw [abs_mul]
      exact mul_le_mul hb (hM _) (abs_nonneg _) (by positivity)
    have h3 : 1 / l * M < δ := by
      rw [one_div, inv_mul_lt_iff₀ hlpos]
      have : M / δ < l := by linarith
      rw [div_lt_iff₀ hδ] at this
      linarith
    have h4 := abs_sub (b * g (l * (x - c))) (p x)
    linarith
  · have hx' : max R0 0 < |x - c| := by
      rw [mem_closedBall, Real.dist_eq] at hx
      exact not_le.mp hx
    have : g (l * (x - c)) = 0 := image_eq_zero_of_notMem_tsupport (vanish _ _ hR l hl1 c x hx')
    rw [this]
    simpa using hp x

/-- The scaling property. -/
def P (V : Set TF) : Prop :=
  (0 : TF) ∈ V → ∃ K : ℕ, ∀ K' ≥ K, ∀ (h : TF) (c : ℝ), ∃ L : ℝ, ∀ l ≥ L, 1 ≤ l →
    ∀ ψ : TF, (∀ x, ψ x = (l ^ (K' + 1))⁻¹ * h (l * (x - c))) → ψ ∈ V

lemma P_ball (φ : TF) (k : ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ j, Continuous (f j)) :
    P (whitneyBall φ k f) := by
  intro h0
  have h0' : ∀ j ≤ k, ∀ x, |((Der ^ j) φ) x| < f j x := by
    intro j hj x
    have := h0 j hj x
    rw [iter_eq j φ, iter_eq j 0] at this
    simpa using this
  refine ⟨k, fun K' hK' h c => ?_⟩
  have : ∀ j, ∃ L : ℝ, 0 ≤ L ∧ (j ≤ k → ∀ l ≥ L, 1 ≤ l → ∀ b : ℝ, |b| ≤ 1 / l → ∀ x,
      |b * ((Der ^ j) h) (l * (x - c)) - ((Der ^ j) φ) x| < f j x) := by
    intro j
    by_cases hj : j ≤ k
    · obtain ⟨L, hL0, hL⟩ := est ((Der ^ j) h) ((Der ^ j) φ) (f j) (hf j) (h0' j hj) c
      exact ⟨L, hL0, fun _ => hL⟩
    · exact ⟨0, le_rfl, fun h => absurd h hj⟩
  choose L hL0 hL using this
  refine ⟨∑ j ∈ Finset.range (k + 1), L j, fun l hl hl1 ψ hψ => ?_⟩
  intro j hj x
  have hlpos : 0 < l := by linarith
  have hLj : L j ≤ l := le_trans
    (Finset.single_le_sum (f := L) (fun i _ => hL0 i) (Finset.mem_range.mpr (by omega))) hl
  rw [scal h ψ _ l c hψ j x, iter_eq j h, iter_eq j φ, ← mul_assoc]
  refine hL j hj l hLj hl1 _ ?_ x
  have hpos : 0 < (l ^ (K' + 1))⁻¹ * l ^ j := by positivity
  rw [abs_of_pos hpos, inv_mul_le_iff₀ (by positivity)]
  have e : l ^ (K' + 1) * (1 / l) = l ^ K' := by rw [pow_succ]; field_simp
  rw [e]
  exact pow_le_pow_right₀ hl1 (by omega)

lemma P_open (V : Set TF) (hV : IsOpen[whitneyTopology] V) : P V := by
  induction hV with
  | basic s hs =>
    obtain ⟨φ, k, f, hf, -, rfl⟩ := hs
    exact P_ball φ k f hf
  | univ => exact fun _ => ⟨0, fun _ _ _ _ => ⟨0, fun _ _ _ _ _ => mem_univ _⟩⟩
  | inter s t _ _ ihs iht =>
    intro h0
    obtain ⟨K1, h1⟩ := ihs h0.1
    obtain ⟨K2, h2⟩ := iht h0.2
    refine ⟨max K1 K2, fun K' hK' h c => ?_⟩
    obtain ⟨L1, hL1⟩ := h1 K' (le_trans (le_max_left _ _) hK') h c
    obtain ⟨L2, hL2⟩ := h2 K' (le_trans (le_max_right _ _) hK') h c
    exact ⟨max L1 L2, fun l hl hl1 ψ hψ =>
      ⟨hL1 l (le_trans (le_max_left _ _) hl) hl1 ψ hψ,
       hL2 l (le_trans (le_max_right _ _) hl) hl1 ψ hψ⟩⟩
  | sUnion S _ ih =>
    intro h0
    obtain ⟨s, hs, h0s⟩ := h0
    obtain ⟨K, hK⟩ := ih s hs h0s
    refine ⟨K, fun K' hK' h c => ?_⟩
    obtain ⟨L, hL⟩ := hK K' hK' h c
    exact ⟨L, fun l hl hl1 ψ hψ => ⟨s, hs, hL l hl hl1 ψ hψ⟩⟩

lemma exists_bump (n : ℕ) :
    ∃ h : TF, tsupport ⇑h ⊆ closedBall 0 (1 / 2) ∧ iteratedDeriv n ⇑h 0 = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : ℝ => (n.factorial : ℝ)⁻¹ * x ^ n * b x :=
    (contDiff_const.mul (contDiff_id.pow n)).mul b.contDiff
  have hts : tsupport (fun x : ℝ => (n.factorial : ℝ)⁻¹ * x ^ n * b x) ⊆ closedBall 0 (1 / 2) :=
    (tsupport_mul_subset_right (f := fun x : ℝ => (n.factorial : ℝ)⁻¹ * x ^ n) (g := b)).trans
      b.tsupport_eq.le
  refine ⟨⟨fun x => (n.factorial : ℝ)⁻¹ * x ^ n * b x, hcd,
    b.hasCompactSupport.mul_left, fun _ _ => trivial⟩, hts, ?_⟩
  have he : (fun x : ℝ => (n.factorial : ℝ)⁻¹ * x ^ n * b x) =ᶠ[𝓝 0]
      fun x => (n.factorial : ℝ)⁻¹ * (fun y : ℝ => y ^ n) x := by
    filter_upwards [b.eventuallyEq_one] with x hx
    simp [hx]
  show iteratedDeriv n (fun x : ℝ => (n.factorial : ℝ)⁻¹ * x ^ n * b x) 0 = 1
  rw [he.iteratedDeriv_eq n, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  simp [this]

lemma exists_scaled (h : TF) (a l c : ℝ) (hl : 1 ≤ l) :
    ∃ ψ : TF, ∀ x, ψ x = a * h (l * (x - c)) := by
  obtain ⟨R, hR⟩ := h.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨⟨fun x => a * h (l * (x - c)),
    contDiff_const.mul (h.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))),
    HasCompactSupport.intro (isCompact_closedBall c R) fun x hx => ?_, fun _ _ => trivial⟩,
    fun x => rfl⟩
  have hx' : R < |x - c| := by
    rw [mem_closedBall, Real.dist_eq] at hx
    exact not_le.mp hx
  have : h (l * (x - c)) = 0 := image_eq_zero_of_notMem_tsupport (vanish _ _ hR l hl c x hx')
  simp [this]

lemma T_not_cont : ¬ @Continuous TF ℝ whitneyTopology _ T := by
  intro hc
  have hop : IsOpen[whitneyTopology] (T ⁻¹' Iio 1) := (@continuous_def _ _ whitneyTopology _ _).mp hc _ isOpen_Iio
  obtain ⟨K, hK⟩ := P_open _ hop (by simp)
  obtain ⟨h, hts, hd⟩ := exists_bump (K + 1)
  obtain ⟨L, hL⟩ := hK K le_rfl h ((K + 1 : ℕ) : ℝ)
  set l := max L 1 with hl
  have hl1 : 1 ≤ l := le_max_right _ _
  obtain ⟨ψ, hψ⟩ := exists_scaled h (l ^ (K + 1))⁻¹ l ((K + 1 : ℕ) : ℝ) hl1
  have hmem : T ψ < 1 := hL l (le_max_left _ _) hl1 ψ hψ
  have hT : T ψ = 1 := by
    show ∑ᶠ n : ℕ, ((Der ^ n) ψ) (n : ℝ) = 1
    have e : (fun n : ℕ => ((Der ^ n) ψ) (n : ℝ)) = fun n : ℕ =>
        (l ^ (K + 1))⁻¹ * (l ^ n * iteratedDeriv n ⇑h (l * ((n : ℝ) - ((K + 1 : ℕ) : ℝ)))) := by
      funext n
      rw [← iter_eq, scal h ψ _ l _ hψ]
    rw [e, finsum_eq_single _ (K + 1)]
    · have : l ^ (K + 1) ≠ 0 := by positivity
      rw [sub_self, mul_zero, hd, mul_one, inv_mul_cancel₀ this]
    · intro m hm
      have hz : (1 : ℝ) ≤ |(m : ℝ) - ((K + 1 : ℕ) : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |(m : ℤ) - ((K + 1 : ℕ) : ℤ)| :=
          Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hm))
        exact_mod_cast h1
      have : l * ((m : ℝ) - ((K + 1 : ℕ) : ℝ)) ∉ tsupport ⇑h :=
        vanish _ _ hts l hl1 _ _ (by linarith)
      rw [iter_zero _ _ _ this]
      simp
  linarith

end OMA.Aux370031

theorem OMA.solution : type_of% @OMA.S_mo_370031.main :=
  ⟨OMA.Aux370031.T, OMA.Aux370031.T_cont, OMA.Aux370031.T_not_cont⟩
