import OMAStatements.S_mo_458039
import Mathlib

-- Credit: @pankajarm


namespace X120w7

open Matrix Topology
open scoped ComplexOrder

abbrev GLn (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℂ
abbrev Un (n : ℕ) := ↥(Matrix.unitaryGroup (Fin n) ℂ)

noncomputable def dg {n : ℕ} (s : Fin n → ℝ) : GLn n :=
  ⟨diagonal (fun i => ((Real.exp (s i) : ℝ) : ℂ)), diagonal (fun i => ((Real.exp (-s i) : ℝ) : ℂ)),
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
       rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one],
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
       rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]⟩

lemma dg_val {n : ℕ} (s : Fin n → ℝ) :
    ((dg s : GLn n) : Matrix (Fin n) (Fin n) ℂ) = diagonal (fun i => ((Real.exp (s i) : ℝ) : ℂ)) := rfl

noncomputable def uG {n : ℕ} (k : Un n) : GLn n := Unitary.toUnits k

lemma uG_val {n : ℕ} (k : Un n) : ((uG k : GLn n) : Matrix (Fin n) (Fin n) ℂ) = (k : Matrix (Fin n) (Fin n) ℂ) := rfl

lemma kak {n : ℕ} (g : GLn n) : ∃ k1 : Un n, ∃ s : Fin n → ℝ, ∃ k2 : Un n,
    g = uG k1 * dg s * uG k2 := by
  set A : Matrix (Fin n) (Fin n) ℂ := (g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (g : Matrix (Fin n) (Fin n) ℂ) with hA
  have hinj : Function.Injective (g : Matrix (Fin n) (Fin n) ℂ).mulVec := by
    intro x y hxy
    have := congrArg (fun z => ((g⁻¹ : GLn n) : Matrix (Fin n) (Fin n) ℂ) *ᵥ z) hxy
    simpa [mulVec_mulVec] using this
  have hpd : A.PosDef := PosDef.conjTranspose_mul_self _ hinj
  have hH := hpd.isHermitian
  set U := hH.eigenvectorUnitary with hU
  set lam := hH.eigenvalues with hlam
  have hpos : ∀ i, 0 < lam i := hpd.eigenvalues_pos
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set s : Fin n → ℝ := fun i => Real.log (lam i) / 2 with hs
  have hes : ∀ i, Real.exp (s i) * Real.exp (s i) = lam i := by
    intro i; rw [← Real.exp_add, hs]; simp only; rw [add_halves, Real.exp_log (hpos i)]
  set Um : Matrix (Fin n) (Fin n) ℂ := (U : Matrix (Fin n) (Fin n) ℂ)
  have hUU : star Um * Um = 1 := Unitary.coe_star_mul_self U
  have hUU' : Um * star Um = 1 := Unitary.coe_mul_star_self U
  set Dinv : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => ((Real.exp (-s i) : ℝ) : ℂ))
  set K1 : Matrix (Fin n) (Fin n) ℂ := (g : Matrix (Fin n) (Fin n) ℂ) * Um * Dinv
  have hK1 : K1 ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff']
    have h1 : star Um * A * Um = diagonal (RCLike.ofReal ∘ lam) := by
      rw [hspec]
      simp only [mul_assoc]
      rw [hUU, mul_one, ← mul_assoc, hUU, one_mul]
    have hDs : star Dinv = Dinv := by
      rw [star_eq_conjTranspose, diagonal_conjTranspose]; congr 1; ext i; exact Complex.conj_ofReal _
    calc star K1 * K1 = Dinv * (star Um * A * Um) * Dinv := by
          simp only [K1, star_mul, hDs, hA, star_eq_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by
          rw [h1, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
          congr 1; ext i
          simp only [Function.comp_apply]
          have hr : Real.exp (-s i) * lam i * Real.exp (-s i) = 1 := by
            rw [← hes i, Real.exp_neg]; field_simp
          have := congrArg (fun x : ℝ => (x : ℂ)) hr
          simp only [Complex.ofReal_mul, Complex.ofReal_one] at this
          exact this
  refine ⟨⟨K1, hK1⟩, s, star U, ?_⟩
  apply Units.ext
  simp only [Units.val_mul, uG_val, dg_val, Unitary.coe_star]
  have hDD : Dinv * diagonal (fun i => ((Real.exp (s i) : ℝ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  change (g : Matrix (Fin n) (Fin n) ℂ) = (g : Matrix (Fin n) (Fin n) ℂ) * Um * Dinv * _ * star Um
  rw [Matrix.mul_assoc _ Dinv, hDD, Matrix.mul_one, Matrix.mul_assoc, hUU', Matrix.mul_one]

lemma isCompact_U (n : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have hc : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ
      (fun _ : Fin n => Metric.closedBall (0 : ℂ) 1)) : Set (Fin n → Fin n → ℂ)) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall 0 1))
  refine hc.of_isClosed_subset ?_ ?_
  · have : (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
        {A | star A * A = 1} ∩ {A | A * star A = 1} := rfl
    rw [this]
    have hs : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => star A) := continuous_star
    exact (isClosed_eq (hs.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul hs) continuous_const)
  · intro A hA i _ j _
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact entry_norm_bound_of_unitary hA i j

instance (n : ℕ) : CompactSpace (Un n) := isCompact_iff_compactSpace.mp (isCompact_U n)

lemma continuous_uG (n : ℕ) : Continuous (fun k : Un n => uG k) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩

lemma continuous_dg (n : ℕ) : Continuous (fun s : Fin n → ℝ => dg s) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous (fun s : Fin n → ℝ => diagonal (fun i => ((Real.exp (s i) : ℝ) : ℂ)))
    exact Continuous.matrix_diagonal (continuous_pi fun i =>
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply i)))
  · show Continuous (fun s : Fin n → ℝ => diagonal (fun i => ((Real.exp (-s i) : ℝ) : ℂ)))
    exact Continuous.matrix_diagonal (continuous_pi fun i =>
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply i).neg))

lemma prod_exp_zpow {n : ℕ} (s : Fin n → ℝ) (c : Fin n → ℤ) :
    ∏ i, ((Real.exp (s i) : ℝ) : ℂ) ^ c i = ((Real.exp (∑ i, (c i : ℝ) * s i) : ℝ) : ℂ) := by
  rw [Real.exp_sum, Complex.ofReal_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_int_mul]
  push_cast; ring_nf

lemma intScale {n : ℕ} (q : Fin n → ℚ) (hq : q ≠ 0) :
    ∃ a : Fin n → ℤ, a ≠ 0 ∧ ∃ D : ℚ, 0 < D ∧ ∀ i, (a i : ℚ) = D * q i := by
  classical
  refine ⟨fun i => (q i).num * ∏ l ∈ Finset.univ.erase i, ((q l).den : ℤ), ?_,
    ∏ l, ((q l).den : ℚ), Finset.prod_pos (fun l _ => by exact_mod_cast (q l).den_pos), ?_⟩
  · intro h
    apply hq
    funext i
    have := congrFun h i
    simp only [Pi.zero_apply, mul_eq_zero, Rat.num_eq_zero] at this
    rcases this with h1 | h1
    · simpa using h1
    · exfalso
      rw [Finset.prod_eq_zero_iff] at h1
      obtain ⟨l, _, hl⟩ := h1
      exact (q l).den_nz (by exact_mod_cast hl)
  · intro i
    push_cast
    rw [← Finset.mul_prod_erase Finset.univ (fun l => ((q l).den : ℚ)) (Finset.mem_univ i),
      ← Rat.mul_den_eq_num (q i)]
    ring

lemma ratCone {n N : ℕ} (J : Fin N → Prop) (c : Fin N → Fin n → ℤ) (u : Fin n → ℝ) (hu : u ≠ 0)
    (hc : ∀ j, J j → ∑ i, (c j i : ℝ) * u i ≤ 0) :
    ∃ q : Fin n → ℚ, q ≠ 0 ∧ ∀ j, J j → ∑ i, (c j i : ℚ) * q i ≤ 0 := by
  classical
  let W : Submodule ℚ ℝ := Submodule.span ℚ (Set.range u)
  have : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range u)
  let B := Module.finBasis ℚ W
  let k := Module.finrank ℚ W
  let uw : Fin n → W := fun i => ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩
  let cw : Fin N → W := fun j => ∑ i, (c j i : ℚ) • uw i
  have hcw : ∀ j, ((cw j : W) : ℝ) = ∑ i, (c j i : ℝ) * u i := by
    intro j
    simp only [cw, Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def, uw]
    push_cast; rfl
  let ψ : (Fin k → ℝ) → W → ℝ := fun r w => ∑ l, (B.repr w l : ℝ) * r l
  let b : Fin k → ℝ := fun l => ((B l : W) : ℝ)
  have hψb : ∀ w, ψ b w = (w : ℝ) := by
    intro w
    conv_rhs => rw [← B.sum_repr w]
    simp only [ψ, b, Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def]
  have hψlin : ∀ r j, ψ r (cw j) = ∑ i, (c j i : ℝ) * ψ r (uw i) := by
    intro r j
    simp only [ψ, cw, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun i _ => by ring))
  have hψcont : ∀ w, Continuous (fun r => ψ r w) := fun w =>
    continuous_finsetSum _ (fun l _ => continuous_const.mul (continuous_apply l))
  obtain ⟨i0, hi0⟩ : ∃ i0, u i0 ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  have hev : ∀ᶠ r in 𝓝 b, ψ r (uw i0) ≠ 0 ∧ ∀ j, (J j ∧ ((cw j : W) : ℝ) < 0) → ψ r (cw j) < 0 := by
    refine Filter.Eventually.and ?_ (Filter.eventually_all.2 fun j => ?_)
    · have := (hψcont (uw i0)).tendsto b
      rw [hψb] at this
      exact this.eventually_ne hi0
    · by_cases hj : J j ∧ ((cw j : W) : ℝ) < 0
      · have := (hψcont (cw j)).tendsto b
        rw [hψb] at this
        filter_upwards [this.eventually_lt_const hj.2] with r hr _ using hr
      · exact Filter.Eventually.of_forall (fun r h => absurd h hj)
  have hdense : Dense (Set.pi Set.univ (fun _ : Fin k => Set.range (fun x : ℚ => (x : ℝ)))) :=
    dense_pi _ (fun _ _ => Rat.denseRange_cast)
  obtain ⟨r, hrQ, hr1, hr2⟩ := hdense.inter_nhds_nonempty hev
  have hrr : ∀ l, ∃ x : ℚ, (x : ℝ) = r l := fun l => hrQ l (Set.mem_univ l)
  choose rq hrq using hrr
  let q : Fin n → ℚ := fun i => ∑ l, B.repr (uw i) l * rq l
  have hq : ∀ i, (q i : ℝ) = ψ r (uw i) := by
    intro i; simp only [q, ψ, ← hrq]; push_cast; rfl
  refine ⟨q, ?_, ?_⟩
  · intro h
    apply hr1
    rw [← hq i0, h]; simp
  · intro j hj
    have key : ∑ i, (c j i : ℝ) * (q i : ℝ) ≤ 0 := by
      simp only [hq]
      rw [← hψlin]
      rcases lt_or_eq_of_le (hcw j ▸ hc j hj) with hlt | heq
      · exact (hr2 j ⟨hj, hlt⟩).le
      · have : cw j = 0 := Subtype.ext heq
        rw [this]; simp [ψ]
    exact_mod_cast key

lemma rcone {n N : ℕ} (J : Fin N → Prop) (χ : Fin N → Fin n → ℤ)
    (hyp : ∀ a : Fin n → ℤ, a ≠ 0 → ∃ j, J j ∧ ∑ i, a i * χ j i < 0)
    (u : Fin n → ℝ) (hu : u ≠ 0) : ∃ j, J j ∧ 0 < ∑ i, (χ j i : ℝ) * u i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨q, hq0, hq⟩ := ratCone J χ u hu hcon
  obtain ⟨a, ha0, D, hD, ha⟩ := intScale (-q) (neg_ne_zero.2 hq0)
  obtain ⟨j, hj, hneg⟩ := hyp a ha0
  have h1 : ((∑ i, a i * χ j i : ℤ) : ℚ) = - D * ∑ i, (χ j i : ℚ) * q i := by
    push_cast
    simp only [ha, Finset.mul_sum, Pi.neg_apply]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have h2 : (0 : ℚ) ≤ - D * ∑ i, (χ j i : ℚ) * q i :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (hq j hj)
  have h3 : ((∑ i, a i * χ j i : ℤ) : ℚ) < 0 := by exact_mod_cast hneg
  linarith

theorem closedOrbit (n N : ℕ)
    (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ →* Matrix.GeneralLinearGroup (Fin N) ℂ)
    (hcont : Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ =>
        ((ρ g : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)))
    (P : Matrix.GeneralLinearGroup (Fin N) ℂ) (χ : Fin N → Fin n → ℤ)
    (hρ : ∀ (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (t : Fin n → ℂ),
          (g : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal t →
          ((ρ g : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
            (P : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun j => ∏ i, t i ^ χ j i) *
              ((P⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ))
    (v : Fin N → ℂ)
    (H : ∀ (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (a : Fin n → ℤ), a ≠ 0 →
          ∃ j : Fin N,
            (((P⁻¹ * ρ g⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)
              *ᵥ v) j ≠ 0 ∧ ∑ i, a i * χ j i < 0) :
    IsClosed (Set.range (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ =>
        ((ρ g : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ v)) := by
  set R : GLn n → Matrix (Fin N) (Fin N) ℂ := fun g =>
    ((ρ g : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) with hR
  have htor : ∀ s : Fin n → ℝ, R (dg s) = (P : Matrix (Fin N) (Fin N) ℂ) *
      diagonal (fun j => ((Real.exp (∑ i, (χ j i : ℝ) * s i) : ℝ) : ℂ)) *
      ((P⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := by
    intro s
    show ((ρ (dg s) : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = _
    rw [hρ (dg s) _ (dg_val s)]
    simp only [prod_exp_zpow]
  let Φ : Un n × (Fin n → ℝ) × Un n → GLn n := fun x => uG x.1 * dg x.2.1 * uG x.2.2
  have hΦc : Continuous Φ :=
    (((continuous_uG n).comp continuous_fst).mul
      ((continuous_dg n).comp (continuous_fst.comp continuous_snd))).mul
      ((continuous_uG n).comp (continuous_snd.comp continuous_snd))
  let F : Un n × (Fin n → ℝ) × Un n → Fin N → ℂ := fun x => R (Φ x) *ᵥ v
  have hFc : Continuous F := (hcont.comp hΦc).matrix_mulVec continuous_const
  have hrange : Set.range (fun g : GLn n => R g *ᵥ v) = Set.range F := by
    ext z; constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨k1, s, k2, hg⟩ := kak g
      exact ⟨(k1, s, k2), by simp only [F, Φ, hg]⟩
    · rintro ⟨x, rfl⟩; exact ⟨Φ x, rfl⟩
  show IsClosed (Set.range (fun g : GLn n => R g *ᵥ v))
  rw [hrange]
  let w : Un n → Fin N → ℂ := fun k =>
    ((P⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ (R (uG k) *ᵥ v)
  have hwc : Continuous w :=
    continuous_const.matrix_mulVec ((hcont.comp (continuous_uG n)).matrix_mulVec continuous_const)
  have hpos : ∀ k : Un n, ∀ u : Fin n → ℝ, u ≠ 0 →
      ∃ j, w k j ≠ 0 ∧ 0 < ∑ i, (χ j i : ℝ) * u i := by
    intro k u hu
    apply rcone (fun j => w k j ≠ 0) χ _ u hu
    intro a ha
    obtain ⟨j, hj1, hj2⟩ := H (uG k)⁻¹ a ha
    refine ⟨j, ?_, hj2⟩
    have : w k = (((P⁻¹ * ρ (uG k)⁻¹⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ) *ᵥ v) := by
      simp only [w, R, inv_inv, Units.val_mul, mulVec_mulVec]
    rw [this]; exact hj1
  let T : Un n × (Fin n → ℝ) → ℝ := fun p =>
    ∑ j, max 0 (min ‖w p.1 j‖ (∑ i, (χ j i : ℝ) * p.2 i))
  have hTc : Continuous T :=
    continuous_finsetSum _ (fun j _ => continuous_const.max
      ((continuous_norm.comp ((continuous_apply j).comp (hwc.comp continuous_fst))).min
        (continuous_finsetSum _ fun i _ =>
          continuous_const.mul ((continuous_apply i).comp continuous_snd))))
  have hTpos : ∀ p : Un n × (Fin n → ℝ), p.2 ≠ 0 → 0 < T p := by
    intro p hp
    obtain ⟨j, hj1, hj2⟩ := hpos p.1 p.2 hp
    exact Finset.sum_pos' (fun j _ => le_max_left _ _)
      ⟨j, Finset.mem_univ _, lt_max_of_lt_right (lt_min (norm_pos_iff.2 hj1) hj2)⟩
  obtain ⟨δ, hδ, hδT⟩ : ∃ δ > 0, ∀ p ∈ (Set.univ : Set (Un n)) ×ˢ Metric.sphere (0 : Fin n → ℝ) 1,
      δ ≤ T p := by
    have hK : IsCompact ((Set.univ : Set (Un n)) ×ˢ Metric.sphere (0 : Fin n → ℝ) 1) :=
      isCompact_univ.prod (isCompact_sphere 0 1)
    rcases ((Set.univ : Set (Un n)) ×ˢ Metric.sphere (0 : Fin n → ℝ) 1).eq_empty_or_nonempty
      with he | hne
    · exact ⟨1, one_pos, by rw [he]; intro p hp; exact absurd hp (Set.notMem_empty p)⟩
    · obtain ⟨p0, hp0, hmin⟩ := hK.exists_isMinOn hne hTc.continuousOn
      refine ⟨T p0, hTpos p0 ?_, fun p hp => hmin hp⟩
      intro h
      have := hp0.2
      rw [h] at this
      simp at this
  set ε := δ / (N + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hεj : ∀ k : Un n, ∀ u : Fin n → ℝ, ‖u‖ = 1 →
      ∃ j, ε ≤ ‖w k j‖ ∧ ε ≤ ∑ i, (χ j i : ℝ) * u i := by
    intro k u hu
    have hT := hδT (k, u) ⟨Set.mem_univ _, by simpa using hu⟩
    by_contra hcon
    push Not at hcon
    have hlt : ∀ j, max 0 (min ‖w k j‖ (∑ i, (χ j i : ℝ) * u i)) < ε := by
      intro j
      apply max_lt hε
      by_cases h1 : ε ≤ ‖w k j‖
      · exact min_lt_of_right_lt (hcon j h1)
      · exact min_lt_of_left_lt (not_le.1 h1)
    have h2 : T (k, u) ≤ N * ε := by
      calc T (k, u) ≤ ∑ j : Fin N, ε := Finset.sum_le_sum (fun j _ => (hlt j).le)
        _ = N * ε := by simp
    have h3 : (N : ℝ) * ε < δ := by
      rw [hεdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [← closure_subset_iff_isClosed]
  intro y hy
  let Θ : Un n × (Fin N → ℂ) → Fin N → ℂ := fun p =>
    ((P⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ
      (R (uG p.1)⁻¹ *ᵥ p.2)
  have hΘc : Continuous Θ :=
    continuous_const.matrix_mulVec
      ((hcont.comp ((continuous_uG n).comp continuous_fst).inv).matrix_mulVec continuous_snd)
  have hKc : IsCompact (Θ '' ((Set.univ : Set (Un n)) ×ˢ Metric.closedBall y 1)) :=
    (isCompact_univ.prod (isCompact_closedBall y 1)).image hΘc
  obtain ⟨C, hC⟩ := hKc.isBounded.exists_norm_le
  have hid : ∀ x : Un n × (Fin n → ℝ) × Un n, ∀ j, Θ (x.1, F x) j =
      ((Real.exp (∑ i, (χ j i : ℝ) * x.2.1 i) : ℝ) : ℂ) * w x.2.2 j := by
    intro x j
    have hg : (uG x.1)⁻¹ * Φ x = dg x.2.1 * uG x.2.2 := by simp only [Φ, mul_assoc, inv_mul_cancel_left]
    have hm : R (uG x.1)⁻¹ * R (Φ x) = R (dg x.2.1) * R (uG x.2.2) := by
      simp only [hR, ← Units.val_mul, ← map_mul, hg]
    have hPP : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *
        (P : Matrix (Fin N) (Fin N) ℂ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have : Θ (x.1, F x) = diagonal (fun j => ((Real.exp (∑ i, (χ j i : ℝ) * x.2.1 i) : ℝ) : ℂ)) *ᵥ
        w x.2.2 := by
      simp only [Θ, F, w, mulVec_mulVec]
      rw [Matrix.mul_assoc, hm, htor]
      simp only [← Matrix.mul_assoc, hPP, Matrix.one_mul]
    rw [this, mulVec_diagonal]
  have hbd : ∀ x : Un n × (Fin n → ℝ) × Un n, F x ∈ Metric.closedBall y 1 →
      ‖x.2.1‖ ≤ C / ε ^ 2 := by
    intro x hx
    have hΘ : ‖Θ (x.1, F x)‖ ≤ C := hC _ ⟨(x.1, F x), ⟨Set.mem_univ _, hx⟩, rfl⟩
    have hC0 : 0 ≤ C := (norm_nonneg _).trans hΘ
    by_cases hs : x.2.1 = 0
    · rw [hs, norm_zero]; positivity
    set s := x.2.1 with hsdef
    have hsn : 0 < ‖s‖ := norm_pos_iff.2 hs
    set u : Fin n → ℝ := ‖s‖⁻¹ • s with hu
    have hun : ‖u‖ = 1 := by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hsn.ne']
    obtain ⟨j, hj1, hj2⟩ := hεj x.2.2 u hun
    set L := ∑ i, (χ j i : ℝ) * s i with hL
    have hLu : L = ‖s‖ * ∑ i, (χ j i : ℝ) * u i := by
      rw [hL, hu, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    have hL1 : ‖s‖ * ε ≤ L := by rw [hLu]; exact mul_le_mul_of_nonneg_left hj2 hsn.le
    have hcoord : ‖Θ (x.1, F x) j‖ ≤ C := (norm_le_pi_norm _ j).trans hΘ
    rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hcoord
    have hexp : L < Real.exp L := by linarith [Real.add_one_le_exp L]
    have h4 : ‖s‖ * ε * ε ≤ C := by
      calc ‖s‖ * ε * ε ≤ Real.exp L * ‖w x.2.2 j‖ :=
            mul_le_mul (hL1.trans hexp.le) hj1 hε.le (Real.exp_pos _).le
        _ ≤ C := hcoord
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  let Kx : Set (Un n × (Fin n → ℝ) × Un n) := (Set.univ : Set (Un n)) ×ˢ
    (Metric.closedBall (0 : Fin n → ℝ) (C / ε ^ 2) ×ˢ (Set.univ : Set (Un n)))
  have hKx : IsCompact (F '' Kx) :=
    (isCompact_univ.prod ((isCompact_closedBall _ _).prod isCompact_univ)).image hFc
  have hyK : y ∈ closure (F '' Kx) := by
    rw [mem_closure_iff] at hy ⊢
    intro o ho hyo
    obtain ⟨z, ⟨hzo, hzb⟩, ⟨x, rfl⟩⟩ :=
      hy (o ∩ Metric.ball y 1) (ho.inter Metric.isOpen_ball) ⟨hyo, Metric.mem_ball_self one_pos⟩
    refine ⟨F x, hzo, x, ⟨Set.mem_univ _, ?_, Set.mem_univ _⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbd x (Metric.ball_subset_closedBall hzb)
  rw [hKx.isClosed.closure_eq] at hyK
  obtain ⟨x, _, hx⟩ := hyK
  exact ⟨x, hx⟩

end X120w7

theorem OMA.solution : type_of% @OMA.S_mo_458039.main :=
  fun n N ρ hcont P χ hρ v H => X120w7.closedOrbit n N ρ hcont P χ hρ v H
