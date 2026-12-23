import OMAStatements.S_mo_248871

open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise

private lemma simple_eigenspace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (l : ℂ)
    (v w : Fin n → ℂ) (hs : M.charpoly.rootMultiplicity l = 1)
    (hv₀ : v ≠ 0) (hw₀ : w ≠ 0) (hv : M *ᵥ v = l • v) (hw : w ᵥ* M = l • w) :
    w ⬝ᵥ v ≠ 0 ∧ ∀ z, (M - l • 1) *ᵥ z = 0 ↔ ∃ c : ℂ, z = c • v := by
  let f : Module.End ℂ (Fin n → ℂ) := M.mulVecLin
  let D := f - l • 1
  have hD (z : Fin n → ℂ) : D z = (M - l • 1) *ᵥ z := by
    simp [D, f, sub_mulVec, smul_mulVec]
  have hDv : D v = 0 := by simp [hD, sub_mulVec, smul_mulVec, hv]
  have hleft (z : Fin n → ℂ) : w ⬝ᵥ D z = 0 := by
    rw [hD, dotProduct_mulVec, vecMul_sub, vecMul_smul, vecMul_one, hw, sub_self,
      zero_dotProduct]
  have hgen : Submodule.span ℂ {v} = f.maxGenEigenspace l := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      apply (f.mem_maxGenEigenspace l v).mpr
      exact ⟨1, by simpa [D] using hDv⟩
    · rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_mulVecLin, hs,
        finrank_span_singleton hv₀]
  have hpow (z : Fin n → ℂ) (m : ℕ) (hz : (D ^ m) z = 0) : ∃ c : ℂ, z = c • v := by
    have hz' : z ∈ f.maxGenEigenspace l := (f.mem_maxGenEigenspace l z).mpr ⟨m, hz⟩
    rw [← hgen, Submodule.mem_span_singleton] at hz'
    obtain ⟨c, hc⟩ := hz'
    exact ⟨c, hc.symm⟩
  have hker (z : Fin n → ℂ) : D z = 0 ↔ ∃ c : ℂ, z = c • v := by
    constructor
    · exact fun hz => hpow z 1 (by simpa using hz)
    · rintro ⟨c, rfl⟩
      rw [map_smul, hDv, smul_zero]
  refine ⟨?_, fun z => hD z ▸ hker z⟩
  -- A vector in the kernel of D² already lies on the eigenline, so the image
  -- and kernel of D are complementary by rank-nullity.
  have hdis : Disjoint (LinearMap.range D) (LinearMap.ker D) := by
    rw [Submodule.disjoint_def]
    rintro z ⟨y, rfl⟩ hz
    have hDy : D (D y) = 0 := LinearMap.mem_ker.mp hz
    obtain ⟨c, rfl⟩ := hpow y 2 (by simpa [pow_two, Module.End.mul_apply] using hDy)
    rw [map_smul, hDv, smul_zero]
  have hcompl : IsCompl (LinearMap.range D) (LinearMap.ker D) :=
    (Submodule.isCompl_iff_disjoint _ _ D.finrank_range_add_finrank_ker.ge).2 hdis
  intro hpair
  apply hw₀
  ext i
  have hs' : Pi.single i (1 : ℂ) ∈ LinearMap.range D ⊔ LinearMap.ker D := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨_, ⟨y, rfl⟩, z, hz, heq⟩ := Submodule.mem_sup.mp hs'
  obtain ⟨c, rfl⟩ := (hker z).mp (LinearMap.mem_ker.mp hz)
  simpa [dotProduct_add, hleft, dotProduct_smul, hpair] using
    (congrArg (fun t => w ⬝ᵥ t) heq).symm

private lemma cramer_ne_zero_of_pairing {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (v w : Fin n → ℂ) (hw : w ᵥ* B = 0) (hpair : w ⬝ᵥ v ≠ 0)
    (hker : ∀ z, B *ᵥ z = 0 → ∃ c : ℂ, z = c • v) : B.cramer v ≠ 0 := by
  have hv : v ≠ 0 := by
    intro h
    simp [h] at hpair
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    contrapose! hv
    exact funext hv
  -- Replacing column j by v makes the matrix invertible.
  have hdet : (B.updateCol j v).det ≠ 0 := by
    intro h
    obtain ⟨y, hy₀, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have hsingle : Function.update (0 : Fin n → ℂ) j (w ⬝ᵥ v) = Pi.single j (w ⬝ᵥ v) := by
      ext i
      by_cases hi : i = j <;> simp [hi]
    have hdot := congrArg (fun z => w ⬝ᵥ z) hy
    rw [dotProduct_mulVec, vecMul_updateCol, hw, hsingle, single_dotProduct, dotProduct_zero] at hdot
    have hyj := (mul_eq_zero.mp hdot).resolve_left hpair
    have heq : B.updateCol j v *ᵥ y = B *ᵥ y := by
      ext i
      simp only [mulVec, dotProduct, updateCol_apply]
      exact Finset.sum_congr rfl fun t _ => by by_cases ht : t = j <;> simp [ht, hyj]
    obtain ⟨c, rfl⟩ := hker y (heq.symm.trans hy)
    change c * v j = 0 at hyj
    exact hy₀ (by simp [(mul_eq_zero.mp hyj).resolve_right hj])
  intro h
  exact hdet (by simpa [cramer_apply] using congrFun h j)

private lemma contDiffOn_det_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {k : ℕ∞ω} {s : Set E} {B : E → Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ i j, ContDiffOn ℝ k (fun x => B x i j) s) :
    ContDiffOn ℝ k (fun x => (B x).det) s := by
  simp only [Matrix.det_apply]
  exact ContDiffOn.sum fun σ _ =>
    ContDiffOn.const_smul (Equiv.Perm.sign σ) (contDiffOn_prod fun i _ => hB (σ i) i)

private lemma eval_charpoly_smul_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (l : ℂ) :
    M.charpoly.eval l = (l • 1 - M).det := by
  rw [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

/-- Apply the implicit function theorem to the characteristic polynomial in its root variable,
as in Michor's MathOverflow answer at https://mathoverflow.net/questions/297213. -/
private lemma local_charpoly_root {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (l : ℂ)
    (hs : M.charpoly.rootMultiplicity l = 1) :
    ∃ L : Matrix (Fin n) (Fin n) ℂ → ℂ, L M = l ∧ ContDiffAt ℝ ω L M ∧
      ∀ᶠ p in 𝓝 (M, l), p.1.charpoly.eval p.2 = 0 ↔ L p.1 = p.2 := by
  let F : Matrix (Fin n) (Fin n) ℂ × ℂ → ℂ := fun p => p.1.charpoly.eval p.2
  have hp₀ : M.charpoly ≠ 0 := M.charpoly_monic.ne_zero
  have hroot : M.charpoly.IsRoot l :=
    (Polynomial.rootMultiplicity_pos hp₀).1 (by simp [hs])
  let d := M.charpoly.derivative.eval l
  have hd : d ≠ 0 := by
    intro h
    have hlt := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp₀).2 ⟨hroot, h⟩
    simp [hs] at hlt
  have hF : ContDiff ℝ ω F := by
    apply contDiffOn_univ.mp
    simp only [F, Matrix.eval_charpoly]
    apply contDiffOn_det_of_entries
    intro i j
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    by_cases h : i = j <;> simp only [h, if_true, if_false] <;> fun_prop
  have hpart : (fderiv ℝ F (M, l) ∘L .inr ℝ _ _).IsInvertible := by
    let e : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 d hd)
    refine ⟨e.restrictScalars ℝ, ?_⟩
    have hline : HasFDerivAt (fun z : ℂ => (M, z)) (.inr ℝ _ _) l := by
      exact (hasFDerivAt_const (𝕜 := ℝ) M l).prodMk (hasFDerivAt_id (𝕜 := ℝ) l)
    have hcomp := (hF.differentiable (by simp) (M, l)).hasFDerivAt.comp l hline
    have heq := hcomp.unique ((M.charpoly.hasDerivAt l).hasFDerivAt.restrictScalars ℝ)
    refine Eq.trans ?_ heq.symm
    ext z
    change d * z = z * d
    exact mul_comm _ _
  have hF₀ := hF.contDiffAt (x := (M, l))
  let L := hF₀.implicitFunction (by simp) hpart
  refine ⟨L, hF₀.implicitFunction_apply_self _ _, hF₀.contDiffAt_implicitFunction _ _, ?_⟩
  simpa only [F, L, Polynomial.IsRoot.def.mp hroot] using!
    hF₀.eventually_apply_eq_iff_implicitFunction (by simp) hpart

private lemma hasDerivAt_mulVec {n : ℕ} {x₀ : ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {A' : Matrix (Fin n) (Fin n) ℂ} {u : ℝ → Fin n → ℂ} {u' : Fin n → ℂ}
    (hA : ∀ i j, HasDerivAt (fun x => A x i j) (A' i j) x₀) (hu : HasDerivAt u u' x₀) :
    HasDerivAt (fun x => A x *ᵥ u x) (A' *ᵥ u x₀ + A x₀ *ᵥ u') x₀ := by
  rw [hasDerivAt_pi] at hu ⊢
  intro i
  simp only [mulVec, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (hA i j).mul (hu j)

private lemma linearized_eigenvector {n : ℕ} {x₀ : ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {A' : Matrix (Fin n) (Fin n) ℂ} {u : ℝ → Fin n → ℂ} {u' : Fin n → ℂ}
    {l : ℝ → ℂ} {K : ℂ}
    (hA : ∀ i j, HasDerivAt (fun x => A x i j) (A' i j) x₀)
    (hu : HasDerivAt u u' x₀) (hl : HasDerivAt l K x₀)
    (he : (fun x => A x *ᵥ u x) =ᶠ[𝓝 x₀] (fun x => l x • u x)) :
    (A x₀ - l x₀ • 1) *ᵥ u' = (K • 1 - A') *ᵥ u x₀ := by
  have h := (hasDerivAt_mulVec hA hu).deriv.symm.trans (he.deriv_eq.trans (hl.smul hu).deriv)
  rw [sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec,
    sub_eq_sub_iff_add_eq_add]
  simpa only [add_comm] using h

theorem OMA.solution : type_of% @OMA.S_mo_248871.main := by
  intro n a b x₀ k A l₀ v w hx₀ hk hA hsimple hv₀ hw₀ hv hw A' K₀ Sys Branch
  have hk₀ : (k : ℕ∞ω) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one hk))
  have hn : Set.Ioo a b ∈ 𝓝 x₀ := isOpen_Ioo.mem_nhds hx₀
  have hAs : ContDiffOn ℝ k A (Set.Ioo a b) :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hA i)
  have hAc : ContinuousAt A x₀ := hAs.continuousOn.continuousAt hn
  have hAd (i j : Fin n) : HasDerivAt (fun x => A x i j) (A' i j) x₀ :=
    ((hA i j).contDiffAt hn |>.differentiableAt hk₀).hasDerivAt
  obtain ⟨hpair, hker⟩ := simple_eigenspace (A x₀) l₀ v w hsimple hv₀ hw₀ hv hw
  have hsolvable (K : ℂ) (z : Fin n → ℂ) (hz : Sys K z) : K = K₀ := by
    change (A x₀ - l₀ • 1) *ᵥ z = (K • 1 - A') *ᵥ v at hz
    have h := congrArg (fun y => w ⬝ᵥ y) hz
    simp only [dotProduct_mulVec, vecMul_sub, vecMul_smul, vecMul_one, hw, sub_self,
      zero_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul] at h
    apply (eq_div_iff hpair).2
    rw [dotProduct_mulVec]
    exact sub_eq_zero.mp h.symm
  obtain ⟨L, hL₀, hL, hLuniq⟩ := local_charpoly_root (A x₀) l₀ hsimple
  let lam (x : ℝ) : ℂ := L (A x)
  have hlam₀ : lam x₀ = l₀ := hL₀
  have hlamc : ContinuousAt lam x₀ := hL.continuousAt.comp hAc
  have hroot : ∀ᶠ x in 𝓝 x₀, (A x).charpoly.eval (lam x) = 0 := by
    have ht : Tendsto (fun x => (A x, lam x)) (𝓝 x₀) (𝓝 (A x₀, l₀)) := by
      simpa only [hlam₀] using (hAc.prodMk hlamc).tendsto
    exact (ht.eventually hLuniq).mono fun x h => h.mpr rfl
  let B (x : ℝ) : Matrix (Fin n) (Fin n) ℂ := lam x • 1 - A x
  have hBeval (x : ℝ) : (A x).charpoly.eval (lam x) = (B x).det :=
    eval_charpoly_smul_one _ _
  have hBker (z : Fin n → ℂ) : B x₀ *ᵥ z = 0 → ∃ d : ℂ, z = d • v := by
    intro hz
    apply (hker z).mp
    simp only [B, hlam₀, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hz ⊢
    exact hz.symm
  have hBleft : w ᵥ* B x₀ = 0 := by
    simp [B, hlam₀, vecMul_sub, vecMul_smul, hw]
  -- Cramer's rule supplies a vector in the kernel along the root branch.
  have hcr₀ : (B x₀).cramer v ≠ 0 := cramer_ne_zero_of_pairing _ _ _ hBleft hpair hBker
  have hcrker : B x₀ *ᵥ (B x₀).cramer v = 0 := by
    rw [mulVec_cramer, ← hBeval, hroot.self_of_nhds, zero_smul]
  obtain ⟨c, hc⟩ := hBker _ hcrker
  have hc₀ : c ≠ 0 := by
    intro hc'
    exact hcr₀ (by simp [hc, hc'])
  let u (x : ℝ) : Fin n → ℂ := c⁻¹ • (B x).cramer v
  have hu₀ : u x₀ = v := by simp [u, hc, smul_smul, hc₀]
  have hue : (fun x => A x *ᵥ u x) =ᶠ[𝓝 x₀] (fun x => lam x • u x) := by
    filter_upwards [hroot] with x hx
    have hzero : B x *ᵥ u x = 0 := by
      change B x *ᵥ (c⁻¹ • (B x).cramer v) = 0
      rw [mulVec_smul, mulVec_cramer, ← hBeval, hx, zero_smul, smul_zero]
    simp only [B, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hzero
    exact hzero.symm
  obtain ⟨S, hS, hLcd⟩ := hL.contDiffOn (m := (k : ℕ∞ω)) le_top (fun _ => rfl)
  have hIoo : ∀ᶠ x in 𝓝 x₀, x ∈ Set.Ioo a b := hn
  have hS' : ∀ᶠ x in 𝓝 x₀, A x ∈ S := hAc.tendsto hS
  obtain ⟨r, hr, hI⟩ := Metric.eventually_nhds_iff_ball.mp (hIoo.and hS')
  rw [Real.ball_eq_Ioo] at hI
  let I := Set.Ioo (x₀ - r) (x₀ + r)
  have hsub : I ⊆ Set.Ioo a b := fun x hx => (hI x hx).1
  have hIn : I ∈ 𝓝 x₀ := isOpen_Ioo.mem_nhds ⟨sub_lt_self _ hr, lt_add_of_pos_right _ hr⟩
  have hlamcd : ContDiffOn ℝ k lam I := hLcd.comp (hAs.mono hsub) fun x hx => (hI x hx).2
  have hBcd (i j : Fin n) : ContDiffOn ℝ k (fun x => B x i j) I := by
    simp only [B, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hlamcd.mul contDiffOn_const).sub ((hA i j).mono hsub)
  have hucd : ContDiffOn ℝ k u I := by
    apply contDiffOn_pi.mpr
    intro i
    simp only [u, Pi.smul_apply, cramer_apply]
    refine ContDiffOn.const_smul _ (contDiffOn_det_of_entries fun j t => ?_)
    by_cases h : t = i
    · simpa only [Matrix.updateCol_apply, h, if_true] using
        (contDiffOn_const : ContDiffOn ℝ k (fun _ : ℝ => v j) I)
    · simpa only [Matrix.updateCol_apply, h, if_false] using hBcd j t
  have hlamd := (hlamcd.contDiffAt hIn).differentiableAt hk₀
  have hud := (hucd.contDiffAt hIn).differentiableAt hk₀
  have hune : ∀ᶠ x in 𝓝 x₀, u x ≠ 0 := hud.continuousAt.eventually_ne (hu₀ ▸ hv₀)
  have hUsol' : Sys (deriv lam x₀) (deriv u x₀) := by
    simpa only [hlam₀, hu₀] using linearized_eigenvector hAd hud.hasDerivAt hlamd.hasDerivAt hue
  have hlamder := hsolvable _ _ hUsol'
  have hUsol : Sys K₀ (deriv u x₀) := hlamder ▸ hUsol'
  have hclasses (z : Fin n → ℂ) : Sys K₀ z ↔ ∃ d : ℂ, z = deriv u x₀ + d • v := by
    change (A x₀ - l₀ • 1) *ᵥ z = (K₀ • 1 - A') *ᵥ v ↔ _
    have huEq : (A x₀ - l₀ • 1) *ᵥ deriv u x₀ = (K₀ • 1 - A') *ᵥ v := hUsol
    constructor
    · intro hz
      have hzero : (A x₀ - l₀ • 1) *ᵥ (z - deriv u x₀) = 0 := by
        rw [mulVec_sub, hz, huEq, sub_self]
      obtain ⟨d, hd⟩ := (hker _).mp hzero
      exact ⟨d, by simpa only [add_comm] using sub_eq_iff_eq_add.mp hd⟩
    · rintro ⟨d, rfl⟩
      rw [mulVec_add, (hker _).mpr ⟨d, rfl⟩, add_zero, huEq]
  have hltDeriv (lt : ℝ → ℂ)
      (hlt : ∀ᶠ x in 𝓝 x₀, ∃ y : Fin n → ℂ, y ≠ 0 ∧ A x *ᵥ y = lt x • y)
      (hlt₀ : lt x₀ = l₀) (hltd : DifferentiableAt ℝ lt x₀) : deriv lt x₀ = K₀ := by
    have ht : Tendsto (fun x => (A x, lt x)) (𝓝 x₀) (𝓝 (A x₀, l₀)) := by
      simpa only [hlt₀] using (hAc.prodMk hltd.continuousAt).tendsto
    have heq : lt =ᶠ[𝓝 x₀] lam := by
      filter_upwards [ht.eventually hLuniq, hlt] with x hx hxe
      obtain ⟨y, hy₀, hy⟩ := hxe
      have hzero : (lt x • 1 - A x) *ᵥ y = 0 := by
        simp only [sub_mulVec, smul_mulVec, one_mulVec, hy, sub_self]
      have hr' : (A x).charpoly.eval (lt x) = 0 := by
        rw [eval_charpoly_smul_one]
        exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hy₀, hzero⟩
      exact (hx.mp hr').symm
    exact heq.deriv_eq.trans hlamder
  have hrealize (z : Fin n → ℂ) (hz : Sys K₀ z) :
      ∃ vt : ℝ → Fin n → ℂ, Branch vt ∧ deriv vt x₀ = z := by
    obtain ⟨d, rfl⟩ := (hclasses z).mp hz
    -- This scalar factor changes the derivative by d • v and fixes the base value.
    let s (x : ℝ) : ℂ := 1 + (x - x₀) • d
    have hs₀ : s x₀ = 1 := by simp [s]
    have hsd : HasDerivAt s d x₀ := by
      have h := ((hasDerivAt_id x₀).sub_const x₀).smul_const d
      simpa only [s, id, one_smul] using h.const_add (1 : ℂ)
    let vt (x : ℝ) : Fin n → ℂ := s x • u x
    have hvt₀ : vt x₀ = v := by simp [vt, hs₀, hu₀]
    have hvtd : HasDerivAt vt (deriv u x₀ + d • v) x₀ := by
      simpa only [hs₀, hu₀, one_smul] using hsd.fun_smul hud.hasDerivAt
    have hvtne : ∀ᶠ x in 𝓝 x₀, vt x ≠ 0 :=
      hvtd.continuousAt.eventually_ne (by simpa only [hvt₀] using hv₀)
    refine ⟨vt, ⟨?_, hvt₀, hvtd.differentiableAt⟩, hvtd.deriv⟩
    filter_upwards [hvtne, hue] with x hx he
    exact ⟨hx, lam x, by rw [show vt x = s x • u x from rfl, mulVec_smul, he, smul_comm]⟩
  have hbranch (vt : ℝ → Fin n → ℂ) (hvt : Branch vt) : Sys K₀ (deriv vt x₀) := by
    obtain ⟨he, hvt₀, hvtd⟩ := hvt
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      contrapose! hv₀
      exact funext hv₀
    have hvtj := hasDerivAt_pi.mp hvtd.hasDerivAt j
    have hj₀ : vt x₀ j ≠ 0 := by simpa only [hvt₀] using hj
    have hne := hvtj.continuousAt.eventually_ne hj₀
    -- A nonvanishing coordinate supplies a differentiable eigenvalue for this branch.
    let m (x : ℝ) : ℂ := (A x *ᵥ vt x) j / vt x j
    have hm₀ : m x₀ = l₀ := by
      simp [m, hvt₀, hv, Pi.smul_apply, smul_eq_mul, hj]
    have hmul := hasDerivAt_pi.mp (hasDerivAt_mulVec hAd hvtd.hasDerivAt) j
    have hmd : DifferentiableAt ℝ m x₀ := (hmul.fun_div hvtj hj₀).differentiableAt
    have heq : (fun x => A x *ᵥ vt x) =ᶠ[𝓝 x₀] (fun x => m x • vt x) := by
      filter_upwards [he, hne] with x hx hxj
      obtain ⟨μ, hμ⟩ := hx.2
      have hm : m x = μ := by simp [m, hμ, Pi.smul_apply, smul_eq_mul, hxj]
      simpa only [hm] using hμ
    have hlin : Sys (deriv m x₀) (deriv vt x₀) := by
      simpa only [hm₀, hvt₀] using
        linearized_eigenvector hAd hvtd.hasDerivAt hmd.hasDerivAt heq
    exact hsolvable _ _ hlin ▸ hlin
  have hratio (vt : ℝ → Fin n → ℂ) (hvt : Branch vt) (z : Fin n → ℂ) (hz : Sys K₀ z)
      (i j : Fin n) (hj : v j ≠ 0) :
      HasDerivAt (fun x => vt x i / vt x j) ((z i * v j - v i * z j) / v j ^ 2) x₀ := by
    obtain ⟨d, hd⟩ := (hclasses _).mp (hbranch vt hvt)
    obtain ⟨e, he⟩ := (hclasses z).mp hz
    obtain ⟨_, hvt₀, hvtd⟩ := hvt
    have hcoord := hasDerivAt_pi.mp hvtd.hasDerivAt
    have hquot := (hcoord i).fun_div (hcoord j) (by simpa only [hvt₀] using hj)
    have hnum : deriv vt x₀ i * v j - v i * deriv vt x₀ j = z i * v j - v i * z j := by
      rw [hd, he]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rwa [hvt₀, hnum] at hquot
  have hIev : ∀ᶠ x in 𝓝 x₀, x ∈ I := hIn
  obtain ⟨ε, hε, hεI⟩ := Metric.eventually_nhds_iff_ball.mp (hIev.and (hue.and hune))
  rw [Real.ball_eq_Ioo] at hεI
  have hεsub : Set.Ioo (x₀ - ε) (x₀ + ε) ⊆ I := fun x hx => (hεI x hx).1
  refine ⟨⟨hpair, ε, hε, lam, u, hεsub.trans hsub, hlamcd.mono hεsub, hucd.mono hεsub,
      hlam₀, hu₀, fun x hx => (hεI x hx).2, hclasses⟩, hltDeriv, ?_, hrealize, hbranch, hratio⟩
  exact fun K => ⟨fun ⟨z, hz⟩ => hsolvable K z hz, fun h => h.symm ▸ ⟨_, hUsol⟩⟩
