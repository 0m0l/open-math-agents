import OMAReductions.R_mo_167935_R1

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff BigOperators Topology
open Filter Set
open OMA.S_mo_167935 (Ambient pairOfPants)

/-- In immersion charts the parametrization has injective derivative. -/
private lemma localParam {n : ℕ} {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) L] [IsManifold (𝓡 n) ∞ L]
    {F : L → Ambient n} (hF : Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, Ambient n) ∞ F)
    (x : L) :
    ∃ (G : EuclideanSpace ℝ (Fin n) → Ambient n) (p : EuclideanSpace ℝ (Fin n)),
      G p = F x ∧ DifferentiableAt ℝ G p ∧ Function.Injective (fderiv ℝ G p) ∧
      ∀ᶠ y in 𝓝 p, G y ∈ range F := by
  let h := hF.isImmersion.isImmersionAt x
  let p := h.domChart x
  let G := F ∘ h.domChart.symm
  have hp : p ∈ h.domChart.target := h.domChart.map_source h.mem_domChart_source
  have hpx : h.domChart.symm p = x := h.domChart.left_inv h.mem_domChart_source
  have hGx : G p = F x := congrArg F hpx
  have hd := contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hp
  have hG : DifferentiableAt ℝ G p := by
    apply mdifferentiableAt_iff_differentiableAt.mp
    exact (hF.isImmersion.contMDiff.contMDiffAt (x := h.domChart.symm p)).mdifferentiableAt
      (by simp) |>.comp p (hd.mdifferentiableAt (by simp))
  have hc : DifferentiableAt ℝ h.codChart (G p) := by
    rw [hGx]
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas h.mem_codChart_source).mdifferentiableAt (by simp))
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] Ambient n :=
    h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
  have he : h.codChart ∘ G =ᶠ[𝓝 p] B := by
    filter_upwards [h.domChart.open_target.mem_nhds hp] with y hy
    apply h.writtenInCharts
    rw [OpenPartialHomeomorph.extend_target']
    exact ⟨y, hy, rfl⟩
  have he' := (hc.hasFDerivAt.comp p hG.hasFDerivAt).congr_of_eventuallyEq he.symm
  refine ⟨G, p, hGx, hG, ?_, Eventually.of_forall (fun y => ⟨h.domChart.symm y, rfl⟩)⟩
  have hh := he'.fderiv
  rw [B.hasFDerivAt.fderiv] at hh
  intro a b hab
  have hB : B a = B b := by rw [hh]; exact congrArg (fderiv ℝ h.codChart (G p)) hab
  exact congrArg Prod.fst (h.equiv.injective hB)

private lemma derivativeOfConstant {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V} {p : E} {D : E →L[ℝ] V}
    (hd : HasFDerivAt f D p) {c : V} (hc : f =ᶠ[𝓝 p] fun _ => c) (v : E) : D v = 0 := by
  have h := hd.congr_of_eventuallyEq hc.symm |>.fderiv
  rw [(hasFDerivAt_const (𝕜 := ℝ) c p).fderiv] at h
  rw [← h, ContinuousLinearMap.zero_apply]

/-- Weighted summation has two independent real directions when the weights sum to
`-1` and one weight is nonreal. -/
private lemma weightedSurj {n : ℕ} (z : Fin (n + 1) → ℂ) (hz : ∑ j, z j = -1)
    {i : Fin (n + 1)} (hi : (z i).im ≠ 0) :
    Function.Surjective (fun f : Fin (n + 1) → ℝ => ∑ j, f j • z j) := by
  classical
  intro t
  let a := t.im / (z i).im
  let b := a * (z i).re - t.re
  refine ⟨fun j => b + if j = i then a else 0, ?_⟩
  simp only [add_smul, Finset.sum_add_distrib]
  rw [← Finset.smul_sum, hz, Finset.sum_eq_single i]
  · simp only [if_pos rfl]
    apply Complex.ext
    · simp [b, Complex.add_re, Complex.smul_re]
    · simp [a, Complex.add_im, Complex.smul_im, div_mul_cancel₀ _ hi]
  · intro j _ hj
    simp [hj]
  · simp

private lemma tangentRank {n : ℕ} (hn : 0 < n) (z w : Fin (n + 1) → ℂ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] Ambient n) (hD : Function.Injective D)
    (hz : ∑ i, z i = -1) (hzw : ∀ i, z i * w i = 1)
    (hP : ∀ v i, D v (.inl i) * w i + z i * D v (.inr i) = 0)
    (hN : ∀ v i, (D v (.inl i)).re * (z i).re + (D v (.inl i)).im * (z i).im = 0)
    (hS : ∀ v, ∑ i, D v (.inl i) = 0)
    (hcase : (∃ i, (z i).im ≠ 0) ∨ ((∀ i, (z i).im = 0) ∧ (∀ v i, (D v (.inl i)).im = 0))) : False := by
  classical
  have hnz (i) : z i ≠ 0 := by
    intro h
    simpa [h] using hzw i
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun v i => (D v (.inl i) / z i).im
      map_add' := by intro v u; ext i; simp [add_div, Complex.add_im]
      map_smul' := by
        intro r v; ext i
        simp [Complex.real_smul, mul_div_assoc, Complex.mul_im] }
  have rep (v) (i) : D v (.inl i) = (T v i • z i) * Complex.I := by
    have hre : (D v (.inl i) / z i).re = 0 := by
      rw [Complex.div_re, ← add_div, hN v i, zero_div]
    have q := Complex.re_add_im (D v (.inl i) / z i)
    rw [hre, Complex.ofReal_zero, zero_add] at q
    have qe := congrArg (fun t : ℂ => t * z i) q
    rw [div_mul_cancel₀ _ (hnz i)] at qe
    calc
      D v (.inl i) = (↑((D v (.inl i) / z i).im) : ℂ) * Complex.I * z i := qe.symm
      _ = (T v i • z i) * Complex.I := by
        change _ = ((↑((D v (.inl i) / z i).im) : ℂ) * z i) * Complex.I
        ring
  have zeroAux (v) (hv : ∀ i, D v (.inl i) = 0) : v = 0 := by
    apply hD
    rw [map_zero]
    funext j
    cases j with
    | inl i => exact hv i
    | inr i =>
      have hh := hP v i
      rw [hv i, zero_mul, zero_add] at hh
      exact (mul_eq_zero.mp hh).resolve_left (hnz i)
  rcases hcase with ⟨i, hi⟩ | hreal
  · let A : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℂ :=
      { toFun := fun f => ∑ j, f j • z j
        map_add' := by intro f g; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := by intro r f; simp [Finset.smul_sum, mul_assoc] }
    have hA : Function.Surjective A := weightedSurj z hz hi
    have hker (v) : T v ∈ LinearMap.ker A := by
      apply LinearMap.mem_ker.mpr
      have hsum := hS v
      simp_rw [rep v] at hsum
      rw [← Finset.sum_mul] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right Complex.I_ne_zero
    let T' := T.codRestrict (LinearMap.ker A) hker
    have hT' : Function.Injective T' := by
      apply (LinearMap.ker_eq_bot.mp _)
      rw [LinearMap.ker_eq_bot']
      intro v hv
      apply zeroAux v
      have ht : T v = 0 := congrArg Subtype.val hv
      intro j
      rw [rep, ht]
      simp
    have hle := LinearMap.finrank_le_finrank_of_injective hT'
    have hr := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hA, finrank_top, Complex.finrank_real_complex,
      Module.finrank_pi] at hr
    simp only [Fintype.card_fin] at hr
    rw [finrank_euclideanSpace_fin] at hle
    omega
  · have hall (v : EuclideanSpace ℝ (Fin n)) : v = 0 := by
      apply zeroAux v
      intro i
      have h := hN v i
      rw [hreal.2 v i, zero_mul, add_zero] at h
      have hr : (z i).re ≠ 0 := fun H => hnz i (Complex.ext H (hreal.1 i))
      exact Complex.ext ((mul_eq_zero.mp h).resolve_right hr) (hreal.2 v i)
    haveI : Subsingleton (EuclideanSpace ℝ (Fin n)) := ⟨fun v u => (hall v).trans (hall u).symm⟩
    have h := Module.finrank_zero_of_subsingleton (R := ℝ) (M := EuclideanSpace ℝ (Fin n))
    rw [finrank_euclideanSpace_fin] at h
    omega

theorem OMA.solution : OMA.R_mo_167935_R1.H1 := by
  intro n hn L _ _ _ _ F hF hp hm
  classical
  obtain ⟨x, hx⟩ : ∃ x : L, (∃ i : Fin (n + 1), (F x (.inl i)).im ≠ 0) ∨
      (∀ (y : L) (i : Fin (n + 1)), (F y (.inl i)).im = 0) := by
    by_cases h : ∃ (x : L) (i : Fin (n + 1)), (F x (.inl i)).im ≠ 0
    · obtain ⟨x, h⟩ := h
      exact ⟨x, Or.inl h⟩
    · obtain ⟨x⟩ := ‹Nonempty L›
      exact ⟨x, Or.inr (fun y i => not_not.mp (fun hi => h ⟨y, i, hi⟩))⟩
  obtain ⟨G, p, hpG, hd, hinj, hmem⟩ := localParam hF x
  let D := fderiv ℝ G p
  let z := fun i : Fin (n + 1) => F x (.inl i)
  let w := fun i : Fin (n + 1) => F x (.inr i)
  have hz (y : L) : ∑ i : Fin (n + 1), F y (.inl i) = -1 :=
    eq_neg_of_add_eq_zero_right (hp y).2
  have hj (j : Fin (n + 1) ⊕ Fin (n + 1)) :
      HasFDerivAt (fun y => G y j)
        ((ContinuousLinearMap.proj (R := ℝ) j : Ambient n →L[ℝ] ℂ).comp D) p :=
    (ContinuousLinearMap.proj (R := ℝ) j : Ambient n →L[ℝ] ℂ).hasFDerivAt.comp p hd.hasFDerivAt
  have hre (i : Fin (n + 1)) := Complex.reCLM.hasFDerivAt.comp p (hj (.inl i))
  have him (i : Fin (n + 1)) := Complex.imCLM.hasFDerivAt.comp p (hj (.inl i))
  apply tangentRank hn z w D hinj (hz x) (hp x).1
  · intro v i
    have h := (hj (.inl i)).mul (hj (.inr i))
    have hc : (fun y => G y (.inl i) * G y (.inr i)) =ᶠ[𝓝 p] fun _ => (1 : ℂ) := by
      filter_upwards [hmem] with y hy
      obtain ⟨s, hs⟩ := hy
      rw [← hs]
      exact (hp s).1 i
    have q := derivativeOfConstant h hc v
    simpa [hpG, z, w, smul_eq_mul, mul_comm, add_comm] using q
  · intro v i
    have h := ((hre i).mul (hre i)).add ((him i).mul (him i))
    have hc : (fun y => Complex.normSq (G y (.inl i))) =ᶠ[𝓝 p]
        fun _ => Complex.normSq (z i) := by
      filter_upwards [hmem] with y hy
      obtain ⟨s, hs⟩ := hy
      rw [← hs, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hm i s x]
    change HasFDerivAt (fun y => (G y (.inl i)).re * (G y (.inl i)).re +
      (G y (.inl i)).im * (G y (.inl i)).im) _ p at h
    have q := derivativeOfConstant h (by simpa only [Complex.normSq_apply] using hc) v
    change (((G p (.inl i)).re * (D v (.inl i)).re + (G p (.inl i)).re * (D v (.inl i)).re) +
      ((G p (.inl i)).im * (D v (.inl i)).im + (G p (.inl i)).im * (D v (.inl i)).im)) = 0 at q
    rw [hpG] at q
    dsimp [z]
    linarith only [q]
  · intro v
    have h := HasFDerivAt.fun_sum (u := Finset.univ)
      (fun (i : Fin (n + 1)) _ => hj (.inl i))
    have hc : (fun y => ∑ i : Fin (n + 1), G y (.inl i)) =ᶠ[𝓝 p] fun _ => (-1 : ℂ) := by
      filter_upwards [hmem] with y hy
      obtain ⟨s, hs⟩ := hy
      rw [← hs]
      exact hz s
    simpa using derivativeOfConstant h hc v
  · rcases hx with hi | hr
    · exact Or.inl hi
    · refine Or.inr ⟨hr x, ?_⟩
      intro v i
      have hc : (fun y => (G y (.inl i)).im) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        filter_upwards [hmem] with y hy
        obtain ⟨s, hs⟩ := hy
        rw [← hs]
        exact hr s i
      simpa using derivativeOfConstant (him i) hc v
