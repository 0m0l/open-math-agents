import OMAStatements.S_mo_299381

/-!
# Hyperbolic splittings for flows

Source: MathOverflow 299381, answer 304516.
https://mathoverflow.net/a/304516
The proof uses the derivative cocycle and compactness of the invariant set.
-/

open Filter Set Topology
open OMA.S_mo_299381

namespace OMA

private theorem timeDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ × E → E) (hΦ : Differentiable ℝ Φ) (t : ℝ) (x : E) :
    HasDerivAt (fun s : ℝ => Φ (s, x)) (fderiv ℝ Φ (t, x) (1, 0)) t := by
  exact (hΦ (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private theorem spaceDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ × E → E) (hΦ : Differentiable ℝ Φ) (t : ℝ) (x : E) :
    HasFDerivAt (fun y : E => Φ (t, y))
      ((fderiv ℝ Φ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
  exact (hΦ (t, x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))

private theorem continuous_flowVec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ × E → E) (hΦ : ContDiff ℝ 1 Φ) :
    Continuous (flowVec Φ) := by
  have h x := (timeDerivative Φ (hΦ.differentiable (by norm_num)) 0 x).deriv
  show Continuous (fun x => deriv (fun t => Φ (t, x)) 0)
  simp_rw [h]
  exact ((hΦ.continuous_fderiv one_ne_zero).comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const

private theorem continuous_flowDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ × E → E) (hΦ : ContDiff ℝ 1 Φ) (t : ℝ) :
    Continuous (flowDeriv Φ t) := by
  have h x := (spaceDerivative Φ (hΦ.differentiable (by norm_num)) t x).fderiv
  show Continuous (fun x => fderiv ℝ (fun y => Φ (t, y)) x)
  simp_rw [h]
  exact ((hΦ.continuous_fderiv one_ne_zero).comp
    (continuous_const.prodMk continuous_id)).clm_comp continuous_const

private theorem hasFDerivAt_flowDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ × E → E) (hΦ : Differentiable ℝ Φ) (t : ℝ) (x : E) :
    HasFDerivAt (fun y : E => Φ (t, y)) (flowDeriv Φ t x) x := by
  rw [flowDeriv, (spaceDerivative Φ hΦ t x).fderiv]
  exact spaceDerivative Φ hΦ t x

private theorem flowDeriv_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ × E → E) (hzero : ∀ x, Φ (0, x) = x) (x : E) :
    flowDeriv Φ 0 x = ContinuousLinearMap.id ℝ E := by
  simp [flowDeriv, hzero]

private theorem flowDeriv_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ × E → E) (hΦ : Differentiable ℝ Φ)
    (hadd : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x))) (s t : ℝ) (x : E) :
    flowDeriv Φ (s + t) x =
      (flowDeriv Φ s (Φ (t, x))).comp (flowDeriv Φ t x) := by
  have h := (hasFDerivAt_flowDeriv Φ hΦ s (Φ (t, x))).comp x
    (hasFDerivAt_flowDeriv Φ hΦ t x)
  simpa only [flowDeriv, Function.comp_def, ← hadd] using h.fderiv

private theorem flowDeriv_flowVec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ × E → E) (hΦ : Differentiable ℝ Φ)
    (hzero : ∀ x, Φ (0, x) = x)
    (hadd : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x))) (t : ℝ) (x : E) :
    flowDeriv Φ t x (flowVec Φ x) = flowVec Φ (Φ (t, x)) := by
  have ht := timeDerivative Φ hΦ 0 x
  have ht' : HasDerivAt (fun s : ℝ => Φ (s, x)) (flowVec Φ x) 0 := by
    rw [flowVec, ht.deriv]
    exact ht
  have hx : HasFDerivAt (fun y => Φ (t, y)) (flowDeriv Φ t x) (Φ (0, x)) := by
    rw [hzero]
    exact hasFDerivAt_flowDeriv Φ hΦ t x
  have hd := hx.comp_hasDerivAt 0 ht'
  have hf : (fun s : ℝ => Φ (t, Φ (s, x))) = fun s : ℝ => Φ (s, Φ (t, x)) := by
    funext s
    rw [← hadd, ← hadd, add_comm]
  change HasDerivAt (fun s : ℝ => Φ (t, Φ (s, x)))
    (flowDeriv Φ t x (flowVec Φ x)) 0 at hd
  rw [hf] at hd
  exact hd.deriv.symm

private theorem flowDeriv_leftInverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ × E → E) (hΦ : Differentiable ℝ Φ)
    (hzero : ∀ x, Φ (0, x) = x)
    (hadd : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x))) (t : ℝ) (x v : E) :
    flowDeriv Φ (-t) (Φ (t, x)) (flowDeriv Φ t x v) = v := by
  have h := congrArg (fun f : E →L[ℝ] E => f v) (flowDeriv_add Φ hΦ hadd (-t) t x)
  simpa [flowDeriv_zero Φ hzero] using h.symm



section Decay

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exponentialDecay (C lam : ℝ) (hl : 0 < lam) :
    Tendsto (fun t : ℝ => C * Real.exp (-lam * t)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hl).2 tendsto_id
  have hneg : Tendsto (fun t : ℝ => -lam * t) atTop atBot := by
    simp only [neg_mul]
    exact tendsto_neg_atTop_atBot.comp hmul
  simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp hneg).const_mul C

private theorem expanding_eq_zero (D : ℝ → E →L[ℝ] E) (k : ℝ → ℝ)
    (hk : Tendsto k atTop (𝓝 0)) (hk0 : ∀ t, 0 ≤ t → 0 ≤ k t)
    (c s u v : E) (hv : v = c + s + u) (Mc Ms Mv : ℝ)
    (hMc : ∀ t, 0 ≤ t → ‖D t c‖ ≤ Mc)
    (hMs : ∀ t, 0 ≤ t → ‖D t s‖ ≤ Ms)
    (hMv : ∀ t, 0 ≤ t → ‖D t v‖ ≤ Mv)
    (hu : ∀ t, 0 ≤ t → ‖u‖ ≤ k t * ‖D t u‖) :
    u = 0 := by
  have hlim : Tendsto (fun t => k t * (Mv + Mc + Ms)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hk.mul_const (Mv + Mc + Ms)
  have hle : ‖u‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim <| by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hD : D t u = D t v - D t c - D t s := by
      rw [hv, map_add, map_add]
      abel
    calc
      ‖u‖ ≤ k t * ‖D t u‖ := hu t ht
      _ ≤ k t * (Mv + Mc + Ms) := by
        apply mul_le_mul_of_nonneg_left _ (hk0 t ht)
        rw [hD]
        calc
          ‖D t v - D t c - D t s‖ ≤ ‖D t v - D t c‖ + ‖D t s‖ :=
            norm_sub_le _ _
          _ ≤ (‖D t v‖ + ‖D t c‖) + ‖D t s‖ :=
            add_le_add_left (norm_sub_le _ _) _
          _ ≤ (Mv + Mc) + Ms := add_le_add (add_le_add (hMv t ht) (hMc t ht)) (hMs t ht)
  exact norm_le_zero_iff.mp hle

private theorem decaying_eq_stable (D : ℝ → E →L[ℝ] E) (k : ℝ → ℝ)
    (hk : Tendsto k atTop (𝓝 0)) (hk0 : ∀ t, 0 ≤ t → 0 ≤ k t)
    (K : ℝ) (hK : ∀ t, 0 ≤ t → k t ≤ K)
    (c s u v : E) (hv : v = c + s + u) (Mc δ : ℝ)
    (hMc : ∀ t, 0 ≤ t → ‖D t c‖ ≤ Mc)
    (hδ : ∀ t, 0 ≤ t → δ ≤ ‖D t c‖) (hcenter : δ ≤ 0 → c = 0)
    (hs : ∀ t, 0 ≤ t → ‖D t s‖ ≤ k t * ‖s‖)
    (hu : ∀ t, 0 ≤ t → ‖u‖ ≤ k t * ‖D t u‖)
    (hv' : ∀ t, 0 ≤ t → ‖D t v‖ ≤ k t * ‖v‖) :
    v = s := by
  have hzero := expanding_eq_zero D k hk hk0 c s u v hv Mc (K * ‖s‖) (K * ‖v‖)
    hMc (fun t ht => (hs t ht).trans (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _)))
    (fun t ht => (hv' t ht).trans (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _))) hu
  have hlim : Tendsto (fun t => k t * (‖v‖ + ‖s‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hk.mul_const (‖v‖ + ‖s‖)
  have hδ' : δ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim <| by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hD : D t c = D t v - D t s := by
      simp [hv, hzero]
    calc
      δ ≤ ‖D t c‖ := hδ t ht
      _ ≤ ‖D t v‖ + ‖D t s‖ := by rw [hD]; exact norm_sub_le _ _
      _ ≤ k t * ‖v‖ + k t * ‖s‖ := add_le_add (hv' t ht) (hs t ht)
      _ = k t * (‖v‖ + ‖s‖) := (mul_add _ _ _).symm
  rw [hv, hcenter hδ', hzero, zero_add, add_zero]

end Decay


section Submodules

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def sumTriple (v : E × E × E) : E := v.1 + v.2.1 + v.2.2

omit [FiniteDimensional ℝ E] in
private theorem sumTriple_eq_zero {A B C : Submodule ℝ E}
    (hA : Disjoint A (B ⊔ C)) (hBC : Disjoint B C) (v : E × E × E)
    (ha : v.1 ∈ A) (hb : v.2.1 ∈ B) (hc : v.2.2 ∈ C) (h : sumTriple v = 0) :
    v = 0 := by
  have ha' : v.1 = -(v.2.1 + v.2.2) := by
    unfold sumTriple at h
    exact eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using h)
  have hzeroA : v.1 = 0 := (Submodule.disjoint_def.mp hA) v.1 ha
    (by rw [ha']; exact (B ⊔ C).neg_mem (Submodule.mem_sup.mpr ⟨v.2.1, hb, v.2.2, hc, rfl⟩))
  have hb' : v.2.1 = -v.2.2 := by
    apply eq_neg_of_add_eq_zero_left
    simpa [sumTriple, hzeroA] using h
  have hzeroB : v.2.1 = 0 := (Submodule.disjoint_def.mp hBC) v.2.1 hb
    (by rw [hb']; exact C.neg_mem hc)
  have hzeroC : v.2.2 = 0 := by simpa [sumTriple, hzeroA, hzeroB] using h
  exact Prod.ext hzeroA (Prod.ext hzeroB hzeroC)

private def sumSubmoduleMap (A B C : Submodule ℝ E) : A × B × C →ₗ[ℝ] E where
  toFun v := (v.1 : E) + v.2.1 + v.2.2
  map_add' v w := by
    change (v.1 : E) + w.1 + ((v.2.1 : E) + w.2.1) + ((v.2.2 : E) + w.2.2) =
      (v.1 : E) + v.2.1 + v.2.2 + ((w.1 : E) + w.2.1 + w.2.2)
    abel
  map_smul' a v := by
    change a • (v.1 : E) + a • (v.2.1 : E) + a • (v.2.2 : E) =
      a • ((v.1 : E) + v.2.1 + v.2.2)
    simp only [smul_add]

private def embedSubmoduleTriple (A B C : Submodule ℝ E) : A × B × C →ₗ[ℝ] E × E × E where
  toFun v := (v.1, v.2.1, v.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ E] in
private theorem sumSubmoduleMap_bijective {A B C : Submodule ℝ E}
    (hTop : (A ⊔ B) ⊔ C = ⊤) (hA : Disjoint A (B ⊔ C)) (hBC : Disjoint B C) :
    Function.Bijective (sumSubmoduleMap A B C) := by
  constructor
  · intro a b h
    have hsub : sumSubmoduleMap A B C (a - b) = 0 := by simp [h]
    have hzero := sumTriple_eq_zero hA hBC
      (((a - b).1 : E), ((a - b).2.1 : E), ((a - b).2.2 : E))
      (a - b).1.property (a - b).2.1.property (a - b).2.2.property hsub
    have ha := congrArg Prod.fst hzero
    have hb := congrArg (fun w : E × E × E => w.2.1) hzero
    have hc := congrArg (fun w : E × E × E => w.2.2) hzero
    exact sub_eq_zero.mp
      (Prod.ext (Subtype.ext ha) (Prod.ext (Subtype.ext hb) (Subtype.ext hc)))
  · intro x
    have hx : x ∈ (A ⊔ B) ⊔ C := by simp [hTop]
    obtain ⟨y, hy, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩), rfl⟩

private noncomputable def tripleProjection (A B C : Submodule ℝ E)
    (hTop : (A ⊔ B) ⊔ C = ⊤) (hA : Disjoint A (B ⊔ C)) (hBC : Disjoint B C) :
    E →L[ℝ] E × E × E :=
  LinearMap.toContinuousLinearMap ((embedSubmoduleTriple A B C).comp
    (LinearEquiv.ofBijective (sumSubmoduleMap A B C) (sumSubmoduleMap_bijective hTop hA hBC)).symm.toLinearMap)

private theorem tripleProjection_spec (A B C : Submodule ℝ E)
    (hTop : (A ⊔ B) ⊔ C = ⊤) (hA : Disjoint A (B ⊔ C)) (hBC : Disjoint B C)
    (v : E) :
    let w := tripleProjection A B C hTop hA hBC v
    w.1 ∈ A ∧ w.2.1 ∈ B ∧ w.2.2 ∈ C ∧ sumTriple w = v := by
  let f := LinearEquiv.ofBijective (sumSubmoduleMap A B C) (sumSubmoduleMap_bijective hTop hA hBC)
  exact ⟨(f.symm v).1.property, (f.symm v).2.1.property, (f.symm v).2.2.property, f.apply_symm_apply v⟩

omit [FiniteDimensional ℝ E] in
private theorem sumTriple_eq_of_eq {A B C : Submodule ℝ E}
    (hA : Disjoint A (B ⊔ C)) (hBC : Disjoint B C) (v w : E × E × E)
    (hv : v.1 ∈ A ∧ v.2.1 ∈ B ∧ v.2.2 ∈ C)
    (hw : w.1 ∈ A ∧ w.2.1 ∈ B ∧ w.2.2 ∈ C) (h : sumTriple v = sumTriple w) :
    v = w := by
  apply sub_eq_zero.mp
  apply sumTriple_eq_zero hA hBC (v - w)
  · exact A.sub_mem hv.1 hw.1
  · exact B.sub_mem hv.2.1 hw.2.1
  · exact C.sub_mem hv.2.2 hw.2.2
  · change v.1 - w.1 + (v.2.1 - w.2.1) + (v.2.2 - w.2.2) = 0
    rw [show v.1 - w.1 + (v.2.1 - w.2.1) + (v.2.2 - w.2.2) =
      sumTriple v - sumTriple w by unfold sumTriple; abel, h, sub_self]

end Submodules

section ContinuousSplitting

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X]

private theorem continuous_of_compact_closed_graph {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (f : X → Y) (hf : IsClosed {p : X × Y | p.2 = f p.1}) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have he : f ⁻¹' s = Prod.fst '' ({p : X × Y | p.2 = f p.1} ∩ Prod.snd ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩
    · rintro ⟨⟨y, z⟩, ⟨hz, hs'⟩, rfl⟩
      change z = f y at hz
      exact hz ▸ hs'
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hf.inter (hs.preimage continuous_snd))

private theorem continuous_tripleProjection [CompactSpace X]
    (A B C : X → Submodule ℝ E)
    (hTop : ∀ x, (A x ⊔ B x) ⊔ C x = ⊤)
    (hA : ∀ x, Disjoint (A x) (B x ⊔ C x))
    (hBC : ∀ x, Disjoint (B x) (C x))
    (hclosed : IsClosed {p : X × (E × E × E) |
      p.2.1 ∈ A p.1 ∧ p.2.2.1 ∈ B p.1 ∧ p.2.2.2 ∈ C p.1}) :
    Continuous (fun x => tripleProjection (A x) (B x) (C x) (hTop x) (hA x) (hBC x)) := by
  let F : Set (X × (E × E × E)) :=
    {p | p.2.1 ∈ A p.1 ∧ p.2.2.1 ∈ B p.1 ∧ p.2.2.2 ∈ C p.1}
  let K : Set (X × (E × E × E)) := {p | p ∈ F ∧ ‖p.2‖ = 1}
  have hKclosed : IsClosed K := hclosed.inter (isClosed_eq continuous_snd.norm continuous_const)
  have hK : IsCompact K :=
    (isCompact_univ.prod (isCompact_sphere (0 : E × E × E) 1)).of_isClosed_subset hKclosed <| by
      intro p hp
      exact ⟨mem_univ _, by simpa [Metric.mem_sphere, dist_zero_right] using hp.2⟩
  have hpos (p : X × (E × E × E)) (hp : p ∈ K) : 0 < ‖sumTriple p.2‖ := by
    refine norm_pos_iff.mpr ?_
    intro hz
    have hzero := sumTriple_eq_zero (hA p.1) (hBC p.1) p.2 hp.1.1 hp.1.2.1 hp.1.2.2 hz
    simpa [hzero] using hp.2
  have hcont : Continuous (fun p : X × (E × E × E) => ‖sumTriple p.2‖) :=
    ((continuous_snd.fst.add continuous_snd.snd.fst).add continuous_snd.snd.snd).norm
  obtain ⟨ε, hε, hbound⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ K, ε ≤ ‖sumTriple p.2‖ := by
    by_cases hne : K.Nonempty
    · obtain ⟨p, hp, hm⟩ := hK.exists_isMinOn hne hcont.continuousOn
      exact ⟨_, hpos p hp, fun q hq => hm hq⟩
    · exact ⟨1, zero_lt_one, fun p hp => (hne ⟨p, hp⟩).elim⟩
  have hlower (x : X) (w : E × E × E) (hw : (x, w) ∈ F) :
      ε * ‖w‖ ≤ ‖sumTriple w‖ := by
    by_cases hz : w = 0
    · simp [hz, sumTriple]
    have hn : 0 < ‖w‖ := norm_pos_iff.mpr hz
    let w' : E × E × E := ‖w‖⁻¹ • w
    have hw' : (x, w') ∈ K := by
      refine ⟨⟨(A x).smul_mem _ hw.1, (B x).smul_mem _ hw.2.1,
        (C x).smul_mem _ hw.2.2⟩, ?_⟩
      change ‖‖w‖⁻¹ • w‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
    have hsum : sumTriple w' = ‖w‖⁻¹ • sumTriple w := by
      change ‖w‖⁻¹ • w.1 + ‖w‖⁻¹ • w.2.1 + ‖w‖⁻¹ • w.2.2 = _
      simp only [sumTriple, smul_add]
    apply (le_div_iff₀ hn).1
    simpa only [hsum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le),
      div_eq_inv_mul] using hbound (x, w') hw'
  let p : X → E →L[ℝ] E × E × E :=
    fun x => tripleProjection (A x) (B x) (C x) (hTop x) (hA x) (hBC x)
  have hspec (x : X) (v : E) : (x, p x v) ∈ F ∧ sumTriple (p x v) = v := by
    obtain ⟨ha, hb, hc, hs⟩ := tripleProjection_spec (A x) (B x) (C x) (hTop x) (hA x) (hBC x) v
    exact ⟨⟨ha, hb, hc⟩, hs⟩
  have hpbound (x : X) : ‖p x‖ ≤ ε⁻¹ := by
    refine (p x).opNorm_le_bound (by positivity) fun v => ?_
    have h := hlower x (p x v) (hspec x v).1
    rw [(hspec x v).2] at h
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hε).2 (by rwa [mul_comm])
  let S := Metric.closedBall (0 : E →L[ℝ] E × E × E) ε⁻¹
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let pb : X → S := fun x => ⟨p x, by simpa [S, Metric.mem_closedBall, dist_zero_right] using hpbound x⟩
  have hgEq : {q : X × S | q.2 = pb q.1} =
      ⋂ v : E, {q : X × S | (q.1, q.2.1 v) ∈ F ∧ sumTriple (q.2.1 v) = v} := by
    ext q
    rw [mem_iInter]
    change (q.2 = pb q.1) ↔ _
    constructor
    · intro he v
      change (q.1, q.2.1 v) ∈ F ∧ sumTriple (q.2.1 v) = v
      rw [he]
      exact hspec q.1 v
    · intro hh
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro v
      obtain ⟨hm, hs⟩ := hh v
      exact sumTriple_eq_of_eq (hA q.1) (hBC q.1) _ _ hm (hspec q.1 v).1
        (hs.trans (hspec q.1 v).2.symm)
  have hg : IsClosed {q : X × S | q.2 = pb q.1} := by
    rw [hgEq]
    refine isClosed_iInter fun v => ?_
    have hEval : Continuous (fun q : X × S => q.2.1 v) :=
      (continuous_subtype_val.comp continuous_snd).clm_apply continuous_const
    exact (hclosed.preimage (continuous_fst.prodMk hEval)).inter
      (isClosed_eq ((hEval.fst.add hEval.snd.fst).add hEval.snd.snd) continuous_const)
  exact continuous_subtype_val.comp (continuous_of_compact_closed_graph pb hg)

omit [FiniteDimensional ℝ E] in
private theorem finrank_le_of_close (A B : Submodule ℝ E)
    [Module.Finite ℝ B]
    (P Q : E →L[ℝ] E) (hP : ∀ v ∈ A, P v = v) (hQ : ∀ v, Q v ∈ B)
    (hclose : ‖P - Q‖ < 1) : Module.finrank ℝ A ≤ Module.finrank ℝ B := by
  let f : A →ₗ[ℝ] B := (Q.toLinearMap.comp A.subtype).codRestrict B fun v => hQ v
  apply f.finrank_le_finrank_of_injective
  intro a b hab
  apply sub_eq_zero.mp
  have hf : f (a - b) = 0 := by simp [hab]
  have hq : Q (a - b : A) = 0 := congrArg Subtype.val hf
  have hp : P (a - b : A) = (a - b : A) := hP _ (a - b).property
  have h : ‖((a - b : A) : E)‖ ≤ ‖P - Q‖ * ‖((a - b : A) : E)‖ := by
    simpa only [sub_apply, hq, hp, sub_zero] using (P - Q).le_opNorm (a - b : A)
  have hn : ‖((a - b : A) : E)‖ = 0 := by
    by_contra! hne
    have hnorm : 0 < ‖((a - b : A) : E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    exact (not_lt_of_ge h) (by simpa using mul_lt_mul_of_pos_right hclose hnorm)
  exact Subtype.ext (norm_eq_zero.mp hn)

private theorem locallyConstant_finrank_of_projection (A : X → Submodule ℝ E)
    (P : X → E →L[ℝ] E) (hcont : Continuous P)
    (hmem : ∀ x v, P x v ∈ A x) (hfix : ∀ x v, v ∈ A x → P x v = v) :
    IsLocallyConstant (fun x => Module.finrank ℝ (A x)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have hball := (Metric.tendsto_nhds.mp (hcont.continuousAt (x := x))) 1 zero_lt_one
  filter_upwards [hball] with y hy
  rw [dist_eq_norm] at hy
  have hy' : ‖P x - P y‖ < 1 := by rw [norm_sub_rev]; exact hy
  exact le_antisymm
    (finrank_le_of_close (A y) (A x) (P y) (P x) (hfix y) (hmem x) hy)
    (finrank_le_of_close (A x) (A y) (P x) (P y) (hfix x) (hmem y) hy')

end ContinuousSplitting



section ClosedGraphs

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X]

open scoped RealInnerProductSpace

private theorem isClosed_span_line_graph (f : X → E) (hf : Continuous f)
    (hnz : ∀ x, f x ≠ 0) :
    IsClosed {p : X × E | p.2 ∈ Submodule.span ℝ {f p.1}} := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp)).toContinuousLinearEquiv
  let u (p : X × E) := e (f p.1)
  let v (p : X × E) := e p.2
  let a (p : X × E) : ℝ := inner ℝ (u p) (v p) / ‖u p‖ ^ 2
  have hu : Continuous u := e.continuous.comp (hf.comp continuous_fst)
  have hv : Continuous v := e.continuous.comp continuous_snd
  have hu0 p : u p ≠ 0 := by simpa [u] using hnz p.1
  have hden p : ‖u p‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (hu0 p))
  have ha : Continuous a := (hu.inner hv).div (hu.norm.pow 2) hden
  have heq : {p : X × E | p.2 ∈ Submodule.span ℝ {f p.1}} =
      {p : X × E | a p • f p.1 = p.2} := by
    ext p
    change (p.2 ∈ Submodule.span ℝ {f p.1}) ↔ a p • f p.1 = p.2
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨b, hb⟩
      have hp : v p = b • u p := by
        change e p.2 = b • e (f p.1)
        rw [← hb, e.map_smul]
      have hEq : a p = b := by
        change inner ℝ (u p) (v p) / ‖u p‖ ^ 2 = b
        rw [hp, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ (hden p)]
      rwa [hEq]
    · exact fun h => ⟨_, h⟩
  rw [heq]
  exact isClosed_eq (ha.smul (hf.comp continuous_fst)) continuous_snd

omit [FiniteDimensional ℝ E] in
private theorem isClosed_decay_graph (D : ℝ → X → E →L[ℝ] E)
    (hD : ∀ t, Continuous (D t)) (k : ℝ → ℝ) :
    IsClosed {p : X × E | ∀ t, 0 ≤ t → ‖D t p.1 p.2‖ ≤ k t * ‖p.2‖} := by
  have heq : {p : X × E | ∀ t, 0 ≤ t → ‖D t p.1 p.2‖ ≤ k t * ‖p.2‖} =
      ⋂ t : Set.Ici (0 : ℝ), {p : X × E | ‖D t p.1 p.2‖ ≤ k t * ‖p.2‖} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, Subtype.forall, mem_Ici]
  rw [heq]
  refine isClosed_iInter fun t => ?_
  exact isClosed_le (((hD t).comp continuous_fst).clm_apply continuous_snd).norm
    (continuous_const.mul continuous_snd.norm)

end ClosedGraphs

/-- In a compact invariant set, the nonzero generating vector has uniform lower and upper bounds. -/
private theorem flowVec_bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ × E → E) (hΦ : ContDiff ℝ 1 Φ) (Λ : Set E) (hΛ : IsCompact Λ)
    (hnz : ∀ x ∈ Λ, flowVec Φ x ≠ 0) :
    ∃ m M : ℝ, 0 < m ∧ (∀ x ∈ Λ, m ≤ ‖flowVec Φ x‖ ∧ ‖flowVec Φ x‖ ≤ M) := by
  by_cases hne : Λ.Nonempty
  · have hcont := (continuous_flowVec Φ hΦ).norm.continuousOn (s := Λ)
    obtain ⟨a, ha, haMin⟩ := hΛ.exists_isMinOn hne hcont
    obtain ⟨b, hb, hbMax⟩ := hΛ.exists_isMaxOn hne hcont
    exact ⟨_, _, norm_pos_iff.mpr (hnz a ha), fun x hx => ⟨haMin hx, hbMax hx⟩⟩
  · exact ⟨1, 1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩

/--
A vector is stable precisely when its forward derivative satisfies the decay estimate.
The backward criterion characterizes the unstable subspace. Expansion eliminates the opposite
component, and the uniform positive lower bound for the generating vector eliminates the
flow direction.
-/
private theorem decay_characterizes_subspaces
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : ℝ × E → E) (Λ : Set E) (Es Eu : E → Submodule ℝ E) (C lam : ℝ)
    (hΦ : ContDiff ℝ 1 Φ)
    (hzero : ∀ x, Φ (0, x) = x)
    (hadd : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x)))
    (hΛ : IsCompact Λ) (hinv : ∀ t : ℝ, ∀ x ∈ Λ, Φ (t, x) ∈ Λ)
    (hnz : ∀ x ∈ Λ, flowVec Φ x ≠ 0)
    (hTop : ∀ x ∈ Λ, (Submodule.span ℝ {flowVec Φ x} ⊔ Es x) ⊔ Eu x = ⊤)
    (hCen : ∀ x ∈ Λ, Disjoint (Submodule.span ℝ {flowVec Φ x}) (Es x ⊔ Eu x))
    (hSplit : ∀ x ∈ Λ, Disjoint (Es x) (Eu x))
    (hsinv : ∀ t : ℝ, ∀ x ∈ Λ, ∀ v ∈ Es x, flowDeriv Φ t x v ∈ Es (Φ (t, x)))
    (huinv : ∀ t : ℝ, ∀ x ∈ Λ, ∀ v ∈ Eu x, flowDeriv Φ t x v ∈ Eu (Φ (t, x)))
    (hC : 0 < C) (hlam : 0 < lam)
    (hs : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Es x,
      ‖flowDeriv Φ t x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖)
    (hu : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Eu x,
      ‖flowDeriv Φ (-t) x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖) :
    ∀ x ∈ Λ, ∀ v : E,
      (v ∈ Es x ↔ ∀ t : ℝ, 0 ≤ t → ‖flowDeriv Φ t x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖) ∧
      (v ∈ Eu x ↔ ∀ t : ℝ, 0 ≤ t → ‖flowDeriv Φ (-t) x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖) := by
  obtain ⟨m, M, hm, hM⟩ := flowVec_bounds Φ hΦ Λ hΛ hnz
  have hd := hΦ.differentiable (by norm_num)
  let k (t : ℝ) := C * Real.exp (-lam * t)
  have hk : Tendsto k atTop (𝓝 0) := exponentialDecay C lam hlam
  have hk0 (t : ℝ) (_ : 0 ≤ t) : 0 ≤ k t := mul_nonneg hC.le (Real.exp_pos _).le
  have hkC (t : ℝ) (ht : 0 ≤ t) : k t ≤ C := by
    have he : Real.exp (-lam * t) ≤ 1 :=
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ht))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he hC.le
  intro x hx v
  let A := Submodule.span ℝ {flowVec Φ x}
  let w := tripleProjection A (Es x) (Eu x) (hTop x hx) (hCen x hx) (hSplit x hx) v
  let c := w.1
  let s := w.2.1
  let u := w.2.2
  have hw : c ∈ A ∧ s ∈ Es x ∧ u ∈ Eu x ∧ c + s + u = v :=
    tripleProjection_spec A (Es x) (Eu x) (hTop x hx) (hCen x hx) (hSplit x hx) v
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw.1
  have hc (t : ℝ) : ‖flowDeriv Φ t x c‖ = ‖a‖ * ‖flowVec Φ (Φ (t, x))‖ := by
    rw [← ha, map_smul, flowDeriv_flowVec Φ hd hzero hadd, norm_smul]
  have hcU (t : ℝ) : ‖flowDeriv Φ t x c‖ ≤ ‖a‖ * M := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (hM _ (hinv t x hx)).2 (norm_nonneg _)
  have hcL (t : ℝ) : ‖a‖ * m ≤ ‖flowDeriv Φ t x c‖ := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (hM _ (hinv t x hx)).1 (norm_nonneg _)
  have hcz (h : ‖a‖ * m ≤ 0) : c = 0 := by
    have ha0 : a = 0 := by
      by_contra hh
      exact (not_lt_of_ge h) (mul_pos (norm_pos_iff.mpr hh) hm)
    rw [← ha, ha0, zero_smul]
  have hsu (t : ℝ) (ht : 0 ≤ t) : ‖u‖ ≤ k t * ‖flowDeriv Φ t x u‖ := by
    have h := hu (Φ (t, x)) (hinv t x hx) t ht _ (huinv t x hx u hw.2.2.1)
    simpa only [k, flowDeriv_leftInverse Φ hd hzero hadd] using h
  have hus (t : ℝ) (ht : 0 ≤ t) : ‖s‖ ≤ k t * ‖flowDeriv Φ (-t) x s‖ := by
    have h := hs (Φ (-t, x)) (hinv (-t) x hx) t ht _ (hsinv (-t) x hx s hw.2.1)
    have hrev := flowDeriv_leftInverse Φ hd hzero hadd (-t) x s
    rw [neg_neg] at hrev
    simpa only [k, hrev] using h
  constructor
  · refine ⟨fun hv t ht => hs x hx t ht v hv, fun hv => ?_⟩
    have hvS := decaying_eq_stable (fun t => flowDeriv Φ t x) k hk hk0 C hkC
      c s u v hw.2.2.2.symm _ _ (fun t _ => hcU t) (fun t _ => hcL t) hcz
      (fun t ht => hs x hx t ht s hw.2.1) hsu hv
    exact hvS ▸ hw.2.1
  · refine ⟨fun hv t ht => hu x hx t ht v hv, fun hv => ?_⟩
    have hswap : v = c + u + s := by rw [hw.2.2.2.symm, add_right_comm]
    have hvU := decaying_eq_stable (fun t => flowDeriv Φ (-t) x) k hk hk0 C hkC
      c u s v hswap _ _ (fun t _ => hcU (-t)) (fun t _ => hcL (-t)) hcz
      (fun t ht => hu x hx t ht u hw.2.2.1) hus hv
    exact hvU ▸ hw.2.2.1


private theorem projections_and_rank_of_closed {X : Type} [TopologicalSpace X] [CompactSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A B D : X → Submodule ℝ E)
    (htop : ∀ x, (A x ⊔ B x) ⊔ D x = ⊤)
    (hA : ∀ x, Disjoint (A x) (B x ⊔ D x))
    (hBD : ∀ x, Disjoint (B x) (D x))
    (hclosed : IsClosed {p : X × (E × E × E) |
      p.2.1 ∈ A p.1 ∧ p.2.2.1 ∈ B p.1 ∧ p.2.2.2 ∈ D p.1}) :
    (∃ (π0 πs πu : X → E →L[ℝ] E),
      Continuous π0 ∧ Continuous πs ∧ Continuous πu ∧
      ∀ (x : X) (v : E), π0 x v ∈ A x ∧ πs x v ∈ B x ∧ πu x v ∈ D x ∧
        π0 x v + πs x v + πu x v = v) ∧
      IsLocallyConstant (fun x : X => Module.finrank ℝ (B x)) ∧
      IsLocallyConstant (fun x : X => Module.finrank ℝ (D x)) := by
  let p (x : X) := tripleProjection (A x) (B x) (D x) (htop x) (hA x) (hBD x)
  have hp : Continuous p := continuous_tripleProjection A B D htop hA hBD hclosed
  let pr0 : (E × E × E) →L[ℝ] E := ContinuousLinearMap.fst ℝ E (E × E)
  let prs : (E × E × E) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  let pru : (E × E × E) →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  let π0 (x : X) := pr0.comp (p x)
  let πs (x : X) := prs.comp (p x)
  let πu (x : X) := pru.comp (p x)
  have hπ0 : Continuous π0 := continuous_const.clm_comp hp
  have hπs : Continuous πs := continuous_const.clm_comp hp
  have hπu : Continuous πu := continuous_const.clm_comp hp
  have hspec (x : X) (v : E) :
      π0 x v ∈ A x ∧ πs x v ∈ B x ∧ πu x v ∈ D x ∧ π0 x v + πs x v + πu x v = v :=
    tripleProjection_spec (A x) (B x) (D x) (htop x) (hA x) (hBD x) v
  refine ⟨⟨π0, πs, πu, hπ0, hπs, hπu, hspec⟩, ?_, ?_⟩
  · refine locallyConstant_finrank_of_projection B πs hπs (fun x v => (hspec x v).2.1) ?_
    intro x v hv
    have hsum : sumTriple (p x v) = v := (hspec x v).2.2.2
    have h : p x v = (0, v, 0) :=
      sumTriple_eq_of_eq (hA x) (hBD x) _ _ ⟨(hspec x v).1, (hspec x v).2.1, (hspec x v).2.2.1⟩
        ⟨(A x).zero_mem, hv, (D x).zero_mem⟩ (by simpa [sumTriple] using hsum)
    exact congrArg (fun z : E × E × E => z.2.1) h
  · refine locallyConstant_finrank_of_projection D πu hπu (fun x v => (hspec x v).2.2.1) ?_
    intro x v hv
    have hsum : sumTriple (p x v) = v := (hspec x v).2.2.2
    have h : p x v = (0, 0, v) :=
      sumTriple_eq_of_eq (hA x) (hBD x) _ _ ⟨(hspec x v).1, (hspec x v).2.1, (hspec x v).2.2.1⟩
        ⟨(A x).zero_mem, (B x).zero_mem, hv⟩ (by simpa [sumTriple] using hsum)
    exact congrArg (fun z : E × E × E => z.2.2) h

end OMA

open OMA

/--
The derivative transports the flow direction and has inverse given by reversing time.
The uniform estimates give closed graphs for all three subspaces of the splitting.
Compactness and uniqueness then give continuity of the projections. Projections less than
one apart in operator norm induce injections between their ranges in both directions.
-/
theorem OMA.solution : type_of% @OMA.S_mo_299381.main := by
  intro E _ _ _ Φ Λ Es Eu C lam hΦ hzero hadd hΛ hinv hnz hTop hCen hSplit hsinv huinv hC hlam hs hu
  have : CompactSpace Λ := isCompact_iff_compactSpace.mp hΛ
  let A (x : Λ) : Submodule ℝ E := Submodule.span ℝ {flowVec Φ x}
  let B (x : Λ) := Es x
  let D (x : Λ) := Eu x
  have htop (x : Λ) : (A x ⊔ B x) ⊔ D x = ⊤ := hTop x x.property
  have hA (x : Λ) : Disjoint (A x) (B x ⊔ D x) := hCen x x.property
  have hBD (x : Λ) : Disjoint (B x) (D x) := hSplit x x.property
  let k (t : ℝ) := C * Real.exp (-lam * t)
  have hchars := decay_characterizes_subspaces Φ Λ Es Eu C lam hΦ hzero hadd hΛ hinv hnz
    hTop hCen hSplit hsinv huinv hC hlam hs hu
  have hCenterClosed : IsClosed {p : Λ × E | p.2 ∈ A p.1} :=
    isClosed_span_line_graph (E := E) (X := Λ) (fun x => flowVec Φ x.1) ((continuous_flowVec Φ hΦ).comp continuous_subtype_val)
      (fun x => hnz x x.property)
  have hBClosed : IsClosed {p : Λ × E | p.2 ∈ B p.1} := by
    have heq : {p : Λ × E | p.2 ∈ B p.1} =
        {p : Λ × E | ∀ t : ℝ, 0 ≤ t → ‖flowDeriv Φ t p.1 p.2‖ ≤ k t * ‖p.2‖} :=
      Set.ext fun p => (hchars p.1 p.1.property p.2).1
    rw [heq]
    exact isClosed_decay_graph (E := E) (X := Λ) (fun t x => flowDeriv Φ t x)
      (fun t => (continuous_flowDeriv Φ hΦ t).comp continuous_subtype_val) k
  have hDClosed : IsClosed {p : Λ × E | p.2 ∈ D p.1} := by
    have heq : {p : Λ × E | p.2 ∈ D p.1} =
        {p : Λ × E | ∀ t : ℝ, 0 ≤ t → ‖flowDeriv Φ (-t) p.1 p.2‖ ≤ k t * ‖p.2‖} :=
      Set.ext fun p => (hchars p.1 p.1.property p.2).2
    rw [heq]
    exact isClosed_decay_graph (E := E) (X := Λ) (fun t x => flowDeriv Φ (-t) x)
      (fun t => (continuous_flowDeriv Φ hΦ (-t)).comp continuous_subtype_val) k
  have hclosed : IsClosed {p : Λ × (E × E × E) |
      p.2.1 ∈ A p.1 ∧ p.2.2.1 ∈ B p.1 ∧ p.2.2.2 ∈ D p.1} :=
    (hCenterClosed.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      ((hBClosed.preimage (continuous_fst.prodMk continuous_snd.snd.fst)).inter
        (hDClosed.preimage (continuous_fst.prodMk continuous_snd.snd.snd)))
  exact projections_and_rank_of_closed A B D htop hA hBD hclosed
