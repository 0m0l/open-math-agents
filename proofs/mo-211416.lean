import OMAStatements.S_mo_211416

open OMA.S_mo_211416
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace OMA.P_mo_211416

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private lemma span_pair_rank_le (e x : E) :
    Module.finrank ℝ ((ℝ ∙ e) ⊔ (ℝ ∙ x) : Submodule ℝ E) ≤ 2 := by
  have single (y : E) : Module.finrank ℝ (ℝ ∙ y : Submodule ℝ E) ≤ 1 := by
    let f := LinearMap.toSpanSingleton ℝ E y
    calc
      Module.finrank ℝ (ℝ ∙ y : Submodule ℝ E) = Module.finrank ℝ f.range :=
        congrArg (fun U : Submodule ℝ E => Module.finrank ℝ U)
          (LinearMap.span_singleton_eq_range ℝ E y)
      _ ≤ Module.finrank ℝ ℝ := f.finrank_range_le
      _ = 1 := Module.finrank_self ℝ
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (add_le_add (single e) (single x))

private lemma enlarge {m : ℕ} (hm : m ≤ Module.finrank ℝ E) :
    ∀ W : Submodule ℝ E, Module.finrank ℝ W ≤ m →
      ∃ H : Submodule ℝ E, W ≤ H ∧ Module.finrank ℝ H = m := by
  induction m with
  | zero =>
    intro W hW
    exact ⟨W, le_rfl, Nat.le_zero.mp hW⟩
  | succ m ih =>
    intro W hW
    by_cases h : Module.finrank ℝ W = m + 1
    · exact ⟨W, le_rfl, h⟩
    obtain ⟨P, hWP, hP⟩ := ih (by omega) W (by omega)
    obtain ⟨v, hv⟩ := P.exists_of_finrank_lt (by omega)
    exact ⟨P ⊔ (ℝ ∙ v), hWP.trans le_sup_left, by
      rw [Submodule.finrank_sup_span_singleton (by simpa using hv 1 one_ne_zero), hP]⟩

private lemma exists_orthogonal_pair (hdim : Module.finrank ℝ E = 3) (e x : E) :
    ∃ v : E, v ≠ 0 ∧ inner ℝ v e = 0 ∧ inner ℝ v x = 0 := by
  let W : Submodule ℝ E := (ℝ ∙ e) ⊔ (ℝ ∙ x)
  have hW : Module.finrank ℝ W ≤ 2 := span_pair_rank_le e x
  have hdim' := W.finrank_add_finrank_orthogonal
  have hpos : 0 < Module.finrank ℝ Wᗮ := by omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have he : e ∈ W := Submodule.mem_sup_left (Submodule.mem_span_singleton_self e)
  have hx : x ∈ W := Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  exact ⟨v, fun h => hv (Subtype.ext h), W.inner_left_of_mem_orthogonal he v.property,
    W.inner_left_of_mem_orthogonal hx v.property⟩

omit [FiniteDimensional ℝ E] in
private lemma continuous_support_value {K : Set E} (hK : IsCompact K) :
    Continuous (fun v : E => sSup ((fun y : E => inner ℝ v y) '' K)) :=
  hK.continuous_sSup (continuous_inner (𝕜 := ℝ))

/-- Rotate a separating plane through the axis until it first supports the compact set. -/
private lemma exists_supporting_plane (hdim : Module.finrank ℝ E = 3)
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) (e a : E)
    (ha : inner ℝ a e = 0) (hsep : ∀ y ∈ K, inner ℝ a y < 0) :
    ∃ u : E, ‖u‖ = 1 ∧ inner ℝ u e = 0 ∧
      ∃ z ∈ K, inner ℝ u z = 0 ∧ ∀ y ∈ K, inner ℝ u y ≤ 0 := by
  obtain ⟨x, hx⟩ := hKne
  obtain ⟨v, hv, hve, hvx⟩ := exists_orthogonal_pair hdim e x
  let p (t : ℝ) := (1 - t) • a + t • v
  let M (t : ℝ) := sSup ((fun y : E => inner ℝ (p t) y) '' K)
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hM : Continuous M := (continuous_support_value hK).comp hp
  have hp0 : p 0 = a := by simp [p]
  have hp1 : p 1 = v := by simp [p]
  have hM0 : M 0 ≤ 0 := by
    change sSup ((fun y : E => inner ℝ (p 0) y) '' K) ≤ 0
    rw [hp0]
    exact csSup_le (Set.Nonempty.image _ ⟨x, hx⟩) (by rintro _ ⟨y, hy, rfl⟩; exact (hsep y hy).le)
  have hM1 : 0 ≤ M 1 := by
    change 0 ≤ sSup ((fun y : E => inner ℝ (p 1) y) '' K)
    rw [hp1, ← hvx]
    exact le_csSup (hK.bddAbove_image (continuous_const.inner continuous_id).continuousOn)
      (mem_image_of_mem _ hx)
  obtain ⟨t, _, ht⟩ :=
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hM.continuousOn
      (show (0 : ℝ) ∈ Icc (M 0) (M 1) from ⟨hM0, hM1⟩)
  have hpt : p t ≠ 0 := by
    intro hzero
    have h := congrArg (fun w : E => inner ℝ w x) hzero
    simp [p, inner_add_left, real_inner_smul_left, hvx] at h
    have ht1 : t = 1 := by
      have := h.resolve_right (hsep x hx).ne
      linarith
    exact hv (by simpa [ht1, hp1] using hzero)
  have hpe : inner ℝ (p t) e = 0 := by
    simp [p, inner_add_left, real_inner_smul_left, ha, hve]
  obtain ⟨z, hz, hzval, hmax⟩ := hK.exists_sSup_image_eq_and_ge ⟨x, hx⟩
    (continuous_const.inner continuous_id : Continuous fun y : E => inner ℝ (p t) y).continuousOn
  have hz0 : inner ℝ (p t) z = 0 := hzval.symm.trans ht
  let u := ‖p t‖⁻¹ • p t
  have hu : ‖u‖ = 1 := by
    rw [show ‖u‖ = ‖(‖p t‖⁻¹ : ℝ)‖ * ‖p t‖ from norm_smul _ _,
      Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hpt)
  refine ⟨u, hu, ?_, z, hz, ?_, fun y hy => ?_⟩
  · simp [u, real_inner_smul_left, hpe]
  · simp [u, real_inner_smul_left, hz0]
  · rw [show inner ℝ u y = ‖p t‖⁻¹ * inner ℝ (p t) y by
      simp [u, real_inner_smul_left]]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
      (hz0 ▸ hmax y hy)

private lemma slice_tsupport_subset {n : ℕ} (q : Space n → ℂ)
    (H : Submodule ℝ (Space n)) :
    tsupport (Slice q H) ⊆ Subtype.val ⁻¹' tsupport q :=
  tsupport_comp_subset_preimage q continuous_subtype_val

private lemma slice_tsupport_compact {n : ℕ} {q : Space n → ℂ}
    (hq : HasCompactSupport q) (H : Submodule ℝ (Space n)) :
    IsCompact (tsupport (Slice q H)) := by
  have hpre : IsCompact (Subtype.val ⁻¹' tsupport q : Set H) :=
    H.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage hq
  exact hpre.of_isClosed_subset isClosed_closure (slice_tsupport_subset q H)

private lemma eliminate_by_slices {n : ℕ} (hn : 3 ≤ n) (e a : Space n)
    (q : Space n → ℂ) (hq : HasCompactSupport q) (ha : inner ℝ a e = 0)
    (hsep : ∀ x ∈ tsupport q, inner ℝ a x < 0)
    (exclude : ∀ (H : Submodule ℝ (Space n)), Module.finrank ℝ H = 3 →
      ∀ (heH : e ∈ H) (u : H), ‖u‖ = 1 → inner ℝ u ⟨e, heH⟩ = 0 →
        ∀ z ∈ tsupport (Slice q H), inner ℝ u z = 0 →
          (∀ y ∈ tsupport (Slice q H), inner ℝ u y ≤ 0) → False) :
    q = 0 := by
  funext x
  by_contra hx
  let W : Submodule ℝ (Space n) := (ℝ ∙ e) ⊔ (ℝ ∙ x)
  have hn' : 3 ≤ Module.finrank ℝ (Space n) := by simpa using hn
  obtain ⟨H, hWH, hH⟩ := enlarge hn' W ((span_pair_rank_le e x).trans (by decide))
  have heH : e ∈ H := hWH (Submodule.mem_sup_left (Submodule.mem_span_singleton_self e))
  have hxH : x ∈ H := hWH (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  let K := tsupport (Slice q H)
  have hK : IsCompact K :=
    slice_tsupport_compact hq H
  have hxK : (⟨x, hxH⟩ : H) ∈ K := subset_tsupport _ hx
  let aH := H.orthogonalProjectionOnto a
  have haH (y : H) : inner ℝ aH y = inner ℝ a (y : Space n) :=
    H.inner_orthogonalProjectionOnto_eq_of_mem_right y a
  obtain ⟨u, hu, hue, z, hz, huz, hside⟩ := exists_supporting_plane hH hK ⟨_, hxK⟩
    (⟨e, heH⟩ : H) aH ((haH _).trans ha)
    (fun y hy => (haH y).trans_lt (hsep y (slice_tsupport_subset q H hy)))
  exact exclude H hH heH u hu hue z hz huz hside

omit [FiniteDimensional ℝ E] in
private lemma exterior_normal_of_support {K : Set E} {z u : E}
    (hz : z ∈ K) (hu : ‖u‖ = 1) (hside : ∀ y ∈ K, inner ℝ u y ≤ inner ℝ u z) :
    ExteriorNormal K z u := by
  refine ⟨hz, ?_, innerSL ℝ u, (innerSL ℝ u).contDiff, (innerSL ℝ u).hasFDerivAt, ?_⟩
  · intro h
    simp [h] at hu
  · exact eventually_mem_nhdsWithin.mono (fun y hy => hside y hy)

private lemma radon_zero_of_support_lt (q : E → ℂ) {u : E} (hu : ‖u‖ = 1)
    {s : ℝ} (h : ∀ x ∈ tsupport q, inner ℝ u x < s) :
    radon q u s = 0 := by
  unfold radon
  dsimp only
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro y
  let z : (ℝ ∙ u)ᗮ := (stdOrthonormalBasis ℝ ((ℝ ∙ u)ᗮ)).repr.symm y
  have hz : inner ℝ u (z : E) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property
  have hplane : inner ℝ u (s • u + (z : E)) = s := by
    simp [inner_add_right, real_inner_smul_right, hu, hz]
  change q (s • u + (z : E)) = 0
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have := h _ hmem
  linarith

/-- Near a supporting plane, large offsets miss the support. This extends the
measured interval to the half-line needed by Boman–Quinto. -/
private lemma one_sided_excludes_contact (q : E → ℂ) (hq : IsCompact (tsupport q))
    (e : E) {δ : ℝ} (hδ : 0 < δ)
    (hdata : ∀ u s, InFamily e δ u s → radon q u s = 0)
    (hBQ : OneSidedSupport q) {u z : E} (hu : ‖u‖ = 1)
    (hue : inner ℝ u e = 0) (hz : z ∈ tsupport q) (huz : inner ℝ u z = 0)
    (hside : ∀ y ∈ tsupport q, inner ℝ u y ≤ 0) : False := by
  let K := tsupport q
  let M (v : E) := sSup ((fun y : E => inner ℝ v y) '' K)
  have hM : Continuous M := continuous_support_value hq
  have hmax (v : E) : ∃ x ∈ K, M v = inner ℝ v x ∧
      ∀ y ∈ K, inner ℝ v y ≤ inner ℝ v x :=
    hq.exists_sSup_image_eq_and_ge ⟨z, hz⟩
      (continuous_const.inner continuous_id : Continuous fun y : E => inner ℝ v y).continuousOn
  have hMu : M u = 0 := by
    obtain ⟨x, hx, hMx, hle⟩ := hmax u
    rw [hMx]
    exact le_antisymm (hside x hx) (huz ▸ hle z hz)
  let V := {v : E | M v < δ / 2 ∧ |inner ℝ v e| < δ / 2}
  have hinner : Continuous (fun v : E => inner ℝ v e) :=
    continuous_id.inner continuous_const
  have hV : IsOpen V :=
    (isOpen_lt hM continuous_const).inter (isOpen_lt hinner.abs continuous_const)
  have hd : 0 < δ / 2 := half_pos hδ
  have huV : u ∈ V := by
    change M u < δ / 2 ∧ |inner ℝ u e| < δ / 2
    simpa [hMu, hue] using hd
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV u huV
  have hright : ∀ x : E, -(δ / 2) < inner ℝ u x → q x = 0 := by
    apply hBQ u _ hu
    refine ⟨ε, hε, fun v s hv hvnear hs => ?_⟩
    have hvball : v ∈ Metric.ball u ε := by simpa [Metric.mem_ball, dist_eq_norm] using hvnear
    have hvV : M v < δ / 2 ∧ |inner ℝ v e| < δ / 2 := hball hvball
    by_cases hsmall : s < δ / 2
    · apply hdata v s
      refine ⟨hv, ?_⟩
      have hs2 := sq_lt_sq' hs hsmall
      have hv2 : (inner ℝ v e) ^ 2 < (δ / 2) ^ 2 :=
        sq_lt_sq.mpr (by simpa [abs_of_pos hd] using hvV.2)
      nlinarith
    · apply radon_zero_of_support_lt q hv
      obtain ⟨x, _, hMx, hle⟩ := hmax v
      exact fun y hy => (hle y hy).trans_lt (hMx ▸ hvV.1.trans_le (le_of_not_gt hsmall))
  have hopen : IsOpen {x : E | -(δ / 2) < inner ℝ u x} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hclosed := hopen.isClosed_compl
  have hcontained : K ⊆ {x : E | -(δ / 2) < inner ℝ u x}ᶜ := by
    apply closure_minimal _ hclosed
    exact fun x hx hx' => hx (hright x hx')
  apply hcontained hz
  change -(δ / 2) < inner ℝ u z
  rw [huz]
  linarith

end OMA.P_mo_211416

open OMA.P_mo_211416 in
theorem OMA.solution : type_of% @OMA.S_mo_211416.main := by
  intro n hn e he q hsmooth hq a ha hsep δ hδ
  constructor
  · intro havoid
    apply eliminate_by_slices hn e a q hq ha hsep
    intro H hH heH u hu hue z hz huz hside
    have hfamily : InFamily (⟨e, heH⟩ : H) δ u 0 := by
      refine ⟨hu, ?_⟩
      simpa [hue] using (pow_pos hδ 2)
    apply havoid H hH heH u 0 hfamily z huz 1
    simpa only [one_smul] using exterior_normal_of_support hz hu (by simpa [huz] using hside)
  · intro hdata hBQ
    apply eliminate_by_slices hn e a q hq ha hsep
    intro H hH heH u hu hue z hz huz hside
    have hcompact : IsCompact (tsupport (Slice q H)) :=
      slice_tsupport_compact hq H
    exact one_sided_excludes_contact (Slice q H) hcompact ⟨e, heH⟩ hδ
      (hdata H hH heH) (hBQ H hH heH) hu hue hz huz hside
