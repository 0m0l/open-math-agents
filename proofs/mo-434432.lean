import OMAStatements.S_mo_434432

open scoped Manifold ContDiff BigOperators
open Manifold Set Function Topology Filter MeasureTheory Matrix

namespace OMA.Mo434432
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev P := EuclideanSpace ℝ (Fin 2)
abbrev Sph := Metric.sphere (0 : E) 1
instance : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
instance : ConnectedSpace Sph := by
  apply isConnected_iff_connectedSpace.mp
  apply isConnected_sphere
  · rw [← Module.finrank_eq_rank]
    norm_num [E]
  · norm_num

noncomputable def normalize (x : E) : E := ‖x‖⁻¹ • x
noncomputable def radial (p : E → ℝ) (x : Sph) : E := Real.exp (p x) • (x : E)
def punct : TopologicalSpace.Opens E := ⟨{x | x ≠ 0}, isOpen_ne⟩
noncomputable def angle (x : punct) : Sph := ⟨normalize x, mem_sphere_zero_iff_norm.mpr (by
  have hx : (x : E) ≠ 0 := x.2
  simp [normalize, norm_smul, norm_ne_zero_iff.mpr hx])⟩
lemma cont_angle : ContMDiff (𝓘(ℝ,E)) (𝓡 2) ∞ angle := by
  apply ContMDiff.codRestrict_sphere
  intro x
  have h : ContDiffAt ℝ ∞ normalize x := ((contDiffAt_norm ℝ x.2).inv (norm_ne_zero_iff.mpr x.2)).smul contDiffAt_id
  exact h.contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt
lemma radial_norm (p : E → ℝ) (x : Sph) : ‖radial p x‖ = Real.exp (p x) := by
  simp [radial, norm_smul, abs_of_pos (Real.exp_pos _), mem_sphere_zero_iff_norm.mp x.property]
lemma radial_ne (p : E → ℝ) (x : Sph) : radial p x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [radial_norm]; exact (Real.exp_pos _).ne')
lemma normalize_radial (p : E → ℝ) (x : Sph) : normalize (radial p x) = x := by
  rw [normalize, radial_norm]
  simp [radial, smul_smul, ne_of_gt (Real.exp_pos _)]
noncomputable def ca (p : E → ℝ) (x : Sph) : E → P × ℝ := fun y =>
  if h : y ≠ 0 then (chartAt P x (angle ⟨y,h⟩), Real.log ‖y‖ - p (normalize y)) else 0
noncomputable def cb (p : E → ℝ) (x : Sph) : P × ℝ → E := fun z =>
  radial (fun u => p u + z.2) ((chartAt P x).symm z.1)
def cs (x : Sph) : Set E := {y | ∃ h : y ≠ 0, angle ⟨y,h⟩ ∈ (chartAt P x).source}
def ct (x : Sph) : Set (P × ℝ) := (chartAt P x).target ×ˢ univ
lemma ca_smooth (p : E → ℝ) (x : Sph) (hp : ContDiff ℝ ∞ p) :
    ContMDiffOn (𝓡 3) (𝓘(ℝ,P × ℝ)) ∞ (ca p x) (cs x) := by
  let e := chartAt P x
  intro y hy
  obtain ⟨hn,hs⟩ := hy
  let z : punct := ⟨y,hn⟩
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_subtype_iff (x := z)).mp
  have hchart : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (↑e) (angle z) :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hs)
  have hnorm : ContDiffAt ℝ ∞ (fun y : E => ‖y‖) y := contDiffAt_norm ℝ hn
  have hv : ContDiffAt ℝ ∞ normalize y := (hnorm.inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id
  have hlog := (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hn)).comp y hnorm
  have hlog' : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun q : punct => Real.log ‖(q : E)‖ - p (normalize q)) z :=
    (contMDiffAt_subtype_iff (x := z)).mpr (hlog.sub (hp.contDiffAt.comp y hv)).contMDiffAt
  have hfun := (hchart.comp z cont_angle.contMDiffAt).prodMk_space hlog'
  have eq : (fun q : punct => ca p x q) = (fun q : punct => (e (angle q), Real.log ‖(q : E)‖ - p (normalize q))) := by
    funext q
    have hq : (q : E) ≠ 0 := q.2
    simp [ca, hq, e]
  rw [eq]
  exact hfun
lemma cb_smooth (p : E → ℝ) (x : Sph) (hp : ContDiff ℝ ∞ p) :
    ContMDiffOn (𝓘(ℝ,P × ℝ)) (𝓡 3) ∞ (cb p x) (ct x) := by
  let e := chartAt P x
  have hS : ContMDiffOn (𝓘(ℝ,P × ℝ)) (𝓡 2) ∞ (e.symm ∘ Prod.fst) (ct x) :=
    contMDiffOn_chart_symm.comp contDiff_fst.contMDiff.contMDiffOn (fun z hz => hz.1)
  have hV : ContMDiffOn (𝓘(ℝ,P × ℝ)) (𝓡 3) ∞ (fun z => (e.symm z.1 : E)) (ct x) :=
    (contMDiff_coe_sphere (n := 2)).comp_contMDiffOn hS
  unfold cb radial
  exact ((Real.contDiff_exp.contMDiff).comp_contMDiffOn ((hp.contMDiff.comp_contMDiffOn hV).add
      contDiff_snd.contMDiff.contMDiffOn)).smul hV
lemma cb_ne (p : E → ℝ) (x : Sph) (z : P × ℝ) : cb p x z ≠ 0 := by
  unfold cb
  apply radial_ne
lemma angleB (p : E → ℝ) (x : Sph) (z : P × ℝ) : angle ⟨cb p x z, cb_ne p x z⟩ = (chartAt P x).symm z.1 := by
  apply Subtype.ext
  change normalize (cb p x z) = _
  unfold cb
  apply normalize_radial
lemma cs_open (x : Sph) : IsOpen (cs x) := by
  let e := chartAt P x
  have eq : cs x = Subtype.val '' (angle ⁻¹' e.source : Set punct) := by
    ext y
    constructor
    · rintro ⟨h, hy⟩; exact ⟨⟨y,h⟩, hy, rfl⟩
    · rintro ⟨⟨y,h⟩, hy, rfl⟩; exact ⟨h,hy⟩
  rw [eq]
  exact punct.isOpen.isOpenMap_subtype_val _ (e.open_source.preimage cont_angle.continuous)
lemma ca_maps (p : E → ℝ) (x : Sph) : MapsTo (ca p x) (cs x) (ct x) := by
  rintro y ⟨hn, hy⟩
  simp only [ca, dif_pos hn]
  exact ⟨(chartAt P x).map_source hy, mem_univ _⟩
lemma cb_maps (p : E → ℝ) (x : Sph) : MapsTo (cb p x) (ct x) (cs x) := by
  intro z hz
  refine ⟨cb_ne p x z, ?_⟩
  rw [angleB]
  exact (chartAt P x).map_target hz.1
lemma ca_left (p : E → ℝ) (x : Sph) : LeftInvOn (cb p x) (ca p x) (cs x) := by
  rintro y ⟨hn, hy⟩
  simp only [ca, dif_pos hn]
  change radial (fun u => p u + (Real.log ‖y‖ - p (normalize y)))
    ((chartAt P x).symm (chartAt P x (angle ⟨y,hn⟩))) = y
  rw [(chartAt P x).left_inv hy]
  unfold radial
  change Real.exp (p (normalize y) + (Real.log ‖y‖ - p (normalize y))) • normalize y = y
  rw [add_sub_cancel, Real.exp_log (norm_pos_iff.mpr hn)]
  simp [normalize, smul_smul, norm_ne_zero_iff.mpr hn]
lemma ca_right (p : E → ℝ) (x : Sph) : RightInvOn (cb p x) (ca p x) (ct x) := by
  intro z hz
  simp only [ca, dif_pos (cb_ne p x z)]
  have ha : normalize (cb p x z) = ((chartAt P x).symm z.1 : Sph).val := congrArg Subtype.val (angleB p x z)
  rw [angleB, ha, (chartAt P x).right_inv hz.1]
  dsimp only [cb]
  rw [radial_norm, Real.log_exp, add_sub_cancel_left]
noncomputable def chartRad (p : E → ℝ) (x : Sph)
    (hca : ContinuousOn (ca p x) (cs x)) (hcb : ContinuousOn (cb p x) (ct x)) :
    OpenPartialHomeomorph E (P × ℝ) where
  toFun := ca p x
  invFun := cb p x
  source := cs x
  target := ct x
  map_source' := ca_maps p x
  map_target' := cb_maps p x
  left_inv' := ca_left p x
  right_inv' := ca_right p x
  open_source := cs_open x
  open_target := (chartAt P x).open_target.prod isOpen_univ
  continuousOn_toFun := hca
  continuousOn_invFun := hcb
set_option maxHeartbeats 600000 in
lemma radial_emb {p : E → ℝ} (hp : ContDiff ℝ ∞ p) :
    IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (radial p) := by
  have hcoe : ContMDiff (𝓡 2) (𝓡 3) ∞ ((↑) : Sph → E) := contMDiff_coe_sphere
  have h : ContMDiff (𝓡 2) (𝓡 3) ∞ (radial p) :=
    ((Real.contDiff_exp.comp hp).contMDiff.comp hcoe).smul hcoe
  refine ⟨?_, (h.continuous.isClosedEmbedding ?_).isEmbedding⟩
  · apply IsImmersionOfComplement.isImmersion (F := ℝ)
    intro x
    let e := chartAt P x
    let L : (P × ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [P, E, Module.finrank_prod])
    let c := chartRad p x (ca_smooth p x hp).continuousOn (cb_smooth p x hp).continuousOn
    let chart := c.transHomeomorph L.toHomeomorph
    have hchart : ContMDiffOn (𝓡 3) (𝓡 3) ∞ chart chart.source :=
      L.contDiff.contMDiff.comp_contMDiffOn (ca_smooth p x hp)
    have hchart' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ chart.symm chart.target :=
      (cb_smooth p x hp).comp L.symm.contDiff.contMDiff.contMDiffOn (fun _ hz => hz)
    have hA (y : Sph) : angle ⟨radial p y, radial_ne p y⟩ = y := Subtype.ext (normalize_radial _ _)
    refine IsImmersionAtOfComplement.mk_of_continuousAt h.continuous.continuousAt L (chartAt P x) chart
      (mem_chart_source _ _) ?_ (IsManifold.chart_mem_maximalAtlas x) (chart.mem_maximalAtlas_of_contMDiffOn hchart hchart') ?_
    · change radial p x ∈ cs x
      exact ⟨radial_ne p x, by rw [hA]; exact mem_chart_source _ _⟩
    · intro z hz
      simp only [mfld_simps] at hz ⊢
      change z ∈ e.target at hz
      change L (ca p x (radial p (e.symm z))) = L (z,0)
      congr 1
      simp only [ca, dif_pos (radial_ne p (e.symm z)), hA, normalize_radial, radial_norm, Real.log_exp, sub_self]
      rw [e.right_inv hz]
  · intro x y hxy
    exact Subtype.ext (by simpa only [normalize_radial] using congrArg normalize hxy)

abbrev Params (l m : ℕ) := Fin (l+1) → Fin m → ℝ
abbrev Rest (l m : ℕ) := Fin l → Fin m → ℝ
noncomputable def ridge {l : ℕ} (g : Fin (l+1)) (x : E) : ℝ :=
  x 0 + (g.val : ℝ) * x 1 + (g.val : ℝ)^2 * x 2
noncomputable def poly {l m : ℕ} (c : Params l m) (x : E) : ℝ :=
  ∑ g, ∑ j : Fin m, c g j * ridge g x ^ j.val
lemma cont_ridge {l : ℕ} (g : Fin (l+1)) {n : ℕ∞ω} : ContDiff ℝ n (ridge g) := by
  change ContDiff ℝ n (fun x : E => EuclideanSpace.proj 0 x +
      (g.val : ℝ) * EuclideanSpace.proj 1 x + (g.val : ℝ)^2 * EuclideanSpace.proj 2 x)
  fun_prop
lemma cont_poly {l m : ℕ} (c : Params l m) : ContDiff ℝ ∞ (poly c) := by
  unfold poly
  have h (g : Fin (l+1)) := cont_ridge g (n := ∞)
  fun_prop
open Polynomial in
lemma ridge_separates {m l : ℕ} (hml : 2*m*m ≤ l) (v : Fin m → E) (hv : Injective v) :
    ∃ g : Fin (l+1), Injective (fun i => ridge g (v i)) := by
  classical
  let p (i j : Fin m) : ℝ[X] := monomial 0 (v i 0 - v j 0) + monomial 1 (v i 1 - v j 1) + monomial 2 (v i 2 - v j 2)
  have hp (i j : Fin m) (hij : i ≠ j) : p i j ≠ 0 := by
    intro hp0
    apply hij (hv ?_)
    have h (k : ℕ) := congrArg (fun P : ℝ[X] => P.coeff k) hp0
    ext k
    fin_cases k
    · exact sub_eq_zero.mp (by simpa [p, coeff_monomial] using h 0)
    · exact sub_eq_zero.mp (by simpa [p, coeff_monomial] using h 1)
    · exact sub_eq_zero.mp (by simpa [p, coeff_monomial] using h 2)
  have hdeg (i j : Fin m) : (p i j).natDegree ≤ 2 := by
    unfold p
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_monomial_le (m := 0) _).trans (by decide : 0 ≤ 2)
      · exact (natDegree_monomial_le (m := 1) _).trans (by decide : 1 ≤ 2)
    · exact natDegree_monomial_le _
  let bad (z : Fin m × Fin m) := (p z.1 z.2).roots.toFinset
  let s := (Finset.univ : Finset (Fin m × Fin m)).biUnion bad
  have hs : s.card ≤ l := by
    apply Finset.card_biUnion_le.trans
    apply le_trans (Finset.sum_le_sum (fun z _ => ?_) : (∑ z, (bad z).card) ≤ ∑ _ : Fin m × Fin m, 2)
    · simpa [Nat.mul_assoc, Nat.mul_comm] using hml
    · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hdeg _ _))
  let F : Fin (l+1) ↪ ℝ := ⟨fun x => (x.val : ℝ), fun i j hij => Fin.ext (Nat.cast_injective hij)⟩
  have hex : ∃ g, F g ∉ s := by
    by_contra! h
    have H : Finset.univ.map F ⊆ s := by simpa [Finset.subset_iff] using h
    have H' := (Finset.card_le_card H).trans hs
    simp at H'
  obtain ⟨g, hg⟩ := hex
  refine ⟨g, fun i j hij => ?_⟩
  by_contra hne
  apply hg
  refine Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _, ?_⟩
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots (hp i j hne)).mpr
  change (p i j).eval (g.val : ℝ) = 0
  simp only [p, eval_add, eval_monomial, pow_zero, pow_one, mul_one]
  change ridge g (v i) = ridge g (v j) at hij
  unfold ridge at hij
  linarith only [hij]
lemma diff_det {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : D → Matrix ι ι ℝ} {x : D}
    (h : ∀ i j, ContDiffAt ℝ 1 (fun z => A z i j) x) : ContDiffAt ℝ 1 (fun z => (A z).det) x := by
  simp only [Matrix.det_apply]
  fun_prop
lemma diff_cramer {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : D → Matrix ι ι ℝ} {b : D → ι → ℝ} {x : D}
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun z => A z i j) x)
    (hb : ∀ i, ContDiffAt ℝ 1 (fun z => b z i) x) (i : ι) :
    ContDiffAt ℝ 1 (fun z => (A z).cramer (b z) i) x := by
  simp only [Matrix.cramer_apply]
  apply diff_det
  intro j k
  by_cases hk : k = i
  · subst k; simpa using hb j
  · simpa [Matrix.updateCol, hk, Ne.symm hk] using hA j k
lemma cramer_sol {m : ℕ} (v : Fin m → ℝ) (c : Fin m → ℝ) (hv : Injective v) :
    ((vandermonde v).det)⁻¹ • (vandermonde v).cramer ((vandermonde v).mulVec c) = c := by
  have hn := det_vandermonde_ne_zero_iff.mpr hv
  rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
    smul_smul, inv_mul_cancel₀ hn, one_smul]
noncomputable def fill {D : Type} {l m : ℕ} (X : D → Fin m → E) (g : Fin (l+1))
    (w : D × Rest l m) : Params l m :=
  let v := fun i => ridge g (normalize (X w.1 i))
  let A := vandermonde v
  let b := fun i => Real.log ‖X w.1 i‖ - poly (g.insertNth 0 w.2) (normalize (X w.1 i))
  g.insertNth (A.det⁻¹ • A.cramer b) w.2
def good {D : Type} {l m : ℕ} (X : D → Fin m → E) (g : Fin (l+1))
    (w : D × Rest l m) : Prop :=
  (∀ i, X w.1 i ≠ 0) ∧ Injective (fun i => ridge g (normalize (X w.1 i)))
set_option maxHeartbeats 600000 in
lemma diff_fill {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {l m : ℕ}
    (X : D → Fin m → E) (hX : ∀ i, ContDiff ℝ 1 (fun z => X z i)) (g : Fin (l+1))
    (w : D × Rest l m) (hw : good X g w) : ContDiffAt ℝ 1 (fill X g) w := by
  have hXX (i : Fin m) : ContDiffAt ℝ 1 (fun z : D × Rest l m => X z.1 i) w :=
    (hX i).contDiffAt.comp w contDiffAt_fst
  have hN (i : Fin m) : ContDiffAt ℝ 1 (fun z : D × Rest l m => ‖X z.1 i‖) w :=
    (contDiffAt_norm ℝ (hw.1 i)).comp w (hXX i)
  have hn (i : Fin m) : ‖X w.1 i‖ ≠ 0 := norm_ne_zero_iff.mpr (hw.1 i)
  have hY (i : Fin m) : ContDiffAt ℝ 1 (fun z : D × Rest l m => normalize (X z.1 i)) w := by
    unfold normalize
    exact (hN i |>.inv (hn i)).smul (hXX i)
  have hR (j : Fin (l+1)) (i : Fin m) : ContDiffAt ℝ 1
      (fun z : D × Rest l m => ridge j (normalize (X z.1 i))) w :=
    (cont_ridge j).contDiffAt.comp w (hY i)
  have hcoef (j : Fin (l+1)) (r : Fin m) : ContDiffAt ℝ 1
      (fun z : D × Rest l m => (Fin.insertNth (α := fun _ => Fin m → ℝ) g 0 z.2) j r) w := by
    rcases g.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
    · simp only [Fin.insertNth_apply_same, Pi.zero_apply]; fun_prop
    · simp only [Fin.insertNth_apply_succAbove]; fun_prop
  have hpoly (i : Fin m) : ContDiffAt ℝ 1 (fun z : D × Rest l m =>
      poly (g.insertNth 0 z.2) (normalize (X z.1 i))) w := by
    unfold poly
    fun_prop
  have hlog (i : Fin m) : ContDiffAt ℝ 1 (fun z : D × Rest l m => Real.log ‖X z.1 i‖) w := by
    have hbase : ContDiffAt ℝ 1 Real.log ‖X w.1 i‖ := Real.contDiffAt_log.mpr (hn i)
    exact hbase.comp w (hN i)
  have hB (i : Fin m) : ContDiffAt ℝ 1 (fun z : D × Rest l m => Real.log ‖X z.1 i‖ -
        poly (g.insertNth 0 z.2) (normalize (X z.1 i))) w := (hlog i).sub (hpoly i)
  have hA (i j : Fin m) : ContDiffAt ℝ 1 (fun z : D × Rest l m =>
      vandermonde (fun i => ridge g (normalize (X z.1 i))) i j) w := by
    simpa only [vandermonde_apply] using (hR g i).pow j.val
  have hdet := diff_det hA
  have hnd := det_vandermonde_ne_zero_iff.mpr hw.2
  have hDIN : ContDiffAt ℝ 1 (fun z : D × Rest l m => (vandermonde (fun i => ridge g (normalize (X z.1 i)))).det⁻¹) w :=
    hdet.inv hnd
  apply contDiffAt_pi.mpr
  intro j
  apply contDiffAt_pi.mpr
  intro r
  rcases g.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
  · simpa only [fill, Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul] using
      hDIN.mul (diff_cramer hA hB r)
  · simp only [fill, Fin.insertNth_apply_succAbove]; fun_prop
lemma poly_insert {l m : ℕ} (c : Params l m) (g : Fin (l+1)) (x : E) :
    poly c x = (∑ j : Fin m, c g j * ridge g x ^ j.val) + poly (g.insertNth 0 (g.removeNth c)) x := by
  unfold poly
  rw [Fin.sum_univ_succAbove _ g]
  congr 1
  rw [Fin.sum_univ_succAbove _ g]
  simp [Fin.removeNth]
lemma fill_recovers {D : Type} {l m : ℕ} (X : D → Fin m → E) (x : D) (g : Fin (l+1))
    (c : Params l m) (hv : Injective (fun i => ridge g (normalize (X x i))))
    (he : ∀ i, Real.log ‖X x i‖ = poly c (normalize (X x i))) : fill X g (x, g.removeNth c) = c := by
  unfold fill
  dsimp only
  have hb : (fun i => Real.log ‖X x i‖ - poly (g.insertNth 0 (g.removeNth c)) (normalize (X x i))) =
      (vandermonde (fun i => ridge g (normalize (X x i)))).mulVec (c g) := by
    funext i
    rw [he i, poly_insert c g, add_sub_cancel_right, Matrix.mulVec, dotProduct]
    simp [mul_comm]
  simp only [hb, cramer_sol _ _ hv, Fin.insertNth_self_removeNth]

lemma dim_countable {D C I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [Countable I]
    (F : I → D → C) (s : I → Set D) (hf : ∀ i, ∀ x ∈ s i, ContDiffAt ℝ 1 (F i) x) :
    dimH (⋃ i, F i '' (s i)) ≤ Module.finrank ℝ D := by
  rw [dimH_iUnion]
  apply iSup_le
  intro i
  refine (dimH_image_le_of_locally_lipschitzOn (fun x hx => ?_)).trans ?_
  · obtain ⟨k, u, hu, hl⟩ := ((hf i x hx).hasStrictFDerivAt (by simp)).exists_lipschitzOnWith
    exact ⟨k,u, nhdsWithin_le_nhds hu, hl⟩
  · rw [← Real.dimH_univ_eq_finrank D]
    exact dimH_mono (subset_univ _)
abbrev D (d n : ℕ) := ((Fin (d+1) → E) × (Fin (d+1) → Fin (d+1) → E)) × (Fin n → Fin d → ℝ)
noncomputable def pts {d n m : ℕ} (e : Fin m ≃ Fin (d+1) × Fin n)
    (a : Fin (d+1)) (r : Fin n → ℚ) (z : D d n) (j : Fin m) : E :=
  let (i,k) := e j
  z.1.1 i + ∑ h : Fin (d+1), (Fin.insertNth (α := fun _ => ℝ) a (r k) (z.2 k) h) • z.1.2 i h
lemma cont_pts {d n m : ℕ} (e : Fin m ≃ Fin (d+1) × Fin n)
    (a : Fin (d+1)) (r : Fin n → ℚ) (j : Fin m) : ContDiff ℝ 1 (fun z => pts e a r z j) := by
  unfold pts
  dsimp only
  have h (h : Fin (d+1)) : ContDiff ℝ 1 (fun z : D d n =>
      Fin.insertNth (α := fun _ => ℝ) a (r (e j).2) (z.2 (e j).2) h) := by
    rcases a.eq_self_or_eq_succAbove h with rfl | ⟨h,rfl⟩
    · simp only [Fin.insertNth_apply_same]; fun_prop
    · simp only [Fin.insertNth_apply_succAbove]; fun_prop
  fun_prop
lemma pts_rep {d n m : ℕ} (e : Fin m ≃ Fin (d+1) × Fin n)
    (A : Fin (d+1) → (Fin (d+1) → ℝ) →ᵃ[ℝ] E) (a : Fin (d+1)) (r : Fin n → ℚ)
    (v : Fin n → Fin (d+1) → ℝ) (hv : ∀ j, v j a = r j) :
    ∃ z : D d n, ∀ j, pts e a r z j = A (e j).1 (v (e j).2) := by
  refine ⟨((fun i => A i 0, fun i h => (A i).linear (Pi.single h 1)), fun j => a.removeNth (v j)), ?_⟩
  intro j
  simp only [pts]
  rw [← hv, Fin.insertNth_self_removeNth]
  have aux (i : Fin (d+1)) (v : Fin (d+1) → ℝ) :
      A i v = A i 0 + ∑ h, v h • (A i).linear (Pi.single h 1) := by
    have he : A i v = (A i).linear v + A i 0 := by simpa [vadd_eq_add] using (A i).map_vadd 0 v
    rw [he, add_comm ((A i).linear v)]
    simp_rw [← map_smul, ← map_sum]
    congr 2
    ext h
    rw [Finset.sum_apply, Finset.sum_eq_single h]
    · simp
    · intro j _ hj; rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hj), smul_zero]
    · simp
  exact (aux _ _).symm
lemma dim_finrank {d n l m : ℕ} (hsmall : (d+1)*3 + (d+1)*((d+1)*3) + n*d < m) :
    Module.finrank ℝ (D d n × Rest l m) < Module.finrank ℝ (Params l m) := by
  simp [D, Rest, Params, E, Module.finrank_prod, Module.finrank_pi_fintype, Nat.add_mul] at hsmall ⊢
  omega
abbrev Idx (l d n : ℕ) := Fin (l+1) × Fin (d+1) × (Fin n → ℚ)
noncomputable def bad {l d n m : ℕ} (e : Fin m ≃ Fin (d+1) × Fin n) : Set (Params l m) :=
  ⋃ i : Idx l d n, fill (pts e i.2.1 i.2.2) i.1 '' {w | good (pts e i.2.1 i.2.2) i.1 w}
lemma dim_bad {l d n m : ℕ} (e : Fin m ≃ Fin (d+1) × Fin n)
    (hsmall : (d+1)*3 + (d+1)*((d+1)*3) + n*d < m) :
    dimH (bad (l := l) e) < Module.finrank ℝ (Params l m) := by
  unfold bad
  apply lt_of_le_of_lt (dim_countable _ _ (fun i w hw => diff_fill _ (cont_pts e i.2.1 i.2.2) _ w hw))
  exact_mod_cast dim_finrank (l := l) hsmall

lemma rationals_between {n : ℕ} {a b : ℝ} (h : a < b) :
    ∃ r : Fin n → ℚ, Injective r ∧ ∀ j, (r j : ℝ) ∈ Ioo a b := by
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn h
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn hl'
  let r : Fin n → ℚ := fun j => l + (u-l) * (j.val / (n+1 : ℚ))
  have hlu : l < u := by exact_mod_cast hu
  have hr₁ : 0 < u-l := sub_pos.mpr hlu
  have hr₂ : (0 : ℚ) < n+1 := by positivity
  refine ⟨r, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    have eq := (mul_left_cancel₀ hr₁.ne' (add_left_cancel hij) : (i.val : ℚ)/(n+1) = (j.val : ℚ)/(n+1))
    exact_mod_cast (div_left_inj' hr₂.ne').mp eq
  · intro j
    have hj : (j.val : ℚ) < (n+1 : ℚ) := by exact_mod_cast (show j.val < n+1 by omega)
    have hfrac₁ : 0 ≤ (j.val : ℚ) / (n+1 : ℚ) := by positivity
    have hfrac₂ : (j.val : ℚ) / (n+1 : ℚ) < 1 := (div_lt_one hr₂).mpr hj
    have hmin : l ≤ r j := by dsimp [r]; nlinarith [mul_nonneg hr₁.le hfrac₁]
    have hmax : r j ≤ u := by dsimp [r]; nlinarith [mul_nonneg hr₁.le (sub_nonneg.mpr hfrac₂.le)]
    exact ⟨hl.trans_le (by exact_mod_cast hmin), (by exact_mod_cast hmax : (r j : ℝ) ≤ u).trans_lt hu'⟩
lemma samples {k n : ℕ} {a b : ℝ} (hab : a < b)
    (F : Fin (k+1) → ℝ → E) (hF : ∀ i, Continuous (F i))
    (hi : ∀ i, InjOn (F i) (Ioo a b))
    (hs : ∀ t ∈ Ioo a b, Injective (fun i => F i t))
    (v : ℝ → Fin (k+1) → ℝ) (hv : Continuous v) (hvi : InjOn v (Ioo a b)) :
    ∃ s : Fin (k+1), ∃ r : Fin n → ℚ, ∃ t : Fin n → ℝ,
      (∀ j, t j ∈ Ioo a b ∧ v (t j) s = r j) ∧ Injective (fun ij : Fin (k+1) × Fin n => F ij.1 (t ij.2)) := by
  classical
  obtain ⟨x, hax, hxb⟩ := exists_between hab
  have hx : x ∈ Ioo a b := ⟨hax,hxb⟩
  have hn (i j : Fin (k+1)) (hij : i ≠ j) : dist (F i x) (F j x) > 0 :=
    dist_pos.mpr (fun he => hij (hs x hx he))
  let ff (ij : Fin (k+1) × Fin (k+1)) := if ij.1 = ij.2 then (1 : ℝ) else dist (F ij.1 x) (F ij.2 x)/3
  obtain ⟨y,_,hy⟩ := Finset.exists_min_image Finset.univ ff (by simp)
  let δ := ff y
  have hδ : 0 < δ := by
    dsimp [δ, ff]
    split_ifs with h
    · norm_num
    · linarith [hn _ _ h]
  have hle (i j : Fin (k+1)) (hij : i ≠ j) : δ ≤ dist (F i x) (F j x)/3 := by
    simpa only [ff, Prod.fst, Prod.snd, if_neg hij] using hy (i,j) (Finset.mem_univ _)
  let W := Ioo a b ∩ ⋂ i, (F i) ⁻¹' Metric.ball (F i x) δ
  have hW : IsOpen W := isOpen_Ioo.inter (isOpen_iInter_of_finite (fun i => Metric.isOpen_ball.preimage (hF i)))
  have hxW : x ∈ W := ⟨hx, mem_iInter.mpr (fun i => by simpa using hδ)⟩
  obtain ⟨e, he, heW⟩ := Metric.isOpen_iff.mp hW x hxW
  have hsub : Ioo (x-e) (x+e) ⊆ W := by
    intro t ht
    apply heW
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hx₀ : x ∈ Ioo (x-e) (x+e) := ⟨by linarith, by linarith⟩
  have hy₀ : x+e/2 ∈ Ioo (x-e) (x+e) := ⟨by linarith, by linarith⟩
  have hvv : v x ≠ v (x+e/2) := fun heq => by
    have heq' := hvi (hsub hx₀).1 (hsub hy₀).1 heq
    linarith
  obtain ⟨s, hs⟩ : ∃ s, v x s ≠ v (x+e/2) s := by
    by_contra! h
    exact hvv (funext h)
  let H := fun t => v t s
  have hH : Continuous H := (continuous_apply _).comp hv
  have hminmax : min (H x) (H (x+e/2)) < max (H x) (H (x+e/2)) := min_lt_max.mpr hs
  have hsurj : Ioo (min (H x) (H (x+e/2))) (max (H x) (H (x+e/2))) ⊆ H '' Ioo (x-e) (x+e) := by
    apply Ioo_subset_Icc_self.trans
    by_cases hh : H x ≤ H (x+e/2)
    · rw [min_eq_left hh, max_eq_right hh]
      exact isPreconnected_Ioo.intermediate_value hx₀ hy₀ hH.continuousOn
    · have hh' := le_of_not_ge hh
      rw [min_eq_right hh', max_eq_left hh']
      exact isPreconnected_Ioo.intermediate_value hy₀ hx₀ hH.continuousOn
  obtain ⟨r, hri, hr⟩ := rationals_between (n := n) hminmax
  have ht (j : Fin n) : ∃ t ∈ Ioo (x-e) (x+e), H t = r j := hsurj (hr j)
  choose t ht₀ ht₁ using ht
  refine ⟨s,r,t,fun j => ⟨(hsub (ht₀ j)).1,ht₁ j⟩,?_⟩
  rintro ⟨i,j⟩ ⟨i',j'⟩ hh
  have hi1 := hsub (ht₀ j)
  have hi2 := hsub (ht₀ j')
  have heq : i = i' := by
    by_contra hne
    have h1 : dist (F i (t j)) (F i x) < δ := mem_iInter.mp hi1.2 i
    have h2 : dist (F i' (t j')) (F i' x) < δ := mem_iInter.mp hi2.2 i'
    have h3 := dist_triangle (F i x) (F i (t j)) (F i' x)
    change F i (t j) = F i' (t j') at hh
    rw [dist_comm (F i x) (F i (t j)), hh] at h3
    rw [hh] at h1
    linarith [hle i i' hne, hn i i' hne]
  subst i'
  have htt := hi i hi1.1 hi2.1 hh
  have hrj : r j = r j' := by exact_mod_cast (show (r j : ℝ) = r j' by rw [← ht₁ j, ← ht₁ j', htt])
  exact congrArg (fun j => (i,j)) (hri hrj)
def CanAvoid (d : ℕ) (M : Set E) : Prop := ∀ (a b : ℝ), a < b →
    ∀ (A : Fin (d+1) → (Fin (d+1) → ℝ) →ᵃ[ℝ] E) (v : ℝ → Fin (d+1) → ℝ),
    Continuous v → (∀ i, Continuous (A i ∘ v)) →
    (∀ i, InjOn (A i ∘ v) (Ioo a b)) → (∀ t ∈ Ioo a b, Injective (fun i => A i (v t))) →
    (∀ t ∈ Ioo a b, ∀ i, A i (v t) ∈ M) → False
lemma avoids {l d n m : ℕ} (e : Fin m ≃ Fin (d+1) × Fin n) (hl : 2*m*m ≤ l)
    {c : Params l m} (hc : c ∉ bad e) {M : Set E}
    (hn : ∀ x ∈ M, x ≠ 0) (hni : InjOn normalize M)
    (hm : ∀ x ∈ M, Real.log ‖x‖ = poly c (normalize x)) : CanAvoid d M := by
  intro a b hab A v hv hF hI hne hM
  have hvi : InjOn v (Ioo a b) := fun _ hi _ hj eq => hI 0 hi hj (congrArg (A 0) eq)
  obtain ⟨s,r,t,ht,hi⟩ := samples (n := n) hab (fun i => A i ∘ v) hF hI hne v hv hvi
  obtain ⟨z,hz⟩ := pts_rep e A s r (v ∘ t) (fun j => (ht j).2)
  let X := pts e s r
  have hX (i) : X z i ∈ M := by
    change pts e s r z i ∈ M
    rw [hz]
    exact hM _ (ht _).1 _
  have hNX : Injective (fun i => normalize (X z i)) := by
    intro i j hij
    apply e.injective
    apply hi
    change A (e i).1 ((v ∘ t) (e i).2) = A (e j).1 ((v ∘ t) (e j).2)
    rw [← hz i, ← hz j]
    exact hni (hX i) (hX j) hij
  obtain ⟨g,hg⟩ := ridge_separates hl _ hNX
  exact hc (mem_iUnion.mpr ⟨(g,s,r), (z,g.removeNth c), ⟨fun i => hn _ (hX i),hg⟩,
    fill_recovers X z g c hg (fun i => hm _ (hX i))⟩)

lemma affine_repr {s : Set ℝ} {f : ℝ → E} (hf : Continuous f)
    (hS : s.Nonempty) (A B : E →ᵃ[ℝ] E) (hAB : A ≠ B) (he : EqOn (A ∘ f) (B ∘ f) s) :
    ∃ C : (Fin 2 → ℝ) →ᵃ[ℝ] E, ∃ v : ℝ → Fin 2 → ℝ, Continuous v ∧ EqOn (C ∘ v) f s := by
  obtain ⟨t₀, ht₀⟩ := hS
  let x₀ := f t₀
  have hv₀ : A x₀ = B x₀ := he ht₀
  have key (F : E →ᵃ[ℝ] E) (x : E) : F x = F.linear (x-x₀) + F x₀ := by
    simpa [vadd_eq_add] using F.map_vadd x₀ (x-x₀)
  have hlin : A.linear ≠ B.linear := by
    intro hh
    apply hAB
    ext x
    rw [key A, key B, hv₀, hh]
  obtain ⟨z, hz⟩ : ∃ z, A.linear z ≠ B.linear z := by
    by_contra! h
    exact hlin (LinearMap.ext h)
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, A.linear z i ≠ B.linear z i := by
    by_contra! h
    apply hz
    ext i
    exact h i
  let L : E →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap.comp (A.linear - B.linear)
  have Lz : L z ≠ 0 := by simpa [L, sub_ne_zero] using hi
  let w := (L z)⁻¹ • z
  have Lw : L w = 1 := by simp [w, Lz]
  have hL (t : ℝ) (ht : t ∈ s) : L (f t - x₀) = 0 := by
    have h := he ht
    change A (f t) = B (f t) at h
    rw [key A, key B, hv₀, add_left_inj] at h
    simp [L, h]
  have hR : L.range = ⊤ := by
    apply top_unique
    intro y _
    exact ⟨y • w, by simp [Lw]⟩
  have hdim : Module.finrank ℝ L.ker = 2 := by
    have h := L.finrank_range_add_finrank_ker
    have hr : Module.finrank ℝ L.range = 1 := by
      rw [hR]
      exact (Submodule.topEquiv : (⊤ : Submodule ℝ ℝ) ≃ₗ[ℝ] ℝ).finrank_eq.trans (Module.finrank_self ℝ)
    have hh : Module.finrank ℝ E = 3 := by simp [E]
    rw [hr,hh] at h
    omega
  let e : (Fin 2 → ℝ) ≃L[ℝ] L.ker := ContinuousLinearEquiv.ofFinrankEq (by simp [hdim])
  let P : E →ₗ[ℝ] L.ker := (LinearMap.id - L.smulRight w).codRestrict L.ker (by
    intro x
    simp [Lw])
  have hP : Continuous P := P.continuous_of_finiteDimensional
  let v : ℝ → Fin 2 → ℝ := fun t => e.symm (P (f t - x₀))
  refine ⟨(L.ker.subtype.comp e.toLinearEquiv.toLinearMap).toAffineMap + AffineMap.const ℝ _ x₀,
    v, e.symm.continuous.comp (hP.comp (hf.sub continuous_const)), ?_⟩
  intro t ht
  change (e (e.symm (P (f t-x₀))) : E) + x₀ = f t
  rw [e.apply_symm_apply]
  change f t - x₀ - L (f t-x₀) • w + x₀ = f t
  simp [hL t ht]
lemma all_repr (f : ℝ → E) (hf : Continuous f) :
    ∃ C : (Fin 3 → ℝ) →ᵃ[ℝ] E, ∃ v : ℝ → Fin 3 → ℝ, Continuous v ∧ C ∘ v = f := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [E])
  exact ⟨e.toLinearEquiv.toLinearMap.toAffineMap, e.symm ∘ f, e.symm.continuous.comp hf,
    funext (fun t => e.apply_symm_apply (f t))⟩
lemma local_Ioo {s : Set ℝ} (hs : IsOpen s) (hn : s.Nonempty) : ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ s := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hs x hx
  refine ⟨x-r,x+r,by linarith,?_⟩
  intro t ht
  apply hr'
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
lemma collision {f g h : ℝ → E} {U : Set ℝ} (hU : IsOpen U) (hUn : U.Nonempty)
    (hh : Continuous h) (hf : Continuous f)
    (hcover : ∀ t ∈ U, h t = f t ∨ h t = g t) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ U ∧ (EqOn h f (Ioo a b) ∨ EqOn h g (Ioo a b)) := by
  by_cases he : ∃ t ∈ U, h t ≠ f t
  · obtain ⟨t,ht,ht'⟩ := he
    obtain ⟨a,b,hab,hsub⟩ := local_Ioo (hU.inter (isOpen_ne_fun hh hf)) ⟨t,ht,ht'⟩
    exact ⟨a,b,hab,hsub.trans inter_subset_left, Or.inr (fun x hx =>
      (hcover x (hsub hx).1).resolve_left (hsub hx).2)⟩
  · obtain ⟨a,b,hab,hsub⟩ := local_Ioo hU hUn
    exact ⟨a,b,hab,hsub, Or.inl (fun x hx => not_ne_iff.mp (fun h => he ⟨x,hsub hx,h⟩))⟩
lemma pair_ne_open {k : ℕ} (F : Fin k → ℝ → E) (hF : ∀ i, Continuous (F i)) :
    IsOpen {t | Injective (fun i => F i t)} := by
  have heq : {t | Injective (fun i => F i t)} =
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {t | F i t ≠ F j t} := by
    ext t
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h _ _ hne he => hne (h he), fun h i j he => by by_contra hn; exact h i j hn he⟩
  rw [heq]
  exact isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (fun j =>
    isOpen_iInter_of_finite (fun _ => isOpen_ne_fun (hF i) (hF j))))
set_option maxHeartbeats 600000 in
lemma no_three {M : Set E} (h2 : CanAvoid 1 M) (h3 : CanAvoid 2 M)
    (f : unitInterval → E) (hf : Continuous f) (hfi : Injective f)
    (T : Fin 3 → E ≃ᵢ E) (hT : Injective (fun i => range (T i ∘ f)))
    (hM : ∀ i t, T i (f t) ∈ M) : False := by
  let p := projIcc (0 : ℝ) 1 zero_le_one
  let u : ℝ → E := f ∘ p
  have hu : Continuous u := hf.comp continuous_projIcc
  let A (i : Fin 3) : E →ᵃ[ℝ] E := (T i).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  let F (i : Fin 3) := A i ∘ u
  have eq (i) (t) : F i t = T i (f (p t)) := rfl
  have hFi (i : Fin 3) : Continuous (F i) := (T i).continuous.comp hu
  have hI (i : Fin 3) : InjOn (F i) (Ioo (0 : ℝ) 1) := by
    intro a ha b hb hab
    rw [eq, eq] at hab
    have e := congrArg Subtype.val (hfi ((T i).injective hab))
    simpa only [p, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ha),
      projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hb)] using e
  have hA : Injective A := by
    intro i j hij
    apply hT
    apply congrArg (fun g : unitInterval → E => range g)
    funext t
    exact congrArg (fun a : E →ᵃ[ℝ] E => a (f t)) hij
  have hn3 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ¬ Injective (fun i => F i t) := by
    intro hi
    obtain ⟨a,b,hab,hsub⟩ := local_Ioo (isOpen_Ioo.inter (pair_ne_open F hFi)) ⟨t,ht,hi⟩
    obtain ⟨C,v,hv,hC⟩ := all_repr u hu
    have hEq (i : Fin 3) : (A i).comp C ∘ v = F i := by
      funext t
      exact congrArg (A i) (congrFun hC t)
    apply h3 a b hab (fun i => (A i).comp C) v hv
    · intro i; rw [hEq]; exact hFi i
    · intro i; rw [hEq]; exact (hI i).mono (hsub.trans inter_subset_left)
    · intro t ht
      have hEq' (i : Fin 3) : (A i).comp C (v t) = F i t := congrFun (hEq i) t
      have hh : Injective (fun i => F i t) := (hsub ht).2
      simpa only [hEq'] using hh
    · intro t _ i
      change ((A i).comp C ∘ v) t ∈ M
      rw [hEq, eq]; exact hM i _
  let U := Ioo (0 : ℝ) 1 ∩ {t | F 0 t ≠ F 1 t}
  have Uo : IsOpen U := isOpen_Ioo.inter (isOpen_ne_fun (hFi 0) (hFi 1))
  have UN : U.Nonempty := by
    by_contra h
    have hs : EqOn (F 0) (F 1) (Ioo (0 : ℝ) 1) := by
      intro t ht
      by_contra hne
      exact h ⟨t,ht,hne⟩
    have hc := hs.closure (hFi 0) (hFi 1)
    rw [closure_Ioo zero_ne_one] at hc
    apply (show (0 : Fin 3) ≠ 1 by decide)
    apply hT
    apply congrArg (fun g : unitInterval → E => range g)
    funext t
    have he := hc t.property
    rw [eq, eq] at he
    change T 0 (f t) = T 1 (f t)
    simpa only [p, projIcc_of_mem zero_le_one t.property, Subtype.eta] using he
  have cov (t : ℝ) (ht : t ∈ U) : F 2 t = F 0 t ∨ F 2 t = F 1 t := by
    by_contra! hb
    apply hn3 t ht.1
    have h01 : F 0 t ≠ F 1 t := ht.2
    intro i j he
    fin_cases i <;> fin_cases j <;>
      (first | rfl | exact (h01 he).elim | exact (h01 he.symm).elim | exact (hb.1 he).elim |
        exact (hb.1 he.symm).elim | exact (hb.2 he).elim | exact (hb.2 he.symm).elim)
  obtain ⟨a,b,hab,hsub,hs⟩ := collision Uo UN (hFi 2) (hFi 0) cov
  have hx : ∃ i : Fin 3, i ≠ 2 ∧ EqOn (F 2) (F i) (Ioo a b) :=
    hs.elim (fun h => ⟨0, by decide, h⟩) (fun h => ⟨1, by decide,h⟩)
  obtain ⟨i,hi,hEq⟩ := hx
  obtain ⟨C,v,hv,hC⟩ := affine_repr hu (nonempty_Ioo.mpr hab) (A 2) (A i)
    (fun h => hi (hA h.symm)) hEq
  let f2 : Fin 2 → Fin 3 := ![0,1]
  have hE (j : Fin 2) : EqOn ((A (f2 j)).comp C ∘ v) (F (f2 j)) (Ioo a b) := by
    intro t ht
    exact congrArg (A (f2 j)) (hC ht)
  apply h2 a b hab (fun j => (A (f2 j)).comp C) v hv
  · intro j
    have hc : Continuous C := by
      have he : (C : (Fin 2 → ℝ) → E) = fun x => C.linear x + C 0 := by
        funext x
        simpa [vadd_eq_add] using C.map_vadd 0 x
      rw [he]
      exact C.linear.continuous_of_finiteDimensional.add continuous_const
    exact (T (f2 j)).continuous.comp (hc.comp hv)
  · intro j s hs t ht he
    exact hI (f2 j) (hsub hs).1 (hsub ht).1 ((hE j hs).symm.trans (he.trans (hE j ht)))
  · intro t ht j k he
    have hh : F (f2 j) t = F (f2 k) t := (hE j ht).symm.trans (he.trans (hE k ht))
    have hne : F 0 t ≠ F 1 t := (hsub ht).2
    fin_cases j <;> fin_cases k <;> (first | rfl | exact (hne hh).elim | exact (hne hh.symm).elim)
  · intro t ht j
    change ((A (f2 j)).comp C ∘ v) t ∈ M
    rw [hE j ht, eq]
    exact hM _ _

abbrev e₂ : Fin 120 ≃ Fin (1+1) × Fin 60 := (finProdFinEquiv (m := 2) (n := 60)).symm
abbrev e₃ : Fin 120 ≃ Fin (2+1) × Fin 40 := (finProdFinEquiv (m := 3) (n := 40)).symm
lemma choose_params : ∃ c : Params 28800 120, c ∉ bad e₂ ∧ c ∉ bad e₃ := by
  have h₂ := dim_bad (l := 28800) e₂ (by decide)
  have h₃ := dim_bad (l := 28800) e₃ (by decide)
  have hlt : dimH (bad (l := 28800) e₂ ∪ bad e₃) < Module.finrank ℝ (Params 28800 120) := by
    rw [dimH_union, max_lt_iff]
    exact ⟨h₂,h₃⟩
  obtain ⟨c,hc⟩ := (dense_compl_of_dimH_lt_finrank hlt).nonempty
  exact ⟨c,(not_or.mp hc)⟩
end OMA.Mo434432

open OMA.Mo434432
set_option maxHeartbeats 1200000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_434432.main) := by
  intro h
  obtain ⟨c,h₂,h₃⟩ := choose_params
  let p := poly c
  let M := range (radial p)
  have hn : ∀ x ∈ M, x ≠ 0 := by rintro _ ⟨x,rfl⟩; exact radial_ne p x
  have hni : InjOn normalize M := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    rw [normalize_radial, normalize_radial] at he
    rw [show x = y from Subtype.ext he]
  have hm : ∀ x ∈ M, Real.log ‖x‖ = poly c (normalize x) := by
    rintro _ ⟨x,rfl⟩
    rw [radial_norm, Real.log_exp, normalize_radial]
  have h2 : CanAvoid 1 M := avoids e₂ (by decide) h₂ hn hni hm
  have h3 : CanAvoid 2 M := avoids e₃ (by decide) h₃ hn hni hm
  have he := radial_emb (cont_poly c)
  obtain ⟨γ,hγ,hinj,hcon⟩ := h Sph (radial p) he.isEmbedding he.isImmersion
  choose T hT using hcon 0
  let f : unitInterval → E := fun t => γ 0 t
  have hf : Continuous f := continuousOn_iff_continuous_restrict.mp (hγ 0).1.1.continuousOn
  have hfi : Injective f := fun i j hij => Subtype.ext ((hγ 0).1.2.1 i.2 j.2 hij)
  have hfR : range f = γ 0 '' S_mo_434432.parameterInterval := range_restrict _ _
  have hr (i : Fin 3) : range (T i ∘ f) = γ i '' S_mo_434432.parameterInterval := by
    rw [range_comp, hfR, hT i]
  refine no_three h2 h3 f hf hfi T
    (fun i j eq => hinj ((hr i).symm.trans (eq.trans (hr j)))) ?_
  intro i t
  apply (hγ i).2
  rw [← hr i]
  exact ⟨t,rfl⟩
