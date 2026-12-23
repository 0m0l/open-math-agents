import OMAStatements.S_mo_83228
open OMA.S_mo_83228
open Henon MeasureTheory Set Metric
open scoped RealInnerProductSpace ContDiff

namespace OMA.S_mo_83228.Henon
variable {n : ℕ} {a p : ℝ} {u : X n → ℝ}


private lemma sym (x y : (H a p u)) : Q x y = Q y x := by
  unfold Q energy mass
  rw [real_inner_comm x.val.2.1, real_inner_comm x.val.2.2]

private lemma plus (x y z : (H a p u)) : Q (x + y) z = Q x z + Q y z := by
  simp only [Q, energy, mass, Submodule.coe_add, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

private lemma minus (x y z : (H a p u)) : Q (x - y) z = Q x z - Q y z := by
  simp only [Q, energy, mass, Submodule.coe_sub, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
  ring

private lemma scale (c : ℝ) (x y : (H a p u)) : Q (c • x) y = c * Q x y := by
  simp only [Q, energy, mass, Submodule.coe_smul_of_tower, Prod.smul_fst, Prod.smul_snd,
    real_inner_smul_left]
  ring

private lemma orthSpan {d : Set (H a p u)} {x y : (H a p u)} (hx : x ∈ Submodule.span ℝ d)
    (h : ∀ z ∈ d, Q z y = 0) : Q x y = 0 := by
  induction hx using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => simp [Q, energy, mass]
  | add x z _ _ h1 h2 => rw [plus, h1, h2, add_zero]
  | smul c z _ hz => rw [scale, hz, mul_zero]

private structure Frame (d : Set (H a p u)) : Prop where
  fin : d.Finite
  reg : ∀ v ∈ d, Q v v ≠ 0
  orth : ∀ v ∈ d, ∀ w ∈ d, v ≠ w → Q v w = 0

private lemma Frame.restrict {d e : Set (H a p u)} (h : Frame d) (he : e ⊆ d) : Frame e :=
  ⟨h.fin.subset he, fun v hv => h.reg v (he hv),
    fun v hv w hw => h.orth v (he hv) w (he hw)⟩

private lemma Frame.extend {d : Set (H a p u)} (h : Frame d) {x : (H a p u)} (hx : Q x x ≠ 0)
    (ho : ∀ v ∈ d, Q x v = 0) : Frame (insert x d) := by
  refine ⟨h.fin.insert x, ?_, ?_⟩
  · rintro v (rfl | hv)
    · exact hx
    · exact h.reg v hv
  · rintro v (rfl | hv) w (rfl | hw) hn
    · exact (hn rfl).elim
    · exact ho w hw
    · rw [sym]; exact ho v hv
    · exact h.orth v hv w hw hn

private lemma Frame.clean {d : Set (H a p u)} (h : Frame d) (x : (H a p u)) :
    ∃ r : (H a p u), x - r ∈ Submodule.span ℝ d ∧ ∀ v ∈ d, Q r v = 0 := by
  induction d, h.fin using Set.Finite.induction_on with
  | empty => exact ⟨x, by simp, by simp⟩
  | @insert y s hy _ ih =>
    obtain ⟨r, hr, hor⟩ := ih (h.restrict (subset_insert y s))
    let c := Q r y / Q y y
    refine ⟨r - c • y, ?_, ?_⟩
    · rw [sub_sub_eq_add_sub, add_sub_right_comm]
      exact Submodule.add_mem _ (Submodule.span_mono (subset_insert y s) hr)
        (Submodule.smul_mem _ c (Submodule.subset_span (mem_insert y s)))
    · rintro v (rfl | hv)
      · rw [minus, scale, div_mul_cancel₀ _ (h.reg _ (mem_insert _ _)), sub_self]
      · rw [minus, scale, hor v hv, h.orth y (mem_insert _ _) v (mem_insert_of_mem _ hv)
          (by rintro rfl; contradiction), mul_zero, sub_zero]

private lemma Frame.trivial {d : Set (H a p u)} (h : Frame d) {x : (H a p u)}
    (hx : x ∈ Submodule.span ℝ d) (ho : ∀ v ∈ d, Q x v = 0) : x = 0 := by
  revert x
  induction d, h.fin using Set.Finite.induction_on with
  | empty => intro x hx _; simpa using hx
  | @insert y s hy _ ih =>
    intro x hx ho
    obtain ⟨c, z, hz, rfl⟩ := Submodule.mem_span_insert.mp hx
    have hz' : Q z y = 0 := orthSpan hz fun v hv =>
      h.orth v (mem_insert_of_mem _ hv) y (mem_insert _ _) (by rintro rfl; contradiction)
    have hc := ho y (mem_insert _ _)
    rw [plus, scale, hz', add_zero] at hc
    have hc0 := (mul_eq_zero.mp hc).resolve_right (h.reg y (mem_insert _ _))
    simp only [hc0, zero_smul, zero_add] at ho ⊢
    exact ih (h.restrict (subset_insert y s)) hz fun v hv => ho v (mem_insert_of_mem _ hv)

private lemma positive [NeZero n] {U : (H a p u)} (hu : Solution U) : 0 < mass U U := by
  apply real_inner_self_pos.mpr
  intro hz
  have hrep := hu.2.2.2.2.1
  have hzero : ∀ᵐ x ∂μ n, U.val.2.2 x = 0 := by
    rw [hz]
    exact Lp.coeFn_zero ℝ 2 (μ n)
  have hn : ∀ᵐ x ∂μ n, x ≠ 0 := ae_restrict_of_ae (volume.ae_ne 0)
  have hb : volume (B n) ≠ 0 := (measure_ball_pos volume (0 : X n) zero_lt_one).ne'
  obtain ⟨x, hx, ⟨_, _, hw⟩, h0, hne⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hb (hrep.and (hzero.and hn))
  have hux := hu.2.1 x hx
  have hwpos : 0 < weight a p u x :=
    mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _) (Real.rpow_pos_of_pos hux _)
  exact (mul_pos (Real.sqrt_pos.2 hwpos) hux).ne' (hw.symm.trans h0)

private lemma tangent {U : (H a p u)} (hu : Solution U) (hp : 1 < p) (v : (H a p u)) :
    Q v U = 0 ↔ mass U v = 0 := by
  rw [sym, Q, hu.2.2.2.2.2, ← one_sub_mul, mul_eq_zero]
  exact or_iff_right (sub_ne_zero.mpr hp.ne)

/-- Split a null direction into an orthogonal pair of opposite signs. -/
private lemma hyperbolic {d : Set (H a p u)} (hd : Frame d)
    (h : ¬ ZeroEigenvalue a p u) {x : (H a p u)} (hx : x ≠ 0)
    (hn : Q x x = 0) (ho : ∀ v ∈ d, Q x v = 0) :
    ∃ b c : (H a p u), Frame (insert b (insert c d)) ∧
      x ∈ Submodule.span ℝ ({b, c} : Set (H a p u)) := by
  obtain ⟨w, hw⟩ : ∃ w : (H a p u), Q x w ≠ 0 := by
    by_contra! he
    exact h ⟨x, hx, he⟩
  obtain ⟨y, hy, hoy⟩ := hd.clean w
  have hxy : Q y x ≠ 0 := by
    have he := orthSpan hy (fun z hz => (sym z x).trans (ho z hz))
    rw [minus, sym w x] at he
    exact (sub_eq_zero.mp he) ▸ hw
  let t := Q y y / (2 * Q y x)
  let z := y - t • x
  have hzx : Q z x = Q y x := by
    unfold z
    rw [minus, scale, hn, mul_zero, sub_zero]
  have hzz : Q z z = 0 := by
    change Q (y - t • x) z = 0
    rw [minus, scale, sym x z, hzx, sym y z]
    unfold z t
    rw [minus, scale, sym x y]
    field_simp
    ring
  have hoz : ∀ v ∈ d, Q z v = 0 := by
    intro v hv
    unfold z
    rw [minus, scale, hoy v hv, ho v hv, mul_zero, sub_zero]
  have h₁ : Q (z + x) (z + x) ≠ 0 := by
    rw [plus, sym z (z + x), sym x (z + x), plus, plus, hzz, hn, sym x z, hzx]
    exact fun he => hxy (by linarith)
  have h₂ : Q (z - x) (z - x) ≠ 0 := by
    rw [minus, sym z (z - x), sym x (z - x), minus z x z, minus z x x, hzz, hn, sym x z, hzx]
    exact fun he => hxy (by linarith)
  refine ⟨z - x, z + x, (hd.extend h₁ ?_).extend h₂ ?_, ?_⟩
  · intro v hv
    rw [plus, hoz v hv, ho v hv, add_zero]
  · rintro v (rfl | hv)
    · rw [minus, sym z (z + x), sym x (z + x), plus, plus, hzz, hn, sym x z]
      ring
    · rw [minus, hoz v hv, ho v hv, sub_zero]
  · let S := Submodule.span ℝ ({z - x, z + x} : Set (H a p u))
    have hm : z - x ∈ S := Submodule.subset_span (by simp)
    have hp : z + x ∈ S := Submodule.subset_span (by simp)
    have he : (2 : ℝ)⁻¹ • ((z + x) - (z - x)) = x := by module
    have hm2 := S.smul_mem (2 : ℝ)⁻¹ (S.sub_mem hp hm)
    rw [he] at hm2
    exact hm2

private lemma cover (h : ¬ ZeroEigenvalue a p u) {U : (H a p u)} (hU : Q U U ≠ 0)
    {s : Set (H a p u)} (hs : s.Finite) :
    ∃ d : Set (H a p u), Frame d ∧ U ∈ d ∧ s ⊆ Submodule.span ℝ d := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    have h0 : Frame (∅ : Set (H a p u)) := ⟨finite_empty, by simp, by simp⟩
    exact ⟨_, h0.extend hU (by simp), mem_insert _ _, empty_subset _⟩
  | @insert x s _ _ ih =>
    obtain ⟨d, hd, hud, hsd⟩ := ih
    obtain ⟨r, hr, ho⟩ := hd.clean x
    suffices ∃ e : Set (H a p u), Frame e ∧ d ⊆ e ∧ r ∈ Submodule.span ℝ e by
      obtain ⟨e, he, hde, hre⟩ := this
      have hle : Submodule.span ℝ d ≤ Submodule.span ℝ e := Submodule.span_mono hde
      refine ⟨e, he, hde hud, insert_subset ?_ (fun v hv => hle (hsd hv))⟩
      simpa using (Submodule.span ℝ e).add_mem (hle hr) hre
    by_cases hr0 : r = 0
    · exact ⟨d, hd, Subset.rfl, by simp [hr0]⟩
    by_cases hn : Q r r = 0
    · obtain ⟨b, c, hf, hm⟩ := hyperbolic hd h hr0 hn ho
      refine ⟨_, hf, (subset_insert c d).trans (subset_insert _ _), ?_⟩
      exact Submodule.span_mono (by rintro v (rfl | hv); exact Or.inl rfl; exact Or.inr (Or.inl hv) :
        ({b, c} : Set (H a p u)) ⊆ insert b (insert c d)) hm
    · exact ⟨_, hd.extend hn ho, subset_insert _ _, Submodule.subset_span (mem_insert _ _)⟩

private lemma criterion {U : (H a p u)} (hu : Solution U) (hp : 1 < p) (hU : Q U U ≠ 0) :
    ¬ ZeroEigenvalue a p u ↔ DiagonalTest U := by
  constructor
  · intro h s hs ht
    obtain ⟨d, hd, hud, hsd⟩ := cover h hU hs
    let e := d \ {U}
    have he : e ⊆ d := sdiff_subset
    have heo : ∀ v ∈ e, Q v U = 0 := fun v hv => hd.orth v hv.1 U hud hv.2
    refine ⟨e, hd.fin.subset he, ?_, fun v hv =>
      ⟨(tangent hu hp v).mp (heo v hv), hd.reg v (he hv)⟩, (hd.restrict he).orth⟩
    intro v hv
    have hi : d ⊆ insert U e := by
      intro w hw
      by_cases hw' : w = U
      · exact Or.inl hw'
      · exact Or.inr ⟨hw, hw'⟩
    obtain ⟨c, z, hz, heq⟩ := Submodule.mem_span_insert.mp (Submodule.span_mono hi (hsd hv))
    have hq := (tangent hu hp v).mpr (ht v hv)
    rw [heq, plus, scale, orthSpan hz heo, add_zero] at hq
    rw [heq, (mul_eq_zero.mp hq).resolve_right hU, zero_smul, zero_add]
    exact hz
  · rintro ht ⟨x, hx, hq⟩
    obtain ⟨d, hd, hs, hr, ho⟩ := ht {x} (finite_singleton x) (by
      simpa using (tangent hu hp x).mp (hq U))
    have hf : Frame d := ⟨hd, fun v hv => (hr v hv).2, ho⟩
    exact hx (hf.trivial (hs (mem_singleton x)) fun v _ => hq v)


/-- The pointwise multiplier identity is linear on the test graph. -/
private lemma weightedSpan {g : Graph n}
    (hg : g ∈ Submodule.span ℝ {g | ∃ f : X n → ℝ, ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧ tsupport f ⊆ B n ∧ Represents a p u f g}) :
    ∀ᵐ x ∂μ n, g.2.2 x = Real.sqrt (weight a p u x) * g.1 x := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨f, _, _, _, hf⟩ := hg
    filter_upwards [hf] with x hx
    rw [hx.1, hx.2.2]
  | zero =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (μ n)] with x hx
    change (0 : Lp ℝ 2 (μ n)) x = _ * (0 : Lp ℝ 2 (μ n)) x
    rw [hx]
    simp
  | add g h _ _ hg hh =>
    filter_upwards [hg, hh, Lp.coeFn_add g.2.2 h.2.2, Lp.coeFn_add g.1 h.1]
      with x hx hy hz hw
    simp only [Prod.fst_add, Prod.snd_add, hz, hw, Pi.add_apply, hx, hy, mul_add]
  | smul c g _ hg =>
    filter_upwards [hg, Lp.coeFn_smul c g.2.2, Lp.coeFn_smul c g.1] with x hx hy hz
    simp only [Prod.smul_fst, Prod.smul_snd, hy, hz, Pi.smul_apply, smul_eq_mul, hx]
    ring

private lemma bound {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x ∈ B n, weight a p u x ≤ M)
    (v : (H a p u)) : mass v v ≤ M * ‖v.val.1‖ ^ 2 := by
  have hc : IsClosed {g : Graph n | ‖g.2.2‖ ≤ Real.sqrt M * ‖g.1‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hv := v.property
  unfold dirichlet at hv
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hv
  have hn : ‖v.val.2.2‖ ≤ Real.sqrt M * ‖v.val.1‖ := by
    refine closure_minimal ?_ hc hv
    intro g hg
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have ha : ∀ᵐ x ∂μ n, x ∈ B n := ae_restrict_mem measurableSet_ball
    filter_upwards [weightedSpan hg, ha] with x hx hxb
    rw [hx, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hb x hxb)) (norm_nonneg _)
  rw [mass, real_inner_self_eq_norm_sq]
  simpa only [mul_pow, Real.sq_sqrt hM] using pow_le_pow_left₀ (norm_nonneg _) hn 2

private lemma gap {U : (H a p u)} (hneg : Q U U < 0) (hp : 1 < p)
    (M : ℝ) (φ : Lp ℝ 2 (μ n)) (hm : 0 ≤ M) (hb : ∀ x ∈ B n, weight a p u x ≤ M)
    (hg : ∀ v : (H a p u), v ≠ 0 → ⟪v.val.1, φ⟫ = 0 →
      p * M * ‖v.val.1‖ ^ 2 < energy v v) : ¬ ZeroEigenvalue a p u := by
  have pos : ∀ v : (H a p u), v ≠ 0 → ⟪v.val.1, φ⟫ = 0 → 0 < Q v v := by
    intro v hv ho
    apply sub_pos.mpr
    apply lt_of_le_of_lt _ (hg v hv ho)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound hm hb v) (by linarith)
  have hU : U ≠ 0 := by
    rintro rfl
    simp [Q, energy, mass] at hneg
  have hu : ⟪U.val.1, φ⟫ ≠ 0 := fun he => hneg.not_gt (pos U hU he)
  rintro ⟨v, hv, he⟩
  let c := ⟪v.val.1, φ⟫ / ⟪U.val.1, φ⟫
  have hn : v - c • U ≠ 0 := by
    intro hz
    have hvu := he U
    rw [sub_eq_zero.mp hz, scale] at hvu
    have hc := (mul_eq_zero.mp hvu).resolve_right hneg.ne
    exact hv (by simpa [hc] using sub_eq_zero.mp hz)
  have ho : ⟪(v - c • U).val.1, φ⟫ = 0 := by
    simp only [Submodule.coe_sub, Prod.fst_sub, Submodule.coe_smul_of_tower,
      Prod.smul_fst, inner_sub_left, real_inner_smul_left, c, div_mul_cancel₀ _ hu, sub_self]
  have hq := pos _ hn ho
  rw [minus, he, scale, sym U _, minus, he, scale] at hq
  nlinarith only [hq, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hneg.le]

end OMA.S_mo_83228.Henon

theorem OMA.solution : type_of% @OMA.S_mo_83228.main := by
  intro n inst a p _ha hp u U hu
  have hneg : Q U U < 0 := by
    rw [Q, hu.2.2.2.2.2, ← one_sub_mul]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hp) (Henon.positive hu)
  refine ⟨hneg, Henon.criterion hu hp hneg.ne, ?_, Henon.gap hneg hp⟩
  rintro hgap ⟨v, hv, he⟩
  have ht := (Henon.tangent hu hp v).mp (he U)
  exact (sub_pos.mpr (hgap v hv ht)).ne' (he v)
