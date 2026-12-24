import OMAStatements.S_mo_509598

open Filter Set Topology ContinuousLinearMap OMA.S_mo_509598.FormProduct
open scoped RealInnerProductSpace

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Uniform approximation in the form space by vectors from the range of j* j.
The extra coordinate in the open cover controls the small time corrections. -/
lemma correctors (j : V →L[ℝ] H) (hj : Function.Injective j) (hd : DenseRange j)
    (B C : V →L[ℝ] V) (z : ℝ → V) (t : ℝ) (hz : ContinuousOn z (Icc 0 t))
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Icc 0 t, ∃ q : V, ∀ b ∈ Icc 0 t, |b - a| < δ →
      ∀ s : ℝ, |s| < δ →
      ‖C (z b) - adjoint j (j q)‖ + |s| * (‖B q‖ + ‖C q‖ + ‖j q‖) < ε := by
  have hker : j.ker = ⊥ := LinearMap.ker_eq_bot.mpr hj
  have hda : DenseRange (adjoint j) := by
    rw [denseRange_iff_closure_range]
    change (↑((adjoint j).range.topologicalClosure) : Set V) = univ
    rw [← j.orthogonal_ker, hker, Submodule.bot_orthogonal_eq_top]
    rfl
  have hdj := hda.comp hd (adjoint j).continuous
  let U (q : V) : Set (Icc (0 : ℝ) t × ℝ) :=
    {p | ‖C (z p.1) - adjoint j (j q)‖ + |p.2| * (‖B q‖ + ‖C q‖ + ‖j q‖) < ε}
  have ho : ∀ q, IsOpen (U q) := by
    intro q
    have hzc : Continuous (fun p : Icc (0 : ℝ) t × ℝ => z p.1) :=
      (continuousOn_iff_continuous_domRestrict.mp hz).comp continuous_fst
    unfold U
    apply isOpen_lt _ continuous_const
    exact ((C.continuous.comp hzc).sub continuous_const).norm.add
      (continuous_snd.abs.mul continuous_const)
  have hc : IsCompact ((univ : Set (Icc (0 : ℝ) t)) ×ˢ ({0} : Set ℝ)) :=
    isCompact_univ.prod isCompact_singleton
  have hcov : (univ : Set (Icc (0 : ℝ) t)) ×ˢ ({0} : Set ℝ) ⊆ ⋃ q, U q := by
    rintro ⟨a,s⟩ ⟨_,hs⟩
    change s = 0 at hs
    subst s
    obtain ⟨q,hq⟩ := hdj.exists_dist_lt (C (z a)) he
    exact mem_iUnion.mpr ⟨q, by simpa [U, dist_eq_norm] using hq⟩
  obtain ⟨δ,hδ,hball⟩ := lebesgue_number_lemma_of_metric hc ho hcov
  refine ⟨δ,hδ,?_⟩
  intro a ha
  obtain ⟨q,hq⟩ := hball (⟨a,ha⟩,0) ⟨mem_univ _,rfl⟩
  refine ⟨q,?_⟩
  intro b hb hab s hs
  refine hq (show ((⟨b,hb⟩ : Icc (0 : ℝ) t),s) ∈ Metric.ball ((⟨a,ha⟩ : Icc (0 : ℝ) t),(0 : ℝ)) δ from ?_)
  simpa only [Metric.mem_ball, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, sub_zero,
    max_lt_iff] using And.intro hab hs


lemma orbit (j : V →L[ℝ] H) (D : V →L[ℝ] V)
    (T : ℝ → H →L[ℝ] H) (g : Generates j D T) (x f : H) (hf : Graph j D x f) :
    ∀ s ≥ 0, Graph j D (T s x) (T s f) ∧
      HasDerivWithinAt (fun r => T r x) (-(T s f)) (Ici s) s := by
  intro s hs
  have d := (T s).hasFDerivAt.comp_hasDerivWithinAt 0 ((g.generator x f).mp hf)
  rw [map_neg] at d
  have d0 : HasDerivWithinAt (fun r => T r (T s x)) (-(T s f)) (Ici 0) 0 := by
    apply d.congr
    · intro r hr
      simp only [Function.comp_apply, ← g.add r s hr hs, ← g.add s r hs hr, add_comm r s]
    · simp [g.zero]
  refine ⟨(g.generator _ _).mpr d0, ?_⟩
  have ds := d0.scomp_of_eq s (((hasDerivAt_id' s).sub_const s).hasDerivWithinAt
    (s := Ici s)) (fun r hr => show 0 ≤ r - s from sub_nonneg.mpr hr) (sub_self s).symm
  rw [one_smul] at ds
  apply ds.congr
  · intro r hr
    simp only [Function.comp_apply, ← g.add (r-s) s (sub_nonneg.mpr (show s ≤ r from hr)) hs, sub_add_cancel]
  · simp [g.zero]

lemma sumOrbit (j : V →L[ℝ] H) (B C : V →L[ℝ] V)
    (pos : ∀ u, 0 ≤ ⟪B u,u⟫)
    (form : ∀ u, ‖u‖ ^ 2 = ‖j u‖ ^ 2 + ⟪B u,u⟫)
    (sym : ∀ u, ⟪C u,u⟫ = ⟪B u,u⟫)
    (U : ℝ → H →L[ℝ] H) (g : Generates j (B+C) U) (x f : H) (hf : Graph j (B+C) x f) :
    ∃ z : ℝ → V, ContinuousOn z (Ici 0) ∧ (∀ s ≥ 0, j (z s) = U s x) ∧
      ∀ s ≥ 0, ∃ v : H, HasDerivWithinAt (fun r => U r x) v (Ici s) s ∧
        (B+C) (z s) + adjoint j v = 0 := by
  have o := orbit j (B+C) U g x f hf
  have ex : ∀ s : ℝ, ∃ u, 0 ≤ s → j u = U s x ∧ (B+C) u = adjoint j (U s f) := by
    intro s
    by_cases hs : 0 ≤ s
    · obtain ⟨u,hu⟩ := (o s hs).1
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => (hs h).elim⟩
  choose z hz using ex
  refine ⟨z, ?_, fun s hs => (hz s hs).1, fun s hs =>
    ⟨_, (o s hs).2, by rw [(hz s hs).2, map_neg, add_neg_cancel]⟩⟩
  intro s hs
  have tx := tendsto_iff_norm_sub_tendsto_zero.mp (g.cont x s hs).tendsto
  have tf := tendsto_iff_norm_sub_tendsto_zero.mp (g.cont f s hs).tendsto
  have lim := ((tx.pow 2).add (tf.mul tx)).sqrt
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, Real.sqrt_zero] at lim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [self_mem_nhdsWithin] with r hr
  let w := z r - z s
  have jw : j w = U r x - U s x := by rw [map_sub, (hz r hr).1, (hz s hs).1]
  have ew : (B+C) w = adjoint j (U r f - U s f) := by
    rw [map_sub, (hz r hr).2, (hz s hs).2, map_sub]
  have eq := congrArg (fun v => ⟪v,w⟫) ew
  simp only [add_apply, inner_add_left, sym, adjoint_inner_left, jw] at eq
  apply Real.le_sqrt_of_sq_le
  have bd := (le_abs_self _).trans (abs_real_inner_le_norm (U r f - U s f) (U r x - U s x))
  have fw := form w
  rw [jw] at fw
  change ‖w‖ ^ 2 ≤ ‖U r x - U s x‖ ^ 2 + ‖U r f - U s f‖ * ‖U r x - U s x‖
  linarith only [fw, eq, bd, pos w]

lemma rightBound (h L : ℝ) (hh : 0 ≤ h) (f : ℝ → ℝ) (cf : ContinuousOn f (Icc 0 h))
    (aux : ∀ s ∈ Ico 0 h, ∃ d, HasDerivWithinAt f d (Ici s) s ∧ d ≤ L) :
    f h ≤ f 0 + L*h := by
  have bd := image_le_of_deriv_right_le_deriv_boundary
    (f' := fun s => derivWithin f (Ici s) s) (B := fun s => f 0 + L*s) (B' := fun _ => L)
    cf (by
      intro s hs
      obtain ⟨d,hd,_⟩ := aux s hs
      rw [hd.derivWithin (uniqueDiffWithinAt_Ici _)]
      exact hd)
    (by simp) (by fun_prop)
    (by
      intro s _
      simpa using! (((hasDerivAt_id' s).const_mul L).const_add (f 0)).hasDerivWithinAt (s := Ici s))
    (by
      intro s hs
      obtain ⟨d,hd,db⟩ := aux s hs
      rw [hd.derivWithin (uniqueDiffWithinAt_Ici _)]
      exact db) (right_mem_Icc.mpr hh)
  exact bd

lemma OMA.S_mo_509598.FormProduct.Generates.contract {j : V →L[ℝ] H} {D : V →L[ℝ] V}
    {T : ℝ → H →L[ℝ] H} (g : Generates j D T) (pos : ∀ u, 0 ≤ ⟪D u,u⟫)
    (h : ℝ) (hh : 0 ≤ h) (x : H) : ‖T h x‖ ≤ ‖x‖ := by
  have cl : IsClosed {p : H | ‖T h p‖ ≤ ‖p‖} := isClosed_le (by fun_prop) (by fun_prop)
  suffices {p | ∃ f, Graph j D p f} ⊆ {p : H | ‖T h p‖ ≤ ‖p‖} from
    closure_minimal this cl (g.dense x)
  rintro p ⟨a,ha⟩
  have bd := rightBound h 0 hh (fun s => ‖T s p‖ ^ 2)
    (((g.cont p).mono Icc_subset_Ici_self).norm.pow 2) (by
      intro s hs
      obtain ⟨⟨u, hu, eu⟩, dv⟩ := orbit j D T g p a ha s hs.1
      refine ⟨_, dv.norm_sq, ?_⟩
      rw [← hu, inner_neg_right, ← j.adjoint_inner_right, ← eu, real_inner_comm]
      linarith [pos u])
  rw [g.zero, zero_mul, add_zero] at bd
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp bd

omit [CompleteSpace V] in
lemma diagPos {B C : V →L[ℝ] V} (pos : ∀ u, 0 ≤ ⟪B u,u⟫)
    (sym : ∀ u, ⟪C u,u⟫ = ⟪B u,u⟫) : ∀ u, 0 ≤ ⟪(B+C) u,u⟫ := by
  intro u
  rw [add_apply, inner_add_left, sym]
  exact add_nonneg (pos u) (pos u)

/-- Compare a semigroup orbit with a reference curve whose evolution
equation has residual at most ε in the dual form norm. Extend the
estimate from the operator domain to all initial data by closure. -/
lemma energy (j : V →L[ℝ] H) (D : V →L[ℝ] V)
    (pos : ∀ u, 0 ≤ ⟪D u, u⟫)
    (form : ∀ u, ‖u‖ ^ 2 = ‖j u‖ ^ 2 + ⟪D u, u⟫)
    (T : ℝ → H →L[ℝ] H) (g : Generates j D T)
    (h ε R : ℝ) (hh : 0 < h) (he : 0 < ε) (he1 : ε ≤ 1)
    (y : ℝ → H) (yc : ContinuousOn y (Icc 0 h))
    (yd : ∀ s ∈ Ico 0 h, ∃ w : V, ∃ v : H, j w = y s ∧ HasDerivWithinAt y v (Ici s) s ∧
      ‖D w + adjoint j v‖ ≤ ε ∧ ‖y s‖ ≤ R)
    (x : H) :
    ‖T h x - y h‖ ^ 2 ≤ ‖x - y 0‖ ^ 2 + 2 * ε * ((‖x‖ + R)^2 + 1) * h := by
  have cl : IsClosed {p : H | ‖T h p - y h‖ ^ 2 ≤ ‖p - y 0‖ ^ 2 +
      2 * ε * ((‖p‖ + R)^2 + 1) * h} := isClosed_le (by fun_prop) (by fun_prop)
  suffices {p | ∃ f, Graph j D p f} ⊆ {p : H | ‖T h p - y h‖ ^ 2 ≤ ‖p - y 0‖ ^ 2 +
      2 * ε * ((‖p‖ + R)^2 + 1) * h} from closure_minimal this cl (g.dense x)
  intro p hp
  obtain ⟨a,ha⟩ := hp
  let f := fun s => ‖T s p - y s‖ ^ 2
  have cf : ContinuousOn f (Icc 0 h) :=
    (((g.cont p).mono Icc_subset_Ici_self).sub yc).norm.pow 2
  have aux : ∀ s ∈ Ico 0 h, ∃ d, HasDerivWithinAt f d (Ici s) s ∧ d ≤ 2 * ε * ((‖p‖ + R)^2 + 1) := by
    intro s hs
    obtain ⟨⟨u, hu, eu⟩, dv⟩ := orbit j D T g p a ha s hs.1
    let v := -(T s a)
    have ev : D u + adjoint j v = 0 := by simp [v, eu]
    obtain ⟨w, b, hw, db, rb, yr⟩ := yd s hs
    refine ⟨_, (dv.sub db).norm_sq, ?_⟩
    let e := u - w
    let r := D w + adjoint j b
    have je : j e = T s p - y s := by simp only [e, map_sub, hu, hw]
    have eq : adjoint j (v - b) = -r - D e := by
      dsimp [e,r]
      rw [map_sub, map_sub, show adjoint j v = -D u by exact eq_neg_of_add_eq_zero_right ev]
      abel
    have bound : ‖j e‖ ≤ ‖p‖ + R := by
      rw [je]
      exact (norm_sub_le _ _).trans (add_le_add (g.contract pos s hs.1 p) yr)
    have b1 : ⟪e, -r⟫ ≤ ‖e‖ * ε := by
      exact (le_abs_self _).trans ((abs_real_inner_le_norm e (-r)).trans
        (mul_le_mul_of_nonneg_left (by rw [norm_neg]; exact rb) (norm_nonneg _)))
    have b2 : ‖e‖ ≤ (‖p‖ + R)^2 + ⟪D e,e⟫ + 1 := by
      nlinarith [form e, pow_le_pow_left₀ (norm_nonneg _) bound 2, sq_nonneg (‖e‖ - 1)]
    change 2 * ⟪T s p - y s, v - b⟫ ≤ _
    rw [← je, ← j.adjoint_inner_right, eq, inner_sub_right, ← real_inner_comm e (D e)]
    nlinarith only [b1, mul_le_mul_of_nonneg_right b2 he.le,
      mul_le_mul_of_nonneg_right he1 (pos e)]
  let L := 2 * ε * ((‖p‖ + R)^2 + 1)
  have bd := rightBound h L hh.le f cf aux
  dsimp [f] at bd
  rw [g.zero] at bd
  exact bd


/-- On the S leg use the reference U(a)x - s j(q). On the T leg use
U(a+s)x - (h-s) j(q). They meet exactly and the correction vanishes
at both outside endpoints. The two residuals are small because j* j q
approximates C z throughout this time step. -/
lemma splitStep (j : V →L[ℝ] H) (B C : V →L[ℝ] V)
    (pos : ∀ u, 0 ≤ ⟪B u,u⟫)
    (form : ∀ u, ‖u‖ ^ 2 = ‖j u‖ ^ 2 + ⟪B u,u⟫)
    (sym : ∀ u, ⟪C u,u⟫ = ⟪B u,u⟫)
    (T S U : ℝ → H →L[ℝ] H) (gt : Generates j B T) (gs : Generates j C S)
    (gu : Generates j (B+C) U) (x : H) (z : ℝ → V)
    (hz : ∀ s ≥ 0, j (z s) = U s x)
    (dz : ∀ s ≥ 0, ∃ v : H, HasDerivWithinAt (fun r => U r x) v (Ici s) s ∧
      (B+C) (z s) + adjoint j v = 0)
    (a h ε : ℝ) (ha : 0 ≤ a) (hh : 0 < h) (he : 0 < ε) (he1 : ε ≤ 1)
    (q : V) (hq : ∀ b ∈ Icc a (a+h), ∀ r ∈ Icc 0 h,
      ‖C (z b) - adjoint j (j q)‖ + |r| * (‖B q‖ + ‖C q‖ + ‖j q‖) < ε)
    (p : H) (hp : ‖p‖ ≤ ‖x‖) :
    ‖T h (S h p) - U (a+h) x‖ ^ 2 ≤ ‖p - U a x‖ ^ 2 +
      4 * ε * ((‖x‖ + (‖x‖ + 1))^2 + 1) * h := by
  have est : ∀ b ∈ Icc a (a+h), ∀ r ∈ Icc 0 h,
      ‖C (z b) - adjoint j (j q)‖ + ‖r • B q‖ ≤ ε ∧
      ‖C (z b) - adjoint j (j q)‖ + ‖r • C q‖ ≤ ε ∧
      ‖U b x - r • j q‖ ≤ ‖x‖ + 1 := by
    intro b hb r hr
    have k := hq b hb r hr
    rw [mul_add, mul_add] at k
    have nB := mul_nonneg (abs_nonneg r) (norm_nonneg (B q))
    have nC := mul_nonneg (abs_nonneg r) (norm_nonneg (C q))
    have nj := mul_nonneg (abs_nonneg r) (norm_nonneg (j q))
    rw [norm_smul, norm_smul, Real.norm_eq_abs]
    refine ⟨by linarith, by linarith, (norm_sub_le _ _).trans
      (add_le_add (gu.contract (diagPos pos sym) b (ha.trans hb.1) x) ?_)⟩
    rw [norm_smul, Real.norm_eq_abs]
    linarith [norm_nonneg (C (z b) - adjoint j (j q))]
  have first := energy j C (by intro u; rw [sym]; exact pos u)
    (by intro u; rw [sym]; exact form u) S gs h ε (‖x‖+1) hh he he1
    (fun s => U a x - s • j q) (by fun_prop) (by
      intro s hs
      obtain ⟨_, e, l⟩ := est a (left_mem_Icc.mpr (by linarith)) s (Ico_subset_Icc_self hs)
      refine ⟨z a - s • q, -(j q), by simp [hz a ha], ?_, ?_, l⟩
      · apply HasDerivAt.hasDerivWithinAt
        simpa using! (hasDerivAt_const s (U a x)).sub ((hasDerivAt_id' s).smul_const (j q))
      · rw [map_sub, map_smul, map_neg, show C (z a) - s • C q + -adjoint j (j q) =
            C (z a) - adjoint j (j q) - s • C q by abel]
        exact (norm_sub_le _ _).trans e) p
  have cy : ContinuousOn (fun s => U (a+s) x) (Icc 0 h) :=
    (gu.cont x).comp (by fun_prop : ContinuousOn (fun s => a+s) (Icc 0 h))
      (fun s hs => add_nonneg ha hs.1)
  have second := energy j B pos form T gt h ε (‖x‖+1) hh he he1
    (fun s => U (a+s) x - (h-s) • j q) (cy.sub (by fun_prop)) (by
      intro s hs
      obtain ⟨v,dv,ev⟩ := dz (a+s) (add_nonneg ha hs.1)
      obtain ⟨e, _, l⟩ := est (a+s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        (h-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      refine ⟨z (a+s) - (h-s) • q, v + j q, by simp [hz _ (add_nonneg ha hs.1)], ?_, ?_, l⟩
      · have dc := dv.scomp s (((hasDerivAt_id' s).const_add a).hasDerivWithinAt (s := Ici s))
          (fun r hr => show a+s ≤ a+r from add_le_add_right hr a)
        simpa [Function.comp_def, sub_neg_eq_add] using!
          dc.sub (((hasDerivAt_id' s).const_sub h).smul_const (j q)).hasDerivWithinAt
      · rw [add_apply] at ev
        rw [map_sub, map_smul, map_add, show adjoint j v = -(B (z (a+s)) + C (z (a+s))) from
          eq_neg_of_add_eq_zero_right ev]
        rw [show B (z (a+s)) - (h-s) • B q + (-(B (z (a+s)) + C (z (a+s))) + adjoint j (j q)) =
          -(C (z (a+s)) - adjoint j (j q)) - (h-s) • B q by abel]
        exact (norm_sub_le _ _).trans (by rw [norm_neg]; exact e)) (S h p)
  simp only [zero_smul, sub_zero, sub_self, add_zero] at first second
  have inc : ∀ y : H, ‖y‖ ≤ ‖x‖ → 2 * ε * ((‖y‖ + (‖x‖+1))^2 + 1) * h ≤
      2 * ε * ((‖x‖ + (‖x‖+1))^2 + 1) * h := by
    intro y hy
    gcongr
  linarith only [first, second, inc p hp, inc _ ((gs.contract (fun u => (sym u).symm ▸ pos u) h hh.le p).trans hp)]

omit [CompleteSpace H] in
lemma extendLimit (P : ℕ → H →L[ℝ] H) (L : H →L[ℝ] H) (D : Set H) (hd : Dense D)
    (hp : ∀ n x, ‖P n x‖ ≤ ‖x‖) (hl : ∀ x, ‖L x‖ ≤ ‖x‖)
    (h : ∀ x ∈ D, Tendsto (fun n => P n x) atTop (𝓝 (L x))) (x : H) :
    Tendsto (fun n => P n x) atTop (𝓝 (L x)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨y,hy,hxy⟩ := hd.exists_dist_lt x h3
  filter_upwards [Metric.tendsto_nhds.mp (h y hy) _ h3] with n hn
  have h₁ : dist (P n x) (P n y) ≤ dist x y := by
    simpa only [dist_eq_norm, map_sub] using hp n (x - y)
  have h₂ : dist (L y) (L x) ≤ dist x y := by
    rw [dist_comm (L y)]
    simpa only [dist_eq_norm, map_sub] using hl (x - y)
  change dist (P n y) (L y) < ε / 3 at hn
  exact lt_of_le_of_lt (dist_triangle4 (P n x) (P n y) (L y) (L x)) (by linarith)


theorem OMA.solution : type_of% @OMA.S_mo_509598.main := by
  intro H V _ _ _ _ _ _ _ j B hj hd pos form _ T S U gt gs gu t ht x
  have sym (u : V) : ⟪adjoint B u, u⟫ = ⟪B u,u⟫ := by
    rw [B.adjoint_inner_left, real_inner_comm]
  have ctr (h : ℝ) (hh : 0 ≤ h) (n : ℕ) (p : H) :
      ‖((T h * S h)^n) p‖ ≤ ‖p‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact (gt.contract pos h hh _).trans ((gs.contract (fun u => (sym u).symm ▸ pos u) h hh _).trans ih)
  rcases ht.eq_or_lt with ht0 | ht
  · subst t
    have e (n : ℕ) : ((T 0 * S 0)^n) x = x := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, gs.zero, gt.zero]
    simp only [zero_div, e, gu.zero]
    exact tendsto_const_nhds
  refine extendLimit (fun n : ℕ => (T (t/n) * S (t/n))^n) (U t) _ gu.dense
    (fun n => ctr _ (by positivity) n) (gu.contract (diagPos pos sym) t ht.le) ?_ x
  intro p hp
  obtain ⟨a,ha⟩ := hp
  obtain ⟨z, cz, hz, dz⟩ := sumOrbit j B (adjoint B) pos form sym U gu p a ha
  refine Metric.tendsto_nhds.mpr ?_
  intro r hr
  let M := (‖p‖ + (‖p‖+1))^2 + 1
  have hm : 0 < M := by unfold M; positivity
  let ε := min 1 (r^2 / (8*M*t))
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε ≤ 1 := min_le_left _ _
  have small : 4 * ε * M * t < r^2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8*M*t)).mp
      (show ε ≤ r^2 / (8*M*t) from min_le_right _ _)
    nlinarith only [h, sq_pos_of_pos hr]
  obtain ⟨δ, hδ, corr⟩ := correctors j hj hd B (adjoint B) z t
    (cz.mono Icc_subset_Ici_self) ε he
  have lim : Tendsto (fun n : ℕ => t / n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (gt_mem_nhds hδ), eventually_gt_atTop 0] with n hn hn0
  let h := t / (n : ℝ)
  have hh : 0 < h := by unfold h; positivity
  have hlt : h < δ := hn
  have endpt : (n : ℝ) * h = t := by
    unfold h
    field_simp
  have iter (k : ℕ) (hk : k ≤ n) :
      ‖((T h * S h)^k) p - U (k*h) p‖ ^ 2 ≤ 4 * ε * M * (k*h) := by
    induction k with
    | zero => simp [gu.zero]
    | succ k ih =>
      have ka : 0 ≤ (k : ℝ)*h := by positivity
      have kb : (k : ℝ)*h + h ≤ t := by
        have hl := mul_le_mul_of_nonneg_right (show ((k+1 : ℕ) : ℝ) ≤ n by exact_mod_cast hk) hh.le
        simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, endpt] using hl
      obtain ⟨q,hq⟩ := corr (k*h) ⟨ka, by linarith⟩
      have step := splitStep j B (adjoint B) pos form sym T S U gt gs gu p z hz dz
        (k*h) h ε ka hh he he1 q (by
          intro b hb s hs
          apply hq b ⟨ka.trans hb.1, hb.2.trans kb⟩ _ s
          · rw [abs_of_nonneg hs.1]; exact hs.2.trans_lt hlt
          · rw [abs_of_nonneg (sub_nonneg.mpr hb.1)]
            linarith [hb.2]) _ (ctr h hh.le k p)
      rw [pow_succ' (T h * S h) k, mul_apply_eq_comp, mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul]
      apply step.trans
      change _ + 4 * ε * M * h ≤ _
      rw [mul_add (4 * ε * M) ((k : ℝ)*h) h]
      exact add_le_add_left (ih (by omega)) _
  have bd := iter n le_rfl
  rw [endpt] at bd
  rw [dist_eq_norm]
  exact lt_of_not_ge fun hge => (bd.trans_lt small).not_ge
    (pow_le_pow_left₀ hr.le hge 2)
