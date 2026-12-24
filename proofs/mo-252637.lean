import OMAStatements.S_mo_252637

open OMA.S_mo_252637
open Set
open scoped ENNReal

namespace OMA.P_mo_252637

lemma circleDist (x y : ℝ) : dist (x : OMA.S_mo_252637.Circle) (y : OMA.S_mo_252637.Circle) = ‖((x-y : ℝ) : OMA.S_mo_252637.Circle)‖ := by
  rw [dist_eq_norm, AddCircle.coe_sub]

lemma circleLe (x y : ℝ) : dist (x : OMA.S_mo_252637.Circle) (y : OMA.S_mo_252637.Circle) ≤ dist x y := by
  rw [circleDist, dist_eq_norm]
  exact QuotientAddGroup.norm_mk_le_norm

lemma circleEq (x y : ℝ) (h : dist x y ≤ 1/2) :
    dist (x : OMA.S_mo_252637.Circle) (y : OMA.S_mo_252637.Circle) = dist x y := by
  rw [circleDist, Real.dist_eq]
  apply (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).2
  simpa [Real.dist_eq] using h

lemma projLe (x y : Plane) : dist (projection x) (projection y) ≤ dist x y := by
  rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2]
  apply Real.sqrt_le_sqrt
  exact add_le_add (pow_le_pow_left₀ dist_nonneg (circleLe _ _) 2)
    (pow_le_pow_left₀ dist_nonneg (circleLe _ _) 2)

lemma projEq (x y : Plane) (h : dist x y ≤ 1/2) :
    dist (projection x) (projection y) = dist x y := by
  rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2]
  change Real.sqrt (dist (x.fst : OMA.S_mo_252637.Circle) (y.fst : OMA.S_mo_252637.Circle)^2 +
    dist (x.snd : OMA.S_mo_252637.Circle) (y.snd : OMA.S_mo_252637.Circle)^2) = _
  rw [circleEq _ _ ((WithLp.dist_fst_le x y).trans h),
    circleEq _ _ ((WithLp.dist_snd_le x y).trans h)]

lemma nearest (q : OMA.S_mo_252637.Circle) (x : ℝ) : ∃ y : ℝ, (y : OMA.S_mo_252637.Circle) = q ∧ dist y x = dist q (x : OMA.S_mo_252637.Circle) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine ⟨z - (round (z-x) : ℝ), ?_, ?_⟩
  · rw [AddCircle.coe_sub]
    have hz : ((round (z-x) : ℤ) : ℝ) = (round (z-x) : ℤ) • (1 : ℝ) := by simp
    rw [hz, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, sub_zero]
  · rw [circleDist, AddCircle.norm_eq, Real.dist_eq]
    simp only [inv_one, one_mul, mul_one]
    congr 1
    ring

lemma charts (q : Torus) : ∃ x : Plane, Nonempty (Metric.ball x (1/4) ≃ᵢ Metric.ball q (1/4)) := by
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective q.fst
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective q.snd
  let x : Plane := WithLp.toLp 2 (u,v)
  have hx : projection x = q := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> assumption
  let f : Metric.ball x (1/4) → Metric.ball q (1/4) :=
    fun y => ⟨projection y, by
      rw [← hx]
      exact (projLe _ _).trans_lt y.property⟩
  have hf : Isometry f := Isometry.of_dist_eq fun a b => by
    change dist (projection a) (projection b) = dist (a : Plane) b
    apply projEq
    have ha := a.property
    have hb := b.property
    rw [Metric.mem_ball] at ha hb
    linarith [dist_triangle (a : Plane) x b, dist_comm x (b : Plane)]
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨a, ha, hda⟩ := nearest y.val.fst x.fst
    obtain ⟨b, hb, hdb⟩ := nearest y.val.snd x.snd
    let z : Plane := WithLp.toLp 2 (a,b)
    have hz : projection z = y.val := by
      apply WithLp.ofLp_injective 2
      apply Prod.ext <;> assumption
    have hd : dist z x = dist y.val q := by
      rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2]
      change Real.sqrt (dist a x.fst ^ 2 + dist b x.snd ^ 2) = _
      rw [hda, hdb]
      have hxf := congrArg WithLp.fst hx
      have hxs := congrArg WithLp.snd hx
      exact congrArg Real.sqrt (by rw [← hxf, ← hxs]; rfl)
    exact ⟨⟨z, by rw [Metric.mem_ball, hd]; exact y.property⟩, Subtype.ext hz⟩
  exact ⟨x, ⟨⟨Equiv.ofBijective f ⟨hf.injective, hs⟩, hf⟩⟩⟩

lemma lineInj : Function.Injective line := by
  intro s t h
  have h₁ : (s : OMA.S_mo_252637.Circle) = (t : OMA.S_mo_252637.Circle) := by
    simpa [line, projection, direction] using congrArg WithLp.fst h
  have h₂ : ((s * Real.sqrt 2 : ℝ) : OMA.S_mo_252637.Circle) = ((t * Real.sqrt 2 : ℝ) : OMA.S_mo_252637.Circle) := by
    simpa [line, projection, direction, smul_eq_mul] using congrArg WithLp.snd h
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ) (x := s-t)).1 (by rw [AddCircle.coe_sub, h₁, sub_self])
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ) (x := s*Real.sqrt 2-t*Real.sqrt 2)).1 (by rw [AddCircle.coe_sub, h₂, sub_self])
  simp only [zsmul_eq_mul, mul_one] at hm hn
  by_contra hne
  have hm0 : (m : ℝ) ≠ 0 := by rw [hm]; exact sub_ne_zero.mpr hne
  apply irrational_sqrt_two.ne_rational n m
  apply (eq_div_iff hm0).2
  rw [hm, hn]
  ring

lemma planeDist (s t : ℝ) : dist (s • direction) (t • direction) = |s-t| * ‖direction‖ := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]

lemma segUpper (R : ℝ) (hR : 0 < R) :
    eVariationOn (segment R) univ ≤ ENNReal.ofReal ((2*R)*‖direction‖) := by
  apply iSup_le
  rintro ⟨n, u, hu, humem⟩
  simp_rw [edist_dist]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ Finset.range n, (2*R*‖direction‖) * ((u (i+1) : ℝ) - (u i : ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      change dist (projection (_ • direction)) (projection (_ • direction)) ≤ _
      refine (projLe _ _).trans ?_
      rw [planeDist, show -R + 2*R*(u (i+1):ℝ) - (-R+2*R*(u i:ℝ)) =
        2*R*((u (i+1):ℝ)-(u i:ℝ)) by ring, abs_of_nonneg (by
          exact mul_nonneg (by positivity) (sub_nonneg.mpr (hu (Nat.le_succ i))))]
      ring_nf
      rfl
    _ = (2*R*‖direction‖) * ((u n:ℝ) - (u 0:ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => (u j : ℝ))]
    _ ≤ _ := by
      have h : (u n : ℝ) - (u 0 : ℝ) ≤ 1 := by linarith [(u n).2.2, (u 0).2.1]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h (show 0 ≤ 2*R*‖direction‖ by positivity)

lemma liftLower (g : C(unitInterval, Plane)) (c : C(unitInterval, Torus))
    (hc : ∀ t, projection (g t) = c t) :
    edist (g 0) (g 1) ≤ eVariationOn c univ := by
  have hu := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous g.continuous)
  obtain ⟨δ, hδ, hd⟩ := hu (1/2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let N := n+1
  have hN : (0:ℝ) < N := by positivity
  let u : ℕ → unitInterval := fun i => projIcc 0 1 zero_le_one (i / (N : ℝ))
  have hmem (i : ℕ) (hi : i ≤ N) : (u i : ℝ) = i / (N : ℝ) := by
    rw [show u i = ⟨i / (N:ℝ), ⟨by positivity, (div_le_one hN).2 (by exact_mod_cast hi)⟩⟩ from
      projIcc_of_mem _ _]
  have h0 : u 0 = 0 := Subtype.ext (by rw [hmem 0 (Nat.zero_le _)]; simp)
  have h1 : u N = 1 := Subtype.ext (by rw [hmem N le_rfl, div_self hN.ne']; rfl)
  have hm : Monotone u := fun i j hij =>
    monotone_projIcc zero_le_one (div_le_div_of_nonneg_right (by exact_mod_cast hij) hN.le)
  have he (i : ℕ) (hi : i ∈ Finset.range N) :
      edist (g (u i)) (g (u (i+1))) = edist (c (u i)) (c (u (i+1))) := by
    rw [← hc, ← hc, edist_dist, edist_dist, projEq _ _]
    exact (hd (by
      change dist ((u i : ℝ)) ((u (i+1) : ℝ)) < δ
      rw [hmem i (Nat.le_of_lt (Finset.mem_range.mp hi)),
        hmem (i+1) (Finset.mem_range.mp hi), Real.dist_eq]
      push_cast
      change |(i:ℝ)/N - ((i:ℝ)+1)/N| < δ
      rw [show (i:ℝ)/N - ((i:ℝ)+1)/N = -(1/N) by ring, abs_neg, abs_of_nonneg (by positivity)]
      simpa [N] using hn)).le
  calc
    _ = edist (g (u 0)) (g (u N)) := by rw [h0, h1]
    _ ≤ ∑ i ∈ Finset.range N, edist (g (u i)) (g (u (i+1))) := edist_le_range_sum_edist (g ∘ u) N
    _ = ∑ i ∈ Finset.range N, edist (c (u (i+1))) (c (u i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [he i hi, edist_comm]
    _ ≤ _ := eVariationOn.sum_le hm (fun _ => mem_univ _)

lemma minim (R : ℝ) (hR : 0 < R) (c : C(unitInterval, Torus))
    (h : (segment R).HomotopicRel c {0,1}) :
    eVariationOn (segment R) univ ≤ eVariationOn c univ := by
  let p := AddCircle.isCoveringMap_coe (1 : ℝ)
  let a : C(unitInterval, Plane) := ⟨fun t => (-R+2*R*(t:ℝ)) • direction, by fun_prop⟩
  let f₁ : C(Torus, OMA.S_mo_252637.Circle) := ⟨WithLp.fst, WithLp.continuous_fst 2 OMA.S_mo_252637.Circle OMA.S_mo_252637.Circle⟩
  let f₂ : C(Torus, OMA.S_mo_252637.Circle) := ⟨WithLp.snd, WithLp.continuous_snd 2 OMA.S_mo_252637.Circle OMA.S_mo_252637.Circle⟩
  let a₁ : C(unitInterval, ℝ) := ⟨fun t => (a t).fst, (WithLp.continuous_fst 2 ℝ ℝ).comp a.continuous⟩
  let a₂ : C(unitInterval, ℝ) := ⟨fun t => (a t).snd, (WithLp.continuous_snd 2 ℝ ℝ).comp a.continuous⟩
  have h₁ := h.comp_continuousMap f₁
  have h₂ := h.comp_continuousMap f₂
  have z₁ : f₁.comp c 0 = (a₁ 0 : OMA.S_mo_252637.Circle) := (h₁.fst_eq_snd (by simp)).symm
  have z₂ : f₂.comp c 0 = (a₂ 0 : OMA.S_mo_252637.Circle) := (h₂.fst_eq_snd (by simp)).symm
  let b₁ := p.liftPath (f₁.comp c) (a₁ 0) z₁
  let b₂ := p.liftPath (f₂.comp c) (a₂ 0) z₂
  have e₁ : (a₁ : unitInterval → ℝ) = p.liftPath (f₁.comp (segment R)) (a₁ 0) rfl :=
    (p.eq_liftPath_iff _).2 ⟨a₁.continuous, rfl, rfl⟩
  have e₂ : (a₂ : unitInterval → ℝ) = p.liftPath (f₂.comp (segment R)) (a₂ 0) rfl :=
    (p.eq_liftPath_iff _).2 ⟨a₂.continuous, rfl, rfl⟩
  let g : C(unitInterval, Plane) := ⟨fun t => WithLp.toLp 2 (b₁ t,b₂ t),
    (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp (b₁.continuous.prodMk b₂.continuous)⟩
  have hg0 : g 0 = a 0 := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact p.liftPath_zero ..
    · exact p.liftPath_zero ..
  have hg1 : g 1 = a 1 := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact (p.liftPath_apply_one_eq_of_homotopicRel h₁ (a₁ 0) rfl z₁).symm.trans (congrFun e₁ 1).symm
    · exact (p.liftPath_apply_one_eq_of_homotopicRel h₂ (a₂ 0) rfl z₂).symm.trans (congrFun e₂ 1).symm
  have hg : ∀ t, projection (g t) = c t := by
    intro t
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact congrFun (p.liftPath_lifts (f₁.comp c) (a₁ 0) z₁) t
    · exact congrFun (p.liftPath_lifts (f₂.comp c) (a₂ 0) z₂) t
  refine (segUpper R hR).trans ?_
  have hl := liftLower g c hg
  rw [hg0, hg1, edist_dist] at hl
  change ENNReal.ofReal (dist ((-R+2*R*(0:ℝ)) • direction) ((-R+2*R*(1:ℝ)) • direction)) ≤ _ at hl
  rw [planeDist, show -R+2*R*(0:ℝ)-(-R+2*R*1) = -(2*R) by ring, abs_neg, abs_of_pos (by positivity)] at hl
  exact hl

end OMA.P_mo_252637

open OMA.P_mo_252637

theorem OMA.solution : type_of% @OMA.S_mo_252637.main := by
  refine ⟨inferInstance, charts, lineInj, ?_, ?_, minim, ?_⟩
  · intro s t h
    rw [line, line, projEq _ _ (by rwa [planeDist]), planeDist]
  · intro R hR
    apply (Continuous.isClosedEmbedding (segment R).continuous ?_).isEmbedding
    intro a b hab
    have he := lineInj hab
    apply Subtype.ext
    change -R + 2*R*(a:ℝ) = -R + 2*R*(b:ℝ) at he
    nlinarith
  · rintro ⟨X, inst, ⟨e⟩⟩
    let x := (e 0).fst
    let u : WithLp 2 (X × ℝ) := WithLp.toLp 2 (x,0)
    let v : WithLp 2 (X × ℝ) := WithLp.toLp 2 (x,2)
    have hd : 2 ≤ dist u v := by
      calc
        2 = dist u.snd v.snd := by
          change 2 = dist (0:ℝ) 2
          norm_num [Real.dist_eq]
        _ ≤ _ := WithLp.dist_snd_le u v
    have hbound (a b : Torus) : dist a b < 2 := by
      rw [WithLp.prod_dist_eq_of_L2]
      have h₁ := AddCircle.norm_le_half_period 1 (x := a.fst-b.fst) (by norm_num)
      have h₂ := AddCircle.norm_le_half_period 1 (x := a.snd-b.snd) (by norm_num)
      simp only [← dist_eq_norm, abs_one] at h₁ h₂
      have hn := Real.sq_sqrt (show 0 ≤ dist a.fst b.fst ^ 2 + dist a.snd b.snd ^ 2 by positivity)
      nlinarith [dist_nonneg (x := a.fst) (y := b.fst), dist_nonneg (x := a.snd) (y := b.snd),
        Real.sqrt_nonneg (dist a.fst b.fst ^ 2 + dist a.snd b.snd ^ 2)]
    have hh := hbound (e.symm u) (e.symm v)
    rw [e.symm.dist_eq] at hh
    exact (not_lt_of_ge hd) hh
