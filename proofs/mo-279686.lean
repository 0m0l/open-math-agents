import OMAStatements.S_mo_279686

open OMA.S_mo_279686 Filter Topology

noncomputable section

private lemma dualFun_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : ClosedDenseOp X) {f g : StrongDual ℂ X}
    (h : ∀ x : A.dom, g x.1 = f (A.toFun x)) :
    ∃ hf : f ∈ dualDom A, dualFun A ⟨f, hf⟩ = g := by
  have hf : f ∈ dualDom A := ⟨g, h⟩
  refine ⟨hf, ?_⟩
  have hspec := Classical.choose_spec hf
  ext x
  exact congrFun (Continuous.ext_on A.dense
    (ContinuousLinearMap.continuous (Classical.choose hf))
    (ContinuousLinearMap.continuous g)
    fun y hy => (hspec ⟨y, hy⟩).trans (h ⟨y, hy⟩).symm) x

private def closed_dense_shift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : ClosedDenseOp X) (lam : ℂ) :
    ClosedDenseOp X where
  dom := A.dom
  toFun :=
    { toFun := fun x => A.toFun x - lam • x.1
      map_add' := fun x y => by simp [map_add, smul_add]; abel
      map_smul' := fun c x => by simp [map_smul, smul_sub, smul_smul, mul_comm] }
  dense := A.dense
  closed := by
    have hcont : Continuous fun p : X × X => (p.1, p.2 + lam • p.1) :=
      continuous_fst.prodMk (continuous_snd.add (continuous_const.smul continuous_fst))
    have heq : {p : X × X | ∃ hx : p.1 ∈ A.dom, A.toFun ⟨p.1, hx⟩ - lam • p.1 = p.2} =
        (fun p : X × X => (p.1, p.2 + lam • p.1)) ⁻¹'
          {p : X × X | ∃ hx : p.1 ∈ A.dom, A.toFun ⟨p.1, hx⟩ = p.2} := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨hx, h⟩; exact ⟨hx, by rw [← h]; abel⟩
      · rintro ⟨hx, h⟩; exact ⟨hx, by rw [h]; abel⟩
    change IsClosed {p : X × X | ∃ hx : p.1 ∈ A.dom, A.toFun ⟨p.1, hx⟩ - lam • p.1 = p.2}
    rw [heq]
    exact A.closed.preimage hcont

private lemma resolvent_zero_of_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (B : ClosedDenseOp X) (hB : inResolvent (dualDom B) (dualFun B) 0) :
    inResolvent B.dom B.toFun 0 := by
  rcases hB with ⟨S, hSL0, hSR0⟩
  have hSL : ∀ f : dualDom B, S (dualFun B f) = f.1 := fun f => by
    have h := hSL0 f
    rw [show (0 : ℂ) • f.1 = 0 from zero_smul ℂ f.1, sub_zero] at h
    exact h
  have hSR : ∀ h : StrongDual ℂ X, ∃ hf : S h ∈ dualDom B, dualFun B ⟨S h, hf⟩ = h := fun h => by
    rcases hSR0 h with ⟨hf, hhf⟩
    refine ⟨hf, ?_⟩
    rw [show (0 : ℂ) • S h = 0 from zero_smul ℂ (S h), sub_zero] at hhf
    exact hhf
  have hbound : ∀ x : B.dom, ‖x.1‖ ≤ ‖S‖ * ‖B.toFun x‖ := by
    intro x
    by_cases hx0 : x.1 = 0
    · simp [hx0]; exact mul_nonneg (norm_nonneg S) (norm_nonneg _)
    · obtain ⟨h, hh1, hhx⟩ := exists_dual_vector ℂ x.1 (norm_ne_zero_iff.mpr hx0)
      obtain ⟨hf, hBf⟩ := hSR h
      have hspec := Classical.choose_spec hf
      have hBf' : Classical.choose hf = h := hBf
      have hnorm : ‖x.1‖ = ‖h x.1‖ := by rw [hhx]; simp
      calc ‖x.1‖ = ‖h x.1‖ := hnorm
        _ = ‖(Classical.choose hf) x.1‖ := by rw [hBf']
        _ = ‖(S h) (B.toFun x)‖ := by rw [hspec x]
        _ ≤ ‖S h‖ * ‖B.toFun x‖ := (S h).le_opNorm _
        _ ≤ (‖S‖ * ‖h‖) * ‖B.toFun x‖ := by gcongr; exact S.le_opNorm h
        _ = ‖S‖ * ‖B.toFun x‖ := by rw [hh1, mul_one]
  have hinj : ∀ x₁ x₂ : B.dom, B.toFun x₁ = B.toFun x₂ → x₁ = x₂ := by
    intro x₁ x₂ h12
    have h0 := hbound (x₁ - x₂)
    have hB0 : B.toFun (x₁ - x₂) = 0 := by rw [map_sub, h12, sub_self]
    rw [hB0, norm_zero, mul_zero] at h0
    exact sub_eq_zero.mp (Subtype.ext (norm_le_zero_iff.mp h0))
  let ranM : Submodule ℂ X := LinearMap.range B.toFun
  have hran_eq : (ranM : Set X) = Set.range B.toFun := rfl
  have hran_closed : IsClosed (ranM : Set X) := by
    rw [hran_eq, ← closure_eq_iff_isClosed]
    refine Set.Subset.antisymm (fun y hy => ?_) subset_closure
    have hseq : ∀ n : ℕ, ∃ x : B.dom, dist (B.toFun x) y < 1 / ((n : ℝ) + 1) := by
      intro n
      rcases Metric.mem_closure_iff.mp hy (1 / ((n : ℝ) + 1)) (by positivity) with ⟨z, ⟨x, rfl⟩, hz⟩
      exact ⟨x, by simpa [dist_comm] using hz⟩
    choose x hx using hseq
    have hBy : Tendsto (fun n => B.toFun (x n)) atTop (𝓝 y) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => (hx n).trans_le ?_⟩
      exact (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hN.le
    have hBc : CauchySeq (fun n => B.toFun (x n)) := hBy.cauchySeq
    have hxc : CauchySeq (fun n => (x n).1) := by
      rw [Metric.cauchySeq_iff] at hBc ⊢
      intro ε hε
      rcases hBc (ε / (‖S‖ + 1)) (div_pos hε (by positivity)) with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn => ?_⟩
      have hb := hbound (x m - x n)
      rw [map_sub] at hb
      rw [dist_eq_norm]
      calc ‖(x m).1 - (x n).1‖
        _ ≤ ‖S‖ * ‖B.toFun (x m) - B.toFun (x n)‖ := hb
        _ ≤ (‖S‖ + 1) * dist (B.toFun (x m)) (B.toFun (x n)) := by
            rw [dist_eq_norm]; gcongr; linarith
        _ < (‖S‖ + 1) * (ε / (‖S‖ + 1)) := by gcongr; exact hN m hm n hn
        _ = ε := mul_div_cancel₀ _ (by positivity)
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hxc
    have hpair : Tendsto (fun n => ((x n).1, B.toFun (x n))) atTop (𝓝 (x₀, y)) := hx₀.prodMk_nhds hBy
    have hmem : (x₀, y) ∈ {p : X × X | ∃ hx : p.1 ∈ B.dom, B.toFun ⟨p.1, hx⟩ = p.2} :=
      B.closed.mem_of_tendsto hpair (Eventually.of_forall fun n => ⟨(x n).2, rfl⟩)
    rcases hmem with ⟨hx0, hxy⟩
    exact ⟨⟨x₀, hx0⟩, hxy⟩
  have hsurj : ∀ y : X, ∃ x : B.dom, B.toFun x = y := by
    intro y
    by_contra hny
    have hyM : y ∉ (ranM : Set X) := by rw [hran_eq]; exact fun ⟨x, hx⟩ => hny ⟨x, hx⟩
    have hsep : ∃ (g : StrongDual ℝ X) (u : ℝ), (∀ a ∈ (ranM : Set X), g a < u) ∧ u < g y :=
      geometric_hahn_banach_closed_point (ranM.restrictScalars ℝ).convex hran_closed hyM
    obtain ⟨g, u, hgM, hgy⟩ := hsep
    let f : StrongDual ℂ X := g.extendRCLikeₗ
    have hfy : u < RCLike.re (f y) := by simpa [f, g.extendRCLikeₗ_apply, g.extendRCLike_apply] using hgy
    have hu0 : 0 < u := by simpa using hgM 0 ranM.zero_mem
    have hf0 : ∀ a ∈ ranM, f a = 0 := by
      intro a ha
      by_contra hfa
      have hmem : ((u + 1 : ℂ) / f a) • a ∈ ranM := ranM.smul_mem _ ha
      have hlt := hgM _ hmem
      have hre : g (((u + 1 : ℂ) / f a) • a) = u + 1 := by
        rw [← show RCLike.re (f (((u + 1 : ℂ) / f a) • a)) = g (((u + 1 : ℂ) / f a) • a) by
          simp [f, g.extendRCLikeₗ_apply, g.extendRCLike_apply]]
        simp [map_smul, div_mul_cancel₀ _ hfa]
      linarith
    have hfg : ∀ x : B.dom, (0 : StrongDual ℂ X) x.1 = f (B.toFun x) := fun x => by
      simp [hf0 (B.toFun x) ⟨x, rfl⟩]
    obtain ⟨hf_dom, hBf⟩ := dualFun_eq B hfg
    have hf_zero : f = 0 := by
      calc f = S (dualFun B ⟨f, hf_dom⟩) := (hSL ⟨f, hf_dom⟩).symm
        _ = S 0 := by rw [hBf]
        _ = 0 := map_zero S
    rw [hf_zero, zero_apply, map_zero] at hfy
    linarith
  let R₀ : X →ₗ[ℂ] X :=
    { toFun := fun y => (Classical.choose (hsurj y)).1
      map_add' := fun y₁ y₂ => by
        have hx1 := Classical.choose_spec (hsurj y₁)
        have hx2 := Classical.choose_spec (hsurj y₂)
        have hx12 := Classical.choose_spec (hsurj (y₁ + y₂))
        have heq := hinj (Classical.choose (hsurj (y₁ + y₂)))
          (Classical.choose (hsurj y₁) + Classical.choose (hsurj y₂))
          (by rw [map_add, hx1, hx2, hx12])
        exact congrArg Subtype.val heq
      map_smul' := fun c y => by
        have hx := Classical.choose_spec (hsurj y)
        have hcx := Classical.choose_spec (hsurj (c • y))
        have heq := hinj (Classical.choose (hsurj (c • y))) (c • Classical.choose (hsurj y))
          (by rw [map_smul, hx, hcx])
        exact congrArg Subtype.val heq }
  let R : X →L[ℂ] X := LinearMap.mkContinuous R₀ ‖S‖ fun y => by
    have hb := hbound (Classical.choose (hsurj y))
    rwa [Classical.choose_spec (hsurj y)] at hb
  refine ⟨R, fun x => ?_, fun y => ⟨(Classical.choose (hsurj y)).2, ?_⟩⟩
  · simp only [zero_smul, sub_zero]
    change R (B.toFun x) = x.1
    dsimp only [R, R₀, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact congrArg Subtype.val
      (hinj (Classical.choose (hsurj (B.toFun x))) x (Classical.choose_spec (hsurj (B.toFun x))))
  · simp only [zero_smul, sub_zero]
    change B.toFun ⟨R y, (Classical.choose (hsurj y)).2⟩ = y
    dsimp only [R, R₀, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact Classical.choose_spec (hsurj y)

theorem OMA.solution : type_of% @OMA.S_mo_279686.main := by
  intro X _ _ _ A
  ext lam
  simp only [opSpectrum, Set.mem_ofPred_eq, not_iff_not]
  constructor
  · rintro ⟨R, hL, hR⟩
    let R' : StrongDual ℂ X →L[ℂ] StrongDual ℂ X :=
      LinearMap.mkContinuous
        { toFun := fun f => f.comp R
          map_add' := fun f g => by ext x; simp
          map_smul' := fun c f => by ext x; simp }
        ‖R‖
        (fun f => (f.opNorm_comp_le R).trans (by rw [mul_comm]))
    refine ⟨R', fun f => ?_, fun h => ?_⟩
    · ext y
      obtain ⟨hy, hAy⟩ := hR y
      have hspec := Classical.choose_spec f.2
      change (dualFun A f - lam • f.1) (R y) = f.1 y
      simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      change (Classical.choose f.2) (R y) - lam * f.1 (R y) = f.1 y
      rw [hspec ⟨R y, hy⟩, ← smul_eq_mul, ← map_smul, ← map_sub]
      exact congrArg f.1 hAy
    · have hspec : ∀ x : A.dom, (h + lam • R' h) x.1 = (R' h) (A.toFun x) := fun x => by
        change h x.1 + lam * h (R x.1) = h (R (A.toFun x))
        have h1 : R (A.toFun x) - lam • R x.1 = x.1 := by
          rw [← map_smul, ← map_sub]; exact hL x
        calc h x.1 + lam * h (R x.1)
          _ = h (R (A.toFun x) - lam • R x.1) + lam * h (R x.1) := by rw [h1]
          _ = h (R (A.toFun x)) := by rw [map_sub, map_smul, smul_eq_mul]; ring
      obtain ⟨hf, hAf⟩ := dualFun_eq A hspec
      refine ⟨hf, ?_⟩
      rw [hAf]
      ext y; simp
  · intro hRes
    let B := closed_dense_shift A lam
    have hB : inResolvent (dualDom B) (dualFun B) 0 := by
      rcases hRes with ⟨S, hSL, hSR⟩
      refine ⟨S, fun f => ?_, fun h => ?_⟩
      · have hspec : ∀ x : A.dom, (Classical.choose f.2 + lam • f.1) x.1 = f.1 (A.toFun x) := fun x => by
          have hbf := Classical.choose_spec f.2 ⟨x.1, x.2⟩
          change (Classical.choose f.2) x.1 + lam * f.1 x.1 = f.1 (A.toFun x)
          rw [hbf]
          change f.1 (A.toFun x - lam • x.1) + lam * f.1 x.1 = f.1 (A.toFun x)
          rw [map_sub, map_smul, smul_eq_mul]; ring
        obtain ⟨hfA, hAf⟩ := dualFun_eq A hspec
        have h1 := hSL ⟨f.1, hfA⟩
        simp only [show (0 : ℂ) • f.1 = 0 from zero_smul ℂ f.1, sub_zero]
        rw [hAf, add_sub_cancel_right] at h1
        exact h1
      · obtain ⟨hfA, hAf⟩ := hSR h
        have hspec : ∀ x : B.dom, (Classical.choose hfA - lam • S h) x.1 = (S h) (B.toFun x) := fun x => by
          have haf := Classical.choose_spec hfA ⟨x.1, x.2⟩
          change (Classical.choose hfA) x.1 - lam * (S h) x.1 = (S h) (A.toFun ⟨x.1, x.2⟩ - lam • x.1)
          rw [haf, map_sub, map_smul, smul_eq_mul]
        obtain ⟨hfB, hBf⟩ := dualFun_eq B hspec
        refine ⟨hfB, ?_⟩
        simp only [show (0 : ℂ) • S h = 0 from zero_smul ℂ (S h), sub_zero, hBf]
        exact hAf
    obtain ⟨R, hRL, hRR⟩ := resolvent_zero_of_dual B hB
    refine ⟨R, fun x => ?_, fun y => ?_⟩
    · have h := hRL ⟨x.1, x.2⟩; simp only [zero_smul, sub_zero] at h; exact h
    · obtain ⟨hy, hRy⟩ := hRR y
      simp only [zero_smul, sub_zero] at hRy
      exact ⟨hy, hRy⟩

end
