import OMAStatements.S_mo_492812
import Mathlib
-- ID: mo-492812
-- UTC: 2026-12-23T13:34:20Z
-- SHA: b0526a398ff41e7df92718ee4cfc9e9fe3427662
-- Model: GPT-6
-- A pause at the crossing contradicts uniqueness of the parameter.
open Metric OMA.S_mo_492812 Bundle Filter Manifold Set Real
open scoped Bundle ContDiff Manifold Topology

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_492812.main := by
  classical
  intro n M _ _ _ _ _ _ g T lc S ν r V _ _ _ _ _ _ _ cov D u hn hr hg ht hneg hl hgh hs
  exfalso
  have stop : ∀ (a b : ℝ) (γ : ℝ → M), a < b →
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Ioo a b) →
    (∀ t ∈ Ioo a b, IsFutureCausal n M g T (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ))) →
    (∀ x : M, ¬ Tendsto γ (𝓝[>] a) (𝓝 x)) →
    (∀ y : M, ¬ Tendsto γ (𝓝[<] b) (𝓝 y)) → False := by
    intro a b γ hab hc hf ha hb
    have H := hs.2.2.2.2
    obtain ⟨c, ⟨⟨hac,hcb⟩, hmem⟩, _⟩ := H a b γ hab hc hf ha hb
    let f := fun t : ℝ => a + (c-a) * smoothTransition t + (b-c) * smoothTransition (t-2)
    have fd : ContDiff ℝ 1 f := by unfold f; fun_prop
    have fm : Monotone f := by
      intro x y h
      unfold f
      have h1 := smoothTransition.monotone h
      have h2 := smoothTransition.monotone (sub_le_sub_right h 2)
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by linarith)))
        (mul_le_mul_of_nonneg_left h2 (by linarith))
    have maps : MapsTo f (Ioo 0 3) (Ioo a b) := by
      rintro t ⟨ht,ht'⟩
      unfold f
      constructor
      · have h1 := mul_pos (sub_pos.mpr hac) (smoothTransition.pos_of_pos ht)
        have h2 := mul_nonneg (sub_pos.mpr hcb).le (smoothTransition.nonneg (t-2))
        linarith
      · have h1 := mul_le_mul_of_nonneg_left (smoothTransition.le_one t) (sub_pos.mpr hac).le
        have h2 := mul_lt_mul_of_pos_left (smoothTransition.lt_one_of_lt_one
          (show t - 2 < 1 by linarith)) (sub_pos.mpr hcb)
        linarith
    have e0 : f 0 = a := by
      simp [f]
    have e3 : f 3 = b := by
      unfold f
      rw [smoothTransition.one_of_one_le (by norm_num), smoothTransition.one_of_one_le (by norm_num)]
      ring
    have left : ∀ x : M, ¬ Tendsto (γ ∘ f) (𝓝[>] 0) (𝓝 x) := by
      intro x hx
      apply ha x
      intro s h
      obtain ⟨u,hu,hu'⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset
        (show (0:ℝ) < 1 by norm_num)).mp (hx h)
      refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨f u, (maps (show u ∈ Ioo 0 3 from
        ⟨hu.1,lt_of_le_of_lt hu.2 (by norm_num)⟩)).1, ?_⟩
      intro y hy
      rw [← e0] at hy
      obtain ⟨z,hz,rfl⟩ := intermediate_value_Ioo hu.1.le fd.continuous.continuousOn hy
      exact hu' hz
    have right : ∀ x : M, ¬ Tendsto (γ ∘ f) (𝓝[<] 3) (𝓝 x) := by
      intro x hx
      apply hb x
      intro s h
      obtain ⟨u,hu,hu'⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset
        (show (2:ℝ) < 3 by norm_num)).mp (hx h)
      refine mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨f u, (maps (show u ∈ Ioo 0 3 from
        ⟨lt_of_lt_of_le (by norm_num) hu.1,hu.2⟩)).2, ?_⟩
      intro y hy
      rw [← e3] at hy
      obtain ⟨z,hz,rfl⟩ := intermediate_value_Ioo hu.2.le fd.continuous.continuousOn hy
      exact hu' hz
    have causal : ∀ t ∈ Ioo (0:ℝ) 3, IsFutureCausal n M g T ((γ ∘ f) t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (γ ∘ f) t (1 : ℝ)) := by
      intro t ht
      have hd := (hc.contMDiffAt (isOpen_Ioo.mem_nhds (maps ht))).mdifferentiableAt one_ne_zero
      rw [mfderiv_comp t hd (fd.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero)]
      let L := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (f t)
      change IsFutureCausal n M g T (γ (f t)) (L (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t (1:ℝ)))
      rw [mfderiv_eq_fderiv]
      change IsFutureCausal n M g T (γ (f t)) (L (deriv f t))
      have eq : L (deriv f t) = deriv f t • L (1:ℝ) := by
        exact (congrArg L (mul_one (deriv f t)).symm).trans (L.map_smul (deriv f t) (1:ℝ))
      rw [eq]
      obtain ⟨h1,h2⟩ := hf _ (maps ht)
      have h0 : 0 ≤ deriv f t := fm.deriv_nonneg
      unfold IsFutureCausal
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      refine ⟨mul_nonpos_of_nonneg_of_nonpos h0 (mul_nonpos_of_nonneg_of_nonpos h0 h1), ?_⟩
      rcases h0.eq_or_lt with h|h
      · right; rw [← h, zero_smul]
      rcases h2 with h2|h2
      · exact Or.inl (mul_neg_of_pos_of_neg h h2)
      · right; change L (1:ℝ) = 0 at h2; rw [h2, smul_zero]
    have uniq := H 0 3 (γ ∘ f) (by norm_num) (hc.comp fd.contMDiff.contMDiffOn maps) causal left right
    have pause : ∀ t ∈ Icc (1:ℝ) 2, (γ ∘ f) t ∈ S := by
      rintro t ⟨ht,ht'⟩
      have e : f t = c := by
        unfold f
        rw [smoothTransition.one_of_one_le ht, smoothTransition.zero_of_nonpos (by linarith)]
        ring
      rw [Function.comp_apply, e]; exact hmem
    have bad : (1:ℝ) = 2 := uniq.unique ⟨by norm_num, pause 1 (by norm_num)⟩
      ⟨by norm_num, pause 2 (by norm_num)⟩
    norm_num at bad
  have := ChartedSpace.locallyCompactSpace (Euc n) M
  have := Manifold.metrizableSpace (𝓡 n) M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let Good := fun (γ : ℝ → M) => ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ ∧
    ∀ t : ℝ, IsFutureCausal n M g T (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1:ℝ))
  let Step := fun (i : ℝ) (x : M) (γ : ℝ → M) => Good γ ∧ γ i = x ∧
    (∀ t ≤ (1:ℝ)/4, γ t = γ 0) ∧ (∀ t ≥ (3:ℝ)/4, γ t = γ 1)
  have loc : ∀ (i : ℝ), i = 0 ∨ i = 1 → ∀ p : M, ∃ d : ℝ, 0 < d ∧
      ∀ᶠ x in 𝓝 p, ∃ γ, Step i x γ ∧ d < dist (γ 0) (γ 1) := by
    intro i hi p
    let e := chartAt (Euc n) p
    let X := FiberBundle.extend (Euc n) (T p)
    obtain ⟨s,hs,hX⟩ := FiberBundle.exists_contMDiffOn_extend (𝓡 n) (Euc n) (k := ∞) (T p)
    obtain ⟨ψ,_,hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) p).mem_iff.mp
      (interior_mem_nhds.mpr hs)
    have hY : IsSmoothVF n M ((ψ : M → ℝ) • X) := ψ.contMDiff.contMDiffOn.smul_section_of_tsupport
      isOpen_interior hψ (hX.mono interior_subset)
    have neg : ∀ᶠ q in 𝓝 p, g q (X q) (X q) < 0 ∧ g q (X q) (T q) < 0 := by
      have A := (hg.2.1 _ _ hY hY).continuous.continuousAt (x := p)
      have B := (hg.2.1 _ _ hY ht).continuous.continuousAt (x := p)
      filter_upwards [ψ.eventuallyEq_one, A.eventually (gt_mem_nhds
        (by simpa [X] using hneg p : g p (((ψ : M → ℝ) • X) p) (((ψ : M → ℝ) • X) p) < 0)),
        B.eventually (gt_mem_nhds (by simpa [X] using hneg p : g p (((ψ : M → ℝ) • X) p) (T p) < 0))]
        with q h a b
      change ψ q = 1 at h
      simpa [Pi.smul_apply,h] using And.intro a b
    have ep : p ∈ e.source := mem_chart_source _ _
    let v : Euc n := T p
    have vne : v ≠ 0 := by
      intro he
      change T p = 0 at he
      simpa [he] using hneg p
    let F := fun z : M × ℝ => e z.1 + z.2 • v
    have hF : Tendsto F (𝓝 (p,0)) (𝓝 (e p)) := by
      have hh : ContinuousAt F (p,0) := ((e.continuousAt ep).comp (f := Prod.fst) (continuousAt_fst (p := (p,(0:ℝ))))).add
        (continuousAt_snd.smul (continuousAt_const (y := v)))
      simpa [F] using hh.tendsto
    have he := (e.symm.continuousAt (e.map_source ep)).tendsto.comp hF
    rw [e.left_inv ep] at he
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp (by
      rw [← nhds_prod_eq]
      exact (hF.eventually (e.open_target.mem_nhds (e.map_source ep))).and
        (he.eventually neg) : {z | F z ∈ e.target ∧ g (e.symm (F z)) (X _) (X _) < 0 ∧
          g (e.symm (F z)) (X _) (T _) < 0} ∈ 𝓝 p ×ˢ 𝓝 (0:ℝ))
    obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV
    let θ := fun t : ℝ => r/2 * (smoothTransition (2*t-1/2) - i)
    have θd : ContDiff ℝ 1 θ := by unfold θ; fun_prop
    have θm : Monotone θ := by
      intro x y h
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (smoothTransition.monotone
        (show 2*x-1/2 ≤ 2*y-1/2 by linarith)) i) (by linarith)
    have θV : ∀ t, θ t ∈ V := by
      intro t
      apply hrV
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      unfold θ
      have h := smoothTransition.nonneg (2*t-1/2)
      have h' := smoothTransition.le_one (2*t-1/2)
      rcases hi with rfl|rfl <;> constructor <;> nlinarith
    let W := fun (x : M) (t : ℝ) => e x + θ t • v
    let C := fun x => e.symm ∘ W x
    have A : ∀ x ∈ U, ∀ t, W x t ∈ e.target ∧ g (C x t) (X _) (X _) < 0 ∧
          g (C x t) (X _) (T _) < 0 :=
      fun x hx t => hUV (show (x,θ t) ∈ U ×ˢ V from ⟨hx,θV t⟩)
    have B : ∀ t, ContinuousAt (fun x => C x t) p := fun t =>
      (e.symm.continuousAt (A p (mem_of_mem_nhds hU) t).1).comp (f := fun x => W x t)
        ((e.continuousAt ep).add continuousAt_const)
    have θ0 : ∀ t ≤ (1:ℝ)/4, θ t = r/2 * (0-i) := by
      intro t h; unfold θ; rw [smoothTransition.zero_of_nonpos (by linarith)]
    have θ1 : ∀ t ≥ (3:ℝ)/4, θ t = r/2 * (1-i) := by
      intro t h; unfold θ; rw [smoothTransition.one_of_one_le (by linarith)]
    have D : 0 < dist (C p 0) (C p 1) := by
      apply dist_pos.mpr
      intro eq
      have z := e.symm.injOn (A p (mem_of_mem_nhds hU) 0).1 (A p (mem_of_mem_nhds hU) 1).1 eq
      have z' := add_left_cancel z
      have zz := sub_eq_zero.mpr z'
      rw [← sub_smul, smul_eq_zero] at zz
      rcases zz with h|h
      · rw [θ0 0 (by norm_num), θ1 1 (by norm_num)] at h; nlinarith
      · exact vne h
    refine ⟨_,half_pos D,?_⟩
    filter_upwards [hU,e.open_source.mem_nhds ep, ((B 0).tendsto.dist (B 1).tendsto).eventually
      (lt_mem_nhds (half_lt_self D))] with x hx hxe dx
    have wd : ContDiff ℝ 1 (W x) := contDiff_const.add (θd.smul contDiff_const)
    have cd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 (C x) := fun t =>
      (contMDiffOn_chart_symm (I := 𝓡 n) (x := p) (n := 1) |>.contMDiffAt
        (e.open_target.mem_nhds (A x hx t).1)).comp t wd.contMDiff.contMDiffAt
    refine ⟨C x, ⟨⟨cd,?_⟩,?_,?_,?_⟩,dx⟩
    · intro t
      let q := C x t
      have src : q ∈ e.source := e.map_target (A x hx t).1
      let L := mfderiv (𝓡 n) (𝓡 n) e q
      have LX : L (X q) = v := by
        unfold L e
        rw [mfderiv_chartAt_eq_tangentCoordChange src]
        let τ := trivializationAt (Euc n) (TangentSpace (𝓡 n)) p
        have eq := congrArg Prod.snd (τ.apply_mk_symm (b := q) src (τ ⟨p,T p⟩).2)
        exact eq.trans (tangentCoordChange_self (I := 𝓡 n) (x := p) (z := p) (mem_extChartAt_source (I := 𝓡 n) p))
      have inj : Function.Injective L := by
        intro u w hw
        unfold L e at hw
        rw [mfderiv_chartAt_eq_tangentCoordChange src] at hw
        have h := congrArg (tangentCoordChange (𝓡 n) p q q) hw
        have hq := mem_extChartAt_source (I := 𝓡 n) q
        have hs' : q ∈ (extChartAt (𝓡 n) p).source := by rw [extChartAt_source]; exact src
        have inv (a : Euc n) : tangentCoordChange (𝓡 n) p q q
            (tangentCoordChange (𝓡 n) q p q a) = a :=
          (tangentCoordChange_comp ⟨⟨hq,hs'⟩,hq⟩).trans (tangentCoordChange_self hq)
        exact (inv u).symm.trans (h.trans (inv w))
      have ec : e ∘ C x = W x := funext fun s => e.right_inv (A x hx s).1
      have ww : HasDerivAt (W x) (deriv θ t • v) t :=
        ((θd.differentiable one_ne_zero t).hasDerivAt.smul_const v).const_add (e x)
      have vel : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (C x) t (1:ℝ) = deriv θ t • X q := by
        apply inj
        rw [map_smul, LX]
        have h := mfderiv_comp t ((contMDiffOn_chart (I := 𝓡 n) (n := 1) (x := p)).contMDiffAt
          (e.open_source.mem_nhds src) |>.mdifferentiableAt one_ne_zero)
          ((cd t).mdifferentiableAt one_ne_zero)
        change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (e ∘ C x) t = _ at h
        rw [ec,mfderiv_eq_fderiv] at h
        exact (congrArg (fun l => l (1:ℝ)) h.symm).trans ww.deriv
      rw [vel]
      have h0 : 0 ≤ deriv θ t := θm.deriv_nonneg
      unfold IsFutureCausal
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      refine ⟨mul_nonpos_of_nonneg_of_nonpos h0 (mul_nonpos_of_nonneg_of_nonpos h0
        (A x hx t).2.1.le), ?_⟩
      rcases h0.eq_or_lt with h|h
      · right; rw [← h, zero_smul]
      exact Or.inl (mul_neg_of_pos_of_neg h (A x hx t).2.2)
    · have h : θ i = 0 := by
        rcases hi with rfl|rfl
        · rw [θ0 0 (by norm_num)]; ring
        · rw [θ1 1 (by norm_num)]; ring
      simp [C,W,h,e.left_inv hxe]
    · intro t h; simp only [C,Function.comp_apply,W,θ0 t h,θ0 0 (by norm_num)]
    · intro t h; simp only [C,Function.comp_apply,W,θ1 t h,θ1 1 (by norm_num)]
  have pick : ∀ i : ℝ, i = 0 ∨ i = 1 → ∃ P : M → ℝ → M, (∀ x, Step i x (P x)) ∧
      ∀ p : M, ∃ d : ℝ, 0 < d ∧ ∀ᶠ x in 𝓝 p, d < dist (P x 0) (P x 1) := by
    intro i hi
    let S := fun x => {r : ℝ | r ≤ 1 ∧ ∃ γ, Step i x γ ∧ r < dist (γ 0) (γ 1)}
    have near : ∀ p : M, ∃ d : ℝ, 0 < d ∧ ∀ᶠ x in 𝓝 p, d ∈ S x := by
      intro p
      obtain ⟨d,hd,h⟩ := loc i hi p
      refine ⟨min d 1,lt_min hd zero_lt_one,?_⟩
      filter_upwards [h] with x hx
      obtain ⟨γ,hγ,hh⟩ := hx
      exact ⟨min_le_right _ _,γ,hγ,lt_of_le_of_lt (min_le_left _ _) hh⟩
    have bd (x : M) : BddAbove (S x) := ⟨1,fun _ h => h.1⟩
    have aux (x : M) : ∃ γ, Step i x γ ∧ sSup (S x)/2 < dist (γ 0) (γ 1) := by
      obtain ⟨d,hd,h⟩ := near x
      have h' := h.self_of_nhds
      obtain ⟨r,⟨_,γ,hγ,hg'⟩,hr⟩ := exists_lt_of_lt_csSup (show (S x).Nonempty from ⟨d,h'⟩)
        (half_lt_self (hd.trans_le (le_csSup (bd x) h')))
      exact ⟨γ,hγ,hr.trans hg'⟩
    choose P hP hD using aux
    refine ⟨P,hP,fun p => ?_⟩
    obtain ⟨d,hd,h⟩ := near p
    refine ⟨d/2,half_pos hd,?_⟩
    filter_upwards [h] with x hx
    exact lt_of_le_of_lt (by exact div_le_div_of_nonneg_right (le_csSup (bd x) hx) (by norm_num)) (hD x)
  obtain ⟨P,hP,dP⟩ := pick 0 (Or.inl rfl)
  obtain ⟨Q,hQ,dQ⟩ := pick 1 (Or.inr rfl)
  let p : M := Classical.arbitrary M
  let u : ℕ → M := Nat.rec p (fun _ x => P x 1)
  let v : ℕ → M := Nat.rec p (fun _ x => Q x 0)
  let C : ℤ → ℝ → M := fun z => match z with
    | .ofNat k => P (u k)
    | .negSucc k => Q (v k)
  have st : ∀ z, Good (C z) ∧ (∀ t ≤ (1:ℝ)/4, C z t = C z 0) ∧
      (∀ t ≥ (3:ℝ)/4, C z t = C z 1) := by
    rintro (k|k)
    · exact ⟨(hP _).1,(hP _).2.2⟩
    · exact ⟨(hQ _).1,(hQ _).2.2⟩
  have join : ∀ z, C z 1 = C (z+1) 0 := by
    rintro (k|(_ | k))
    · exact (hP (u (k+1))).2.1.symm
    · exact (hQ p).2.1.trans (hP p).2.1.symm
    · exact (hQ (v (k+1))).2.1
  let G := fun t : ℝ => C ⌊t⌋ (t-⌊t⌋)
  have val (z : ℤ) (t : ℝ) (hl : (z:ℝ) ≤ t) (hr : t < (z:ℝ)+1) : G t = C z (t-z) := by
    simp only [G,Int.floor_eq_iff.mpr ⟨hl,hr⟩]
  have repr (t : ℝ) : ∃ z : ℤ, G =ᶠ[𝓝 t] fun s => C z (s-z) := by
    let z := ⌊t⌋
    have a : (z:ℝ) ≤ t := Int.floor_le _
    have b : t < (z:ℝ)+1 := Int.lt_floor_add_one _
    refine ⟨z,?_⟩
    filter_upwards [Ioo_mem_nhds (show (z:ℝ)-1/4 < t by linarith) b] with s hs
    rcases le_or_gt (z:ℝ) s with h|h
    · exact val z s h hs.2
    have h' := hs.1
    rw [val (z-1) s (by push_cast; linarith) (by push_cast; linarith),
      (st (z-1)).2.2 _ (by push_cast; linarith), join, sub_add_cancel,
      (st z).2.1 (s-z) (by linarith)]
  have ggood : Good G := by
    have both (t : ℝ) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) 1 G t ∧
        IsFutureCausal n M g T (G t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) G t (1:ℝ)) := by
      obtain ⟨z,hz⟩ := repr t
      let f := fun s : ℝ => s-z
      have fd : ContDiff ℝ 1 f := by unfold f; fun_prop
      have h := (st z).1
      refine ⟨((h.1.comp fd.contMDiff) t).congr_of_eventuallyEq hz,?_⟩
      have tr : ∀ (A : ℝ → M), A =ᶠ[𝓝 t] G →
          IsFutureCausal n M g T (A t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) A t (1:ℝ)) →
          IsFutureCausal n M g T (G t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) G t (1:ℝ)) := by
        intro A hA h1
        have eq := hA.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := 𝓡 n)
        let R := fun (q : M) (w : Euc n) => IsFutureCausal n M g T q w
        change R (G t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) G t (1:ℝ))
        rw [← eq, ← hA.self_of_nhds]
        exact h1
      apply tr (C z ∘ f) hz.symm
      rw [mfderiv_comp t ((h.1 _).mdifferentiableAt one_ne_zero)
        (fd.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero)]
      change IsFutureCausal n M g T (C z (f t)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (C z) (f t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t (1:ℝ)))
      rw [mfderiv_eq_fderiv]
      have df : fderiv ℝ f t (1:ℝ) = 1 := (hasDerivAt_id' t).sub_const (z:ℝ) |>.deriv
      change IsFutureCausal n M g T (C z (f t)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (C z) (f t) (deriv f t))
      change deriv f t = 1 at df
      let R := fun a : ℝ => IsFutureCausal n M g T (C z (f t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (C z) (f t) a)
      exact (congrArg R df).mpr (h.2 (f t))
    exact ⟨fun t => (both t).1,fun t => (both t).2⟩
  have atInt (z : ℤ) : G z = C z 0 := by
    rw [val z z le_rfl (by linarith),sub_self]
  have gu (k : ℕ) : G k = u k := by
    rw [← Int.cast_natCast, atInt]
    exact (hP (u k)).2.1
  have gv (k : ℕ) : G (-(k:ℝ)) = v k := by
    cases k with
    | zero => have h := gu 0; rw [Nat.cast_zero] at h; rw [Nat.cast_zero,neg_zero]; exact h
    | succ k =>
      rw [show -((k.succ:ℕ):ℝ) = ((Int.negSucc k : ℤ):ℝ) by simp,atInt]
  have ha : ∀ x : M, ¬ Tendsto (G ∘ Real.tan) (𝓝[>] (-(π/2))) (𝓝 x) := by
    intro x hx
    have h : Tendsto v atTop (𝓝 x) := by
      have hh := (hx.comp Real.tendsto_arctan_atBot).comp
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa only [Function.comp_def,Real.tan_arctan,gv] using hh
    obtain ⟨d,hd,hq⟩ := dQ x
    have h' := h.comp (tendsto_add_atTop_nat 1)
    have hh := h'.dist h
    rw [dist_self] at hh
    obtain ⟨k,hk,hk'⟩ := ((h.eventually hq).and (hh.eventually (gt_mem_nhds hd))).exists
    rw [(hQ _).2.1] at hk
    exact (not_lt.mpr hk.le) hk'
  have hb : ∀ x : M, ¬ Tendsto (G ∘ Real.tan) (𝓝[<] (π/2)) (𝓝 x) := by
    intro x hx
    have h : Tendsto u atTop (𝓝 x) := by
      have hh := (hx.comp Real.tendsto_arctan_atTop).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [Function.comp_def,Real.tan_arctan,gu] using hh
    obtain ⟨d,hd,hp⟩ := dP x
    have h' := h.comp (tendsto_add_atTop_nat 1)
    have hh := h.dist h'
    rw [dist_self] at hh
    obtain ⟨k,hk,hk'⟩ := ((h.eventually hp).and (hh.eventually (gt_mem_nhds hd))).exists
    rw [(hP _).2.1] at hk
    exact (not_lt.mpr hk.le) hk'
  have td : ContDiffOn ℝ 1 Real.tan (Ioo (-(π/2)) (π/2)) :=
    fun t h => (Real.contDiffAt_tan.mpr (Real.cos_pos_of_mem_Ioo h).ne').contDiffWithinAt
  have hc : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 n) 1 (G ∘ Real.tan) (Ioo (-(π/2)) (π/2)) :=
    ggood.1.comp_contMDiffOn td.contMDiffOn
  have hf : ∀ t ∈ Ioo (-(π/2)) (π/2), IsFutureCausal n M g T ((G ∘ Real.tan) t)
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) (G ∘ Real.tan) t (1:ℝ)) := by
    intro t ht'
    have htd := (td.contDiffAt (isOpen_Ioo.mem_nhds ht')).contMDiffAt
    rw [mfderiv_comp t ((ggood.1 _).mdifferentiableAt one_ne_zero)
      (htd.mdifferentiableAt one_ne_zero)]
    let L := mfderiv 𝓘(ℝ,ℝ) (𝓡 n) G (Real.tan t)
    change IsFutureCausal n M g T (G (Real.tan t)) (L (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) Real.tan t (1:ℝ)))
    rw [mfderiv_eq_fderiv]
    change IsFutureCausal n M g T (G (Real.tan t)) (L (deriv Real.tan t))
    have eq : L (deriv Real.tan t) = deriv Real.tan t • L (1:ℝ) :=
      (congrArg L (mul_one (deriv Real.tan t)).symm).trans (L.map_smul (deriv Real.tan t) (1:ℝ))
    rw [eq]
    obtain ⟨h1,h2⟩ := ggood.2 (Real.tan t)
    have h0 : 0 ≤ deriv Real.tan t := by rw [(Real.hasDerivAt_tan_of_mem_Ioo ht').deriv]; positivity
    unfold IsFutureCausal
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine ⟨mul_nonpos_of_nonneg_of_nonpos h0 (mul_nonpos_of_nonneg_of_nonpos h0 h1), ?_⟩
    rcases h0.eq_or_lt with h|h
    · right; rw [← h, zero_smul]
    rcases h2 with h2|h2
    · exact Or.inl (mul_neg_of_pos_of_neg h h2)
    · right; change L (1:ℝ) = 0 at h2; rw [h2, smul_zero]
  exact stop (-(π/2)) (π/2) (G ∘ Real.tan) (by linarith [Real.pi_pos]) hc hf ha hb

