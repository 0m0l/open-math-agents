import OMAStatements.S_mo_295182

namespace OMA.Mo295182

open Set Filter Topology

private theorem tube {A Y T : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    [TopologicalSpace T] [CompactSpace T]
    (H : A × T → Y) (hH : Continuous H) (U : Set Y)
    (hU : IsOpen U) (x : A) (hu : ∀ t, H (x,t) ∈ U) :
    ∀ᶠ z in nhds x, ∀ t, H (z,t) ∈ U := by
  have hh : {x} ×ˢ (univ : Set T) ⊆ H ⁻¹' U := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    have e : z = x := hz
    subst z
    exact hu t
  have h := (hU.preimage hH).mem_nhdsSet.mpr hh
  rw [isCompact_singleton.nhdsSet_prod_eq isCompact_univ, nhdsSet_singleton,
    nhdsSet_univ] at h
  obtain ⟨p,hp,q,hq,hsub⟩ := Filter.mem_prod_iff.mp h
  have hq' : q = univ := by simpa using hq
  filter_upwards [hp] with z hz t
  exact hsub ⟨hz, hq' ▸ mem_univ t⟩

-- A path ending to the right inherits its label at the last crossing of the middle strip.
private theorem finalLabel {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    [PreconnectedSpace A] (H : A × NNReal → Y) (hH : Continuous H)
    (p : Y → ℝ) (hp : Continuous p) (label : Y → Bool)
    (a b : NNReal) (hab : a ≤ b)
    (hstart : ∀ x, p (H (x,a)) < 1)
    (hend : ∀ x, 2 < p (H (x,b)))
    (hlocal : ∀ y, 1 < p y → p y < 2 →
      ∀ᶠ z in 𝓝 y, label z = label y)
    (hpath : ∀ (f : NNReal → Y) (_hf : Continuous f) (s t : NNReal),
      s ≤ t → (∀ r ∈ Icc s t, 1 < p (f r)) → label (f s) = label (f t)) :
    ∀ x y, label (H (x,b)) = label (H (y,b)) := by
  have hLC : IsLocallyConstant (fun x => label (H (x,b))) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    let f : NNReal → Y := fun t => H (x,t)
    have hf : Continuous f := hH.comp (continuous_const.prodMk continuous_id)
    let S : Set NNReal := Icc a b ∩ (p ∘ f) ⁻¹' Iic (3/2)
    have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.preimage (hp.comp hf))
    have ha : a ∈ S := ⟨⟨le_rfl,hab⟩, by change p (H (x,a)) ≤ 3/2; linarith [hstart x]⟩
    obtain ⟨c,hc,hmax⟩ := hS.exists_isGreatest ⟨a,ha⟩
    have hc₂ : p (f c) ≤ 3/2 := hc.2
    have hc_lt : c < b := lt_of_le_of_ne hc.1.2 (by
      intro e
      subst c
      change p (H (x,b)) ≤ 3/2 at hc₂
      linarith [hend x])
    have htail (t : NNReal) (ht : c < t) (htb : t ≤ b) : 3/2 < p (f t) := by
      by_contra! h
      exact (not_le_of_gt ht) (hmax ⟨⟨hc.1.1.trans ht.le,htb⟩,h⟩)
    have hc_eq : p (f c) = 3/2 := by
      by_contra! h
      have hh : p (f c) < 3/2 := lt_of_le_of_ne hc₂ h
      have he : ∀ᶠ t in 𝓝 c, p (f t) < 3/2 :=
        (hp.comp hf).continuousAt.eventually_mem (Iio_mem_nhds hh)
      have hn : NeBot (𝓝[>] c) := inferInstance
      have he' : ∀ᶠ t in 𝓝[>] c, p (f t) < 3/2 ∧ t ∈ Ioo c b :=
        (he.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hc_lt)
      obtain ⟨t,ht,ht'⟩ := he'.exists
      exact (not_lt_of_ge (htail t ht'.1 ht'.2.le).le) ht
    have hcu : 1 < p (f c) := by rw [hc_eq]; norm_num
    have hcv : p (f c) < 2 := by rw [hc_eq]; norm_num
    let T := Icc c b
    have : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
    have htube := tube (fun z : A × T => H (z.1,z.2.1))
      (hH.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      (p ⁻¹' Ioi 1) (isOpen_Ioi.preimage hp) x
      (fun t => by
        change 1 < p (f t.1)
        rcases eq_or_lt_of_le t.2.1 with h | h
        · simpa only [← h] using hcu
        · linarith [htail t.1 h t.2.2])
    have hc_label : ∀ᶠ z in 𝓝 x, label (H (z,c)) = label (H (x,c)) :=
      (hH.comp (continuous_id.prodMk continuous_const)).continuousAt
        (hlocal (f c) hcu hcv)
    filter_upwards [htube,hc_label] with z hz hz'
    have htz := hpath (fun t => H (z,t))
      (hH.comp (continuous_const.prodMk continuous_id)) c b hc_lt.le
      (fun t ht => hz ⟨t,ht⟩)
    have htx := hpath f hf c b hc_lt.le (fun t ht => by
      rcases eq_or_lt_of_le ht.1 with h | h
      · simpa only [← h] using hcu
      · linarith [htail t h ht.2])
    exact htz.symm.trans (hz'.trans htx)
  intro x y
  exact congrFun (hLC.eq_const y) x

private theorem uniformBand {K Y : Type*} [TopologicalSpace K] [TopologicalSpace Y]
    [BaireSpace K] [Nonempty K] (g : ℕ → K → Y) (hg : ∀ n, Continuous (g n))
    (f : K → Y) (hf : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (V : Set Y) (hV : IsClosed V) (hfv : ∀ x, f x ∈ interior V) :
    ∃ U : Set K, IsOpen U ∧ U.Nonempty ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ U, g n x ∈ V := by
  let S (N : ℕ) := ⋂ n : {n : ℕ // N ≤ n}, g n ⁻¹' V
  have hS (N : ℕ) : IsClosed (S N) := isClosed_iInter fun n => hV.preimage (hg n)
  have hc : ⋃ N, S N = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((hf x).eventually_mem (mem_interior_iff_mem_nhds.mp (hfv x)))
    exact mem_iUnion.mpr ⟨N,mem_iInter.mpr fun n => hN n n.2⟩
  obtain ⟨N,hN⟩ := nonempty_interior_of_iUnion_of_closed hS hc
  exact ⟨interior (S N),isOpen_interior,hN,N,fun n hn x hx =>
    mem_iInter.mp (interior_subset hx) ⟨n,hn⟩⟩

private abbrev Plane := ℝ × ℝ

private noncomputable def scale (n : ℕ) : ℝ := (1/8)^n

private theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

private theorem scale_sep {i j : ℕ} (h : i < j) : 8 * scale j ≤ scale i := by
  obtain ⟨k,rfl⟩ : ∃ k, j = i + (k+1) := ⟨j-i-1, by omega⟩
  have hk : (1/8 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  simp only [scale, pow_add, pow_succ]
  have hi : 0 ≤ (1/8 : ℝ)^i := by positivity
  have hh := mul_le_mul_of_nonneg_left hk hi
  nlinarith only [hh]

private noncomputable def copy (i : ℕ) (p : Plane) : Plane :=
  (scale i * p.1, scale i * (p.2 + 1))

private noncomputable def squash (y : ℝ) : ℝ := max 0 (min (y-1) (3-y))

private noncomputable def bump (y : ℝ) : ℝ := max 0 (min 1 (min (2*y-1) (3-y)))

private noncomputable def recover (i : ℕ) (p : Plane) : Plane :=
  (p.1 / scale i * bump (p.2 / scale i), squash (p.2 / scale i))

private theorem recover_cont (i : ℕ) : Continuous (recover i) := by
  unfold recover bump squash
  fun_prop

private theorem recover_self (i : ℕ) (p : Plane) (hy : p.2 ∈ Icc (0:ℝ) 1) :
    recover i (copy i p) = p := by
  have n := (scale_pos i).ne'
  simp only [recover, copy, mul_comm (scale i), mul_div_cancel_right₀ _ n]
  have hb : bump (p.2 + 1) = 1 := by
    unfold bump
    rw [min_eq_left (le_min (by linarith [hy.1]) (by linarith [hy.2])), max_eq_right (by norm_num)]
  have hs : squash (p.2 + 1) = p.2 := by
    unfold squash
    rw [min_eq_left (by linarith [hy.2])]
    simpa using max_eq_right hy.1
  simp [hb,hs]

private theorem recover_zero (i : ℕ) (p : Plane)
    (hy : p.2 ≤ scale i / 2 ∨ 3 * scale i ≤ p.2) : recover i p = 0 := by
  have hd : p.2 / scale i ≤ 1/2 ∨ 3 ≤ p.2 / scale i := by
    rcases hy with h | h
    · exact Or.inl ((div_le_iff₀ (scale_pos i)).2 (by linarith))
    · exact Or.inr ((le_div_iff₀ (scale_pos i)).2 h)
  obtain h | h := hd
  all_goals
    have hb : bump (p.2 / scale i) = 0 := by
      unfold bump
      apply max_eq_left
      first
      | exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
      | exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
    have hs : squash (p.2 / scale i) = 0 := by
      unfold squash
      apply max_eq_left
      first
      | exact (min_le_left _ _).trans (by linarith)
      | exact (min_le_right _ _).trans (by linarith)
    simp [recover,hb,hs]

private theorem recover_other {i j : ℕ} (hne : i ≠ j) (p : Plane)
    (hy : p.2 ∈ Icc (0:ℝ) 1) : recover i (copy j p) = 0 := by
  apply recover_zero
  change scale j * (p.2 + 1) ≤ scale i / 2 ∨ 3 * scale i ≤ scale j * (p.2 + 1)
  rcases lt_or_gt_of_ne hne with h | h
  · left
    have hh := mul_le_mul_of_nonneg_left (show p.2 + 1 ≤ 2 by linarith [hy.2]) (scale_pos j).le
    exact hh.trans (by linarith [scale_sep h,scale_pos j])
  · right
    nlinarith [scale_sep h, mul_nonneg (scale_pos j).le hy.1, scale_pos i]

private def axis : Set Plane := ({0} : Set ℝ) ×ˢ Icc 0 1

private def spine : Set Plane := ({0} : Set ℝ) ×ˢ Icc 0 2

private def domain (Y : Set Plane) : Set Plane := spine ∪ ⋃ i, copy i '' Y

private noncomputable def approximate (n : ℕ) (p : Plane) : Plane :=
  ∑ i ∈ Finset.range n, recover i p

private theorem approximate_cont (n : ℕ) : Continuous (approximate n) :=
  continuous_finsetSum _ (fun i _ => recover_cont i)

private theorem approximate_copy {Y : Set Plane} (hy : ∀ p ∈ Y, p.2 ∈ Icc (0:ℝ) 1)
    (n j : ℕ) (p : Plane) (hp : p ∈ Y) :
    approximate n (copy j p) = if j < n then p else 0 := by
  classical
  by_cases hj : j < n
  · rw [if_pos hj, approximate, Finset.sum_eq_single j]
    · exact recover_self j p (hy p hp)
    · exact fun i _ h => recover_other h p (hy p hp)
    · simp [hj]
  · rw [if_neg hj, approximate, Finset.sum_eq_zero]
    intro i hi
    exact recover_other (by have := Finset.mem_range.mp hi; omega) p (hy p hp)

private theorem approximate_axis (n : ℕ) (p : Plane) (hp : p.1 = 0) :
    approximate n p ∈ axis := by
  classical
  have hrec (i : ℕ) : recover i p ∈ axis := by
    change p.1 / scale i * bump (p.2 / scale i) = 0 ∧ squash (p.2 / scale i) ∈ Icc (0:ℝ) 1
    refine ⟨by simp [hp], le_max_left _ _, max_le (by norm_num) ?_⟩
    by_cases h : p.2 / scale i ≤ 2
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  by_cases he : ∃ j ∈ Finset.range n, recover j p ≠ 0
  · obtain ⟨j,hj,hj'⟩ := he
    rw [approximate, Finset.sum_eq_single j]
    · exact hrec j
    · intro i hi hne
      by_contra ht
      have hb (k : ℕ) (hk : recover k p ≠ 0) :
          scale k / 2 < p.2 ∧ p.2 < 3 * scale k := by
        constructor
        · exact lt_of_not_ge (fun h => hk (recover_zero k p (Or.inl h)))
        · exact lt_of_not_ge (fun h => hk (recover_zero k p (Or.inr h)))
      obtain h | h := lt_or_gt_of_ne hne
      · linarith [scale_sep h, (hb i ht).1, (hb j hj').2,
          -- The support intervals are disjoint.
          scale_pos j]
      · linarith [scale_sep h, (hb j hj').1, (hb i ht).2, scale_pos i]
    · exact fun h => (h hj).elim
  · rw [approximate, Finset.sum_eq_zero]
    · simp [axis]
    · exact fun i hi => not_not.mp (fun h => he ⟨i,hi,h⟩)

private theorem domain_connected {Y : Set Plane} (hY : IsPathConnected Y)
    (haxis : axis ⊆ Y) : IsPathConnected (domain Y) := by
  have hs : IsPathConnected spine :=
    (isPathConnected_singleton _).prod ((convex_Icc (0:ℝ) 2).isPathConnected ⟨0,by norm_num⟩)
  have ho : (0 : Plane) ∈ spine := by simp [spine]
  have h0 : (0 : Plane) ∈ Y := haxis (by simp [axis])
  refine ⟨0, Or.inl ho, ?_⟩
  intro p hp
  rcases hp with hp | hp
  · exact (hs.joinedIn 0 ho p hp).mono (by intro z hz; exact Or.inl hz)
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hp
    have hc : copy i 0 ∈ spine := by
      have hh : scale i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      change scale i * 0 = 0 ∧ scale i * (0+1) ∈ Icc (0:ℝ) 2
      simp only [mul_zero,zero_add,mul_one,true_and]
      exact ⟨(scale_pos i).le, hh.trans (by norm_num)⟩
    have hi : IsPathConnected (copy i '' Y) := hY.image (by unfold copy; fun_prop)
    exact ((hs.joinedIn 0 ho _ hc).mono (by intro z hz; exact Or.inl hz)).trans
      ((hi.joinedIn _ ⟨0,h0,rfl⟩ _ ⟨t,ht,rfl⟩).mono
        (by intro z hz; exact Or.inr (mem_iUnion.mpr ⟨i,hz⟩)))

private theorem approximate_mem {Y : Set Plane} (haxis : axis ⊆ Y)
    (hy : ∀ p ∈ Y, p.2 ∈ Icc (0:ℝ) 1) (n : ℕ) {p : Plane} (hp : p ∈ domain Y) :
    approximate n p ∈ Y := by
  classical
  rcases hp with hp | hp
  · exact haxis (approximate_axis n p hp.1)
  · obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hp
    rw [approximate_copy hy n i t ht]
    split_ifs
    · exact ht
    · exact haxis (by simp [axis])

private theorem approximate_stable {Y : Set Plane}
    (hy : ∀ p ∈ Y, p.2 ∈ Icc (0:ℝ) 1) (p : domain Y) :
    ∃ z, ∀ᶠ n in atTop, approximate n p.1 = z := by
  classical
  rcases p.2 with hp | hp
  · by_cases h : p.1.2 ≤ 0
    · refine ⟨0, Eventually.of_forall fun n => Finset.sum_eq_zero fun i _ => ?_⟩
      exact recover_zero i _ (Or.inl (h.trans (div_nonneg (scale_pos i).le (by norm_num))))
    · have hscale : Tendsto scale atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨N,hN⟩ := eventually_atTop.1
        (hscale.eventually_mem (Iio_mem_nhds (show 0 < p.1.2 / 3 by linarith)))
      refine ⟨approximate N p.1,eventually_atTop.2 ⟨N,fun n hn => ?_⟩⟩
      unfold approximate
      symm
      apply Finset.sum_subset (Finset.range_mono hn)
      intro i _ hi
      have hi' : N ≤ i := by simpa using hi
      have hN' : scale i < p.1.2 / 3 := hN i hi'
      exact recover_zero i _ (Or.inr (by linarith))
  · obtain ⟨i,t,ht,he⟩ := mem_iUnion.mp hp
    refine ⟨t,eventually_atTop.2 ⟨i+1,fun n hn => ?_⟩⟩
    rw [← he,approximate_copy hy n i t ht]
    exact if_pos (by omega)

-- Attach shrinking copies along a common segment and recover finitely many copies at a time.
private theorem plane_example (Y K : Set Plane)
    (_hY : IsPathConnected Y) (haxis : axis ⊆ Y)
    (hy : ∀ p ∈ Y, p.2 ∈ Icc (0:ℝ) 1) (hK : IsCompact K) (hnK : K.Nonempty)
    (hKY : K ⊆ Y) (hband : ∀ p ∈ K, 5/2 < p.1 ∧ 1/4 < p.2 ∧ p.2 < 3/4)
    (label : Y → Bool)
    (hlabel : ∀ y : Y, 2 < y.1.1 → y.1.2 ∈ Icc (1/4:ℝ) (3/4) →
       (label y = true ↔ ∃ q : ℚ, y.1.1 = (q : ℝ)))
    (hlocal : ∀ y : Y, 1 < y.1.1 → y.1.1 < 2 →
        ∀ᶠ z in 𝓝 y, label z = label y)
    (hpath : ∀ (f : NNReal → Y), Continuous f → ∀ s t : NNReal,
      s ≤ t → (∀ r ∈ Icc s t, 1 < (f r).1.1) → label (f s) = label (f t))
    (hsmall : ∀ U : Set ↑K, IsOpen U → U.Nonempty →
      ∃ L : Set ↑K, L ⊆ U ∧ IsPreconnected L ∧ ∃ x ∈ L, ∃ y ∈ L, x.1.1 < y.1.1) :
    ∃ f : domain Y → Y,
      (∃ F : ℕ → C(domain Y,Y), ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧
      ¬ ∃ H : C(domain Y × NNReal,Y), ∀ x,
        Tendsto (fun n : ℕ => H (x,(n : NNReal))) atTop (𝓝 (f x)) := by
  classical
  let X := domain Y
  let F (n : ℕ) : C(X,Y) := ⟨fun x => ⟨approximate n x.1, approximate_mem haxis hy n x.2⟩,
    ((approximate_cont n).comp continuous_subtype_val).subtype_mk _⟩
  have hs (x : X) : ∃ y : Y, ∀ᶠ n in atTop, F n x = y := by
    obtain ⟨y,hh⟩ := approximate_stable hy x
    obtain ⟨N,hN⟩ := eventually_atTop.mp hh
    refine ⟨F N x, hh.mono fun n hn => Subtype.ext ?_⟩
    exact hn.trans (hN N le_rfl).symm
  let f : X → Y := fun x => (hs x).choose
  have hf (x : X) : ∀ᶠ n in atTop, F n x = f x := (hs x).choose_spec
  refine ⟨f,⟨F,fun x => tendsto_const_nhds.congr' ((hf x).mono fun _ e => e.symm)⟩,?_⟩
  rintro ⟨H,hH⟩
  let root : X := ⟨0,Or.inl (by simp [spine])⟩
  have hroot : f root = ⟨0,haxis (by simp [axis])⟩ := by
    obtain ⟨n,hn⟩ := (hf root).exists
    rw [← hn]
    apply Subtype.ext
    change approximate n 0 = 0
    apply Finset.sum_eq_zero
    intro i hi
    exact recover_zero i _ (Or.inl (by change 0 ≤ scale i / 2; exact div_nonneg (scale_pos i).le (by norm_num)))
  let p : Y → ℝ := fun y => y.1.1
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  obtain ⟨m,hm⟩ := ((hp.tendsto (f root)).comp (hH root)).eventually_mem
    (Iio_mem_nhds (show p (f root) < 1 by rw [hroot]; norm_num [p])) |>.exists
  let e (i : ℕ) (k : K) : X := ⟨copy i k.1, Or.inr (mem_iUnion.mpr ⟨i,k.1,hKY k.2,rfl⟩)⟩
  have he (i : ℕ) : Continuous (e i) := by
    apply Continuous.subtype_mk
    unfold copy
    fun_prop
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := ⟨⟨hnK.choose, hnK.choose_spec⟩⟩
  have hleft : ∃ i, ∀ k : K, p (H (e i k,(m : NNReal))) < 1 := by
    let O : Set Plane := {z | ∀ hx : z ∈ X, p (H (⟨z,hx⟩,(m : NNReal))) < 1}
    have hO : O ∈ 𝓝 (0 : Plane) := by
      have ht : Continuous (fun x : X => p (H (x,(m : NNReal)))) :=
        hp.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
      have hh := ht.continuousAt.eventually_mem (Iio_mem_nhds hm)
      change {x : X | p (H (x,(m : NNReal))) < 1} ∈ 𝓝 (⟨0,root.2⟩ : X) at hh
      rw [nhds_subtype_eq_comap, Filter.mem_comap] at hh
      obtain ⟨V,hV,hsub⟩ := hh
      refine mem_of_superset hV ?_
      intro z hz hx
      exact hsub hz
    obtain ⟨V,hVO,hVo,hV0⟩ := mem_nhds_iff.mp hO
    have hu := tube (fun z : ℝ × K => (z.1 * z.2.1.1,z.1 * (z.2.1.2+1)))
      (by fun_prop) V hVo 0 (fun k => by change (0,0) ∈ V at hV0; simpa using hV0)
    have ht : Tendsto scale atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨i,hi⟩ := (ht.eventually hu).exists
    exact ⟨i,fun k => hVO (hi k) (e i k).2⟩
  obtain ⟨i,hi⟩ := hleft
  have hfk (k : K) : f (e i k) = ⟨k.1,hKY k.2⟩ := by
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hf (e i k))
    rw [← hn (max n (i+1)) (le_max_left _ _)]
    apply Subtype.ext
    change approximate (max n (i+1)) (copy i k.1) = k.1
    rw [approximate_copy hy _ _ _ (hKY k.2),if_pos (by omega)]
  let V : Set Y := {y | 5/2 ≤ y.1.1 ∧ y.1.2 ∈ Icc (1/4:ℝ) (3/4)}
  have hV : IsClosed V := (isClosed_Ici.preimage hp).inter
    (isClosed_Icc.preimage (continuous_snd.comp continuous_subtype_val))
  have hfV (k : K) : f (e i k) ∈ interior V := by
    rw [hfk]
    apply mem_interior_iff_mem_nhds.mpr
    have h := hband k.1 k.2
    exact Filter.inter_mem
      (mem_of_superset (hp.continuousAt.eventually_mem (Ioi_mem_nhds h.1)) (fun z hz => show 5/2 ≤ z.1.1 from le_of_lt hz))
      (mem_of_superset ((continuous_snd.comp continuous_subtype_val).continuousAt.eventually_mem
        (Ioo_mem_nhds h.2.1 h.2.2)) (fun z hz => show z.1.2 ∈ Icc (1/4:ℝ) (3/4) from Ioo_subset_Icc_self hz))
  obtain ⟨U,hUo,hUne,N,hN⟩ := uniformBand (fun n k => H (e i k,(n : NNReal)))
    (fun n => H.continuous.comp ((he i).prodMk continuous_const))
    (fun k => f (e i k)) (fun k => hH (e i k)) V hV hfV
  obtain ⟨L,hLU,hLc,x,hx,y,hy',hxy⟩ := hsmall U hUo hUne
  obtain ⟨n,hn⟩ := eventually_atTop.1
    (((hp.tendsto _).comp (hH (e i x))).eventually_lt
      ((hp.tendsto _).comp (hH (e i y))) (by rw [hfk,hfk]; exact hxy))
  let j := max (max m N) n
  have hjm : m ≤ j := by unfold j; omega
  have hjN : N ≤ j := by unfold j; omega
  have hjn : n ≤ j := le_max_right _ _
  have : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp hLc
  let G : L × NNReal → Y := fun z => H (e i z.1.1,z.2)
  have hG : Continuous G := H.continuous.comp
    (((he i).comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  have hjV (k : L) : G (k,(j : NNReal)) ∈ V := hN j hjN k.1 (hLU k.2)
  have hconst := finalLabel G hG p hp label (m : NNReal) (j : NNReal) (by exact_mod_cast hjm)
    (fun k => hi k.1) (fun k => by have := (hjV k).1; linarith) hlocal hpath
  let P : L → ℝ := fun k => p (G (k,(j : NNReal)))
  have hP : Continuous P := hp.comp (hG.comp (continuous_id.prodMk continuous_const))
  let a : L := ⟨x,hx⟩
  let b : L := ⟨y,hy'⟩
  have hab : P a < P b := hn j hjn
  obtain ⟨q,hq⟩ := exists_rat_btwn hab
  obtain ⟨r,hr,hra,hrb⟩ := exists_irrational_btwn hab
  have hinterval := (isPreconnected_univ : IsPreconnected (univ : Set L)).intermediate_value
    (mem_univ a) (mem_univ b) hP.continuousOn
  obtain ⟨u,_,hu⟩ := hinterval ⟨hq.1.le,hq.2.le⟩
  obtain ⟨v,_,hv⟩ := hinterval ⟨hra.le,hrb.le⟩
  have htrue := (hlabel (G (u,_)) (by have := (hjV u).1; linarith)
    (hjV u).2).2 ⟨q,hu⟩
  have hfalse := (hlabel (G (v,_)) (by have := (hjV v).1; linarith)
    (hjV v).2).1 ((hconst v u).trans htrue)
  obtain ⟨q,hq⟩ := hfalse
  exact hr ⟨q, hq.symm.trans hv⟩

private noncomputable def loc (i : ℕ) : ℝ := ((Denumerable.eqv ℚ).symm i : ℚ)

private theorem loc_inj : Function.Injective loc := by
  intro i j h
  exact (Denumerable.eqv ℚ).symm.injective (Rat.cast_injective h)

private theorem rational_loc (x : ℚ) : loc (Denumerable.eqv ℚ x) = (x : ℝ) := by
  simp [loc]

private noncomputable def amp (i : ℕ) : ℝ := (1/16) * (1/2)^i

private theorem amp_pos (i : ℕ) : 0 < amp i := by unfold amp; positivity

private theorem amp_summable : Summable amp :=
  (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_left _

private theorem amp_tsum : ∑' i, amp i = 1/8 := by
  unfold amp
  rw [tsum_mul_left, tsum_geometric_of_lt_one] <;> norm_num

private noncomputable def term (v : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  amp i * (if x = loc i then v else Real.sin (1 / (loc i - x)))

private theorem term_norm (v : ℝ) (hv : |v| ≤ 1) (i : ℕ) (x : ℝ) :
    ‖term v i x‖ ≤ amp i := by
  rw [term, Real.norm_eq_abs, abs_mul, abs_of_pos (amp_pos i)]
  apply mul_le_of_le_one_right (amp_pos i).le
  split_ifs
  · exact hv
  · exact abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

private theorem term_cont (v : ℝ) (i : ℕ) (x : ℝ) (hx : x ≠ loc i) :
    ContinuousAt (term v i) x := by
  have he : ∀ᶠ z in 𝓝 x, z ≠ loc i := isOpen_compl_singleton.mem_nhds hx
  have hc : ContinuousAt (fun z : ℝ => amp i * Real.sin (1 / (loc i-z))) x :=
    continuousAt_const.mul (Real.continuous_sin.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hx.symm)))
  exact hc.congr_of_eventuallyEq (he.mono fun z hz => by simp [term,hz])

private noncomputable def subtotal (v : ℝ) (skip : ℕ → Prop) [DecidablePred skip] (x : ℝ) :=
  ∑' i, if skip i then 0 else term v i x

private theorem subtotal_cont (v : ℝ) (hv : |v| ≤ 1) (skip : ℕ → Prop)
    [DecidablePred skip] (x : ℝ) (hx : ∀ i, ¬skip i → x ≠ loc i) :
    ContinuousAt (subtotal v skip) x := by
  have hnorm (i : ℕ) (z : ℝ) :
      ‖(if skip i then 0 else term v i z : ℝ)‖ ≤ amp i := by
    split_ifs
    · simpa using (amp_pos i).le
    · exact term_norm v hv i z
  have hu := tendstoUniformlyOn_tsum_nat (s := (univ : Set ℝ)) amp_summable
    (fun i z _ => hnorm i z)
  have hc (N : ℕ) : ContinuousAt (fun z : ℝ => ∑ i ∈ Finset.range N,
      if skip i then 0 else term v i z) x := by
    induction N with
    | zero => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x)
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      apply ih.add
      split_ifs with h
      · exact continuousAt_const
      · exact term_cont v k x (hx k h)
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := ((Metric.tendstoUniformlyOn_iff.mp hu) (ε/3) (by positivity)).exists
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc N) (ε/3) (by positivity)
  refine ⟨δ,hδ,fun z hz => ?_⟩
  have h₁ := hN z (mem_univ z)
  have h₂ := hN x (mem_univ x)
  have h₃ := hd hz
  change dist (subtotal v skip z) (subtotal v skip x) < ε
  calc
    _ ≤ dist (subtotal v skip z) (∑ i ∈ Finset.range N, if skip i then 0 else term v i z) +
          dist (∑ i ∈ Finset.range N, if skip i then 0 else term v i z) (subtotal v skip x) :=
      dist_triangle _ _ _
    _ < ε := by
      have hh := dist_triangle
        (∑ i ∈ Finset.range N, if skip i then 0 else term v i z)
        (∑ i ∈ Finset.range N, if skip i then 0 else term v i x) (subtotal v skip x)
      unfold subtotal at *
      rw [dist_comm (∑ i ∈ Finset.range N, if skip i then 0 else term v i x)] at hh
      linarith

private noncomputable def edge (v x : ℝ) := 1/2 + ∑' i, term v i x
private noncomputable def low := edge (-1)
private noncomputable def high := edge 1

private theorem edge_cont (v : ℝ) (hv : |v| ≤ 1) (x : ℝ) (hx : ∀ i, x ≠ loc i) :
    ContinuousAt (edge v) x := by
  unfold edge
  simpa [subtotal,Pi.add_def] using continuousAt_const.add
    (subtotal_cont v hv (fun _ => False) x (fun i _ => hx i))

private theorem edge_bound (v : ℝ) (hv : |v| ≤ 1) (x : ℝ) :
    edge v x ∈ Icc (3/8 : ℝ) (5/8) := by
  have hs := Summable.of_norm_bounded amp_summable (fun i => term_norm v hv i x)
  have hu := Summable.tsum_le_tsum (fun i => (abs_le.mp (term_norm v hv i x)).2) hs amp_summable
  have hl := Summable.tsum_le_tsum (fun i => (abs_le.mp (term_norm v hv i x)).1) amp_summable.neg hs
  rw [amp_tsum] at hu
  rw [tsum_neg,amp_tsum] at hl
  change 3/8 ≤ 1/2 + ∑' i, term v i x ∧ 1/2 + ∑' i, term v i x ≤ 5/8
  constructor <;> linarith

private theorem low_bound (x : ℝ) : low x ∈ Icc (3/8 : ℝ) (5/8) :=
  edge_bound (-1) (by norm_num) x

private theorem high_bound (x : ℝ) : high x ∈ Icc (3/8 : ℝ) (5/8) :=
  edge_bound 1 (by norm_num) x

private theorem low_le_high (x : ℝ) : low x ≤ high x := by
  unfold low high edge
  apply add_le_add_right
  apply Summable.tsum_le_tsum
  · intro i
    unfold term
    split_ifs <;> nlinarith [amp_pos i]
  · exact Summable.of_norm_bounded amp_summable (fun i => term_norm (-1) (by norm_num) i x)
  · exact Summable.of_norm_bounded amp_summable (fun i => term_norm 1 (by norm_num) i x)

private theorem eq_regular (x : ℝ) (hx : ∀ i, x ≠ loc i) : low x = high x := by
  simp [low,high,edge,term,hx]

private noncomputable def remainder (v : ℝ) (j : ℕ) (x : ℝ) :=
  1/2 + subtotal v (fun i => i = j) x

private theorem rem_cont (v : ℝ) (hv : |v| ≤ 1) (j : ℕ) :
    ContinuousAt (remainder v j) (loc j) := by
  apply continuousAt_const.add
  apply subtotal_cont v hv
  exact fun i hi e => hi (loc_inj e.symm)

private theorem edge_split (v : ℝ) (hv : |v| ≤ 1) (j : ℕ) (x : ℝ) :
    edge v x = remainder v j x + term v j x := by
  unfold edge remainder subtotal
  rw [(Summable.of_norm_bounded amp_summable (fun i => term_norm v hv i x)).tsum_eq_add_tsum_ite j]
  ring

private theorem rem_eq (v w : ℝ) (j : ℕ) : remainder v j (loc j) = remainder w j (loc j) := by
  unfold remainder subtotal
  congr 1
  apply tsum_congr
  intro i
  split_ifs with h
  · rfl
  · simp [term,show loc j ≠ loc i from fun e => h (loc_inj e.symm)]

private theorem low_semi : LowerSemicontinuous low := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro b
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change b < low x at hx
  by_cases h : ∃ j, x = loc j
  · obtain ⟨j,rfl⟩ := h
    rw [low,edge_split (-1) (by norm_num) j] at hx
    simp [term] at hx
    have hc : ContinuousAt (fun z => remainder (-1) j z - amp j) (loc j) :=
      (rem_cont (-1) (by norm_num) j).sub continuousAt_const
    filter_upwards [hc.eventually_mem (Ioi_mem_nhds (show b < remainder (-1) j (loc j) - amp j by linarith))] with z hz
    change b < low z
    rw [low,edge_split (-1) (by norm_num) j]
    have hb := (abs_le.mp (term_norm (-1) (by norm_num) j z)).1
    change b < remainder (-1) j z - amp j at hz
    linarith
  · exact (edge_cont (-1) (by norm_num) x (fun j e => h ⟨j,e⟩)).eventually_mem (Ioi_mem_nhds hx)

private theorem high_semi : LowerSemicontinuous (fun x => - high x) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro b
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change b < - high x at hx
  by_cases h : ∃ j, x = loc j
  · obtain ⟨j,rfl⟩ := h
    rw [high,edge_split 1 (by norm_num) j] at hx
    simp [term] at hx
    have hc : ContinuousAt (fun z => - remainder 1 j z - amp j) (loc j) :=
      (rem_cont 1 (by norm_num) j).neg.sub continuousAt_const
    filter_upwards [hc.eventually_mem (Ioi_mem_nhds (show b < - remainder 1 j (loc j) - amp j by linarith))] with z hz
    change b < - high z
    rw [high,edge_split 1 (by norm_num) j]
    have hb := (abs_le.mp (term_norm 1 (by norm_num) j z)).2
    change b < - remainder 1 j z - amp j at hz
    linarith
  · exact ((edge_cont 1 (by norm_num) x (fun j e => h ⟨j,e⟩)).neg).eventually_mem (Ioi_mem_nhds hx)

-- Complete the oscillating graph with its vertical intervals over rational abscissae.
private def coreSet (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (low p.1) (high p.1)}

private theorem core_closed (a b : ℝ) : IsClosed (coreSet a b) := by
  have hh : IsClosed {p : ℝ × ℝ | p.2 ≤ high p.1} := by
    convert high_semi.isClosed_epigraph.preimage
      (continuous_fst.prodMk continuous_snd.neg) using 1
    ext p
    change p.2 ≤ high p.1 ↔ - high p.1 ≤ - p.2
    exact neg_le_neg_iff.symm
  exact ((isClosed_Icc.preimage continuous_fst).inter
    (low_semi.isClosed_epigraph.inter hh))

private theorem core_compact (a b : ℝ) : IsCompact (coreSet a b) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (core_closed a b)
    (fun p hp => ⟨hp.1,(edge_bound (-1) (by norm_num) p.1).1.trans hp.2.1,
      hp.2.2.trans (edge_bound 1 (by norm_num) p.1).2⟩)

private theorem core_connected {a b : ℝ} (_hab : a ≤ b) :
    IsPreconnected (coreSet a b) := by
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro U V hU hV hcover hdis
  let A := Prod.fst '' (coreSet a b ∩ U)
  let B := Prod.fst '' (coreSet a b ∩ V)
  have hA : IsClosed A :=
    (((core_compact a b).inter_right hU).image continuous_fst).isClosed
  have hB : IsClosed B :=
    (((core_compact a b).inter_right hV).image continuous_fst).isClosed
  have cover : Icc a b ⊆ A ∪ B := by
    intro x hx
    rcases hcover (show (x,low x) ∈ coreSet a b from ⟨hx,le_rfl,low_le_high x⟩) with h | h
    · exact Or.inl ⟨_,⟨⟨hx,le_rfl,low_le_high x⟩,h⟩,rfl⟩
    · exact Or.inr ⟨_,⟨⟨hx,le_rfl,low_le_high x⟩,h⟩,rfl⟩
  have hfiber (x : ℝ) (hx : x ∈ Icc a b) :
      ({x} : Set ℝ) ×ˢ Icc (low x) (high x) ⊆ U ∨
      ({x} : Set ℝ) ×ˢ Icc (low x) (high x) ⊆ V := by
    have hS : ({x} : Set ℝ) ×ˢ Icc (low x) (high x) ⊆ coreSet a b := by
      rintro ⟨z,y⟩ ⟨hz,hy⟩
      have e : z = x := hz
      subst z
      exact ⟨hx,hy⟩
    have hp : IsPreconnected (({x} : Set ℝ) ×ˢ Icc (low x) (high x)) :=
      isPreconnected_singleton.prod isPreconnected_Icc
    exact isPreconnected_iff_subset_of_disjoint_closed.mp hp U V hU hV
      (hS.trans hcover) (eq_empty_iff_forall_notMem.mpr fun p hp =>
        (eq_empty_iff_forall_notMem.mp hdis) p ⟨hS hp.1,hp.2⟩)
  have hAB : Icc a b ∩ (A ∩ B) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hx,⟨p,hp,rfl⟩,⟨q,hq,he⟩⟩
    obtain h | h := hfiber p.1 hx
    · exact (eq_empty_iff_forall_notMem.mp hdis) q ⟨hq.1,h ⟨he,by simpa only [he] using hq.1.2⟩,hq.2⟩
    · exact (eq_empty_iff_forall_notMem.mp hdis) p ⟨hp.1,hp.2,h ⟨rfl,hp.1.2⟩⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc A B hA hB cover hAB with hl | hr
  · left
    intro p hp
    obtain ⟨q,hq,he⟩ := hl hp.1
    rcases hfiber p.1 hp.1 with h | h
    · exact h ⟨rfl,hp.2⟩
    · exact False.elim ((eq_empty_iff_forall_notMem.mp hdis) q
        ⟨hq.1,hq.2,h ⟨he,by simpa only [he] using hq.1.2⟩⟩)
  · right
    intro p hp
    obtain ⟨q,hq,he⟩ := hr hp.1
    rcases hfiber p.1 hp.1 with h | h
    · exact False.elim ((eq_empty_iff_forall_notMem.mp hdis) q
        ⟨hq.1,h ⟨he,by simpa only [he] using hq.1.2⟩,hq.2⟩)
    · exact h ⟨rfl,hp.2⟩

private theorem regular_loc {x : ℝ} (hx : Irrational x) (j : ℕ) : x ≠ loc j := by
  intro h
  exact hx ⟨(Denumerable.eqv ℚ).symm j,h.symm⟩

private theorem waveNear (q w d ε : ℝ) (hw : w ∈ Icc (-1:ℝ) 1) (hd : 0 < d)
    (hε : 0 < ε) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (C : Set ℝ) (hC : Dense C) :
    ∃ x ∈ C, s * (q-x) ∈ Ioo 0 d ∧ |Real.sin (1/(q-x)) - w| < ε := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs' : s * w ∈ Icc (-1:ℝ) 1 := by
    rcases hs with rfl | rfl <;> simp only [one_mul,neg_mul,mem_Icc] <;> constructor <;> linarith [hw.1,hw.2]
  have hneg : Real.sin (-(Real.pi/2)) = -1 := by rw [Real.sin_neg,Real.sin_pi_div_two]
  obtain ⟨θ,hθ,hθeq⟩ := isPreconnected_Icc.intermediate_value
    (show -(Real.pi/2) ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨le_rfl,by linarith [Real.pi_pos]⟩)
    (show Real.pi/2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],le_rfl⟩)
    Real.continuous_sin.continuousOn (by simpa only [hneg,Real.sin_pi_div_two] using hs')
  obtain ⟨n,hn⟩ := exists_nat_gt ((1/d+|θ|)/(2*Real.pi))
  let t := θ + (n : ℝ) * (2 * Real.pi)
  have ht : 1/d < t := by
    have := (div_lt_iff₀ (show 0 < 2*Real.pi by positivity)).mp hn
    dsimp [t]
    linarith [neg_abs_le θ]
  have ht0 : 0 < t := (by positivity : 0 < (1:ℝ)/d).trans ht
  let z := q - s / t
  have hz : s*(q-z) = 1/t := by
    dsimp [z]
    field_simp [ht0.ne']
    nlinarith
  have hz' : q-z ≠ 0 := by
    intro h
    rw [h,mul_zero] at hz
    exact (by positivity : 0 < (1:ℝ)/t).ne' hz.symm
  have hphase : 1/(q-z) = s*t := by
    apply (div_eq_iff hz').2
    calc
      1 = (1 / t) * t := by field_simp
      _ = (s * (q-z)) * t := by rw [hz]
      _ = _ := by ring
  have hwave : Real.sin (1/(q-z)) = w := by
    rw [hphase]
    have hsin : Real.sin t = s*w := (Real.sin_add_nat_mul_two_pi θ n).trans hθeq
    rcases hs with h | h
    · simpa [h] using hsin
    · simpa [h, Real.sin_neg] using congrArg Neg.neg hsin
  have hcz : ContinuousAt (fun x : ℝ => |Real.sin (1/(q-x))-w|) z :=
    ((Real.continuous_sin.continuousAt.comp (continuousAt_const.div
      (continuousAt_const.sub continuousAt_id) hz')).sub continuousAt_const).abs
  have hN : {x : ℝ | s*(q-x) ∈ Ioo 0 d ∧ |Real.sin (1/(q-x))-w| < ε} ∈ 𝓝 z := by
    have hlin : Continuous (fun x : ℝ => s*(q-x)) := by fun_prop
    refine Filter.inter_mem (hlin.continuousAt.eventually_mem (Ioo_mem_nhds ?_ ?_))
      (hcz.eventually_mem (Iio_mem_nhds ?_))
    · rw [hz]; positivity
    · rw [hz]
      exact (div_lt_iff₀ ht0).2 (by
        have := (div_lt_iff₀ hd).mp ht
        nlinarith)
    · rw [hwave,sub_self,abs_zero]; exact hε
  obtain ⟨U,hU,hUo,hzU⟩ := mem_nhds_iff.mp hN
  obtain ⟨x,hx,hx'⟩ := hC.exists_mem_open hUo ⟨z,hzU⟩
  exact ⟨x,hx,hU hx'⟩

private theorem dense_irr : Dense {x : ℝ | Irrational x} := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x,hx⟩ := hUne
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨r,hr,hra,hrb⟩ := exists_irrational_btwn (show x-ε < x+ε by linarith)
  exact ⟨r,hball (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith),hr⟩

private theorem approxEdge (v : ℝ) (hv : |v| ≤ 1) (j : ℕ) (w d ε : ℝ)
    (hw : w ∈ Icc (-1:ℝ) 1) (hd : 0 < d) (hε : 0 < ε)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (C : Set ℝ) (hC : Dense C) :
    ∃ x ∈ C, s*(loc j-x) ∈ Ioo 0 d ∧
      |edge v x - (remainder v j (loc j) + amp j * w)| < ε := by
  obtain ⟨δ,hδ,hrem⟩ := Metric.continuousAt_iff.mp (rem_cont v hv j) (ε/2) (by positivity)
  obtain ⟨x,hx,hpos,hwave⟩ := waveNear (loc j) w (min d δ) (ε/(2*amp j))
    hw (lt_min hd hδ) (div_pos hε (mul_pos (by norm_num) (amp_pos j))) s hs C hC
  have hxne : x ≠ loc j := by
    intro e
    simpa [e] using hpos.1
  have hd' : dist x (loc j) < δ := by
    rw [Real.dist_eq,abs_lt]
    have htop := hpos.2.trans_le (min_le_right _ _)
    have hbot := hpos.1
    rcases hs with h | h <;> rw [h] at htop hbot <;> constructor <;> linarith
  refine ⟨x,hx,⟨hpos.1,hpos.2.trans_le (min_le_left _ _)⟩,?_⟩
  have hR := hrem hd'
  rw [Real.dist_eq] at hR
  have hW := (lt_div_iff₀ (mul_pos (by norm_num) (amp_pos j))).mp hwave
  rw [edge_split v hv j,term,if_neg hxne]
  have he : remainder v j x + amp j * Real.sin (1/(loc j-x)) -
      (remainder v j (loc j) + amp j * w) =
        (remainder v j x - remainder v j (loc j)) + amp j * (Real.sin (1/(loc j-x))-w) := by ring
  rw [he]
  refine (abs_add_le ..).trans_lt ?_
  rw [abs_mul, abs_of_pos (amp_pos j)]
  nlinarith

private theorem core_regular_near (p : coreSet 3 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ z : coreSet 3 4, Irrational z.1.1 ∧ dist z p < ε := by
  by_cases hp : ∃ q : ℚ, p.1.1 = (q : ℝ)
  · obtain ⟨q,hq⟩ := hp
    let j := Denumerable.eqv ℚ q
    have hj : loc j = p.1.1 := (rational_loc q).trans hq.symm
    let w := (p.1.2 - remainder (-1) j (loc j)) / amp j
    have he : remainder (-1) j (loc j) + amp j * w = p.1.2 := by
      dsimp [w]
      field_simp [(amp_pos j).ne']
      ring
    have hw : w ∈ Icc (-1:ℝ) 1 := by
      have h := p.2.2
      rw [← hj] at h
      change edge (-1) (loc j) ≤ p.1.2 ∧ p.1.2 ≤ edge 1 (loc j) at h
      rw [edge_split (-1) (by norm_num) j,edge_split 1 (by norm_num) j,rem_eq 1 (-1) j] at h
      simp only [term,if_true,mul_neg_one,mul_one] at h
      constructor
      · exact (le_div_iff₀ (amp_pos j)).2 (by linarith [h.1])
      · exact (div_le_iff₀ (amp_pos j)).2 (by linarith [h.2])
    have hjbounds : loc j ∈ Icc (3:ℝ) 4 := hj ▸ p.2.1
    let s : ℝ := if loc j = 3 then -1 else 1
    let d := min ε (if loc j = 3 then 1 else loc j - 3)
    have hd : 0 < d := by
      unfold d
      apply lt_min hε
      split_ifs with h
      · norm_num
      · linarith [lt_of_le_of_ne hjbounds.1 (Ne.symm h)]
    have hs : s = 1 ∨ s = -1 := by unfold s; split_ifs <;> simp
    obtain ⟨x,hx,hx',he'⟩ := approxEdge (-1) (by norm_num) j w d ε hw hd hε s hs _ dense_irr
    have hbound : x ∈ Icc (3:ℝ) 4 := by
      have h1 := hx'.1
      have h2 := hx'.2.trans_le (min_le_right _ _)
      unfold s at h1 h2
      split_ifs at h1 h2 with h <;> constructor <;> linarith [hjbounds.2]
    have hz : (x,low x) ∈ coreSet 3 4 := ⟨hbound,le_rfl,low_le_high x⟩
    refine ⟨⟨(x,low x),hz⟩,hx,?_⟩
    change dist (x,low x) p.1 < ε
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,← hj]
    refine ⟨?_, by rwa [he] at he'⟩
    apply abs_lt.mpr
    have h1 := hx'.1
    have h2 := hx'.2.trans_le (min_le_left _ _)
    rcases hs with h | h <;> rw [h] at h1 h2 <;> constructor <;> linarith
  · have hi : Irrational p.1.1 := by rintro ⟨q,hq⟩; exact hp ⟨q,hq.symm⟩
    exact ⟨p,hi,by simpa using hε⟩

private theorem core_small (U : Set ↑(coreSet 3 4)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ L : Set ↑(coreSet 3 4), L ⊆ U ∧ IsPreconnected L ∧
      ∃ x ∈ L, ∃ y ∈ L, x.1.1 < y.1.1 := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU p hp
  obtain ⟨z,hz,hzp⟩ := core_regular_near p ε hε
  have hzU := hball hzp
  obtain ⟨η,hη,hball'⟩ := Metric.isOpen_iff.mp hU z hzU
  have h := z.2
  have hreg := regular_loc hz
  have hzh : z.1.2 = low z.1.1 := le_antisymm (by simpa [← eq_regular z.1.1 hreg] using h.2.2) h.2.1
  obtain ⟨δ₁,hδ₁,hlo⟩ := Metric.continuousAt_iff.mp (edge_cont (-1) (by norm_num) z.1.1 hreg) η hη
  obtain ⟨δ₂,hδ₂,hhi⟩ := Metric.continuousAt_iff.mp (edge_cont 1 (by norm_num) z.1.1 hreg) η hη
  have h3 : 3 < z.1.1 := lt_of_le_of_ne h.1.1 (fun e => hz ⟨3,by push_cast; exact e⟩)
  have h4 : z.1.1 < 4 := lt_of_le_of_ne h.1.2 (fun e => hz ⟨4,by push_cast; exact e.symm⟩)
  let d := min (min δ₁ δ₂) (min η (min (z.1.1-3) (4-z.1.1))) / 2
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < min (min δ₁ δ₂) (min η (min (z.1.1-3) (4-z.1.1))) := by
    change 0 < _ / 2 at hd
    unfold d
    linarith
  let a := z.1.1 - d
  let b := z.1.1 + d
  have hab : a < b := by unfold a b; linarith
  have hab' : Icc a b ⊆ Icc (3:ℝ) 4 := by
    intro x hx
    have hh := hd'.trans_le (min_le_right _ _) |>.trans_le (min_le_right _ _)
    have h1 := hh.trans_le (min_le_left _ _)
    have h2 := hh.trans_le (min_le_right _ _)
    change a ≤ x ∧ x ≤ b at hx
    unfold a b at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hsub : coreSet a b ⊆ coreSet 3 4 := fun p hp => ⟨hab' hp.1,hp.2⟩
  let L : Set ↑(coreSet 3 4) := Subtype.val ⁻¹' coreSet a b
  refine ⟨L,?_,?_,?_⟩
  · intro p hp
    apply hball'
    change dist p.1 z.1 < η
    rw [Prod.dist_eq,max_lt_iff]
    have hdist : dist p.1.1 z.1.1 ≤ d := by
      have hh : p.1.1 ∈ Icc a b := hp.1
      rw [Real.dist_eq,abs_le]
      unfold a b at hh
      constructor <;> linarith [hh.1,hh.2]
    have hL := hlo (hdist.trans_lt ((hd'.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)))
    have hH := hhi (hdist.trans_lt ((hd'.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)))
    change dist (low p.1.1) (low z.1.1) < η at hL
    change dist (high p.1.1) (high z.1.1) < η at hH
    rw [Real.dist_eq,abs_lt] at hL hH
    rw [← eq_regular z.1.1 hreg,← hzh] at hH
    rw [← hzh] at hL
    have hbp : p.1.2 ∈ Icc (low p.1.1) (high p.1.1) := hp.2
    exact ⟨hdist.trans_lt ((hd'.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)),
      by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hL.1,hH.2,hbp.1,hbp.2]⟩
  · have : PreconnectedSpace (coreSet a b) := isPreconnected_iff_preconnectedSpace.mp (core_connected hab.le)
    let e : coreSet a b → coreSet 3 4 := fun p => ⟨p.1,hsub p.2⟩
    have hc : Continuous e := continuous_subtype_val.subtype_mk _
    have hi := (isPreconnected_univ : IsPreconnected (univ : Set ↑(coreSet a b))).image e hc.continuousOn
    convert hi using 1
    ext p
    constructor
    · exact fun hp => ⟨⟨p.1,hp⟩,mem_univ _,rfl⟩
    · rintro ⟨x,_,rfl⟩
      exact x.2
  · have hA : (a,low a) ∈ coreSet a b := ⟨⟨le_rfl,hab.le⟩,le_rfl,low_le_high a⟩
    have hB : (b,low b) ∈ coreSet a b := ⟨⟨hab.le,le_rfl⟩,le_rfl,low_le_high b⟩
    exact ⟨⟨_,hsub hA⟩,hA,⟨_,hsub hB⟩,hB,hab⟩


private def rational (x : ℝ) : Prop := ∃ q : ℚ, x = (q : ℝ)

private noncomputable def vertical (x : ℝ) : Set ℝ := by
  classical
  exact if rational x then Icc (low x) 1 else Icc 0 (high x)

private def lowerRail : Set (ℝ × ℝ) := Icc 0 4 ×ˢ ({0} : Set ℝ)
private def upperRail : Set (ℝ × ℝ) := Icc 0 4 ×ˢ ({1} : Set ℝ)
private def middleRail : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Icc 0 1
private noncomputable def frame := (lowerRail ∪ middleRail) ∪ upperRail

private noncomputable def target : Set (ℝ × ℝ) :=
  frame ∪ ⋃ x : Icc (3:ℝ) 4, ({x.1} : Set ℝ) ×ˢ vertical x.1

private theorem target_height (p : ℝ × ℝ) (hp : p ∈ target) : p.2 ∈ Icc (0:ℝ) 1 := by
  rcases hp with ((hl | hm) | hu) | ht
  · have e : p.2 = 0 := hl.2
    simp [e]
  · exact hm.2
  · have e : p.2 = 1 := hu.2
    simp [e]
  · obtain ⟨x,hx⟩ := mem_iUnion.mp ht
    have hh := hx.2
    unfold vertical at hh
    split_ifs at hh
    · exact ⟨by linarith [(low_bound x.1).1,hh.1],hh.2⟩
    · exact ⟨hh.1,by linarith [(high_bound x.1).2,hh.2]⟩

private theorem core_sub_target : coreSet 3 4 ⊆ target := by
  intro p hp
  right
  apply mem_iUnion.mpr
  refine ⟨⟨p.1,hp.1⟩,rfl,?_⟩
  unfold vertical
  split_ifs
  · exact ⟨hp.2.1,by linarith [hp.2.2,(high_bound p.1).2]⟩
  · exact ⟨by linarith [hp.2.1,(low_bound p.1).1],hp.2.2⟩

private theorem target_pathConnected : IsPathConnected target := by
  have hc : IsPathConnected (Icc (0:ℝ) 4) :=
    (convex_Icc (0:ℝ) 4).isPathConnected ⟨0,by norm_num⟩
  have hL : IsPathConnected lowerRail := hc.prod (isPathConnected_singleton _)
  have hR : IsPathConnected upperRail := hc.prod (isPathConnected_singleton _)
  have hM : IsPathConnected middleRail := (isPathConnected_singleton _).prod
    ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,by norm_num⟩)
  have hF : IsPathConnected frame := (hL.union hM ⟨(0,0),by norm_num [lowerRail,middleRail]⟩).union
    hR ⟨(0,1),by norm_num [middleRail,upperRail,mem_union]⟩
  have hroot : (0,0) ∈ frame := Or.inl (Or.inl (by norm_num [lowerRail]))
  refine ⟨(0,0),Or.inl hroot,?_⟩
  intro p hp
  rcases hp with hp | hp
  · exact (hF.joinedIn _ hroot _ hp).mono (by intro z hz; exact Or.inl hz)
  · obtain ⟨x,hx⟩ := mem_iUnion.mp hp
    have hset : IsPathConnected (vertical x.1) := by
      unfold vertical
      split_ifs
      · exact (convex_Icc _ _).isPathConnected ⟨1,by have := (low_bound x.1).2; constructor <;> linarith⟩
      · exact (convex_Icc _ _).isPathConnected ⟨0,by have := (high_bound x.1).1; constructor <;> linarith⟩
    let T := ({x.1} : Set ℝ) ×ˢ vertical x.1
    have hT : IsPathConnected T := (isPathConnected_singleton _).prod hset
    have hmeet : ∃ q, q ∈ frame ∧ q ∈ T := by
      have hh : x.1 ∈ Icc (0:ℝ) 4 := ⟨by linarith [x.2.1], x.2.2⟩
      by_cases hr : rational x.1
      · refine ⟨(x.1,1),Or.inr ⟨hh,rfl⟩,rfl,?_⟩
        rw [vertical,if_pos hr]
        exact ⟨(low_bound x.1).2.trans (by norm_num),le_rfl⟩
      · refine ⟨(x.1,0),Or.inl (Or.inl ⟨hh,rfl⟩),rfl,?_⟩
        rw [vertical,if_neg hr]
        exact ⟨le_rfl,(by norm_num : (0:ℝ) ≤ 3/8).trans (high_bound x.1).1⟩
    obtain ⟨q,hq,hq'⟩ := hmeet
    exact ((hF.joinedIn _ hroot _ hq).mono (by intro z hz; exact Or.inl hz)).trans
      ((hT.joinedIn _ hq' _ hx).mono (by intro z hz; exact Or.inr (mem_iUnion.mpr ⟨x,hz⟩)))

private theorem target_interior {p : ℝ × ℝ} (hp : p ∈ target) (hx : 1 < p.1)
    (hy : p.2 ∈ Ioo (0:ℝ) 1) : p.1 ∈ Icc (3:ℝ) 4 ∧ p.2 ∈ vertical p.1 := by
  rcases hp with ((hl | hm) | hu) | ht
  · have e : p.2 = 0 := hl.2
    linarith [hy.1]
  · have e : p.1 = 0 := hm.1
    linarith
  · have e : p.2 = 1 := hu.2
    linarith [hy.2]
  · obtain ⟨x,h⟩ := mem_iUnion.mp ht
    have e : p.1 = x.1 := h.1
    rw [e]
    exact ⟨x.2,h.2⟩

private noncomputable def tag (p : target) : Bool := by
  classical
  exact if p.1.2 = 0 then false else if p.1.2 = 1 then true else decide (rational p.1.1)

private theorem tag_low {p : target} (hx : 1 < p.1.1) (h : p.1.2 < 3/8) : tag p = false := by
  classical
  have hh := target_height p.1 p.2
  unfold tag
  split_ifs with h0 h1
  · rfl
  · linarith
  · have hv := (target_interior p.2 hx ⟨lt_of_le_of_ne hh.1 (fun e => h0 e.symm),by linarith⟩).2
    apply decide_eq_false
    intro hr
    rw [vertical,if_pos hr] at hv
    linarith [hv.1,(low_bound p.1.1).1]

private theorem tag_high {p : target} (hx : 1 < p.1.1) (h : 5/8 < p.1.2) : tag p = true := by
  classical
  have hh := target_height p.1 p.2
  unfold tag
  split_ifs with h0 h1
  · linarith
  · rfl
  · have hv := (target_interior p.2 hx ⟨by linarith,lt_of_le_of_ne hh.2 h1⟩).2
    apply decide_eq_true
    by_contra hr
    rw [vertical,if_neg hr] at hv
    linarith [hv.2,(high_bound p.1.1).2]

private theorem tag_local (p : target) (hx : 1 < p.1.1) (hx' : p.1.1 < 2) :
    ∀ᶠ z in 𝓝 p, tag z = tag p := by
  let px : target → ℝ := fun z => z.1.1
  let py : target → ℝ := fun z => z.1.2
  have hpx : Continuous px := continuous_fst.comp continuous_subtype_val
  have hpy : Continuous py := continuous_snd.comp continuous_subtype_val
  have rails (z : target) (h1 : 1 < z.1.1) (h2 : z.1.1 < 2) :
      z.1.2 = 0 ∨ z.1.2 = 1 := by
    by_contra! h
    have hb := target_height z.1 z.2
    have ht := (target_interior z.2 h1 ⟨lt_of_le_of_ne hb.1 h.1.symm,lt_of_le_of_ne hb.2 h.2⟩).1
    linarith [ht.1]
  have hev := hpx.continuousAt.eventually_mem (Ioo_mem_nhds hx hx')
  obtain h | h := rails p hx hx'
  · filter_upwards [hev,hpy.continuousAt.eventually_mem (Iio_mem_nhds (show py p < 3/8 by change p.1.2 < _; linarith))] with z hz ht
    exact (tag_low hz.1 ht).trans (tag_low hx (by linarith)).symm
  · filter_upwards [hev,hpy.continuousAt.eventually_mem (Ioi_mem_nhds (show 5/8 < py p by change _ < p.1.2; linarith))] with z hz ht
    exact (tag_high hz.1 ht).trans (tag_high hx (by linarith)).symm

-- At the first passage through a rational abscissa, the two types of fibers force incompatible heights.
private theorem pathFlatForward (f : NNReal → target) (hf : Continuous f) {s t : NNReal}
    (hst : s ≤ t) (h : ∀ r ∈ Icc s t, 1 < (f r).1.1 ∧ (f r).1.2 ∈ Ioo (0:ℝ) 1) :
    ¬ (f s).1.1 < (f t).1.1 := by
  intro hlt
  let X (r : NNReal) := (f r).1.1
  let Y (r : NNReal) := (f r).1.2
  have hX : Continuous X := continuous_fst.comp (continuous_subtype_val.comp hf)
  have hY : Continuous Y := continuous_snd.comp (continuous_subtype_val.comp hf)
  obtain ⟨q,hq⟩ := exists_rat_btwn hlt
  let j := Denumerable.eqv ℚ q
  have hqL : X s < loc j := by rw [rational_loc]; exact hq.1
  have hqR : loc j < X t := by rw [rational_loc]; exact hq.2
  let S := Icc s t ∩ X ⁻¹' {loc j}
  obtain ⟨b,hb,hb'⟩ := isPreconnected_Icc.intermediate_value
    (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hX.continuousOn ⟨hqL.le,hqR.le⟩
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hX)
  obtain ⟨c,hc,hmin⟩ := hS.exists_isLeast ⟨b,hb,hb'⟩
  have hcq : X c = loc j := hc.2
  have hsc : s < c := lt_of_le_of_ne hc.1.1 (by intro e; exact hqL.ne (e ▸ hcq))
  have hbelow (u : NNReal) (hsu : s ≤ u) (huc : u < c) : X u < loc j := by
    by_contra! hge
    obtain ⟨r,hr,hr'⟩ := isPreconnected_Icc.intermediate_value
      (left_mem_Icc.mpr hsu) (right_mem_Icc.mpr hsu) hX.continuousOn ⟨hqL.le,hge⟩
    exact (not_le_of_gt (hr.2.trans_lt huc)) (hmin ⟨⟨hr.1,hr.2.trans (huc.le.trans hc.1.2)⟩,hr'⟩)
  have hgap : low (loc j) < high (loc j) := by
    unfold low high
    rw [edge_split (-1) (by norm_num) j,edge_split 1 (by norm_num) j,rem_eq 1 (-1) j]
    simp only [term,if_true,mul_neg_one,mul_one]
    linarith [amp_pos j]
  let ε := (high (loc j) - low (loc j))/5
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨δ,hδ,hYδ⟩ := Metric.continuousAt_iff.mp (hY.continuousAt (x := c)) ε hε
  have hsc' : (s:ℝ) < (c:ℝ) := by exact_mod_cast hsc
  have hm : max (s:ℝ) ((c:ℝ)-δ) < (c:ℝ) := max_lt hsc' (by linarith)
  let d : NNReal := ⟨(max (s:ℝ) ((c:ℝ)-δ) + (c:ℝ))/2,
    by have h := le_max_left (s:ℝ) ((c:ℝ)-δ); linarith [s.2,c.2]⟩
  have hd : d ∈ Ioo s c := by
    constructor
    · change (s:ℝ) < (d:ℝ)
      change (s:ℝ) < (max (s:ℝ) ((c:ℝ)-δ) + (c:ℝ))/2
      linarith [le_max_left (s:ℝ) ((c:ℝ)-δ)]
    · change (d:ℝ) < (c:ℝ)
      change (max (s:ℝ) ((c:ℝ)-δ) + (c:ℝ))/2 < (c:ℝ)
      linarith
  have hdc : dist d c < δ := by
    change dist (d:ℝ) (c:ℝ) < δ
    rw [Real.dist_eq,abs_lt]
    change -δ < (max (s:ℝ) ((c:ℝ)-δ) + (c:ℝ))/2 - (c:ℝ) ∧
      (max (s:ℝ) ((c:ℝ)-δ) + (c:ℝ))/2 - (c:ℝ) < δ
    constructor <;> linarith [le_max_right (s:ℝ) ((c:ℝ)-δ)]
  have hdy (r : NNReal) (hr : r ∈ Icc d c) : |Y r - Y c| < ε := by
    rw [← Real.dist_eq]
    apply hYδ
    apply lt_of_le_of_lt _ hdc
    change dist (r:ℝ) (c:ℝ) ≤ dist (d:ℝ) (c:ℝ)
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hr.2)),
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hd.2.le))]
    have hh : (d:ℝ) ≤ r := by exact_mod_cast hr.1
    linarith
  have hdx := hbelow d hd.1.le hd.2
  have hpre (x : ℝ) (hx : x ∈ Ioo (X d) (loc j)) :
      ∃ r ∈ Icc d c, X r = x :=
    isPreconnected_Icc.intermediate_value (left_mem_Icc.mpr hd.2.le)
      (right_mem_Icc.mpr hd.2.le) hX.continuousOn ⟨hx.1.le,hcq.symm ▸ hx.2.le⟩
  have hwidth : 0 < loc j - X d := sub_pos.mpr hdx
  obtain ⟨x,hxi,hx,hxl⟩ := approxEdge 1 (by norm_num) j (-1) (loc j-X d) ε
    (by norm_num) hwidth hε 1 (Or.inl rfl) _ dense_irr
  obtain ⟨z,hzr,hz,hzh⟩ := approxEdge (-1) (by norm_num) j 1 (loc j-X d) ε
    (by norm_num) hwidth hε 1 (Or.inl rfl) _ Rat.denseRange_cast
  have hx' : x ∈ Ioo (X d) (loc j) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hz' : z ∈ Ioo (X d) (loc j) := ⟨by linarith [hz.2],by linarith [hz.1]⟩
  obtain ⟨u,hu,hu'⟩ := hpre x hx'
  obtain ⟨v,hv,hv'⟩ := hpre z hz'
  have huST : u ∈ Icc s t := ⟨hd.1.le.trans hu.1,hu.2.trans hc.1.2⟩
  have hvST : v ∈ Icc s t := ⟨hd.1.le.trans hv.1,hv.2.trans hc.1.2⟩
  have huvert : Y u ∈ vertical x := by
    have hh := (target_interior (f u).2 (h u huST).1 (h u huST).2).2
    simpa only [← hu'] using hh
  have hvvert : Y v ∈ vertical z := by
    have hh := (target_interior (f v).2 (h v hvST).1 (h v hvST).2).2
    simpa only [← hv'] using hh
  rw [vertical,if_neg (by rintro ⟨q,hq⟩; exact hxi ⟨q,hq.symm⟩)] at huvert
  rw [vertical,if_pos (by obtain ⟨q,hq⟩ := hzr; exact ⟨q,hq.symm⟩)] at hvvert
  have hl : low (loc j) = remainder 1 j (loc j) + amp j * (-1) := by
    rw [low,edge_split (-1) (by norm_num) j,rem_eq (-1) 1 j]
    simp [term]
  have hh : high (loc j) = remainder (-1) j (loc j) + amp j * 1 := by
    rw [high,edge_split 1 (by norm_num) j,rem_eq 1 (-1) j]
    simp [term]
  rw [← hl,abs_lt] at hxl
  rw [← hh,abs_lt] at hzh
  have hu' := abs_lt.mp (hdy u hu)
  have hv' := abs_lt.mp (hdy v hv)
  have hL : high x - low (loc j) < ε := hxl.2
  have hH : -ε < low z - high (loc j) := hzh.1
  unfold ε at hL hH hu' hv'
  linarith only [hL,hH,huvert.2,hvvert.1,hu'.1,hv'.2,hgap]

private theorem pathFlat (f : NNReal → target) (hf : Continuous f) {s t : NNReal}
    (hst : s ≤ t) (h : ∀ r ∈ Icc s t, 1 < (f r).1.1 ∧ (f r).1.2 ∈ Ioo (0:ℝ) 1) :
    (f s).1.1 = (f t).1.1 := by
  apply le_antisymm
  · let g (u : NNReal) := f (s+t-u)
    have hg : Continuous g := hf.comp (by fun_prop)
    have hgST (u : NNReal) (hu : u ∈ Icc s t) : s+t-u ∈ Icc s t := by
      exact ⟨le_tsub_of_add_le_left (by simpa [add_comm] using add_le_add_left hu.2 s),
        tsub_le_iff_right.mpr (by simpa [add_comm] using add_le_add_left hu.1 t)⟩
    have he := not_lt.mp (pathFlatForward g hg hst (fun u hu => h _ (hgST u hu)))
    simpa [g,add_comm s t] using he
  · exact not_lt.mp (pathFlatForward f hf hst h)

private theorem tag_path (f : NNReal → target) (hf : Continuous f) (s t : NNReal)
    (hst : s ≤ t) (hx : ∀ r ∈ Icc s t, 1 < (f r).1.1) : tag (f s) = tag (f t) := by
  let I := Icc s t
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let F : I → Bool := fun u => tag (f u.1)
  have hF : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    let y (r : NNReal) := (f r).1.2
    have hy : Continuous y := continuous_snd.comp (continuous_subtype_val.comp hf)
    let e : I → NNReal := Subtype.val
    have he : Continuous e := continuous_subtype_val
    by_cases h0 : y u = 0
    · filter_upwards [(hy.comp he).continuousAt.eventually_mem (Iio_mem_nhds (show y u < 3/8 by linarith))] with v hv
      exact (tag_low (hx v v.2) hv).trans (tag_low (hx u u.2) (by change y u < _; linarith)).symm
    by_cases h1 : y u = 1
    · filter_upwards [(hy.comp he).continuousAt.eventually_mem (Ioi_mem_nhds (show 5/8 < y u by linarith))] with v hv
      exact (tag_high (hx v v.2) hv).trans (tag_high (hx u u.2) (by change _ < y u; linarith)).symm
    have hb := target_height (f u).1 (f u).2
    have hyu : y u ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hb.1 (fun e => h0 e.symm),lt_of_le_of_ne hb.2 h1⟩
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.preimage hy) u.1 hyu
    filter_upwards [he.continuousAt.eventually_mem (Metric.ball_mem_nhds u.1 hδ)] with v hv
    have hbetween (a b : NNReal) (ha : a ∈ I) (hb : b ∈ I)
        (ha' : a = u.1 ∨ a = v.1) (hb' : b = u.1 ∨ b = v.1) (hab : a ≤ b) :
        (f a).1.1 = (f b).1.1 := by
      apply pathFlat f hf hab
      intro r hr
      have hh : r ∈ I := ⟨ha.1.trans hr.1,hr.2.trans hb.2⟩
      refine ⟨hx r hh,hball ?_⟩
      have hh' (k : NNReal) (hk : k = u.1 ∨ k = v.1) : dist k u.1 < δ := by
        rcases hk with rfl | rfl
        · simpa using hδ
        · exact hv
      have hA := hh' a ha'
      have hB := hh' b hb'
      change dist (r:ℝ) (u.1:ℝ) < δ
      change dist (a:ℝ) (u.1:ℝ) < δ at hA
      change dist (b:ℝ) (u.1:ℝ) < δ at hB
      rw [Real.dist_eq,abs_lt] at hA hB ⊢
      have h₁ : (a:ℝ) ≤ r := by exact_mod_cast hr.1
      have h₂ : (r:ℝ) ≤ b := by exact_mod_cast hr.2
      exact ⟨by linarith [hA.1],by linarith [hB.2]⟩
    have hxx : (f v).1.1 = (f u).1.1 := by
      rcases le_total v.1 u.1 with h | h
      · exact hbetween _ _ v.2 u.2 (Or.inr rfl) (Or.inl rfl) h
      · exact (hbetween _ _ u.2 v.2 (Or.inl rfl) (Or.inr rfl) h).symm
    have hyv := hball hv
    change y v ∈ Ioo (0:ℝ) 1 at hyv
    change tag (f v) = tag (f u)
    change (f v).1.2 ∈ Ioo (0:ℝ) 1 at hyv
    change (f u).1.2 ∈ Ioo (0:ℝ) 1 at hyu
    simp only [tag,if_neg (ne_of_gt hyv.1),if_neg (ne_of_lt hyv.2),
      if_neg (ne_of_gt hyu.1),if_neg (ne_of_lt hyu.2)]
    exact congrArg (fun x : ℝ => @decide (rational x) (Classical.propDecidable _)) hxx
  exact congrFun (hF.eq_const (⟨t,right_mem_Icc.mpr hst⟩ : I)) (⟨s,left_mem_Icc.mpr hst⟩ : I)


private theorem counterexample :
    ∃ f : domain target → target,
      (∃ F : ℕ → C(domain target,target), ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧
      ¬ ∃ H : C(domain target × NNReal,target), ∀ x,
        Tendsto (fun n : ℕ => H (x,(n : NNReal))) atTop (𝓝 (f x)) := by
  classical
  apply plane_example target (coreSet 3 4) target_pathConnected
    (fun p hp => Or.inl (Or.inl (Or.inr hp))) target_height (core_compact 3 4)
    ⟨(3,low 3),⟨by norm_num,le_rfl,low_le_high 3⟩⟩ core_sub_target ?_ tag ?_ tag_local tag_path core_small
  · intro p hp
    have hlo : (3:ℝ)/8 ≤ low p.1 := (low_bound p.1).1
    have hhi : high p.1 ≤ (5:ℝ)/8 := (high_bound p.1).2
    exact ⟨by linarith [hp.1.1],
      by linarith [hp.2.1,hlo],
      by linarith [hp.2.2,hhi]⟩
  · intro p _ hp
    have h₀ : p.1.2 ≠ 0 := by linarith [hp.1]
    have h₁ : p.1.2 ≠ 1 := by linarith [hp.2]
    simp only [tag,if_neg h₀,if_neg h₁]
    exact ⟨of_decide_eq_true, decide_eq_true⟩

private noncomputable def toEuclidean : Plane ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  ((PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans (Homeomorph.piFinTwo (fun _ => ℝ))).symm

end OMA.Mo295182

open Filter Topology OMA.Mo295182 in
theorem OMA.solution : type_of% @OMA.S_mo_295182.main := by
  let e := toEuclidean
  let eX := e.image (domain target)
  let eY := e.image target
  obtain ⟨f,⟨F,hF⟩,hH⟩ := counterexample
  refine ⟨e '' domain target, e '' target,
    (domain_connected target_pathConnected (fun p hp => Or.inl (Or.inl (Or.inr hp)))).image e.continuous,
    target_pathConnected.image e.continuous, fun x => eY (f (eX.symm x)), ?_, ?_⟩
  · refine ⟨fun n => (⟨eY,eY.continuous⟩ : C(target, ↑(e '' target))).comp
      ((F n).comp ⟨eX.symm,eX.symm.continuous⟩),?_⟩
    intro x
    exact (eY.continuous.tendsto _).comp (hF (eX.symm x))
  · rintro ⟨H,h⟩
    apply hH
    let G : C(domain target × NNReal,target) :=
      ⟨fun z => eY.symm (H (eX z.1,z.2)), eY.symm.continuous.comp
        (H.continuous.comp ((eX.continuous.comp continuous_fst).prodMk continuous_snd))⟩
    refine ⟨G,fun x => ?_⟩
    have hh := (eY.symm.continuous.tendsto _).comp (h (eX x))
    simpa [G,Function.comp_def] using hh
