import OMAStatements.S_mo_309780

-- Adapted from the Apache-2.0 open batch PR #197255 by xor2k.

/-!
Banakh's Mayer–Vietoris approach to MathOverflow 309780 is realized by transition
signs for square roots. The separator is the intersection of two preconnected
closed sets covering the manifold. A sign on their intersection extends by
Urysohn's lemma and determines the mismatch between two square roots.
-/

open Set Topology TopologicalSpace

namespace IrreducibleSeparatorProof

open OMA.S_mo_309780

variable {X : Type} [TopologicalSpace X]

private theorem chart_neighborhood (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (x : X) {N : Set X} (hN : IsOpen N) (hx : x ∈ N) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ SimplyConnectedSpace W := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have he : x ∈ e.source := mem_chart_source _ _
  have heN : e x ∈ e.target ∩ e.symm ⁻¹' N :=
    ⟨e.map_source he, by simpa only [mem_preimage, e.left_inv he] using hx⟩
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.mp (e.isOpen_inter_preimage_symm hN) (e x) heN
  let B := Metric.ball (e x) r
  let W := e.source ∩ e ⁻¹' B
  have himg : e '' W = B := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hy
      have hyt : y ∈ e.target := (hrN hy).1
      refine ⟨e.symm y, ⟨e.map_target hyt, ?_⟩, e.right_inv hyt⟩
      simpa only [mem_preimage, e.right_inv hyt] using hy
  let : ContractibleSpace B := (convex_ball _ _).contractibleSpace
    ⟨e x, Metric.mem_ball_self hr⟩
  let : ContractibleSpace W :=
    (e.homeomorphOfImageSubsetSource inter_subset_left himg).contractibleSpace
  refine ⟨W, e.isOpen_inter_preimage Metric.isOpen_ball, ⟨he, Metric.mem_ball_self hr⟩,
    ?_, inferInstance⟩
  intro y hy
  have h : e.symm (e y) ∈ N := (hrN hy.2).2
  rwa [e.left_inv hy.1] at h

private theorem finite_neighborhood_cover [CompactSpace X] (U : X → Set X)
    (hU : ∀ x, IsOpen (U x)) (hx : ∀ x, x ∈ U x) :
    ∃ t : Finset X, ∀ x, ∃ i : ↥t, x ∈ U i := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨t, fun x => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (mem_univ x))
  obtain ⟨hit, hxi⟩ := mem_iUnion.mp hi
  exact ⟨⟨i, hit⟩, hxi⟩

/-- A finite cover by simply connected chart neighborhoods whose intersecting pairs
lie in a common simply connected chart neighborhood. -/
private theorem finite_chart_cover (n : ℕ) [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] :
    ∃ (ι : Type) (_ : Finite ι) (V : ι → Set X),
      (∀ i, IsOpen (V i) ∧ SimplyConnectedSpace (V i)) ∧
      (∀ x, ∃ i, x ∈ V i) ∧
      ∀ i j, (V i ∩ V j).Nonempty →
        ∃ W : Set X, IsOpen W ∧ SimplyConnectedSpace W ∧ V i ⊆ W ∧ V j ⊆ W := by
  classical
  choose W hWo hxW _ hWc using
    fun x : X => chart_neighborhood n x isOpen_univ (mem_univ x)
  have shrink (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ closure U ⊆ W x := by
    obtain ⟨U, hUo, hxU, hUW⟩ :=
      normal_exists_closure_subset (isClosed_singleton (x := x)) (hWo x)
        (singleton_subset_iff.mpr (hxW x))
    exact ⟨U, hUo, hxU (mem_singleton x), hUW⟩
  choose U hUo hxU hUW using shrink
  obtain ⟨t, ht⟩ := finite_neighborhood_cover U hUo hxU
  let N (x : X) : Set X :=
    ⋂ i : ↥t, if x ∈ W i then W i else (closure (U i))ᶜ
  have hNo (x : X) : IsOpen (N x) := by
    apply isOpen_iInter_of_finite
    intro i
    split_ifs
    · exact hWo i
    · exact isClosed_closure.isOpen_compl
  have hxN (x : X) : x ∈ N x := by
    apply mem_iInter.mpr
    intro i
    by_cases h : x ∈ W i
    · simpa only [if_pos h] using h
    · exact (if_neg h).symm ▸ (fun hx => h (hUW i hx) : x ∈ (closure (U i))ᶜ)
  choose V hVo hxV hVN hVc using fun x : X => chart_neighborhood n x (hNo x) (hxN x)
  obtain ⟨t', ht'⟩ := finite_neighborhood_cover V hVo hxV
  refine ⟨↥t', inferInstance, fun i => V i, fun i => ⟨hVo i, hVc i⟩, ht', ?_⟩
  rintro i j ⟨z, hzi, hzj⟩
  obtain ⟨k, hk⟩ := ht z
  have aux (a : X) (hza : z ∈ V a) : V a ⊆ W k := by
    have hzN := mem_iInter.mp (hVN a hza) k
    have hak : a ∈ W k := by
      by_contra ha
      rw [if_neg ha] at hzN
      exact hzN (subset_closure hk)
    intro y hy
    simpa only [if_pos hak] using mem_iInter.mp (hVN a hy) k
  exact ⟨W k, hWo k, hWc k, aux i hzi, aux j hzj⟩

private theorem frontier_separator {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (hcompl : (closure U)ᶜ.Nonempty) : IsSeparator (frontier U) := by
  refine ⟨isClosed_frontier, ?_⟩
  rw [compl_frontier_eq_union_interior, hU.interior_eq, interior_compl]
  intro hc
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := hcompl
  obtain ⟨z, _, hzU, hzV⟩ := hc U (closure U)ᶜ hU isClosed_closure.isOpen_compl
    Subset.rfl ⟨x, Or.inl hx, hx⟩ ⟨y, Or.inr hy, hy⟩
  exact hzV (subset_closure hzU)

/-- The closures of complementary sides are preconnected. Each component of the
complement has the entire irreducible separator as its frontier. -/
private theorem closed_sides [ConnectedSpace X] [LocallyConnectedSpace X]
    {S : Set X} (hS : IsIrreducibleSeparator S) :
    S.Nonempty ∧ ∃ C D : Set X, IsClosed C ∧ IsClosed D ∧
      IsPreconnected C ∧ IsPreconnected D ∧ C ∪ D = univ ∧ C ∩ D = S := by
  classical
  have hs : S.Nonempty := by
    by_contra hs
    have he : S = ∅ := not_nonempty_iff_eq_empty.mp hs
    exact hS.1.2 (by simpa [he] using (isPreconnected_univ : IsPreconnected (univ : Set X)))
  obtain ⟨s, hss⟩ := hs
  let O := Sᶜ
  have hOo : IsOpen O := hS.1.1.isOpen_compl
  have hO : O.Nonempty := by
    by_contra hn
    exact hS.1.2 (show IsPreconnected O by
      rw [not_nonempty_iff_eq_empty.mp hn]
      exact isPreconnected_empty)
  obtain ⟨a, ha⟩ := hO
  let K (x : O) := connectedComponentIn O (x : X)
  have hKo (x : O) : IsOpen (K x) := hOo.connectedComponentIn
  have hKp (x : O) : IsPreconnected (K x) := isPreconnected_connectedComponentIn
  have hKsub (x : O) : K x ⊆ O := connectedComponentIn_subset _ _
  have hxK (x : O) : (x : X) ∈ K x := mem_connectedComponentIn x.2
  have hrest (x : O) : (O \ K x).Nonempty := by
    apply not_subset.mp
    intro h
    exact hS.1.2 (show IsPreconnected O from (Subset.antisymm (hKsub x) h) ▸ hKp x)
  have hKrest (x : O) (y : ↥(O \ K x)) : K ⟨y, y.2.1⟩ ⊆ O \ K x := by
    intro z hz
    refine ⟨hKsub _ hz, fun hz' => y.2.2 ?_⟩
    have he : K x = K ⟨y, y.2.1⟩ :=
      (connectedComponentIn_eq hz').trans (connectedComponentIn_eq hz).symm
    exact (congrArg (fun T : Set X => (y : X) ∈ T) he).mpr (hxK _)
  have hrestOpen (x : O) : IsOpen (O \ K x) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    exact Filter.mem_of_superset ((hKo _).mem_nhds (hxK ⟨y, hy.1⟩)) (hKrest x ⟨y, hy⟩)
  have hfront (x : O) : frontier (K x) = S := by
    have hd : Disjoint (closure (K x)) (O \ K x) :=
      (disjoint_left.mpr fun _ hy hz => hz.2 hy : Disjoint (K x) (O \ K x)).closure_left
        (hrestOpen x)
    refine hS.2 _ ?_ (frontier_separator (hKo x) ⟨x, hxK x⟩ (hrest x |>.mono hd.subset_compl_left))
    rw [(hKo x).frontier_eq]
    intro y hy
    by_contra hn
    exact disjoint_left.mp hd hy.1 ⟨hn, hy.2⟩
  let x : O := ⟨a, ha⟩
  refine ⟨⟨s, hss⟩, closure (K x), (K x)ᶜ, isClosed_closure, (hKo x).isClosed_compl,
    (hKp x).closure, ?_, ?_, ?_⟩
  · have h_union : (K x)ᶜ = ⋃ y : ↥(O \ K x), closure (K ⟨y, y.2.1⟩) := by
      apply Subset.antisymm
      · intro z hz
        by_cases hzo : z ∈ O
        · exact mem_iUnion.mpr ⟨⟨z, hzo, hz⟩, subset_closure (hxK ⟨z, hzo⟩)⟩
        · obtain ⟨y, hy⟩ := hrest x
          have hzs : z ∈ S := by simpa [O] using hzo
          exact mem_iUnion.mpr ⟨⟨y, hy⟩, frontier_subset_closure
            ((hfront ⟨y, hy.1⟩).symm ▸ hzs)⟩
      · apply iUnion_subset
        intro y
        exact closure_minimal ((hKrest x y).trans (sdiff_subset_compl _ _))
          (hKo x).isClosed_compl
    rw [h_union]
    apply isPreconnected_iUnion
    · exact ⟨s, mem_iInter.mpr fun y => frontier_subset_closure
        ((hfront ⟨y, y.2.1⟩).symm ▸ hss)⟩
    · exact fun y => (hKp ⟨y, y.2.1⟩).closure
  · apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ K x
    · exact Or.inl (subset_closure hz)
    · exact Or.inr hz
  · exact (hKo x).frontier_eq.symm.trans (hfront x)

private theorem square_cover : IsCoveringMap (fun z : ℂˣ => z ^ 2) :=
  (Complex.isQuotientCoveringMap_npow 2).isCoveringMap

private theorem square_root_on [LocallyPathConnectedSpace X] (F : C(X, ℂˣ))
    {V : Set X} (hVo : IsOpen V) (hV : SimplyConnectedSpace V) :
    ∃ r : X → ℂˣ, ContinuousOn r V ∧ ∀ x ∈ V, r x ^ 2 = F x := by
  classical
  let : LocallyPathConnectedSpace V := hVo.locallyPathConnectedSpace
  let x₀ : V := Classical.choice inferInstance
  let F' : C(V, ℂˣ) := ⟨fun x => F x, F.continuous.comp continuous_subtype_val⟩
  obtain ⟨z, hz⟩ := (Complex.isQuotientCoveringMap_npow 2).surjective (F' x₀)
  obtain ⟨r, ⟨_, hr⟩, _⟩ := square_cover.existsUnique_continuousMap_lifts F' x₀ z hz
  let g (x : X) := if hx : x ∈ V then r ⟨x, hx⟩ else 1
  refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr ?_, fun x hx => ?_⟩
  · have hg : V.domRestrict g = ⇑r := by
      funext x
      simp only [Set.domRestrict_apply, g, dif_pos x.2]
    rw [hg]
    exact r.continuous
  · rw [show g x = r ⟨x, hx⟩ by simp only [g, dif_pos hx]]
    exact congrFun hr ⟨x, hx⟩

private theorem square_root_ratio_constant {W : Set X} (hW : IsPreconnected W)
    {a b : X → ℂˣ} (ha : ContinuousOn a W) (hb : ContinuousOn b W)
    (he : ∀ x ∈ W, a x ^ 2 = b x ^ 2) {x y : X} (hx : x ∈ W) (hy : y ∈ W) :
    a x / b x = a y / b y := by
  refine square_cover.constOn_of_comp hW (ha.div' hb) ?_ hx hy
  intro u hu v hv
  change (a u / b u) ^ 2 = (a v / b v) ^ 2
  simp only [div_pow, he u hu, he v hv, div_self']

private theorem preconnected_of_simplyConnected {V : Set X} (hV : SimplyConnectedSpace V) :
    IsPreconnected V :=
  isPreconnected_iff_preconnectedSpace.mpr (inferInstance : PreconnectedSpace V)

/-- Equal transition signs allow the local quotients of square roots to paste. -/
private theorem transition_signs [LocallyPathConnectedSpace X] {ι α : Type}
    (V : ι → Set X) (hV : ∀ i, IsOpen (V i) ∧ SimplyConnectedSpace (V i))
    (hcover : ∀ x, ∃ i, x ∈ V i)
    (hpair : ∀ i j, (V i ∩ V j).Nonempty →
      ∃ W : Set X, IsOpen W ∧ SimplyConnectedSpace W ∧ V i ⊆ W ∧ V j ⊆ W)
    (F : α → C(X, ℂˣ)) :
    ∃ code : α → (ι → ι → rootsOfUnity 2 ℂ),
      ∀ a b, code a = code b →
        ∃ g : X → ℂˣ, Continuous g ∧ ∀ x, g x ^ 2 = F a x / F b x := by
  classical
  choose r hrC hr using fun a i => square_root_on (F a) (hV i).1 (hV i).2
  have ratio_eq (a : α) (i j : ι) {x y : X} (hx : x ∈ V i ∩ V j) (hy : y ∈ V i ∩ V j) :
      r a i x / r a j x = r a i y / r a j y := by
    obtain ⟨W, hWo, hWc, hi, hj⟩ := hpair i j ⟨x, hx⟩
    obtain ⟨t, htC, ht⟩ := square_root_on (F a) hWo hWc
    have hc (k : ι) (hk : V k ⊆ W) {x y : X} (hx : x ∈ V k) (hy : y ∈ V k) :
        r a k x / t x = r a k y / t y :=
      square_root_ratio_constant (preconnected_of_simplyConnected (hV k).2)
        (hrC a k) (htC.mono hk)
        (fun z hz => (hr a k z hz).trans (ht z (hk hz)).symm) hx hy
    calc
      r a i x / r a j x = (r a i x / t x) / (r a j x / t x) := by rw [div_div_div_cancel_right]
      _ = (r a i y / t y) / (r a j y / t y) := by rw [hc i hi hx.1 hy.1, hc j hj hx.2 hy.2]
      _ = r a i y / r a j y := by rw [div_div_div_cancel_right]
  let code (a : α) (i j : ι) : rootsOfUnity 2 ℂ :=
    if h : (V i ∩ V j).Nonempty then
      ⟨r a i h.choose / r a j h.choose, (mem_rootsOfUnity _ _).mpr (by
        rw [div_pow, hr a i _ h.choose_spec.1, hr a j _ h.choose_spec.2, div_self'])⟩
    else 1
  have code_val (a : α) (i j : ι) {x : X} (hx : x ∈ V i ∩ V j) :
      (code a i j : ℂˣ) = r a i x / r a j x := by
    let h : (V i ∩ V j).Nonempty := ⟨x, hx⟩
    simp only [code, dif_pos h]
    exact ratio_eq a i j h.choose_spec hx
  refine ⟨code, fun a b hab => ?_⟩
  choose index hindex using hcover
  let g (x : X) := r a (index x) x / r b (index x) x
  have hg (j : ι) : EqOn g (fun x => r a j x / r b j x) (V j) := by
    intro x hx
    have hx' : x ∈ V (index x) ∩ V j := ⟨hindex x, hx⟩
    have he := (code_val a (index x) j hx').symm.trans
      ((congrArg (fun c : ι → ι → rootsOfUnity 2 ℂ => (c (index x) j : ℂˣ)) hab).trans
        (code_val b (index x) j hx'))
    apply div_eq_div_iff_mul_eq_mul.mpr
    exact (div_eq_div_iff_mul_eq_mul.mp he).trans (mul_comm _ _)
  refine ⟨g, ?_, fun x => ?_⟩
  · exact continuous_of_cover_nhds
      (fun x => ⟨index x, (hV (index x)).1.mem_nhds (hindex x)⟩)
      (fun j => ((hrC a j).div' (hrC b j)).congr (hg j))
  · dsimp [g]
    rw [div_pow, hr a _ _ (hindex x), hr b _ _ (hindex x)]

open scoped Classical in
private theorem extend_sign [T2Space X] [CompactSpace X] {S : Set X}
    (hS : IsClosed S) (A : Clopens S) :
    ∃ g : C(X, ℂˣ), ∀ x : S, g x = if x ∈ A then -1 else 1 := by
  classical
  let T : Set X := Subtype.val '' (A : Set S)
  let R : Set X := Subtype.val '' ((A : Set S)ᶜ)
  have hc : IsClosedMap (Subtype.val : S → X) := hS.isClosedMap_subtype_val
  have hd : Disjoint R T := by
    rw [disjoint_left]
    rintro x ⟨y, hy, rfl⟩ ⟨z, hz, he⟩
    exact hy (Subtype.val_injective he ▸ hz)
  obtain ⟨f, hf0, hf1, _⟩ :=
    exists_continuous_zero_one_of_isClosed (hc _ A.isOpen.isClosed_compl) (hc _ A.isClosed) hd
  let G (x : X) : ℂ := Complex.exp ((f x : ℂ) * (Real.pi : ℂ) * Complex.I)
  let g (x : X) : ℂˣ := Units.mk0 (G x) (Complex.exp_ne_zero _)
  have hg : Continuous g := Units.isEmbedding_val₀.continuous_iff.mpr (show Continuous G by
    dsimp only [G]
    fun_prop)
  refine ⟨⟨g, hg⟩, fun x => ?_⟩
  by_cases hx : x ∈ A
  · have hf : f (x : X) = 1 := hf1 (mem_image_of_mem _ hx)
    rw [if_pos hx]
    apply Units.ext
    simp [g, G, hf, Complex.exp_pi_mul_I]
  · have hf : f (x : X) = 0 := hf0 (mem_image_of_mem _ hx)
    rw [if_neg hx]
    apply Units.ext
    simp [g, G, hf]

private theorem paste_square {C D S : Set X} (hC : IsClosed C) (hD : IsClosed D)
    (hu : C ∪ D = univ) (hi : C ∩ D = S)
    (g : C(X, ℂˣ)) (hg : ∀ x ∈ S, g x ^ 2 = 1) :
    ∃ F : C(X, ℂˣ), (∀ x ∈ C, F x = 1) ∧ (∀ x ∈ D, F x = g x ^ 2) := by
  classical
  have hCD : Cᶜ ⊆ D := fun x hx =>
    (show x ∈ C ∪ D by rw [hu]; exact mem_univ x).resolve_left hx
  have hfront : frontier C ⊆ S := by
    rw [← hi, frontier_eq_closure_inter_closure, hC.closure_eq]
    exact inter_subset_inter_right _ (closure_minimal hCD hD)
  let f := C.piecewise (fun _ => (1 : ℂˣ)) (fun x => g x ^ 2)
  have hf : Continuous f := continuous_piecewise (fun x hx => (hg x (hfront hx)).symm)
    continuous_const.continuousOn (g.continuous.pow 2).continuousOn
  refine ⟨⟨f, hf⟩, fun x hx => ?_, fun x hx => ?_⟩
  · change f x = 1
    simp [f, hx]
  · change f x = g x ^ 2
    by_cases h : x ∈ C
    · simpa only [f, piecewise_eq_of_mem C _ _ h] using (hg x (hi ▸ ⟨h, hx⟩)).symm
    · simp [f, h]

/-- The clopen subsets of the common frontier are determined by a sign at one point
and the transition signs of local square roots. -/
private theorem finite_clopens (n : ℕ) [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {S : Set X}
    (hS : IsIrreducibleSeparator S) : Finite (Clopens S) := by
  classical
  let : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) X
  obtain ⟨⟨s, hs⟩, C, D, hCc, hDc, hC, hD, hunion, hinter⟩ := closed_sides hS
  have hCD {x : X} (hx : x ∈ S) : x ∈ C ∩ D := hinter.symm ▸ hx
  choose g hg using fun A => extend_sign hS.1.1 A
  have hsq (A : Clopens S) (x : X) (hx : x ∈ S) : g A x ^ 2 = 1 := by
    rw [hg A ⟨x, hx⟩]
    split_ifs <;> simp
  choose F hFC hFD using fun A => paste_square hCc hDc hunion hinter (g A) (hsq A)
  obtain ⟨ι, _, V, hV, hcover, hpair⟩ := finite_chart_cover (X := X) n
  obtain ⟨code, hcode⟩ := transition_signs V hV hcover hpair F
  let full (A : Clopens S) : rootsOfUnity 2 ℂ × (ι → ι → rootsOfUnity 2 ℂ) :=
    (⟨g A s, (mem_rootsOfUnity _ _).mpr (hsq A s hs)⟩, code A)
  refine Finite.of_injective full ?_
  intro A B he
  have hgs : g A s = g B s :=
    congrArg (fun c : rootsOfUnity 2 ℂ × (ι → ι → rootsOfUnity 2 ℂ) => (c.1 : ℂˣ)) he
  obtain ⟨r, hr, hroot⟩ := hcode A B (congrArg Prod.snd he)
  apply SetLike.ext
  intro x
  have hCeq : r x = r s := square_cover.constOn_of_comp hC hr.continuousOn
    (by
      intro y hy z hz
      rw [hroot y, hroot z, hFC A y hy, hFC B y hy, hFC A z hz, hFC B z hz])
    (hCD x.2).1 (hCD hs).1
  have hDeq := square_root_ratio_constant hD hr.continuousOn
    (((g A).continuous.div' (g B).continuous).continuousOn)
    (fun y hy => by
      change r y ^ 2 = (g A y / g B y) ^ 2
      rw [hroot y, hFD A y hy, hFD B y hy, div_pow]) (hCD x.2).2 (hCD hs).2
  change r x / (g A x / g B x) = r s / (g A s / g B s) at hDeq
  rw [hgs, div_self', ← hCeq] at hDeq
  have heq : g A x = g B x := eq_of_div_eq_one (div_right_inj.mp hDeq)
  rw [hg A x, hg B x] at heq
  have hne : (-1 : ℂˣ) ≠ 1 := by
    intro h
    have h' := congrArg Units.val h
    norm_num at h'
  constructor
  · intro hA
    by_contra hB
    exact hne (by simpa only [if_pos hA, if_neg hB] using heq)
  · intro hB
    by_contra hA
    exact hne (by simpa only [if_neg hA, if_pos hB] using heq.symm)

end IrreducibleSeparatorProof

open IrreducibleSeparatorProof in
theorem OMA.solution : type_of% @OMA.S_mo_309780.main := by
  intro n X _ _ _ _ _ S hS
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS.1.1.isCompact
  have : Finite (Clopens S) := finite_clopens n hS
  let f (c : Set (Clopens S)) : Set X := Subtype.val '' (⋂ A : c, (A.1 : Set S))
  apply (finite_range f).subset
  rintro _ ⟨x, rfl⟩
  refine ⟨{A | x ∈ A}, ?_⟩
  change f {A | x ∈ A} = connectedComponentIn S (x : X)
  rw [connectedComponentIn_eq_image x.2]
  change Subtype.val '' (⋂ A : {A : Clopens S | x ∈ A}, (A.1 : Set S)) =
    Subtype.val '' connectedComponent x
  congr 1
  rw [connectedComponent_eq_iInter_isClopen]
  ext y
  simp only [mem_iInter]
  exact ⟨fun h A => h ⟨⟨A.1, A.2.1⟩, A.2.2⟩,
    fun h A => h ⟨(A.1 : Set S), A.1.isClopen, A.2⟩⟩
