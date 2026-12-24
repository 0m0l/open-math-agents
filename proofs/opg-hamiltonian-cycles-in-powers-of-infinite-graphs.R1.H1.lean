import OMAReductions.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1

-- Step opg-hamiltonian-cycles-in-powers-of-infinite-graphs.R1.H1: hypothesis H1 of reduction opg-hamiltonian-cycles-in-powers-of-infinite-graphs.R1
-- Credit: @rongou
-- H1 := ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V),     (∃ (n : ℕ) (hn : 3 ≤ n) (e : ZMod n ≃ V), ∀ i : ZMod n, G.Adj (e i) (e (i + 1))) → HasHamiltonCircle G

section HamiltonCircleFinite

open OMA.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs

private lemma no_ray_of_fintype {V : Type} [Fintype V] {G : SimpleGraph V} (r : Ray G) : False :=
  not_infinite_iff_finite.mpr inferInstance (Infinite.of_injective r.vertex r.vertex.injective)

private lemma no_end_of_fintype {V : Type} [Fintype V] {G : SimpleGraph V} (ω : End G) : False :=
  Quot.inductionOn ω no_ray_of_fintype

private lemma t2Space_point_of_fintype {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    @T2Space (Point G) (graphEndTopology G) := by
  let : TopologicalSpace (Point G) := graphEndTopology G
  have hopen_edge : ∀ (e : Edge G) (a b : ℝ), IsOpen (openEdgeInterval e a b) := fun e a b =>
    TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨e, a, b, rfl⟩)
  have hopen_vtx : ∀ (v : V) (ε : Edge G → OpenUnitInterval), IsOpen (vertexNeighborhood v ε) :=
    fun v ε => TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr (Or.inl ⟨v, ε, rfl⟩))
  refine ⟨fun p q hpq => ?_⟩
  cases p with
  | endPoint ω => exact (no_end_of_fintype ω).elim
  | vertex v =>
    cases q with
    | endPoint ω => exact (no_end_of_fintype ω).elim
    | vertex w =>
      have hvw : v ≠ w := fun h => hpq (congrArg Point.vertex h)
      let ε : Edge G → OpenUnitInterval := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩
      refine ⟨vertexNeighborhood v ε, vertexNeighborhood w ε, hopen_vtx v ε, hopen_vtx w ε,
        rfl, rfl, Set.disjoint_left.mpr fun x hxv hxw => ?_⟩
      cases x with
      | endPoint ω => exact no_end_of_fintype ω
      | vertex z => exact hvw (hxv.symm.trans hxw)
      | interior e t =>
        rcases hxv with ⟨hv1, ht1⟩ | ⟨hv2, ht2⟩ <;> rcases hxw with ⟨hw1, ht3⟩ | ⟨hw2, ht4⟩
        · exact hvw (hv1.symm.trans hw1)
        · dsimp [ε] at ht1 ht4; linarith
        · dsimp [ε] at ht2 ht3; linarith
        · exact hvw (hv2.symm.trans hw2)
    | interior e t =>
      set s : ℝ := min (t.1 / 2) ((1 - t.1) / 2)
      have hs0 : 0 < s := lt_min (by linarith [t.2.1]) (by linarith [t.2.2])
      have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [t.2.2])
      have hst : s < t.1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [t.2.1])
      have hts : t.1 < 1 - s := by
        have : s ≤ (1 - t.1) / 2 := min_le_right _ _
        linarith [t.2.2]
      let ε : Edge G → OpenUnitInterval := fun _ => ⟨s, hs0, hs1⟩
      refine ⟨vertexNeighborhood v ε, openEdgeInterval e s (1 - s),
        hopen_vtx v ε, hopen_edge e s (1 - s), rfl, ⟨t, rfl, hst, hts⟩,
        Set.disjoint_left.mpr fun x hxv hxe => ?_⟩
      rcases hxe with ⟨t', rfl, ht'1, ht'2⟩
      rcases hxv with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> dsimp [ε] at * <;> linarith
  | interior e₁ t₁ =>
    cases q with
    | endPoint ω => exact (no_end_of_fintype ω).elim
    | vertex w =>
      set s : ℝ := min (t₁.1 / 2) ((1 - t₁.1) / 2)
      have hs0 : 0 < s := lt_min (by linarith [t₁.2.1]) (by linarith [t₁.2.2])
      have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [t₁.2.2])
      have hst : s < t₁.1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [t₁.2.1])
      have hts : t₁.1 < 1 - s := by
        have : s ≤ (1 - t₁.1) / 2 := min_le_right _ _
        linarith [t₁.2.2]
      let ε : Edge G → OpenUnitInterval := fun _ => ⟨s, hs0, hs1⟩
      refine ⟨openEdgeInterval e₁ s (1 - s), vertexNeighborhood w ε,
        hopen_edge e₁ s (1 - s), hopen_vtx w ε, ⟨t₁, rfl, hst, hts⟩, rfl,
        Set.disjoint_left.mpr fun x hxe hxw => ?_⟩
      rcases hxe with ⟨t', rfl, ht'1, ht'2⟩
      rcases hxw with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> dsimp [ε] at * <;> linarith
    | interior e₂ t₂ =>
      by_cases he : e₁ = e₂
      · subst he
        have htne : t₁.1 ≠ t₂.1 := fun h => hpq (by congr 1; exact Subtype.ext h)
        set m : ℝ := (t₁.1 + t₂.1) / 2
        rcases lt_or_gt_of_ne htne with hlt | hgt
        · refine ⟨openEdgeInterval e₁ 0 m, openEdgeInterval e₁ m 1,
            hopen_edge e₁ 0 m, hopen_edge e₁ m 1,
            ⟨t₁, rfl, t₁.2.1, by dsimp [m]; linarith⟩, ⟨t₂, rfl, by dsimp [m]; linarith, t₂.2.2⟩,
            Set.disjoint_left.mpr fun x h1 h2 => ?_⟩
          rcases h1 with ⟨t, rfl, _, htm⟩
          rcases h2 with ⟨t', heq, hmt', _⟩
          injection heq with _ htt'
          subst htt'
          linarith
        · refine ⟨openEdgeInterval e₁ m 1, openEdgeInterval e₁ 0 m,
            hopen_edge e₁ m 1, hopen_edge e₁ 0 m,
            ⟨t₁, rfl, by dsimp [m]; linarith, t₁.2.2⟩, ⟨t₂, rfl, t₂.2.1, by dsimp [m]; linarith⟩,
            Set.disjoint_left.mpr fun x h1 h2 => ?_⟩
          rcases h1 with ⟨t, rfl, hmt, _⟩
          rcases h2 with ⟨t', heq, _, htm'⟩
          injection heq with _ htt'
          subst htt'
          linarith
      · refine ⟨openEdgeInterval e₁ 0 1, openEdgeInterval e₂ 0 1,
          hopen_edge e₁ 0 1, hopen_edge e₂ 0 1,
          ⟨t₁, rfl, t₁.2.1, t₁.2.2⟩, ⟨t₂, rfl, t₂.2.1, t₂.2.2⟩,
          Set.disjoint_left.mpr fun x h1 h2 => ?_⟩
        rcases h1 with ⟨t, rfl, _, _⟩
        rcases h2 with ⟨t', heq, _, _⟩
        injection heq with hee _
        exact he hee

private def cycleEdge {V : Type} [LinearOrder V] {G : SimpleGraph V} {n : ℕ}
    (e : ZMod n ≃ V) (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1))) (k : ZMod n) : Edge G :=
  if h : e k < e (k + 1) then
    ⟨(e k, e (k + 1)), h, hadj k⟩
  else
    ⟨(e (k + 1), e k), lt_of_le_of_ne (le_of_not_gt h) (hadj k).ne.symm, (hadj k).symm⟩

private def cycleParam {V : Type} [LinearOrder V] {n : ℕ}
    (e : ZMod n ≃ V) (k : ZMod n) (t : OpenUnitInterval) : OpenUnitInterval :=
  if e k < e (k + 1) then
    t
  else
    ⟨1 - t.1, by linarith [t.2.2], by linarith [t.2.1]⟩

private lemma cycleEdge_injective {V : Type} [LinearOrder V] {G : SimpleGraph V} {n : ℕ}
    (hn : 3 ≤ n) (e : ZMod n ≃ V) (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1))) :
    Function.Injective (cycleEdge e hadj) := by
  intro k₁ k₂ h
  have hval : (cycleEdge e hadj k₁).1 = (cycleEdge e hadj k₂).1 := congrArg Subtype.val h
  have h2ne : (2 : ZMod n) ≠ 0 := by
    intro h0
    have : NeZero n := ⟨by omega⟩
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_zero] at hv
    have h2v : (2 : ZMod n).val = 2 := by
      change ((2 : ℕ) : ZMod n).val = 2
      exact ZMod.val_natCast_of_lt (by omega)
    omega
  unfold cycleEdge at hval
  split_ifs at hval with h1 h2 h2
  · exact e.injective (Prod.ext_iff.mp hval).1
  · have ha : e k₁ = e (k₂ + 1) := (Prod.ext_iff.mp hval).1
    have hb : e (k₁ + 1) = e k₂ := (Prod.ext_iff.mp hval).2
    have hka : k₁ = k₂ + 1 := e.injective ha
    have hkb : k₁ + 1 = k₂ := e.injective hb
    apply absurd _ h2ne
    calc (2 : ZMod n) = (k₂ + 1 + 1) - k₂ := by ring
      _ = (k₁ + 1) - k₂ := by rw [hka]
      _ = 0 := by rw [hkb, sub_self]
  · have ha : e (k₁ + 1) = e k₂ := (Prod.ext_iff.mp hval).1
    have hb : e k₁ = e (k₂ + 1) := (Prod.ext_iff.mp hval).2
    have hka : k₁ + 1 = k₂ := e.injective ha
    have hkb : k₁ = k₂ + 1 := e.injective hb
    apply absurd _ h2ne
    calc (2 : ZMod n) = (k₂ + 1 + 1) - k₂ := by ring
      _ = (k₁ + 1) - k₂ := by rw [hkb]
      _ = 0 := by rw [hka, sub_self]
  · exact e.injective (Prod.ext_iff.mp hval).2

private lemma cycleParam_injective {V : Type} [LinearOrder V] {n : ℕ}
    (e : ZMod n ≃ V) (k : ZMod n) : Function.Injective (cycleParam e k) := by
  intro t₁ t₂ h
  unfold cycleParam at h
  split_ifs at h
  · exact h
  · apply Subtype.ext
    have := congrArg Subtype.val h
    dsimp at this
    linarith

private noncomputable def phi {V : Type} [LinearOrder V] {G : SimpleGraph V} {n : ℕ}
    (e : ZMod n ≃ V) (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1))) (x : ℝ) : Point G :=
  if ht : Int.fract x = 0 then
    Point.vertex (e (⌊x⌋ : ZMod n))
  else
    Point.interior (cycleEdge e hadj (⌊x⌋ : ZMod n))
      (cycleParam e (⌊x⌋ : ZMod n)
        ⟨Int.fract x, lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm ht), Int.fract_lt_one x⟩)

private lemma phi_periodic {V : Type} [LinearOrder V] {G : SimpleGraph V} {n : ℕ}
    (e : ZMod n ≃ V) (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1)))
    (x : ℝ) (m : ℤ) : phi e hadj (x + m • (n : ℝ)) = phi e hadj x := by
  have hcast : m • (n : ℝ) = ((m * (n : ℤ) : ℤ) : ℝ) := by
    simp [zsmul_eq_mul]
  have hfl : ⌊x + m • (n : ℝ)⌋ = ⌊x⌋ + m * (n : ℤ) := by
    rw [hcast, Int.floor_add_intCast]
  have hfr : Int.fract (x + m • (n : ℝ)) = Int.fract x := by
    rw [hcast, Int.fract_add_intCast]
  have hzmod : ((⌊x + m • (n : ℝ)⌋ : ℤ) : ZMod n) = ((⌊x⌋ : ℤ) : ZMod n) := by
    rw [hfl]
    push_cast
    simp
  unfold phi
  simp only [hfr, hzmod]

private lemma phi_eq_imp_rel {V : Type} [LinearOrder V] {G : SimpleGraph V} {n : ℕ}
    (hn : 3 ≤ n) (e : ZMod n ≃ V) (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1)))
    {x y : ℝ} (hxy : phi e hadj x = phi e hadj y) :
    -x + y ∈ AddSubgroup.zmultiples (n : ℝ) := by
  unfold phi at hxy
  by_cases hx : Int.fract x = 0 <;> by_cases hy : Int.fract y = 0
  · rw [dif_pos hx, dif_pos hy] at hxy
    injection hxy with hv
    have hk : ((⌊x⌋ : ℤ) : ZMod n) = ((⌊y⌋ : ℤ) : ZMod n) := e.injective hv
    have hdiff0 : (((⌊y⌋ - ⌊x⌋ : ℤ) : ZMod n)) = 0 := by
      push_cast; rw [hk, sub_self]
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (⌊y⌋ - ⌊x⌋) n).mp hdiff0
    refine ⟨m, ?_⟩
    have hx' : x = (⌊x⌋ : ℝ) := by have := Int.floor_add_fract x; linarith
    have hy' : y = (⌊y⌋ : ℝ) := by have := Int.floor_add_fract y; linarith
    dsimp only
    rw [zsmul_eq_mul, hx', hy']
    have hm' : ((⌊y⌋ : ℝ) - (⌊x⌋ : ℝ)) = (n : ℝ) * (m : ℝ) := by
      exact_mod_cast hm
    linarith
  · rw [dif_pos hx, dif_neg hy] at hxy; cases hxy
  · rw [dif_neg hx, dif_pos hy] at hxy; cases hxy
  · rw [dif_neg hx, dif_neg hy] at hxy
    injection hxy with hedge hpar
    have hk : ((⌊x⌋ : ℤ) : ZMod n) = ((⌊y⌋ : ℤ) : ZMod n) := cycleEdge_injective hn e hadj hedge
    rw [hk] at hpar
    have ht := cycleParam_injective e ((⌊y⌋ : ℤ) : ZMod n) hpar
    have hfr : Int.fract x = Int.fract y := congrArg Subtype.val ht
    have hdiff0 : (((⌊y⌋ - ⌊x⌋ : ℤ) : ZMod n)) = 0 := by
      push_cast; rw [hk, sub_self]
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (⌊y⌋ - ⌊x⌋) n).mp hdiff0
    refine ⟨m, ?_⟩
    have hx' : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
    have hy' : y = (⌊y⌋ : ℝ) + Int.fract y := (Int.floor_add_fract y).symm
    have hm' : ((⌊y⌋ : ℝ) - (⌊x⌋ : ℝ)) = (n : ℝ) * (m : ℝ) := by
      exact_mod_cast hm
    dsimp only
    rw [zsmul_eq_mul]
    linarith

private lemma phi_preimage_openEdgeInterval_isOpen {V : Type} [LinearOrder V] {G : SimpleGraph V} {n : ℕ}
    (e : ZMod n ≃ V) (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1)))
    (e₀ : Edge G) (a b : ℝ) :
    IsOpen (phi e hadj ⁻¹' openEdgeInterval e₀ a b) := by
  rw [Metric.isOpen_iff]
  intro x hx
  rcases hx with ⟨t₀, hphix, ha, hb⟩
  have hfr_ne : Int.fract x ≠ 0 := by
    intro h0
    unfold phi at hphix
    rw [dif_pos h0] at hphix
    cases hphix
  have hphix' : Point.interior (cycleEdge e hadj (⌊x⌋ : ZMod n))
      (cycleParam e (⌊x⌋ : ZMod n)
        ⟨Int.fract x, lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hfr_ne), Int.fract_lt_one x⟩) =
      Point.interior e₀ t₀ := by
    unfold phi at hphix
    rwa [dif_neg hfr_ne] at hphix
  injection hphix' with hedge hpar
  set tx := Int.fract x
  have htx0 : 0 < tx := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hfr_ne)
  have htx1 : tx < 1 := Int.fract_lt_one x
  set δ : ℝ := min (min tx (1 - tx)) (min (t₀.1 - a) (b - t₀.1))
  have hδ : 0 < δ := lt_min (lt_min htx0 (by linarith)) (lt_min (by linarith) (by linarith))
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have hy_abs : |y - x| < δ := hy
  have hfl_y : ⌊y⌋ = ⌊x⌋ := by
    rw [Int.floor_eq_iff]
    have hx_eq : x = (⌊x⌋ : ℝ) + tx := (Int.floor_add_fract x).symm
    have h1 : |y - x| < tx := lt_of_lt_of_le hy_abs ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : |y - x| < 1 - tx := lt_of_lt_of_le hy_abs ((min_le_left _ _).trans (min_le_right _ _))
    rw [abs_lt] at h1 h2
    constructor <;> linarith
  have hfr_y : Int.fract y = tx + (y - x) := by
    rw [Int.fract, hfl_y]
    have hx_eq : x = (⌊x⌋ : ℝ) + tx := (Int.floor_add_fract x).symm
    linarith
  have hfr_y_pos : 0 < Int.fract y := by
    have h1 : |y - x| < tx := lt_of_lt_of_le hy_abs ((min_le_left _ _).trans (min_le_left _ _))
    rw [abs_lt] at h1
    linarith
  have hfr_y_ne : Int.fract y ≠ 0 := ne_of_gt hfr_y_pos
  refine ⟨cycleParam e (⌊x⌋ : ZMod n) ⟨Int.fract y, hfr_y_pos, Int.fract_lt_one y⟩, ?_, ?_, ?_⟩
  · unfold phi
    rw [dif_neg hfr_y_ne, hfl_y, hedge]
  · have h3 : |y - x| < t₀.1 - a := lt_of_lt_of_le hy_abs ((min_le_right _ _).trans (min_le_left _ _))
    rw [abs_lt] at h3
    have ht0_val := congrArg Subtype.val hpar
    unfold cycleParam at ht0_val ⊢
    split_ifs at ht0_val ⊢ <;> dsimp at ht0_val ⊢ <;> linarith
  · have h4 : |y - x| < b - t₀.1 := lt_of_lt_of_le hy_abs ((min_le_right _ _).trans (min_le_right _ _))
    rw [abs_lt] at h4
    have ht0_val := congrArg Subtype.val hpar
    unfold cycleParam at ht0_val ⊢
    split_ifs at ht0_val ⊢ <;> dsimp at ht0_val ⊢ <;> linarith

private lemma phi_continuous {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {n : ℕ}
    (e : ZMod n ≃ V) (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1))) :
    @Continuous ℝ (Point G) _ (graphEndTopology G) (phi e hadj) := by
  let : TopologicalSpace (Point G) := graphEndTopology G
  rw [continuous_generateFrom_iff]
  rintro U (⟨e₀, a, b, rfl⟩ | ⟨w, ε, rfl⟩ | ⟨removed, root, ε, _, ⟨r, _⟩, rfl⟩)
  · exact phi_preimage_openEdgeInterval_isOpen e hadj e₀ a b
  · rw [isOpen_iff_forall_mem_open]
    intro x hx
    by_cases hfr : Int.fract x = 0
    · -- x = k is an integer and e k = w
      have hkx : x = (⌊x⌋ : ℝ) := by have := Int.floor_add_fract x; linarith
      have hw : e (⌊x⌋ : ZMod n) = w := by
        change phi e hadj x ∈ vertexNeighborhood w ε at hx
        unfold phi at hx
        rw [dif_pos hfr] at hx
        exact hx
      let k : ℤ := ⌊x⌋
      let eR : Edge G := cycleEdge e hadj (k : ZMod n)
      let eL : Edge G := cycleEdge e hadj ((k - 1 : ℤ) : ZMod n)
      set δ : ℝ := min (ε eR).1 (ε eL).1
      have hδ0 : 0 < δ := lt_min (ε eR).2.1 (ε eL).2.1
      have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (ε eR).2.2
      refine ⟨Set.Ioo ((k : ℝ) - δ) ((k : ℝ) + δ), fun y hy => ?_, isOpen_Ioo, ?_⟩
      · rcases lt_trichotomy y (k : ℝ) with hlt | heq | hgt
        · -- Left side: k - δ < y < k, so ⌊y⌋ = k - 1 and fract y = y - (k - 1) > 1 - δ
          have hfly : ⌊y⌋ = k - 1 := by
            rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hy.1]
          have hfry : Int.fract y = y - (k : ℝ) + 1 := by
            rw [Int.fract, hfly]; push_cast; ring
          have hfry_pos : 0 < Int.fract y := by linarith [hy.1]
          have hfry_ne : Int.fract y ≠ 0 := ne_of_gt hfry_pos
          have hstep : ((k - 1 : ℤ) : ZMod n) + 1 = (k : ZMod n) := by push_cast; ring
          have hδL : δ ≤ (ε eL).1 := min_le_right _ _
          change phi e hadj y ∈ vertexNeighborhood w ε
          unfold phi
          rw [dif_neg hfry_ne, hfly]
          show ((eL.1.1 = w ∧ (cycleParam e ((k - 1 : ℤ) : ZMod n) ⟨Int.fract y, lt_of_le_of_ne (Int.fract_nonneg y) (Ne.symm hfry_ne), Int.fract_lt_one y⟩).1 < (ε eL).1) ∨
                (eL.1.2 = w ∧ 1 - (ε eL).1 < (cycleParam e ((k - 1 : ℤ) : ZMod n) ⟨Int.fract y, lt_of_le_of_ne (Int.fract_nonneg y) (Ne.symm hfry_ne), Int.fract_lt_one y⟩).1))
          dsimp only [eL, cycleEdge, cycleParam] at hδL ⊢
          split_ifs at hδL ⊢ with hord
          · right
            refine ⟨by dsimp; rw [hstep, hw], ?_⟩
            dsimp; linarith [hy.1]
          · left
            refine ⟨by dsimp; rw [hstep, hw], ?_⟩
            dsimp; linarith [hy.1]
        · -- Center: y = k
          subst heq
          change phi e hadj (k : ℝ) ∈ vertexNeighborhood w ε
          unfold phi
          rw [dif_pos (Int.fract_intCast k), Int.floor_intCast]
          exact hw
        · -- Right side: k < y < k + δ, so ⌊y⌋ = k and fract y = y - k < δ
          have hfly : ⌊y⌋ = k := by
            rw [Int.floor_eq_iff]; constructor <;> linarith [hy.2]
          have hfry : Int.fract y = y - (k : ℝ) := by
            rw [Int.fract, hfly]
          have hfry_pos : 0 < Int.fract y := by linarith
          have hfry_ne : Int.fract y ≠ 0 := ne_of_gt hfry_pos
          have hδR : δ ≤ (ε eR).1 := min_le_left _ _
          change phi e hadj y ∈ vertexNeighborhood w ε
          unfold phi
          rw [dif_neg hfry_ne, hfly]
          show ((eR.1.1 = w ∧ (cycleParam e (k : ZMod n) ⟨Int.fract y, lt_of_le_of_ne (Int.fract_nonneg y) (Ne.symm hfry_ne), Int.fract_lt_one y⟩).1 < (ε eR).1) ∨
                (eR.1.2 = w ∧ 1 - (ε eR).1 < (cycleParam e (k : ZMod n) ⟨Int.fract y, lt_of_le_of_ne (Int.fract_nonneg y) (Ne.symm hfry_ne), Int.fract_lt_one y⟩).1))
          dsimp only [eR, cycleEdge, cycleParam] at hδR ⊢
          split_ifs at hδR ⊢ with hord
          · left
            refine ⟨hw, ?_⟩
            dsimp; linarith [hy.2]
          · right
            refine ⟨hw, ?_⟩
            dsimp; linarith [hy.2]
      · exact ⟨by linarith, by linarith⟩
    · -- x is in the interior of an edge: reuse openEdgeInterval!
      change phi e hadj x ∈ vertexNeighborhood w ε at hx
      unfold phi at hx
      rw [dif_neg hfr] at hx
      set e₀ := cycleEdge e hadj (⌊x⌋ : ZMod n)
      set t₀ := cycleParam e (⌊x⌋ : ZMod n)
        ⟨Int.fract x, lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hfr), Int.fract_lt_one x⟩
      rcases hx with ⟨he1, ht1⟩ | ⟨he2, ht2⟩
      · refine ⟨phi e hadj ⁻¹' openEdgeInterval e₀ 0 (ε e₀).1, fun y hy => ?_,
          phi_preimage_openEdgeInterval_isOpen e hadj e₀ 0 (ε e₀).1, ?_⟩
        · rcases hy with ⟨t, hpy, _, htb⟩
          change phi e hadj y ∈ vertexNeighborhood w ε
          rw [hpy]
          exact Or.inl ⟨he1, htb⟩
        · refine ⟨t₀, ?_, t₀.2.1, ht1⟩
          unfold phi; rw [dif_neg hfr]
      · refine ⟨phi e hadj ⁻¹' openEdgeInterval e₀ (1 - (ε e₀).1) 1, fun y hy => ?_,
          phi_preimage_openEdgeInterval_isOpen e hadj e₀ (1 - (ε e₀).1) 1, ?_⟩
        · rcases hy with ⟨t, hpy, hta, _⟩
          change phi e hadj y ∈ vertexNeighborhood w ε
          rw [hpy]
          exact Or.inr ⟨he2, hta⟩
        · refine ⟨t₀, ?_, ht2, t₀.2.2⟩
          unfold phi; rw [dif_neg hfr]
  · exact (no_ray_of_fintype r).elim

private noncomputable def circleHomeoSphere :
    Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hnorm : ∀ z : ℂ, ‖(WithLp.toLp 2 ![z.re, z.im] : EuclideanSpace ℝ (Fin 2))‖ = ‖z‖ := by
    intro z
    have h1 : ‖(WithLp.toLp 2 ![z.re, z.im] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![z.re, z.im] : EuclideanSpace ℝ (Fin 2)), norm_nonneg z]
  let equiv : Circle ≃ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    { toFun := fun z => ⟨WithLp.toLp 2 ![z.1.re, z.1.im], by
        rw [Metric.mem_sphere, dist_zero_right, hnorm]
        exact Circle.norm_coe z⟩
      invFun := fun v => ⟨⟨v.1 0, v.1 1⟩, by
        change (⟨v.1 0, v.1 1⟩ : ℂ) ∈ Metric.sphere 0 1
        rw [mem_sphere_zero_iff_norm]
        have hv : ‖v.1‖ = 1 := by have h := v.2; rw [Metric.mem_sphere, dist_zero_right] at h; exact h
        have hEq : WithLp.toLp 2 ![v.1 0, v.1 1] = v.1 := by
          ext i; fin_cases i <;> rfl
        have h := hnorm ⟨v.1 0, v.1 1⟩
        dsimp at h
        rw [hEq, hv] at h
        exact h.symm⟩
      left_inv := fun z => Subtype.ext (Complex.ext rfl rfl)
      right_inv := fun v => Subtype.ext (by ext i; fin_cases i <;> rfl) }
  have hcont : Continuous equiv := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
  exact hcont.homeoOfEquivCompactToT2

end HamiltonCircleFinite

theorem OMA.solution : OMA.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1.H1 := by
  open OMA.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs in
  intro V _ _ G ⟨n, hn, e, hadj⟩
  let : TopologicalSpace (Point G) := graphEndTopology G
  have : T2Space (Point G) := t2Space_point_of_fintype G
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have : Fact ((0 : ℝ) < (n : ℝ)) := ⟨hn_pos⟩
  let ψ : AddCircle (n : ℝ) → Point G :=
    Quotient.lift (phi e hadj) (fun a b hab => by
      have hmem : -a + b ∈ AddSubgroup.zmultiples (n : ℝ) :=
        QuotientAddGroup.leftRel_apply.mp hab
      rcases hmem with ⟨m, hm⟩
      have hb : b = a + m • (n : ℝ) := by linarith
      rw [hb, phi_periodic])
  have hψ_cont : Continuous ψ :=
    continuous_quot_lift _ (phi_continuous e hadj)
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun a b h => ?_) hxy
    exact Quotient.sound (QuotientAddGroup.leftRel_apply.mpr (phi_eq_imp_rel hn e hadj h))
  let C : Set (Point G) := Set.range ψ
  refine ⟨C, fun v => ?_, ?_⟩
  · refine ⟨((e.symm v).val : ℝ), ?_⟩
    change phi e hadj ((e.symm v).val : ℝ) = Point.vertex v
    have hcast : ((e.symm v).val : ℝ) = ((((e.symm v).val : ℕ) : ℤ) : ℝ) := by push_cast; rfl
    unfold phi
    rw [hcast, dif_pos (Int.fract_intCast _), Int.floor_intCast]
    have : NeZero n := ⟨by omega⟩
    simp
  · let ψ_cod : AddCircle (n : ℝ) → C := fun x => ⟨ψ x, ⟨x, rfl⟩⟩
    have hbij : Function.Bijective ψ_cod :=
      ⟨fun x y h => hψ_inj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩
    let e_cod : AddCircle (n : ℝ) ≃ C := Equiv.ofBijective ψ_cod hbij
    have he_cont : Continuous e_cod := hψ_cont.subtype_mk _
    have hhomeo : AddCircle (n : ℝ) ≃ₜ C := he_cont.homeoOfEquivCompactToT2
    exact ⟨circleHomeoSphere.symm.trans ((AddCircle.homeomorphCircle hn_ne).symm.trans hhomeo)⟩
