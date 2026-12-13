import OMAReductions.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1

-- Step opg-hamiltonian-cycles-in-powers-of-infinite-graphs.R1.H1:
-- hypothesis H1 of reduction opg-hamiltonian-cycles-in-powers-of-infinite-graphs.R1
-- Credit: @JosephCarmichael

open OMA.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs

private noncomputable def sphere2ToCircle :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Circle := fun x =>
  ⟨⟨x.1 0, x.1 1⟩, by
    change ({ re := x.1 0, im := x.1 1 } : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    have hx : ‖x.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using x.2
    have hsq : (x.1 0) ^ 2 + (x.1 1) ^ 2 = 1 := by
      have h1 : ‖x.1‖ ^ 2 = ∑ i : Fin 2, ‖x.1 i‖ ^ 2 := EuclideanSpace.norm_sq_eq x.1
      rw [hx, one_pow, Fin.sum_univ_two] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1.symm
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [hsq]⟩

private noncomputable def circleToSphere2 :
    Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z =>
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.1.re, z.1.im], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hz : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hsq : z.1.re ^ 2 + z.1.im ^ 2 = 1 := by
      have h1 : Real.sqrt (z.1.re ^ 2 + z.1.im ^ 2) = 1 := by
        simpa [Complex.norm_eq_sqrt_sq_add_sq] using hz
      have h2 := congrArg (fun t => t ^ 2) h1
      rw [Real.sq_sqrt (by positivity), one_pow] at h2
      exact h2
    have hnsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.1.re, z.1.im]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hnn : 0 ≤ ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.1.re, z.1.im]‖ := norm_nonneg _
    nlinarith⟩

private noncomputable def sphere2HomeomorphCircle :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Circle where
  toFun := sphere2ToCircle
  invFun := circleToSphere2
  left_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv z := by
    apply Subtype.ext
    apply Complex.ext <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        ((x.1 0 : ℝ) : ℂ) + ((x.1 1 : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)).add
        ((Complex.continuous_ofReal.comp
          ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val)).mul
          continuous_const)
    refine hc.congr fun x => ?_
    apply Complex.ext <;> simp
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val

private lemma no_ray_of_fintype {V : Type} [Fintype V] (G : SimpleGraph V) (r : Ray G) : False :=
  not_injective_infinite_finite r.vertex r.vertex.injective

private lemma no_endPoint_of_fintype {V : Type} [Fintype V] (G : SimpleGraph V) (ω : End G) :
    False :=
  Quot.ind (β := fun _ => False) (no_ray_of_fintype G) ω

private lemma isOpen_openEdgeInterval {V : Type} [LinearOrder V] {G : SimpleGraph V}
    (e : Edge G) (a b : ℝ) :
    @IsOpen (Point G) (graphEndTopology G) (openEdgeInterval e a b) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨e, a, b, rfl⟩)

private lemma isOpen_vertexNeighborhood {V : Type} [LinearOrder V] {G : SimpleGraph V}
    (v : V) (ε : Edge G → OpenUnitInterval) :
    @IsOpen (Point G) (graphEndTopology G) (vertexNeighborhood v ε) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr (Or.inl ⟨v, ε, rfl⟩))

private lemma t2Space_point_of_fintype {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) :
    @T2Space (Point G) (graphEndTopology G) := by
  let : TopologicalSpace (Point G) := graphEndTopology G
  refine ⟨fun p q hpq => ?_⟩
  cases p with
  | endPoint ω => exact (no_endPoint_of_fintype G ω).elim
  | vertex v =>
    cases q with
    | endPoint ω => exact (no_endPoint_of_fintype G ω).elim
    | vertex w =>
      have hvw : v ≠ w := fun h => hpq (congrArg Point.vertex h)
      let c : OpenUnitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
      refine ⟨vertexNeighborhood v (fun _ => c), vertexNeighborhood w (fun _ => c),
        isOpen_vertexNeighborhood v _, isOpen_vertexNeighborhood w _, rfl, rfl, ?_⟩
      rw [Set.disjoint_left]
      intro x hx1 hx2
      cases x with
      | endPoint ω => exact no_endPoint_of_fintype G ω
      | vertex u => exact hvw (hx1.symm.trans hx2)
      | interior e t =>
        have hlt : e.1.1 < e.1.2 := e.2.1
        rcases hx1 with ⟨h1, ht1⟩ | ⟨h1, ht1⟩ <;> rcases hx2 with ⟨h2, ht2⟩ | ⟨h2, ht2⟩
        · exact hvw (h1.symm.trans h2)
        · change t.1 < 1 / 3 at ht1
          change 1 - 1 / 3 < t.1 at ht2
          linarith
        · change 1 - 1 / 3 < t.1 at ht1
          change t.1 < 1 / 3 at ht2
          linarith
        · exact hvw (h1.symm.trans h2)
    | interior e t =>
      let δ : ℝ := min (t.1 / 2) ((1 - t.1) / 2)
      have hδ0 : 0 < δ := lt_min (by linarith [t.2.1]) (by linarith [t.2.2])
      have hδt : δ < t.1 := (min_le_left _ _).trans_lt (by linarith [t.2.1])
      have hδ1t : δ < 1 - t.1 := (min_le_right _ _).trans_lt (by linarith [t.2.2])
      have hδ1 : δ < 1 := hδt.trans t.2.2
      let c : OpenUnitInterval := ⟨δ, hδ0, hδ1⟩
      refine ⟨vertexNeighborhood v (fun _ => c), openEdgeInterval e δ (1 - δ),
        isOpen_vertexNeighborhood v _, isOpen_openEdgeInterval e δ (1 - δ),
        rfl, ⟨t, rfl, hδt, by linarith⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro x hx1 ⟨s, rfl, hs1, hs2⟩
      rcases hx1 with ⟨_, hlt⟩ | ⟨_, hgt⟩
      · exact not_lt_of_ge hs1.le hlt
      · exact not_lt_of_ge hs2.le hgt
  | interior e t =>
    cases q with
    | endPoint ω => exact (no_endPoint_of_fintype G ω).elim
    | vertex v =>
      let δ : ℝ := min (t.1 / 2) ((1 - t.1) / 2)
      have hδ0 : 0 < δ := lt_min (by linarith [t.2.1]) (by linarith [t.2.2])
      have hδt : δ < t.1 := (min_le_left _ _).trans_lt (by linarith [t.2.1])
      have hδ1t : δ < 1 - t.1 := (min_le_right _ _).trans_lt (by linarith [t.2.2])
      have hδ1 : δ < 1 := hδt.trans t.2.2
      let c : OpenUnitInterval := ⟨δ, hδ0, hδ1⟩
      refine ⟨openEdgeInterval e δ (1 - δ), vertexNeighborhood v (fun _ => c),
        isOpen_openEdgeInterval e δ (1 - δ), isOpen_vertexNeighborhood v _,
        ⟨t, rfl, hδt, by linarith⟩, rfl, ?_⟩
      rw [Set.disjoint_left]
      rintro x ⟨s, rfl, hs1, hs2⟩ hx2
      rcases hx2 with ⟨_, hlt⟩ | ⟨_, hgt⟩
      · exact not_lt_of_ge hs1.le hlt
      · exact not_lt_of_ge hs2.le hgt
    | interior e' t' =>
      by_cases hee : e = e'
      · subst hee
        have htt : t.1 ≠ t'.1 := fun h => hpq (congrArg (Point.interior e) (Subtype.ext h))
        let m : ℝ := (t.1 + t'.1) / 2
        rcases lt_or_gt_of_ne htt with hlt | hgt
        · refine ⟨openEdgeInterval e 0 m, openEdgeInterval e m 1,
            isOpen_openEdgeInterval e 0 m, isOpen_openEdgeInterval e m 1,
            ⟨t, rfl, t.2.1, by dsimp [m]; linarith⟩, ⟨t', rfl, by dsimp [m]; linarith, t'.2.2⟩, ?_⟩
          rw [Set.disjoint_left]
          rintro x ⟨s₁, rfl, _, hs₁⟩ ⟨s₂, heq, hs₂, _⟩
          have hs : s₁ = s₂ := by injection heq
          subst hs
          linarith
        · refine ⟨openEdgeInterval e m 1, openEdgeInterval e 0 m,
            isOpen_openEdgeInterval e m 1, isOpen_openEdgeInterval e 0 m,
            ⟨t, rfl, by dsimp [m]; linarith, t.2.2⟩, ⟨t', rfl, t'.2.1, by dsimp [m]; linarith⟩, ?_⟩
          rw [Set.disjoint_left]
          rintro x ⟨s₁, rfl, hs₁, _⟩ ⟨s₂, heq, _, hs₂⟩
          have hs : s₁ = s₂ := by injection heq
          subst hs
          linarith
      · refine ⟨openEdgeInterval e 0 1, openEdgeInterval e' 0 1,
          isOpen_openEdgeInterval e 0 1, isOpen_openEdgeInterval e' 0 1,
          ⟨t, rfl, t.2.1, t.2.2⟩, ⟨t', rfl, t'.2.1, t'.2.2⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro x ⟨s₁, rfl, _, _⟩ ⟨s₂, heq, _, _⟩
        have : e = e' := by injection heq
        exact hee this

section CycleMap

variable {V : Type} [LinearOrder V] {G : SimpleGraph V}
variable {n : ℕ} (e : ZMod n ≃ V) (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1)))

private def cycleEdge (i : ZMod n) : Edge G :=
  if h : e i < e (i + 1) then
    ⟨(e i, e (i + 1)), h, hadj i⟩
  else
    ⟨(e (i + 1), e i), lt_of_le_of_ne (le_of_not_gt h) (G.ne_of_adj (hadj i)).symm, (hadj i).symm⟩

private lemma cycleEdge_injective (hn : 3 ≤ n) : Function.Injective (cycleEdge e hadj) := by
  intro i j hij
  have hval : (cycleEdge e hadj i).1 = (cycleEdge e hadj j).1 := congrArg Subtype.val hij
  unfold cycleEdge at hval
  split_ifs at hval with hi hj hj
  · have h1 : e i = e j := congrArg Prod.fst hval
    exact e.injective h1
  · have h1 : e i = e (j + 1) := congrArg Prod.fst hval
    have h2 : e (i + 1) = e j := congrArg Prod.snd hval
    have hi1 : i = j + 1 := e.injective h1
    have hj1 : i + 1 = j := e.injective h2
    have htwo : (2 : ZMod n) = 0 := by
      have : j + 2 = j := by linear_combination -hi1 + hj1
      linear_combination this
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using htwo)
    have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  · have h1 : e (i + 1) = e j := congrArg Prod.fst hval
    have h2 : e i = e (j + 1) := congrArg Prod.snd hval
    have hi1 : i = j + 1 := e.injective h2
    have hj1 : i + 1 = j := e.injective h1
    have htwo : (2 : ZMod n) = 0 := by
      have : j + 2 = j := by linear_combination -hi1 + hj1
      linear_combination this
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using htwo)
    have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  · have h2 : e i = e j := congrArg Prod.snd hval
    exact e.injective h2

private noncomputable def cycleParam (x : ℝ) : Point G :=
  let k : ℤ := ⌊x⌋
  let s : ℝ := x - (k : ℝ)
  let i : ZMod n := (k : ZMod n)
  if hs : s = 0 then
    Point.vertex (e i)
  else
    have hs0 : 0 < s := lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le x)) (Ne.symm hs)
    have hs1 : s < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
    if hlt : e i < e (i + 1) then
      Point.interior (cycleEdge e hadj i) ⟨s, hs0, hs1⟩
    else
      Point.interior (cycleEdge e hadj i) ⟨1 - s, by linarith, by linarith⟩

private lemma cycleParam_of_floor (x : ℝ) (k : ℤ) (hfl : ⌊x⌋ = k)
    (hs0 : 0 < x - (k : ℝ)) (hs1 : x - (k : ℝ) < 1) :
    cycleParam e hadj x =
      if e (k : ZMod n) < e ((k : ZMod n) + 1) then
        Point.interior (cycleEdge e hadj (k : ZMod n)) ⟨x - (k : ℝ), hs0, hs1⟩
      else
        Point.interior (cycleEdge e hadj (k : ZMod n))
          ⟨1 - (x - (k : ℝ)), by linarith, by linarith⟩ := by
  have hne : x - (⌊x⌋ : ℝ) ≠ 0 := by rw [hfl]; exact hs0.ne'
  unfold cycleParam
  dsimp only
  rw [dif_neg hne]
  split_ifs with h1 h2 h2
  · congr 1
    · rw [hfl]
    · apply Subtype.ext; simp [hfl]
  · rw [hfl] at h1; exact (h2 h1).elim
  · rw [hfl] at h1; exact (h1 h2).elim
  · congr 1
    · rw [hfl]
    · apply Subtype.ext; simp [hfl]

private lemma cycleParam_add_zsmul (x : ℝ) (m : ℤ) :
    cycleParam e hadj (x + m • (n : ℝ)) = cycleParam e hadj x := by
  have hshift : x + m • (n : ℝ) = x + ((m * (n : ℤ) : ℤ) : ℝ) := by
    simp [zsmul_eq_mul]
  have hfl : ⌊x + m • (n : ℝ)⌋ = ⌊x⌋ + m * (n : ℤ) := by
    rw [hshift, Int.floor_add_intCast]
  have hsub : (x + m • (n : ℝ)) - (⌊x + m • (n : ℝ)⌋ : ℝ) = x - (⌊x⌋ : ℝ) := by
    rw [hfl, hshift]
    push_cast
    ring
  have hmod : ((⌊x + m • (n : ℝ)⌋ : ℤ) : ZMod n) = ((⌊x⌋ : ℤ) : ZMod n) := by
    rw [hfl]
    simp
  by_cases hs : x - (⌊x⌋ : ℝ) = 0
  · have hs' : (x + m • (n : ℝ)) - (⌊x + m • (n : ℝ)⌋ : ℝ) = 0 := hsub.trans hs
    unfold cycleParam
    dsimp only
    rw [dif_pos hs', dif_pos hs, hmod]
  · have hs0 : 0 < x - (⌊x⌋ : ℝ) := lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le x)) (Ne.symm hs)
    have hs1 : x - (⌊x⌋ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
    have hs0' : 0 < (x + m • (n : ℝ)) - ((⌊x⌋ + m * (n : ℤ) : ℤ) : ℝ) := by
      rw [← hfl, hsub]; exact hs0
    have hs1' : (x + m • (n : ℝ)) - ((⌊x⌋ + m * (n : ℤ) : ℤ) : ℝ) < 1 := by
      rw [← hfl, hsub]; exact hs1
    rw [cycleParam_of_floor e hadj _ _ hfl hs0' hs1',
      cycleParam_of_floor e hadj x ⌊x⌋ rfl hs0 hs1]
    have hmod' : ((⌊x⌋ + m * (n : ℤ) : ℤ) : ZMod n) = ((⌊x⌋ : ℤ) : ZMod n) := by simp
    have hsub' : (x + m • (n : ℝ)) - ((⌊x⌋ + m * (n : ℤ) : ℤ) : ℝ) = x - (⌊x⌋ : ℝ) := by
      rw [← hfl, hsub]
    split_ifs with h1 h2 h2
    · congr 1
      · rw [hmod']
      · apply Subtype.ext; exact hsub'
    · rw [hmod'] at h1; exact (h2 h1).elim
    · rw [hmod'] at h1; exact (h1 h2).elim
    · congr 1
      · rw [hmod']
      · apply Subtype.ext; change 1 - _ = 1 - _; rw [hsub']

private lemma cycleParam_eq_iff (hn : 3 ≤ n) (x y : ℝ) :
    cycleParam e hadj x = cycleParam e hadj y ↔
      ∃ m : ℤ, y - x = m • (n : ℝ) := by
  constructor
  · intro hxy
    by_cases hsx : x - (⌊x⌋ : ℝ) = 0 <;> by_cases hsy : y - (⌊y⌋ : ℝ) = 0
    · unfold cycleParam at hxy
      dsimp only at hxy
      rw [dif_pos hsx, dif_pos hsy] at hxy
      have hi : ((⌊x⌋ : ℤ) : ZMod n) = ((⌊y⌋ : ℤ) : ZMod n) :=
        e.injective (by injection hxy)
      have hdvd : (n : ℤ) ∣ ⌊y⌋ - ⌊x⌋ :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub ⌊x⌋ ⌊y⌋ n).mp hi
      rcases hdvd with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h1 : (⌊y⌋ : ℝ) - (⌊x⌋ : ℝ) = m • (n : ℝ) := by
        rw [zsmul_eq_mul]
        have : ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) = ((n * m : ℤ) : ℝ) := by exact_mod_cast hm
        push_cast at this
        linarith
      linarith
    · unfold cycleParam at hxy
      dsimp only at hxy
      rw [dif_pos hsx, dif_neg hsy] at hxy
      split_ifs at hxy
    · unfold cycleParam at hxy
      dsimp only at hxy
      rw [dif_neg hsx, dif_pos hsy] at hxy
      split_ifs at hxy
    · have hsx0 : 0 < x - (⌊x⌋ : ℝ) := lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le x)) (Ne.symm hsx)
      have hsx1 : x - (⌊x⌋ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
      have hsy0 : 0 < y - (⌊y⌋ : ℝ) := lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le y)) (Ne.symm hsy)
      have hsy1 : y - (⌊y⌋ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)
      rw [cycleParam_of_floor e hadj x ⌊x⌋ rfl hsx0 hsx1,
        cycleParam_of_floor e hadj y ⌊y⌋ rfl hsy0 hsy1] at hxy
      split_ifs at hxy with hltx hlty hlty
      · have hpair : cycleEdge e hadj (⌊x⌋ : ZMod n) = cycleEdge e hadj (⌊y⌋ : ZMod n) := by
          injection hxy
        have hi : ((⌊x⌋ : ℤ) : ZMod n) = ((⌊y⌋ : ℤ) : ZMod n) :=
          cycleEdge_injective e hadj hn hpair
        have ht : x - (⌊x⌋ : ℝ) = y - (⌊y⌋ : ℝ) := by
          have hsub : (⟨x - (⌊x⌋ : ℝ), hsx0, hsx1⟩ : OpenUnitInterval) =
              ⟨y - (⌊y⌋ : ℝ), hsy0, hsy1⟩ := by injection hxy
          exact congrArg Subtype.val hsub
        have hdvd : (n : ℤ) ∣ ⌊y⌋ - ⌊x⌋ :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub ⌊x⌋ ⌊y⌋ n).mp hi
        rcases hdvd with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have h1 : (⌊y⌋ : ℝ) - (⌊x⌋ : ℝ) = m • (n : ℝ) := by
          rw [zsmul_eq_mul]
          have : ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) = ((n * m : ℤ) : ℝ) := by exact_mod_cast hm
          push_cast at this
          linarith
        linarith
      · have hpair : cycleEdge e hadj (⌊x⌋ : ZMod n) = cycleEdge e hadj (⌊y⌋ : ZMod n) := by
          injection hxy
        have hi : ((⌊x⌋ : ℤ) : ZMod n) = ((⌊y⌋ : ℤ) : ZMod n) :=
          cycleEdge_injective e hadj hn hpair
        rw [hi] at hltx
        exact (hlty hltx).elim
      · have hpair : cycleEdge e hadj (⌊x⌋ : ZMod n) = cycleEdge e hadj (⌊y⌋ : ZMod n) := by
          injection hxy
        have hi : ((⌊x⌋ : ℤ) : ZMod n) = ((⌊y⌋ : ℤ) : ZMod n) :=
          cycleEdge_injective e hadj hn hpair
        rw [hi] at hltx
        exact (hltx hlty).elim
      · have hpair : cycleEdge e hadj (⌊x⌋ : ZMod n) = cycleEdge e hadj (⌊y⌋ : ZMod n) := by
          injection hxy
        have hi : ((⌊x⌋ : ℤ) : ZMod n) = ((⌊y⌋ : ℤ) : ZMod n) :=
          cycleEdge_injective e hadj hn hpair
        have ht : 1 - (x - (⌊x⌋ : ℝ)) = 1 - (y - (⌊y⌋ : ℝ)) := by
          have hsub : (⟨1 - (x - (⌊x⌋ : ℝ)), by linarith, by linarith⟩ : OpenUnitInterval) =
              ⟨1 - (y - (⌊y⌋ : ℝ)), by linarith, by linarith⟩ := by injection hxy
          exact congrArg Subtype.val hsub
        have hdvd : (n : ℤ) ∣ ⌊y⌋ - ⌊x⌋ :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub ⌊x⌋ ⌊y⌋ n).mp hi
        rcases hdvd with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have h1 : (⌊y⌋ : ℝ) - (⌊x⌋ : ℝ) = m • (n : ℝ) := by
          rw [zsmul_eq_mul]
          have : ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) = ((n * m : ℤ) : ℝ) := by exact_mod_cast hm
          push_cast at this
          linarith
        linarith
  · rintro ⟨m, hm⟩
    have hy : y = x + m • (n : ℝ) := by linarith
    rw [hy]
    exact (cycleParam_add_zsmul e hadj x m).symm

private lemma cycleParam_continuous [Fintype V] (hn : 3 ≤ n) :
    @Continuous ℝ (Point G) _ (graphEndTopology G) (cycleParam e hadj) := by
  let : TopologicalSpace (Point G) := graphEndTopology G
  rw [continuous_generateFrom_iff]
  rintro U (⟨edge, a, b, rfl⟩ | ⟨v, ε, rfl⟩ | ⟨removed, root, ε, _, ⟨r, _⟩, rfl⟩)
  · by_cases hmem : ∃ i : ZMod n, cycleEdge e hadj i = edge
    · rcases hmem with ⟨i, rfl⟩
      by_cases hlt : e i < e (i + 1)
      · have hpre : cycleParam e hadj ⁻¹' openEdgeInterval (cycleEdge e hadj i) a b =
            ⋃ k ∈ {k : ℤ | (k : ZMod n) = i}, Set.Ioo ((k : ℝ) + max a 0) ((k : ℝ) + min b 1) := by
          ext x
          simp only [Set.mem_preimage, openEdgeInterval, Set.mem_ofPred_eq, Set.mem_iUnion,
            Set.mem_Ioo, exists_prop]
          constructor
          · rintro ⟨t, ht, ha, hb⟩
            unfold cycleParam at ht
            dsimp only at ht
            split_ifs at ht with hs hlt'
            · have heq : cycleEdge e hadj (⌊x⌋ : ZMod n) = cycleEdge e hadj i := by injection ht
              have hi : (⌊x⌋ : ZMod n) = i := cycleEdge_injective e hadj hn heq
              have hts : x - (⌊x⌋ : ℝ) = t.1 := by
                have : (⟨x - (⌊x⌋ : ℝ), lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le x)) (Ne.symm hs),
                    sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩ : OpenUnitInterval) = t := by injection ht
                exact congrArg Subtype.val this
              refine ⟨⌊x⌋, hi, ?_, ?_⟩
              · have := max_lt ha t.2.1
                linarith
              · have := lt_min hb t.2.2
                linarith
            · have heq : cycleEdge e hadj (⌊x⌋ : ZMod n) = cycleEdge e hadj i := by injection ht
              have hi : (⌊x⌋ : ZMod n) = i := cycleEdge_injective e hadj hn heq
              rw [hi] at hlt'
              exact (hlt' hlt).elim
          · rintro ⟨k, hk, hx1, hx2⟩
            have hkx1 : (k : ℝ) < x := by linarith [le_max_right a 0]
            have hkx2 : x < (k : ℝ) + 1 := by linarith [min_le_right b 1]
            have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hkx1.le, hkx2⟩
            have hs0 : 0 < x - (k : ℝ) := by linarith
            have hs1 : x - (k : ℝ) < 1 := by linarith
            refine ⟨⟨x - (k : ℝ), hs0, hs1⟩, ?_, ?_, ?_⟩
            · rw [cycleParam_of_floor e hadj x k hfl hs0 hs1, hk, if_pos hlt]
            · linarith [le_max_left a 0]
            · linarith [min_le_left b 1]
        rw [hpre]
        exact isOpen_biUnion fun _ _ => isOpen_Ioo
      · have hpre : cycleParam e hadj ⁻¹' openEdgeInterval (cycleEdge e hadj i) a b =
            ⋃ k ∈ {k : ℤ | (k : ZMod n) = i},
              Set.Ioo ((k : ℝ) + max (1 - b) 0) ((k : ℝ) + min (1 - a) 1) := by
          ext x
          simp only [Set.mem_preimage, openEdgeInterval, Set.mem_ofPred_eq, Set.mem_iUnion,
            Set.mem_Ioo, exists_prop]
          constructor
          · rintro ⟨t, ht, ha, hb⟩
            unfold cycleParam at ht
            dsimp only at ht
            split_ifs at ht with hs hlt'
            · have heq : cycleEdge e hadj (⌊x⌋ : ZMod n) = cycleEdge e hadj i := by injection ht
              have hi : (⌊x⌋ : ZMod n) = i := cycleEdge_injective e hadj hn heq
              rw [hi] at hlt'
              exact (hlt hlt').elim
            · have heq : cycleEdge e hadj (⌊x⌋ : ZMod n) = cycleEdge e hadj i := by injection ht
              have hi : (⌊x⌋ : ZMod n) = i := cycleEdge_injective e hadj hn heq
              have hts : 1 - (x - (⌊x⌋ : ℝ)) = t.1 := by
                have : (⟨1 - (x - (⌊x⌋ : ℝ)), by linarith [Int.lt_floor_add_one x],
                    by linarith [lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le x)) (Ne.symm hs)]⟩ : OpenUnitInterval) = t := by
                  injection ht
                exact congrArg Subtype.val this
              refine ⟨⌊x⌋, hi, ?_, ?_⟩
              · have h1 : 1 - b < x - (⌊x⌋ : ℝ) := by linarith
                have h2 : 0 < x - (⌊x⌋ : ℝ) := by linarith [t.2.2]
                have := max_lt h1 h2
                linarith
              · have h1 : x - (⌊x⌋ : ℝ) < 1 - a := by linarith
                have h2 : x - (⌊x⌋ : ℝ) < 1 := by linarith [t.2.1]
                have := lt_min h1 h2
                linarith
          · rintro ⟨k, hk, hx1, hx2⟩
            have hkx1 : (k : ℝ) < x := by linarith [le_max_right (1 - b) 0]
            have hkx2 : x < (k : ℝ) + 1 := by linarith [min_le_right (1 - a) 1]
            have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hkx1.le, hkx2⟩
            have hs0 : 0 < x - (k : ℝ) := by linarith
            have hs1 : x - (k : ℝ) < 1 := by linarith
            refine ⟨⟨1 - (x - (k : ℝ)), by linarith, by linarith⟩, ?_, ?_, ?_⟩
            · rw [cycleParam_of_floor e hadj x k hfl hs0 hs1, hk, if_neg hlt]
            · linarith [min_le_left (1 - a) 1]
            · linarith [le_max_left (1 - b) 0]
        rw [hpre]
        exact isOpen_biUnion fun _ _ => isOpen_Ioo
    · have hempty : cycleParam e hadj ⁻¹' openEdgeInterval edge a b = ∅ := by
        ext x
        simp only [Set.mem_preimage, openEdgeInterval, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_exists]
        intro t ht
        unfold cycleParam at ht
        dsimp only at ht
        split_ifs at ht with hs hlt'
        · exact ht.1
        · exact hmem ⟨(⌊x⌋ : ZMod n), by injection ht.1⟩
        · exact hmem ⟨(⌊x⌋ : ZMod n), by injection ht.1⟩
      rw [hempty]
      exact isOpen_empty
  · let iv : ZMod n := e.symm v
    let δ₁ : ℝ := (ε (cycleEdge e hadj (iv - 1))).1
    let δ₂ : ℝ := (ε (cycleEdge e hadj iv)).1
    have hδ₁0 : 0 < δ₁ := (ε (cycleEdge e hadj (iv - 1))).2.1
    have hδ₁1 : δ₁ < 1 := (ε (cycleEdge e hadj (iv - 1))).2.2
    have hδ₂0 : 0 < δ₂ := (ε (cycleEdge e hadj iv)).2.1
    have hδ₂1 : δ₂ < 1 := (ε (cycleEdge e hadj iv)).2.2
    have hpre : cycleParam e hadj ⁻¹' vertexNeighborhood v ε =
        ⋃ k ∈ {k : ℤ | (k : ZMod n) = iv}, Set.Ioo ((k : ℝ) - δ₁) ((k : ℝ) + δ₂) := by
      ext x
      simp only [Set.mem_preimage, vertexNeighborhood, Set.mem_ofPred_eq, Set.mem_iUnion,
        Set.mem_Ioo, exists_prop]
      constructor
      · intro hx
        unfold cycleParam at hx
        dsimp only at hx
        split_ifs at hx with hs hlt
        · have hi : (⌊x⌋ : ZMod n) = iv := by
            have hv : e (⌊x⌋ : ZMod n) = v := hx
            simpa [iv] using congrArg e.symm hv
          refine ⟨⌊x⌋, hi, ?_, ?_⟩ <;> linarith
        · have hce : (cycleEdge e hadj (⌊x⌋ : ZMod n)).1 =
              (e (⌊x⌋ : ZMod n), e ((⌊x⌋ : ZMod n) + 1)) := by
            simp [cycleEdge, hlt]
          dsimp only at hx
          rw [hce] at hx
          rcases hx with ⟨h1, ht1⟩ | ⟨h2, ht2⟩
          · have hi : (⌊x⌋ : ZMod n) = iv := by simpa [iv] using congrArg e.symm h1
            rw [hi] at ht1
            refine ⟨⌊x⌋, hi, ?_, ?_⟩
            · linarith [Int.floor_le x]
            · change x - (⌊x⌋ : ℝ) < δ₂ at ht1
              linarith
          · have hi1 : (⌊x⌋ : ZMod n) + 1 = iv := by simpa [iv] using congrArg e.symm h2
            have hi : (⌊x⌋ : ZMod n) = iv - 1 := eq_sub_of_add_eq hi1
            rw [hi] at ht2
            refine ⟨⌊x⌋ + 1, by simpa using hi1, ?_, ?_⟩
            · change 1 - δ₁ < x - (⌊x⌋ : ℝ) at ht2
              push_cast
              linarith
            · push_cast
              linarith [Int.lt_floor_add_one x]
        · have hce : (cycleEdge e hadj (⌊x⌋ : ZMod n)).1 =
              (e ((⌊x⌋ : ZMod n) + 1), e (⌊x⌋ : ZMod n)) := by
            simp [cycleEdge, hlt]
          dsimp only at hx
          rw [hce] at hx
          rcases hx with ⟨h1, ht1⟩ | ⟨h2, ht2⟩
          · have hi1 : (⌊x⌋ : ZMod n) + 1 = iv := by simpa [iv] using congrArg e.symm h1
            have hi : (⌊x⌋ : ZMod n) = iv - 1 := eq_sub_of_add_eq hi1
            rw [hi] at ht1
            refine ⟨⌊x⌋ + 1, by simpa using hi1, ?_, ?_⟩
            · change 1 - (x - (⌊x⌋ : ℝ)) < δ₁ at ht1
              push_cast
              linarith
            · push_cast
              linarith [Int.lt_floor_add_one x]
          · have hi : (⌊x⌋ : ZMod n) = iv := by simpa [iv] using congrArg e.symm h2
            rw [hi] at ht2
            refine ⟨⌊x⌋, hi, ?_, ?_⟩
            · linarith [Int.floor_le x]
            · change 1 - δ₂ < 1 - (x - (⌊x⌋ : ℝ)) at ht2
              linarith
      · rintro ⟨k, hk, hx1, hx2⟩
        rcases lt_trichotomy x (k : ℝ) with hlt | rfl | hgt
        · have hfl : ⌊x⌋ = k - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          have hs0 : 0 < x - ((k - 1 : ℤ) : ℝ) := by push_cast; linarith
          have hk1 : ((k - 1 : ℤ) : ZMod n) = iv - 1 := by simp [hk]
          have hk2 : ((k - 1 : ℤ) : ZMod n) + 1 = iv := by simp [hk]
          have hs1 : x - ((k - 1 : ℤ) : ℝ) < 1 := by push_cast; linarith
          rw [cycleParam_of_floor e hadj x (k - 1) hfl hs0 hs1]
          split_ifs with hord
          · dsimp only
            right
            refine ⟨?_, ?_⟩
            · simp only [cycleEdge, dif_pos hord]
              simp [hk, iv]
            · rw [hk1]
              change 1 - δ₁ < x - ((k - 1 : ℤ) : ℝ)
              push_cast
              linarith
          · dsimp only
            left
            refine ⟨?_, ?_⟩
            · simp only [cycleEdge, dif_neg hord]
              simp [hk, iv]
            · rw [hk1]
              change 1 - (x - ((k - 1 : ℤ) : ℝ)) < δ₁
              push_cast
              linarith
        · unfold cycleParam
          dsimp only
          simp [hk, iv]
        · have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hgt.le, by linarith⟩
          have hs0 : 0 < x - (k : ℝ) := by linarith
          have hs1 : x - (k : ℝ) < 1 := by linarith
          rw [cycleParam_of_floor e hadj x k hfl hs0 hs1]
          split_ifs with hord
          · dsimp only
            left
            refine ⟨?_, ?_⟩
            · simp only [cycleEdge, dif_pos hord]
              simp [hk, iv]
            · rw [hk]
              change x - (k : ℝ) < δ₂
              linarith
          · dsimp only
            right
            refine ⟨?_, ?_⟩
            · simp only [cycleEdge, dif_neg hord]
              simp [hk, iv]
            · rw [hk]
              change 1 - δ₂ < 1 - (x - (k : ℝ))
              linarith
    rw [hpre]
    exact isOpen_biUnion fun _ _ => isOpen_Ioo
  · exact (no_ray_of_fintype G r).elim

end CycleMap

theorem OMA.solution : OMA.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1.H1 := by
  intro V _ _ G ⟨n, hn, e, hadj⟩
  let : TopologicalSpace (Point G) := graphEndTopology G
  have : T2Space (Point G) := t2Space_point_of_fintype G
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have : Fact ((0 : ℝ) < (n : ℝ)) := ⟨hn_pos⟩
  let φ : AddCircle (n : ℝ) → Point G :=
    Quotient.lift (cycleParam e hadj) fun x y hxy => by
      have hdiff : -x + y ∈ AddSubgroup.zmultiples (n : ℝ) :=
        (QuotientAddGroup.leftRel_apply).mp hxy
      rcases hdiff with ⟨m, hm⟩
      have heq : y - x = m • (n : ℝ) := by linarith [hm]
      exact (cycleParam_eq_iff e hadj hn x y).mpr ⟨m, heq⟩
  have hφ_cont : Continuous φ := continuous_quot_lift _ (cycleParam_continuous e hadj hn)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    refine Quotient.inductionOn₂' a b (fun x y hxy => ?_) hab
    rcases (cycleParam_eq_iff e hadj hn x y).mp hxy with ⟨m, hm⟩
    apply Quotient.sound'
    rw [QuotientAddGroup.leftRel_apply]
    exact ⟨m, by linarith⟩
  let C : Set (Point G) := Set.range φ
  refine ⟨C, ?_, ?_⟩
  · intro v
    refine ⟨((e.symm v).val : ℝ), ?_⟩
    change cycleParam e hadj ((e.symm v).val : ℝ) = Point.vertex v
    unfold cycleParam
    dsimp only
    have hfl : ⌊((e.symm v).val : ℝ)⌋ = ((e.symm v).val : ℤ) := by
      rw [← Int.cast_natCast, Int.floor_intCast]
    have hsub : ((e.symm v).val : ℝ) - (⌊((e.symm v).val : ℝ)⌋ : ℝ) = 0 := by
      rw [hfl]
      push_cast
      ring
    rw [dif_pos hsub, hfl]
    have hmod : (((e.symm v).val : ℤ) : ZMod n) = e.symm v := by
      have : NeZero n := ⟨by omega⟩
      simp
    rw [hmod, e.apply_symm_apply]
  · let eqv : AddCircle (n : ℝ) ≃ C := Equiv.ofInjective φ hφ_inj
    have heqv_cont : Continuous eqv := hφ_cont.subtype_mk (fun a => ⟨a, rfl⟩)
    let h1 : AddCircle (n : ℝ) ≃ₜ C := heqv_cont.homeoOfEquivCompactToT2
    let h2 : AddCircle (n : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle hn_pos.ne'
    exact ⟨sphere2HomeomorphCircle.trans (h2.symm.trans h1)⟩
