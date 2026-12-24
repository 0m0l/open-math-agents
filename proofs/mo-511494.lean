import OMAStatements.S_mo_511494

open scoped RealInnerProductSpace

namespace OMAX

abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma proj_lip {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {C : Set F}
    {x y z w : F} (hz : ∀ c ∈ C, ⟪x - z, c - z⟫ ≤ 0) (hw : ∀ c ∈ C, ⟪y - w, c - w⟫ ≤ 0)
    (hzC : z ∈ C) (hwC : w ∈ C) : ‖z - w‖ ≤ ‖x - y‖ := by
  have h1 := hz w hwC
  have h2 := hw z hzC
  have key : ‖z - w‖ ^ 2 ≤ ⟪x - y, z - w⟫ := by
    have e1 : w - z = -(z - w) := by abel
    have e3 : y - w = (y - x) + (x - z) + (z - w) := by abel
    rw [e1, inner_neg_right] at h1
    rw [e3, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq] at h2
    have e4 : ⟪y - x, z - w⟫ = - ⟪x - y, z - w⟫ := by
      rw [← inner_neg_left, neg_sub]
    linarith
  have := real_inner_le_norm (x - y) (z - w)
  have hn := norm_nonneg (z - w)
  have hn2 := norm_nonneg (x - y)
  nlinarith

lemma exists_proj {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {C : Set F} (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C) :
    ∃ P : F → F, ∀ x, P x ∈ C ∧ ∀ c ∈ C, ⟪x - P x, c - P x⟫ ≤ 0 := by
  choose v hv using exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv
  exact ⟨v, fun x => ⟨(hv x).1, (norm_eq_iInf_iff_real_inner_le_zero hconv (hv x).1).1 (hv x).2⟩⟩

lemma proj_frontier {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {C : Set F} {x z : F} (hzC : z ∈ C) (hz : ∀ c ∈ C, ⟪x - z, c - z⟫ ≤ 0) (hx : x ∉ C) :
    z ∈ frontier C := by
  refine ⟨subset_closure hzC, fun hint => ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨ε, εpos, hball⟩ := hint
  have hne : x - z ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; exact hx (h ▸ hzC)
  have hnpos : 0 < ‖x - z‖ := norm_pos_iff.mpr hne
  set s := ε / (2 * ‖x - z‖) with hs
  have spos : 0 < s := by positivity
  have hmem : z + s • (x - z) ∈ C := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos spos, hs]
    field_simp
    linarith
  have := hz _ hmem
  rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq] at this
  have : 0 < s * ‖x - z‖ ^ 2 := by positivity
  linarith

lemma vi_unique {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {C : Set F}
    {x z w : F} (hz : ∀ c ∈ C, ⟪x - z, c - z⟫ ≤ 0) (hw : ∀ c ∈ C, ⟪x - w, c - w⟫ ≤ 0)
    (hzC : z ∈ C) (hwC : w ∈ C) : z = w := by
  have := proj_lip hz hw hzC hwC
  rw [sub_self, norm_zero] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)


lemma vari_le {C : Set E3} (P : E3 → E3) (hP : LipschitzWith 1 P) (p q : frontier C) (x y : E3)
    (hPx : P x = p) (hPy : P y = q)
    (hfr : ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → P (x + t • (y - x)) ∈ frontier C) :
    OMA.S_mo_511494.surfaceEDist p q ≤ ENNReal.ofReal ‖x - y‖ := by
  let G : ℝ → E3 := fun t => P (x + t • (y - x))
  have hG : LipschitzWith ‖y - x‖₊ G := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    calc dist (G s) (G t) ≤ dist (x + s • (y - x)) (x + t • (y - x)) := by
          simpa using hP.dist_le_mul (x + s • (y - x)) (x + t • (y - x))
      _ = ‖y - x‖ * dist s t := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
            Real.norm_eq_abs, mul_comm]
  let γ : Path p q :=
    { toFun := fun t => ⟨G t, hfr t t.2⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact hG.continuous.comp continuous_subtype_val
      source' := by
        apply Subtype.ext
        simp [G, hPx]
      target' := by
        apply Subtype.ext
        simp [G, hPy] }
  unfold OMA.S_mo_511494.surfaceEDist
  refine (sInf_le (Set.mem_range_self (f := fun γ : Path p q =>
    eVariationOn (fun t : unitInterval => γ t) Set.univ) γ)).trans ?_
  have e1 : eVariationOn (fun t : unitInterval => γ t) Set.univ
      = eVariationOn (G ∘ (Subtype.val : unitInterval → ℝ)) Set.univ := rfl
  rw [e1]
  calc eVariationOn (G ∘ (Subtype.val : unitInterval → ℝ)) Set.univ
        ≤ eVariationOn G (Set.Icc 0 1) := by
          apply eVariationOn.comp_le_of_monotoneOn
          · intro a _ b _ hab; exact hab
          · intro a _; exact a.2
    _ = eVariationOn (G ∘ id) (Set.Icc 0 1) := rfl
    _ ≤ ‖y - x‖₊ * eVariationOn (id : ℝ → ℝ) (Set.Icc 0 1) := by
          apply (hG.lipschitzOnWith (s := Set.univ)).comp_eVariationOn_le
          intro a _; trivial
    _ ≤ ‖y - x‖₊ * ENNReal.ofReal (1 - 0) := by
          gcongr
          have := ((monotoneOn_id (s := Set.Icc (0:ℝ) 1)).eVariationOn_eq
            (a := 0) (b := 1) (by simp) (by simp)).le
          simpa using this
    _ = ENNReal.ofReal ‖x - y‖ := by
          rw [sub_zero, ENNReal.ofReal_one, mul_one, norm_sub_rev]
          rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
          rfl

lemma edist_le_surf {C : Set E3} (p r : frontier C) :
    ENNReal.ofReal ‖(p : E3) - r‖ ≤ OMA.S_mo_511494.surfaceEDist p r := by
  apply le_sInf
  rintro _ ⟨γ, rfl⟩
  have := eVariationOn.edist_le (fun t : unitInterval => γ t) (Set.mem_univ 0) (Set.mem_univ 1)
  simp only [Path.source, Path.target] at this
  rw [← dist_eq_norm, ← edist_dist]
  exact this

lemma exists_normal {C : Set E3} (hconv : Convex ℝ C) (hint : (interior C).Nonempty)
    {p : E3} (hp : p ∈ frontier C) : ∃ n : E3, ‖n‖ = 1 ∧ ∀ c ∈ C, ⟪n, c - p⟫ ≤ 0 := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hp.2
  set m : E3 := (InnerProductSpace.toDual ℝ E3).symm f with hm
  have hmf : ∀ a, ⟪m, a⟫ = f a := fun a => InnerProductSpace.toDual_symm_apply
  have hC : ∀ c ∈ C, f c ≤ f p := by
    intro c hc
    have h1 : c ∈ closure (interior C) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure hc
    have h2 : closure (interior C) ⊆ {a | f a ≤ f p} :=
      closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const)
    exact h2 h1
  have hm0 : m ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := hint
    have := hf a ha
    rw [← hmf, ← hmf, h0, inner_zero_left, inner_zero_left] at this
    exact lt_irrefl _ this
  have hpos : 0 < ‖m‖ := norm_pos_iff.mpr hm0
  refine ⟨‖m‖⁻¹ • m, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  · intro c hc
    rw [inner_smul_left, inner_sub_right, hmf, hmf]
    have := hC c hc
    have : 0 ≤ ‖m‖⁻¹ := by positivity
    simp only [conj_trivial]
    nlinarith

lemma far_of_inner {u v : E3} (h : ⟪u, v⟫ ≤ 0) : ‖u‖ ≤ ‖u - v‖ := by
  have h1 := norm_sub_sq_real u v
  have : ‖u‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

lemma pair_bound {C : Set E3} (P : E3 → E3) (hPC : ∀ x, P x ∈ C ∧ ∀ c ∈ C, ⟪x - P x, c - P x⟫ ≤ 0)
    (hP : LipschitzWith 1 P) (p q : frontier C) (np nq : E3)
    (hnp : ∀ c ∈ C, ⟪np, c - p⟫ ≤ 0) (hnq : ∀ c ∈ C, ⟪nq, c - q⟫ ≤ 0)
    (hnp1 : ‖np‖ = 1) (hnq1 : ‖nq‖ = 1) (hpC : (p : E3) ∈ C) (hqC : (q : E3) ∈ C)
    (D : ℝ) (hD : 0 < D)
    (h : ‖((p : E3) + D • np) - ((q : E3) + D • nq)‖ < 2 * D) :
    OMA.S_mo_511494.surfaceEDist p q ≤ ENNReal.ofReal ‖((p : E3) + D • np) - ((q : E3) + D • nq)‖ := by
  set x := (p : E3) + D • np with hx
  set y := (q : E3) + D • nq with hy
  have vip : ∀ c ∈ C, ⟪x - p, c - p⟫ ≤ 0 := by
    intro c hc
    rw [hx, add_sub_cancel_left, inner_smul_left]
    simp only [conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos hD.le (hnp c hc)
  have viq : ∀ c ∈ C, ⟪y - q, c - q⟫ ≤ 0 := by
    intro c hc
    rw [hy, add_sub_cancel_left, inner_smul_left]
    simp only [conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos hD.le (hnq c hc)
  have hxp : ‖x - p‖ = D := by
    rw [hx, add_sub_cancel_left, norm_smul, hnp1, mul_one, Real.norm_eq_abs, abs_of_pos hD]
  have hyq : ‖y - q‖ = D := by
    rw [hy, add_sub_cancel_left, norm_smul, hnq1, mul_one, Real.norm_eq_abs, abs_of_pos hD]
  have farx : ∀ c ∈ C, D ≤ ‖x - c‖ := by
    intro c hc
    have := far_of_inner (vip c hc)
    rwa [hxp, sub_sub_sub_cancel_right] at this
  have fary : ∀ c ∈ C, D ≤ ‖y - c‖ := by
    intro c hc
    have := far_of_inner (viq c hc)
    rwa [hyq, sub_sub_sub_cancel_right] at this
  apply vari_le P hP p q x y
  · exact vi_unique (hPC x).2 vip (hPC x).1 hpC
  · exact vi_unique (hPC y).2 viq (hPC y).1 hqC
  · intro t ht
    apply proj_frontier (hPC _).1 (hPC _).2
    intro hc
    have h1 := farx _ hc
    have h2 := fary _ hc
    have e1 : x - (x + t • (y - x)) = -(t • (y - x)) := by abel
    have e2 : y - (x + t • (y - x)) = (1 - t) • (y - x) := by
      rw [sub_smul, one_smul]; abel
    rw [e1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
    rw [e2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])] at h2
    rw [norm_sub_rev] at h
    nlinarith

lemma coord_le (x : E3) (j : Fin 3) : |x j| ≤ ‖x‖ := by
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_three] at h
  have : (x j) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [h]; fin_cases j <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  exact abs_le_of_sq_le_sq' this (norm_nonneg _) |> fun h => abs_le.mpr h

lemma packing {α : Type*} (S : Finset α) (v : α → E3) (o : E3) (D : ℝ) (hD : 0 < D)
    (hcard : 15625 < S.card) (hb : ∀ i ∈ S, ‖v i - o‖ ≤ 3 * D)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D / 2 ≤ ‖v i - v j‖) : False := by
  let f : α → (Fin 3 → ℤ) := fun i j => ⌊(v i j - o j + 3 * D) / (D / 4)⌋
  let t : Finset (Fin 3 → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (0:ℤ) 24)
  have ht : t.card = 15625 := by
    simp [t]
  have hmaps : Set.MapsTo f S t := by
    intro i hi
    simp only [Finset.mem_coe, t, Fintype.mem_piFinset, Finset.mem_Icc, f]
    intro j
    have hc := coord_le (v i - o) j
    have hc' : |v i j - o j| ≤ 3 * D := by
      have := hb i hi
      simp only [PiLp.sub_apply] at hc
      linarith
    rw [abs_le] at hc'
    have hD4 : 0 < D / 4 := by positivity
    constructor
    · apply Int.floor_nonneg.mpr
      apply div_nonneg _ hD4.le
      linarith
    · have : (v i j - o j + 3 * D) / (D / 4) ≤ 24 := by
        rw [div_le_iff₀ hD4]; linarith
      have h2 := Int.floor_le ((v i j - o j + 3 * D) / (D / 4))
      have : ((⌊(v i j - o j + 3 * D) / (D / 4)⌋ : ℤ) : ℝ) ≤ 24 := by linarith
      exact_mod_cast this
  obtain ⟨i, hi, k, hk, hne, hfe⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by rw [ht]; exact hcard) hmaps
  have hcoord : ∀ j : Fin 3, |v i j - v k j| < D / 4 := by
    intro j
    have := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hfe j)
    have hD4 : 0 < D / 4 := by positivity
    have e : (v i j - o j + 3 * D) - (v k j - o j + 3 * D) = v i j - v k j := by ring
    rw [← sub_div, e, abs_div, abs_of_pos hD4, div_lt_one hD4] at this
    exact this
  have hs := hsep i hi k hk hne
  have hn := EuclideanSpace.real_norm_sq_eq (v i - v k)
  rw [Fin.sum_univ_three] at hn
  simp only [PiLp.sub_apply] at hn
  have h0 := hcoord 0
  have h1 := hcoord 1
  have h2 := hcoord 2
  have q0 : (v i 0 - v k 0) ^ 2 < (D/4)^2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ h0 (abs_nonneg _) two_ne_zero
  have q1 : (v i 1 - v k 1) ^ 2 < (D/4)^2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
  have q2 : (v i 2 - v k 2) ^ 2 < (D/4)^2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ h2 (abs_nonneg _) two_ne_zero
  have : (D/2)^2 ≤ ‖v i - v k‖ ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
  have e1 : (D/2)^2 = 4 * (D/4)^2 := by ring
  have hpos : 0 < (D/4)^2 := by positivity
  linarith

end OMAX

open OMAX in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511494.main) := by
  intro h
  obtain ⟨C, hcpt, hconv, hint, S, hcard, hcl⟩ := h 15626 (by norm_num)
  have hclosed := hcpt.isClosed
  have hfrC : ∀ p : frontier C, (p : E3) ∈ C := fun p => by
    have := frontier_subset_closure p.2
    rwa [hclosed.closure_eq] at this
  obtain ⟨P, hP⟩ := exists_proj (hint.mono interior_subset) hclosed hconv
  have hPl : LipschitzWith 1 P := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact proj_lip (hP x).2 (hP y).2 (hP x).1 (hP y).1
  choose n hn1 hn using fun p : frontier C => exists_normal hconv hint p.2
  have H : ∀ p ∈ S, ∀ q ∈ S, q ≠ p → ∀ r : frontier C,
      ENNReal.ofReal ‖(p : E3) - r‖ ≤ OMA.S_mo_511494.surfaceEDist p q :=
    fun p hp q hq hne r => (edist_le_surf p r).trans (hcl p hp q ⟨hq, hne⟩ r)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [hcard]; norm_num)
  set T : Set E3 := (fun p : frontier C => (p : E3)) '' (S : Set (frontier C)) with hT
  have hbdd : Bornology.IsBounded T := (S.finite_toSet.image _).isBounded
  set D := Metric.diam T with hDdef
  have hdist : ∀ p ∈ S, ∀ q ∈ S, ‖(p : E3) - q‖ ≤ D := by
    intro p hp q hq
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hbdd ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
  have hD : 0 < D := by
    have h1 := hdist a ha b hb
    have h2 : (a : E3) ≠ b := fun h => hab (Subtype.ext h)
    have h3 : 0 < ‖(a : E3) - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h2)
    linarith
  have key : ∀ p ∈ S, ∀ q ∈ S, q ≠ p →
      ENNReal.ofReal (D / 2) ≤ OMA.S_mo_511494.surfaceEDist p q := by
    intro p hp q hq hne
    by_cases htop : OMA.S_mo_511494.surfaceEDist p q = ⊤
    · rw [htop]; exact le_top
    set m := (OMA.S_mo_511494.surfaceEDist p q).toReal
    have hm : ∀ r ∈ S, ‖(p : E3) - r‖ ≤ m := fun r hr =>
      (ENNReal.ofReal_le_iff_le_toReal htop).mp (H p hp q hq hne r)
    have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
    have hdiam : D ≤ 2 * m := by
      apply Metric.diam_le_of_forall_dist_le (by linarith)
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [dist_eq_norm]
      have e : (x : E3) - y = -((p : E3) - x) + ((p : E3) - y) := by abel
      rw [e]
      have := norm_add_le (-((p : E3) - x)) ((p : E3) - y)
      rw [norm_neg] at this
      linarith [hm x hx, hm y hy]
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let v : frontier C → E3 := fun p => (p : E3) + D • n p
  have hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → D / 2 ≤ ‖v p - v q‖ := by
    intro p hp q hq hne
    by_contra hlt
    push_neg at hlt
    have h1 := pair_bound P hP hPl p q (n p) (n q) (hn p) (hn q) (hn1 p) (hn1 q)
      (hfrC p) (hfrC q) D hD (by simp only [v] at hlt; linarith)
    have h2 := key p hp q hq (Ne.symm hne)
    have h3 : ENNReal.ofReal ‖v p - v q‖ < ENNReal.ofReal (D / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt
    exact absurd (h2.trans (h1.trans h3.le)) (not_le.mpr (lt_of_le_of_lt h1 h3 |>.trans_le h2 |> fun h => absurd h (lt_irrefl _) |> False.elim))
  have hbound : ∀ p ∈ S, ‖v p - v a‖ ≤ 3 * D := by
    intro p hp
    have e : v p - v a = ((p : E3) - a) + (D • n p - D • n a) := by simp only [v]; abel
    rw [e]
    have h1 := norm_add_le ((p : E3) - a) (D • n p - D • n a)
    have h2 := norm_sub_le (D • n p) (D • n a)
    rw [norm_smul, norm_smul, hn1, hn1, Real.norm_eq_abs, abs_of_pos hD] at h2
    linarith [hdist p hp a ha]
  exact packing S v (v a) D hD (by rw [hcard]; norm_num) hbound hsep
