import OMAReductions.R_wp_in_parallelohedron_R1_H1_R1

/-!
A weighted unimodular zonotope is affinely equivalent to a Voronoi cell.
The dual lattice consists of vectors with integer pairings against all segment
generators. The weighted sum of squares of these pairings gives the metric
used for the bisectors. Integer vertices of signed box slices suffice to
recover every zonotope support inequality from those bisectors.

The weighted inner product construction adapts the range compression in
wp-in-parallelohedron.R1.H1.R1.H3.R1.lean.
-/

namespace OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1

open Set Module OMA.S_wp_in_parallelohedron
open scoped RealInnerProductSpace BigOperators Pointwise Topology

variable {d m : ℕ}

private lemma basis_in_spanning_set (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS : Submodule.span ℝ S = ⊤) :
    ∃ b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)), ∀ j, b j ∈ S := by
  classical
  let B := (linearIndepOn_empty ℝ id).extend (empty_subset S)
  let b : Basis B ℝ (EuclideanSpace ℝ (Fin d)) := Basis.ofSpan (le_of_eq hS.symm)
  let hFinite : Finite B := b.linearIndependent.finite
  let hFintype : Fintype B := Fintype.ofFinite B
  have hb : ∀ i, b i ∈ S := fun i => Basis.ofSpan_subset _ (mem_range_self i)
  have hcard : Fintype.card B = d := by
    rw [← Module.finrank_eq_card_basis b, finrank_euclideanSpace, Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq hcard
  exact ⟨b.reindex e, fun j => by simpa using hb (e.symm j)⟩

private lemma inner_zero_of_spanning {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Submodule.span ℝ S = ⊤) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ s ∈ S, ⟪x, s⟫ = 0) : x = 0 := by
  have h : x ∈ (Submodule.span ℝ S)ᗮ := (Submodule.mem_orthogonal' _ _).mpr fun s hs =>
    (Submodule.span_le (p := (innerₗ (EuclideanSpace ℝ (Fin d)) x).ker)).mpr
      (fun z hz => LinearMap.mem_ker.mpr (hx z hz)) hs
  rwa [hS, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h

/-- Compress the weighted coordinate map to its range, keeping its inner products. -/
private lemma weighted_inner_product
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (hs : Submodule.span ℝ (range u) = ⊤) :
    ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ x y, ⟪L x, L y⟫ = ∑ i, 2 * a i * (⟪x, u i⟫ * ⟪y, u i⟫) := by
  let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
      (LinearMap.pi fun i => Real.sqrt (2 * a i) • innerₗ (EuclideanSpace ℝ (Fin d)) (u i))
  have hT (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
      T x i = Real.sqrt (2 * a i) * ⟪x, u i⟫ := by
    change Real.sqrt (2 * a i) * ⟪u i, x⟫ = _
    rw [real_inner_comm]
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [T.ker.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    apply inner_zero_of_spanning hs
    rintro - ⟨i, rfl⟩
    have hc : T x i = 0 := by rw [hx]; rfl
    rw [hT] at hc
    exact (mul_eq_zero.mp hc).resolve_left (Real.sqrt_pos.mpr (by linarith [ha i])).ne'
  let j := LinearEquiv.ofInjective T hinj
  let U := ((stdOrthonormalBasis ℝ T.range).reindex (finCongr j.finrank_eq.symm)).repr.trans
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).repr.symm
  refine ⟨j.trans U.toLinearEquiv, fun x y => ?_⟩
  change ⟪U (j x), U (j y)⟫ = _
  rw [U.inner_map_map, Submodule.coe_inner]
  change ⟪T x, T y⟫ = _
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply, conj_trivial, hT, hT]
  calc
    _ = (Real.sqrt (2 * a i)) ^ 2 * (⟪x, u i⟫ * ⟪y, u i⟫) := by ring
    _ = _ := by rw [Real.sq_sqrt (by linarith [ha i])]

/-- At a vertex of a box slice, the normals of the tight inequalities span the space. -/
private lemma active_normals_span
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (l r : Fin m → ℝ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ {y : EuclideanSpace ℝ (Fin d) | ∀ i, ⟪y, u i⟫ ∈ Icc (l i) (r i)}.extremePoints ℝ) :
    Submodule.span ℝ (u '' {i | ⟪x, u i⟫ = l i ∨ ⟪x, u i⟫ = r i}) = ⊤ := by
  classical
  let S := u '' {i | ⟪x, u i⟫ = l i ∨ ⟪x, u i⟫ = r i}
  change Submodule.span ℝ S = ⊤
  by_contra hn
  have hn' : (Submodule.span ℝ S)ᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hn
  obtain ⟨w, hw, hw0⟩ := ((Submodule.span ℝ S)ᗮ.ne_bot_iff).mp hn'
  have horth (i : Fin m) (hi : ⟪x, u i⟫ = l i ∨ ⟪x, u i⟫ = r i) : ⟪w, u i⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hw _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  have hbox : ∀ᶠ t : ℝ in 𝓝 0,
      ∀ i, ⟪x + t • w, u i⟫ ∈ Icc (l i) (r i) ∧
        ⟪x - t • w, u i⟫ ∈ Icc (l i) (r i) := by
    rw [Filter.eventually_all]
    intro i
    have hxi := hx.1 i
    by_cases hi : ⟪x, u i⟫ = l i ∨ ⟪x, u i⟫ = r i
    · exact Filter.Eventually.of_forall fun t => by
        simpa [inner_add_left, inner_sub_left, real_inner_smul_left, horth i hi] using hxi
    · have hxi' : ⟪x, u i⟫ ∈ Ioo (l i) (r i) :=
        ⟨lt_of_le_of_ne hxi.1 (Ne.symm (fun h => hi (Or.inl h))),
          lt_of_le_of_ne hxi.2 (fun h => hi (Or.inr h))⟩
      have hp : Continuous (fun t : ℝ => ⟪x + t • w, u i⟫) :=
        (continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const
      have hm : Continuous (fun t : ℝ => ⟪x - t • w, u i⟫) :=
        (continuous_const.sub (continuous_id.smul continuous_const)).inner continuous_const
      have hp' := hp.continuousAt.eventually_mem (s := Ioo (l i) (r i))
        (Ioo_mem_nhds (show l i < ⟪x + (0 : ℝ) • w, u i⟫ by simpa using hxi'.1)
          (show ⟪x + (0 : ℝ) • w, u i⟫ < r i by simpa using hxi'.2))
      have hm' := hm.continuousAt.eventually_mem (s := Ioo (l i) (r i))
        (Ioo_mem_nhds (show l i < ⟪x - (0 : ℝ) • w, u i⟫ by simpa using hxi'.1)
          (show ⟪x - (0 : ℝ) • w, u i⟫ < r i by simpa using hxi'.2))
      exact (hp'.and hm').mono fun _ ht => ⟨Ioo_subset_Icc_self ht.1, Ioo_subset_Icc_self ht.2⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hbox
  have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (by linarith)]
    linarith
  have he := hb ht
  have hmid : midpoint ℝ (x + (ε / 2) • w) (x - (ε / 2) • w) = x := by
    rw [midpoint_eq_smul_add, show x + (ε / 2) • w + (x - (ε / 2) • w) = x + x by abel,
      ← two_smul ℝ x, smul_smul]
    norm_num
  have hxseg := hmid ▸ midpoint_mem_segment (𝕜 := ℝ) (x + (ε / 2) • w) (x - (ε / 2) • w)
  have heq := (mem_extremePoints_iff_forall_segment.mp hx).2 _ (fun i => (he i).1) _
    (fun i => (he i).2) hxseg
  apply hw0
  have hnz : (ε / 2 : ℝ) ≠ 0 := by positivity
  rcases heq with heq | heq
  · exact (smul_eq_zero.mp (add_eq_left.mp heq)).resolve_left hnz
  · exact (smul_eq_zero.mp (sub_eq_self.mp heq)).resolve_left hnz


/-- Integral coordinates in every generating basis make the vertices of each
box slice with integer endpoints integral in all of the generator directions. -/
private lemma integral_vertices
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (l r : Fin m → ℤ)
    (hu : ∀ (I : Fin d → Fin m) (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      (∀ j, b j = u (I j)) → ∀ i j, ∃ n : ℤ, b.repr (u i) j = n)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ {y : EuclideanSpace ℝ (Fin d) |
      ∀ i, ⟪y, u i⟫ ∈ Icc (l i : ℝ) (r i : ℝ)}.extremePoints ℝ) :
    ∀ i, ∃ n : ℤ, ⟪x, u i⟫ = n := by
  classical
  obtain ⟨b, hb⟩ := basis_in_spanning_set _
    (active_normals_span u (fun i => l i) (fun i => r i) hx)
  choose I hI heq using hb
  have hz (j : Fin d) : ∃ n : ℤ, ⟪x, b j⟫ = n := by
    rw [← heq j]
    rcases hI j with h | h
    · exact ⟨l (I j), h⟩
    · exact ⟨r (I j), h⟩
  choose z hz using hz
  intro i
  choose n hn using hu I b (fun j => (heq j).symm) i
  refine ⟨∑ j, n j * z j, ?_⟩
  calc
    ⟪x, u i⟫ = ⟪x, ∑ j, (b.repr (u i) j) • b j⟫ := by rw [b.sum_repr]
    _ = _ := by simp only [inner_sum, real_inner_smul_right, hn, hz, Int.cast_sum, Int.cast_mul]

private lemma compact_box_slice
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (hs : Submodule.span ℝ (range u) = ⊤)
    (l r : Fin m → ℝ) :
    IsCompact {y : EuclideanSpace ℝ (Fin d) | ∀ i, ⟪y, u i⟫ ∈ Icc (l i) (r i)} := by
  let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin m → ℝ) :=
    LinearMap.pi fun i => innerₗ (EuclideanSpace ℝ (Fin d)) (u i)
  have he (y : EuclideanSpace ℝ (Fin d)) (i : Fin m) : f y i = ⟪y, u i⟫ :=
    show ⟪u i, y⟫ = ⟪y, u i⟫ from real_inner_comm _ _
  have hk : f.ker = ⊥ := by
    rw [f.ker.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    apply inner_zero_of_spanning hs
    rintro - ⟨i, rfl⟩
    rw [← he, hx]
    rfl
  have h : {y : EuclideanSpace ℝ (Fin d) | ∀ i, ⟪y, u i⟫ ∈ Icc (l i) (r i)} =
      f ⁻¹' Icc l r := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, he, forall_and]
  rw [h]
  exact (LinearMap.isClosedEmbedding_of_injective hk).isCompact_preimage isCompact_Icc

/-- The support function of a sum of symmetric segments, computed by separation. -/
private lemma zonotope_support
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∃ t : Fin m → ℝ, (∀ i, |t i| ≤ a i) ∧ ∑ i, t i • u i = x) ↔
      ∀ v : EuclideanSpace ℝ (Fin d), ⟪v, x⟫ ≤ ∑ i, a i * |⟪v, u i⟫| := by
  classical
  constructor
  · rintro ⟨t, ht, rfl⟩ v
    rw [inner_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_smul_right]
    calc
      _ ≤ |t i * ⟪v, u i⟫| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ht i) (abs_nonneg _)
  · intro hx
    let B : Set (Fin m → ℝ) := Icc (-a) a
    let f : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      ∑ i, (LinearMap.proj i).smulRight (u i)
    have hf (t : Fin m → ℝ) : f t = ∑ i, t i • u i := by
      simp [f]
    suffices h : x ∈ f '' B by
      obtain ⟨t, ht, he⟩ := h
      exact ⟨t, fun i => abs_le.mpr ⟨ht.1 i, ht.2 i⟩, (hf t).symm.trans he⟩
    by_contra hn
    obtain ⟨g, c, hg, gc⟩ := geometric_hahn_banach_closed_point
      ((convex_Icc (-a) a).linear_image f)
      ((isCompact_Icc.image f.continuous_of_finiteDimensional).isClosed) hn
    let v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm g
    have hvg (w : EuclideanSpace ℝ (Fin d)) : ⟪v, w⟫ = g w :=
      InnerProductSpace.toDual_symm_apply
    let t (i : Fin m) := if 0 ≤ ⟪v, u i⟫ then a i else -a i
    have ht : t ∈ B := by
      constructor <;> intro i <;> dsimp [t] <;> split_ifs <;> linarith [ha i]
    have hform : g (f t) = ∑ i, a i * |⟪v, u i⟫| := by
      rw [← hvg (f t), hf, inner_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_right]
      by_cases hi : 0 ≤ ⟪v, u i⟫
      · simp [t, hi, abs_of_nonneg hi]
      · simp [t, hi, abs_of_neg (lt_of_not_ge hi)]
    have hc := hg (f t) ⟨t, ht, rfl⟩
    rw [hform] at hc
    have hh := hx v
    rw [hvg x] at hh
    linarith

/-- On each signed box slice the support inequality is linear. Its vertices
have integral coordinates of absolute value at most one. -/
private lemma lattice_inequalities_imply_support
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ)
    (hs : Submodule.span ℝ (range u) = ⊤)
    (hu : ∀ (I : Fin d → Fin m) (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      (∀ j, b j = u (I j)) → ∀ i j, ∃ n : ℤ, b.repr (u i) j = n)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ v : EuclideanSpace ℝ (Fin d), (∀ i, ∃ n : ℤ, ⟪v, u i⟫ = n) →
      ⟪v, x⟫ ≤ ∑ i, a i * ⟪v, u i⟫ ^ 2)
    (y : EuclideanSpace ℝ (Fin d)) : ⟪y, x⟫ ≤ ∑ i, a i * |⟪y, u i⟫| := by
  classical
  let l (i : Fin m) : ℤ := if 0 ≤ ⟪y, u i⟫ then 0 else -1
  let r (i : Fin m) : ℤ := if 0 ≤ ⟪y, u i⟫ then 1 else 0
  let C := {v : EuclideanSpace ℝ (Fin d) | ∀ i, ⟪v, u i⟫ ∈ Icc (l i : ℝ) (r i : ℝ)}
  have abs_eq (v : EuclideanSpace ℝ (Fin d))
      (hv : ∀ i, 0 ≤ ⟪y, u i⟫ → 0 ≤ ⟪v, u i⟫)
      (hv' : ∀ i, ¬ 0 ≤ ⟪y, u i⟫ → ⟪v, u i⟫ ≤ 0) (i : Fin m) :
      |⟪v, u i⟫| = (if 0 ≤ ⟪y, u i⟫ then (1 : ℝ) else -1) * ⟪v, u i⟫ := by
    split_ifs with h
    · simp [abs_of_nonneg (hv i h)]
    · simp [abs_of_nonpos (hv' i h)]
  let g : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    ∑ i, (a i * (if 0 ≤ ⟪y, u i⟫ then (1 : ℝ) else -1)) • innerₗ _ (u i)
  have hg (v : EuclideanSpace ℝ (Fin d)) :
      g v = ∑ i, a i * ((if 0 ≤ ⟪y, u i⟫ then (1 : ℝ) else -1) * ⟪v, u i⟫) := by
    simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply,
      mul_assoc, real_inner_comm (u _) v]
  let F : Set (EuclideanSpace ℝ (Fin d)) := {v | ⟪v, x⟫ ≤ g v}
  have FCC : Convex ℝ F := by
    have hF : F = (innerₗ _ x - g) ⁻¹' Iic (0 : ℝ) := by
      ext v
      simp [F, real_inner_comm x v]
    rw [hF]
    exact (convex_Iic (0 : ℝ)).linear_preimage _
  have Fclosed : IsClosed F := isClosed_le (continuous_id.inner continuous_const) g.continuous_of_finiteDimensional
  have Cconv : Convex ℝ C := by
    intro v hv w hw s t hs' ht' hst i
    simpa [inner_add_left, real_inner_smul_left] using
      (convex_Icc (l i : ℝ) (r i : ℝ)) (hv i) (hw i) hs' ht' hst
  have EC : C.extremePoints ℝ ⊆ F := by
    intro v hv
    have hz := integral_vertices u l r hu hv
    have hvi := hx v hz
    change ⟪v, x⟫ ≤ g v
    rw [hg]
    refine hvi.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    congr 1
    have hh := hv.1 i
    obtain ⟨n, hn⟩ := hz i
    split_ifs with hi
    · have h : (0 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 1 := by
        simpa [l, r, hi, hn] using hh
      have hlo : (0 : ℤ) ≤ n := by exact_mod_cast h.1
      have hhi : n ≤ 1 := by exact_mod_cast h.2
      interval_cases n <;> norm_num [hn]
    · have h : (-1 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 0 := by
        simpa [l, r, hi, hn] using hh
      have hlo : (-1 : ℤ) ≤ n := by exact_mod_cast h.1
      have hhi : n ≤ 0 := by exact_mod_cast h.2
      interval_cases n <;> norm_num [hn]
  have hCF : C ⊆ F := by
    have hC : IsCompact C := compact_box_slice u hs _ _
    rw [← closure_convexHull_extremePoints hC Cconv]
    exact closure_minimal (convexHull_min EC FCC) Fclosed
  let M := 1 + ∑ i, |⟪y, u i⟫|
  have hM : 0 < M := by
    have : 0 ≤ ∑ i, |⟪y, u i⟫| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [M]
    linarith
  have hMC : M⁻¹ • y ∈ C := by
    intro i
    have hi : |⟪y, u i⟫| ≤ M := by
      have hh := Finset.single_le_sum (f := fun j => |⟪y, u j⟫|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      dsimp [M]
      linarith
    have hbound := abs_le.mp hi
    change ⟪M⁻¹ • y, u i⟫ ∈ Icc (l i : ℝ) (r i : ℝ)
    rw [real_inner_smul_left, ← div_eq_inv_mul]
    by_cases h : 0 ≤ ⟪y, u i⟫
    · simpa [l, r, h] using ⟨div_nonneg h hM.le, (div_le_one hM).mpr hbound.2⟩
    · simpa [l, r, h] using ⟨(le_div_iff₀ hM).mpr (by simpa using hbound.1),
        div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hM.le⟩
  have hF : ⟪M⁻¹ • y, x⟫ ≤ g (M⁻¹ • y) := hCF hMC
  rw [real_inner_smul_left, map_smul, smul_eq_mul,
    mul_le_mul_iff_right₀ (inv_pos.mpr hM), hg] at hF
  simpa only [← abs_eq y (fun _ h => h) (fun _ h => le_of_not_ge h)] using hF

private lemma mem_lattice_iff_integral_repr
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ lattice b ↔ ∀ j, ∃ n : ℤ, b.repr v j = n := by
  classical
  unfold lattice
  rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨n, rfl⟩ j
    use n j
    simp [← Int.cast_smul_eq_zsmul ℝ, Finsupp.single_apply]
  · intro h
    choose n hn using h
    exact ⟨n, by simpa only [← Int.cast_smul_eq_zsmul ℝ, ← hn] using b.sum_repr v⟩

/-- A spanning unimodular system of generators yields a Euclidean Voronoi
cell via the quadratic form given by the sum of weighted squares. -/
private lemma unimodular_zonotope_voronoi
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (hs : Submodule.span ℝ (range u) = ⊤)
    (hu : ∀ (I : Fin d → Fin m) (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      (∀ j, b j = u (I j)) → ∀ i j, ∃ n : ℤ, b.repr (u i) j = n)
    (c : EuclideanSpace ℝ (Fin d)) (P : Set (EuclideanSpace ℝ (Fin d)))
    (hP : P = {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ a i) ∧ c + ∑ i, t i • u i = x}) :
    ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))), A '' P = voronoiCell b := by
  classical
  obtain ⟨b₀, hb₀⟩ := basis_in_spanning_set _ hs
  choose I hI using hb₀
  let D : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] Module.Dual ℝ (EuclideanSpace ℝ (Fin d)) :=
    (InnerProductSpace.toDual ℝ _).toLinearEquiv.trans LinearMap.toContinuousLinearMap.symm
  obtain ⟨L, hL⟩ := weighted_inner_product u a ha hs
  let b := b₀.dualBasis.map (D.symm.trans L)
  have he (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) : b.repr (L v) j = ⟪v, b₀ j⟫ := by
    have hDv : (D.symm.trans L) (D v) = L v := by simp
    rw [← hDv]
    simp [b, D]
  have hb (v : EuclideanSpace ℝ (Fin d)) :
      L v ∈ lattice b ↔ ∀ i, ∃ n : ℤ, ⟪v, u i⟫ = n := by
    rw [mem_lattice_iff_integral_repr]
    simp_rw [he]
    constructor
    · intro h i
      choose z hz using h
      choose n hn using hu I b₀ (fun j => (hI j).symm) i
      refine ⟨∑ j, n j * z j, ?_⟩
      conv_lhs => rw [← b₀.sum_repr (u i)]
      simp only [inner_sum, real_inner_smul_right, hn, hz, Int.cast_sum, Int.cast_mul]
    · intro h j
      rw [← hI j]
      exact h (I j)
  let L' := L.toLinearMap.adjoint
  have hL' : Function.Injective L' := by
    apply LinearMap.ker_eq_bot.mp
    rw [L'.ker.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    obtain ⟨y, rfl⟩ := L.surjective x
    have hh := LinearMap.adjoint_inner_left L.toLinearMap y (L y)
    change ⟪L' (L y), y⟫ = ⟪L y, L y⟫ at hh
    rw [hx, inner_zero_left] at hh
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp hh.symm
  let J := (LinearEquiv.ofInjectiveEndo L' hL').symm
  have hj (x v : EuclideanSpace ℝ (Fin d)) : ⟪J x, L v⟫ = ⟪x, v⟫ := by
    calc
      _ = ⟪L' (J x), v⟫ := (LinearMap.adjoint_inner_left L.toLinearMap v (J x)).symm
      _ = _ := by
        change ⟪(LinearEquiv.ofInjectiveEndo L' hL') (J x), v⟫ = _
        rw [LinearEquiv.apply_symm_apply]
  have hv (x : EuclideanSpace ℝ (Fin d)) :
      J x ∈ voronoiCell b ↔ ∀ v : EuclideanSpace ℝ (Fin d),
        (∀ i, ∃ n : ℤ, ⟪v, u i⟫ = n) → ⟪v, x⟫ ≤ ∑ i, a i * ⟪v, u i⟫ ^ 2 := by
    have comp (v : EuclideanSpace ℝ (Fin d)) :
        ‖J x‖ ≤ ‖J x - L v‖ ↔ ⟪v, x⟫ ≤ ∑ i, a i * ⟪v, u i⟫ ^ 2 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
        ← real_inner_self_eq_norm_sq (L v), hL, hj, real_inner_comm x v]
      simp_rw [← sq, mul_assoc (2 : ℝ), ← Finset.mul_sum]
      constructor <;> intro h <;> linarith
    constructor
    · intro h v hInt
      exact (comp v).mp (h (L v) ((hb v).mpr hInt))
    · intro h w hw
      obtain ⟨v, rfl⟩ := L.surjective w
      exact (comp v).mpr (h v ((hb v).mp hw))
  let A := (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-c)).trans J.toAffineEquiv
  have hA (x : EuclideanSpace ℝ (Fin d)) : A (c + x) = J x := by
    change J (-c + (c + x)) = J x
    rw [← add_assoc, neg_add_cancel, zero_add]
  refine ⟨A, b, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := J.surjective y
  rw [hv]
  constructor
  · rintro ⟨z, hz, hez⟩
    rw [hP] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [hA] at hez
    have hx := (zonotope_support u a (fun i => (ha i).le) x).mp ⟨t, ht, J.injective hez⟩
    intro v hInt
    refine (hx v).trans (Finset.sum_le_sum fun i _ => ?_)
    apply mul_le_mul_of_nonneg_left _ (ha i).le
    obtain ⟨n, hn⟩ := hInt i
    rw [hn]
    by_cases h : n = 0
    · simp [h]
    · have hge : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
      have hh := mul_le_mul_of_nonneg_right hge (abs_nonneg (n : ℝ))
      simpa only [one_mul, ← sq, sq_abs] using hh
  · intro hx
    have hx' := lattice_inequalities_imply_support u a hs hu hx
    obtain ⟨t, ht, htx⟩ := (zonotope_support u a (fun i => (ha i).le) x).mpr hx'
    exact ⟨c + x, by rw [hP]; exact ⟨t, ht, by rw [htx]⟩, hA x⟩

/-- The two vectors of a planar basis and their sum form a unimodular system. -/
private lemma planar_unimodular_triple (p q : EuclideanSpace ℝ (Fin 2))
    (I : Fin 2 → Fin 3) (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (hb : ∀ j, b j = (![p, q, p + q] : Fin 3 → _) (I j)) :
    ∀ i j, ∃ n : ℤ, b.repr ((![p, q, p + q] : Fin 3 → _) i) j = n := by
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ (range b)
  have hL (j : Fin 2) : (![p, q, p + q] : Fin 3 → _) (I j) ∈ L := by
    rw [← hb]
    exact Submodule.subset_span (mem_range_self j)
  have hinj : I 0 ≠ I 1 := by
    intro he
    have hh : b 0 = b 1 := by rw [hb 0, hb 1, he]
    exact (by decide : (0 : Fin 2) ≠ 1) (b.injective hh)
  have allmem : ∀ i : Fin 3, (![p, q, p + q] : Fin 3 → _) i ∈ L := by
    have h₀ := hL 0
    have h₁ := hL 1
    generalize hI₀ : I 0 = i₀ at h₀ hinj
    generalize hI₁ : I 1 = i₁ at h₁ hinj
    suffices h : p ∈ L ∧ q ∈ L by
      intro i
      fin_cases i
      · exact h.1
      · exact h.2
      · exact L.add_mem h.1 h.2
    fin_cases i₀ <;> fin_cases i₁ <;> try exact (hinj rfl).elim
    · exact ⟨h₀, h₁⟩
    · exact ⟨h₀, by simpa using L.sub_mem h₁ h₀⟩
    · exact ⟨h₁, h₀⟩
    · exact ⟨by simpa using L.sub_mem h₁ h₀, h₀⟩
    · exact ⟨h₁, by simpa using L.sub_mem h₀ h₁⟩
    · exact ⟨by simpa using L.sub_mem h₀ h₁, h₁⟩
  intro i
  exact (mem_lattice_iff_integral_repr b _).mp (allmem i)

private lemma span_pos_rescaled
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (hs : Submodule.span ℝ (range u) = ⊤) :
    Submodule.span ℝ (range fun i => (a i)⁻¹ • u i) = ⊤ := by
  rw [← top_le_iff, ← hs]
  apply Submodule.span_le.mpr
  rintro - ⟨i, rfl⟩
  have hh := Submodule.smul_mem (Submodule.span ℝ (range fun i => (a i)⁻¹ • u i))
    (a i) (Submodule.subset_span (mem_range_self i))
  rwa [smul_smul, mul_inv_cancel₀ (ha i).ne', one_smul] at hh

private lemma rescale_segments
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (c : EuclideanSpace ℝ (Fin d)) :
    {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ c + ∑ i, t i • u i = x} =
    {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ a i) ∧ c + ∑ i, t i • ((a i)⁻¹ • u i) = x} := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun i => a i * t i, fun i => ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (ha i)]
      simpa using mul_le_mul_of_nonneg_left (ht i) (ha i).le
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, mul_right_comm, mul_inv_cancel₀ (ha i).ne', one_mul]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun i => t i * (a i)⁻¹, fun i => ?_, by simp only [smul_smul]⟩
    · rw [abs_mul, abs_of_pos (inv_pos.mpr (ha i))]
      simpa [(ha i).ne'] using mul_le_mul_of_nonneg_right (ht i) (inv_pos.mpr (ha i)).le

/-- Fedorov's planar classification in Minkowski-sum form. A non-parallelotope
planar tile is a centrally symmetric hexagon, with three segment directions
which can be oriented and rescaled to a basis and its sum. -/
def H1 : Prop :=
  ∀ P : Set (EuclideanSpace ℝ (Fin 2)), IsParallelohedron P →
    ¬ (∃ A : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      P = A '' {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i| ≤ 1}) →
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (e : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (a : Fin 3 → ℝ), (∀ i, 0 < a i) ∧
      P = {x | ∃ t : Fin 3 → ℝ, (∀ i, |t i| ≤ a i) ∧
        c + ∑ i, t i • (![e 0, e 1, e 0 + e 1] : Fin 3 → _) i = x}

/-- Minkowski and Venkov's facet symmetry, with the zonotope characterization
by centrally symmetric two-dimensional faces, gives a segment-sum
presentation for every three-dimensional parallelohedron. -/
def H2 : Prop :=
  ∀ P : Set (EuclideanSpace ℝ (Fin 3)), IsParallelohedron P →
    ∃ (m : ℕ) (c : EuclideanSpace ℝ (Fin 3)) (u : Fin m → EuclideanSpace ℝ (Fin 3)),
      Submodule.span ℝ (range u) = ⊤ ∧
      P = {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ c + ∑ i, t i • u i = x}

/-- McMullen's space-tiling zonotope criterion in dimension three. The segment
generators of a full-dimensional translative tile can be scaled to a
unimodular system, as in Deza and Grishukhin's regularity condition. -/
def H3 : Prop :=
  ∀ (m : ℕ) (c : EuclideanSpace ℝ (Fin 3)) (u : Fin m → EuclideanSpace ℝ (Fin 3)),
    Submodule.span ℝ (range u) = ⊤ →
    IsParallelohedron {x | ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) ∧ c + ∑ i, t i • u i = x} →
    ∃ a : Fin m → ℝ, (∀ i, 0 < a i) ∧
      ∀ (I : Fin 3 → Fin m) (b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))),
        (∀ j, b j = (a (I j))⁻¹ • u (I j)) →
        ∀ i j, ∃ n : ℤ, b.repr ((a i)⁻¹ • u i) j = n

theorem main : H1 → H2 → H3 → OMA.R_wp_in_parallelohedron_R1_H1_R1.H2 := by
  intro hplanar hzonotope hscale d hd hD _ P hP _ hnot
  have hdim : d = 2 ∨ d = 3 := by omega
  rcases hdim with rfl | rfl
  · obtain ⟨c, e, a, ha, he⟩ := hplanar P hP hnot
    let u : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e 0, e 1, e 0 + e 1]
    have hs : Submodule.span ℝ (range u) = ⊤ := by
      apply top_unique
      rw [← e.span_eq]
      apply Submodule.span_mono
      rintro - ⟨j, rfl⟩
      fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    exact unimodular_zonotope_voronoi u a ha hs (planar_unimodular_triple _ _) c P he
  · obtain ⟨m, c, u, hs, hu⟩ := hzonotope P hP
    obtain ⟨a, ha, hUni⟩ := hscale m c u hs (hu ▸ hP)
    exact unimodular_zonotope_voronoi _ a ha (span_pos_rescaled u a ha hs) hUni c P
      (hu.trans (rescale_segments u a ha c))

end OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R1
