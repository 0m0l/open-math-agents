import OMAStatements.S_mo_100554

/-!
Simple polygonal cycles admit recursive chord subdivisions, and the same subdivisions
triangulate the convex reference polygons. Compactness yields simultaneous tilings from
arbitrarily large patches and gives a uniform forbidden radius on a rational parameter box.
-/

open Set
open scoped BigOperators ENNReal
open OMA.S_mo_100554

namespace Mo100554

theorem tiles_mono {n : ℕ} {P : Fin n → Set Plane} {S U : Finset (Fin n)}
    (hSU : S ⊆ U) (hS : Tiles P S) : Tiles P U := by
  obtain ⟨T, cover, disjoint, kinds⟩ := hS
  refine ⟨T, cover, disjoint, ?_⟩
  intro Q hQ
  obtain ⟨i, hi, hcong⟩ := kinds Q hQ
  exact ⟨i, hSU hi, hcong⟩

theorem not_tiles_empty {n : ℕ} (P : Fin n → Set Plane) : ¬ Tiles P ∅ := by
  rintro ⟨T, cover, _, kinds⟩
  have h : (0 : Plane) ∈ ⋃ Q ∈ T, Q := by rw [cover]; trivial
  obtain ⟨Q, hQ, _⟩ := mem_iUnion₂.mp h
  obtain ⟨i, hi, _⟩ := kinds Q hQ
  exact Finset.notMem_empty i hi

theorem minimal_subset {n : ℕ} {P : Fin n → Set Plane} {S : Finset (Fin n)}
    (hS : Tiles P S) : ∃ U ⊆ S, IsMinimalTilingSet P U := by
  classical
  revert hS
  refine S.strongInductionOn ?_
  intro S ih hS
  by_cases hmin : IsMinimalTilingSet P S
  · exact ⟨S, Finset.Subset.rfl, hmin⟩
  · have hsmall : ∃ U, U ⊆ S ∧ U ≠ S ∧ Tiles P U := by
      simpa [IsMinimalTilingSet, hS] using hmin
    obtain ⟨U, hUS, hne, hU⟩ := hsmall
    have hproper : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hUS, hne⟩
    obtain ⟨V, hVU, hV⟩ := ih U hproper hU
    exact ⟨V, hVU.trans hUS, hV⟩

theorem maximal_forbidden_superset {n : ℕ} {edges : Finset (Finset (Fin n))}
    {S : Finset (Fin n)} (hS : IsForbidden edges S) :
    ∃ U, S ⊆ U ∧ IsMaximalForbidden edges U := by
  classical
  have aux (k : ℕ) (S : Finset (Fin n)) (hcard : n - S.card = k)
      (hS : IsForbidden edges S) : ∃ U, S ⊆ U ∧ IsMaximalForbidden edges U := by
    induction k using Nat.strong_induction_on generalizing S with
    | h k ih =>
      by_cases hmax : IsMaximalForbidden edges S
      · exact ⟨S, Finset.Subset.rfl, hmax⟩
      · have hbig : ∃ U, S ⊆ U ∧ IsForbidden edges U ∧ U ≠ S := by
          simpa [IsMaximalForbidden, hS] using hmax
        obtain ⟨U, hSU, hU, hne⟩ := hbig
        have hlt : S.card < U.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSU, Ne.symm hne⟩)
        have hle : U.card ≤ n := by
          simpa using Finset.card_le_univ U
        obtain ⟨V, hUV, hV⟩ := ih (n - U.card) (by omega) U rfl hU
        exact ⟨V, hSU.trans hUV, hV⟩
  exact aux _ S rfl hS

theorem clutter_of_minimal {n : ℕ} {P : Fin n → Set Plane}
    {edges : Finset (Finset (Fin n))}
    (h : ∀ S, S ∈ edges ↔ IsMinimalTilingSet P S) : IsClutter edges := by
  refine ⟨fun hempty => not_tiles_empty P ((h _).mp hempty).1, ?_⟩
  intro S hS U hU hSU
  by_contra hne
  exact ((h U).mp hU).2 S hSU hne ((h S).mp hS).1

theorem minimal_of_edges {n : ℕ} {P : Fin n → Set Plane}
    {edges : Finset (Finset (Fin n))} (hclutter : IsClutter edges)
    (hpos : ∀ E ∈ edges, Tiles P E)
    (hneg : ∀ F, IsMaximalForbidden edges F → ¬ Tiles P F) :
    ∀ S, S ∈ edges ↔ IsMinimalTilingSet P S := by
  have hsupport (S : Finset (Fin n)) : Tiles P S ↔ ∃ E ∈ edges, E ⊆ S := by
    constructor
    · intro hS
      by_contra hforbidden
      change IsForbidden edges S at hforbidden
      obtain ⟨U, hSU, hU⟩ := maximal_forbidden_superset hforbidden
      exact hneg U hU (tiles_mono hSU hS)
    · rintro ⟨E, hE, hES⟩
      exact tiles_mono hES (hpos E hE)
  intro S
  constructor
  · intro hS
    refine ⟨hpos S hS, ?_⟩
    intro U hUS hne hU
    obtain ⟨E, hE, hEU⟩ := (hsupport U).mp hU
    have hES : E = S := hclutter.2 E hE S hS (hEU.trans hUS)
    exact hne (Finset.Subset.antisymm hUS (hES ▸ hEU))
  · intro hS
    obtain ⟨E, hE, hES⟩ := (hsupport S).mp hS.1
    have heq : E = S := by
      by_contra hne
      exact hS.2 E hES hne (hpos E hE)
    exact heq ▸ hE

theorem isCompact_box {n : ℕ} (code : PatchCode n) :
    IsCompact {p : Parameters code | InBox code p} := by
  unfold InBox
  exact isCompact_pi_infinite fun v => isCompact_pi_infinite fun i =>
    isCompact_pi_infinite fun k => isCompact_Icc

theorem compact_assignment {ι X D : Type*} [TopologicalSpace X] [TopologicalSpace D]
    (K : Set X) (F : ι → Set D) (R : ι → ι → Set (X × D × D))
    (hK : IsCompact K) (hF : ∀ i, IsCompact (F i))
    (hFn : ∀ i, (F i).Nonempty) (hR : ∀ i j, IsClosed (R i j))
    (hfinite : ∀ I : Finset ι, ∃ p ∈ K, ∃ d : ι → D,
      (∀ i ∈ I, d i ∈ F i) ∧ ∀ i ∈ I, ∀ j ∈ I, (p, d i, d j) ∈ R i j) :
    ∃ p ∈ K, ∃ d : ι → D, (∀ i, d i ∈ F i) ∧ ∀ i j, (p, d i, d j) ∈ R i j := by
  classical
  let ambient : Set (X × (ι → D)) := K ×ˢ {d | ∀ i, d i ∈ F i}
  let V : ι × ι → Set (X × (ι → D)) := fun ij =>
    (fun z => (z.1, z.2 ij.1, z.2 ij.2)) ⁻¹' R ij.1 ij.2
  have hc : IsCompact ambient := hK.prod (isCompact_pi_infinite hF)
  have hv (ij : ι × ι) : IsClosed (V ij) :=
    (hR ij.1 ij.2).preimage (continuous_fst.prodMk
      (((continuous_apply ij.1).comp continuous_snd).prodMk
        ((continuous_apply ij.2).comp continuous_snd)))
  have hf (J : Finset (ι × ι)) : (ambient ∩ ⋂ ij ∈ J, V ij).Nonempty := by
    let I := J.image Prod.fst ∪ J.image Prod.snd
    obtain ⟨p, hp, d, hd, hrel⟩ := hfinite I
    let e : ι → D := fun i => if i ∈ I then d i else (hFn i).choose
    have he (i : ι) : e i ∈ F i := by
      by_cases hi : i ∈ I
      · simpa [e, hi] using hd i hi
      · simpa [e, hi] using (hFn i).choose_spec
    refine ⟨(p, e), ⟨hp, he⟩, ?_⟩
    simp only [mem_iInter]
    intro ij hij
    have h1 : ij.1 ∈ I := Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hij))
    have h2 : ij.2 ∈ I := Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hij))
    exact show (p, e ij.1, e ij.2) ∈ R ij.1 ij.2 by
      simpa [e, h1, h2] using hrel ij.1 h1 ij.2 h2
  obtain ⟨⟨p, d⟩, ⟨hp, hd⟩, hr⟩ := hc.inter_iInter_nonempty V hv hf
  exact ⟨p, hp, d, hd, fun i j => mem_iInter.mp hr (i, j)⟩

theorem isClosed_mem_faceHull {X : Type*} [TopologicalSpace X] {m : ℕ}
    (p : X → Fin m → Coordinates) (x : X → Coordinates)
    (hp : Continuous p) (hx : Continuous x) (face : Finset (Fin m)) :
    IsClosed {z : X | x z ∈ FaceHull (p z) face} := by
  let C := stdSimplex ℝ (Fin m)
  let W : Set (X × C) := {w | (∀ i, i ∉ face → w.2.val i = 0) ∧
    ∀ k, x w.1 k = ∑ i, w.2.val i * p w.1 i k}
  have hw (i : Fin m) : Continuous (fun w : X × C => w.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hW : IsClosed W := by
    have eqW : W = ((⋂ i, ⋂ _ : i ∉ face, {w : X × C | w.2.val i = 0}) ∩
      ⋂ k, {w : X × C | x w.1 k = ∑ i, w.2.val i * p w.1 i k}) := by
      ext w
      simp [W]
    rw [eqW]
    refine (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (hw i) continuous_const).inter (isClosed_iInter fun k => ?_)
    exact isClosed_eq ((continuous_apply k).comp (hx.comp continuous_fst))
      (continuous_finsetSum _ fun i _ => (hw i).mul
        ((continuous_apply k).comp ((continuous_apply i).comp (hp.comp continuous_fst))))
  convert isClosedMap_fst_of_compactSpace W hW using 1
  ext z
  constructor
  · rintro ⟨t, hnonneg, hzero, hsum, heq⟩
    exact ⟨(z, ⟨t, hnonneg, hsum⟩), ⟨hzero, heq⟩, rfl⟩
  · rintro ⟨⟨y, t⟩, ⟨hzero, heq⟩, rfl⟩
    exact ⟨t.val, t.property.1, hzero, t.property.2, heq⟩

theorem isClosed_mem_meshRegion {X : Type*} [TopologicalSpace X] {mesh : Mesh}
    (p : X → Fin mesh.vertexCount → Coordinates) (x : X → Coordinates)
    (hp : Continuous p) (hx : Continuous x) :
    IsClosed {z : X | x z ∈ MeshRegion mesh (p z)} := by
  have h : {z : X | x z ∈ MeshRegion mesh (p z)} =
      ⋃ f ∈ mesh.faces, {z : X | x z ∈ FaceHull (p z) f} := by
    ext z
    simp [MeshRegion]
  rw [h]
  exact isClosed_biUnion_finset fun f _ => isClosed_mem_faceHull p x hp hx f

theorem image_faceHull {m : ℕ} (p : Fin m → Coordinates) (face : Finset (Fin m))
    (A : Matrix (Fin 2) (Fin 2) ℝ) (t : Coordinates) :
    AffineCopy A t (FaceHull p face) =
      FaceHull (fun i k => (∑ j, A k j * p i j) + t k) face := by
  have commute (w : Fin m → ℝ) (hw : ∑ i, w i = 1) (k : Fin 2) :
      ∑ i, w i * ((∑ j, A k j * p i j) + t k) =
        (∑ j, A k j * (∑ i, w i * p i j)) + t k := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  ext x
  constructor
  · rintro ⟨y, ⟨w, hn, hz, hs, hy⟩, rfl⟩
    exact ⟨w, hn, hz, hs, fun k => by rw [commute w hs k]; simp_rw [hy]⟩
  · rintro ⟨w, hn, hz, hs, hx⟩
    refine ⟨fun k => ∑ i, w i * p i k, ⟨w, hn, hz, hs, fun _ => rfl⟩, ?_⟩
    funext k
    exact (commute w hs k).symm.trans (hx k).symm

theorem image_meshRegion {mesh : Mesh} (p : Fin mesh.vertexCount → Coordinates)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (t : Coordinates) :
    AffineCopy A t (MeshRegion mesh p) =
      MeshRegion mesh (fun i k => (∑ j, A k j * p i j) + t k) := by
  simp only [MeshRegion, AffineCopy, image_iUnion]
  congr 1
  funext f
  congr 1
  funext hf
  exact image_faceHull p f A t

noncomputable def planeCoordinates : Plane ≃ₜ Coordinates :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toHomeomorph

theorem planeCoordinates_apply (x : Plane) (i : Fin 2) : planeCoordinates x i = x i := rfl

theorem sqdist_coordinates (x y : Plane) :
    SquaredDistance (planeCoordinates x) (planeCoordinates y) = dist x y ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [SquaredDistance, planeCoordinates_apply, Real.dist_eq, sq_abs]

theorem coordinateInterior_eq (P : Set Coordinates) : CoordinateInterior P = interior P := by
  ext x
  let y := planeCoordinates.symm x
  have hy : planeCoordinates y = x := planeCoordinates.apply_symm_apply x
  rw [← hy]
  change planeCoordinates y ∈ CoordinateInterior P ↔
    y ∈ planeCoordinates ⁻¹' interior P
  rw [planeCoordinates.preimage_interior]
  constructor
  · rintro ⟨ε, hε, hεP⟩
    apply mem_interior_iff_mem_nhds.mpr
    refine Metric.mem_nhds_iff.mpr ⟨ε, hε, ?_⟩
    intro z hz
    refine hεP (planeCoordinates z) ?_
    rw [sqdist_coordinates, dist_comm]
    have hz' : dist z y < ε := hz
    nlinarith [dist_nonneg (x := z) (y := y)]
  · intro h
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    refine ⟨ε, hε, fun z hz => ?_⟩
    obtain ⟨u, rfl⟩ := planeCoordinates.surjective z
    apply hball
    change dist u y < ε
    rw [sqdist_coordinates, dist_comm] at hz
    nlinarith [dist_nonneg (x := u) (y := y)]

theorem orthogonal_transpose_mul (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) : A.transpose * A = 1 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply] using hA i j

theorem orthogonal_entry_bound (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) (i j : Fin 2) : |A i j| ≤ 1 := by
  have h := hA j j
  have h' : (A i j) ^ 2 ≤ ∑ k, A k j * A k j := by
    simpa [pow_two] using (Finset.single_le_sum (f := fun k => A k j * A k j)
      (fun k _ => mul_self_nonneg (A k j)) (Finset.mem_univ i))
  rw [h, if_pos rfl] at h'
  nlinarith [abs_nonneg (A i j), sq_abs (A i j)]

theorem affine_norm_sq (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) (x : Coordinates) :
    ∑ i, (∑ j, A i j * x j) ^ 2 = ∑ j, (x j) ^ 2 := by
  have h0 := hA 0 0
  have h1 := hA 1 1
  have h01 := hA 0 1
  simp [Fin.sum_univ_two] at h0 h1 h01 ⊢
  linear_combination (x 0)^2 * h0 + (x 1)^2 * h1 + 2 * x 0 * x 1 * h01

noncomputable def motionOfMatrix (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) (t : Coordinates) : Plane ≃ᵢ Plane := by
  let f : Plane →ₗ[ℝ] Plane := Matrix.toEuclideanLin A
  let g : Plane →ₗ[ℝ] Plane := Matrix.toEuclideanLin A.transpose
  have hgf : g.comp f = LinearMap.id := by
    dsimp [g, f]
    rw [← Matrix.toLpLin_mul_same, orthogonal_transpose_mul A hA, Matrix.toLpLin_one]
  have hfg : f.comp g = LinearMap.id := by
    dsimp [g, f]
    rw [← Matrix.toLpLin_mul_same,
      mul_eq_one_comm.mp (orthogonal_transpose_mul A hA), Matrix.toLpLin_one]
  have hnorm (x : Plane) : ‖f x‖ = ‖x‖ := by
    have H : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact affine_norm_sq A hA (planeCoordinates x)
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  let e : Plane ≃ₗᵢ[ℝ] Plane :=
    { toLinearEquiv := LinearEquiv.ofLinearMap f g hfg hgf
      norm_map' := hnorm }
  exact e.toIsometryEquiv.trans (IsometryEquiv.addRight (planeCoordinates.symm t))

theorem motionOfMatrix_coordinates (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) (t : Coordinates) (x : Plane) (k : Fin 2) :
    planeCoordinates (motionOfMatrix A hA t x) k = (∑ j, A k j * planeCoordinates x j) + t k :=
  rfl

theorem polygonCongruent_of_affineCongruent {P Q : Set Coordinates}
    (h : AffineCongruent P Q) :
    PolygonCongruent (planeCoordinates ⁻¹' P) (planeCoordinates ⁻¹' Q) := by
  obtain ⟨A, t, hA, rfl⟩ := h
  refine ⟨motionOfMatrix A hA t, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨planeCoordinates x, hx, ?_⟩
    funext k
    exact (motionOfMatrix_coordinates A hA t x k).symm
  · rintro ⟨z, hz, heq⟩
    refine ⟨planeCoordinates.symm z, by simpa using hz, planeCoordinates.injective ?_⟩
    funext k
    simpa [motionOfMatrix_coordinates] using congrFun heq k

theorem motion_matrix (motion : Plane ≃ᵢ Plane) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (t : Coordinates),
      IsOrthogonalMatrix A ∧ ∀ x k, planeCoordinates (motion x) k =
        (∑ j, A k j * planeCoordinates x j) + t k := by
  let e := motion.toRealAffineIsometryEquiv
  let f := e.linearIsometryEquiv
  let A := Matrix.toEuclideanLin.symm f.toLinearEquiv.toLinearMap
  have hAx (x : Plane) (k : Fin 2) :
      f x k = ∑ j, A k j * x j := by
    change (f.toLinearEquiv.toLinearMap x) k = _
    rw [← Matrix.toEuclideanLin.apply_symm_apply f.toLinearEquiv.toLinearMap]
    rfl
  have hsingle (i k : Fin 2) : f (EuclideanSpace.single i 1) k = A k i := by
    rw [hAx]
    simp [mul_ite]
  refine ⟨A, planeCoordinates (motion 0), ?_, ?_⟩
  · intro i j
    have h := f.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_single_left] at h
    simp [dotProduct, hsingle, Fin.sum_univ_two] at h ⊢
    linear_combination h
  · intro x k
    have h := e.map_vadd (0 : Plane) x
    change e (x + 0) = f x + e 0 at h
    rw [add_zero] at h
    change e x k = _ + e 0 k
    rw [h]
    exact congrArg (fun z : ℝ => z + e 0 k) (hAx x k)

theorem affineCongruent_of_polygonCongruent {P Q : Set Coordinates}
    (h : PolygonCongruent (planeCoordinates ⁻¹' P) (planeCoordinates ⁻¹' Q)) :
    AffineCongruent P Q := by
  obtain ⟨motion, hmotion⟩ := h
  obtain ⟨A, t, hA, ht⟩ := motion_matrix motion
  refine ⟨A, t, hA, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h₁ : planeCoordinates.symm x ∈ planeCoordinates ⁻¹' P := by simpa using hx
    have h₂ : motion (planeCoordinates.symm x) ∈ planeCoordinates ⁻¹' Q := by
      rw [← hmotion]
      exact mem_image_of_mem motion h₁
    have heq : planeCoordinates (motion (planeCoordinates.symm x)) =
        fun k => (∑ j, A k j * x j) + t k := by
      funext k
      simpa only [Homeomorph.apply_symm_apply] using ht (planeCoordinates.symm x) k
    change planeCoordinates (motion (planeCoordinates.symm x)) ∈ Q at h₂
    simpa only [heq] using h₂
  · intro hy
    have h₁ : planeCoordinates.symm y ∈ planeCoordinates ⁻¹' Q := by simpa using hy
    rw [← hmotion] at h₁
    obtain ⟨x, hx, heq⟩ := h₁
    refine ⟨planeCoordinates x, hx, ?_⟩
    funext k
    change (∑ j, A k j * planeCoordinates x j) + t k = y k
    rw [← ht x k, heq, Homeomorph.apply_symm_apply]

def triangleUV : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

def triangleMap (a b c : Coordinates) (z : ℝ × ℝ) : Coordinates :=
  fun k => a k + (b k - a k) * z.1 + (c k - a k) * z.2

noncomputable def triangleInverse (a b c x : Coordinates) : ℝ × ℝ :=
  (doubledSignedArea a x c / doubledSignedArea a b c,
    doubledSignedArea a b x / doubledSignedArea a b c)

theorem triangleMap_continuous (a b c : Coordinates) : Continuous (triangleMap a b c) := by
  apply continuous_pi
  intro k
  unfold triangleMap
  fun_prop

theorem doubledSignedArea_continuous {X : Type*} [TopologicalSpace X]
    (a b c : X → Coordinates) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) : Continuous (fun x => doubledSignedArea (a x) (b x) (c x)) := by
  unfold doubledSignedArea
  fun_prop

theorem triangleInverse_continuous {X : Type*} [TopologicalSpace X]
    (a b c x : X → Coordinates) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hx : Continuous x)
    (hd : ∀ z, doubledSignedArea (a z) (b z) (c z) ≠ 0) :
    Continuous (fun z => triangleInverse (a z) (b z) (c z) (x z)) := by
  exact ((doubledSignedArea_continuous a x c ha hx hc).div
    (doubledSignedArea_continuous a b c ha hb hc) hd).prodMk
    ((doubledSignedArea_continuous a b x ha hb hx).div
      (doubledSignedArea_continuous a b c ha hb hc) hd)

noncomputable def triangleHomeomorph (a b c : Coordinates)
    (hd : doubledSignedArea a b c ≠ 0) : (ℝ × ℝ) ≃ₜ Coordinates where
  toFun := triangleMap a b c
  invFun := triangleInverse a b c
  left_inv := by
    intro z
    apply Prod.ext
    all_goals
      dsimp [triangleInverse, triangleMap]
      field_simp [hd]
      simp only [doubledSignedArea, triangleMap]
      ring
  right_inv := by
    intro x
    funext k
    fin_cases k <;> dsimp [triangleMap, triangleInverse]
    all_goals
      field_simp [hd]
      simp only [doubledSignedArea]
      ring
  continuous_toFun := triangleMap_continuous a b c
  continuous_invFun := triangleInverse_continuous _ _ _ _
    continuous_const continuous_const continuous_const continuous_id (fun _ => hd)

theorem interior_triangleUV :
    interior triangleUV = {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < 1} := by
  let sumChart : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun z => (z.1 + z.2, z.2)
      invFun := fun z => (z.1 - z.2, z.2)
      left_inv := fun z => Prod.ext (add_sub_cancel_right z.1 z.2) rfl
      right_inv := fun z => Prod.ext (sub_add_cancel z.1 z.2) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hopen : IsOpenMap (fun z : ℝ × ℝ => z.1 + z.2) :=
    isOpenMap_fst.comp sumChart.isOpenMap
  have hUV : triangleUV = ((Prod.fst ⁻¹' Ici 0 ∩ Prod.snd ⁻¹' Ici 0) ∩
      (fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Iic 1) := by
    ext z
    simp [triangleUV, and_assoc]
  rw [hUV, interior_inter, interior_inter,
    ← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst,
    ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd,
    ← hopen.preimage_interior_eq_interior_preimage (by fun_prop),
    interior_Ici, interior_Iic]
  ext z
  simp [and_assoc]

theorem faceHull_eq_triangle {m : ℕ} (p : Fin m → Coordinates)
    {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    FaceHull p {i, j, k} = triangleMap (p i) (p j) (p k) '' triangleUV := by
  classical
  have sum3 (w : Fin m → ℝ) (hw : ∀ l, l ∉ ({i, j, k} : Finset (Fin m)) → w l = 0) :
      ∑ l, w l = w i + w j + w k := by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j, k}) (fun l _ hl => hw l hl)]
    simp [hij, hik, hjk, add_assoc]
  have sum3mul (w : Fin m → ℝ) (hw : ∀ l, l ∉ ({i, j, k} : Finset (Fin m)) → w l = 0)
      (u : Fin 2) :
      ∑ l, w l * p l u = w i * p i u + w j * p j u + w k * p k u :=
    sum3 _ (fun l hl => by simp [hw l hl])
  ext x
  constructor
  · rintro ⟨w, hn, hz, hs, he⟩
    rw [sum3 w hz] at hs
    refine ⟨(w j, w k), ⟨hn j, hn k, by linarith [hn i]⟩, ?_⟩
    funext u
    rw [he u, sum3mul w hz u]
    have hi : w i = 1 - w j - w k := by linarith
    rw [hi]
    dsimp [triangleMap]
    ring
  · rintro ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩
    let w : Fin m → ℝ := fun l => if l = i then 1 - u - v else if l = j then u else
      if l = k then v else 0
    have hw (l : Fin m) (hl : l ∉ ({i, j, k} : Finset (Fin m))) : w l = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [w, hl.1, hl.2.1, hl.2.2]
    have hi : w i = 1 - u - v := by simp [w]
    have hj : w j = u := by simp [w, Ne.symm hij]
    have hk : w k = v := by simp [w, Ne.symm hik, Ne.symm hjk]
    refine ⟨w, ?_, hw, ?_, ?_⟩
    · intro l
      dsimp [w]
      split_ifs
      · change u + v ≤ 1 at huv
        linarith
      · exact hu
      · exact hv
      · rfl
    · rw [sum3 w hw, hi, hj, hk]
      ring
    · intro l
      rw [sum3mul w hw l, hi, hj, hk]
      dsimp [triangleMap]
      ring

theorem isOpen_mem_interior_triangle {X : Type*} [TopologicalSpace X] {m : ℕ}
    (p : X → Fin m → Coordinates) (x : X → Coordinates)
    (hp : Continuous p) (hx : Continuous x) {i j k : Fin m}
    (hd : ∀ z, doubledSignedArea (p z i) (p z j) (p z k) ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsOpen {z : X | x z ∈ interior (FaceHull (p z) {i, j, k})} := by
  have hpost (z : X) :
      x z ∈ interior (FaceHull (p z) {i, j, k}) ↔
      triangleInverse (p z i) (p z j) (p z k) (x z) ∈ interior triangleUV := by
    rw [faceHull_eq_triangle _ hij hik hjk]
    let e := triangleHomeomorph (p z i) (p z j) (p z k) (hd z)
    change x z ∈ interior (e '' triangleUV) ↔ e.symm (x z) ∈ interior triangleUV
    rw [← e.image_interior, ← Homeomorph.preimage_symm]
    rfl
  have heq : {z : X | x z ∈ interior (FaceHull (p z) {i, j, k})} =
      (fun z => triangleInverse (p z i) (p z j) (p z k) (x z)) ⁻¹' interior triangleUV := by
    ext z
    exact hpost z
  rw [heq]
  exact isOpen_interior.preimage (triangleInverse_continuous _ _ _ _
    ((continuous_apply i).comp hp) ((continuous_apply j).comp hp)
    ((continuous_apply k).comp hp) hx hd)

theorem isOpen_mem_interior_triangle_local {X : Type*} [TopologicalSpace X] {m : ℕ}
    (p : X → Fin m → Coordinates) (x : X → Coordinates)
    (hp : Continuous p) (hx : Continuous x) {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsOpen {z : X | doubledSignedArea (p z i) (p z j) (p z k) ≠ 0 ∧
      x z ∈ interior (FaceHull (p z) {i, j, k})} := by
  let V : Set X := {z | doubledSignedArea (p z i) (p z j) (p z k) ≠ 0}
  have hV : IsOpen V := (isClosed_eq (doubledSignedArea_continuous _ _ _
    ((continuous_apply i).comp hp) ((continuous_apply j).comp hp) ((continuous_apply k).comp hp))
    continuous_const).isOpen_compl
  have ho := isOpen_mem_interior_triangle (p ∘ (Subtype.val : V → X)) (x ∘ Subtype.val)
    (hp.comp continuous_subtype_val) (hx.comp continuous_subtype_val)
    (fun z => z.property) hij hik hjk
  convert hV.isOpenMap_subtype_val _ ho using 1
  ext z
  constructor
  · rintro ⟨hd, hm⟩
    exact ⟨⟨z, hd⟩, hm, rfl⟩
  · rintro ⟨⟨z, hd⟩, hm, rfl⟩
    exact ⟨hd, hm⟩

theorem isClosed_faceHull {m : ℕ} (p : Fin m → Coordinates) (f : Finset (Fin m)) :
    IsClosed (FaceHull p f) :=
  isClosed_mem_faceHull (fun _ => p) id continuous_const continuous_id f

theorem exists_in_face_interiors {mesh mesh' : Mesh}
    (p : Fin mesh.vertexCount → Coordinates) (q : Fin mesh'.vertexCount → Coordinates)
    (h : ¬ Disjoint (interior (MeshRegion mesh p)) (interior (MeshRegion mesh' q))) :
    ∃ f ∈ mesh.faces, ∃ g ∈ mesh'.faces, ∃ x : Coordinates,
      x ∈ interior (FaceHull p f) ∧ x ∈ interior (FaceHull q g) := by
  have hd (m : Mesh) (v : Fin m.vertexCount → Coordinates) :
      Dense (⋂ f ∈ m.faces, (frontier (FaceHull v f))ᶜ) := by
    exact dense_biInter_of_isOpen (S := (↑m.faces : Set (Finset (Fin m.vertexCount))))
      (fun _ _ => isClosed_frontier.isOpen_compl) m.faces.finite_toSet.countable
      (fun f _ => interior_eq_empty_iff_dense_compl.mp (interior_frontier (isClosed_faceHull v f)))
  let O := interior (MeshRegion mesh p) ∩ interior (MeshRegion mesh' q)
  have hopen : IsOpen O := isOpen_interior.inter isOpen_interior
  have hnonempty : O.Nonempty := not_disjoint_iff_nonempty_inter.mp h
  have hd' := (hd mesh p).inter_of_isOpen_left (hd mesh' q)
    (isOpen_biInter_finset fun _ _ => isClosed_frontier.isOpen_compl)
  obtain ⟨x, ⟨hxp, hxq⟩, ⟨hp', hq'⟩⟩ := hd'.inter_open_nonempty O hopen hnonempty
  have hxpi := interior_subset hxp
  have hxqi := interior_subset hxq
  obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hxpi
  obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp hxqi
  refine ⟨f, hf, g, hg, x, ?_, ?_⟩
  · have hn := mem_iInter₂.mp hp' f hf
    exact (by
      by_contra hn'
      exact hn ⟨subset_closure hxf, hn'⟩)
  · have hn := mem_iInter₂.mp hq' g hg
    exact (by
      by_contra hn'
      exact hn ⟨subset_closure hxg, hn'⟩)

theorem isClosed_disjoint_meshRegion {X : Type*} [TopologicalSpace X] {mesh mesh' : Mesh}
    (p : X → Fin mesh.vertexCount → Coordinates) (q : X → Fin mesh'.vertexCount → Coordinates)
    (hp : Continuous p) (hq : Continuous q)
    (hmesh : ∀ z, ∀ f ∈ mesh.faces, ∃ i j k, f = {i, j, k} ∧
      doubledSignedArea (p z i) (p z j) (p z k) ≠ 0)
    (hmesh' : ∀ z, ∀ f ∈ mesh'.faces, ∃ i j k, f = {i, j, k} ∧
      doubledSignedArea (q z i) (q z j) (q z k) ≠ 0) :
    IsClosed {z : X | Disjoint (interior (MeshRegion mesh (p z)))
      (interior (MeshRegion mesh' (q z)))} := by
  classical
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨f, hf, g, hg, x, hxf, hxg⟩ := exists_in_face_interiors (p z) (q z) hz
  obtain ⟨i, j, k, rfl, hdet⟩ := hmesh z f hf
  obtain ⟨i', j', k', rfl, hdet'⟩ := hmesh' z g hg
  have distinct {a b c : Coordinates} (hd : doubledSignedArea a b c ≠ 0) :
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    refine ⟨fun h => hd ?_, fun h => hd ?_, fun h => hd ?_⟩
    all_goals
      subst_vars
      simp [doubledSignedArea] <;> ring
  obtain ⟨hij, hik, hjk⟩ := distinct hdet
  obtain ⟨hij', hik', hjk'⟩ := distinct hdet'
  have O₁ := isOpen_mem_interior_triangle_local p (fun _ => x) hp continuous_const
    (fun h => hij (congrArg (p z) h)) (fun h => hik (congrArg (p z) h))
    (fun h => hjk (congrArg (p z) h))
  have O₂ := isOpen_mem_interior_triangle_local q (fun _ => x) hq continuous_const
    (fun h => hij' (congrArg (q z) h)) (fun h => hik' (congrArg (q z) h))
    (fun h => hjk' (congrArg (q z) h))
  refine Filter.mem_of_superset ((O₁.inter O₂).mem_nhds ⟨⟨hdet, hxf⟩, ⟨hdet', hxg⟩⟩) ?_
  rintro w ⟨⟨_, hw⟩, ⟨_, hw'⟩⟩
  apply not_disjoint_iff_nonempty_inter.mpr
  have hsub : FaceHull (p w) {i, j, k} ⊆ MeshRegion mesh (p w) :=
    fun a ha => mem_iUnion₂.mpr ⟨_, hf, ha⟩
  have hsub' : FaceHull (q w) {i', j', k'} ⊆ MeshRegion mesh' (q w) :=
    fun a ha => mem_iUnion₂.mpr ⟨_, hg, ha⟩
  exact ⟨x, interior_mono hsub hw, interior_mono hsub' hw'⟩

theorem orthogonal_det_ne_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsOrthogonalMatrix A) :
    A.det ≠ 0 := by
  have h := congrArg Matrix.det (orthogonal_transpose_mul A hA)
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  intro hz
  simp [hz] at h

def placePoint (A : Matrix (Fin 2) (Fin 2) ℝ) (t x : Coordinates) : Coordinates :=
  fun k => (∑ j, A k j * x j) + t k

theorem placePoint_continuous {X : Type*} [TopologicalSpace X]
    (A : X → Matrix (Fin 2) (Fin 2) ℝ) (t x : X → Coordinates)
    (hA : Continuous A) (ht : Continuous t) (hx : Continuous x) :
    Continuous (fun z => placePoint (A z) (t z) (x z)) := by
  apply continuous_pi
  intro k
  exact (continuous_finsetSum _ fun j _ =>
    ((continuous_apply_apply k j).comp hA).mul ((continuous_apply j).comp hx)).add
    ((continuous_apply k).comp ht)

theorem doubledSignedArea_placePoint (A : Matrix (Fin 2) (Fin 2) ℝ)
    (t a b c : Coordinates) :
    doubledSignedArea (placePoint A t a) (placePoint A t b) (placePoint A t c) =
      A.det * doubledSignedArea a b c := by
  simp [doubledSignedArea, placePoint, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem placed_mesh_faces {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (h : MeshEmbedding mesh p) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) (t : Coordinates) :
    ∀ f ∈ mesh.faces, ∃ i j k, f = {i, j, k} ∧
      doubledSignedArea (placePoint A t (p i)) (placePoint A t (p j))
        (placePoint A t (p k)) ≠ 0 := by
  intro f hf
  obtain ⟨i, j, k, hijk, hd⟩ := h.2.1 f hf
  refine ⟨i, j, k, hijk, ?_⟩
  rw [doubledSignedArea_placePoint]
  exact mul_ne_zero (orthogonal_det_ne_zero A hA) hd

theorem translation_close {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    {B : ℝ} (hB : 0 ≤ B) (hverts : ∀ i, SquaredDistance (p i) 0 ≤ B ^ 2)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsOrthogonalMatrix A) {t x : Coordinates}
    (h : x ∈ AffineCopy A t (MeshRegion mesh p)) (k : Fin 2) : |x k - t k| ≤ B := by
  rw [image_meshRegion] at h
  obtain ⟨f, _, hxf⟩ := mem_iUnion₂.mp h
  obtain ⟨w, hn, _, hs, hx⟩ := hxf
  have hvertex (i : Fin mesh.vertexCount) : |∑ j, A k j * p i j| ≤ B := by
    have hu := Finset.single_le_sum (f := fun l => (∑ j, A l j * p i j) ^ 2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ k)
    rw [affine_norm_sq A hA] at hu
    have hv := hverts i
    simp only [SquaredDistance, Pi.zero_apply, sub_zero] at hv
    have habs : 0 ≤ |∑ j, A k j * p i j| := abs_nonneg _
    have hsquare := sq_abs (∑ j, A k j * p i j)
    nlinarith
  have heq : x k - t k = ∑ i, w i * ∑ j, A k j * p i j := by
    rw [hx k]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul, add_sub_cancel_right]
  rw [heq]
  calc
    _ ≤ ∑ i, |w i * ∑ j, A k j * p i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * B := Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (hn i)]
      exact mul_le_mul_of_nonneg_left (hvertex i) (hn i)
    _ = B := by rw [← Finset.sum_mul, hs, one_mul]

abbrev Orthogonal2 := {A : Matrix (Fin 2) (Fin 2) ℝ // IsOrthogonalMatrix A}

abbrev Placement (n : ℕ) := Fin n × (Orthogonal2 × Coordinates)

theorem isCompact_orthogonal :
    IsCompact {A : Matrix (Fin 2) (Fin 2) ℝ | IsOrthogonalMatrix A} := by
  let B : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    {A | ∀ i j, A i j ∈ Icc (-1 : ℝ) 1}
  have hc : IsCompact B := isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
    isCompact_Icc
  apply hc.of_isClosed_subset
  · have eqO : {A : Matrix (Fin 2) (Fin 2) ℝ | IsOrthogonalMatrix A} =
        ⋂ i, ⋂ j, {A | (∑ k, A k i * A k j) = if i = j then 1 else 0} := by
      ext A
      simp [IsOrthogonalMatrix]
    rw [eqO]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_finsetSum _ fun k _ =>
        (continuous_apply_apply k i).mul (continuous_apply_apply k j)) continuous_const
  · intro A hA i j
    exact abs_le.mp (orthogonal_entry_bound A hA i j)

instance : CompactSpace Orthogonal2 := isCompact_iff_compactSpace.mp isCompact_orthogonal

def placementRegion {n : ℕ} {code : PatchCode n} (p : Parameters code)
    (d : Placement n) : Set Coordinates :=
  AffineCopy d.2.1.val d.2.2 (MeshRegion (code.mesh d.1) (p d.1))

theorem isClosed_by_finite_label {X L : Type*} [TopologicalSpace X] [TopologicalSpace L]
    [T1Space L] [Finite L] (label : X → L) (hl : Continuous label)
    (U : L → Set X) (hU : ∀ l, IsClosed (U l)) :
    IsClosed {z : X | z ∈ U (label z)} := by
  have heq : {z : X | z ∈ U (label z)} = ⋃ l, ({z | label z = l} ∩ U l) := by
    ext z
    simp
  rw [heq]
  exact isClosed_iUnion_of_finite fun l => (isClosed_eq hl continuous_const).inter (hU l)

theorem isClosed_placement_cover {n : ℕ} {code : PatchCode n}
    (x : Coordinates) :
    IsClosed {z : Parameters code × Placement n | x ∈ placementRegion z.1 z.2} := by
  let U (v : Fin n) : Set (Parameters code × Placement n) := {z |
    x ∈ AffineCopy z.2.2.1.val z.2.2.2 (MeshRegion (code.mesh v) (z.1 v))}
  apply isClosed_by_finite_label (fun z => z.2.1) continuous_snd.fst U
  intro v
  have heq : U v = {z | x ∈ MeshRegion (code.mesh v)
      (fun i => placePoint z.2.2.1.val z.2.2.2 (z.1 v i))} := by
    ext z
    change x ∈ AffineCopy _ _ _ ↔ _
    rw [image_meshRegion]
    rfl
  rw [heq]
  refine isClosed_mem_meshRegion _ _ (continuous_pi fun i => ?_) continuous_const
  exact placePoint_continuous _ _ _ (continuous_subtype_val.comp continuous_snd.snd.fst)
    continuous_snd.snd.snd ((continuous_apply i).comp ((continuous_apply v).comp continuous_fst))

theorem isClosed_placement_disjoint {n : ℕ} {code : PatchCode n} {X : Type*}
    [TopologicalSpace X] (p : X → Parameters code) (hp : Continuous p)
    (hmesh : ∀ z v, MeshEmbedding (code.mesh v) (p z v))
    (d e : X → Placement n) (hd : Continuous d) (he : Continuous e) :
    IsClosed {z | Disjoint (interior (placementRegion (p z) (d z)))
      (interior (placementRegion (p z) (e z)))} := by
  let U (v w : Fin n) : Set X := {z | Disjoint
    (interior (AffineCopy (d z).2.1.val (d z).2.2 (MeshRegion (code.mesh v) (p z v))))
    (interior (AffineCopy (e z).2.1.val (e z).2.2 (MeshRegion (code.mesh w) (p z w))))}
  apply isClosed_by_finite_label (fun z => ((d z).1, (e z).1)) (hd.fst.prodMk he.fst)
    (fun vw => U vw.1 vw.2)
  rintro ⟨v, w⟩
  have heq : U v w = {z | Disjoint
      (interior (MeshRegion (code.mesh v) (fun i => placePoint (d z).2.1.val (d z).2.2 (p z v i))))
      (interior (MeshRegion (code.mesh w) (fun i => placePoint (e z).2.1.val (e z).2.2 (p z w i))))} := by
    ext z
    change Disjoint
      (interior (AffineCopy (d z).2.1.val (d z).2.2 (MeshRegion (code.mesh v) (p z v))))
      (interior (AffineCopy (e z).2.1.val (e z).2.2 (MeshRegion (code.mesh w) (p z w)))) ↔ _
    rw [image_meshRegion, image_meshRegion]
    rfl
  rw [heq]
  refine isClosed_disjoint_meshRegion _ _ (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
    (fun z => placed_mesh_faces (hmesh z v) _ (d z).2.1.property _) (fun z =>
      placed_mesh_faces (hmesh z w) _ (e z).2.1.property _)
  · exact placePoint_continuous _ _ _ (continuous_subtype_val.comp hd.snd.fst)
      hd.snd.snd ((continuous_apply i).comp ((continuous_apply v).comp hp))
  · exact placePoint_continuous _ _ _ (continuous_subtype_val.comp he.snd.fst)
      he.snd.snd ((continuous_apply i).comp ((continuous_apply w).comp hp))

theorem patch_select {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} {r : ℕ} (h : HasPatch code p S r) :
    ∃ d : {x : Coordinates // ∀ k, |x k| ≤ (r : ℝ)} → Placement n,
      (∀ x, (d x).1 ∈ S ∧ x.val ∈ placementRegion p (d x)) ∧
      ∀ x y, d x = d y ∨
        Disjoint (interior (placementRegion p (d x))) (interior (placementRegion p (d y))) := by
  classical
  obtain ⟨m, kind, A, t, _, hkind, hd, hc⟩ := h
  let pick (x : {x : Coordinates // ∀ k, |x k| ≤ (r : ℝ)}) := (hc x.val x.property).choose
  let d x : Placement n := (kind (pick x), ⟨A (pick x), (hkind (pick x)).2.1⟩, t (pick x))
  refine ⟨d, fun x => ⟨(hkind (pick x)).1, (hc x.val x.property).choose_spec⟩, ?_⟩
  intro x y
  by_cases hxy : pick x = pick y
  · left
    simp only [d, hxy]
  · right
    simpa only [coordinateInterior_eq, d, placementRegion] using hd (pick x) (pick y) hxy

theorem tiles_of_placements {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} (d : Coordinates → Placement n)
    (hs : ∀ x, (d x).1 ∈ S) (hx : ∀ x, x ∈ placementRegion p (d x))
    (hd : ∀ x y, d x = d y ∨
      Disjoint (interior (placementRegion p (d x))) (interior (placementRegion p (d y)))) :
    Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) S := by
  let Q (x : Coordinates) : Set Plane := planeCoordinates ⁻¹' placementRegion p (d x)
  refine ⟨range Q, ?_, ?_, ?_⟩
  · apply eq_univ_of_forall
    intro x
    exact mem_iUnion₂.mpr ⟨Q (planeCoordinates x), mem_range_self _, hx (planeCoordinates x)⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rcases hd x y with heq | hd'
    · exact False.elim (hxy (congrArg (fun a => planeCoordinates ⁻¹' placementRegion p a) heq))
    · dsimp [Q]
      rw [← planeCoordinates.preimage_interior, ← planeCoordinates.preimage_interior]
      exact hd'.preimage planeCoordinates
  · rintro _ ⟨x, rfl⟩
    refine ⟨(d x).1, hs x, polygonCongruent_of_affineCongruent ?_⟩
    exact ⟨(d x).2.1.val, (d x).2.2, (d x).2.1.property, rfl⟩

theorem simultaneous_tilings {n : ℕ} (code : PatchCode n)
    (edges : Finset (Finset (Fin n))) (K : Set (Parameters code))
    (hK : IsCompact K) (hmesh : ∀ p ∈ K, ∀ v, MeshEmbedding (code.mesh v) (p v))
    (hverts : ∀ p ∈ K, ∀ v i, SquaredDistance (p v i) 0 ≤ (code.radiusBound : ℝ) ^ 2)
    (hpatch : ∀ r : ℕ, 0 < r → ∃ p ∈ K, ∀ E ∈ edges, HasPatch code p E r) :
    ∃ p ∈ K, ∀ E ∈ edges,
      Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) E := by
  classical
  let I := {E : Finset (Fin n) // E ∈ edges} × Coordinates
  let B : ℝ := code.radiusBound
  have hB : 0 ≤ B := Nat.cast_nonneg _
  let F (i : I) : Set (Placement n) := {v | v ∈ i.1.val} ×ˢ
    (univ ×ˢ {t | ∀ k, t k ∈ Icc (i.2 k - B) (i.2 k + B)})
  have hF (i : I) : IsCompact (F i) :=
    (Set.toFinite _).isCompact.prod (isCompact_univ.prod
      (isCompact_pi_infinite fun _ => isCompact_Icc))
  have hFn (i : I) : (F i).Nonempty := by
    obtain ⟨p, _, hp⟩ := hpatch 1 (by decide)
    obtain ⟨d, hd, _⟩ := patch_select (hp i.1.val i.1.property)
    let zero : {x : Coordinates // ∀ k, |x k| ≤ ((1 : ℕ) : ℝ)} :=
      ⟨0, by simp⟩
    refine ⟨((d zero).1, (d zero).2.1, i.2), (hd zero).1, mem_univ _, ?_⟩
    intro k
    exact ⟨sub_le_self _ hB, le_add_of_nonneg_right hB⟩
  let R (i j : I) : Set (K × Placement n × Placement n) := {z |
    i.2 ∈ placementRegion z.1.val z.2.1 ∧ j.2 ∈ placementRegion z.1.val z.2.2 ∧
    (i.1 = j.1 → z.2.1 = z.2.2 ∨
      Disjoint (interior (placementRegion z.1.val z.2.1))
        (interior (placementRegion z.1.val z.2.2)))}
  have hR (i j : I) : IsClosed (R i j) := by
    let T := K × Placement n × Placement n
    have hc₁ : IsClosed {z : T | i.2 ∈ placementRegion z.1.val z.2.1} :=
      (isClosed_placement_cover (code := code) i.2).preimage
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.fst)
    have hc₂ : IsClosed {z : T | j.2 ∈ placementRegion z.1.val z.2.2} :=
      (isClosed_placement_cover (code := code) j.2).preimage
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.snd)
    have hcomp : IsClosed {z : T | z.2.1 = z.2.2 ∨
        Disjoint (interior (placementRegion z.1.val z.2.1))
          (interior (placementRegion z.1.val z.2.2))} :=
      (isClosed_eq continuous_snd.fst continuous_snd.snd).union
        (isClosed_placement_disjoint (fun z : T => z.1.val)
          (continuous_subtype_val.comp continuous_fst)
          (fun z v => hmesh z.1.val z.1.property v)
          (fun z => z.2.1) (fun z => z.2.2) continuous_snd.fst continuous_snd.snd)
    by_cases h : i.1 = j.1
    · convert hc₁.inter (hc₂.inter hcomp) using 1
      ext z
      simp only [R, Set.mem_inter_iff]
      dsimp
      simp [h]
      rfl
    · convert hc₁.inter hc₂ using 1
      ext z
      simp only [R, Set.mem_inter_iff]
      dsimp
      simp [h]
      rfl
  have hfin (J : Finset I) : ∃ p ∈ (univ : Set K), ∃ d : I → Placement n,
      (∀ i ∈ J, d i ∈ F i) ∧ ∀ i ∈ J, ∀ j ∈ J, (p, d i, d j) ∈ R i j := by
    let b (i : I) := max ⌈|i.2 0|⌉₊ ⌈|i.2 1|⌉₊
    let r := J.sup b + 1
    have hpoint (i : I) (hi : i ∈ J) (k : Fin 2) : |i.2 k| ≤ (r : ℝ) := by
      have hb : b i ≤ r := (Finset.le_sup (f := b) hi).trans (Nat.le_succ _)
      have hk : ⌈|i.2 k|⌉₊ ≤ b i := by
        fin_cases k
        · exact le_max_left _ _
        · exact le_max_right _ _
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (hk.trans hb))
    obtain ⟨p, hp, hall⟩ := hpatch r (Nat.succ_pos _)
    have chooseOn (E : {E : Finset (Fin n) // E ∈ edges}) :=
      patch_select (hall E.val E.property)
    choose d hcov hpairs using chooseOn
    let e (i : I) : Placement n :=
      if hi : i ∈ J then d i.1 ⟨i.2, hpoint i hi⟩ else (hFn i).choose
    have he (i : I) (hi : i ∈ J) : e i = d i.1 ⟨i.2, hpoint i hi⟩ := dif_pos hi
    have hcov' (i : I) (hi : i ∈ J) : (e i).1 ∈ i.1.val ∧ i.2 ∈ placementRegion p (e i) := by
      rw [he i hi]
      exact hcov i.1 ⟨i.2, hpoint i hi⟩
    refine ⟨⟨p, hp⟩, mem_univ _, e, ?_, ?_⟩
    · intro i hi
      have hv := hcov' i hi
      refine ⟨hv.1, mem_univ _, fun k => ?_⟩
      have ht := translation_close hB (hverts p hp (e i).1) (e i).2.1.property hv.2 k
      exact ⟨by linarith [(abs_le.mp ht).2], by linarith [(abs_le.mp ht).1]⟩
    · intro i hi j hj
      refine ⟨(hcov' i hi).2, (hcov' j hj).2, ?_⟩
      intro hij
      rw [he i hi, he j hj]
      exact hij ▸ hpairs i.1 ⟨i.2, hpoint i hi⟩ ⟨j.2, hpoint j hj⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨p, _, d, hm, hr⟩ := compact_assignment (univ : Set K) F R
    isCompact_univ hF hFn hR hfin
  refine ⟨p.val, p.property, fun E hE => ?_⟩
  let e : {E : Finset (Fin n) // E ∈ edges} := ⟨E, hE⟩
  exact tiles_of_placements (fun x => d (e, x))
    (fun x => (hm (e, x)).1) (fun x => (hr (e, x) (e, x)).1)
    (fun x y => (hr (e, x) (e, y)).2.2 rfl)

theorem goodCode_has_common_tilings {n : ℕ} (code : PatchCode n)
    (edges : Finset (Finset (Fin n))) (hg : GoodCode code)
    (hpatch : ∀ r : ℕ, 0 < r → ∃ p, InBox code p ∧ ∀ E ∈ edges, HasPatch code p E r) :
    ∃ p, InBox code p ∧ ∀ E ∈ edges,
      Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) E := by
  obtain ⟨_, _, _, _, _, hp⟩ := hg
  exact simultaneous_tilings code edges _ (isCompact_box code)
    (fun p hb => (hp p hb).1) (fun p hb => (hp p hb).2.1) hpatch

theorem not_hasPatch_empty {n : ℕ} (code : PatchCode n) (p : Parameters code) (r : ℕ) :
    ¬ HasPatch code p ∅ r := by
  rintro ⟨m, kind, A, t, _, hk, _, hc⟩
  obtain ⟨i, _⟩ := hc 0 (by simp)
  exact Finset.notMem_empty (kind i) (hk i).1

theorem empty_vertices (edges : Finset (Finset (Fin 0))) :
    IsRealizable edges ↔ PassesFinitePatchCriterion edges := by
  classical
  have hT (U : Finset (Fin 0)) : U = ∅ := by
    ext x
    exact Fin.elim0 x
  have eqe (h : ∅ ∉ edges) : edges = ∅ := by
    ext U
    simp [hT U, h]
  have hclutter : IsClutter (∅ : Finset (Finset (Fin 0))) := by
    simp [IsClutter]
  have isReal : IsRealizable (∅ : Finset (Finset (Fin 0))) := by
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun S => ?_⟩
    rw [hT S]
    simp only [Finset.notMem_empty, false_iff]
    exact fun h => not_tiles_empty _ h.1
  constructor
  · rintro ⟨P, _, _, hE⟩
    have he : ∅ ∉ edges := fun h => not_tiles_empty P ((hE _).mp h).1
    rw [eqe he]
    let code : PatchCode 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, 1, 1, 1⟩
    let p : Parameters code := fun i => i.elim0
    have hp (q : Parameters code) : InBox code q := fun i => i.elim0
    refine ⟨hclutter, code, ?_, ?_, ?_⟩
    · exact ⟨by decide, by decide, by decide, (fun i => i.elim0), ⟨p, hp p⟩,
        fun _ _ => ⟨(fun i => i.elim0), (fun i => i.elim0),
          (fun i => i.elim0), (fun i => i.elim0)⟩⟩
    · intro q hq F hF
      rw [hT F]
      exact not_hasPatch_empty code q _
    · exact fun _ _ => ⟨p, hp p, fun E hE => False.elim (Finset.notMem_empty E hE)⟩
  · intro h
    have hE := eqe h.1.1
    simpa [hE] using isReal

theorem isClosed_hasPatch {n : ℕ} (code : PatchCode n) {X : Type*} [TopologicalSpace X]
    (p : X → Parameters code) (hp : Continuous p)
    (hmesh : ∀ z v, MeshEmbedding (code.mesh v) (p z v))
    (harea : 0 < (code.minArea : ℝ)) (S : Finset (Fin n)) (r : ℕ) :
    IsClosed {z | HasPatch code (p z) S r} := by
  classical
  let L : ℝ := (r : ℝ) + (code.radiusBound : ℝ)
  let C : ℝ := 4 * ((r : ℝ) + 2 * (code.radiusBound : ℝ)) ^ 2
  let D : Set (Placement n) := {v | v ∈ S} ×ˢ
    (univ ×ˢ {t | ∀ k, t k ∈ Icc (-L) L})
  have hD : IsCompact D := (Set.toFinite _).isCompact.prod (isCompact_univ.prod
    (isCompact_pi_infinite fun _ => isCompact_Icc))
  let mMax := ⌈C / (code.minArea : ℝ)⌉₊
  let W (m : ℕ) : Set (X × (Fin m → D)) := {z |
    (∀ i j, i ≠ j → Disjoint (interior (placementRegion (p z.1) (z.2 i).val))
      (interior (placementRegion (p z.1) (z.2 j).val))) ∧
    ∀ x : Coordinates, (∀ k, |x k| ≤ (r : ℝ)) → ∃ i, x ∈ placementRegion (p z.1) (z.2 i).val}
  have hw (m : ℕ) : IsClosed (W m) := by
    let T := X × (Fin m → D)
    let d (i : Fin m) (z : T) : Placement n := (z.2 i).val
    have hd (i : Fin m) : Continuous (d i) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
    let P (i j : Fin m) : Set T := {z | Disjoint (interior (placementRegion (p z.1) (d i z)))
      (interior (placementRegion (p z.1) (d j z)))}
    let Q (x : Coordinates) (i : Fin m) : Set T := {z | x ∈ placementRegion (p z.1) (d i z)}
    have hP (i j : Fin m) : IsClosed (P i j) :=
      isClosed_placement_disjoint (p ∘ Prod.fst) (hp.comp continuous_fst)
        (fun z v => hmesh z.1 v) (d i) (d j) (hd i) (hd j)
    have hQ (x : Coordinates) (i : Fin m) : IsClosed (Q x i) :=
      (isClosed_placement_cover (code := code) x).preimage ((hp.comp continuous_fst).prodMk (hd i))
    have hW : W m =
        (⋂ i, ⋂ j, ⋂ _ : i ≠ j, P i j) ∩ ⋂ x, ⋂ _ : ∀ k, |x k| ≤ (r : ℝ), ⋃ i, Q x i := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
      rfl
    rw [hW]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => hP i j).inter
      (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iUnion_of_finite fun i => hQ x i)
  let Allowed := {m : Fin (mMax + 1) // (m.val : ℝ) * (code.minArea : ℝ) ≤ C}
  let U (m : Allowed) : Set X := Prod.fst '' W m.val.val
  have hU (m : Allowed) : IsClosed (U m) := by
    let : CompactSpace D := isCompact_iff_compactSpace.mp hD
    exact isClosedMap_fst_of_compactSpace _ (hw m.val.val)
  have heq : {z | HasPatch code (p z) S r} = ⋃ m, U m := by
    ext z
    constructor
    · rintro ⟨m, kind, A, t, hcount, hkind, hdis, hcov⟩
      have hm : m ≤ mMax := Nat.cast_le.mp
        (((le_div_iff₀ harea).mpr hcount).trans (Nat.le_ceil _))
      let a : Allowed := ⟨⟨m, by omega⟩, hcount⟩
      let d (i : Fin m) : D :=
        ⟨(kind i, ⟨A i, (hkind i).2.1⟩, t i), (hkind i).1, mem_univ _,
          fun k => abs_le.mp ((hkind i).2.2 k)⟩
      refine mem_iUnion.mpr ⟨a, (z, d), ⟨?_, ?_⟩, rfl⟩
      · intro i j hij
        simpa only [placementRegion, d, coordinateInterior_eq] using hdis i j hij
      · exact hcov
    · intro hz
      obtain ⟨m, ⟨y, d⟩, ⟨hdis, hcov⟩, rfl⟩ := mem_iUnion.mp hz
      refine ⟨m.val.val, (fun i => (d i).val.1), (fun i => (d i).val.2.1.val),
        (fun i => (d i).val.2.2), m.property, ?_, ?_, hcov⟩
      · intro i
        exact ⟨(d i).property.1, (d i).val.2.1.property,
          fun k => abs_le.mpr ((d i).property.2.2 k)⟩
      · simpa only [coordinateInterior_eq, placementRegion] using hdis
  rw [heq]
  exact isClosed_iUnion_of_finite hU

open MeasureTheory

theorem volume_square (R : ℝ) (hR : 0 ≤ R) :
    volume {x : Coordinates | ∀ k, |x k| ≤ R} = ENNReal.ofReal (4 * R ^ 2) := by
  have heq : {x : Coordinates | ∀ k, |x k| ≤ R} = Icc (fun _ => -R) (fun _ => R) := by
    ext x
    exact ⟨fun h => ⟨fun k => (abs_le.mp (h k)).1, fun k => (abs_le.mp (h k)).2⟩,
      fun h k => abs_le.mpr ⟨h.1 k, h.2 k⟩⟩
  rw [heq, Real.volume_Icc_pi, Fin.prod_univ_two, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

theorem packing_bound {T : Set (Set Coordinates)} (a R : ℝ) (ha : 0 < a) (hR : 0 ≤ R)
    (harea : ∀ Q ∈ T, ENNReal.ofReal a ≤ volume (interior Q))
    (hsub : ∀ Q ∈ T, Q ⊆ {x : Coordinates | ∀ k, |x k| ≤ R})
    (hdis : T.Pairwise fun Q P => Disjoint (interior Q) (interior P)) :
    ∃ hT : T.Finite, (hT.toFinset.card : ℝ) * a ≤ 4 * R ^ 2 := by
  classical
  have hcard (s : Finset (Set Coordinates)) (hs : (s : Set (Set Coordinates)) ⊆ T) :
      (s.card : ℝ) * a ≤ 4 * R ^ 2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    calc
      ENNReal.ofReal ((s.card : ℝ) * a) = ∑ Q ∈ s, ENNReal.ofReal a := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, Finset.sum_const,
          nsmul_eq_mul]
      _ ≤ ∑ Q ∈ s, volume (interior Q) := Finset.sum_le_sum fun Q hQ => harea Q (hs hQ)
      _ = volume (⋃ Q ∈ s, interior Q) := (measure_biUnion_finset
        (fun _ hQ _ hP hne => hdis (hs hQ) (hs hP) hne)
        (fun _ _ => isOpen_interior.measurableSet)).symm
      _ ≤ volume {x : Coordinates | ∀ k, |x k| ≤ R} := measure_mono (by
        intro x hx
        obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp hx
        exact hsub Q (hs hQ) (interior_subset hxQ))
      _ = _ := volume_square R hR
  have hT : T.Finite := by
    by_contra ht
    let N := ⌈4 * R ^ 2 / a⌉₊
    obtain ⟨s, hs, hcardS⟩ := (show T.Infinite from ht).exists_subset_card_eq (N + 1)
    have h := (le_div_iff₀ ha).mpr (hcard s hs)
    rw [hcardS] at h
    have hc := Nat.le_ceil (4 * R ^ 2 / a)
    push_cast at h
    linarith
  exact ⟨hT, hcard hT.toFinset (by simp)⟩

theorem patch_of_cover {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} (r : ℕ)
    (hpositive : 0 < (code.minArea : ℝ))
    (hverts : ∀ v i, SquaredDistance (p v i) 0 ≤ (code.radiusBound : ℝ) ^ 2)
    (harea : ∀ d : Placement n,
      ENNReal.ofReal (code.minArea : ℝ) ≤ volume (interior (placementRegion p d)))
    (T : Set (Set Coordinates))
    (hcover : ∀ x : Coordinates, (∀ k, |x k| ≤ (r : ℝ)) → ∃ Q ∈ T, x ∈ Q)
    (hdis : T.Pairwise fun Q P => Disjoint (interior Q) (interior P))
    (hcopy : ∀ Q ∈ T, ∃ d : Placement n, d.1 ∈ S ∧ placementRegion p d = Q) :
    HasPatch code p S r := by
  classical
  let B : ℝ := code.radiusBound
  have hB : 0 ≤ B := Nat.cast_nonneg _
  let U := {Q ∈ T | ∃ x ∈ Q, ∀ k, |x k| ≤ (r : ℝ)}
  have hcopies (Q : Set Coordinates) (hQ : Q ∈ U) :
      ∃ d : Placement n, d.1 ∈ S ∧ placementRegion p d = Q ∧
        ∀ k, |d.2.2 k| ≤ (r : ℝ) + B := by
    obtain ⟨hQT, x, hxQ, hx⟩ := hQ
    obtain ⟨d, hd, heq⟩ := hcopy Q hQT
    refine ⟨d, hd, heq, fun k => ?_⟩
    rw [← heq] at hxQ
    have hclose := translation_close hB (hverts d.1) d.2.1.property hxQ k
    have hab := abs_add_le (d.2.2 k - x k) (x k)
    rw [sub_add_cancel, abs_sub_comm] at hab
    linarith [hx k]
  have hUarea (Q : Set Coordinates) (hQ : Q ∈ U) :
      ENNReal.ofReal (code.minArea : ℝ) ≤ volume (interior Q) := by
    obtain ⟨d, _, heq, _⟩ := hcopies Q hQ
    rw [← heq]
    exact harea d
  have hUbound (Q : Set Coordinates) (hQ : Q ∈ U) :
      Q ⊆ {x : Coordinates | ∀ k, |x k| ≤ (r : ℝ) + 2 * B} := by
    obtain ⟨d, _, heq, ht⟩ := hcopies Q hQ
    intro x hx k
    rw [← heq] at hx
    have hclose := translation_close hB (hverts d.1) d.2.1.property hx k
    have hab := abs_add_le (x k - d.2.2 k) (d.2.2 k)
    rw [sub_add_cancel] at hab
    linarith [ht k]
  have hUdis : U.Pairwise fun Q P => Disjoint (interior Q) (interior P) :=
    fun _ hQ _ hP hne => hdis hQ.1 hP.1 hne
  obtain ⟨hUfin, hbound⟩ := packing_bound _ _ hpositive
    (by positivity : 0 ≤ (r : ℝ) + 2 * B) hUarea hUbound hUdis
  let s := hUfin.toFinset
  let e := s.equivFin.symm
  have hu (i : Fin s.card) : (e i).val ∈ U := hUfin.mem_toFinset.mp (e i).property
  choose d hd heq ht using (fun i => hcopies (e i).val (hu i))
  refine ⟨s.card, (fun i => (d i).1), (fun i => (d i).2.1.val), (fun i => (d i).2.2),
    hbound, (fun i => ⟨hd i, (d i).2.1.property, ht i⟩), ?_, ?_⟩
  · intro i j hij
    change Disjoint (CoordinateInterior (placementRegion p (d i)))
      (CoordinateInterior (placementRegion p (d j)))
    rw [coordinateInterior_eq, coordinateInterior_eq, heq i, heq j]
    exact hUdis (hu i) (hu j) (fun h => hij (e.injective (Subtype.ext h)))
  · intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := hcover x hx
    let q : s := ⟨Q, hUfin.mem_toFinset.mpr ⟨hQ, x, hxQ, hx⟩⟩
    refine ⟨e.symm q, ?_⟩
    change x ∈ placementRegion p (d (e.symm q))
    rw [heq, Equiv.apply_symm_apply]
    exact hxQ

theorem patch_of_tiling {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} (r : ℕ)
    (hpositive : 0 < (code.minArea : ℝ))
    (hverts : ∀ v i, SquaredDistance (p v i) 0 ≤ (code.radiusBound : ℝ) ^ 2)
    (harea : ∀ d : Placement n,
      ENNReal.ofReal (code.minArea : ℝ) ≤ volume (interior (placementRegion p d)))
    (h : Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) S) :
    HasPatch code p S r := by
  obtain ⟨T, hcov, hdis, hkind⟩ := h
  let f (Q : Set Plane) : Set Coordinates := planeCoordinates.symm ⁻¹' Q
  apply patch_of_cover r hpositive hverts harea (f '' T)
  · intro x _
    have hx : planeCoordinates.symm x ∈ ⋃ Q ∈ T, Q := by rw [hcov]; trivial
    obtain ⟨Q, hQ, hmem⟩ := mem_iUnion₂.mp hx
    exact ⟨f Q, mem_image_of_mem f hQ, hmem⟩
  · rintro _ ⟨Q, hQ, rfl⟩ _ ⟨P, hP, rfl⟩ hne
    have h' := hdis hQ hP (fun heq => hne (congrArg f heq))
    simpa only [f, ← planeCoordinates.symm.preimage_interior] using h'.preimage planeCoordinates.symm
  · rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨i, hi, hcong⟩ := hkind Q hQ
    have hQeq : planeCoordinates ⁻¹' f Q = Q := by
      ext x
      simp [f]
    rw [← hQeq] at hcong
    obtain ⟨A, t, hA, ht⟩ := affineCongruent_of_polygonCongruent hcong
    exact ⟨(i, ⟨A, hA⟩, t), hi, ht⟩

theorem patch_mono_radius {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} {r R : ℕ}
    (hpositive : 0 < (code.minArea : ℝ))
    (hverts : ∀ v i, SquaredDistance (p v i) 0 ≤ (code.radiusBound : ℝ) ^ 2)
    (harea : ∀ d : Placement n,
      ENNReal.ofReal (code.minArea : ℝ) ≤ volume (interior (placementRegion p d)))
    (hr : r ≤ R) (h : HasPatch code p S R) : HasPatch code p S r := by
  obtain ⟨m, kind, A, t, _, hk, hd, hc⟩ := h
  let d (i : Fin m) : Placement n := (kind i, ⟨A i, (hk i).2.1⟩, t i)
  let f (i : Fin m) := placementRegion p (d i)
  apply patch_of_cover r hpositive hverts harea (range f)
  · intro x hx
    obtain ⟨i, hi⟩ := hc x (fun k => (hx k).trans (Nat.cast_le.mpr hr))
    exact ⟨f i, mem_range_self i, hi⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    simpa only [placementRegion, d, f, coordinateInterior_eq] using
      hd i j (fun h => hne (congrArg f h))
  · rintro _ ⟨i, rfl⟩
    exact ⟨d i, (hk i).1, rfl⟩

theorem finite_obstruction {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} (hmesh : ∀ v, MeshEmbedding (code.mesh v) (p v))
    (hverts : ∀ v i, SquaredDistance (p v i) 0 ≤ (code.radiusBound : ℝ) ^ 2)
    (h : ¬ Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) S) :
    ∃ r : ℕ, 0 < r ∧ ¬ HasPatch code p S r := by
  classical
  by_contra! hpatch
  have hex (r : ℕ) (hr : 0 < r) : ∃ q ∈ ({p} : Set (Parameters code)),
      ∀ E ∈ ({S} : Finset (Finset (Fin n))), HasPatch code q E r := by
    refine ⟨p, mem_singleton p, ?_⟩
    intro E hE
    rw [Finset.mem_singleton.mp hE]
    exact hpatch r hr
  obtain ⟨q, hq, ht⟩ := simultaneous_tilings code {S} {p} isCompact_singleton
    (by rintro _ rfl; exact hmesh) (by rintro _ rfl; exact hverts) hex
  have htS := ht S (Finset.mem_singleton_self S)
  rw [mem_singleton_iff.mp hq] at htS
  exact h htS

theorem realizable_of_criterion_of_geometry {n : ℕ} {edges : Finset (Finset (Fin n))}
    (h : PassesFinitePatchCriterion edges)
    (polygon : ∀ (code : PatchCode n) (p : Parameters code), GoodCode code → InBox code p →
      ∀ v, IsPolygon (planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)))
    (area : ∀ (code : PatchCode n) (p : Parameters code), GoodCode code → InBox code p →
      ∀ d : Placement n, ENNReal.ofReal (code.minArea : ℝ) ≤ volume (interior (placementRegion p d))) :
    IsRealizable edges := by
  obtain ⟨hclutter, code, hg, hno, hpatch⟩ := h
  obtain ⟨p, hp, hall⟩ := goodCode_has_common_tilings code edges hg hpatch
  have H := hg.2.2.2.2.2 p hp
  refine ⟨fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v),
    polygon code p hg hp, ?_, ?_⟩
  · intro v w hne hc
    exact H.2.2.2 v w hne (affineCongruent_of_polygonCongruent hc)
  · apply minimal_of_edges hclutter hall
    intro F hF ht
    exact hno p hp F hF
      (patch_of_tiling code.forbiddenRadius (by exact_mod_cast hg.2.1)
        H.2.1 (area code p hg hp) ht)

theorem standard_triangle_area_lower :
    ENNReal.ofReal (1 / 2 : ℝ) ≤ volume (interior triangleUV) := by
  let U := interior triangleUV
  let D : Set (ℝ × ℝ) := {z | z.1 + z.2 = 1}
  let f (z : ℝ × ℝ) := (1, 1) + -z
  let S : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1
  have hf : MeasurePreserving f := (measurePreserving_add_left volume (1, 1)).comp
    (Measure.measurePreserving_neg volume)
  have hD : volume D = 0 := by
    rw [Measure.volume_eq_prod]
    apply Measure.measure_prod_null_of_ae_null
    · exact (isClosed_eq (by fun_prop) continuous_const : IsClosed D).measurableSet
    · filter_upwards with x
      have hsub : Prod.mk x ⁻¹' D ⊆ {1 - x} := by
        intro y hy
        change x + y = 1 at hy
        exact mem_singleton_iff.mpr (by linarith)
      exact measure_mono_null hsub (measure_singleton _)
  have hS : volume S = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    norm_num
  have hcov : S ⊆ (U ∪ f ⁻¹' U) ∪ D := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change 0 < x ∧ x < 1 at hx
    change 0 < y ∧ y < 1 at hy
    rcases lt_trichotomy (x + y) 1 with h | h | h
    · left; left
      simp only [U, interior_triangleUV, mem_ofPred_eq]
      exact ⟨hx.1, hy.1, h⟩
    · right
      exact h
    · left; right
      simp only [mem_preimage, U, interior_triangleUV, mem_ofPred_eq, f, Prod.fst_add,
        Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
      exact ⟨by linarith [hx.2], by linarith [hy.2], by linarith⟩
  have hm : (1 : ℝ≥0∞) ≤ volume U + volume U := by
    calc
      1 = volume S := hS.symm
      _ ≤ volume ((U ∪ f ⁻¹' U) ∪ D) := measure_mono hcov
      _ ≤ volume (U ∪ f ⁻¹' U) + volume D := measure_union_le _ _
      _ ≤ volume U + volume U := by
        rw [hD, add_zero]
        exact (measure_union_le _ _).trans_eq (congrArg (volume U + ·)
          (hf.measure_preimage (isOpen_interior : IsOpen (interior triangleUV)).measurableSet.nullMeasurableSet))
  by_cases htop : volume U = ∞
  · simp [htop, U]
  · have H := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop, htop⟩) hm
    rw [ENNReal.toReal_add htop htop, ENNReal.toReal_one] at H
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (by linarith)

theorem triangle_area_lower (a b c : Coordinates) (hd : doubledSignedArea a b c ≠ 0) :
    ENNReal.ofReal (|doubledSignedArea a b c| / 2) ≤
      volume (triangleMap a b c '' interior triangleUV) := by
  let E : Coordinates ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  let U : Set Coordinates := E ⁻¹' interior triangleUV
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![b 0 - a 0, c 0 - a 0; b 1 - a 1, c 1 - a 1]
  let f (z : Coordinates) := Matrix.toLin' M z + a
  let V := triangleMap a b c '' interior triangleUV
  have hdet : M.det = doubledSignedArea a b c := by
    simp [M, Matrix.det_fin_two, doubledSignedArea, mul_comm]
  have hM : M.det ≠ 0 := hdet ▸ hd
  have hf (z : Coordinates) : f z = triangleMap a b c (E z) := by
    funext k
    fin_cases k <;>
      simp [f, E, M, triangleMap, Matrix.toLin'_apply, Matrix.vecHead, Matrix.vecTail, dotProduct, Fin.sum_univ_two] <;> ring
  have hpre : f ⁻¹' V = U := by
    ext z
    have hi := (triangleHomeomorph a b c hd).injective
    change Function.Injective (triangleMap a b c) at hi
    simp only [mem_preimage, V, U, hf, hi.mem_set_image]
  have hmap : Measure.map f volume = ENNReal.ofReal |M.det⁻¹| • (volume : Measure Coordinates) := by
    have hf' : f = (· + a) ∘ Matrix.toLin' M := rfl
    have hlin : Measurable (Matrix.toLin' M) := (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
    rw [hf', ← Measure.map_map (by fun_prop) hlin, Real.map_matrix_volume_pi_eq_smul_volume_pi hM,
      Measure.map_smul, map_add_right_eq_self]
  have hvol : ENNReal.ofReal |M.det⁻¹| * volume V = volume U := by
    change (ENNReal.ofReal |M.det⁻¹| • (volume : Measure Coordinates)) V = volume U
    rw [← hmap, Measure.map_apply, hpre]
    · exact ((Matrix.toLin' M).continuous_of_finiteDimensional.add continuous_const).measurable
    · exact ((triangleHomeomorph a b c hd).isOpenMap _ isOpen_interior).measurableSet
  have hunit : ENNReal.ofReal |M.det| * ENNReal.ofReal |M.det⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hM]
    norm_num
  have hV : volume V = ENNReal.ofReal |M.det| * volume U := by
    rw [← hvol, ← mul_assoc, hunit, one_mul]
  have hU : volume U = volume (interior triangleUV) :=
    (volume_preserving_finTwoArrow ℝ).measure_preimage (isOpen_interior : IsOpen (interior triangleUV)).measurableSet.nullMeasurableSet
  rw [show |doubledSignedArea a b c| / 2 = |M.det| * (1 / 2) by rw [hdet]; ring,
    ENNReal.ofReal_mul (abs_nonneg _)]
  rw [hV, hU]
  gcongr
  exact standard_triangle_area_lower

theorem goodCode_area {n : ℕ} (code : PatchCode n) (p : Parameters code)
    (hg : GoodCode code) (hp : InBox code p) (d : Placement n) :
    ENNReal.ofReal (code.minArea : ℝ) ≤ volume (interior (placementRegion p d)) := by
  obtain ⟨i, j, k, hf, ha⟩ := (hg.2.2.2.2.2 p hp).2.2.1 d.1
  let q (l : Fin (code.mesh d.1).vertexCount) := placePoint d.2.1.val d.2.2 (p d.1 l)
  have hpos : 0 < (code.minArea : ℝ) := by exact_mod_cast hg.2.1
  have hA := congrArg Matrix.det (orthogonal_transpose_mul d.2.1.val d.2.1.property)
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hA
  have hdet : |d.2.1.val.det| = 1 := by
    nlinarith [sq_abs d.2.1.val.det, abs_nonneg d.2.1.val.det]
  have harea : 2 * (code.minArea : ℝ) ≤ |doubledSignedArea (q i) (q j) (q k)| := by
    dsimp [q]
    rw [doubledSignedArea_placePoint, abs_mul, hdet, one_mul]
    exact ha
  have hd : doubledSignedArea (q i) (q j) (q k) ≠ 0 := by
    intro hz
    simp [hz] at harea
    linarith
  have hij : i ≠ j := by rintro rfl; exact hd (by simp [doubledSignedArea])
  have hik : i ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea])
  have hjk : j ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea]; ring)
  have hsub : FaceHull q {i, j, k} ⊆ MeshRegion (code.mesh d.1) q :=
    fun x hx => mem_iUnion₂.mpr ⟨_, hf, hx⟩
  unfold placementRegion
  rw [image_meshRegion]
  change _ ≤ volume (interior (MeshRegion (code.mesh d.1) q))
  refine le_trans ?_ (measure_mono (interior_mono hsub))
  rw [faceHull_eq_triangle q hij hik hjk]
  have HH := (triangleHomeomorph (q i) (q j) (q k) hd).image_interior triangleUV
  change triangleMap (q i) (q j) (q k) '' interior triangleUV =
    interior (triangleMap (q i) (q j) (q k) '' triangleUV) at HH
  rw [← HH]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (triangle_area_lower _ _ _ hd)

theorem common_obstruction_radius {n : ℕ} (code : PatchCode n) (p : Parameters code)
    (edges : Finset (Finset (Fin n))) (hg : GoodCode code) (hp : InBox code p)
    (hforbidden : ∀ F, IsMaximalForbidden edges F →
      ¬ Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) F) :
    ∃ r : ℕ, 0 < r ∧ ∀ F, IsMaximalForbidden edges F → ¬ HasPatch code p F r := by
  classical
  have H := hg.2.2.2.2.2 p hp
  have hpos : 0 < (code.minArea : ℝ) := by exact_mod_cast hg.2.1
  have Hf (F : {F // IsMaximalForbidden edges F}) :=
    finite_obstruction H.1 H.2.1 (hforbidden F.val F.property)
  choose rF _ hn using Hf
  let r := Finset.univ.sup rF + 1
  refine ⟨r, Nat.succ_pos _, ?_⟩
  intro F hF ht
  let f : {F // IsMaximalForbidden edges F} := ⟨F, hF⟩
  have hle : rF f ≤ r :=
    (Finset.le_sup (f := rF) (Finset.mem_univ f)).trans (Nat.le_succ _)
  exact hn f (patch_mono_radius hpos H.2.1 (goodCode_area code p hg hp) hle ht)

theorem open_obstruction_region {n : ℕ} (code : PatchCode n)
    (edges : Finset (Finset (Fin n))) (hg : GoodCode code) (r : ℕ) :
    IsOpen {p : {p : Parameters code // InBox code p} |
      ∀ F, IsMaximalForbidden edges F → ¬ HasPatch code p.val F r} := by
  classical
  let K := {p : Parameters code // InBox code p}
  have hpos : 0 < (code.minArea : ℝ) := by exact_mod_cast hg.2.1
  let U (F : {F // IsMaximalForbidden edges F}) : Set K :=
    {p : K | HasPatch code p.val F.val r}ᶜ
  have hU (F : {F // IsMaximalForbidden edges F}) : IsOpen (U F) :=
    (isClosed_hasPatch code Subtype.val continuous_subtype_val
      (fun p v => (hg.2.2.2.2.2 p.val p.property).1 v) hpos F.val r).isOpen_compl
  convert isOpen_iInter_of_finite hU using 1
  ext p
  simp [U, K, Set.mem_ofPred_eq]

open Filter Topology

theorem product_neighborhood {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
    (p : ∀ i, A i) (U : Set (∀ i, A i)) (hp : U ∈ 𝓝 p) :
    ∃ V : ∀ i, Set (A i), (∀ i, V i ∈ 𝓝 (p i)) ∧
      ∀ q : ∀ i, A i, (∀ i, q i ∈ V i) → q ∈ U := by
  rw [nhds_pi, Filter.mem_pi'] at hp
  obtain ⟨I, V, hV, hsub⟩ := hp
  exact ⟨V, hV, fun q hq => hsub (fun i _ => hq i)⟩

theorem rational_box_in_neighborhood {n : ℕ} (code : PatchCode n)
    (p : Parameters code) (U : Set (Parameters code)) (hp : U ∈ 𝓝 p) :
    ∃ (lo hi : (v : Fin n) → Fin (code.mesh v).vertexCount → Fin 2 → ℚ),
      (∀ v i k, (lo v i k : ℝ) < p v i k ∧ p v i k < (hi v i k : ℝ)) ∧
      ∀ q : Parameters code, InBox { code with lo := lo, hi := hi } q → q ∈ U := by
  obtain ⟨V, hV, hsub⟩ := product_neighborhood p U hp
  choose W hW hw using (fun v => product_neighborhood (p v) (V v) (hV v))
  choose Z hZ hz using (fun v i => product_neighborhood (p v i) (W v i) (hW v i))
  have small (v : Fin n) (i : Fin (code.mesh v).vertexCount) (k : Fin 2) :
      ∃ lo hi : ℚ, (lo : ℝ) < p v i k ∧ p v i k < (hi : ℝ) ∧
        Icc (lo : ℝ) (hi : ℝ) ⊆ Z v i k := by
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := (nhds_basis_Ioo (p v i k)).mem_iff.mp (hZ v i k)
    obtain ⟨l, hl, hl'⟩ := exists_rat_btwn ha
    obtain ⟨u, hu, hu'⟩ := exists_rat_btwn hb
    exact ⟨l, u, hl', hu, fun y hy => hab ⟨hl.trans_le hy.1, hy.2.trans_lt hu'⟩⟩
  choose lo hi hlow hhigh hsm using small
  exact ⟨lo, hi, fun v i k => ⟨hlow v i k, hhigh v i k⟩,
    fun q hq => hsub q (fun v => hw v (q v) (fun i => hz v i (q v i) (fun k => hsm v i k (hq v i k))))⟩

theorem criterion_of_realizable_of_geometry {n : ℕ} {edges : Finset (Finset (Fin n))}
    (h : IsRealizable edges)
    (geometry : ∀ P : Fin n → Set Plane, (∀ v, IsPolygon (P v)) →
      (∀ v w, v ≠ w → ¬ PolygonCongruent (P v) (P w)) →
      ∃ (code : PatchCode n) (p : Parameters code), GoodCode code ∧
        p ∈ interior {q | InBox code q} ∧
        ∀ v, P v = planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) :
    PassesFinitePatchCriterion edges := by
  classical
  obtain ⟨P, hP, hcong, hE⟩ := h
  obtain ⟨code, p, hg, hpInt, hpEq⟩ := geometry P hP hcong
  have hp := interior_subset hpInt
  have hP' : P = fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v) := funext hpEq
  have hpos : ∀ E ∈ edges, Tiles P E := fun E h => ((hE E).mp h).1
  have hneg : ∀ F, IsMaximalForbidden edges F → ¬ Tiles P F := by
    intro F hF ht
    obtain ⟨E, hEF, hmin⟩ := minimal_subset ht
    exact hF.1 ⟨E, (hE E).mpr hmin, hEF⟩
  rw [hP'] at hpos hneg
  obtain ⟨r, hr, hR⟩ := common_obstruction_radius code p edges hg hp hneg
  let D : Set (Parameters code) := {q | InBox code q}
  let O : Set D := {q | ∀ F, IsMaximalForbidden edges F → ¬ HasPatch code q.val F r}
  have openO : IsOpen O := open_obstruction_region code edges hg r
  obtain ⟨G, hG, hGO⟩ := isOpen_induced_iff.mp openO
  have hpG : p ∈ G := by
    have H : (⟨p, hp⟩ : D) ∈ O := hR
    rw [← hGO] at H
    exact H
  have hG' : G ∩ D ∈ 𝓝 p := inter_mem (hG.mem_nhds hpG) (mem_interior_iff_mem_nhds.mp hpInt)
  obtain ⟨lo, hi, hb', hsub⟩ := rational_box_in_neighborhood code p (G ∩ D) hG'
  let c := { code with lo := lo, hi := hi, forbiddenRadius := r }
  have hb : InBox c p := fun v i k => ⟨(hb' v i k).1.le, (hb' v i k).2.le⟩
  have hc : GoodCode c :=
    ⟨hg.1, hg.2.1, hr, hg.2.2.2.1, ⟨p, hb⟩,
      fun q hq => hg.2.2.2.2.2 q (hsub q hq).2⟩
  refine ⟨clutter_of_minimal hE, c, hc, ?_, ?_⟩
  · intro q hq F hF hpatch
    have H := hsub q hq
    have hqO : (⟨q, H.2⟩ : D) ∈ O := by
      rw [← hGO]
      exact H.1
    exact hqO F hF hpatch
  · intro R _
    refine ⟨p, hb, fun E hE' => ?_⟩
    exact patch_of_tiling R (by exact_mod_cast hg.2.1) (hg.2.2.2.2.2 p hp).2.1
      (goodCode_area code p hg hp) (hpos E hE')

theorem triangleUV_regular : IsCompact triangleUV ∧
    (interior triangleUV).Nonempty ∧ closure (interior triangleUV) = triangleUV := by
  have hc : IsClosed triangleUV := by
    have H₁ : IsClosed {z : ℝ × ℝ | 0 ≤ z.1} := isClosed_le continuous_const continuous_fst
    have H₂ : IsClosed {z : ℝ × ℝ | 0 ≤ z.2} := isClosed_le continuous_const continuous_snd
    have H₃ : IsClosed {z : ℝ × ℝ | z.1 + z.2 ≤ 1} :=
      isClosed_le (continuous_fst.add continuous_snd) continuous_const
    exact H₁.inter (H₂.inter H₃)
  have hn : (interior triangleUV).Nonempty := by
    rw [interior_triangleUV]
    refine ⟨(1 / 4, 1 / 4), ?_⟩
    norm_num
  have conv : Convex ℝ triangleUV := by
    intro x hx y hy a b ha hb hab
    obtain ⟨hx₁, hx₂, hx₃⟩ := hx
    obtain ⟨hy₁, hy₂, hy₃⟩ := hy
    refine ⟨?_, ?_, ?_⟩
    · exact add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hy₁)
    · exact add_nonneg (mul_nonneg ha hx₂) (mul_nonneg hb hy₂)
    change a * x.1 + b * y.1 + (a * x.2 + b * y.2) ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left hx₃ ha, mul_le_mul_of_nonneg_left hy₃ hb]
  refine ⟨?_, hn, (conv.closure_interior_eq_closure_of_nonempty_interior hn).trans hc.closure_eq⟩
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset hc
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩

theorem regular_meshRegion {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (hmesh : MeshEmbedding mesh p) (hfaces : mesh.faces.Nonempty) :
    IsCompact (MeshRegion mesh p) ∧ (interior (MeshRegion mesh p)).Nonempty ∧
      closure (interior (MeshRegion mesh p)) = MeshRegion mesh p := by
  classical
  have hface (f : Finset (Fin mesh.vertexCount)) (hf : f ∈ mesh.faces) :
      IsCompact (FaceHull p f) ∧ (interior (FaceHull p f)).Nonempty ∧
        closure (interior (FaceHull p f)) = FaceHull p f := by
    obtain ⟨i, j, k, rfl, hd⟩ := hmesh.2.1 f hf
    have hij : i ≠ j := by rintro rfl; exact hd (by simp [doubledSignedArea])
    have hik : i ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea])
    have hjk : j ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea]; ring)
    rw [faceHull_eq_triangle p hij hik hjk]
    let e := triangleHomeomorph (p i) (p j) (p k) hd
    change IsCompact (e '' triangleUV) ∧ (interior (e '' triangleUV)).Nonempty ∧
      closure (interior (e '' triangleUV)) = e '' triangleUV
    rw [← e.image_interior, ← e.image_closure, triangleUV_regular.2.2]
    exact ⟨triangleUV_regular.1.image e.continuous, triangleUV_regular.2.1.image e, rfl⟩
  have hc : IsCompact (MeshRegion mesh p) :=
    mesh.faces.isCompact_biUnion fun f hf => (hface f hf).1
  have hsub (f : Finset (Fin mesh.vertexCount)) (hf : f ∈ mesh.faces) :
      FaceHull p f ⊆ MeshRegion mesh p := fun x hx => mem_iUnion₂.mpr ⟨f, hf, hx⟩
  refine ⟨hc, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hfaces
    exact (hface f hf).2.1.mono (interior_mono (hsub f hf))
  · apply Subset.antisymm (closure_minimal interior_subset hc.isClosed)
    intro x hx
    obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
    have hx' : x ∈ closure (interior (FaceHull p f)) := by rwa [(hface f hf).2.2]
    exact closure_mono (interior_mono (hsub f hf)) hx'

theorem mesh_polygon_of_boundary {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (hmesh : MeshEmbedding mesh p) (hfaces : mesh.faces.Nonempty)
    (hboundary : ∃ (boundary : Metric.sphere (0 : Plane) 1 → Plane)
      (m : ℕ) (a b : Fin m → Plane), Continuous boundary ∧ Function.Injective boundary ∧
        range boundary = frontier (planeCoordinates ⁻¹' MeshRegion mesh p) ∧
        frontier (planeCoordinates ⁻¹' MeshRegion mesh p) = ⋃ i, segment ℝ (a i) (b i)) :
    IsPolygon (planeCoordinates ⁻¹' MeshRegion mesh p) := by
  obtain ⟨hc, hn, hr⟩ := regular_meshRegion hmesh hfaces
  let e := planeCoordinates.symm
  have he : e '' MeshRegion mesh p = planeCoordinates ⁻¹' MeshRegion mesh p :=
    congrFun (Homeomorph.image_symm planeCoordinates) _
  refine ⟨?_, ?_, ?_, hboundary⟩
  · rw [← he]
    exact hc.image e.continuous
  · rw [← he, ← e.image_interior]
    exact hn.image e
  · rw [← he, ← e.image_interior, ← e.image_closure, hr]

/-! ## Stability of triangulations and the rational parameter box -/

def faceWeights {m : ℕ} (f : Finset (Fin m)) : Set (Fin m → ℝ) :=
  {w | w ∈ stdSimplex ℝ (Fin m) ∧ ∀ i, i ∉ f → w i = 0}

def barycenter {m : ℕ} (p : Fin m → Coordinates) (w : Fin m → ℝ) : Coordinates :=
  fun k => ∑ i, w i * p i k

theorem mem_faceHull_iff_weights {m : ℕ} {p : Fin m → Coordinates}
    {f : Finset (Fin m)} {x : Coordinates} :
    x ∈ FaceHull p f ↔ ∃ w ∈ faceWeights f, barycenter p w = x := by
  constructor
  · rintro ⟨w, hn, hz, hs, h⟩
    exact ⟨w, ⟨⟨hn, hs⟩, hz⟩, funext fun k => (h k).symm⟩
  · rintro ⟨w, ⟨⟨hn, hs⟩, hz⟩, rfl⟩
    exact ⟨w, hn, hz, hs, fun _ => rfl⟩

theorem faceWeights_mono {m : ℕ} {f g : Finset (Fin m)} (h : f ⊆ g) :
    faceWeights f ⊆ faceWeights g :=
  fun _ hw => ⟨hw.1, fun i hi => hw.2 i (fun hf => hi (h hf))⟩

theorem isCompact_faceWeights {m : ℕ} (f : Finset (Fin m)) : IsCompact (faceWeights f) := by
  have he : faceWeights f = stdSimplex ℝ (Fin m) ∩ ⋂ i, ⋂ _ : i ∉ f, {w | w i = 0} := by
    ext w
    simp [faceWeights]
  rw [he]
  exact (isCompact_stdSimplex ℝ (Fin m)).inter_right
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const)

theorem barycenter_triangleMap {m : ℕ} {p : Fin m → Coordinates} {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {w : Fin m → ℝ}
    (hw : w ∈ faceWeights {i, j, k}) :
    barycenter p w = triangleMap (p i) (p j) (p k) (w j, w k) := by
  have sum3 (z : Fin m → ℝ) (hz : ∀ l, l ∉ ({i, j, k} : Finset (Fin m)) → z l = 0) :
      ∑ l, z l = z i + z j + z k := by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j, k}) (fun l _ hl => hz l hl)]
    simp [hij, hik, hjk, add_assoc]
  have hs := hw.1.2
  rw [sum3 w hw.2] at hs
  funext l
  unfold barycenter
  rw [sum3 _ (fun a ha => by simp [hw.2 a ha])]
  rw [show w i = 1 - w j - w k by linarith]
  dsimp [triangleMap]
  ring

theorem barycenter_injOn_triangle {m : ℕ} (p : Fin m → Coordinates) {i j k : Fin m}
    (h : doubledSignedArea (p i) (p j) (p k) ≠ 0) :
    Set.InjOn (barycenter p) (faceWeights {i, j, k}) := by
  intro u hu v hv huv
  have hij : i ≠ j := by rintro rfl; exact h (by simp [doubledSignedArea])
  have hik : i ≠ k := by rintro rfl; exact h (by simp [doubledSignedArea])
  have hjk : j ≠ k := by rintro rfl; exact h (by simp [doubledSignedArea]; ring)
  have sum3 (w : Fin m → ℝ) (hw : ∀ l, l ∉ ({i, j, k} : Finset (Fin m)) → w l = 0) :
      ∑ l, w l = w i + w j + w k := by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j, k}) (fun l _ hl => hw l hl)]
    simp [hij, hik, hjk, add_assoc]
  rw [barycenter_triangleMap hij hik hjk hu, barycenter_triangleMap hij hik hjk hv] at huv
  have he := (triangleHomeomorph (p i) (p j) (p k) h).injective huv
  have hj := congrArg Prod.fst he
  have hk := congrArg Prod.snd he
  have hsu := hu.1.2
  have hsv := hv.1.2
  rw [sum3 u hu.2] at hsu
  rw [sum3 v hv.2] at hsv
  funext l
  by_cases hli : l = i
  · subst l
    linarith
  by_cases hlj : l = j
  · subst l
    exact hj
  by_cases hlk : l = k
  · subst l
    exact hk
  have hm : l ∉ ({i, j, k} : Finset (Fin m)) := by simp [hli, hlj, hlk]
  rw [hu.2 l hm, hv.2 l hm]

theorem mesh_weights_unique {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (hp : MeshEmbedding mesh p) {f g : Finset (Fin mesh.vertexCount)}
    (hf : f ∈ mesh.faces) (hg : g ∈ mesh.faces)
    {u v : Fin mesh.vertexCount → ℝ} (hu : u ∈ faceWeights f) (hv : v ∈ faceWeights g)
    (he : barycenter p u = barycenter p v) : u = v := by
  have hx : barycenter p u ∈ FaceHull p f ∩ FaceHull p g :=
    ⟨mem_faceHull_iff_weights.mpr ⟨u, hu, rfl⟩, mem_faceHull_iff_weights.mpr ⟨v, hv, he.symm⟩⟩
  rw [hp.2.2 f hf g hg] at hx
  obtain ⟨w, hw, hwx⟩ := mem_faceHull_iff_weights.mp hx
  have unique (a : Finset (Fin mesh.vertexCount)) (ha : a ∈ mesh.faces)
      (z : Fin mesh.vertexCount → ℝ) (hz : z ∈ faceWeights a)
      (hwa : w ∈ faceWeights a) (hez : barycenter p z = barycenter p w) : z = w := by
    obtain ⟨i, j, k, rfl, hn⟩ := hp.2.1 a ha
    exact barycenter_injOn_triangle p hn hz hwa hez
  exact (unique f hf u hu (faceWeights_mono Finset.inter_subset_left hw) hwx.symm).trans
    (unique g hg v hv (faceWeights_mono Finset.inter_subset_right hw) (he.symm.trans hwx.symm)).symm

theorem isClosed_barycenter_collision {m : ℕ} (f g : Finset (Fin m)) :
    IsClosed {p : Fin m → Coordinates | ∃ u ∈ faceWeights f, ∃ v ∈ faceWeights g,
      (∀ i, u i = 0 ∨ v i = 0) ∧ barycenter p u = barycenter p v} := by
  let D := faceWeights f ×ˢ faceWeights g
  let W := {z : (Fin m → Coordinates) × D |
    (∀ i, z.2.val.1 i = 0 ∨ z.2.val.2 i = 0) ∧
      barycenter z.1 z.2.val.1 = barycenter z.1 z.2.val.2}
  let : CompactSpace D := isCompact_iff_compactSpace.mp
    ((isCompact_faceWeights f).prod (isCompact_faceWeights g))
  have hfst : Continuous (fun z : (Fin m → Coordinates) × D => z.2.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hsnd : Continuous (fun z : (Fin m → Coordinates) × D => z.2.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have hc : IsClosed W := by
    have he : W = (⋂ i, {z : (Fin m → Coordinates) × D |
        z.2.val.1 i = 0} ∪ {z | z.2.val.2 i = 0}) ∩
        {z | barycenter z.1 z.2.val.1 = barycenter z.1 z.2.val.2} := by
      ext z
      simp [W]
    rw [he]
    refine (isClosed_iInter fun i =>
      (isClosed_eq ((continuous_apply i).comp hfst) continuous_const).union
        (isClosed_eq ((continuous_apply i).comp hsnd) continuous_const)).inter ?_
    apply isClosed_eq
    · unfold barycenter
      fun_prop
    · unfold barycenter
      fun_prop
  convert isClosedMap_fst_of_compactSpace W hc using 1
  ext p
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    exact ⟨(p, ⟨(u, v), hu, hv⟩), h, rfl⟩
  · rintro ⟨⟨p, ⟨⟨u, v⟩, hu, hv⟩⟩, h, rfl⟩
    exact ⟨u, hu, v, hv, h⟩

theorem exists_disjoint_weight_collision {m : ℕ} {p : Fin m → Coordinates}
    {f g : Finset (Fin m)} {u v : Fin m → ℝ}
    (hu : u ∈ faceWeights f) (hv : v ∈ faceWeights g)
    (he : barycenter p u = barycenter p v) (hne : u ≠ v) :
    ∃ a ∈ faceWeights f, ∃ b ∈ faceWeights g,
      (∀ i, a i = 0 ∨ b i = 0) ∧ barycenter p a = barycenter p b := by
  let a₀ (i : Fin m) := u i - min (u i) (v i)
  let b₀ (i : Fin m) := v i - min (u i) (v i)
  let totalWeight := ∑ i, a₀ i
  have ha (i : Fin m) : 0 ≤ a₀ i := sub_nonneg.mpr (min_le_left _ _)
  have hb (i : Fin m) : 0 ≤ b₀ i := sub_nonneg.mpr (min_le_right _ _)
  have hs : ∑ i, b₀ i = totalWeight := by
    dsimp [b₀, totalWeight, a₀]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hu.1.2, hv.1.2]
  have hp : 0 < totalWeight := by
    by_contra! h
    have hz : totalWeight = 0 := le_antisymm h (Finset.sum_nonneg fun i _ => ha i)
    apply hne
    funext i
    have ha' : a₀ i ≤ totalWeight := Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
    have hb' : b₀ i ≤ totalWeight := hs ▸
      Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)
    simp only [hz] at ha' hb'
    change u i - min (u i) (v i) ≤ 0 at ha'
    change v i - min (u i) (v i) ≤ 0 at hb'
    exact le_antisymm (le_trans (sub_nonpos.mp ha') (min_le_right _ _))
      (le_trans (sub_nonpos.mp hb') (min_le_left _ _))
  refine ⟨fun i => a₀ i / totalWeight, ⟨⟨fun i => div_nonneg (ha i) hp.le, ?_⟩, ?_⟩,
    fun i => b₀ i / totalWeight, ⟨⟨fun i => div_nonneg (hb i) hp.le, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hp.ne']
  · intro i hi
    simp [a₀, hu.2 i hi, min_eq_left (hv.1.1 i)]
  · rw [← Finset.sum_div, hs, div_self hp.ne']
  · intro i hi
    simp [b₀, hv.2 i hi, min_eq_right (hu.1.1 i)]
  · intro i
    rcases le_total (u i) (v i) with h | h
    · exact Or.inl (by simp [a₀, min_eq_left h])
    · exact Or.inr (by simp [b₀, min_eq_right h])
  · funext k
    unfold barycenter
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    dsimp [a₀, b₀]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [show ∑ i, u i * p i k = ∑ i, v i * p i k from congrFun he k]

set_option maxHeartbeats 800000 in
theorem isOpen_meshEmbedding (mesh : Mesh) :
    IsOpen {p : Fin mesh.vertexCount → Coordinates | MeshEmbedding mesh p} := by
  classical
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  change MeshEmbedding mesh p at hp
  let V := Fin mesh.vertexCount
  let F := {f // f ∈ mesh.faces}
  choose i j k hface using (fun f : F => hp.2.1 f.val f.property)
  let N (a b : V) : Set (V → Coordinates) := {q | q a ≠ q b}
  let T (f : F) : Set (V → Coordinates) :=
    {q | doubledSignedArea (q (i f)) (q (j f)) (q (k f)) ≠ 0}
  let C (f g : F) : Set (V → Coordinates) :=
    {q | ∃ u ∈ faceWeights f.val, ∃ v ∈ faceWeights g.val,
      (∀ a, u a = 0 ∨ v a = 0) ∧ barycenter q u = barycenter q v}ᶜ
  have hn (a b : V) : IsOpen (N a b) :=
    (isClosed_eq (continuous_apply a) (continuous_apply b)).isOpen_compl
  have ht (f : F) : IsOpen (T f) :=
    (isClosed_eq (doubledSignedArea_continuous (fun q : V → Coordinates => q (i f))
      (fun q => q (j f)) (fun q => q (k f))
      (continuous_apply _) (continuous_apply _) (continuous_apply _))
      continuous_const).isOpen_compl
  have hc (f g : F) : IsOpen (C f g) :=
    (isClosed_barycenter_collision f.val g.val).isOpen_compl
  have hN : (⋂ a : V, ⋂ b : V, ⋂ _ : a ≠ b, N a b) ∈ 𝓝 p := by
    refine (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_iInter_of_finite fun _ => hn a b).mem_nhds ?_
    simp only [mem_iInter]
    exact fun a b hab he => hab (hp.1 he)
  have hT : (⋂ f : F, T f) ∈ 𝓝 p :=
    (isOpen_iInter_of_finite ht).mem_nhds (mem_iInter.mpr fun f => (hface f).2)
  have hC : (⋂ f : F, ⋂ g : F, C f g) ∈ 𝓝 p := by
    refine (isOpen_iInter_of_finite fun f => isOpen_iInter_of_finite (hc f)).mem_nhds ?_
    simp only [C, mem_iInter, mem_compl_iff, mem_ofPred_eq]
    rintro f g ⟨u, hu, v, hv, hz, he⟩
    have h := mesh_weights_unique hp f.property g.property hu hv he
    subst v
    have hzero : ∀ a, u a = 0 := fun a => (hz a).elim id id
    simpa [hzero] using hu.1.2
  filter_upwards [hN, hT, hC] with q hq htri hnoc
  refine ⟨?_, ?_, ?_⟩
  · intro a b he
    by_contra hn
    exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hq a) b) hn he
  · intro f hf
    let x : F := ⟨f, hf⟩
    exact ⟨i x, j x, k x, (hface x).1, mem_iInter.mp htri x⟩
  ·
    intro f hf g hg
    apply Subset.antisymm
    · intro x hx
      obtain ⟨u, hu, hux⟩ := mem_faceHull_iff_weights.mp hx.1
      obtain ⟨v, hv, hvx⟩ := mem_faceHull_iff_weights.mp hx.2
      have he : u = v := by
        by_contra hn
        exact mem_iInter.mp (mem_iInter.mp hnoc ⟨f, hf⟩) ⟨g, hg⟩
          (exists_disjoint_weight_collision hu hv (hux.trans hvx.symm) hn)
      subst v
      refine mem_faceHull_iff_weights.mpr ⟨u, ⟨hu.1, ?_⟩, hux⟩
      intro a ha
      by_cases h : a ∈ f
      · exact hv.2 a (fun hg => ha (Finset.mem_inter.mpr ⟨h, hg⟩))
      · exact hu.2 a h
    · intro x hx
      obtain ⟨u, hu, hux⟩ := mem_faceHull_iff_weights.mp hx
      exact ⟨mem_faceHull_iff_weights.mpr ⟨u, faceWeights_mono Finset.inter_subset_left hu, hux⟩,
        mem_faceHull_iff_weights.mpr ⟨u, faceWeights_mono Finset.inter_subset_right hu, hux⟩⟩

theorem vertex_mem_faceHull {m : ℕ} (p : Fin m → Coordinates)
    {f : Finset (Fin m)} {i : Fin m} (hi : i ∈ f) : p i ∈ FaceHull p f := by
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp; split_ifs <;> norm_num, ?_, ?_, ?_⟩
  · intro j hj
    have hne : j ≠ i := fun h => hj (h.symm ▸ hi)
    simp [hne]
  · simp
  · intro k
    simp [ite_mul]

theorem reference_faces_nonempty {mesh : Mesh} (href : IsReferenceTriangulation mesh) :
    mesh.faces.Nonempty := by
  have hm : 0 < mesh.vertexCount := by have := href.1; omega
  let i : Fin mesh.vertexCount := ⟨0, hm⟩
  have hi := vertex_mem_faceHull (ReferencePoints mesh.vertexCount) (Finset.mem_univ i)
  rw [← href.2.2] at hi
  obtain ⟨f, hf, _⟩ := mem_iUnion₂.mp hi
  exact ⟨f, hf⟩

theorem isClosed_affineCongruent_mesh {X : Type*} [TopologicalSpace X] {m₁ m₂ : Mesh}
    (p : X → Fin m₁.vertexCount → Coordinates) (q : X → Fin m₂.vertexCount → Coordinates)
    (hp : Continuous p) (hq : Continuous q)
    {f : Finset (Fin m₁.vertexCount)} (hf : f ∈ m₁.faces)
    {i : Fin m₁.vertexCount} (hi : i ∈ f) :
    IsClosed {z | AffineCongruent (MeshRegion m₁ (p z)) (MeshRegion m₂ (q z))} := by
  let D := {A : Matrix (Fin 2) (Fin 2) ℝ | IsOrthogonalMatrix A} ×ˢ
    stdSimplex ℝ (Fin m₂.vertexCount)
  let : CompactSpace D := isCompact_iff_compactSpace.mp
    (isCompact_orthogonal.prod (isCompact_stdSimplex ℝ (Fin m₂.vertexCount)))
  let A (w : X × D) := w.2.val.1
  let t (w : X × D) : Coordinates :=
    barycenter (q w.1) w.2.val.2 - placePoint (A w) 0 (p w.1 i)
  let p' (w : X × D) (j : Fin m₁.vertexCount) := placePoint (A w) (t w) (p w.1 j)
  let q' (w : X × D) := q w.1
  have hA : Continuous A :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous t := by
    refine Continuous.sub ?_ (placePoint_continuous A (fun _ => 0) (fun w => p w.1 i) hA continuous_const ?_)
    · unfold barycenter
      fun_prop
    · exact (continuous_apply i).comp (hp.comp continuous_fst)
  have hp' : Continuous p' := continuous_pi fun j =>
    placePoint_continuous A t (fun w => p w.1 j) hA ht
      ((continuous_apply j).comp (hp.comp continuous_fst))
  have hq' : Continuous q' := hq.comp continuous_fst
  have hclosed {m₁ m₂ : Mesh} (p₁ : X × D → Fin m₁.vertexCount → Coordinates)
      (p₂ : X × D → Fin m₂.vertexCount → Coordinates)
      (h₁ : Continuous p₁) (h₂ : Continuous p₂) :
      IsClosed {w | MeshRegion m₁ (p₁ w) ⊆ MeshRegion m₂ (p₂ w)} := by
    have he : {w | MeshRegion m₁ (p₁ w) ⊆ MeshRegion m₂ (p₂ w)} =
        ⋂ f : {f // f ∈ m₁.faces}, ⋂ a : faceWeights f.val,
          {w | barycenter (p₁ w) a.val ∈ MeshRegion m₂ (p₂ w)} := by
      ext w
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro h f a
        exact h (mem_iUnion₂.mpr ⟨f.val, f.property,
          mem_faceHull_iff_weights.mpr ⟨a.val, a.property, rfl⟩⟩)
      · intro h x hx
        obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
        obtain ⟨a, ha, rfl⟩ := mem_faceHull_iff_weights.mp hxf
        exact h ⟨f, hf⟩ ⟨a, ha⟩
    rw [he]
    refine isClosed_iInter fun f => isClosed_iInter fun a =>
      isClosed_mem_meshRegion p₂ _ h₂ ?_
    unfold barycenter
    fun_prop
  let W := {w | MeshRegion m₁ (p' w) ⊆ MeshRegion m₂ (q' w)} ∩
    {w | MeshRegion m₂ (q' w) ⊆ MeshRegion m₁ (p' w)}
  have hW : IsClosed W := (hclosed p' q' hp' hq').inter (hclosed q' p' hq' hp')
  convert isClosedMap_fst_of_compactSpace W hW using 1
  ext z
  constructor
  · rintro ⟨B, s, hB, he⟩
    have hy : placePoint B s (p z i) ∈ MeshRegion m₂ (q z) := by
      rw [← he]
      exact ⟨p z i, mem_iUnion₂.mpr ⟨f, hf, vertex_mem_faceHull _ hi⟩, rfl⟩
    obtain ⟨g, _, hyg⟩ := mem_iUnion₂.mp hy
    obtain ⟨u, hu, hue⟩ := mem_faceHull_iff_weights.mp hyg
    let w : X × D := (z, ⟨(B, u), hB, hu.1⟩)
    have htw : t w = s := by
      change barycenter (q z) u - placePoint B 0 (p z i) = s
      rw [hue]
      funext k
      simp [placePoint]
    have h : MeshRegion m₁ (p' w) = MeshRegion m₂ (q' w) := by
      rw [← he, image_meshRegion]
      simp only [p', htw, A, w]
      rfl
    exact ⟨w, ⟨h.le, h.ge⟩, rfl⟩
  · rintro ⟨w, ⟨h₁, h₂⟩, rfl⟩
    refine ⟨A w, t w, w.2.property.1, ?_⟩
    rw [image_meshRegion]
    exact Subset.antisymm h₁ h₂

theorem goodCode_of_triangulations {n : ℕ} (mesh : Fin n → Mesh)
    (p : (v : Fin n) → Fin (mesh v).vertexCount → Coordinates)
    (href : ∀ v, IsReferenceTriangulation (mesh v))
    (hemb : ∀ v, MeshEmbedding (mesh v) (p v))
    (hne : ∀ v w, v ≠ w → ¬ AffineCongruent
      (MeshRegion (mesh v) (p v)) (MeshRegion (mesh w) (p w))) :
    ∃ (code : PatchCode n) (_ : code.mesh = mesh) (q : Parameters code),
      GoodCode code ∧ q ∈ interior {r | InBox code r} ∧
        ∀ v, MeshRegion (code.mesh v) (q v) = MeshRegion (mesh v) (p v) := by
  classical
  choose f hf using fun v => reference_faces_nonempty (href v)
  choose i j k htriangle using fun v => (hemb v).2.1 (f v) (hf v)
  let area (v : Fin n) := |doubledSignedArea (p v (i v)) (p v (j v)) (p v (k v))|
  have harea (v : Fin n) : 0 < area v := abs_pos.mpr (htriangle v).2
  have hmin : ∃ a : ℚ, 0 < a ∧ ∀ v, 2 * (a : ℝ) < area v := by
    let s := (Finset.univ : Finset (Fin n)).image area ∪ {1}
    have hs : s.Nonempty := ⟨1, by simp [s]⟩
    have hspos : 0 < s.min' hs := by
      have h := s.min'_mem hs
      simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_singleton] at h
      rcases h with ⟨v, h⟩ | h
      · rw [← h]
        exact harea v
      · rw [h]
        norm_num
    obtain ⟨a, ha, halt⟩ := exists_rat_btwn (show (0 : ℝ) < s.min' hs / 2 by positivity)
    refine ⟨a, by exact_mod_cast ha, ?_⟩
    intro v
    have hm : area v ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
    have hle : s.min' hs ≤ area v := Finset.min'_le s (area v) hm
    exact (show 2 * (a : ℝ) < s.min' hs by linarith).trans_le hle
  obtain ⟨a, ha, ha'⟩ := hmin
  let sq (vi : Σ v : Fin n, Fin (mesh v).vertexCount) := SquaredDistance (p vi.1 vi.2) 0
  let sqs := (Finset.univ.image sq : Finset ℝ) ∪ {1}
  obtain ⟨R, hR⟩ := exists_nat_gt (sqs.max' (⟨1, by simp [sqs]⟩ : sqs.Nonempty))
  have hsR (v : Fin n) (l : Fin (mesh v).vertexCount) :
      SquaredDistance (p v l) 0 < (R : ℝ) ^ 2 := by
    have h := Finset.le_max' sqs (sq (⟨v, l⟩ : Σ v : Fin n, Fin (mesh v).vertexCount))
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨v, l⟩ : Σ v : Fin n, Fin (mesh v).vertexCount))))
    have h1 := Finset.le_max' sqs 1 (by simp [sqs])
    change sq (⟨v, l⟩ : Σ v : Fin n, Fin (mesh v).vertexCount) < _
    nlinarith
  have hRpos : 0 < R := by
    have h1 := Finset.le_max' sqs 1 (by simp [sqs])
    exact_mod_cast (show (0 : ℝ) < (R : ℝ) by linarith)
  let c : PatchCode n := ⟨mesh, fun _ _ _ => 0, fun _ _ _ => 0, R, a, 1⟩
  let U₁ : Set (Parameters c) := ⋂ v, {q | MeshEmbedding (mesh v) (q v)}
  let U₂ : Set (Parameters c) := ⋂ v, ⋂ l, {q | SquaredDistance (q v l) 0 < (R : ℝ) ^ 2}
  let U₃ : Set (Parameters c) := ⋂ v, {q |
    2 * (a : ℝ) < |doubledSignedArea (q v (i v)) (q v (j v)) (q v (k v))|}
  let U₄ : Set (Parameters c) := ⋂ v, ⋂ w, ⋂ _ : v ≠ w,
    {q | AffineCongruent (MeshRegion (mesh v) (q v)) (MeshRegion (mesh w) (q w))}ᶜ
  have hU₁ : IsOpen U₁ := by
    refine isOpen_iInter_of_finite fun v => ?_
    change IsOpen ((fun q : Parameters c => q v) ⁻¹' {r | MeshEmbedding (mesh v) r})
    exact (isOpen_meshEmbedding (mesh v)).preimage (continuous_apply v)
  have hU₂ : IsOpen U₂ := by
    refine isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun l =>
      isOpen_lt ?_ continuous_const
    unfold SquaredDistance
    fun_prop
  have hU₃ : IsOpen U₃ :=
    isOpen_iInter_of_finite fun v => isOpen_lt continuous_const
      ((doubledSignedArea_continuous (fun q : Parameters c => q v (i v))
        (fun q => q v (j v)) (fun q => q v (k v))
        ((continuous_apply (i v)).comp (continuous_apply v))
        ((continuous_apply (j v)).comp (continuous_apply v))
        ((continuous_apply (k v)).comp (continuous_apply v))).abs)
  have hU₄ : IsOpen U₄ := by
    refine isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun w =>
      isOpen_iInter_of_finite fun _ => ?_
    exact (isClosed_affineCongruent_mesh (fun q : Parameters c => q v) (fun q => q w)
      (continuous_apply v) (continuous_apply w) (hf v)
      ((htriangle v).1.symm ▸ Finset.mem_insert_self _ _ : i v ∈ f v)).isOpen_compl
  let U := U₁ ∩ (U₂ ∩ (U₃ ∩ U₄))
  have hU : IsOpen U := hU₁.inter (hU₂.inter (hU₃.inter hU₄))
  have hpU : p ∈ U := by
    simp only [U, U₁, U₂, U₃, U₄, mem_inter_iff, mem_iInter, mem_compl_iff]
    exact ⟨hemb, hsR, ha', hne⟩
  obtain ⟨low, high, hstrict, hsmall⟩ := rational_box_in_neighborhood c p U (hU.mem_nhds hpU)
  let code := {c with lo := low, hi := high}
  have hid : p ∈ interior {q | InBox code q} := by
    let O : Set (Parameters code) := ⋂ v, ⋂ j, ⋂ k, {q |
      (low v j k : ℝ) < q v j k ∧ q v j k < (high v j k : ℝ)}
    have he : IsOpen O := by
      refine isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun k => ?_
      have hc : Continuous (fun q : Parameters code => q v j k) :=
        (continuous_apply k).comp ((continuous_apply j).comp (continuous_apply v))
      exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
    have hsub : O ⊆ {q | InBox code q} := by
      intro q hq v j k
      have h := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hq v) j) k
      exact ⟨h.1.le, h.2.le⟩
    exact interior_maximal hsub he (by simpa only [O, mem_iInter, mem_ofPred_eq] using hstrict)
  refine ⟨code, rfl, p, ⟨hRpos, ha, Nat.zero_lt_one, href, ⟨p, interior_subset hid⟩, ?_⟩,
    hid, fun _ => rfl⟩
  intro q hq
  have h := hsmall q hq
  simp only [U, U₁, U₂, U₃, U₄, mem_inter_iff, mem_iInter, mem_compl_iff] at h
  exact ⟨h.1, fun v j => (h.2.1 v j).le, fun v =>
    ⟨i v, j v, k v, (htriangle v).1 ▸ hf v, (h.2.2.1 v).le⟩, h.2.2.2⟩

theorem criterion_of_realizable_of_triangulations {n : ℕ} {edges : Finset (Finset (Fin n))}
    (h : IsRealizable edges)
    (triangulate : ∀ P : Set Plane, IsPolygon P →
      ∃ (mesh : Mesh) (p : Fin mesh.vertexCount → Coordinates),
        IsReferenceTriangulation mesh ∧ MeshEmbedding mesh p ∧
          P = planeCoordinates ⁻¹' MeshRegion mesh p) :
    PassesFinitePatchCriterion edges := by
  apply criterion_of_realizable_of_geometry h
  intro P hP hdistinct
  choose mesh p hm hp he using fun v => triangulate (P v) (hP v)
  have hc v w (hne : v ≠ w) : ¬ AffineCongruent
      (MeshRegion (mesh v) (p v)) (MeshRegion (mesh w) (p w)) := by
    intro ht
    apply hdistinct v w hne
    rw [he v, he w]
    exact polygonCongruent_of_affineCongruent ht
  obtain ⟨code, _, q, hcode, hq, hregions⟩ := goodCode_of_triangulations mesh p hm hp hc
  exact ⟨code, q, hcode, hq, fun v => by rw [hregions v, ← he v]⟩

/-! ## The frontier of an embedded triangulated polygon -/

theorem faceHull_eq_convexHull {m : ℕ} (p : Fin m → Coordinates) (f : Finset (Fin m)) :
    FaceHull p f = convexHull ℝ (p '' (f : Set (Fin m))) := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨w, hn, hz, hs, he⟩ := hx
    have hs' : ∑ i ∈ f, w i = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ f) (fun i _ hi => hz i hi)]
      exact hs
    have h := f.centerMass_mem_convexHull (w := w) (fun i _ => hn i)
      (hs'.symm ▸ zero_lt_one) (z := p) (fun i hi => mem_image_of_mem _ hi)
    convert h using 1
    ext k
    simp only [Finset.centerMass, hs', inv_one, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, he k, one_mul]
    exact (Finset.sum_subset (f := fun i => w i * p i k) (Finset.subset_univ f)
      (fun i _ hi => by rw [hz i hi, zero_mul])).symm
  · apply convexHull_min
    · rintro _ ⟨i, hi, rfl⟩
      exact vertex_mem_faceHull p hi
    · intro x hx y hy a b ha hb hab
      obtain ⟨u, hun, huz, hus, hux⟩ := hx
      obtain ⟨v, hvn, hvz, hvs, hvy⟩ := hy
      refine ⟨fun i => a * u i + b * v i, fun i => add_nonneg
        (mul_nonneg ha (hun i)) (mul_nonneg hb (hvn i)), ?_, ?_, ?_⟩
      · intro i hi
        simp [huz i hi, hvz i hi]
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hus, hvs, hab]
      · intro k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hux, hvy, add_mul,
          Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

theorem meshRegion_isClosed {mesh : Mesh} (p : Fin mesh.vertexCount → Coordinates) :
    IsClosed (MeshRegion mesh p) := by
  exact (isClosed_mem_meshRegion (fun _ : Coordinates => p) id
    continuous_const continuous_id)

theorem eventually_triangle_iff_side (a b c : Coordinates)
    (hd : doubledSignedArea a b c ≠ 0) (u : ℝ) (hu : 0 < u) (hu' : u < 1) :
    ∀ᶠ y in 𝓝 (triangleMap a b c (u, 0)),
      y ∈ triangleMap a b c '' triangleUV ↔
        0 ≤ doubledSignedArea a b y / doubledSignedArea a b c := by
  let e := triangleHomeomorph a b c hd
  have h₁ : Continuous (fun y => (e.symm y).1) := continuous_fst.comp e.symm.continuous
  have h₂ : Continuous (fun y => (e.symm y).1 + (e.symm y).2) :=
    h₁.add (continuous_snd.comp e.symm.continuous)
  have he : e.symm (triangleMap a b c (u, 0)) = (u, 0) := e.symm_apply_apply _
  have hx₁ : ∀ᶠ y in 𝓝 (triangleMap a b c (u, 0)), 0 < (e.symm y).1 :=
    (isOpen_lt continuous_const h₁).mem_nhds (by simpa only [mem_ofPred_eq, he] using hu)
  have hx₂ : ∀ᶠ y in 𝓝 (triangleMap a b c (u, 0)), (e.symm y).1 + (e.symm y).2 < 1 :=
    (isOpen_lt h₂ continuous_const).mem_nhds (by simpa only [mem_ofPred_eq, he, add_zero] using hu')
  filter_upwards [hx₁, hx₂] with y hy₁ hy₂
  change (y ∈ e '' triangleUV) ↔ _
  rw [e.image_eq_preimage_symm]
  change ((0 ≤ (e.symm y).1 ∧ 0 ≤ (e.symm y).2 ∧ (e.symm y).1 + (e.symm y).2 ≤ 1) ↔ _)
  have hsecond : (e.symm y).2 = doubledSignedArea a b y / doubledSignedArea a b c := rfl
  simp only [hy₁.le, hy₂.le, true_and, and_true]
  rw [hsecond]

theorem signedArea_triangleMap (a b c : Coordinates) (z : ℝ × ℝ) :
    doubledSignedArea a b (triangleMap a b c z) = z.2 * doubledSignedArea a b c := by
  simp only [doubledSignedArea, triangleMap]
  ring

theorem halfspace_not_nhds_edge (a b c : Coordinates) (h : doubledSignedArea a b c ≠ 0) (u : ℝ) :
    {y | 0 ≤ doubledSignedArea a b y / doubledSignedArea a b c} ∉
      𝓝 (triangleMap a b c (u, 0)) := by
  intro hn
  have hc : Continuous (fun v : ℝ => triangleMap a b c (u, v)) :=
    (triangleMap_continuous _ _ _).comp (continuous_const.prodMk continuous_id)
  have H := hc.continuousAt.preimage_mem_nhds (x := (0 : ℝ)) hn
  have he : (fun v : ℝ => triangleMap a b c (u, v)) ⁻¹'
      {y | 0 ≤ doubledSignedArea a b y / doubledSignedArea a b c} = Ici 0 := by
    ext v
    change (0 ≤ doubledSignedArea a b (triangleMap a b c (u, v)) / doubledSignedArea a b c) ↔ 0 ≤ v
    rw [signedArea_triangleMap, mul_div_cancel_right₀ _ h]
  rw [he, ← mem_interior_iff_mem_nhds, interior_Ici] at H
  exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < 0 from H)

theorem punctured_ball_preconnected (x : Coordinates) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball x r \ {x}) := by
  let e := OpenPartialHomeomorph.univBall x r
  have heS : e.source = univ := OpenPartialHomeomorph.univBall_source x r
  have heT : e.target = Metric.ball x r := OpenPartialHomeomorph.univBall_target x hr
  have e0 : e 0 = x := OpenPartialHomeomorph.univBall_apply_zero x r
  have he : e '' ({0}ᶜ : Set Coordinates) = Metric.ball x r \ {x} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzS : z ∈ e.source := by rw [heS]; trivial
      refine ⟨heT ▸ e.mapsTo hzS, ?_⟩
      intro h
      have heq : e z = e 0 := h.trans e0.symm
      exact hz (e.injOn hzS (by rw [heS]; trivial) heq)
    · rintro ⟨hy, hne⟩
      obtain ⟨z, _, rfl⟩ := e.surjOn (heT.symm ▸ hy)
      exact ⟨z, fun hz => hne (by rw [show z = 0 from hz, e0]; rfl), rfl⟩
  rw [← he]
  exact ((isPathConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by norm_num [Coordinates, Module.finrank_fin_fun]))
    (0 : Coordinates)).isConnected.isPreconnected).image e
      (OpenPartialHomeomorph.continuous_univBall x r).continuousOn

theorem frontier_subset_closed_of_off_finite {K C : Set Coordinates}
    (hK : IsClosed K) (hreg : closure (interior K) = K) (hC : IsClosed C)
    (V : Finset Coordinates) (h : frontier K ⊆ C ∪ (V : Set Coordinates)) :
    frontier K ⊆ C := by
  classical
  intro x hx
  by_contra hxc
  have hxV : x ∈ V := (h hx).resolve_left hxc
  let U := (C ∪ ((V.erase x : Finset Coordinates) : Set Coordinates))ᶜ
  have hU : IsOpen U := (hC.union (V.erase x).finite_toSet.isClosed).isOpen_compl
  have hxU : x ∈ U := by simp [U, hxc]
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  let W := Metric.ball x r \ {x}
  have hw : W ⊆ interior K ∪ Kᶜ := by
    intro y hy
    by_cases hky : y ∈ K
    · left
      by_contra hyi
      have hyf : y ∈ frontier K := ⟨hK.closure_eq.symm ▸ hky, hyi⟩
      have hyU := hB hy.1
      rcases h hyf with hyC | hyV
      · exact hyU (Or.inl hyC)
      · exact hyU (Or.inr (Finset.mem_erase.mpr ⟨hy.2, hyV⟩))
    · exact Or.inr hky
  have hP := punctured_ball_preconnected x hr
  have hxK := hK.closure_eq ▸ hx.1
  have hin : (W ∩ interior K).Nonempty := by
    rw [← hreg] at hxK
    obtain ⟨y, ⟨hy, hy'⟩⟩ : (Metric.ball x r ∩ _).Nonempty := mem_closure_iff_nhds.mp hxK _ (Metric.ball_mem_nhds _ hr)
    exact ⟨y, ⟨hy, fun he => hx.2 (he ▸ hy')⟩, hy'⟩
  have hout : (W ∩ Kᶜ).Nonempty := by
    have H : x ∈ closure Kᶜ := by rw [closure_compl]; exact hx.2
    obtain ⟨y, ⟨hy, hy'⟩⟩ : (Metric.ball x r ∩ _).Nonempty := mem_closure_iff_nhds.mp H _ (Metric.ball_mem_nhds _ hr)
    exact ⟨y, ⟨hy, fun he => hy' (he.symm ▸ hxK)⟩, hy'⟩
  have hdis : W ∩ (interior K ∩ Kᶜ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun y hy => hy.2.2 (interior_subset hy.2.1)
  exact (hP (interior K) Kᶜ isOpen_interior hK.isOpen_compl hw hin hout).ne_empty hdis

theorem faceHull_pair {m : ℕ} (p : Fin m → Coordinates) (i j : Fin m) :
    FaceHull p {i, j} = segment ℝ (p i) (p j) := by
  rw [faceHull_eq_convexHull]
  rw [Finset.coe_insert, Finset.coe_singleton, image_pair, convexHull_pair]

theorem triangleMap_on_edge (a b c : Coordinates) (u : ℝ) :
    triangleMap a b c (u, 0) = AffineMap.lineMap a b u := by
  ext l
  simp [triangleMap, AffineMap.lineMap_apply_module]
  ring

theorem doubledSignedArea_cycle (a b c : Coordinates) :
    doubledSignedArea a b c = doubledSignedArea b c a := by
  unfold doubledSignedArea
  ring

theorem doubledSignedArea_swap (a b c : Coordinates) :
    doubledSignedArea a b c = -doubledSignedArea b a c := by
  unfold doubledSignedArea
  ring

theorem triangle_face_with_edge {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (hp : MeshEmbedding mesh p) {f : Finset (Fin mesh.vertexCount)} (hf : f ∈ mesh.faces)
    {i j : Fin mesh.vertexCount} (hi : i ∈ f) (hj : j ∈ f) (hne : i ≠ j) :
    ∃ k, f = {i, j, k} ∧ i ≠ k ∧ j ≠ k ∧ doubledSignedArea (p i) (p j) (p k) ≠ 0 := by
  obtain ⟨a, b, c, rfl, hd⟩ := hp.2.1 f hf
  have hab : a ≠ b := by rintro rfl; exact hd (by simp [doubledSignedArea])
  have hac : a ≠ c := by rintro rfl; exact hd (by simp [doubledSignedArea])
  have hbc : b ≠ c := by rintro rfl; exact hd (by simp [doubledSignedArea]; ring)
  have hc : doubledSignedArea (p b) (p c) (p a) ≠ 0 := by
    rwa [← doubledSignedArea_cycle]
  have hc' : doubledSignedArea (p c) (p a) (p b) ≠ 0 := by
    rwa [← doubledSignedArea_cycle]
  have hs {i j k : Fin mesh.vertexCount}
      (h : doubledSignedArea (p i) (p j) (p k) ≠ 0) :
      doubledSignedArea (p j) (p i) (p k) ≠ 0 := by
    rwa [doubledSignedArea_swap, neg_ne_zero] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl
  · rcases hj with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨c, rfl, hac, hbc, hd⟩
    · exact ⟨b, by ext; simp [or_comm], hab, hbc.symm, hs hc'⟩
  · rcases hj with rfl | rfl | rfl
    · exact ⟨c, by ext; simp [or_left_comm], hbc, hac, hs hd⟩
    · exact (hne rfl).elim
    · exact ⟨a, by ext; simp [or_comm, or_left_comm], hab.symm, hac.symm, hc⟩
  · rcases hj with rfl | rfl | rfl
    · exact ⟨b, by ext; simp [or_comm, or_left_comm], hbc.symm, hab, hc'⟩
    · exact ⟨a, by ext; simp [or_comm, or_left_comm], hac.symm, hab.symm, hs hc⟩
    · exact (hne rfl).elim

theorem areas_opposite_at_common_edge {a b c d : Coordinates}
    (hc : doubledSignedArea a b c ≠ 0) (hd : doubledSignedArea a b d ≠ 0)
    (h : triangleMap a b c '' triangleUV ∩ triangleMap a b d '' triangleUV ⊆ segment ℝ a b)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    doubledSignedArea a b c * doubledSignedArea a b d < 0 := by
  by_contra! hsign
  have hpos : 0 < doubledSignedArea a b c / doubledSignedArea a b d := by
    apply (div_pos_iff).mpr
    rcases lt_or_gt_of_ne hc with hn | hp
    · right
      exact ⟨hn, lt_of_le_of_ne (nonpos_of_mul_nonneg_right hsign hn) hd⟩
    · left
      exact ⟨hp, lt_of_le_of_ne (nonneg_of_mul_nonneg_right hsign hp) hd.symm⟩
  have E := eventually_triangle_iff_side a b d hd u hu hu'
  rw [triangleMap_on_edge] at E
  have H := (triangleMap_continuous a b c).comp
    (continuous_const.prodMk continuous_id : Continuous (fun v : ℝ => (u, v)))
  have H0 : ContinuousAt (fun v : ℝ => triangleMap a b c (u, v)) 0 := H.continuousAt
  have E' := H0.eventually (by simpa only [triangleMap_on_edge] using E)
  have Ex : ∀ᶠ v : ℝ in 𝓝 0, v < 1 - u :=
    Iio_mem_nhds (sub_pos.mpr hu')
  have E'' : ∀ᶠ v : ℝ in 𝓝[>] 0,
      (triangleMap a b c (u, v) ∈ triangleMap a b d '' triangleUV ↔
        0 ≤ doubledSignedArea a b (triangleMap a b c (u, v)) / doubledSignedArea a b d) ∧
        v < 1 - u := (E'.and Ex).filter_mono nhdsWithin_le_nhds
  obtain ⟨v, ⟨hside, hv⟩, hvpos⟩ := (E''.and self_mem_nhdsWithin).exists
  have hvp : 0 < v := hvpos
  have Htri : (u, v) ∈ triangleUV := ⟨hu.le, hvp.le, by linarith⟩
  have Hside : 0 < doubledSignedArea a b (triangleMap a b c (u, v)) /
      doubledSignedArea a b d := by
    rw [signedArea_triangleMap, mul_div_assoc]
    exact mul_pos hvp hpos
  have Hseg := h ⟨mem_image_of_mem _ Htri, hside.mpr Hside.le⟩
  rw [segment_eq_image_lineMap] at Hseg
  obtain ⟨w, _, he⟩ := Hseg
  have hz : (u, v) = (w, 0) := (triangleHomeomorph a b c hc).injective
    (he.symm.trans (triangleMap_on_edge a b c w).symm)
  exact hvp.ne' (congrArg Prod.snd hz)

theorem two_triangles_nhds_at_common_edge {a b c d : Coordinates}
    (hc : doubledSignedArea a b c ≠ 0) (hd : doubledSignedArea a b d ≠ 0)
    (h : triangleMap a b c '' triangleUV ∩ triangleMap a b d '' triangleUV ⊆ segment ℝ a b)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    triangleMap a b c '' triangleUV ∪ triangleMap a b d '' triangleUV ∈
      𝓝 (AffineMap.lineMap a b u) := by
  have H := areas_opposite_at_common_edge hc hd h hu hu'
  have Hc := eventually_triangle_iff_side a b c hc u hu hu'
  have Hd := eventually_triangle_iff_side a b d hd u hu hu'
  rw [triangleMap_on_edge] at Hc Hd
  filter_upwards [Hc, Hd] with y hyc hyd
  rcases le_total (0 : ℝ) (doubledSignedArea a b y) with hy | hy
  · rcases lt_or_gt_of_ne hc with hc' | hc'
    · have hd' := pos_of_mul_neg_right H hc'.le
      exact Or.inr (hyd.mpr (div_nonneg hy hd'.le))
    · exact Or.inl (hyc.mpr (div_nonneg hy hc'.le))
  · rcases lt_or_gt_of_ne hc with hc' | hc'
    · exact Or.inl (hyc.mpr (div_nonneg_of_nonpos hy hc'.le))
    · have hd' := neg_of_mul_neg_right H hc'.le
      exact Or.inr (hyd.mpr (div_nonneg_of_nonpos hy hd'.le))

def IsExposedEdge (mesh : Mesh) (i j : Fin mesh.vertexCount) : Prop :=
  i ≠ j ∧ ∃ f ∈ mesh.faces, {i, j} ⊆ f ∧
    ∀ g ∈ mesh.faces, {i, j} ⊆ g → g = f

theorem lineMap_weights {m : ℕ} (p : Fin m → Coordinates) {i j : Fin m}
    (hne : i ≠ j) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ w ∈ faceWeights {i, j}, w i = 1 - u ∧ w j = u ∧ barycenter p w = AffineMap.lineMap (p i) (p j) u := by
  let w (a : Fin m) := (if a = i then 1 - u else 0) + (if a = j then u else 0)
  have hn (a : Fin m) : 0 ≤ w a := add_nonneg
    (by split_ifs <;> linarith) (by split_ifs <;> linarith)
  have hsum : ∑ a, w a = 1 := by simp [w, Finset.sum_add_distrib]
  have hz (a : Fin m) (ha : a ∉ ({i, j} : Finset (Fin m))) : w a = 0 := by
    simp_all [w]
  refine ⟨w, ⟨⟨hn, hsum⟩, hz⟩, by simp [w, hne], by simp [w, hne.symm], ?_⟩
  ext l
  simp [barycenter, w, AffineMap.lineMap_apply_module, add_mul, ite_mul, Finset.sum_add_distrib]

theorem lineMap_mem_frontier_of_exposed {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (hp : MeshEmbedding mesh p) {i j : Fin mesh.vertexCount} (hedge : IsExposedEdge mesh i j)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    AffineMap.lineMap (p i) (p j) u ∈ frontier (MeshRegion mesh p) := by
  obtain ⟨hne, f, hf, hij, huq⟩ := hedge
  have hi := hij (Finset.mem_insert_self i {j})
  have hj := hij (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  obtain ⟨k, hfk, hik, hjk, hd⟩ := triangle_face_with_edge hp hf hi hj hne
  let x := AffineMap.lineMap (p i) (p j) u
  obtain ⟨w, hw, hwi, hwj, hwx⟩ := lineMap_weights p hne hu.le hu'.le
  have hxf : x ∈ FaceHull p f :=
    mem_faceHull_iff_weights.mpr ⟨w, faceWeights_mono hij hw, hwx⟩
  have huniq (g : Finset (Fin mesh.vertexCount)) (hg : g ∈ mesh.faces)
      (hxg : x ∈ FaceHull p g) : g = f := by
    obtain ⟨v, hv, hvx⟩ := mem_faceHull_iff_weights.mp hxg
    have he := mesh_weights_unique hp hf hg (faceWeights_mono hij hw) hv (hwx.trans hvx.symm)
    subst v
    apply huq g hg
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha
    · rw [ha]
      by_contra hn
      have hh := hv.2 i hn
      linarith
    · rw [ha]
      by_contra hn
      have hh := hv.2 j hn
      linarith
  have hx : x ∈ MeshRegion mesh p := mem_iUnion₂.mpr ⟨f, hf, hxf⟩
  refine ⟨subset_closure hx, ?_⟩
  intro hin
  have H (g : {g // g ∈ mesh.faces ∧ g ≠ f}) :
      (FaceHull p g.val)ᶜ ∈ 𝓝 x :=
    (isClosed_faceHull p _).isOpen_compl.mem_nhds (fun hxg =>
      g.property.2 (huniq g.val g.property.1 hxg))
  have HH : (⋂ g : {g // g ∈ mesh.faces ∧ g ≠ f}, (FaceHull p g.val)ᶜ) ∈ 𝓝 x :=
    (Filter.iInter_mem).mpr H
  have Hnhds : FaceHull p f ∈ 𝓝 x := by
    filter_upwards [HH, mem_interior_iff_mem_nhds.mp hin] with y hy hY
    obtain ⟨g, hg, hyg⟩ := mem_iUnion₂.mp hY
    by_cases h : g = f
    · rwa [h] at hyg
    · exact (mem_iInter.mp hy ⟨g, hg, h⟩ hyg).elim
  rw [hfk, faceHull_eq_triangle p hne hik hjk] at Hnhds
  have Hside := eventually_triangle_iff_side (p i) (p j) (p k) hd u hu hu'
  rw [triangleMap_on_edge] at Hside
  have HHside : {y | 0 ≤ doubledSignedArea (p i) (p j) y / doubledSignedArea (p i) (p j) (p k)} ∈ 𝓝 x := by
    filter_upwards [Hside, Hnhds] with y hy hy'
    exact hy.mp hy'
  exact halfspace_not_nhds_edge (p i) (p j) (p k) hd u
    (by rwa [triangleMap_on_edge])

theorem exposed_faceHull_subset_frontier {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (hp : MeshEmbedding mesh p) {i j : Fin mesh.vertexCount} (hedge : IsExposedEdge mesh i j) :
    FaceHull p {i, j} ⊆ frontier (MeshRegion mesh p) := by
  rw [faceHull_pair, segment_eq_image_lineMap]
  rintro x ⟨u, hu, rfl⟩
  have H := closure_minimal
    (s := Ioo (0 : ℝ) 1) (t := (AffineMap.lineMap (p i) (p j)) ⁻¹' frontier (MeshRegion mesh p))
    (fun u hu => lineMap_mem_frontier_of_exposed hp hedge hu.1 hu.2)
    (isClosed_frontier.preimage (by fun_prop))
  rw [closure_Ioo zero_ne_one] at H
  exact H hu

theorem frontier_off_vertices_has_exposed_edge {mesh : Mesh}
    {p : Fin mesh.vertexCount → Coordinates} (hp : MeshEmbedding mesh p)
    {x : Coordinates} (hx : x ∈ frontier (MeshRegion mesh p)) (hxv : x ∉ range p) :
    ∃ i j, IsExposedEdge mesh i j ∧ x ∈ FaceHull p {i, j} := by
  have hx' : x ∈ MeshRegion mesh p := (meshRegion_isClosed p).closure_eq ▸ hx.1
  obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx'
  obtain ⟨w, hw, hwx⟩ := mem_faceHull_iff_weights.mp hxf
  have hex (i j k : Fin mesh.vertexCount) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hfk : f = {i, j, k}) (hd : doubledSignedArea (p i) (p j) (p k) ≠ 0) (hwk : w k = 0) :
      ∃ i j, IsExposedEdge mesh i j ∧ x ∈ FaceHull p {i, j} := by
    have hw' : w ∈ faceWeights {i, j, k} := hfk ▸ hw
    have he := barycenter_triangleMap (p := p) hij hik hjk hw'
    rw [hwk, hwx, triangleMap_on_edge] at he
    have hsum : w i + w j = 1 := by
      have H := hw'.1.2
      rw [← Finset.sum_subset (Finset.subset_univ {i, j, k})
        (fun l _ hl => hw'.2 l hl)] at H
      simpa [hij, hik, hjk, hwk] using H
    have hpos : 0 < w j := by
      by_contra! h
      have H : w j = 0 := le_antisymm h (hw.1.1 j)
      exact hxv ⟨i, by simpa [H] using he.symm⟩
    have hlt : w j < 1 := by
      by_contra! h
      have H : w j = 1 := by linarith [hw.1.1 i]
      exact hxv ⟨j, by simpa [H] using he.symm⟩
    have hsub : {i, j} ⊆ f := by
      rw [hfk]
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton, true_or, or_true, true_and]
    refine ⟨i, j, ⟨hij, f, hf, hsub, ?_⟩, ?_⟩
    · intro g hg hgsub
      by_contra hne
      obtain ⟨l, hgl, hil, hjl, hdl⟩ := triangle_face_with_edge hp hg
        (hgsub (Finset.mem_insert_self _ _))
        (hgsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hij
      have hkl : k ≠ l := fun h => hne (hgl.trans (h ▸ hfk.symm))
      have hfg : f ∩ g = {i, j} := by
        rw [hfk, hgl]
        ext a
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨ha | ha | ha, hb | hb | hb⟩
          all_goals first | exact Or.inl (by assumption) | exact Or.inr (by assumption) |
            exact (hkl (ha.symm.trans hb)).elim
        · rintro (rfl | rfl) <;> simp
      have hre := hp.2.2 f hf g hg
      rw [hfg, faceHull_pair p, hfk, hgl, faceHull_eq_triangle p hij hik hjk,
        faceHull_eq_triangle p hij hil hjl] at hre
      have hnhds := two_triangles_nhds_at_common_edge hd hdl hre.le hpos hlt
      apply hx.2
      apply mem_interior_iff_mem_nhds.mpr
      rw [he]
      apply Filter.mem_of_superset hnhds
      rw [← faceHull_eq_triangle p hij hik hjk, ← faceHull_eq_triangle p hij hil hjl, ← hfk, ← hgl]
      exact union_subset (fun y hy => mem_iUnion₂.mpr ⟨f, hf, hy⟩)
        (fun y hy => mem_iUnion₂.mpr ⟨g, hg, hy⟩)
    · rw [he, faceHull_pair, segment_eq_image_lineMap]
      exact mem_image_of_mem _ ⟨hpos.le, hlt.le⟩
  obtain ⟨i, j, k, hk, hd⟩ := hp.2.1 f hf
  have hij : i ≠ j := by rintro rfl; exact hd (by simp [doubledSignedArea])
  have hik : i ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea])
  have hjk : j ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea]; ring)
  by_cases hwk : w k = 0
  · exact hex i j k hij hik hjk hk hd hwk
  by_cases hwi : w i = 0
  · exact hex j k i hjk hij.symm hik.symm (hk.trans (by ext; simp [or_comm, or_left_comm]))
      (by rwa [← doubledSignedArea_cycle]) hwi
  by_cases hwj : w j = 0
  · exact hex k i j hik.symm hjk.symm hij
      (hk.trans (by ext; simp [or_comm, or_left_comm]))
      (by rw [doubledSignedArea_cycle]; exact hd) hwj
  have hw' : w ∈ faceWeights {i, j, k} := hk ▸ hw
  have hsum : w i + w j + w k = 1 := by
    have H := hw'.1.2
    rw [← Finset.sum_subset (Finset.subset_univ {i, j, k})
      (fun l _ hl => hw'.2 l hl)] at H
    simpa [hij, hik, hjk, add_assoc] using H
  have hpt : (w j, w k) ∈ interior triangleUV := by
    rw [interior_triangleUV]
    refine ⟨lt_of_le_of_ne (hw.1.1 j) (Ne.symm hwj),
      lt_of_le_of_ne (hw.1.1 k) (Ne.symm hwk), ?_⟩
    have H := lt_of_le_of_ne (hw.1.1 i) (Ne.symm hwi)
    change w j + w k < 1
    linarith
  have Hint : x ∈ interior (FaceHull p f) := by
    rw [hk, faceHull_eq_triangle p hij hik hjk]
    let e := triangleHomeomorph (p i) (p j) (p k) hd
    change x ∈ interior (e '' triangleUV)
    rw [← e.image_interior]
    exact ⟨(w j, w k), hpt, (barycenter_triangleMap hij hik hjk hw').symm.trans hwx⟩
  exact (hx.2 (interior_mono (fun _ hy => mem_iUnion₂.mpr ⟨f, hf, hy⟩) Hint)).elim

theorem frontier_meshRegion {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (hp : MeshEmbedding mesh p) (hfaces : mesh.faces.Nonempty) :
    frontier (MeshRegion mesh p) = ⋃ ij : {ij : Fin mesh.vertexCount × Fin mesh.vertexCount //
      IsExposedEdge mesh ij.1 ij.2}, FaceHull p {ij.val.1, ij.val.2} := by
  classical
  let F := {ij : Fin mesh.vertexCount × Fin mesh.vertexCount // IsExposedEdge mesh ij.1 ij.2}
  let C := ⋃ ij : F, FaceHull p {ij.val.1, ij.val.2}
  change frontier (MeshRegion mesh p) = C
  have hC : IsClosed C := isClosed_iUnion_of_finite fun ij => isClosed_faceHull p _
  apply Subset.antisymm
  · apply frontier_subset_closed_of_off_finite (meshRegion_isClosed p)
      (regular_meshRegion hp hfaces).2.2 hC (Finset.univ.image p)
    intro x hx
    by_cases hxv : x ∈ range p
    · obtain ⟨i, rfl⟩ := hxv
      exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · obtain ⟨i, j, hedge, h⟩ := frontier_off_vertices_has_exposed_edge hp hx hxv
      exact Or.inl (mem_iUnion.mpr ⟨⟨(i, j), hedge⟩, h⟩)
  · exact iUnion_subset fun ij => exposed_faceHull_subset_frontier hp ij.property

def exposedWeights (mesh : Mesh) : Set (Fin mesh.vertexCount → ℝ) :=
  ⋃ ij : {ij : Fin mesh.vertexCount × Fin mesh.vertexCount // IsExposedEdge mesh ij.1 ij.2},
    faceWeights {ij.val.1, ij.val.2}

noncomputable def exposedWeightsHomeomorph {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (hp : MeshEmbedding mesh p) (hfaces : mesh.faces.Nonempty) :
    exposedWeights mesh ≃ₜ frontier (MeshRegion mesh p) := by
  let W := exposedWeights mesh
  have hc : IsCompact W := isCompact_iUnion fun ij => isCompact_faceWeights _
  let : CompactSpace W := isCompact_iff_compactSpace.mp hc
  let f : W → frontier (MeshRegion mesh p) := fun w => ⟨barycenter p w.val, by
    obtain ⟨ij, hj⟩ := mem_iUnion.mp w.property
    exact exposed_faceHull_subset_frontier hp ij.property
      (mem_faceHull_iff_weights.mpr ⟨w.val, hj, rfl⟩)⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    unfold barycenter
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const
  have hi : Function.Injective f := by
    intro u v he
    obtain ⟨ij, hj⟩ := mem_iUnion.mp u.property
    obtain ⟨kl, hk⟩ := mem_iUnion.mp v.property
    obtain ⟨_, a, ha, hsa, _⟩ := ij.property
    obtain ⟨_, b, hb, hsb, _⟩ := kl.property
    apply Subtype.ext
    exact mesh_weights_unique hp ha hb (faceWeights_mono hsa hj) (faceWeights_mono hsb hk)
      (congrArg Subtype.val he)
  have hs : Function.Surjective f := by
    intro x
    have H := Eq.mp (congrArg (fun s : Set Coordinates => x.val ∈ s)
      (frontier_meshRegion hp hfaces)) x.property
    obtain ⟨ij, hij⟩ := mem_iUnion.mp H
    obtain ⟨w, hw, hwe⟩ := mem_faceHull_iff_weights.mp hij
    exact ⟨⟨w, mem_iUnion.mpr ⟨ij, hw⟩⟩, Subtype.ext hwe⟩
  exact (Equiv.ofBijective f ⟨hi, hs⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap

theorem mesh_polygon {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (href : IsReferenceTriangulation mesh) (hp : MeshEmbedding mesh p) :
    IsPolygon (planeCoordinates ⁻¹' MeshRegion mesh p) := by
  classical
  let q := ReferencePoints mesh.vertexCount
  let ref : Set Plane := planeCoordinates ⁻¹' MeshRegion mesh q
  have hfaces := reference_faces_nonempty href
  let c := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  have hrefc : Convex ℝ ref := by
    change Convex ℝ (c ⁻¹' MeshRegion mesh q)
    rw [href.2.2, faceHull_eq_convexHull]
    exact (convex_convexHull ℝ _).linear_preimage c.toLinearMap
  have hpref := regular_meshRegion href.2.1 hfaces
  have hrefi : (interior ref).Nonempty := by
    rw [← planeCoordinates.preimage_interior]
    exact hpref.2.1.preimage planeCoordinates.surjective
  have hrefb : Bornology.IsBounded ref :=
    (planeCoordinates.isCompact_preimage.mpr hpref.1).isBounded
  obtain ⟨e, _, _, he⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hrefc hrefi hrefb
  let fromSphere (x : Metric.sphere (0 : Plane) 1) : frontier (MeshRegion mesh q) :=
    ⟨planeCoordinates (e.symm x.val), by
      have H : e.symm x.val ∈ frontier ref := by
        have hx := Eq.mpr (congrArg (fun s : Set Plane => x.val ∈ s) he) x.property
        obtain ⟨y, hy, hyx⟩ := hx
        rw [← hyx, e.symm_apply_apply]
        exact hy
      rwa [← planeCoordinates.preimage_frontier] at H⟩
  have hfrom : Continuous fromSphere :=
    (planeCoordinates.continuous.comp (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _
  have hfrominj : Function.Injective fromSphere := by
    intro u v h
    exact Subtype.ext (e.symm.injective (planeCoordinates.injective (congrArg Subtype.val h)))
  have hfromsurj : Function.Surjective fromSphere := by
    intro y
    have h : planeCoordinates.symm y.val ∈ frontier ref := by
      rw [← planeCoordinates.preimage_frontier]
      exact planeCoordinates.apply_symm_apply y.val ▸ y.property
    let x : Metric.sphere (0 : Plane) 1 :=
      ⟨e (planeCoordinates.symm y.val), he ▸ mem_image_of_mem e h⟩
    exact ⟨x, Subtype.ext (by simp [fromSphere, x])⟩
  let E := (exposedWeightsHomeomorph href.2.1 hfaces).symm.trans (exposedWeightsHomeomorph hp hfaces)
  let boundary (x : Metric.sphere (0 : Plane) 1) : Plane :=
    planeCoordinates.symm (E (fromSphere x)).val
  have hboundary : range boundary = frontier (planeCoordinates ⁻¹' MeshRegion mesh p) := by
    rw [← planeCoordinates.preimage_frontier]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      simpa only [mem_preimage, boundary, Homeomorph.apply_symm_apply] using (E (fromSphere y)).property
    · intro hx
      obtain ⟨y, hy⟩ := E.surjective ⟨planeCoordinates x, hx⟩
      obtain ⟨z, rfl⟩ := hfromsurj y
      exact ⟨z, by simp [boundary, hy]⟩
  let F := {ij : Fin mesh.vertexCount × Fin mesh.vertexCount // IsExposedEdge mesh ij.1 ij.2}
  let idx := (Fintype.equivFin F).symm
  let a (j : Fin (Fintype.card F)) := planeCoordinates.symm (p (idx j).val.1)
  let b (j : Fin (Fintype.card F)) := planeCoordinates.symm (p (idx j).val.2)
  apply mesh_polygon_of_boundary hp hfaces
  refine ⟨boundary, Fintype.card F, a, b, ?_, ?_, hboundary, ?_⟩
  · exact planeCoordinates.symm.continuous.comp
      (continuous_subtype_val.comp (E.continuous.comp hfrom))
  · intro x y heq
    exact hfrominj (E.injective (Subtype.ext (planeCoordinates.symm.injective heq)))
  · rw [← planeCoordinates.preimage_frontier, frontier_meshRegion hp hfaces]
    simp only [faceHull_pair, preimage_iUnion]
    have hseg (i j : Fin mesh.vertexCount) :
        planeCoordinates ⁻¹' segment ℝ (p i) (p j) =
          segment ℝ (planeCoordinates.symm (p i)) (planeCoordinates.symm (p j)) := by
      rw [← congrFun (Homeomorph.image_symm planeCoordinates)]
      exact image_segment ℝ c.symm.toLinearMap.toAffineMap (p i) (p j)
    simp_rw [hseg]
    exact (idx.surjective.iUnion_comp fun ij => segment ℝ
      (planeCoordinates.symm (p ij.val.1)) (planeCoordinates.symm (p ij.val.2))).symm

theorem realizable_of_criterion {n : ℕ} {edges : Finset (Finset (Fin n))}
    (h : PassesFinitePatchCriterion edges) : IsRealizable edges := by
  apply realizable_of_criterion_of_geometry h _ goodCode_area
  intro code p hg hp v
  exact mesh_polygon (hg.2.2.2.1 v) ((hg.2.2.2.2.2 p hp).1 v)

theorem equivalence_of_polygon_triangulation
    (triangulate : ∀ P : Set Plane, IsPolygon P →
      ∃ (mesh : Mesh) (p : Fin mesh.vertexCount → Coordinates),
        IsReferenceTriangulation mesh ∧ MeshEmbedding mesh p ∧
          P = planeCoordinates ⁻¹' MeshRegion mesh p) :
    type_of% @OMA.S_mo_100554.main := by
  intro n edges
  exact ⟨fun h => criterion_of_realizable_of_triangulations h triangulate,
    realizable_of_criterion⟩

end Mo100554

/-! ## Convex reference meshes and subdivision by chords -/

namespace Mo100554

variable {m : ℕ}

theorem faceHull_mono {p : Fin m → Coordinates} {s t : Finset (Fin m)} (h : s ⊆ t) :
    FaceHull p s ⊆ FaceHull p t := by
  rw [faceHull_eq_convexHull, faceHull_eq_convexHull]
  exact convexHull_mono (image_mono h)

theorem faceHull_inter_subfaces {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (hp : MeshEmbedding mesh p) {s t u v : Finset (Fin mesh.vertexCount)}
    (hs : s ∈ mesh.faces) (ht : t ∈ mesh.faces) (hu : u ⊆ s) (hv : v ⊆ t) :
    FaceHull p u ∩ FaceHull p v = FaceHull p (u ∩ v) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_faceHull_iff_weights.mp hx.1
    obtain ⟨b, hb, he⟩ := mem_faceHull_iff_weights.mp hx.2
    have H := mesh_weights_unique hp hs ht (faceWeights_mono hu ha) (faceWeights_mono hv hb) he.symm
    subst b
    refine mem_faceHull_iff_weights.mpr ⟨a, ⟨ha.1, ?_⟩, rfl⟩
    intro i hi
    by_cases hiu : i ∈ u
    · exact hb.2 i (fun hiv => hi (Finset.mem_inter.mpr ⟨hiu, hiv⟩))
    · exact ha.2 i hiu
  · exact subset_inter (faceHull_mono Finset.inter_subset_left)
      (faceHull_mono Finset.inter_subset_right)

/-- The two vertex sets obtained by inserting the chord between `i` and `j`. -/
def betweenVertices (V : Finset (Fin m)) (i j : Fin m) : Finset (Fin m) :=
  V.filter fun k => i ≤ k ∧ k ≤ j

def aroundVertices (V : Finset (Fin m)) (i j : Fin m) : Finset (Fin m) :=
  V.filter fun k => k ≤ i ∨ j ≤ k

theorem between_union_around (V : Finset (Fin m)) (i j : Fin m) :
    betweenVertices V i j ∪ aroundVertices V i j = V := by
  ext k
  simp only [betweenVertices, aroundVertices, Finset.mem_union, Finset.mem_filter]
  constructor
  · exact fun h => h.elim And.left And.left
  · intro hk
    by_cases h1 : i ≤ k
    · by_cases h2 : k ≤ j
      · exact Or.inl ⟨hk, h1, h2⟩
      · exact Or.inr ⟨hk, Or.inr (le_of_not_ge h2)⟩
    · exact Or.inr ⟨hk, Or.inl (le_of_not_ge h1)⟩

noncomputable def parabolaChord (a b : ℝ) : Coordinates →ᵃ[ℝ] ℝ :=
  AffineMap.mk' (fun x => x 1 - (a + b) * x 0 + a * b)
    (LinearMap.proj 1 - (a + b) • LinearMap.proj 0) 0 (by
      intro x
      simp [vsub_eq_sub, vadd_eq_add])

@[simp] theorem parabolaChord_apply (a b : ℝ) (x : Coordinates) :
    parabolaChord a b x = x 1 - (a + b) * x 0 + a * b := rfl

@[simp] theorem reference_x (i : Fin m) : ReferencePoints m i 0 = i.val := by
  simp [ReferencePoints]

@[simp] theorem reference_y (i : Fin m) : ReferencePoints m i 1 = (i.val : ℝ)^2 := by
  simp [ReferencePoints]

theorem parabolaChord_ref (a b : ℝ) (i : Fin m) :
    parabolaChord a b (ReferencePoints m i) = ((i.val : ℝ) - a) * ((i.val : ℝ) - b) := by
  simp
  ring

theorem reference_injective : Function.Injective (ReferencePoints m) := by
  intro i j h
  have H := congrFun h 0
  simp only [reference_x, Nat.cast_inj] at H
  exact Fin.ext H

theorem reference_nondegenerate {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    doubledSignedArea (ReferencePoints m i) (ReferencePoints m j) (ReferencePoints m k) ≠ 0 := by
  have H (a b : Fin m) (h : a ≠ b) : (b.val : ℝ) - a.val ≠ 0 := by
    simpa [sub_eq_zero, Fin.ext_iff] using h.symm
  simp only [doubledSignedArea, reference_x, reference_y]
  rw [show ((j.val : ℝ) - i.val) * ((k.val : ℝ)^2 - (i.val : ℝ)^2) -
      ((j.val : ℝ)^2 - (i.val : ℝ)^2) * ((k.val : ℝ) - i.val) =
        ((j.val : ℝ) - i.val) * ((k.val : ℝ) - i.val) * ((k.val : ℝ) - j.val) by ring]
  exact mul_ne_zero (mul_ne_zero (H i j hij) (H i k hik)) (H j k hjk)

theorem faceHull_affine {p : Fin m → Coordinates} {V : Finset (Fin m)}
    (f : Coordinates →ᵃ[ℝ] ℝ) {W : Set ℝ} (hc : Convex ℝ W)
    (h : ∀ i ∈ V, f (p i) ∈ W) : FaceHull p V ⊆ f ⁻¹' W := by
  rw [faceHull_eq_convexHull]
  apply convexHull_min _ (hc.affine_preimage f)
  rintro x ⟨i, hi, rfl⟩
  exact h i hi

theorem reference_hull_tangent {V : Finset (Fin m)} {x : Coordinates}
    (hx : x ∈ FaceHull (ReferencePoints m) V) (a : ℝ) : 0 ≤ parabolaChord a a x := by
  apply faceHull_affine (parabolaChord a a) (convex_Ici (0 : ℝ)) _ hx
  intro i hi
  rw [mem_Ici, parabolaChord_ref]
  exact mul_self_nonneg _

theorem reference_hull_on_chord {V : Finset (Fin m)} {x : Coordinates} {i j : Fin m}
    (hij : i < j) (hx : x ∈ FaceHull (ReferencePoints m) V)
    (hz : parabolaChord i.val j.val x = 0) :
    x ∈ FaceHull (ReferencePoints m) {i, j} := by
  have hi := reference_hull_tangent hx i.val
  have hj := reference_hull_tangent hx j.val
  have hij' : (i.val : ℝ) < j.val := by exact_mod_cast hij
  simp only [parabolaChord_apply] at hz hi hj
  have h₀ : (i.val : ℝ) ≤ x 0 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hij')
    show 0 ≤ (x 0 - (i.val : ℝ)) * ((j.val : ℝ) - i.val)
    calc
      0 ≤ x 1 - ((i.val : ℝ) + i.val) * x 0 + (i.val : ℝ) * i.val := hi
      _ = _ := by linear_combination hz
  have h₁ : x 0 ≤ (j.val : ℝ) := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hij')
    show 0 ≤ ((j.val : ℝ) - x 0) * ((j.val : ℝ) - i.val)
    calc
      0 ≤ x 1 - ((j.val : ℝ) + j.val) * x 0 + (j.val : ℝ) * j.val := hj
      _ = _ := by linear_combination hz
  rw [faceHull_pair, segment_eq_image_lineMap]
  refine ⟨(x 0 - (i.val : ℝ)) / ((j.val : ℝ) - i.val), ⟨by positivity, ?_⟩, ?_⟩
  · exact (div_le_one (sub_pos.mpr hij')).mpr (sub_le_sub_right h₁ _)
  · ext k
    fin_cases k <;> simp [AffineMap.lineMap_apply_module] <;>
      field_simp [ne_of_gt (sub_pos.mpr hij')] <;> ring_nf at hz ⊢
    all_goals nlinarith [congrArg (fun z : ℝ => z * (j.val : ℝ)) hz,
        congrArg (fun z : ℝ => z * (i.val : ℝ)) hz]

theorem reference_hull_between_nonpos (V : Finset (Fin m)) (i j : Fin m) :
    FaceHull (ReferencePoints m) (betweenVertices V i j) ⊆ (parabolaChord i.val j.val) ⁻¹' Iic 0 := by
  apply faceHull_affine _ (convex_Iic (0 : ℝ))
  intro k hk
  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hk
  rw [mem_Iic, parabolaChord_ref]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast h1))
    (sub_nonpos.mpr (by exact_mod_cast h2))

theorem reference_hull_around_nonneg (V : Finset (Fin m)) (i j : Fin m) (hij : i < j) :
    FaceHull (ReferencePoints m) (aroundVertices V i j) ⊆ (parabolaChord i.val j.val) ⁻¹' Ici 0 := by
  apply faceHull_affine _ (convex_Ici (0 : ℝ))
  intro k hk
  obtain ⟨_, h1 | h2⟩ := Finset.mem_filter.mp hk
  · rw [mem_Ici, parabolaChord_ref]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h1))
      (sub_nonpos.mpr (by exact_mod_cast (h1.trans hij.le)))
  · rw [mem_Ici, parabolaChord_ref]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (hij.le.trans h2)))
      (sub_nonneg.mpr (by exact_mod_cast h2))

theorem chord_subset_vertex_parts {V : Finset (Fin m)} {i j : Fin m}
    (hi : i ∈ V) (hj : j ∈ V) (hij : i ≤ j) :
    {i, j} ⊆ betweenVertices V i j ∧ {i, j} ⊆ aroundVertices V i j := by
  simp [betweenVertices, aroundVertices, Finset.insert_subset_iff, hi, hj, hij]

theorem reference_hull_split_inter {V : Finset (Fin m)} {i j : Fin m}
    (hi : i ∈ V) (hj : j ∈ V) (hij : i < j) :
    FaceHull (ReferencePoints m) (betweenVertices V i j) ∩
      FaceHull (ReferencePoints m) (aroundVertices V i j) = FaceHull (ReferencePoints m) {i, j} := by
  have h := chord_subset_vertex_parts hi hj hij.le
  apply Subset.antisymm _ (subset_inter (faceHull_mono h.1) (faceHull_mono h.2))
  rintro x ⟨ha, hb⟩
  exact reference_hull_on_chord hij ha
    (le_antisymm (reference_hull_between_nonpos V i j ha) (reference_hull_around_nonneg V i j hij hb))

theorem segment_split {x y z : Coordinates} (hz : z ∈ segment ℝ x y) :
    segment ℝ x y ⊆ segment ℝ x z ∪ segment ℝ z y := by
  rw [segment_eq_image_lineMap] at hz ⊢
  obtain ⟨t, ht, rfl⟩ := hz
  rintro _ ⟨u, hu, rfl⟩
  have main (a b : Coordinates) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 ≤ t) :
      AffineMap.lineMap a b s ∈ segment ℝ a (AffineMap.lineMap a b t) := by
    rw [segment_eq_image_lineMap]
    rcases eq_or_lt_of_le ht with rfl | ht
    · have h : s = 0 := le_antisymm hst hs
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp [h]
    · refine ⟨s / t, ⟨div_nonneg hs ht.le, (div_le_one ht).mpr hst⟩, ?_⟩
      ext k
      simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [ht.ne']
      ring
  by_cases h : u ≤ t
  · exact Or.inl (main x y hu.1 h ht.1)
  · right
    rw [segment_symm]
    have swap (s : ℝ) : AffineMap.lineMap y x (1 - s) = AffineMap.lineMap x y s := by
      ext k
      simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simpa only [swap] using main y x (sub_nonneg.mpr hu.2)
      (sub_le_sub_left (le_of_not_ge h) 1) (sub_nonneg.mpr ht.2)

theorem reference_hull_split_union {V : Finset (Fin m)} {i j : Fin m}
    (hi : i ∈ V) (hj : j ∈ V) (hij : i < j) :
    FaceHull (ReferencePoints m) (betweenVertices V i j) ∪
      FaceHull (ReferencePoints m) (aroundVertices V i j) = FaceHull (ReferencePoints m) V := by
  let p := ReferencePoints m
  let A := betweenVertices V i j
  let B := aroundVertices V i j
  have hAV : A ⊆ V := Finset.filter_subset _ _
  have hBV : B ⊆ V := Finset.filter_subset _ _
  have hchord := chord_subset_vertex_parts hi hj hij.le
  have hA : Convex ℝ (FaceHull p A) := by rw [faceHull_eq_convexHull]; exact convex_convexHull ..
  have hB : Convex ℝ (FaceHull p B) := by rw [faceHull_eq_convexHull]; exact convex_convexHull ..
  apply Subset.antisymm (union_subset (faceHull_mono hAV) (faceHull_mono hBV))
  suffices h : Convex ℝ (FaceHull p A ∪ FaceHull p B) by
    rw [faceHull_eq_convexHull]
    apply convexHull_min _ h
    rintro _ ⟨k, hk, rfl⟩
    have H := Finset.mem_union.mp ((between_union_around V i j).symm ▸ hk)
    exact H.imp (vertex_mem_faceHull p) (vertex_mem_faceHull p)
  have cross {a b : Coordinates} (ha : a ∈ FaceHull p A) (hb : b ∈ FaceHull p B) :
      segment ℝ a b ⊆ FaceHull p A ∪ FaceHull p B := by
    let f := parabolaChord i.val j.val
    have hl : f a ≤ 0 := reference_hull_between_nonpos V i j ha
    have hr : 0 ≤ f b := reference_hull_around_nonneg V i j hij hb
    have he : 0 ∈ f '' segment ℝ a b := by
      rw [image_segment ℝ f, segment_eq_Icc (hl.trans hr)]
      exact ⟨hl, hr⟩
    obtain ⟨z, hz, hz0⟩ := he
    have hc : Convex ℝ (FaceHull p V) := by rw [faceHull_eq_convexHull]; exact convex_convexHull ..
    have hzc := reference_hull_on_chord hij
      (hc.segment_subset (faceHull_mono hAV ha) (faceHull_mono hBV hb) hz) hz0
    exact (segment_split hz).trans (union_subset_union
      (hA.segment_subset ha (faceHull_mono hchord.1 hzc))
      (hB.segment_subset (faceHull_mono hchord.2 hzc) hb))
  apply convex_iff_segment_subset.mpr
  intro a ha b hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hA.segment_subset ha hb).trans subset_union_left
  · exact cross ha hb
  · rw [segment_symm]; exact cross hb ha
  · exact (hB.segment_subset ha hb).trans subset_union_right


abbrev smallMesh (m : ℕ) (fs : Finset (Finset (Fin m))) : Mesh := ⟨m, fs⟩

theorem meshRegion_union (p : Fin m → Coordinates) (f g : Finset (Finset (Fin m))) :
    MeshRegion (smallMesh m (f ∪ g)) p =
      MeshRegion (smallMesh m f) p ∪ MeshRegion (smallMesh m g) p := by
  ext x
  simp only [MeshRegion, smallMesh, mem_iUnion₂, mem_union]
  constructor
  · rintro ⟨t, h, ht⟩
    exact (Finset.mem_union.mp h).imp (fun H => ⟨t, H, ht⟩) (fun H => ⟨t, H, ht⟩)
  · rintro (⟨t, h, ht⟩ | ⟨t, h, ht⟩)
    · exact ⟨t, Finset.mem_union.mpr (Or.inl h), ht⟩
    · exact ⟨t, Finset.mem_union.mpr (Or.inr h), ht⟩

theorem meshEmbedding_union {p : Fin m → Coordinates} {f g : Finset (Finset (Fin m))}
    {d : Finset (Fin m)} (hf : MeshEmbedding (smallMesh m f) p)
    (hg : MeshEmbedding (smallMesh m g) p)
    (hfd : ∃ t ∈ f, d ⊆ t) (hgd : ∃ t ∈ g, d ⊆ t)
    (hfg : MeshRegion (smallMesh m f) p ∩ MeshRegion (smallMesh m g) p ⊆ FaceHull p d) :
    MeshEmbedding (smallMesh m (f ∪ g)) p := by
  obtain ⟨f₀, hf₀, hdf₀⟩ := hfd
  obtain ⟨g₀, hg₀, hdg₀⟩ := hgd
  refine ⟨hf.1, ?_, ?_⟩
  · intro t ht
    exact (Finset.mem_union.mp ht).elim (hf.2.1 t) (hg.2.1 t)
  · have cross : ∀ s ∈ f, ∀ t ∈ g, FaceHull p s ∩ FaceHull p t = FaceHull p (s ∩ t) := by
      intro s hs t ht
      apply Subset.antisymm _ (subset_inter (faceHull_mono Finset.inter_subset_left)
        (faceHull_mono Finset.inter_subset_right))
      rintro x ⟨hxs, hxt⟩
      have hxd := hfg ⟨mem_iUnion₂.mpr ⟨s, hs, hxs⟩, mem_iUnion₂.mpr ⟨t, ht, hxt⟩⟩
      have has : x ∈ FaceHull p (s ∩ d) := by
        exact (faceHull_inter_subfaces hf hs hf₀ (Finset.Subset.refl s) hdf₀) ▸
          show x ∈ FaceHull p s ∩ FaceHull p d from ⟨hxs, hxd⟩
      have hat : x ∈ FaceHull p (t ∩ d) := by
        exact (faceHull_inter_subfaces hg ht hg₀ (Finset.Subset.refl t) hdg₀) ▸
          show x ∈ FaceHull p t ∩ FaceHull p d from ⟨hxt, hxd⟩
      apply faceHull_mono (s := (s ∩ d) ∩ (t ∩ d))
      · exact fun a ha => Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1,
            (Finset.mem_inter.mp (Finset.mem_inter.mp ha).2).1⟩
      · exact (faceHull_inter_subfaces hf hf₀ hf₀ (u := s ∩ d) (v := t ∩ d)
          (Finset.inter_subset_right.trans hdf₀) (Finset.inter_subset_right.trans hdf₀)) ▸
          show x ∈ FaceHull p (s ∩ d) ∩ FaceHull p (t ∩ d) from ⟨has, hat⟩
    intro s hs t ht
    rcases Finset.mem_union.mp hs with hs | hs <;> rcases Finset.mem_union.mp ht with ht | ht
    · exact hf.2.2 s hs t ht
    · exact cross s hs t ht
    · rw [inter_comm, Finset.inter_comm]; exact cross t ht s hs
    · exact hg.2.2 s hs t ht

/-- An edge in the cycle obtained by following the increasing order and then closing it. -/
def CyclicEdge (V : Finset (Fin m)) (a b : Fin m) : Prop :=
  a ∈ V ∧ b ∈ V ∧ a < b ∧
    ((∀ k ∈ V, ¬ (a < k ∧ k < b)) ∨ (∀ k ∈ V, a ≤ k ∧ k ≤ b))

theorem CyclicEdge.of_subset {V U : Finset (Fin m)} {a b : Fin m}
    (h : CyclicEdge V a b) (hUV : U ⊆ V) (ha : a ∈ U) (hb : b ∈ U) :
    CyclicEdge U a b := by
  refine ⟨ha, hb, h.2.2.1, h.2.2.2.imp ?_ ?_⟩ <;> exact fun H k hk => H k (hUV hk)

theorem CyclicEdge.in_split {V : Finset (Fin m)} {i j a b : Fin m}
    (hi : i ∈ V) (hj : j ∈ V) (_hij : i < j) (h : CyclicEdge V a b) :
    CyclicEdge (betweenVertices V i j) a b ∨ CyclicEdge (aroundVertices V i j) a b := by
  have ⟨ha, hb, hab, he⟩ := h
  have hv : (i ≤ a ∧ b ≤ j) ∨ ((a ≤ i ∨ j ≤ a) ∧ (b ≤ i ∨ j ≤ b)) := by
    rcases he with hgap | hspan
    · by_cases h₁ : i ≤ a ∧ b ≤ j
      · exact Or.inl h₁
      · have hai := hgap i hi
        have haj := hgap j hj
        right
        simp only [Fin.le_def, Fin.lt_def] at *
        omega
    · obtain ⟨hai, hib⟩ := hspan i hi
      obtain ⟨haj, hjb⟩ := hspan j hj
      exact Or.inr ⟨Or.inl hai, Or.inr hjb⟩
  rcases hv with ⟨hia, hbj⟩ | ⟨hao, hbo⟩
  · exact Or.inl (h.of_subset (Finset.filter_subset _ _)
      (Finset.mem_filter.mpr ⟨ha, hia, hab.le.trans hbj⟩)
      (Finset.mem_filter.mpr ⟨hb, hia.trans hab.le, hbj⟩))
  · exact Or.inr (h.of_subset (Finset.filter_subset _ _)
      (Finset.mem_filter.mpr ⟨ha, hao⟩) (Finset.mem_filter.mpr ⟨hb, hbo⟩))

theorem chord_cyclicEdges {V : Finset (Fin m)} {i j : Fin m}
    (hi : i ∈ V) (hj : j ∈ V) (hij : i < j) :
    CyclicEdge (betweenVertices V i j) i j ∧ CyclicEdge (aroundVertices V i j) i j := by
  obtain ⟨h₁, h₂⟩ := chord_subset_vertex_parts hi hj hij.le
  have H (s : Finset (Fin m)) (h : {i, j} ⊆ s) : i ∈ s ∧ j ∈ s :=
    ⟨h (Finset.mem_insert_self ..), h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  refine ⟨⟨(H _ h₁).1, (H _ h₁).2, hij, Or.inr ?_⟩,
    ⟨(H _ h₂).1, (H _ h₂).2, hij, Or.inl ?_⟩⟩
  · exact fun k hk => (Finset.mem_filter.mp hk).2
  · intro k hk hh
    exact ((Finset.mem_filter.mp hk).2).elim (not_le_of_gt hh.1) (not_le_of_gt hh.2)

/-- A recursive subdivision by chords, with disjoint pieces meeting along each common chord. -/
inductive PolygonSubdivision (p : Fin m → Coordinates) : Finset (Fin m) → Set Coordinates → Prop
  | triangle {i j k : Fin m} (hn : doubledSignedArea (p i) (p j) (p k) ≠ 0) :
      PolygonSubdivision p {i, j, k} (FaceHull p {i, j, k})
  | split {V : Finset (Fin m)} {i j : Fin m} {A B : Set Coordinates}
      (hi : i ∈ V) (hj : j ∈ V) (hij : i < j) (hne : ¬ CyclicEdge V i j)
      (ha : PolygonSubdivision p (betweenVertices V i j) A)
      (hb : PolygonSubdivision p (aroundVertices V i j) B)
      (hab : A ∩ B = FaceHull p {i, j}) : PolygonSubdivision p V (A ∪ B)

theorem subdivision_mesh {p : Fin m → Coordinates} {V : Finset (Fin m)} {A : Set Coordinates}
    (hp : Function.Injective p) (h : PolygonSubdivision p V A) :
    ∃ f : Finset (Finset (Fin m)),
      MeshEmbedding (smallMesh m f) p ∧ MeshEmbedding (smallMesh m f) (ReferencePoints m) ∧
      MeshRegion (smallMesh m f) p = A ∧
      MeshRegion (smallMesh m f) (ReferencePoints m) = FaceHull (ReferencePoints m) V ∧
      ∀ i j, CyclicEdge V i j → ∃ t ∈ f, {i, j} ⊆ t := by
  classical
  induction h with
  | @triangle i j k hd =>
    let t : Finset (Fin m) := {i, j, k}
    have base (q : Fin m → Coordinates) (hi : Function.Injective q)
        (hdet : doubledSignedArea (q i) (q j) (q k) ≠ 0) :
        MeshEmbedding (smallMesh m {t}) q := by
      refine ⟨hi, ?_, ?_⟩
      · intro w hw
        exact ⟨i, j, k, Finset.mem_singleton.mp hw, hdet⟩
      · intro s hs u hu
        have hs' : s = t := Finset.mem_singleton.mp hs
        have hu' : u = t := Finset.mem_singleton.mp hu
        change FaceHull q s ∩ FaceHull q u = FaceHull q (s ∩ u)
        simp [hs', hu']
    have hij : i ≠ j := by rintro rfl; exact hd (by simp [doubledSignedArea])
    have hik : i ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea])
    have hjk : j ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea]; ring)
    have reg (q : Fin m → Coordinates) : MeshRegion (smallMesh m {t}) q = FaceHull q t := by
      ext x
      change (x ∈ ⋃ f ∈ ({t} : Finset (Finset (Fin m))), FaceHull q f) ↔ x ∈ FaceHull q t
      simp
    refine ⟨{t}, base p hp hd, base _ reference_injective (reference_nondegenerate hij hik hjk),
      reg p, reg _, ?_⟩
    intro a b hab
    exact ⟨t, Finset.mem_singleton_self _, Finset.insert_subset_iff.mpr
      ⟨hab.1, Finset.singleton_subset_iff.mpr hab.2.1⟩⟩
  | @split V i j A B hi hj hij _ ha hb he iha ihb =>
    obtain ⟨f, hf, hfr, hfR, hfref, hfE⟩ := iha
    obtain ⟨g, hg, hgr, hgR, hgref, hgE⟩ := ihb
    obtain ⟨hle, hre⟩ := chord_cyclicEdges hi hj hij
    have hd₁ := hfE i j hle
    have hd₂ := hgE i j hre
    refine ⟨f ∪ g, meshEmbedding_union hf hg hd₁ hd₂ ?_,
      meshEmbedding_union hfr hgr hd₁ hd₂ ?_, ?_, ?_, ?_⟩
    · rw [hfR, hgR, he]
    · rw [hfref, hgref, reference_hull_split_inter hi hj hij]
    · rw [meshRegion_union, hfR, hgR]
    · rw [meshRegion_union, hfref, hgref, reference_hull_split_union hi hj hij]
    · intro a b hab
      rcases hab.in_split hi hj hij with h₁ | h₂
      · obtain ⟨t, ht, hsub⟩ := hfE a b h₁
        exact ⟨t, Finset.mem_union_left _ ht, hsub⟩
      · obtain ⟨t, ht, hsub⟩ := hgE a b h₂
        exact ⟨t, Finset.mem_union_right _ ht, hsub⟩

end Mo100554

/-! ## Cyclic order of a polygonal boundary -/

namespace Mo100554

variable {m : ℕ}

def cycleBoundary (p : Fin m → Coordinates) (V : Finset (Fin m)) : Set Coordinates :=
  ⋃ i, ⋃ j, ⋃ (_ : CyclicEdge V i j), segment ℝ (p i) (p j)

theorem mem_cycleBoundary {p : Fin m → Coordinates} {V : Finset (Fin m)} {x : Coordinates} :
    x ∈ cycleBoundary p V ↔ ∃ i j, CyclicEdge V i j ∧ x ∈ segment ℝ (p i) (p j) := by
  simp [cycleBoundary, mem_iUnion]

/-- The edges of a simple cycle meet only at shared endpoints. -/
structure SimpleCycle (p : Fin m → Coordinates) (V : Finset (Fin m)) : Prop where
  card_ge : 3 ≤ V.card
  at_vertex : ∀ {i j k}, CyclicEdge V i j → k ∈ V → p k ∈ segment ℝ (p i) (p j) → k = i ∨ k = j
  at_edge : ∀ {i j k l}, CyclicEdge V i j → CyclicEdge V k l → (i ≠ k ∨ j ≠ l) →
    segment ℝ (p i) (p j) ∩ segment ℝ (p k) (p l) ⊆
      (p '' (({i, j} : Set (Fin m)) ∩ {k, l}))

noncomputable def circlePlane : Circle ≃ₜ Metric.sphere (0 : Plane) 1 := by
  let e := Complex.orthonormalBasisOneI.repr
  have h : e.toIsometryEquiv '' Metric.sphere (0 : ℂ) 1 = Metric.sphere (0 : Plane) 1 := by
    rw [IsometryEquiv.image_sphere]
    simp [e]
  exact (e.toIsometryEquiv.toHomeomorph.image (Metric.sphere (0 : ℂ) 1)).trans
    (Homeomorph.setCongr h)

private theorem circle_interval {C : Set Coordinates} {boundary : Metric.sphere (0 : Plane) 1 → Plane}
    (hc : Continuous boundary) (hi : Function.Injective boundary)
    (hC : C = planeCoordinates '' range boundary) :
    ∃ γ : ℝ → Coordinates, Continuous γ ∧ InjOn γ (Ico 0 1) ∧ γ 1 = γ 0 ∧ γ '' Ico 0 1 = C := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let e : AddCircle (1 : ℝ) ≃ₜ Metric.sphere (0 : Plane) 1 :=
    (AddCircle.homeomorphCircle one_ne_zero).trans circlePlane
  let g : AddCircle (1 : ℝ) → Coordinates := fun x => planeCoordinates (boundary (e x))
  have hg : Continuous g := planeCoordinates.continuous.comp (hc.comp e.continuous)
  have hgi : Function.Injective g := planeCoordinates.injective.comp (hi.comp e.injective)
  let γ : ℝ → Coordinates := fun t => g (t : AddCircle (1 : ℝ))
  refine ⟨γ, hg.comp (AddCircle.continuous_mk' (1 : ℝ)), ?_, ?_, ?_⟩
  · intro s hs t ht he
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (by simpa only [zero_add] using hs : s ∈ Ico 0 (0 + 1))
      (by simpa only [zero_add] using ht : t ∈ Ico 0 (0 + 1))).mp (hgi he)
  · have h : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by simp
    exact congrArg g h
  · change (fun t : ℝ => g (t : AddCircle (1 : ℝ))) '' Ico 0 1 = C
    rw [← image_image g ((↑) : ℝ → AddCircle (1 : ℝ)) (Ico 0 1)]
    -- image composition and the fundamental interval of the quotient
    rw [show ((↑) '' Ico (0 : ℝ) 1 : Set (AddCircle (1 : ℝ))) = univ by
      simpa only [zero_add] using AddCircle.coe_image_Ico_eq (1 : ℝ) 0]
    rw [hC, image_univ]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact mem_image_of_mem _ (mem_range_self (e z))
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      obtain ⟨w, rfl⟩ := e.surjective z
      exact mem_range_self w

private theorem isClosed_line (a b : Coordinates) : IsClosed (affineSpan ℝ ({a, b} : Set Coordinates) : Set Coordinates) :=
  AffineSubspace.closed_of_finiteDimensional _

private theorem line_inter_finite {a b c d : Coordinates}
    (h : affineSpan ℝ ({a, b} : Set Coordinates) ≠ affineSpan ℝ ({c, d} : Set Coordinates)) :
    ((affineSpan ℝ ({a, b} : Set Coordinates) : Set Coordinates) ∩
      (affineSpan ℝ ({c, d} : Set Coordinates) : Set Coordinates)).Finite := by
  apply Set.Subsingleton.finite
  intro x hx y hy
  by_contra hxy
  apply h
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hx.1 hy.1 hxy).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hx.2 hy.2 hxy)

private theorem preconnected_subset_one_closed {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {S : Set X} (hS : IsPreconnected S) (hne : S.Nonempty) (A : ι → Set X)
    (hc : ∀ i, IsClosed (A i)) (hcov : S ⊆ ⋃ i, A i)
    (hint : ∀ i j, i ≠ j → Disjoint S (A i ∩ A j)) : ∃ i, S ⊆ A i := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
  let B : Set X := ⋃ j : {j // j ≠ i}, A j.val
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j => hc j.val
  have hcov' : S ⊆ A i ∪ B := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hy)
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩)
  have hd : S ∩ (A i ∩ B) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hy, hya, hyb⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hyb
    exact Set.disjoint_left.mp (hint i j.val (Ne.symm j.property)) hy ⟨hya, hj⟩
  refine ⟨i, ((isPreconnected_iff_subset_of_disjoint_closed.mp hS) _ _ (hc i) hB hcov' hd).resolve_right ?_⟩
  exact fun H => (eq_empty_iff_forall_notMem.mp hd) x ⟨hx, hi, H hx⟩

/-- Away from finitely many crossing points, a connected part of the boundary lies in one line. -/
private theorem exceptional_line_points {k : ℕ} (a b : Fin k → Coordinates) :
    ∃ Q : Finset Coordinates, ∀ S : Set Coordinates, S.Nonempty → IsPreconnected S →
      Disjoint S (Q : Set Coordinates) → S ⊆ (⋃ i, segment ℝ (a i) (b i)) →
      ∃ i, S ⊆ (affineSpan ℝ ({a i, b i} : Set Coordinates) : Set Coordinates) := by
  classical
  let L (i : Fin k) := affineSpan ℝ ({a i, b i} : Set Coordinates)
  let T := Finset.univ.image L
  let X (i j : T) : Set Coordinates := if i = j then ∅ else (i.val : Set Coordinates) ∩ (j.val : Set Coordinates)
  let E := ⋃ i : T, ⋃ j : T, X i j
  have hE : E.Finite := by
    apply finite_iUnion
    intro i
    apply finite_iUnion
    intro j
    by_cases h : i = j
    · simp [X, h]
    · obtain ⟨u, hu, he⟩ := Finset.mem_image.mp i.property
      obtain ⟨v, hv, hf⟩ := Finset.mem_image.mp j.property
      have H : L u ≠ L v := fun hn => h (Subtype.ext (he.symm.trans (hn.trans hf)))
      simpa only [X, if_neg h, ← he, ← hf] using line_inter_finite H
  refine ⟨hE.toFinset, ?_⟩
  intro S hne hS hd hcov
  have hclosed (i : T) : IsClosed (i.val : Set Coordinates) := by
    obtain ⟨u, _, he⟩ := Finset.mem_image.mp i.property
    rw [← he]
    exact isClosed_line ..
  have hspan : S ⊆ ⋃ i : T, (i.val : Set Coordinates) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    refine mem_iUnion.mpr ⟨⟨L i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_⟩
    rw [segment_eq_image_lineMap] at hi
    obtain ⟨t, _, rfl⟩ := hi
    exact AffineMap.lineMap_mem_affineSpan_pair ..
  have hdis (i j : T) (hij : i ≠ j) : Disjoint S ((i.val : Set Coordinates) ∩ (j.val : Set Coordinates)) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    apply Set.disjoint_left.mp hd hx
    apply hE.mem_toFinset.mpr
    exact mem_iUnion₂.mpr ⟨i, j, by simpa [X, hij] using hx'⟩
  obtain ⟨l, hl⟩ := preconnected_subset_one_closed hS hne _ hclosed hspan hdis
  obtain ⟨i, _, he⟩ := Finset.mem_image.mp l.property
  refine ⟨i, ?_⟩
  change S ⊆ (L i : Set Coordinates)
  rwa [he]

private theorem image_interval_segment {γ : ℝ → Coordinates} {s t : ℝ} (hst : s < t)
    (hc : Continuous γ) (hi : InjOn γ (Icc s t)) {a b : Coordinates}
    (hline : γ '' Ioo s t ⊆ (affineSpan ℝ ({a,b} : Set Coordinates) : Set Coordinates)) :
    γ '' Icc s t = segment ℝ (γ s) (γ t) := by
  have hline' : γ '' Icc s t ⊆ (affineSpan ℝ ({a,b} : Set Coordinates) : Set Coordinates) := by
    rw [← closure_Ioo hst.ne]
    exact (image_closure_subset_closure_image hc).trans (closure_minimal hline (isClosed_line a b))
  have hs : s ∈ Icc s t := ⟨le_rfl, hst.le⟩
  have ht : t ∈ Icc s t := ⟨hst.le, le_rfl⟩
  have hne : γ s ≠ γ t := fun h => hst.ne (hi hs ht h)
  have he := affineSpan_pair_eq_of_mem_of_mem_of_ne
    (hline' (mem_image_of_mem γ hs)) (hline' (mem_image_of_mem γ ht)) hne
  rw [← he] at hline'
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, γ t k - γ s k ≠ 0 := by
    by_contra! h
    apply hne
    funext k
    exact (sub_eq_zero.mp (h k)).symm
  let q (x : ℝ) := (γ x k - γ s k) / (γ t k - γ s k)
  have r (x : ℝ) (hx : x ∈ Icc s t) : AffineMap.lineMap (γ s) (γ t) (q x) = γ x := by
    obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hline' (mem_image_of_mem γ hx))
    suffices q x = u by rwa [this]
    apply (div_eq_iff hk).mpr
    have H := congrFun hu k
    simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at H
    exact (show γ x k - γ s k = u * (γ t k - γ s k) by linear_combination -H)
  have hq : InjOn q (Icc s t) := fun x hx y hy h => hi hx hy ((r x hx).symm.trans
    ((congrArg (AffineMap.lineMap (γ s) (γ t)) h).trans (r y hy)))
  have hqc : Continuous q := (((continuous_apply k).comp hc).sub continuous_const).div_const _
  have hqs : q s = 0 := by simp [q]
  have hqt : q t = 1 := by simp [q, hk]
  have hmon := hqc.continuousOn.strictMonoOn_of_injOn_Icc hst.le
    (show q s ≤ q t by simp [hqs, hqt]) hq
  have hqim : q '' Icc s t = Icc 0 1 := by
    rw [← uIcc_of_le hst.le, hqc.continuousOn.image_uIcc_of_monotoneOn
      (by rw [uIcc_of_le hst.le]; exact hmon.monotoneOn), hqs, hqt, uIcc_of_le zero_le_one]
  rw [segment_eq_image_lineMap, ← hqim, image_image]
  exact (image_congr (fun x hx => r x hx)).symm

theorem cycleEdge_univ_iff (hm : 3 ≤ m) {i j : Fin m} :
    CyclicEdge Finset.univ i j ↔ i.val + 1 = j.val ∨ (i.val = 0 ∧ j.val + 1 = m) := by
  simp only [CyclicEdge, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
  constructor
  · rintro ⟨hij, hgap | hspan⟩
    · left
      by_contra hn
      have h : i.val + 1 < j.val := by omega
      exact hgap ⟨i.val + 1, by omega⟩ trivial ⟨Nat.lt_succ_self _, h⟩
    · right
      have hx := (hspan ⟨0, by omega⟩ trivial).1
      have hy := (hspan ⟨m - 1, by omega⟩ trivial).2
      change i.val ≤ 0 at hx
      change m - 1 ≤ j.val at hy
      exact ⟨by omega, by omega⟩
  · rintro (h | ⟨h₁, h₂⟩)
    · exact ⟨by omega, Or.inl (fun k hk => by omega)⟩
    · exact ⟨by omega, Or.inr (fun k _ => ⟨by omega, by omega⟩)⟩

private theorem interval_injective_mod {γ : ℝ → Coordinates} (hi : InjOn γ (Ico 0 1))
    (h₁ : γ 1 = γ 0) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (h : γ s = γ t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  rcases eq_or_lt_of_le hs.2 with he | hsl <;> rcases eq_or_lt_of_le ht.2 with hf | htl
  · exact Or.inl (he.trans hf.symm)
  · exact Or.inr (Or.inr ⟨he, hi ⟨ht.1, htl⟩ (by norm_num) (by rwa [he, h₁, eq_comm] at h)⟩)
  · exact Or.inr (Or.inl ⟨hi ⟨hs.1, hsl⟩ (by norm_num) (by rwa [hf, h₁] at h), hf⟩)
  · exact Or.inl (hi ⟨hs.1, hsl⟩ ⟨ht.1, htl⟩ h)

/-- A piecewise linear circle has a cyclic listing of vertices in its topological order. -/
theorem exists_boundary_cycle {C : Set Coordinates} {k : ℕ} (a b : Fin k → Coordinates)
    (hseg : C = ⋃ i, segment ℝ (a i) (b i))
    {γ : ℝ → Coordinates} (hc : Continuous γ) (hi : InjOn γ (Ico 0 1))
    (hγ : γ 1 = γ 0) (hC : γ '' Ico 0 1 = C) :
    ∃ (m : ℕ) (p : Fin m → Coordinates), Function.Injective p ∧ SimpleCycle p Finset.univ ∧
      C = cycleBoundary p Finset.univ := by
  classical
  obtain ⟨Q, hQ⟩ := exceptional_line_points a b
  have hfin : (Ico (0 : ℝ) 1 ∩ γ ⁻¹' (Q : Set Coordinates)).Finite :=
    (Q.finite_toSet.subset (show γ '' (Ico (0 : ℝ) 1 ∩ γ ⁻¹' (Q : Set Coordinates)) ⊆ Q from by
      rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
      exact hx)).of_finite_image (hi.mono inter_subset_left)
  let S : Finset ℝ := {0, 1 / 3, 2 / 3} ∪ hfin.toFinset
  let m := S.card
  have hm : 3 ≤ m := by
    have h : ({0, 1 / 3, 2 / 3} : Finset ℝ).card ≤ S.card := Finset.card_le_card (Finset.subset_union_left)
    have hc₃ : ({0, 1 / 3, 2 / 3} : Finset ℝ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; norm_num),
        Finset.card_insert_of_notMem (by simp; norm_num), Finset.card_singleton]
    exact hc₃ ▸ h
  have hs01 : ∀ x ∈ S, x ∈ Ico (0 : ℝ) 1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num
    · exact (hfin.mem_toFinset.mp hx).1
  let t := S.orderEmbOfFin (rfl : S.card = m)
  let zeroIdx : Fin m := ⟨0, by omega⟩
  have htS (i : Fin m) : t i ∈ S := S.orderEmbOfFin_mem rfl i
  have ht01 (i : Fin m) : t i ∈ Ico (0 : ℝ) 1 := hs01 _ (htS i)
  have htmem (x : ℝ) (hx : x ∈ S) : ∃ i, t i = x := by
    change x ∈ range t
    rw [Finset.range_orderEmbOfFin]
    exact hx
  have ht0 : t zeroIdx = 0 := by
    have h0 : (0 : ℝ) ∈ S := Finset.mem_union_left _ (Finset.mem_insert_self ..)
    obtain ⟨i, hti⟩ := htmem 0 h0
    exact le_antisymm ((t.monotone (show zeroIdx.val ≤ i.val by exact Nat.zero_le _)).trans_eq hti) (ht01 zeroIdx).1
  let next (i : Fin m) : Fin m := if h : i.val + 1 < m then ⟨i.val+1, h⟩ else zeroIdx
  let u (i : Fin m) : ℝ := if h : i.val + 1 < m then t ⟨i.val+1, h⟩ else 1
  let p (i : Fin m) : Coordinates := γ (t i)
  have hpi : Function.Injective p := fun i j he => t.injective (hi (ht01 i) (ht01 j) he)
  have htu (i : Fin m) : t i < u i := by
    dsimp [u]; split
    · exact t.strictMono (show i.val < i.val+1 by omega)
    · exact (ht01 i).2
  have hu₁ (i : Fin m) : u i ≤ 1 := by
    dsimp [u]; split
    · exact (ht01 _).2.le
    · exact le_rfl
  have hγu (i : Fin m) : γ (u i) = p (next i) := by
    by_cases h : i.val + 1 < m
    · simp [p, u, next, h]
    · simp [p, u, next, h, ht0, hγ]
  have hdis (i j : Fin m) (hij : i < j) : u i ≤ t j := by
    have hlt : i.val+1 < m := by omega
    simp only [u, dif_pos hlt]
    exact t.monotone (show i.val+1 ≤ j.val by omega)
  have hnS (i : Fin m) {x : ℝ} (hx : x ∈ Ioo (t i) (u i)) : x ∉ S := by
    intro hxS
    obtain ⟨j, rfl⟩ := htmem x hxS
    have hij := t.strictMono.lt_iff_lt.mp hx.1
    exact (not_lt_of_ge (hdis i j hij)) hx.2
  have him (i : Fin m) : γ '' Icc (t i) (u i) = segment ℝ (p i) (p (next i)) := by
    have hsub : Ioo (t i) (u i) ⊆ Ico 0 1 := fun x hx =>
      ⟨(ht01 i).1.trans hx.1.le, hx.2.trans_le (hu₁ i)⟩
    have hd : Disjoint (γ '' Ioo (t i) (u i)) (Q : Set Coordinates) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨x, hx, rfl⟩ hxQ
      exact hnS i hx (Finset.mem_union_right _ (hfin.mem_toFinset.mpr ⟨hsub hx, hxQ⟩))
    obtain ⟨j, hj⟩ := hQ _ ((nonempty_Ioo.mpr (htu i)).image γ)
      (isPreconnected_Ioo.image γ hc.continuousOn) hd (by rw [← hseg, ← hC]; exact image_mono hsub)
    have hinj : InjOn γ (Icc (t i) (u i)) := by
      intro x hx y hy hxy
      have hb (z : ℝ) (hz : z ∈ Icc (t i) (u i)) : z ∈ Icc 0 1 :=
        ⟨(ht01 i).1.trans hz.1, hz.2.trans (hu₁ i)⟩
      rcases interval_injective_mod hi hγ (hb x hx) (hb y hy) hxy with he | h | h
      · exact he
      · exfalso
        have hu : u i = 1 := le_antisymm (hu₁ i) (h.2 ▸ hy.2)
        have hit : i.val + 1 < m := by
          have he : t i = t zeroIdx := by rw [ht0]; exact le_antisymm (h.1 ▸ hx.1) (ht01 i).1
          have h := congrArg Fin.val (t.injective he)
          change i.val = 0 at h
          omega
        exact (ne_of_lt (ht01 ⟨i.val+1, hit⟩).2) (by simpa [u, hit] using hu)
      · exfalso
        have hu : u i = 1 := le_antisymm (hu₁ i) (h.1 ▸ hx.2)
        have hit : i.val + 1 < m := by
          have he : t i = t zeroIdx := by rw [ht0]; exact le_antisymm (h.2 ▸ hy.1) (ht01 i).1
          have h := congrArg Fin.val (t.injective he)
          change i.val = 0 at h
          omega
        exact (ne_of_lt (ht01 ⟨i.val+1, hit⟩).2) (by simpa [u, hit] using hu)
    rw [image_interval_segment (htu i) hc hinj hj, hγu]
  have hstep (i : Fin m) : ∃ j k, CyclicEdge (Finset.univ : Finset (Fin m)) j k ∧
      segment ℝ (p i) (p (next i)) = segment ℝ (p j) (p k) := by
    by_cases h : i.val+1 < m
    · exact ⟨i, next i, (cycleEdge_univ_iff hm).mpr (Or.inl (by simp [next, h])), rfl⟩
    · have he : next i = zeroIdx := by simp [next, h]
      refine ⟨zeroIdx, i, (cycleEdge_univ_iff hm).mpr (Or.inr ⟨rfl, by omega⟩), ?_⟩
      rw [he, segment_symm]
  have hedge {j k : Fin m} (h : CyclicEdge Finset.univ j k) :
      ∃ i, (i = j ∧ next i = k ∨ i = k ∧ next i = j) ∧
        γ '' Icc (t i) (u i) = segment ℝ (p j) (p k) := by
    rcases (cycleEdge_univ_iff hm).mp h with h | ⟨h₁, h₂⟩
    · have hn : next j = k := by
        have hlt : j.val+1 < m := h ▸ k.isLt
        exact Fin.ext (by simpa [next, hlt] using h)
      exact ⟨j, Or.inl ⟨rfl, hn⟩, hn ▸ him j⟩
    · have hz : j = zeroIdx := Fin.ext h₁
      have hn : next k = j := by simp [next, h₂, hz]
      refine ⟨k, Or.inr ⟨rfl, hn⟩, ?_⟩
      rw [him, hn, segment_symm]
  have ha (i : Fin m) {x : ℝ} (hx : x ∈ Icc (t i) (u i)) (hxo : ¬ x ∈ Ioo (t i) (u i)) :
      γ x = p i ∨ γ x = p (next i) := by
    by_cases he : x = t i
    · exact Or.inl (congrArg γ he)
    · have he' : x = u i := by
        by_contra hne
        exact hxo ⟨lt_of_le_of_ne hx.1 (Ne.symm he), lt_of_le_of_ne hx.2 hne⟩
      exact Or.inr ((congrArg γ he').trans (hγu i))
  have hix (i : Fin m) {x : ℝ} (hx : x ∈ Icc (t i) (u i)) : x ∈ Icc 0 1 :=
    ⟨(ht01 i).1.trans hx.1, hx.2.trans (hu₁ i)⟩
  have hone (i j : Fin m) {x : ℝ} (hx : x ∈ Ioo (t i) (u i)) (hy : x ∈ Icc (t j) (u j)) : i = j := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact ((hx.2.trans_le (hdis i j h)).not_ge hy.1).elim
    · rfl
    · exact ((hdis j i h).trans_lt hx.1).not_ge hy.2 |>.elim
  refine ⟨m, p, hpi, ⟨by simpa using hm, ?_, ?_⟩, ?_⟩
  · intro j k v he _ hv
    obtain ⟨i, hi', him⟩ := hedge he
    rw [← him] at hv
    obtain ⟨x, hx, heq⟩ := hv
    have hno : ¬ x ∈ Ioo (t i) (u i) := by
      intro hxo
      have hxt : x ∈ Ico 0 1 := ⟨(hix i hx).1, hxo.2.trans_le (hu₁ i)⟩
      exact hnS i hxo (hi hxt (ht01 v) heq ▸ htS v)
    rcases hi' with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ <;>
      rcases ha _ hx hno with h | h
    · exact Or.inl (hpi (heq.symm.trans h))
    · exact Or.inr (hpi (heq.symm.trans (hn ▸ h)))
    · exact Or.inr (hpi (heq.symm.trans h))
    · exact Or.inl (hpi (heq.symm.trans (hn ▸ h)))
  · intro j k v w e₁ e₂ hne x hx
    obtain ⟨i, hi', he₁⟩ := hedge e₁
    obtain ⟨l, hl', he₂⟩ := hedge e₂
    have hil : i ≠ l := by
      rintro rfl
      rcases hi' with ⟨H, H'⟩ | ⟨H, H'⟩ <;> rcases hl' with ⟨G, G'⟩ | ⟨G, G'⟩
      · exact hne.elim (fun h => h (H.symm.trans G)) (fun h => h (H'.symm.trans G'))
      · have : j = w := H.symm.trans G
        have : k = v := H'.symm.trans G'
        exact (e₁.2.2.1.not_ge (by rw [‹j = w›, ‹k = v›]; exact e₂.2.2.1.le : k ≤ j)).elim
      · have : k = v := H.symm.trans G
        have : j = w := H'.symm.trans G'
        exact (e₁.2.2.1.not_ge (by rw [‹j = w›, ‹k = v›]; exact e₂.2.2.1.le : k ≤ j)).elim
      · exact hne.elim (fun h => h (H'.symm.trans G')) (fun h => h (H.symm.trans G))
    have hx₁ := he₁.symm ▸ hx.1
    have hx₂ := he₂.symm ▸ hx.2
    obtain ⟨s, hs, rfl⟩ := hx₁
    obtain ⟨z, hz, heq⟩ := hx₂
    have H (i l : Fin m) (hne : i ≠ l) (s z : ℝ)
        (hs : s ∈ Icc (t i) (u i)) (hz : z ∈ Icc (t l) (u l)) (heq : γ s = γ z) :
        ¬ s ∈ Ioo (t i) (u i) := by
      intro ho
      rcases interval_injective_mod hi hγ (hix i hs) (hix l hz) heq with he | ⟨he, _⟩ | ⟨he, _⟩
      · exact hne (hone i l ho (he ▸ hz))
      · exact ((ht01 i).1.trans_lt ho.1).ne' he
      · exact (ho.2.trans_le (hu₁ i)).ne he
    have hv (i j k : Fin m) (h : i = j ∧ next i = k ∨ i = k ∧ next i = j) {s : ℝ}
        (hs : s ∈ Icc (t i) (u i)) (hs' : ¬ s ∈ Ioo (t i) (u i)) :
        ∃ v ∈ ({j,k} : Set (Fin m)), p v = γ s := by
      have hp₁ : i ∈ ({j,k} : Set (Fin m)) := h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      have hp₂ : next i ∈ ({j,k} : Set (Fin m)) := h.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
      exact (ha i hs hs').elim (fun h => ⟨i, hp₁, h.symm⟩) (fun h => ⟨next i, hp₂, h.symm⟩)
    obtain ⟨v₁, h₁, hv₁⟩ := hv i j k hi' hs (H i l hil s z hs hz heq.symm)
    obtain ⟨v₂, h₂, hv₂⟩ := hv l v w hl' hz (H l i hil.symm z s hz hs heq)
    have he : v₁ = v₂ := hpi (hv₁.trans (heq.symm.trans hv₂.symm))
    exact ⟨v₁, ⟨h₁, he.symm ▸ h₂⟩, hv₁⟩
  · apply Subset.antisymm
    · rw [← hC]
      rintro _ ⟨x, hx, rfl⟩
      let F := S.filter fun z => z ≤ x
      have h0F : (0 : ℝ) ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_insert_self ..), hx.1⟩
      have hFN : F.Nonempty := ⟨0, h0F⟩
      obtain ⟨i, hii⟩ := htmem (F.max' hFN) (Finset.mem_filter.mp (F.max'_mem hFN)).1
      have hix : t i ≤ x := hii ▸ (Finset.mem_filter.mp (F.max'_mem hFN)).2
      have hxu : x ≤ u i := by
        dsimp [u]
        split
        · rename_i hni
          by_contra! H
          have htN : t ⟨i.val + 1, hni⟩ ∈ F := Finset.mem_filter.mpr ⟨htS _, H.le⟩
          exact (t.strictMono (show i.val < i.val+1 by omega)).not_ge
            ((F.le_max' _ htN).trans_eq hii.symm)
        · exact hx.2.le
      obtain ⟨j, k, hk, hseg'⟩ := hstep i
      refine mem_cycleBoundary.mpr ⟨j, k, hk, ?_⟩
      rw [← hseg', ← him]
      exact mem_image_of_mem γ ⟨hix, hxu⟩
    · intro x hx
      obtain ⟨j, k, hk, hx⟩ := mem_cycleBoundary.mp hx
      obtain ⟨i, _, he⟩ := hedge hk
      rw [← he] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [← hC]
      rcases eq_or_lt_of_le (hix i hy).2 with rfl | hy₁
      · rw [hγ]
        exact mem_image_of_mem γ (by norm_num)
      · exact mem_image_of_mem γ ⟨(hix i hy).1, hy₁⟩

theorem polygon_boundary_cycle {P : Set Plane} (hP : IsPolygon P) :
    ∃ (m : ℕ) (p : Fin m → Coordinates), Function.Injective p ∧ SimpleCycle p Finset.univ ∧
      frontier (planeCoordinates '' P) = cycleBoundary p Finset.univ := by
  obtain ⟨_, _, _, boundary, k, a, b, hcontinuous, hinj, hrange, hsegs⟩ := hP
  let C := frontier (planeCoordinates '' P)
  have he : C = planeCoordinates '' range boundary := by
    rw [hrange, planeCoordinates.image_frontier]
  obtain ⟨γ, hg, hi, h₁, hC⟩ := circle_interval hcontinuous hinj he
  have hseg : C = ⋃ i, segment ℝ (planeCoordinates (a i)) (planeCoordinates (b i)) := by
    rw [he, hrange, hsegs, image_iUnion]
    congr 1
    funext i
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
    exact image_segment ℝ e.toLinearMap.toAffineMap (a i) (b i)
  exact exists_boundary_cycle _ _ hseg hg hi h₁ hC

end Mo100554

/-! ## Cyclic edges after inserting a chord -/

namespace Mo100554

variable {m : ℕ}

theorem between_inter_around {V : Finset (Fin m)} {i j : Fin m}
    (hi : i ∈ V) (hj : j ∈ V) (hij : i ≤ j) :
    betweenVertices V i j ∩ aroundVertices V i j = {i,j} := by
  ext k
  simp only [Finset.mem_inter, betweenVertices, aroundVertices, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, h1, h2⟩, ⟨_, h3 | h3⟩⟩
    · exact Or.inl (h3.antisymm h1)
    · exact Or.inr (h2.antisymm h3)
  · rintro (rfl | rfl)
    · exact ⟨⟨hi, le_rfl, hij⟩, hi, Or.inl le_rfl⟩
    · exact ⟨⟨hj, hij, le_rfl⟩, hj, Or.inr le_rfl⟩

theorem CyclicEdge.of_between {V : Finset (Fin m)} {i j a b : Fin m}
    (hi : i ∈ V) (hj : j ∈ V) (hij : i < j)
    (h : CyclicEdge (betweenVertices V i j) a b) : CyclicEdge V a b ∨ (a = i ∧ b = j) := by
  have ⟨ha, hia, haj⟩ := Finset.mem_filter.mp h.1
  have ⟨hb, hib, hbj⟩ := Finset.mem_filter.mp h.2.1
  rcases h.2.2.2 with H | H
  · exact Or.inl ⟨ha, hb, h.2.2.1, Or.inl fun k hk hk' => H k
      (Finset.mem_filter.mpr ⟨hk, hia.trans hk'.1.le, hk'.2.le.trans hbj⟩) hk'⟩
  · obtain ⟨hla, hlb⟩ := chord_subset_vertex_parts hi hj hij.le
    have H₁ := H i (hla (Finset.mem_insert_self ..))
    have H₂ := H j (hla (by simp))
    exact Or.inr ⟨H₁.1.antisymm hia, hbj.antisymm H₂.2⟩

theorem CyclicEdge.of_around {V : Finset (Fin m)} {i j a b : Fin m}
    (hi : i ∈ V) (hj : j ∈ V) (hij : i < j)
    (h : CyclicEdge (aroundVertices V i j) a b) : CyclicEdge V a b ∨ (a = i ∧ b = j) := by
  have ⟨ha, ha'⟩ := Finset.mem_filter.mp h.1
  have ⟨hb, hb'⟩ := Finset.mem_filter.mp h.2.1
  have hab := h.2.2.1
  obtain ⟨_, hc⟩ := chord_subset_vertex_parts hi hj hij.le
  have hci := hc (Finset.mem_insert_self ..)
  have hcj : j ∈ aroundVertices V i j := hc (by simp)
  rcases h.2.2.2 with H | H
  · by_cases H' : ∀ k ∈ V, ¬ (a < k ∧ k < b)
    · exact Or.inl ⟨ha, hb, hab, Or.inl H'⟩
    · push Not at H'
      obtain ⟨k, hk, hak, hkb⟩ := H'
      have hn : ¬ (k ≤ i ∨ j ≤ k) := fun hn => H k (Finset.mem_filter.mpr ⟨hk, hn⟩) ⟨hak, hkb⟩
      have hn₁ := H i hci
      have hn₂ := H j hcj
      right
      simp only [Fin.le_def, Fin.lt_def, Fin.ext_iff] at *
      omega
  · refine Or.inl ⟨ha, hb, hab, Or.inr fun k hk => ?_⟩
    by_cases Hk : k ≤ i ∨ j ≤ k
    · exact H k (Finset.mem_filter.mpr ⟨hk, Hk⟩)
    · have h₁ := H i hci
      have h₂ := H j hcj
      simp only [Fin.le_def] at *
      omega

theorem split_card {V : Finset (Fin m)} {i j : Fin m} (hi : i ∈ V) (hj : j ∈ V)
    (hij : i < j) (hne : ¬ CyclicEdge V i j) :
    3 ≤ (betweenVertices V i j).card ∧ (betweenVertices V i j).card < V.card ∧
    3 ≤ (aroundVertices V i j).card ∧ (aroundVertices V i j).card < V.card := by
  simp only [CyclicEdge, hi, hj, hij, true_and, not_or] at hne
  push Not at hne
  obtain ⟨⟨a, ha, hia, haj⟩, ⟨b, hb, hbad⟩⟩ := hne
  have hb' : b < i ∨ j < b := (lt_or_ge b i).imp_right hbad
  have left : a ∈ betweenVertices V i j := Finset.mem_filter.mpr ⟨ha, hia.le, haj.le⟩
  have right : b ∈ aroundVertices V i j := Finset.mem_filter.mpr ⟨hb, by
    rcases hb' with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le⟩
  have hchord := chord_subset_vertex_parts hi hj hij.le
  have cards (s : Finset (Fin m)) (hs : {i,j} ⊆ s) (k : Fin m) (hk : k ∈ s)
      (hki : k ≠ i) (hkj : k ≠ j) : 3 ≤ s.card := by
    have H : insert k ({i,j} : Finset (Fin m)) ⊆ s := Finset.insert_subset_iff.mpr ⟨hk, hs⟩
    have h := Finset.card_le_card H
    simpa [Finset.card_insert_of_notMem, hki, hkj, hij.ne] using h
  have hbi : b ≠ i := by rintro rfl; exact hb'.elim (lt_irrefl _) (not_lt_of_ge hij.le)
  have hbj : b ≠ j := by rintro rfl; exact hb'.elim (not_lt_of_ge hij.le) (lt_irrefl _)
  refine ⟨cards _ hchord.1 a left hia.ne' haj.ne, Finset.card_lt_card ?_,
    cards _ hchord.2 b right hbi hbj, Finset.card_lt_card ?_⟩
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun he => ?_⟩
    have H := (Finset.mem_filter.mp (he.symm ▸ hb : b ∈ betweenVertices V i j)).2
    exact hb'.elim (not_lt_of_ge H.1) (not_lt_of_ge H.2)
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun he => ?_⟩
    exact (Finset.mem_filter.mp (he.symm ▸ ha : a ∈ aroundVertices V i j)).2.elim hia.not_ge haj.not_ge

def CyclicNeighbor (V : Finset (Fin m)) (a b : Fin m) : Prop := CyclicEdge V a b ∨ CyclicEdge V b a

theorem CyclicNeighbor.symm {V : Finset (Fin m)} {a b : Fin m} (h : CyclicNeighbor V a b) :
    CyclicNeighbor V b a := Or.symm h

theorem CyclicNeighbor.ne {V : Finset (Fin m)} {a b : Fin m} (h : CyclicNeighbor V a b) : a ≠ b :=
  h.elim (fun h => h.2.2.1.ne) (fun h => h.2.2.1.ne')

theorem CyclicNeighbor.mem {V : Finset (Fin m)} {a b : Fin m} (h : CyclicNeighbor V a b) : a ∈ V ∧ b ∈ V :=
  h.elim (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.2.1, h.1⟩)

/-- The order on any finite subset induces the cyclic adjacency of its increasing enumeration. -/
theorem cyclicEdge_relabel {V : Finset (Fin m)} {a b : Fin V.card} :
    let e := V.orderIsoOfFin (rfl : V.card = V.card)
    CyclicEdge V (e a).val (e b).val ↔ CyclicEdge (Finset.univ : Finset (Fin V.card)) a b := by
  let e := V.orderIsoOfFin (rfl : V.card = V.card)
  have lt (i j : Fin V.card) : (e i).val < (e j).val ↔ i < j := e.lt_iff_lt
  have le (i j : Fin V.card) : (e i).val ≤ (e j).val ↔ i ≤ j := e.le_iff_le
  change CyclicEdge V (e a).val (e b).val ↔ CyclicEdge Finset.univ a b
  have ea : (e a).val ∈ V := (e a).property
  have eb : (e b).val ∈ V := (e b).property
  simp only [CyclicEdge, ea, eb, Finset.mem_univ, true_and, true_implies, lt]
  have forallV (P : Fin m → Prop) : (∀ k ∈ V, P k) ↔ ∀ i, P (e i).val := by
    refine ⟨fun h i => h _ (e i).property, fun h k hk => ?_⟩
    have H := h (e.symm ⟨k,hk⟩)
    rwa [e.apply_symm_apply] at H
  simp only [forallV, lt, le]

theorem two_cycle_neighbors {V : Finset (Fin m)} (hV : 3 ≤ V.card) {b : Fin m} (hb : b ∈ V) :
    ∃ a c, a ≠ c ∧ CyclicNeighbor V b a ∧ CyclicNeighbor V b c ∧
      ∀ k, CyclicNeighbor V b k → k = a ∨ k = c := by
  let e := V.orderIsoOfFin (rfl : V.card = V.card)
  let u := e.symm ⟨b,hb⟩
  let a : Fin V.card := if h : u.val = 0 then ⟨V.card-1, by omega⟩ else ⟨u.val-1, by omega⟩
  let c : Fin V.card := if h : u.val + 1 < V.card then ⟨u.val+1, h⟩ else ⟨0, by omega⟩
  have hev : (e u).val = b := congrArg Subtype.val (e.apply_symm_apply ⟨b,hb⟩)
  have hd : a ≠ c := by
    simp only [a, c]
    split <;> split <;> simp [Fin.ext_iff] <;> omega
  have ha : CyclicNeighbor Finset.univ u a := by
    by_cases h : u.val = 0
    · exact Or.inl ((cycleEdge_univ_iff hV).mpr (Or.inr ⟨h, by simp [a, h]; omega⟩))
    · exact Or.inr ((cycleEdge_univ_iff hV).mpr (Or.inl (by simp [a, h]; omega)))
  have hc : CyclicNeighbor Finset.univ u c := by
    by_cases h : u.val+1 < V.card
    · exact Or.inl ((cycleEdge_univ_iff hV).mpr (Or.inl (by simp [c, h])))
    · exact Or.inr ((cycleEdge_univ_iff hV).mpr (Or.inr ⟨by simp [c, h], by omega⟩))
  have rel (i j : Fin V.card) : CyclicNeighbor V (e i).val (e j).val ↔ CyclicNeighbor Finset.univ i j :=
    or_congr cyclicEdge_relabel cyclicEdge_relabel
  refine ⟨(e a).val,(e c).val, fun h => hd (e.injective (Subtype.ext h)),
    hev ▸ (rel u a).mpr ha, hev ▸ (rel u c).mpr hc, ?_⟩
  intro k hk
  let z := e.symm ⟨k,hk.mem.2⟩
  have hez : (e z).val = k := congrArg Subtype.val (e.apply_symm_apply ⟨k,hk.mem.2⟩)
  rw [← hez, ← hev] at hk
  have H := (rel u z).mp hk
  have he : z = a ∨ z = c := by
    simp only [CyclicNeighbor, cycleEdge_univ_iff hV] at H
    simp only [Fin.ext_iff, a, c]
    split <;> split <;> simp <;> omega
  exact he.imp (congrArg (fun w => (e w).val)) (congrArg (fun w => (e w).val)) |> fun h => hez ▸ h

theorem vertex_mem_cycleBoundary {p : Fin m → Coordinates} {V : Finset (Fin m)}
    (hV : 3 ≤ V.card) {v : Fin m} (hv : v ∈ V) : p v ∈ cycleBoundary p V := by
  obtain ⟨a, _, _, h | h, _, _⟩ := two_cycle_neighbors hV hv
  · exact mem_cycleBoundary.mpr ⟨v,a,h,left_mem_segment ..⟩
  · exact mem_cycleBoundary.mpr ⟨a,v,h,right_mem_segment ..⟩

theorem split_simple {p : Fin m → Coordinates} {V : Finset (Fin m)}
    (hp : Function.Injective p) (hV : SimpleCycle p V) {i j : Fin m}
    (hi : i ∈ V) (hj : j ∈ V) (hij : i < j) (hne : ¬ CyclicEdge V i j)
    (havoid : Disjoint (openSegment ℝ (p i) (p j)) (cycleBoundary p V)) :
    SimpleCycle p (betweenVertices V i j) ∧ SimpleCycle p (aroundVertices V i j) := by
  have hcard := split_card hi hj hij hne
  have build (W : Finset (Fin m)) (hWV : W ⊆ V) (hc : 3 ≤ W.card)
      (hE : ∀ a b, CyclicEdge W a b → CyclicEdge V a b ∨ (a = i ∧ b = j)) : SimpleCycle p W := by
    have hin (x : Coordinates) (hx : x ∈ segment ℝ (p i) (p j)) (hx' : x ∈ cycleBoundary p V) :
        x = p i ∨ x = p j := by
      rw [← insert_endpoints_openSegment] at hx
      rcases hx with hx | hx | hx
      · exact Or.inl hx
      · exact Or.inr hx
      · exact (Set.disjoint_left.mp havoid hx hx').elim
    refine ⟨hc, ?_, ?_⟩
    · intro a b k he hk hks
      rcases hE a b he with he' | ⟨rfl,rfl⟩
      · exact hV.at_vertex he' (hWV hk) hks
      · exact (hin _ hks (vertex_mem_cycleBoundary hV.card_ge (hWV hk))).imp
          (fun h => hp h) (fun h => hp h)
    · have mixed {a b : Fin m} (he : CyclicEdge V a b) :
          segment ℝ (p i) (p j) ∩ segment ℝ (p a) (p b) ⊆
            p '' (({i,j} : Set (Fin m)) ∩ {a,b}) := by
        intro x hx
        rcases hin x hx.1 (mem_cycleBoundary.mpr ⟨a,b,he,hx.2⟩) with rfl | rfl
        · exact ⟨i, ⟨Or.inl rfl, hV.at_vertex he hi hx.2⟩, rfl⟩
        · exact ⟨j, ⟨Or.inr rfl, hV.at_vertex he hj hx.2⟩, rfl⟩
      intro a b c d hab hcd hdiff
      rcases hE a b hab with e₁ | ⟨rfl,rfl⟩ <;> rcases hE c d hcd with e₂ | ⟨rfl,rfl⟩
      · exact hV.at_edge e₁ e₂ hdiff
      · rw [inter_comm, inter_comm ({a,b} : Set (Fin m))]; exact mixed e₁
      · exact mixed e₂
      · exact (hdiff.elim (fun H => H rfl) (fun H => H rfl)).elim
  exact ⟨build _ (Finset.filter_subset _ _) hcard.1 (fun _ _ => CyclicEdge.of_between hi hj hij),
    build _ (Finset.filter_subset _ _) hcard.2.2.1 (fun _ _ => CyclicEdge.of_around hi hj hij)⟩

end Mo100554

/-! ## Diagonals at an extreme corner -/

namespace Mo100554

variable {m : ℕ}

theorem neighbor_segment {V : Finset (Fin m)} {p : Fin m → Coordinates} {a b : Fin m}
    (h : CyclicNeighbor V a b) : segment ℝ (p a) (p b) ⊆ cycleBoundary p V := by
  intro x hx
  rcases h with h | h
  · exact mem_cycleBoundary.mpr ⟨a,b,h,hx⟩
  · exact mem_cycleBoundary.mpr ⟨b,a,h,(segment_symm ℝ (p a) (p b)) ▸ hx⟩

theorem SimpleCycle.on_side {V : Finset (Fin m)} {p : Fin m → Coordinates} (hV : SimpleCycle p V)
    {a b k : Fin m} (h : CyclicNeighbor V a b) (hk : k ∈ V) (hs : p k ∈ segment ℝ (p a) (p b)) :
    k = a ∨ k = b := by
  rcases h with h | h
  · exact hV.at_vertex h hk hs
  · exact (hV.at_vertex h hk ((segment_symm ℝ (p a) (p b)) ▸ hs)).symm

theorem SimpleCycle.edge_avoids_incident_side {V : Finset (Fin m)} {p : Fin m → Coordinates}
    (hV : SimpleCycle p V) {b a i j : Fin m} (h : CyclicNeighbor V b a) (he : CyclicEdge V i j)
    (hib : i ≠ b) (hjb : j ≠ b) {x : Coordinates}
    (hx : x ∈ segment ℝ (p i) (p j)) (hx' : x ∈ segment ℝ (p b) (p a)) : x = p a := by
  have H (s t : Fin m) (est : CyclicEdge V s t) (hst : i ≠ s ∨ j ≠ t)
      (hpair : ({s,t} : Set (Fin m)) = {b,a}) (hd : x ∈ segment ℝ (p s) (p t)) : x = p a := by
    obtain ⟨k, ⟨hk, hka⟩, rfl⟩ := hV.at_edge he est hst ⟨hx, hd⟩
    rw [hpair] at hka
    rcases hka with rfl | rfl
    · exact (hk.elim hib.symm hjb.symm).elim
    · rfl
  rcases h with h | h
  · exact H b a h (Or.inl hib) rfl hx'
  · exact H a b h (Or.inr hjb) (pair_comm _ _) ((segment_symm ℝ (p b) (p a)) ▸ hx')

private theorem distinct_projection {p : Fin m → Coordinates} (hp : Function.Injective p) :
    ∃ s : ℝ, Function.Injective (fun i => p i 0 + s * p i 1) := by
  classical
  let B (i j : Fin m) : Set ℝ := {s | i ≠ j ∧ p i 0 + s * p i 1 = p j 0 + s * p j 1}
  have hf (i j : Fin m) : (B i j).Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    by_contra he
    have H : p i 1 - p j 1 = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr he)
      linear_combination hx.2 - hy.2
    have H₁ := sub_eq_zero.mp H
    have H₀ : p i 0 = p j 0 := by
      have H := hx.2
      rw [H₁] at H
      exact add_right_cancel H
    apply hx.1 (hp ?_)
    funext k
    fin_cases k
    · exact H₀
    · exact H₁
  obtain ⟨s, hs⟩ := (Set.finite_iUnion fun i => Set.finite_iUnion (hf i)).exists_notMem
  refine ⟨s, ?_⟩
  intro i j h
  by_contra H
  exact hs (mem_iUnion₂.mpr ⟨i,j,H,h⟩)

noncomputable def projection (s : ℝ) : Coordinates →ₗ[ℝ] ℝ :=
  LinearMap.proj 0 + s • LinearMap.proj 1

@[simp] theorem projection_apply (s : ℝ) (x : Coordinates) : projection s x = x 0 + s * x 1 := rfl

theorem exists_extreme_vertex {V : Finset (Fin m)} {p : Fin m → Coordinates}
    (hp : Function.Injective p) (hV : V.Nonempty) :
    ∃ (s : ℝ) (b : Fin m), b ∈ V ∧ ∀ i ∈ V, i ≠ b → projection s (p i) < projection s (p b) := by
  obtain ⟨s, hs⟩ := distinct_projection hp
  obtain ⟨b, hb, hmax⟩ := V.exists_max_image (fun i => projection s (p i)) hV
  exact ⟨s,b,hb,fun i hi hne => lt_of_le_of_ne (hmax i hi) (fun h => hne (hs h))⟩

theorem signedArea_zero_on_line {a b c : Coordinates} (hab : a ≠ b)
    (hd : doubledSignedArea a b c = 0) : ∃ t : ℝ, AffineMap.lineMap a b t = c := by
  have H : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra! h
    apply hab
    funext k
    fin_cases k
    · exact (sub_eq_zero.mp h.1).symm
    · exact (sub_eq_zero.mp h.2).symm
  rcases H with h | h
  · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
    funext k
    fin_cases k
    · change (AffineMap.lineMap a b ((c 0 - a 0) / (b 0 - a 0))) 0 = c 0
      simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [h]
      ring
    · change (AffineMap.lineMap a b ((c 0 - a 0) / (b 0 - a 0))) 1 = c 1
      simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [h]
      unfold doubledSignedArea at hd
      linear_combination -hd
  · refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
    funext k
    fin_cases k
    · change (AffineMap.lineMap a b ((c 1 - a 1) / (b 1 - a 1))) 0 = c 0
      simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [h]
      unfold doubledSignedArea at hd
      linear_combination hd
    · change (AffineMap.lineMap a b ((c 1 - a 1) / (b 1 - a 1))) 1 = c 1
      simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [h]
      ring

theorem extremal_corner_nondegenerate {V : Finset (Fin m)} {p : Fin m → Coordinates}
    (hp : Function.Injective p) (hV : SimpleCycle p V) {a b c : Fin m} (hac : a ≠ c)
    (hba : CyclicNeighbor V b a) (hbc : CyclicNeighbor V b c) {L : Coordinates →ₗ[ℝ] ℝ}
    (ha : L (p a) < L (p b)) (hc : L (p c) < L (p b)) :
    doubledSignedArea (p b) (p a) (p c) ≠ 0 := by
  intro hzero
  obtain ⟨t, ht⟩ := signedArea_zero_on_line (fun h => hba.ne (hp h)) hzero
  have hl := congrArg L ht
  simp only [AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul] at hl
  have htpos : 0 < t := by
    by_contra! hn
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.mpr ha.le)]
  by_cases ht₁ : t ≤ 1
  · have H : p c ∈ segment ℝ (p b) (p a) := by
      rw [segment_eq_image_lineMap]
      exact ⟨t,⟨htpos.le,ht₁⟩,ht⟩
    exact (hV.on_side hba hbc.mem.2 H).elim hbc.ne.symm hac.symm
  · have H : p a ∈ segment ℝ (p b) (p c) := by
      rw [segment_eq_image_lineMap]
      refine ⟨t⁻¹, ⟨inv_nonneg.mpr htpos.le, inv_le_one_of_one_le₀ (le_of_not_ge ht₁)⟩, ?_⟩
      rw [← ht]
      funext k
      simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [htpos.ne']
      ring
    exact (hV.on_side hbc hba.mem.2 H).elim hba.ne.symm hac

theorem triangle_neighbors_card {V : Finset (Fin m)} (hV : 3 ≤ V.card)
    {a b c : Fin m} (hba : CyclicNeighbor V b a) (hbc : CyclicNeighbor V b c)
    (hac : CyclicNeighbor V a c) : V.card = 3 := by
  let e := V.orderIsoOfFin (rfl : V.card = V.card)
  let i := e.symm ⟨a,hba.mem.2⟩
  let j := e.symm ⟨b,hba.mem.1⟩
  let k := e.symm ⟨c,hbc.mem.2⟩
  have rel (i j : Fin V.card) : CyclicNeighbor V (e i).val (e j).val ↔ CyclicNeighbor Finset.univ i j :=
    or_congr cyclicEdge_relabel cyclicEdge_relabel
  have A : (e i).val = a := congrArg Subtype.val (e.apply_symm_apply _)
  have B : (e j).val = b := congrArg Subtype.val (e.apply_symm_apply _)
  have C : (e k).val = c := congrArg Subtype.val (e.apply_symm_apply _)
  rw [← A, ← B] at hba
  rw [← B, ← C] at hbc
  rw [← A, ← C] at hac
  have H := (rel j i).mp hba
  have H' := (rel j k).mp hbc
  have H'' := (rel i k).mp hac
  simp only [CyclicNeighbor, cycleEdge_univ_iff hV] at H H' H''
  omega

private theorem lineMap_triangleMap (a b c : Coordinates) (x y : ℝ × ℝ) (t : ℝ) :
    AffineMap.lineMap (triangleMap a b c x) (triangleMap a b c y) t =
      triangleMap a b c (AffineMap.lineMap x y t) := by
  funext k
  simp [triangleMap, AffineMap.lineMap_apply_module, Pi.smul_apply, smul_eq_mul]
  ring

theorem triangle_coord_lineMap (a b c : Coordinates) (hd : doubledSignedArea a b c ≠ 0)
    (x y : Coordinates) (t : ℝ) :
    triangleInverse a b c (AffineMap.lineMap x y t) =
      AffineMap.lineMap (triangleInverse a b c x) (triangleInverse a b c y) t := by
  let e := triangleHomeomorph a b c hd
  change e.symm (AffineMap.lineMap x y t) = AffineMap.lineMap (e.symm x) (e.symm y) t
  apply e.injective
  rw [e.apply_symm_apply]
  have H := lineMap_triangleMap a b c (e.symm x) (e.symm y) t
  change AffineMap.lineMap (e (e.symm x)) (e (e.symm y)) t = e _ at H
  simpa only [e.apply_symm_apply] using H

/-- At the extreme vertex, a closest obstruction in the corner triangle gives a diagonal. -/
theorem exists_corner_cut {V : Finset (Fin m)} {p : Fin m → Coordinates}
    (hp : Function.Injective p) (hV : SimpleCycle p V) (hcard : 3 < V.card) :
    ∃ (s : ℝ) (a b c : Fin m), CyclicNeighbor V b a ∧ CyclicNeighbor V b c ∧ a ≠ c ∧
      (∀ i ∈ V, i ≠ b → projection s (p i) < projection s (p b)) ∧
      ∃ _hd : doubledSignedArea (p b) (p a) (p c) ≠ 0,
      ((¬ CyclicNeighbor V a c) ∧ Disjoint (openSegment ℝ (p a) (p c)) (cycleBoundary p V) ∧
          (∀ k ∈ V, k ≠ b → k ≠ a → k ≠ c → p k ∉ FaceHull p {b,a,c})) ∨
        ∃ d ∈ V, d ≠ b ∧ ¬ CyclicNeighbor V b d ∧
          (0 < (triangleInverse (p b) (p a) (p c) (p d)).1) ∧
          (0 < (triangleInverse (p b) (p a) (p c) (p d)).2) ∧
          Disjoint (openSegment ℝ (p b) (p d)) (cycleBoundary p V) := by
  classical
  obtain ⟨s,b,hb,hmax⟩ := exists_extreme_vertex (V := V) hp (Finset.card_pos.mp (by omega))
  obtain ⟨a,c,hac,hba,hbc,hall⟩ := two_cycle_neighbors hV.card_ge hb
  have ha := hba.mem.2
  have hc := hbc.mem.2
  have hd := extremal_corner_nondegenerate hp hV hac hba hbc
    (hmax a ha hba.ne.symm) (hmax c hc hbc.ne.symm)
  refine ⟨s,a,b,c,hba,hbc,hac,hmax,hd,?_⟩
  let e := triangleHomeomorph (p b) (p a) (p c) hd
  let U (x : Coordinates) := (e.symm x).1
  let W (x : Coordinates) := (e.symm x).2
  let S (x : Coordinates) := U x + W x
  have line (x y : Coordinates) (t : ℝ) : e.symm (AffineMap.lineMap x y t) =
      ((1-t)*U x+t*U y,(1-t)*W x+t*W y) := by
    rw [show e.symm (AffineMap.lineMap x y t) = AffineMap.lineMap (e.symm x) (e.symm y) t
      from triangle_coord_lineMap _ _ _ hd x y t]
    rw [AffineMap.lineMap_apply_module]
    rfl
  have sline (x y : Coordinates) (t : ℝ) : S (AffineMap.lineMap x y t) = (1-t)*S x + t*S y := by
    unfold S U W
    rw [line]
    simp [U,W]
    ring
  have hB : e.symm (p b) = (0,0) := by
    apply e.injective
    exact (e.apply_symm_apply _).trans (by funext k; simp [e, triangleHomeomorph, triangleMap])
  have hA : e.symm (p a) = (1,0) := by
    apply e.injective
    exact (e.apply_symm_apply _).trans (by funext k; simp [e, triangleHomeomorph, triangleMap])
  have hC : e.symm (p c) = (0,1) := by
    apply e.injective
    exact (e.apply_symm_apply _).trans (by funext k; simp [e, triangleHomeomorph, triangleMap])
  have onAxis (x : Coordinates) (h₁ : 0 ≤ U x) (h₂ : 0 ≤ W x) (h₃ : S x ≤ 1)
      (h₀ : U x = 0 ∨ W x = 0) : x ∈ segment ℝ (p b) (p a) ∨ x ∈ segment ℝ (p b) (p c) := by
    rcases h₀ with h | h
    · right
      rw [segment_eq_image_lineMap]
      refine ⟨W x, ⟨h₂, by simpa [S,h] using h₃⟩, e.symm.injective ?_⟩
      rw [line]
      simp only [U,W,hB,hC, mul_zero, mul_one, zero_add]
      exact Prod.ext h.symm rfl
    · left
      rw [segment_eq_image_lineMap]
      refine ⟨U x, ⟨h₁, by simpa [S,h] using h₃⟩, e.symm.injective ?_⟩
      rw [line]
      simp only [U,W,hB,hA, mul_zero, mul_one, zero_add]
      exact Prod.ext rfl h.symm
  have onSides {x : Coordinates} (hx : 0 < U x) (hy : 0 < W x) {i j : Fin m}
      (he : CyclicEdge V i j) (h : x ∈ segment ℝ (p i) (p j)) : i ≠ b ∧ j ≠ b := by
    have nleft : x ∉ segment ℝ (p b) (p a) := by
      rw [segment_eq_image_lineMap]
      rintro ⟨t, ht, rfl⟩
      simp [W, line, U, hB, hA] at hy
    have nright : x ∉ segment ℝ (p b) (p c) := by
      rw [segment_eq_image_lineMap]
      rintro ⟨t, ht, rfl⟩
      simp [W, line, U, hB, hC] at hx
    constructor
    · rintro rfl
      exact (hall j (Or.inl he)).elim (fun h' => nleft (h' ▸ h)) (fun h' => nright (h' ▸ h))
    · intro hj
      subst j
      exact (hall i (Or.inr he)).elim (fun h' => nleft (h' ▸ (segment_symm ℝ (p i) (p b)) ▸ h))
        (fun h' => nright (h' ▸ (segment_symm ℝ (p i) (p b)) ▸ h))
  have axisHit {x y : Coordinates} (hx : 0 < U x) (hy : 0 < W x)
      (h₀ : U y ≤ 0 ∨ W y ≤ 0) : ∃ z ∈ segment ℝ x y,
        0 ≤ U z ∧ 0 ≤ W z ∧ (U z = 0 ∨ W z = 0) := by
    let f (z : Coordinates) := min (U z) (W z)
    have hf : Continuous f := (continuous_fst.comp e.symm.continuous).min (continuous_snd.comp e.symm.continuous)
    have hx' : 0 < f x := lt_min hx hy
    have hy' : f y ≤ 0 := h₀.elim ((min_le_left ..).trans) ((min_le_right ..).trans)
    obtain ⟨z,hz,hfz⟩ := (convex_segment (𝕜 := ℝ) y x).isPreconnected.intermediate_value
      (left_mem_segment ..) (right_mem_segment ..) hf.continuousOn (show 0 ∈ Icc (f y) (f x) from ⟨hy',hx'.le⟩)
    rw [segment_symm] at hz
    have he : min (U z) (W z) = 0 := hfz
    exact ⟨z,hz,(le_min_iff.mp he.ge).1,(le_min_iff.mp he.ge).2,
      (min_cases (U z) (W z)).elim (fun h => Or.inl (h.1.symm.trans he)) (fun h => Or.inr (h.1.symm.trans he))⟩
  have capAvoid (r : ℝ) (hr : r ≤ 1)
      (hmin : ∀ i ∈ V, 0 < U (p i) → 0 < W (p i) → S (p i) ≤ 1 → r ≤ S (p i))
      {x : Coordinates} (hx : 0 < U x) (hy : 0 < W x) (hz : S x < r) : x ∉ cycleBoundary p V := by
    intro h
    obtain ⟨i,j,he,hs⟩ := mem_cycleBoundary.mp h
    have hne := onSides hx hy he hs
    obtain ⟨k,hk,hks,htk⟩ : ∃ k ∈ V, p k ∈ segment ℝ (p i) (p j) ∧ S (p k) ≤ S x := by
      obtain ⟨t,ht,htx⟩ := (segment_eq_image_lineMap ℝ (p i) (p j)) ▸ hs
      by_cases h : S (p i) ≤ S (p j)
      · exact ⟨i,he.1,left_mem_segment ..,by rw [← htx,sline]; nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h)]⟩
      · exact ⟨j,he.2.1,right_mem_segment ..,by rw [← htx,sline]; nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (le_of_not_ge h))]⟩
    by_cases h₀ : U (p k) ≤ 0 ∨ W (p k) ≤ 0
    · obtain ⟨z,htz,huz,hwz,hoz⟩ := axisHit hx hy h₀
      have Hs : S z ≤ S x := by
        obtain ⟨t,ht,rfl⟩ := (segment_eq_image_lineMap ℝ x (p k)) ▸ htz
        rw [sline]
        nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr htk)]
      have H := onAxis z huz hwz ((Hs.trans hz.le).trans hr) hoz
      have hzs := (convex_segment _ _).segment_subset hs hks htz
      have ht : z = p a ∨ z = p c := H.imp
        (hV.edge_avoids_incident_side hba he hne.1 hne.2 hzs)
        (hV.edge_avoids_incident_side hbc he hne.1 hne.2 hzs)
      rcases ht with rfl | rfl
      · have : S (p a) = 1 := by simp [S,U,W,hA]
        linarith
      · have : S (p c) = 1 := by simp [S,U,W,hC]
        linarith
    · push Not at h₀
      have H := hmin k hk h₀.1 h₀.2 (htk.trans (hz.le.trans hr))
      linarith
  let D := V.filter (fun k => 0 < U (p k) ∧ 0 < W (p k) ∧ S (p k) ≤ 1)
  by_cases hD : D.Nonempty
  · obtain ⟨d,hDmem,hmin⟩ := D.exists_min_image (fun k => S (p k)) hD
    obtain ⟨hdmem,hud,hwd,hsd⟩ := Finset.mem_filter.mp hDmem
    have hnb : d ≠ b := by rintro rfl; simp [U, hB] at hud
    have hba' : d ≠ a := by rintro rfl; simp [W, hA] at hwd
    have hbc' : d ≠ c := by rintro rfl; simp [U, hC] at hud
    refine Or.inr ⟨d,hdmem,hnb,fun H => (hall d H).elim hba' hbc',hud,hwd,?_⟩
    apply Set.disjoint_left.mpr
    intro x hxo
    obtain ⟨t,ht,rfl⟩ := (openSegment_eq_image_lineMap ℝ (p b) (p d)) ▸ hxo
    apply capAvoid (S (p d)) hsd (fun i hi hu hv hs => hmin i (Finset.mem_filter.mpr ⟨hi,hu,hv,hs⟩))
    · simpa [U,line,W,hB] using mul_pos ht.1 hud
    · simpa [W,line,U,hB] using mul_pos ht.1 hwd
    · rw [sline,show S (p b) = 0 by simp [S,U,W,hB]]
      have hh : 0 < S (p d) := add_pos hud hwd
      nlinarith [mul_pos (sub_pos.mpr ht.2) hh]
  · left
    refine ⟨fun H => hcard.ne' (triangle_neighbors_card hV.card_ge hba hbc H), ?_, ?_⟩
    rotate_left
    · intro k hk hkb hka hkc hK
      have hm : e.symm (p k) ∈ triangleUV := by
        rw [faceHull_eq_triangle p hba.ne hbc.ne hac] at hK
        obtain ⟨z,hz,hz'⟩ := hK
        have hz' : e z = p k := hz'
        rw [← hz',e.symm_apply_apply]
        exact hz
      have hkt : S (p k) ≤ 1 := hm.2.2
      have hu : 0 < U (p k) := by
        by_contra! h
        have hu' := le_antisymm h hm.1
        exact ((onAxis _ hm.1 hm.2.1 hkt (Or.inl hu')).elim
          (fun h => (hV.on_side hba hk h).elim hkb hka)
          (fun h => (hV.on_side hbc hk h).elim hkb hkc))
      have hw : 0 < W (p k) := by
        by_contra! h
        have hw' := le_antisymm h hm.2.1
        exact ((onAxis _ hm.1 hm.2.1 hkt (Or.inr hw')).elim
          (fun h => (hV.on_side hba hk h).elim hkb hka)
          (fun h => (hV.on_side hbc hk h).elim hkb hkc))
      exact hD ⟨k,Finset.mem_filter.mpr ⟨hk,hu,hw,hkt⟩⟩
    apply Set.disjoint_left.mpr
    intro x hxo hxb
    obtain ⟨i,j,he,hs⟩ := mem_cycleBoundary.mp hxb
    have H (k : Fin m) (hk : k ∈ V) (hu : 0 < U (p k)) (hv : 0 < W (p k)) (hs : S (p k) ≤ 1) : False :=
      hD ⟨k,Finset.mem_filter.mpr ⟨hk,hu,hv,hs⟩⟩
    have hx : 0 < U x ∧ 0 < W x ∧ S x = 1 := by
      obtain ⟨t,ht,rfl⟩ := (openSegment_eq_image_lineMap ℝ (p a) (p c)) ▸ hxo
      refine ⟨?_,?_,?_⟩
      · simpa [U,line,hA,hC] using sub_pos.mpr ht.2
      · simpa [W,line,hA,hC] using ht.1
      · simp [sline,S,U,W,hA,hC]
    have near {y : Coordinates} (hy : y ∈ segment ℝ (p i) (p j)) (hsy : S y < 1) : False := by
      let f : ℝ → Coordinates := AffineMap.lineMap x y
      have hfc : Continuous f := by
        unfold f
        apply continuous_pi
        intro k
        simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        fun_prop
      have hf₀ : f 0 = x := AffineMap.lineMap_apply_zero ..
      let O : Set ℝ := {t | 0 < U (f t) ∧ 0 < W (f t)}
      have ho : IsOpen O := (isOpen_lt continuous_const ((continuous_fst.comp e.symm.continuous).comp hfc)).inter
        (isOpen_lt continuous_const ((continuous_snd.comp e.symm.continuous).comp hfc))
      have h0 : (0 : ℝ) ∈ O := by simpa [O,hf₀] using ⟨hx.1,hx.2.1⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h0)
      let t := min (δ/2) (1/2)
      have ht₀ : 0 < t := lt_min (by positivity) (by norm_num)
      have ht₁ : t ≤ 1 := (min_le_right ..).trans (by norm_num)
      have htd : t < δ := (min_le_left ..).trans_lt (by linarith)
      have hot : t ∈ O := hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht₀] using htd)
      have htS : f t ∈ segment ℝ (p i) (p j) := (convex_segment (𝕜 := ℝ) _ _).segment_subset hs hy
        ((segment_eq_image_lineMap ℝ x y).symm ▸ mem_image_of_mem _ (show t ∈ Icc 0 1 from ⟨ht₀.le,ht₁⟩))
      have htlt : S (f t) < 1 := by
        change S (AffineMap.lineMap x y t) < 1
        rw [sline,hx.2.2]
        nlinarith [mul_neg_of_pos_of_neg ht₀ (sub_neg.mpr hsy)]
      exact capAvoid 1 le_rfl (fun k hk hu hv hs => (H k hk hu hv hs).elim)
        hot.1 hot.2 htlt (mem_cycleBoundary.mpr ⟨i,j,he,htS⟩)
    have hsi : 1 ≤ S (p i) := le_of_not_gt (near (left_mem_segment ..))
    have hsj : 1 ≤ S (p j) := le_of_not_gt (near (right_mem_segment ..))
    obtain ⟨t,ht,hxt⟩ := (segment_eq_image_lineMap ℝ (p i) (p j)) ▸ hs
    have ht₀ : 0 < t := by
      by_contra! h
      have h' : t = 0 := le_antisymm h ht.1
      have heq : p i = x := by simpa [h'] using hxt
      exact H i he.1 (heq.symm ▸ hx.1) (heq.symm ▸ hx.2.1) (heq.symm ▸ hx.2.2.le)
    have ht₁ : t < 1 := by
      by_contra! h
      have h' : t = 1 := le_antisymm ht.2 h
      have heq : p j = x := by simpa [h'] using hxt
      exact H j he.2.1 (heq.symm ▸ hx.1) (heq.symm ▸ hx.2.1) (heq.symm ▸ hx.2.2.le)
    have hform := sline (p i) (p j) t
    rw [hxt,hx.2.2] at hform
    have ei : S (p i) = 1 := by
      by_contra h
      have hl := lt_of_le_of_ne hsi (Ne.symm h)
      nlinarith [mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr hl), mul_nonneg ht₀.le (sub_nonneg.mpr hsj)]
    have ej : S (p j) = 1 := by
      by_contra h
      have hl := lt_of_le_of_ne hsj (Ne.symm h)
      nlinarith [mul_nonneg (sub_nonneg.mpr ht₁.le) (sub_nonneg.mpr hsi), mul_pos ht₀ (sub_pos.mpr hl)]
    have side (k : Fin m) (hk : k ∈ V) (hs : S (p k) = 1) : U (p k) ≤ 0 ∨ 1 ≤ U (p k) := by
      by_contra! h
      apply H k hk h.1 _ hs.le
      unfold S at hs
      linarith
    have hlow : min (U (p i)) (U (p j)) ≤ 0 := by
      rcases side i he.1 ei with h | h
      · exact (min_le_left ..).trans h
      · rcases side j he.2.1 ej with hj | hj
        · exact (min_le_right ..).trans hj
        · have hz := congrArg Prod.fst (line (p i) (p j) t)
          rw [hxt] at hz
          change U x = (1-t)*U (p i)+t*U (p j) at hz
          unfold S at hx
          nlinarith [mul_nonneg (sub_nonneg.mpr ht₁.le) (sub_nonneg.mpr h),
            mul_nonneg ht₀.le (sub_nonneg.mpr hj), hx.2.1, hx.2.2]
    have hhigh : 1 ≤ max (U (p i)) (U (p j)) := by
      rcases side i he.1 ei with h | h
      · rcases side j he.2.1 ej with hj | hj
        · have hz := congrArg Prod.fst (line (p i) (p j) t)
          rw [hxt] at hz
          change U x = (1-t)*U (p i)+t*U (p j) at hz
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht₁.le) h,
            mul_nonpos_of_nonneg_of_nonpos ht₀.le hj, hx.1]
        · exact hj.trans (le_max_right ..)
      · exact h.trans (le_max_left ..)
    have hcont : Continuous U := continuous_fst.comp e.symm.continuous
    have Himg := ((convex_segment (𝕜 := ℝ) (p i) (p j)).isPreconnected.image U hcont.continuousOn).ordConnected
    have hsub := Himg.uIcc_subset (mem_image_of_mem U (left_mem_segment ℝ (p i) (p j)))
      (mem_image_of_mem U (right_mem_segment ℝ (p i) (p j)))
    have sidepoint (y : Coordinates) (hyu : U y ∈ uIcc (U (p i)) (U (p j))) (hys : S y = 1) :
        y ∈ segment ℝ (p i) (p j) := by
      obtain ⟨z,hz,hzy⟩ := hsub hyu
      have hzU : U z = U y := hzy
      have hzS : S z = 1 := by
        obtain ⟨v,hv,rfl⟩ := (segment_eq_image_lineMap ℝ (p i) (p j)) ▸ hz
        rw [sline,ei,ej]; ring
      have hh : z = y := by
        apply e.symm.injective
        apply Prod.ext hzU
        change W z = W y
        unfold S at hzS hys
        linarith
      exact hh ▸ hz
    have hpa : p a ∈ segment ℝ (p i) (p j) := by
      apply sidepoint
      · change U (p a) ∈ Icc _ _
        rw [show U (p a) = 1 by simp [U,hA]]
        exact ⟨hlow.trans zero_le_one,hhigh⟩
      · simp [S,U,W,hA]
    have hpc : p c ∈ segment ℝ (p i) (p j) := by
      apply sidepoint
      · change U (p c) ∈ Icc _ _
        rw [show U (p c) = 0 by simp [U,hC]]
        exact ⟨hlow, zero_le_one.trans hhigh⟩
      · simp [S,U,W,hC]
    have hacN : CyclicNeighbor V a c := by
      rcases hV.at_vertex he ha hpa with rfl | rfl <;> rcases hV.at_vertex he hc hpc with rfl | rfl
      · exact (hac rfl).elim
      · exact Or.inl he
      · exact Or.inr he
      · exact (hac rfl).elim
    exact hcard.ne' (triangle_neighbors_card hV.card_ge hba hbc hacN)

end Mo100554

/-! ## Frontier and interior of a subdivision -/

namespace Mo100554

variable {m : ℕ}

theorem triangle_finset_cyclic {a b c i j : Fin m} (hn : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hi : i ∈ ({a,b,c} : Finset (Fin m))) (hj : j ∈ ({a,b,c} : Finset (Fin m))) (hij : i < j) :
    CyclicEdge ({a,b,c} : Finset (Fin m)) i j := by
  refine ⟨hi,hj,hij,?_⟩
  by_cases H : ∃ k ∈ ({a,b,c} : Finset (Fin m)), i < k ∧ k < j
  · obtain ⟨k,hk,hik,hkj⟩ := H
    have Hsub : ({i,j,k} : Finset (Fin m)) ⊆ {a,b,c} := by
      intro w hw
      rcases (show w = i ∨ w = j ∨ w = k by simpa using hw) with rfl | rfl | rfl
      · exact hi
      · exact hj
      · exact hk
    have He : ({i,j,k} : Finset (Fin m)) = {a,b,c} := by
      apply Finset.eq_of_subset_of_card_le Hsub
      simp [Finset.card_insert_of_notMem, hn.1, hn.2.1, hn.2.2, hij.ne, hik.ne, hkj.ne']
    right
    rw [← He]
    intro w hw
    rcases (show w = i ∨ w = j ∨ w = k by simpa using hw) with rfl | rfl | rfl
    · exact ⟨le_rfl,hij.le⟩
    · exact ⟨hij.le,le_rfl⟩
    · exact ⟨hik.le,hkj.le⟩
  · exact Or.inl (fun w hw h => H ⟨w,hw,h⟩)

/-- The exposed edges of a subdivision are precisely the cyclic boundary edges. -/
private theorem subdivision_exposure {p : Fin m → Coordinates} {V : Finset (Fin m)} {R : Set Coordinates}
    (hp : Function.Injective p) (h : PolygonSubdivision p V R) :
    ∃ fs : Finset (Finset (Fin m)), fs.Nonempty ∧ MeshEmbedding (smallMesh m fs) p ∧
      MeshRegion (smallMesh m fs) p = R ∧ (∀ t ∈ fs, t ⊆ V) ∧
      (∀ a b, CyclicEdge V a b → ∃ t ∈ fs, {a,b} ⊆ t) ∧
      ∀ a b, a < b → (IsExposedEdge (smallMesh m fs) a b ↔ CyclicEdge V a b) := by
  classical
  induction h with
  | @triangle i j k hd =>
    let t : Finset (Fin m) := {i,j,k}
    have he (q : Fin m → Coordinates) : MeshRegion (smallMesh m {t}) q = FaceHull q t := by
      ext x
      change x ∈ ⋃ f ∈ ({t} : Finset (Finset (Fin m))), FaceHull q f ↔ x ∈ FaceHull q t
      simp
    have B : MeshEmbedding (smallMesh m {t}) p := by
      refine ⟨hp,?_,?_⟩
      · intro w hw
        exact ⟨i,j,k,Finset.mem_singleton.mp hw,hd⟩
      · intro s hs u hu
        have hs' : s = t := Finset.mem_singleton.mp hs
        have hu' : u = t := Finset.mem_singleton.mp hu
        change FaceHull p s ∩ FaceHull p u = FaceHull p (s ∩ u)
        simp [hs',hu']
    have hij : i ≠ j := by rintro rfl; exact hd (by simp [doubledSignedArea])
    have hik : i ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea])
    have hjk : j ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea]; ring)
    refine ⟨{t},⟨t,by simp⟩,B,he p,?_,?_,?_⟩
    · intro s hs
      exact (Finset.mem_singleton.mp hs) ▸ Finset.Subset.refl _
    · intro a b hab
      exact ⟨t,by simp,Finset.insert_subset_iff.mpr ⟨hab.1,Finset.singleton_subset_iff.mpr hab.2.1⟩⟩
    · intro a b hab
      constructor
      · rintro ⟨_,s,hs,hsub,_⟩
        have ht : ({a,b} : Finset (Fin m)) ⊆ t := (Finset.mem_singleton.mp hs) ▸ hsub
        exact triangle_finset_cyclic ⟨hij,hik,hjk⟩ (ht (by simp)) (ht (by simp)) hab
      · intro h
        refine ⟨hab.ne,t,Finset.mem_singleton_self _,Finset.insert_subset_iff.mpr
          ⟨h.1,Finset.singleton_subset_iff.mpr h.2.1⟩,fun _ hv _ => Finset.mem_singleton.mp hv⟩
  | @split V i j A B hi hj hij hne ha hb he iha ihb =>
    obtain ⟨f,hfne,hf,hfR,hfv,hfe,hfx⟩ := iha
    obtain ⟨g,hgne,hg,hgR,hgv,hge,hgx⟩ := ihb
    obtain ⟨hle,hre⟩ := chord_cyclicEdges hi hj hij
    have hd₁ := hfe i j hle
    have hd₂ := hge i j hre
    refine ⟨f ∪ g,hfne.mono Finset.subset_union_left,meshEmbedding_union hf hg hd₁ hd₂ ?_,?_,?_,?_,?_⟩
    · rw [hfR,hgR,he]
    · rw [meshRegion_union,hfR,hgR]
    · intro t ht
      rcases Finset.mem_union.mp ht with ht | ht
      · exact (hfv t ht).trans (Finset.filter_subset _ _)
      · exact (hgv t ht).trans (Finset.filter_subset _ _)
    · intro a b hab
      rcases hab.in_split hi hj hij with h₁ | h₂
      · obtain ⟨t, ht, hsub⟩ := hfe a b h₁
        exact ⟨t, Finset.mem_union_left _ ht, hsub⟩
      · obtain ⟨t, ht, hsub⟩ := hge a b h₂
        exact ⟨t, Finset.mem_union_right _ ht, hsub⟩
    · intro a b hab
      have H (s t : Finset (Fin m)) (hs : s ∈ f) (ht : t ∈ g)
          (h₁ : {a,b} ⊆ s) (h₂ : {a,b} ⊆ t) : a = i ∧ b = j := by
        have hsub : ({a,b} : Finset (Fin m)) ⊆ {i,j} := by
          intro k hk
          rw [← between_inter_around hi hj hij.le]
          exact Finset.mem_inter.mpr ⟨hfv s hs (h₁ hk),hgv t ht (h₂ hk)⟩
        have H₁ : a = i ∨ a = j := by simpa using hsub (show a ∈ ({a,b} : Finset _) by simp)
        have H₂ : b = i ∨ b = j := by simpa using hsub (show b ∈ ({a,b} : Finset _) by simp)
        rcases H₁ with rfl | rfl <;> rcases H₂ with rfl | rfl <;> (try exact ⟨rfl,rfl⟩) <;> omega
      have hh (t : Finset (Fin m)) (ht : t ∈ f) (hsub : {i,j} ⊆ t) : t ∉ g := by
        intro htg
        have ht' : t ⊆ {i,j} := by
          intro k hk
          rw [← between_inter_around hi hj hij.le]
          exact Finset.mem_inter.mpr ⟨hfv t ht hk,hgv t htg hk⟩
        obtain ⟨x,y,z,heq,hd⟩ := hf.2.1 t ht
        have e₁ : x = i ∨ x = j := by simpa using ht' (heq.symm ▸ (by simp : x ∈ ({x,y,z} : Finset _)))
        have e₂ : y = i ∨ y = j := by simpa using ht' (heq.symm ▸ (by simp : y ∈ ({x,y,z} : Finset _)))
        have e₃ : z = i ∨ z = j := by simpa using ht' (heq.symm ▸ (by simp : z ∈ ({x,y,z} : Finset _)))
        have d₁ : x ≠ y := by rintro rfl; exact hd (by simp [doubledSignedArea])
        have d₂ : x ≠ z := by rintro rfl; exact hd (by simp [doubledSignedArea])
        have d₃ : y ≠ z := by rintro rfl; exact hd (by simp [doubledSignedArea]; ring)
        grind
      by_cases hch : a = i ∧ b = j
      · obtain ⟨rfl,rfl⟩ := hch
        refine ⟨fun h => ?_,fun h => (hne h).elim⟩
        obtain ⟨s,hs,hsa⟩ := hd₁
        obtain ⟨t,ht,hta⟩ := hd₂
        obtain ⟨_,w,hw,_,hU⟩ := h
        have Hs := hU s (Finset.mem_union_left _ hs) hsa
        have Ht := hU t (Finset.mem_union_right _ ht) hta
        exact (hh s hs hsa (Hs.trans Ht.symm ▸ ht)).elim
      · constructor
        · rintro ⟨_,t,ht,hsub,hu⟩
          rcases Finset.mem_union.mp ht with ht | ht
          · have hex : IsExposedEdge (smallMesh m f) a b :=
              ⟨hab.ne,t,ht,hsub,fun u hu' h => hu u (Finset.mem_union_left _ hu') h⟩
            exact ((hfx a b hab).mp hex |>.of_between hi hj hij).resolve_right hch
          · have hex : IsExposedEdge (smallMesh m g) a b :=
              ⟨hab.ne,t,ht,hsub,fun u hu' h => hu u (Finset.mem_union_right _ hu') h⟩
            exact ((hgx a b hab).mp hex |>.of_around hi hj hij).resolve_right hch
        · intro h
          rcases h.in_split hi hj hij with h₁ | h₂
          · obtain ⟨_,t,ht,hsub,hu⟩ := (hfx a b hab).mpr h₁
            refine ⟨hab.ne,t,Finset.mem_union_left _ ht,hsub,fun u hu' huv => ?_⟩
            rcases Finset.mem_union.mp hu' with hu' | hu'
            · exact hu u hu' huv
            · exact (hch (H t u ht hu' hsub huv)).elim
          · obtain ⟨_,t,ht,hsub,hu⟩ := (hgx a b hab).mpr h₂
            refine ⟨hab.ne,t,Finset.mem_union_right _ ht,hsub,fun u hu' huv => ?_⟩
            rcases Finset.mem_union.mp hu' with hu' | hu'
            · exact (hch (H u t hu' ht huv hsub)).elim
            · exact hu u hu' huv

theorem subdivision_regular {p : Fin m → Coordinates} {V : Finset (Fin m)} {R : Set Coordinates}
    (hp : Function.Injective p) (h : PolygonSubdivision p V R) :
    IsCompact R ∧ (interior R).Nonempty ∧ closure (interior R) = R ∧ frontier R = cycleBoundary p V := by
  obtain ⟨f,hfne,hf,rfl,_,_,he⟩ := subdivision_exposure hp h
  have hreg := regular_meshRegion hf hfne
  refine ⟨hreg.1,hreg.2.1,hreg.2.2,?_⟩
  rw [frontier_meshRegion hf hfne]
  ext x
  constructor
  · intro hx
    obtain ⟨⟨⟨a,b⟩,hab⟩,hx⟩ := mem_iUnion.mp hx
    change x ∈ FaceHull p ({a,b} : Finset (Fin m)) at hx
    rw [faceHull_pair] at hx
    rcases lt_or_gt_of_ne hab.1 with h | h
    · exact mem_cycleBoundary.mpr ⟨a,b,(he a b h).mp hab,hx⟩
    · have hba : IsExposedEdge (smallMesh m f) b a := by
        simpa [IsExposedEdge, ne_comm, Finset.pair_comm] using hab
      exact mem_cycleBoundary.mpr ⟨b,a,(he b a h).mp hba,(segment_symm ℝ (p a) (p b)) ▸ hx⟩
  · intro hx
    obtain ⟨a,b,he',hx⟩ := mem_cycleBoundary.mp hx
    exact mem_iUnion.mpr ⟨⟨(a,b),(he _ _ he'.2.2.1).mpr he'⟩,(faceHull_pair p a b).symm ▸ hx⟩

theorem subdivision_boundary_circle {p : Fin m → Coordinates} {V : Finset (Fin m)} {R : Set Coordinates}
    (hp : Function.Injective p) (h : PolygonSubdivision p V R) : Nonempty (Circle ≃ₜ frontier R) := by
  obtain ⟨f,hpEmbed,href,hR,hF,_⟩ := subdivision_mesh hp h
  have hfaces : f.Nonempty := by
    by_contra! hfe
    have H := (subdivision_regular hp h).2.1
    rw [← hR,hfe] at H
    have H' : MeshRegion (smallMesh m ∅) p = ∅ := by
      ext x
      change x ∈ ⋃ f ∈ (∅ : Finset (Finset (Fin m))), FaceHull p f ↔ x ∈ (∅ : Set Coordinates)
      simp
    simp [H'] at H
  let q := ReferencePoints m
  let D : Set Plane := planeCoordinates ⁻¹' MeshRegion (smallMesh m f) q
  have hconv : Convex ℝ D := by
    let c := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
    change Convex ℝ (c ⁻¹' MeshRegion (smallMesh m f) q)
    rw [hF,faceHull_eq_convexHull]
    exact (convex_convexHull ℝ _).linear_preimage c.toLinearMap
  have hreg := regular_meshRegion href hfaces
  have hD : (interior D).Nonempty := by
    rw [← planeCoordinates.preimage_interior]
    exact hreg.2.1.preimage planeCoordinates.surjective
  obtain ⟨g,_,_,hg⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hconv hD (planeCoordinates.isCompact_preimage.mpr hreg.1).isBounded
  let e := (g.image (frontier D)).trans (Homeomorph.setCongr hg)
  have he : planeCoordinates '' frontier D = frontier (MeshRegion (smallMesh m f) q) := by
    rw [← planeCoordinates.preimage_frontier]
    exact image_preimage_eq _ planeCoordinates.surjective
  let F := (planeCoordinates.image (frontier D)).trans (Homeomorph.setCongr he)
  exact ⟨circlePlane.trans (e.symm.trans (F.trans
    ((exposedWeightsHomeomorph href hfaces).symm.trans
      ((exposedWeightsHomeomorph hpEmbed hfaces).trans (Homeomorph.setCongr (congrArg frontier hR))))))⟩

theorem subdivision_interior_connected {p : Fin m → Coordinates} {V : Finset (Fin m)} {R : Set Coordinates}
    (hp : Function.Injective p) (h : PolygonSubdivision p V R) : IsConnected (interior R) := by
  induction h with
  | @triangle i j k hd =>
    exact ⟨(subdivision_regular hp (PolygonSubdivision.triangle hd)).2.1,
      (by rw [faceHull_eq_convexHull]; exact (convex_convexHull ..).interior.isPreconnected)⟩
  | @split V i j A B hi hj hij hne ha hb he iha ihb =>
    have hR := subdivision_regular hp (PolygonSubdivision.split hi hj hij hne ha hb he)
    have hA := subdivision_regular hp ha
    have hB := subdivision_regular hp hb
    let z := AffineMap.lineMap (p i) (p j) (1/2 : ℝ)
    have hz : z ∈ openSegment ℝ (p i) (p j) := by
      rw [openSegment_eq_image_lineMap]
      exact ⟨1/2, by norm_num,rfl⟩
    have hz' : z ∈ A ∩ B := he.symm ▸ (faceHull_pair p i j).symm ▸ openSegment_subset_segment ℝ (p i) (p j) hz
    have hzint : z ∈ interior (A ∪ B) := by
      by_contra H
      have H' : z ∈ frontier (A ∪ B) := ⟨subset_closure (Or.inl hz'.1),H⟩
      rw [hR.2.2.2] at H'
      -- Any non-chord cyclic edge is in one child. Its triangle can meet the other child only on the chord.
      obtain ⟨a,b,hab,hzab⟩ := mem_cycleBoundary.mp H'
      obtain ⟨f,hfne,hf,hRf,hfv,hedge,_⟩ := subdivision_exposure hp ha
      obtain ⟨g,hgne,hg,hRg,hgv,hedge',_⟩ := subdivision_exposure hp hb
      obtain ⟨hle,hre⟩ := chord_cyclicEdges hi hj hij
      have key (w : Finset (Finset (Fin m))) (hW : MeshEmbedding (smallMesh m w) p)
          (hE : ∃ t ∈ w, {a,b} ⊆ t) (hD : ∃ t ∈ w, {i,j} ⊆ t) : False := by
        obtain ⟨u,hu,hu'⟩ := hE
        obtain ⟨v,hv,hv'⟩ := hD
        have hx : z ∈ FaceHull p ({a,b} ∩ {i,j}) := (faceHull_inter_subfaces hW hu hv hu' hv') ▸
          show z ∈ FaceHull p {a,b} ∩ FaceHull p {i,j} from
            ⟨(faceHull_pair p a b).symm ▸ hzab,(faceHull_pair p i j).symm ▸ openSegment_subset_segment ℝ (p i) (p j) hz⟩
        have ht : ({i,j} : Finset (Fin m)) ⊆ {a,b} := by
          change z ∈ FaceHull p (_ ∩ _) at hx
          obtain ⟨w,hw,hwz⟩ := mem_faceHull_iff_weights.mp hx
          obtain ⟨u,hu,hui,huj,huz⟩ := lineMap_weights p hij.ne (u := 1/2) (by norm_num) (by norm_num)
          have huz' : barycenter p u = z := huz
          have hew := mesh_weights_unique hW hv hv
            (faceWeights_mono (Finset.inter_subset_right.trans hv') hw) (faceWeights_mono hv' hu)
            (hwz.trans huz'.symm)
          subst w
          apply Finset.insert_subset_iff.mpr
          exact ⟨by by_contra hi'; linarith [hw.2 i (fun H => hi' (Finset.mem_inter.mp H).1)],
            Finset.singleton_subset_iff.mpr (by by_contra hj'; linarith [hw.2 j (fun H => hj' (Finset.mem_inter.mp H).1)])⟩
        have hia : i = a ∨ i = b := by simpa using ht (show i ∈ ({i,j} : Finset _) by simp)
        have hjb : j = a ∨ j = b := by simpa using ht (show j ∈ ({i,j} : Finset _) by simp)
        have hlt := hab.2.2.1
        rcases hia with rfl | rfl <;> rcases hjb with rfl | rfl
        · exact hij.ne rfl
        · exact hne hab
        · exact hij.asymm hlt
        · exact hij.ne rfl
      exact (hab.in_split hi hj hij).elim (fun h => key f hf (hedge a b h) (hedge i j hle))
        (fun h => key g hg (hedge' a b h) (hedge' i j hre))
    have ha' : IsPreconnected (insert z (interior A)) := iha.isPreconnected.subset_closure
      (subset_insert ..) (insert_subset_iff.mpr ⟨hA.2.2.1.symm ▸ hz'.1,subset_closure⟩)
    have hb' : IsPreconnected (insert z (interior B)) := ihb.isPreconnected.subset_closure
      (subset_insert ..) (insert_subset_iff.mpr ⟨hB.2.2.1.symm ▸ hz'.2,subset_closure⟩)
    have hc := ha'.union z (mem_insert ..) (mem_insert ..) hb'
    refine ⟨hR.2.1,hc.subset_closure ?_ ?_⟩
    · exact union_subset (insert_subset_iff.mpr ⟨hzint,interior_mono subset_union_left⟩)
        (insert_subset_iff.mpr ⟨hzint,interior_mono subset_union_right⟩)
    · apply interior_subset.trans
      have hAC := closure_mono (show interior A ⊆ insert z (interior A) ∪ insert z (interior B) from
        (subset_insert ..).trans subset_union_left)
      have hBC := closure_mono (show interior B ⊆ insert z (interior A) ∪ insert z (interior B) from
        (subset_insert ..).trans subset_union_right)
      apply union_subset
      · intro x hx
        exact hAC (hA.2.2.1.symm ▸ hx)
      · intro x hx
        exact hBC (hB.2.2.1.symm ▸ hx)

end Mo100554

/-! ## Intersection of the two regions along a chord -/

namespace Mo100554

variable {m : ℕ}

theorem preconnected_avoiding_frontier {K S : Set Coordinates} (hK : IsClosed K) (hS : IsPreconnected S)
    (hd : Disjoint S (frontier K)) (hne : (S ∩ Kᶜ).Nonempty) : S ⊆ Kᶜ := by
  refine hS.subset_left_of_subset_union (u := Kᶜ) (v := interior K) hK.isOpen_compl isOpen_interior ?_ ?_ hne
  · exact disjoint_left.mpr fun _ h h' => h (interior_subset h')
  · intro x hx
    by_cases h : x ∈ K
    · right
      by_contra hn
      exact disjoint_left.mp hd hx ⟨subset_closure h,hn⟩
    · exact Or.inl h

/-- The two ends of a compact line section belong to the frontier. -/
theorem section_frontier {K : Set Coordinates} (hK : IsCompact K) {x : Coordinates}
    (hx : x ∈ K) (s : ℝ) : ∃ a ∈ frontier K, ∃ b ∈ frontier K,
      projection s a = projection s x ∧ projection s b = projection s x ∧ x ∈ segment ℝ a b := by
  let g (t : ℝ) : Coordinates := ![projection s x - s*t, t]
  have gzero (t : ℝ) : g t 0 = projection s x - s*t := rfl
  have gone (t : ℝ) : g t 1 = t := rfl
  have hgc : Continuous g := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun t : ℝ => projection s x - s*t)
      fun_prop
    · change Continuous (fun t : ℝ => t)
      exact continuous_id
  have hg (t : ℝ) : projection s (g t) = projection s x := by simp [gzero,gone]
  have hself : g (x 1) = x := by
    funext i
    fin_cases i
    · change projection s x - s*x 1 = x 0
      simp
    · rfl
  let T := g ⁻¹' K
  have ht : (x 1) ∈ T := by change g (x 1) ∈ K; rwa [hself]
  have hT : IsCompact T := (hK.image (continuous_apply 1)).of_isClosed_subset (hK.isClosed.preimage hgc)
    (fun t ht => ⟨g t, ht, gone t⟩)
  obtain ⟨l,hl,hmin⟩ := hT.exists_isMinOn ⟨_,ht⟩ continuous_id.continuousOn
  obtain ⟨r,hr,hmax⟩ := hT.exists_isMaxOn ⟨_,ht⟩ continuous_id.continuousOn
  have fend (a : ℝ) (ha : a ∈ T) (h : IsMinOn id T a ∨ IsMaxOn id T a) : g a ∈ frontier K := by
    refine ⟨subset_closure ha,?_⟩
    intro hai
    have H := hgc.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hai)
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp H
    rcases h with h | h
    · have hlt : g (a - δ/2) ∈ K := hsub (by rw [Metric.mem_ball, Real.dist_eq]; rw [show a - δ/2 - a = -(δ/2) by ring, abs_neg, abs_of_pos (by positivity)]; linarith)
      have H := h hlt
      change a ≤ a - δ/2 at H
      linarith
    · have hlt : g (a + δ/2) ∈ K := hsub (by rw [Metric.mem_ball, Real.dist_eq]; rw [show a + δ/2 - a = δ/2 by ring, abs_of_pos (by positivity)]; linarith)
      have H := h hlt
      change a + δ/2 ≤ a at H
      linarith
  refine ⟨g l,fend l hl (Or.inl hmin),g r,fend r hr (Or.inr hmax),hg l,hg r,?_⟩
  have H : x 1 ∈ segment ℝ l r := by
    rw [segment_eq_Icc (show l ≤ r from (hmin ht).trans (hmax ht))]
    exact ⟨hmin ht,hmax ht⟩
  obtain ⟨u,v,hu,hv,huv,he⟩ := H
  change u*l+v*r = x 1 at he
  refine ⟨u,v,hu,hv,huv,?_⟩
  rw [← hself]
  funext k
  fin_cases k
  · change u * (projection s x - s*l) + v * (projection s x - s*r) = projection s x - s*x 1
    linear_combination projection s x * huv - s * he
  · exact he

theorem hull_triangle_convex (p : Fin m → Coordinates) (a b c : Fin m) : Convex ℝ (FaceHull p {a,b,c}) := by
  rw [faceHull_eq_convexHull]
  exact convex_convexHull ..

theorem cap_in_triangle {V : Finset (Fin m)} {p : Fin m → Coordinates} {K : Set Coordinates}
    (hK : IsCompact K) (hf : frontier K = cycleBoundary p V) {a b d : Fin m} {s M : ℝ}
    (hlarge : ∀ i ∈ V, i ≠ b → projection s (p i) ≤ M)
    (hnbr : ∀ k, CyclicNeighbor V b k → k = a ∨ k = d) {x : Coordinates}
    (hx : x ∈ K) (hcap : M < projection s x) : x ∈ FaceHull p {b,a,d} := by
  have H (y : Coordinates) (hy : y ∈ frontier K) (hycap : M < projection s y) :
      y ∈ FaceHull p {b,a,d} := by
    rw [hf] at hy
    obtain ⟨i,j,he,hy⟩ := mem_cycleBoundary.mp hy
    have heither : i = b ∨ j = b := by
      by_contra! h
      have H := (convex_Iic (𝕜 := ℝ) M).affine_preimage (projection s).toAffineMap
      exact (not_le_of_gt hycap) (H.segment_subset (hlarge i he.1 h.1) (hlarge j he.2.1 h.2) hy)
    have kv : Convex ℝ (FaceHull p {b,a,d}) := hull_triangle_convex p b a d
    have hb' : p b ∈ FaceHull p ({b,a,d} : Finset (Fin m)) := vertex_mem_faceHull p (by simp)
    rcases heither with rfl | rfl
    · have hj : j = i ∨ j = a ∨ j = d := (hnbr j (Or.inl he)).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))
      exact kv.segment_subset hb' (vertex_mem_faceHull p (by simpa using hj)) hy
    · have hi : i = j ∨ i = a ∨ i = d := (hnbr i (Or.inr he)).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))
      exact kv.segment_subset (vertex_mem_faceHull p (by simpa using hi)) hb' hy
  obtain ⟨u,hu,v,hv,hu',hv',h⟩ := section_frontier hK hx s
  exact (hull_triangle_convex p b a d).segment_subset (H u hu (hu'.symm ▸ hcap)) (H v hv (hv'.symm ▸ hcap)) h

/-- Removing a nondegenerate closed segment from a circle leaves a connected arc. -/
theorem circle_diff_segment_connected {C : Set Coordinates} (hC : Nonempty (Circle ≃ₜ C))
    {a b : Coordinates} (hab : a ≠ b) (hD : segment ℝ a b ⊆ C) :
    IsPreconnected (C \ segment ℝ a b) := by
  obtain ⟨e⟩ := hC
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let E := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).trans e
  let x : C := ⟨a,hD (left_mem_segment ..)⟩
  obtain ⟨r, hr, hxr⟩ := AddCircle.eq_coe_Ico (E.symm x)
  let F (t : ℝ) : Coordinates := (E (t : AddCircle (1 : ℝ))).val
  have hFc : Continuous F := continuous_subtype_val.comp (E.continuous.comp (AddCircle.continuous_mk' _))
  have hFa : F r = a := congrArg Subtype.val ((congrArg E hxr).trans (E.apply_symm_apply x))
  let I := Ioo r (r + 1)
  have hF (t : ℝ) (ht : t ∈ I) : F t ∈ C \ {a} := by
    refine ⟨(E _).property,?_⟩
    intro he
    have H := E.injective (Subtype.ext (show F t = F r from he.trans hFa.symm))
    exact ht.1.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self ht)
      (show r ∈ Ico r (r+1) from ⟨le_rfl,lt_add_of_pos_right _ zero_lt_one⟩)).mp H)
  let d := segment ℝ a b \ {a}
  have hd : d = AffineMap.lineMap a b '' Ioc (0 : ℝ) 1 := by
    change segment ℝ a b \ {a} = _
    rw [segment_eq_image_lineMap]
    ext y
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hne⟩
      refine ⟨t,⟨?_,ht.2⟩,rfl⟩
      exact lt_of_le_of_ne ht.1 (fun h => hne (by simp [← h]))
    · rintro ⟨t,ht,rfl⟩
      refine ⟨⟨t,⟨ht.1.le,ht.2⟩,rfl⟩,fun h => ht.1.ne' ?_⟩
      exact AffineMap.lineMap_injective (k := ℝ) (V1 := Coordinates) hab (h.trans (AffineMap.lineMap_apply_zero ..).symm)
  have hline : Continuous (AffineMap.lineMap a b : ℝ → Coordinates) := by
    apply continuous_pi
    intro k
    simp only [AffineMap.lineMap_apply_module,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have hda : a ∈ closure d := by
    rw [hd]
    apply image_closure_subset_closure_image hline
    refine ⟨0, ?_, AffineMap.lineMap_apply_zero ..⟩
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl,zero_le_one⟩
  have hdconn : IsPreconnected d := hd.symm ▸ isPreconnected_Ioc.image _ hline.continuousOn
  let B : Set ℝ := {t ∈ I | F t ∈ segment ℝ a b}
  have hparam (U : Set Coordinates) (hU : U ⊆ C \ {a}) (hu : IsPreconnected U) :
      IsPreconnected {t ∈ I | F t ∈ U} := by
    let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hu
    let G₀ (y : U) : C := ⟨y.val,(hU y.property).1⟩
    have hG₀ : Continuous G₀ := continuous_subtype_val.subtype_mk _
    let G (y : U) : ℝ := (AddCircle.equivIco (1 : ℝ) r (E.symm (G₀ y))).val
    have hG : Continuous G := by
      apply continuous_iff_continuousAt.mpr
      intro y
      have H : E.symm ⟨y.val,(hU y.property).1⟩ ≠ (r : AddCircle (1 : ℝ)) := by
        intro H
        apply (hU y.property).2
        simp only [mem_singleton_iff]
        simpa only [E.apply_symm_apply] using (congrArg (fun z => (E z).val) H).trans hFa
      have hG₁ := E.symm.continuous.comp hG₀
      have hG₂ : ContinuousAt (fun w : U => AddCircle.equivIco (1 : ℝ) r (E.symm (G₀ w))) y :=
        ContinuousAt.comp' (AddCircle.continuousAt_equivIco _ _ H) (hG₁.continuousAt (x := y))
      exact continuousAt_subtype_val.comp hG₂
    have he : range G = {t ∈ I | F t ∈ U} := by
      ext t
      constructor
      · rintro ⟨y,rfl⟩
        have hgI := (AddCircle.equivIco (1 : ℝ) r (E.symm ⟨y.val,(hU y.property).1⟩)).property
        have hgF : F (G y) = y.val := by simp [F,G,G₀]
        refine ⟨⟨lt_of_le_of_ne hgI.1 (fun h => (hU y.property).2 ?_),hgI.2⟩,hgF.symm ▸ y.property⟩
        rw [← hgF,← h, hFa]
        exact mem_singleton _
      · rintro ⟨ht,htU⟩
        refine ⟨⟨F t,htU⟩,?_⟩
        simpa [G,F,G₀] using AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (Ioo_subset_Ico_self ht)
    exact he ▸ isPreconnected_range hG
  have hB : OrdConnected B := by
    have H := hparam d (fun _ hx => ⟨hD hx.1,hx.2⟩) hdconn
    have he : {t ∈ I | F t ∈ d} = B := by
      ext t
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,(hF _ h.1).2⟩⟩
    exact (he ▸ H).ordConnected
  have hsurj (y : Coordinates) (hy : y ∈ C \ {a}) : ∃ t ∈ I, F t = y := by
    let z : C := ⟨y,hy.1⟩
    let t := AddCircle.equivIco (1 : ℝ) r (E.symm z)
    have ht : F t.val = y := by simp [t,F,z]
    have htr : r < t.val := lt_of_le_of_ne t.property.1 (fun h => hy.2 (by rw [← ht,← h,hFa]; exact mem_singleton _))
    exact ⟨t.val,⟨htr,t.property.2⟩,ht⟩
  have hBcom : OrdConnected (I \ B) := by
    refine ⟨fun s hs t ht u hu => ⟨⟨hs.1.1.trans_le hu.1,hu.2.trans_lt ht.1.2⟩,?_⟩⟩
    intro hub
    have sub : B ⊆ Icc s t := by
      intro v hv
      constructor
      · by_contra! h
        exact hs.2 (hB.out hv hub ⟨h.le,hu.1⟩)
      · by_contra! h
        exact ht.2 (hB.out hub hv ⟨hu.2,h.le⟩)
    have hi : d ⊆ F '' Icc s t := by
      intro y hy
      obtain ⟨v,hv,rfl⟩ := hsurj y ⟨hD hy.1,hy.2⟩
      exact mem_image_of_mem _ (sub ⟨hv,hy.1⟩)
    obtain ⟨v,hv,he⟩ := closure_minimal hi (isCompact_Icc.image hFc).isClosed hda
    exact (hF v ⟨hs.1.1.trans_le hv.1,hv.2.trans_lt ht.1.2⟩).2 he
  have he : F '' (I \ B) = C \ segment ℝ a b := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨(hF t ht.1).1,fun h => ht.2 ⟨ht.1,h⟩⟩
    · intro hy
      obtain ⟨t,ht,rfl⟩ := hsurj y ⟨hy.1,fun h => hy.2 (h ▸ left_mem_segment ..)⟩
      exact ⟨t,⟨ht,fun h => hy.2 h.2⟩,rfl⟩
  rw [← he]
  exact hBcom.isPreconnected.image _ hFc.continuousOn

theorem cycle_split_intersection {V : Finset (Fin m)} {p : Fin m → Coordinates}
    (hV : SimpleCycle p V) {i j : Fin m} (hi : i ∈ V) (hj : j ∈ V) (hij : i < j) :
    cycleBoundary p (betweenVertices V i j) ∩ cycleBoundary p (aroundVertices V i j) =
      segment ℝ (p i) (p j) := by
  obtain ⟨hl,hr⟩ := chord_cyclicEdges hi hj hij
  refine Subset.antisymm ?_ (subset_inter (neighbor_segment (Or.inl hl)) (neighbor_segment (Or.inl hr)))
  rintro x ⟨hx,hy⟩
  obtain ⟨a,b,ha,hxa⟩ := mem_cycleBoundary.mp hx
  obtain ⟨c,d,hc,hxc⟩ := mem_cycleBoundary.mp hy
  have shared {u : Fin m} (hu : u ∈ betweenVertices V i j) (hv : u ∈ aroundVertices V i j) : u = i ∨ u = j := by
    have H := Finset.mem_inter.mpr ⟨hu,hv⟩
    rw [between_inter_around hi hj hij.le] at H
    simpa using H
  rcases ha.of_between hi hj hij with h₁ | ⟨rfl,rfl⟩
  · rcases hc.of_around hi hj hij with h₂ | ⟨rfl,rfl⟩
    · by_cases H : a = c ∧ b = d
      · obtain ⟨rfl,rfl⟩ := H
        have ha' := shared ha.1 hc.1
        have hb' := shared ha.2.1 hc.2.1
        have H' := ha.2.2.1
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact (H'.false).elim
        · exact hxa
        · exact (hij.asymm H').elim
        · exact (H'.false).elim
      · obtain ⟨v,⟨hv,hw⟩,rfl⟩ := hV.at_edge h₁ h₂ (not_and_or.mp H) ⟨hxa,hxc⟩
        have hv₁ : v ∈ betweenVertices V i j := hv.elim (fun h => h.symm ▸ ha.1) (fun h => h.symm ▸ ha.2.1)
        have hv₂ : v ∈ aroundVertices V i j := hw.elim (fun h => h.symm ▸ hc.1) (fun h => h.symm ▸ hc.2.1)
        rcases shared hv₁ hv₂ with rfl | rfl
        · exact left_mem_segment ..
        · exact right_mem_segment ..
    · exact hxc
  · exact hxa

/-- The two compact pieces meet just along the chord if each remaining arc has an exterior point. -/
theorem regions_meet_at_chord {A B : Set Coordinates} {a b : Coordinates}
    (hA : IsCompact A) (hB : IsCompact B) (hb : closure (interior B) = B) (hBc : IsPreconnected (interior B))
    (hAcir : Nonempty (Circle ≃ₜ frontier A)) (hBcir : Nonempty (Circle ≃ₜ frontier B))
    (hab : a ≠ b) (hfront : frontier A ∩ frontier B = segment ℝ a b)
    (hAout : ((frontier A \ segment ℝ a b) ∩ Bᶜ).Nonempty)
    (hBout : ((frontier B \ segment ℝ a b) ∩ Aᶜ).Nonempty) : A ∩ B = segment ℝ a b := by
  have hdA : segment ℝ a b ⊆ frontier A := by rw [← hfront]; exact inter_subset_left
  have hdB : segment ℝ a b ⊆ frontier B := by rw [← hfront]; exact inter_subset_right
  have hdisA : Disjoint (frontier A \ segment ℝ a b) (frontier B) := by
    apply disjoint_left.mpr
    exact fun _ hx hy => hx.2 (hfront ▸ show _ ∈ frontier A ∩ frontier B from ⟨hx.1,hy⟩)
  have hdisB : Disjoint (frontier B \ segment ℝ a b) (frontier A) := by
    apply disjoint_left.mpr
    exact fun _ hx hy => hx.2 (hfront ▸ show _ ∈ frontier A ∩ frontier B from ⟨hy,hx.1⟩)
  have aoutside := preconnected_avoiding_frontier hB.isClosed
    (circle_diff_segment_connected hAcir hab hdA) hdisA hAout
  have boutside := preconnected_avoiding_frontier hA.isClosed
    (circle_diff_segment_connected hBcir hab hdB) hdisB hBout
  have hout : interior B ⊆ Aᶜ := by
    apply preconnected_avoiding_frontier hA.isClosed hBc
    · apply disjoint_left.mpr
      intro y hy hyA
      by_cases h : y ∈ segment ℝ a b
      · exact (hdB h).2 hy
      · exact aoutside ⟨hyA,h⟩ (interior_subset hy)
    · obtain ⟨x, ⟨hx,hxA⟩⟩ := hBout
      have hx' : x ∈ closure (interior B) := by rw [hb]; exact hB.isClosed.closure_eq ▸ hx.1.1
      obtain ⟨y,hyA,hy⟩ := mem_closure_iff_nhds.mp hx' _ (hA.isClosed.isOpen_compl.mem_nhds hxA)
      exact ⟨y,hy,hyA⟩
  refine Subset.antisymm ?_ (fun _ hx => ⟨hA.isClosed.closure_eq ▸ (hdA hx).1,
    hB.isClosed.closure_eq ▸ (hdB hx).1⟩)
  rintro x ⟨hxA,hxB⟩
  by_contra hxD
  exact boutside ⟨⟨subset_closure hxB,fun h => hout h hxA⟩,hxD⟩ hxA

theorem hull_nonneg_linear {p : Fin m → Coordinates} {V : Finset (Fin m)}
    (L : Coordinates →ₗ[ℝ] ℝ) {a : ℝ} (h : ∀ i ∈ V, L (p i) ≤ a) :
    ∀ x ∈ FaceHull p V, L x ≤ a := by
  exact faceHull_affine L.toAffineMap (convex_Iic _) h

theorem subdivision_subset_hull {p : Fin m → Coordinates} {V : Finset (Fin m)} {R : Set Coordinates}
    (h : PolygonSubdivision p V R) : R ⊆ FaceHull p V := by
  induction h with
  | triangle => exact Subset.rfl
  | split _ _ _ _ _ _ _ ih₁ ih₂ =>
    exact union_subset (ih₁.trans (faceHull_mono (Finset.filter_subset _ _)))
      (ih₂.trans (faceHull_mono (Finset.filter_subset _ _)))

end Mo100554

/-! ## Triangulation of a simple cycle -/

namespace Mo100554

variable {m : ℕ}

theorem CyclicNeighbor.in_split {V : Finset (Fin m)} {i j a b : Fin m}
    (hi : i ∈ V) (hj : j ∈ V) (hij : i < j) (h : CyclicNeighbor V a b) :
    CyclicNeighbor (betweenVertices V i j) a b ∨ CyclicNeighbor (aroundVertices V i j) a b := by
  rcases h with h | h <;> rcases h.in_split hi hj hij with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

theorem neighbors_only {V : Finset (Fin m)} (hV : 3 ≤ V.card) {b a c : Fin m}
    (ha : CyclicNeighbor V b a) (hc : CyclicNeighbor V b c) (hne : a ≠ c) :
    ∀ k, CyclicNeighbor V b k → k = a ∨ k = c := by
  obtain ⟨u,v,huv,hu,hv,he⟩ := two_cycle_neighbors hV ha.mem.1
  intro k hk
  rcases he a ha with rfl | rfl <;> rcases he c hc with rfl | rfl <;> grind

theorem three_vertices {V : Finset (Fin m)} {a b c : Fin m} (h : V.card = 3)
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    V = {a,b,c} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff, ha, hb, hc]
  · simp [h,Finset.card_insert_of_notMem,hab,hac,hbc]

theorem triangle_subdivision {p : Fin m → Coordinates} {V : Finset (Fin m)} {R : Set Coordinates}
    (h : PolygonSubdivision p V R) (hc : V.card = 3) : R = FaceHull p V := by
  cases h with
  | triangle => rfl
  | split hi hj hij hne ha hb he =>
    have hc' := split_card hi hj hij hne
    omega

theorem hull_triangle_side {p : Fin m → Coordinates} {i j k : Fin m} (L : Coordinates → ℝ)
    (hL : ∀ a b t, L (AffineMap.lineMap a b t) = (1-t)*L a + t*L b)
    (hi : L (p i) ≤ 0) (hj : L (p j) ≤ 0) (hk : L (p k) ≤ 0) :
    ∀ x ∈ FaceHull p {i,j,k}, L x ≤ 0 := by
  rw [faceHull_eq_convexHull]
  have cv : Convex ℝ {x | L x ≤ 0} := by
    apply convex_iff_segment_subset.mpr
    intro a ha b hb x hx
    obtain ⟨t,ht,rfl⟩ := (segment_eq_image_lineMap ℝ a b) ▸ hx
    change L (AffineMap.lineMap a b t) ≤ 0
    rw [hL]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) ha)
      (mul_nonpos_of_nonneg_of_nonpos ht.1 hb)
  apply convexHull_min _ cv
  rintro _ ⟨w,hw,rfl⟩
  rcases (show w = i ∨ w = j ∨ w = k by simpa using hw) with rfl | rfl | rfl
  · exact hi
  · exact hj
  · exact hk

private theorem open_segment_near_end {a b : Coordinates} {U : Set Coordinates} (hu : IsOpen U) (ha : a ∈ U) :
    ∃ x ∈ openSegment ℝ a b, x ∈ U := by
  have h : a ∈ closure (openSegment ℝ a b) := by rw [closure_openSegment]; exact left_mem_segment ..
  obtain ⟨x,hx,hxs⟩ := mem_closure_iff_nhds.mp h U (hu.mem_nhds ha)
  exact ⟨x,hxs,hx⟩

private theorem cut_order {p : Fin m → Coordinates} {V : Finset (Fin m)} {u v : Fin m}
    (hu : u ∈ V) (hv : v ∈ V) (hne : u ≠ v) (hn : ¬ CyclicNeighbor V u v)
    (hD : Disjoint (openSegment ℝ (p u) (p v)) (cycleBoundary p V)) :
    ∃ i j, i ∈ V ∧ j ∈ V ∧ i < j ∧ ¬ CyclicEdge V i j ∧
      Disjoint (openSegment ℝ (p i) (p j)) (cycleBoundary p V) ∧
      ({i,j} : Finset (Fin m)) = {u,v} ∧ segment ℝ (p i) (p j) = segment ℝ (p u) (p v) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨u,v,hu,hv,h,fun H => hn (Or.inl H),hD,rfl,rfl⟩
  · refine ⟨v,u,hv,hu,h,fun H => hn (Or.inr H),?_,Finset.pair_comm _ _,segment_symm ..⟩
    rw [openSegment_symm]
    exact hD

private theorem split_separating_vertices {p : Fin m → Coordinates} {V : Finset (Fin m)}
    (hp : Function.Injective p) (hV : SimpleCycle p V) {i j : Fin m} (hi : i ∈ V) (hj : j ∈ V)
    (hij : i < j) (hne : ¬ CyclicEdge V i j) {A B : Set Coordinates}
    (ha : PolygonSubdivision p (betweenVertices V i j) A) (hb : PolygonSubdivision p (aroundVertices V i j) B)
    (haout : ((frontier A \ segment ℝ (p i) (p j)) ∩ Bᶜ).Nonempty)
    (hbout : ((frontier B \ segment ℝ (p i) (p j)) ∩ Aᶜ).Nonempty) :
    PolygonSubdivision p V (A ∪ B) := by
  have hA := subdivision_regular hp ha
  have hB := subdivision_regular hp hb
  have H := regions_meet_at_chord hA.1 hB.1 hB.2.2.1
    (subdivision_interior_connected hp hb).isPreconnected
    (subdivision_boundary_circle hp ha) (subdivision_boundary_circle hp hb)
    (fun h => hij.ne (hp h)) (by rw [hA.2.2.2,hB.2.2.2,cycle_split_intersection hV hi hj hij]) haout hbout
  exact PolygonSubdivision.split hi hj hij hne ha hb ((faceHull_pair p i j).symm ▸ H)

set_option maxHeartbeats 1500000 in
theorem exists_subdivision_of_simpleCycle {p : Fin m → Coordinates} (hp : Function.Injective p)
    (V : Finset (Fin m)) (hV : SimpleCycle p V) : ∃ R, PolygonSubdivision p V R := by
  classical
  refine Finset.strongInductionOn (p := fun V => SimpleCycle p V → ∃ R, PolygonSubdivision p V R) V ?_ hV
  intro V IH hV
  have regular := hV.card_ge
  by_cases h : V.card = 3
  · obtain ⟨s,b,hb,hmax⟩ := exists_extreme_vertex (V := V) hp (Finset.card_pos.mp (by omega))
    obtain ⟨a,c,hac,hba,hbc,_⟩ := two_cycle_neighbors regular hb
    have hd := extremal_corner_nondegenerate hp hV hac hba hbc
      (hmax _ hba.mem.2 hba.ne.symm) (hmax _ hbc.mem.2 hbc.ne.symm)
    rw [three_vertices h hb hba.mem.2 hbc.mem.2 hba.ne hbc.ne hac]
    exact ⟨_, PolygonSubdivision.triangle hd⟩
  have chop {i j : Fin m} (hi : i ∈ V) (hj : j ∈ V) (hij : i < j) (hn : ¬ CyclicEdge V i j)
      (hD : Disjoint (openSegment ℝ (p i) (p j)) (cycleBoundary p V)) :
      ∃ A B, PolygonSubdivision p (betweenVertices V i j) A ∧ PolygonSubdivision p (aroundVertices V i j) B := by
    have hcard := split_card hi hj hij hn
    have H := split_simple hp hV hi hj hij hn hD
    obtain ⟨A,hA⟩ := IH _ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun h => hcard.2.1.ne (congrArg Finset.card h)⟩) H.1
    obtain ⟨B,hB⟩ := IH _ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun h => hcard.2.2.2.ne (congrArg Finset.card h)⟩) H.2
    exact ⟨A,B,hA,hB⟩
  obtain ⟨s,a,b,c,hba,hbc,hac,hmax,hd,hor⟩ := exists_corner_cut hp hV (by omega)
  rcases hor with ⟨hNe,hD,hvoid⟩ | ⟨d,hdV,hdb,hNe,hu,hv,hD⟩
  · obtain ⟨i,j,hi,hj,hij,hn,havoid,hpair,hseg⟩ := cut_order hba.mem.2 hbc.mem.2 hac hNe hD
    obtain ⟨A,B,hA,hB⟩ := chop hi hj hij hn havoid
    let W := betweenVertices V i j
    let U := aroundVertices V i j
    have hW : W ⊆ V := Finset.filter_subset _ _
    have hU : U ⊆ V := Finset.filter_subset _ _
    have hcard := split_card hi hj hij hn
    have hbc' : b ∈ W ∨ b ∈ U := Finset.mem_union.mp ((between_union_around V i j).symm ▸ hba.mem.1)
    have noBoth : ¬ (b ∈ W ∧ b ∈ U) := by
      intro H
      have H' := Finset.mem_inter.mpr H
      rw [between_inter_around hi hj hij.le,hpair] at H'
      exact (show b = a ∨ b = c by simpa using H').elim hba.ne hbc.ne
    have ht₁ := chord_subset_vertex_parts hi hj hij.le
    have ht₂ : ({a,c} : Finset (Fin m)) ⊆ W ∧ ({a,c} : Finset (Fin m)) ⊆ U := hpair ▸ ht₁
    have E := chord_cyclicEdges hi hj hij
    have rel (X : Finset (Fin m)) (hx : CyclicEdge X i j) : CyclicNeighbor X a c := by
      have e₁ : i = a ∨ i = c := by
        have H : i ∈ ({a,c} : Finset (Fin m)) := by rw [← hpair]; simp
        simpa using H
      have e₂ : j = a ∨ j = c := by
        have H : j ∈ ({a,c} : Finset (Fin m)) := by rw [← hpair]; simp
        simpa using H
      rcases e₁ with rfl | rfl <;> rcases e₂ with rfl | rfl
      · exact (hij.ne rfl).elim
      · exact Or.inl hx
      · exact Or.inr hx
      · exact (hij.ne rfl).elim
    have seeds (W U : Finset (Fin m)) (R Q : Set Coordinates)
        (hW : W ⊆ V) (hU : U ⊆ V) (hR : PolygonSubdivision p W R) (hQ : PolygonSubdivision p U Q)
        (h₁ : CyclicNeighbor W b a) (h₂ : CyclicNeighbor W b c) (h₃ : CyclicNeighbor W a c)
        (hWc : 3 ≤ W.card) (hUc : 3 ≤ U.card) (hbU : b ∉ U) (haU : a ∈ U) (hcU : c ∈ U) :
        ((frontier R \ segment ℝ (p a) (p c)) ∩ Qᶜ).Nonempty ∧
        ((frontier Q \ segment ℝ (p a) (p c)) ∩ Rᶜ).Nonempty := by
      have eq := triangle_neighbors_card hWc h₁ h₂ h₃
      have eqR := (triangle_subdivision hR eq).trans (congrArg (FaceHull p)
        (three_vertices eq h₁.mem.1 h₁.mem.2 h₂.mem.2 hba.ne hbc.ne hac))
      have hfrontR := (subdivision_regular hp hR).2.2.2
      have hfrontQ := (subdivision_regular hp hQ).2.2.2
      have neQ : U.Nonempty := ⟨a,haU⟩
      obtain ⟨k,hk,hkmax⟩ := U.exists_max_image (fun k => projection s (p k)) neQ
      have hbout : p b ∉ Q := fun H => (hmax k (hU hk) (fun h => hbU (h ▸ hk))).not_ge
        (hull_nonneg_linear (projection s) hkmax _ (subdivision_subset_hull hQ H))
      have hbase : p b ∉ segment ℝ (p a) (p c) := by
        intro H
        let r := max (projection s (p a)) (projection s (p c))
        have hlt : r < projection s (p b) := max_lt
          (hmax _ hba.mem.2 hba.ne.symm) (hmax _ hbc.mem.2 hbc.ne.symm)
        have hI := (convex_Iic (𝕜 := ℝ) r).affine_preimage (projection s).toAffineMap
        exact hlt.not_ge (hI.segment_subset (show projection s (p a) ≤ r from le_max_left ..)
          (show projection s (p c) ≤ r from le_max_right ..) H)
      refine ⟨⟨p b,⟨hfrontR.symm ▸ vertex_mem_cycleBoundary hWc h₁.mem.1,hbase⟩,hbout⟩,?_⟩
      obtain ⟨e,he,hne⟩ : ∃ e ∈ U, e ∉ ({a,c} : Finset (Fin m)) := by
        by_contra! h
        have H := Finset.card_le_card (show U ⊆ {a,c} from h)
        simp [Finset.card_insert_of_notMem,hac] at H
        omega
      have nea : e ≠ a := fun h => hne (h ▸ Finset.mem_insert_self ..)
      have nec : e ≠ c := fun h => hne (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hout : p e ∉ R := eqR ▸ hvoid e (hU he) (fun h => hbU (h ▸ he)) nea nec
      exact ⟨p e,⟨hfrontQ.symm ▸ vertex_mem_cycleBoundary hUc he,
        fun h => hout (eqR.symm ▸ faceHull_mono (by intro k hk; simp at hk; simp [hk]) ((faceHull_pair p a c).symm ▸ h))⟩,hout⟩
    have H₁ := hba.in_split hi hj hij
    have H₂ := hbc.in_split hi hj hij
    rcases hbc' with hbW | hbU
    · have hbU := fun h => noBoth ⟨hbW,h⟩
      obtain ⟨ha,hb⟩ := seeds W U A B hW hU hA hB
        (H₁.resolve_right (fun h => hbU h.mem.1)) (H₂.resolve_right (fun h => hbU h.mem.1))
        (rel W E.1) hcard.1 hcard.2.2.1 hbU (ht₂.2 (by simp)) (ht₂.2 (by simp))
      exact ⟨_,split_separating_vertices hp hV hi hj hij hn hA hB
        (by rwa [hseg]) (by rwa [hseg])⟩
    · have hbW := fun h => noBoth ⟨h,hbU⟩
      obtain ⟨hb,ha⟩ := seeds U W B A hU hW hB hA
        (H₁.resolve_left (fun h => hbW h.mem.1)) (H₂.resolve_left (fun h => hbW h.mem.1))
        (rel U E.2) hcard.2.2.1 hcard.1 hbW (ht₂.1 (by simp)) (ht₂.1 (by simp))
      exact ⟨_,split_separating_vertices hp hV hi hj hij hn hA hB
        (by rwa [hseg]) (by rwa [hseg])⟩
  · obtain ⟨i,j,hi,hj,hij,hn,havoid,hpair,hseg⟩ := cut_order hba.mem.1 hdV hdb.symm hNe hD
    obtain ⟨A,B,hA,hB⟩ := chop hi hj hij hn havoid
    let W := betweenVertices V i j
    let U := aroundVertices V i j
    have hW : W ⊆ V := Finset.filter_subset _ _
    have hU : U ⊆ V := Finset.filter_subset _ _
    have hcard := split_card hi hj hij hn
    have hb₁ := hba.in_split hi hj hij
    have hb₂ := hbc.in_split hi hj hij
    have hda : d ≠ a := fun h => hNe (h.symm ▸ hba)
    have hdc : d ≠ c := fun h => hNe (h.symm ▸ hbc)
    have Hch := chord_cyclicEdges hi hj hij
    have rel (X : Finset (Fin m)) (hx : CyclicEdge X i j) : CyclicNeighbor X b d := by
      have e₁ : i = b ∨ i = d := by
        have H : i ∈ ({b,d} : Finset (Fin m)) := by rw [← hpair]; simp
        simpa using H
      have e₂ : j = b ∨ j = d := by
        have H : j ∈ ({b,d} : Finset (Fin m)) := by rw [← hpair]; simp
        simpa using H
      rcases e₁ with rfl | rfl <;> rcases e₂ with rfl | rfl
      · exact (hij.ne rfl).elim
      · exact Or.inl hx
      · exact Or.inr hx
      · exact (hij.ne rfl).elim
    have swapSides : (CyclicNeighbor W b a ∧ CyclicNeighbor U b c) ∨
        (CyclicNeighbor U b a ∧ CyclicNeighbor W b c) := by
      rcases hb₁ with e₁ | e₁ <;> rcases hb₂ with e₂ | e₂
      · exact ((neighbors_only hcard.1 e₁ e₂ hac _ (rel W Hch.1)).elim hda hdc).elim
      · exact Or.inl ⟨e₁,e₂⟩
      · exact Or.inr ⟨e₁,e₂⟩
      · exact ((neighbors_only hcard.2.2.1 e₁ e₂ hac _ (rel U Hch.2)).elim hda hdc).elim
    obtain ⟨k,hk,hkmax⟩ := (V.erase b).exists_max_image (fun k => projection s (p k))
      (show (V.erase b).Nonempty from ⟨a,Finset.mem_erase.mpr ⟨hba.ne.symm,hba.mem.2⟩⟩)
    let M := projection s (p k)
    have hBM : M < projection s (p b) := hmax _ (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1
    have hmax' : ∀ l ∈ V, l ≠ b → projection s (p l) ≤ M :=
      fun l hl hne => hkmax l (Finset.mem_erase.mpr ⟨hne,hl⟩)
    let e := triangleHomeomorph (p b) (p a) (p c) hd
    let G (x : Coordinates) := (e.symm (p d)).2 * (e.symm x).1 - (e.symm (p d)).1 * (e.symm x).2
    have eB : e.symm (p b) = (0,0) := by
      apply e.injective
      rw [e.apply_symm_apply]
      funext q; simp [e,triangleHomeomorph,triangleMap]
    have eA : e.symm (p a) = (1,0) := by
      apply e.injective
      rw [e.apply_symm_apply]
      funext q; simp [e,triangleHomeomorph,triangleMap]
    have eC : e.symm (p c) = (0,1) := by
      apply e.injective
      rw [e.apply_symm_apply]
      funext q; simp [e,triangleHomeomorph,triangleMap]
    have hGb : G (p b) = 0 := by simp [G,eB]
    have hGd : G (p d) = 0 := by simp [G,mul_comm]
    have hv' : 0 < (e.symm (p d)).2 := hv
    have hu' : 0 < (e.symm (p d)).1 := hu
    have hGa : 0 < G (p a) := by simpa [G,eA] using hv'
    have hGc : G (p c) < 0 := by simpa [G,eC] using hu'
    have hlin (x y : Coordinates) (t : ℝ) :
        G (AffineMap.lineMap x y t) = (1-t)*G x+t*G y := by
      unfold G
      rw [show e.symm (AffineMap.lineMap x y t) = AffineMap.lineMap (e.symm x) (e.symm y) t
        from triangle_coord_lineMap _ _ _ hd x y t]
      simp [AffineMap.lineMap_apply_module,smul_eq_mul]
      ring
    have hzD : ∀ z ∈ segment ℝ (p b) (p d), G z = 0 := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := (segment_eq_image_lineMap ℝ (p b) (p d)) ▸ hz
      simp [hlin,hGb,hGd]
    let T : Set Coordinates := {z | M < projection s z}
    have hop : IsOpen T := isOpen_lt continuous_const (by fun_prop : Continuous (fun z : Coordinates => z 0+s*z 1))
    obtain ⟨x,hx,hxT⟩ := open_segment_near_end (b := p a) hop hBM
    obtain ⟨y,hy,hyT⟩ := open_segment_near_end (b := p c) hop hBM
    have xPos : 0 < G x := by
      obtain ⟨t,ht,rfl⟩ := (openSegment_eq_image_lineMap ℝ (p b) (p a)) ▸ hx
      simpa [hlin,hGb] using mul_pos ht.1 hGa
    have yNeg : G y < 0 := by
      obtain ⟨t,ht,rfl⟩ := (openSegment_eq_image_lineMap ℝ (p b) (p c)) ▸ hy
      simpa [hlin,hGb] using mul_neg_of_pos_of_neg ht.1 hGc
    have seeds (W U : Finset (Fin m)) (R Q : Set Coordinates)
        (hW : W ⊆ V) (hU : U ⊆ V) (hR : PolygonSubdivision p W R) (hQ : PolygonSubdivision p U Q)
        (hWc : 3 ≤ W.card) (hUc : 3 ≤ U.card)
        (h₁ : CyclicNeighbor W b a) (h₂ : CyclicNeighbor U b c)
        (h₃ : CyclicNeighbor W b d) (h₄ : CyclicNeighbor U b d) :
        ((frontier R \ segment ℝ (p b) (p d)) ∩ Qᶜ).Nonempty ∧
        ((frontier Q \ segment ℝ (p b) (p d)) ∩ Rᶜ).Nonempty := by
      have rR := subdivision_regular hp hR
      have rQ := subdivision_regular hp hQ
      have xout : x ∉ Q := by
        intro H
        have H' := cap_in_triangle rQ.1 rQ.2.2.2 (fun l hl => hmax' l (hU hl))
          (neighbors_only hUc h₂ h₄ hdc.symm) H hxT
        exact xPos.not_ge (hull_triangle_side G hlin hGb.le hGc.le hGd.le _ H')
      have yout : y ∉ R := by
        intro H
        have H' := cap_in_triangle rR.1 rR.2.2.2 (fun l hl => hmax' l (hW hl))
          (neighbors_only hWc h₁ h₃ hda.symm) H hyT
        have hlin' (x y : Coordinates) (t : ℝ) :
            -G (AffineMap.lineMap x y t) = (1-t)*(-G x)+t*(-G y) := by rw [hlin]; ring
        exact (neg_pos.mpr yNeg).not_ge (hull_triangle_side (fun x => -G x) hlin'
          (by rw [hGb,neg_zero]) (neg_nonpos.mpr hGa.le) (by rw [hGd,neg_zero]) _ H')
      refine ⟨⟨x,⟨rR.2.2.2.symm ▸ neighbor_segment h₁ (openSegment_subset_segment ℝ (p b) (p a) hx),
        fun h => xPos.ne' (hzD _ h)⟩,xout⟩,⟨y,⟨rQ.2.2.2.symm ▸ neighbor_segment h₂
        (openSegment_subset_segment ℝ (p b) (p c) hy),fun h => yNeg.ne (hzD _ h)⟩,yout⟩⟩
    rcases swapSides with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · obtain ⟨ha,hb⟩ := seeds W U A B hW hU hA hB hcard.1 hcard.2.2.1 h₁ h₂ (rel W Hch.1) (rel U Hch.2)
      exact ⟨_,split_separating_vertices hp hV hi hj hij hn hA hB (by rwa [hseg]) (by rwa [hseg])⟩
    · obtain ⟨hb,ha⟩ := seeds U W B A hU hW hB hA hcard.2.2.1 hcard.1 h₁ h₂ (rel U Hch.2) (rel W Hch.1)
      exact ⟨_,split_separating_vertices hp hV hi hj hij hn hA hB (by rwa [hseg]) (by rwa [hseg])⟩

end Mo100554

/-! ## Uniqueness of the filled polygon -/

namespace Mo100554

private theorem closed_cap_side {K : Set (ℝ × ℝ)} (hK : IsClosed K)
    (hrK : closure (interior K) = K) {u r : ℝ} (hr : 0 < r)
    (hF : ∀ z ∈ Metric.ball (u,(0:ℝ)) r, z ∈ frontier K ↔ z.2 = 0) :
    let B := Metric.ball (u,(0:ℝ)) r
    (∀ z ∈ B, z ∈ K ↔ 0 ≤ z.2) ∨ (∀ z ∈ B, z ∈ K ↔ z.2 ≤ 0) := by
  let B := Metric.ball (u,(0:ℝ)) r
  let U := B ∩ {z : ℝ × ℝ | 0 < z.2}
  let V := B ∩ {z : ℝ × ℝ | z.2 < 0}
  have huv (W : Set (ℝ × ℝ)) (hW : IsPreconnected W) (hWF : ∀ z ∈ W, z ∉ frontier K) :
      W ⊆ interior K ∨ W ⊆ Kᶜ := by
    refine hW.subset_or_subset isOpen_interior hK.isOpen_compl
      (disjoint_left.mpr fun _ h h' => h' (interior_subset h)) ?_
    intro z hz
    by_cases h : z ∈ K
    · left
      by_contra hn
      exact hWF _ hz ⟨subset_closure h,hn⟩
    · exact Or.inr h
  have bu : IsPreconnected U := ((convex_ball _ _).inter
    ((convex_Ioi (𝕜 := ℝ) 0).linear_preimage (LinearMap.snd ℝ ℝ ℝ))).isPreconnected
  have bv : IsPreconnected V := ((convex_ball _ _).inter
    ((convex_Iio (𝕜 := ℝ) 0).linear_preimage (LinearMap.snd ℝ ℝ ℝ))).isPreconnected
  have hz : (u,0) ∈ B := Metric.mem_ball_self hr
  have hfront : (u,0) ∈ frontier K := (hF _ hz).mpr rfl
  have hline (z : ℝ × ℝ) (hz : z ∈ B) (h : z.2 = 0) : z ∈ K :=
    hK.closure_eq ▸ ((hF z hz).mpr h).1
  rcases huv U bu (fun z hz h => hz.2.ne' ((hF _ hz.1).mp h)) with hu | hu <;>
    rcases huv V bv (fun z hz h => hz.2.ne ((hF _ hz.1).mp h)) with hv | hv
  · exfalso
    apply hfront.2
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (Metric.ball_mem_nhds _ hr)
    intro z hz
    rcases lt_trichotomy z.2 0 with h | h | h
    · exact interior_subset (hv ⟨hz,h⟩)
    · exact hline _ hz h
    · exact interior_subset (hu ⟨hz,h⟩)
  · left
    intro z hz
    refine ⟨fun h => le_of_not_gt (fun hn => hv ⟨hz,hn⟩ h), fun h => ?_⟩
    rcases eq_or_lt_of_le h with hz' | hz'
    · exact hline _ hz hz'.symm
    · exact interior_subset (hu ⟨hz,hz'⟩)
  · right
    intro z hz
    refine ⟨fun h => le_of_not_gt (fun hn => hu ⟨hz,hn⟩ h), fun h => ?_⟩
    rcases eq_or_lt_of_le h with hz' | hz'
    · exact hline _ hz hz'
    · exact interior_subset (hv ⟨hz,hz'⟩)
  · exfalso
    have H : (u,0) ∈ closure (interior K) := hrK.symm ▸ hline _ hz rfl
    obtain ⟨z,hz,hzi⟩ := mem_closure_iff_nhds.mp H _ (Metric.ball_mem_nhds _ hr)
    rcases lt_trichotomy z.2 0 with h | h | h
    · exact hv ⟨hz,h⟩ (interior_subset hzi)
    · exact ((hF _ hz).mpr h).2 hzi
    · exact hu ⟨hz,h⟩ (interior_subset hzi)

/-- The compact regular region bounded by a simple polygonal cycle is unique. -/
theorem eq_of_cycle_frontier {m : ℕ} {p : Fin m → Coordinates} {V : Finset (Fin m)}
    (hp : Function.Injective p) (hV : SimpleCycle p V) {K L : Set Coordinates}
    (hK : IsCompact K) (hL : IsCompact L) (hrK : closure (interior K) = K)
    (hrL : closure (interior L) = L) (hfK : frontier K = cycleBoundary p V)
    (hfL : frontier L = cycleBoundary p V) : K = L := by
  classical
  let D := (K \ L) ∪ (L \ K)
  let F := closure D
  have hf : frontier K = frontier L := hfK.trans hfL.symm
  have ho : IsOpen D := by
    have he : D = (interior K ∩ Lᶜ) ∪ (interior L ∩ Kᶜ) := by
      ext x
      constructor
      · rintro (⟨hx,hn⟩ | ⟨hx,hn⟩)
        · left
          exact ⟨by by_contra H; exact hn (hL.isClosed.closure_eq ▸ (hf ▸ show x ∈ frontier K from ⟨subset_closure hx,H⟩).1),hn⟩
        · right
          exact ⟨by by_contra H; exact hn (hK.isClosed.closure_eq ▸ (hf.symm ▸ show x ∈ frontier L from ⟨subset_closure hx,H⟩).1),hn⟩
      · exact fun h => h.imp (fun h => ⟨interior_subset h.1,h.2⟩) (fun h => ⟨interior_subset h.1,h.2⟩)
    rw [he]
    exact (isOpen_interior.inter hL.isClosed.isOpen_compl).union (isOpen_interior.inter hK.isClosed.isOpen_compl)
  have hFc : IsCompact F := (hK.union hL).of_isClosed_subset isClosed_closure
    (closure_minimal (union_subset (sdiff_subset.trans subset_union_left) (sdiff_subset.trans subset_union_right))
      (hK.union hL).isClosed)
  have hFr : closure (interior F) = F := Subset.antisymm (closure_minimal interior_subset hFc.isClosed)
    (closure_mono (interior_maximal subset_closure ho))
  have Fgone {x : Coordinates} {O : Set Coordinates} (ho' : IsOpen O) (hx : x ∈ O) (hO : Disjoint O D) :
      x ∉ frontier F := by
    intro H
    obtain ⟨y,hy,hD⟩ := mem_closure_iff_nhds.mp (hFc.isClosed.closure_eq ▸ H.1) O (ho'.mem_nhds hx)
    exact disjoint_left.mp hO hy hD
  have Finside {x : Coordinates} {O : Set Coordinates} (ho' : IsOpen O) (hx : x ∈ O) (hO : O ⊆ F) :
      x ∉ frontier F := fun H => H.2 (interior_maximal hO ho' hx)
  have hfinite : frontier F ⊆ (∅ : Set Coordinates) ∪ (V.image p : Set Coordinates) := by
    intro x hx
    right
    by_contra hxv
    by_cases hxK : x ∈ frontier K
    · obtain ⟨i,j,hij,hxs⟩ := mem_cycleBoundary.mp (hfK ▸ hxK)
      have hn (k : Fin m) (hk : k ∈ V) : x ≠ p k :=
        fun he => hxv (he.symm ▸ Finset.mem_image_of_mem p hk)
      have hN : x ∈ openSegment ℝ (p i) (p j) := by
        rw [← insert_endpoints_openSegment] at hxs
        exact hxs.resolve_left (hn i hij.1) |>.resolve_left (hn j hij.2.1)
      obtain ⟨t,ht,htx⟩ := (openSegment_eq_image_lineMap ℝ (p i) (p j)) ▸ hN
      let a := p i
      let b := p j
      let c : Coordinates := ![a 0 - (b 1 - a 1), a 1 + (b 0 - a 0)]
      have hd : doubledSignedArea a b c ≠ 0 := by
        have hab : a ≠ b := fun he => hij.2.2.1.ne (hp he)
        have hne : b 0 ≠ a 0 ∨ b 1 ≠ a 1 := by
          by_contra! h
          exact hab (by funext k; fin_cases k; exact h.1.symm; exact h.2.symm)
        change (b 0-a 0)*(a 1+(b 0-a 0)-a 1)-(b 1-a 1)*(a 0-(b 1-a 1)-a 0) ≠ 0
        rcases hne with hh | hh <;> nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hh),
          sq_nonneg (b 0-a 0), sq_nonneg (b 1-a 1)]
      let e := triangleHomeomorph a b c hd
      have he0 : e (t,0) = x := (triangleMap_on_edge a b c t).trans htx
      let C := ⋃ k, ⋃ l, ⋃ (_ : CyclicEdge V k l ∧ (k ≠ i ∨ l ≠ j)), segment ℝ (p k) (p l)
      have hC : IsClosed C := isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun l =>
        isClosed_iUnion_of_finite fun _ => by rw [← faceHull_pair]; exact isClosed_faceHull p _
      have hCx : x ∉ C := by
        intro H
        simp only [C,mem_iUnion,exists_prop] at H
        obtain ⟨k,l,⟨he,hne⟩,hmem⟩ := H
        obtain ⟨v,hv,hev⟩ := hV.at_edge he hij hne ⟨hmem,hxs⟩
        rcases hv.1 with h | h
        · exact hn k he.1 (h ▸ hev.symm)
        · exact hn l he.2.1 (h ▸ hev.symm)
      have hCeq (z : Coordinates) (hz : z ∉ C) : z ∈ frontier K ↔ z ∈ segment ℝ a b := by
        rw [hfK,mem_cycleBoundary]
        refine ⟨?_,fun h => ⟨i,j,hij,h⟩⟩
        rintro ⟨k,l,he,hm⟩
        by_cases H : k = i ∧ l = j
        · obtain ⟨rfl,rfl⟩ := H; exact hm
        · exact (hz (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨⟨he,not_and_or.mp H⟩,hm⟩⟩⟩)).elim
      let W := (e ⁻¹' Cᶜ) ∩ (Prod.fst ⁻¹' Ioo (0:ℝ) 1)
      have hW : IsOpen W := (hC.isOpen_compl.preimage e.continuous).inter (isOpen_Ioo.preimage continuous_fst)
      have htW : (t,0) ∈ W := ⟨by change e (t,0) ∉ C; rwa [he0],ht⟩
      obtain ⟨r,hr,hbr⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds htW)
      let B := Metric.ball (t,(0:ℝ)) r
      have flat (z : ℝ × ℝ) (hz : z ∈ B) : e z ∈ frontier K ↔ z.2 = 0 := by
        have hw := hbr hz
        rw [hCeq _ hw.1,segment_eq_image_lineMap]
        constructor
        · rintro ⟨u,hu,hu'⟩
          have h : e (u,0) = e z := (triangleMap_on_edge a b c u).trans hu'
          exact (congrArg Prod.snd (e.injective h)).symm
        · intro h
          refine ⟨z.1,⟨hw.2.1.le,hw.2.2.le⟩,?_⟩
          exact (triangleMap_on_edge a b c z.1).symm.trans (congrArg e (Prod.ext rfl h.symm))
      have hside (R : Set Coordinates) (hR : IsClosed R) (hrR : closure (interior R) = R)
          (hfR : frontier R = frontier K) :
          (∀ z ∈ B, e z ∈ R ↔ 0 ≤ z.2) ∨ (∀ z ∈ B, e z ∈ R ↔ z.2 ≤ 0) := by
        have hpre : closure (interior (e ⁻¹' R)) = e ⁻¹' R := by
          rw [← e.preimage_interior,← e.preimage_closure,hrR]
        apply closed_cap_side (hR.preimage e.continuous) hpre hr
        intro z hz
        rw [← e.preimage_frontier,hfR]
        exact flat z hz
      let O := e '' B
      have hOp : IsOpen O := e.isOpenMap _ Metric.isOpen_ball
      have hxO : x ∈ O := ⟨(t,0),Metric.mem_ball_self hr,he0⟩
      have flip (H : ∀ z ∈ B, z.2 ≠ 0 → e z ∈ D) : O ⊆ F := by
        rintro _ ⟨z,hz,rfl⟩
        have hdense : Dense {z : ℝ × ℝ | z.2 ≠ 0} := by
          apply interior_eq_empty_iff_dense_compl.mp
          change interior (Prod.snd ⁻¹' ({0} : Set ℝ)) = ∅
          rw [← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd,interior_singleton,preimage_empty]
        have hdB : z ∈ closure (B ∩ {z : ℝ × ℝ | z.2 ≠ 0}) := by
          apply mem_closure_iff_nhds.mpr
          intro U hU
          obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp (hdense z) (U ∩ B)
            (Filter.inter_mem hU (Metric.isOpen_ball.mem_nhds hz))
          exact ⟨y,hy.1,hy.2,hy'⟩
        exact closure_mono (by rintro _ ⟨w,⟨hw,hw'⟩,rfl⟩; exact H w hw hw')
          (image_closure_subset_closure_image e.continuous ⟨z,hdB,rfl⟩)
      rcases hside K hK.isClosed hrK rfl with h₁ | h₁ <;>
        rcases hside L hL.isClosed hrL hf.symm with h₂ | h₂
      · exact Fgone hOp hxO (disjoint_left.mpr (by rintro _ ⟨z,hz,rfl⟩ h; simp only [D,mem_union,mem_sdiff,h₁ z hz,h₂ z hz] at h; tauto)) hx
      · exact Finside hOp hxO (flip (by intro z hz h; rcases lt_or_gt_of_ne h with h | h <;>
          simp [D,h₁ z hz,h₂ z hz,h.le,h.not_ge])) hx
      · exact Finside hOp hxO (flip (by intro z hz h; rcases lt_or_gt_of_ne h with h | h <;>
          simp [D,h₁ z hz,h₂ z hz,h.le,h.not_ge])) hx
      · exact Fgone hOp hxO (disjoint_left.mpr (by rintro _ ⟨z,hz,rfl⟩ h; simp only [D,mem_union,mem_sdiff,h₁ z hz,h₂ z hz] at h; tauto)) hx
    · have hnotL : x ∉ frontier L := hf ▸ hxK
      have hdec (A : Set Coordinates) (hc : IsClosed A) (hn : x ∉ frontier A) :
          x ∈ interior A ∨ x ∈ Aᶜ := by
        by_cases h : x ∈ A
        · exact Or.inl (by by_contra H; exact hn ⟨subset_closure h,H⟩)
        · exact Or.inr h
      rcases hdec K hK.isClosed hxK with h₁ | h₁ <;>
        rcases hdec L hL.isClosed hnotL with h₂ | h₂
      · exact Fgone (isOpen_interior.inter isOpen_interior) ⟨h₁,h₂⟩ (disjoint_left.mpr
          (fun _ hz h => h.elim (fun h => h.2 (interior_subset hz.2)) (fun h => h.2 (interior_subset hz.1)))) hx
      · exact Finside (isOpen_interior.inter hL.isClosed.isOpen_compl) ⟨h₁,h₂⟩
          (fun _ h => subset_closure (Or.inl ⟨interior_subset h.1,h.2⟩)) hx
      · exact Finside (hK.isClosed.isOpen_compl.inter isOpen_interior) ⟨h₁,h₂⟩
          (fun _ h => subset_closure (Or.inr ⟨interior_subset h.2,h.1⟩)) hx
      · exact Fgone (hK.isClosed.isOpen_compl.inter hL.isClosed.isOpen_compl) ⟨h₁,h₂⟩
          (disjoint_left.mpr (fun _ hz h => h.elim (fun h => hz.1 h.1) (fun h => hz.2 h.1))) hx
  have hfr : frontier F ⊆ ∅ := frontier_subset_closed_of_off_finite hFc.isClosed hFr isClosed_empty _ hfinite
  have hfo : IsClopen F := isClopen_iff_frontier_eq_empty.mpr (Subset.antisymm hfr (empty_subset _))
  have hfe : F = ∅ := (isClopen_iff.mp hfo).resolve_right hFc.ne_univ
  have hde : D ⊆ ∅ := hfe ▸ subset_closure
  apply Subset.antisymm
  · intro x hx
    by_contra hn
    exact hde (Or.inl ⟨hx,hn⟩)
  · intro x hx
    by_contra hn
    exact hde (Or.inr ⟨hx,hn⟩)

end Mo100554

open Set OMA.S_mo_100554
open Mo100554

/-- The simple polygon and its ordered convex reference have the same triangle mesh. -/
private theorem polygon_triangulation (P : Set Plane) (hP : IsPolygon P) :
    ∃ (mesh : Mesh) (p : Fin mesh.vertexCount → Coordinates),
      IsReferenceTriangulation mesh ∧ MeshEmbedding mesh p ∧
        P = planeCoordinates ⁻¹' MeshRegion mesh p := by
  obtain ⟨m,p,hp,hcycle,hfront⟩ := polygon_boundary_cycle hP
  obtain ⟨R,hR⟩ := exists_subdivision_of_simpleCycle hp _ hcycle
  have h := subdivision_regular hp hR
  have he : planeCoordinates '' P = R := eq_of_cycle_frontier hp hcycle
    (hP.1.image planeCoordinates.continuous) h.1
    (by rw [← planeCoordinates.image_interior,← planeCoordinates.image_closure,hP.2.2.1])
    h.2.2.1 hfront h.2.2.2
  obtain ⟨f,hmesh,href,hregion,hrefregion,_⟩ := subdivision_mesh hp hR
  refine ⟨smallMesh m f,p,⟨by simpa using hcycle.card_ge,href,hrefregion⟩,hmesh,?_⟩
  rw [hregion,← he,Set.preimage_image_eq _ planeCoordinates.injective]

theorem OMA.solution : type_of% @OMA.S_mo_100554.main :=
  Mo100554.equivalence_of_polygon_triangulation polygon_triangulation
