import OMAStatements.S_mo_425944
import Mathlib

-- Reduction mo-425944.R1 of the Steiner ellipse tiling problem
-- Credit: @Oceanswave

open Set Metric
open OMA.S_mo_425944
namespace OMA.R_mo_425944_R1

private abbrev e₁ : Plane := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
private lemma two_norm (x y : ℝ) : ‖WithLp.toLp 2 (![x,y] : Fin 2 → ℝ)‖ ^ 2 = x^2+y^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl
private lemma verts : referenceVertices ⊆ sphere 0 1 := by
  rintro x (rfl|rfl|hx)
  all_goals try rcases hx with rfl
  all_goals rw [mem_sphere_zero_iff_norm]
  all_goals apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  all_goals rw [two_norm]
  all_goals nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
private lemma finite_boundary (A : Placement) : (region A ∩ outer A).Finite := by
  refine (show (A '' referenceVertices).Finite from (by simp [referenceVertices] : referenceVertices.Finite).image A).subset ?_
  rintro x ⟨⟨u, hu,rfl⟩,⟨w,hw,he⟩⟩
  have uw := A.injective he
  subst w
  have contained : convexHull ℝ referenceVertices ⊆ closedBall 0 1 :=
    convexHull_min (verts.trans sphere_subset_closedBall) (convex_closedBall _ _)
  have ex := StrictConvexSpace.sphere_subset_extremePoints_closedBall (0:Plane) (by norm_num : (1:ℝ)≠0) hw
  exact ⟨u,extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset contained ⟨hu,ex⟩),rfl⟩
private lemma sphere_infinite : (sphere (0:Plane) 1).Infinite := by
  by_contra! hf
  apply (Icc_infinite (by norm_num : (0:ℝ)<1)).not_finite
  refine (hf.image (fun x : Plane => x 0)).subset ?_
  intro t ht
  let v : Plane := WithLp.toLp 2 (![t,Real.sqrt (1-t^2)] : Fin 2 → ℝ)
  refine ⟨v,?_,rfl⟩
  rw [mem_sphere_zero_iff_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  change ‖WithLp.toLp 2 (![t,Real.sqrt (1-t^2)] : Fin 2 → ℝ)‖ ^ 2 = 1^2
  rw [two_norm,Real.sq_sqrt (by nlinarith [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)] : 0 ≤ 1-t^2)]
  ring
private lemma move (A : Placement) (x : Plane) (hx : x ∈ outer A) :
    ∃ T ∈ PrescribedTriangles (outer A) (inner A), x ∈ T := by
  obtain ⟨z,hz,rfl⟩ := hx
  have he : e₁ ∈ referenceVertices := by exact Or.inl rfl
  have hn : ‖e₁‖=‖z‖ := (mem_sphere_zero_iff_norm.mp (verts he)).trans (mem_sphere_zero_iff_norm.mp hz).symm
  let L := Submodule.reflection (ℝ ∙ (e₁-z))ᗮ
  have hl : L e₁=z := Submodule.reflection_sub hn
  let B := L.toLinearEquiv.toAffineEquiv.trans A
  have fix (r : ℝ) : B '' sphere 0 r = A '' sphere 0 r := by
    change (A ∘ L) '' sphere 0 r = _
    calc
      _ = A '' (L '' sphere 0 r) := (image_image (g:=A) (f:=L) (s:=sphere 0 r)).symm
      _ = _ := by simp
  refine ⟨region B, ⟨B,rfl,fix 1,fix (1/2)⟩,e₁,subset_convexHull ℝ _ he,?_⟩
  exact congrArg A hl
private lemma infinitely_many (A : Placement) :
    (PrescribedTriangles (outer A) (inner A)).Infinite := by
  intro finite
  have circle : (outer A).Infinite := sphere_infinite.image A.injective.injOn
  apply circle.not_finite
  let P := PrescribedTriangles (outer A) (inner A)
  have h (T) (hT : T ∈ P) : (T ∩ outer A).Finite := by
    obtain ⟨B,rfl,h₁,h₂⟩ := hT
    simpa only [← h₁] using finite_boundary B
  refine (finite.biUnion h).subset ?_
  intro x hx
  obtain ⟨T, ht, hxT⟩ := move A x hx
  exact mem_iUnion₂.mpr ⟨T,ht,hxT,hx⟩
private lemma half_image (A : Placement) :
    (fun x : Plane => A 0 + (1/2 : ℝ) • (x-A 0)) '' outer A = inner A := by
  have linear (x : Plane) : A x = A.linear x + A 0 := by
    simpa only [vadd_eq_add,add_zero] using A.map_vadd (0:Plane) x
  have move' (x : Plane) : A 0 + (1/2 : ℝ) • (A x-A 0)=A ((1/2 : ℝ) • x) := by
    rw [linear x,add_sub_cancel_right,linear ((1/2 : ℝ) • x),map_smul,add_comm]
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨(1/2:ℝ) • x, by simpa [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp hx], (move' x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    have cancel : (1/2:ℝ) • ((2:ℝ) • x) = x := by rw [smul_smul]; norm_num
    refine ⟨A ((2:ℝ) • x),⟨_,?_,rfl⟩,by dsimp only; rw [move',cancel]⟩
    rw [mem_sphere_zero_iff_norm,norm_smul,mem_sphere_zero_iff_norm.mp hx]; norm_num
private theorem fixed_ellipses (C E : Region) :
    ((PrescribedTriangles C E).Nonempty ↔ ConcentricHalf C E) ∧
    ((PrescribedTriangles C E).Infinite ↔ ConcentricHalf C E) := by
  have necessary : (PrescribedTriangles C E).Nonempty → ConcentricHalf C E := by
    rintro ⟨_,A,rfl,rfl,rfl⟩
    exact ⟨A,rfl,half_image A⟩
  have sufficient : ConcentricHalf C E → (PrescribedTriangles C E).Infinite := by
    rintro ⟨A,rfl,rfl⟩
    rw [half_image];exact infinitely_many A
  exact ⟨⟨necessary,fun h => (sufficient h).nonempty⟩,⟨fun h => necessary h.nonempty,sufficient⟩⟩


open Set Metric OMA.S_mo_425944
-- Halving about a center identifies the outer ellipse with the inner ellipse.
-- Conjugating any isometry by two such dilations preserves distances.
private def zoom (c : Plane) (k : ℝ) (x : Plane) := c+k • (x-c)
private lemma undo (c x : Plane) (k l : ℝ) (h : k*l=1) :
    zoom c k (zoom c l x)=x := by
  simp only [zoom,add_sub_cancel_left,smul_smul,h,one_smul]
  abel
private lemma zoom_dist (c x y : Plane) (k : ℝ) :
    dist (zoom c k x) (zoom c k y)=‖k‖*dist x y := by
  simp [zoom,dist_smul₀,dist_add_left]
private lemma zoom_congr {A B : Placement} (h : Congruent (inner A) (inner B)) :
    Congruent (outer A) (outer B) := by
  obtain ⟨f,hf⟩ := h
  have small (c x : Plane) : zoom c (1/2) (zoom c 2 x)=x := undo _ _ _ _ (by norm_num)
  have big (c x : Plane) : zoom c 2 (zoom c (1/2) x)=x := undo _ _ _ _ (by norm_num)
  let e : Plane ≃ Plane :=
    { toFun := fun x => zoom (B 0) 2 (f (zoom (A 0) (1/2) x))
      invFun := fun x => zoom (A 0) 2 (f.symm (zoom (B 0) (1/2) x))
      left_inv := fun x => by simp only [small,big,IsometryEquiv.symm_apply_apply,IsometryEquiv.apply_symm_apply]
      right_inv := fun x => by simp only [small,big,IsometryEquiv.symm_apply_apply,IsometryEquiv.apply_symm_apply] }
  let F : Plane ≃ᵢ Plane :=
    { e with isometry_toFun := Isometry.of_dist_eq (by
        intro x y
        change dist (zoom _ 2 _) (zoom _ 2 _) = _
        rw [zoom_dist,f.dist_eq,zoom_dist]
        norm_num [Real.norm_eq_abs] <;> ring) }
  have fact (P : Placement) : zoom (P 0) (1/2) '' outer P = inner P := half_image P
  have out : zoom (B 0) 2 '' inner B = outer B := by
    rw [← fact,Set.image_image]
    simp only [big]; exact Set.image_id _
  refine ⟨F, ?_⟩
  change (fun x => zoom (B 0) 2 (f (zoom (A 0) (1/2) x))) '' outer A = _
  calc
    _ = zoom (B 0) 2 '' (f '' (zoom (A 0) (1/2) '' outer A)) := by simp [Set.image_image]
    _ = _ := by rw [fact,hf,out]
private lemma inner_to_outer {E : Region} {tiles : Set Region} (cover : Tiling tiles)
    (compatible : CompatibleTiles inner E tiles) : ∃ C, CompatibleTiles outer C tiles := by
  obtain ⟨T,hT,_⟩ := cover.1 0
  obtain ⟨B,_,g,hg⟩ := compatible T hT
  refine ⟨outer B,?_⟩
  intro T hT
  obtain ⟨A,hA,f,hf⟩ := compatible T hT
  refine ⟨A,hA,zoom_congr ⟨f.trans g.symm,?_⟩⟩
  calc
    _ = g.symm '' (f '' inner A) := (Set.image_image ..).symm
    _ = _ := by rw [hf,←hg]; exact g.toEquiv.symm_image_image _

-- Local rigidity: a single common side length determines the triangle up to
-- congruence within a family having congruent Steiner circumellipses.
def H1 : Prop := ∀ A B : Placement, Congruent (outer A) (outer B) →
    (∃ x ∈ referenceVertices, ∃ y ∈ referenceVertices, x ≠ y ∧
       ∃ u ∈ referenceVertices, ∃ v ∈ referenceVertices, u ≠ v ∧
         dist (A x) (A y) = dist (B u) (B v)) → Congruent (region A) (region B)

-- Global repetition: a plane tiling from one circumellipse family contains a
-- repeated side length on distinct tiles. The matching sides can be disjoint.
def H2 : Prop := ∀ (E : Region) (tiles : Set Region), Tiling tiles →
    CompatibleTiles outer E tiles →
    ∃ A B : Placement, region A ∈ tiles ∧ region B ∈ tiles ∧ region A ≠ region B ∧
      Congruent (outer A) E ∧ Congruent (outer B) E ∧
      (∃ x ∈ referenceVertices, ∃ y ∈ referenceVertices, x ≠ y ∧
       ∃ u ∈ referenceVertices, ∃ v ∈ referenceVertices, u ≠ v ∧
         dist (A x) (A y) = dist (B u) (B v))

theorem main : H1 → H2 → type_of% @OMA.S_mo_425944.main := by
  intro localRigidity repeated
  have noOuter (E : Region) : ¬ ∃ tiles : Set Region,
      Tiling tiles ∧ PairwiseIncongruent tiles ∧ CompatibleTiles outer E tiles := by
    rintro ⟨tiles,cover,distinct,hE⟩
    obtain ⟨A,B,hA,hB,hab,⟨f,hf⟩,⟨g,hg⟩,hside⟩ := repeated E tiles cover hE
    apply distinct _ hA _ hB hab
    apply localRigidity A B _ hside
    refine ⟨f.trans g.symm,?_⟩
    calc
      _ = g.symm '' (f '' outer A) := (Set.image_image ..).symm
      _ = _ := by rw [hf,←hg];exact g.toEquiv.symm_image_image _
  refine ⟨noOuter,?_,fixed_ellipses⟩
  rintro E ⟨tiles,cover,distinct,hE⟩
  obtain ⟨C,hC⟩ := inner_to_outer cover hE
  exact noOuter C ⟨tiles,cover,distinct,hC⟩

end OMA.R_mo_425944_R1
