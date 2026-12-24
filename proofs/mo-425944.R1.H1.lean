import OMAReductions.R_mo_425944_R1

open Set Metric Submodule
open scoped RealInnerProductSpace
open OMA.S_mo_425944

namespace OMA.SteinerSide

private lemma affine_apply (A : Placement) (x : Plane) : A x = A.linear x + A 0 := by
  simpa only [vadd_eq_add, add_zero] using A.map_vadd (0 : Plane) x

-- The center of a sphere is fixed by every affine permutation of the sphere.
private lemma sphere_linear (C : Placement) (h : C '' sphere (0 : Plane) 1 = sphere 0 1) :
    (∀ x, C x = C.linear x) ∧ ∀ x, ‖C.linear x‖ = ‖x‖ := by
  have preserves (x : Plane) (hx : ‖x‖ = 1) : ‖C x‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (h ▸ mem_image_of_mem C (mem_sphere_zero_iff_norm.mpr hx))
  have antipode (x : Plane) (hx : ‖x‖ = 1) : ‖(2 : ℝ) • C 0 - x‖ = 1 := by
    have hx' : x ∈ C '' sphere (0 : Plane) 1 := h.symm ▸ mem_sphere_zero_iff_norm.mpr hx
    obtain ⟨y, hy, rfl⟩ := hx'
    have he : (2 : ℝ) • C 0 - C y = C (-y) := by
      rw [affine_apply C y, affine_apply C (-y), map_neg, two_smul]
      abel
    rw [he]
    exact preserves _ (by simpa using mem_sphere_zero_iff_norm.mp hy)
  have hzero : C 0 = 0 := by
    by_contra hn
    have hp : 0 < ‖C 0‖ := norm_pos_iff.mpr hn
    have hu : ‖(-‖C 0‖⁻¹ : ℝ) • C 0‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']
    have ha := antipode _ hu
    rw [← sub_smul, sub_neg_eq_add, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), add_mul, inv_mul_cancel₀ hp.ne'] at ha
    linarith
  have hlin (x : Plane) : C x = C.linear x := by rw [affine_apply, hzero, add_zero]
  refine ⟨hlin, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  have hu : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  have hcx := preserves _ hu
  rw [hlin, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)] at hcx
  calc
    ‖C.linear x‖ = ‖x‖ * (‖x‖⁻¹ * ‖C.linear x‖) := by rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    _ = ‖x‖ := by rw [hcx, mul_one]

private noncomputable def vertex (i : Fin 3) : Plane :=
  ![WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ),
    WithLp.toLp 2 (![-(1/2), Real.sqrt 3 / 2] : Fin 2 → ℝ),
    WithLp.toLp 2 (![-(1/2), -(Real.sqrt 3 / 2)] : Fin 2 → ℝ)] i

private lemma reference_eq_range : referenceVertices = range vertex := by
  ext x
  simp [referenceVertices, vertex, Set.mem_range, Fin.exists_fin_succ]
  grind

private lemma vertex_norm (i : Fin 3) : ‖vertex i‖ = 1 := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  fin_cases i <;> simp [vertex, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] <;> nlinarith

private lemma edge_data {x y : Plane} (hx : x ∈ referenceVertices) (hy : y ∈ referenceVertices)
    (hxy : x ≠ y) :
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖x+y‖ = 1 ∧ ‖x-y‖ ^ 2 = 3 ∧
      referenceVertices = {x, y, -(x+y)} := by
  rw [reference_eq_range] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hij : i ≠ j := fun h => hxy (congrArg vertex h)
  have hr : referenceVertices = {vertex 0, vertex 1, vertex 2} := rfl
  have hsum : vertex 0 + vertex 1 + vertex 2 = 0 := by
    ext k
    fin_cases k
    · change (1 : ℝ) + -(1/2) + -(1/2) = 0
      norm_num
    · change (0 : ℝ) + Real.sqrt 3 / 2 + -(Real.sqrt 3 / 2) = 0
      ring
  have h₀ : -(vertex 1 + vertex 2) = vertex 0 :=
    (eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hsum)).symm
  have h₁ : -(vertex 0 + vertex 2) = vertex 1 :=
    (eq_neg_of_add_eq_zero_left (by simpa only [add_left_comm, add_assoc] using hsum)).symm
  have h₂ : -(vertex 0 + vertex 1) = vertex 2 := (eq_neg_of_add_eq_zero_right hsum).symm
  have third : ∃ k : Fin 3, -(vertex i + vertex j) = vertex k ∧
      referenceVertices = {vertex i, vertex j, vertex k} := by
    rw [hr]
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · exact ⟨2, h₂, rfl⟩
    · exact ⟨1, h₁, by ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto⟩
    · refine ⟨2, (congrArg Neg.neg (add_comm _ _)).trans h₂, ?_⟩
      ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    · exact ⟨0, h₀, by ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto⟩
    · refine ⟨1, (congrArg Neg.neg (add_comm _ _)).trans h₁, ?_⟩
      ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    · refine ⟨0, (congrArg Neg.neg (add_comm _ _)).trans h₀, ?_⟩
      ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  obtain ⟨k, hk, hs⟩ := third
  have hn : ‖vertex i + vertex j‖ = 1 := by
    rw [← norm_neg (vertex i + vertex j), hk, vertex_norm]
  refine ⟨vertex_norm i, vertex_norm j, hn, ?_, ?_⟩
  · have h := parallelogram_law_with_norm ℝ (vertex i) (vertex j)
    rw [hn, vertex_norm, vertex_norm] at h
    linarith
  · rwa [hk]

private instance : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp⟩

-- Reflections in the perpendicular bisectors of equal-length vectors intertwine
-- with L when the image vectors have equal length too.
private lemma align (L : Plane ≃ₗ[ℝ] Plane) {v w : Plane}
    (h : ‖v‖ = ‖w‖) (hL : ‖L v‖ = ‖L w‖) :
    ∃ T U : Plane ≃ₗᵢ[ℝ] Plane, T v = w ∧ ∀ x, U (L x) = L (T x) := by
  by_cases hvw : v = w
  · exact ⟨LinearIsometryEquiv.refl ℝ Plane, LinearIsometryEquiv.refl ℝ Plane, hvw, fun _ => rfl⟩
  by_cases hneg : v = -w
  · exact ⟨LinearIsometryEquiv.neg ℝ, LinearIsometryEquiv.neg ℝ,
      by simp [hneg], fun x => (L.map_neg x).symm⟩
  let d := v-w
  let e := v+w
  have hd : d ≠ 0 := sub_ne_zero.mpr hvw
  have he : e ≠ 0 := fun hzero => hneg (eq_neg_of_add_eq_zero_left hzero)
  let T := (ℝ ∙ d)ᗮ.reflection
  let U := (ℝ ∙ L d)ᗮ.reflection
  have orth : ⟪d,e⟫ = 0 := by
    change ⟪v-w,v+w⟫ = 0
    rw [real_inner_comm]
    exact (real_inner_add_sub_eq_zero_iff _ _).mpr h
  have orthL : ⟪L d,L e⟫ = 0 := by
    change ⟪L (v-w),L (v+w)⟫ = 0
    rw [map_sub, map_add, real_inner_comm]
    exact (real_inner_add_sub_eq_zero_iff _ _).mpr hL
  have td : T d = -d := reflection_orthogonalComplement_singleton_eq_neg d
  have ud : U (L d) = -L d := reflection_orthogonalComplement_singleton_eq_neg (L d)
  have te : T e = e := reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_right.mpr orth)
  have ue : U (L e) = L e := reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_right.mpr orthL)
  refine ⟨T, U, reflection_sub h, fun x => ?_⟩
  let p := (ℝ ∙ d).starProjection x
  have hp := starProjection_apply_mem (ℝ ∙ d) x
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hp
  have hor : x - p ∈ (ℝ ∙ d)ᗮ := sub_starProjection_mem_orthogonal x
  have hr : x - p ∈ ℝ ∙ e := mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hd he
    (mem_orthogonal_singleton_iff_inner_right.mp hor) orth
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hr
  have hx : x = a • d + b • e := by
    change a • d = p at ha
    rw [ha, hb]
    abel
  rw [hx]
  simp only [map_add, map_smul, ud, ue, td, te, map_neg]

private lemma parallel_unit {d e f : Plane} (hd : d ≠ 0) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (he' : ⟪d,e⟫ = 0) (hf' : ⟪d,f⟫ = 0) : e = f ∨ e = -f := by
  have hn : f ≠ 0 := by intro hf0; simp [hf0] at hf
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hd hn he' hf')
  have habs : |r| = 1 := by
    have h := congrArg (fun z : Plane => ‖z‖) hr
    simpa [norm_smul, Real.norm_eq_abs, he, hf] using h
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs with h | h
  · left
    simpa [h] using hr.symm
  · right
    simpa [h] using hr.symm

private lemma triangle_vertices {a b u v : Plane} (hs : a+b = u+v)
    (hd : a-b = u-v ∨ a-b = -(u-v)) :
    ({a,b,-(a+b)} : Set Plane) = {u,v,-(u+v)} := by
  have h (x y : Plane) : (1/2 : ℝ) • ((x+y)+(x-y)) = x := by module
  have h' (x y : Plane) : (1/2 : ℝ) • ((x+y)-(x-y)) = y := by module
  rcases hd with hd | hd
  · have ha : a = u := by rw [← h a b, hs, hd, h]
    have hb : b = v := by rw [← h' a b, hs, hd, h']
    rw [ha, hb]
  · have hd' : a-b = v-u := by rw [hd]; abel
    rw [add_comm u v] at hs
    have ha : a = v := by rw [← h a b, hs, hd', h]
    have hb : b = u := by rw [← h' a b, hs, hd', h']
    rw [ha, hb, add_comm v u]
    ext z
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto

private lemma affine_dist (A : Placement) (x y : Plane) : dist (A x) (A y) = ‖A.linear (x-y)‖ := by
  rw [dist_eq_norm, affine_apply A x, affine_apply A y, map_sub]
  congr 1
  abel

private theorem side_rigidity (A B : Placement) (h : Congruent (outer A) (outer B))
    {x y u v : Plane} (hx : x ∈ referenceVertices) (hy : y ∈ referenceVertices) (hxy : x ≠ y)
    (hu : u ∈ referenceVertices) (hv : v ∈ referenceVertices) (huv : u ≠ v)
    (hside : dist (A x) (A y) = dist (B u) (B v)) : Congruent (region A) (region B) := by
  obtain ⟨f, hf⟩ := h
  let F : Placement := f.symm.toRealAffineIsometryEquiv.toAffineEquiv
  let C := (B.trans F).trans A.symm
  have hc (z : Plane) : A (C z) = f.symm (B z) := by simp [C, F]
  have hC : C '' sphere (0 : Plane) 1 = sphere 0 1 := by
    apply Set.image_injective.mpr A.injective
    calc
      A '' (C '' sphere (0 : Plane) 1) = f.symm '' outer B := by
        simp only [outer, image_image, hc]
      _ = outer A := by rw [← hf]; exact f.toEquiv.symm_image_image _
  obtain ⟨hc₁,hc₂⟩ := sphere_linear C hC
  let Q : Plane ≃ₗᵢ[ℝ] Plane := { C.linear with norm_map' := hc₂ }
  have hQ (z : Plane) : A (Q z) = f.symm (B z) := by
    change A (C.linear z) = _
    rw [← hc₁]
    exact hc z
  obtain ⟨nx,ny,nxy,dxy,exy⟩ := edge_data hx hy hxy
  obtain ⟨nu,nv,nuv,duv,euv⟩ := edge_data hu hv huv
  have hdirNorm : ‖x-y‖ = ‖Q (u-v)‖ := by
    rw [Q.norm_map]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (dxy.trans duv.symm)
  have hdirImage : ‖A.linear (x-y)‖ = ‖A.linear (Q (u-v))‖ := by
    rw [← affine_dist, map_sub Q, ← affine_dist, hQ, hQ, f.symm.dist_eq, hside]
  obtain ⟨T,U,hdir,hcomp⟩ := align A.linear hdirNorm hdirImage
  have normal {a b : Plane} (h : ‖a‖ = ‖b‖) : ⟪a-b,a+b⟫ = 0 := by
    rw [real_inner_comm]
    exact (real_inner_add_sub_eq_zero_iff _ _).mpr h
  have hT : ⟪Q (u-v), T (x+y)⟫ = 0 := by
    rw [← hdir, T.inner_map_map]
    exact normal (nx.trans ny.symm)
  have hQ' : ⟪Q (u-v), Q (u+v)⟫ = 0 := by
    rw [Q.inner_map_map]
    exact normal (nu.trans nv.symm)
  have wne : Q (u-v) ≠ 0 := fun hz => (sub_ne_zero.mpr huv) (Q.injective (hz.trans (Q.map_zero).symm))
  have hcenter := parallel_unit wne (by rwa [T.norm_map]) (by rwa [Q.norm_map]) hT hQ'
  have finish (T U : Plane ≃ₗᵢ[ℝ] Plane) (hcomp : ∀ z, U (A.linear z) = A.linear (T z))
      (hdir : T (x-y) = Q (u-v) ∨ T (x-y) = -Q (u-v))
      (hs : T (x+y) = Q (u+v)) : Congruent (region A) (region B) := by
    have hvertices : T '' referenceVertices = Q '' referenceVertices := by
      conv_lhs => rw [exy]
      conv_rhs => rw [euv]
      simp only [image_insert_eq, image_singleton, map_neg, map_add]
      apply triangle_vertices
      · simpa only [map_add] using hs
      · simpa only [map_sub] using hdir
    let trans := AffineIsometryEquiv.vaddConst ℝ (A 0)
    let G := trans.symm.trans (U.toAffineIsometryEquiv.trans trans)
    have hG (z : Plane) : G (A z) = A (T z) := by
      change U (A z - A 0) + A 0 = A (T z)
      rw [affine_apply A z, add_sub_cancel_right, hcomp, ← affine_apply]
    refine ⟨G.toIsometryEquiv.trans f, ?_⟩
    change (f ∘ G) '' region A = region B
    rw [region, region, Set.image_image]
    calc
      (fun z => f (G (A z))) '' convexHull ℝ referenceVertices =
          (f ∘ A) '' (T '' convexHull ℝ referenceVertices) := by
        rw [Set.image_image]
        exact congrArg (fun g : Plane → Plane => g '' convexHull ℝ referenceVertices)
          (funext fun z => congrArg f (hG z))
      _ = (f ∘ A) '' (Q '' convexHull ℝ referenceVertices) := by
        congr 1
        exact (T.toLinearIsometry.toLinearMap.image_convexHull _).trans
          ((congrArg (convexHull ℝ) hvertices).trans (Q.toLinearIsometry.toLinearMap.image_convexHull _).symm)
      _ = B '' convexHull ℝ referenceVertices := by
        rw [Set.image_image]
        exact congrArg (fun g : Plane → Plane => g '' convexHull ℝ referenceVertices)
          (funext fun z => by change f (A (Q z)) = B z; rw [hQ, f.apply_symm_apply])
  rcases hcenter with hp | hm
  · exact finish T U hcomp (Or.inl hdir) hp
  · let N : Plane ≃ₗᵢ[ℝ] Plane := LinearIsometryEquiv.neg ℝ
    refine finish (T.trans N) (U.trans N) ?_ ?_ ?_
    · intro z
      change -U (A.linear z) = A.linear (-T z)
      rw [map_neg, hcomp]
    · right
      change -T (x-y) = -Q (u-v)
      rw [hdir]
    · change -T (x+y) = Q (u+v)
      rw [hm, neg_neg]

end OMA.SteinerSide

theorem OMA.solution : OMA.R_mo_425944_R1.H1 := by
  intro A B hellipse
  rintro ⟨x, hx, y, hy, hxy, u, hu, v, hv, huv, hside⟩
  exact OMA.SteinerSide.side_rigidity A B hellipse hx hy hxy hu hv huv hside
