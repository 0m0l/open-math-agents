import OMAStatements.S_mo_368810

noncomputable section

namespace OMA.P_mo_368810

open OMA.S_mo_368810 Polynomial

private theorem chart_surjective : Function.Surjective graphChart := by
  intro p
  refine ⟨p.map (algebraMap ℂ Base), ?_⟩
  change eval₂ Base.val.toRingHom X (p.map (algebraMap ℂ Base)) = p
  rw [eval₂_map]
  change eval₂ (algebraMap ℂ ℂ[X]) X p = p
  simp

private theorem x_nonzero : x ≠ 0 := by
  intro h
  have h' := congrArg (fun a : Base => (a : ℂ[X]).eval 0) h
  norm_num [x, xPoly] at h'

private theorem generic_x : generic x ≠ 0 := by
  intro h
  apply x_nonzero
  apply IsFractionRing.injective Base (FractionRing Base)
  simpa [generic] using h

private theorem quad_in_kernel : graphChart quadRelation = 0 := by
  simp [graphChart, quadRelation, x, xPoly]

private theorem linear_in_kernel : graphChart linearRelation = 0 := by
  simp [graphChart, linearRelation, x, y, yPoly, ← X_mul_C]

private theorem no_infinity (F : Type) [Field F] [Algebra ℂ F] (b : Base →ₐ[ℂ] F)
    (u : F) (h : HomogeneousGraph b u 0) : u = 0 := by
  simpa using h.1

private theorem eval_x {F : Type*} [Field F] [Algebra ℂ F] (r : F) :
    ((Polynomial.aeval r).comp Base.val) x = r ^ 2 - 1 := by
  simp [x, xPoly]

private theorem eval_y {F : Type*} [Field F] [Algebra ℂ F] (r : F) :
    ((Polynomial.aeval r).comp Base.val) y = r * (r ^ 2 - 1) := by
  simp [y, yPoly, xPoly]

private theorem base_ext {F : Type*} [Field F] [Algebra ℂ F] {b c : Base →ₐ[ℂ] F}
    (hx : b x = c x) (hy : b y = c y) : b = c := by
  ext ⟨p, hp⟩
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact hx
    · exact hy
  | algebraMap q =>
    exact (b.commutes q).trans (c.commutes q).symm
  | add p q hp hq ihp ihq =>
    exact (b.map_add ⟨p, hp⟩ ⟨q, hq⟩).trans
      ((congrArg₂ (· + ·) ihp ihq).trans (c.map_add ⟨p, hp⟩ ⟨q, hq⟩).symm)
  | mul p q hp hq ihp ihq =>
    exact (b.map_mul ⟨p, hp⟩ ⟨q, hq⟩).trans
      ((congrArg₂ (· * ·) ihp ihq).trans (c.map_mul ⟨p, hp⟩ ⟨q, hq⟩).symm)

private theorem base_relation : y ^ 2 = x ^ 2 * (x + 1) := by
  apply Subtype.ext
  change (X * xPoly) ^ 2 = xPoly ^ 2 * (xPoly + 1)
  unfold xPoly
  ring

private theorem fiber_equations {F : Type*} [Field F] [Algebra ℂ F]
    (b : Base →ₐ[ℂ] F) (r : F) :
    GraphFiber b r ↔ r ^ 2 = b x + 1 ∧ b x * r = b y := by
  unfold GraphFiber
  constructor
  · intro h
    have hx := (congrArg (fun f : Base →ₐ[ℂ] F => f x) h)
    have hy := (congrArg (fun f : Base →ₐ[ℂ] F => f y) h)
    rw [eval_x] at hx
    rw [eval_y, hx, mul_comm] at hy
    exact ⟨sub_eq_iff_eq_add.mp hx, hy⟩
  · rintro ⟨hx, hy⟩
    have hx' := sub_eq_iff_eq_add.mpr hx
    apply base_ext
    · simpa only [eval_x] using hx'
    · rw [eval_y, hx', mul_comm]
      exact hy

private theorem open_fiber {F : Type*} [Field F] [Algebra ℂ F]
    (b : Base →ₐ[ℂ] F) (hb : b x ≠ 0) (r : F) :
    GraphFiber b r ↔ r = b y / b x := by
  rw [fiber_equations]
  constructor
  · intro h
    apply (eq_div_iff hb).mpr
    simpa only [mul_comm] using h.2
  · rintro rfl
    have h := congrArg b base_relation
    simp only [map_mul, map_pow, map_add, map_one] at h
    constructor
    · rw [div_pow, div_eq_iff (pow_ne_zero _ hb), h, mul_comm]
    · rw [mul_div_cancel₀ _ hb]

private theorem node_x : node x = 0 := by
  simpa only [node, eval_x] using (show (1 : ℂ) ^ 2 - 1 = 0 by norm_num)

private theorem node_y : node y = 0 := by
  simpa only [node, eval_y] using (show (1 : ℂ) * (1 ^ 2 - 1) = 0 by norm_num)

private theorem node_fiber (r : ℂ) : GraphFiber node r ↔ r = 1 ∨ r = -1 := by
  rw [fiber_equations, node_x, node_y]
  simp only [zero_add, zero_mul, and_true]
  constructor
  · intro h
    have hz : (r - 1) * (r + 1) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp (eq_neg_of_add_eq_zero_left)
  · rintro (rfl | rfl) <;> norm_num

private theorem node_relation :
    quadRelation.map node.toRingHom = (X - C (1 : ℂ)) * (X - C (-1 : ℂ)) := by
  have h : node (x + 1) = 1 := by simp [node_x]
  rw [quadRelation, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  change X ^ 2 - C (node (x + 1)) = _
  simp only [h, map_neg, map_one]
  ring

private theorem specialized_relation_vanishes {F : Type*} [Field F] [Algebra ℂ F]
    (b : Base →ₐ[ℂ] F) (r : F) (hr : GraphFiber b r)
    (p : Base[X]) (hp : p ∈ RingHom.ker graphChart) :
    (p.map b.toRingHom).eval r = 0 := by
  change graphChart p = 0 at hp
  have h : (evalRingHom r).comp (mapRingHom b.toRingHom) =
      (Polynomial.aeval r).toRingHom.comp graphChart := by
    apply Polynomial.ringHom_ext
    · intro a
      have ha := congrArg (fun f : Base →ₐ[ℂ] F => f a) hr
      simpa [graphChart] using ha.symm
    · simp [graphChart]
  have hv := DFunLike.congr_fun h p
  simpa [hp] using hv

private theorem open_ideal {F : Type*} [Field F] [Algebra ℂ F]
    (b : Base →ₐ[ℂ] F) (hb : b x ≠ 0) :
    fiberIdeal b = Ideal.span {X - C (b y / b x)} := by
  let r := b y / b x
  have hr : GraphFiber b r := (open_fiber b hb r).mpr rfl
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    exact dvd_iff_isRoot.mpr (specialized_relation_vanishes b r hr p hp)
  · apply Ideal.span_le.mpr
    intro p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    have hl : C (b x) * (X - C r) ∈ fiberIdeal b := by
      have hh := Ideal.mem_map_of_mem (Polynomial.mapRingHom b.toRingHom)
        (show linearRelation ∈ RingHom.ker graphChart from linear_in_kernel)
      change linearRelation.map b.toRingHom ∈ fiberIdeal b at hh
      rw [linearRelation, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_C, Polynomial.map_X] at hh
      change C (b x) * X - C (b y) ∈ fiberIdeal b at hh
      simpa [mul_sub, ← C_mul, r, mul_div_cancel₀ _ hb] using hh
    have hl' := (fiberIdeal b).mul_mem_left (C (b x)⁻¹) hl
    rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hb, map_one, one_mul] at hl'

private theorem node_ideal :
    fiberIdeal node = Ideal.span {(X - C (1 : ℂ)) * (X - C (-1 : ℂ))} := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    have h₁ := specialized_relation_vanishes node 1 ((node_fiber 1).mpr (Or.inl rfl)) p hp
    have h₂ := specialized_relation_vanishes node (-1) ((node_fiber (-1)).mpr (Or.inr rfl)) p hp
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr h₁
    rw [hq, eval_mul] at h₂
    have hne : (X - C (1 : ℂ)).eval (-1) ≠ 0 := by norm_num
    obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr ((mul_eq_zero.mp h₂).resolve_left hne)
    refine ⟨s, ?_⟩
    change p.map node.toRingHom = _
    rw [hq, hs, mul_assoc]
  · apply Ideal.span_le.mpr
    intro p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    rw [← node_relation]
    exact Ideal.mem_map_of_mem (Polynomial.mapRingHom node.toRingHom)
      (show quadRelation ∈ RingHom.ker graphChart from quad_in_kernel)

private def degreeMap (F : Type*) [Field F] : ZeroCycle F →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (pointDegree (F := F))

private theorem degree_point {F : Type*} [Field F] (p : ClosedPoint F) :
    degreeMap F (pointCycle p) = pointDegree p := by
  simp [degreeMap, pointCycle]

private theorem degree_affine {F : Type*} [Field F] (a : F) :
    degreeMap F (pointCycle (affinePoint a)) = 1 := by
  rw [degree_point]
  simp [affinePoint, pointDegree]

private theorem degree_of_principal {F : Type*} [Field F] {z : ZeroCycle F}
    (hz : z ∈ Principal F) : degreeMap F z = 0 := by
  let f := (degreeMap F).toAddMonoidHom
  have hle : Principal F ≤ f.ker := by
    rw [Principal, AddSubgroup.closure_le]
    rintro _ ⟨p, rfl⟩
    change degreeMap F (primeDivisor p) = 0
    rw [primeDivisor, map_sub, map_zsmul, degree_point, degree_point]
    simp [pointDegree]
  exact hle hz

private theorem affine_equiv {F : Type*} [Field F] (a c : F) :
    RationallyEquivalent (pointCycle (affinePoint a)) (pointCycle (affinePoint c)) := by
  let p : {p : F[X] // p.Monic ∧ Irreducible p} :=
    ⟨X - C a, monic_X_sub_C a, irreducible_X_sub_C a⟩
  let q : {p : F[X] // p.Monic ∧ Irreducible p} :=
    ⟨X - C c, monic_X_sub_C c, irreducible_X_sub_C c⟩
  have hp : primeDivisor p ∈ Principal F := AddSubgroup.subset_closure ⟨p, rfl⟩
  have hq : primeDivisor q ∈ Principal F := AddSubgroup.subset_closure ⟨q, rfl⟩
  have h := (Principal F).sub_mem hp hq
  change _ ∈ Principal F
  convert h using 1
  simp [primeDivisor, pointDegree, p, q, affinePoint]

private theorem node_inequivalent :
    ¬ RationallyEquivalent
      (pointCycle (affinePoint (1 : ℂ)) + pointCycle (affinePoint (-1 : ℂ)))
      (pointCycle (affinePoint 0)) := by
  intro h
  have hd := degree_of_principal (F := ℂ) h
  simp [degree_affine] at hd

end OMA.P_mo_368810

theorem OMA.solution : type_of% @OMA.S_mo_368810.main := by
  open OMA.P_mo_368810 in
  exact ⟨chart_surjective, generic_x, node_x, quad_in_kernel, linear_in_kernel, no_infinity,
    fun _ _ _ b hb => ⟨open_fiber b hb, open_ideal b hb, affine_equiv _ _⟩,
    node_fiber, node_ideal, node_inequivalent⟩
