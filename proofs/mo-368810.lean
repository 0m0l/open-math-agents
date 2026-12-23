import OMAStatements.S_mo_368810

open OMA.S_mo_368810 Polynomial

namespace OMA.P_mo_368810

lemma fiber_iff {F : Type*} [Field F] [Algebra ℂ F] (b : Base →ₐ[ℂ] F) (r : F) :
    GraphFiber b r ↔ r ^ 2 - 1 = b x ∧ r * (r ^ 2 - 1) = b y := by
  constructor
  · intro h
    exact ⟨by simpa [x, xPoly] using DFunLike.congr_fun h x,
      by simpa [y, yPoly, xPoly] using DFunLike.congr_fun h y⟩
  · rintro ⟨hx, hy⟩
    apply AlgHom.adjoin_ext
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · change aeval r xPoly = b x
      simpa [xPoly] using hx
    · change aeval r yPoly = b y
      simpa [yPoly, xPoly] using hy

lemma quad_zero : graphChart quadRelation = 0 := by
  simp [graphChart, quadRelation, x, xPoly, sub_add_cancel]

lemma lin_zero : graphChart linearRelation = 0 := by
  simp only [graphChart, linearRelation, coe_eval₂RingHom, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X]
  change xPoly * X - X * xPoly = 0
  ring

lemma quad_mem {F : Type*} [Field F] [Algebra ℂ F] (b : Base →ₐ[ℂ] F) :
    X ^ 2 - C (b x + 1) ∈ fiberIdeal b := by
  have h := Ideal.mem_map_of_mem (Polynomial.mapRingHom b.toRingHom)
    (show quadRelation ∈ RingHom.ker graphChart from quad_zero)
  simpa [quadRelation, fiberIdeal] using h

lemma lin_mem {F : Type*} [Field F] [Algebra ℂ F] (b : Base →ₐ[ℂ] F) :
    C (b x) * X - C (b y) ∈ fiberIdeal b := by
  have h := Ideal.mem_map_of_mem (Polynomial.mapRingHom b.toRingHom)
    (show linearRelation ∈ RingHom.ker graphChart from lin_zero)
  simpa [linearRelation, fiberIdeal] using h

lemma fiber_le {F : Type*} [Field F] [Algebra ℂ F] {b : Base →ₐ[ℂ] F} {r : F}
    (h : GraphFiber b r) : fiberIdeal b ≤ Ideal.span {X - C r} := by
  rw [← ker_evalRingHom, fiberIdeal, Ideal.map_le_iff_le_comap]
  intro p hp
  have eq : (evalRingHom r).comp (Polynomial.mapRingHom b.toRingHom) =
      (aeval r).toRingHom.comp graphChart := by
    apply Polynomial.ringHom_ext
    · intro a
      simpa [graphChart] using (DFunLike.congr_fun h a).symm
    · simp [graphChart]
  change ((evalRingHom r).comp (Polynomial.mapRingHom b.toRingHom)) p = 0
  rw [eq]
  change graphChart p = 0 at hp
  simp [hp]

noncomputable def degHom (F : Type*) [Field F] : ZeroCycle F →+ ℤ :=
  Finsupp.liftAddHom (fun p => {
    toFun := fun k => pointDegree p * k
    map_zero' := mul_zero _
    map_add' := fun a b => mul_add _ _ _ })

lemma deg_point {F : Type*} [Field F] (p : ClosedPoint F) :
    degHom F (pointCycle p) = pointDegree p := by
  classical
  simp [degHom, pointCycle, Finsupp.sum_single_index]

lemma deg_affine {F : Type*} [Field F] (a : F) :
    degHom F (pointCycle (affinePoint a)) = 1 := by
  rw [deg_point]
  simp [pointDegree, affinePoint, natDegree_X_sub_C]

lemma equivalent {F : Type*} [Field F] (a : F) :
    RationallyEquivalent (pointCycle (affinePoint a)) (pointCycle (affinePoint 0)) := by
  let pa : {p : F[X] // p.Monic ∧ Irreducible p} := ⟨X - C a, monic_X_sub_C a, irreducible_X_sub_C a⟩
  let pz : {p : F[X] // p.Monic ∧ Irreducible p} := ⟨X - C 0, monic_X_sub_C 0, irreducible_X_sub_C 0⟩
  have ha : primeDivisor pa ∈ Principal F := AddSubgroup.subset_closure ⟨pa, rfl⟩
  have hz : primeDivisor pz ∈ Principal F := AddSubgroup.subset_closure ⟨pz, rfl⟩
  have hh := (Principal F).sub_mem ha hz
  change _ ∈ Principal F
  have he : primeDivisor pa - primeDivisor pz =
      pointCycle (affinePoint a) - pointCycle (affinePoint (0 : F)) := by
    simp [primeDivisor, pa, pz, pointDegree, affinePoint, natDegree_X_sub_C]
  rwa [he] at hh

end OMA.P_mo_368810

open OMA.P_mo_368810

theorem OMA.solution : type_of% @OMA.S_mo_368810.main := by
  have hx0 : node x = 0 := by simp [node, x, xPoly]
  have hy0 : node y = 0 := by simp [node, y, yPoly, xPoly]
  have hrel : y ^ 2 = x ^ 2 * (x + 1) := by
    apply Subtype.val_injective
    change yPoly ^ 2 = xPoly ^ 2 * (xPoly + 1)
    unfold xPoly yPoly
    simp [xPoly]
    ring
  refine ⟨?_, ?_, hx0, quad_zero, lin_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, map_add _ _ _⟩
    | monomial n a =>
      refine ⟨C (algebraMap ℂ Base a) * X ^ n, ?_⟩
      simp only [graphChart, map_mul, map_pow, coe_eval₂RingHom, eval₂_C, eval₂_X]
      change C a * X ^ n = monomial n a
      exact C_mul_X_pow_eq_monomial
  · intro h
    have h' : x = 0 := IsFractionRing.injective Base (FractionRing Base) (by simpa [generic] using h)
    have hv := congrArg Subtype.val h'
    change (X ^ 2 - 1 : ℂ[X]) = 0 at hv
    have hc := congrArg (fun p : ℂ[X] => p.eval 0) hv
    simp at hc
  · intro F _ _ b u h
    have hu := h.1
    simp at hu
    exact hu
  · intro F _ _ b hb
    let r := b y / b x
    have hr : r * b x = b y := div_mul_cancel₀ _ hb
    have hsq : r ^ 2 - 1 = b x := by
      have hh := congrArg b hrel
      simp only [map_pow, map_mul, map_add, map_one] at hh
      apply mul_left_cancel₀ (pow_ne_zero 2 hb)
      calc
        _ = (r * b x) ^ 2 - b x ^ 2 := by ring
        _ = _ := by rw [hr, hh]; ring
    have hf : GraphFiber b r := (fiber_iff _ _).2 ⟨hsq, by rw [hsq, hr]⟩
    refine ⟨?_, le_antisymm (fiber_le hf) ?_, equivalent r⟩
    · intro t
      rw [fiber_iff]
      constructor
      · rintro ⟨h1, h2⟩
        rw [h1] at h2
        exact (eq_div_iff hb).2 h2
      · rintro rfl
        exact ⟨hsq, by rw [hsq, hr]⟩
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      have h := (fiberIdeal b).mul_mem_left (C (b x)⁻¹) (lin_mem b)
      have he : C (b x)⁻¹ * (C (b x) * X - C (b y)) = X - C r := by
        rw [mul_sub, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hb, C_1, one_mul, ← C_mul]
        congr 1
        simp [r, div_eq_mul_inv, mul_comm]
      rwa [he] at h
  · intro r
    rw [fiber_iff, hx0, hy0]
    constructor
    · intro h
      have hh : (r - 1) * (r + 1) = 0 := by linear_combination h.1
      rcases mul_eq_zero.mp hh with hh | hh
      · exact Or.inl (sub_eq_zero.mp hh)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hh)
    · rintro (rfl | rfl) <;> norm_num
  · have hp : GraphFiber node 1 := rfl
    have hm : GraphFiber node (-1) := (fiber_iff _ _).2 (by rw [hx0, hy0]; norm_num)
    apply le_antisymm
    · intro p hp'
      have h1 := fiber_le hp hp'
      have h2 := fiber_le hm hp'
      rw [Ideal.mem_span_singleton] at h1 h2 ⊢
      obtain ⟨q, rfl⟩ := h1
      rw [dvd_iff_isRoot, IsRoot, eval_mul, eval_sub, eval_X, eval_C] at h2
      have hq : q.eval (-1) = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
      obtain ⟨s, rfl⟩ := (dvd_iff_isRoot.mpr hq)
      exact ⟨s, by ring⟩
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      have h := quad_mem node
      rw [hx0, zero_add, C_1] at h
      convert h using 1 <;> simp <;> ring
  · intro h
    have hk : Principal ℂ ≤ (degHom ℂ).ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨p, rfl⟩
      change degHom ℂ (primeDivisor p) = 0
      simp [primeDivisor, map_sub, map_zsmul, deg_point, pointDegree]
    have hz := hk h
    change degHom ℂ (_ - _) = 0 at hz
    simp [map_sub, map_add, deg_affine] at hz
