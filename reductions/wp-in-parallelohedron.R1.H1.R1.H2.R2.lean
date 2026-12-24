import OMAReductions.R_wp_in_parallelohedron_R1_H1_R1
import Mathlib

-- Reduction wp-in-parallelohedron.R1.H1.R1.H2.R2 of step wp-in-parallelohedron.R1.H1.R1.H2
-- Credit: @Falcury

namespace OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R2

open Set Module OMA.S_wp_in_parallelohedron
open scoped RealInnerProductSpace

variable {d : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/242d8533ea22b83160b08e55f8c59cafee71a67d/reductions/wp-in-parallelohedron.R1.H1.R1.H3.R1.lean#L133-L143 (via LTS Wiki)
private theorem lattice_map (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ Submodule.span ℤ (range (b.map L)) ↔
      ∃ t ∈ Submodule.span ℤ (range b), L t = y := by
  let f := L.toLinearMap.restrictScalars ℤ
  have h : range (b.map L) = f '' range b := by
    rw [← Set.range_comp]
    congr 1
  rw [h, ← Submodule.map_span, Submodule.mem_map]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/242d8533ea22b83160b08e55f8c59cafee71a67d/reductions/wp-in-parallelohedron.R1.H1.R1.H3.R1.lean#L145-L155 (via LTS Wiki)
private theorem nearest (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ y ∈ Submodule.span ℤ (range b), ∀ z ∈ Submodule.span ℤ (range b),
      ‖x - y‖ ≤ ‖x - z‖ := by
  let Λ := Submodule.span ℤ (range b)
  have hc : IsClosed (Λ : Set (EuclideanSpace ℝ (Fin d))) :=
    AddSubgroup.isClosed_of_discrete (H := Λ.toAddSubgroup)
  obtain ⟨y, hy, eq⟩ := hc.exists_infDist_eq_dist ⟨0, Λ.zero_mem⟩ x
  refine ⟨y, hy, fun z hz => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, ← eq]
  exact Metric.infDist_le_dist_of_mem hz

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/242d8533ea22b83160b08e55f8c59cafee71a67d/reductions/wp-in-parallelohedron.R1.H1.R1.H3.R1.lean#L158-L174 (via LTS Wiki)
/-- An interior point cannot lie even on the boundary of a different tile. -/
private theorem unique_tile {P : Set (EuclideanSpace ℝ (Fin d))}
    {b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))} (cv : Convex ℝ P)
    (tiles : ∀ t ∈ lattice b, t ≠ 0 →
      Disjoint ((fun x => t + x) '' interior P) (interior P))
    {x t : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior P)
    (ht : t ∈ Submodule.span ℤ (range b)) (hxt : x - t ∈ P) : t = 0 := by
  by_contra ne
  have ds := tiles t ht ne
  have hcl : x - t ∈ closure (interior P) := by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior ⟨x, hx⟩]
    exact subset_closure hxt
  have ho : IsOpen ((fun y => t + y) ⁻¹' interior P) :=
    isOpen_interior.preimage (continuous_const.add continuous_id)
  have hmem : x - t ∈ (fun y => t + y) ⁻¹' interior P := by
    simpa only [mem_preimage, add_sub_cancel] using hx
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hcl _ ho hmem
  exact Set.disjoint_left.mp ds ⟨y, hy', rfl⟩ hy

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/242d8533ea22b83160b08e55f8c59cafee71a67d/reductions/wp-in-parallelohedron.R1.H1.R1.H3.R1.lean#L178-L207 (via LTS Wiki)
/-- For a packing of translates, containment of the nearest point
region in the tile already forces the reverse containment. -/
private theorem reverse_test {P : Set (EuclideanSpace ℝ (Fin d))}
    {b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (cv : Convex ℝ P) (hi : (interior P).Nonempty)
    (tiles : ∀ t ∈ lattice b, t ≠ 0 →
      Disjoint ((fun x => t + x) '' interior P) (interior P))
    (test : ∀ x, (∀ z ∈ Submodule.span ℤ (range (b.map L)),
      ‖L (x - c)‖ ≤ ‖L (x - c) - z‖) → x ∈ P)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ P) (z : EuclideanSpace ℝ (Fin d))
    (hz : z ∈ Submodule.span ℤ (range (b.map L))) :
    ‖L (x - c)‖ ≤ ‖L (x - c) - z‖ := by
  have cont : Continuous (fun y => L (y - c)) :=
    L.toContinuousLinearEquiv.continuous.comp (continuous_id.sub continuous_const)
  have closed : IsClosed {y : EuclideanSpace ℝ (Fin d) | ‖L (y - c)‖ ≤ ‖L (y - c) - z‖} :=
    isClosed_le cont.norm (cont.sub continuous_const).norm
  have hcl : x ∈ closure (interior P) := by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure hx
  refine closure_minimal ?_ closed hcl
  intro y hy
  obtain ⟨u, hu, hmin⟩ := nearest (b.map L) (L (y - c))
  obtain ⟨t, ht, rfl⟩ := (lattice_map b L u).mp hu
  have hyt : y - t ∈ P := by
    apply test
    intro q hq
    rw [show y - t - c = y - c - t by abel, map_sub, sub_sub]
    exact hmin _ (add_mem hu hq)
  have bound := hmin z hz
  rw [unique_tile cv tiles hy ht hyt, map_zero, sub_zero] at bound
  exact bound


/-- A segment ending outside the original tile encounters a contact strictly
before its endpoint. Only finitely many translates can meet the segment. -/
private lemma contact {P : Set (EuclideanSpace ℝ (Fin d))}
    {b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))}
    (hp : IsCompact P) (cover : ∀ x, ∃ t ∈ lattice b, x - t ∈ P)
    {c x : EuclideanSpace ℝ (Fin d)} (hc : c ∈ P) (hx : x ∉ P) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∃ t ∈ lattice b, t ≠ 0 ∧
      c + r • (x-c) ∈ P ∧ c + r • (x-c) - t ∈ P := by
  let f := fun r : ℝ => c + r • (x-c)
  have cf : Continuous f := by unfold f; fun_prop
  have f0 : f 0 = c := by simp [f]
  have f1 : f 1 = x := by simp [f]
  let I := Icc (0 : ℝ) 1
  let K := (fun z : ℝ × EuclideanSpace ℝ (Fin d) => f z.1 - z.2) '' (I ×ˢ P)
  have ck : IsCompact K := (isCompact_Icc.prod hp).image ((cf.comp continuous_fst).sub continuous_snd)
  have cl : IsClosed (lattice b) := AddSubgroup.isClosed_of_discrete
    (H := (Submodule.span ℤ (range b)).toAddSubgroup)
  have dl : IsDiscrete (lattice b) := by
    unfold lattice
    rw [SetLike.isDiscrete_iff_discreteTopology]
    infer_instance
  let T := (K ∩ lattice b) \ {0}
  have ft : T.Finite := ((ck.inter_right cl).finite (dl.mono inter_subset_right)).sdiff
  let U := ⋃ t ∈ T, (fun r => f r - t) ⁻¹' P
  have cu : IsClosed U := ft.isClosed_biUnion (fun t _ => hp.isClosed.preimage (cf.sub continuous_const))
  have outside (r : ℝ) (hr : r ∈ I) (hn : f r ∉ P) : r ∈ U := by
    obtain ⟨t,ht,ht'⟩ := cover (f r)
    have htk : t ∈ K := ⟨(r,f r-t), ⟨hr,ht'⟩, sub_sub_cancel _ _⟩
    have ne : t ≠ 0 := by rintro rfl; exact hn (by simpa using ht')
    exact mem_iUnion₂.mpr ⟨t,⟨⟨htk, ht⟩,ne⟩,ht'⟩
  have sub : I ⊆ f ⁻¹' P ∪ U := fun r hr => or_iff_not_imp_left.mpr (outside r hr)
  have h1 : (1 : ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  obtain ⟨r, hr, hP, hU⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc
    _ _ (hp.isClosed.preimage cf) cu sub
    ⟨0,left_mem_Icc.mpr zero_le_one,by simpa [f0] using hc⟩
    ⟨1,h1,outside 1 h1 (by rwa [f1])⟩
  obtain ⟨t,ht,ht'⟩ := mem_iUnion₂.mp hU
  have ne : r ≠ 1 := by
    rintro rfl
    exact hx (by simpa [f1] using hP)
  exact ⟨r,hr.1,lt_of_le_of_ne hr.2 ne,t,ht.1.2,ht.2,hP,ht'⟩

/-- At most d(d+1)/2 scalar equations are needed, even for infinitely
many contact points. The resulting transformation satisfies them all. -/
private lemma compress (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (P : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d))
    (small : ∀ k : ℕ, k ≤ Nat.choose (d+1) 2 →
      ∀ y t : Fin k → EuclideanSpace ℝ (Fin d),
      (∀ i, t i ∈ lattice b ∧ t i ≠ 0 ∧ y i ∈ P ∧ y i - t i ∈ P) →
      ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
        ∀ i, ‖L (y i - c)‖ = ‖L (y i - c - t i)‖) :
    ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ y t, t ∈ lattice b → t ≠ 0 → y ∈ P → y - t ∈ P →
        ‖L (y-c)‖^2 = ‖L (y-c-t)‖^2 := by
  classical
  let Q := fun x : EuclideanSpace ℝ (Fin d) =>
    ∑ i, ∑ j, (b.repr x i * b.repr x j) •
      (LinearMap.proj (Sym2.mk i j) : (Sym2 (Fin d) → ℝ) →ₗ[ℝ] ℝ)
  let G := fun L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) =>
    Sym2.lift ⟨fun i j => ⟪L (b i), L (b j)⟫, fun i j => real_inner_comm _ _⟩
  have ev (x : EuclideanSpace ℝ (Fin d)) (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
      Q x (G L) = ‖L x‖^2 := by
    conv_rhs => rw [← real_inner_self_eq_norm_sq, ← b.sum_repr x, map_sum, sum_inner]
    simp only [Q, G, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      Sym2.lift_mk, smul_eq_mul, inner_sum, map_smul, real_inner_smul_left,
      real_inner_smul_right, mul_assoc, mul_left_comm]
  let S := {q : (Sym2 (Fin d) → ℝ) →ₗ[ℝ] ℝ | ∃ y t, t ∈ lattice b ∧
    t ≠ 0 ∧ y ∈ P ∧ y - t ∈ P ∧ Q (y-c) - Q (y-c-t) = q}
  obtain ⟨f,hf,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  have bd := (Submodule.span ℝ S).finrank_le
  rw [Module.finrank_linearMap_self, Module.finrank_pi, Sym2.card, Fintype.card_fin] at bd
  choose y t ht using hf
  obtain ⟨L,hL⟩ := small _ bd y t (fun i => ⟨(ht i).1,(ht i).2.1,(ht i).2.2.1,(ht i).2.2.2.1⟩)
  have van (q) (hq : q ∈ Submodule.span ℝ (range f)) : q (G L) = 0 := by
    induction hq using Submodule.span_induction with
    | mem q h =>
      obtain ⟨i,rfl⟩ := h
      rw [← (ht i).2.2.2.2, LinearMap.sub_apply, ev, ev, hL i, sub_self]
    | zero => rfl
    | add a b _ _ ha hb => rw [LinearMap.add_apply, ha, hb, add_zero]
    | smul a b _ hb => rw [LinearMap.smul_apply, hb, smul_zero]
  rw [hs] at van
  refine ⟨L, fun z v hv hn hz hzv => ?_⟩
  have h := van (Q (z-c) - Q (z-c-v)) (Submodule.subset_span
    (show Q (z-c) - Q (z-c-v) ∈ S from ⟨z,v,hv,hn,hz,hzv,rfl⟩))
  rwa [LinearMap.sub_apply, ev, ev, sub_eq_zero] at h

/-- Existence of a centered, face-to-face lattice tiling. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 3 → ∀ P : Set (EuclideanSpace ℝ (Fin d)), IsParallelohedron P →
    ∃ (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)),
      c ∈ interior P ∧ (∀ x, c+x ∈ P ↔ c-x ∈ P) ∧
      (∀ x, ∃ t ∈ lattice b, x - t ∈ P) ∧
      (∀ t ∈ lattice b, t ≠ 0 → Disjoint ((fun x => t + x) '' interior P) (interior P)) ∧
      ∀ t ∈ lattice b, t ≠ 0 → IsExposed ℝ P {y ∈ P | y-t ∈ P}

/-- Fit at most three point contacts in the plane or six in space.
The metric is allowed to depend on the selected contacts. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 3 → ∀ P : Set (EuclideanSpace ℝ (Fin d)), IsParallelohedron P →
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P →
    ¬ (∃ A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      P = A '' {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ 1}) →
    ∀ (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)),
      c ∈ interior P → (∀ x, c+x ∈ P ↔ c-x ∈ P) →
      (∀ x, ∃ t ∈ lattice b, x - t ∈ P) →
      (∀ t ∈ lattice b, t ≠ 0 → Disjoint ((fun x => t + x) '' interior P) (interior P)) →
      (∀ t ∈ lattice b, t ≠ 0 → IsExposed ℝ P {y ∈ P | y-t ∈ P}) →
      ∀ k : ℕ, k ≤ Nat.choose (d+1) 2 →
      ∀ y t : Fin k → EuclideanSpace ℝ (Fin d),
      (∀ i, t i ∈ lattice b ∧ t i ≠ 0 ∧ y i ∈ P ∧ y i - t i ∈ P) →
      ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
        ∀ i, ‖L (y i - c)‖ = ‖L (y i - c - t i)‖

-- Adapted final affine change of coordinates from the sibling reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/242d8533ea22b83160b08e55f8c59cafee71a67d/reductions/wp-in-parallelohedron.R1.H1.R1.H3.R1.lean#L249-L289 (via LTS Wiki)
theorem main : H1 → H2 → OMA.R_wp_in_parallelohedron_R1_H1_R1.H2 := by
  intro present small d hd hd' _ P hP hi np
  obtain ⟨b,c,hc,sym,cover,disj,faces⟩ := present d hd hd' P hP
  obtain ⟨L,fit⟩ := compress b P c (small d hd hd' P hP hi np b c hc sym cover disj faces)
  obtain ⟨S,eq⟩ := hP.1
  have cv : Convex ℝ P := by rw [eq]; exact convex_convexHull ℝ _
  have cp : IsCompact P := eq.symm ▸ S.finite_toSet.isCompact_convexHull ℝ
  have test : ∀ x, (∀ z ∈ Submodule.span ℤ (range (b.map L)),
      ‖L (x - c)‖ ≤ ‖L (x - c) - z‖) → x ∈ P := by
    intro x h
    by_contra hx
    obtain ⟨r,hr,hlt,t,ht,ne,hy,hyt⟩ := contact cp cover (interior_subset hc) hx
    have tie := fit _ _ ht ne hy hyt
    have hmem := (lattice_map b L (L t)).mpr ⟨t, ht, rfl⟩
    have bound := pow_le_pow_left₀ (norm_nonneg _) (h _ hmem) 2
    have pos := sq_pos_of_pos (norm_pos_iff.mpr ((map_ne_zero_iff L L.injective).mpr ne))
    rw [add_sub_cancel_left, map_sub L (r • (x-c)) t, map_smul,
      norm_sub_sq_real, real_inner_smul_left] at tie
    rw [norm_sub_sq_real] at bound
    linarith only [tie, mul_le_mul_of_nonneg_left bound hr, mul_lt_of_lt_one_left pos hlt]
  let A := (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-c)).trans L.toAffineEquiv
  have eval (x : EuclideanSpace ℝ (Fin d)) : A x = L (x - c) := by
    change L (-c + x) = _
    rw [add_comm (-c) x, sub_eq_add_neg]
  refine ⟨A, b.map L, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [eval]
    exact reverse_test L cv ⟨0, hi⟩ disj test x hx
  · intro y hy
    obtain ⟨x, rfl⟩ := A.surjective y
    rw [eval] at hy
    exact ⟨x, test x hy, rfl⟩

end OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R2
