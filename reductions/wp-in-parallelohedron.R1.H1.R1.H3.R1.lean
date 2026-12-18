import OMAReductions.R_wp_in_parallelohedron_R1_H1_R1

/-!
# Local bisector tests for lattice tiles in dimensions four and five

Fix a basis of facet translations. Once the squared lengths of these
translations are prescribed, their facet normals determine the whole
inner product. Normalize the first squared length to one. The remaining
squared length parameters for which one extra facet is a bisector form a convex
set in dimension d - 1. Thus one needs to fit only d additional facets
at a time, and the linear map can vary between tests.

The proof also shows why the finite bisector tests suffice for comparison
against every lattice point, including at the boundary of the tile.
-/

namespace OMA.R_wp_in_parallelohedron_R1_H1_R1_H3_R1

open Set OMA.S_wp_in_parallelohedron
open scoped RealInnerProductSpace

variable {d k : ℕ}

/-- Realize a convex combination of two inner products in the original dimension. -/
private theorem mix (L M : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ x y, ⟪U x, U y⟫ = a * ⟪L x, L y⟫ + b * ⟪M x, M y⟫ := by
  let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := {
    toFun := fun x => WithLp.toLp 2 (Real.sqrt a • L x, Real.sqrt b • M x)
    map_add' := by
      intro x y
      simp [smul_add]
      rfl
    map_smul' := by
      intro r x
      simp only [map_smul, RingHom.id_apply, smul_comm (Real.sqrt a) r, smul_comm (Real.sqrt b) r]
      rfl }
  have formula (x y : EuclideanSpace ℝ (Fin d)) :
      ⟪T x, T y⟫ = a * ⟪L x, L y⟫ + b * ⟪M x, M y⟫ := by
    rw [WithLp.prod_inner_apply]
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      Real.sq_sqrt ha, Real.sq_sqrt hb]
  have inj : Function.Injective T := by
    intro x y h
    by_cases hpos : 0 < a
    · exact L.injective (smul_right_injective _ (Real.sqrt_pos.mpr hpos).ne'
        (congrArg (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) => z.fst) h))
    · have hb' : 0 < b := by linarith
      exact M.injective (smul_right_injective _ (Real.sqrt_pos.mpr hb').ne'
        (congrArg (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) => z.snd) h))
  let j := LinearEquiv.ofInjective T inj
  let U := ((stdOrthonormalBasis ℝ T.range).reindex (finCongr j.finrank_eq.symm)).repr.trans
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).repr.symm
  refine ⟨j.trans U.toLinearEquiv, fun x y => ?_⟩
  change ⟪U (j x), U (j y)⟫ = _
  rw [U.inner_map_map, Submodule.coe_inner]
  exact formula x y

private theorem convex_region
    (e : Module.Basis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin (k + 1))))
    (n : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (v : EuclideanSpace ℝ (Fin (k + 1))) :
    Convex ℝ ({w : Fin k → ℝ |
    ∃ L : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)),
    ⟪L (e 0), L (e 0)⟫ = 1 ∧
    (∀ i : Fin k, ⟪L (e i.succ), L (e i.succ)⟫ = w i) ∧
    (∀ i, (∀ x, ⟪L (e i), L x⟫ = ⟪L (e i), L (e i)⟫ * ⟪n (e i), x⟫)) ∧
    (∀ x, ⟪L v, L x⟫ = ⟪L v, L v⟫ * ⟪n v, x⟫)}) := by
  rintro w ⟨L, hL, wL, eL, vL⟩ z ⟨M, hM, zM, eM, vM⟩ a b ha hb hab
  obtain ⟨U, hU⟩ := mix L M ha hb hab
  have combine (u : EuclideanSpace ℝ (Fin (k + 1)))
      (l : (∀ x, ⟪L u, L x⟫ = ⟪L u, L u⟫ * ⟪n u, x⟫))
      (m : (∀ x, ⟪M u, M x⟫ = ⟪M u, M u⟫ * ⟪n u, x⟫)) :
      (∀ x, ⟪U u, U x⟫ = ⟪U u, U u⟫ * ⟪n u, x⟫) := by
    intro x
    rw [hU, hU, l x, m x]
    ring
  refine ⟨U, ?_, ?_, fun i => combine _ (eL i) (eM i), combine _ vL vM⟩
  · rw [hU, hL, hM, mul_one, mul_one, hab]
  · intro i
    rw [hU, wL, zM]
    rfl

private theorem common_metric
    (e : Module.Basis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin (k + 1))))
    (n : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (F : Finset (EuclideanSpace ℝ (Fin (k + 1)))) (he : ∀ i, e i ∈ F)
    (small : ∀ S ⊆ F, S.card ≤ k + 1 →
      ∃ L : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)),
        ⟪L (e 0), L (e 0)⟫ = 1 ∧
        (∀ i, (∀ x, ⟪L (e i), L x⟫ = ⟪L (e i), L (e i)⟫ * ⟪n (e i), x⟫)) ∧
        ∀ v ∈ S, (∀ x, ⟪L v, L x⟫ = ⟪L v, L v⟫ * ⟪n v, x⟫)) :
    ∃ L : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)),
      ∀ v ∈ F, (∀ x, ⟪L v, L x⟫ = ⟪L v, L v⟫ * ⟪n v, x⟫) := by
  let region (v : EuclideanSpace ℝ (Fin (k + 1))) : Set (Fin k → ℝ) :=
    {w | ∃ L : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)),
        ⟪L (e 0), L (e 0)⟫ = 1 ∧
        (∀ i : Fin k, ⟪L (e i.succ), L (e i.succ)⟫ = w i) ∧
        (∀ i, (∀ x, ⟪L (e i), L x⟫ = ⟪L (e i), L (e i)⟫ * ⟪n (e i), x⟫)) ∧
        (∀ x, ⟪L v, L x⟫ = ⟪L v, L v⟫ * ⟪n v, x⟫)}
  have local_fit (S : Finset (EuclideanSpace ℝ (Fin (k + 1)))) (hs : S ⊆ F) (hc : S.card ≤ k + 1) :
      (⋂ v ∈ S, region v).Nonempty := by
    obtain ⟨L, hL, el, fit⟩ := small S hs hc
    exact ⟨fun i => ⟪L (e i.succ), L (e i.succ)⟫,
      mem_iInter₂.mpr fun v hv => ⟨L, hL, fun _ => rfl, el, fit v hv⟩⟩
  have joint : (⋂ v ∈ F, region v).Nonempty := by
    by_cases h : F.card ≤ k + 1
    · exact local_fit F (Finset.Subset.refl _) h
    refine Convex.helly_theorem ?_ (fun v _ => convex_region e n v) ?_
    · simpa using (le_of_not_ge h)
    · intro S hs hc
      exact local_fit S hs (by simpa using hc.le)
  obtain ⟨w, hw⟩ := joint
  obtain ⟨L, hL, wL, eL, _⟩ := mem_iInter₂.mp hw _ (he 0)
  refine ⟨L, fun v hv => ?_⟩
  obtain ⟨M, hM, wM, eM, vM⟩ := mem_iInter₂.mp hw v hv
  have lengths (i : Fin (k + 1)) : ⟪L (e i), L (e i)⟫ = ⟪M (e i), M (e i)⟫ := by
    cases i using Fin.cases with
    | zero => rw [hL, hM]
    | succ j => rw [wL, wM]
  have eq (x y : EuclideanSpace ℝ (Fin (k + 1))) : ⟪L x, L y⟫ = ⟪M x, M y⟫ := by
    rw [← e.sum_repr x]
    rw [map_sum, map_sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_left,
      eL i y, eM i y, lengths]
  intro x
  rw [eq, eq, vM x]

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

/-- Choose a lattice with paired facets and a real basis of their translations. -/
def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 5 → ∀ P : Set (EuclideanSpace ℝ (Fin d)), IsParallelohedron P →
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P →
    ¬ (∃ A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      P = A '' {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ 1}) →
    ∃ (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d))
      (F : Finset (EuclideanSpace ℝ (Fin d)))
      (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (e : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      (
      (∀ x, ∃ t ∈ lattice b, x - t ∈ P) ∧
      (∀ t ∈ lattice b, t ≠ 0 → Disjoint ((fun x => t + x) '' interior P) (interior P)) ∧
      (∀ x, x ∈ P ↔ ∀ v ∈ F, 2 * ⟪n v, x - c⟫ ≤ 1) ∧
      (∀ x, c + x ∈ P ↔ c - x ∈ P) ∧
      ∀ v ∈ F, v ∈ lattice b ∧ ⟪n v, v⟫ = 1 ∧
        (∀ u ∈ F, u ≠ v → ⟪n u, v⟫ < 1) ∧
        ∀ x ∈ P, 2 * ⟪n v, x - c⟫ = 1 → x - v ∈ P) ∧ ∀ i, e i ∈ F

/-- A local metric on a basis and at most d more facet translations.
The index i is the choice of unit for squared lengths. -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 5 → ∀ P : Set (EuclideanSpace ℝ (Fin d)), IsParallelohedron P →
    ∀ (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d))
      (F : Finset (EuclideanSpace ℝ (Fin d)))
      (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (e : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      (
      (∀ x, ∃ t ∈ lattice b, x - t ∈ P) ∧
      (∀ t ∈ lattice b, t ≠ 0 → Disjoint ((fun x => t + x) '' interior P) (interior P)) ∧
      (∀ x, x ∈ P ↔ ∀ v ∈ F, 2 * ⟪n v, x - c⟫ ≤ 1) ∧
      (∀ x, c + x ∈ P ↔ c - x ∈ P) ∧
      ∀ v ∈ F, v ∈ lattice b ∧ ⟪n v, v⟫ = 1 ∧
        (∀ u ∈ F, u ≠ v → ⟪n u, v⟫ < 1) ∧
        ∀ x ∈ P, 2 * ⟪n v, x - c⟫ = 1 → x - v ∈ P) → (∀ j, e j ∈ F) →
      ∀ (i : Fin d) (S : Finset (EuclideanSpace ℝ (Fin d))), S ⊆ F → S.card ≤ d →
        ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d), ⟪L (e i), L (e i)⟫ = 1 ∧
          (∀ j, (∀ x, ⟪L (e j), L x⟫ = ⟪L (e j), L (e j)⟫ * ⟪n (e j), x⟫)) ∧
          ∀ v ∈ S, (∀ x, ⟪L v, L x⟫ = ⟪L v, L v⟫ * ⟪n v, x⟫)

theorem main : H1 → H2 → OMA.R_wp_in_parallelohedron_R1_H1_R1.H3 := by
  intro present small d hd hd' _ P hP hi np
  cases d with
  | zero => omega
  | succ k =>
    obtain ⟨b, c, F, n, e, data, he⟩ := present _ hd hd' P hP hi np
    obtain ⟨L, fit⟩ := common_metric e n F he (small _ hd hd' P hP b c F n e data he 0)
    obtain ⟨_, disj, facets, _, contacts⟩ := data
    have test : ∀ x, (∀ z ∈ Submodule.span ℤ (range (b.map L)),
        ‖L (x - c)‖ ≤ ‖L (x - c) - z‖) → x ∈ P := by
      intro x h
      apply (facets x).mpr
      intro v hv
      obtain ⟨mem, unit, _, _⟩ := contacts v hv
      have ne : v ≠ 0 := by
        intro eq
        rw [eq, inner_zero_right] at unit
        exact zero_ne_one unit
      have pos : 0 < ‖L v‖ ^ 2 := by
        exact pow_pos (norm_pos_iff.mpr ((map_ne_zero_iff L L.injective).mpr ne)) 2
      have hmem := (lattice_map b L (L v)).mpr ⟨v, mem, rfl⟩
      have bound := pow_le_pow_left₀ (norm_nonneg _) (h _ hmem) 2
      rw [norm_sub_sq_real, real_inner_comm (L v), fit v hv, real_inner_self_eq_norm_sq] at bound
      apply le_of_mul_le_mul_left _ pos
      linarith
    let A := (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin (k + 1))) (-c)).trans L.toAffineEquiv
    have eval (x : EuclideanSpace ℝ (Fin (k + 1))) : A x = L (x - c) := by
      change L (-c + x) = _
      rw [add_comm (-c) x, sub_eq_add_neg]
    have cv : Convex ℝ P := by
      obtain ⟨S, eq⟩ := hP.1
      rw [eq]
      exact convex_convexHull ℝ _
    refine ⟨A, b.map L, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [eval]
      exact reverse_test L cv ⟨0, hi⟩ disj test x hx
    · intro y hy
      obtain ⟨x, rfl⟩ := A.surjective y
      rw [eval] at hy
      exact ⟨x, test x hy, rfl⟩

end OMA.R_wp_in_parallelohedron_R1_H1_R1_H3_R1
