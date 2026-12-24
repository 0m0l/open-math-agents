import OMAStatements.S_mo_166114
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Diameter minima on the 3-sphere

Source: https://mathoverflow.net/questions/166114
Credit: @romechenko

Each component contains a local minimum. The hemisphere condition is constant
on components, and every hemispherical minimum is a singleton. An origin-
balanced five-point minimum continuously deforms to a regular simplex under
interpolation of Euclidean metrics unless it is already regular. The three
hypotheses concern finiteness and the rigidity of the larger configurations.
-/

namespace OMA.R_mo_166114_R1

open OMA.S_mo_166114 TopologicalSpace Topology Set Metric

open TopologicalSpace Topology Set Metric
open scoped Topology

namespace SphericalDiameterMinima

open OMA.S_mo_166114

private theorem diam_le_add_hausdorff {X : Type*} [MetricSpace X]
    (K L : NonemptyCompacts X) :
    diam (K : Set X) ≤ diam (L : Set X) + 2 * dist K L := by
  have hfin : hausdorffEDist (K : Set X) (L : Set X) ≠ ⊤ :=
    edist_ne_top K L
  have close (x : X) (hx : x ∈ (K : Set X)) : ∃ y ∈ (L : Set X), dist x y ≤ dist K L := by
    obtain ⟨y, hy, hd⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
    refine ⟨y, hy, ?_⟩
    rw [← hd, NonemptyCompacts.dist_eq]
    exact infDist_le_hausdorffDist_of_mem hx hfin
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  obtain ⟨a, ha, hxa⟩ := close x hx
  obtain ⟨b, hb, hyb⟩ := close y hy
  have hab := dist_le_diam_of_mem L.isCompact.isBounded ha hb
  have ht := dist_triangle x a y
  have hs := dist_triangle a b y
  rw [dist_comm b y] at hs
  linarith

theorem continuous_diameter {X : Type*} [MetricSpace X] :
    Continuous (fun K : NonemptyCompacts X => diam (K : Set X)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun K L => ?_).continuous
  rw [Real.dist_eq, abs_le]
  have h₁ := diam_le_add_hausdorff K L
  have h₂ := diam_le_add_hausdorff L K
  rw [dist_comm L K] at h₂
  norm_num
  constructor <;> linarith

theorem continuous_sphericalDiam : Continuous (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) :=
  continuous_diameter.comp continuous_subtype_val

private theorem compactInSphere : CompactSpace ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) := by
  apply isCompact_iff_compactSpace.mp
  exact NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_sphere _ _)

private theorem nonempty_sphere_compacts_homeo :
    Nonempty (NonemptyCompacts (sphere (0 : E) 1) ≃ₜ ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)})) := by
  let toSphereCompacts (K : NonemptyCompacts (sphere (0 : E) 1)) : ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) :=
    ⟨NonemptyCompacts.map Subtype.val continuous_subtype_val K, by
      change Subtype.val '' (K : Set (sphere (0 : E) 1)) ⊆ (sphere (0 : E) 1)
      rintro _ ⟨x, _, rfl⟩
      exact x.property⟩
  have hsurj : Function.Surjective toSphereCompacts := by
    intro K
    have hr : (K.1 : Set E) ⊆ range (Subtype.val : (sphere (0 : E) 1) → E) :=
      fun x hx => ⟨⟨x, K.2 hx⟩, rfl⟩
    obtain ⟨A, hA⟩ := (show K.1 ∈ range (NonemptyCompacts.map
        (Subtype.val : (sphere (0 : E) 1) → E) continuous_subtype_val) from
      by rwa [NonemptyCompacts.range_map IsInducing.subtypeVal])
    exact ⟨A, Subtype.ext hA⟩
  have hemb : IsEmbedding toSphereCompacts := by
    let g : ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) → NonemptyCompacts E := Subtype.val
    have hg : IsEmbedding g := IsEmbedding.subtypeVal
    exact hg.of_comp_iff.mp IsEmbedding.subtypeVal.nonemptyCompacts_map
  exact ⟨hemb.toHomeomorphOfSurjective hsurj⟩

private theorem locallyConnectedInSphere : LocallyConnectedSpace ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) := by
  let _ : LocallyConnectedSpace (sphere (0 : E) 1) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) (sphere (0 : E) 1)
  obtain ⟨e⟩ := nonempty_sphere_compacts_homeo
  exact e.symm.locallyConnectedSpace

private theorem hyperspace_equiv : Nonempty
    (Hyperspace ≃ₜ {L : ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) // (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) L < Real.sqrt (8 / 3)}) := by
  refine ⟨⟨⟨(fun K => ⟨⟨K.1, K.2.1⟩, K.2.2⟩), (fun K => ⟨K.1.1, K.1.2, K.2⟩), fun _ => rfl, fun _ => rfl⟩, ?_, ?_⟩⟩
  · exact (continuous_subtype_val.subtype_mk _).subtype_mk _
  · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem locallyConnectedHyperspace : LocallyConnectedSpace Hyperspace := by
  let _ := locallyConnectedInSphere
  have hs : IsOpen {L : ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) | (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) L < Real.sqrt (8/3)} :=
    isOpen_lt continuous_sphericalDiam continuous_const
  let _ : LocallyConnectedSpace {L : ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) // (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) L < Real.sqrt (8/3)} :=
    hs.locallyConnectedSpace
  exact (Classical.choice hyperspace_equiv).locallyConnectedSpace

set_option maxHeartbeats 1200000 in
/-- A connected component attains its least diameter, even though the cutoff is strict. -/
theorem exists_component_minimum (K : Hyperspace) :
    ∃ L ∈ connectedComponent K, IsMinOn diameter (connectedComponent K) L := by
  let _ := compactInSphere
  let aboveCut (K : Hyperspace) : ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) := ⟨K.1, K.2.1⟩
  have aboveCut_inducing : IsInducing aboveCut := by
    let g : ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) → NonemptyCompacts E := Subtype.val
    have hg : IsInducing g := IsInducing.subtypeVal
    exact hg.of_comp_iff.mp IsInducing.subtypeVal
  let C := connectedComponent K
  let S := closure (aboveCut '' C)
  have hK : aboveCut K ∈ S := subset_closure ⟨K, mem_connectedComponent, rfl⟩
  obtain ⟨L, hL, hmin⟩ := isClosed_closure.isCompact.exists_isMinOn
    (show S.Nonempty from ⟨_, hK⟩) continuous_sphericalDiam.continuousOn
  have hLK : (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) L ≤ (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) (aboveCut K) := hmin hK
  have hKcut : (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) (aboveCut K) < Real.sqrt (8/3) := K.2.2
  have hLt : (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) L < Real.sqrt (8/3) := hLK.trans_lt hKcut
  let L' : Hyperspace := ⟨L.1, L.2, hLt⟩
  have hL' : L' ∈ C := by
    have hclosed : IsClosed C := isClosed_connectedComponent
    have heq := aboveCut_inducing.closure_eq_preimage_closure_image C
    rw [hclosed.closure_eq] at heq
    rw [heq]
    exact hL
  refine ⟨L', hL', fun M hM => ?_⟩
  have hMS : aboveCut M ∈ S := subset_closure ⟨M, hM, rfl⟩
  have hc : (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) L ≤ (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) (aboveCut M) := hmin hMS
  exact hc

theorem local_minimum_exists (K : Hyperspace) :
    ∃ L ∈ connectedComponent K, IsLocalMin diameter L := by
  let _ := locallyConnectedHyperspace
  obtain ⟨L, hL, hmin⟩ := exists_component_minimum K
  exact ⟨L, hL, hmin.isLocalMin (isOpen_connectedComponent.mem_nhds hL)⟩

end SphericalDiameterMinima

namespace SphericalDiameterMinima

open OMA.S_mo_166114 NormedSpace

private theorem normalized_dist_identity {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    dist x y ^ 2 = (‖x‖ - ‖y‖)^2 + ‖x‖ * ‖y‖ * dist (NormedSpace.normalize x) (NormedSpace.normalize y) ^ 2 := by
  have h₁ := norm_normalize hx
  have h₂ := norm_normalize hy
  simp only [dist_eq_norm, norm_sub_sq_real, h₁, h₂]
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  simp only [NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right]
  field_simp
  ring

private theorem normalized_dist_mul_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {x y : X} {r : ℝ} (hr : 0 < r) (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    r * dist (NormedSpace.normalize x) (NormedSpace.normalize y) ≤ dist x y := by
  have hxn : x ≠ 0 := norm_pos_iff.mp (hr.trans_le hx)
  have hyn : y ≠ 0 := norm_pos_iff.mp (hr.trans_le hy)
  have h := normalized_dist_identity hxn hyn
  have hrxy : r * r ≤ ‖x‖ * ‖y‖ := mul_le_mul hx hy hr.le (norm_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hrxy (sq_nonneg (dist (NormedSpace.normalize x) (NormedSpace.normalize y)))
  have hleft : 0 ≤ r * dist (NormedSpace.normalize x) (NormedSpace.normalize y) := mul_nonneg hr.le dist_nonneg
  have hsq : (r * dist (NormedSpace.normalize x) (NormedSpace.normalize y))^2 ≤ (dist x y)^2 := by
    rw [mul_pow, pow_two r]
    linarith [sq_nonneg (‖x‖ - ‖y‖)]
  nlinarith only [hsq, hleft, dist_nonneg (x := x) (y := y)]

set_option maxHeartbeats 2000000 in
/-- A local minimum contained in a closed hemisphere is a singleton.
Translating toward the pole and radially projecting back shrinks every
chord uniformly, and the perturbation converges in Hausdorff distance. -/
theorem hemisphere_minimum_diameter_zero {K : Hyperspace}
    (hmin : IsLocalMin diameter K) {u : E}
    (hu : ‖u‖ = 1) (hhemi : ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ x u) :
    diameter K = 0 := by
  by_contra h0
  have hpos : 0 < diameter K := lt_of_le_of_ne diam_nonneg (Ne.symm h0)
  have hN : {L : Hyperspace | diameter K ≤ diameter L} ∈ 𝓝 K := hmin
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hN
  let t : ℝ := ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  let r := Real.sqrt (1 + t^2)
  have hr_sq : r^2 = 1+t^2 := Real.sq_sqrt (by positivity)
  have hr : 1 < r := by
    have hn := Real.sqrt_nonneg (1+t^2)
    dsimp [r]
    exact (Real.lt_sqrt (by norm_num)).2 (by nlinarith [sq_pos_of_pos ht])
  have radii (x : E) (hx : x ∈ (K.1 : Set E)) : r ≤ ‖x + t • u‖ := by
    have hnorm : ‖x‖ = 1 := by simpa [dist_zero_right] using K.2.1 hx
    have hsum : ‖x + t • u‖ ^ 2 = 1 + 2 * t * inner ℝ x u + t^2 := by
      rw [norm_add_sq_real, hnorm, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hu]
      ring
    have hnon : 0 ≤ 2 * t * inner ℝ x u :=
      mul_nonneg (by positivity) (hhemi x hx)
    nlinarith only [hsum, hnon, hr_sq, hr, norm_nonneg (x+t • u)]
  let f : E → E := fun x => NormedSpace.normalize (x + t • u)
  have hne (x : E) (hx : x ∈ (K.1 : Set E)) : x + t • u ≠ 0 :=
    norm_pos_iff.mp ((zero_lt_one.trans hr).trans_le (radii x hx))
  have cf : ContinuousOn f (K.1 : Set E) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    unfold f NormedSpace.normalize
    have hcont : Continuous (fun y : E => y + t • u) := continuous_id.add continuous_const
    exact (hcont.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr (hne x hx))).smul hcont.continuousAt
  let L : NonemptyCompacts E := ⟨⟨f '' (K.1 : Set E), K.1.isCompact.image_of_continuousOn cf⟩, K.1.nonempty.image _⟩
  have hfit : (L : Set E) ⊆ (sphere (0 : E) 1) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_sphere, dist_zero_right]
    exact norm_normalize (hne x hx)
  have shrink : diam (L : Set E) ≤ diameter K / r := by
    apply diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h := normalized_dist_mul_le (zero_lt_one.trans hr) (radii x hx) (radii y hy)
    have htxy : dist (x + t • u) (y + t • u) = dist x y := dist_add_right _ _ _
    apply (le_div_iff₀ (zero_lt_one.trans hr)).2
    rw [mul_comm]
    exact (h.trans_eq htxy).trans (dist_le_diam_of_mem K.1.isCompact.isBounded hx hy)
  have hlt : diam (L : Set E) < diameter K :=
    shrink.trans_lt ((div_lt_iff₀ (zero_lt_one.trans hr)).2 (by nlinarith only [hpos, hr]))
  let L' : Hyperspace := ⟨L, hfit, hlt.trans K.2.2⟩
  have close (x : E) (hx : x ∈ (K.1 : Set E)) : dist (f x) x ≤ t := by
    have hnorm : ‖x‖ = 1 := by simpa [dist_zero_right] using K.2.1 hx
    have h := normalized_dist_mul_le (r := 1) (by norm_num)
      (hr.le.trans (radii x hx)) hnorm.ge
    simp only [one_mul, normalize_eq_self_of_norm_eq_one hnorm] at h
    convert h using 1
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hu, mul_one]
  have hclose : dist L' K ≤ t := by
    change dist L K.1 ≤ t
    rw [NonemptyCompacts.dist_eq]
    apply hausdorffDist_le_of_mem_dist ht.le
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, close x hx⟩
    · intro x hx
      refine ⟨f x, ⟨x, hx, rfl⟩, ?_⟩
      rw [dist_comm]
      exact close x hx
  have hB : L' ∈ ball K ε := hclose.trans_lt (by dsimp [t]; linarith)
  exact (not_le_of_gt hlt) (hball hB)

end SphericalDiameterMinima

namespace SphericalDiameterMinima

open OMA.S_mo_166114 Finset

private theorem affine_card_le_five {ι : Type*} [Fintype ι] {z : ι → E}
    (hi : AffineIndependent ℝ z) : Fintype.card ι ≤ 5 := by
  have hf : Module.finrank ℝ E = 4 := by simp
  exact hi.card_le_finrank_succ.trans
    (Nat.add_le_add_right ((Submodule.finrank_le _).trans_eq hf) 1)

set_option maxHeartbeats 1200000 in
private theorem compact_convexHull {S : Set E} (hS : IsCompact S) (hne : S.Nonempty) :
    IsCompact (convexHull ℝ S) := by
  classical
  let P := stdSimplex ℝ (Fin 5) ×ˢ (Set.pi Set.univ (fun _ : Fin 5 => S))
  let f : ((Fin 5 → ℝ) × (Fin 5 → E)) → E := fun t => ∑ i, t.1 i • t.2 i
  have hP : IsCompact P := (isCompact_stdSimplex ℝ _).prod (isCompact_univ_pi fun _ => hS)
  have hf : Continuous f := continuous_finsetSum _ (fun i _ => by fun_prop)
  have heq : f '' P = convexHull ℝ S := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨w,z⟩, ⟨hw,hz⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2
        (fun i => hz i (Set.mem_univ _)) rfl
    · intro x hx
      obtain ⟨ι, instances, z, w, hz, hi, hw, hs, hsum⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      obtain ⟨p, hp⟩ := hne
      let e : ι ↪ Fin 5 := (Fintype.equivFin ι).toEmbedding.trans
        (Fin.castLEEmb (affine_card_le_five hi))
      let W : Fin 5 → ℝ := Function.extend e w 0
      let Z : Fin 5 → E := Function.extend e z (fun _ => p)
      have hW (i : ι) : W (e i) = w i := Function.Injective.extend_apply e.injective _ _ _
      have hZ (i : ι) : Z (e i) = z i := Function.Injective.extend_apply e.injective _ _ _
      have hW0 (i : Fin 5) (hn : i ∉ range e) : W i = 0 :=
        Function.extend_apply' _ _ _ hn
      have hZ0 (i : Fin 5) (hn : i ∉ range e) : Z i = p :=
        Function.extend_apply' _ _ _ hn
      have sum_extend {M : Type} [AddCommMonoid M]
          {g : Fin 5 → M} (h0 : ∀ i ∉ range e, g i = 0) :
          ∑ i, g i = ∑ i, g (e i) := by
        rw [← sum_map]
        symm
        apply sum_subset (subset_univ _)
        intro i _ hn
        exact h0 i (by simpa [Finset.mem_map] using hn)
      refine ⟨(W,Z), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro i
        by_cases h : i ∈ range e
        · obtain ⟨j, rfl⟩ := h
          simpa [hW] using (hw j).le
        · simp [hW0 i h]
      · change ∑ i, W i = 1
        rw [sum_extend hW0]
        simpa only [hW] using hs
      · intro i _
        change Z i ∈ S
        by_cases h : i ∈ range e
        · obtain ⟨j,rfl⟩ := h
          rw [hZ]
          exact hz ⟨j,rfl⟩
        · rw [hZ0 i h]
          exact hp
      · change ∑ i, W i • Z i = x
        rw [sum_extend (g := fun i => W i • Z i) (fun i h => by simp [hW0 i h])]
        simpa only [hW, hZ] using hsum
  rw [← heq]
  exact hP.image hf

private theorem configuration_inner_gt_cutoff {K : Hyperspace} {x y : E}
    (hx : x ∈ (K.1 : Set E)) (hy : y ∈ (K.1 : Set E)) :
    -(1/3 : ℝ) < inner ℝ x y := by
  have hdist : dist x y < Real.sqrt (8/3) :=
    (dist_le_diam_of_mem K.1.isCompact.isBounded hx hy).trans_lt K.2.2
  have hdsq : dist x y ^ 2 < 8/3 := (Real.lt_sqrt (by positivity)).mp hdist
  have hi1 : ‖x‖ = 1 := by simpa [dist_zero_right] using K.2.1 hx
  have hj1 : ‖y‖ = 1 := by simpa [dist_zero_right] using K.2.1 hy
  rw [dist_eq_norm, norm_sub_sq_real, hi1, hj1] at hdsq
  linarith

private theorem not_card_le_four_of_balance {K : Hyperspace} {ι : Type*} [Fintype ι]
    {z : ι → E} {w : ι → ℝ} (hzK : ∀ i, z i ∈ (K.1 : Set E))
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hsum : ∑ i, w i • z i = 0) :
    ¬ Fintype.card ι ≤ 4 := by
  classical
  intro hn
  have hwi (i : ι) : w i < 1 / 4 := by
    let T := (univ : Finset ι).erase i
    have hwT : ∑ j ∈ T, w j = 1 - w i := by
      have h := sum_erase_add (s := (univ : Finset ι)) w (mem_univ i)
      change ∑ j ∈ T, w j + w i = ∑ j, w j at h
      rw [hs] at h
      linarith
    have hsum_i : ∑ j, w j * inner ℝ (z i) (z j) = 0 := by
      have q := congrArg (innerSL ℝ (z i)) hsum
      simpa [map_sum, map_smul] using q
    have hnorm : ‖z i‖ = 1 := by simpa [dist_zero_right] using K.2.1 (hzK i)
    have hcontact : ∑ j ∈ T, w j * inner ℝ (z i) (z j) = -w i := by
      have h := sum_erase_add (s := (univ : Finset ι))
        (fun j => w j * inner ℝ (z i) (z j)) (mem_univ i)
      change (∑ j ∈ T, w j * inner ℝ (z i) (z j)) + w i * inner ℝ (z i) (z i) =
        ∑ j, w j * inner ℝ (z i) (z j) at h
      rw [hsum_i, real_inner_self_eq_norm_sq, hnorm] at h
      linarith
    have hT : T.Nonempty := by
      by_contra! hempty
      have hT0 : T = ∅ := hempty
      rw [hT0, sum_empty] at hcontact
      linarith [hw i]
    have hb : ∑ j ∈ T, w j * (-(1/3 : ℝ)) <
        ∑ j ∈ T, w j * inner ℝ (z i) (z j) :=
      sum_lt_sum_of_nonempty hT (fun j _ => mul_lt_mul_of_pos_left (configuration_inner_gt_cutoff (hzK i) (hzK j)) (hw j))
    rw [← sum_mul, hwT, hcontact] at hb
    linarith
  have huniv : (univ : Finset ι).Nonempty := by
    by_contra! hempty
    have heq := hempty
    rw [heq, sum_empty] at hs
    norm_num at hs
  have hb := sum_lt_sum_of_nonempty huniv (fun i _ => hwi i)
  rw [hs] at hb
  simp only [sum_const, card_univ, nsmul_eq_mul] at hb
  have hn' : (Fintype.card ι : ℝ) ≤ 4 := by exact_mod_cast hn
  linarith

set_option maxHeartbeats 1600000 in
private theorem zero_not_convexHull_of_closed_hemisphere {K : Hyperspace} {u : E}
    (hu : ‖u‖ = 1) (hhemi : ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ u x) :
    0 ∉ convexHull ℝ (K.1 : Set E) := by
  classical
  intro h
  obtain ⟨ι, instances, z, w, hz, hi, hw, hs, hsum⟩ := eq_pos_convex_span_of_mem_convexHull h
  have hzK (i : ι) : z i ∈ (K.1 : Set E) := hz ⟨i,rfl⟩
  let l : E →ₗ[ℝ] ℝ := (innerSL ℝ u).toLinearMap
  have horthsum : ∑ j, w j * inner ℝ u (z j) = 0 := by
    have q := congrArg l hsum
    simpa [l, map_sum, map_smul] using q
  have horth (i : ι) : inner ℝ u (z i) = 0 := by
    have hle : w i * inner ℝ u (z i) ≤ ∑ j, w j * inner ℝ u (z j) :=
      single_le_sum (fun j _ => mul_nonneg (hw j).le (hhemi _ (hzK j))) (mem_univ i)
    rw [horthsum] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_right hle (hw i)) (hhemi _ (hzK i))
  have hn : Fintype.card ι ≤ 4 := by
    have h5 := affine_card_le_five hi
    by_contra! hgt
    have heq : Fintype.card ι = Module.finrank ℝ E + 1 := by
      have hf : Module.finrank ℝ E = 4 := by simp
      rw [hf]
      omega
    have htop := (hi.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 heq
    have hle : affineSpan ℝ (range z) ≤ l.ker.toAffineSubspace :=
      affineSpan_le.mpr (range_subset_iff.mpr fun i => horth i)
    rw [htop] at hle
    have hu0 : l u = 0 := hle (show u ∈ (⊤ : AffineSubspace ℝ E) by simp)
    have huu : inner ℝ u u = 1 := by
      rw [real_inner_self_eq_norm_sq, hu]
      norm_num
    exact one_ne_zero (huu.symm.trans hu0)
  exact not_card_le_four_of_balance hzK hw hs hsum hn

private theorem strict_hemisphere_of_zero_not_convexHull {K : Hyperspace}
    (hzero : 0 ∉ convexHull ℝ (K.1 : Set E)) :
    ∃ (v : E) (c : ℝ), 0 < c ∧ ‖v‖ = 1 ∧ ∀ x ∈ (K.1 : Set E), c ≤ inner ℝ v x := by
  have hclosed := (compact_convexHull K.1.isCompact K.1.nonempty).isClosed
  obtain ⟨f, b, hb0, hb⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (K.1 : Set E)) hclosed hzero
  let y : E := (InnerProductSpace.toDual ℝ E).symm f
  have hb' : 0 < b := by simpa using hb0
  have hy (x : E) : inner ℝ y x = f x := InnerProductSpace.toDual_symm_apply
  have hpos (x : E) (hx : x ∈ (K.1 : Set E)) : b < inner ℝ y x := by
    rw [hy]
    exact hb x (subset_convexHull ℝ _ hx)
  have hyn : y ≠ 0 := by
    obtain ⟨x, hx⟩ := K.1.nonempty
    intro he
    have h := hpos x hx
    rw [he, inner_zero_left] at h
    exact (not_lt_of_ge hb'.le) h
  have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hyn
  refine ⟨NormedSpace.normalize y, b / ‖y‖, div_pos hb' hnorm, NormedSpace.norm_normalize hyn, ?_⟩
  intro x hx
  rw [NormedSpace.normalize, real_inner_smul_left, inv_mul_eq_div]
  exact (div_lt_div_of_pos_right (hpos x hx) hnorm).le

/-- The strict tetrahedral cutoff rules out a genuine equatorial boundary:
a configuration in a closed hemisphere automatically lies in an open one. -/
theorem exists_strict_linear_hemisphere {K : Hyperspace} {u : E}
    (hu : ‖u‖ = 1) (hhemi : ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ u x) :
    ∃ (v : E) (c : ℝ), 0 < c ∧ ‖v‖ = 1 ∧ ∀ x ∈ (K.1 : Set E), c ≤ inner ℝ v x :=
  strict_hemisphere_of_zero_not_convexHull (zero_not_convexHull_of_closed_hemisphere hu hhemi)

theorem exists_balanced_five {K : Hyperspace} (hK : ¬ (fun K : Hyperspace =>
    ∃ u : (sphere (0 : E) 1), ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) K) :
    ∃ (z : Fin 5 → E) (w : Fin 5 → ℝ), AffineIndependent ℝ z ∧
      (∀ i, z i ∈ (K.1 : Set E)) ∧ (∀ i, 0 < w i) ∧
      (∑ i, w i = 1) ∧ ∑ i, w i • z i = 0 := by
  classical
  have hzero : 0 ∈ convexHull ℝ (K.1 : Set E) := by
    by_contra hn
    obtain ⟨v,c,hc,hv,hm⟩ := strict_hemisphere_of_zero_not_convexHull (K := K) hn
    exact hK ⟨⟨v, by simpa [dist_zero_right] using hv⟩,
      fun x hx => hc.le.trans (hm x hx)⟩
  obtain ⟨ι, instances, z, w, hz, hi, hw, hs, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hzero
  have hzK (i : ι) : z i ∈ (K.1 : Set E) := hz ⟨i,rfl⟩
  have hcard : Fintype.card ι = 5 := by
    have hp := affine_card_le_five hi
    have hn := not_card_le_four_of_balance hzK hw hs hsum
    omega
  let e : Fin 5 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨z ∘ e, w ∘ e, hi.comp_embedding e.toEmbedding, fun i => hzK _, fun i => hw _, ?_, ?_⟩
  · exact (e.sum_comp w).trans hs
  · exact (e.sum_comp (fun i => w i • z i)).trans hsum

private theorem close_configuration_point {K L : Hyperspace} {x : E} {r : ℝ}
    (hx : x ∈ (K.1 : Set E)) (hKL : dist K L < r) :
    ∃ y ∈ (L.1 : Set E), dist x y < r := by
  have hdist : hausdorffDist (K.1 : Set E) (L.1 : Set E) < r := by
    rw [← NonemptyCompacts.dist_eq]
    exact hKL
  exact exists_dist_lt_of_hausdorffDist_lt hx hdist (edist_ne_top K.1 L.1)

private theorem sphere_norm {x : E} (h : x ∈ (sphere (0 : E) 1)) : ‖x‖ = 1 := by
  simpa [dist_zero_right] using h

private theorem inner_variation {u v x y : E} (hu : ‖u‖ = 1) (hy : ‖y‖ = 1) :
    inner ℝ u x - inner ℝ v y ≤ dist x y + dist u v := by
  have hx := real_inner_le_norm u (x - y)
  have hv := real_inner_le_norm (u - v) y
  rw [inner_sub_right, hu, one_mul, ← dist_eq_norm] at hx
  rw [inner_sub_left, hy, mul_one, ← dist_eq_norm] at hv
  linarith

private theorem hemisphere_incidence_closed :
    IsClosed {s : Hyperspace × (sphere (0 : E) 1) | ∀ x ∈ (s.1.1 : Set E), 0 ≤ inner ℝ (s.2 : E) x} := by
  rw [← isOpen_compl_iff]
  apply Metric.isOpen_iff.mpr
  rintro ⟨K,u⟩ h
  change ¬ (∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) at h
  push Not at h
  rcases h with ⟨x,hx,hxu⟩
  let r := -inner ℝ (u : E) x / 2
  refine ⟨r, by dsimp [r]; linarith, ?_⟩
  rintro ⟨L,v⟩ hv
  have hd : dist L K < r ∧ dist v u < r := by
    simpa only [mem_ball, Prod.dist_eq, max_lt_iff] using hv
  obtain ⟨y,hy,hxy⟩ := close_configuration_point hx (dist_comm L K ▸ hd.1)
  have hb := inner_variation (sphere_norm v.property) (sphere_norm (K.2.1 hx))
    (x := y) (v := (u : E))
  have hdvu : dist (v : E) (u : E) < r := hd.2
  rw [dist_comm y x] at hb
  change ¬ (∀ z ∈ (L.1 : Set E), 0 ≤ inner ℝ (v : E) z)
  intro hL
  have h0 := hL y hy
  dsimp [r] at hdvu hxy
  linarith

theorem isClopen_hemispherical : IsClopen {K : Hyperspace | (fun K : Hyperspace =>
    ∃ u : (sphere (0 : E) 1), ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) K} := by
  constructor
  · let _ : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have heq : {K : Hyperspace | (fun K : Hyperspace =>
    ∃ u : (sphere (0 : E) 1), ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) K} = Prod.fst ''
        {s : Hyperspace × (sphere (0 : E) 1) | ∀ x ∈ (s.1.1 : Set E), 0 ≤ inner ℝ (s.2 : E) x} := by
      ext K
      constructor
      · rintro ⟨u,hu⟩
        exact ⟨(K,u),hu,rfl⟩
      · rintro ⟨⟨_,u⟩,hu,rfl⟩
        exact ⟨u,hu⟩
    rw [heq]
    exact isClosedMap_fst_of_compactSpace _ hemisphere_incidence_closed
  · apply Metric.isOpen_iff.mpr
    rintro K ⟨u,hu⟩
    obtain ⟨v,c,hc,hv,hm⟩ := exists_strict_linear_hemisphere (sphere_norm u.property) hu
    refine ⟨c, hc, ?_⟩
    intro L hL
    refine ⟨⟨v, by simpa [dist_zero_right] using hv⟩, ?_⟩
    intro y hy
    obtain ⟨x,hx,hd⟩ := close_configuration_point hy (show dist L K < c from hL)
    have hb := inner_variation hv (sphere_norm (L.2.1 hy)) (x := x) (v := v)
    simp only [dist_self, add_zero] at hb
    rw [dist_comm x y] at hb
    have hmin := hm x hx
    linarith

private theorem singleton_of_zero_diameter {K : Hyperspace} (h : diameter K = 0) :
    ∃ x ∈ (sphere (0 : E) 1), (K.1 : Set E) = {x} := by
  obtain ⟨x,hx⟩ := K.1.nonempty
  refine ⟨x, K.2.1 hx, subset_antisymm ?_ (singleton_subset_iff.mpr hx)⟩
  intro y hy
  have hdist := dist_le_diam_of_mem K.1.isCompact.isBounded hy hx
  change dist y x ≤ diameter K at hdist
  rw [h] at hdist
  exact mem_singleton_iff.mpr (dist_le_zero.mp hdist)

theorem congruent_hemisphere_minima {K L M : Hyperspace} (hK : (fun K : Hyperspace =>
    ∃ u : (sphere (0 : E) 1), ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) K)
    (hL : L ∈ connectedComponent K) (hM : M ∈ connectedComponent K)
    (mL : IsLocalMin diameter L) (mM : IsLocalMin diameter M) : Congruent L M := by
  have hsub := isClopen_hemispherical.connectedComponent_subset
    (show K ∈ {K : Hyperspace | (fun K : Hyperspace =>
    ∃ u : (sphere (0 : E) 1), ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) K} from hK)
  obtain ⟨u,hu⟩ := show (fun K : Hyperspace =>
    ∃ u : (sphere (0 : E) 1), ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) L from hsub hL
  obtain ⟨v,hv⟩ := show (fun K : Hyperspace =>
    ∃ u : (sphere (0 : E) 1), ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) M from hsub hM
  obtain ⟨x,hx,hxs⟩ := singleton_of_zero_diameter
    (hemisphere_minimum_diameter_zero mL (sphere_norm u.property)
      (fun z hz => by rw [real_inner_comm]; exact hu z hz))
  obtain ⟨y,hy,hys⟩ := singleton_of_zero_diameter
    (hemisphere_minimum_diameter_zero mM (sphere_norm v.property)
      (fun z hz => by rw [real_inner_comm]; exact hv z hz))
  refine ⟨(ℝ ∙ (x - y))ᗮ.reflection, ?_⟩
  rw [hxs, hys, Set.image_singleton, Submodule.reflection_sub ((sphere_norm hx).trans (sphere_norm hy).symm)]


end SphericalDiameterMinima


open Finset Real Set WithLp

namespace DiameterMetricInterpolation


/-- Realize the straight-line interpolation of the Euclidean metric and the pullback
metric of `A` on the same real inner product space. -/
theorem exists_interpolating_metric (A : E →ₗ[ℝ] E) :
    ∃ F : ℝ → E → E, (∀ x, Continuous fun t => F t x) ∧ (∀ x, F 0 x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y,
        inner ℝ (F t x) (F t y) = (1 - t) * inner ℝ x y + t * inner ℝ (A x) (A y) := by
  let G := LinearMap.adjoint A ∘ₗ A
  have hG : G.IsSymmetric := A.isSymmetric_adjoint_comp_self
  have hdim : Module.finrank ℝ E = 4 := by simp
  let b := hG.eigenvectorBasis hdim
  let eig := hG.eigenvalues hdim
  have hinner (x y : E) : inner ℝ x y = ∑ j : Fin 4, b.repr x j * b.repr y j := by
    calc
      inner ℝ x y = inner ℝ (b.repr x) (b.repr y) := (b.repr.inner_map_map x y).symm
      _ = _ := by
        rw [PiLp.inner_apply]
        simp [mul_comm]
  have hcoord (x : E) (j : Fin 4) : b.repr (G x) j = eig j * b.repr x j :=
    hG.eigenvectorBasis_apply_self_apply hdim x j
  have hgram (x y : E) : inner ℝ x (G y) = inner ℝ (A x) (A y) :=
    A.adjoint_inner_right x (A y)
  have heig (j : Fin 4) : 0 ≤ eig j := by
    have hv : G (b j) = eig j • b j := hG.apply_eigenvectorBasis hdim j
    have hnorm : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
    have q := hgram (b j) (b j)
    rw [hv, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm] at q
    rw [real_inner_self_eq_norm_sq] at q
    nlinarith
  let D (t : ℝ) (j : Fin 4) := Real.sqrt (1 - t + t * eig j)
  let F (t : ℝ) (x : E) : E := b.repr.symm (WithLp.toLp 2 fun j => D t j * b.repr x j)
  have hr (t : ℝ) (x : E) (j : Fin 4) : b.repr (F t x) j = D t j * b.repr x j := by
    simp [F]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x
    have hc : Continuous (fun t : ℝ => (fun j : Fin 4 => D t j * b.repr x j)) := by
      apply continuous_pi
      intro i
      dsimp [D]
      fun_prop
    exact b.repr.symm.continuous.comp ((@PiLp.continuous_toLp 2 (Fin 4) (fun _ => ℝ) _).comp hc)
  · intro x
    apply b.repr.injective
    ext j
    rw [hr]
    simp [D]
  · intro t ht x y
    rw [← hgram, hinner (F t x) (F t y), hinner x y, hinner x (G y)]
    simp only [hr,hcoord]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hD : D t i ^ 2 = 1 - t + t * eig i := Real.sq_sqrt (by
      have := mul_nonneg ht.1 (heig i)
      linarith [ht.2])
    calc
      _ = D t i ^ 2 * (b.repr x i * b.repr y i) := by ring
      _ = _ := by rw [hD]; ring

/-- If the two metrics have normalized products at least `c < 0`,
and the second is strict, every positive mixture below one is strict. -/
theorem normalized_gram_lower {t c a b d e x y : ℝ}
    (ht : 0 < t) (ht' : t < 1) (hc : c ≤ 0)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (hx : c*(a*b) ≤ x) (hy : c*(d*e) < y) :
    c * (Real.sqrt ((1-t)*a^2+t*d^2) * Real.sqrt ((1-t)*b^2+t*e^2)) < (1-t)*x+t*y := by
  have hc0 : 0 ≤ 1-t := by linarith
  have hu : 0 ≤ (1-t)*a^2+t*d^2 := by positivity
  have hv : 0 ≤ (1-t)*b^2+t*e^2 := by positivity
  have hC : ((1-t)*(a*b)+t*(d*e))^2 ≤ ((1-t)*a^2+t*d^2)*((1-t)*b^2+t*e^2) := by
    have h := mul_nonneg (mul_nonneg hc0 ht.le) (sq_nonneg (a*e-b*d))
    nlinarith only [h]
  have hN : (1-t)*(a*b)+t*(d*e) ≤
      Real.sqrt ((1-t)*a^2+t*d^2) * Real.sqrt ((1-t)*b^2+t*e^2) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rwa [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
  have h₁ := mul_le_mul_of_nonpos_left hN hc
  have h₂ := mul_le_mul_of_nonneg_left hx hc0
  have h₃ := mul_lt_mul_of_pos_left hy ht
  nlinarith only [h₁,h₂,h₃]

/-- A regular unit frame in Euclidean four-space, with barycenter zero. -/
private theorem regular_unit_frame_exists :
    ∃ u : Fin 5 → E,
      (∀ i j, inner ℝ (u i) (u j) = if i = j then 1 else -(1/4)) ∧
      (∀ i, ‖u i‖ = 1) ∧ ∑ i, u i = 0 := by
  let u (i : Fin 5) : E :=
    let c := Real.sqrt 5 / 4
    WithLp.toLp 2 ((![![0, 0, 0, 1], ![c, c, c, -1/4], ![c, -c, -c, -1/4],
      ![-c, c, -c, -1/4], ![-c, -c, c, -1/4]] : Fin 5 → Fin 4 → ℝ) i)
  have hg (i j : Fin 5) : inner ℝ (u i) (u j) = if i = j then 1 else -(1/4) := by
    have h : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [PiLp.inner_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [u, Fin.sum_univ_succ] <;> nlinarith only [h]
  refine ⟨u,hg,fun i => ?_,?_⟩
  · have h := hg i i
    rw [if_pos rfl, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (u i)]
  · ext j
    fin_cases j
    all_goals simp [u, Fin.sum_univ_succ]
    all_goals try ring

/-- Map an origin-balanced weighted affine basis to a prescribed zero-sum frame. -/
private theorem exists_frame_map {x u : Fin 5 → E} (hx : AffineIndependent ℝ x)
    {w : Fin 5 → ℝ} (hw : ∀ i, 0 < w i) (ht : ∑ i, w i = 1)
    (hbar : ∑ i, w i • x i = 0) (hu : ∑ i, u i = 0) :
    ∃ A : E →ₗ[ℝ] E, ∀ i, A (w i • x i) = u i := by
  have htop : affineSpan ℝ (range x) = ⊤ :=
    hx.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
  let b : AffineBasis (Fin 5) ℝ E := ⟨x,hx,htop⟩
  have hb : (univ : Finset (Fin 5)).affineCombination ℝ b w = 0 := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ ht]
    exact hbar
  have coord0 (i : Fin 5) : b.coord i 0 = w i := by
    rw [← hb]
    exact b.coord_apply_combination_of_mem (mem_univ i) ht
  let A : E →ₗ[ℝ] E := ∑ i : Fin 5,
    ((b.coord i).linear).smulRight ((w i)⁻¹ • u i)
  refine ⟨A, ?_⟩
  intro j
  have hj (i : Fin 5) : (b.coord i).linear (x j) = (if i = j then 1 else 0) - w i := by
    have h := (b.coord i).linearMap_vsub (b j) 0
    rw [b.coord_apply, coord0] at h
    have hbj : b j = x j := rfl
    simpa only [hbj, vsub_eq_sub, sub_zero] using h
  have hsum : A (x j) = (w j)⁻¹ • u j := by
    simp only [A, LinearMap.sum_apply, LinearMap.smulRight_apply, hj, sub_smul,
      sum_sub_distrib]
    have hregular : ∑ i : Fin 5, w i • (w i)⁻¹ • u i = 0 := by
      simpa only [smul_smul, mul_inv_cancel₀ (ne_of_gt (hw _)), one_smul] using hu
    rw [hregular, sub_zero]
    classical
    simp [ite_smul]
  rw [map_smul, hsum, smul_smul, mul_inv_cancel₀ (ne_of_gt (hw j)), one_smul]

/-- A normalized affine basis can be improved continuously unless its
least scalar product is already at least the regular simplex value. -/
theorem deform_balanced_five {x : Fin 5 → E} (hx : AffineIndependent ℝ x)
    (hn : ∀ i, ‖x i‖ = 1) {w : Fin 5 → ℝ} (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) (hbar : ∑ i, w i • x i = 0)
    {c : ℝ} (hc : c < -(1/4))
    (hmin : ∀ i j, i ≠ j → c ≤ inner ℝ (x i) (x j)) :
    ∃ z : ℝ → Fin 5 → E, (∀ i, ContinuousAt (fun t => z t i) 0) ∧
      z 0 = x ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
        (∀ i, ‖z t i‖ = 1) ∧ ∀ i j, i ≠ j → c < inner ℝ (z t i) (z t j) := by
  obtain ⟨u,gu,nu,su⟩ := regular_unit_frame_exists
  obtain ⟨A, hA⟩ := exists_frame_map hx hw hs hbar su
  obtain ⟨F, hF, hF0, hgram⟩ := exists_interpolating_metric A
  let v (i : Fin 5) := w i • x i
  let z (t : ℝ) (i : Fin 5) := NormedSpace.normalize (F t (v i))
  have hv (i : Fin 5) : ‖v i‖ = w i := by
    simp [v, norm_smul, abs_of_pos (hw i), hn]
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i
    have hk : ‖F 0 (v i)‖ ≠ 0 := by rw [hF0,hv]; exact (hw i).ne'
    exact ((hF _).continuousAt.norm.inv₀ hk).smul (hF _).continuousAt
  · funext i
    change NormedSpace.normalize (F 0 (w i • x i)) = x i
    rw [hF0, NormedSpace.normalize_smul_of_pos (hw i),
      NormedSpace.normalize_eq_self_of_norm_eq_one (hn i)]
  · intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have s (i : Fin 5) : ‖F t (v i)‖ = Real.sqrt ((1-t)*(w i)^2+t*1^2) := by
      have h := hgram t ht' (v i) (v i)
      rw [hA, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv,
        real_inner_self_eq_norm_sq, nu] at h
      rw [← h, Real.sqrt_sq (norm_nonneg _)]
    have spos (i : Fin 5) : 0 < ‖F t (v i)‖ := by
      rw [s]
      exact Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2.le) (sq_nonneg _)) (by simpa using ht.1))
    refine ⟨fun i => NormedSpace.norm_normalize (norm_pos_iff.mp (spos i)), ?_⟩
    intro i j hij
    have h1 : c * (w i * w j) ≤ inner ℝ (v i) (v j) := by
      dsimp [v]
      rw [real_inner_smul_left, real_inner_smul_right]
      calc
        _ = (w i * w j) * c := by ring
        _ ≤ (w i * w j) * inner ℝ (x i) (x j) := mul_le_mul_of_nonneg_left
          (hmin i j hij) (mul_nonneg (hw i).le (hw j).le)
        _ = _ := by ring
    have h2 : c * ((1 : ℝ) * 1) < inner ℝ (A (v i)) (A (v j)) := by
      change c * (1 * 1) < inner ℝ (A (w i • x i)) (A (w j • x j))
      rw [hA, hA, gu, if_neg hij]
      simpa using hc
    have h := normalized_gram_lower ht.1 ht.2 (by linarith : c ≤ 0) (hw i) (hw j)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) h1 h2
    rw [← s i, ← s j, ← hgram t ht' (v i) (v j)] at h
    dsimp [z, NormedSpace.normalize]
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv,
      ← div_eq_inv_mul]
    exact (lt_div_iff₀ (mul_pos (spos i) (spos j))).mpr h

private theorem regular_frame_isometry {x u : Fin 5 → E} (hx : AffineIndependent ℝ x)
    (hn : ∀ i, ‖x i‖ = 1)
    (hbar : ∑ i : Fin 5, (1/5 : ℝ) • x i = 0)
    (hg : ∀ i j, i ≠ j → inner ℝ (x i) (x j) = -(1/4 : ℝ))
    (gu : ∀ i j, inner ℝ (u i) (u j) = if i = j then 1 else -(1/4))
    (su : ∑ i, u i = 0) :
    ∃ g : E ≃ₗᵢ[ℝ] E, ∀ i, g (x i) = u i := by
  obtain ⟨A,hA⟩ := exists_frame_map hx
    (w := fun _ => (1/5 : ℝ)) (fun _ => by norm_num) (by simp) hbar su
  let B : E →ₗ[ℝ] E := (1/5 : ℝ) • A
  have hB (i : Fin 5) : B (x i) = u i := by
    change (1/5 : ℝ) • A (x i) = _
    rw [← map_smul]
    exact hA i
  have hgram (i j : Fin 5) :
      inner ℝ (B (x i)) (B (x j)) = inner ℝ (x i) (x j) := by
    rw [hB, hB, gu]
    by_cases e : i = j
    · subst j
      rw [if_pos rfl, real_inner_self_eq_norm_sq, hn]
      norm_num
    · rw [if_neg e, hg i j e]
  have htop : affineSpan ℝ (range x) = ⊤ :=
    hx.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
  let b : AffineBasis (Fin 5) ℝ E := ⟨x,hx,htop⟩
  have rep (v : E) : ∑ i, (b.coord i v) • x i = v := b.linear_combination_coord_eq_self v
  have hinner (v w : E) : inner ℝ (B v) (B w) = inner ℝ v w := by
    have h (a c : Fin 5 → ℝ) :
        inner ℝ (B (∑ i, a i • x i)) (B (∑ i, c i • x i)) =
          inner ℝ (∑ i, a i • x i) (∑ i, c i • x i) := by
      simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, hgram]
    simpa only [rep] using h (fun i => b.coord i v) (fun i => b.coord i w)
  let g : E →ₗᵢ[ℝ] E := B.isometryOfInner hinner
  have hs : Function.Surjective g := LinearMap.injective_iff_surjective.mp g.injective
  exact ⟨LinearIsometryEquiv.ofSurjective g hs, hB⟩


end DiameterMetricInterpolation

namespace SphericalDiameterMinima

open OMA.S_mo_166114 Finset Filter

private theorem finite_range_diameter_attained (z : Fin 5 → E) :
    ∃ i j, diam (range z) = dist (z i) (z j) := by
  let f : Fin 5 × Fin 5 → ℝ := fun p => dist (z p.1) (z p.2)
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image univ f (Finset.univ_nonempty)
  refine ⟨p.1,p.2,le_antisymm ?_ ?_⟩
  · apply diam_le_of_forall_dist_le dist_nonneg
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact hp (i,j) (mem_univ _)
  · exact dist_le_diam_of_mem (finite_range z).isCompact.isBounded
      (mem_range_self p.1) (mem_range_self p.2)

private theorem balanced_five_inner_eq {x : Fin 5 → E} (hn : ∀ i, ‖x i‖ = 1)
    {w : Fin 5 → ℝ} (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hbar : ∑ i, w i • x i = 0)
    (hd : ∀ i j, i ≠ j → -(1/4 : ℝ) ≤ inner ℝ (x i) (x j)) :
    (∀ i, w i = 1 / 5) ∧ ∀ i j, i ≠ j → inner ℝ (x i) (x j) = -(1/4 : ℝ) := by
  classical
  have rows (i : Fin 5) :
      ∑ j ∈ univ.erase i, w j * (inner ℝ (x i) (x j) + 1/4) = (1 - 5*w i)/4 := by
    have ht : ∑ j, w j * inner ℝ (x i) (x j) = 0 := by
      have h := congrArg (innerSL ℝ (x i)) hbar
      simpa [map_smul, map_sum] using h
    have a := sum_erase_add (s := univ) (fun j => w j * inner ℝ (x i) (x j)) (mem_univ i)
    have b := sum_erase_add (s := univ) w (mem_univ i)
    rw [ht, real_inner_self_eq_norm_sq, hn] at a
    rw [hs] at b
    simp only [mul_add, sum_add_distrib, ← sum_mul]
    linarith
  have terms (i j : Fin 5) (hj : j ∈ univ.erase i) :
      0 ≤ w j * (inner ℝ (x i) (x j) + 1/4) :=
    mul_nonneg (hw j).le (by linarith [hd i j (ne_of_mem_erase hj).symm])
  have upper (i : Fin 5) : w i ≤ 1/5 := by
    have h := sum_nonneg (terms i)
    rw [rows] at h
    linarith
  have hweight (i : Fin 5) : w i = 1/5 := by
    have h : ∑ j : Fin 5, (1/5 - w j) = 0 := by
      simp [sum_sub_distrib, hs]
    have hi : 1/5 - w i ≤ 0 := h ▸ single_le_sum (fun j _ => sub_nonneg.mpr (upper j)) (mem_univ i)
    linarith [upper i]
  refine ⟨hweight, fun i j hij => ?_⟩
  have hi := rows i
  rw [hweight i] at hi
  have hij' : j ∈ (univ : Finset (Fin 5)).erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have hj := single_le_sum (terms i) hij'
  rw [hi, hweight j] at hj
  linarith [hd i j hij]

set_option maxHeartbeats 1800000 in
private theorem finite_local_minimum_inner_lower {K : Hyperspace}
    {x : Fin 5 → E} (hx : AffineIndependent ℝ x) (hr : range x = (K.1 : Set E))
    {w : Fin 5 → ℝ} (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hbar : ∑ i, w i • x i = 0) (hK : IsLocalMin diameter K) :
    ∀ i j, i ≠ j → -(1/4 : ℝ) ≤ inner ℝ (x i) (x j) := by
  let d := diameter K
  let c : ℝ := 1 - d^2 / 2
  have hd0 : 0 ≤ d := diam_nonneg
  have xmem (i : Fin 5) : x i ∈ (K.1 : Set E) := hr ▸ mem_range_self i
  have hn (i : Fin 5) : ‖x i‖ = 1 := sphere_norm (K.2.1 (xmem i))
  have lower (i j : Fin 5) : c ≤ inner ℝ (x i) (x j) := by
    have hdist : dist (x i) (x j) ≤ d := dist_le_diam_of_mem K.1.isCompact.isBounded (xmem i) (xmem j)
    have hsq := pow_le_pow_left₀ dist_nonneg hdist 2
    rw [dist_eq_norm, norm_sub_sq_real, hn, hn] at hsq
    dsimp [c]
    linarith
  intro i j hij
  by_contra! h
  have hc : c < -(1/4 : ℝ) := (lower i j).trans_lt h
  have hd : 0 < d := by
    dsimp [c] at hc
    by_contra! hd'
    have h0 : d = 0 := le_antisymm hd' hd0
    rw [h0] at hc
    norm_num at hc
  obtain ⟨z,hz,hz0,hz1⟩ := DiameterMetricInterpolation.deform_balanced_five hx hn hw hs hbar hc
    (fun i j _ => lower i j)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hK
  have hevent : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, dist (z t i) (x i) < ε / 2 := by
    apply Filter.eventually_all.mpr
    intro i
    have he : ball (x i) (ε / 2) ∈ 𝓝 (x i) := Metric.ball_mem_nhds _ (by positivity)
    rw [← hz0] at he
    have ht := (hz i) he
    rw [hz0] at ht
    exact ht
  obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhds_iff.mp hevent
  let t := min δ 1 / 2
  have ht : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (lt_min hδ zero_lt_one) (by norm_num), ?_⟩
    exact (div_le_div_of_nonneg_right (min_le_right δ 1) (by norm_num)).trans_lt (by norm_num)
  have htn : t ∈ ball (0 : ℝ) δ := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact (div_le_div_of_nonneg_right (min_le_left δ 1) (by norm_num)).trans_lt (by linarith)
  have near (i : Fin 5) : dist (z t i) (x i) < ε/2 := hnear htn i
  obtain ⟨hnz, hdot⟩ := hz1 t ht
  let L : NonemptyCompacts E := ⟨⟨range (z t), (finite_range _).isCompact⟩, range_nonempty _⟩
  have hfit : (L : Set E) ⊆ (sphere (0 : E) 1) := by
    rintro _ ⟨i,rfl⟩
    simpa [dist_zero_right] using hnz i
  have hdist (i j : Fin 5) : dist (z t i) (z t j) < d := by
    by_cases hij' : i = j
    · simpa [hij'] using hd
    have hdiff := hdot i j hij'
    have hsq : dist (z t i) (z t j) ^ 2 < d ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, hnz, hnz]
      dsimp [c] at hdiff
      linarith
    exact (sq_lt_sq₀ dist_nonneg hd0).mp hsq
  have hlt : diam (L : Set E) < d := by
    obtain ⟨a,b,hab⟩ := finite_range_diameter_attained (z t)
    change diam (range (z t)) < d
    rw [hab]
    exact hdist a b
  let L' : Hyperspace := ⟨L, hfit, hlt.trans K.2.2⟩
  have hclose : dist L' K ≤ ε/2 := by
    change dist L K.1 ≤ ε / 2
    rw [NonemptyCompacts.dist_eq]
    apply hausdorffDist_le_of_mem_dist (by positivity)
    · rintro _ ⟨a,rfl⟩
      exact ⟨x a, xmem a, (near a).le⟩
    · intro v hv
      have hv' : v ∈ range x := hr.symm ▸ hv
      obtain ⟨a,rfl⟩ := hv'
      refine ⟨z t a, mem_range_self a, ?_⟩
      rw [dist_comm]
      exact (near a).le
  exact (not_le_of_gt hlt) (hball (hclose.trans_lt (by linarith) : L' ∈ ball K ε))

/-- Every nonhemispherical local minimum on five points is a regular simplex. -/
theorem five_point_local_minimum_regular {K : Hyperspace} (hK : ¬ (fun K : Hyperspace =>
    ∃ u : (sphere (0 : E) 1), ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) K)
    (hf : (K.1 : Set E).Finite) (hcard : (K.1 : Set E).ncard = 5)
    (hmin : IsLocalMin diameter K) :
    ∃ x : Fin 5 → E, range x = (K.1 : Set E) ∧
      AffineIndependent ℝ x ∧ (∑ i : Fin 5, (1/5 : ℝ) • x i = 0) ∧
      ∀ i j, i ≠ j → inner ℝ (x i) (x j) = -(1/4 : ℝ) := by
  obtain ⟨x,w,hx,hm,hw,hs,hbar⟩ := exists_balanced_five hK
  have hc : (range x).ncard = 5 := by rw [ncard_range_of_injective hx.injective]; simp
  have hr : range x = (K.1 : Set E) := Set.eq_of_subset_of_ncard_le
    (range_subset_iff.mpr hm) (by rw [hc, hcard]) hf
  have hn (i : Fin 5) : ‖x i‖ = 1 := sphere_norm (K.2.1 (hm i))
  obtain ⟨hweights,hinner⟩ := balanced_five_inner_eq hn hw hs hbar
    (finite_local_minimum_inner_lower hx hr hw hs hbar hmin)
  simp only [hweights] at hbar
  exact ⟨x,hr,hx,hbar,hinner⟩

theorem five_point_minima_congruent {K L : Hyperspace}
    (hK : ¬ (fun K : Hyperspace =>
    ∃ u : (sphere (0 : E) 1), ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) K) (hL : ¬ (fun K : Hyperspace =>
    ∃ u : (sphere (0 : E) 1), ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) L)
    (hfK : (K.1 : Set E).Finite) (hcK : (K.1 : Set E).ncard = 5)
    (hfL : (L.1 : Set E).Finite) (hcL : (L.1 : Set E).ncard = 5)
    (hmK : IsLocalMin diameter K) (hmL : IsLocalMin diameter L) :
    Congruent K L := by
  obtain ⟨x,hrx,hx,hbx,hix⟩ := five_point_local_minimum_regular hK hfK hcK hmK
  obtain ⟨y,hry,hy,hby,hiy⟩ := five_point_local_minimum_regular hL hfL hcL hmL
  have nx (i : Fin 5) : ‖x i‖ = 1 := sphere_norm (K.2.1 (hrx ▸ mem_range_self i))
  have ny (i : Fin 5) : ‖y i‖ = 1 := sphere_norm (L.2.1 (hry ▸ mem_range_self i))
  obtain ⟨_,gu,_,su⟩ := DiameterMetricInterpolation.regular_unit_frame_exists
  obtain ⟨g,hg⟩ := DiameterMetricInterpolation.regular_frame_isometry hx nx hbx hix gu su
  obtain ⟨f,hf⟩ := DiameterMetricInterpolation.regular_frame_isometry hy ny hby hiy gu su
  let u := g.trans f.symm
  have hu (i : Fin 5) : u (x i) = y i := by
    change f.symm (g (x i)) = y i
    rw [hg i, ← hf i, f.symm_apply_apply]
  refine ⟨u, ?_⟩
  rw [← hrx, ← hry, ← Set.range_comp]
  exact congrArg Set.range (funext hu)



end SphericalDiameterMinima

open SphericalDiameterMinima

private theorem at_least_five {K : Hyperspace} (hK : ¬ (fun K : Hyperspace =>
    ∃ u : (sphere (0 : E) 1), ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) K)
    (hf : (K.1 : Set E).Finite) : 5 ≤ (K.1 : Set E).ncard := by
  obtain ⟨x, _, hx, hm, _, _, _⟩ := exists_balanced_five hK
  have h := Set.ncard_le_ncard (range_subset_iff.mpr hm) hf
  rw [ncard_range_of_injective hx.injective] at h
  simpa using h

/-- Finiteness of diameter minima that admit no closed hemisphere. -/
def H1 : Prop :=
  ∀ K : Hyperspace, IsLocalMin diameter K → ¬ (∃ u : sphere (0 : E) 1, ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) → (K.1 : Set E).Finite

/-- Components containing a regular five-vertex minimum have no larger finite minimum. -/
def H2 : Prop :=
  ∀ (K L : Hyperspace), L ∈ connectedComponent K →
    IsLocalMin diameter K → IsLocalMin diameter L →
    ¬ (∃ u : sphere (0 : E) 1, ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) → ¬ (∃ u : sphere (0 : E) 1, ∀ x ∈ (L.1 : Set E), 0 ≤ inner ℝ (u : E) x) →
    (K.1 : Set E).ncard = 5 → 5 < (L.1 : Set E).ncard → False

/-- Rigidity for finite diameter minima with at least six vertices. -/
def H3 : Prop :=
  ∀ (K L : Hyperspace), L ∈ connectedComponent K →
    IsLocalMin diameter K → IsLocalMin diameter L →
    ¬ (∃ u : sphere (0 : E) 1, ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) → ¬ (∃ u : sphere (0 : E) 1, ∀ x ∈ (L.1 : Set E), 0 ≤ inner ℝ (u : E) x) →
    5 < (K.1 : Set E).ncard → 5 < (L.1 : Set E).ncard → Congruent K L

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_166114.main := by
  intro hfinite hsep hrigid K
  obtain ⟨L,hL,hmL⟩ := local_minimum_exists K
  refine ⟨L,hL,hmL,?_⟩
  intro M hM hmM
  by_cases hK : (fun K : Hyperspace =>
    ∃ u : (sphere (0 : E) 1), ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) K
  · exact congruent_hemisphere_minima hK hL hM hmL hmM
  have hsub := isClopen_hemispherical.compl.connectedComponent_subset
    (show K ∈ {J : Hyperspace | (fun K : Hyperspace =>
    ∃ u : (sphere (0 : E) 1), ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) J}ᶜ from hK)
  have hnL : ¬ (∃ u : sphere (0 : E) 1, ∀ x ∈ (L.1 : Set E), 0 ≤ inner ℝ (u : E) x) := hsub hL
  have hnM : ¬ (fun K : Hyperspace =>
    ∃ u : (sphere (0 : E) 1), ∀ x ∈ (K.1 : Set E), 0 ≤ inner ℝ (u : E) x) M := hsub hM
  have hfL := hfinite L hmL hnL
  have hfM := hfinite M hmM hnM
  have hcardL := at_least_five hnL hfL
  have hcardM := at_least_five hnM hfM
  have hLM : M ∈ connectedComponent L := connectedComponent_eq hL ▸ hM
  have hML : L ∈ connectedComponent M := connectedComponent_eq hM ▸ hL
  by_cases h5L : (L.1 : Set E).ncard = 5
  · have h5M : (M.1 : Set E).ncard = 5 := by
      by_contra h
      exact hsep L M hLM hmL hmM hnL hnM h5L (by omega)
    exact five_point_minima_congruent hnL hnM hfL h5L hfM h5M hmL hmM
  by_cases h5M : (M.1 : Set E).ncard = 5
  · exact False.elim (hsep M L hML hmM hmL hnM hnL h5M (by omega))
  exact hrigid L M hLM hmL hmM hnL hnM (by omega) (by omega)

end OMA.R_mo_166114_R1
