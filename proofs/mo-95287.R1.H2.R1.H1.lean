import OMAReductions.R_mo_95287_R1_H2_R1

/-!
Proof of `OMA.R_mo_95287_R1_H2_R1.H1`: small nonconvex unions (`T.ncard ≤ 2`).
- `T.ncard = 0` or `1`: `⋃₀ T` is empty or a single tetrahedron, hence convex.
- `T.ncard = 2`, `T = {A, B}`:
  - Disjoint: `frontier A ∪ frontier B` is disconnected, unlike `S²`.
  - Common vertex `p`: `(frontier A ∪ frontier B) \ {p}` is disconnected, unlike `S² \ {q}`.
  - Common edge `E`: local theta-graph winding-number factorization through a punctured disk
    gives a rank-1 contradiction for the `2 × 2` identity matrix.
  - Common triangular face `F`: piecewise-affine homeomorphism onto a convex bipyramid,
    hence homeomorphic to the closed unit 3-ball.
-/

namespace OMA.R_mo_95287_R1_H2_R1.H1Proof

open OMA.S_mo_95287 (Ambient IsTetrahedron IsTetrahedronFace boundaryFaces)
open scoped Real

private def mkAmb (x y z : ℝ) : Ambient :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]

@[simp] private lemma mkAmb_apply_zero (x y z : ℝ) : mkAmb x y z 0 = x := rfl
@[simp] private lemma mkAmb_apply_one (x y z : ℝ) : mkAmb x y z 1 = y := rfl
@[simp] private lemma mkAmb_apply_two (x y z : ℝ) : mkAmb x y z 2 = z := rfl

private lemma amb_ext {u v : Ambient} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private noncomputable def linearCoords (v : Fin 3 → Ambient) (hv : LinearIndependent ℝ v) :
    Ambient ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  let f : (Fin 3 → ℝ) →ₗ[ℝ] Ambient :=
    { toFun := fun c => ∑ i : Fin 3, c i • v i
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, smul_smul] }
  have hinj : Function.Injective f := by
    intro c d hcd
    have h0 : ∑ i : Fin 3, (c i - d i) • v i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hcd
    funext i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv (fun j => c j - d j) h0 i)
  have hbij : Function.Bijective f :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin])).mp hinj⟩
  (LinearEquiv.ofBijective f hbij).symm

private lemma linearCoords_symm_apply (v : Fin 3 → Ambient) (hv : LinearIndependent ℝ v)
    (c : Fin 3 → ℝ) :
    (linearCoords v hv).symm c = ∑ i : Fin 3, c i • v i := rfl

private lemma linearCoords_apply_self (v : Fin 3 → Ambient) (hv : LinearIndependent ℝ v)
    (i j : Fin 3) :
    linearCoords v hv (v i) j = if j = i then 1 else 0 := by
  have h : (linearCoords v hv).symm (fun k => if k = i then (1 : ℝ) else 0) = v i := by
    rw [linearCoords_symm_apply]
    simp [ite_smul]
  rw [← h, LinearEquiv.apply_symm_apply]

private lemma linearCoords_continuous (v : Fin 3 → Ambient) (hv : LinearIndependent ℝ v) :
    Continuous (linearCoords v hv) :=
  (linearCoords v hv).toLinearMap.continuous_of_finiteDimensional

private noncomputable def simplexLinCoords (σ : Affine.Simplex ℝ Ambient 3) :
    Ambient ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  linearCoords (fun j : Fin 3 => σ.points j.succ - σ.points 0) <| by
    have h := (affineIndependent_iff_linearIndependent_vsub ℝ σ.points 0).mp σ.independent
    exact h.comp (fun j : Fin 3 => ⟨j.succ, Fin.succ_ne_zero j⟩)
      (fun a b hab => Fin.succ_injective _ (congrArg Subtype.val hab))

private noncomputable def simplexCoord (σ : Affine.Simplex ℝ Ambient 3) (i : Fin 4)
    (x : Ambient) : ℝ :=
  let c := simplexLinCoords σ (x - σ.points 0)
  Fin.cases (1 - (c 0 + c 1 + c 2)) c i

private lemma simplexCoord_continuous (σ : Affine.Simplex ℝ Ambient 3) (i : Fin 4) :
    Continuous (simplexCoord σ i) := by
  have hc : Continuous (fun x => simplexLinCoords σ (x - σ.points 0)) :=
    (linearCoords_continuous _ _).comp (continuous_id.sub continuous_const)
  fin_cases i
  · dsimp [simplexCoord]
    exact continuous_const.sub ((((continuous_apply 0).comp hc).add
      ((continuous_apply 1).comp hc)).add ((continuous_apply 2).comp hc))
  · exact (continuous_apply 0).comp hc
  · exact (continuous_apply 1).comp hc
  · exact (continuous_apply 2).comp hc

private lemma simplexCoord_sum (σ : Affine.Simplex ℝ Ambient 3) (x : Ambient) :
    ∑ i : Fin 4, simplexCoord σ i x = 1 := by
  rw [Fin.sum_univ_four]
  change (1 - (simplexLinCoords σ (x - σ.points 0) 0 + simplexLinCoords σ (x - σ.points 0) 1 +
      simplexLinCoords σ (x - σ.points 0) 2)) +
    simplexLinCoords σ (x - σ.points 0) 0 + simplexLinCoords σ (x - σ.points 0) 1 +
    simplexLinCoords σ (x - σ.points 0) 2 = 1
  ring

private lemma simplexCoord_comb (σ : Affine.Simplex ℝ Ambient 3) (x : Ambient) :
    ∑ i : Fin 4, simplexCoord σ i x • σ.points i = x := by
  let c := simplexLinCoords σ (x - σ.points 0)
  have hx : ∑ j : Fin 3, c j • (σ.points j.succ - σ.points 0) = x - σ.points 0 := by
    rw [← linearCoords_symm_apply _ _ c]
    exact (simplexLinCoords σ).symm_apply_apply (x - σ.points 0)
  rw [Fin.sum_univ_four]
  rw [Fin.sum_univ_three] at hx
  have h1 : c 0 • (σ.points 1 - σ.points 0) + c 1 • (σ.points 2 - σ.points 0) +
      c 2 • (σ.points 3 - σ.points 0) = x - σ.points 0 := hx
  change (1 - (c 0 + c 1 + c 2)) • σ.points 0 + c 0 • σ.points 1 + c 1 • σ.points 2 +
    c 2 • σ.points 3 = x
  have h2 : (1 - (c 0 + c 1 + c 2)) • σ.points 0 + c 0 • σ.points 1 + c 1 • σ.points 2 +
      c 2 • σ.points 3 - σ.points 0 =
      c 0 • (σ.points 1 - σ.points 0) + c 1 • (σ.points 2 - σ.points 0) +
        c 2 • (σ.points 3 - σ.points 0) := by module
  have h3 := sub_eq_iff_eq_add.mp (h2.trans h1)
  rwa [sub_add_cancel] at h3

private lemma simplexCoord_unique (σ : Affine.Simplex ℝ Ambient 3) (t : Fin 4 → ℝ)
    (ht : ∑ i : Fin 4, t i = 1) (x : Ambient) (hx : ∑ i : Fin 4, t i • σ.points i = x) :
    ∀ i : Fin 4, simplexCoord σ i x = t i := by
  let c : Fin 3 → ℝ := fun j => t j.succ
  have hc_eq : simplexLinCoords σ (x - σ.points 0) = c := by
    apply (simplexLinCoords σ).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    symm
    change ∑ j : Fin 3, c j • (σ.points j.succ - σ.points 0) = x - σ.points 0
    rw [Fin.sum_univ_three, ← hx, Fin.sum_univ_four]
    rw [Fin.sum_univ_four] at ht
    have ht0 : t 0 = 1 - (t 1 + t 2 + t 3) := by linarith
    dsimp [c]
    rw [ht0]
    module
  intro i
  fin_cases i
  · change 1 - (simplexLinCoords σ (x - σ.points 0) 0 + simplexLinCoords σ (x - σ.points 0) 1 +
        simplexLinCoords σ (x - σ.points 0) 2) = t 0
    rw [hc_eq]
    rw [Fin.sum_univ_four] at ht
    dsimp [c]
    linarith
  · change simplexLinCoords σ (x - σ.points 0) 0 = t 1; rw [hc_eq]; rfl
  · change simplexLinCoords σ (x - σ.points 0) 1 = t 2; rw [hc_eq]; rfl
  · change simplexLinCoords σ (x - σ.points 0) 2 = t 3; rw [hc_eq]; rfl

private lemma simplexCoord_point (σ : Affine.Simplex ℝ Ambient 3) (i k : Fin 4) :
    simplexCoord σ i (σ.points k) = if i = k then 1 else 0 := by
  exact simplexCoord_unique σ (fun j => if j = k then 1 else 0) (by simp) (σ.points k)
    (by simp [ite_smul]) i

private lemma simplexCoord_face_point (σ : Affine.Simplex ℝ Ambient 3) {I : Finset (Fin 4)} {n : ℕ}
    (hI : I.card = n + 1) (i : Fin 4) (k : Fin (n + 1)) :
    simplexCoord σ i ((σ.face hI).points k) = if i = I.orderEmbOfFin hI k then 1 else 0 :=
  simplexCoord_point σ i (I.orderEmbOfFin hI k)

private lemma simplexCoord_combo (σ : Affine.Simplex ℝ Ambient 3) (i : Fin 4)
    {a b : ℝ} (hab : a + b = 1) (x y : Ambient) :
    simplexCoord σ i (a • x + b • y) = a * simplexCoord σ i x + b * simplexCoord σ i y := by
  refine simplexCoord_unique σ (fun j => a * simplexCoord σ j x + b * simplexCoord σ j y) ?_ _ ?_ i
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, simplexCoord_sum, mul_one, hab]
  · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, simplexCoord_comb]

private lemma mem_face_iff (σ : Affine.Simplex ℝ Ambient 3) {I : Finset (Fin 4)} {n : ℕ}
    (h : I.card = n + 1) (x : Ambient) :
    x ∈ (σ.face h).closedInterior ↔
      (∀ i : Fin 4, 0 ≤ simplexCoord σ i x) ∧ (∀ i : Fin 4, i ∉ I → simplexCoord σ i x = 0) := by
  rw [← (σ.face h).convexHull_eq_closedInterior]
  have hrange : Set.range (σ.face h).points = σ.points '' (I : Set (Fin 4)) := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨I.orderEmbOfFin h k, I.orderEmbOfFin_mem h k, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨k, rfl⟩ := (I.range_orderEmbOfFin h).symm.subset hi
      exact ⟨k, rfl⟩
  rw [hrange]
  constructor
  · intro hx
    have hmem : x ∈ {y : Ambient | (∀ i : Fin 4, 0 ≤ simplexCoord σ i y) ∧
        (∀ i : Fin 4, i ∉ I → simplexCoord σ i y = 0)} := by
      refine convexHull_min ?_ ?_ hx
      · rintro y ⟨k, hk, rfl⟩
        refine ⟨fun i => ?_, fun i hi => ?_⟩
        · rw [simplexCoord_point]; split_ifs <;> norm_num
        · rw [simplexCoord_point]; simp [show i ≠ k from fun h' => hi (h' ▸ hk)]
      · intro u hu v hv a b ha hb hab
        refine ⟨fun i => ?_, fun i hi => ?_⟩
        · rw [simplexCoord_combo σ i hab]
          exact add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i))
        · rw [simplexCoord_combo σ i hab, hu.2 i hi, hv.2 i hi]; ring
    exact hmem
  · rintro ⟨hnn, hzero⟩
    have hsum : ∑ i ∈ I, simplexCoord σ i x = 1 := by
      rw [← simplexCoord_sum σ x]
      exact Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => hzero i hi)
    have hcomb : ∑ i ∈ I, simplexCoord σ i x • σ.points i = x := by
      calc ∑ i ∈ I, simplexCoord σ i x • σ.points i
          = ∑ i : Fin 4, simplexCoord σ i x • σ.points i :=
            Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by simp [hzero i hi])
        _ = x := simplexCoord_comb σ x
    rw [← hcomb]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hnn i) hsum
      (fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩)

private lemma mem_closedInterior_iff (σ : Affine.Simplex ℝ Ambient 3) (x : Ambient) :
    x ∈ σ.closedInterior ↔ ∀ i : Fin 4, 0 ≤ simplexCoord σ i x := by
  have huniv : (Finset.univ : Finset (Fin 4)).card = 3 + 1 := by decide
  have hface : (σ.face huniv).closedInterior = σ.closedInterior := by
    rw [← (σ.face huniv).convexHull_eq_closedInterior, ← σ.convexHull_eq_closedInterior]
    congr 1
    ext y
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := (Finset.univ.range_orderEmbOfFin huniv).symm.subset (Finset.mem_univ i)
      exact ⟨k, congrArg σ.points hk⟩
  rw [← hface, mem_face_iff σ huniv]
  simp

private lemma mem_interior_iff (σ : Affine.Simplex ℝ Ambient 3) (x : Ambient) :
    x ∈ interior σ.closedInterior ↔ ∀ i : Fin 4, 0 < simplexCoord σ i x := by
  constructor
  · intro hx i
    have hnn : 0 ≤ simplexCoord σ i x := (mem_closedInterior_iff σ x).mp (interior_subset hx) i
    by_contra hnot
    have hzero : simplexCoord σ i x = 0 := le_antisymm (le_of_not_gt hnot) hnn
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    let j : Fin 4 := if i = 0 then 1 else 0
    have hij : i ≠ j := by fin_cases i <;> decide
    let d : Ambient := σ.points j - σ.points i
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (σ.independent.injective.ne hij.symm))
    let t : ℝ := ε / (2 * ‖d‖)
    have ht_pos : 0 < t := div_pos hε (by positivity)
    let y : Ambient := x + t • d
    have hy_mem : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, show y - x = t • d by simp [y], norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      calc t * ‖d‖ = ε / 2 := by dsimp [t]; field_simp
        _ < ε := half_lt_self hε
    have hy_nn : 0 ≤ simplexCoord σ i y := (mem_closedInterior_iff σ y).mp (hball hy_mem) i
    have hy_eq : simplexCoord σ i y = -t := by
      have h1 : y = x + t • σ.points j + (-t) • σ.points i := by dsimp [y, d]; module
      refine simplexCoord_unique σ (fun k => simplexCoord σ k x +
        (if k = j then t else 0) + (if k = i then -t else 0)) ?_ y ?_ i |>.trans ?_
      · simp [Finset.sum_add_distrib, simplexCoord_sum]
      · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, simplexCoord_comb]
        exact h1.symm
      · simp [hzero, hij]
    linarith
  · intro hpos
    have hopen : IsOpen {y : Ambient | ∀ i : Fin 4, 0 < simplexCoord σ i y} := by
      have : {y : Ambient | ∀ i : Fin 4, 0 < simplexCoord σ i y} =
          ⋂ i : Fin 4, (simplexCoord σ i) ⁻¹' Set.Ioi 0 := by ext y; simp
      rw [this]
      exact isOpen_iInter_of_finite (fun i => isOpen_Ioi.preimage (simplexCoord_continuous σ i))
    exact interior_maximal (fun y hy => (mem_closedInterior_iff σ y).mpr (fun i => (hy i).le))
      hopen hpos

private lemma mem_frontier_iff (σ : Affine.Simplex ℝ Ambient 3) (x : Ambient) :
    x ∈ frontier σ.closedInterior ↔
      (∀ i : Fin 4, 0 ≤ simplexCoord σ i x) ∧ (∃ i : Fin 4, simplexCoord σ i x = 0) := by
  rw [frontier, σ.isCompact_closedInterior.isClosed.closure_eq]
  simp only [Set.mem_sdiff, mem_closedInterior_iff, mem_interior_iff]
  constructor
  · rintro ⟨hnn, hnot⟩
    refine ⟨hnn, ?_⟩
    by_contra h
    apply hnot
    intro i
    exact lt_of_le_of_ne (hnn i) (fun heq => h ⟨i, heq.symm⟩)
  · rintro ⟨hnn, i, hi⟩
    exact ⟨hnn, fun hall => (ne_of_lt (hall i)).symm hi⟩

private def reindexSimplex (σ : Affine.Simplex ℝ Ambient 3) (perm : Fin 4 ≃ Fin 4) :
    Affine.Simplex ℝ Ambient 3 where
  points := σ.points ∘ perm
  independent := σ.independent.comp_embedding perm.toEmbedding

private lemma reindexSimplex_closedInterior (σ : Affine.Simplex ℝ Ambient 3) (perm : Fin 4 ≃ Fin 4) :
    (reindexSimplex σ perm).closedInterior = σ.closedInterior := by
  rw [← (reindexSimplex σ perm).convexHull_eq_closedInterior, ← σ.convexHull_eq_closedInterior]
  congr 1
  change Set.range (σ.points ∘ perm) = Set.range σ.points
  exact perm.surjective.range_comp σ.points

private lemma eq_vertex_sets_of_convexHull_eq {m : ℕ}
    {a b : Fin m → Ambient}
    (ha : AffineIndependent ℝ a) (hb : AffineIndependent ℝ b)
    (h : convexHull ℝ (Set.range a) = convexHull ℝ (Set.range b)) :
    Set.range a = Set.range b := by
  have sub_dir : ∀ {u v : Fin m → Ambient}, AffineIndependent ℝ u →
      convexHull ℝ (Set.range u) = convexHull ℝ (Set.range v) →
      Set.range u ⊆ Set.range v := by
    intro u v hu huv
    rintro x ⟨i, rfl⟩
    have hx_mem : u i ∈ convexHull ℝ (Set.range v) := huv ▸ subset_convexHull ℝ _ ⟨i, rfl⟩
    have hmem_ext : u i ∈ (convexHull ℝ (Set.range u)).extremePoints ℝ := by
      rw [mem_extremePoints_iff_left]
      refine ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, ?_⟩
      intro y hy z hz hopen
      obtain ⟨r, s, hr0, hs0, hrs, hr⟩ := hopen
      have hcomb_eq : ∀ w ∈ convexHull ℝ (Set.range u),
          ∃ c : Fin m → ℝ, (∀ k, 0 ≤ c k) ∧ ∑ k, c k = 1 ∧ ∑ k, c k • u k = w := by
        intro w hw
        have hmem : w ∈ {w' : Ambient |
            ∃ c : Fin m → ℝ, (∀ k, 0 ≤ c k) ∧ ∑ k, c k = 1 ∧ ∑ k, c k • u k = w'} := by
          refine convexHull_min ?_ ?_ hw
          · rintro _ ⟨k, rfl⟩
            exact ⟨fun j => if j = k then 1 else 0,
              fun j => by dsimp only; split_ifs <;> norm_num, by simp, by simp [ite_smul]⟩
          · rintro w₁ ⟨c₁, h1nn, h1sum, rfl⟩ w₂ ⟨c₂, h2nn, h2sum, rfl⟩ a b ha hb hab
            exact ⟨fun k => a * c₁ k + b * c₂ k,
              fun k => add_nonneg (mul_nonneg ha (h1nn k)) (mul_nonneg hb (h2nn k)),
              by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1sum, h2sum, mul_one, hab],
              by simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]⟩
        exact hmem
      obtain ⟨cy, hcy_nn, hcy_sum, rfl⟩ := hcomb_eq y hy
      obtain ⟨cz, hcz_nn, hcz_sum, rfl⟩ := hcomb_eq z hz
      have hlin : ∑ k, (r * cy k + s * cz k - if k = i then (1 : ℝ) else 0) • (u k - u i) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        have hsum_d : ∑ k, (r * cy k + s * cz k) - ∑ k, (if k = i then (1 : ℝ) else 0) = 0 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
            hcy_sum, hcz_sum, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          linarith
        rw [hsum_d, zero_smul, sub_zero]
        simp only [sub_smul, Finset.sum_sub_distrib, add_smul, Finset.sum_add_distrib,
          mul_smul, ← Finset.smul_sum, ite_smul, zero_smul, one_smul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        exact sub_eq_zero.mpr hr
      have hvsub : LinearIndependent ℝ (fun k : {k : Fin m // k ≠ i} => u k.val - u i) :=
        (affineIndependent_iff_linearIndependent_vsub ℝ u i).mp hu
      have hcoeff : ∀ k ≠ i, r * cy k + s * cz k = 0 := by
        have hsum_sub : ∑ k : {k : Fin m // k ≠ i},
            (r * cy k.val + s * cz k.val - if k.val = i then (1 : ℝ) else 0) • (u k.val - u i) = 0 := by
          rw [← hlin]
          symm
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m => k = i)]
          have hzero_i : ∑ x ∈ Finset.univ.filter (fun k : Fin m => k = i),
              (r * cy x + s * cz x - if x = i then (1 : ℝ) else 0) • (u x - u i) = 0 := by
            apply Finset.sum_eq_zero
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            subst hx; simp
          rw [hzero_i, zero_add]
          exact Finset.sum_subtype (Finset.univ.filter (fun k : Fin m => ¬ k = i))
            (p := fun k : Fin m => k ≠ i) (fun x => by simp)
            (fun k => (r * cy k + s * cz k - if k = i then (1 : ℝ) else 0) • (u k - u i))
        intro k hk
        have hz := Fintype.linearIndependent_iff.mp hvsub _ hsum_sub ⟨k, hk⟩
        simpa [hk] using hz
      have hcy_zero : ∀ k ≠ i, cy k = 0 := fun k hk => by
        have := hcoeff k hk; nlinarith [hcy_nn k, hcz_nn k]
      have hcy_i : cy i = 1 := by
        rw [← hcy_sum]
        symm
        exact Finset.sum_eq_single i (fun k _ hk => hcy_zero k hk) (by simp)
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hcy_zero k hk]) (by simp), hcy_i, one_smul]
    exact extremePoints_convexHull_subset (huv ▸ hmem_ext)
  exact Set.Subset.antisymm (sub_dir ha h) (sub_dir hb h.symm)

private lemma two_face_not_subset_low_face {F A B : Set Ambient} {n : ℕ}
    (hn : n ≤ 1) (hFA : IsTetrahedronFace 2 F A) (hFB : IsTetrahedronFace 2 F B)
    (hAB : IsTetrahedronFace n (A ∩ B) A) : False := by
  rcases hFA with ⟨σ₁, I₁, hI₁, hA₁, rfl⟩
  rcases hFB with ⟨σ₂, I₂, hI₂, hB₂, hF₂⟩
  rcases hAB with ⟨σ₃, I₃, hI₃, _, hcap⟩
  have hsub : (σ₁.face hI₁).closedInterior ⊆ (σ₃.face hI₃).closedInterior := by
    rw [← hcap]
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [hA₁]; exact (mem_closedInterior_iff σ₁ x).mpr ((mem_face_iff σ₁ hI₁ x).mp hx).1
    · rw [hB₂]; exact (mem_closedInterior_iff σ₂ x).mpr ((mem_face_iff σ₂ hI₂ x).mp (hF₂ ▸ hx)).1
  have hpt : ∀ k : Fin 3, (σ₁.face hI₁).points k ∈ (σ₃.face hI₃).closedInterior := fun k =>
    hsub ((mem_face_iff σ₁ hI₁ _).mpr ⟨
      fun i => by rw [simplexCoord_face_point]; split_ifs <;> norm_num,
      fun i hi => by
        rw [simplexCoord_face_point]
        simp [show i ≠ I₁.orderEmbOfFin hI₁ k from fun h' => hi (h' ▸ I₁.orderEmbOfFin_mem hI₁ k)]⟩)
  let u := (σ₁.face hI₁).points
  have hu_li : LinearIndependent ℝ (fun j : Fin 2 => u j.succ - u 0) :=
    ((affineIndependent_iff_linearIndependent_vsub ℝ u 0).mp (σ₁.face hI₁).independent).comp
      (fun j : Fin 2 => ⟨j.succ, Fin.succ_ne_zero j⟩)
      (fun a b hab => Fin.succ_injective _ (congrArg Subtype.val hab))
  have hline : ∃ p d : Ambient, ∀ k : Fin 3, ∃ t : ℝ, u k = p + t • d := by
    interval_cases n
    · refine ⟨(σ₃.face hI₃).points 0, 0, fun k => ⟨0, ?_⟩⟩
      have hk := (mem_face_iff σ₃ hI₃ (u k)).mp (hpt k)
      have hsum : ∑ i ∈ I₃, simplexCoord σ₃ i (u k) = 1 := by
        rw [← simplexCoord_sum σ₃ (u k)]
        exact Finset.sum_subset (Finset.subset_univ I₃) (fun i _ hi => hk.2 i hi)
      have hcomb : ∑ i ∈ I₃, simplexCoord σ₃ i (u k) • σ₃.points i = u k := by
        calc ∑ i ∈ I₃, simplexCoord σ₃ i (u k) • σ₃.points i
            = ∑ i : Fin 4, simplexCoord σ₃ i (u k) • σ₃.points i :=
              Finset.sum_subset (Finset.subset_univ I₃) (fun i _ hi => by simp [hk.2 i hi])
          _ = u k := simplexCoord_comb σ₃ (u k)
      have hIeq : I₃ = {I₃.orderEmbOfFin hI₃ 0} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨I₃.orderEmbOfFin_mem hI₃ 0, fun x hx => ?_⟩
        exact Finset.card_le_one.mp (by omega) x hx _ (I₃.orderEmbOfFin_mem hI₃ 0)
      rw [hIeq, Finset.sum_singleton] at hsum hcomb
      rw [← hcomb, hsum, one_smul, zero_smul, add_zero]
      rfl
    · let p := (σ₃.face hI₃).points 0
      let q := (σ₃.face hI₃).points 1
      refine ⟨p, q - p, fun k => ?_⟩
      have hk := (mem_face_iff σ₃ hI₃ (u k)).mp (hpt k)
      have hIeq : I₃ = {I₃.orderEmbOfFin hI₃ 0, I₃.orderEmbOfFin hI₃ 1} := by
        have h0 := I₃.orderEmbOfFin_mem hI₃ 0
        have h1 := I₃.orderEmbOfFin_mem hI₃ 1
        have hne : I₃.orderEmbOfFin hI₃ 0 ≠ I₃.orderEmbOfFin hI₃ 1 :=
          (I₃.orderEmbOfFin hI₃).injective.ne (by decide)
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h0
          · rcases Finset.mem_singleton.mp hx' with rfl
            exact h1
        · rw [Finset.card_pair hne]; omega
      have hne : I₃.orderEmbOfFin hI₃ 0 ≠ I₃.orderEmbOfFin hI₃ 1 :=
        (I₃.orderEmbOfFin hI₃).injective.ne (by decide)
      have hsum : ∑ i ∈ I₃, simplexCoord σ₃ i (u k) = 1 := by
        rw [← simplexCoord_sum σ₃ (u k)]
        exact Finset.sum_subset (Finset.subset_univ I₃) (fun i _ hi => hk.2 i hi)
      have hcomb : ∑ i ∈ I₃, simplexCoord σ₃ i (u k) • σ₃.points i = u k := by
        calc ∑ i ∈ I₃, simplexCoord σ₃ i (u k) • σ₃.points i
            = ∑ i : Fin 4, simplexCoord σ₃ i (u k) • σ₃.points i :=
              Finset.sum_subset (Finset.subset_univ I₃) (fun i _ hi => by simp [hk.2 i hi])
          _ = u k := simplexCoord_comb σ₃ (u k)
      rw [hIeq, Finset.sum_pair hne] at hsum hcomb
      refine ⟨simplexCoord σ₃ (I₃.orderEmbOfFin hI₃ 1) (u k), ?_⟩
      calc u k = simplexCoord σ₃ (I₃.orderEmbOfFin hI₃ 0) (u k) • σ₃.points (I₃.orderEmbOfFin hI₃ 0) +
            simplexCoord σ₃ (I₃.orderEmbOfFin hI₃ 1) (u k) • σ₃.points (I₃.orderEmbOfFin hI₃ 1) :=
              hcomb.symm
        _ = (1 - simplexCoord σ₃ (I₃.orderEmbOfFin hI₃ 1) (u k)) • σ₃.points (I₃.orderEmbOfFin hI₃ 0) +
            simplexCoord σ₃ (I₃.orderEmbOfFin hI₃ 1) (u k) • σ₃.points (I₃.orderEmbOfFin hI₃ 1) := by
              rw [show simplexCoord σ₃ (I₃.orderEmbOfFin hI₃ 0) (u k) =
                1 - simplexCoord σ₃ (I₃.orderEmbOfFin hI₃ 1) (u k) by linarith]
        _ = p + simplexCoord σ₃ (I₃.orderEmbOfFin hI₃ 1) (u k) • (q - p) := by
              change _ = σ₃.points (I₃.orderEmbOfFin hI₃ 0) +
                simplexCoord σ₃ (I₃.orderEmbOfFin hI₃ 1) (u k) •
                  (σ₃.points (I₃.orderEmbOfFin hI₃ 1) - σ₃.points (I₃.orderEmbOfFin hI₃ 0))
              module
  obtain ⟨p, d, hd⟩ := hline
  obtain ⟨t0, ht0⟩ := hd 0
  obtain ⟨t1, ht1⟩ := hd 1
  obtain ⟨t2, ht2⟩ := hd 2
  have h1 : u 1 - u 0 = (t1 - t0) • d := by rw [ht1, ht0]; module
  have h2 : u 2 - u 0 = (t2 - t0) • d := by rw [ht2, ht0]; module
  by_cases h10 : t1 - t0 = 0
  · have hz := Fintype.linearIndependent_iff.mp hu_li ![1, 0] (by
      rw [Fin.sum_univ_two]; simp [h1, h10]) 0
    norm_num at hz
  · have hz := Fintype.linearIndependent_iff.mp hu_li ![t2 - t0, -(t1 - t0)] (by
      rw [Fin.sum_univ_two]; simp [h1, h2]; module) 1
    exact h10 (neg_eq_zero.mp hz)

private lemma face_subset_frontier {F D : Set Ambient} (hF : IsTetrahedronFace 2 F D) :
    F ⊆ frontier D := by
  rcases hF with ⟨σ, I, hI, rfl, rfl⟩
  intro x hx
  obtain ⟨hnn, hzero⟩ := (mem_face_iff σ hI x).mp hx
  have hne : ∃ i : Fin 4, i ∉ I := by
    by_contra hall
    have hIeq : I = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun i => by
      by_contra hi; exact hall ⟨i, hi⟩)
    rw [hIeq] at hI
    have : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
    omega
  obtain ⟨i, hi⟩ := hne
  exact (mem_frontier_iff σ x).mpr ⟨hnn, i, hzero i hi⟩

private lemma frontier_eq_sUnion_two_faces {D : Set Ambient} (hD : IsTetrahedron D) :
    ⋃₀ {F : Set Ambient | IsTetrahedronFace 2 F D} = frontier D := by
  rcases hD with ⟨σ, rfl⟩
  ext x
  constructor
  · rintro ⟨F, hF, hx⟩
    exact face_subset_frontier hF hx
  · intro hx
    obtain ⟨hnn, i, hi⟩ := (mem_frontier_iff σ x).mp hx
    let I : Finset (Fin 4) := Finset.univ.erase i
    have hI : I.card = 2 + 1 := by simp [I]
    refine ⟨(σ.face hI).closedInterior, ⟨σ, I, hI, rfl, rfl⟩, ?_⟩
    exact (mem_face_iff σ hI x).mpr ⟨hnn, fun j hj => by
      have hjeq : j = i := by
        by_contra hne
        exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
      exact hjeq ▸ hi⟩

private lemma boundaryFaces_pair_eq_frontier_union {A B : Set Ambient}
    (hA : IsTetrahedron A) (hB : IsTetrahedron B)
    (hno : ∀ F, IsTetrahedronFace 2 F A → IsTetrahedronFace 2 F B → False) :
    ⋃₀ boundaryFaces ({A, B} : Set (Set Ambient)) = frontier A ∪ frontier B := by
  have hmem : ∀ F, F ∈ boundaryFaces ({A, B} : Set (Set Ambient)) ↔
      IsTetrahedronFace 2 F A ∨ IsTetrahedronFace 2 F B := by
    intro F
    constructor
    · rintro ⟨D, ⟨hD, hFD⟩, _⟩
      rcases hD with rfl | rfl
      · exact Or.inl hFD
      · exact Or.inr hFD
    · rintro (hFA | hFB)
      · refine ⟨A, ⟨by simp, hFA⟩, fun D ⟨hD, hFD⟩ => ?_⟩
        rcases hD with rfl | rfl
        · rfl
        · exact (hno F hFA hFD).elim
      · refine ⟨B, ⟨by simp, hFB⟩, fun D ⟨hD, hFD⟩ => ?_⟩
        rcases hD with rfl | rfl
        · exact (hno F hFD hFB).elim
        · rfl
  ext x
  simp only [Set.mem_sUnion, hmem, Set.mem_union]
  rw [← frontier_eq_sUnion_two_faces hA, ← frontier_eq_sUnion_two_faces hB]
  simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨F, hFA | hFB, hx⟩
    · exact Or.inl ⟨F, hFA, hx⟩
    · exact Or.inr ⟨F, hFB, hx⟩
  · rintro (⟨F, hFA, hx⟩ | ⟨F, hFB, hx⟩)
    · exact ⟨F, Or.inl hFA, hx⟩
    · exact ⟨F, Or.inr hFB, hx⟩

private lemma two_face_not_both_of_disjoint {F A B : Set Ambient}
    (hd : A ∩ B = ∅) (hFA : IsTetrahedronFace 2 F A) (hFB : IsTetrahedronFace 2 F B) : False := by
  rcases hFA with ⟨σ₁, I₁, hI₁, hA₁, rfl⟩
  rcases hFB with ⟨σ₂, I₂, hI₂, hB₂, hF₂⟩
  let x := (σ₁.face hI₁).points 0
  have hxF : x ∈ (σ₁.face hI₁).closedInterior := (mem_face_iff σ₁ hI₁ x).mpr ⟨
    fun i => by dsimp [x]; rw [simplexCoord_face_point]; split_ifs <;> norm_num,
    fun i hi => by
      dsimp [x]; rw [simplexCoord_face_point]
      simp [show i ≠ I₁.orderEmbOfFin hI₁ 0 from fun h' => hi (h' ▸ I₁.orderEmbOfFin_mem hI₁ 0)]⟩
  have hxA : x ∈ A := hA₁ ▸ (mem_closedInterior_iff σ₁ x).mpr ((mem_face_iff σ₁ hI₁ x).mp hxF).1
  have hxB : x ∈ B := hB₂ ▸ (mem_closedInterior_iff σ₂ x).mpr ((mem_face_iff σ₂ hI₂ x).mp (hF₂ ▸ hxF)).1
  exact Set.notMem_empty x (hd ▸ ⟨hxA, hxB⟩)

private lemma sphere_diff_singleton_isConnected (q : Ambient) (hq : q ∈ Metric.sphere (0 : Ambient) 1) :
    IsConnected (Metric.sphere (0 : Ambient) 1 \ {q}) := by
  have hqn : ‖q‖ = 1 := by simpa [Metric.mem_sphere] using hq
  have hneg : -q ∈ Metric.sphere (0 : Ambient) 1 \ {q} := by
    refine ⟨by simpa [Metric.mem_sphere] using hqn, fun h => ?_⟩
    have : q = 0 := by
      have h2 : (2 : ℝ) • q = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h.symm
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [this, norm_zero] at hqn
    norm_num at hqn
  have hpc : IsPathConnected (Metric.sphere (0 : Ambient) 1 \ {q}) := by
    refine ⟨-q, hneg, ?_⟩
    intro x hx
    have hxn : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx.1
    have hxq : x ≠ q := fun h => hx.2 h
    have hne0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • (-q) + t • x ≠ 0 := by
      intro t ht hzero
      have h1 : t • x = (1 - t) • q := by
        have := eq_neg_of_add_eq_zero_right hzero
        simpa [smul_neg] using this
      have hn : |t| * ‖x‖ = |1 - t| * ‖q‖ := by
        have := congrArg norm h1
        simpa [norm_smul] using this
      rw [hxn, hqn, mul_one, mul_one, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hn
      have ht_half : t = 1 / 2 := by linarith
      rw [ht_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
      have : x = q := smul_right_injective Ambient (by norm_num : (1 / 2 : ℝ) ≠ 0) h1
      exact hxq this
    have hneq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(1 - t) • (-q) + t • x‖⁻¹ • ((1 - t) • (-q) + t • x) ≠ q := by
      intro t ht heq
      set v := (1 - t) • (-q) + t • x
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr (hne0 t ht)
      have hv : v = ‖v‖ • q := by
        calc v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
          _ = ‖v‖ • q := by rw [heq]
      have htx : t • x = (‖v‖ + (1 - t)) • q := by
        calc t • x = v + (1 - t) • q := by dsimp [v]; module
          _ = ‖v‖ • q + (1 - t) • q := congrArg (fun w => w + (1 - t) • q) hv
          _ = (‖v‖ + (1 - t)) • q := by rw [add_smul]
      have hn : t = ‖v‖ + (1 - t) := by
        have h := congrArg norm htx
        rw [norm_smul, norm_smul, hxn, hqn, mul_one, mul_one, Real.norm_of_nonneg ht.1,
          Real.norm_of_nonneg (by linarith [ht.2] : 0 ≤ ‖v‖ + (1 - t))] at h
        exact h
      have ht_pos : 0 < t := by linarith [ht.2]
      rw [← hn] at htx
      exact hxq (smul_right_injective Ambient ht_pos.ne' htx)
    refine ⟨{
      toFun := fun t => ‖(1 - t.val) • (-q) + t.val • x‖⁻¹ • ((1 - t.val) • (-q) + t.val • x)
      continuous_toFun := by
        have hv : Continuous (fun t : unitInterval => (1 - t.val) • (-q) + t.val • x) :=
          ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const)
        exact (hv.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hne0 t.val t.property))).smul hv
      source' := by simp [hqn]
      target' := by simp [hxn]
    }, ?_⟩
    intro t
    have hv : (1 - t.val) • (-q) + t.val • x ≠ 0 := hne0 t.val t.property
    change ‖(1 - t.val) • (-q) + t.val • x‖⁻¹ • ((1 - t.val) • (-q) + t.val • x) ∈
      Metric.sphere (0 : Ambient) 1 \ {q}
    rw [Set.mem_sdiff, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    exact ⟨rfl, hneq t.val t.property⟩
  exact hpc.isConnected

private lemma frontier_nonempty_diff {D : Set Ambient} (hD : IsTetrahedron D) (p : Ambient) :
    ∃ x ∈ frontier D, x ≠ p := by
  rcases hD with ⟨σ, rfl⟩
  have hmem : ∀ k : Fin 4, σ.points k ∈ frontier σ.closedInterior := fun k =>
    (mem_frontier_iff σ (σ.points k)).mpr ⟨
      fun i => by rw [simplexCoord_point]; split_ifs <;> norm_num,
      if k = 0 then 1 else 0, by
        rw [simplexCoord_point]; fin_cases k <;> simp⟩
  by_cases h0 : σ.points 0 = p
  · exact ⟨σ.points 1, hmem 1, fun h1 => σ.independent.injective.ne (by decide : (1 : Fin 4) ≠ 0) (h1.trans h0.symm)⟩
  · exact ⟨σ.points 0, hmem 0, h0⟩

private lemma not_homeo_sphere_of_disjoint {A B : Set Ambient}
    (hA : IsTetrahedron A) (hB : IsTetrahedron B) (hd : A ∩ B = ∅)
    (he : Nonempty ((⋃₀ boundaryFaces ({A, B} : Set (Set Ambient)) : Set Ambient) ≃ₜ
      Metric.sphere (0 : Ambient) 1)) : False := by
  obtain ⟨e⟩ := he
  have hEq : ⋃₀ boundaryFaces ({A, B} : Set (Set Ambient)) = frontier A ∪ frontier B :=
    boundaryFaces_pair_eq_frontier_union hA hB (fun F hFA hFB =>
      two_face_not_both_of_disjoint hd hFA hFB)
  let e' : (frontier A ∪ frontier B : Set Ambient) ≃ₜ Metric.sphere (0 : Ambient) 1 :=
    (Homeomorph.setCongr hEq.symm).trans e
  have hconn_sph_space : ConnectedSpace (Metric.sphere (0 : Ambient) 1) := by
    have hpc : IsPathConnected (Metric.sphere (0 : Ambient) 1) := by
      let q0 : Ambient := mkAmb 0 0 1
      have hq0 : q0 ∈ Metric.sphere (0 : Ambient) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        have : ‖q0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num [q0]
        nlinarith [norm_nonneg q0]
      let q1 : Ambient := mkAmb 1 0 0
      have hq1 : q1 ∈ Metric.sphere (0 : Ambient) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        have : ‖q1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num [q1]
        nlinarith [norm_nonneg q1]
      have hq01 : q1 ≠ q0 := fun h => by
        have := congrArg (fun u : Ambient => u 0) h; norm_num [q0, q1] at this
      have hnq0 : -q0 ∈ Metric.sphere (0 : Ambient) 1 := by simpa [Metric.mem_sphere] using hq0
      have hjoin_neg : ∀ x ∈ Metric.sphere (0 : Ambient) 1, x ≠ q0 →
          JoinedIn (Metric.sphere (0 : Ambient) 1) (-q0) x := by
        intro x hx hxq
        have hconn_d : IsConnected (Metric.sphere (0 : Ambient) 1 \ {q0}) :=
          sphere_diff_singleton_isConnected q0 hq0
        -- Join via the explicit normalized-segment path!
        have hqn : ‖q0‖ = 1 := by simpa [Metric.mem_sphere] using hq0
        have hxn : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
        have hne0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • (-q0) + t • x ≠ 0 := by
          intro t ht hzero
          have h1 : t • x = (1 - t) • q0 := by
            have := eq_neg_of_add_eq_zero_right hzero
            simpa [smul_neg] using this
          have hn : t = 1 - t := by
            have h := congrArg norm h1
            rw [norm_smul, norm_smul, hxn, hqn, mul_one, mul_one, Real.norm_of_nonneg ht.1,
              Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at h; exact h
          have ht_half : t = 1 / 2 := by linarith
          rw [ht_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
          exact hxq (smul_right_injective Ambient (by norm_num : (1 / 2 : ℝ) ≠ 0) h1)
        refine ⟨{
          toFun := fun t => ‖(1 - t.val) • (-q0) + t.val • x‖⁻¹ • ((1 - t.val) • (-q0) + t.val • x)
          continuous_toFun := by
            have hv : Continuous (fun t : unitInterval => (1 - t.val) • (-q0) + t.val • x) :=
              ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
                (continuous_subtype_val.smul continuous_const)
            exact (hv.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hne0 t.val t.property))).smul hv
          source' := by simp [hqn]
          target' := by simp [hxn]
        }, fun t => by
          have hv := hne0 t.val t.property
          rw [Metric.mem_sphere, dist_zero_right]
          show ‖‖(1 - t.val) • (-q0) + t.val • x‖⁻¹ • ((1 - t.val) • (-q0) + t.val • x)‖ = 1
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
      refine ⟨-q0, hnq0, fun x hx => ?_⟩
      by_cases hxq : x = q0
      · subst hxq
        have hj1 : JoinedIn (Metric.sphere (0 : Ambient) 1) (-q0) q1 := hjoin_neg q1 hq1 hq01
        have hj2 : JoinedIn (Metric.sphere (0 : Ambient) 1) q1 q0 := by
          have hq1n : ‖q1‖ = 1 := by simpa [Metric.mem_sphere] using hq1
          have hq0n : ‖q0‖ = 1 := by simpa [Metric.mem_sphere] using hq0
          have hne0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • q1 + t • q0 ≠ 0 := by
            intro t _ hz
            have hz0 := congrArg (fun u : Ambient => u 0) hz
            have hz2 := congrArg (fun u : Ambient => u 2) hz
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
              mkAmb_apply_zero, mkAmb_apply_two, q0, q1] at hz0 hz2
            linarith
          exact ⟨{
            toFun := fun t => ‖(1 - t.val) • q1 + t.val • q0‖⁻¹ • ((1 - t.val) • q1 + t.val • q0)
            continuous_toFun := by
              have hv : Continuous (fun t : unitInterval => (1 - t.val) • q1 + t.val • q0) :=
                ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
                  (continuous_subtype_val.smul continuous_const)
              exact (hv.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hne0 t.val t.property))).smul hv
            source' := by simp [hq1n]
            target' := by simp [hq0n]
          }, fun t => by
            have hv := hne0 t.val t.property
            rw [Metric.mem_sphere, dist_zero_right]
            show ‖‖(1 - t.val) • q1 + t.val • q0‖⁻¹ • ((1 - t.val) • q1 + t.val • q0)‖ = 1
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
        exact hj1.trans hj2
      · exact hjoin_neg x hx hxq
    exact isConnected_iff_connectedSpace.mp hpc.isConnected
  have hconn_X : IsPreconnected (frontier A ∪ frontier B : Set Ambient) := by
    have hpre : IsPreconnected
        ((fun y : Metric.sphere (0 : Ambient) 1 => (e'.symm y).val) '' Set.univ) :=
      hconn_sph_space.toPreconnectedSpace.isPreconnected_univ.image _
        (continuous_subtype_val.comp e'.symm.continuous).continuousOn
    have himg : ((fun y : Metric.sphere (0 : Ambient) 1 => (e'.symm y).val) '' Set.univ) =
        frontier A ∪ frontier B := by
      ext x; constructor
      · rintro ⟨y, _, rfl⟩; exact (e'.symm y).property
      · intro hx; exact ⟨e' ⟨x, hx⟩, Set.mem_univ _, by simp [e'.symm_apply_apply]⟩
    exact himg ▸ hpre
  obtain ⟨a, ha, _⟩ := frontier_nonempty_diff hA 0
  obtain ⟨b, hb, _⟩ := frontier_nonempty_diff hB 0
  have hAc : IsClosed A := by rcases hA with ⟨σ, rfl⟩; exact σ.isCompact_closedInterior.isClosed
  have hBc : IsClosed B := by rcases hB with ⟨σ, rfl⟩; exact σ.isCompact_closedInterior.isClosed
  have hdisj : ∀ x, x ∈ frontier A → x ∈ frontier B → False := fun x hxA hxB =>
    Set.notMem_empty x (hd ▸ ⟨hAc.closure_eq ▸ frontier_subset_closure hxA,
      hBc.closure_eq ▸ frontier_subset_closure hxB⟩)
  have hsub := hconn_X (frontier B)ᶜ (frontier A)ᶜ
    isClosed_frontier.isOpen_compl isClosed_frontier.isOpen_compl
    (by
      intro x hx
      rcases hx with hxA | hxB
      · exact Or.inl (fun hxB => hdisj x hxA hxB)
      · exact Or.inr (fun hxA => hdisj x hxA hxB))
    ⟨a, Or.inl ha, fun haB => hdisj a ha haB⟩
    ⟨b, Or.inr hb, fun hbA => hdisj b hbA hb⟩
  obtain ⟨x, hx, hxB, hxA⟩ := hsub
  rcases hx with hx' | hx'
  · exact hxA hx'
  · exact hxB hx'

private lemma not_homeo_sphere_of_vertex {A B : Set Ambient}
    (hA : IsTetrahedron A) (hB : IsTetrahedron B) (hAB : IsTetrahedronFace 0 (A ∩ B) A)
    (he : Nonempty ((⋃₀ boundaryFaces ({A, B} : Set (Set Ambient)) : Set Ambient) ≃ₜ
      Metric.sphere (0 : Ambient) 1)) : False := by
  obtain ⟨e⟩ := he
  have hEq : ⋃₀ boundaryFaces ({A, B} : Set (Set Ambient)) = frontier A ∪ frontier B :=
    boundaryFaces_pair_eq_frontier_union hA hB (fun F hFA hFB =>
      two_face_not_subset_low_face (by omega) hFA hFB hAB)
  let e' : (frontier A ∪ frontier B : Set Ambient) ≃ₜ Metric.sphere (0 : Ambient) 1 :=
    (Homeomorph.setCongr hEq.symm).trans e
  have hAc : IsClosed A := by rcases hA with ⟨σ, rfl⟩; exact σ.isCompact_closedInterior.isClosed
  have hBc : IsClosed B := by rcases hB with ⟨σ, rfl⟩; exact σ.isCompact_closedInterior.isClosed
  obtain ⟨p, hp⟩ : ∃ p : Ambient, A ∩ B = {p} := by
    rcases hAB with ⟨σ, I, hI, _, hcap⟩
    refine ⟨(σ.face hI).points 0, ?_⟩
    rw [hcap]
    ext x
    rw [mem_face_iff σ hI x, Set.mem_singleton_iff]
    have hIeq : I = {I.orderEmbOfFin hI 0} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨I.orderEmbOfFin_mem hI 0, fun y hy =>
        Finset.card_le_one.mp (by omega) y hy _ (I.orderEmbOfFin_mem hI 0)⟩
    constructor
    · rintro ⟨_, hzero⟩
      have hsum : simplexCoord σ (I.orderEmbOfFin hI 0) x = 1 := by
        rw [← Finset.sum_singleton (f := fun i => simplexCoord σ i x), ← hIeq,
          ← simplexCoord_sum σ x]
        exact Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => hzero i hi)
      rw [← simplexCoord_comb σ x]
      have hcomb : ∑ i : Fin 4, simplexCoord σ i x • σ.points i =
          ∑ i ∈ I, simplexCoord σ i x • σ.points i :=
        (Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by simp [hzero i hi])).symm
      rw [hcomb]
      have hsing : ∑ i ∈ I, simplexCoord σ i x • σ.points i =
          simplexCoord σ (I.orderEmbOfFin hI 0) x • σ.points (I.orderEmbOfFin hI 0) :=
        Finset.sum_eq_single (I.orderEmbOfFin hI 0)
          (fun b hb hne => by
            have : b ∈ ({I.orderEmbOfFin hI 0} : Finset (Fin 4)) := hIeq ▸ hb
            exact (hne (Finset.mem_singleton.mp this)).elim)
          (fun hnot => (hnot (I.orderEmbOfFin_mem hI 0)).elim)
      rw [hsing, hsum, one_smul]
      rfl
    · rintro rfl
      refine ⟨fun i => by rw [simplexCoord_face_point]; split_ifs <;> norm_num, fun i hi => ?_⟩
      rw [simplexCoord_face_point]
      simp [show i ≠ I.orderEmbOfFin hI 0 from fun h' => hi (h' ▸ I.orderEmbOfFin_mem hI 0)]
  have hp_mem : p ∈ frontier A ∪ frontier B := by
    have hpAB : p ∈ A ∩ B := hp.symm ▸ Set.mem_singleton p
    rcases hA with ⟨σ, rfl⟩
    left
    have hpA : p ∈ σ.closedInterior := hpAB.1
    by_contra hnot
    have hint : p ∈ interior σ.closedInterior := by
      have : p ∈ closure σ.closedInterior := subset_closure hpA
      exact Classical.byContradiction (fun hni => hnot ⟨this, hni⟩)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hBne : ∃ q ∈ B, q ≠ p := by
      obtain ⟨q, hq, hqp⟩ := frontier_nonempty_diff hB p
      exact ⟨q, hBc.closure_eq ▸ frontier_subset_closure hq, hqp⟩
    obtain ⟨q, hqB, hqp⟩ := hBne
    have hqp_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqp)
    let t : ℝ := min 1 (r / (2 * ‖q - p‖))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hr (by positivity))
    have ht1 : t ≤ 1 := min_le_left _ _
    let w : Ambient := (1 - t) • p + t • q
    have hwB : w ∈ B := by
      have hconvB : Convex ℝ B := by
        rcases hB with ⟨τ, rfl⟩; rw [← τ.convexHull_eq_closedInterior]; exact convex_convexHull ℝ _
      exact hconvB hpAB.2 hqB (sub_nonneg.mpr ht1) ht0.le (by ring)
    have hwA : w ∈ σ.closedInterior := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, show w - p = t • (q - p) by dsimp [w]; module,
        norm_smul, Real.norm_of_nonneg ht0.le]
      calc t * ‖q - p‖ ≤ (r / (2 * ‖q - p‖)) * ‖q - p‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ = r / 2 := by have := hqp_pos.ne'; field_simp
        _ < r := half_lt_self hr
    have hwp : w = p := Set.mem_singleton_iff.mp (hp ▸ ⟨hwA, hwB⟩)
    have : t • (q - p) = 0 := by
      have hwsub : w - p = t • (q - p) := by dsimp [w]; module
      rw [← hwsub, hwp, sub_self]
    exact hqp (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left ht0.ne'))
  let q : Ambient := (e' ⟨p, hp_mem⟩).val
  have hq : q ∈ Metric.sphere (0 : Ambient) 1 := (e' ⟨p, hp_mem⟩).property
  have hconn_X : IsPreconnected ((frontier A ∪ frontier B) \ {p} : Set Ambient) := by
    let f : (Metric.sphere (0 : Ambient) 1 \ {q} : Set Ambient) → Ambient :=
      fun y => (e'.symm ⟨y.val, y.property.1⟩).val
    have hf : Continuous f :=
      continuous_subtype_val.comp (e'.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
    have himg : ((frontier A ∪ frontier B) \ {p} : Set Ambient) = f '' Set.univ := by
      ext x
      constructor
      · rintro ⟨hx, hxp⟩
        refine ⟨⟨(e' ⟨x, hx⟩).val, (e' ⟨x, hx⟩).property, fun hxq => ?_⟩, Set.mem_univ _, ?_⟩
        · exact hxp (congrArg Subtype.val (e'.injective (Subtype.ext hxq)))
        · dsimp [f]; simp [e'.symm_apply_apply]
      · rintro ⟨⟨y, hy, hyq⟩, _, rfl⟩
        refine ⟨(e'.symm ⟨y, hy⟩).property, fun hxp => hyq ?_⟩
        have : e'.symm ⟨y, hy⟩ = ⟨p, hp_mem⟩ := Subtype.ext hxp
        exact congrArg Subtype.val (by simpa [e'.apply_symm_apply] using congrArg e' this)
    rw [himg]
    have hconn_sub : ConnectedSpace (Metric.sphere (0 : Ambient) 1 \ {q} : Set Ambient) :=
      isConnected_iff_connectedSpace.mp (sphere_diff_singleton_isConnected q hq)
    exact hconn_sub.toPreconnectedSpace.isPreconnected_univ.image f hf.continuousOn
  obtain ⟨a, ha, hap⟩ := frontier_nonempty_diff hA p
  obtain ⟨b, hb, hbp⟩ := frontier_nonempty_diff hB p
  have hsub := hconn_X (frontier B)ᶜ (frontier A)ᶜ
    isClosed_frontier.isOpen_compl isClosed_frontier.isOpen_compl
    (by
      intro x ⟨hx, hxp⟩
      rcases hx with hxA | hxB
      · left; intro hxB
        exact hxp (Set.mem_singleton_iff.mp (hp ▸
          ⟨hAc.closure_eq ▸ frontier_subset_closure hxA, hBc.closure_eq ▸ frontier_subset_closure hxB⟩))
      · right; intro hxA
        exact hxp (Set.mem_singleton_iff.mp (hp ▸
          ⟨hAc.closure_eq ▸ frontier_subset_closure hxA, hBc.closure_eq ▸ frontier_subset_closure hxB⟩)))
    ⟨a, ⟨Or.inl ha, hap⟩, fun haB =>
      hap (Set.mem_singleton_iff.mp (hp ▸
        ⟨hAc.closure_eq ▸ frontier_subset_closure ha, hBc.closure_eq ▸ frontier_subset_closure haB⟩))⟩
    ⟨b, ⟨Or.inr hb, hbp⟩, fun hbA =>
      hbp (Set.mem_singleton_iff.mp (hp ▸
        ⟨hAc.closure_eq ▸ frontier_subset_closure hbA, hBc.closure_eq ▸ frontier_subset_closure hb⟩))⟩
  obtain ⟨x, ⟨hx, _⟩, hxB, hxA⟩ := hsub
  rcases hx with hx' | hx'
  · exact hxA hx'
  · exact hxB hx'



private lemma exp_mul_I_eq_iff (a b : ℝ) :
    Complex.exp (↑a * Complex.I) = Complex.exp (↑b * Complex.I) ↔ ∃ k : ℤ, a - b = 2 * π * k := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
      Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at this
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat, mul_zero, sub_zero, zero_mul, add_zero] at this
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h : (a : ℂ) = (b : ℂ) + (k : ℂ) * (2 * (π : ℂ)) := by exact_mod_cast (by linarith : a = b + k * (2 * π))
    rw [h]
    ring

private lemma circle_arg_lift {u : ℂ} (hu : ‖u‖ = 1) (hnear : ‖u - 1‖ < 1) :
    u ∈ Complex.slitPlane ∧ Complex.exp (↑(Complex.arg u) * Complex.I) = u := by
  have hre : 0 < u.re := by
    have h1 : |(u - 1).re| ≤ ‖u - 1‖ := Complex.abs_re_le_norm (u - 1)
    have h2 : (u - 1).re = u.re - 1 := by simp
    have h3 : -1 < (u - 1).re := (abs_lt.mp (h1.trans_lt hnear)).1
    linarith
  refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inl hre), ?_⟩
  have hpolar := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul] at hpolar
  exact hpolar

private lemma unit_circle_lift_step {f : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Set.Icc a c))
    (hnorm : ∀ t ∈ Set.Icc a c, ‖f t‖ = 1)
    (hnear : ∀ t ∈ Set.Icc b c, ‖f t - f b‖ < 1)
    {θ : ℝ → ℝ} (hθc : ContinuousOn θ (Set.Icc a b))
    (hθl : ∀ t ∈ Set.Icc a b, Complex.exp (↑(θ t) * Complex.I) = f t) :
    ∃ θ' : ℝ → ℝ, ContinuousOn θ' (Set.Icc a c) ∧
      ∀ t ∈ Set.Icc a c, Complex.exp (↑(θ' t) * Complex.I) = f t := by
  let g : ℝ → ℝ := fun t => θ b + Complex.arg (f t / f b)
  let θ' : ℝ → ℝ := fun t => if t ≤ b then θ t else g t
  have hq_norm : ∀ t ∈ Set.Icc b c, ‖f t / f b‖ = 1 := fun t ht => by
    rw [norm_div, hnorm t ⟨hab.trans ht.1, ht.2⟩, hnorm b ⟨hab, hbc⟩, div_one]
  have hq_near : ∀ t ∈ Set.Icc b c, ‖f t / f b - 1‖ < 1 := fun t ht => by
    have hfb : f b ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm b ⟨hab, hbc⟩]; norm_num)
    rw [show f t / f b - 1 = (f t - f b) / f b by field_simp, norm_div, hnorm b ⟨hab, hbc⟩, div_one]
    exact hnear t ht
  have hgb : g b = θ b := by
    have hfb : f b ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm b ⟨hab, hbc⟩]; norm_num)
    simp [g, div_self hfb]
  have hgc : ContinuousOn g (Set.Icc b c) := by
    refine continuousOn_const.add ?_
    have hq_cont : ContinuousOn (fun t => f t / f b) (Set.Icc b c) :=
      (hf.mono (Set.Icc_subset_Icc hab le_rfl)).div_const (f b)
    intro t ht
    have hmem : f t / f b ∈ Complex.slitPlane := (circle_arg_lift (hq_norm t ht) (hq_near t ht)).1
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun t => f t / f b)
      (Complex.continuousAt_arg hmem) (hq_cont t ht)
  have hθ'_left : ContinuousOn θ' (Set.Icc a b) :=
    hθc.congr (fun t ht => by simp [θ', ht.2])
  have hθ'_right : ContinuousOn θ' (Set.Icc b c) :=
    hgc.congr (fun t ht => by
      dsimp [θ']
      split_ifs with hle
      · have : t = b := le_antisymm hle ht.1
        rw [this, hgb]
      · rfl)
  have hθ'_cont : ContinuousOn θ' (Set.Icc a c) := by
    have hunion : Set.Icc a c = Set.Icc a b ∪ Set.Icc b c := (Set.Icc_union_Icc_eq_Icc hab hbc).symm
    rw [hunion]
    exact hθ'_left.union_of_isClosed hθ'_right isClosed_Icc isClosed_Icc
  refine ⟨θ', hθ'_cont, fun t ht => ?_⟩
  dsimp [θ']
  split_ifs with hle
  · exact hθl t ⟨ht.1, hle⟩
  · have htb : t ∈ Set.Icc b c := ⟨le_of_not_ge hle, ht.2⟩
    have harg := (circle_arg_lift (hq_norm t htb) (hq_near t htb)).2
    have hfb : f b ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm b ⟨hab, hbc⟩]; norm_num)
    dsimp [g]
    push_cast
    rw [add_mul, Complex.exp_add, hθl b ⟨hab, le_rfl⟩, harg, mul_div_cancel₀ _ hfb]

private lemma unit_circle_lift {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hnorm : ∀ t ∈ Set.Icc 0 1, ‖f t‖ = 1) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc 0 1, Complex.exp (↑(θ t) * Complex.I) = f t := by
  have hunif : UniformContinuousOn f (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp hunif 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have : N = 0 := by omega
    rw [this] at hN
    linarith [div_pos zero_lt_one hδ]
  have hstep_lt : (1 : ℝ) / N < δ := by
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hNr]
    have := (div_lt_iff₀ hδ).mp hN
    linarith
  have hind : ∀ m : ℕ, m ≤ N →
      ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc 0 ((m : ℝ) / N)) ∧
        ∀ t ∈ Set.Icc 0 ((m : ℝ) / N), Complex.exp (↑(θ t) * Complex.I) = f t := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun _ => Complex.arg (f 0), continuousOn_const, fun t ht => ?_⟩
      simp only [Nat.cast_zero, zero_div] at ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      rw [ht0]
      have hpolar := Complex.norm_mul_exp_arg_mul_I (f 0)
      rw [hnorm 0 ⟨le_rfl, zero_le_one⟩, Complex.ofReal_one, one_mul] at hpolar
      exact hpolar
    | succ m ih =>
      obtain ⟨θ, hθc, hθl⟩ := ih (Nat.le_of_succ_le hm)
      have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hm_le : (m : ℝ) / N ≤ ((m + 1 : ℕ) : ℝ) / N := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hNr.le
      have hmp_le : ((m + 1 : ℕ) : ℝ) / N ≤ 1 := by
        rw [div_le_one hNr]; exact_mod_cast hm
      refine unit_circle_lift_step (by positivity) hm_le
        (hf.mono (Set.Icc_subset_Icc le_rfl hmp_le))
        (fun t ht => hnorm t ⟨ht.1, ht.2.trans hmp_le⟩)
        (fun t ht => ?_) hθc hθl
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(by positivity : (0 : ℝ) ≤ (m : ℝ) / N).trans ht.1,
        ht.2.trans hmp_le⟩
      have hb_mem : (m : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hm_le.trans hmp_le⟩
      have hd : dist t ((m : ℝ) / N) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have : ((m + 1 : ℕ) : ℝ) / N - (m : ℝ) / N = 1 / N := by push_cast; ring
        linarith [ht.2, this, hstep_lt]
      simpa [dist_eq_norm] using hdist t ht_mem ((m : ℝ) / N) hb_mem hd
  have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hN_pos.ne')
  obtain ⟨θ, hθc, hθl⟩ := hind N le_rfl
  rw [hNN] at hθc hθl
  exact ⟨θ, hθc, hθl⟩

private lemma lift_increment_unique {θ₁ θ₂ : ℝ → ℝ}
    (hc₁ : ContinuousOn θ₁ (Set.Icc 0 1)) (hc₂ : ContinuousOn θ₂ (Set.Icc 0 1))
    (heq : ∀ t ∈ Set.Icc 0 1, Complex.exp (↑(θ₁ t) * Complex.I) = Complex.exp (↑(θ₂ t) * Complex.I)) :
    θ₁ 1 - θ₁ 0 = θ₂ 1 - θ₂ 0 := by
  let g : ℝ → ℝ := fun t => (θ₁ t - θ₂ t) / (2 * π)
  have hgc : ContinuousOn g (Set.Icc 0 1) := (hc₁.sub hc₂).div_const (2 * π)
  have hg_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, g t = k := fun t ht => by
    obtain ⟨k, hk⟩ := (exp_mul_I_eq_iff (θ₁ t) (θ₂ t)).mp (heq t ht)
    refine ⟨k, ?_⟩
    dsimp [g]
    rw [hk]
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    field_simp
  have hg_eq : g 0 = g 1 := by
    by_contra hne
    obtain ⟨k0, hk0⟩ := hg_int 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨k1, hk1⟩ := hg_int 1 ⟨zero_le_one, le_rfl⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmid : ((k0 : ℝ) + 1 / 2) ∈ Set.Icc (g 0) (g 1) := by
        have : k0 < k1 := by exact_mod_cast (by linarith [hk0, hk1] : (k0 : ℝ) < k1)
        have : (k0 : ℝ) + 1 ≤ k1 := by exact_mod_cast Int.add_one_le_of_lt this
        exact ⟨by linarith [hk0], by linarith [hk1]⟩
      obtain ⟨t, ht, hgt'⟩ := intermediate_value_Icc zero_le_one hgc hmid
      obtain ⟨kt, hkt⟩ := hg_int t ht
      have hhalf : (kt : ℝ) - k0 = 1 / 2 := by linarith [hkt, hgt']
      have h2 : (2 * (kt - k0) : ℝ) = 1 := by linarith
      have h2i : (2 : ℤ) * (kt - k0) = 1 := by exact_mod_cast h2
      omega
    · have hmid : ((k1 : ℝ) + 1 / 2) ∈ Set.Icc (g 1) (g 0) := by
        have : k1 < k0 := by exact_mod_cast (by linarith [hk0, hk1] : (k1 : ℝ) < k0)
        have : (k1 : ℝ) + 1 ≤ k0 := by exact_mod_cast Int.add_one_le_of_lt this
        exact ⟨by linarith [hk1], by linarith [hk0]⟩
      obtain ⟨t, ht, hgt'⟩ := intermediate_value_Icc' zero_le_one hgc hmid
      obtain ⟨kt, hkt⟩ := hg_int t ht
      have hhalf : (kt : ℝ) - k1 = 1 / 2 := by linarith [hkt, hgt']
      have h2 : (2 * (kt - k1) : ℝ) = 1 := by linarith
      have h2i : (2 : ℤ) * (kt - k1) = 1 := by exact_mod_cast h2
      omega
  dsimp [g] at hg_eq
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have h1 := mul_right_cancel₀ hpi ((div_eq_div_iff hpi hpi).mp hg_eq)
  linarith

private lemma lift_periodic_extend {f : ℝ → ℂ} (hper : ∀ x : ℝ, f (x + 1) = f x)
    {α : ℝ → ℝ} (hαc : ContinuousOn α (Set.Icc 0 1))
    (hαl : ∀ t ∈ Set.Icc 0 1, Complex.exp (↑(α t) * Complex.I) = f t)
    {d : ℤ} (hd : α 1 - α 0 = 2 * π * d) :
    ∃ A : ℝ → ℝ, Continuous A ∧
      (∀ x : ℝ, Complex.exp (↑(A x) * Complex.I) = f x) ∧
      (∀ x : ℝ, ∀ n : ℤ, A (x + n) = A x + 2 * π * d * n) := by
  let A : ℝ → ℝ := fun x => α (Int.fract x) + 2 * π * d * (⌊x⌋ : ℝ)
  have hper_int : ∀ x : ℝ, ∀ n : ℤ, f (x + n) = f x := fun x n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have : x + ((k + 1 : ℤ) : ℝ) = (x + (k : ℤ)) + 1 := by push_cast; ring
      rw [this, hper]
      exact ih
    | pred k ih =>
      have h1 := hper (x + ((-k - 1 : ℤ) : ℝ))
      have : x + ((-k - 1 : ℤ) : ℝ) + 1 = x + ((-k : ℤ) : ℝ) := by push_cast; ring
      rw [this, ih] at h1
      exact h1.symm
  have hA_on : ∀ k : ℤ, ∀ x ∈ Set.Icc (k : ℝ) (k + 1),
      A x = α (x - k) + 2 * π * d * k := fun k x hx => by
    dsimp [A]
    rcases lt_or_eq_of_le hx.2 with hlt | heq
    · have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hx.1, hlt⟩
      rw [Int.fract, hfl]
    · have hfl : ⌊x⌋ = k + 1 := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [heq], by push_cast; linarith [heq]⟩
      rw [Int.fract, hfl, heq]
      push_cast
      rw [show (k : ℝ) + 1 - ((k : ℝ) + 1) = 0 by ring, show (k : ℝ) + 1 - (k : ℝ) = 1 by ring]
      linarith [hd]
  have hAc : Continuous A := by
    rw [continuous_iff_continuousAt]
    intro x
    let k : ℤ := ⌊x⌋
    have hL : ContinuousOn A (Set.Icc ((k - 1 : ℤ) : ℝ) k) := by
      refine ((hαc.comp (continuousOn_id.sub continuousOn_const) (fun y hy => ?_)).add
        continuousOn_const).congr (fun y hy => hA_on (k - 1) y (by push_cast at hy ⊢; exact ⟨hy.1, by linarith [hy.2]⟩))
      change 0 ≤ y - ((k - 1 : ℤ) : ℝ) ∧ y - ((k - 1 : ℤ) : ℝ) ≤ 1
      push_cast at hy ⊢
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hR : ContinuousOn A (Set.Icc (k : ℝ) (k + 1)) := by
      refine ((hαc.comp (continuousOn_id.sub continuousOn_const) (fun y hy => ?_)).add
        continuousOn_const).congr (fun y hy => hA_on k y hy)
      change 0 ≤ y - (k : ℝ) ∧ y - (k : ℝ) ≤ 1
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hLR : ContinuousOn A (Set.Icc ((k - 1 : ℤ) : ℝ) (k + 1)) := by
      have hunion : Set.Icc ((k - 1 : ℤ) : ℝ) (k + 1) =
          Set.Icc ((k - 1 : ℤ) : ℝ) k ∪ Set.Icc (k : ℝ) (k + 1) :=
        (Set.Icc_union_Icc_eq_Icc (by push_cast; linarith) (by linarith)).symm
      rw [hunion]
      exact hL.union_of_isClosed hR isClosed_Icc isClosed_Icc
    exact hLR.continuousAt (Icc_mem_nhds
      (by push_cast; linarith [Int.floor_le x]) (Int.lt_floor_add_one x))
  refine ⟨A, hAc, fun x => ?_, fun x n => ?_⟩
  · dsimp [A]
    push_cast
    rw [add_mul, Complex.exp_add, hαl (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩]
    have h1 : Complex.exp ((2 * (π : ℂ) * (d : ℂ) * (⌊x⌋ : ℂ)) * Complex.I) = 1 := by
      rw [show (2 * (π : ℂ) * (d : ℂ) * (⌊x⌋ : ℂ)) * Complex.I =
        ((d * ⌊x⌋ : ℤ) : ℂ) * (2 * (π : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (d * ⌊x⌋)
    rw [h1, mul_one]
    have hx : Int.fract x + (⌊x⌋ : ℝ) = x := Int.fract_add_floor x
    rw [← hper_int (Int.fract x) ⌊x⌋, hx]
  · dsimp [A]
    rw [Int.fract_add_intCast, Int.floor_add_intCast]
    push_cast
    ring

private lemma winding_homotopy_invariant {F : ℝ × ℝ → ℂ}
    (hFc : ContinuousOn F (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hnorm : ∀ p ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1, ‖F p‖ = 1)
    (hloop : ∀ s ∈ Set.Icc 0 1, F (s, 0) = F (s, 1))
    {θ₀ θ₁ : ℝ → ℝ}
    (hc₀ : ContinuousOn θ₀ (Set.Icc 0 1)) (hc₁ : ContinuousOn θ₁ (Set.Icc 0 1))
    (hl₀ : ∀ t ∈ Set.Icc 0 1, Complex.exp (↑(θ₀ t) * Complex.I) = F (0, t))
    (hl₁ : ∀ t ∈ Set.Icc 0 1, Complex.exp (↑(θ₁ t) * Complex.I) = F (1, t)) :
    θ₀ 1 - θ₀ 0 = θ₁ 1 - θ₁ 0 := by
  have hlift : ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
      ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc 0 1, Complex.exp (↑(θ t) * Complex.I) = F (s, t) := fun s hs =>
    unit_circle_lift
      (hFc.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hs, ht⟩))
      (fun t ht => hnorm (s, t) ⟨hs, ht⟩)
  let W : ℝ → ℝ := fun s =>
    if hs : s ∈ Set.Icc (0 : ℝ) 1 then
      (hlift s hs).choose 1 - (hlift s hs).choose 0
    else 0
  have hW_eq : ∀ s (hs : s ∈ Set.Icc 0 1) {θ : ℝ → ℝ},
      ContinuousOn θ (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc 0 1, Complex.exp (↑(θ t) * Complex.I) = F (s, t)) →
      W s = θ 1 - θ 0 := fun s hs θ hθc hθl => by
    dsimp [W]
    rw [dif_pos hs]
    exact lift_increment_unique (hlift s hs).choose_spec.1 hθc
      (fun t ht => (hlift s hs).choose_spec.2 t ht |>.trans (hθl t ht).symm)
  have hunif : UniformContinuousOn F (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hFc
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp hunif 1 zero_lt_one
  have hW_loc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, |s - s'| < δ → W s' = W s := by
    intro s hs s' hs' hss'
    have hq_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F (s', t) / F (s, t)‖ = 1 := fun t ht => by
      rw [norm_div, hnorm (s', t) ⟨hs', ht⟩, hnorm (s, t) ⟨hs, ht⟩, div_one]
    have hq_near : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F (s', t) / F (s, t) - 1‖ < 1 := fun t ht => by
      have hf : F (s, t) ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm (s, t) ⟨hs, ht⟩]; norm_num)
      rw [show F (s', t) / F (s, t) - 1 = (F (s', t) - F (s, t)) / F (s, t) by field_simp,
        norm_div, hnorm (s, t) ⟨hs, ht⟩, div_one]
      have hd : dist (s', t) (s, t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_sub_comm]
        exact hss'
      simpa [dist_eq_norm] using hdist (s', t) ⟨hs', ht⟩ (s, t) ⟨hs, ht⟩ hd
    let β : ℝ → ℝ := fun t => Complex.arg (F (s', t) / F (s, t))
    have hβc : ContinuousOn β (Set.Icc 0 1) := by
      have hqc : ContinuousOn (fun t => F (s', t) / F (s, t)) (Set.Icc 0 1) :=
        (hFc.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hs', ht⟩)).div
          (hFc.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hs, ht⟩))
          (fun t ht => norm_ne_zero_iff.mp (by rw [hnorm (s, t) ⟨hs, ht⟩]; norm_num))
      intro t ht
      exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
        (f := fun t => F (s', t) / F (s, t))
        (Complex.continuousAt_arg (circle_arg_lift (hq_norm t ht) (hq_near t ht)).1)
        (hqc t ht)
    have hθs := (hlift s hs).choose_spec
    have hlift' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Complex.exp (↑((hlift s hs).choose t + β t) * Complex.I) = F (s', t) := fun t ht => by
      have hf : F (s, t) ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm (s, t) ⟨hs, ht⟩]; norm_num)
      push_cast
      rw [add_mul, Complex.exp_add, hθs.2 t ht, (circle_arg_lift (hq_norm t ht) (hq_near t ht)).2,
        mul_div_cancel₀ _ hf]
    have hβeq : β 1 = β 0 := by dsimp [β]; rw [hloop s' hs', hloop s hs]
    rw [hW_eq s' hs' (hθs.1.add hβc) hlift', hW_eq s hs hθs.1 hθs.2]
    change (hlift s hs).choose 1 + β 1 - ((hlift s hs).choose 0 + β 0) = _
    linarith [hβeq]
  have hW_const : W 0 = W 1 := by
    let U : Set ℝ := {s | ∃ s₀ ∈ Set.Icc (0 : ℝ) 1, W s₀ = W 0 ∧ |s - s₀| < δ}
    let V : Set ℝ := {s | ∃ s₀ ∈ Set.Icc (0 : ℝ) 1, W s₀ ≠ W 0 ∧ |s - s₀| < δ}
    have hUo : IsOpen U := by
      have : U = ⋃ s₀ ∈ {s₀ ∈ Set.Icc (0 : ℝ) 1 | W s₀ = W 0}, Metric.ball s₀ δ := by
        ext s; simp only [U, Metric.mem_ball, Real.dist_eq, Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨fun ⟨s₀, h1, h2, h3⟩ => ⟨s₀, ⟨h1, h2⟩, h3⟩,
          fun ⟨s₀, ⟨h1, h2⟩, h3⟩ => ⟨s₀, h1, h2, h3⟩⟩
      rw [this]; exact isOpen_biUnion (fun _ _ => Metric.isOpen_ball)
    have hVo : IsOpen V := by
      have : V = ⋃ s₀ ∈ {s₀ ∈ Set.Icc (0 : ℝ) 1 | W s₀ ≠ W 0}, Metric.ball s₀ δ := by
        ext s; simp only [V, Metric.mem_ball, Real.dist_eq, Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨fun ⟨s₀, h1, h2, h3⟩ => ⟨s₀, ⟨h1, h2⟩, h3⟩,
          fun ⟨s₀, ⟨h1, h2⟩, h3⟩ => ⟨s₀, h1, h2, h3⟩⟩
      rw [this]; exact isOpen_biUnion (fun _ _ => Metric.isOpen_ball)
    by_contra hne
    have hcov := isPreconnected_Icc U V hUo hVo
      (fun s hs => by
        by_cases h : W s = W 0
        · exact Or.inl ⟨s, hs, h, by simpa using hδ⟩
        · exact Or.inr ⟨s, hs, h, by simpa using hδ⟩)
      ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl, by simpa using hδ⟩
      ⟨1, ⟨zero_le_one, le_rfl⟩, 1, ⟨zero_le_one, le_rfl⟩, fun h => hne h.symm, by simpa using hδ⟩
    obtain ⟨s, hs, ⟨s₁, hs₁, h1, hd1⟩, ⟨s₂, hs₂, h2, hd2⟩⟩ := hcov
    have e1 := hW_loc s₁ hs₁ s hs (by rw [abs_sub_comm]; exact hd1)
    have e2 := hW_loc s₂ hs₂ s hs (by rw [abs_sub_comm]; exact hd2)
    exact h2 (by linarith [e1, e2, h1])
  rw [← hW_eq 0 ⟨le_rfl, zero_le_one⟩ hc₀ hl₀, ← hW_eq 1 ⟨zero_le_one, le_rfl⟩ hc₁ hl₁]
  exact hW_const

private lemma winding_factor_punctured_disk {R : ℝ} (hR : 0 < R)
    {h : ℂ → ℂ}
    (hhc : ContinuousOn h {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R})
    (hhn : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R → ‖h z‖ = 1)
    {γ : ℝ → ℂ}
    (hγc : ContinuousOn γ (Set.Icc 0 1))
    (hγ_pos : ∀ t ∈ Set.Icc 0 1, 0 < ‖γ t‖)
    (hγ_lt : ∀ t ∈ Set.Icc 0 1, ‖γ t‖ < R)
    (hγ_loop : γ 0 = γ 1)
    {φ : ℝ → ℝ} (hφc : ContinuousOn φ (Set.Icc 0 1))
    (hφl : ∀ t ∈ Set.Icc 0 1, Complex.exp (↑(φ t) * Complex.I) = γ t / ‖γ t‖)
    {n : ℤ} (hn : φ 1 - φ 0 = 2 * π * n)
    {θ : ℝ → ℝ}
    (hθc : ContinuousOn θ (Set.Icc 0 1))
    (hθl : ∀ t ∈ Set.Icc 0 1, Complex.exp (↑(θ t) * Complex.I) = h (γ t)) :
    ∃ (d : ℤ),
      (∃ α : ℝ → ℝ, ContinuousOn α (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, Complex.exp (↑(α t) * Complex.I) =
          h ((R / 2 : ℝ) * Complex.exp (↑(2 * π * t) * Complex.I))) ∧
        α 1 - α 0 = 2 * π * d) ∧
      θ 1 - θ 0 = 2 * π * d * n := by
  let r₀ : ℝ := R / 2
  have hr₀_pos : 0 < r₀ := half_pos hR
  have hr₀_lt : r₀ < R := half_lt_self hR
  let f : ℝ → ℂ := fun t => h ((r₀ : ℂ) * Complex.exp (↑(2 * π * t) * Complex.I))
  have hf_norm : ∀ t : ℝ, ‖f t‖ = 1 := fun t => by
    have hzn : ‖(r₀ : ℂ) * Complex.exp (↑(2 * π * t) * Complex.I)‖ = r₀ := by
      rw [norm_mul, Complex.norm_of_nonneg hr₀_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hhn _ (by rw [hzn]; exact hr₀_pos) (by rw [hzn]; exact hr₀_lt)
  have hf_cont : Continuous f := by
    refine hhc.comp_continuous ?_ (fun t => ?_)
    · exact continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))
    · have hzn : ‖(r₀ : ℂ) * Complex.exp (↑(2 * π * t) * Complex.I)‖ = r₀ := by
        rw [norm_mul, Complex.norm_of_nonneg hr₀_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨by rw [hzn]; exact hr₀_pos, by rw [hzn]; exact hr₀_lt⟩
  have hf_per : ∀ x : ℝ, f (x + 1) = f x := fun x => by
    dsimp [f]
    congr 2
    rw [show ((2 * π * (x + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * π * x : ℝ) : ℂ) * Complex.I + 2 * (π : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨α, hαc, hαl⟩ := unit_circle_lift hf_cont.continuousOn (fun t _ => hf_norm t)
  have hα_eq : Complex.exp (↑(α 1) * Complex.I) = Complex.exp (↑(α 0) * Complex.I) := by
    rw [hαl 1 ⟨zero_le_one, le_rfl⟩, hαl 0 ⟨le_rfl, zero_le_one⟩]
    simpa using hf_per 0
  obtain ⟨d, hd⟩ := (exp_mul_I_eq_iff (α 1) (α 0)).mp hα_eq
  obtain ⟨A, hAc, hAl, hAshift⟩ := lift_periodic_extend hf_per hαc hαl hd
  let G : ℝ × ℝ → ℂ := fun p =>
    (((1 - p.1) * ‖γ p.2‖ + p.1 * r₀ : ℝ) : ℂ) *
      Complex.exp (↑((1 - p.1) * φ p.2 + p.1 * (φ 0 + 2 * π * n * p.2)) * Complex.I)
  have hG_r_pos : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      0 < (1 - p.1) * ‖γ p.2‖ + p.1 * r₀ := fun p ⟨hs, ht⟩ => by
    have h1 := hγ_pos p.2 ht
    by_cases hp : p.1 = 0
    · rw [hp]; simpa using h1
    · have hp_pos : 0 < p.1 := lt_of_le_of_ne hs.1 (Ne.symm hp)
      have hterm1 : 0 ≤ (1 - p.1) * ‖γ p.2‖ := mul_nonneg (sub_nonneg.mpr hs.2) h1.le
      have hterm2 : 0 < p.1 * r₀ := mul_pos hp_pos hr₀_pos
      linarith
  have hG_r_lt : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      (1 - p.1) * ‖γ p.2‖ + p.1 * r₀ < R := fun p ⟨hs, ht⟩ => by
    have h1 := hγ_lt p.2 ht
    by_cases hp : p.1 = 0
    · rw [hp]; simpa using h1
    · have hp_pos : 0 < p.1 := lt_of_le_of_ne hs.1 (Ne.symm hp)
      have hterm1 : (1 - p.1) * ‖γ p.2‖ ≤ (1 - p.1) * R :=
        mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr hs.2)
      have hterm2 : p.1 * r₀ < p.1 * R := mul_lt_mul_of_pos_left hr₀_lt hp_pos
      linarith
  have hG_norm : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      ‖G p‖ = (1 - p.1) * ‖γ p.2‖ + p.1 * r₀ := fun p hp => by
    dsimp [G]
    rw [norm_mul, Complex.norm_of_nonneg (hG_r_pos p hp).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hG_cont : ContinuousOn G (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    have hγ2 : ContinuousOn (fun p : ℝ × ℝ => ‖γ p.2‖) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      (hγc.comp continuousOn_snd (fun _ hp => hp.2)).norm
    have hφ2 : ContinuousOn (fun p : ℝ × ℝ => φ p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      hφc.comp continuousOn_snd (fun _ hp => hp.2)
    have hr : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1) * ‖γ p.2‖ + p.1 * r₀)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_fst).mul hγ2).add (continuousOn_fst.mul continuousOn_const)
    have harg : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1) * φ p.2 + p.1 * (φ 0 + 2 * π * n * p.2))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_fst).mul hφ2).add
        (continuousOn_fst.mul (continuousOn_const.add (continuousOn_const.mul continuousOn_snd)))
    exact (Complex.continuous_ofReal.comp_continuousOn hr).mul
      (Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn harg).mul continuousOn_const))
  let F : ℝ × ℝ → ℂ := fun p => h (G p)
  have hFc : ContinuousOn F (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    hhc.comp hG_cont (fun p hp => ⟨hG_norm p hp ▸ hG_r_pos p hp, hG_norm p hp ▸ hG_r_lt p hp⟩)
  have hFn : ∀ p ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1, ‖F p‖ = 1 := fun p hp =>
    hhn (G p) (hG_norm p hp ▸ hG_r_pos p hp) (hG_norm p hp ▸ hG_r_lt p hp)
  have hFloop : ∀ s ∈ Set.Icc (0 : ℝ) 1, F (s, 0) = F (s, 1) := fun s _ => by
    dsimp [F, G]
    congr 1
    rw [hγ_loop]
    congr 1
    have harg_eq : ((1 - s) * φ 1 + s * (φ 0 + 2 * π * n * 1)) -
        ((1 - s) * φ 0 + s * (φ 0 + 2 * π * n * 0)) = 2 * π * n := by
      calc ((1 - s) * φ 1 + s * (φ 0 + 2 * π * n * 1)) -
            ((1 - s) * φ 0 + s * (φ 0 + 2 * π * n * 0))
          = (1 - s) * (φ 1 - φ 0) + s * (2 * π * n) := by ring
        _ = (1 - s) * (2 * π * n) + s * (2 * π * n) := by rw [hn]
        _ = 2 * π * n := by ring
    exact ((exp_mul_I_eq_iff _ _).mpr ⟨n, harg_eq⟩).symm
  have hF0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (↑(θ t) * Complex.I) = F (0, t) := fun t ht => by
    rw [hθl t ht]
    dsimp [F, G]
    congr 1
    have hne : (‖γ t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hγ_pos t ht).ne'
    have hlt := hφl t ht
    simp only [sub_zero, one_mul, zero_mul, add_zero, hlt, mul_div_cancel₀ _ hne]
  let θ₁ : ℝ → ℝ := fun t => A (φ 0 / (2 * π) + n * t)
  have hF1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (↑(θ₁ t) * Complex.I) = F (1, t) := fun t _ => by
    dsimp [θ₁, F, G]
    rw [hAl]
    dsimp [f]
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    have hreal : 2 * π * (φ 0 / (2 * π) + (n : ℝ) * t) = (1 - 1) * φ t + 1 * (φ 0 + 2 * π * n * t) := by
      field_simp; ring
    exact congrArg h (congrArg₂ (· * ·)
      (congrArg Complex.ofReal (by ring : r₀ = (1 - 1) * ‖γ t‖ + 1 * r₀))
      (congrArg (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I)) hreal))
  have heq := winding_homotopy_invariant hFc hFn hFloop hθc
    (hAc.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn hF0 hF1
  refine ⟨d, ⟨α, hαc, hαl, hd⟩, ?_⟩
  rw [heq]
  dsimp [θ₁]
  have := hAshift (φ 0 / (2 * π)) n
  simpa [mul_one, mul_zero, add_zero] using sub_eq_of_eq_add' this

private lemma no_rank_two_factor_punctured_disk {R : ℝ} (hR : 0 < R)
    {h₁ h₂ : ℂ → ℂ}
    (hc₁ : ContinuousOn h₁ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R})
    (hc₂ : ContinuousOn h₂ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R})
    (hn₁ : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R → ‖h₁ z‖ = 1)
    (hn₂ : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R → ‖h₂ z‖ = 1)
    {γ₁ γ₂ : ℝ → ℂ}
    (hγ₁c : ContinuousOn γ₁ (Set.Icc 0 1)) (hγ₂c : ContinuousOn γ₂ (Set.Icc 0 1))
    (hγ₁p : ∀ t ∈ Set.Icc 0 1, 0 < ‖γ₁ t‖) (hγ₁l : ∀ t ∈ Set.Icc 0 1, ‖γ₁ t‖ < R)
    (hγ₂p : ∀ t ∈ Set.Icc 0 1, 0 < ‖γ₂ t‖) (hγ₂l : ∀ t ∈ Set.Icc 0 1, ‖γ₂ t‖ < R)
    (hγ₁loop : γ₁ 0 = γ₁ 1) (hγ₂loop : γ₂ 0 = γ₂ 1)
    {θ₁₁ θ₁₂ θ₂₁ θ₂₂ : ℝ → ℝ}
    (hθ₁₁c : ContinuousOn θ₁₁ (Set.Icc 0 1)) (hθ₁₂c : ContinuousOn θ₁₂ (Set.Icc 0 1))
    (hθ₂₁c : ContinuousOn θ₂₁ (Set.Icc 0 1)) (hθ₂₂c : ContinuousOn θ₂₂ (Set.Icc 0 1))
    (hθ₁₁l : ∀ t ∈ Set.Icc 0 1, Complex.exp (↑(θ₁₁ t) * Complex.I) = h₁ (γ₁ t))
    (hθ₁₂l : ∀ t ∈ Set.Icc 0 1, Complex.exp (↑(θ₁₂ t) * Complex.I) = h₁ (γ₂ t))
    (hθ₂₁l : ∀ t ∈ Set.Icc 0 1, Complex.exp (↑(θ₂₁ t) * Complex.I) = h₂ (γ₁ t))
    (hθ₂₂l : ∀ t ∈ Set.Icc 0 1, Complex.exp (↑(θ₂₂ t) * Complex.I) = h₂ (γ₂ t))
    (hd₁₁ : θ₁₁ 1 - θ₁₁ 0 = 2 * π) (hd₁₂ : θ₁₂ 1 - θ₁₂ 0 = 0)
    (hd₂₁ : θ₂₁ 1 - θ₂₁ 0 = 0) (hd₂₂ : θ₂₂ 1 - θ₂₂ 0 = 2 * π) : False := by
  have hunit : ∀ {γ : ℝ → ℂ}, ContinuousOn γ (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc 0 1, 0 < ‖γ t‖) → γ 0 = γ 1 →
      ∃ (φ : ℝ → ℝ) (n : ℤ), ContinuousOn φ (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, Complex.exp (↑(φ t) * Complex.I) = γ t / ‖γ t‖) ∧
        φ 1 - φ 0 = 2 * π * n := fun {γ} hγc hγp hγloop => by
    have huc : ContinuousOn (fun t => γ t / ‖γ t‖) (Set.Icc 0 1) :=
      hγc.div (Complex.continuous_ofReal.comp_continuousOn hγc.norm)
        (fun t ht => Complex.ofReal_ne_zero.mpr (hγp t ht).ne')
    have hun : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t / ‖γ t‖‖ = 1 := fun t ht => by
      rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self (hγp t ht).ne']
    obtain ⟨φ, hφc, hφl⟩ := unit_circle_lift huc hun
    have hφeq : Complex.exp (↑(φ 1) * Complex.I) = Complex.exp (↑(φ 0) * Complex.I) := by
      rw [hφl 1 ⟨zero_le_one, le_rfl⟩, hφl 0 ⟨le_rfl, zero_le_one⟩, hγloop]
    obtain ⟨n, hn⟩ := (exp_mul_I_eq_iff (φ 1) (φ 0)).mp hφeq
    exact ⟨φ, n, hφc, hφl, hn⟩
  obtain ⟨φ₁, n₁, hφ₁c, hφ₁l, hn₁eq⟩ := hunit hγ₁c hγ₁p hγ₁loop
  obtain ⟨φ₂, n₂, hφ₂c, hφ₂l, hn₂eq⟩ := hunit hγ₂c hγ₂p hγ₂loop
  obtain ⟨d₁, ⟨α₁, hα₁c, hα₁l, hα₁d⟩, h11⟩ :=
    winding_factor_punctured_disk hR hc₁ hn₁ hγ₁c hγ₁p hγ₁l hγ₁loop hφ₁c hφ₁l hn₁eq hθ₁₁c hθ₁₁l
  obtain ⟨d₁', ⟨α₁', hα₁'c, hα₁'l, hα₁'d⟩, h12⟩ :=
    winding_factor_punctured_disk hR hc₁ hn₁ hγ₂c hγ₂p hγ₂l hγ₂loop hφ₂c hφ₂l hn₂eq hθ₁₂c hθ₁₂l
  obtain ⟨d₂, ⟨α₂, hα₂c, hα₂l, hα₂d⟩, h21⟩ :=
    winding_factor_punctured_disk hR hc₂ hn₂ hγ₁c hγ₁p hγ₁l hγ₁loop hφ₁c hφ₁l hn₁eq hθ₂₁c hθ₂₁l
  obtain ⟨d₂', ⟨α₂', hα₂'c, hα₂'l, hα₂'d⟩, h22⟩ :=
    winding_factor_punctured_disk hR hc₂ hn₂ hγ₂c hγ₂p hγ₂l hγ₂loop hφ₂c hφ₂l hn₂eq hθ₂₂c hθ₂₂l
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hd₁_eq : d₁' = d₁ := by
    have huniq := lift_increment_unique hα₁'c hα₁c (fun t ht => (hα₁'l t ht).trans (hα₁l t ht).symm)
    have hreal : (d₁' : ℝ) = d₁ := mul_left_cancel₀ hpi (by linarith [hα₁'d, hα₁d, huniq])
    exact_mod_cast hreal
  have hd₂_eq : d₂' = d₂ := by
    have huniq := lift_increment_unique hα₂'c hα₂c (fun t ht => (hα₂'l t ht).trans (hα₂l t ht).symm)
    have hreal : (d₂' : ℝ) = d₂ := mul_left_cancel₀ hpi (by linarith [hα₂'d, hα₂d, huniq])
    exact_mod_cast hreal
  rw [hd₁_eq] at h12
  rw [hd₂_eq] at h22
  have e11 : (d₁ : ℝ) * n₁ = 1 := mul_left_cancel₀ hpi (by linarith [h11, hd₁₁])
  have e12 : (d₁ : ℝ) * n₂ = 0 := mul_left_cancel₀ hpi (by linarith [h12, hd₁₂])
  have e21 : (d₂ : ℝ) * n₁ = 0 := mul_left_cancel₀ hpi (by linarith [h21, hd₂₁])
  have e22 : (d₂ : ℝ) * n₂ = 1 := mul_left_cancel₀ hpi (by linarith [h22, hd₂₂])
  have hdet : ((d₁ : ℝ) * n₁) * ((d₂ : ℝ) * n₂) = ((d₁ : ℝ) * n₂) * ((d₂ : ℝ) * n₁) := by ring
  rw [e11, e22, e12, e21] at hdet
  norm_num at hdet

private def cross3 (a b : Ambient) : Ambient :=
  mkAmb (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

private def dot3 (a b : Ambient) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

private lemma norm_sq_eq_dot3 (a : Ambient) : ‖a‖ ^ 2 = dot3 a a := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  dsimp [dot3]
  simp only [sq_abs]
  ring

private lemma sphere_upper_chart (q : Ambient) (hq : q ∈ Metric.sphere (0 : Ambient) 1) :
    ∃ (ψ : Ambient → ℂ) (ψinv : ℂ → Ambient),
      Continuous ψ ∧ ContinuousOn ψinv {z : ℂ | ‖z‖ < 1} ∧
      ψ q = 0 ∧ ψinv 0 = q ∧
      (∀ z : ℂ, ‖z‖ < 1 → ψinv z ∈ Metric.sphere (0 : Ambient) 1) ∧
      (∀ z : ℂ, ‖z‖ < 1 → ψ (ψinv z) = z) ∧
      (∀ x ∈ Metric.sphere (0 : Ambient) 1, 0 < dot3 q x → ‖ψ x‖ < 1 ∧ ψinv (ψ x) = x) := by
  have hq1 : dot3 q q = 1 := by
    rw [← norm_sq_eq_dot3]
    have : ‖q‖ = 1 := by simpa [Metric.mem_sphere] using hq
    rw [this]; norm_num
  have hbase : ∃ u₀ u₁ : Ambient,
      dot3 u₀ u₀ = 1 ∧ dot3 u₁ u₁ = 1 ∧
      dot3 u₀ u₁ = 0 ∧ dot3 u₀ q = 0 ∧ dot3 u₁ q = 0 ∧
      ∀ x : Ambient, x = dot3 u₀ x • u₀ + dot3 u₁ x • u₁ + dot3 q x • q := by
    let v : Ambient := if |q 0| < 1 / 2 then mkAmb 1 0 0 else mkAmb 0 1 0
    let w : Ambient := cross3 q v
    have hw_pos : 0 < dot3 w w := by
      dsimp [w, v, cross3, dot3]
      split_ifs with h
      · have h0 : q 0 ^ 2 < 1 / 4 := by nlinarith [abs_lt.mp h]
        dsimp [dot3] at hq1
        simp only [mkAmb_apply_zero, mkAmb_apply_one, mkAmb_apply_two]
        nlinarith [hq1, h0]
      · have h0 : 1 / 4 ≤ q 0 ^ 2 := by
          have : 1 / 2 ≤ |q 0| := le_of_not_gt h
          nlinarith [sq_abs (q 0)]
        dsimp [dot3] at hq1
        simp only [mkAmb_apply_zero, mkAmb_apply_one, mkAmb_apply_two]
        nlinarith [hq1, h0, sq_nonneg (q 2)]
    let r : ℝ := Real.sqrt (dot3 w w)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
    have hr_sq : r ^ 2 = dot3 w w := Real.sq_sqrt hw_pos.le
    let u₀ : Ambient := r⁻¹ • w
    let u₁ : Ambient := cross3 q u₀
    have h00 : dot3 u₀ u₀ = 1 := by
      dsimp [u₀, dot3]
      have : r⁻¹ ^ 2 * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) = 1 := by
        dsimp [dot3] at hr_sq
        rw [inv_pow, ← hr_sq, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
      linarith [this]
    have h0q : dot3 u₀ q = 0 := by
      simp only [u₀, w, cross3, dot3, PiLp.smul_apply, smul_eq_mul,
        mkAmb_apply_zero, mkAmb_apply_one, mkAmb_apply_two]; ring
    have h1q : dot3 u₁ q = 0 := by
      simp only [u₁, cross3, dot3, mkAmb_apply_zero, mkAmb_apply_one, mkAmb_apply_two]; ring
    have h01 : dot3 u₀ u₁ = 0 := by
      simp only [u₁, cross3, dot3, mkAmb_apply_zero, mkAmb_apply_one, mkAmb_apply_two]; ring
    have h11 : dot3 u₁ u₁ = 1 := by
      have hlag : dot3 (cross3 q u₀) (cross3 q u₀) =
          dot3 q q * dot3 u₀ u₀ - (dot3 u₀ q) ^ 2 := by dsimp [cross3, dot3]; ring
      change dot3 (cross3 q u₀) (cross3 q u₀) = 1
      rw [hlag, hq1, h00, h0q]; norm_num
    refine ⟨u₀, u₁, h00, h11, h01, h0q, h1q, fun x => ?_⟩
    have hdot_add : ∀ a b c : Ambient, dot3 a (b + c) = dot3 a b + dot3 a c := fun a b c => by
      change a 0 * (b 0 + c 0) + a 1 * (b 1 + c 1) + a 2 * (b 2 + c 2) =
        (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) + (a 0 * c 0 + a 1 * c 1 + a 2 * c 2)
      ring
    have hdot_smul : ∀ a b : Ambient, ∀ s : ℝ, dot3 a (s • b) = s * dot3 a b := fun a b s => by
      change a 0 * (s * b 0) + a 1 * (s * b 1) + a 2 * (s * b 2) =
        s * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)
      ring
    have hdot_symm : ∀ a b : Ambient, dot3 a b = dot3 b a := fun a b => by dsimp [dot3]; ring
    have hdot_zero : ∀ a : Ambient, dot3 a 0 = 0 := fun a => by dsimp [dot3]; simp
    have hparseval : ∀ i : Fin 3,
        x i = dot3 u₀ x * u₀ i + dot3 u₁ x * u₁ i + dot3 q x * q i := by
      have hvec : ∀ c₀ c₁ c₂ : ℝ, c₀ • u₀ + c₁ • u₁ + c₂ • q = 0 →
          c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := fun c₀ c₁ c₂ h => by
        have e0 := congrArg (dot3 u₀) h
        have e1 := congrArg (dot3 u₁) h
        have e2 := congrArg (dot3 q) h
        simp only [hdot_add, hdot_smul, hdot_zero, h00, h11, hq1, h01, h0q, h1q,
          hdot_symm u₁ u₀, hdot_symm q u₀, hdot_symm q u₁] at e0 e1 e2
        exact ⟨by linarith, by linarith, by linarith⟩
      let L : (Fin 3 → ℝ) →ₗ[ℝ] Ambient :=
        { toFun := fun c => c 0 • u₀ + c 1 • u₁ + c 2 • q
          map_add' := fun a b => by simp only [Pi.add_apply]; module
          map_smul' := fun r a => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
      have hinj : Function.Injective L := fun a b hab => by
        have hz : (a 0 - b 0) • u₀ + (a 1 - b 1) • u₁ + (a 2 - b 2) • q = 0 := by
          have := sub_eq_zero.mpr hab
          dsimp [L] at this
          rw [← this]; module
        obtain ⟨h0, h1, h2⟩ := hvec _ _ _ hz
        funext j; fin_cases j
        · change a 0 = b 0; linarith
        · change a 1 = b 1; linarith
        · change a 2 = b 2; linarith
      have hsurj : Function.Surjective L :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin])).mp hinj
      obtain ⟨c, hc⟩ := hsurj x
      have hc0 : c 0 = dot3 u₀ x := by
        have h : dot3 u₀ (L c) = c 0 := by
          dsimp [L]; simp only [hdot_add, hdot_smul, h00, h01, h0q]; ring
        rw [hc] at h; exact h.symm
      have hc1 : c 1 = dot3 u₁ x := by
        have h : dot3 u₁ (L c) = c 1 := by
          dsimp [L]; simp only [hdot_add, hdot_smul, h11, h1q, hdot_symm u₁ u₀, h01]; ring
        rw [hc] at h; exact h.symm
      have hc2 : c 2 = dot3 q x := by
        have h : dot3 q (L c) = c 2 := by
          dsimp [L]; simp only [hdot_add, hdot_smul, hq1, hdot_symm q u₀, hdot_symm q u₁, h0q, h1q]; ring
        rw [hc] at h; exact h.symm
      intro i
      rw [← hc0, ← hc1, ← hc2]
      exact congrArg (fun u : Ambient => u i) hc.symm
    exact amb_ext (hparseval 0) (hparseval 1) (hparseval 2)
  obtain ⟨u₀, u₁, h00, h11, h01, h0q, h1q, hdecomp⟩ := hbase
  have hdot_add : ∀ a b c : Ambient, dot3 a (b + c) = dot3 a b + dot3 a c := fun a b c => by
    change a 0 * (b 0 + c 0) + a 1 * (b 1 + c 1) + a 2 * (b 2 + c 2) =
      (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) + (a 0 * c 0 + a 1 * c 1 + a 2 * c 2)
    ring
  have hdot_smul : ∀ a b : Ambient, ∀ s : ℝ, dot3 a (s • b) = s * dot3 a b := fun a b s => by
    change a 0 * (s * b 0) + a 1 * (s * b 1) + a 2 * (s * b 2) =
      s * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)
    ring
  have hdot_symm : ∀ a b : Ambient, dot3 a b = dot3 b a := fun a b => by dsimp [dot3]; ring
  let ψ : Ambient → ℂ := fun x => (dot3 u₀ x : ℂ) + (dot3 u₁ x : ℂ) * Complex.I
  let ψinv : ℂ → Ambient := fun z => z.re • u₀ + z.im • u₁ + Real.sqrt (1 - ‖z‖ ^ 2) • q
  have hcoord_cont : ∀ i : Fin 3, Continuous (fun x : Ambient => x i) := fun i =>
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hdot_cont : ∀ a : Ambient, Continuous (dot3 a) := fun a =>
    ((continuous_const.mul (hcoord_cont 0)).add (continuous_const.mul (hcoord_cont 1))).add
      (continuous_const.mul (hcoord_cont 2))
  have hψc : Continuous ψ :=
    (Complex.continuous_ofReal.comp (hdot_cont u₀)).add
      ((Complex.continuous_ofReal.comp (hdot_cont u₁)).mul continuous_const)
  have hψinvc : ContinuousOn ψinv {z : ℂ | ‖z‖ < 1} := by
    dsimp [ψinv]
    exact ((Complex.continuous_re.continuousOn.smul continuousOn_const).add
      (Complex.continuous_im.continuousOn.smul continuousOn_const)).add
      ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).continuousOn.smul
        continuousOn_const)
  have hnorm_sq_z : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hdot_lin : ∀ a b c : ℝ, dot3 (a • u₀ + b • u₁ + c • q) (a • u₀ + b • u₁ + c • q) =
      a ^ 2 + b ^ 2 + c ^ 2 := fun a b c => by
    simp only [hdot_add, hdot_smul, hdot_symm (a • u₀ + b • u₁ + c • q),
      h00, h11, hq1, h01, h0q, h1q, hdot_symm u₁ u₀, hdot_symm q u₀, hdot_symm q u₁]
    ring
  refine ⟨ψ, ψinv, hψc, hψinvc, ?_, ?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [ψ, h0q, h1q]
  · simp [ψinv]
  · intro z hz
    rw [Metric.mem_sphere, dist_zero_right]
    have hs : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hsq : (Real.sqrt (1 - ‖z‖ ^ 2)) ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt hs
    have hns : ‖ψinv z‖ ^ 2 = 1 := by
      rw [norm_sq_eq_dot3]
      dsimp [ψinv]
      rw [hdot_lin, hsq, hnorm_sq_z]; ring
    nlinarith [norm_nonneg (ψinv z)]
  · intro z _
    apply Complex.ext
    · dsimp [ψ, ψinv]
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, add_zero,
        hdot_add, hdot_smul, h00, h01, h0q]; ring
    · dsimp [ψ, ψinv]
      simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
        hdot_add, hdot_smul, h11, h1q, hdot_symm u₁ u₀, h01]
  · intro x hx hpos
    have hx1 : dot3 x x = 1 := by
      rw [← norm_sq_eq_dot3]; have : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
      rw [this]; norm_num
    have hpyth : (dot3 u₀ x) ^ 2 + (dot3 u₁ x) ^ 2 + (dot3 q x) ^ 2 = 1 := by
      rw [← hdot_lin, ← hdecomp x, hx1]
    have hψ_re : (ψ x).re = dot3 u₀ x := by simp [ψ]
    have hψ_im : (ψ x).im = dot3 u₁ x := by simp [ψ]
    have hzn_sq : ‖ψ x‖ ^ 2 = 1 - (dot3 q x) ^ 2 := by
      rw [hnorm_sq_z, hψ_re, hψ_im]; linarith
    refine ⟨by nlinarith [norm_nonneg (ψ x)], ?_⟩
    dsimp [ψinv]
    rw [hψ_re, hψ_im, hzn_sq, show 1 - (1 - (dot3 q x) ^ 2) = (dot3 q x) ^ 2 by ring,
      Real.sqrt_sq hpos.le]
    exact (hdecomp x).symm

private noncomputable def upperHalfToCircle (s u : ℝ) : ℂ :=
  let z : ℂ := ⟨s, u⟩
  (z / ↑‖z‖) ^ 2

private lemma upperHalfToCircle_norm {s u : ℝ} (hne : s ≠ 0 ∨ u ≠ 0) :
    ‖upperHalfToCircle s u‖ = 1 := by
  dsimp [upperHalfToCircle]
  have hz : (⟨s, u⟩ : ℂ) ≠ 0 := by
    intro h
    have hs := congrArg Complex.re h
    have hu := congrArg Complex.im h
    rcases hne with h1 | h2
    · exact h1 hs
    · exact h2 hu
  have hzn : 0 < ‖(⟨s, u⟩ : ℂ)‖ := norm_pos_iff.mpr hz
  rw [norm_pow, norm_div, Complex.norm_of_nonneg hzn.le, div_self hzn.ne', one_pow]

private lemma upperHalfToCircle_zero_im {s : ℝ} (hs : s ≠ 0) :
    upperHalfToCircle s 0 = 1 := by
  dsimp [upperHalfToCircle]
  have hzn : ‖(⟨s, 0⟩ : ℂ)‖ = |s| := by
    rw [show (⟨s, 0⟩ : ℂ) = (s : ℂ) from Complex.ext rfl rfl, Complex.norm_real, Real.norm_eq_abs]
  rw [hzn, show (⟨s, 0⟩ : ℂ) = (s : ℂ) from Complex.ext rfl rfl]
  rw [← Complex.ofReal_div, ← Complex.ofReal_pow, div_pow, sq_abs, div_self (sq_pos_of_ne_zero hs).ne']
  simp

private lemma upperHalfToCircle_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => upperHalfToCircle p.1 p.2) {p : ℝ × ℝ | p.1 ≠ 0 ∨ p.2 ≠ 0} := by
  have hz : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := by
    have heq : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) =
        fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      funext p; apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hne : ∀ p ∈ {p : ℝ × ℝ | p.1 ≠ 0 ∨ p.2 ≠ 0}, (‖(⟨p.1, p.2⟩ : ℂ)‖ : ℂ) ≠ 0 := by
    intro p hp
    apply Complex.ofReal_ne_zero.mpr
    apply norm_ne_zero_iff.mpr
    intro h
    rcases hp with h1 | h2
    · exact h1 (congrArg Complex.re h)
    · exact h2 (congrArg Complex.im h)
  exact (hz.continuousOn.div (Complex.continuous_ofReal.comp_continuousOn hz.norm.continuousOn) hne).pow 2

private lemma upperHalfToCircle_semicircle {ρ t : ℝ} (hρ : 0 < ρ) :
    upperHalfToCircle (ρ * Real.cos (2 * π * t)) (ρ * Real.sin (2 * π * t)) =
      Complex.exp (↑(4 * π * t) * Complex.I) := by
  dsimp [upperHalfToCircle]
  have hz : (⟨ρ * Real.cos (2 * π * t), ρ * Real.sin (2 * π * t)⟩ : ℂ) =
      (ρ : ℂ) * Complex.exp (↑(2 * π * t) * Complex.I) := by
    have hexp : Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) =
        (Real.cos (2 * π * t) : ℂ) + (Real.sin (2 * π * t) : ℂ) * Complex.I :=
      Complex.exp_ofReal_mul_I (2 * π * t)
    rw [hexp]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    · simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
  have hzn : ‖(ρ : ℂ) * Complex.exp (↑(2 * π * t) * Complex.I)‖ = ρ := by
    rw [norm_mul, Complex.norm_of_nonneg hρ.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hz, hzn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hρ.ne'), ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma fin4_perm_of_mem {I : Finset (Fin 4)} {n : ℕ} (hn : n < 4)
    (hI : I.card = n + 1) :
    ∃ perm : Fin 4 ≃ Fin 4, ∀ i : Fin 4, i.val ≤ n ↔ perm i ∈ I := by
  have hIc : Iᶜ.card = 4 - (n + 1) := by
    rw [Finset.card_compl, Fintype.card_fin, hI]
  let f : Fin 4 → Fin 4 := fun i =>
    if hi : i.val < n + 1 then
      I.orderEmbOfFin hI ⟨i.val, hi⟩
    else
      Iᶜ.orderEmbOfFin hIc ⟨i.val - (n + 1), by omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    split_ifs at hab with ha hb hb
    · have := (I.orderEmbOfFin hI).injective hab
      exact Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) this)
    · exfalso
      have h1 := I.orderEmbOfFin_mem hI ⟨a.val, ha⟩
      have h2 := Iᶜ.orderEmbOfFin_mem hIc ⟨b.val - (n + 1), by omega⟩
      exact (Finset.mem_compl.mp h2) (hab ▸ h1)
    · exfalso
      have h1 := Iᶜ.orderEmbOfFin_mem hIc ⟨a.val - (n + 1), by omega⟩
      have h2 := I.orderEmbOfFin_mem hI ⟨b.val, hb⟩
      exact (Finset.mem_compl.mp h1) (hab.symm ▸ h2)
    · have := (Iᶜ.orderEmbOfFin hIc).injective hab
      have hval := congrArg (fun x : Fin (4 - (n + 1)) => x.val) this
      dsimp only at hval
      exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), fun i => ?_⟩
  change i.val ≤ n ↔ f i ∈ I
  dsimp [f]
  split_ifs with hi
  · exact ⟨fun _ => I.orderEmbOfFin_mem hI _, fun _ => by omega⟩
  · refine ⟨fun hle => by omega, fun hmem => ?_⟩
    exact ((Finset.mem_compl.mp (Iᶜ.orderEmbOfFin_mem hIc ⟨i.val - (n + 1), by omega⟩)) hmem).elim

private lemma reindex_common_face {A B F : Set Ambient} {n : ℕ} (hn : n < 4)
    (hFA : IsTetrahedronFace n F A) (hFB : IsTetrahedronFace n F B) :
    ∃ (σ₁ σ₂ : Affine.Simplex ℝ Ambient 3),
      A = σ₁.closedInterior ∧ B = σ₂.closedInterior ∧
      (∀ i : Fin 4, i.val ≤ n → σ₁.points i = σ₂.points i) ∧
      (∀ x : Ambient, x ∈ F ↔
        (∀ i : Fin 4, 0 ≤ simplexCoord σ₁ i x) ∧ (∀ i : Fin 4, n < i.val → simplexCoord σ₁ i x = 0)) ∧
      (∀ x : Ambient, x ∈ F ↔
        (∀ i : Fin 4, 0 ≤ simplexCoord σ₂ i x) ∧ (∀ i : Fin 4, n < i.val → simplexCoord σ₂ i x = 0)) := by
  rcases hFA with ⟨τ₁, I₁, hI₁, hA, hF₁⟩
  rcases hFB with ⟨τ₂, I₂, hI₂, hB, hF₂⟩
  obtain ⟨p₁, hp₁⟩ := fin4_perm_of_mem hn hI₁
  obtain ⟨p₂₀, hp₂₀⟩ := fin4_perm_of_mem hn hI₂
  let σ₁ := reindexSimplex τ₁ p₁
  let σ₂₀ := reindexSimplex τ₂ p₂₀
  have hrange_eq : Set.range (τ₁.face hI₁).points = Set.range (τ₂.face hI₂).points := by
    apply eq_vertex_sets_of_convexHull_eq (τ₁.face hI₁).independent (τ₂.face hI₂).independent
    rw [(τ₁.face hI₁).convexHull_eq_closedInterior, (τ₂.face hI₂).convexHull_eq_closedInterior,
      ← hF₁, ← hF₂]
  have hmatch : ∀ i : Fin 4, i.val ≤ n →
      ∃ j : Fin 4, j.val ≤ n ∧ σ₂₀.points j = σ₁.points i := fun i hi => by
    have hmem₁ : σ₁.points i ∈ Set.range (τ₁.face hI₁).points := by
      have hpi : p₁ i ∈ I₁ := (hp₁ i).mp hi
      obtain ⟨k, hk⟩ := (I₁.range_orderEmbOfFin hI₁).symm.subset hpi
      exact ⟨k, congrArg τ₁.points hk⟩
    obtain ⟨k, hk⟩ := hrange_eq ▸ hmem₁
    have hkI₂ : I₂.orderEmbOfFin hI₂ k ∈ I₂ := I₂.orderEmbOfFin_mem hI₂ k
    refine ⟨p₂₀.symm (I₂.orderEmbOfFin hI₂ k), ?_, ?_⟩
    · exact (hp₂₀ _).mpr (by simp [hkI₂])
    · dsimp [σ₂₀, reindexSimplex]
      rw [Equiv.apply_symm_apply]
      exact hk
  let g : Fin 4 → Fin 4 := fun i =>
    if hi : i.val ≤ n then (hmatch i hi).choose else i
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp [g] at hab
    split_ifs at hab with ha hb hb
    · apply σ₁.independent.injective
      rw [← (hmatch a ha).choose_spec.2, ← (hmatch b hb).choose_spec.2, hab]
    · exfalso
      have := (hmatch a ha).choose_spec.1
      omega
    · exfalso
      have := (hmatch b hb).choose_spec.1
      omega
    · exact hab
  let ρ : Fin 4 ≃ Fin 4 := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  let σ₂ := reindexSimplex σ₂₀ ρ
  have hF_char : ∀ (τ : Affine.Simplex ℝ Ambient 3) (I : Finset (Fin 4)) (hI : I.card = n + 1)
      (perm : Fin 4 ≃ Fin 4),
      (∀ i : Fin 4, i.val ≤ n ↔ perm i ∈ I) →
      F = (τ.face hI).closedInterior →
      ∀ x : Ambient, x ∈ F ↔
        (∀ i : Fin 4, 0 ≤ simplexCoord (reindexSimplex τ perm) i x) ∧
        (∀ i : Fin 4, n < i.val → simplexCoord (reindexSimplex τ perm) i x = 0) := by
    intro τ I hI perm hperm hFτ x
    rw [hFτ, mem_face_iff τ hI x]
    have hcoord : ∀ i : Fin 4, simplexCoord (reindexSimplex τ perm) i x = simplexCoord τ (perm i) x := by
      intro i
      exact simplexCoord_unique (reindexSimplex τ perm) (fun j => simplexCoord τ (perm j) x)
        (by rw [Equiv.sum_comp perm (fun j => simplexCoord τ j x), simplexCoord_sum]) x
        (by
          change ∑ j : Fin 4, simplexCoord τ (perm j) x • τ.points (perm j) = x
          rw [Equiv.sum_comp perm (fun j => simplexCoord τ j x • τ.points j), simplexCoord_comb]) i
    simp only [hcoord]
    constructor
    · rintro ⟨hnn, hz⟩
      exact ⟨fun i => hnn (perm i), fun i hi => hz (perm i) (fun hm => by have := (hperm i).mpr hm; omega)⟩
    · rintro ⟨hnn, hz⟩
      exact ⟨fun j => by simpa using hnn (perm.symm j), fun j hj => by
        have hlt : n < (perm.symm j).val := by
          by_contra hle; exact hj (by simpa using (hperm (perm.symm j)).mp (by omega))
        simpa using hz (perm.symm j) hlt⟩
  have hρ_mem : ∀ i : Fin 4, i.val ≤ n ↔ (p₂₀ ∘ ρ) i ∈ I₂ := fun i => by
    change i.val ≤ n ↔ p₂₀ (g i) ∈ I₂
    rw [← hp₂₀ (g i)]
    dsimp [g]
    split_ifs with hi
    · exact ⟨fun _ => (hmatch i hi).choose_spec.1, fun _ => hi⟩
    · exact ⟨fun h => (hi h).elim, fun h => (hi h).elim⟩
  refine ⟨σ₁, σ₂, ?_, ?_, ?_, hF_char τ₁ I₁ hI₁ p₁ hp₁ hF₁, ?_⟩
  · rw [reindexSimplex_closedInterior, hA]
  · rw [hB]
    exact ((reindexSimplex_closedInterior σ₂₀ ρ).trans (reindexSimplex_closedInterior τ₂ p₂₀)).symm
  · intro i hi
    change σ₁.points i = σ₂₀.points (g i)
    dsimp [g]
    rw [dif_pos hi]
    exact (hmatch i hi).choose_spec.2.symm
  · exact hF_char τ₂ I₂ hI₂ (ρ.trans p₂₀) hρ_mem hF₂

private lemma closed_cover_continuousOn {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    {S C₁ C₂ : Set X} (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
    (hcov : S ⊆ C₁ ∪ C₂)
    (hf₁ : ContinuousOn f (S ∩ C₁)) (hf₂ : ContinuousOn f (S ∩ C₂)) :
    ContinuousOn f S := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
  intro K hK
  have heq : S.domRestrict f ⁻¹' K =
      (Subtype.val ⁻¹' C₁ ∩ S.domRestrict f ⁻¹' K) ∪ (Subtype.val ⁻¹' C₂ ∩ S.domRestrict f ⁻¹' K) := by
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff]
    rcases hcov hx with h1 | h2
    · exact ⟨fun hk => Or.inl ⟨h1, hk⟩, fun h => h.elim And.right And.right⟩
    · exact ⟨fun hk => Or.inr ⟨h2, hk⟩, fun h => h.elim And.right And.right⟩
  have hcl : ∀ (C : Set X), IsClosed C → ContinuousOn f (S ∩ C) →
      IsClosed (Subtype.val ⁻¹' C ∩ S.domRestrict f ⁻¹' K : Set S) := by
    intro C hC hfC
    have hcont : ContinuousOn (S.domRestrict f) (Subtype.val ⁻¹' C) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hsub : Continuous ((fun x : (Subtype.val ⁻¹' C : Set S) =>
          (⟨x.val.val, x.val.property, x.property⟩ : (S ∩ C : Set X)))) :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      exact (continuousOn_iff_continuous_domRestrict.mp hfC).comp hsub
    exact hcont.preimage_isClosed_of_isClosed (hC.preimage continuous_subtype_val) hK
  rw [heq]
  exact (hcl C₁ hC₁ hf₁).union (hcl C₂ hC₂ hf₂)

private lemma not_homeo_sphere_of_edge {A B : Set Ambient}
    (hA : IsTetrahedron A) (hB : IsTetrahedron B)
    (hAB₁ : IsTetrahedronFace 1 (A ∩ B) A) (hAB₂ : IsTetrahedronFace 1 (A ∩ B) B)
    (he : Nonempty ((⋃₀ boundaryFaces ({A, B} : Set (Set Ambient)) : Set Ambient) ≃ₜ
      Metric.sphere (0 : Ambient) 1)) : False := by
  obtain ⟨e⟩ := he
  have hEq : ⋃₀ boundaryFaces ({A, B} : Set (Set Ambient)) = frontier A ∪ frontier B :=
    boundaryFaces_pair_eq_frontier_union hA hB (fun F hFA hFB =>
      two_face_not_subset_low_face (by omega) hFA hFB hAB₁)
  let e' : (frontier A ∪ frontier B : Set Ambient) ≃ₜ Metric.sphere (0 : Ambient) 1 :=
    (Homeomorph.setCongr hEq.symm).trans e
  obtain ⟨σ₁, σ₂, hAeq, hBeq, hpts, hF₁AB, hF₂AB⟩ :=
    reindex_common_face (by omega : 1 < 4) hAB₁ hAB₂
  let t : Fin 4 → Ambient → ℝ := simplexCoord σ₁
  let s : Fin 4 → Ambient → ℝ := simplexCoord σ₂
  let m : Ambient := (1 / 2 : ℝ) • (σ₁.points 0 + σ₁.points 1)
  have ht_m : ∀ i : Fin 4, t i m = if i = 0 ∨ i = 1 then 1 / 2 else 0 := fun i => by
    refine simplexCoord_unique σ₁ (fun j => if j = 0 ∨ j = 1 then (1 / 2 : ℝ) else 0)
      (by rw [Fin.sum_univ_four]; simp; norm_num) m ?_ i
    rw [Fin.sum_univ_four]; dsimp [m]; simp
  have hs_m : ∀ i : Fin 4, s i m = if i = 0 ∨ i = 1 then 1 / 2 else 0 := fun i => by
    refine simplexCoord_unique σ₂ (fun j => if j = 0 ∨ j = 1 then (1 / 2 : ℝ) else 0)
      (by rw [Fin.sum_univ_four]; simp; norm_num) m ?_ i
    rw [Fin.sum_univ_four]; dsimp [m]
    rw [hpts 0 (by decide), hpts 1 (by decide)]
    simp
  have hm_frA : m ∈ frontier A := by
    rw [hAeq, mem_frontier_iff]
    refine ⟨fun i => ?_, 2, by change t 2 m = 0; simp [ht_m]⟩
    change 0 ≤ t i m
    rw [ht_m]; split_ifs <;> norm_num
  have hm_mem : m ∈ frontier A ∪ frontier B := Or.inl hm_frA
  let q : Ambient := (e' ⟨m, hm_mem⟩).val
  have hq : q ∈ Metric.sphere (0 : Ambient) 1 := (e' ⟨m, hm_mem⟩).property
  obtain ⟨ψ, ψinv, hψc, hψinvc, hψq, hψinv0, hψinv_sph, hψ_ψinv, hψinv_ψ⟩ :=
    sphere_upper_chart q hq
  -- Choose δ > 0 so t 0, t 1, s 0, s 1 > 0 on ball m δ.
  have hopen_pos : IsOpen {x : Ambient | 0 < t 0 x ∧ 0 < t 1 x ∧ 0 < s 0 x ∧ 0 < s 1 x} :=
    ((isOpen_Ioi.preimage (simplexCoord_continuous σ₁ 0)).inter
      ((isOpen_Ioi.preimage (simplexCoord_continuous σ₁ 1)).inter
        ((isOpen_Ioi.preimage (simplexCoord_continuous σ₂ 0)).inter
          (isOpen_Ioi.preimage (simplexCoord_continuous σ₂ 1)))))
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp hopen_pos m
    ⟨by simp [ht_m], by simp [ht_m], by simp [hs_m], by simp [hs_m]⟩
  let F₁ : Set Ambient := {x | (∀ i : Fin 4, 0 ≤ t i x) ∧ t 3 x = 0}
  let F₂ : Set Ambient := {x | (∀ i : Fin 4, 0 ≤ t i x) ∧ t 2 x = 0}
  have hF₁_closed : IsClosed F₁ := by
    have : F₁ = (⋂ i : Fin 4, simplexCoord σ₁ i ⁻¹' Set.Ici (0 : ℝ)) ∩
        simplexCoord σ₁ 3 ⁻¹' {(0 : ℝ)} := by ext x; simp [F₁, t]
    rw [this]
    exact (isClosed_iInter (fun i => isClosed_Ici.preimage (simplexCoord_continuous σ₁ i))).inter
      (isClosed_singleton.preimage (simplexCoord_continuous σ₁ 3))
  have hF₂_closed : IsClosed F₂ := by
    have : F₂ = (⋂ i : Fin 4, simplexCoord σ₁ i ⁻¹' Set.Ici (0 : ℝ)) ∩
        simplexCoord σ₁ 2 ⁻¹' {(0 : ℝ)} := by ext x; simp [F₂, t]
    rw [this]
    exact (isClosed_iInter (fun i => isClosed_Ici.preimage (simplexCoord_continuous σ₁ i))).inter
      (isClosed_singleton.preimage (simplexCoord_continuous σ₁ 2))
  have hB_closed : IsClosed B := hBeq ▸ σ₂.isCompact_closedInterior.isClosed
  have hA_closed : IsClosed A := hAeq ▸ σ₁.isCompact_closedInterior.isClosed
  let V : Set Ambient := (frontier A ∪ frontier B) ∩ Metric.ball m δ
  have hV_sub_F1 : V ⊆ F₁ ∪ (B ∪ F₂) := by
    intro x ⟨hxX, hxball⟩
    have hpos := hδ_ball hxball
    rcases hxX with hxA | hxB
    · obtain ⟨hnn, i, hi⟩ := (mem_frontier_iff σ₁ x).mp (hAeq ▸ hxA)
      fin_cases i
      · exact (ne_of_gt hpos.1 hi).elim
      · exact (ne_of_gt hpos.2.1 hi).elim
      · exact Or.inr (Or.inr ⟨hnn, hi⟩)
      · exact Or.inl ⟨hnn, hi⟩
    · exact Or.inr (Or.inl (hB_closed.closure_eq ▸ frontier_subset_closure hxB))
  have hV_sub_F2 : V ⊆ F₂ ∪ (B ∪ F₁) := by
    intro x ⟨hxX, hxball⟩
    have hpos := hδ_ball hxball
    rcases hxX with hxA | hxB
    · obtain ⟨hnn, i, hi⟩ := (mem_frontier_iff σ₁ x).mp (hAeq ▸ hxA)
      fin_cases i
      · exact (ne_of_gt hpos.1 hi).elim
      · exact (ne_of_gt hpos.2.1 hi).elim
      · exact Or.inl ⟨hnn, hi⟩
      · exact Or.inr (Or.inr ⟨hnn, hi⟩)
    · exact Or.inr (Or.inl (hB_closed.closure_eq ▸ frontier_subset_closure hxB))
  have hne_of_ne_m : ∀ x : Ambient, x ≠ m → t 2 x = 0 → t 3 x = 0 → (t 1 x - t 0 x) / 2 ≠ 0 := by
    intro x hxm h2 h3 heq
    apply hxm
    have hsum := simplexCoord_sum σ₁ x
    rw [Fin.sum_univ_four] at hsum
    have h01 : t 0 x = 1 / 2 ∧ t 1 x = 1 / 2 := ⟨by linarith, by linarith⟩
    rw [← simplexCoord_comb σ₁ x, Fin.sum_univ_four]
    change t 0 x • σ₁.points 0 + t 1 x • σ₁.points 1 + t 2 x • σ₁.points 2 +
      t 3 x • σ₁.points 3 = m
    rw [h01.1, h01.2, h2, h3]; dsimp [m]; module
  let w₁ : Ambient → ℂ := fun x =>
    if x ∈ F₁ then upperHalfToCircle ((t 1 x - t 0 x) / 2) (t 2 x) else 1
  let w₂ : Ambient → ℂ := fun x =>
    if x ∈ F₂ then upperHalfToCircle ((t 1 x - t 0 x) / 2) (t 3 x) else 1
  have hw₁_on_K : ∀ x ∈ (V \ {m}) ∩ (B ∪ F₂), w₁ x = 1 := by
    rintro x ⟨⟨_, hxm⟩, hBK⟩
    dsimp [w₁]
    split_ifs with h1
    · have h2 : t 2 x = 0 := by
        rcases hBK with hB' | h2'
        · have hxAB : x ∈ A ∩ B := ⟨hAeq ▸ (mem_closedInterior_iff σ₁ x).mpr h1.1, hB'⟩
          exact ((hF₁AB x).mp hxAB).2 2 (by decide)
        · exact h2'.2
      rw [h2]
      exact upperHalfToCircle_zero_im (hne_of_ne_m x hxm h2 h1.2)
    · rfl
  have hw₂_on_K : ∀ x ∈ (V \ {m}) ∩ (B ∪ F₁), w₂ x = 1 := by
    rintro x ⟨⟨_, hxm⟩, hBK⟩
    dsimp [w₂]
    split_ifs with h2
    · have h3 : t 3 x = 0 := by
        rcases hBK with hB' | h1'
        · have hxAB : x ∈ A ∩ B := ⟨hAeq ▸ (mem_closedInterior_iff σ₁ x).mpr h2.1, hB'⟩
          exact ((hF₁AB x).mp hxAB).2 3 (by decide)
        · exact h1'.2
      rw [h3]
      exact upperHalfToCircle_zero_im (hne_of_ne_m x hxm h2.2 h3)
    · rfl
  have hw₁_cont : ContinuousOn w₁ (V \ {m}) := by
    refine closed_cover_continuousOn hF₁_closed (hB_closed.union hF₂_closed)
      (fun x hx => hV_sub_F1 hx.1) ?_ ?_
    · have hpair : ContinuousOn (fun x => (((t 1 x - t 0 x) / 2), t 2 x)) ((V \ {m}) ∩ F₁) :=
        ((((simplexCoord_continuous σ₁ 1).sub (simplexCoord_continuous σ₁ 0)).div_const 2).prodMk
          (simplexCoord_continuous σ₁ 2)).continuousOn
      have hcomp := upperHalfToCircle_continuousOn.comp hpair (fun x ⟨⟨_, hxm⟩, h1⟩ => by
        by_contra hnot
        have h0 : (t 1 x - t 0 x) / 2 = 0 ∧ t 2 x = 0 :=
          ⟨Classical.not_not.mp (not_or.mp hnot).1, Classical.not_not.mp (not_or.mp hnot).2⟩
        exact hne_of_ne_m x hxm h0.2 h1.2 h0.1)
      exact hcomp.congr (fun x ⟨_, h1⟩ => by simp [w₁, h1])
    · exact continuousOn_const.congr (fun x hx => hw₁_on_K x hx)
  have hw₂_cont : ContinuousOn w₂ (V \ {m}) := by
    refine closed_cover_continuousOn hF₂_closed (hB_closed.union hF₁_closed)
      (fun x hx => hV_sub_F2 hx.1) ?_ ?_
    · have hpair : ContinuousOn (fun x => (((t 1 x - t 0 x) / 2), t 3 x)) ((V \ {m}) ∩ F₂) :=
        ((((simplexCoord_continuous σ₁ 1).sub (simplexCoord_continuous σ₁ 0)).div_const 2).prodMk
          (simplexCoord_continuous σ₁ 3)).continuousOn
      have hcomp := upperHalfToCircle_continuousOn.comp hpair (fun x ⟨⟨_, hxm⟩, h2⟩ => by
        by_contra hnot
        have h0 : (t 1 x - t 0 x) / 2 = 0 ∧ t 3 x = 0 :=
          ⟨Classical.not_not.mp (not_or.mp hnot).1, Classical.not_not.mp (not_or.mp hnot).2⟩
        exact hne_of_ne_m x hxm h2.2 h0.2 h0.1)
      exact hcomp.congr (fun x ⟨_, h2⟩ => by simp [w₂, h2])
    · exact continuousOn_const.congr (fun x hx => hw₂_on_K x hx)
  have hw₁_norm : ∀ x ∈ V \ {m}, ‖w₁ x‖ = 1 := by
    rintro x ⟨_, hxm⟩; dsimp [w₁]; split_ifs with h1
    · refine upperHalfToCircle_norm ?_
      by_contra hnot
      have h0 : (t 1 x - t 0 x) / 2 = 0 ∧ t 2 x = 0 :=
        ⟨Classical.not_not.mp (not_or.mp hnot).1, Classical.not_not.mp (not_or.mp hnot).2⟩
      exact hne_of_ne_m x hxm h0.2 h1.2 h0.1
    · norm_num
  have hw₂_norm : ∀ x ∈ V \ {m}, ‖w₂ x‖ = 1 := by
    rintro x ⟨_, hxm⟩; dsimp [w₂]; split_ifs with h2
    · refine upperHalfToCircle_norm ?_
      by_contra hnot
      have h0 : (t 1 x - t 0 x) / 2 = 0 ∧ t 3 x = 0 :=
        ⟨Classical.not_not.mp (not_or.mp hnot).1, Classical.not_not.mp (not_or.mp hnot).2⟩
      exact hne_of_ne_m x hxm h2.2 h0.2 h0.1
    · norm_num
  let invMap : ℂ → Ambient := fun z =>
    if hz : ‖z‖ < 1 then (e'.symm ⟨ψinv z, hψinv_sph z hz⟩).val else m
  have hinv_cont : ContinuousOn invMap {z : ℂ | ‖z‖ < 1} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hsub : Continuous (fun z : {z : ℂ | ‖z‖ < 1} =>
        (⟨ψinv z.val, hψinv_sph z.val z.property⟩ : Metric.sphere (0 : Ambient) 1)) :=
      (continuousOn_iff_continuous_domRestrict.mp hψinvc).subtype_mk _
    exact (continuous_subtype_val.comp (e'.symm.continuous.comp hsub)).congr (fun z => by
      have hz : ‖z.val‖ < 1 := z.property
      dsimp [invMap]
      rw [dif_pos hz])
  have hinv0 : invMap 0 = m := by
    dsimp [invMap]; rw [dif_pos (by norm_num : ‖(0 : ℂ)‖ < 1)]
    have : (⟨ψinv 0, hψinv_sph 0 (by norm_num)⟩ : Metric.sphere (0 : Ambient) 1) = e' ⟨m, hm_mem⟩ :=
      Subtype.ext hψinv0
    rw [this, e'.symm_apply_apply]
  have hinv_at0 : ContinuousAt invMap 0 :=
    hinv_cont.continuousAt (IsOpen.mem_nhds (isOpen_lt continuous_norm continuous_const) (by norm_num))
  obtain ⟨R₀, hR₀, hR₀_map⟩ := Metric.continuousAt_iff.mp hinv_at0 δ hδ
  let R : ℝ := min R₀ 1
  have hR : 0 < R := lt_min hR₀ zero_lt_one
  have hR_le1 : R ≤ 1 := min_le_right _ _
  have hinv_maps : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R → invMap z ∈ V \ {m} := by
    intro z hzp hzl
    have hz1 : ‖z‖ < 1 := lt_of_lt_of_le hzl hR_le1
    have hdist : dist (invMap z) m < δ := by
      rw [← hinv0]
      exact hR₀_map (by rw [dist_zero_right]; exact lt_of_lt_of_le hzl (min_le_left _ _))
    refine ⟨⟨?_, by simpa [Metric.mem_ball] using hdist⟩, ?_⟩
    · dsimp [invMap]; rw [dif_pos hz1]; exact (e'.symm ⟨ψinv z, hψinv_sph z hz1⟩).property
    · intro hzm
      dsimp [invMap] at hzm; rw [dif_pos hz1] at hzm
      have heq_s : e'.symm ⟨ψinv z, hψinv_sph z hz1⟩ = ⟨m, hm_mem⟩ := Subtype.ext hzm
      have hψeq : ψinv z = q := congrArg Subtype.val (by simpa [e'.apply_symm_apply] using congrArg e' heq_s)
      have hz0 : z = 0 := by rw [← hψ_ψinv z hz1, hψeq, hψq]
      rw [hz0, norm_zero] at hzp
      linarith
  let h₁ : ℂ → ℂ := fun z => w₁ (invMap z)
  let h₂ : ℂ → ℂ := fun z => w₂ (invMap z)
  have hh₁c : ContinuousOn h₁ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R} :=
    hw₁_cont.comp (hinv_cont.mono (fun z hz => lt_of_lt_of_le hz.2 hR_le1))
      (fun z hz => hinv_maps z hz.1 hz.2)
  have hh₂c : ContinuousOn h₂ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R} :=
    hw₂_cont.comp (hinv_cont.mono (fun z hz => lt_of_lt_of_le hz.2 hR_le1))
      (fun z hz => hinv_maps z hz.1 hz.2)
  -- Choose η > 0 so x ∈ X with dist x m < η satisfies x ∈ V, 0 < dot3 q (e' x), and ‖ψ (e' x)‖ < R.
  have hopen_X : IsOpen {x : (frontier A ∪ frontier B : Set Ambient) |
      0 < dot3 q (e' x).val ∧ ‖ψ (e' x).val‖ < R} := by
    have hdotq : Continuous (fun x : (frontier A ∪ frontier B : Set Ambient) => dot3 q (e' x).val) := by
      have hd : Continuous (dot3 q) :=
        ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).add
          (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1))).add
          (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))
      exact hd.comp (continuous_subtype_val.comp e'.continuous)
    exact (isOpen_Ioi.preimage hdotq).inter
      (isOpen_lt (continuous_norm.comp (hψc.comp (continuous_subtype_val.comp e'.continuous))) continuous_const)
  have hq1 : dot3 q q = 1 := by
    rw [← norm_sq_eq_dot3]; have : ‖q‖ = 1 := by simpa [Metric.mem_sphere] using hq
    rw [this]; norm_num
  obtain ⟨η₀, hη₀, hη₀_ball⟩ := Metric.isOpen_iff.mp hopen_X ⟨m, hm_mem⟩
    ⟨by change 0 < dot3 q q; rw [hq1]; norm_num, by change ‖ψ q‖ < R; rw [hψq, norm_zero]; exact hR⟩
  let η : ℝ := min η₀ δ
  have hη : 0 < η := lt_min hη₀ hδ
  let d : Ambient := σ₁.points 1 - σ₁.points 0
  let M : ℝ := ‖d‖ + ‖σ₁.points 2 - m‖ + ‖σ₁.points 3 - m‖ + ‖σ₂.points 2 - m‖ + 1
  have hM : 0 < M := by positivity
  let ρ : ℝ := min (1 / 4) (η / (2 * M))
  have hρ : 0 < ρ := lt_min (by norm_num) (div_pos hη (by positivity))
  have hρ_le : ρ ≤ 1 / 4 := min_le_left _ _
  have hρ_M : ρ * M < η := by
    calc ρ * M ≤ (η / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = η / 2 := by field_simp
      _ < η := half_lt_self hη
  -- Build the two explicit loops c₁, c₂ in V \ {m}.
  let c₁ : ℝ → Ambient := fun r =>
    if r ≤ 1 / 2 then m + (ρ * Real.cos (2 * π * r)) • d + (ρ * Real.sin (2 * π * r)) • (σ₁.points 2 - m)
    else m + (ρ * Real.cos (2 * π * r)) • d + (-(ρ * Real.sin (2 * π * r))) • (σ₂.points 2 - m)
  let c₂ : ℝ → Ambient := fun r =>
    if r ≤ 1 / 2 then m + (ρ * Real.cos (2 * π * r)) • d + (ρ * Real.sin (2 * π * r)) • (σ₁.points 3 - m)
    else m + (ρ * Real.cos (2 * π * r)) • d + (-(ρ * Real.sin (2 * π * r))) • (σ₂.points 2 - m)
  have hcoords_A : ∀ (k : Fin 4) (hk : k = 2 ∨ k = 3) (a u : ℝ),
      |a| ≤ ρ → 0 ≤ u → u ≤ ρ →
      let p := m + a • d + u • (σ₁.points k - m)
      (∀ i : Fin 4, t i p =
        if i = 0 then (1 - u) / 2 - a
        else if i = 1 then (1 - u) / 2 + a
        else if i = k then u else 0) ∧ p ∈ frontier A ∧ p ∈ F₁ ∪ F₂ ∧
      (k = 2 → p ∈ F₁) ∧ (k = 3 → p ∈ F₂) ∧
      (a ≠ 0 ∨ u ≠ 0 → p ≠ m) ∧ ‖p - m‖ < η := by
    intro k hk a u ha hu0 huρ p
    have hc : ∀ i : Fin 4, t i p =
        if i = 0 then (1 - u) / 2 - a
        else if i = 1 then (1 - u) / 2 + a
        else if i = k then u else 0 := fun i => by
      refine simplexCoord_unique σ₁ (fun j =>
        if j = 0 then (1 - u) / 2 - a
        else if j = 1 then (1 - u) / 2 + a
        else if j = k then u else 0) ?_ p ?_ i
      · rcases hk with rfl | rfl <;> (rw [Fin.sum_univ_four]; simp)
      · rcases hk with rfl | rfl <;> (rw [Fin.sum_univ_four]; dsimp [p, m, d]; simp; module)
    have hnn : ∀ i : Fin 4, 0 ≤ t i p := fun i => by
      rw [hc]; split_ifs <;> linarith [abs_le.mp ha, hρ_le]
    have hF1 : k = 2 → p ∈ F₁ := fun hk2 => ⟨hnn, by rw [hc, hk2]; simp⟩
    have hF2 : k = 3 → p ∈ F₂ := fun hk3 => ⟨hnn, by rw [hc, hk3]; simp⟩
    have hfr : p ∈ frontier A := by
      rw [hAeq, mem_frontier_iff]
      rcases hk with rfl | rfl
      · exact ⟨hnn, 3, (hF1 rfl).2⟩
      · exact ⟨hnn, 2, (hF2 rfl).2⟩
    have hne : a ≠ 0 ∨ u ≠ 0 → p ≠ m := fun hne hpm => by
      have e0 := hc 0
      have e1 := hc 1
      have ek := hc k
      rw [hpm, ht_m] at e0 e1 ek
      rcases hk with rfl | rfl <;> simp at e0 e1 ek <;> rcases hne with h | h <;> exact h (by linarith)
    have hdist : ‖p - m‖ < η := by
      calc ‖p - m‖ = ‖a • d + u • (σ₁.points k - m)‖ := by dsimp [p]; congr 1; module
        _ ≤ ‖a • d‖ + ‖u • (σ₁.points k - m)‖ := norm_add_le _ _
        _ = |a| * ‖d‖ + u * ‖σ₁.points k - m‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hu0]
        _ ≤ ρ * ‖d‖ + ρ * ‖σ₁.points k - m‖ :=
            add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
              (mul_le_mul_of_nonneg_right huρ (norm_nonneg _))
        _ ≤ ρ * M := by
            rcases hk with rfl | rfl <;> dsimp [M] <;>
              nlinarith [hρ, norm_nonneg d, norm_nonneg (σ₁.points 2 - m),
                norm_nonneg (σ₁.points 3 - m), norm_nonneg (σ₂.points 2 - m)]
        _ < η := hρ_M
    exact ⟨hc, hfr, by rcases hk with rfl | rfl; exact Or.inl (hF1 rfl); exact Or.inr (hF2 rfl),
      hF1, hF2, hne, hdist⟩
  have hcoords_B : ∀ (a u : ℝ), |a| ≤ ρ → 0 ≤ u → u ≤ ρ →
      let p := m + a • d + u • (σ₂.points 2 - m)
      p ∈ frontier B ∧ p ∈ B ∧ (a ≠ 0 ∨ u ≠ 0 → p ≠ m) ∧ ‖p - m‖ < η := by
    intro a u ha hu0 huρ p
    have hc : ∀ i : Fin 4, s i p =
        if i = 0 then (1 - u) / 2 - a
        else if i = 1 then (1 - u) / 2 + a
        else if i = 2 then u else 0 := fun i => by
      refine simplexCoord_unique σ₂ (fun j =>
        if j = 0 then (1 - u) / 2 - a
        else if j = 1 then (1 - u) / 2 + a
        else if j = 2 then u else 0) ?_ p ?_ i
      · rw [Fin.sum_univ_four]; simp
      · rw [Fin.sum_univ_four]; dsimp [p, m, d]
        rw [hpts 0 (by decide), hpts 1 (by decide)]; simp; module
    have hnn : ∀ i : Fin 4, 0 ≤ s i p := fun i => by
      rw [hc]; split_ifs <;> linarith [abs_le.mp ha, hρ_le]
    have hfr : p ∈ frontier B := by
      rw [hBeq, mem_frontier_iff]
      exact ⟨hnn, 3, by change s 3 p = 0; rw [hc 3]; simp⟩
    have hmemB : p ∈ B := hBeq ▸ (mem_closedInterior_iff σ₂ p).mpr hnn
    have hne : a ≠ 0 ∨ u ≠ 0 → p ≠ m := fun hne hpm => by
      have e0 := hc 0; have e1 := hc 1; have e2 := hc 2
      rw [hpm, hs_m] at e0 e1 e2
      simp at e0 e1 e2
      rcases hne with h | h <;> exact h (by linarith)
    have hdist : ‖p - m‖ < η := by
      calc ‖p - m‖ = ‖a • d + u • (σ₂.points 2 - m)‖ := by dsimp [p]; congr 1; module
        _ ≤ ‖a • d‖ + ‖u • (σ₂.points 2 - m)‖ := norm_add_le _ _
        _ = |a| * ‖d‖ + u * ‖σ₂.points 2 - m‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hu0]
        _ ≤ ρ * ‖d‖ + ρ * ‖σ₂.points 2 - m‖ :=
            add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
              (mul_le_mul_of_nonneg_right huρ (norm_nonneg _))
        _ ≤ ρ * M := by
            dsimp [M]; nlinarith [hρ, norm_nonneg d, norm_nonneg (σ₁.points 2 - m),
              norm_nonneg (σ₁.points 3 - m), norm_nonneg (σ₂.points 2 - m)]
        _ < η := hρ_M
    exact ⟨hfr, hmemB, hne, hdist⟩
  have htrig_ne : ∀ r : ℝ, ρ * Real.cos (2 * π * r) ≠ 0 ∨ ρ * Real.sin (2 * π * r) ≠ 0 := by
    intro r; by_contra hnot
    have h1 : Real.cos (2 * π * r) = 0 :=
      (mul_eq_zero.mp (Classical.not_not.mp (not_or.mp hnot).1)).resolve_left hρ.ne'
    have h2 : Real.sin (2 * π * r) = 0 :=
      (mul_eq_zero.mp (Classical.not_not.mp (not_or.mp hnot).2)).resolve_left hρ.ne'
    have := Real.sin_sq_add_cos_sq (2 * π * r)
    rw [h1, h2] at this; norm_num at this
  have hcos_abs : ∀ r : ℝ, |ρ * Real.cos (2 * π * r)| ≤ ρ := fun r => by
    rw [abs_mul, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (Real.abs_cos_le_one _)
  have hsin_nn : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ ρ * Real.sin (2 * π * r) := fun r hr =>
    mul_nonneg hρ.le (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hr.1, Real.pi_pos])
      (by nlinarith [hr.2, Real.pi_pos]))
  have hsin_np : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 1, 0 ≤ -(ρ * Real.sin (2 * π * r)) := fun r hr => by
    have : Real.sin (2 * π * r) ≤ 0 := by
      have heq : Real.sin (2 * π * r) = -Real.sin (2 * π * r - π) := by
        have := Real.sin_sub_pi (2 * π * r); linarith
      rw [heq]; apply neg_nonpos_of_nonneg
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hr.1, Real.pi_pos])
        (by nlinarith [hr.2, Real.pi_pos])
    nlinarith [hρ]
  have hsin_le : ∀ r : ℝ, |ρ * Real.sin (2 * π * r)| ≤ ρ := fun r => by
    rw [abs_mul, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (Real.abs_sin_le_one _)
  have hhalf_sin : Real.sin (2 * π * (1 / 2 : ℝ)) = 0 := by
    rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.sin_pi]
  have hloop_props : ∀ (k : Fin 4) (hk : k = 2 ∨ k = 3) (c : ℝ → Ambient),
      (∀ r, c r = if r ≤ 1 / 2
        then m + (ρ * Real.cos (2 * π * r)) • d + (ρ * Real.sin (2 * π * r)) • (σ₁.points k - m)
        else m + (ρ * Real.cos (2 * π * r)) • d + (-(ρ * Real.sin (2 * π * r))) • (σ₂.points 2 - m)) →
      Continuous c ∧ c 0 = c 1 ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, c r ∈ V \ {m}) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ‖c r - m‖ < η) := by
    intro k hk c hcdef
    have hL : ContinuousOn c (Set.Iic (1 / 2 : ℝ)) := by
      have : Continuous (fun r : ℝ =>
          m + (ρ * Real.cos (2 * π * r)) • d + (ρ * Real.sin (2 * π * r)) • (σ₁.points k - m)) := by
        exact (continuous_const.add ((continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).smul continuous_const)).add
          ((continuous_const.mul (Real.continuous_sin.comp
            (continuous_const.mul continuous_id))).smul continuous_const)
      exact this.continuousOn.congr (fun r hr => by
        rw [hcdef, if_pos (show r ≤ 1 / 2 from hr)])
    have hR : ContinuousOn c (Set.Ici (1 / 2 : ℝ)) := by
      have : Continuous (fun r : ℝ =>
          m + (ρ * Real.cos (2 * π * r)) • d + (-(ρ * Real.sin (2 * π * r))) • (σ₂.points 2 - m)) := by
        exact (continuous_const.add ((continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).smul continuous_const)).add
          ((continuous_const.mul (Real.continuous_sin.comp
            (continuous_const.mul continuous_id))).neg.smul continuous_const)
      exact this.continuousOn.congr (fun r hr => by
        rw [hcdef]
        split_ifs with hle
        · have hr_eq : r = 1 / 2 := le_antisymm hle hr
          have hsin0 : Real.sin (2 * π * r) = 0 := by rw [hr_eq]; exact hhalf_sin
          simp [hsin0]
        · rfl)
    have hcc : Continuous c := by
      rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (1 / 2 : ℝ))]
      exact hL.union_of_isClosed hR isClosed_Iic isClosed_Ici
    have hloop : c 0 = c 1 := by
      rw [hcdef 0, hcdef 1, if_pos (by norm_num), if_neg (by norm_num)]
      simp [Real.cos_two_pi, Real.sin_two_pi]
    have hmem : ∀ r ∈ Set.Icc (0 : ℝ) 1, c r ∈ V \ {m} ∧ ‖c r - m‖ < η := fun r hr => by
      rw [hcdef r]; split_ifs with hle
      · have hp := hcoords_A k hk (ρ * Real.cos (2 * π * r)) (ρ * Real.sin (2 * π * r))
          (hcos_abs r) (hsin_nn r ⟨hr.1, hle⟩) ((le_abs_self _).trans (hsin_le r))
        exact ⟨⟨⟨Or.inl hp.2.1, by
            rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hp.2.2.2.2.2.2 (min_le_right _ _)⟩,
          hp.2.2.2.2.2.1 (htrig_ne r)⟩, hp.2.2.2.2.2.2⟩
      · have hp := hcoords_B (ρ * Real.cos (2 * π * r)) (-(ρ * Real.sin (2 * π * r)))
          (hcos_abs r) (hsin_np r ⟨le_of_not_ge hle, hr.2⟩) (by linarith [(abs_le.mp (hsin_le r)).1])
        have hne' : ρ * Real.cos (2 * π * r) ≠ 0 ∨ -(ρ * Real.sin (2 * π * r)) ≠ 0 := by
          rcases htrig_ne r with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (neg_ne_zero.mpr h2)
        exact ⟨⟨⟨Or.inr hp.1, by
            rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hp.2.2.2 (min_le_right _ _)⟩,
          hp.2.2.1 hne'⟩, hp.2.2.2⟩
    exact ⟨hcc, hloop, fun r hr => (hmem r hr).1, fun r hr => (hmem r hr).2⟩
  obtain ⟨hc₁c, hc₁loop, hc₁V, hc₁η⟩ := hloop_props 2 (Or.inl rfl) c₁ (fun _ => rfl)
  obtain ⟨hc₂c, hc₂loop, hc₂V, hc₂η⟩ := hloop_props 3 (Or.inr rfl) c₂ (fun _ => rfl)
  -- Build γⱼ = ψ ∘ e' ∘ cⱼ on [0, 1].
  let γ₁ : ℝ → ℂ := fun r => if hr : r ∈ Set.Icc (0 : ℝ) 1 then ψ (e' ⟨c₁ r, (hc₁V r hr).1.1⟩).val else 0
  let γ₂ : ℝ → ℂ := fun r => if hr : r ∈ Set.Icc (0 : ℝ) 1 then ψ (e' ⟨c₂ r, (hc₂V r hr).1.1⟩).val else 0
  have hγ_props : ∀ (c : ℝ → Ambient) (hcc : Continuous c) (hcloop : c 0 = c 1)
      (hcV : ∀ r ∈ Set.Icc (0 : ℝ) 1, c r ∈ V \ {m}) (hcη : ∀ r ∈ Set.Icc (0 : ℝ) 1, ‖c r - m‖ < η)
      (γ : ℝ → ℂ) (hγdef : ∀ r, γ r = if hr : r ∈ Set.Icc (0 : ℝ) 1 then ψ (e' ⟨c r, (hcV r hr).1.1⟩).val else 0),
      ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < ‖γ r‖ ∧ ‖γ r‖ < R ∧ invMap (γ r) = c r) := by
    intro c hcc hcloop hcV hcη γ hγdef
    have hγc : ContinuousOn γ (Set.Icc 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hsub : Continuous (fun r : Set.Icc (0 : ℝ) 1 =>
          (⟨c r.val, (hcV r.val r.property).1.1⟩ : (frontier A ∪ frontier B : Set Ambient))) :=
        (hcc.comp continuous_subtype_val).subtype_mk _
      exact (hψc.comp (continuous_subtype_val.comp (e'.continuous.comp hsub))).congr (fun r => by
        dsimp [Set.domRestrict]; rw [hγdef, dif_pos r.property])
    have hγloop : γ 0 = γ 1 := by
      rw [hγdef 0, hγdef 1, dif_pos ⟨le_rfl, zero_le_one⟩, dif_pos ⟨zero_le_one, le_rfl⟩]
      exact congrArg (fun u => ψ (e' u).val) (Subtype.ext hcloop)
    have hγp : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < ‖γ r‖ ∧ ‖γ r‖ < R ∧ invMap (γ r) = c r := fun r hr => by
      have hdist : dist (⟨c r, (hcV r hr).1.1⟩ : (frontier A ∪ frontier B : Set Ambient)) ⟨m, hm_mem⟩ < η₀ := by
        change dist (c r) m < η₀; rw [dist_eq_norm]; exact lt_of_lt_of_le (hcη r hr) (min_le_left _ _)
      have ⟨hdot, hltR⟩ := hη₀_ball hdist
      have hγr : γ r = ψ (e' ⟨c r, (hcV r hr).1.1⟩).val := by rw [hγdef, dif_pos hr]
      have ⟨hlt1, hinv_eq⟩ := hψinv_ψ (e' ⟨c r, (hcV r hr).1.1⟩).val (e' ⟨c r, (hcV r hr).1.1⟩).property hdot
      have hpos : 0 < ‖γ r‖ := by
        rw [norm_pos_iff]; intro hz0
        rw [hγr] at hz0
        have heq_q : (e' ⟨c r, (hcV r hr).1.1⟩).val = q := by rw [← hinv_eq, hz0, hψinv0]
        have : (⟨c r, (hcV r hr).1.1⟩ : (frontier A ∪ frontier B : Set Ambient)) = ⟨m, hm_mem⟩ :=
          e'.injective (Subtype.ext heq_q)
        exact (hcV r hr).2 (congrArg Subtype.val this)
      have hback : invMap (γ r) = c r := by
        rw [hγr]; dsimp [invMap]; rw [dif_pos hlt1]
        have : (⟨ψinv (ψ (e' ⟨c r, (hcV r hr).1.1⟩).val), hψinv_sph _ hlt1⟩ :
            Metric.sphere (0 : Ambient) 1) = e' ⟨c r, (hcV r hr).1.1⟩ := Subtype.ext hinv_eq
        rw [this, e'.symm_apply_apply]
      exact ⟨hpos, hγr ▸ hltR, hback⟩
    exact ⟨hγc, hγloop, hγp⟩
  obtain ⟨hγ₁c, hγ₁loop, hγ₁p⟩ := hγ_props c₁ hc₁c hc₁loop hc₁V hc₁η γ₁ (fun _ => rfl)
  obtain ⟨hγ₂c, hγ₂loop, hγ₂p⟩ := hγ_props c₂ hc₂c hc₂loop hc₂V hc₂η γ₂ (fun _ => rfl)
  let θ_bump : ℝ → ℝ := fun r => if r ≤ 1 / 2 then 4 * π * r else 2 * π
  have hθ_bump_cont : ContinuousOn θ_bump (Set.Icc 0 1) := by
    have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) ∪ Set.Icc (1 / 2) 1 :=
      (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact ((continuous_const (y := (4 * π : ℝ))).mul continuous_id).continuousOn.congr
        (fun r hr => by dsimp [θ_bump]; rw [if_pos hr.2])
    · exact (continuousOn_const (c := (2 * π : ℝ))).congr (fun r hr => by
        dsimp [θ_bump]; split_ifs with hle
        · have : r = 1 / 2 := le_antisymm hle hr.1; rw [this]; ring
        · rfl)
  have hθ_diag : ∀ (k : Fin 4) (hk : k = 2 ∨ k = 3) (c : ℝ → Ambient)
      (hcdef : ∀ r, c r = if r ≤ 1 / 2
        then m + (ρ * Real.cos (2 * π * r)) • d + (ρ * Real.sin (2 * π * r)) • (σ₁.points k - m)
        else m + (ρ * Real.cos (2 * π * r)) • d + (-(ρ * Real.sin (2 * π * r))) • (σ₂.points 2 - m))
      (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1),
      Complex.exp (↑(θ_bump r) * Complex.I) = (if k = 2 then w₁ else w₂) (c r) := by
    intro k hk c hcdef r hr
    by_cases hle : r ≤ 1 / 2
    · rw [show θ_bump r = 4 * π * r by dsimp [θ_bump]; rw [if_pos hle]]
      rw [hcdef r, if_pos hle]
      have hp := hcoords_A k hk (ρ * Real.cos (2 * π * r)) (ρ * Real.sin (2 * π * r))
        (hcos_abs r) (hsin_nn r ⟨hr.1, hle⟩) ((le_abs_self _).trans (hsin_le r))
      rcases hk with rfl | rfl
      · simp only [if_true]; dsimp [w₁]; rw [if_pos (hp.2.2.2.1 rfl)]
        rw [hp.1 1, hp.1 0, hp.1 2]
        rw [show ((if (1 : Fin 4) = 0 then (1 - ρ * Real.sin (2 * π * r)) / 2 - ρ * Real.cos (2 * π * r)
              else if (1 : Fin 4) = 1 then (1 - ρ * Real.sin (2 * π * r)) / 2 + ρ * Real.cos (2 * π * r)
              else if (1 : Fin 4) = 2 then ρ * Real.sin (2 * π * r) else 0) -
            (if (0 : Fin 4) = 0 then (1 - ρ * Real.sin (2 * π * r)) / 2 - ρ * Real.cos (2 * π * r)
              else if (0 : Fin 4) = 1 then (1 - ρ * Real.sin (2 * π * r)) / 2 + ρ * Real.cos (2 * π * r)
              else if (0 : Fin 4) = 2 then ρ * Real.sin (2 * π * r) else 0)) / 2 =
          ρ * Real.cos (2 * π * r) by simp]
        rw [show (if (2 : Fin 4) = 0 then (1 - ρ * Real.sin (2 * π * r)) / 2 - ρ * Real.cos (2 * π * r)
              else if (2 : Fin 4) = 1 then (1 - ρ * Real.sin (2 * π * r)) / 2 + ρ * Real.cos (2 * π * r)
              else if (2 : Fin 4) = 2 then ρ * Real.sin (2 * π * r) else 0) =
          ρ * Real.sin (2 * π * r) by simp]
        exact (upperHalfToCircle_semicircle hρ).symm
      · simp only [show (3 : Fin 4) ≠ 2 by decide, if_false]; dsimp [w₂]; rw [if_pos (hp.2.2.2.2.1 rfl)]
        rw [hp.1 1, hp.1 0, hp.1 3]
        rw [show ((if (1 : Fin 4) = 0 then (1 - ρ * Real.sin (2 * π * r)) / 2 - ρ * Real.cos (2 * π * r)
              else if (1 : Fin 4) = 1 then (1 - ρ * Real.sin (2 * π * r)) / 2 + ρ * Real.cos (2 * π * r)
              else if (1 : Fin 4) = 3 then ρ * Real.sin (2 * π * r) else 0) -
            (if (0 : Fin 4) = 0 then (1 - ρ * Real.sin (2 * π * r)) / 2 - ρ * Real.cos (2 * π * r)
              else if (0 : Fin 4) = 1 then (1 - ρ * Real.sin (2 * π * r)) / 2 + ρ * Real.cos (2 * π * r)
              else if (0 : Fin 4) = 3 then ρ * Real.sin (2 * π * r) else 0)) / 2 =
          ρ * Real.cos (2 * π * r) by simp]
        rw [show (if (3 : Fin 4) = 0 then (1 - ρ * Real.sin (2 * π * r)) / 2 - ρ * Real.cos (2 * π * r)
              else if (3 : Fin 4) = 1 then (1 - ρ * Real.sin (2 * π * r)) / 2 + ρ * Real.cos (2 * π * r)
              else if (3 : Fin 4) = 3 then ρ * Real.sin (2 * π * r) else 0) =
          ρ * Real.sin (2 * π * r) by simp]
        exact (upperHalfToCircle_semicircle hρ).symm
    · rw [show θ_bump r = 2 * π by dsimp [θ_bump]; rw [if_neg hle]]
      rw [hcdef r, if_neg hle]
      have hp := hcoords_B (ρ * Real.cos (2 * π * r)) (-(ρ * Real.sin (2 * π * r)))
        (hcos_abs r) (hsin_np r ⟨le_of_not_ge hle, hr.2⟩) (by linarith [(abs_le.mp (hsin_le r)).1])
      have hne' : ρ * Real.cos (2 * π * r) ≠ 0 ∨ -(ρ * Real.sin (2 * π * r)) ≠ 0 := by
        rcases htrig_ne r with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (neg_ne_zero.mpr h2)
      have hVmem : m + (ρ * Real.cos (2 * π * r)) • d + (-(ρ * Real.sin (2 * π * r))) • (σ₂.points 2 - m) ∈
          (V \ {m}) := ⟨⟨Or.inr hp.1, by
            rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hp.2.2.2 (min_le_right _ _)⟩,
          hp.2.2.1 hne'⟩
      rw [show ((2 * π : ℝ) : ℂ) * Complex.I = 2 * (π : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I]
      rcases hk with rfl | rfl
      · simp only [if_true]; exact (hw₁_on_K _ ⟨hVmem, Or.inl hp.2.1⟩).symm
      · simp only [show (3 : Fin 4) ≠ 2 by decide, if_false]; exact (hw₂_on_K _ ⟨hVmem, Or.inl hp.2.1⟩).symm
  have hθ_off : ∀ (k : Fin 4) (hk : k = 2 ∨ k = 3) (c : ℝ → Ambient)
      (hcdef : ∀ r, c r = if r ≤ 1 / 2
        then m + (ρ * Real.cos (2 * π * r)) • d + (ρ * Real.sin (2 * π * r)) • (σ₁.points k - m)
        else m + (ρ * Real.cos (2 * π * r)) • d + (-(ρ * Real.sin (2 * π * r))) • (σ₂.points 2 - m))
      (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1),
      Complex.exp (↑(0 : ℝ) * Complex.I) = (if k = 2 then w₂ else w₁) (c r) := by
    intro k hk c hcdef r hr
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    by_cases hle : r ≤ 1 / 2
    · rw [hcdef r, if_pos hle]
      have hp := hcoords_A k hk (ρ * Real.cos (2 * π * r)) (ρ * Real.sin (2 * π * r))
        (hcos_abs r) (hsin_nn r ⟨hr.1, hle⟩) ((le_abs_self _).trans (hsin_le r))
      have hVmem : m + (ρ * Real.cos (2 * π * r)) • d + (ρ * Real.sin (2 * π * r)) • (σ₁.points k - m) ∈
          (V \ {m}) := ⟨⟨Or.inl hp.2.1, by
            rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hp.2.2.2.2.2.2 (min_le_right _ _)⟩,
          hp.2.2.2.2.2.1 (htrig_ne r)⟩
      rcases hk with rfl | rfl
      · simp only [if_true]; exact (hw₂_on_K _ ⟨hVmem, Or.inr (hp.2.2.2.1 rfl)⟩).symm
      · simp only [show (3 : Fin 4) ≠ 2 by decide, if_false]; exact (hw₁_on_K _ ⟨hVmem, Or.inr (hp.2.2.2.2.1 rfl)⟩).symm
    · rw [hcdef r, if_neg hle]
      have hp := hcoords_B (ρ * Real.cos (2 * π * r)) (-(ρ * Real.sin (2 * π * r)))
        (hcos_abs r) (hsin_np r ⟨le_of_not_ge hle, hr.2⟩) (by linarith [(abs_le.mp (hsin_le r)).1])
      have hne' : ρ * Real.cos (2 * π * r) ≠ 0 ∨ -(ρ * Real.sin (2 * π * r)) ≠ 0 := by
        rcases htrig_ne r with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (neg_ne_zero.mpr h2)
      have hVmem : m + (ρ * Real.cos (2 * π * r)) • d + (-(ρ * Real.sin (2 * π * r))) • (σ₂.points 2 - m) ∈
          (V \ {m}) := ⟨⟨Or.inr hp.1, by
            rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hp.2.2.2 (min_le_right _ _)⟩,
          hp.2.2.1 hne'⟩
      rcases hk with rfl | rfl
      · simp only [if_true]; exact (hw₂_on_K _ ⟨hVmem, Or.inl hp.2.1⟩).symm
      · simp only [show (3 : Fin 4) ≠ 2 by decide, if_false]; exact (hw₁_on_K _ ⟨hVmem, Or.inl hp.2.1⟩).symm
  exact no_rank_two_factor_punctured_disk hR hh₁c hh₂c
    (fun z hzp hzl => hw₁_norm _ (hinv_maps z hzp hzl))
    (fun z hzp hzl => hw₂_norm _ (hinv_maps z hzp hzl))
    hγ₁c hγ₂c (fun r hr => (hγ₁p r hr).1) (fun r hr => (hγ₁p r hr).2.1)
    (fun r hr => (hγ₂p r hr).1) (fun r hr => (hγ₂p r hr).2.1)
    hγ₁loop hγ₂loop
    hθ_bump_cont continuousOn_const continuousOn_const hθ_bump_cont
    (fun r hr => by
      change Complex.exp (↑(θ_bump r) * Complex.I) = w₁ (invMap (γ₁ r))
      rw [(hγ₁p r hr).2.2]; simpa using hθ_diag 2 (Or.inl rfl) c₁ (fun _ => rfl) r hr)
    (fun r hr => by
      change Complex.exp (↑(0 : ℝ) * Complex.I) = w₁ (invMap (γ₂ r))
      rw [(hγ₂p r hr).2.2]; simpa using hθ_off 3 (Or.inr rfl) c₂ (fun _ => rfl) r hr)
    (fun r hr => by
      change Complex.exp (↑(0 : ℝ) * Complex.I) = w₂ (invMap (γ₁ r))
      rw [(hγ₁p r hr).2.2]; simpa using hθ_off 2 (Or.inl rfl) c₁ (fun _ => rfl) r hr)
    (fun r hr => by
      change Complex.exp (↑(θ_bump r) * Complex.I) = w₂ (invMap (γ₂ r))
      rw [(hγ₂p r hr).2.2]; simpa using hθ_diag 3 (Or.inr rfl) c₂ (fun _ => rfl) r hr)
    (by dsimp [θ_bump]; norm_num) (by norm_num) (by norm_num) (by dsimp [θ_bump]; norm_num)

private def bipyramid : Set Ambient :=
  {y : Ambient |
    |y 2| ≤ 1 - y 0 - y 1 ∧
    |y 2| ≤ 1 + 2 * y 0 - y 1 ∧
    |y 2| ≤ 1 - y 0 + 2 * y 1}

private lemma bipyramid_homeo_ball :
    Nonempty ((bipyramid : Set Ambient) ≃ₜ Metric.closedBall (0 : Ambient) 1) := by
  have hc0 : Continuous (fun y : Ambient => y 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
  have hc1 : Continuous (fun y : Ambient => y 1) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
  have hc2 : Continuous (fun y : Ambient => y 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  have hconv : Convex ℝ bipyramid := by
    intro x hx y hy a b ha hb hab
    have htri : |a * x 2 + b * y 2| ≤ a * |x 2| + b * |y 2| := by
      calc |a * x 2 + b * y 2| ≤ |a * x 2| + |b * y 2| := abs_add_le _ _
        _ = a * |x 2| + b * |y 2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [htri, hx.1, hy.1, ha, hb, hab]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [htri, hx.2.1, hy.2.1, ha, hb, hab]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [htri, hx.2.2, hy.2.2, ha, hb, hab]
  have hclosed : IsClosed bipyramid :=
    (isClosed_le hc2.abs ((continuous_const.sub hc0).sub hc1)).inter
      ((isClosed_le hc2.abs ((continuous_const.add (continuous_const.mul hc0)).sub hc1)).inter
        (isClosed_le hc2.abs ((continuous_const.sub hc0).add (continuous_const.mul hc1))))
  have hbdd : Bornology.IsBounded bipyramid := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Ambient)]
    refine ⟨2, fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 : |y 0| ≤ 1 := abs_le.mpr ⟨by linarith [abs_nonneg (y 2), hy.1, hy.2.1, hy.2.2],
      by linarith [abs_nonneg (y 2), hy.1, hy.2.1, hy.2.2]⟩
    have h1 : |y 1| ≤ 1 := abs_le.mpr ⟨by linarith [abs_nonneg (y 2), hy.1, hy.2.1, hy.2.2],
      by linarith [abs_nonneg (y 2), hy.1, hy.2.1, hy.2.2]⟩
    have h2 : |y 2| ≤ 1 := by linarith [hy.1, hy.2.1, hy.2.2]
    have hns : ‖y‖ ^ 2 ≤ 4 := by
      rw [norm_sq_eq_dot3]; dsimp [dot3]
      nlinarith [sq_abs (y 0), sq_abs (y 1), sq_abs (y 2), h0, h1, h2,
        abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]
    nlinarith [norm_nonneg y]
  have hint : (interior bipyramid).Nonempty := by
    let U : Set Ambient := {y | |y 2| < 1 - y 0 - y 1 ∧ |y 2| < 1 + 2 * y 0 - y 1 ∧ |y 2| < 1 - y 0 + 2 * y 1}
    have hUo : IsOpen U :=
      (isOpen_lt hc2.abs ((continuous_const.sub hc0).sub hc1)).inter
        ((isOpen_lt hc2.abs ((continuous_const.add (continuous_const.mul hc0)).sub hc1)).inter
          (isOpen_lt hc2.abs ((continuous_const.sub hc0).add (continuous_const.mul hc1))))
    have h0U : (0 : Ambient) ∈ U := by
      change |(0 : ℝ)| < 1 - 0 - 0 ∧ |(0 : ℝ)| < 1 + 2 * 0 - 0 ∧ |(0 : ℝ)| < 1 - 0 + 2 * 0
      norm_num
    have hsubU : U ⊆ bipyramid := fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩
    exact ⟨0, interior_maximal hsubU hUo h0U⟩
  obtain ⟨e, _, he, _⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hint hbdd
  rw [hclosed.closure_eq] at he
  exact ⟨(e.image _).trans (Homeomorph.setCongr he)⟩

private lemma homeo_ball_of_common_face {A B : Set Ambient}
    (hAB₁ : IsTetrahedronFace 2 (A ∩ B) A) (hAB₂ : IsTetrahedronFace 2 (A ∩ B) B) :
    Nonempty ((A ∪ B : Set Ambient) ≃ₜ Metric.closedBall (0 : Ambient) 1) := by
  obtain ⟨σ₁, σ₂, hAeq, hBeq, hpts, hF₁, hF₂⟩ :=
    reindex_common_face (by omega : 2 < 4) hAB₁ hAB₂
  let t : Fin 4 → Ambient → ℝ := simplexCoord σ₁
  let s : Fin 4 → Ambient → ℝ := simplexCoord σ₂
  let w₀ : Ambient := mkAmb 1 0 0
  let w₁ : Ambient := mkAmb 0 1 0
  let w₂ : Ambient := mkAmb (-1) (-1) 0
  let up : Ambient := mkAmb 0 0 1
  let um : Ambient := mkAmb 0 0 (-1)
  let φ₁ : Ambient → Ambient := fun x => t 0 x • w₀ + t 1 x • w₁ + t 2 x • w₂ + t 3 x • up
  let φ₂ : Ambient → Ambient := fun x => s 0 x • w₀ + s 1 x • w₁ + s 2 x • w₂ + s 3 x • um
  have hφ₁c : Continuous φ₁ :=
    ((((simplexCoord_continuous σ₁ 0).smul continuous_const).add
      ((simplexCoord_continuous σ₁ 1).smul continuous_const)).add
      ((simplexCoord_continuous σ₁ 2).smul continuous_const)).add
      ((simplexCoord_continuous σ₁ 3).smul continuous_const)
  have hφ₂c : Continuous φ₂ :=
    ((((simplexCoord_continuous σ₂ 0).smul continuous_const).add
      ((simplexCoord_continuous σ₂ 1).smul continuous_const)).add
      ((simplexCoord_continuous σ₂ 2).smul continuous_const)).add
      ((simplexCoord_continuous σ₂ 3).smul continuous_const)
  have hφ₁_coords : ∀ x : Ambient,
      φ₁ x 0 = t 0 x - t 2 x ∧ φ₁ x 1 = t 1 x - t 2 x ∧ φ₁ x 2 = t 3 x := fun x => by
    change (t 0 x * 1 + t 1 x * 0 + t 2 x * (-1) + t 3 x * 0 = t 0 x - t 2 x) ∧
      (t 0 x * 0 + t 1 x * 1 + t 2 x * (-1) + t 3 x * 0 = t 1 x - t 2 x) ∧
      (t 0 x * 0 + t 1 x * 0 + t 2 x * 0 + t 3 x * 1 = t 3 x)
    exact ⟨by ring, by ring, by ring⟩
  have hφ₂_coords : ∀ x : Ambient,
      φ₂ x 0 = s 0 x - s 2 x ∧ φ₂ x 1 = s 1 x - s 2 x ∧ φ₂ x 2 = -s 3 x := fun x => by
    change (s 0 x * 1 + s 1 x * 0 + s 2 x * (-1) + s 3 x * 0 = s 0 x - s 2 x) ∧
      (s 0 x * 0 + s 1 x * 1 + s 2 x * (-1) + s 3 x * 0 = s 1 x - s 2 x) ∧
      (s 0 x * 0 + s 1 x * 0 + s 2 x * 0 + s 3 x * (-1) = -s 3 x)
    exact ⟨by ring, by ring, by ring⟩
  have hagree : ∀ x ∈ A ∩ B, ∀ i : Fin 4, t i x = s i x := by
    intro x hx
    have hs3 : s 3 x = 0 := ((hF₂ x).mp hx).2 3 (by decide)
    refine simplexCoord_unique σ₁ (fun j => s j x) (simplexCoord_sum σ₂ x) x ?_
    have hcomb := simplexCoord_comb σ₂ x
    rw [Fin.sum_univ_four] at hcomb ⊢
    change s 0 x • σ₂.points 0 + s 1 x • σ₂.points 1 + s 2 x • σ₂.points 2 + s 3 x • σ₂.points 3 = x at hcomb
    change s 0 x • σ₁.points 0 + s 1 x • σ₁.points 1 + s 2 x • σ₁.points 2 + s 3 x • σ₁.points 3 = x
    rw [hpts 0 (by decide), hpts 1 (by decide), hpts 2 (by decide), hs3]
    rw [hs3] at hcomb
    simpa using hcomb
  have hφ_agree : ∀ x ∈ A ∩ B, φ₁ x = φ₂ x := fun x hx => by
    have hs3 : s 3 x = 0 := ((hF₂ x).mp hx).2 3 (by decide)
    have hi := hagree x hx
    dsimp [φ₁, φ₂]; rw [hi 0, hi 1, hi 2, hi 3, hs3]; simp
  let ψ₁ : Ambient → Ambient := fun y =>
    let c2 := (1 - y 0 - y 1 - y 2) / 3
    (y 0 + c2) • σ₁.points 0 + (y 1 + c2) • σ₁.points 1 + c2 • σ₁.points 2 + y 2 • σ₁.points 3
  let ψ₂ : Ambient → Ambient := fun y =>
    let c2 := (1 - y 0 - y 1 + y 2) / 3
    (y 0 + c2) • σ₂.points 0 + (y 1 + c2) • σ₂.points 1 + c2 • σ₂.points 2 + (-y 2) • σ₂.points 3
  have hψ₁_φ₁ : ∀ x : Ambient, ψ₁ (φ₁ x) = x := fun x => by
    have ⟨e0, e1, e2⟩ := hφ₁_coords x
    have hsum := simplexCoord_sum σ₁ x
    rw [Fin.sum_univ_four] at hsum
    have hc2 : (1 - φ₁ x 0 - φ₁ x 1 - φ₁ x 2) / 3 = t 2 x := by linarith
    dsimp [ψ₁]; rw [hc2, e0, e1, e2]
    calc (t 0 x - t 2 x + t 2 x) • σ₁.points 0 + (t 1 x - t 2 x + t 2 x) • σ₁.points 1 +
          t 2 x • σ₁.points 2 + t 3 x • σ₁.points 3
        = ∑ i : Fin 4, simplexCoord σ₁ i x • σ₁.points i := by rw [Fin.sum_univ_four]; dsimp [t]; module
      _ = x := simplexCoord_comb σ₁ x
  have hψ₂_φ₂ : ∀ x : Ambient, ψ₂ (φ₂ x) = x := fun x => by
    have ⟨e0, e1, e2⟩ := hφ₂_coords x
    have hsum := simplexCoord_sum σ₂ x
    rw [Fin.sum_univ_four] at hsum
    have hc2 : (1 - φ₂ x 0 - φ₂ x 1 + φ₂ x 2) / 3 = s 2 x := by linarith
    dsimp [ψ₂]; rw [hc2, e0, e1, e2]
    calc (s 0 x - s 2 x + s 2 x) • σ₂.points 0 + (s 1 x - s 2 x + s 2 x) • σ₂.points 1 +
          s 2 x • σ₂.points 2 + (- -s 3 x) • σ₂.points 3
        = ∑ i : Fin 4, simplexCoord σ₂ i x • σ₂.points i := by rw [Fin.sum_univ_four]; dsimp [s]; module
      _ = x := simplexCoord_comb σ₂ x
  have hφ₁_ψ₁ : ∀ y : Ambient, φ₁ (ψ₁ y) = y := fun y => by
    have hc := simplexCoord_unique σ₁
      ![y 0 + (1 - y 0 - y 1 - y 2) / 3, y 1 + (1 - y 0 - y 1 - y 2) / 3,
        (1 - y 0 - y 1 - y 2) / 3, y 2]
      (by rw [Fin.sum_univ_four]; simp; ring) (ψ₁ y)
      (by rw [Fin.sum_univ_four]; dsimp [ψ₁])
    have ⟨e0, e1, e2⟩ := hφ₁_coords (ψ₁ y)
    dsimp [t] at e0 e1 e2
    exact amb_ext (by rw [e0, hc 0, hc 2]; simp) (by rw [e1, hc 1, hc 2]; simp)
      (by rw [e2, hc 3]; simp)
  have hφ₂_ψ₂ : ∀ y : Ambient, φ₂ (ψ₂ y) = y := fun y => by
    have hc := simplexCoord_unique σ₂
      ![y 0 + (1 - y 0 - y 1 + y 2) / 3, y 1 + (1 - y 0 - y 1 + y 2) / 3,
        (1 - y 0 - y 1 + y 2) / 3, -y 2]
      (by rw [Fin.sum_univ_four]; simp; ring) (ψ₂ y)
      (by rw [Fin.sum_univ_four]; dsimp [ψ₂])
    have ⟨e0, e1, e2⟩ := hφ₂_coords (ψ₂ y)
    dsimp [s] at e0 e1 e2
    exact amb_ext (by rw [e0, hc 0, hc 2]; simp) (by rw [e1, hc 1, hc 2]; simp)
      (by rw [e2, hc 3]; simp)
  have hφ₁_mem : ∀ x ∈ A, φ₁ x ∈ bipyramid ∧ 0 ≤ φ₁ x 2 := fun x hx => by
    have hnn := (mem_closedInterior_iff σ₁ x).mp (hAeq ▸ hx)
    have hsum := simplexCoord_sum σ₁ x; rw [Fin.sum_univ_four] at hsum
    have ⟨e0, e1, e2⟩ := hφ₁_coords x
    have habs : |φ₁ x 2| = t 3 x := by rw [e2, abs_of_nonneg (hnn 3)]
    exact ⟨⟨by linarith [hnn 2], by linarith [hnn 0], by linarith [hnn 1]⟩, e2 ▸ hnn 3⟩
  have hφ₂_mem : ∀ x ∈ B, φ₂ x ∈ bipyramid ∧ φ₂ x 2 ≤ 0 := fun x hx => by
    have hnn := (mem_closedInterior_iff σ₂ x).mp (hBeq ▸ hx)
    have hsum := simplexCoord_sum σ₂ x; rw [Fin.sum_univ_four] at hsum
    have ⟨e0, e1, e2⟩ := hφ₂_coords x
    have habs : |φ₂ x 2| = s 3 x := by rw [e2, abs_neg, abs_of_nonneg (hnn 3)]
    exact ⟨⟨by linarith [hnn 2], by linarith [hnn 0], by linarith [hnn 1]⟩, by linarith [hnn 3]⟩
  have hψ₁_mem : ∀ y ∈ bipyramid, 0 ≤ y 2 → ψ₁ y ∈ A := fun y hy hy2 => by
    rw [hAeq, mem_closedInterior_iff]
    have hc := simplexCoord_unique σ₁
      ![y 0 + (1 - y 0 - y 1 - y 2) / 3, y 1 + (1 - y 0 - y 1 - y 2) / 3,
        (1 - y 0 - y 1 - y 2) / 3, y 2]
      (by rw [Fin.sum_univ_four]; simp; ring) (ψ₁ y)
      (by rw [Fin.sum_univ_four]; dsimp [ψ₁])
    have habs : |y 2| = y 2 := abs_of_nonneg hy2
    intro i; fin_cases i
    · change 0 ≤ simplexCoord σ₁ 0 (ψ₁ y); rw [hc 0]; simp; linarith [hy.1, hy.2.1, hy.2.2, habs]
    · change 0 ≤ simplexCoord σ₁ 1 (ψ₁ y); rw [hc 1]; simp; linarith [hy.1, hy.2.1, hy.2.2, habs]
    · change 0 ≤ simplexCoord σ₁ 2 (ψ₁ y); rw [hc 2]; simp; linarith [hy.1, hy.2.1, hy.2.2, habs]
    · change 0 ≤ simplexCoord σ₁ 3 (ψ₁ y); rw [hc 3]; simp; linarith [hy.1, hy.2.1, hy.2.2, habs]
  have hψ₂_mem : ∀ y ∈ bipyramid, y 2 ≤ 0 → ψ₂ y ∈ B := fun y hy hy2 => by
    rw [hBeq, mem_closedInterior_iff]
    have hc := simplexCoord_unique σ₂
      ![y 0 + (1 - y 0 - y 1 + y 2) / 3, y 1 + (1 - y 0 - y 1 + y 2) / 3,
        (1 - y 0 - y 1 + y 2) / 3, -y 2]
      (by rw [Fin.sum_univ_four]; simp; ring) (ψ₂ y)
      (by rw [Fin.sum_univ_four]; dsimp [ψ₂])
    have habs : |y 2| = -y 2 := abs_of_nonpos hy2
    intro i; fin_cases i
    · change 0 ≤ simplexCoord σ₂ 0 (ψ₂ y); rw [hc 0]; simp; linarith [hy.1, hy.2.1, hy.2.2, habs]
    · change 0 ≤ simplexCoord σ₂ 1 (ψ₂ y); rw [hc 1]; simp; linarith [hy.1, hy.2.1, hy.2.2, habs]
    · change 0 ≤ simplexCoord σ₂ 2 (ψ₂ y); rw [hc 2]; simp; linarith [hy.1, hy.2.1, hy.2.2, habs]
    · change 0 ≤ simplexCoord σ₂ 3 (ψ₂ y); rw [hc 3]; simp; linarith [hy.1, hy.2.1, hy.2.2, habs]
  have hψ₁c : Continuous ψ₁ := by
    have hc0 : Continuous (fun y : Ambient => y 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
    have hc1 : Continuous (fun y : Ambient => y 1) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
    have hc2 : Continuous (fun y : Ambient => y 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
    have hcc : Continuous (fun y : Ambient => (1 - y 0 - y 1 - y 2) / 3) :=
      (((continuous_const.sub hc0).sub hc1).sub hc2).div_const 3
    dsimp [ψ₁]
    exact ((((hc0.add hcc).smul continuous_const).add ((hc1.add hcc).smul continuous_const)).add
      (hcc.smul continuous_const)).add (hc2.smul continuous_const)
  have hψ₂c : Continuous ψ₂ := by
    have hc0 : Continuous (fun y : Ambient => y 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
    have hc1 : Continuous (fun y : Ambient => y 1) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
    have hc2 : Continuous (fun y : Ambient => y 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
    have hcc : Continuous (fun y : Ambient => (1 - y 0 - y 1 + y 2) / 3) :=
      (((continuous_const.sub hc0).sub hc1).add hc2).div_const 3
    dsimp [ψ₂]
    exact ((((hc0.add hcc).smul continuous_const).add ((hc1.add hcc).smul continuous_const)).add
      (hcc.smul continuous_const)).add (hc2.neg.smul continuous_const)
  have hψ_agree : ∀ y ∈ bipyramid, y 2 = 0 → ψ₁ y = ψ₂ y := fun y _ hy2 => by
    dsimp [ψ₁, ψ₂]; rw [hy2]
    rw [hpts 0 (by decide), hpts 1 (by decide), hpts 2 (by decide)]; simp
  have hAc : IsClosed A := hAeq ▸ σ₁.isCompact_closedInterior.isClosed
  have hBc : IsClosed B := hBeq ▸ σ₂.isCompact_closedInterior.isClosed
  let : DecidablePred (· ∈ A) := Classical.decPred _
  let φ : Ambient → Ambient := fun x => if x ∈ A then φ₁ x else φ₂ x
  let ψ : Ambient → Ambient := fun y => if 0 ≤ y 2 then ψ₁ y else ψ₂ y
  have hφ_cont : ContinuousOn φ (A ∪ B) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hAc hBc
    · exact hφ₁c.continuousOn.congr (fun x hx => by dsimp [φ]; exact if_pos hx)
    · exact hφ₂c.continuousOn.congr (fun x hx => by
        dsimp [φ]; split_ifs with hA'
        · exact hφ_agree x ⟨hA', hx⟩
        · rfl)
  have hψ_cont : ContinuousOn ψ bipyramid := by
    have hc2 : Continuous (fun y : Ambient => y 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
    have hcov : bipyramid = (bipyramid ∩ {y | 0 ≤ y 2}) ∪ (bipyramid ∩ {y | y 2 ≤ 0}) := by
      ext y; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun hy => (le_total 0 (y 2)).imp (fun h => ⟨hy, h⟩) (fun h => ⟨hy, h⟩),
        fun h => h.elim And.left And.left⟩
    have hKb : IsClosed bipyramid :=
      (isClosed_le hc2.abs ((continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).sub
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1))).inter
      ((isClosed_le hc2.abs ((continuous_const.add (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))).sub
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1))).inter
      (isClosed_le hc2.abs ((continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).add
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)))))
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hKb.inter (isClosed_Ici.preimage hc2)) (hKb.inter (isClosed_Iic.preimage hc2))
    · exact hψ₁c.continuousOn.congr (fun y hy => by dsimp [ψ]; exact if_pos hy.2)
    · exact hψ₂c.continuousOn.congr (fun y hy => by
        dsimp [ψ]; split_ifs with h0
        · exact hψ_agree y hy.1 (le_antisymm hy.2 h0)
        · rfl)
  let Φ : ↑(A ∪ B) → ↑bipyramid := fun x =>
    ⟨φ x.val, by
      dsimp [φ]; split_ifs with hxA
      · exact (hφ₁_mem x.val hxA).1
      · exact (hφ₂_mem x.val (x.property.resolve_left hxA)).1⟩
  let Ψ : ↑bipyramid → ↑(A ∪ B) := fun y =>
    ⟨ψ y.val, by
      dsimp [ψ]; split_ifs with h0
      · exact Or.inl (hψ₁_mem y.val y.property h0)
      · exact Or.inr (hψ₂_mem y.val y.property (le_of_not_ge h0))⟩
  have hΦΨ : Φ ∘ Ψ = id := by
    funext ⟨y, hy⟩; apply Subtype.ext; change φ (ψ y) = y
    dsimp [ψ, φ]
    split_ifs with h0 hA1 hA2
    · exact hφ₁_ψ₁ y
    · exact (hA1 (hψ₁_mem y hy h0)).elim
    · have hB2 : ψ₂ y ∈ B := hψ₂_mem y hy (le_of_not_ge h0)
      rw [hφ_agree (ψ₂ y) ⟨hA2, hB2⟩]
      exact hφ₂_ψ₂ y
    · exact hφ₂_ψ₂ y
  have hΨΦ : Ψ ∘ Φ = id := by
    funext ⟨x, hx⟩; apply Subtype.ext; change ψ (φ x) = x
    dsimp [φ, ψ]
    split_ifs with hAx h01 h02
    · exact hψ₁_φ₁ x
    · exact (h01 (hφ₁_mem x hAx).2).elim
    · have hBx : x ∈ B := hx.resolve_left hAx
      have h2le : φ₂ x 2 ≤ 0 := (hφ₂_mem x hBx).2
      rw [hψ_agree (φ₂ x) (hφ₂_mem x hBx).1 (le_antisymm h2le h02)]
      exact hψ₂_φ₂ x
    · exact hψ₂_φ₂ x
  let eAB : ↑(A ∪ B) ≃ₜ ↑bipyramid :=
    { toFun := Φ
      invFun := Ψ
      left_inv := fun x => congrFun hΨΦ x
      right_inv := fun y => congrFun hΦΨ y
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp hφ_cont).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp hψ_cont).subtype_mk _ }
  obtain ⟨eB⟩ := bipyramid_homeo_ball
  exact ⟨eAB.trans eB⟩

private lemma h1_proof : OMA.R_mo_95287_R1_H2_R1.H1 := by
  intro S hfin htet hfaces _ T hsub hcard hsphere hnc
  have hTfin : T.Finite := hfin.subset hsub
  have hcases : T.ncard = 0 ∨ T.ncard = 1 ∨ T.ncard = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hTe : T = ∅ := (Set.ncard_eq_zero hTfin).mp h0
    rw [hTe, Set.sUnion_empty] at hnc
    exact (hnc convex_empty).elim
  · obtain ⟨A, rfl⟩ := Set.ncard_eq_one.mp h1
    rw [Set.sUnion_singleton] at hnc
    rcases htet A (hsub (Set.mem_singleton A)) with ⟨σ, hA⟩
    rw [hA, ← σ.convexHull_eq_closedInterior] at hnc
    exact (hnc (convex_convexHull ℝ _)).elim
  · obtain ⟨A, B, hne, rfl⟩ := Set.ncard_eq_two.mp h2
    have hAS : A ∈ S := hsub (by simp)
    have hBS : B ∈ S := hsub (by simp)
    have hA : IsTetrahedron A := htet A hAS
    have hB : IsTetrahedron B := htet B hBS
    by_cases hne_cap : (A ∩ B).Nonempty
    · obtain ⟨n, hnA, hnB⟩ := hfaces hAS hBS hne hne_cap
      have hn_le : n ≤ 3 := by
        rcases hnA with ⟨σ, I, hI, _, _⟩
        have : I.card ≤ 4 := by
          calc I.card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card (Finset.subset_univ I)
            _ = 4 := by decide
        omega
      interval_cases n
      · exact (not_homeo_sphere_of_vertex hA hB hnA hsphere).elim
      · exact (not_homeo_sphere_of_edge hA hB hnA hnB hsphere).elim
      · rw [Set.sUnion_pair]
        exact homeo_ball_of_common_face hnA hnB
      · exfalso
        apply hne
        have hfull : ∀ {D F : Set Ambient}, IsTetrahedronFace 3 F D → F = D := by
          intro D F ⟨σ, I, hI, hD, hF⟩
          have hIeq : I = Finset.univ := Finset.eq_univ_of_card I (by rw [hI]; decide)
          rw [hD, hF]
          ext x
          rw [mem_face_iff σ hI x, mem_closedInterior_iff σ x, hIeq]
          simp
        rw [← hfull hnA, hfull hnB]
    · rw [Set.not_nonempty_iff_eq_empty] at hne_cap
      exact (not_homeo_sphere_of_disjoint hA hB hne_cap hsphere).elim

end OMA.R_mo_95287_R1_H2_R1.H1Proof

theorem OMA.solution : OMA.R_mo_95287_R1_H2_R1.H1 :=
  OMA.R_mo_95287_R1_H2_R1.H1Proof.h1_proof

