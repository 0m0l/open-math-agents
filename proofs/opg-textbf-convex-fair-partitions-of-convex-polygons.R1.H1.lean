-- Credit: @dynamicwebpaige
import OMAReductions.R_opg_textbf_convex_fair_partitions_of_convex_polygons_R1

namespace OMAProof.FairPartitions

open MeasureTheory Filter Topology Set
open OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons

/-! ### Section 1: Basic `Plane` utilities, rotations, reflections, and isometry invariance -/

private lemma ext_plane {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma inner_plane (x y : Plane) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_plane (x : Plane) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane]
  ring

private lemma finrank_plane : Module.finrank ℝ Plane = 2 := by
  have e : Plane ≃ₗ[ℝ] (Fin 2 → ℝ) := (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv
  rw [e.finrank_eq, Module.finrank_fin_fun]

private noncomputable def unitVec (θ : ℝ) : Plane :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private lemma unitVec_zero_coord (θ : ℝ) : unitVec θ 0 = Real.cos θ := rfl
private lemma unitVec_one_coord (θ : ℝ) : unitVec θ 1 = Real.sin θ := rfl

private lemma unitVec_norm (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  have hsq : ‖unitVec θ‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_plane, unitVec_zero_coord, unitVec_one_coord]
    simp [Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitVec θ)]

private lemma unitVec_ne_zero (θ : ℝ) : unitVec θ ≠ 0 := by
  intro h
  have := unitVec_norm θ
  rw [h, norm_zero] at this
  norm_num at this

private lemma unitVec_add_pi (θ : ℝ) : unitVec (θ + Real.pi) = -unitVec θ := by
  apply ext_plane
  · simp [unitVec, Real.cos_add_pi]
  · simp [unitVec, Real.sin_add_pi]

private lemma unitVec_pi : unitVec Real.pi = -unitVec 0 := by
  simpa using unitVec_add_pi 0

private lemma continuous_unitVec : Continuous unitVec := by
  have h1 : Continuous (fun θ : ℝ => ![Real.cos θ, Real.sin θ]) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp h1

private noncomputable def rotFun (θ : ℝ) (v : Plane) : Plane :=
  WithLp.toLp 2 ![Real.cos θ * v 0 - Real.sin θ * v 1,
    Real.sin θ * v 0 + Real.cos θ * v 1]

private lemma rotFun_zero_coord (θ : ℝ) (v : Plane) :
    rotFun θ v 0 = Real.cos θ * v 0 - Real.sin θ * v 1 := rfl

private lemma rotFun_one_coord (θ : ℝ) (v : Plane) :
    rotFun θ v 1 = Real.sin θ * v 0 + Real.cos θ * v 1 := rfl

private lemma rotFun_add_angle (θ₁ θ₂ : ℝ) (v : Plane) :
    rotFun θ₁ (rotFun θ₂ v) = rotFun (θ₁ + θ₂) v := by
  apply ext_plane
  · simp only [rotFun_zero_coord, rotFun_one_coord, Real.cos_add, Real.sin_add]
    ring
  · simp only [rotFun_zero_coord, rotFun_one_coord, Real.cos_add, Real.sin_add]
    ring

private lemma rotFun_zero_angle (v : Plane) : rotFun 0 v = v := by
  apply ext_plane
  · simp [rotFun_zero_coord]
  · simp [rotFun_one_coord]

private lemma rotFun_two_pi (v : Plane) : rotFun (2 * Real.pi) v = v := by
  apply ext_plane
  · simp [rotFun_zero_coord, Real.cos_two_pi, Real.sin_two_pi]
  · simp [rotFun_one_coord, Real.cos_two_pi, Real.sin_two_pi]

private noncomputable def rotLin (θ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  { toFun := rotFun θ
    map_add' := fun x y => by
      apply ext_plane
      · simp only [rotFun_zero_coord, PiLp.add_apply]; ring
      · simp only [rotFun_one_coord, PiLp.add_apply]; ring
    map_smul' := fun r x => by
      apply ext_plane
      · simp only [rotFun_zero_coord, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      · simp only [rotFun_one_coord, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    invFun := rotFun (-θ)
    left_inv := fun x => by
      rw [rotFun_add_angle, neg_add_cancel, rotFun_zero_angle]
    right_inv := fun x => by
      rw [rotFun_add_angle, add_neg_cancel, rotFun_zero_angle]
    norm_map' := fun x => by
      change ‖rotFun θ x‖ = ‖x‖
      have hsq : ‖rotFun θ x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_plane, norm_sq_plane, rotFun_zero_coord, rotFun_one_coord]
        have hcs := Real.cos_sq_add_sin_sq θ
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      nlinarith [norm_nonneg (rotFun θ x), norm_nonneg x] }

private noncomputable def rotAff (c : Plane) (θ : ℝ) : Plane ≃ᵢ Plane :=
  ((IsometryEquiv.vaddConst (-c)).trans (rotLin θ).toIsometryEquiv).trans
    (IsometryEquiv.vaddConst c)

private lemma rotAff_apply (c : Plane) (θ : ℝ) (x : Plane) :
    rotAff c θ x = c + rotFun θ (x - c) := by
  simp only [rotAff, IsometryEquiv.trans_apply, IsometryEquiv.vaddConst_apply,
    LinearIsometryEquiv.coe_toIsometryEquiv, vadd_eq_add, sub_eq_add_neg]
  change rotFun θ (x + -c) + c = c + rotFun θ (x + -c)
  exact add_comm _ _

private lemma rotAff_add_angle (c : Plane) (θ₁ θ₂ : ℝ) (x : Plane) :
    rotAff c θ₁ (rotAff c θ₂ x) = rotAff c (θ₁ + θ₂) x := by
  simp only [rotAff_apply, add_sub_cancel_left, rotFun_add_angle]

private lemma rotAff_zero_angle (c : Plane) (x : Plane) :
    rotAff c 0 x = x := by
  simp [rotAff_apply, rotFun_zero_angle]

private lemma rotAff_iterate (c : Plane) (θ : ℝ) (k : ℕ) (x : Plane) :
    (rotAff c θ)^[k] x = rotAff c ((k : ℝ) * θ) x := by
  induction k with
  | zero => simp [rotAff_zero_angle]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, rotAff_add_angle]
    push_cast
    ring_nf

private noncomputable def refLin (u : Plane) (hu : ‖u‖ = 1) : Plane ≃ₗᵢ[ℝ] Plane :=
  { toFun := fun v => v - (2 * inner ℝ v u) • u
    map_add' := fun x y => by
      rw [inner_add_left]
      module
    map_smul' := fun r x => by
      rw [inner_smul_left]
      simp only [conj_trivial, RingHom.id_apply]
      module
    invFun := fun v => v - (2 * inner ℝ v u) • u
    left_inv := fun v => by
      dsimp only
      have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
      rw [inner_sub_left, inner_smul_left]
      simp only [conj_trivial, huu, mul_one]
      module
    right_inv := fun v => by
      dsimp only
      have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
      rw [inner_sub_left, inner_smul_left]
      simp only [conj_trivial, huu, mul_one]
      module
    norm_map' := fun v => by
      change ‖v - (2 * inner ℝ v u) • u‖ = ‖v‖
      have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
      have hsq : ‖v - (2 * inner ℝ v u) • u‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
        simp only [conj_trivial, huu, real_inner_comm u v]
        ring
      nlinarith [norm_nonneg (v - (2 * inner ℝ v u) • u), norm_nonneg v] }

private noncomputable def refAff (c u : Plane) (hu : ‖u‖ = 1) : Plane ≃ᵢ Plane :=
  ((IsometryEquiv.vaddConst (-c)).trans (refLin u hu).toIsometryEquiv).trans
    (IsometryEquiv.vaddConst c)

private lemma refAff_apply (c u : Plane) (hu : ‖u‖ = 1) (x : Plane) :
    refAff c u hu x = x - (2 * inner ℝ (x - c) u) • u := by
  simp only [refAff, IsometryEquiv.trans_apply, IsometryEquiv.vaddConst_apply,
    LinearIsometryEquiv.coe_toIsometryEquiv, vadd_eq_add]
  change (x + -c - (2 * inner ℝ (x + -c) u) • u) + c = x - (2 * inner ℝ (x - c) u) • u
  rw [← sub_eq_add_neg]
  abel

private lemma perimeter_image_isometryEquiv (e : Plane ≃ᵢ Plane) (A : Set Plane) :
    perimeter (e '' A) = perimeter A := by
  have hfr : (e : Plane → Plane) '' frontier A = frontier ((e : Plane → Plane) '' A) :=
    e.toHomeomorph.image_frontier A
  rw [perimeter, perimeter, ← hfr, e.hausdorffMeasure_image]

private lemma volume_image_add_right (a : Plane) (A : Set Plane) :
    volume ((fun x => x + a) '' A) = volume A := by
  have hEq : (fun x : Plane => x + a) '' A = (fun x : Plane => x + (-a)) ⁻¹' A := by
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨x + -a, hx, by abel⟩
  rw [hEq]
  exact measure_preimage_add_right volume (-a) A

private lemma volume_image_vaddConst (a : Plane) (A : Set Plane) :
    volume (IsometryEquiv.vaddConst a '' A) = volume A := by
  have hEq : (IsometryEquiv.vaddConst a : Plane → Plane) '' A = (fun x => x + a) '' A := rfl
  rw [hEq]
  exact volume_image_add_right a A

private lemma volume_image_linearIsometryEquiv (L : Plane ≃ₗᵢ[ℝ] Plane) (A : Set Plane) :
    volume (L '' A) = volume A := by
  have hEq : (L : Plane → Plane) '' A = (L.symm : Plane → Plane) ⁻¹' A := by
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨L.symm x, hx, L.apply_symm_apply x⟩
  rw [hEq]
  exact L.symm.measurePreserving.measure_preimage_emb
    L.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding A

private lemma volume_image_rotAff (c : Plane) (θ : ℝ) (A : Set Plane) :
    volume (rotAff c θ '' A) = volume A := by
  have hcomp : (rotAff c θ : Plane → Plane) =
      (IsometryEquiv.vaddConst c : Plane → Plane) ∘ (rotLin θ : Plane → Plane) ∘
        (IsometryEquiv.vaddConst (-c) : Plane → Plane) := rfl
  rw [hcomp, image_comp, image_comp, volume_image_vaddConst,
    volume_image_linearIsometryEquiv, volume_image_vaddConst]

private lemma volume_image_refAff (c u : Plane) (hu : ‖u‖ = 1) (A : Set Plane) :
    volume (refAff c u hu '' A) = volume A := by
  have hcomp : (refAff c u hu : Plane → Plane) =
      (IsometryEquiv.vaddConst c : Plane → Plane) ∘ (refLin u hu : Plane → Plane) ∘
        (IsometryEquiv.vaddConst (-c) : Plane → Plane) := rfl
  rw [hcomp, image_comp, image_comp, volume_image_vaddConst,
    volume_image_linearIsometryEquiv, volume_image_vaddConst]

private lemma convex_image_vaddConst (a : Plane) {A : Set Plane} (hA : Convex ℝ A) :
    Convex ℝ (IsometryEquiv.vaddConst a '' A) := by
  have hEq : (IsometryEquiv.vaddConst a : Plane → Plane) '' A = (fun x => a + x) '' A := by
    ext x
    simp [IsometryEquiv.vaddConst_apply, vadd_eq_add, add_comm]
  rw [hEq]
  exact hA.translate a

private lemma convex_image_rotAff (c : Plane) (θ : ℝ) {A : Set Plane} (hA : Convex ℝ A) :
    Convex ℝ (rotAff c θ '' A) := by
  have hcomp : (rotAff c θ : Plane → Plane) =
      (IsometryEquiv.vaddConst c : Plane → Plane) ∘ (rotLin θ : Plane → Plane) ∘
        (IsometryEquiv.vaddConst (-c) : Plane → Plane) := rfl
  rw [hcomp, image_comp, image_comp]
  apply convex_image_vaddConst
  exact (convex_image_vaddConst (-c) hA).linear_image (rotLin θ).toLinearMap

private lemma convex_image_refAff (c u : Plane) (hu : ‖u‖ = 1) {A : Set Plane} (hA : Convex ℝ A) :
    Convex ℝ (refAff c u hu '' A) := by
  have hcomp : (refAff c u hu : Plane → Plane) =
      (IsometryEquiv.vaddConst c : Plane → Plane) ∘ (refLin u hu : Plane → Plane) ∘
        (IsometryEquiv.vaddConst (-c) : Plane → Plane) := rfl
  rw [hcomp, image_comp, image_comp]
  apply convex_image_vaddConst
  exact (convex_image_vaddConst (-c) hA).linear_image (refLin u hu).toLinearMap

/-! ### Section 2: `IsFairPartition` and Engine 2 (isometry-tiling lifting) -/

private def IsFairPartition (P : Set Plane) (n : ℕ) (Q : Fin n → Set Plane) : Prop :=
  (∀ i, IsCompact (Q i) ∧ Convex ℝ (Q i)) ∧
  (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
  (⋃ i, Q i) = P ∧
  (∀ i j, volume (Q i) = volume (Q j)) ∧
  (∀ i j, perimeter (Q i) = perimeter (Q j))

private lemma fairPartition_one {P : Set Plane} (hPc : IsCompact P) (hPconv : Convex ℝ P) :
    IsFairPartition P 1 (fun _ => P) := by
  refine ⟨fun _ => ⟨hPc, hPconv⟩, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · exact iUnion_const P

private lemma fairPartition_image {P : Set Plane} {n : ℕ} {Q : Fin n → Set Plane}
    (e : Plane ≃ᵢ Plane) (hvol : ∀ A, volume (e '' A) = volume A)
    (hconv : ∀ A, Convex ℝ A → Convex ℝ (e '' A))
    (hQ : IsFairPartition P n Q) :
    IsFairPartition (e '' P) n (fun i => e '' Q i) := by
  rcases hQ with ⟨hcomp, hdisj, hunion, hvolQ, hperQ⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hcomp i).1.image e.continuous, hconv _ (hcomp i).2⟩
  · intro i j hij
    have hi : (e : Plane → Plane) '' interior (Q i) = interior ((e : Plane → Plane) '' Q i) :=
      e.toHomeomorph.image_interior (Q i)
    have hj : (e : Plane → Plane) '' interior (Q j) = interior ((e : Plane → Plane) '' Q j) :=
      e.toHomeomorph.image_interior (Q j)
    dsimp only
    rw [← hi, ← hj]
    exact (hdisj i j hij).image e.injective.injOn (subset_univ _) (subset_univ _)
  · rw [← image_iUnion, hunion]
  · intro i j
    rw [hvol, hvol, hvolQ i j]
  · intro i j
    rw [perimeter_image_isometryEquiv, perimeter_image_isometryEquiv, hperQ i j]

private lemma fairPartition_of_isometry_tiling {P K : Set Plane} {k r : ℕ}
    (g : Fin k → (Plane ≃ᵢ Plane))
    (hvol : ∀ i A, volume (g i '' A) = volume A)
    (hconv : ∀ i A, Convex ℝ A → Convex ℝ (g i '' A))
    (hunion : (⋃ i, g i '' K) = P)
    (hdisj : ∀ i j, i ≠ j → Disjoint (interior (g i '' K)) (interior (g j '' K)))
    {R : Fin r → Set Plane} (hR : IsFairPartition K r R) :
    ∃ Q : Fin (k * r) → Set Plane, IsFairPartition P (k * r) Q := by
  rcases hR with ⟨hRc, hRdisj, hRunion, hRvol, hRper⟩
  let Q : Fin (k * r) → Set Plane := fun idx =>
    g (finProdFinEquiv.symm idx).1 '' R (finProdFinEquiv.symm idx).2
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx
    exact ⟨(hRc _).1.image (g _).continuous, hconv _ _ (hRc _).2⟩
  · intro idx₁ idx₂ hne
    have hpair : finProdFinEquiv.symm idx₁ ≠ finProdFinEquiv.symm idx₂ :=
      fun h => hne (finProdFinEquiv.symm.injective h)
    set p₁ := finProdFinEquiv.symm idx₁
    set p₂ := finProdFinEquiv.symm idx₂
    by_cases h1 : p₁.1 = p₂.1
    · have h2 : p₁.2 ≠ p₂.2 := fun h => hpair (Prod.ext h1 h)
      show Disjoint (interior (g p₁.1 '' R p₁.2)) (interior (g p₂.1 '' R p₂.2))
      rw [← h1]
      have hi1 : (g p₁.1 : Plane → Plane) '' interior (R p₁.2) =
          interior ((g p₁.1 : Plane → Plane) '' R p₁.2) :=
        (g p₁.1).toHomeomorph.image_interior (R p₁.2)
      have hi2 : (g p₁.1 : Plane → Plane) '' interior (R p₂.2) =
          interior ((g p₁.1 : Plane → Plane) '' R p₂.2) :=
        (g p₁.1).toHomeomorph.image_interior (R p₂.2)
      rw [← hi1, ← hi2]
      exact (hRdisj p₁.2 p₂.2 h2).image (g p₁.1).injective.injOn (subset_univ _) (subset_univ _)
    · have hsub₁ : R p₁.2 ⊆ K := by rw [← hRunion]; exact subset_iUnion R p₁.2
      have hsub₂ : R p₂.2 ⊆ K := by rw [← hRunion]; exact subset_iUnion R p₂.2
      exact (hdisj p₁.1 p₂.1 h1).mono
        (interior_mono (image_mono hsub₁)) (interior_mono (image_mono hsub₂))
  · ext x
    simp only [mem_iUnion, Q]
    constructor
    · rintro ⟨idx, hx⟩
      rw [← hunion, mem_iUnion]
      refine ⟨(finProdFinEquiv.symm idx).1, ?_⟩
      exact image_mono (by rw [← hRunion]; exact subset_iUnion R _) hx
    · intro hx
      rw [← hunion, mem_iUnion] at hx
      rcases hx with ⟨i, y, hyK, rfl⟩
      rw [← hRunion, mem_iUnion] at hyK
      rcases hyK with ⟨j, hyj⟩
      refine ⟨finProdFinEquiv (i, j), ?_⟩
      simpa using mem_image_of_mem (g i) hyj
  · intro idx₁ idx₂
    simp only [Q, hvol]
    exact hRvol _ _
  · intro idx₁ idx₂
    simp only [Q, perimeter_image_isometryEquiv]
    exact hRper _ _

/-! ### Section 3: Boundary `μH[1]` finiteness for convex polygons and half-plane cuts -/

private lemma convex_triple_mem_convexHull {S : Set Plane} {a b c : Plane}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    {w₀ w₁ w₂ : ℝ} (h0 : 0 ≤ w₀) (h1 : 0 ≤ w₁) (h2 : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) :
    w₀ • a + w₁ • b + w₂ • c ∈ convexHull ℝ S := by
  have ha' : a ∈ convexHull ℝ S := subset_convexHull ℝ S ha
  have hb' : b ∈ convexHull ℝ S := subset_convexHull ℝ S hb
  have hc' : c ∈ convexHull ℝ S := subset_convexHull ℝ S hc
  by_cases h01 : w₀ + w₁ = 0
  · have hw0 : w₀ = 0 := by linarith
    have hw1 : w₁ = 0 := by linarith
    have hw2 : w₂ = 1 := by linarith
    simpa [hw0, hw1, hw2] using hc'
  · have hpos : 0 < w₀ + w₁ := lt_of_le_of_ne (add_nonneg h0 h1) (Ne.symm h01)
    have hab : (w₀ / (w₀ + w₁)) • a + (w₁ / (w₀ + w₁)) • b ∈ convexHull ℝ S :=
      (convex_convexHull ℝ S) ha' hb' (div_nonneg h0 hpos.le) (div_nonneg h1 hpos.le)
        (by field_simp [hpos.ne'])
    have hcomb := (convex_convexHull ℝ S) hab hc' hpos.le h2 hsum
    have hEq : (w₀ + w₁) • ((w₀ / (w₀ + w₁)) • a + (w₁ / (w₀ + w₁)) • b) + w₂ • c =
        w₀ • a + w₁ • b + w₂ • c := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']
    rwa [hEq] at hcomb

private lemma frontier_convexHull_subset_biUnion_segment (S : Finset Plane) :
    frontier (convexHull ℝ (S : Set Plane)) ⊆
      ⋃ a ∈ (S : Set Plane), ⋃ b ∈ (S : Set Plane), segment ℝ a b := by
  intro x hx
  have hPcl : IsClosed (convexHull ℝ (S : Set Plane)) :=
    (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  rw [hPcl.frontier_eq] at hx
  rcases hx with ⟨hxP, hxni⟩
  rw [convexHull_eq_union (𝕜 := ℝ)] at hxP
  simp only [mem_iUnion] at hxP
  rcases hxP with ⟨t, htS, htAff, hxt⟩
  have hcard_le : t.card ≤ 3 := by
    have h1 := htAff.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (range (Subtype.val : t → Plane))) ≤
        Module.finrank ℝ Plane := Submodule.finrank_le _
    rw [Fintype.card_coe] at h1
    rw [finrank_plane] at h2
    omega
  have hcard_pos : 0 < t.card := by
    by_contra h0
    have ht0 : t = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [ht0, Finset.coe_empty, convexHull_empty] at hxt
    exact hxt
  interval_cases hcard : t.card
  · rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
    rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hxt
    have haS : a ∈ (S : Set Plane) := htS (by simp)
    simp only [mem_iUnion]
    exact ⟨a, haS, a, haS, by rw [hxt]; exact left_mem_segment ℝ a a⟩
  · rcases Finset.card_eq_two.mp hcard with ⟨a, b, _, rfl⟩
    rw [Finset.coe_pair, convexHull_pair] at hxt
    have haS : a ∈ (S : Set Plane) := htS (by simp)
    have hbS : b ∈ (S : Set Plane) := htS (by simp)
    simp only [mem_iUnion]
    exact ⟨a, haS, b, hbS, hxt⟩
  · rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have haS : a ∈ (S : Set Plane) := htS (by simp)
    have hbS : b ∈ (S : Set Plane) := htS (by simp)
    have hcS : c ∈ (S : Set Plane) := htS (by simp)
    rw [Finset.convexHull_eq] at hxt
    rcases hxt with ⟨w, hw0, hw1, hwx⟩
    have ha_mem : a ∈ ({a, b, c} : Finset Plane) := by simp
    have hb_mem : b ∈ ({a, b, c} : Finset Plane) := by simp
    have hc_mem : c ∈ ({a, b, c} : Finset Plane) := by simp
    have hw_sum : w a + w b + w c = 1 := by
      have := hw1
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton] at this
      linarith
    have hwx_eq : w a • a + w b • b + w c • c = x := by
      have := hwx
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, Finset.sum_insert (by simp [hab, hac]),
        Finset.sum_insert (by simp [hbc]), Finset.sum_singleton] at this
      simpa [add_assoc] using this
    have hwa : 0 ≤ w a := hw0 a ha_mem
    have hwb : 0 ≤ w b := hw0 b hb_mem
    have hwc : 0 ≤ w c := hw0 c hc_mem
    by_cases hwa0 : w a = 0
    · simp only [mem_iUnion]
      refine ⟨b, hbS, c, hcS, w b, w c, hwb, hwc, by linarith, ?_⟩
      simpa [hwa0] using hwx_eq
    · by_cases hwb0 : w b = 0
      · simp only [mem_iUnion]
        refine ⟨a, haS, c, hcS, w a, w c, hwa, hwc, by linarith, ?_⟩
        simpa [hwb0] using hwx_eq
      · by_cases hwc0 : w c = 0
        · simp only [mem_iUnion]
          refine ⟨a, haS, b, hbS, w a, w b, hwa, hwb, by linarith, ?_⟩
          simpa [hwc0] using hwx_eq
        · exfalso
          apply hxni
          have hwa_pos : 0 < w a := lt_of_le_of_ne hwa (Ne.symm hwa0)
          have hwb_pos : 0 < w b := lt_of_le_of_ne hwb (Ne.symm hwb0)
          have hwc_pos : 0 < w c := lt_of_le_of_ne hwc (Ne.symm hwc0)
          have hli : LinearIndependent ℝ ![b - a, c - a] := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            rw [Fin.sum_univ_two] at hg
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
            let f : ({a, b, c} : Finset Plane) → ℝ := fun y =>
              if y.1 = a then -(g 0 + g 1) else if y.1 = b then g 0 else g 1
            have hA : ({a, b, c} : Finset Plane).attach =
                {⟨a, ha_mem⟩, ⟨b, hb_mem⟩, ⟨c, hc_mem⟩} := by
              ext ⟨y, hy⟩
              simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton,
                Subtype.mk.injEq, true_iff]
              simpa using hy
            have hsum_f : ∑ y : ({a, b, c} : Finset Plane), f y = 0 := by
              rw [Finset.univ_eq_attach, hA, Finset.sum_insert, Finset.sum_insert,
                Finset.sum_singleton]
              · simp only [f, ↓reduceIte, hab.symm, hac.symm, hbc.symm]
                ring
              · simp [hbc]
              · simp [hab, hac]
            have hcomb_f :
                ∑ y : ({a, b, c} : Finset Plane), f y • (y : Plane) = 0 := by
              rw [Finset.univ_eq_attach, hA, Finset.sum_insert, Finset.sum_insert,
                Finset.sum_singleton]
              · simp only [f, ↓reduceIte, hab.symm, hac.symm, hbc.symm]
                have : -(g 0 + g 1) • a + (g 0 • b + g 1 • c) =
                    g 0 • (b - a) + g 1 • (c - a) := by module
                rw [this, hg]
              · simp [hbc]
              · simp [hab, hac]
            have hzero := affineIndependent_iff.mp htAff Finset.univ f hsum_f hcomb_f
            intro i
            fin_cases i
            · have := hzero ⟨b, hb_mem⟩ (Finset.mem_univ _)
              simpa [f, hab.symm] using this
            · have := hzero ⟨c, hc_mem⟩ (Finset.mem_univ _)
              simpa [f, hac.symm, hbc.symm] using this
          let B : Module.Basis (Fin 2) ℝ Plane :=
            basisOfLinearIndependentOfCardEqFinrank hli (by simp)
          let e : Plane ≃L[ℝ] (Fin 2 → ℝ) := B.equivFun.toContinuousLinearEquiv
          let U : Set Plane :=
            {p : Plane | 0 < e (p - a) 0 ∧ 0 < e (p - a) 1 ∧ e (p - a) 0 + e (p - a) 1 < 1}
          have hcont : Continuous (fun p : Plane => e (p - a)) :=
            e.continuous.comp (continuous_id.sub continuous_const)
          have hU_open : IsOpen U := by
            have h0 : IsOpen {p : Plane | 0 < e (p - a) 0} :=
              isOpen_lt continuous_const ((continuous_apply 0).comp hcont)
            have h1 : IsOpen {p : Plane | 0 < e (p - a) 1} :=
              isOpen_lt continuous_const ((continuous_apply 1).comp hcont)
            have h2 : IsOpen {p : Plane | e (p - a) 0 + e (p - a) 1 < 1} :=
              isOpen_lt (((continuous_apply 0).comp hcont).add ((continuous_apply 1).comp hcont))
                continuous_const
            exact h0.inter (h1.inter h2)
          have hxU : x ∈ U := by
            have hxa : x - a = w b • B 0 + w c • B 1 := by
              have hB0 : B 0 = b - a := by simp [B]
              have hB1 : B 1 = c - a := by simp [B]
              rw [hB0, hB1, ← hwx_eq]
              have : w a = 1 - w b - w c := by linarith
              rw [this]
              module
            have he0 : e (x - a) 0 = w b := by
              change B.equivFun (x - a) 0 = w b
              rw [hxa, map_add, map_smul, map_smul]
              simp
            have he1 : e (x - a) 1 = w c := by
              change B.equivFun (x - a) 1 = w c
              rw [hxa, map_add, map_smul, map_smul]
              simp
            exact ⟨by rw [he0]; exact hwb_pos, by rw [he1]; exact hwc_pos,
              by rw [he0, he1]; linarith⟩
          have hU_sub : U ⊆ convexHull ℝ (S : Set Plane) := by
            intro p hp
            rcases hp with ⟨hp0, hp1, hp2⟩
            set s₀ := e (p - a) 0
            set s₁ := e (p - a) 1
            have hpa : p - a = s₀ • (b - a) + s₁ • (c - a) := by
              have hsum := B.sum_repr (p - a)
              rw [Fin.sum_univ_two] at hsum
              have hB0 : B 0 = b - a := by simp [B]
              have hB1 : B 1 = c - a := by simp [B]
              rw [hB0, hB1] at hsum
              exact hsum.symm
            have hp_eq : p = (1 - s₀ - s₁) • a + s₀ • b + s₁ • c := by
              calc p = a + (p - a) := by abel
                _ = a + (s₀ • (b - a) + s₁ • (c - a)) := by rw [hpa]
                _ = (1 - s₀ - s₁) • a + s₀ • b + s₁ • c := by module
            rw [hp_eq]
            exact convex_triple_mem_convexHull haS hbS hcS (by linarith) hp0.le hp1.le (by ring)
          exact mem_interior.mpr ⟨U, hU_sub, hU_open, hxU⟩

private lemma hausdorffMeasure_frontier_convexHull_lt_top (S : Finset Plane) :
    Measure.hausdorffMeasure 1 (frontier (convexHull ℝ (S : Set Plane))) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (frontier_convexHull_subset_biUnion_segment S)) ?_
  refine lt_of_le_of_lt (measure_biUnion_finset_le S _) ?_
  refine ENNReal.sum_lt_top.mpr fun a _ => ?_
  refine lt_of_le_of_lt (measure_biUnion_finset_le S _) ?_
  refine ENNReal.sum_lt_top.mpr fun b _ => ?_
  rw [hausdorffMeasure_segment]
  exact edist_lt_top a b

private lemma hausdorffMeasure_inter_line_lt_top {K : Set Plane} (hKc : IsCompact K)
    {u : Plane} (hu : ‖u‖ = 1) (c : ℝ) :
    Measure.hausdorffMeasure 1 (K ∩ {x : Plane | inner ℝ x u = c}) < ⊤ := by
  rcases hKc.isBounded.subset_closedBall (0 : Plane) with ⟨R, hKR⟩
  let R' : ℝ := max R 0
  let v : Plane := WithLp.toLp 2 ![-(u 1), u 0]
  have hu2 : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    rw [← norm_sq_plane, hu]; norm_num
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_plane]
      change (-(u 1)) ^ 2 + (u 0) ^ 2 = 1 ^ 2
      linarith
    nlinarith [norm_nonneg v]
  have hsub : K ∩ {x : Plane | inner ℝ x u = c} ⊆
      segment ℝ (c • u - R' • v) (c • u + R' • v) := by
    intro x ⟨hxK, hxu⟩
    have hxR : ‖x‖ ≤ R' := le_trans (by simpa [mem_closedBall_zero_iff] using hKR hxK) (le_max_left R 0)
    have hR'0 : 0 ≤ R' := le_max_right R 0
    let t : ℝ := inner ℝ x v
    have htabs : |t| ≤ R' := by
      calc |t| = |inner ℝ x v| := rfl
        _ ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
        _ = ‖x‖ := by rw [hv_norm, mul_one]
        _ ≤ R' := hxR
    have hx_eq : x = c • u + t • v := by
      have hx0 : inner ℝ x u = x 0 * u 0 + x 1 * u 1 := inner_plane x u
      have hx1 : t = x 0 * (-(u 1)) + x 1 * u 0 := inner_plane x v
      have hxu' : inner ℝ x u = c := hxu
      apply ext_plane
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change x 0 = c * u 0 + t * -(u 1)
        rw [← hxu', hx0, hx1]
        calc x 0 = x 0 * ((u 0) ^ 2 + (u 1) ^ 2) := by rw [hu2, mul_one]
          _ = (x 0 * u 0 + x 1 * u 1) * u 0 + (x 0 * -(u 1) + x 1 * u 0) * -(u 1) := by ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change x 1 = c * u 1 + t * u 0
        rw [← hxu', hx0, hx1]
        calc x 1 = x 1 * ((u 0) ^ 2 + (u 1) ^ 2) := by rw [hu2, mul_one]
          _ = (x 0 * u 0 + x 1 * u 1) * u 1 + (x 0 * -(u 1) + x 1 * u 0) * u 0 := by ring
    by_cases hR'pos : R' = 0
    · have ht0 : t = 0 := abs_nonpos_iff.mp (by rwa [hR'pos] at htabs)
      rw [hx_eq, ht0, hR'pos]
      simp
    · have hR'gt : 0 < R' := lt_of_le_of_ne hR'0 (Ne.symm hR'pos)
      have htab : -R' ≤ t ∧ t ≤ R' := abs_le.mp htabs
      refine ⟨(R' - t) / (2 * R'), (R' + t) / (2 * R'),
        div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith),
        by field_simp [hR'gt.ne']; ring, ?_⟩
      rw [hx_eq]
      have h1 : (R' - t) / (2 * R') + (R' + t) / (2 * R') = 1 := by field_simp [hR'gt.ne']; ring
      have h2 : ((R' + t) / (2 * R') - (R' - t) / (2 * R')) * R' = t := by
        field_simp [hR'gt.ne']; ring
      calc ((R' - t) / (2 * R')) • (c • u - R' • v) + ((R' + t) / (2 * R')) • (c • u + R' • v)
          = ((R' - t) / (2 * R') + (R' + t) / (2 * R')) • (c • u) +
            (((R' + t) / (2 * R') - (R' - t) / (2 * R')) * R') • v := by module
        _ = c • u + t • v := by rw [h1, h2, one_smul]
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [hausdorffMeasure_segment]
  exact edist_lt_top _ _

/-! ### Section 4: Engine 1 — Nandakumar–Ramana Rao `n = 2` theorem -/

private def Hge (u : Plane) (c : ℝ) : Set Plane := {x : Plane | c ≤ inner ℝ x u}
private def Hle (u : Plane) (c : ℝ) : Set Plane := {x : Plane | inner ℝ x u ≤ c}
private def Hgt (u : Plane) (c : ℝ) : Set Plane := {x : Plane | c < inner ℝ x u}
private def Hlt (u : Plane) (c : ℝ) : Set Plane := {x : Plane | inner ℝ x u < c}
private def Hline (u : Plane) (c : ℝ) : Set Plane := {x : Plane | inner ℝ x u = c}

private lemma isClosed_Hge (u : Plane) (c : ℝ) : IsClosed (Hge u c) :=
  isClosed_le continuous_const (continuous_id.inner continuous_const)

private lemma isClosed_Hle (u : Plane) (c : ℝ) : IsClosed (Hle u c) :=
  isClosed_le (continuous_id.inner continuous_const) continuous_const

private lemma isClosed_Hline (u : Plane) (c : ℝ) : IsClosed (Hline u c) :=
  isClosed_eq (continuous_id.inner continuous_const) continuous_const

private lemma isOpen_Hgt (u : Plane) (c : ℝ) : IsOpen (Hgt u c) :=
  isOpen_lt continuous_const (continuous_id.inner continuous_const)

private lemma isOpen_Hlt (u : Plane) (c : ℝ) : IsOpen (Hlt u c) :=
  isOpen_lt (continuous_id.inner continuous_const) continuous_const

private lemma convex_Hge (u : Plane) (c : ℝ) : Convex ℝ (Hge u c) := by
  intro x hx y hy a b ha hb hab
  have hx' : c ≤ inner ℝ x u := hx
  have hy' : c ≤ inner ℝ y u := hy
  show c ≤ inner ℝ (a • x + b • y) u
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    _ ≤ a * inner ℝ x u + b * inner ℝ y u :=
      add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)

private lemma convex_Hle (u : Plane) (c : ℝ) : Convex ℝ (Hle u c) := by
  intro x hx y hy a b ha hb hab
  have hx' : inner ℝ x u ≤ c := hx
  have hy' : inner ℝ y u ≤ c := hy
  show inner ℝ (a • x + b • y) u ≤ c
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  calc a * inner ℝ x u + b * inner ℝ y u
      ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
    _ = c := by rw [← add_mul, hab, one_mul]

private lemma interior_Hge {u : Plane} (hu : u ≠ 0) (c : ℝ) :
    interior (Hge u c) = Hgt u c := by
  apply Subset.antisymm
  · intro x hx
    have hxge : x ∈ Hge u c := interior_subset hx
    change c ≤ inner ℝ x u at hxge
    rcases lt_or_eq_of_le hxge with hlt | heq
    · exact hlt
    · exfalso
      rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨r, hr, hball⟩
      have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let y := x - (r / (2 * ‖u‖)) • u
      have hyball : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : y - x = -((r / (2 * ‖u‖)) • u) := by simp [y]
        rw [this, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
        calc r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp [hunorm.ne']
          _ < r := by linarith
      have hyge : y ∈ Hge u c := interior_subset (hball hyball)
      change c ≤ inner ℝ y u at hyge
      have hyval : inner ℝ y u = c - r * ‖u‖ / 2 := by
        simp only [y, inner_sub_left, inner_smul_left, conj_trivial,
          real_inner_self_eq_norm_sq, ← heq]
        field_simp [hunorm.ne']
      linarith [mul_pos hr hunorm]
  · exact interior_maximal (fun _ (hx : c < inner ℝ _ u) => le_of_lt hx) (isOpen_Hgt u c)

private lemma interior_Hle {u : Plane} (hu : u ≠ 0) (c : ℝ) :
    interior (Hle u c) = Hlt u c := by
  have h1 : Hle u c = Hge (-u) (-c) := by
    ext x; simp [Hle, Hge, inner_neg_right]
  have h2 : Hlt u c = Hgt (-u) (-c) := by
    ext x; simp [Hlt, Hgt, inner_neg_right]
  rw [h1, h2, interior_Hge (neg_ne_zero.mpr hu)]

private lemma frontier_inter_Hge {K : Set Plane} (hK : IsClosed K)
    {u : Plane} (hu : u ≠ 0) (c : ℝ) :
    frontier (K ∩ Hge u c) = (frontier K ∩ Hge u c) ∪ (K ∩ Hline u c) := by
  rw [(hK.inter (isClosed_Hge u c)).frontier_eq, hK.frontier_eq, interior_inter, interior_Hge hu]
  ext x
  simp only [Set.mem_sdiff, mem_inter_iff, mem_union, Hge, Hgt, Hline]
  constructor
  · rintro ⟨⟨hxK, hxge⟩, hni⟩
    by_cases hxi : x ∈ interior K
    · right
      refine ⟨hxK, le_antisymm ?_ hxge⟩
      by_contra hlt
      exact hni ⟨hxi, lt_of_not_ge hlt⟩
    · left
      exact ⟨⟨hxK, hxi⟩, hxge⟩
  · rintro (⟨⟨hxK, hxni⟩, hxge⟩ | ⟨hxK, hxeq⟩)
    · exact ⟨⟨hxK, hxge⟩, fun ⟨hxi, _⟩ => hxni hxi⟩
    · exact ⟨⟨hxK, hxeq.ge⟩, fun ⟨_, hxgt⟩ => (lt_irrefl c) (hxeq ▸ hxgt)⟩

private lemma frontier_inter_Hle {K : Set Plane} (hK : IsClosed K)
    {u : Plane} (hu : u ≠ 0) (c : ℝ) :
    frontier (K ∩ Hle u c) = (frontier K ∩ Hle u c) ∪ (K ∩ Hline u c) := by
  have h1 : Hle u c = Hge (-u) (-c) := by ext x; simp [Hle, Hge, inner_neg_right]
  have h2 : Hline u c = Hline (-u) (-c) := by ext x; simp [Hline, inner_neg_right]
  rw [h1, h2]
  exact frontier_inter_Hge hK (neg_ne_zero.mpr hu) (-c)

private lemma hausdorffMeasure_frontier_inter_Hge_lt_top {K : Set Plane} (hKc : IsCompact K)
    (hKper : Measure.hausdorffMeasure 1 (frontier K) < ⊤) {u : Plane} (hu : ‖u‖ = 1) (c : ℝ) :
    Measure.hausdorffMeasure 1 (frontier (K ∩ Hge u c)) < ⊤ := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  rw [frontier_inter_Hge hKc.isClosed hu0 c]
  refine lt_of_le_of_lt (measure_union_le _ _) ?_
  exact ENNReal.add_lt_top.mpr
    ⟨lt_of_le_of_lt (measure_mono inter_subset_left) hKper,
      hausdorffMeasure_inter_line_lt_top hKc hu c⟩

private lemma volume_Hline_zero {u : Plane} (hu : u ≠ 0) (c : ℝ) :
    volume (Hline u c) = 0 := by
  let x₀ : Plane := (c / ‖u‖ ^ 2) • u
  let W : Submodule ℝ Plane := LinearMap.ker (innerSL ℝ u).toLinearMap
  have hW_mem : ∀ y : Plane, y ∈ W ↔ inner ℝ y u = 0 := fun y => by
    simp only [W, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      real_inner_comm u y]
  have hWne : W ≠ ⊤ := by
    intro htop
    have huW : u ∈ W := htop.symm ▸ Submodule.mem_top
    exact hu (inner_self_eq_zero.mp ((hW_mem u).mp huW))
  have hx₀u : inner ℝ x₀ u = c := by
    simp only [x₀, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    field_simp [hn]
  have hEq : Hline u c = (fun y => y + x₀) '' (W : Set Plane) := by
    ext x
    simp only [Hline, mem_ofPred_eq, mem_image, SetLike.mem_coe, hW_mem]
    constructor
    · intro hxu
      refine ⟨x - x₀, ?_, sub_add_cancel x x₀⟩
      rw [inner_sub_left, hxu, hx₀u, sub_self]
    · rintro ⟨y, hy, rfl⟩
      rw [inner_add_left, hy, hx₀u, zero_add]
  rw [hEq, volume_image_add_right]
  exact Measure.addHaar_submodule volume W hWne

private noncomputable def areaGe (K : Set Plane) (θ c : ℝ) : ℝ :=
  volume.real (K ∩ Hge (unitVec θ) c)

private lemma areaGe_eq_integral {K : Set Plane} (hKc : IsCompact K) (θ c : ℝ) :
    areaGe K θ c = ∫ x, (K ∩ Hge (unitVec θ) c).indicator (1 : Plane → ℝ) x := by
  have hm : MeasurableSet (K ∩ Hge (unitVec θ) c) :=
    hKc.isClosed.measurableSet.inter (isClosed_Hge (unitVec θ) c).measurableSet
  rw [areaGe, integral_indicator_one hm]

private lemma continuous_areaGe {K : Set Plane} (hKc : IsCompact K) :
    Continuous (fun p : ℝ × ℝ => areaGe K p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨θ₀, c₀⟩
  change Tendsto (fun p : ℝ × ℝ => areaGe K p.1 p.2) (𝓝 (θ₀, c₀)) (𝓝 (areaGe K θ₀ c₀))
  simp_rw [areaGe_eq_integral hKc]
  refine tendsto_integral_filter_of_dominated_convergence
    (K.indicator (1 : Plane → ℝ)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun p => ?_
    have hm : MeasurableSet (K ∩ Hge (unitVec p.1) p.2) :=
      hKc.isClosed.measurableSet.inter (isClosed_Hge (unitVec p.1) p.2).measurableSet
    exact (measurable_const.indicator hm).aestronglyMeasurable
  · refine Eventually.of_forall fun p => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K ∩ Hge (unitVec p.1) p.2
    · simp [hx, hx.1]
    · simp only [indicator_of_notMem hx, norm_zero]
      by_cases hxK : x ∈ K <;> simp [hxK]
  · rw [integrable_indicator_iff hKc.isClosed.measurableSet]
    exact integrableOn_const (hs := hKc.measure_lt_top.ne)
  · have hnull : volume (Hline (unitVec θ₀) c₀) = 0 :=
      volume_Hline_zero (unitVec_ne_zero θ₀) c₀
    have hae : ∀ᵐ x ∂volume, x ∉ Hline (unitVec θ₀) c₀ := by
      rw [ae_iff]
      simpa using hnull
    filter_upwards [hae] with x hx
    have hne : inner ℝ x (unitVec θ₀) ≠ c₀ := hx
    have hcont : Continuous (fun p : ℝ × ℝ => inner ℝ x (unitVec p.1) - p.2) :=
      (continuous_const.inner (continuous_unitVec.comp continuous_fst)).sub continuous_snd
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (θ₀, c₀), inner ℝ x (unitVec p.1) < p.2 := by
        have hopen : IsOpen {p : ℝ × ℝ | inner ℝ x (unitVec p.1) - p.2 < 0} :=
          isOpen_lt hcont continuous_const
        have hmem : (θ₀, c₀) ∈ {p : ℝ × ℝ | inner ℝ x (unitVec p.1) - p.2 < 0} := sub_neg.mpr hlt
        filter_upwards [hopen.mem_nhds hmem] with p hp
        exact sub_neg.mp hp
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with p hp
      have h1 : x ∉ K ∩ Hge (unitVec θ₀) c₀ := fun h => not_le_of_gt hlt h.2
      have h2 : x ∉ K ∩ Hge (unitVec p.1) p.2 := fun h => not_le_of_gt hp h.2
      simp [h1, h2]
    · have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (θ₀, c₀), p.2 < inner ℝ x (unitVec p.1) := by
        have hopen : IsOpen {p : ℝ × ℝ | 0 < inner ℝ x (unitVec p.1) - p.2} :=
          isOpen_lt continuous_const hcont
        have hmem : (θ₀, c₀) ∈ {p : ℝ × ℝ | 0 < inner ℝ x (unitVec p.1) - p.2} := sub_pos.mpr hgt
        filter_upwards [hopen.mem_nhds hmem] with p hp
        exact sub_pos.mp hp
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with p hp
      by_cases hxK : x ∈ K
      · have h1 : x ∈ K ∩ Hge (unitVec θ₀) c₀ := ⟨hxK, hgt.le⟩
        have h2 : x ∈ K ∩ Hge (unitVec p.1) p.2 := ⟨hxK, hp.le⟩
        simp [h1, h2]
      · have h1 : x ∉ K ∩ Hge (unitVec θ₀) c₀ := fun h => hxK h.1
        have h2 : x ∉ K ∩ Hge (unitVec p.1) p.2 := fun h => hxK h.1
        simp [h1, h2]

private lemma areaGe_add_areaLe {K : Set Plane} (hKc : IsCompact K) (θ c : ℝ) :
    areaGe K θ c + volume.real (K ∩ Hle (unitVec θ) c) = volume.real K := by
  have h1 : (K ∩ Hge (unitVec θ) c) ∪ (K ∩ Hle (unitVec θ) c) = K := by
    ext x
    simp only [mem_union, mem_inter_iff, Hge, Hle]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases le_total c (inner ℝ x (unitVec θ)) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have h2 : (K ∩ Hge (unitVec θ) c) ∩ (K ∩ Hle (unitVec θ) c) = K ∩ Hline (unitVec θ) c := by
    ext x
    simp only [mem_inter_iff, Hge, Hle, Hline]
    constructor
    · rintro ⟨⟨hx, hge⟩, ⟨_, hle⟩⟩
      exact ⟨hx, le_antisymm hle hge⟩
    · rintro ⟨hx, heq⟩
      exact ⟨⟨hx, heq.ge⟩, ⟨hx, heq.le⟩⟩
  have hm2 : MeasurableSet (K ∩ Hle (unitVec θ) c) :=
    hKc.isClosed.measurableSet.inter (isClosed_Hle (unitVec θ) c).measurableSet
  have hadd := measure_union_add_inter (μ := volume) (K ∩ Hge (unitVec θ) c) hm2
  rw [h1, h2] at hadd
  have hinter0 : volume (K ∩ Hline (unitVec θ) c) = 0 :=
    measure_mono_null inter_subset_right (volume_Hline_zero (unitVec_ne_zero θ) c)
  rw [hinter0, add_zero] at hadd
  have hf1 : volume (K ∩ Hge (unitVec θ) c) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left) hKc.measure_lt_top).ne
  have hf2 : volume (K ∩ Hle (unitVec θ) c) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left) hKc.measure_lt_top).ne
  simp only [areaGe, Measure.real_def, ← ENNReal.toReal_add hf1 hf2, hadd]

private lemma areaGe_antitone {K : Set Plane} (hKc : IsCompact K) (θ : ℝ) :
    Antitone (areaGe K θ) := by
  intro c₁ c₂ hc
  have hsub : K ∩ Hge (unitVec θ) c₂ ⊆ K ∩ Hge (unitVec θ) c₁ :=
    fun x ⟨hxK, hx⟩ => ⟨hxK, le_trans hc hx⟩
  have hf1 : volume (K ∩ Hge (unitVec θ) c₁) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left) hKc.measure_lt_top).ne
  exact ENNReal.toReal_mono hf1 (measure_mono hsub)

private lemma areaGe_strictAnti_of_mem {K : Set Plane} (hKc : IsCompact K)
    (hKconv : Convex ℝ K) (hKint : (interior K).Nonempty)
    {θ c₁ c₂ : ℝ} (hc : c₁ < c₂)
    (ha : ∃ a ∈ K, inner ℝ a (unitVec θ) ≤ c₁)
    (hb : ∃ b ∈ K, c₂ ≤ inner ℝ b (unitVec θ)) :
    areaGe K θ c₂ < areaGe K θ c₁ := by
  have hcl : closure (interior K) = K := by
    rw [hKconv.closure_interior_eq_closure_of_nonempty_interior hKint, hKc.isClosed.closure_eq]
  rcases ha with ⟨a, haK, ha_le⟩
  rcases hb with ⟨b, hbK, hb_ge⟩
  rw [← hcl, mem_closure_iff] at haK hbK
  rcases haK (Hlt (unitVec θ) c₂) (isOpen_Hlt _ _) (lt_of_le_of_lt ha_le hc) with ⟨a', ha'lt, ha'int⟩
  rcases hbK (Hgt (unitVec θ) c₁) (isOpen_Hgt _ _) (lt_of_lt_of_le hc hb_ge) with ⟨b', hb'gt, hb'int⟩
  have hU_ne : (interior K ∩ (Hgt (unitVec θ) c₁ ∩ Hlt (unitVec θ) c₂)).Nonempty := by
    by_cases h1 : c₁ < inner ℝ a' (unitVec θ)
    · exact ⟨a', ha'int, h1, ha'lt⟩
    · by_cases h2 : inner ℝ b' (unitVec θ) < c₂
      · exact ⟨b', hb'int, hb'gt, h2⟩
      · push Not at h1 h2
        set va := inner ℝ a' (unitVec θ)
        set vb := inner ℝ b' (unitVec θ)
        have hdiff : 0 < vb - va := by linarith
        let t : ℝ := ((c₁ + c₂) / 2 - va) / (vb - va)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hdiff.le
        have ht1 : 0 ≤ 1 - t := by
          have : t ≤ 1 := (div_le_one hdiff).mpr (by linarith)
          linarith
        let z := (1 - t) • a' + t • b'
        refine ⟨z, hKconv.interior ha'int hb'int ht1 ht0 (by ring), ?_, ?_⟩
        · have hz : inner ℝ z (unitVec θ) = (c₁ + c₂) / 2 := by
            simp only [z, inner_add_left, inner_smul_left, conj_trivial]
            change (1 - t) * va + t * vb = (c₁ + c₂) / 2
            simp only [t]
            field_simp [hdiff.ne']
            ring
          show c₁ < inner ℝ z (unitVec θ)
          linarith
        · have hz : inner ℝ z (unitVec θ) = (c₁ + c₂) / 2 := by
            simp only [z, inner_add_left, inner_smul_left, conj_trivial]
            change (1 - t) * va + t * vb = (c₁ + c₂) / 2
            simp only [t]
            field_simp [hdiff.ne']
            ring
          show inner ℝ z (unitVec θ) < c₂
          linarith
  set U := interior K ∩ (Hgt (unitVec θ) c₁ ∩ Hlt (unitVec θ) c₂)
  have hU_open : IsOpen U := isOpen_interior.inter ((isOpen_Hgt _ _).inter (isOpen_Hlt _ _))
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hU_disj : Disjoint (K ∩ Hge (unitVec θ) c₂) U :=
    disjoint_left.mpr fun x hx1 hx2 =>
      not_lt_of_ge (show c₂ ≤ inner ℝ x (unitVec θ) from hx1.2)
        (show inner ℝ x (unitVec θ) < c₂ from hx2.2.2)
  have hU_union_sub : (K ∩ Hge (unitVec θ) c₂) ∪ U ⊆ K ∩ Hge (unitVec θ) c₁ := by
    rintro x (⟨hxK, hxge⟩ | ⟨hxint, hxgt, _⟩)
    · exact ⟨hxK, le_trans hc.le hxge⟩
    · exact ⟨interior_subset hxint, le_of_lt (show c₁ < inner ℝ x (unitVec θ) from hxgt)⟩
  have hle : volume (K ∩ Hge (unitVec θ) c₂) + volume U ≤ volume (K ∩ Hge (unitVec θ) c₁) := by
    rw [← measure_union hU_disj hU_open.measurableSet]
    exact measure_mono hU_union_sub
  have hf1 : volume (K ∩ Hge (unitVec θ) c₁) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left) hKc.measure_lt_top).ne
  have hf2 : volume (K ∩ Hge (unitVec θ) c₂) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left) hKc.measure_lt_top).ne
  have hfU : volume U ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (fun x hx => interior_subset hx.1)) hKc.measure_lt_top).ne
  have hreal_le : areaGe K θ c₂ + (volume U).toReal ≤ areaGe K θ c₁ := by
    simp only [areaGe, Measure.real_def, ← ENNReal.toReal_add hf2 hfU]
    exact ENNReal.toReal_mono hf1 hle
  have hU_real_pos : 0 < (volume U).toReal := ENNReal.toReal_pos hU_pos.ne' hfU
  linarith

private lemma volume_real_pos_of_compact_nonempty_interior {K : Set Plane}
    (hKc : IsCompact K) (hKint : (interior K).Nonempty) :
    0 < volume.real K := by
  have hpos : 0 < volume K :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hKint) (measure_mono interior_subset)
  exact ENNReal.toReal_pos hpos.ne' hKc.measure_lt_top.ne

private lemma exists_cutLevel {K : Set Plane} (hKc : IsCompact K) (hKint : (interior K).Nonempty)
    (θ : ℝ) : ∃ c : ℝ, areaGe K θ c = volume.real K / 2 := by
  rcases hKc.isBounded.subset_closedBall (0 : Plane) with ⟨R, hKR⟩
  let R' : ℝ := max R 0
  have hR'0 : 0 ≤ R' := le_max_right R 0
  have hlo : areaGe K θ (-R' - 1) = volume.real K := by
    have hEq : K ∩ Hge (unitVec θ) (-R' - 1) = K := by
      refine inter_eq_left.mpr fun x hxK => ?_
      have hxR : ‖x‖ ≤ R' := le_trans (by simpa [mem_closedBall_zero_iff] using hKR hxK) (le_max_left R 0)
      have habs : |inner ℝ x (unitVec θ)| ≤ R' := by
        calc |inner ℝ x (unitVec θ)| ≤ ‖x‖ * ‖unitVec θ‖ := abs_real_inner_le_norm _ _
          _ = ‖x‖ := by rw [unitVec_norm, mul_one]
          _ ≤ R' := hxR
      have hge := (abs_le.mp habs).1
      show -R' - 1 ≤ inner ℝ x (unitVec θ)
      linarith
    simp [areaGe, hEq]
  have hhi : areaGe K θ (R' + 1) = 0 := by
    have hEq : K ∩ Hge (unitVec θ) (R' + 1) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hxK hxge
      have hxR : ‖x‖ ≤ R' := le_trans (by simpa [mem_closedBall_zero_iff] using hKR hxK) (le_max_left R 0)
      have habs : |inner ℝ x (unitVec θ)| ≤ R' := by
        calc |inner ℝ x (unitVec θ)| ≤ ‖x‖ * ‖unitVec θ‖ := abs_real_inner_le_norm _ _
          _ = ‖x‖ := by rw [unitVec_norm, mul_one]
          _ ≤ R' := hxR
      have hle := (abs_le.mp habs).2
      have : R' + 1 ≤ inner ℝ x (unitVec θ) := hxge
      linarith
    simp [areaGe, hEq]
  have hpos : 0 < volume.real K := volume_real_pos_of_compact_nonempty_interior hKc hKint
  have hcont : ContinuousOn (fun c => areaGe K θ c) (Icc (-R' - 1) (R' + 1)) :=
    ((continuous_areaGe hKc).comp (continuous_const.prodMk continuous_id)).continuousOn
  have hmem : volume.real K / 2 ∈ Icc (areaGe K θ (R' + 1)) (areaGe K θ (-R' - 1)) := by
    rw [hhi, hlo]
    exact ⟨by linarith, by linarith⟩
  rcases intermediate_value_Icc' (by linarith : -R' - 1 ≤ R' + 1) hcont hmem with ⟨c, _, hc⟩
  exact ⟨c, hc⟩

private noncomputable def cutLevel (K : Set Plane) (hKc : IsCompact K)
    (hKint : (interior K).Nonempty) (θ : ℝ) : ℝ :=
  Classical.choose (exists_cutLevel hKc hKint θ)

private lemma areaGe_cutLevel {K : Set Plane} (hKc : IsCompact K) (hKint : (interior K).Nonempty)
    (θ : ℝ) : areaGe K θ (cutLevel K hKc hKint θ) = volume.real K / 2 :=
  Classical.choose_spec (exists_cutLevel hKc hKint θ)

private lemma exists_mem_interior_lt_and_gt {K : Set Plane} (hKc : IsCompact K)
    (hKconv : Convex ℝ K) (hKint : (interior K).Nonempty) {θ c : ℝ}
    (hpos : 0 < areaGe K θ c) (hlt : areaGe K θ c < volume.real K) :
    (∃ a ∈ interior K, inner ℝ a (unitVec θ) < c) ∧
    (∃ b ∈ interior K, c < inner ℝ b (unitVec θ)) := by
  have hcl : closure (interior K) = K := by
    rw [hKconv.closure_interior_eq_closure_of_nonempty_interior hKint, hKc.isClosed.closure_eq]
  constructor
  · have hexK : ∃ a ∈ K, inner ℝ a (unitVec θ) < c := by
      by_contra hall
      push Not at hall
      have hEq : K ∩ Hge (unitVec θ) c = K := inter_eq_left.mpr fun x hx => hall x hx
      have : areaGe K θ c = volume.real K := by simp [areaGe, hEq]
      linarith
    rcases hexK with ⟨a, haK, halt⟩
    rw [← hcl, mem_closure_iff] at haK
    rcases haK (Hlt (unitVec θ) c) (isOpen_Hlt _ _) halt with ⟨a', ha'lt, ha'int⟩
    exact ⟨a', ha'int, ha'lt⟩
  · have hexK : ∃ b ∈ K, c < inner ℝ b (unitVec θ) := by
      by_contra hall
      push Not at hall
      have hsub : K ∩ Hge (unitVec θ) c ⊆ Hline (unitVec θ) c :=
        fun x ⟨hxK, hxge⟩ => le_antisymm (hall x hxK) hxge
      have h0 : volume (K ∩ Hge (unitVec θ) c) = 0 :=
        measure_mono_null hsub (volume_Hline_zero (unitVec_ne_zero θ) c)
      have : areaGe K θ c = 0 := by simp [areaGe, Measure.real_def, h0]
      linarith
    rcases hexK with ⟨b, hbK, hbgt⟩
    rw [← hcl, mem_closure_iff] at hbK
    rcases hbK (Hgt (unitVec θ) c) (isOpen_Hgt _ _) hbgt with ⟨b', hb'gt, hb'int⟩
    exact ⟨b', hb'int, hb'gt⟩

private lemma cutLevel_unique {K : Set Plane} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (hKint : (interior K).Nonempty) {θ c : ℝ} (hc : areaGe K θ c = volume.real K / 2) :
    c = cutLevel K hKc hKint θ := by
  set c₀ := cutLevel K hKc hKint θ
  have hc₀ : areaGe K θ c₀ = volume.real K / 2 := areaGe_cutLevel hKc hKint θ
  have hpos : 0 < volume.real K := volume_real_pos_of_compact_nonempty_interior hKc hKint
  rcases lt_trichotomy c c₀ with hlt | heq | hgt
  · exfalso
    rcases exists_mem_interior_lt_and_gt hKc hKconv hKint (by linarith : 0 < areaGe K θ c)
        (by linarith) with ⟨⟨a, ha, halt⟩, _⟩
    rcases exists_mem_interior_lt_and_gt hKc hKconv hKint (by linarith : 0 < areaGe K θ c₀)
        (by linarith) with ⟨_, ⟨b, hb, hbgt⟩⟩
    have hstr := areaGe_strictAnti_of_mem hKc hKconv hKint hlt
      ⟨a, interior_subset ha, halt.le⟩ ⟨b, interior_subset hb, hbgt.le⟩
    linarith
  · exact heq
  · exfalso
    rcases exists_mem_interior_lt_and_gt hKc hKconv hKint (by linarith : 0 < areaGe K θ c₀)
        (by linarith) with ⟨⟨a, ha, halt⟩, _⟩
    rcases exists_mem_interior_lt_and_gt hKc hKconv hKint (by linarith : 0 < areaGe K θ c)
        (by linarith) with ⟨_, ⟨b, hb, hbgt⟩⟩
    have hstr := areaGe_strictAnti_of_mem hKc hKconv hKint hgt
      ⟨a, interior_subset ha, halt.le⟩ ⟨b, interior_subset hb, hbgt.le⟩
    linarith

private lemma cutLevel_pi {K : Set Plane} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (hKint : (interior K).Nonempty) :
    cutLevel K hKc hKint Real.pi = -cutLevel K hKc hKint 0 := by
  symm
  apply cutLevel_unique hKc hKconv hKint
  have hEq : K ∩ Hge (unitVec Real.pi) (-cutLevel K hKc hKint 0) =
      K ∩ Hle (unitVec 0) (cutLevel K hKc hKint 0) := by
    ext x
    simp only [mem_inter_iff, Hge, Hle, unitVec_pi, inner_neg_right, neg_le_neg_iff]
  have hsum := areaGe_add_areaLe hKc 0 (cutLevel K hKc hKint 0)
  rw [areaGe_cutLevel] at hsum
  simp only [areaGe, hEq]
  linarith

private lemma areaGe_sub_gt_half {K : Set Plane} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (hKint : (interior K).Nonempty) {θ₀ c₀ δ : ℝ} (hδ : 0 < δ)
    (hc₀ : areaGe K θ₀ c₀ = volume.real K / 2) :
    volume.real K / 2 < areaGe K θ₀ (c₀ - δ) := by
  have hApos : 0 < volume.real K := volume_real_pos_of_compact_nonempty_interior hKc hKint
  rcases exists_mem_interior_lt_and_gt hKc hKconv hKint (θ := θ₀) (c := c₀)
      (by linarith) (by linarith) with ⟨_, ⟨b₀, hb₀, hb₀_gt⟩⟩
  by_cases hex : ∃ a ∈ K, inner ℝ a (unitVec θ₀) ≤ c₀ - δ
  · rw [← hc₀]
    exact areaGe_strictAnti_of_mem hKc hKconv hKint (by linarith) hex
      ⟨b₀, interior_subset hb₀, hb₀_gt.le⟩
  · push Not at hex
    have hEq : K ∩ Hge (unitVec θ₀) (c₀ - δ) = K :=
      inter_eq_left.mpr fun x hx => show c₀ - δ ≤ inner ℝ x (unitVec θ₀) from (hex x hx).le
    have hval : areaGe K θ₀ (c₀ - δ) = volume.real K := by simp [areaGe, hEq]
    linarith

private lemma areaGe_add_lt_half {K : Set Plane} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (hKint : (interior K).Nonempty) {θ₀ c₀ δ : ℝ} (hδ : 0 < δ)
    (hc₀ : areaGe K θ₀ c₀ = volume.real K / 2) :
    areaGe K θ₀ (c₀ + δ) < volume.real K / 2 := by
  have hApos : 0 < volume.real K := volume_real_pos_of_compact_nonempty_interior hKc hKint
  rcases exists_mem_interior_lt_and_gt hKc hKconv hKint (θ := θ₀) (c := c₀)
      (by linarith) (by linarith) with ⟨⟨a₀, ha₀, ha₀_lt⟩, _⟩
  by_cases hex : ∃ b ∈ K, c₀ + δ ≤ inner ℝ b (unitVec θ₀)
  · rw [← hc₀]
    exact areaGe_strictAnti_of_mem hKc hKconv hKint (by linarith)
      ⟨a₀, interior_subset ha₀, ha₀_lt.le⟩ hex
  · push Not at hex
    have hEq : K ∩ Hge (unitVec θ₀) (c₀ + δ) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and, Hge, mem_ofPred_eq]
      intro hxK hxge
      exact not_lt_of_ge hxge (hex x hxK)
    have hval : areaGe K θ₀ (c₀ + δ) = 0 := by simp [areaGe, hEq]
    linarith

private lemma lt_of_dist_lt_sub {x y a : ℝ} (h : dist x y < y - a) : a < x := by
  rw [Real.dist_eq, abs_lt] at h
  linarith

private lemma lt_of_dist_lt_sub' {x y a : ℝ} (h : dist x y < a - y) : x < a := by
  rw [Real.dist_eq, abs_lt] at h
  linarith

private lemma dist_lt_of_between {x y ε : ℝ} (hε : 0 < ε) (h1 : y - ε / 2 < x) (h2 : x < y + ε / 2) :
    dist x y < ε := by
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma continuous_of_continuous_antitone_level {G : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L : ℝ}
    (hcont : Continuous (fun p : ℝ × ℝ => G p.1 p.2))
    (hanti : ∀ θ, Antitone (G θ))
    (hf : ∀ θ, G θ (f θ) = L)
    (hsub : ∀ θ δ, 0 < δ → L < G θ (f θ - δ))
    (hadd : ∀ θ δ, 0 < δ → G θ (f θ + δ) < L) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro θ₀ ε hε
  have hminus : L < G θ₀ (f θ₀ - ε / 2) := hsub θ₀ (ε / 2) (half_pos hε)
  have hplus : G θ₀ (f θ₀ + ε / 2) < L := hadd θ₀ (ε / 2) (half_pos hε)
  have hcm : Continuous (fun θ => G θ (f θ₀ - ε / 2)) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  have hcp : Continuous (fun θ => G θ (f θ₀ + ε / 2)) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  rcases Metric.continuous_iff.mp hcm θ₀
      (G θ₀ (f θ₀ - ε / 2) - L) (sub_pos.mpr hminus) with ⟨δ₁, hδ₁, hball₁⟩
  rcases Metric.continuous_iff.mp hcp θ₀
      (L - G θ₀ (f θ₀ + ε / 2)) (sub_pos.mpr hplus) with ⟨δ₂, hδ₂, hball₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ hθ => ?_⟩
  have hmθ : L < G θ (f θ₀ - ε / 2) :=
    lt_of_dist_lt_sub (hball₁ θ (lt_of_lt_of_le hθ (min_le_left _ _)))
  have hpθ : G θ (f θ₀ + ε / 2) < L :=
    lt_of_dist_lt_sub' (hball₂ θ (lt_of_lt_of_le hθ (min_le_right _ _)))
  have h1 : f θ₀ - ε / 2 < f θ := by
    by_contra hle
    have hge := hanti θ (not_lt.mp hle)
    rw [hf θ] at hge
    exact not_le_of_gt hmθ hge
  have h2 : f θ < f θ₀ + ε / 2 := by
    by_contra hle
    have hge := hanti θ (not_lt.mp hle)
    rw [hf θ] at hge
    exact not_le_of_gt hpθ hge
  exact dist_lt_of_between hε h1 h2

private lemma continuous_cutLevel {K : Set Plane} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (hKint : (interior K).Nonempty) :
    Continuous (cutLevel K hKc hKint) :=
  continuous_of_continuous_antitone_level
    (G := areaGe K) (L := volume.real K / 2)
    (continuous_areaGe hKc)
    (areaGe_antitone hKc)
    (areaGe_cutLevel hKc hKint)
    (fun θ _ hδ => areaGe_sub_gt_half hKc hKconv hKint hδ (areaGe_cutLevel hKc hKint θ))
    (fun θ _ hδ => areaGe_add_lt_half hKc hKconv hKint hδ (areaGe_cutLevel hKc hKint θ))

private lemma frontier_inter_Hline_finite {K : Set Plane} (hKc : IsCompact K)
    (hKconv : Convex ℝ K) (hKint : (interior K).Nonempty) (θ : ℝ) :
    (frontier K ∩ Hline (unitVec θ) (cutLevel K hKc hKint θ)).Finite := by
  set u := unitVec θ
  set c := cutLevel K hKc hKint θ
  have hApos : 0 < volume.real K := volume_real_pos_of_compact_nonempty_interior hKc hKint
  have hc_val : areaGe K θ c = volume.real K / 2 := areaGe_cutLevel hKc hKint θ
  rcases exists_mem_interior_lt_and_gt hKc hKconv hKint (θ := θ) (c := c)
      (by linarith) (by linarith) with
    ⟨⟨a, ha_int, ha_lt⟩, ⟨b, hb_int, hb_gt⟩⟩
  have hdiff : 0 < inner ℝ b u - inner ℝ a u := by linarith
  let s : ℝ := (c - inner ℝ a u) / (inner ℝ b u - inner ℝ a u)
  let p : Plane := (1 - s) • a + s • b
  have hp_int : p ∈ interior K := by
    refine hKconv.interior ha_int hb_int ?_ ?_ (by ring)
    · have : s ≤ 1 := (div_le_one hdiff).mpr (by linarith)
      linarith
    · exact div_nonneg (by linarith) hdiff.le
  have hpu : inner ℝ p u = c := by
    simp only [p, inner_add_left, inner_smul_left, conj_trivial, s]
    field_simp [hdiff.ne']
    ring
  let v : Plane := WithLp.toLp 2 ![-(u 1), u 0]
  have hu2 : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    rw [← norm_sq_plane, unitVec_norm]; norm_num
  have hdecomp : ∀ x ∈ Hline u c, x = p + (inner ℝ (x - p) v) • v := by
    intro x hxu
    have hxu' : inner ℝ (x - p) u = 0 := by rw [inner_sub_left, hxu, hpu, sub_self]
    have h0 : (x - p) 0 * u 0 + (x - p) 1 * u 1 = 0 := by rwa [inner_plane] at hxu'
    have ht : inner ℝ (x - p) v = (x - p) 0 * (-(u 1)) + (x - p) 1 * u 0 := inner_plane (x - p) v
    have hd0 : (x - p) 0 = x 0 - p 0 := rfl
    have hd1 : (x - p) 1 = x 1 - p 1 := rfl
    rw [hd0, hd1] at h0 ht
    apply ext_plane
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change x 0 = p 0 + inner ℝ (x - p) v * -(u 1)
      rw [ht]
      calc x 0 = p 0 + (x 0 - p 0) * ((u 0) ^ 2 + (u 1) ^ 2) -
            ((x 0 - p 0) * u 0 + (x 1 - p 1) * u 1) * u 0 := by rw [hu2, h0]; ring
        _ = p 0 + ((x 0 - p 0) * -(u 1) + (x 1 - p 1) * u 0) * -(u 1) := by ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change x 1 = p 1 + inner ℝ (x - p) v * u 0
      rw [ht]
      calc x 1 = p 1 + (x 1 - p 1) * ((u 0) ^ 2 + (u 1) ^ 2) -
            ((x 0 - p 0) * u 0 + (x 1 - p 1) * u 1) * u 1 := by rw [hu2, h0]; ring
        _ = p 1 + ((x 0 - p 0) * -(u 1) + (x 1 - p 1) * u 0) * u 0 := by ring
  let T : Set ℝ := {t : ℝ | p + t • v ∈ K}
  have hT_nonempty : T.Nonempty := ⟨0, by simpa [T] using interior_subset hp_int⟩
  have hT_closed : IsClosed T :=
    hKc.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hT_bdd : Bornology.IsBounded T := by
    rcases hKc.isBounded.subset_closedBall p with ⟨R, hKR⟩
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun t ht => ?_
    have hdist : ‖(p + t • v) - p‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hKR ht
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 ^ 2 := by
        rw [norm_sq_plane]
        change (-(u 1)) ^ 2 + (u 0) ^ 2 = 1 ^ 2
        linarith
      nlinarith [norm_nonneg v]
    have : |t| ≤ R := by
      simpa [add_sub_cancel_left, norm_smul, hv_norm] using hdist
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have hT_comp : IsCompact T := Metric.isCompact_of_isClosed_isBounded hT_closed hT_bdd
  have hT_bddAbove : BddAbove T := hT_bdd.bddAbove
  have hT_bddBelow : BddBelow T := hT_bdd.bddBelow
  let tmin := sInf T
  let tmax := sSup T
  have htmin_mem : tmin ∈ T := hT_comp.sInf_mem hT_nonempty
  have htmax_mem : tmax ∈ T := hT_comp.sSup_mem hT_nonempty
  have hsub : frontier K ∩ Hline u c ⊆ {p + tmin • v, p + tmax • v} := by
    intro x ⟨hxfr, hxu⟩
    rw [hKc.isClosed.frontier_eq] at hxfr
    rcases hxfr with ⟨hxK, hxni⟩
    set t := inner ℝ (x - p) v
    have hxt : x = p + t • v := hdecomp x hxu
    have htT : t ∈ T := by simpa [T, ← hxt] using hxK
    have ht_ge : tmin ≤ t := csInf_le hT_bddBelow htT
    have ht_le : t ≤ tmax := le_csSup hT_bddAbove htT
    by_cases h1 : t = tmin
    · left; rw [hxt, h1]
    · by_cases h2 : t = tmax
      · right; simp [hxt, h2]
      · exfalso
        apply hxni
        have ht_gt : tmin < t := lt_of_le_of_ne ht_ge (Ne.symm h1)
        have ht_lt : t < tmax := lt_of_le_of_ne ht_le h2
        have ht_ne0 : t ≠ 0 := by
          intro ht0
          rw [hxt, ht0, zero_smul, add_zero] at hxni
          exact hxni hp_int
        rcases lt_or_gt_of_ne ht_ne0 with htneg | htpos
        · let α := (t - tmin) / (-tmin)
          have hα0 : 0 < α := div_pos (by linarith) (by linarith)
          have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hmem := hKconv.add_smul_sub_mem_interior htmin_mem hp_int ⟨hα0, hα1⟩
          have hEq : (p + tmin • v) + α • (p - (p + tmin • v)) = x := by
            rw [hxt]
            have hsub1 : p - (p + tmin • v) = (-tmin) • v := by module
            have hsc : α * (-tmin) = t - tmin :=
              div_mul_cancel₀ (t - tmin) (by linarith : (-tmin) ≠ 0)
            rw [hsub1, smul_smul, hsc]
            module
          rwa [hEq] at hmem
        · let α := (tmax - t) / tmax
          have hα0 : 0 < α := div_pos (by linarith) (by linarith)
          have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hmem := hKconv.add_smul_sub_mem_interior htmax_mem hp_int ⟨hα0, hα1⟩
          have hEq : (p + tmax • v) + α • (p - (p + tmax • v)) = x := by
            rw [hxt]
            have hsub1 : p - (p + tmax • v) = (-tmax) • v := by module
            have hsc : α * (-tmax) = t - tmax := by
              have h1 := div_mul_cancel₀ (tmax - t) (by linarith : tmax ≠ 0)
              linarith
            rw [hsub1, smul_smul, hsc]
            module
          rwa [hEq] at hmem
  exact ((finite_singleton _).insert _).subset hsub

private lemma hausdorffMeasure_frontier_inter_Hline_zero {K : Set Plane} (hKc : IsCompact K)
    (hKconv : Convex ℝ K) (hKint : (interior K).Nonempty) (θ : ℝ) :
    Measure.hausdorffMeasure 1 (frontier K ∩ Hline (unitVec θ) (cutLevel K hKc hKint θ)) = 0 := by
  have : NullSingletonClass (Measure.hausdorffMeasure 1 : Measure Plane) :=
    Measure.nullSingletonClass_hausdorff (X := Plane) (by norm_num)
  exact (frontier_inter_Hline_finite hKc hKconv hKint θ).countable.measure_zero _

private lemma fairPartition_two_of_compact_convex {K : Set Plane} (hKc : IsCompact K)
    (hKconv : Convex ℝ K) (hKint : (interior K).Nonempty)
    (hKper : Measure.hausdorffMeasure 1 (frontier K) < ⊤) :
    ∃ Q : Fin 2 → Set Plane, IsFairPartition K 2 Q := by
  let μ : Measure Plane := (Measure.hausdorffMeasure 1).restrict (frontier K)
  have hμ_univ : μ univ = Measure.hausdorffMeasure 1 (frontier K) := by
    simp [μ]
  have : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact hKper⟩
  let c : ℝ → ℝ := cutLevel K hKc hKint
  let perGe : ℝ → ℝ := fun θ => μ.real (Hge (unitVec θ) (c θ))
  have hperGe_eq : ∀ θ, perGe θ =
      ∫ x, (Hge (unitVec θ) (c θ)).indicator (1 : Plane → ℝ) x ∂μ := fun θ => by
    rw [integral_indicator_one (isClosed_Hge (unitVec θ) (c θ)).measurableSet]
  have hcont_c : Continuous c := continuous_cutLevel hKc hKconv hKint
  have hcont_perGe : Continuous perGe := by
    rw [continuous_iff_continuousAt]
    intro θ₀
    change Tendsto (fun θ => perGe θ) (𝓝 θ₀) (𝓝 (perGe θ₀))
    simp_rw [hperGe_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun θ => ?_
      exact (measurable_const.indicator
        (isClosed_Hge (unitVec θ) (c θ)).measurableSet).aestronglyMeasurable
    · refine Eventually.of_forall fun θ => Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Hge (unitVec θ) (c θ) <;> simp [hx]
    · exact integrable_const (1 : ℝ)
    · have hnull : μ (Hline (unitVec θ₀) (c θ₀)) = 0 := by
        rw [Measure.restrict_apply (isClosed_Hline (unitVec θ₀) (c θ₀)).measurableSet, inter_comm]
        exact hausdorffMeasure_frontier_inter_Hline_zero hKc hKconv hKint θ₀
      have hae : ∀ᵐ x ∂μ, x ∉ Hline (unitVec θ₀) (c θ₀) := by
        rw [ae_iff]; simpa using hnull
      filter_upwards [hae] with x hx
      have hne : inner ℝ x (unitVec θ₀) ≠ c θ₀ := hx
      have hcont : Continuous (fun θ : ℝ => inner ℝ x (unitVec θ) - c θ) :=
        (continuous_const.inner continuous_unitVec).sub hcont_c
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : ∀ᶠ θ in 𝓝 θ₀, inner ℝ x (unitVec θ) < c θ := by
          have hopen : IsOpen {θ : ℝ | inner ℝ x (unitVec θ) - c θ < 0} :=
            isOpen_lt hcont continuous_const
          filter_upwards [hopen.mem_nhds (sub_neg.mpr hlt)] with θ hθ
          exact sub_neg.mp hθ
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with θ hθ
        have h1 : x ∉ Hge (unitVec θ₀) (c θ₀) := not_le_of_gt hlt
        have h2 : x ∉ Hge (unitVec θ) (c θ) := not_le_of_gt hθ
        simp [h1, h2]
      · have hev : ∀ᶠ θ in 𝓝 θ₀, c θ < inner ℝ x (unitVec θ) := by
          have hopen : IsOpen {θ : ℝ | 0 < inner ℝ x (unitVec θ) - c θ} :=
            isOpen_lt continuous_const hcont
          filter_upwards [hopen.mem_nhds (sub_pos.mpr hgt)] with θ hθ
          exact sub_pos.mp hθ
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with θ hθ
        have h1 : x ∈ Hge (unitVec θ₀) (c θ₀) := hgt.le
        have h2 : x ∈ Hge (unitVec θ) (c θ) := hθ.le
        simp [h1, h2]
  have hper_add : ∀ θ, perGe θ + μ.real (Hle (unitVec θ) (c θ)) = μ.real univ := fun θ => by
    have hu : Hge (unitVec θ) (c θ) ∪ Hle (unitVec θ) (c θ) = univ := by
      ext x
      simp only [mem_union, mem_univ, iff_true, Hge, Hle, mem_ofPred_eq]
      exact le_total _ _
    have hi : Hge (unitVec θ) (c θ) ∩ Hle (unitVec θ) (c θ) = Hline (unitVec θ) (c θ) := by
      ext x
      simp only [mem_inter_iff, Hge, Hle, Hline]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨h.ge, h.le⟩⟩
    have hadd := measure_union_add_inter (μ := μ) (Hge (unitVec θ) (c θ))
      (isClosed_Hle (unitVec θ) (c θ)).measurableSet
    rw [hu, hi] at hadd
    have hnull : μ (Hline (unitVec θ) (c θ)) = 0 := by
      rw [Measure.restrict_apply (isClosed_Hline (unitVec θ) (c θ)).measurableSet, inter_comm]
      exact hausdorffMeasure_frontier_inter_Hline_zero hKc hKconv hKint θ
    rw [hnull, add_zero] at hadd
    simp only [perGe, Measure.real_def, ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
      hadd]
  have hper_pi : perGe Real.pi = μ.real univ - perGe 0 := by
    have hEq : Hge (unitVec Real.pi) (c Real.pi) = Hle (unitVec 0) (c 0) := by
      have hcpi : c Real.pi = -c 0 := cutLevel_pi hKc hKconv hKint
      ext x
      simp only [Hge, Hle, unitVec_pi, hcpi, inner_neg_right, neg_le_neg_iff]
    have h0 := hper_add 0
    simp only [perGe, hEq]
    linarith
  let diff : ℝ → ℝ := fun θ => perGe θ - μ.real univ / 2
  have hdiff_cont : ContinuousOn diff (Icc 0 Real.pi) :=
    (hcont_perGe.sub continuous_const).continuousOn
  have hdiff_pi : diff Real.pi = -diff 0 := by
    simp only [diff, hper_pi]
    ring
  have hθ_ex : ∃ θ ∈ Icc (0 : ℝ) Real.pi, diff θ = 0 := by
    rcases le_total (diff 0) 0 with hle | hge
    · exact intermediate_value_Icc Real.pi_pos.le hdiff_cont
        ⟨hle, by linarith⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hdiff_cont
        ⟨by linarith, hge⟩
  rcases hθ_ex with ⟨θ, _, hdiff0⟩
  set u := unitVec θ
  set cθ := c θ
  let Kpos := K ∩ Hge u cθ
  let Kneg := K ∩ Hle u cθ
  let Q : Fin 2 → Set Plane := ![Kpos, Kneg]
  have hvol_eq : volume Kpos = volume Kneg := by
    have hsum := areaGe_add_areaLe hKc θ cθ
    have hpos_val : areaGe K θ cθ = volume.real K / 2 := areaGe_cutLevel hKc hKint θ
    have hreal_eq : volume.real Kpos = volume.real Kneg := by
      change areaGe K θ cθ = volume.real Kneg
      linarith
    have hf1 : volume Kpos ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono inter_subset_left) hKc.measure_lt_top).ne
    have hf2 : volume Kneg ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono inter_subset_left) hKc.measure_lt_top).ne
    exact (ENNReal.toReal_eq_toReal_iff' hf1 hf2).mp hreal_eq
  have hper_eq : perimeter Kpos = perimeter Kneg := by
    have hμ_real_eq : μ.real (Hge u cθ) = μ.real (Hle u cθ) := by
      have h1 : perGe θ = μ.real univ / 2 := sub_eq_zero.mp hdiff0
      have h2 := hper_add θ
      change perGe θ = μ.real (Hle u cθ)
      linarith
    have hμ_eq : μ (Hge u cθ) = μ (Hle u cθ) :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _)).mp hμ_real_eq
    have hfr_eq : Measure.hausdorffMeasure 1 (frontier K ∩ Hge u cθ) =
        Measure.hausdorffMeasure 1 (frontier K ∩ Hle u cθ) := by
      simpa only [μ, Measure.restrict_apply (isClosed_Hge u cθ).measurableSet,
        Measure.restrict_apply (isClosed_Hle u cθ).measurableSet, inter_comm] using hμ_eq
    have hnull : Measure.hausdorffMeasure 1 (frontier K ∩ Hline u cθ) = 0 :=
      hausdorffMeasure_frontier_inter_Hline_zero hKc hKconv hKint θ
    have hml : MeasurableSet (K ∩ Hline u cθ) :=
      hKc.isClosed.measurableSet.inter (isClosed_Hline u cθ).measurableSet
    have hp1 : perimeter Kpos =
        Measure.hausdorffMeasure 1 (frontier K ∩ Hge u cθ) +
        Measure.hausdorffMeasure 1 (K ∩ Hline u cθ) := by
      rw [perimeter, frontier_inter_Hge hKc.isClosed (unitVec_ne_zero θ) cθ]
      have hadd := measure_union_add_inter (μ := Measure.hausdorffMeasure 1)
        (frontier K ∩ Hge u cθ) hml
      have hinter : (frontier K ∩ Hge u cθ) ∩ (K ∩ Hline u cθ) = frontier K ∩ Hline u cθ := by
        ext x
        simp only [mem_inter_iff, Hge, Hline]
        constructor
        · rintro ⟨⟨hxfr, _⟩, ⟨_, hxeq⟩⟩; exact ⟨hxfr, hxeq⟩
        · rintro ⟨hxfr, hxeq⟩
          rw [hKc.isClosed.frontier_eq] at hxfr
          exact ⟨⟨by rw [hKc.isClosed.frontier_eq]; exact hxfr, hxeq.ge⟩, ⟨hxfr.1, hxeq⟩⟩
      rw [hinter, hnull, add_zero] at hadd
      exact hadd
    have hp2 : perimeter Kneg =
        Measure.hausdorffMeasure 1 (frontier K ∩ Hle u cθ) +
        Measure.hausdorffMeasure 1 (K ∩ Hline u cθ) := by
      rw [perimeter, frontier_inter_Hle hKc.isClosed (unitVec_ne_zero θ) cθ]
      have hadd := measure_union_add_inter (μ := Measure.hausdorffMeasure 1)
        (frontier K ∩ Hle u cθ) hml
      have hinter : (frontier K ∩ Hle u cθ) ∩ (K ∩ Hline u cθ) = frontier K ∩ Hline u cθ := by
        ext x
        simp only [mem_inter_iff, Hle, Hline]
        constructor
        · rintro ⟨⟨hxfr, _⟩, ⟨_, hxeq⟩⟩; exact ⟨hxfr, hxeq⟩
        · rintro ⟨hxfr, hxeq⟩
          rw [hKc.isClosed.frontier_eq] at hxfr
          exact ⟨⟨by rw [hKc.isClosed.frontier_eq]; exact hxfr, hxeq.le⟩, ⟨hxfr.1, hxeq⟩⟩
      rw [hinter, hnull, add_zero] at hadd
      exact hadd
    rw [hp1, hp2, hfr_eq]
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hKc.inter_right (isClosed_Hge u cθ), hKconv.inter (convex_Hge u cθ)⟩
    · exact ⟨hKc.inter_right (isClosed_Hle u cθ), hKconv.inter (convex_Hle u cθ)⟩
  · intro i j hij
    have hdisj : Disjoint (interior Kpos) (interior Kneg) := by
      rw [interior_inter, interior_inter, interior_Hge (unitVec_ne_zero θ),
        interior_Hle (unitVec_ne_zero θ)]
      exact disjoint_left.mpr fun x hx1 hx2 =>
        lt_asymm (show cθ < inner ℝ x u from hx1.2) (show inner ℝ x u < cθ from hx2.2)
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hij
  · ext x
    simp only [mem_iUnion, Fin.exists_fin_two, Q, Matrix.cons_val_zero, Matrix.cons_val_one,
      Kpos, Kneg, mem_inter_iff, Hge, Hle]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases le_total cθ (inner ℝ x u) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Q, hvol_eq]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Q, hper_eq]


/-! ### Section 5: The four solved families -/

private lemma exists_fairPartition_cast {P : Set Plane} {m n : ℕ} (h : m = n)
    (hP : ∃ Q : Fin m → Set Plane, IsFairPartition P m Q) :
    ∃ Q : Fin n → Set Plane, IsFairPartition P n Q := by
  subst h
  exact hP

/-! #### Family 1: `n ≤ 2` (all convex polygons) -/

private lemma fairPartition_le_two (S : Finset Plane)
    (hSint : (interior (convexHull ℝ (S : Set Plane))).Nonempty)
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    ∃ Q : Fin n → Set Plane, IsFairPartition (convexHull ℝ (S : Set Plane)) n Q := by
  have hPc : IsCompact (convexHull ℝ (S : Set Plane)) :=
    S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hPconv : Convex ℝ (convexHull ℝ (S : Set Plane)) := convex_convexHull ℝ (S : Set Plane)
  interval_cases n
  · exact ⟨fun _ => convexHull ℝ (S : Set Plane), fairPartition_one hPc hPconv⟩
  · exact fairPartition_two_of_compact_convex hPc hPconv hSint
      (hausdorffMeasure_frontier_convexHull_lt_top S)

/-! #### Family 2: All parallelograms for every `n ≥ 1` -/

private lemma fairPartition_parallelogram {P : Set Plane} {c u v : Plane}
    (hli : LinearIndependent ℝ ![u, v])
    (hP : P = {p | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ p = c + s • u + t • v})
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ Q : Fin n → Set Plane, IsFairPartition P n Q := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let B : Module.Basis (Fin 2) ℝ Plane :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hB0 : B 0 = u := by simp [B]
  have hB1 : B 1 = v := by simp [B]
  let e : Plane ≃L[ℝ] (Fin 2 → ℝ) := B.equivFun.toContinuousLinearEquiv
  have he_comb : ∀ s t : ℝ, e (s • u + t • v) 0 = s ∧ e (s • u + t • v) 1 = t := fun s t => by
    have hst : s • u + t • v = s • B 0 + t • B 1 := by rw [hB0, hB1]
    constructor
    · change B.equivFun (s • u + t • v) 0 = s
      rw [hst, map_add, map_smul, map_smul]; simp
    · change B.equivFun (s • u + t • v) 1 = t
      rw [hst, map_add, map_smul, map_smul]; simp
  have hu_ne : u ≠ 0 := by
    have h0 : B 0 ≠ 0 := B.ne_zero 0
    rwa [hB0] at h0
  let K : Set Plane :=
    {p | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 / (n : ℝ) ∧ 0 ≤ t ∧ t ≤ 1 ∧ p = c + s • u + t • v}
  have hKc : IsCompact K := by
    have hEq : K = (fun q : ℝ × ℝ => c + q.1 • u + q.2 • v) ''
        (Icc (0 : ℝ) (1 / (n : ℝ)) ×ˢ Icc (0 : ℝ) 1) := by
      ext p
      simp only [K, mem_ofPred_eq, mem_image, mem_prod, mem_Icc, Prod.exists]
      constructor
      · rintro ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
        exact ⟨s, t, ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, rfl⟩
      · rintro ⟨s, t, ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, rfl⟩
        exact ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
    rw [hEq]
    have hcont : Continuous (fun q : ℝ × ℝ => c + q.1 • u + q.2 • v) :=
      (continuous_const.add (continuous_fst.smul continuous_const)).add
        (continuous_snd.smul continuous_const)
    exact (isCompact_Icc.prod isCompact_Icc).image hcont
  have hKconv : Convex ℝ K := by
    rintro p₁ ⟨s₁, t₁, hs₁0, hs₁1, ht₁0, ht₁1, rfl⟩ p₂ ⟨s₂, t₂, hs₂0, hs₂1, ht₂0, ht₂1, rfl⟩
      a b ha hb hab
    refine ⟨a * s₁ + b * s₂, a * t₁ + b * t₂,
      add_nonneg (mul_nonneg ha hs₁0) (mul_nonneg hb hs₂0), ?_,
      add_nonneg (mul_nonneg ha ht₁0) (mul_nonneg hb ht₂0), ?_, ?_⟩
    · calc a * s₁ + b * s₂ ≤ a * (1 / (n : ℝ)) + b * (1 / (n : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hs₁1 ha) (mul_le_mul_of_nonneg_left hs₂1 hb)
        _ = 1 / (n : ℝ) := by rw [← add_mul, hab, one_mul]
    · calc a * t₁ + b * t₂ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left ht₁1 ha) (mul_le_mul_of_nonneg_left ht₂1 hb)
        _ = 1 := by linarith
    · have hc_eq : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
      calc a • (c + s₁ • u + t₁ • v) + b • (c + s₂ • u + t₂ • v)
          = (a • c + b • c) + (a * s₁ + b * s₂) • u + (a * t₁ + b * t₂) • v := by module
        _ = c + (a * s₁ + b * s₂) • u + (a * t₁ + b * t₂) • v := by rw [hc_eq]
  let g : Fin n → (Plane ≃ᵢ Plane) := fun i => IsometryEquiv.vaddConst (((i : ℝ) / (n : ℝ)) • u)
  have hg_img : ∀ i : Fin n, g i '' K =
      {p | ∃ s t : ℝ, (i : ℝ) / (n : ℝ) ≤ s ∧ s ≤ ((i : ℝ) + 1) / (n : ℝ) ∧
        0 ≤ t ∧ t ≤ 1 ∧ p = c + s • u + t • v} := fun i => by
    ext p
    simp only [g, mem_image, IsometryEquiv.vaddConst_apply, vadd_eq_add, K, mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩, rfl⟩
      refine ⟨s + (i : ℝ) / (n : ℝ), t, by linarith, ?_, ht0, ht1, ?_⟩
      · have : 1 / (n : ℝ) + (i : ℝ) / (n : ℝ) = ((i : ℝ) + 1) / (n : ℝ) := by ring
        linarith
      · module
    · rintro ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
      refine ⟨c + (s - (i : ℝ) / (n : ℝ)) • u + t • v,
        ⟨s - (i : ℝ) / (n : ℝ), t, by linarith, ?_, ht0, ht1, rfl⟩, ?_⟩
      · have : ((i : ℝ) + 1) / (n : ℝ) - (i : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by ring
        linarith
      · module
  have hunion : (⋃ i : Fin n, g i '' K) = P := by
    rw [hP]
    ext p
    simp only [mem_iUnion, hg_img, mem_ofPred_eq]
    constructor
    · rintro ⟨i, s, t, hs0, hs1, ht0, ht1, rfl⟩
      have hi0 : (0 : ℝ) ≤ (i : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have hi1 : ((i : ℝ) + 1) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        exact_mod_cast (Nat.succ_le_of_lt i.isLt)
      exact ⟨s, t, le_trans hi0 hs0, le_trans hs1 hi1, ht0, ht1, rfl⟩
    · rintro ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
      by_cases hs_eq : s = 1
      · refine ⟨⟨n - 1, by omega⟩, s, t, ?_, ?_, ht0, ht1, rfl⟩
        · rw [hs_eq, div_le_one hn_pos]
          exact_mod_cast Nat.sub_le n 1
        · have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
            have : (n - 1) + 1 = n := Nat.sub_add_cancel hn
            exact_mod_cast this
          rw [hs_eq]
          simp only [hn1, div_self hn_pos.ne', le_refl]
      · have hs_lt : s < 1 := lt_of_le_of_ne hs1 hs_eq
        have hsn0 : 0 ≤ s * (n : ℝ) := mul_nonneg hs0 hn_pos.le
        have hsn_lt : s * (n : ℝ) < (n : ℝ) := by nlinarith
        let k : ℕ := ⌊s * (n : ℝ)⌋₊
        have hk_lt : k < n := (Nat.floor_lt hsn0).mpr hsn_lt
        have hk_le : (k : ℝ) ≤ s * (n : ℝ) := Nat.floor_le hsn0
        have hk_gt : s * (n : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one (s * (n : ℝ))
        refine ⟨⟨k, hk_lt⟩, s, t, ?_, ?_, ht0, ht1, rfl⟩
        · exact (div_le_iff₀ hn_pos).mpr hk_le
        · exact (le_div_iff₀ hn_pos).mpr hk_gt.le
  have hint_bounds : ∀ (i : Fin n) (x : Plane), x ∈ interior (g i '' K) →
      (i : ℝ) / (n : ℝ) < e (x - c) 0 ∧ e (x - c) 0 < ((i : ℝ) + 1) / (n : ℝ) := by
    intro i x hx
    have hxmem : x ∈ g i '' K := interior_subset hx
    rw [hg_img] at hxmem
    rcases hxmem with ⟨s, t, _, _, _, _, hx_eq⟩
    have hxc : x - c = s • u + t • v := by rw [hx_eq]; abel
    have hes : e (x - c) 0 = s := by rw [hxc]; exact (he_comb s t).1
    rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨r, hr, hball⟩
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let δ : ℝ := r / (2 * ‖u‖)
    have hδ_pos : 0 < δ := by positivity
    have hmem_add : x + δ • u ∈ g i '' K := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ_pos.le]
      calc δ * ‖u‖ = r / 2 := by simp only [δ]; field_simp [hunorm.ne']
        _ < r := by linarith
    have hmem_sub : x - δ • u ∈ g i '' K := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hδ_pos.le]
      calc δ * ‖u‖ = r / 2 := by simp only [δ]; field_simp [hunorm.ne']
        _ < r := by linarith
    rw [hg_img] at hmem_add hmem_sub
    rcases hmem_add with ⟨s₁, t₁, _, hs₁_le, _, _, h1_eq⟩
    rcases hmem_sub with ⟨s₂, t₂, hs₂_ge, _, _, _, h2_eq⟩
    have hs₁_eq : s₁ = s + δ := by
      have h1c : s₁ • u + t₁ • v = (s + δ) • u + t • v := by
        calc s₁ • u + t₁ • v = (c + s₁ • u + t₁ • v) - c := by abel
          _ = (x + δ • u) - c := by rw [← h1_eq]
          _ = (x - c) + δ • u := by abel
          _ = (s • u + t • v) + δ • u := by rw [hxc]
          _ = (s + δ) • u + t • v := by module
      have := congrArg (fun w => e w 0) h1c
      rw [(he_comb s₁ t₁).1, (he_comb (s + δ) t).1] at this
      exact this
    have hs₂_eq : s₂ = s - δ := by
      have h2c : s₂ • u + t₂ • v = (s - δ) • u + t • v := by
        calc s₂ • u + t₂ • v = (c + s₂ • u + t₂ • v) - c := by abel
          _ = (x - δ • u) - c := by rw [← h2_eq]
          _ = (x - c) - δ • u := by abel
          _ = (s • u + t • v) - δ • u := by rw [hxc]
          _ = (s - δ) • u + t • v := by module
      have := congrArg (fun w => e w 0) h2c
      rw [(he_comb s₂ t₂).1, (he_comb (s - δ) t).1] at this
      exact this
    rw [hes]
    exact ⟨by linarith, by linarith⟩
  have hdisj : ∀ i j : Fin n, i ≠ j →
      Disjoint (interior (g i '' K)) (interior (g j '' K)) := by
    intro i j hij
    refine disjoint_left.mpr fun x hxi hxj => ?_
    rcases hint_bounds i x hxi with ⟨hi1, hi2⟩
    rcases hint_bounds j x hxj with ⟨hj1, hj2⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle : ((i : ℝ) + 1) / (n : ℝ) ≤ (j : ℝ) / (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ hn_pos.le
        exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · have hle : ((j : ℝ) + 1) / (n : ℝ) ≤ (i : ℝ) / (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ hn_pos.le
        exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
  exact exists_fairPartition_cast (Nat.mul_one n)
    (fairPartition_of_isometry_tiling g
      (fun i A => volume_image_vaddConst _ A)
      (fun i A hA => convex_image_vaddConst _ hA)
      hunion hdisj (fairPartition_one hKc hKconv))

/-! #### Family 3 & 4 shared geometry: polar coordinates, rotation center, and angular wedges -/

private lemma exists_polar {v : Plane} (hv : v ≠ 0) :
    ∃ β ∈ Ico (0 : ℝ) (2 * Real.pi), v = ‖v‖ • unitVec β := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hz_sq : ‖z‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_plane]
    ring
  have hz_norm : ‖z‖ = ‖v‖ := by
    nlinarith [norm_nonneg z, norm_nonneg v]
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hz_ne : z ≠ 0 := by
    intro h
    apply hvn
    rw [← hz_norm, h, norm_zero]
  have hcos : Real.cos z.arg = v 0 / ‖v‖ := by
    rw [Complex.cos_arg hz_ne, hz_norm]
  have hsin : Real.sin z.arg = v 1 / ‖v‖ := by
    rw [Complex.sin_arg, hz_norm]
  have hv_eq : v = ‖v‖ • unitVec z.arg := by
    apply ext_plane
    · simp only [PiLp.smul_apply, smul_eq_mul, unitVec_zero_coord, hcos]
      field_simp [hvn]
    · simp only [PiLp.smul_apply, smul_eq_mul, unitVec_one_coord, hsin]
      field_simp [hvn]
  by_cases h0 : 0 ≤ z.arg
  · exact ⟨z.arg, ⟨h0, lt_of_le_of_lt (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩, hv_eq⟩
  · refine ⟨z.arg + 2 * Real.pi,
      ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
    calc v = ‖v‖ • unitVec z.arg := hv_eq
      _ = ‖v‖ • unitVec (z.arg + 2 * Real.pi) := by
          congr 1
          apply ext_plane
          · simp [unitVec, Real.cos_add_two_pi]
          · simp [unitVec, Real.sin_add_two_pi]

private lemma rotFun_unitVec (α φ : ℝ) : rotFun α (unitVec φ) = unitVec (φ + α) := by
  apply ext_plane
  · simp only [rotFun_zero_coord, unitVec_zero_coord, unitVec_one_coord, Real.cos_add]
    ring
  · simp only [rotFun_one_coord, unitVec_zero_coord, unitVec_one_coord, Real.sin_add]
    ring

private lemma rotFun_fix_eq_zero {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi)
    {w : Plane} (hw : rotFun θ w = w) : w = 0 := by
  have h0 : Real.cos θ * w 0 - Real.sin θ * w 1 = w 0 := by
    have := congrArg (fun p : Plane => p 0) hw
    simpa [rotFun_zero_coord] using this
  have h1 : Real.sin θ * w 0 + Real.cos θ * w 1 = w 1 := by
    have := congrArg (fun p : Plane => p 1) hw
    simpa [rotFun_one_coord] using this
  have hcos_lt : Real.cos θ < 1 := by
    have := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ0.le, hθpi⟩ hθ0
    simpa using this
  have hsq_eq : 2 * (1 - Real.cos θ) * ((w 0) ^ 2 + (w 1) ^ 2) = 0 := by
    have hcs := Real.cos_sq_add_sin_sq θ
    have ha : (Real.cos θ - 1) * w 0 - Real.sin θ * w 1 = 0 := by linarith
    have hb : Real.sin θ * w 0 + (Real.cos θ - 1) * w 1 = 0 := by linarith
    have hsum : ((Real.cos θ - 1) * w 0 - Real.sin θ * w 1) ^ 2 +
        (Real.sin θ * w 0 + (Real.cos θ - 1) * w 1) ^ 2 = 0 := by rw [ha, hb]; ring
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hpos : 0 < 2 * (1 - Real.cos θ) := by linarith
  have hw01 : (w 0) ^ 2 + (w 1) ^ 2 = 0 := by nlinarith
  have hw0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  exact ext_plane hw0 hw1

private lemma rotAff_iterate_image_eq {P : Set Plane} {c : Plane} {θ : ℝ}
    (hrot : rotAff c θ '' P = P) (k : ℕ) :
    rotAff c ((k : ℝ) * θ) '' P = P := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    have : (rotAff c 0 : Plane → Plane) = id := funext (rotAff_zero_angle c)
    rw [this, image_id]
  | succ k ih =>
    have hcomp : (rotAff c (((k + 1 : ℕ) : ℝ) * θ) : Plane → Plane) =
        (rotAff c θ) ∘ (rotAff c ((k : ℝ) * θ)) := by
      funext x
      simp only [Function.comp_apply, rotAff_add_angle]
      have hangle : (((k + 1 : ℕ) : ℝ) * θ) = θ + (k : ℝ) * θ := by push_cast; ring
      rw [hangle]
    rw [hcomp, image_comp, ih, hrot]

private lemma center_mem_interior_of_rot {P : Set Plane} (hPconv : Convex ℝ P)
    (hPint : (interior P).Nonempty) {m : ℕ} (hm : 2 ≤ m) {c : Plane}
    (hrot : rotAff c (2 * Real.pi / (m : ℝ)) '' P = P) :
    c ∈ interior P := by
  set θ : ℝ := 2 * Real.pi / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases hPint with ⟨p₀, hp₀⟩
  have hmem_k : ∀ k : Fin m, rotAff c ((k : ℝ) * θ) p₀ ∈ interior P := by
    intro k
    have himg : (rotAff c ((k : ℝ) * θ) : Plane → Plane) '' interior P = interior P := by
      have hi := (rotAff c ((k : ℝ) * θ)).toHomeomorph.image_interior P
      change (rotAff c ((k : ℝ) * θ) : Plane → Plane) '' interior P =
        interior ((rotAff c ((k : ℝ) * θ) : Plane → Plane) '' P) at hi
      rw [hi, rotAff_iterate_image_eq hrot k.val]
    rw [← himg]
    exact mem_image_of_mem _ hp₀
  have hsum_zero : ∑ k : Fin m, rotFun ((k : ℝ) * θ) (p₀ - c) = 0 := by
    set w : Plane := ∑ k : Fin m, rotFun ((k : ℝ) * θ) (p₀ - c)
    have hfix : rotFun θ w = w := by
      change rotLin θ w = w
      rw [map_sum]
      have hterm : ∀ k : Fin m, rotLin θ (rotFun ((k : ℝ) * θ) (p₀ - c)) =
          rotFun (((k : ℝ) + 1) * θ) (p₀ - c) := fun k => by
        change rotFun θ (rotFun ((k : ℝ) * θ) (p₀ - c)) = _
        rw [rotFun_add_angle]
        congr 1
        ring
      simp_rw [hterm]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have h1 : ∑ k : Fin (m' + 1), rotFun (((k : ℝ) + 1) * θ) (p₀ - c) =
          (∑ j : Fin m', rotFun (((j : ℝ) + 1) * θ) (p₀ - c)) +
          rotFun ((((m' : ℕ) : ℝ) + 1) * θ) (p₀ - c) := by
        rw [Fin.sum_univ_castSucc]
        simp
      have h2 : w = rotFun (0 * θ) (p₀ - c) +
          ∑ j : Fin m', rotFun (((j : ℝ) + 1) * θ) (p₀ - c) := by
        simp only [w]
        rw [Fin.sum_univ_succ]
        simp [Nat.cast_add, Nat.cast_one]
      have h2pi : ((((m' : ℕ) : ℝ) + 1) * θ) = 2 * Real.pi := by
        have hm' : (((m' : ℕ) : ℝ) + 1) = ((m' + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hm']
        simp only [θ]
        field_simp [hm_pos.ne']
      rw [h1, h2, h2pi, zero_mul, rotFun_two_pi, rotFun_zero_angle, add_comm]
    have hθ0 : 0 < θ := div_pos (by linarith [Real.pi_pos]) hm_pos
    have hθpi : θ ≤ Real.pi := by
      rw [div_le_iff₀ hm_pos]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith [Real.pi_pos]
    exact rotFun_fix_eq_zero hθ0 hθpi hfix
  have hw_sum : ∑ _k : Fin m, (1 / (m : ℝ)) = 1 := by
    simp [hm_pos.ne']
  have hcm := hPconv.interior.centerMass_mem (t := Finset.univ)
    (w := fun _ : Fin m => (1 / (m : ℝ)))
    (z := fun k : Fin m => rotAff c ((k : ℝ) * θ) p₀)
    (fun _ _ => by positivity) (by rw [hw_sum]; norm_num)
    (fun k _ => hmem_k k)
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum] at hcm
  have hcm_eq : ∑ k : Fin m, (1 / (m : ℝ)) • rotAff c ((k : ℝ) * θ) p₀ = c := by
    simp_rw [rotAff_apply, smul_add, Finset.sum_add_distrib, ← Finset.smul_sum, hsum_zero,
      smul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have : (1 / (m : ℝ)) * (m : ℝ) = 1 := by field_simp [hm_pos.ne']
    rw [this, one_smul]
  rwa [hcm_eq] at hcm

private noncomputable def Wedge (c : Plane) (θ : ℝ) : Set Plane :=
  Hge (unitVec (Real.pi / 2)) (inner ℝ c (unitVec (Real.pi / 2))) ∩
  Hge (unitVec (θ - Real.pi / 2)) (inner ℝ c (unitVec (θ - Real.pi / 2)))

private lemma isClosed_Wedge (c : Plane) (θ : ℝ) : IsClosed (Wedge c θ) :=
  (isClosed_Hge _ _).inter (isClosed_Hge _ _)

private lemma convex_Wedge (c : Plane) (θ : ℝ) : Convex ℝ (Wedge c θ) :=
  (convex_Hge _ _).inter (convex_Hge _ _)

private lemma mem_Wedge_iff (c : Plane) (θ : ℝ) (x : Plane) :
    x ∈ Wedge c θ ↔
      0 ≤ (x - c) 1 ∧ 0 ≤ Real.sin θ * (x - c) 0 - Real.cos θ * (x - c) 1 := by
  have h1 : inner ℝ x (unitVec (Real.pi / 2)) - inner ℝ c (unitVec (Real.pi / 2)) = (x - c) 1 := by
    rw [← inner_sub_left, inner_plane, unitVec_zero_coord, unitVec_one_coord,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have h2 : inner ℝ x (unitVec (θ - Real.pi / 2)) - inner ℝ c (unitVec (θ - Real.pi / 2)) =
      Real.sin θ * (x - c) 0 - Real.cos θ * (x - c) 1 := by
    rw [← inner_sub_left, inner_plane, unitVec_zero_coord, unitVec_one_coord,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    ring
  simp only [Wedge, mem_inter_iff, Hge, mem_ofPred_eq]
  constructor
  · rintro ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩

private lemma mem_interior_Wedge_iff (c : Plane) (θ : ℝ) (x : Plane) :
    x ∈ interior (Wedge c θ) ↔
      0 < (x - c) 1 ∧ 0 < Real.sin θ * (x - c) 0 - Real.cos θ * (x - c) 1 := by
  have h1 : inner ℝ x (unitVec (Real.pi / 2)) - inner ℝ c (unitVec (Real.pi / 2)) = (x - c) 1 := by
    rw [← inner_sub_left, inner_plane, unitVec_zero_coord, unitVec_one_coord,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have h2 : inner ℝ x (unitVec (θ - Real.pi / 2)) - inner ℝ c (unitVec (θ - Real.pi / 2)) =
      Real.sin θ * (x - c) 0 - Real.cos θ * (x - c) 1 := by
    rw [← inner_sub_left, inner_plane, unitVec_zero_coord, unitVec_one_coord,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    ring
  simp only [Wedge, interior_inter, interior_Hge (unitVec_ne_zero _), mem_inter_iff, Hgt,
    mem_ofPred_eq]
  constructor
  · rintro ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩

private lemma add_smul_unitVec_mem_Wedge_iff (c : Plane) (θ φ : ℝ) {r : ℝ} (hr : 0 < r) :
    c + r • unitVec φ ∈ Wedge c θ ↔ 0 ≤ Real.sin φ ∧ 0 ≤ Real.sin (θ - φ) := by
  rw [mem_Wedge_iff]
  have h0 : (c + r • unitVec φ - c) 0 = r * Real.cos φ := by
    simp [add_sub_cancel_left, PiLp.smul_apply, unitVec_zero_coord]
  have h1 : (c + r • unitVec φ - c) 1 = r * Real.sin φ := by
    simp [add_sub_cancel_left, PiLp.smul_apply, unitVec_one_coord]
  rw [h0, h1]
  have hsin : Real.sin θ * (r * Real.cos φ) - Real.cos θ * (r * Real.sin φ) =
      r * Real.sin (θ - φ) := by
    rw [Real.sin_sub]
    ring
  rw [hsin]
  exact ⟨fun ⟨ha, hb⟩ => ⟨nonneg_of_mul_nonneg_right ha hr, nonneg_of_mul_nonneg_right hb hr⟩,
    fun ⟨ha, hb⟩ => ⟨mul_nonneg hr.le ha, mul_nonneg hr.le hb⟩⟩

private lemma add_smul_unitVec_mem_interior_Wedge_iff (c : Plane) (θ φ : ℝ) {r : ℝ} (hr : 0 < r) :
    c + r • unitVec φ ∈ interior (Wedge c θ) ↔ 0 < Real.sin φ ∧ 0 < Real.sin (θ - φ) := by
  rw [mem_interior_Wedge_iff]
  have h0 : (c + r • unitVec φ - c) 0 = r * Real.cos φ := by
    simp [add_sub_cancel_left, PiLp.smul_apply, unitVec_zero_coord]
  have h1 : (c + r • unitVec φ - c) 1 = r * Real.sin φ := by
    simp [add_sub_cancel_left, PiLp.smul_apply, unitVec_one_coord]
  rw [h0, h1]
  have hsin : Real.sin θ * (r * Real.cos φ) - Real.cos θ * (r * Real.sin φ) =
      r * Real.sin (θ - φ) := by
    rw [Real.sin_sub]
    ring
  rw [hsin]
  exact ⟨fun ⟨ha, hb⟩ => ⟨pos_of_mul_pos_right ha hr.le, pos_of_mul_pos_right hb hr.le⟩,
    fun ⟨ha, hb⟩ => ⟨mul_pos hr ha, mul_pos hr hb⟩⟩

private lemma sin_pos_and_sin_sub_pos {θ ψ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (h1 : 0 < Real.sin ψ) (h2 : 0 < Real.sin (θ - ψ)) :
    ∃ q : ℤ, (q : ℝ) * (2 * Real.pi) < ψ ∧ ψ < (q : ℝ) * (2 * Real.pi) + θ := by
  have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  let q : ℤ := ⌊ψ / (2 * Real.pi)⌋
  let ψ' : ℝ := ψ - (q : ℝ) * (2 * Real.pi)
  have hq_le : (q : ℝ) ≤ ψ / (2 * Real.pi) := Int.floor_le _
  have hq_gt : ψ / (2 * Real.pi) < (q : ℝ) + 1 := Int.lt_floor_add_one _
  have hψ'0 : 0 ≤ ψ' := by
    have := (le_div_iff₀ h2pi).mp hq_le
    linarith
  have hψ'2pi : ψ' < 2 * Real.pi := by
    have := (div_lt_iff₀ h2pi).mp hq_gt
    linarith
  have hsin1 : Real.sin ψ' = Real.sin ψ := by
    have h : ψ = ψ' + (q : ℝ) * (2 * Real.pi) := by simp only [ψ']; ring
    rw [h, Real.sin_add_int_mul_two_pi]
  have hsin2 : Real.sin (θ - ψ') = Real.sin (θ - ψ) := by
    have h : θ - ψ' = (θ - ψ) + (q : ℝ) * (2 * Real.pi) := by simp only [ψ']; ring
    rw [h, Real.sin_add_int_mul_two_pi]
  have hψ'_pos : 0 < ψ' := by
    rcases lt_or_eq_of_le hψ'0 with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq, Real.sin_zero] at hsin1
      linarith
  have hψ'_lt_pi : ψ' < Real.pi := by
    by_contra hge
    have hle : Real.pi ≤ ψ' := not_lt.mp hge
    have hs : 0 ≤ Real.sin (ψ' - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hneg : Real.sin ψ' = -Real.sin (ψ' - Real.pi) := by
      rw [Real.sin_sub_pi]; ring
    linarith
  have hψ'_lt_θ : ψ' < θ := by
    by_contra hge
    have hle : θ ≤ ψ' := not_lt.mp hge
    have hs : 0 ≤ Real.sin (ψ' - θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hneg : Real.sin (θ - ψ') = -Real.sin (ψ' - θ) := by
      rw [← Real.sin_neg]; congr 1; ring
    linarith
  exact ⟨q, by linarith, by linarith⟩

private lemma iUnion_rotAff_Wedge {k : ℕ} (hk : 3 ≤ k) (c : Plane) :
    (⋃ j : Fin k, rotAff c ((j : ℝ) * (2 * Real.pi / (k : ℝ))) ''
      Wedge c (2 * Real.pi / (k : ℝ))) = univ := by
  set θ : ℝ := 2 * Real.pi / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < θ := div_pos (by linarith [Real.pi_pos]) hk_pos
  have hθ_lt_pi : θ < Real.pi := by
    rw [div_lt_iff₀ hk_pos]
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  ext x
  simp only [mem_iUnion, mem_image, mem_univ, iff_true]
  by_cases hxc : x = c
  · refine ⟨⟨0, by omega⟩, c, ?_, by rw [hxc]; simp [rotAff_zero_angle]⟩
    rw [mem_Wedge_iff]; simp
  · have hv : x - c ≠ 0 := sub_ne_zero.mpr hxc
    rcases exists_polar hv with ⟨β, ⟨hβ0, hβ2pi⟩, hv_eq⟩
    have hq0 : 0 ≤ β / θ := div_nonneg hβ0 hθ_pos.le
    have hq_lt : β / θ < (k : ℝ) := by
      rw [div_lt_iff₀ hθ_pos]
      have hkθ : (k : ℝ) * θ = 2 * Real.pi := by simp only [θ]; field_simp [hk_pos.ne']
      linarith
    let j : ℕ := ⌊β / θ⌋₊
    have hj_lt : j < k := (Nat.floor_lt hq0).mpr hq_lt
    have hj_le : (j : ℝ) ≤ β / θ := Nat.floor_le hq0
    have hj_gt : β / θ < (j : ℝ) + 1 := Nat.lt_floor_add_one (β / θ)
    have hφ0 : 0 ≤ β - (j : ℝ) * θ := by
      have := (le_div_iff₀ hθ_pos).mp hj_le
      linarith
    have hφ_lt : β - (j : ℝ) * θ < θ := by
      have := (div_lt_iff₀ hθ_pos).mp hj_gt
      linarith
    let y : Plane := c + ‖x - c‖ • unitVec (β - (j : ℝ) * θ)
    refine ⟨⟨j, hj_lt⟩, y, ?_, ?_⟩
    · rw [add_smul_unitVec_mem_Wedge_iff c θ (β - (j : ℝ) * θ) (norm_pos_iff.mpr hv)]
      exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith),
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)⟩
    · simp only [y, rotAff_apply, add_sub_cancel_left]
      have hlin : rotFun ((j : ℝ) * θ) (‖x - c‖ • unitVec (β - (j : ℝ) * θ)) =
          ‖x - c‖ • rotFun ((j : ℝ) * θ) (unitVec (β - (j : ℝ) * θ)) :=
        (rotLin ((j : ℝ) * θ)).map_smul ‖x - c‖ (unitVec (β - (j : ℝ) * θ))
      rw [hlin, rotFun_unitVec, sub_add_cancel, ← hv_eq, add_sub_cancel]

private lemma disjoint_interior_rotAff_Wedge {k : ℕ} (hk : 3 ≤ k) (c : Plane)
    {i j : Fin k} (hij : i ≠ j) :
    Disjoint
      (interior (rotAff c ((i : ℝ) * (2 * Real.pi / (k : ℝ))) '' Wedge c (2 * Real.pi / (k : ℝ))))
      (interior (rotAff c ((j : ℝ) * (2 * Real.pi / (k : ℝ))) '' Wedge c (2 * Real.pi / (k : ℝ)))) := by
  set θ : ℝ := 2 * Real.pi / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < θ := div_pos (by linarith [Real.pi_pos]) hk_pos
  have hθ_lt_pi : θ < Real.pi := by
    rw [div_lt_iff₀ hk_pos]
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  refine disjoint_left.mpr fun x hxi hxj => ?_
  have hpull : ∀ (idx : Fin k),
      x ∈ interior (rotAff c ((idx : ℝ) * θ) '' Wedge c θ) →
      rotAff c (-((idx : ℝ) * θ)) x ∈ interior (Wedge c θ) := by
    intro idx hx
    have hi := (rotAff c ((idx : ℝ) * θ)).toHomeomorph.image_interior (Wedge c θ)
    change (rotAff c ((idx : ℝ) * θ) : Plane → Plane) '' interior (Wedge c θ) =
      interior ((rotAff c ((idx : ℝ) * θ) : Plane → Plane) '' Wedge c θ) at hi
    rw [← hi] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [rotAff_add_angle, neg_add_cancel, rotAff_zero_angle]
    exact hy
  have hxi' := hpull i hxi
  have hxj' := hpull j hxj
  have hxc : x ≠ c := by
    intro heq
    rw [heq] at hxi'
    have hfix : rotAff c (-((i : ℝ) * θ)) c = c := by
      simp [rotAff_apply, show rotFun (-((i : ℝ) * θ)) 0 = 0 from (rotLin _).map_zero]
    rw [hfix, mem_interior_Wedge_iff] at hxi'
    simp at hxi'
  have hv : x - c ≠ 0 := sub_ne_zero.mpr hxc
  rcases exists_polar hv with ⟨β, _, hv_eq⟩
  have hrot_x : ∀ (idx : Fin k),
      rotAff c (-((idx : ℝ) * θ)) x = c + ‖x - c‖ • unitVec (β - (idx : ℝ) * θ) := fun idx => by
    have hlin : rotFun (-((idx : ℝ) * θ)) (‖x - c‖ • unitVec β) =
        ‖x - c‖ • rotFun (-((idx : ℝ) * θ)) (unitVec β) :=
      (rotLin _).map_smul _ _
    calc rotAff c (-((idx : ℝ) * θ)) x
        = c + rotFun (-((idx : ℝ) * θ)) (x - c) := rotAff_apply _ _ _
      _ = c + rotFun (-((idx : ℝ) * θ)) (‖x - c‖ • unitVec β) := congrArg (fun v => c + rotFun (-((idx : ℝ) * θ)) v) hv_eq
      _ = c + ‖x - c‖ • unitVec (β + -((idx : ℝ) * θ)) := by rw [hlin, rotFun_unitVec]
      _ = c + ‖x - c‖ • unitVec (β - (idx : ℝ) * θ) := by rw [← sub_eq_add_neg]
  rw [hrot_x i, add_smul_unitVec_mem_interior_Wedge_iff c θ _ (norm_pos_iff.mpr hv)] at hxi'
  rw [hrot_x j, add_smul_unitVec_mem_interior_Wedge_iff c θ _ (norm_pos_iff.mpr hv)] at hxj'
  rcases sin_pos_and_sin_sub_pos hθ_pos hθ_lt_pi hxi'.1 hxi'.2 with ⟨q₁, hq₁1, hq₁2⟩
  rcases sin_pos_and_sin_sub_pos hθ_pos hθ_lt_pi hxj'.1 hxj'.2 with ⟨q₂, hq₂1, hq₂2⟩
  have h2pi_eq : (2 * Real.pi) = (k : ℝ) * θ := by simp only [θ]; field_simp [hk_pos.ne']
  have hdiff_lo : ((q₁ - q₂ : ℤ) : ℝ) * (k : ℝ) * θ - θ < ((j : ℝ) - (i : ℝ)) * θ := by
    push_cast
    rw [mul_assoc, ← h2pi_eq]
    linarith
  have hdiff_hi : ((j : ℝ) - (i : ℝ)) * θ < ((q₁ - q₂ : ℤ) : ℝ) * (k : ℝ) * θ + θ := by
    push_cast
    rw [mul_assoc, ← h2pi_eq]
    linarith
  have hreal_lo : (((q₁ - q₂) * (k : ℤ) - 1 : ℤ) : ℝ) < (((j : ℤ) - (i : ℤ) : ℤ) : ℝ) := by
    push_cast
    nlinarith
  have hreal_hi : (((j : ℤ) - (i : ℤ) : ℤ) : ℝ) < (((q₁ - q₂) * (k : ℤ) + 1 : ℤ) : ℝ) := by
    push_cast
    nlinarith
  have hint_lo : (q₁ - q₂) * (k : ℤ) - 1 < (j : ℤ) - (i : ℤ) := Int.cast_lt.mp hreal_lo
  have hint_hi : (j : ℤ) - (i : ℤ) < (q₁ - q₂) * (k : ℤ) + 1 := Int.cast_lt.mp hreal_hi
  have hEq : (j : ℤ) - (i : ℤ) = (q₁ - q₂) * (k : ℤ) := by omega
  have hne : (j : ℤ) - (i : ℤ) ≠ 0 := by
    intro h0
    apply hij
    apply Fin.ext
    omega
  have hi_lt : (i : ℤ) < (k : ℤ) := by exact_mod_cast i.isLt
  have hj_lt : (j : ℤ) < (k : ℤ) := by exact_mod_cast j.isLt
  have hq_ne : q₁ - q₂ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hEq
    exact hne hEq
  rcases lt_or_gt_of_ne hq_ne with hneg | hpos
  · have : (q₁ - q₂) * (k : ℤ) ≤ -(k : ℤ) := by nlinarith
    omega
  · have : (k : ℤ) ≤ (q₁ - q₂) * (k : ℤ) := by nlinarith
    omega

private lemma nonempty_interior_inter_Wedge {P : Set Plane} {c : Plane} (hc : c ∈ interior P)
    {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    (interior (P ∩ Wedge c θ)).Nonempty := by
  rcases Metric.isOpen_iff.mp isOpen_interior c hc with ⟨r, hr, hball⟩
  let x : Plane := c + (r / 2) • unitVec (θ / 2)
  refine ⟨x, ?_⟩
  rw [interior_inter]
  refine ⟨hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have : x - c = (r / 2) • unitVec (θ / 2) := by simp [x]
    rw [this, norm_smul, unitVec_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  · rw [add_smul_unitVec_mem_interior_Wedge_iff c θ (θ / 2) (half_pos hr)]
    have hsin : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (half_pos hθ0) (by linarith)
    have hsub : θ - θ / 2 = θ / 2 := by ring
    rw [hsub]
    exact ⟨hsin, hsin⟩

private lemma hausdorffMeasure_frontier_inter_Wedge_lt_top {P : Set Plane} (hPc : IsCompact P)
    (hPper : Measure.hausdorffMeasure 1 (frontier P) < ⊤) (c : Plane) (θ : ℝ) :
    Measure.hausdorffMeasure 1 (frontier (P ∩ Wedge c θ)) < ⊤ := by
  have hEq : P ∩ Wedge c θ =
      (P ∩ Hge (unitVec (Real.pi / 2)) (inner ℝ c (unitVec (Real.pi / 2)))) ∩
        Hge (unitVec (θ - Real.pi / 2)) (inner ℝ c (unitVec (θ - Real.pi / 2))) := by
    simp only [Wedge, inter_assoc]
  rw [hEq]
  have h1c : IsCompact (P ∩ Hge (unitVec (Real.pi / 2)) (inner ℝ c (unitVec (Real.pi / 2)))) :=
    hPc.inter_right (isClosed_Hge _ _)
  have h1p := hausdorffMeasure_frontier_inter_Hge_lt_top hPc hPper (unitVec_norm (Real.pi / 2))
    (inner ℝ c (unitVec (Real.pi / 2)))
  exact hausdorffMeasure_frontier_inter_Hge_lt_top h1c h1p (unitVec_norm (θ - Real.pi / 2))
    (inner ℝ c (unitVec (θ - Real.pi / 2)))

/-! #### Family 3: `m`-fold rotationally symmetric polygons (`m ≥ 2`, `n = m` or `n = 2 * m`) -/

private lemma fairPartition_rotational {P : Set Plane} (hPc : IsCompact P)
    (hPconv : Convex ℝ P) (hPint : (interior P).Nonempty)
    (hPper : Measure.hausdorffMeasure 1 (frontier P) < ⊤)
    {m n : ℕ} (hm : 2 ≤ m) (hmn : n = m ∨ n = 2 * m) {c : Plane}
    (hrot : rotAff c (2 * Real.pi / (m : ℝ)) '' P = P) :
    ∃ Q : Fin n → Set Plane, IsFairPartition P n Q := by
  have hc_int : c ∈ interior P := center_mem_interior_of_rot hPconv hPint hm hrot
  by_cases hm2 : m = 2
  · subst hm2
    rcases hmn with rfl | rfl
    · exact fairPartition_two_of_compact_convex hPc hPconv hPint hPper
    · set u := unitVec (Real.pi / 2)
      let K : Set Plane := P ∩ Hge u (inner ℝ c u)
      have hKc : IsCompact K := hPc.inter_right (isClosed_Hge _ _)
      have hKconv : Convex ℝ K := hPconv.inter (convex_Hge _ _)
      have hKper : Measure.hausdorffMeasure 1 (frontier K) < ⊤ :=
        hausdorffMeasure_frontier_inter_Hge_lt_top hPc hPper (unitVec_norm _) _
      have hKint : (interior K).Nonempty := by
        rcases Metric.isOpen_iff.mp isOpen_interior c hc_int with ⟨r, hr, hball⟩
        refine ⟨c + (r / 2) • u, ?_⟩
        rw [interior_inter, interior_Hge (unitVec_ne_zero _)]
        refine ⟨hball ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, unitVec_norm,
            mul_one, Real.norm_of_nonneg (by positivity)]
          linarith
        · show inner ℝ c u < inner ℝ (c + (r / 2) • u) u
          rw [inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
            unitVec_norm]
          linarith
      have hrot_pi : rotAff c Real.pi '' P = P := by
        have : (2 * Real.pi / ((2 : ℕ) : ℝ)) = Real.pi := by push_cast; ring
        rwa [this] at hrot
      have hrot_apply_pi : ∀ x : Plane, rotAff c Real.pi x = c - (x - c) := fun x => by
        rw [rotAff_apply]
        apply ext_plane
        · simp [rotFun_zero_coord, Real.cos_pi, Real.sin_pi]; ring
        · simp [rotFun_one_coord, Real.cos_pi, Real.sin_pi]; ring
      let g : Fin 2 → (Plane ≃ᵢ Plane) := fun i =>
        if i.val = 0 then rotAff c 0 else rotAff c Real.pi
      have hg0 : g 0 '' K = K := by
        have : (g 0 : Plane → Plane) = id := funext (rotAff_zero_angle c)
        rw [this, image_id]
      have hg1 : g 1 '' K = P ∩ Hle u (inner ℝ c u) := by
        have hg1_eq : (g 1 : Plane → Plane) = rotAff c Real.pi := rfl
        rw [hg1_eq]
        ext x
        simp only [K, mem_image, mem_inter_iff, Hge, Hle, mem_ofPred_eq]
        constructor
        · rintro ⟨y, ⟨hyP, hyge⟩, rfl⟩
          refine ⟨by rw [← hrot_pi]; exact mem_image_of_mem _ hyP, ?_⟩
          rw [hrot_apply_pi, inner_sub_left, inner_sub_left]
          linarith
        · rintro ⟨hxP, hxle⟩
          refine ⟨rotAff c Real.pi x, ⟨by rw [← hrot_pi]; exact mem_image_of_mem _ hxP, ?_⟩, ?_⟩
          · rw [hrot_apply_pi, inner_sub_left, inner_sub_left]
            linarith
          · rw [rotAff_add_angle, show Real.pi + Real.pi = 2 * Real.pi by ring,
              rotAff_apply, rotFun_two_pi, add_sub_cancel]
      have hunion : (⋃ i : Fin 2, g i '' K) = P := by
        ext x
        rw [mem_iUnion, Fin.exists_fin_two, hg0, hg1]
        simp only [K, mem_inter_iff, Hge, Hle, mem_ofPred_eq]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          rcases le_total (inner ℝ c u) (inner ℝ x u) with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
      have hdisj : ∀ i j : Fin 2, i ≠ j → Disjoint (interior (g i '' K)) (interior (g j '' K)) := by
        have h01 : Disjoint (interior (g 0 '' K)) (interior (g 1 '' K)) := by
          rw [hg0, hg1]
          simp only [K, interior_inter]
          rw [interior_Hge (unitVec_ne_zero _), interior_Hle (unitVec_ne_zero _)]
          exact disjoint_left.mpr fun x h1 h2 =>
            lt_asymm (show inner ℝ c u < inner ℝ x u from h1.2)
              (show inner ℝ x u < inner ℝ c u from h2.2)
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact h01
        · exact h01.symm
        · exact absurd rfl hij
      rcases fairPartition_two_of_compact_convex hKc hKconv hKint hKper with ⟨R, hR⟩
      exact exists_fairPartition_cast (by norm_num : 2 * 2 = 2 * 2)
        (fairPartition_of_isometry_tiling g
          (fun i A => by fin_cases i <;> exact volume_image_rotAff _ _ A)
          (fun i A hA => by fin_cases i <;> exact convex_image_rotAff _ _ hA)
          hunion hdisj hR)
  · have hm3 : 3 ≤ m := by omega
    set θ : ℝ := 2 * Real.pi / (m : ℝ)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hθ0 : 0 < θ := div_pos (by linarith [Real.pi_pos]) hm_pos
    have hθpi : θ < Real.pi := by
      rw [div_lt_iff₀ hm_pos]
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      nlinarith [Real.pi_pos]
    let K : Set Plane := P ∩ Wedge c θ
    have hKc : IsCompact K := hPc.inter_right (isClosed_Wedge c θ)
    have hKconv : Convex ℝ K := hPconv.inter (convex_Wedge c θ)
    have hKper : Measure.hausdorffMeasure 1 (frontier K) < ⊤ :=
      hausdorffMeasure_frontier_inter_Wedge_lt_top hPc hPper c θ
    have hKint : (interior K).Nonempty := nonempty_interior_inter_Wedge hc_int hθ0 hθpi
    let g : Fin m → (Plane ≃ᵢ Plane) := fun j => rotAff c ((j : ℝ) * θ)
    have hg_img : ∀ j : Fin m, g j '' K = P ∩ (g j '' Wedge c θ) := fun j => by
      have hgjP : (g j : Plane → Plane) '' P = P := rotAff_iterate_image_eq hrot j.val
      calc g j '' (P ∩ Wedge c θ)
          = (g j '' P) ∩ (g j '' Wedge c θ) := image_inter (g j).injective
        _ = P ∩ (g j '' Wedge c θ) := by rw [hgjP]
    have hunion : (⋃ j : Fin m, g j '' K) = P := by
      simp_rw [hg_img]
      rw [← inter_iUnion, iUnion_rotAff_Wedge hm3 c, inter_univ]
    have hdisj : ∀ i j : Fin m, i ≠ j → Disjoint (interior (g i '' K)) (interior (g j '' K)) := by
      intro i j hij
      rw [hg_img i, hg_img j]
      exact (disjoint_interior_rotAff_Wedge hm3 c hij).mono
        (interior_mono inter_subset_right) (interior_mono inter_subset_right)
    rcases hmn with hnm | hnm
    · exact exists_fairPartition_cast (by omega : m * 1 = n)
        (fairPartition_of_isometry_tiling g
          (fun j A => volume_image_rotAff _ _ A)
          (fun j A hA => convex_image_rotAff _ _ hA)
          hunion hdisj (fairPartition_one hKc hKconv))
    · rcases fairPartition_two_of_compact_convex hKc hKconv hKint hKper with ⟨R, hR⟩
      exact exists_fairPartition_cast (by omega : m * 2 = n)
        (fairPartition_of_isometry_tiling g
          (fun j A => volume_image_rotAff _ _ A)
          (fun j A hA => convex_image_rotAff _ _ hA)
          hunion hdisj hR)

/-! #### Family 4: Dihedrally `D_m`-symmetric polygons (`m ≥ 1`, `n = 4 * m`) -/

private lemma rotAff_refAff_Wedge (c : Plane) (α : ℝ) :
    rotAff c α '' (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _) '' Wedge c α) = Wedge c α := by
  have href_apply : ∀ x : Plane,
      refAff c (unitVec (Real.pi / 2)) (unitVec_norm _) x - c =
        WithLp.toLp 2 ![(x - c) 0, -(x - c) 1] := fun x => by
    rw [refAff_apply]
    have hin : inner ℝ (x - c) (unitVec (Real.pi / 2)) = (x - c) 1 := by
      rw [inner_plane, unitVec_zero_coord, unitVec_one_coord, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      ring
    apply ext_plane
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hin, unitVec_zero_coord,
        Real.cos_pi_div_two]
      change (x 0 - 2 * (x 1 - c 1) * 0) - c 0 = x 0 - c 0
      ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hin, unitVec_one_coord,
        Real.sin_pi_div_two]
      change (x 1 - 2 * (x 1 - c 1) * 1) - c 1 = -(x 1 - c 1)
      ring
  have hT_sub : ∀ x : Plane,
      (rotAff c α (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _) x) - c) 0 =
        Real.cos α * (x - c) 0 + Real.sin α * (x - c) 1 ∧
      (rotAff c α (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _) x) - c) 1 =
        Real.sin α * (x - c) 0 - Real.cos α * (x - c) 1 := fun x => by
    rw [rotAff_apply, add_sub_cancel_left, href_apply]
    constructor
    · simp only [rotFun_zero_coord]
      change Real.cos α * (x - c) 0 - Real.sin α * -(x - c) 1 = _
      ring
    · simp only [rotFun_one_coord]
      change Real.sin α * (x - c) 0 + Real.cos α * -(x - c) 1 = _
      ring
  have hT_invol : ∀ x : Plane,
      rotAff c α (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _)
        (rotAff c α (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _) x))) = x := fun x => by
    set y := rotAff c α (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _) x)
    have hy := hT_sub x
    have hz := hT_sub y
    have hcs := Real.cos_sq_add_sin_sq α
    apply ext_plane
    · have h0 : (rotAff c α (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _) y) - c) 0 =
          (x - c) 0 := by
        rw [hz.1, hy.1, hy.2]
        calc Real.cos α * (Real.cos α * (x - c) 0 + Real.sin α * (x - c) 1) +
              Real.sin α * (Real.sin α * (x - c) 0 - Real.cos α * (x - c) 1)
            = ((Real.cos α) ^ 2 + (Real.sin α) ^ 2) * (x - c) 0 := by ring
          _ = (x - c) 0 := by rw [hcs, one_mul]
      have h0' : rotAff c α (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _) y) 0 - c 0 =
          x 0 - c 0 := h0
      linarith
    · have h1 : (rotAff c α (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _) y) - c) 1 =
          (x - c) 1 := by
        rw [hz.2, hy.1, hy.2]
        calc Real.sin α * (Real.cos α * (x - c) 0 + Real.sin α * (x - c) 1) -
              Real.cos α * (Real.sin α * (x - c) 0 - Real.cos α * (x - c) 1)
            = ((Real.cos α) ^ 2 + (Real.sin α) ^ 2) * (x - c) 1 := by ring
          _ = (x - c) 1 := by rw [hcs, one_mul]
      have h1' : rotAff c α (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _) y) 1 - c 1 =
          x 1 - c 1 := h1
      linarith
  have hT_mem : ∀ x : Plane, x ∈ Wedge c α →
      rotAff c α (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _) x) ∈ Wedge c α := by
    intro x hx
    rw [mem_Wedge_iff] at hx ⊢
    have hy := hT_sub x
    have hcs := Real.cos_sq_add_sin_sq α
    refine ⟨by rw [hy.2]; exact hx.2, ?_⟩
    rw [hy.1, hy.2]
    calc 0 ≤ (x - c) 1 := hx.1
      _ = ((Real.cos α) ^ 2 + (Real.sin α) ^ 2) * (x - c) 1 := by rw [hcs, one_mul]
      _ = Real.sin α * (Real.cos α * (x - c) 0 + Real.sin α * (x - c) 1) -
          Real.cos α * (Real.sin α * (x - c) 0 - Real.cos α * (x - c) 1) := by ring
  ext z
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hT_mem x hx
  · intro hz
    let x := rotAff c α (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _) z)
    refine ⟨refAff c (unitVec (Real.pi / 2)) (unitVec_norm _) x,
      ⟨x, hT_mem z hz, rfl⟩, hT_invol z⟩

private lemma fairPartition_dihedral {P : Set Plane} (hPc : IsCompact P)
    (hPconv : Convex ℝ P) (hPint : (interior P).Nonempty)
    (hPper : Measure.hausdorffMeasure 1 (frontier P) < ⊤)
    {m : ℕ} (hm : 1 ≤ m) {c u : Plane} (hu : ‖u‖ = 1)
    (href : refAff c u hu '' P = P)
    (hrot : rotAff c (2 * Real.pi / (m : ℝ)) '' P = P) :
    ∃ Q : Fin (4 * m) → Set Plane, IsFairPartition P (4 * m) Q := by
  by_cases hm1 : m = 1
  · subst hm1
    rcases hPint with ⟨p₀, hp₀⟩
    have href_int : refAff c u hu p₀ ∈ interior P := by
      have hi := (refAff c u hu).toHomeomorph.image_interior P
      change (refAff c u hu : Plane → Plane) '' interior P =
        interior ((refAff c u hu : Plane → Plane) '' P) at hi
      rw [href] at hi
      rw [← hi]
      exact mem_image_of_mem _ hp₀
    let m₀ : Plane := ((1 : ℝ) / 2) • p₀ + ((1 : ℝ) / 2) • refAff c u hu p₀
    have hm₀_int : m₀ ∈ interior P :=
      hPconv.interior hp₀ href_int (by norm_num) (by norm_num) (by norm_num)
    have hm₀_u : inner ℝ m₀ u = inner ℝ c u := by
      have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
      simp only [m₀, refAff_apply, inner_add_left, inner_smul_left, inner_sub_left, conj_trivial,
        huu]
      ring
    have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
    let K : Set Plane := P ∩ Hge u (inner ℝ c u)
    have hKc : IsCompact K := hPc.inter_right (isClosed_Hge _ _)
    have hKconv : Convex ℝ K := hPconv.inter (convex_Hge _ _)
    have hKper : Measure.hausdorffMeasure 1 (frontier K) < ⊤ :=
      hausdorffMeasure_frontier_inter_Hge_lt_top hPc hPper hu _
    have hKint : (interior K).Nonempty := by
      rcases Metric.isOpen_iff.mp isOpen_interior m₀ hm₀_int with ⟨r, hr, hball⟩
      refine ⟨m₀ + (r / 2) • u, ?_⟩
      rw [interior_inter, interior_Hge hu0]
      refine ⟨hball ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
          Real.norm_of_nonneg (by positivity)]
        linarith
      · show inner ℝ c u < inner ℝ (m₀ + (r / 2) • u) u
        rw [inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hu, hm₀_u]
        linarith
    let g : Fin 2 → (Plane ≃ᵢ Plane) := fun i =>
      if i.val = 0 then rotAff c 0 else refAff c u hu
    have hg0 : g 0 '' K = K := by
      have : (g 0 : Plane → Plane) = id := funext (rotAff_zero_angle c)
      rw [this, image_id]
    have href_invol : ∀ x : Plane, refAff c u hu (refAff c u hu x) = x := fun x => by
      have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
      simp only [refAff_apply]
      have : inner ℝ (x - (2 * inner ℝ (x - c) u) • u - c) u = -inner ℝ (x - c) u := by
        have hsub : x - (2 * inner ℝ (x - c) u) • u - c = (x - c) - (2 * inner ℝ (x - c) u) • u := by
          abel
        rw [hsub, inner_sub_left, inner_smul_left, conj_trivial, huu]
        ring
      rw [this]
      module
    have hg1 : g 1 '' K = P ∩ Hle u (inner ℝ c u) := by
      have hg1_eq : (g 1 : Plane → Plane) = refAff c u hu := rfl
      rw [hg1_eq]
      have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
      ext x
      simp only [K, mem_image, mem_inter_iff, Hge, Hle, mem_ofPred_eq]
      constructor
      · rintro ⟨y, ⟨hyP, hyge⟩, rfl⟩
        refine ⟨by rw [← href]; exact mem_image_of_mem _ hyP, ?_⟩
        rw [refAff_apply, inner_sub_left, inner_smul_left, inner_sub_left, conj_trivial, huu]
        linarith
      · rintro ⟨hxP, hxle⟩
        refine ⟨refAff c u hu x, ⟨by rw [← href]; exact mem_image_of_mem _ hxP, ?_⟩, href_invol x⟩
        rw [refAff_apply, inner_sub_left, inner_smul_left, inner_sub_left, conj_trivial, huu]
        linarith
    have hunion : (⋃ i : Fin 2, g i '' K) = P := by
      ext x
      rw [mem_iUnion, Fin.exists_fin_two, hg0, hg1]
      simp only [K, mem_inter_iff, Hge, Hle, mem_ofPred_eq]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases le_total (inner ℝ c u) (inner ℝ x u) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    have hdisj : ∀ i j : Fin 2, i ≠ j → Disjoint (interior (g i '' K)) (interior (g j '' K)) := by
      have h01 : Disjoint (interior (g 0 '' K)) (interior (g 1 '' K)) := by
        rw [hg0, hg1]
        simp only [K, interior_inter, interior_Hge hu0, interior_Hle hu0]
        exact disjoint_left.mpr fun x h1 h2 =>
          lt_asymm (show inner ℝ c u < inner ℝ x u from h1.2)
            (show inner ℝ x u < inner ℝ c u from h2.2)
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h01
      · exact h01.symm
      · exact absurd rfl hij
    rcases fairPartition_two_of_compact_convex hKc hKconv hKint hKper with ⟨R, hR⟩
    exact exists_fairPartition_cast (by norm_num : 2 * 2 = 4 * 1)
      (fairPartition_of_isometry_tiling g
        (fun i A => by
          fin_cases i
          · exact volume_image_rotAff _ _ A
          · exact volume_image_refAff _ _ hu A)
        (fun i A hA => by
          fin_cases i
          · exact convex_image_rotAff _ _ hA
          · exact convex_image_refAff _ _ hu hA)
        hunion hdisj hR)
  · have hm2 : 2 ≤ m := by omega
    have hc_int : c ∈ interior P := center_mem_interior_of_rot hPconv hPint hm2 hrot
    have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
    rcases exists_polar hu0 with ⟨β, _, hu_polar⟩
    have hu_eq : u = unitVec β := by simpa [hu] using hu_polar
    let φ₀ : ℝ := β - Real.pi / 2
    let e : Plane ≃ᵢ Plane := rotAff c (-φ₀)
    let P' : Set Plane := e '' P
    have hP'c : IsCompact P' := hPc.image e.continuous
    have hP'conv : Convex ℝ P' := convex_image_rotAff c (-φ₀) hPconv
    have hP'per : Measure.hausdorffMeasure 1 (frontier P') < ⊤ := by
      have hpe := perimeter_image_isometryEquiv e P
      rw [perimeter, perimeter] at hpe
      change Measure.hausdorffMeasure 1 (frontier P') = Measure.hausdorffMeasure 1 (frontier P) at hpe
      rw [hpe]
      exact hPper
    have hc_int' : c ∈ interior P' := by
      have hi := e.toHomeomorph.image_interior P
      change (e : Plane → Plane) '' interior P = interior ((e : Plane → Plane) '' P) at hi
      rw [← hi]
      refine ⟨c, hc_int, ?_⟩
      simp [e, rotAff_apply, show rotFun (-φ₀) 0 = 0 from (rotLin _).map_zero]
    have hrot' : rotAff c (2 * Real.pi / (m : ℝ)) '' P' = P' := by
      have hcomm : (rotAff c (2 * Real.pi / (m : ℝ)) : Plane → Plane) ∘ (e : Plane → Plane) =
          (e : Plane → Plane) ∘ (rotAff c (2 * Real.pi / (m : ℝ)) : Plane → Plane) := by
        ext x
        simp only [Function.comp_apply, e, rotAff_add_angle, add_comm]
      calc rotAff c (2 * Real.pi / (m : ℝ)) '' (e '' P)
          = ((rotAff c (2 * Real.pi / (m : ℝ)) : Plane → Plane) ∘ (e : Plane → Plane)) '' P := by
            rw [image_comp]
        _ = ((e : Plane → Plane) ∘ (rotAff c (2 * Real.pi / (m : ℝ)) : Plane → Plane)) '' P := by
            rw [hcomm]
        _ = e '' (rotAff c (2 * Real.pi / (m : ℝ)) '' P) := by rw [image_comp]
        _ = P' := by rw [hrot]
    have href' : refAff c (unitVec (Real.pi / 2)) (unitVec_norm _) '' P' = P' := by
      have hrot_u : rotLin (-φ₀) u = unitVec (Real.pi / 2) := by
        change rotFun (-φ₀) u = unitVec (Real.pi / 2)
        rw [hu_eq, rotFun_unitVec]
        congr 1
        simp only [φ₀]
        ring
      have hconj : (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _) : Plane → Plane) ∘
          (e : Plane → Plane) =
          (e : Plane → Plane) ∘ (refAff c u hu : Plane → Plane) := by
        funext x
        simp only [Function.comp_apply, e, refAff_apply, rotAff_apply, add_sub_cancel_left]
        have hlin : rotFun (-φ₀) ((x - (2 * inner ℝ (x - c) u) • u) - c) =
            rotFun (-φ₀) (x - c) - (2 * inner ℝ (x - c) u) • rotFun (-φ₀) u := by
          have hsub : (x - (2 * inner ℝ (x - c) u) • u) - c =
              (x - c) - (2 * inner ℝ (x - c) u) • u := by abel
          rw [hsub]
          exact (rotLin (-φ₀)).map_sub _ _ |>.trans (by
            rw [(rotLin (-φ₀)).map_smul]; rfl)
        have hin : inner ℝ (rotFun (-φ₀) (x - c)) (unitVec (Real.pi / 2)) =
            inner ℝ (x - c) u := by
          rw [← hrot_u]
          exact (rotLin (-φ₀)).inner_map_map (x - c) u
        rw [hlin, hin, show rotFun (-φ₀) u = unitVec (Real.pi / 2) from hrot_u, add_sub_assoc]
      calc refAff c (unitVec (Real.pi / 2)) (unitVec_norm _) '' (e '' P)
          = ((refAff c (unitVec (Real.pi / 2)) (unitVec_norm _) : Plane → Plane) ∘
              (e : Plane → Plane)) '' P := by rw [image_comp]
        _ = ((e : Plane → Plane) ∘ (refAff c u hu : Plane → Plane)) '' P := by rw [hconj]
        _ = e '' (refAff c u hu '' P) := by rw [image_comp]
        _ = P' := by rw [href]
    set k : ℕ := 2 * m
    have hk3 : 3 ≤ k := by omega
    set α : ℝ := 2 * Real.pi / (k : ℝ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hα0 : 0 < α := div_pos (by linarith [Real.pi_pos]) hk_pos
    have hαpi : α < Real.pi := by
      rw [div_lt_iff₀ hk_pos]
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      nlinarith [Real.pi_pos]
    have h2α : 2 * α = 2 * Real.pi / (m : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [α, k]
      push_cast
      field_simp [hm_pos.ne']
    let K' : Set Plane := P' ∩ Wedge c α
    have hK'c : IsCompact K' := hP'c.inter_right (isClosed_Wedge c α)
    have hK'conv : Convex ℝ K' := hP'conv.inter (convex_Wedge c α)
    have hK'per : Measure.hausdorffMeasure 1 (frontier K') < ⊤ :=
      hausdorffMeasure_frontier_inter_Wedge_lt_top hP'c hP'per c α
    have hK'int : (interior K').Nonempty := nonempty_interior_inter_Wedge hc_int' hα0 hαpi
    let g : Fin k → (Plane ≃ᵢ Plane) := fun j =>
      if j.val % 2 = 0 then
        rotAff c (((j.val / 2 : ℕ) : ℝ) * (2 * Real.pi / (m : ℝ)))
      else
        (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _)).trans
          (rotAff c ((((j.val / 2 + 1 : ℕ) : ℝ)) * (2 * Real.pi / (m : ℝ))))
    have hg_P' : ∀ j : Fin k, g j '' P' = P' := fun j => by
      dsimp only [g]
      split_ifs
      · exact rotAff_iterate_image_eq hrot' (j.val / 2)
      · have hcomp : ((refAff c (unitVec (Real.pi / 2)) (unitVec_norm _)).trans
            (rotAff c ((((j.val / 2 + 1 : ℕ) : ℝ)) * (2 * Real.pi / (m : ℝ)))) : Plane → Plane) =
            (rotAff c ((((j.val / 2 + 1 : ℕ) : ℝ)) * (2 * Real.pi / (m : ℝ)))) ∘
              (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _)) := rfl
        rw [hcomp, image_comp, href', rotAff_iterate_image_eq hrot' (j.val / 2 + 1)]
    have hg_Wedge : ∀ j : Fin k, g j '' Wedge c α = rotAff c ((j : ℝ) * α) '' Wedge c α := fun j => by
      dsimp only [g]
      split_ifs with heven
      · have hangle : ((j.val / 2 : ℕ) : ℝ) * (2 * Real.pi / (m : ℝ)) = (j : ℝ) * α := by
          rw [← h2α]
          have hj : 2 * (j.val / 2) = j.val := by omega
          have hj' : (2 : ℝ) * ((j.val / 2 : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast hj
          nlinarith
        rw [hangle]
      · have hcomp : ((refAff c (unitVec (Real.pi / 2)) (unitVec_norm _)).trans
            (rotAff c ((((j.val / 2 + 1 : ℕ) : ℝ)) * (2 * Real.pi / (m : ℝ)))) : Plane → Plane) =
            (rotAff c ((j : ℝ) * α)) ∘ (rotAff c α) ∘
              (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _)) := by
          funext x
          simp only [Function.comp_apply, IsometryEquiv.trans_apply, rotAff_add_angle]
          have hangle : (((j.val / 2 + 1 : ℕ) : ℝ)) * (2 * Real.pi / (m : ℝ)) =
              (j : ℝ) * α + α := by
            rw [← h2α]
            have hj : 2 * (j.val / 2) + 1 = j.val := by omega
            have hj' : (2 : ℝ) * ((j.val / 2 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast hj
            push_cast
            nlinarith
          rw [hangle]
        rw [hcomp, image_comp, image_comp, rotAff_refAff_Wedge c α]
    have hg_img : ∀ j : Fin k, g j '' K' = P' ∩ (rotAff c ((j : ℝ) * α) '' Wedge c α) := fun j => by
      calc g j '' (P' ∩ Wedge c α)
          = (g j '' P') ∩ (g j '' Wedge c α) := image_inter (g j).injective
        _ = P' ∩ (rotAff c ((j : ℝ) * α) '' Wedge c α) := by rw [hg_P' j, hg_Wedge j]
    have hunion : (⋃ j : Fin k, g j '' K') = P' := by
      simp_rw [hg_img]
      rw [← inter_iUnion, iUnion_rotAff_Wedge hk3 c, inter_univ]
    have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (interior (g i '' K')) (interior (g j '' K')) := by
      intro i j hij
      rw [hg_img i, hg_img j]
      exact (disjoint_interior_rotAff_Wedge hk3 c hij).mono
        (interior_mono inter_subset_right) (interior_mono inter_subset_right)
    have hg_vol : ∀ j : Fin k, ∀ A : Set Plane, volume (g j '' A) = volume A := fun j A => by
      dsimp only [g]
      split_ifs
      · exact volume_image_rotAff _ _ A
      · have hcomp : ((refAff c (unitVec (Real.pi / 2)) (unitVec_norm _)).trans
            (rotAff c ((((j.val / 2 + 1 : ℕ) : ℝ)) * (2 * Real.pi / (m : ℝ)))) : Plane → Plane) =
            (rotAff c ((((j.val / 2 + 1 : ℕ) : ℝ)) * (2 * Real.pi / (m : ℝ)))) ∘
              (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _)) := rfl
        rw [hcomp, image_comp, volume_image_rotAff, volume_image_refAff]
    have hg_conv : ∀ j : Fin k, ∀ A : Set Plane, Convex ℝ A → Convex ℝ (g j '' A) := fun j A hA => by
      dsimp only [g]
      split_ifs
      · exact convex_image_rotAff _ _ hA
      · have hcomp : ((refAff c (unitVec (Real.pi / 2)) (unitVec_norm _)).trans
            (rotAff c ((((j.val / 2 + 1 : ℕ) : ℝ)) * (2 * Real.pi / (m : ℝ)))) : Plane → Plane) =
            (rotAff c ((((j.val / 2 + 1 : ℕ) : ℝ)) * (2 * Real.pi / (m : ℝ)))) ∘
              (refAff c (unitVec (Real.pi / 2)) (unitVec_norm _)) := rfl
        rw [hcomp, image_comp]
        exact convex_image_rotAff _ _ (convex_image_refAff _ _ _ hA)
    rcases fairPartition_two_of_compact_convex hK'c hK'conv hK'int hK'per with ⟨R, hR⟩
    rcases fairPartition_of_isometry_tiling g hg_vol hg_conv hunion hdisj hR with ⟨Q', hQ'⟩
    have hback : rotAff c φ₀ '' P' = P := by
      have hcomp : (rotAff c φ₀ : Plane → Plane) ∘ (e : Plane → Plane) = id := by
        funext x
        simp only [Function.comp_apply, id_eq, e, rotAff_add_angle, add_neg_cancel, rotAff_zero_angle]
      simp only [P', ← image_comp, hcomp, image_id]
    have hQ := fairPartition_image (rotAff c φ₀) (volume_image_rotAff c φ₀)
      (fun A hA => convex_image_rotAff c φ₀ hA) hQ'
    rw [hback] at hQ
    exact exists_fairPartition_cast (show k * 2 = 4 * m by simp only [k]; ring) ⟨_, hQ⟩

end OMAProof.FairPartitions

/-! ### Main theorem: proof of `H1` -/

theorem OMA.solution :
    OMA.R_opg_textbf_convex_fair_partitions_of_convex_polygons_R1.H1 := by
  intro S hSint n hn hcase
  rcases hcase with hn2 | ⟨c, u, v, hli, hpara⟩ | ⟨m, hm, hmn, c, hrot⟩ |
      ⟨m, hm, hn4m, c, u, hu, href, hrot⟩
  · exact OMAProof.FairPartitions.fairPartition_le_two S hSint hn hn2
  · exact OMAProof.FairPartitions.fairPartition_parallelogram hli hpara hn
  · have hPc : IsCompact (convexHull ℝ (S : Set OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.Plane)) :=
      S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hPconv := convex_convexHull ℝ (S : Set OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.Plane)
    have hPper := OMAProof.FairPartitions.hausdorffMeasure_frontier_convexHull_lt_top S
    have hrot' : OMAProof.FairPartitions.rotAff c (2 * Real.pi / (m : ℝ)) ''
        convexHull ℝ (S : Set OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.Plane) =
        convexHull ℝ (S : Set OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.Plane) := by
      have hfun : (OMAProof.FairPartitions.rotAff c (2 * Real.pi / (m : ℝ)) :
          OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.Plane →
            OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.Plane) =
          fun x => c + WithLp.toLp 2
            ![Real.cos (2 * Real.pi / m) * (x - c) 0 - Real.sin (2 * Real.pi / m) * (x - c) 1,
              Real.sin (2 * Real.pi / m) * (x - c) 0 + Real.cos (2 * Real.pi / m) * (x - c) 1] :=
        funext (OMAProof.FairPartitions.rotAff_apply c (2 * Real.pi / (m : ℝ)))
      rw [hfun]
      exact hrot
    exact OMAProof.FairPartitions.fairPartition_rotational hPc hPconv hSint hPper hm hmn hrot'
  · subst hn4m
    have hPc : IsCompact (convexHull ℝ (S : Set OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.Plane)) :=
      S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hPconv := convex_convexHull ℝ (S : Set OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.Plane)
    have hPper := OMAProof.FairPartitions.hausdorffMeasure_frontier_convexHull_lt_top S
    have href' : OMAProof.FairPartitions.refAff c u hu ''
        convexHull ℝ (S : Set OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.Plane) =
        convexHull ℝ (S : Set OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.Plane) := by
      have hfun : (OMAProof.FairPartitions.refAff c u hu :
          OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.Plane →
            OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.Plane) =
          fun x => x - (2 * inner ℝ (x - c) u) • u :=
        funext (OMAProof.FairPartitions.refAff_apply c u hu)
      rw [hfun]
      exact href
    have hrot' : OMAProof.FairPartitions.rotAff c (2 * Real.pi / (m : ℝ)) ''
        convexHull ℝ (S : Set OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.Plane) =
        convexHull ℝ (S : Set OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.Plane) := by
      have hfun : (OMAProof.FairPartitions.rotAff c (2 * Real.pi / (m : ℝ)) :
          OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.Plane →
            OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons.Plane) =
          fun x => c + WithLp.toLp 2
            ![Real.cos (2 * Real.pi / m) * (x - c) 0 - Real.sin (2 * Real.pi / m) * (x - c) 1,
              Real.sin (2 * Real.pi / m) * (x - c) 0 + Real.cos (2 * Real.pi / m) * (x - c) 1] :=
        funext (OMAProof.FairPartitions.rotAff_apply c (2 * Real.pi / (m : ℝ)))
      rw [hfun]
      exact hrot
    exact OMAProof.FairPartitions.fairPartition_dihedral hPc hPconv hSint hPper hm hu href' hrot'
