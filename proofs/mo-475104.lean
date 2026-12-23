import OMAStatements.S_mo_475104

/-! Convex polytopes with the face lattice of a dodecahedron admit no face-to-face tiling of ℝ³ in which
every point in the relative interior of a d-dimensional face lies in exactly 4 - d tiles (MathOverflow 475104).
The polytope face lemmas are adapted from proofs/arxiv-2406.01773.lean (OMA credit: @aliuyar1234). -/

namespace OMA.P_mo_475104

open Set
open scoped RealInnerProductSpace
open OMA.S_mo_475104

/-! ## Helper Definitions and Basic Polytope Lemmas -/

/-- Dimension of the affine span of a set in `Space`. -/
noncomputable def faceDim (F : Set Space) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ F).direction

lemma finrank_space : Module.finrank ℝ Space = 3 := by
  simp [Space]

lemma affineSpan_eq_top_of_interior_nonempty {P : Set Space} (hP : (interior P).Nonempty) :
    affineSpan ℝ P = ⊤ := by
  obtain ⟨x, hx⟩ := hP
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  rw [eq_top_iff]
  intro y _
  have hxP : x ∈ P := interior_subset hx
  have hxA : x ∈ affineSpan ℝ P := subset_affineSpan ℝ P hxP
  by_cases hyx : y = x
  · subst hyx; exact hxA
  · have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    set t : ℝ := r / (2 * ‖y - x‖)
    have ht_pos : 0 < t := by positivity
    set z : Space := x + t • (y - x)
    have hz_ball : z ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : z - x = t • (y - x) := by simp [z]
      rw [this, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖y - x‖ = r / 2 := by dsimp only [t]; field_simp
        _ < r := half_lt_self hr
    have hzA : z ∈ affineSpan ℝ P := subset_affineSpan ℝ P (interior_subset (hball hz_ball))
    have hv : z -ᵥ x ∈ (affineSpan ℝ P).direction := AffineSubspace.vsub_mem_direction hzA hxA
    have hzv : z -ᵥ x = t • (y - x) := by simp [z, vsub_eq_sub]
    rw [hzv] at hv
    have hyv : y -ᵥ x ∈ (affineSpan ℝ P).direction := by
      have h1 := (affineSpan ℝ P).direction.smul_mem t⁻¹ hv
      rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at h1
      simpa [vsub_eq_sub] using h1
    have := AffineSubspace.vadd_mem_of_mem_direction hyv hxA
    simpa [vadd_eq_add, vsub_eq_sub] using this

lemma isExposed_eq_self_of_inter_interior {P F : Set Space}
    (hF : IsExposed ℝ P F) {x : Space} (hxF : x ∈ F) (hxP : x ∈ interior P) :
    F = P := by
  obtain ⟨l, rfl⟩ := hF ⟨x, hxF⟩
  apply Subset.antisymm (fun _ hy => hy.1)
  intro y hyP
  refine ⟨hyP, fun z hzP => ?_⟩
  -- Since `l` achieves its max on `P` at `x ∈ interior P`, `l = 0`.
  have hl_zero : l = 0 := by
    ext v
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxP
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set t : ℝ := r / (2 * ‖v‖)
      have ht : 0 < t := by positivity
      have hp : x + t • v ∈ P := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.le]
        calc t * ‖v‖ = r / 2 := by dsimp only [t]; field_simp
          _ < r := half_lt_self hr
      have hm : x + (-t) • v ∈ P := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_neg, abs_of_pos ht]
        calc t * ‖v‖ = r / 2 := by dsimp only [t]; field_simp
          _ < r := half_lt_self hr
      have h1 : l (x + t • v) ≤ l x := hxF.2 _ hp
      have h2 : l (x + (-t) • v) ≤ l x := hxF.2 _ hm
      simp only [map_add, map_smul, smul_eq_mul, neg_mul] at h1 h2
      have h3 : t * l v ≤ 0 := by linarith
      have h4 : 0 ≤ t * l v := by linarith
      have h5 : t * l v = 0 := le_antisymm h3 h4
      exact (mul_eq_zero.mp h5).resolve_left ht.ne'
  simp [hl_zero]

/-! ## Part (a): Local Structure -/

/-- **Lemma A1**: Distinct tiles in a face-to-face dodecahedral tiling have
disjoint interiors. -/
lemma disjoint_interior_of_ne {tiles : Set (Set Space)}
    (hDod : ∀ P ∈ tiles, IsDodecahedral P)
    (hTile : IsFaceToFaceTiling tiles)
    {P Q : Set Space} (hP : P ∈ tiles) (hQ : Q ∈ tiles) (hne : P ≠ Q) :
    Disjoint (interior P) (interior Q) := by
  rw [Set.disjoint_left]
  intro x hxP hxQ
  obtain ⟨d, hd_le, hcard, hface⟩ := hTile.2.2 x
  obtain ⟨F, hF_exp, hxF_int, hF_dim⟩ := hface P hP (interior_subset hxP)
  have hxF : x ∈ F := intrinsicInterior_subset hxF_int
  have hFP : F = P := isExposed_eq_self_of_inter_interior hF_exp hxF hxP
  have hspan : affineSpan ℝ F = ⊤ := by
    rw [hFP]
    exact affineSpan_eq_top_of_interior_nonempty (hDod P hP).1
  have hd3 : d = 3 := by
    rw [← hF_dim, hspan, AffineSubspace.direction_top, finrank_top, finrank_space]
  have hcard1 : {R ∈ tiles | x ∈ R}.ncard = 1 := by
    rw [hcard, hd3]
  have hfin : {R ∈ tiles | x ∈ R}.Finite :=
    Set.finite_of_ncard_ne_zero (by omega)
  have hsub : ({P, Q} : Set (Set Space)) ⊆ {R ∈ tiles | x ∈ R} := by
    rintro R (rfl | rfl)
    · exact ⟨hP, interior_subset hxP⟩
    · exact ⟨hQ, interior_subset hxQ⟩
  have hle : ({P, Q} : Set (Set Space)).ncard ≤ {R ∈ tiles | x ∈ R}.ncard :=
    Set.ncard_le_ncard hsub hfin
  have h2 : ({P, Q} : Set (Set Space)).ncard = 2 := Set.ncard_pair hne
  omega

/-- A combinatorial flag `(v, e, f, P)` of a tiling: a maximal chain of proper nonempty
exposed faces (vertex `v ⊆` edge `e ⊆` facet `f`) inside a tile `P ∈ tiles`. -/
structure Flag (tiles : Set (Set Space)) where
  v : Set Space
  e : Set Space
  f : Set Space
  P : Set Space
  hP : P ∈ tiles
  hv_exp : IsExposed ℝ P v
  he_exp : IsExposed ℝ P e
  hf_exp : IsExposed ℝ P f
  hv_ne : v.Nonempty
  hve : v ⊆ e
  hef : e ⊆ f
  hv_dim : faceDim v = 0
  he_dim : faceDim e = 1
  hf_dim : faceDim f = 2

/-- Abstract `H₄ = [5,3,3]` Coxeter flag action on the flags of `tiles`. -/
structure H4FlagAction (tiles : Set (Set Space)) where
  s : Fin 4 → Flag tiles → Flag tiles
  s_inv : ∀ (k : Fin 4) (Φ : Flag tiles), s k (s k Φ) = Φ
  s01_braid : ∀ Φ, s 0 (s 1 (s 0 (s 1 (s 0 Φ)))) = s 1 (s 0 (s 1 (s 0 (s 1 Φ))))
  s12_braid : ∀ Φ, s 1 (s 2 (s 1 Φ)) = s 2 (s 1 (s 2 Φ))
  s23_braid : ∀ Φ, s 2 (s 3 (s 2 Φ)) = s 3 (s 2 (s 3 Φ))
  s02_comm : ∀ Φ, s 0 (s 2 Φ) = s 2 (s 0 Φ)
  s03_comm : ∀ Φ, s 0 (s 3 Φ) = s 3 (s 0 Φ)
  s13_comm : ∀ Φ, s 1 (s 3 Φ) = s 3 (s 1 Φ)
  tile_eq_of_ne3 : ∀ (k : Fin 4), k ≠ 3 → ∀ Φ, (s k Φ).P = Φ.P
  facet_trans : ∀ (Φ : Flag tiles) (f' : Set Space),
    IsExposed ℝ Φ.P f' → faceDim f' = 2 →
    ∃ w : List (Fin 4), (∀ k ∈ w, k ≠ 3) ∧
      (w.foldl (fun Ψ k => s k Ψ) Φ).f = f'
  s3_facet : ∀ (Φ : Flag tiles) (Q : Set Space),
    Q ∈ tiles → Q ≠ Φ.P → Φ.f ⊆ Q → (s 3 Φ).P = Q
  nonempty : Nonempty (Flag tiles)

/-! ## Reused Polytope Face Lemmas (adapted from proofs/arxiv-2406.01773.lean, credit: @aliuyar1234) -/

private lemma exposed_eq_generated {s F : Set Space} (h : IsExposed ℝ (convexHull ℝ s) F) :
    F = convexHull ℝ (s ∩ F) := by
  let P := convexHull ℝ s
  let G := convexHull ℝ (s ∩ F)
  have hc : Convex ℝ P := convex_convexHull _ _
  have hG : Convex ℝ G := convex_convexHull _ _
  have hGF : G ⊆ F := convexHull_min inter_subset_right (h.convex hc)
  let T := {x ∈ P | x ∈ F → x ∈ G}
  have hs : s ⊆ T := fun x hx => ⟨subset_convexHull ℝ s hx,
    fun hxF => subset_convexHull ℝ (s ∩ F) ⟨hx, hxF⟩⟩
  have hT : Convex ℝ T := by
    refine convex_iff_openSegment_subset.mpr ?_
    intro x hx y hy z hz
    refine ⟨hc.openSegment_subset hx.1 hy.1 hz, fun hzF => ?_⟩
    exact hG.openSegment_subset
      (hx.2 (h.isExtreme.left_mem_of_mem_openSegment hx.1 hy.1 hzF hz))
      (hy.2 (h.isExtreme.right_mem_of_mem_openSegment hx.1 hy.1 hzF hz)) hz
  exact Subset.antisymm (fun x hx => (convexHull_min hs hT (h.subset hx)).2 hx) hGF

private lemma finite_exposed {s : Set Space} (hs : s.Finite) :
    {F | IsExposed ℝ (convexHull ℝ s) F}.Finite := by
  apply (hs.finite_subsets.image (convexHull ℝ)).subset
  intro F hF
  exact ⟨s ∩ F, inter_subset_left, (exposed_eq_generated hF).symm⟩

private lemma linear_bound_hull {s : Set Space} (l : StrongDual ℝ Space) {c : ℝ}
    (h : ∀ x ∈ s, l x ≤ c) : ∀ x ∈ convexHull ℝ s, l x ≤ c := by
  refine fun x hx => convexHull_min (t := {x | l x ≤ c}) h ?_ hx
  intro u hu v hv a b ha hb hab
  change l (a • u + b • v) ≤ c
  simp only [map_add, map_smul, smul_eq_mul]
  calc a * l u + b * l v ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    _ = c := by rw [← add_mul, hab, one_mul]

private lemma exposed_faceDim_lt {Q F : Set Space} (h : IsExposed ℝ Q F)
    (hn : F.Nonempty) (hp : F ≠ Q) : faceDim F < faceDim Q := by
  obtain ⟨z, hz⟩ := hn
  obtain ⟨l, hl⟩ := h ⟨z, hz⟩
  change F = l.toExposed Q at hl
  have hm := (hl ▸ hz : z ∈ l.toExposed Q).2
  have he : EqOn l.toLinearMap.toAffineMap (AffineMap.const ℝ Space (l z)) F := fun w hw =>
    le_antisymm (hm w (h.subset hw)) ((hl ▸ hw : w ∈ l.toExposed Q).2 _ (h.subset hz))
  apply Submodule.finrank_lt_finrank_of_lt
  apply AffineSubspace.direction_lt_of_nonempty _ ⟨z, subset_affineSpan ℝ _ hz⟩
  refine lt_of_le_of_ne (affineSpan_mono ℝ h.subset) ?_
  intro hspan
  apply hp
  refine Subset.antisymm h.subset fun x hx => ?_
  have hxs : x ∈ affineSpan ℝ F := hspan.symm ▸ subset_affineSpan ℝ Q hx
  have ex : l x = l z := AffineMap.eqOn_affineSpan he hxs
  exact hl.symm ▸ ⟨hx, fun w hw => (hm w hw).trans ex.ge⟩

/-! ## Exact ℤ[φ] Arithmetic for `regularDodecahedron` -/

private structure ZPhi where
  a : ℤ
  b : ℤ
  deriving DecidableEq

private def ZPhi.add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
private def ZPhi.sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
private def ZPhi.mul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

private def ZPhi.isPos (x : ZPhi) : Bool :=
  let u := 2 * x.a + x.b
  let v := x.b
  if u ≥ 0 && v ≥ 0 then u + v > 0
  else if u > 0 && v < 0 then 5 * v * v < u * u
  else if u < 0 && v > 0 then u * u < 5 * v * v
  else false

private def ZPhi.lt (x y : ZPhi) : Bool := (y.sub x).isPos

private noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

private lemma phi_pos : 0 < phi := by
  unfold phi
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma phi_sq : phi * phi = phi + 1 := by
  unfold phi
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  nlinarith

private lemma inv_phi : phi⁻¹ = phi - 1 := by
  have hne : phi ≠ 0 := phi_pos.ne'
  rw [inv_eq_iff_eq_inv]
  have : phi * (phi - 1) = 1 := by linarith [phi_sq]
  exact eq_inv_of_mul_eq_one_left (by linarith)

private noncomputable def ZPhi.toReal (x : ZPhi) : ℝ := (x.a : ℝ) + (x.b : ℝ) * phi

private lemma ZPhi.toReal_add (x y : ZPhi) : (x.add y).toReal = x.toReal + y.toReal := by
  simp only [ZPhi.toReal, ZPhi.add, Int.cast_add]; ring

private lemma ZPhi.toReal_sub (x y : ZPhi) : (x.sub y).toReal = x.toReal - y.toReal := by
  simp only [ZPhi.toReal, ZPhi.sub, Int.cast_sub]; ring

private lemma ZPhi.toReal_mul (x y : ZPhi) : (x.mul y).toReal = x.toReal * y.toReal := by
  simp only [ZPhi.toReal, ZPhi.mul, Int.cast_add, Int.cast_mul]
  linear_combination -(x.b : ℝ) * (y.b : ℝ) * phi_sq

private lemma ZPhi.toReal_pos_of_isPos {x : ZPhi} (h : x.isPos = true) : 0 < x.toReal := by
  unfold ZPhi.isPos at h
  dsimp only at h
  have h5pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hval : 2 * x.toReal = ((2 * x.a + x.b : ℤ) : ℝ) + (x.b : ℝ) * Real.sqrt 5 := by
    simp only [ZPhi.toReal, phi, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  set u : ℤ := 2 * x.a + x.b
  set v : ℤ := x.b
  by_cases h1 : u ≥ 0 ∧ v ≥ 0
  · have h1b : (decide (u ≥ 0) && decide (v ≥ 0)) = true := by simp [h1.1, h1.2]
    rw [if_pos h1b] at h
    have hsum : 0 < u + v := by simpa using h
    have hu : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast h1.1
    have hv : (0 : ℝ) ≤ (v : ℝ) := by exact_mod_cast h1.2
    have hsumR : (0 : ℝ) < (u : ℝ) + (v : ℝ) := by exact_mod_cast hsum
    have h5gt1 : (1 : ℝ) < Real.sqrt 5 := by nlinarith
    nlinarith
  · have h1b : (decide (u ≥ 0) && decide (v ≥ 0)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
    rw [if_neg (by simp [h1b])] at h
    by_cases h2 : u > 0 ∧ v < 0
    · have h2b : (decide (u > 0) && decide (v < 0)) = true := by simp [h2.1, h2.2]
      rw [if_pos h2b] at h
      have hsq : 5 * v * v < u * u := by simpa using h
      have hsqR : (5 : ℝ) * (v : ℝ) * (v : ℝ) < (u : ℝ) * (u : ℝ) := by exact_mod_cast hsq
      have hu : (0 : ℝ) < (u : ℝ) := by exact_mod_cast h2.1
      have hv : (v : ℝ) < 0 := by exact_mod_cast h2.2
      have hpos2 : (0 : ℝ) < (u : ℝ) - (v : ℝ) * Real.sqrt 5 := by nlinarith
      have hprod : ((u : ℝ) + (v : ℝ) * Real.sqrt 5) * ((u : ℝ) - (v : ℝ) * Real.sqrt 5) =
          (u : ℝ) * (u : ℝ) - 5 * (v : ℝ) * (v : ℝ) := by
        linear_combination -((v : ℝ) * (v : ℝ)) * h5sq
      nlinarith
    · have h2b : (decide (u > 0) && decide (v < 0)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      rw [if_neg (by simp [h2b])] at h
      by_cases h3 : u < 0 ∧ v > 0
      · have h3b : (decide (u < 0) && decide (v > 0)) = true := by simp [h3.1, h3.2]
        rw [if_pos h3b] at h
        have hsq : u * u < 5 * v * v := by simpa using h
        have hsqR : (u : ℝ) * (u : ℝ) < (5 : ℝ) * (v : ℝ) * (v : ℝ) := by exact_mod_cast hsq
        have hu : (u : ℝ) < 0 := by exact_mod_cast h3.1
        have hv : (0 : ℝ) < (v : ℝ) := by exact_mod_cast h3.2
        have hpos2 : (0 : ℝ) < -(u : ℝ) + (v : ℝ) * Real.sqrt 5 := by nlinarith
        have hprod : ((u : ℝ) + (v : ℝ) * Real.sqrt 5) * (-(u : ℝ) + (v : ℝ) * Real.sqrt 5) =
            5 * (v : ℝ) * (v : ℝ) - (u : ℝ) * (u : ℝ) := by
          linear_combination ((v : ℝ) * (v : ℝ)) * h5sq
        nlinarith
      · have h3b : (decide (u < 0) && decide (v > 0)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
        rw [if_neg (by simp [h3b])] at h
        simp at h

private lemma ZPhi.toReal_lt_of_lt {x y : ZPhi} (h : x.lt y = true) : x.toReal < y.toReal := by
  have hp := ZPhi.toReal_pos_of_isPos h
  rw [ZPhi.toReal_sub] at hp
  linarith

/-! ## Concrete ℤ[φ] Dodecahedron Tables -/

private def vertZ (i : Fin 20) (j : Fin 3) : ZPhi :=
  match i.val, j.val with
  | 0, 0 => ⟨-1, 0⟩ | 0, 1 => ⟨-1, 0⟩ | 0, _ => ⟨-1, 0⟩
  | 1, 0 => ⟨-1, 0⟩ | 1, 1 => ⟨-1, 0⟩ | 1, _ => ⟨1, 0⟩
  | 2, 0 => ⟨-1, 0⟩ | 2, 1 => ⟨1, 0⟩  | 2, _ => ⟨-1, 0⟩
  | 3, 0 => ⟨-1, 0⟩ | 3, 1 => ⟨1, 0⟩  | 3, _ => ⟨1, 0⟩
  | 4, 0 => ⟨1, 0⟩  | 4, 1 => ⟨-1, 0⟩ | 4, _ => ⟨-1, 0⟩
  | 5, 0 => ⟨1, 0⟩  | 5, 1 => ⟨-1, 0⟩ | 5, _ => ⟨1, 0⟩
  | 6, 0 => ⟨1, 0⟩  | 6, 1 => ⟨1, 0⟩  | 6, _ => ⟨-1, 0⟩
  | 7, 0 => ⟨1, 0⟩  | 7, 1 => ⟨1, 0⟩  | 7, _ => ⟨1, 0⟩
  | 8, 0 => ⟨0, 0⟩  | 8, 1 => ⟨1, -1⟩ | 8, _ => ⟨0, -1⟩
  | 9, 0 => ⟨0, 0⟩  | 9, 1 => ⟨1, -1⟩ | 9, _ => ⟨0, 1⟩
  | 10, 0 => ⟨0, 0⟩ | 10, 1 => ⟨-1, 1⟩ | 10, _ => ⟨0, -1⟩
  | 11, 0 => ⟨0, 0⟩ | 11, 1 => ⟨-1, 1⟩ | 11, _ => ⟨0, 1⟩
  | 12, 0 => ⟨1, -1⟩ | 12, 1 => ⟨0, -1⟩ | 12, _ => ⟨0, 0⟩
  | 13, 0 => ⟨1, -1⟩ | 13, 1 => ⟨0, 1⟩  | 13, _ => ⟨0, 0⟩
  | 14, 0 => ⟨-1, 1⟩ | 14, 1 => ⟨0, -1⟩ | 14, _ => ⟨0, 0⟩
  | 15, 0 => ⟨-1, 1⟩ | 15, 1 => ⟨0, 1⟩  | 15, _ => ⟨0, 0⟩
  | 16, 0 => ⟨0, -1⟩ | 16, 1 => ⟨0, 0⟩  | 16, _ => ⟨1, -1⟩
  | 17, 0 => ⟨0, 1⟩  | 17, 1 => ⟨0, 0⟩  | 17, _ => ⟨1, -1⟩
  | 18, 0 => ⟨0, -1⟩ | 18, 1 => ⟨0, 0⟩  | 18, _ => ⟨-1, 1⟩
  | _, 0 => ⟨0, 1⟩  | _, 1 => ⟨0, 0⟩  | _, _ => ⟨-1, 1⟩

private def normZ (k : Fin 12) (j : Fin 3) : ZPhi :=
  match k.val, j.val with
  | 0, 0 => ⟨0, 0⟩  | 0, 1 => ⟨0, -1⟩ | 0, _ => ⟨-1, 0⟩
  | 1, 0 => ⟨0, 0⟩  | 1, 1 => ⟨0, -1⟩ | 1, _ => ⟨1, 0⟩
  | 2, 0 => ⟨0, 0⟩  | 2, 1 => ⟨0, 1⟩  | 2, _ => ⟨-1, 0⟩
  | 3, 0 => ⟨0, 0⟩  | 3, 1 => ⟨0, 1⟩  | 3, _ => ⟨1, 0⟩
  | 4, 0 => ⟨0, -1⟩ | 4, 1 => ⟨-1, 0⟩ | 4, _ => ⟨0, 0⟩
  | 5, 0 => ⟨0, -1⟩ | 5, 1 => ⟨1, 0⟩  | 5, _ => ⟨0, 0⟩
  | 6, 0 => ⟨0, 1⟩  | 6, 1 => ⟨-1, 0⟩ | 6, _ => ⟨0, 0⟩
  | 7, 0 => ⟨0, 1⟩  | 7, 1 => ⟨1, 0⟩  | 7, _ => ⟨0, 0⟩
  | 8, 0 => ⟨-1, 0⟩ | 8, 1 => ⟨0, 0⟩  | 8, _ => ⟨0, -1⟩
  | 9, 0 => ⟨1, 0⟩  | 9, 1 => ⟨0, 0⟩  | 9, _ => ⟨0, -1⟩
  | 10, 0 => ⟨-1, 0⟩ | 10, 1 => ⟨0, 0⟩ | 10, _ => ⟨0, 1⟩
  | _, 0 => ⟨1, 0⟩  | _, 1 => ⟨0, 0⟩ | _, _ => ⟨0, 1⟩

private def dotZ (u v : Fin 3 → ZPhi) : ZPhi :=
  ((u 0).mul (v 0)).add (((u 1).mul (v 1)).add ((u 2).mul (v 2)))

private def inFacet (k : Fin 12) (i : Fin 20) : Bool :=
  dotZ (normZ k) (vertZ i) == ⟨1, 1⟩

private def edgeData (e : Fin 30) : Fin 20 × Fin 20 × Fin 12 × Fin 12 :=
  match e.val with
  | 0 => (0, 8, 0, 8)    | 1 => (0, 12, 0, 4)   | 2 => (0, 16, 4, 8)
  | 3 => (1, 9, 1, 10)   | 4 => (1, 12, 1, 4)   | 5 => (1, 18, 4, 10)
  | 6 => (2, 10, 2, 8)   | 7 => (2, 13, 2, 5)   | 8 => (2, 16, 5, 8)
  | 9 => (3, 11, 3, 10)  | 10 => (3, 13, 3, 5)  | 11 => (3, 18, 5, 10)
  | 12 => (4, 8, 0, 9)   | 13 => (4, 14, 0, 6)  | 14 => (4, 17, 6, 9)
  | 15 => (5, 9, 1, 11)  | 16 => (5, 14, 1, 6)  | 17 => (5, 19, 6, 11)
  | 18 => (6, 10, 2, 9)  | 19 => (6, 15, 2, 7)  | 20 => (6, 17, 7, 9)
  | 21 => (7, 11, 3, 11) | 22 => (7, 15, 3, 7)  | 23 => (7, 19, 7, 11)
  | 24 => (8, 10, 8, 9)  | 25 => (9, 11, 10, 11) | 26 => (12, 14, 0, 1)
  | 27 => (13, 15, 2, 3) | 28 => (16, 18, 4, 5) | _ => (17, 19, 6, 7)

private def edgeV1 (e : Fin 30) : Fin 20 := (edgeData e).1
private def edgeV2 (e : Fin 30) : Fin 20 := (edgeData e).2.1
private def edgeF1 (e : Fin 30) : Fin 12 := (edgeData e).2.2.1
private def edgeF2 (e : Fin 30) : Fin 12 := (edgeData e).2.2.2

private def vertData (i : Fin 20) : (Fin 12 × Fin 20) × (Fin 12 × Fin 20) × (Fin 12 × Fin 20) :=
  match i.val with
  | 0 => ((0, 16), (4, 8), (8, 12))    | 1 => ((1, 18), (4, 9), (10, 12))
  | 2 => ((2, 16), (5, 10), (8, 13))   | 3 => ((3, 18), (5, 11), (10, 13))
  | 4 => ((0, 17), (6, 8), (9, 14))    | 5 => ((1, 19), (6, 9), (11, 14))
  | 6 => ((2, 17), (7, 10), (9, 15))   | 7 => ((3, 19), (7, 11), (11, 15))
  | 8 => ((0, 10), (8, 4), (9, 0))     | 9 => ((1, 11), (10, 5), (11, 1))
  | 10 => ((2, 8), (8, 6), (9, 2))     | 11 => ((3, 9), (10, 7), (11, 3))
  | 12 => ((0, 1), (1, 0), (4, 14))    | 13 => ((2, 3), (3, 2), (5, 15))
  | 14 => ((0, 5), (1, 4), (6, 12))    | 15 => ((2, 7), (3, 6), (7, 13))
  | 16 => ((4, 2), (5, 0), (8, 18))    | 17 => ((6, 6), (7, 4), (9, 19))
  | 18 => ((4, 3), (5, 1), (10, 16))   | _ => ((6, 7), (7, 5), (11, 17))

private def vF1 (i : Fin 20) : Fin 12 := (vertData i).1.1
private def vO1 (i : Fin 20) : Fin 20 := (vertData i).1.2
private def vF2 (i : Fin 20) : Fin 12 := (vertData i).2.1.1
private def vO2 (i : Fin 20) : Fin 20 := (vertData i).2.1.2
private def vF3 (i : Fin 20) : Fin 12 := (vertData i).2.2.1
private def vO3 (i : Fin 20) : Fin 20 := (vertData i).2.2.2

/-! ## Finite Model `DodFace` and Decidable Checks -/

private inductive DodFace
  | empty
  | vert (v : Fin 20)
  | edge (e : Fin 30)
  | facet (f : Fin 12)
  | univ
  deriving DecidableEq

private def dodMem : DodFace → Fin 20 → Bool
  | .empty, _ => false
  | .vert v, i => i == v
  | .edge e, i => i == edgeV1 e || i == edgeV2 e
  | .facet f, i => inFacet f i
  | .univ, _ => true

private lemma dodMem_inj : ∀ d₁ d₂ : DodFace, (∀ i : Fin 20, dodMem d₁ i = dodMem d₂ i) → d₁ = d₂ := by
  have hvv : ∀ v₁ v₂ : Fin 20, (∀ i, (i == v₁) = (i == v₂)) → v₁ = v₂ := by decide
  have hee : ∀ e₁ e₂ : Fin 30, (∀ i, (i == edgeV1 e₁ || i == edgeV2 e₁) = (i == edgeV1 e₂ || i == edgeV2 e₂)) → e₁ = e₂ := by decide
  have hff : ∀ f₁ f₂ : Fin 12, (∀ i, inFacet f₁ i = inFacet f₂ i) → f₁ = f₂ := by decide
  have h_ev : ∀ v : Fin 20, ¬ (∀ i, false = (i == v)) := by decide
  have h_ee : ∀ e : Fin 30, ¬ (∀ i, false = (i == edgeV1 e || i == edgeV2 e)) := by decide
  have h_ef : ∀ f : Fin 12, ¬ (∀ i, false = inFacet f i) := by decide
  have h_eu : ¬ (∀ i : Fin 20, false = true) := by decide
  have h_ve : ∀ v : Fin 20, ∀ e : Fin 30, ¬ (∀ i, (i == v) = (i == edgeV1 e || i == edgeV2 e)) := by decide
  have h_vf : ∀ v : Fin 20, ∀ f : Fin 12, ¬ (∀ i, (i == v) = inFacet f i) := by decide
  have h_vu : ∀ v : Fin 20, ¬ (∀ i, (i == v) = true) := by decide
  have h_ef2 : ∀ e : Fin 30, ∀ f : Fin 12, ¬ (∀ i, (i == edgeV1 e || i == edgeV2 e) = inFacet f i) := by decide
  have h_eu2 : ∀ e : Fin 30, ¬ (∀ i, (i == edgeV1 e || i == edgeV2 e) = true) := by decide
  have h_fu : ∀ f : Fin 12, ¬ (∀ i, inFacet f i = true) := by decide
  rintro (_ | v₁ | e₁ | f₁ | _) (_ | v₂ | e₂ | f₂ | _) h
  all_goals first
    | rfl
    | exact congrArg DodFace.vert (hvv v₁ v₂ h)
    | exact congrArg DodFace.edge (hee e₁ e₂ h)
    | exact congrArg DodFace.facet (hff f₁ f₂ h)
    | exact absurd h (h_ev _)
    | exact absurd (fun i => (h i).symm) (h_ev _)
    | exact absurd h (h_ee _)
    | exact absurd (fun i => (h i).symm) (h_ee _)
    | exact absurd h (h_ef _)
    | exact absurd (fun i => (h i).symm) (h_ef _)
    | exact absurd h h_eu
    | exact absurd (fun i => (h i).symm) h_eu
    | exact absurd h (h_ve _ _)
    | exact absurd (fun i => (h i).symm) (h_ve _ _)
    | exact absurd h (h_vf _ _)
    | exact absurd (fun i => (h i).symm) (h_vf _ _)
    | exact absurd h (h_vu _)
    | exact absurd (fun i => (h i).symm) (h_vu _)
    | exact absurd h (h_ef2 _ _)
    | exact absurd (fun i => (h i).symm) (h_ef2 _ _)
    | exact absurd h (h_eu2 _)
    | exact absurd (fun i => (h i).symm) (h_eu2 _)
    | exact absurd h (h_fu _)
    | exact absurd (fun i => (h i).symm) (h_fu _)

private instance : PartialOrder DodFace where
  le a b := ∀ i : Fin 20, dodMem a i = true → dodMem b i = true
  le_refl _ _ h := h
  le_trans _ _ _ h1 h2 i hi := h2 i (h1 i hi)
  le_antisymm a b h1 h2 := dodMem_inj a b fun i => by
    cases ha : dodMem a i <;> cases hb : dodMem b i
    · rfl
    · exact absurd (h2 i hb) (by simp [ha])
    · exact absurd (h1 i ha) (by simp [hb])
    · rfl

private lemma facet_dot_lt : ∀ (k : Fin 12) (i : Fin 20),
    inFacet k i = false → (dotZ (normZ k) (vertZ i)).lt ⟨1, 1⟩ = true := by decide

private lemma edge_inter_facets : ∀ (e : Fin 30) (i : Fin 20),
    (inFacet (edgeF1 e) i && inFacet (edgeF2 e) i) = dodMem (.edge e) i := by decide

private lemma vert_inter_facets : ∀ (v : Fin 20) (i : Fin 20),
    (inFacet (vF1 v) i && inFacet (vF2 v) i && inFacet (vF3 v) i) = (i == v) := by decide

private lemma biorthogonal_matrix : ∀ (v : Fin 20) (a b : Fin 3),
    (((normZ (vF1 v) a).mul ((vertZ v b).sub (vertZ (vO1 v) b))).add
      (((normZ (vF2 v) a).mul ((vertZ v b).sub (vertZ (vO2 v) b))).add
        ((normZ (vF3 v) a).mul ((vertZ v b).sub (vertZ (vO3 v) b))))) =
    (if a == b then ⟨2, 0⟩ else ⟨0, 0⟩) := by decide

private lemma vert_in_own_facets : ∀ v : Fin 20,
    inFacet (vF1 v) v = true ∧ inFacet (vF2 v) v = true ∧ inFacet (vF3 v) v = true := by decide

private lemma cone_face_exists : ∀ (v : Fin 20) (b1 b2 b3 : Bool),
    (b1 || b2 || b3) = true →
    (∃ f : Fin 12, ∀ i : Fin 20,
      ((if b1 then inFacet (vF1 v) i else true) &&
       (if b2 then inFacet (vF2 v) i else true) &&
       (if b3 then inFacet (vF3 v) i else true)) = inFacet f i) ∨
    (∃ e : Fin 30, ∀ i : Fin 20,
      ((if b1 then inFacet (vF1 v) i else true) &&
       (if b2 then inFacet (vF2 v) i else true) &&
       (if b3 then inFacet (vF3 v) i else true)) = dodMem (.edge e) i) ∨
    (∀ i : Fin 20,
      ((if b1 then inFacet (vF1 v) i else true) &&
       (if b2 then inFacet (vF2 v) i else true) &&
       (if b3 then inFacet (vF3 v) i else true)) = (i == v)) := by decide

/-! ## Real Embedding of Vertices and Normals -/

private noncomputable def vertR (i : Fin 20) : Space :=
  WithLp.toLp 2 (fun j => (vertZ i j).toReal)

private noncomputable def normR (k : Fin 12) : Space :=
  WithLp.toLp 2 (fun j => (normZ k j).toReal)

private lemma inner_normR_vertR (k : Fin 12) (i : Fin 20) :
    ⟪normR k, vertR i⟫ = (dotZ (normZ k) (vertZ i)).toReal := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, normR, vertR,
    dotZ, ZPhi.toReal_add, ZPhi.toReal_mul]
  ring

private lemma inner_normR_vertR_eq {k : Fin 12} {i : Fin 20} (h : inFacet k i = true) :
    ⟪normR k, vertR i⟫ = 1 + phi := by
  rw [inner_normR_vertR]
  have heq : dotZ (normZ k) (vertZ i) = ⟨1, 1⟩ := by simpa [inFacet] using h
  rw [heq]; simp [ZPhi.toReal]

private lemma inner_normR_vertR_lt {k : Fin 12} {i : Fin 20} (h : inFacet k i = false) :
    ⟪normR k, vertR i⟫ < 1 + phi := by
  rw [inner_normR_vertR]
  have hlt := ZPhi.toReal_lt_of_lt (facet_dot_lt k i h)
  simpa [ZPhi.toReal] using hlt

private lemma inner_normR_vertR_le (k : Fin 12) (i : Fin 20) :
    ⟪normR k, vertR i⟫ ≤ 1 + phi := by
  cases h : inFacet k i
  · exact (inner_normR_vertR_lt h).le
  · exact (inner_normR_vertR_eq h).le

private lemma vertR_eq_of_coords {x : Space} {i : Fin 20}
    (h0 : (vertZ i 0).toReal = x 0) (h1 : (vertZ i 1).toReal = x 1) (h2 : (vertZ i 2).toReal = x 2) :
    vertR i = x := by
  ext j; fin_cases j
  · exact h0
  · exact h1
  · exact h2

private lemma dod_verts_sub_range {x : Space}
    (hx : (∀ i, x i ∈ ({-1, 1} : Set ℝ)) ∨
      ∃ u ∈ ({-1, 1} : Set ℝ), ∃ v ∈ ({-1, 1} : Set ℝ),
        (x 0 = 0 ∧ x 1 = u / phi ∧ x 2 = v * phi) ∨
        (x 0 = u / phi ∧ x 1 = v * phi ∧ x 2 = 0) ∨
        (x 0 = v * phi ∧ x 1 = 0 ∧ x 2 = u / phi)) :
    x ∈ Set.range vertR := by
  have hinv_pos : (1 : ℝ) / phi = phi - 1 := by rw [one_div, inv_phi]
  have hinv_neg : (-1 : ℝ) / phi = 1 - phi := by rw [neg_div, hinv_pos]; ring
  rcases hx with hcube | ⟨u, hu, v, hv, hA | hB | hC⟩
  · have h0 := hcube 0; have h1 := hcube 1; have h2 := hcube 2
    simp only [mem_insert_iff, mem_singleton_iff] at h0 h1 h2
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ⟨0, vertR_eq_of_coords (by simp [vertZ, ZPhi.toReal, h0]) (by simp [vertZ, ZPhi.toReal, h1]) (by simp [vertZ, ZPhi.toReal, h2])⟩
    · exact ⟨1, vertR_eq_of_coords (by simp [vertZ, ZPhi.toReal, h0]) (by simp [vertZ, ZPhi.toReal, h1]) (by simp [vertZ, ZPhi.toReal, h2])⟩
    · exact ⟨2, vertR_eq_of_coords (by simp [vertZ, ZPhi.toReal, h0]) (by simp [vertZ, ZPhi.toReal, h1]) (by simp [vertZ, ZPhi.toReal, h2])⟩
    · exact ⟨3, vertR_eq_of_coords (by simp [vertZ, ZPhi.toReal, h0]) (by simp [vertZ, ZPhi.toReal, h1]) (by simp [vertZ, ZPhi.toReal, h2])⟩
    · exact ⟨4, vertR_eq_of_coords (by simp [vertZ, ZPhi.toReal, h0]) (by simp [vertZ, ZPhi.toReal, h1]) (by simp [vertZ, ZPhi.toReal, h2])⟩
    · exact ⟨5, vertR_eq_of_coords (by simp [vertZ, ZPhi.toReal, h0]) (by simp [vertZ, ZPhi.toReal, h1]) (by simp [vertZ, ZPhi.toReal, h2])⟩
    · exact ⟨6, vertR_eq_of_coords (by simp [vertZ, ZPhi.toReal, h0]) (by simp [vertZ, ZPhi.toReal, h1]) (by simp [vertZ, ZPhi.toReal, h2])⟩
    · exact ⟨7, vertR_eq_of_coords (by simp [vertZ, ZPhi.toReal, h0]) (by simp [vertZ, ZPhi.toReal, h1]) (by simp [vertZ, ZPhi.toReal, h2])⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at hu hv
    rcases hA with ⟨h0, h1, h2⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨8, vertR_eq_of_coords (by simp [vertZ, ZPhi.toReal, h0]) (by rw [h1, hinv_neg]; simp [vertZ, ZPhi.toReal]; ring) (by rw [h2]; simp [vertZ, ZPhi.toReal])⟩
    · exact ⟨9, vertR_eq_of_coords (by simp [vertZ, ZPhi.toReal, h0]) (by rw [h1, hinv_neg]; simp [vertZ, ZPhi.toReal]; ring) (by rw [h2]; simp [vertZ, ZPhi.toReal])⟩
    · exact ⟨10, vertR_eq_of_coords (by simp [vertZ, ZPhi.toReal, h0]) (by rw [h1, hinv_pos]; simp [vertZ, ZPhi.toReal]; ring) (by rw [h2]; simp [vertZ, ZPhi.toReal])⟩
    · exact ⟨11, vertR_eq_of_coords (by simp [vertZ, ZPhi.toReal, h0]) (by rw [h1, hinv_pos]; simp [vertZ, ZPhi.toReal]; ring) (by rw [h2]; simp [vertZ, ZPhi.toReal])⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at hu hv
    rcases hB with ⟨h0, h1, h2⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨12, vertR_eq_of_coords (by rw [h0, hinv_neg]; simp [vertZ, ZPhi.toReal]; ring) (by rw [h1]; simp [vertZ, ZPhi.toReal]) (by simp [vertZ, ZPhi.toReal, h2])⟩
    · exact ⟨13, vertR_eq_of_coords (by rw [h0, hinv_neg]; simp [vertZ, ZPhi.toReal]; ring) (by rw [h1]; simp [vertZ, ZPhi.toReal]) (by simp [vertZ, ZPhi.toReal, h2])⟩
    · exact ⟨14, vertR_eq_of_coords (by rw [h0, hinv_pos]; simp [vertZ, ZPhi.toReal]; ring) (by rw [h1]; simp [vertZ, ZPhi.toReal]) (by simp [vertZ, ZPhi.toReal, h2])⟩
    · exact ⟨15, vertR_eq_of_coords (by rw [h0, hinv_pos]; simp [vertZ, ZPhi.toReal]; ring) (by rw [h1]; simp [vertZ, ZPhi.toReal]) (by simp [vertZ, ZPhi.toReal, h2])⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at hu hv
    rcases hC with ⟨h0, h1, h2⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨16, vertR_eq_of_coords (by rw [h0]; simp [vertZ, ZPhi.toReal]) (by simp [vertZ, ZPhi.toReal, h1]) (by rw [h2, hinv_neg]; simp [vertZ, ZPhi.toReal]; ring)⟩
    · exact ⟨17, vertR_eq_of_coords (by rw [h0]; simp [vertZ, ZPhi.toReal]) (by simp [vertZ, ZPhi.toReal, h1]) (by rw [h2, hinv_neg]; simp [vertZ, ZPhi.toReal]; ring)⟩
    · exact ⟨18, vertR_eq_of_coords (by rw [h0]; simp [vertZ, ZPhi.toReal]) (by simp [vertZ, ZPhi.toReal, h1]) (by rw [h2, hinv_pos]; simp [vertZ, ZPhi.toReal]; ring)⟩
    · exact ⟨19, vertR_eq_of_coords (by rw [h0]; simp [vertZ, ZPhi.toReal]) (by simp [vertZ, ZPhi.toReal, h1]) (by rw [h2, hinv_pos]; simp [vertZ, ZPhi.toReal]; ring)⟩

private lemma range_sub_dod_verts_aux (i : Fin 20) (hi : i.val < 8) :
    ∀ j, vertR i j ∈ ({-1, 1} : Set ℝ) := by
  have h1 : ∀ (k : Fin 20), k.val < 8 → ∀ j : Fin 3, vertZ k j = ⟨-1, 0⟩ ∨ vertZ k j = ⟨1, 0⟩ := by decide
  intro j
  rcases h1 i hi j with h | h <;> simp [vertR, h, ZPhi.toReal]

private lemma range_sub_dod_verts_golden {i : Fin 20} {u v : ℝ} (hu : u ∈ ({-1, 1} : Set ℝ))
    (hv : v ∈ ({-1, 1} : Set ℝ))
    (h : (vertR i 0 = 0 ∧ vertR i 1 = u / phi ∧ vertR i 2 = v * phi) ∨
         (vertR i 0 = u / phi ∧ vertR i 1 = v * phi ∧ vertR i 2 = 0) ∨
         (vertR i 0 = v * phi ∧ vertR i 1 = 0 ∧ vertR i 2 = u / phi)) :
    (∀ j, vertR i j ∈ ({-1, 1} : Set ℝ)) ∨
      ∃ u ∈ ({-1, 1} : Set ℝ), ∃ v ∈ ({-1, 1} : Set ℝ),
        (vertR i 0 = 0 ∧ vertR i 1 = u / phi ∧ vertR i 2 = v * phi) ∨
        (vertR i 0 = u / phi ∧ vertR i 1 = v * phi ∧ vertR i 2 = 0) ∨
        (vertR i 0 = v * phi ∧ vertR i 1 = 0 ∧ vertR i 2 = u / phi) :=
  Or.inr ⟨u, hu, v, hv, h⟩

private lemma vertR_coord_eq (i : Fin 20) (j : Fin 3) (a b : ℤ) (h : vertZ i j = ⟨a, b⟩) :
    vertR i j = (a : ℝ) + (b : ℝ) * phi := by
  change (vertZ i j).toReal = _
  rw [h]; rfl

private lemma range_sub_dod_verts (i : Fin 20) :
    (∀ j, vertR i j ∈ ({-1, 1} : Set ℝ)) ∨
      ∃ u ∈ ({-1, 1} : Set ℝ), ∃ v ∈ ({-1, 1} : Set ℝ),
        (vertR i 0 = 0 ∧ vertR i 1 = u / phi ∧ vertR i 2 = v * phi) ∨
        (vertR i 0 = u / phi ∧ vertR i 1 = v * phi ∧ vertR i 2 = 0) ∨
        (vertR i 0 = v * phi ∧ vertR i 1 = 0 ∧ vertR i 2 = u / phi) := by
  by_cases h8 : i.val < 8
  · exact Or.inl (range_sub_dod_verts_aux i h8)
  · have hinv_pos : (1 : ℝ) / phi = phi - 1 := by rw [one_div, inv_phi]
    have hinv_neg : (-1 : ℝ) / phi = 1 - phi := by rw [neg_div, hinv_pos]; ring
    have hm1 : (-1 : ℝ) ∈ ({-1, 1} : Set ℝ) := Or.inl rfl
    have hp1 : (1 : ℝ) ∈ ({-1, 1} : Set ℝ) := Or.inr rfl
    have hcases : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨
        i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 :=
      (show ∀ k : Fin 20, ¬ k.val < 8 → k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨
        k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 by decide) i h8
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact range_sub_dod_verts_golden hm1 hm1 (Or.inl ⟨by rw [vertR_coord_eq 8 0 0 0 rfl]; norm_num, by rw [vertR_coord_eq 8 1 1 (-1) rfl, hinv_neg]; push_cast; ring, by rw [vertR_coord_eq 8 2 0 (-1) rfl]; push_cast; ring⟩)
    · exact range_sub_dod_verts_golden hm1 hp1 (Or.inl ⟨by rw [vertR_coord_eq 9 0 0 0 rfl]; norm_num, by rw [vertR_coord_eq 9 1 1 (-1) rfl, hinv_neg]; push_cast; ring, by rw [vertR_coord_eq 9 2 0 1 rfl]; push_cast; ring⟩)
    · exact range_sub_dod_verts_golden hp1 hm1 (Or.inl ⟨by rw [vertR_coord_eq 10 0 0 0 rfl]; norm_num, by rw [vertR_coord_eq 10 1 (-1) 1 rfl, hinv_pos]; push_cast; ring, by rw [vertR_coord_eq 10 2 0 (-1) rfl]; push_cast; ring⟩)
    · exact range_sub_dod_verts_golden hp1 hp1 (Or.inl ⟨by rw [vertR_coord_eq 11 0 0 0 rfl]; norm_num, by rw [vertR_coord_eq 11 1 (-1) 1 rfl, hinv_pos]; push_cast; ring, by rw [vertR_coord_eq 11 2 0 1 rfl]; push_cast; ring⟩)
    · exact range_sub_dod_verts_golden hm1 hm1 (Or.inr (Or.inl ⟨by rw [vertR_coord_eq 12 0 1 (-1) rfl, hinv_neg]; push_cast; ring, by rw [vertR_coord_eq 12 1 0 (-1) rfl]; push_cast; ring, by rw [vertR_coord_eq 12 2 0 0 rfl]; norm_num⟩))
    · exact range_sub_dod_verts_golden hm1 hp1 (Or.inr (Or.inl ⟨by rw [vertR_coord_eq 13 0 1 (-1) rfl, hinv_neg]; push_cast; ring, by rw [vertR_coord_eq 13 1 0 1 rfl]; push_cast; ring, by rw [vertR_coord_eq 13 2 0 0 rfl]; norm_num⟩))
    · exact range_sub_dod_verts_golden hp1 hm1 (Or.inr (Or.inl ⟨by rw [vertR_coord_eq 14 0 (-1) 1 rfl, hinv_pos]; push_cast; ring, by rw [vertR_coord_eq 14 1 0 (-1) rfl]; push_cast; ring, by rw [vertR_coord_eq 14 2 0 0 rfl]; norm_num⟩))
    · exact range_sub_dod_verts_golden hp1 hp1 (Or.inr (Or.inl ⟨by rw [vertR_coord_eq 15 0 (-1) 1 rfl, hinv_pos]; push_cast; ring, by rw [vertR_coord_eq 15 1 0 1 rfl]; push_cast; ring, by rw [vertR_coord_eq 15 2 0 0 rfl]; norm_num⟩))
    · exact range_sub_dod_verts_golden hm1 hm1 (Or.inr (Or.inr ⟨by rw [vertR_coord_eq 16 0 0 (-1) rfl]; push_cast; ring, by rw [vertR_coord_eq 16 1 0 0 rfl]; norm_num, by rw [vertR_coord_eq 16 2 1 (-1) rfl, hinv_neg]; push_cast; ring⟩))
    · exact range_sub_dod_verts_golden hm1 hp1 (Or.inr (Or.inr ⟨by rw [vertR_coord_eq 17 0 0 1 rfl]; push_cast; ring, by rw [vertR_coord_eq 17 1 0 0 rfl]; norm_num, by rw [vertR_coord_eq 17 2 1 (-1) rfl, hinv_neg]; push_cast; ring⟩))
    · exact range_sub_dod_verts_golden hp1 hm1 (Or.inr (Or.inr ⟨by rw [vertR_coord_eq 18 0 0 (-1) rfl]; push_cast; ring, by rw [vertR_coord_eq 18 1 0 0 rfl]; norm_num, by rw [vertR_coord_eq 18 2 (-1) 1 rfl, hinv_pos]; push_cast; ring⟩))
    · exact range_sub_dod_verts_golden hp1 hp1 (Or.inr (Or.inr ⟨by rw [vertR_coord_eq 19 0 0 1 rfl]; push_cast; ring, by rw [vertR_coord_eq 19 1 0 0 rfl]; norm_num, by rw [vertR_coord_eq 19 2 (-1) 1 rfl, hinv_pos]; push_cast; ring⟩))

private lemma dod_verts_eq_range :
    {x : Space | (∀ i, x i ∈ ({-1, 1} : Set ℝ)) ∨
      ∃ u ∈ ({-1, 1} : Set ℝ), ∃ v ∈ ({-1, 1} : Set ℝ),
        (x 0 = 0 ∧ x 1 = u / phi ∧ x 2 = v * phi) ∨
        (x 0 = u / phi ∧ x 1 = v * phi ∧ x 2 = 0) ∨
        (x 0 = v * phi ∧ x 1 = 0 ∧ x 2 = u / phi)} = Set.range vertR := by
  ext x
  exact ⟨dod_verts_sub_range, fun ⟨i, hi⟩ => hi ▸ range_sub_dod_verts i⟩

private lemma regularDodecahedron_eq_hull :
    regularDodecahedron = convexHull ℝ (Set.range vertR) := by
  unfold regularDodecahedron
  exact congrArg (convexHull ℝ) dod_verts_eq_range

/-! ## Order Isomorphism `DodFace ≃o Faces regularDodecahedron` -/

private noncomputable def dodFaceSet (d : DodFace) : Set Space :=
  convexHull ℝ (vertR '' {i : Fin 20 | dodMem d i = true})

private lemma toExposed_eq_hull_of_strict {w : Space} {M : ℝ} {S : Set (Fin 20)}
    (hSne : S.Nonempty)
    (heq : ∀ i ∈ S, ⟪w, vertR i⟫ = M)
    (hlt : ∀ i ∉ S, ⟪w, vertR i⟫ < M) :
    (innerSL ℝ w).toExposed regularDodecahedron = convexHull ℝ (vertR '' S) ∧
    (∀ i : Fin 20, vertR i ∈ convexHull ℝ (vertR '' S) ↔ i ∈ S) := by
  have hle : ∀ x ∈ Set.range vertR, innerSL ℝ w x ≤ M := by
    rintro _ ⟨i, rfl⟩
    change ⟪w, vertR i⟫ ≤ M
    by_cases hi : i ∈ S
    · exact (heq i hi).le
    · exact (hlt i hi).le
  have hall : ∀ x ∈ regularDodecahedron, innerSL ℝ w x ≤ M := by
    rw [regularDodecahedron_eq_hull]
    exact linear_bound_hull (innerSL ℝ w) hle
  obtain ⟨i₀, hi₀⟩ := hSne
  have hi₀_mem : vertR i₀ ∈ regularDodecahedron := by
    rw [regularDodecahedron_eq_hull]
    exact subset_convexHull ℝ _ ⟨i₀, rfl⟩
  have hF_inter : Set.range vertR ∩ (innerSL ℝ w).toExposed regularDodecahedron = vertR '' S := by
    ext x
    constructor
    · rintro ⟨⟨i, rfl⟩, hxF⟩
      refine ⟨i, ?_, rfl⟩
      by_contra hi
      have h1 : ⟪w, vertR i⟫ < M := hlt i hi
      have h2 : M ≤ ⟪w, vertR i⟫ := by
        have := hxF.2 (vertR i₀) hi₀_mem
        change ⟪w, vertR i₀⟫ ≤ ⟪w, vertR i⟫ at this
        rwa [heq i₀ hi₀] at this
      linarith
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_, ?_⟩
      · rw [regularDodecahedron_eq_hull]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
      · intro y hy
        change innerSL ℝ w y ≤ ⟪w, vertR i⟫
        rw [heq i hi]
        exact hall y hy
  have hF_eq : (innerSL ℝ w).toExposed regularDodecahedron = convexHull ℝ (vertR '' S) := by
    have hexp : IsExposed ℝ (convexHull ℝ (Set.range vertR)) ((innerSL ℝ w).toExposed regularDodecahedron) := by
      rw [← regularDodecahedron_eq_hull]
      exact ContinuousLinearMap.toExposed.isExposed
    rw [exposed_eq_generated hexp, hF_inter]
  refine ⟨hF_eq, fun i => ?_⟩
  constructor
  · intro hi
    rw [← hF_eq] at hi
    have hmem : vertR i ∈ Set.range vertR ∩ (innerSL ℝ w).toExposed regularDodecahedron := ⟨⟨i, rfl⟩, hi⟩
    rw [hF_inter] at hmem
    rcases hmem with ⟨j, hj, hji⟩
    by_contra hiS
    have h1 : ⟪w, vertR i⟫ < M := hlt i hiS
    rw [← hji, heq j hj] at h1
    exact lt_irrefl M h1
  · intro hi
    exact subset_convexHull ℝ _ ⟨i, hi, rfl⟩

private lemma dodFaceSet_isExposed_and_mem (d : DodFace) :
    IsExposed ℝ regularDodecahedron (dodFaceSet d) ∧
    (∀ i : Fin 20, vertR i ∈ dodFaceSet d ↔ dodMem d i = true) := by
  cases d with
  | empty =>
    have hempty : dodFaceSet .empty = ∅ := by simp [dodFaceSet, dodMem]
    rw [hempty]
    exact ⟨isExposed_empty, fun i => by simp [dodMem]⟩
  | univ =>
    have huniv : dodFaceSet .univ = regularDodecahedron := by
      rw [regularDodecahedron_eq_hull]
      simp [dodFaceSet, dodMem]
    rw [huniv]
    exact ⟨IsExposed.refl _, fun i => by
      simp only [dodMem, iff_true]
      rw [regularDodecahedron_eq_hull]
      exact subset_convexHull ℝ _ ⟨i, rfl⟩⟩
  | facet k =>
    have hne : {i : Fin 20 | dodMem (.facet k) i = true}.Nonempty := by
      have : ∀ f : Fin 12, ∃ i : Fin 20, inFacet f i = true := by decide
      obtain ⟨i, hi⟩ := this k
      exact ⟨i, hi⟩
    have h := toExposed_eq_hull_of_strict (w := normR k) (M := 1 + phi) hne
      (fun i hi => inner_normR_vertR_eq hi)
      (fun i hi => inner_normR_vertR_lt (by simpa [dodMem] using hi))
    exact ⟨by change IsExposed ℝ regularDodecahedron (convexHull ℝ _); rw [← h.1]; exact ContinuousLinearMap.toExposed.isExposed, h.2⟩
  | edge e =>
    have hne : {i : Fin 20 | dodMem (.edge e) i = true}.Nonempty :=
      ⟨edgeV1 e, by simp [dodMem]⟩
    have h := toExposed_eq_hull_of_strict
      (w := normR (edgeF1 e) + normR (edgeF2 e)) (M := 2 * (1 + phi)) hne
      (fun i hi => by
        have h12 : inFacet (edgeF1 e) i = true ∧ inFacet (edgeF2 e) i = true := by
          have := edge_inter_facets e i
          rw [hi] at this
          simpa using this
        rw [inner_add_left, inner_normR_vertR_eq h12.1, inner_normR_vertR_eq h12.2]
        ring)
      (fun i hi => by
        have hfalse : (inFacet (edgeF1 e) i && inFacet (edgeF2 e) i) = false := by
          rw [edge_inter_facets e i]
          cases hm : dodMem (.edge e) i
          · rfl
          · exact (hi hm).elim
        rw [inner_add_left]
        rcases Bool.and_eq_false_iff.mp hfalse with h1 | h2
        · linarith [inner_normR_vertR_lt h1, inner_normR_vertR_le (edgeF2 e) i]
        · linarith [inner_normR_vertR_le (edgeF1 e) i, inner_normR_vertR_lt h2])
    exact ⟨by change IsExposed ℝ regularDodecahedron (convexHull ℝ _); rw [← h.1]; exact ContinuousLinearMap.toExposed.isExposed, h.2⟩
  | vert v =>
    have hne : {i : Fin 20 | dodMem (.vert v) i = true}.Nonempty :=
      ⟨v, by simp [dodMem]⟩
    have h := toExposed_eq_hull_of_strict
      (w := normR (vF1 v) + normR (vF2 v) + normR (vF3 v)) (M := 3 * (1 + phi)) hne
      (fun i hi => by
        have h123 : inFacet (vF1 v) i = true ∧ inFacet (vF2 v) i = true ∧ inFacet (vF3 v) i = true := by
          have := vert_inter_facets v i
          have hiv : (i == v) = true := hi
          rw [hiv] at this
          simpa [and_assoc] using this
        rw [inner_add_left, inner_add_left, inner_normR_vertR_eq h123.1,
          inner_normR_vertR_eq h123.2.1, inner_normR_vertR_eq h123.2.2]
        ring)
      (fun i hi => by
        have hfalse : (inFacet (vF1 v) i && inFacet (vF2 v) i && inFacet (vF3 v) i) = false := by
          rw [vert_inter_facets v i]
          cases hm : (i == v)
          · rfl
          · exact (hi hm).elim
        rw [inner_add_left, inner_add_left]
        rcases Bool.and_eq_false_iff.mp hfalse with h12 | h3
        · rcases Bool.and_eq_false_iff.mp h12 with h1 | h2
          · linarith [inner_normR_vertR_lt h1, inner_normR_vertR_le (vF2 v) i, inner_normR_vertR_le (vF3 v) i]
          · linarith [inner_normR_vertR_le (vF1 v) i, inner_normR_vertR_lt h2, inner_normR_vertR_le (vF3 v) i]
        · linarith [inner_normR_vertR_le (vF1 v) i, inner_normR_vertR_le (vF2 v) i, inner_normR_vertR_lt h3])
    exact ⟨by change IsExposed ℝ regularDodecahedron (convexHull ℝ _); rw [← h.1]; exact ContinuousLinearMap.toExposed.isExposed, h.2⟩

/-- Biorthogonal decomposition of any vector `w : Space` at any vertex `v : Fin 20`. -/
private lemma biorthogonal_decomp (v : Fin 20) (w : Space) :
    (2 : ℝ) • w =
      ⟪w, vertR v - vertR (vO1 v)⟫ • normR (vF1 v) +
      ⟪w, vertR v - vertR (vO2 v)⟫ • normR (vF2 v) +
      ⟪w, vertR v - vertR (vO3 v)⟫ • normR (vF3 v) := by
  ext a
  have hmat : ∀ b : Fin 3,
      (normR (vF1 v) a) * (vertR v b - vertR (vO1 v) b) +
      (normR (vF2 v) a) * (vertR v b - vertR (vO2 v) b) +
      (normR (vF3 v) a) * (vertR v b - vertR (vO3 v) b) =
      if a = b then 2 else 0 := by
    intro b
    have hz := congrArg ZPhi.toReal (biorthogonal_matrix v a b)
    simp only [ZPhi.toReal_add, ZPhi.toReal_mul, ZPhi.toReal_sub] at hz
    have hrhs : (if a == b then (⟨2, 0⟩ : ZPhi) else ⟨0, 0⟩).toReal = if a = b then 2 else 0 := by
      by_cases hab : a = b
      · subst hab; simp [ZPhi.toReal]
      · simp [hab, ZPhi.toReal]
    rw [hrhs] at hz
    simpa [normR, vertR, add_assoc] using hz
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, PiLp.inner_apply,
    Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  rcases ha with rfl | rfl | rfl
  · have h0 := hmat 0; have h1 := hmat 1; have h2 := hmat 2
    simp at h0 h1 h2
    linear_combination -w 0 * h0 - w 1 * h1 - w 2 * h2
  · have h0 := hmat 0; have h1 := hmat 1; have h2 := hmat 2
    simp at h0 h1 h2
    linear_combination -w 0 * h0 - w 1 * h1 - w 2 * h2
  · have h0 := hmat 0; have h1 := hmat 1; have h2 := hmat 2
    simp at h0 h1 h2
    linear_combination -w 0 * h0 - w 1 * h1 - w 2 * h2

/-- Completeness: every exposed face of `regularDodecahedron` is `dodFaceSet d` for some `d`. -/
private lemma dodFaceSet_surjective (F : Set Space) (hF : IsExposed ℝ regularDodecahedron F) :
    ∃ d : DodFace, dodFaceSet d = F := by
  by_cases hne : F.Nonempty
  · obtain ⟨l, hl⟩ := hF hne
    change F = l.toExposed regularDodecahedron at hl
    -- Represent `l` as `innerSL ℝ w`.
    let w : Space := (InnerProductSpace.toDual ℝ Space).symm l
    have hw : ∀ x : Space, l x = ⟪w, x⟫ := fun x => by
      have h1 : (InnerProductSpace.toDual ℝ Space) w = l :=
        (InnerProductSpace.toDual ℝ Space).apply_symm_apply l
      rw [← h1]
      exact InnerProductSpace.toDual_apply_apply
    by_cases hw0 : w = 0
    · refine ⟨.univ, ?_⟩
      have hF_eq : F = regularDodecahedron := by
        rw [hl]; ext x; simp [ContinuousLinearMap.toExposed, hw, hw0]
      rw [hF_eq, regularDodecahedron_eq_hull]
      simp [dodFaceSet, dodMem]
    · -- Pick a vertex `v : Fin 20` maximizing `⟪w, vertR i⟫`.
      obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 20 => ⟪w, vertR i⟫)
        ⟨0, Finset.mem_univ 0⟩
      set lam1 : ℝ := ⟪w, vertR v - vertR (vO1 v)⟫
      set lam2 : ℝ := ⟪w, vertR v - vertR (vO2 v)⟫
      set lam3 : ℝ := ⟪w, vertR v - vertR (vO3 v)⟫
      have hlam1 : 0 ≤ lam1 := by
        dsimp only [lam1]; rw [inner_sub_right]; linarith [hv_max (vO1 v) (Finset.mem_univ _)]
      have hlam2 : 0 ≤ lam2 := by
        dsimp only [lam2]; rw [inner_sub_right]; linarith [hv_max (vO2 v) (Finset.mem_univ _)]
      have hlam3 : 0 ≤ lam3 := by
        dsimp only [lam3]; rw [inner_sub_right]; linarith [hv_max (vO3 v) (Finset.mem_univ _)]
      have hdecomp : (2 : ℝ) • w = lam1 • normR (vF1 v) + lam2 • normR (vF2 v) + lam3 • normR (vF3 v) :=
        biorthogonal_decomp v w
      -- Not all three `lam_r` are zero (since `w ≠ 0`).
      have hnotall : lam1 > 0 ∨ lam2 > 0 ∨ lam3 > 0 := by
        by_contra hall
        push Not at hall
        have h1 : lam1 = 0 := le_antisymm hall.1 hlam1
        have h2 : lam2 = 0 := le_antisymm hall.2.1 hlam2
        have h3 : lam3 = 0 := le_antisymm hall.2.2 hlam3
        rw [h1, h2, h3, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hdecomp
        exact hw0 ((smul_eq_zero.mp hdecomp).resolve_left (by norm_num))
      classical
      let b1 : Bool := decide (0 < lam1)
      let b2 : Bool := decide (0 < lam2)
      let b3 : Bool := decide (0 < lam3)
      have hb_or : (b1 || b2 || b3) = true := by
        rcases hnotall with h | h | h <;> simp [b1, b2, b3, h]
      -- Find the `DodFace` corresponding to `(b1, b2, b3)`.
      have hcone := cone_face_exists v b1 b2 b3 hb_or
      obtain ⟨d, hd_spec⟩ : ∃ d : DodFace, ∀ i : Fin 20,
          ((if b1 then inFacet (vF1 v) i else true) &&
           (if b2 then inFacet (vF2 v) i else true) &&
           (if b3 then inFacet (vF3 v) i else true)) = dodMem d i := by
        rcases hcone with ⟨f, hf⟩ | ⟨e, he⟩ | hv'
        · exact ⟨.facet f, hf⟩
        · exact ⟨.edge e, he⟩
        · exact ⟨.vert v, hv'⟩
      -- Show `argmax_i ⟪w, vertR i⟫ = {i | dodMem d i = true}`!
      have hv_in := vert_in_own_facets v
      have hinner_diff : ∀ i : Fin 20,
          2 * (⟪w, vertR v⟫ - ⟪w, vertR i⟫) =
            lam1 * ((1 + phi) - ⟪normR (vF1 v), vertR i⟫) +
            lam2 * ((1 + phi) - ⟪normR (vF2 v), vertR i⟫) +
            lam3 * ((1 + phi) - ⟪normR (vF3 v), vertR i⟫) := by
        intro i
        have h1 : ⟪(2 : ℝ) • w, vertR v - vertR i⟫ = 2 * (⟪w, vertR v⟫ - ⟪w, vertR i⟫) := by
          rw [real_inner_smul_left, inner_sub_right]
        rw [← h1, hdecomp, inner_add_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          inner_sub_right, inner_sub_right, inner_sub_right,
          inner_normR_vertR_eq hv_in.1, inner_normR_vertR_eq hv_in.2.1, inner_normR_vertR_eq hv_in.2.2]
      have hargmax : ∀ i : Fin 20, ⟪w, vertR i⟫ = ⟪w, vertR v⟫ ↔ dodMem d i = true := by
        intro i
        rw [← hd_spec i]
        have hd1 : 0 ≤ (1 + phi) - ⟪normR (vF1 v), vertR i⟫ := by linarith [inner_normR_vertR_le (vF1 v) i]
        have hd2 : 0 ≤ (1 + phi) - ⟪normR (vF2 v), vertR i⟫ := by linarith [inner_normR_vertR_le (vF2 v) i]
        have hd3 : 0 ≤ (1 + phi) - ⟪normR (vF3 v), vertR i⟫ := by linarith [inner_normR_vertR_le (vF3 v) i]
        have hterm : ∀ (k : Fin 12) (lam : ℝ) (hlam : 0 ≤ lam),
            lam * ((1 + phi) - ⟪normR k, vertR i⟫) = 0 ↔
            (if decide (0 < lam) then inFacet k i else true) = true := by
          intro k lam hlam
          by_cases hp : 0 < lam
          · simp only [hp, decide_true, ↓reduceIte]
            constructor
            · intro h0
              have hsub0 : (1 + phi) - ⟪normR k, vertR i⟫ = 0 := (mul_eq_zero.mp h0).resolve_left hp.ne'
              cases hk : inFacet k i
              · linarith [inner_normR_vertR_lt hk]
              · rfl
            · intro hk
              rw [inner_normR_vertR_eq hk, sub_self, mul_zero]
          · have h0 : lam = 0 := le_antisymm (not_lt.mp hp) hlam
            simp [h0]
        constructor
        · intro heq
          have hsum0 : lam1 * ((1 + phi) - ⟪normR (vF1 v), vertR i⟫) +
              lam2 * ((1 + phi) - ⟪normR (vF2 v), vertR i⟫) +
              lam3 * ((1 + phi) - ⟪normR (vF3 v), vertR i⟫) = 0 := by
            rw [← hinner_diff i, heq, sub_self, mul_zero]
          have t1 : 0 ≤ lam1 * ((1 + phi) - ⟪normR (vF1 v), vertR i⟫) := mul_nonneg hlam1 hd1
          have t2 : 0 ≤ lam2 * ((1 + phi) - ⟪normR (vF2 v), vertR i⟫) := mul_nonneg hlam2 hd2
          have t3 : 0 ≤ lam3 * ((1 + phi) - ⟪normR (vF3 v), vertR i⟫) := mul_nonneg hlam3 hd3
          have e1 : lam1 * ((1 + phi) - ⟪normR (vF1 v), vertR i⟫) = 0 := by linarith
          have e2 : lam2 * ((1 + phi) - ⟪normR (vF2 v), vertR i⟫) = 0 := by linarith
          have e3 : lam3 * ((1 + phi) - ⟪normR (vF3 v), vertR i⟫) = 0 := by linarith
          simp only [Bool.and_eq_true]
          exact ⟨⟨(hterm _ _ hlam1).mp e1, (hterm _ _ hlam2).mp e2⟩, (hterm _ _ hlam3).mp e3⟩
        · intro htrue
          simp only [Bool.and_eq_true] at htrue
          have e1 := (hterm _ _ hlam1).mpr htrue.1.1
          have e2 := (hterm _ _ hlam2).mpr htrue.1.2
          have e3 := (hterm _ _ hlam3).mpr htrue.2
          have h0 := hinner_diff i
          rw [e1, e2, e3] at h0
          linarith
      -- Conclude `F = dodFaceSet d` via `toExposed_eq_hull_of_strict`!
      have hv_mem_d : dodMem d v = true := (hargmax v).mp rfl
      have hres := toExposed_eq_hull_of_strict (w := w) (M := ⟪w, vertR v⟫)
        (S := {i : Fin 20 | dodMem d i = true}) ⟨v, hv_mem_d⟩
        (fun i hi => (hargmax i).mpr hi)
        (fun i hi => lt_of_le_of_ne (hv_max i (Finset.mem_univ _)) (fun h => hi ((hargmax i).mp h)))
      refine ⟨d, ?_⟩
      have hl_eq : l = innerSL ℝ w := by ext x; exact hw x
      rw [hl, hl_eq, hres.1]
      rfl
  · refine ⟨.empty, ?_⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp [dodFaceSet, dodMem]

private noncomputable def dodFaceIso : DodFace ≃o Faces regularDodecahedron :=
  OrderIso.ofRelIsoLT
    { toEquiv := Equiv.ofBijective
        (fun d => ⟨dodFaceSet d, (dodFaceSet_isExposed_and_mem d).1⟩)
        ⟨fun d₁ d₂ heq => by
          apply dodMem_inj
          intro i
          have hsub : dodFaceSet d₁ = dodFaceSet d₂ := congrArg Subtype.val heq
          have h1 := (dodFaceSet_isExposed_and_mem d₁).2 i
          have h2 := (dodFaceSet_isExposed_and_mem d₂).2 i
          rw [hsub] at h1
          cases hm1 : dodMem d₁ i <;> cases hm2 : dodMem d₂ i
          · rfl
          · exact absurd (h1.mp (h2.mpr hm2)) (by simp [hm1])
          · exact absurd (h2.mp (h1.mpr hm1)) (by simp [hm2])
          · rfl,
         fun ⟨F, hF⟩ => by
          obtain ⟨d, hd⟩ := dodFaceSet_surjective F hF
          exact ⟨d, Subtype.ext hd⟩⟩
      map_rel_iff' := by
        intro d₁ d₂
        constructor
        · intro hlt
          have hle : d₁ ≤ d₂ := fun i hi => by
            have hmem : vertR i ∈ dodFaceSet d₁ := (dodFaceSet_isExposed_and_mem d₁).2 i |>.mpr hi
            exact (dodFaceSet_isExposed_and_mem d₂).2 i |>.mp (hlt.le hmem)
          exact lt_of_le_of_ne hle (fun heq => hlt.ne (by subst heq; rfl))
        · intro hlt
          have hle : dodFaceSet d₁ ⊆ dodFaceSet d₂ := by
            apply convexHull_mono
            rintro _ ⟨i, hi, rfl⟩
            exact ⟨i, hlt.le i hi, rfl⟩
          refine lt_of_le_of_ne hle ?_
          intro heq
          apply hlt.ne
          apply le_antisymm hlt.le
          intro i hi
          have hmem : vertR i ∈ dodFaceSet d₂ := (dodFaceSet_isExposed_and_mem d₂).2 i |>.mpr hi
          have hsub : dodFaceSet d₁ = dodFaceSet d₂ := congrArg Subtype.val heq
          rw [← hsub] at hmem
          exact (dodFaceSet_isExposed_and_mem d₁).2 i |>.mp hmem }

/-! ## Dimension Preservation for Any Polytope with `Faces P ≃o DodFace` -/

private lemma dodFace_empty_le (d : DodFace) : DodFace.empty ≤ d := fun _ h => by simp [dodMem] at h
private lemma dodFace_le_univ (d : DodFace) : d ≤ DodFace.univ := fun _ _ => rfl

private lemma dodFace_vert_chain : ∀ v : Fin 20, ∃ (e : Fin 30) (f : Fin 12),
    DodFace.empty < DodFace.vert v ∧ DodFace.vert v < DodFace.edge e ∧
    DodFace.edge e < DodFace.facet f ∧ DodFace.facet f < DodFace.univ := by
  have h : ∀ v : Fin 20, ∃ (e : Fin 30) (f : Fin 12),
      (v == edgeV1 e || v == edgeV2 e) = true ∧
      (inFacet f (edgeV1 e) && inFacet f (edgeV2 e)) = true := by decide
  intro v
  obtain ⟨e, f, hve, hef⟩ := h v
  have h1 : DodFace.empty < DodFace.vert v := lt_of_le_of_ne (dodFace_empty_le _) (by simp)
  have h2 : DodFace.vert v < DodFace.edge e := lt_of_le_of_ne (fun i hi => by
    have : i = v := by simpa [dodMem] using hi
    subst this; exact hve) (by simp)
  have h3 : DodFace.edge e < DodFace.facet f := lt_of_le_of_ne (fun i hi => by
    simp only [dodMem, Bool.or_eq_true, beq_iff_eq] at hi
    simp only [Bool.and_eq_true] at hef
    rcases hi with rfl | rfl
    · exact hef.1
    · exact hef.2) (by simp)
  have h4 : DodFace.facet f < DodFace.univ := lt_of_le_of_ne (dodFace_le_univ _) (by simp)
  exact ⟨e, f, h1, h2, h3, h4⟩

private lemma dodFace_edge_chain : ∀ e : Fin 30, ∃ (v : Fin 20) (f : Fin 12),
    DodFace.empty < DodFace.vert v ∧ DodFace.vert v < DodFace.edge e ∧
    DodFace.edge e < DodFace.facet f ∧ DodFace.facet f < DodFace.univ := by
  have h : ∀ e : Fin 30, ∃ (v : Fin 20) (f : Fin 12),
      (v == edgeV1 e || v == edgeV2 e) = true ∧
      (inFacet f (edgeV1 e) && inFacet f (edgeV2 e)) = true := by decide
  intro e
  obtain ⟨v, f, hve, hef⟩ := h e
  have h1 : DodFace.empty < DodFace.vert v := lt_of_le_of_ne (dodFace_empty_le _) (by simp)
  have h2 : DodFace.vert v < DodFace.edge e := lt_of_le_of_ne (fun i hi => by
    have : i = v := by simpa [dodMem] using hi
    subst this; exact hve) (by simp)
  have h3 : DodFace.edge e < DodFace.facet f := lt_of_le_of_ne (fun i hi => by
    simp only [dodMem, Bool.or_eq_true, beq_iff_eq] at hi
    simp only [Bool.and_eq_true] at hef
    rcases hi with rfl | rfl
    · exact hef.1
    · exact hef.2) (by simp)
  have h4 : DodFace.facet f < DodFace.univ := lt_of_le_of_ne (dodFace_le_univ _) (by simp)
  exact ⟨v, f, h1, h2, h3, h4⟩

private lemma dodFace_facet_chain : ∀ f : Fin 12, ∃ (v : Fin 20) (e : Fin 30),
    DodFace.empty < DodFace.vert v ∧ DodFace.vert v < DodFace.edge e ∧
    DodFace.edge e < DodFace.facet f ∧ DodFace.facet f < DodFace.univ := by
  have h : ∀ f : Fin 12, ∃ (v : Fin 20) (e : Fin 30),
      (v == edgeV1 e || v == edgeV2 e) = true ∧
      (inFacet f (edgeV1 e) && inFacet f (edgeV2 e)) = true := by decide
  intro f
  obtain ⟨v, e, hve, hef⟩ := h f
  have h1 : DodFace.empty < DodFace.vert v := lt_of_le_of_ne (dodFace_empty_le _) (by simp)
  have h2 : DodFace.vert v < DodFace.edge e := lt_of_le_of_ne (fun i hi => by
    have : i = v := by simpa [dodMem] using hi
    subst this; exact hve) (by simp)
  have h3 : DodFace.edge e < DodFace.facet f := lt_of_le_of_ne (fun i hi => by
    simp only [dodMem, Bool.or_eq_true, beq_iff_eq] at hi
    simp only [Bool.and_eq_true] at hef
    rcases hi with rfl | rfl
    · exact hef.1
    · exact hef.2) (by simp)
  have h4 : DodFace.facet f < DodFace.univ := lt_of_le_of_ne (dodFace_le_univ _) (by simp)
  exact ⟨v, e, h1, h2, h3, h4⟩

private lemma iso_empty_and_univ {P : Set Space} (e : Faces P ≃o DodFace) :
    e ⟨∅, isExposed_empty⟩ = .empty ∧ e ⟨P, IsExposed.refl P⟩ = .univ := by
  constructor
  · apply le_antisymm _ (dodFace_empty_le _)
    have hle : (⟨∅, isExposed_empty⟩ : Faces P) ≤ e.symm .empty := Set.empty_subset _
    simpa using e.monotone hle
  · apply le_antisymm (dodFace_le_univ _) _
    have hle : e.symm .univ ≤ (⟨P, IsExposed.refl P⟩ : Faces P) := (e.symm .univ).2.subset
    simpa using e.monotone hle

private lemma chain_faceDims {P : Set Space} (hP_int : (interior P).Nonempty)
    (e : Faces P ≃o DodFace) {v : Fin 20} {ed : Fin 30} {f : Fin 12}
    (h1 : DodFace.empty < .vert v) (h2 : DodFace.vert v < .edge ed)
    (h3 : DodFace.edge ed < .facet f) (h4 : DodFace.facet f < .univ) :
    (e.symm (.vert v)).1.Nonempty ∧
    faceDim (e.symm (.vert v)).1 = 0 ∧
    faceDim (e.symm (.edge ed)).1 = 1 ∧
    faceDim (e.symm (.facet f)).1 = 2 := by
  have ⟨he0, he1⟩ := iso_empty_and_univ e
  have hbot : e.symm .empty = ⟨∅, isExposed_empty⟩ := by
    rw [← he0]; exact e.symm_apply_apply _
  have htop : e.symm .univ = ⟨P, IsExposed.refl P⟩ := by
    rw [← he1]; exact e.symm_apply_apply _
  have hv_ne : (e.symm (.vert v)).1.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have hEq : e.symm (.vert v) = e.symm .empty := by
      rw [hbot]; exact Subtype.ext hemp
    exact h1.ne' (e.symm.injective hEq)
  have hve_lt : e.symm (.vert v) < e.symm (.edge ed) := e.symm.strictMono h2
  have hef_lt : e.symm (.edge ed) < e.symm (.facet f) := e.symm.strictMono h3
  have hfP_lt : e.symm (.facet f) < ⟨P, IsExposed.refl P⟩ := by
    rw [← htop]; exact e.symm.strictMono h4
  have hed_ne : (e.symm (.edge ed)).1.Nonempty := hv_ne.mono hve_lt.le
  have hf_ne : (e.symm (.facet f)).1.Nonempty := hed_ne.mono hef_lt.le
  have hd1 : faceDim (e.symm (.vert v)).1 < faceDim (e.symm (.edge ed)).1 :=
    exposed_faceDim_lt ((e.symm (.vert v)).2.mono (e.symm (.edge ed)).2.subset hve_lt.le)
      hv_ne (fun h => hve_lt.ne (Subtype.ext h))
  have hd2 : faceDim (e.symm (.edge ed)).1 < faceDim (e.symm (.facet f)).1 :=
    exposed_faceDim_lt ((e.symm (.edge ed)).2.mono (e.symm (.facet f)).2.subset hef_lt.le)
      hed_ne (fun h => hef_lt.ne (Subtype.ext h))
  have hd3 : faceDim (e.symm (.facet f)).1 < faceDim P :=
    exposed_faceDim_lt (e.symm (.facet f)).2 hf_ne (fun h => hfP_lt.ne (Subtype.ext h))
  have hPdim : faceDim P = 3 := by
    rw [faceDim, affineSpan_eq_top_of_interior_nonempty hP_int,
      AffineSubspace.direction_top, finrank_top, finrank_space]
  refine ⟨hv_ne, by omega, by omega, by omega⟩

private lemma iso_faceDim_vert {P : Set Space} (hP_int : (interior P).Nonempty)
    (e : Faces P ≃o DodFace) (v : Fin 20) :
    (e.symm (.vert v)).1.Nonempty ∧ faceDim (e.symm (.vert v)).1 = 0 := by
  obtain ⟨ed, f, h1, h2, h3, h4⟩ := dodFace_vert_chain v
  have h := chain_faceDims hP_int e h1 h2 h3 h4
  exact ⟨h.1, h.2.1⟩

private lemma iso_faceDim_edge {P : Set Space} (hP_int : (interior P).Nonempty)
    (e : Faces P ≃o DodFace) (ed : Fin 30) :
    faceDim (e.symm (.edge ed)).1 = 1 := by
  obtain ⟨v, f, h1, h2, h3, h4⟩ := dodFace_edge_chain ed
  exact (chain_faceDims hP_int e h1 h2 h3 h4).2.2.1

private lemma iso_faceDim_facet {P : Set Space} (hP_int : (interior P).Nonempty)
    (e : Faces P ≃o DodFace) (f : Fin 12) :
    faceDim (e.symm (.facet f)).1 = 2 := by
  obtain ⟨v, ed, h1, h2, h3, h4⟩ := dodFace_facet_chain f
  exact (chain_faceDims hP_int e h1 h2 h3 h4).2.2.2

private lemma iso_faceDim_univ {P : Set Space} (hP_int : (interior P).Nonempty)
    (e : Faces P ≃o DodFace) :
    faceDim (e.symm .univ).1 = 3 := by
  have htop : e.symm .univ = ⟨P, IsExposed.refl P⟩ := by
    rw [← (iso_empty_and_univ e).2]; exact e.symm_apply_apply _
  rw [htop, faceDim, affineSpan_eq_top_of_interior_nonempty hP_int,
    AffineSubspace.direction_top, finrank_top, finrank_space]

/-! ## Finite `[5,3]` Flag Combinatorics on `DodFace` -/

private def isDodFlag (v : Fin 20) (ed : Fin 30) (f : Fin 12) : Bool :=
  (v == edgeV1 ed || v == edgeV2 ed) && (f == edgeF1 ed || f == edgeF2 ed)

private def dodS0 (v : Fin 20) (ed : Fin 30) (f : Fin 12) : Fin 20 × Fin 30 × Fin 12 :=
  (if v == edgeV1 ed then edgeV2 ed else edgeV1 ed, ed, f)

private def dodS1 (v : Fin 20) (ed : Fin 30) (f : Fin 12) : Fin 20 × Fin 30 × Fin 12 :=
  let ed' := (List.finRange 30).find? (fun e' =>
    e' != ed && (v == edgeV1 e' || v == edgeV2 e') && (f == edgeF1 e' || f == edgeF2 e'))
    |>.getD ed
  (v, ed', f)

private def dodS2 (v : Fin 20) (ed : Fin 30) (f : Fin 12) : Fin 20 × Fin 30 × Fin 12 :=
  (v, ed, if f == edgeF1 ed then edgeF2 ed else edgeF1 ed)

private def dodFlagFromEdge (ed : Fin 30) (bv bf : Bool) : Fin 20 × Fin 30 × Fin 12 :=
  (if bv then edgeV1 ed else edgeV2 ed, ed, if bf then edgeF1 ed else edgeF2 ed)

private lemma isDodFlag_iff_fromEdge (v : Fin 20) (ed : Fin 30) (f : Fin 12) :
    isDodFlag v ed f = true ↔ ∃ bv bf : Bool, dodFlagFromEdge ed bv bf = (v, ed, f) := by
  simp only [isDodFlag, dodFlagFromEdge, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hv, hf⟩
    rcases hv with rfl | rfl <;> rcases hf with rfl | rfl
    · exact ⟨true, true, rfl, trivial, rfl⟩
    · exact ⟨true, false, rfl, trivial, rfl⟩
    · exact ⟨false, true, rfl, trivial, rfl⟩
    · exact ⟨false, false, rfl, trivial, rfl⟩
  · rintro ⟨bv, bf, rfl, _, rfl⟩
    cases bv <;> cases bf <;> simp

private lemma dodS_preserves_flag :
    ∀ (ed : Fin 30) (bv bf : Bool),
      let t := dodFlagFromEdge ed bv bf
      let t0 := dodS0 t.1 t.2.1 t.2.2
      let t1 := dodS1 t.1 t.2.1 t.2.2
      let t2 := dodS2 t.1 t.2.1 t.2.2
      isDodFlag t0.1 t0.2.1 t0.2.2 = true ∧
      isDodFlag t1.1 t1.2.1 t1.2.2 = true ∧
      isDodFlag t2.1 t2.2.1 t2.2.2 = true := by decide

private lemma dodS_relations :
    ∀ (ed : Fin 30) (bv bf : Bool),
      let t := dodFlagFromEdge ed bv bf
      let s0 := fun p : Fin 20 × Fin 30 × Fin 12 => dodS0 p.1 p.2.1 p.2.2
      let s1 := fun p : Fin 20 × Fin 30 × Fin 12 => dodS1 p.1 p.2.1 p.2.2
      let s2 := fun p : Fin 20 × Fin 30 × Fin 12 => dodS2 p.1 p.2.1 p.2.2
      s0 (s0 t) = t ∧ s1 (s1 t) = t ∧ s2 (s2 t) = t ∧
      s0 (s1 (s0 (s1 (s0 t)))) = s1 (s0 (s1 (s0 (s1 t)))) ∧
      s1 (s2 (s1 t)) = s2 (s1 (s2 t)) ∧
      s0 (s2 t) = s2 (s0 t) ∧
      (s0 t).1 ≠ t.1 ∧ (s1 t).2.1 ≠ t.2.1 ∧ (s2 t).2.2 ≠ t.2.2 := by decide

private lemma dodS_unique :
    ∀ (ed : Fin 30) (bv bf : Bool),
      let t := dodFlagFromEdge ed bv bf
      (∀ v' : Fin 20, isDodFlag v' t.2.1 t.2.2 = true → v' ≠ t.1 → (dodS0 t.1 t.2.1 t.2.2).1 = v') ∧
      (∀ e' : Fin 30, isDodFlag t.1 e' t.2.2 = true → e' ≠ t.2.1 → (dodS1 t.1 t.2.1 t.2.2).2.1 = e') ∧
      (∀ f' : Fin 12, isDodFlag t.1 t.2.1 f' = true → f' ≠ t.2.2 → (dodS2 t.1 t.2.1 t.2.2).2.2 = f') := by
  decide

private def dodStep (k : Fin 3) (p : Fin 20 × Fin 30 × Fin 12) : Fin 20 × Fin 30 × Fin 12 :=
  match k with
  | 0 => dodS0 p.1 p.2.1 p.2.2
  | 1 => dodS1 p.1 p.2.1 p.2.2
  | 2 => dodS2 p.1 p.2.1 p.2.2

private def dodAdjFacet (f1 f2 : Fin 12) : Bool :=
  f1 == f2 || (List.finRange 30).any (fun e =>
    (edgeF1 e == f1 && edgeF2 e == f2) || (edgeF1 e == f2 && edgeF2 e == f1))

private lemma dodFacet_diam3 :
    ∀ f1 f2 : Fin 12, ∃ a b : Fin 12,
      dodAdjFacet f1 a = true ∧ dodAdjFacet a b = true ∧ dodAdjFacet b f2 = true := by decide

private def dodRotWords : Fin 6 → List (Fin 3)
  | 0 => []
  | 1 => [2]
  | 2 => [1, 0, 2]
  | 3 => [1, 0, 1, 0, 2]
  | 4 => [1, 0, 1, 0, 1, 0, 2]
  | 5 => [1, 0, 1, 0, 1, 0, 1, 0, 2]

private lemma dodAdj_reachable :
    ∀ (ed : Fin 30) (bv bf : Bool) (f' : Fin 12),
      let t := dodFlagFromEdge ed bv bf
      dodAdjFacet t.2.2 f' = true →
      ∃ idx : Fin 6, ((dodRotWords idx).foldl (fun p k => dodStep k p) t).2.2 = f' := by decide

private lemma dodFacet_trans_raw (t : Fin 20 × Fin 30 × Fin 12) (ht : isDodFlag t.1 t.2.1 t.2.2 = true)
    (f' : Fin 12) :
    ∃ w : List (Fin 3), (w.foldl (fun p k => dodStep k p) t).2.2 = f' := by
  have hstep_flag : ∀ (w : List (Fin 3)) (p : Fin 20 × Fin 30 × Fin 12),
      isDodFlag p.1 p.2.1 p.2.2 = true →
      let q := w.foldl (fun p k => dodStep k p) p
      isDodFlag q.1 q.2.1 q.2.2 = true := by
    intro w
    induction w with
    | nil => intro p hp; exact hp
    | cons k ws ih =>
      intro p hp
      apply ih
      obtain ⟨bv, bf, heq⟩ := (isDodFlag_iff_fromEdge p.1 p.2.1 p.2.2).mp hp
      have hp' := dodS_preserves_flag p.2.1 bv bf
      have hp_eq : dodFlagFromEdge p.2.1 bv bf = p := heq
      rw [hp_eq] at hp'
      fin_cases k
      · exact hp'.1
      · exact hp'.2.1
      · exact hp'.2.2
  have hadj : ∀ (p : Fin 20 × Fin 30 × Fin 12), isDodFlag p.1 p.2.1 p.2.2 = true →
      ∀ g : Fin 12, dodAdjFacet p.2.2 g = true →
      ∃ w : List (Fin 3), (w.foldl (fun p k => dodStep k p) p).2.2 = g := by
    intro p hp g hg
    obtain ⟨bv, bf, heq⟩ := (isDodFlag_iff_fromEdge p.1 p.2.1 p.2.2).mp hp
    have h := dodAdj_reachable p.2.1 bv bf g (by rw [heq]; exact hg)
    obtain ⟨idx, hidx⟩ := h
    rw [heq] at hidx
    exact ⟨dodRotWords idx, hidx⟩
  obtain ⟨a, b, ha, hb, hc⟩ := dodFacet_diam3 t.2.2 f'
  obtain ⟨w1, hw1⟩ := hadj t ht a ha
  set t1 := w1.foldl (fun p k => dodStep k p) t
  have ht1 : isDodFlag t1.1 t1.2.1 t1.2.2 = true := hstep_flag w1 t ht
  obtain ⟨w2, hw2⟩ := hadj t1 ht1 b (hw1 ▸ hb)
  set t2 := w2.foldl (fun p k => dodStep k p) t1
  have ht2 : isDodFlag t2.1 t2.2.1 t2.2.2 = true := hstep_flag w2 t1 ht1
  obtain ⟨w3, hw3⟩ := hadj t2 ht2 f' (hw2 ▸ hc)
  refine ⟨w1 ++ w2 ++ w3, ?_⟩
  simp only [List.foldl_append]
  exact hw3

/-! ## Proof of Lemma A2 (`dodecahedron_flag_structure`) -/

private lemma dodFace_le_facet_iff (ed : Fin 30) (f : Fin 12) :
    DodFace.edge ed ≤ .facet f ↔ (f == edgeF1 ed || f == edgeF2 ed) = true := by
  have h : ∀ (e : Fin 30) (f : Fin 12),
      (inFacet f (edgeV1 e) && inFacet f (edgeV2 e)) = (f == edgeF1 e || f == edgeF2 e) := by decide
  rw [← h ed f]
  constructor
  · intro hle
    simp only [Bool.and_eq_true]
    exact ⟨hle (edgeV1 ed) (by simp [dodMem]), hle (edgeV2 ed) (by simp [dodMem])⟩
  · intro htrue i hi
    simp only [dodMem, Bool.or_eq_true, beq_iff_eq] at hi
    simp only [Bool.and_eq_true] at htrue
    rcases hi with rfl | rfl
    · exact htrue.1
    · exact htrue.2

private lemma dodFace_le_edge_iff (v : Fin 20) (ed : Fin 30) :
    DodFace.vert v ≤ .edge ed ↔ (v == edgeV1 ed || v == edgeV2 ed) = true := by
  constructor
  · intro hle; exact hle v (by simp [dodMem])
  · intro htrue i hi
    have : i = v := by simpa [dodMem] using hi
    subst this; exact htrue

private lemma dodFace_facet_not_le_of_ne {f1 f2 : Fin 12} (hne : f1 ≠ f2) :
    ¬ (DodFace.facet f1 ≤ .facet f2) := by
  have h : ∀ a b : Fin 12, a ≠ b → ∃ i : Fin 20, inFacet a i = true ∧ inFacet b i = false := by decide
  intro hle
  obtain ⟨i, hi1, hi2⟩ := h f1 f2 hne
  exact absurd (hle i hi1) (by simp [dodMem, hi2])

lemma dodecahedron_flag_structure {tiles : Set (Set Space)}
    (hDod : ∀ P ∈ tiles, IsDodecahedral P) :
    (∀ P ∈ tiles, {F : Set Space | IsExposed ℝ P F}.Finite) ∧
    (∀ P ∈ tiles, ∀ f : Set Space, IsExposed ℝ P f → faceDim f = 2 →
      ∃ Φ : Flag tiles, Φ.P = P ∧ Φ.f = f) ∧
    (∀ P ∈ tiles, ∃ Φ : Flag tiles, Φ.P = P) ∧
    ∃ (s0 s1 s2 : Flag tiles → Flag tiles),
      (∀ Φ, s0 (s0 Φ) = Φ) ∧ (∀ Φ, s1 (s1 Φ) = Φ) ∧ (∀ Φ, s2 (s2 Φ) = Φ) ∧
      (∀ Φ, s0 (s1 (s0 (s1 (s0 Φ)))) = s1 (s0 (s1 (s0 (s1 Φ))))) ∧
      (∀ Φ, s1 (s2 (s1 Φ)) = s2 (s1 (s2 Φ))) ∧
      (∀ Φ, s0 (s2 Φ) = s2 (s0 Φ)) ∧
      (∀ Φ, (s0 Φ).P = Φ.P ∧ (s0 Φ).e = Φ.e ∧ (s0 Φ).f = Φ.f ∧ (s0 Φ).v ≠ Φ.v) ∧
      (∀ Φ, (s1 Φ).P = Φ.P ∧ (s1 Φ).v = Φ.v ∧ (s1 Φ).f = Φ.f ∧ (s1 Φ).e ≠ Φ.e) ∧
      (∀ Φ, (s2 Φ).P = Φ.P ∧ (s2 Φ).v = Φ.v ∧ (s2 Φ).e = Φ.e ∧ (s2 Φ).f ≠ Φ.f ∧ ¬ (s2 Φ).f ⊆ Φ.f) ∧
      (∀ Φ Ψ : Flag tiles, Φ.P = Ψ.P → Φ.e = Ψ.e → Φ.f = Ψ.f → Φ.v ≠ Ψ.v → s0 Φ = Ψ) ∧
      (∀ Φ Ψ : Flag tiles, Φ.P = Ψ.P → Φ.v = Ψ.v → Φ.f = Ψ.f → Φ.e ≠ Ψ.e → s1 Φ = Ψ) ∧
      (∀ Φ Ψ : Flag tiles, Φ.P = Ψ.P → Φ.v = Ψ.v → Φ.e = Ψ.e → Φ.f ≠ Ψ.f → s2 Φ = Ψ) ∧
      (∀ (Φ : Flag tiles) (f' : Set Space), IsExposed ℝ Φ.P f' → faceDim f' = 2 →
        ∃ w : List (Fin 3),
          (w.foldl (fun Ψ k => match k with | 0 => s0 Ψ | 1 => s1 Ψ | 2 => s2 Ψ) Φ).f = f') := by
  classical
  -- Choose one order isomorphism `iso P : Faces P ≃o DodFace` for each `P ∈ tiles`.
  let iso : ∀ P : Set Space, P ∈ tiles → (Faces P ≃o DodFace) := fun P hP =>
    (Classical.choice (hDod P hP).2.2).trans dodFaceIso.symm
  -- Helper: classify any `F : Faces P` by its `faceDim`.
  have hclass_vert : ∀ {P : Set Space} (hP : P ∈ tiles) (F : Faces P),
      F.1.Nonempty → faceDim F.1 = 0 → ∃ v : Fin 20, iso P hP F = .vert v := by
    intro P hP F hne hdim
    cases hd : iso P hP F with
    | empty =>
      have h0 : F = ⟨∅, isExposed_empty⟩ := by
        apply (iso P hP).injective
        rw [hd, (iso_empty_and_univ (iso P hP)).1]
      rw [h0] at hne; exact (Set.not_nonempty_empty hne).elim
    | vert v => exact ⟨v, rfl⟩
    | edge ed =>
      have h1 := iso_faceDim_edge (hDod P hP).1 (iso P hP) ed
      have heq : (iso P hP).symm (.edge ed) = F := by rw [← hd]; exact (iso P hP).symm_apply_apply F
      rw [heq] at h1; omega
    | facet f =>
      have h2 := iso_faceDim_facet (hDod P hP).1 (iso P hP) f
      have heq : (iso P hP).symm (.facet f) = F := by rw [← hd]; exact (iso P hP).symm_apply_apply F
      rw [heq] at h2; omega
    | univ =>
      have h3 := iso_faceDim_univ (hDod P hP).1 (iso P hP)
      have heq : (iso P hP).symm .univ = F := by rw [← hd]; exact (iso P hP).symm_apply_apply F
      rw [heq] at h3; omega
  have hclass_edge : ∀ {P : Set Space} (hP : P ∈ tiles) (F : Faces P),
      faceDim F.1 = 1 → ∃ ed : Fin 30, iso P hP F = .edge ed := by
    intro P hP F hdim
    cases hd : iso P hP F with
    | empty =>
      have h0 : F = ⟨∅, isExposed_empty⟩ := by
        apply (iso P hP).injective
        rw [hd, (iso_empty_and_univ (iso P hP)).1]
      have hdim0 : faceDim (∅ : Set Space) = 0 := by simp [faceDim]
      rw [h0] at hdim; exact absurd hdim (by simp [hdim0])
    | vert v =>
      have h0 := (iso_faceDim_vert (hDod P hP).1 (iso P hP) v).2
      have heq : (iso P hP).symm (.vert v) = F := by rw [← hd]; exact (iso P hP).symm_apply_apply F
      rw [heq] at h0; omega
    | edge ed => exact ⟨ed, rfl⟩
    | facet f =>
      have h2 := iso_faceDim_facet (hDod P hP).1 (iso P hP) f
      have heq : (iso P hP).symm (.facet f) = F := by rw [← hd]; exact (iso P hP).symm_apply_apply F
      rw [heq] at h2; omega
    | univ =>
      have h3 := iso_faceDim_univ (hDod P hP).1 (iso P hP)
      have heq : (iso P hP).symm .univ = F := by rw [← hd]; exact (iso P hP).symm_apply_apply F
      rw [heq] at h3; omega
  have hclass_facet : ∀ {P : Set Space} (hP : P ∈ tiles) (F : Faces P),
      faceDim F.1 = 2 → ∃ f : Fin 12, iso P hP F = .facet f := by
    intro P hP F hdim
    cases hd : iso P hP F with
    | empty =>
      have h0 : F = ⟨∅, isExposed_empty⟩ := by
        apply (iso P hP).injective
        rw [hd, (iso_empty_and_univ (iso P hP)).1]
      have hdim0 : faceDim (∅ : Set Space) = 0 := by simp [faceDim]
      rw [h0] at hdim; exact absurd hdim (by simp [hdim0])
    | vert v =>
      have h0 := (iso_faceDim_vert (hDod P hP).1 (iso P hP) v).2
      have heq : (iso P hP).symm (.vert v) = F := by rw [← hd]; exact (iso P hP).symm_apply_apply F
      rw [heq] at h0; omega
    | edge ed =>
      have h1 := iso_faceDim_edge (hDod P hP).1 (iso P hP) ed
      have heq : (iso P hP).symm (.edge ed) = F := by rw [← hd]; exact (iso P hP).symm_apply_apply F
      rw [heq] at h1; omega
    | facet f => exact ⟨f, rfl⟩
    | univ =>
      have h3 := iso_faceDim_univ (hDod P hP).1 (iso P hP)
      have heq : (iso P hP).symm .univ = F := by rw [← hd]; exact (iso P hP).symm_apply_apply F
      rw [heq] at h3; omega
  -- Construct a `Flag tiles` from a valid `DodFlag` triple `(v, ed, f)` on a tile `P ∈ tiles`.
  let mkFlag : ∀ (P : Set Space) (hP : P ∈ tiles) (p : Fin 20 × Fin 30 × Fin 12),
      isDodFlag p.1 p.2.1 p.2.2 = true → Flag tiles := fun P hP p hp =>
    { v := ((iso P hP).symm (.vert p.1)).1
      e := ((iso P hP).symm (.edge p.2.1)).1
      f := ((iso P hP).symm (.facet p.2.2)).1
      P := P
      hP := hP
      hv_exp := ((iso P hP).symm (.vert p.1)).2
      he_exp := ((iso P hP).symm (.edge p.2.1)).2
      hf_exp := ((iso P hP).symm (.facet p.2.2)).2
      hv_ne := (iso_faceDim_vert (hDod P hP).1 (iso P hP) p.1).1
      hve := (iso P hP).symm.monotone ((dodFace_le_edge_iff p.1 p.2.1).mpr (Bool.and_eq_true_iff.mp hp).1)
      hef := (iso P hP).symm.monotone ((dodFace_le_facet_iff p.2.1 p.2.2).mpr (Bool.and_eq_true_iff.mp hp).2)
      hv_dim := (iso_faceDim_vert (hDod P hP).1 (iso P hP) p.1).2
      he_dim := iso_faceDim_edge (hDod P hP).1 (iso P hP) p.2.1
      hf_dim := iso_faceDim_facet (hDod P hP).1 (iso P hP) p.2.2 }
  -- Extract the `DodFlag` triple of any `Φ : Flag tiles`.
  have hcode : ∀ Φ : Flag tiles,
      ∃ p : Fin 20 × Fin 30 × Fin 12,
        iso Φ.P Φ.hP ⟨Φ.v, Φ.hv_exp⟩ = .vert p.1 ∧
        iso Φ.P Φ.hP ⟨Φ.e, Φ.he_exp⟩ = .edge p.2.1 ∧
        iso Φ.P Φ.hP ⟨Φ.f, Φ.hf_exp⟩ = .facet p.2.2 ∧
        isDodFlag p.1 p.2.1 p.2.2 = true := by
    intro Φ
    obtain ⟨v, hv⟩ := hclass_vert Φ.hP ⟨Φ.v, Φ.hv_exp⟩ Φ.hv_ne Φ.hv_dim
    obtain ⟨ed, hed⟩ := hclass_edge Φ.hP ⟨Φ.e, Φ.he_exp⟩ Φ.he_dim
    obtain ⟨f, hf⟩ := hclass_facet Φ.hP ⟨Φ.f, Φ.hf_exp⟩ Φ.hf_dim
    have hve : DodFace.vert v ≤ .edge ed := by
      rw [← hv, ← hed]; exact (iso Φ.P Φ.hP).monotone Φ.hve
    have hef : DodFace.edge ed ≤ .facet f := by
      rw [← hed, ← hf]; exact (iso Φ.P Φ.hP).monotone Φ.hef
    refine ⟨(v, ed, f), hv, hed, hf, ?_⟩
    simp only [isDodFlag, Bool.and_eq_true]
    exact ⟨(dodFace_le_edge_iff v ed).mp hve, (dodFace_le_facet_iff ed f).mp hef⟩
  let code : Flag tiles → Fin 20 × Fin 30 × Fin 12 := fun Φ => Classical.choose (hcode Φ)
  have hcode_spec : ∀ Φ : Flag tiles,
      iso Φ.P Φ.hP ⟨Φ.v, Φ.hv_exp⟩ = .vert (code Φ).1 ∧
      iso Φ.P Φ.hP ⟨Φ.e, Φ.he_exp⟩ = .edge (code Φ).2.1 ∧
      iso Φ.P Φ.hP ⟨Φ.f, Φ.hf_exp⟩ = .facet (code Φ).2.2 ∧
      isDodFlag (code Φ).1 (code Φ).2.1 (code Φ).2.2 = true :=
    fun Φ => Classical.choose_spec (hcode Φ)
  have flag_ext : ∀ {Φ Ψ : Flag tiles}, Φ.v = Ψ.v → Φ.e = Ψ.e → Φ.f = Ψ.f → Φ.P = Ψ.P → Φ = Ψ := by
    intro Φ Ψ hv he hf hP
    cases Φ; cases Ψ; simp only at hv he hf hP; subst hv; subst he; subst hf; subst hP; rfl
  have hcode_mkFlag : ∀ (P : Set Space) (hP : P ∈ tiles) (p : Fin 20 × Fin 30 × Fin 12)
      (hp : isDodFlag p.1 p.2.1 p.2.2 = true), code (mkFlag P hP p hp) = p := by
    intro P hP p hp
    have hsp := hcode_spec (mkFlag P hP p hp)
    dsimp only [mkFlag] at hsp
    simp only [Subtype.coe_eta, OrderIso.apply_symm_apply] at hsp
    rcases p with ⟨v, ed, f⟩
    have hv : (code (mkFlag P hP (v, ed, f) hp)).1 = v := DodFace.vert.inj hsp.1.symm
    have hed : (code (mkFlag P hP (v, ed, f) hp)).2.1 = ed := DodFace.edge.inj hsp.2.1.symm
    have hf : (code (mkFlag P hP (v, ed, f) hp)).2.2 = f := DodFace.facet.inj hsp.2.2.1.symm
    exact Prod.ext hv (Prod.ext hed hf)
  have hmkFlag_code : ∀ Φ : Flag tiles, mkFlag Φ.P Φ.hP (code Φ) (hcode_spec Φ).2.2.2 = Φ := by
    intro Φ
    have hsp := hcode_spec Φ
    apply flag_ext
    · change ((iso Φ.P Φ.hP).symm (.vert (code Φ).1)).1 = Φ.v
      rw [← hsp.1]; exact congrArg Subtype.val ((iso Φ.P Φ.hP).symm_apply_apply _)
    · change ((iso Φ.P Φ.hP).symm (.edge (code Φ).2.1)).1 = Φ.e
      rw [← hsp.2.1]; exact congrArg Subtype.val ((iso Φ.P Φ.hP).symm_apply_apply _)
    · change ((iso Φ.P Φ.hP).symm (.facet (code Φ).2.2)).1 = Φ.f
      rw [← hsp.2.2.1]; exact congrArg Subtype.val ((iso Φ.P Φ.hP).symm_apply_apply _)
    · rfl
  -- Define `s0, s1, s2` by transporting `dodS0, dodS1, dodS2`.
  have hpres : ∀ (k : Fin 3) (p : Fin 20 × Fin 30 × Fin 12),
      isDodFlag p.1 p.2.1 p.2.2 = true →
      isDodFlag (dodStep k p).1 (dodStep k p).2.1 (dodStep k p).2.2 = true := by
    intro k p hp
    obtain ⟨bv, bf, heq⟩ := (isDodFlag_iff_fromEdge p.1 p.2.1 p.2.2).mp hp
    have h := dodS_preserves_flag p.2.1 bv bf
    rw [heq] at h
    fin_cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  let stepF : Fin 3 → Flag tiles → Flag tiles := fun k Φ =>
    mkFlag Φ.P Φ.hP (dodStep k (code Φ)) (hpres k (code Φ) (hcode_spec Φ).2.2.2)
  let s0 := stepF 0
  let s1 := stepF 1
  let s2 := stepF 2
  have hstep_code : ∀ k Φ, (stepF k Φ).P = Φ.P ∧ code (stepF k Φ) = dodStep k (code Φ) := by
    intro k Φ
    exact ⟨rfl, hcode_mkFlag Φ.P Φ.hP (dodStep k (code Φ)) (hpres k (code Φ) (hcode_spec Φ).2.2.2)⟩
  have hrel_code : ∀ Φ : Flag tiles,
      let t := code Φ
      dodStep 0 (dodStep 0 t) = t ∧ dodStep 1 (dodStep 1 t) = t ∧ dodStep 2 (dodStep 2 t) = t ∧
      dodStep 0 (dodStep 1 (dodStep 0 (dodStep 1 (dodStep 0 t)))) =
        dodStep 1 (dodStep 0 (dodStep 1 (dodStep 0 (dodStep 1 t)))) ∧
      dodStep 1 (dodStep 2 (dodStep 1 t)) = dodStep 2 (dodStep 1 (dodStep 2 t)) ∧
      dodStep 0 (dodStep 2 t) = dodStep 2 (dodStep 0 t) ∧
      (dodStep 0 t).1 ≠ t.1 ∧ (dodStep 1 t).2.1 ≠ t.2.1 ∧ (dodStep 2 t).2.2 ≠ t.2.2 := by
    intro Φ
    obtain ⟨bv, bf, heq⟩ := (isDodFlag_iff_fromEdge (code Φ).1 (code Φ).2.1 (code Φ).2.2).mp (hcode_spec Φ).2.2.2
    have h := dodS_relations (code Φ).2.1 bv bf
    rw [heq] at h
    exact h
  have hmk_eq : ∀ {P Q : Set Space} (hP : P ∈ tiles) (hQ : Q ∈ tiles)
      {p q : Fin 20 × Fin 30 × Fin 12}
      (hp : isDodFlag p.1 p.2.1 p.2.2 = true) (hq : isDodFlag q.1 q.2.1 q.2.2 = true),
      P = Q → p = q → mkFlag P hP p hp = mkFlag Q hQ q hq := by
    rintro P _ hP hQ p _ hp hq rfl rfl; rfl
  have hiso_eq : ∀ {P Q : Set Space} (hP : P ∈ tiles) (hQ : Q ∈ tiles) (hPQ : P = Q)
      (F : Faces P) (G : Faces Q), F.1 = G.1 → iso P hP F = iso Q hQ G := by
    rintro P _ hP hQ rfl ⟨F, hF⟩ ⟨G, hG⟩ rfl; rfl
  have hiso_inj : ∀ {P Q : Set Space} (hP : P ∈ tiles) (hQ : Q ∈ tiles) (hPQ : P = Q)
      (F : Faces P) (G : Faces Q), iso P hP F = iso Q hQ G → F.1 = G.1 := by
    rintro P _ hP hQ rfl ⟨F, hF⟩ ⟨G, hG⟩ h
    exact congrArg Subtype.val ((iso P hP).injective h)
  have hflag_eq_of_code : ∀ {Φ Ψ : Flag tiles}, Φ.P = Ψ.P → code Φ = code Ψ → Φ = Ψ := by
    intro Φ Ψ hP hc
    rw [← hmkFlag_code Φ, ← hmkFlag_code Ψ]
    exact hmk_eq Φ.hP Ψ.hP (hcode_spec Φ).2.2.2 (hcode_spec Ψ).2.2.2 hP hc
  -- Assemble all conjuncts!
  refine ⟨?_, ?_, ?_, s0, s1, s2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Finiteness of exposed faces
    intro P hP
    obtain ⟨V, rfl⟩ := (hDod P hP).2.1
    exact finite_exposed V.finite_toSet
  · -- (2) Existence of a flag on every facet
    intro P hP f hf hf_dim
    obtain ⟨fc, hfc⟩ := hclass_facet hP ⟨f, hf⟩ hf_dim
    obtain ⟨v, ed, _, hve, hef, _⟩ := dodFace_facet_chain fc
    have hp : isDodFlag v ed fc = true := by
      simp only [isDodFlag, Bool.and_eq_true]
      exact ⟨(dodFace_le_edge_iff v ed).mp hve.le, (dodFace_le_facet_iff ed fc).mp hef.le⟩
    refine ⟨mkFlag P hP (v, ed, fc) hp, rfl, ?_⟩
    change ((iso P hP).symm (.facet fc)).1 = f
    rw [← hfc]; exact congrArg Subtype.val ((iso P hP).symm_apply_apply _)
  · -- (3) Existence of a flag on every tile
    intro P hP
    have hp : isDodFlag (edgeV1 0) 0 (edgeF1 0) = true := by decide
    exact ⟨mkFlag P hP (edgeV1 0, 0, edgeF1 0) hp, rfl⟩
  · -- s0 involution
    intro Φ; refine hflag_eq_of_code ?_ ?_
    · simp only [s0, (hstep_code _ _).1]
    · simp only [s0, (hstep_code _ _).2]; exact (hrel_code Φ).1
  · -- s1 involution
    intro Φ; refine hflag_eq_of_code ?_ ?_
    · simp only [s1, (hstep_code _ _).1]
    · simp only [s1, (hstep_code _ _).2]; exact (hrel_code Φ).2.1
  · -- s2 involution
    intro Φ; refine hflag_eq_of_code ?_ ?_
    · simp only [s2, (hstep_code _ _).1]
    · simp only [s2, (hstep_code _ _).2]; exact (hrel_code Φ).2.2.1
  · -- s01 braid
    intro Φ; refine hflag_eq_of_code ?_ ?_
    · simp only [s0, s1, (hstep_code _ _).1]
    · simp only [s0, s1, (hstep_code _ _).2]; exact (hrel_code Φ).2.2.2.1
  · -- s12 braid
    intro Φ; refine hflag_eq_of_code ?_ ?_
    · simp only [s1, s2, (hstep_code _ _).1]
    · simp only [s1, s2, (hstep_code _ _).2]; exact (hrel_code Φ).2.2.2.2.1
  · -- s02 comm
    intro Φ; refine hflag_eq_of_code ?_ ?_
    · simp only [s0, s2, (hstep_code _ _).1]
    · simp only [s0, s2, (hstep_code _ _).2]; exact (hrel_code Φ).2.2.2.2.2.1
  · -- s0 fix/diff
    intro Φ
    have hsp := hcode_spec Φ
    refine ⟨rfl, ?_, ?_, ?_⟩
    · change ((iso Φ.P Φ.hP).symm (.edge (code Φ).2.1)).1 = Φ.e
      rw [← hsp.2.1]; exact congrArg Subtype.val ((iso Φ.P Φ.hP).symm_apply_apply _)
    · change ((iso Φ.P Φ.hP).symm (.facet (code Φ).2.2)).1 = Φ.f
      rw [← hsp.2.2.1]; exact congrArg Subtype.val ((iso Φ.P Φ.hP).symm_apply_apply _)
    · intro heq
      have h1 : (iso Φ.P Φ.hP).symm (.vert (dodStep 0 (code Φ)).1) = ⟨Φ.v, Φ.hv_exp⟩ := Subtype.ext heq
      have h2 := congrArg (iso Φ.P Φ.hP) h1
      rw [OrderIso.apply_symm_apply, hsp.1] at h2
      exact (hrel_code Φ).2.2.2.2.2.2.1 (DodFace.vert.inj h2)
  · -- s1 fix/diff
    intro Φ
    have hsp := hcode_spec Φ
    refine ⟨rfl, ?_, ?_, ?_⟩
    · change ((iso Φ.P Φ.hP).symm (.vert (code Φ).1)).1 = Φ.v
      rw [← hsp.1]; exact congrArg Subtype.val ((iso Φ.P Φ.hP).symm_apply_apply _)
    · change ((iso Φ.P Φ.hP).symm (.facet (code Φ).2.2)).1 = Φ.f
      rw [← hsp.2.2.1]; exact congrArg Subtype.val ((iso Φ.P Φ.hP).symm_apply_apply _)
    · intro heq
      have h1 : (iso Φ.P Φ.hP).symm (.edge (dodStep 1 (code Φ)).2.1) = ⟨Φ.e, Φ.he_exp⟩ := Subtype.ext heq
      have h2 := congrArg (iso Φ.P Φ.hP) h1
      rw [OrderIso.apply_symm_apply, hsp.2.1] at h2
      exact (hrel_code Φ).2.2.2.2.2.2.2.1 (DodFace.edge.inj h2)
  · -- s2 fix/diff
    intro Φ
    have hsp := hcode_spec Φ
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · change ((iso Φ.P Φ.hP).symm (.vert (code Φ).1)).1 = Φ.v
      rw [← hsp.1]; exact congrArg Subtype.val ((iso Φ.P Φ.hP).symm_apply_apply _)
    · change ((iso Φ.P Φ.hP).symm (.edge (code Φ).2.1)).1 = Φ.e
      rw [← hsp.2.1]; exact congrArg Subtype.val ((iso Φ.P Φ.hP).symm_apply_apply _)
    · intro heq
      have h1 : (iso Φ.P Φ.hP).symm (.facet (dodStep 2 (code Φ)).2.2) = ⟨Φ.f, Φ.hf_exp⟩ := Subtype.ext heq
      have h2 := congrArg (iso Φ.P Φ.hP) h1
      rw [OrderIso.apply_symm_apply, hsp.2.2.1] at h2
      exact (hrel_code Φ).2.2.2.2.2.2.2.2 (DodFace.facet.inj h2)
    · intro hsub
      have hle : (⟨(s2 Φ).f, (s2 Φ).hf_exp⟩ : Faces Φ.P) ≤ ⟨Φ.f, Φ.hf_exp⟩ := hsub
      have hle' := (iso Φ.P Φ.hP).monotone hle
      have h1 : iso Φ.P Φ.hP ⟨(s2 Φ).f, (s2 Φ).hf_exp⟩ = .facet (dodStep 2 (code Φ)).2.2 := by
        change iso Φ.P Φ.hP ((iso Φ.P Φ.hP).symm (.facet (dodStep 2 (code Φ)).2.2)) = _
        exact (iso Φ.P Φ.hP).apply_symm_apply _
      rw [h1, hsp.2.2.1] at hle'
      exact dodFace_facet_not_le_of_ne (hrel_code Φ).2.2.2.2.2.2.2.2 hle'
  · -- s0 unique
    intro Φ Ψ hP he hf hv_ne
    have hspΦ := hcode_spec Φ
    have hspΨ := hcode_spec Ψ
    obtain ⟨bv, bf, heq⟩ := (isDodFlag_iff_fromEdge (code Φ).1 (code Φ).2.1 (code Φ).2.2).mp hspΦ.2.2.2
    have huniq := dodS_unique (code Φ).2.1 bv bf
    rw [heq] at huniq
    have hed_eq : (code Ψ).2.1 = (code Φ).2.1 := by
      have h2 := hiso_eq Φ.hP Ψ.hP hP ⟨Φ.e, Φ.he_exp⟩ ⟨Ψ.e, Ψ.he_exp⟩ he
      rw [hspΦ.2.1, hspΨ.2.1] at h2
      exact (DodFace.edge.inj h2).symm
    have hf_eq : (code Ψ).2.2 = (code Φ).2.2 := by
      have h2 := hiso_eq Φ.hP Ψ.hP hP ⟨Φ.f, Φ.hf_exp⟩ ⟨Ψ.f, Ψ.hf_exp⟩ hf
      rw [hspΦ.2.2.1, hspΨ.2.2.1] at h2
      exact (DodFace.facet.inj h2).symm
    have hv_ne' : (code Ψ).1 ≠ (code Φ).1 := by
      intro hveq
      apply hv_ne
      exact hiso_inj Φ.hP Ψ.hP hP ⟨Φ.v, Φ.hv_exp⟩ ⟨Ψ.v, Ψ.hv_exp⟩ (by rw [hspΦ.1, hspΨ.1, hveq])
    have hv_eq : (dodStep 0 (code Φ)).1 = (code Ψ).1 :=
      huniq.1 (code Ψ).1 (hed_eq ▸ hf_eq ▸ hspΨ.2.2.2) hv_ne'
    refine hflag_eq_of_code (by simpa [s0, (hstep_code 0 Φ).1] using hP) ?_
    rw [(hstep_code 0 Φ).2]
    exact Prod.ext hv_eq (Prod.ext hed_eq.symm hf_eq.symm)
  · -- s1 unique
    intro Φ Ψ hP hv hf he_ne
    have hspΦ := hcode_spec Φ
    have hspΨ := hcode_spec Ψ
    obtain ⟨bv, bf, heq⟩ := (isDodFlag_iff_fromEdge (code Φ).1 (code Φ).2.1 (code Φ).2.2).mp hspΦ.2.2.2
    have huniq := dodS_unique (code Φ).2.1 bv bf
    rw [heq] at huniq
    have hv_eq : (code Ψ).1 = (code Φ).1 := by
      have h2 := hiso_eq Φ.hP Ψ.hP hP ⟨Φ.v, Φ.hv_exp⟩ ⟨Ψ.v, Ψ.hv_exp⟩ hv
      rw [hspΦ.1, hspΨ.1] at h2
      exact (DodFace.vert.inj h2).symm
    have hf_eq : (code Ψ).2.2 = (code Φ).2.2 := by
      have h2 := hiso_eq Φ.hP Ψ.hP hP ⟨Φ.f, Φ.hf_exp⟩ ⟨Ψ.f, Ψ.hf_exp⟩ hf
      rw [hspΦ.2.2.1, hspΨ.2.2.1] at h2
      exact (DodFace.facet.inj h2).symm
    have he_ne' : (code Ψ).2.1 ≠ (code Φ).2.1 := by
      intro heeq
      apply he_ne
      exact hiso_inj Φ.hP Ψ.hP hP ⟨Φ.e, Φ.he_exp⟩ ⟨Ψ.e, Ψ.he_exp⟩ (by rw [hspΦ.2.1, hspΨ.2.1, heeq])
    have hed_eq : (dodStep 1 (code Φ)).2.1 = (code Ψ).2.1 :=
      huniq.2.1 (code Ψ).2.1 (hv_eq ▸ hf_eq ▸ hspΨ.2.2.2) he_ne'
    refine hflag_eq_of_code (by simpa [s1, (hstep_code 1 Φ).1] using hP) ?_
    rw [(hstep_code 1 Φ).2]
    exact Prod.ext hv_eq.symm (Prod.ext hed_eq hf_eq.symm)
  · -- s2 unique
    intro Φ Ψ hP hv he hf_ne
    have hspΦ := hcode_spec Φ
    have hspΨ := hcode_spec Ψ
    obtain ⟨bv, bf, heq⟩ := (isDodFlag_iff_fromEdge (code Φ).1 (code Φ).2.1 (code Φ).2.2).mp hspΦ.2.2.2
    have huniq := dodS_unique (code Φ).2.1 bv bf
    rw [heq] at huniq
    have hv_eq : (code Ψ).1 = (code Φ).1 := by
      have h2 := hiso_eq Φ.hP Ψ.hP hP ⟨Φ.v, Φ.hv_exp⟩ ⟨Ψ.v, Ψ.hv_exp⟩ hv
      rw [hspΦ.1, hspΨ.1] at h2
      exact (DodFace.vert.inj h2).symm
    have hed_eq : (code Ψ).2.1 = (code Φ).2.1 := by
      have h2 := hiso_eq Φ.hP Ψ.hP hP ⟨Φ.e, Φ.he_exp⟩ ⟨Ψ.e, Ψ.he_exp⟩ he
      rw [hspΦ.2.1, hspΨ.2.1] at h2
      exact (DodFace.edge.inj h2).symm
    have hf_ne' : (code Ψ).2.2 ≠ (code Φ).2.2 := by
      intro hfeq
      apply hf_ne
      exact hiso_inj Φ.hP Ψ.hP hP ⟨Φ.f, Φ.hf_exp⟩ ⟨Ψ.f, Ψ.hf_exp⟩ (by rw [hspΦ.2.2.1, hspΨ.2.2.1, hfeq])
    have hf_eq : (dodStep 2 (code Φ)).2.2 = (code Ψ).2.2 :=
      huniq.2.2 (code Ψ).2.2 (hv_eq ▸ hed_eq ▸ hspΨ.2.2.2) hf_ne'
    refine hflag_eq_of_code (by simpa [s2, (hstep_code 2 Φ).1] using hP) ?_
    rw [(hstep_code 2 Φ).2]
    exact Prod.ext hv_eq.symm (Prod.ext hed_eq.symm hf_eq)
  · -- facet transitivity
    intro Φ f' hf' hf'_dim
    obtain ⟨fc', hfc'⟩ := hclass_facet Φ.hP ⟨f', hf'⟩ hf'_dim
    obtain ⟨w, hw⟩ := dodFacet_trans_raw (code Φ) (hcode_spec Φ).2.2.2 fc'
    refine ⟨w, ?_⟩
    have hfold : ∀ (l : List (Fin 3)) (Ψ : Flag tiles),
        let res := l.foldl (fun Ψ k => match k with | 0 => s0 Ψ | 1 => s1 Ψ | 2 => s2 Ψ) Ψ
        res.P = Ψ.P ∧ code res = l.foldl (fun p k => dodStep k p) (code Ψ) := by
      intro l
      induction l with
      | nil => intro Ψ; exact ⟨rfl, rfl⟩
      | cons k ls ih =>
        intro Ψ
        simp only [List.foldl_cons]
        have hstep1 : (match k with | 0 => s0 Ψ | 1 => s1 Ψ | 2 => s2 Ψ) = stepF k Ψ := by
          fin_cases k <;> rfl
        rw [hstep1]
        have hih := ih (stepF k Ψ)
        exact ⟨hih.1.trans (hstep_code k Ψ).1, by rw [hih.2, (hstep_code k Ψ).2]⟩
    set res := w.foldl (fun Ψ k => match k with | 0 => s0 Ψ | 1 => s1 Ψ | 2 => s2 Ψ) Φ
    have hres := hfold w Φ
    have hres_P : res.P = Φ.P := hres.1
    have hres_fc : (code res).2.2 = fc' := by rw [hres.2]; exact hw
    have hsp_res := hcode_spec res
    exact hiso_inj res.hP Φ.hP hres_P ⟨res.f, res.hf_exp⟩ ⟨f', hf'⟩
      (by rw [hsp_res.2.2.1, hres_fc, hfc'])

/-! ## Lemma A3 (`exposed_face_hereditary`) -/

/-- **Lemma A3** (adapted from `exposed_trans_finite` in `proofs/arxiv-2406.01773.lean`,
credit: `@aliuyar1234`): Exposed faces of exposed faces of a convex polytope are exposed
faces of the polytope. -/
lemma exposed_face_hereditary {V : Finset Space} {F G : Set Space}
    (hF : IsExposed ℝ (convexHull ℝ (V : Set Space)) F)
    (hG : IsExposed ℝ F G) :
    IsExposed ℝ (convexHull ℝ (V : Set Space)) G := by
  open scoped Topology in
  intro hg
  obtain ⟨z, hz⟩ := hg
  have hzF := hG.subset hz
  have hzP := hF.subset hzF
  obtain ⟨f, hf⟩ := hF ⟨z, hzF⟩
  obtain ⟨g, hg⟩ := hG ⟨z, hz⟩
  change F = f.toExposed (convexHull ℝ (V : Set Space)) at hf
  change G = g.toExposed F at hg
  have hfz : ∀ x ∈ convexHull ℝ (V : Set Space), f x ≤ f z := (hf ▸ hzF : z ∈ f.toExposed _).2
  have hgz : ∀ x ∈ F, g x ≤ g z := (hg ▸ hz : z ∈ g.toExposed F).2
  have hfx : ∀ {x : Space}, x ∈ convexHull ℝ (V : Set Space) → (f x = f z ↔ x ∈ F) := by
    intro x hx
    refine ⟨fun h => hf.symm ▸ ⟨hx, fun u hu => (hfz _ hu).trans h.ge⟩, ?_⟩
    exact fun h => le_antisymm (hfz _ hx) ((hf ▸ h : x ∈ f.toExposed _).2 _ hzP)
  have hgx : ∀ {x : Space}, x ∈ F → (g x = g z ↔ x ∈ G) := by
    intro x hx
    refine ⟨fun h => hg.symm ▸ ⟨hx, fun u hu => (hgz _ hu).trans h.ge⟩, ?_⟩
    exact fun h => le_antisymm (hgz _ hx) ((hg ▸ h : x ∈ g.toExposed _).2 _ hzF)
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ (V : Set Space), x ∉ F →
      f x + t * g x < f z + t * g z := by
    rw [V.finite_toSet.eventually_all]
    intro x hx
    by_cases h : x ∈ F
    · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
    have hxp := subset_convexHull ℝ (V : Set Space) hx
    have hlt : f x < f z := lt_of_le_of_ne (hfz _ hxp) (fun e => h ((hfx hxp).mp e))
    have h₁ : Continuous (fun t : ℝ => f x + t * g x) := by fun_prop
    have h₂ : Continuous (fun t : ℝ => f z + t * g z) := by fun_prop
    exact (h₁.continuousAt.eventually_lt h₂.continuousAt (by simpa using hlt)).mono
      fun _ hh _ => hh
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, h⟩ := (htpos.and (he.filter_mono nhdsWithin_le_nhds)).exists
  let l := f + t • g
  have eval : ∀ x : Space, l x = f x + t * g x := fun _ => rfl
  have hle : ∀ x ∈ (V : Set Space), l x ≤ l z := by
    intro x hx
    by_cases hxF : x ∈ F
    · rw [eval, eval, (hfx (hF.subset hxF)).mpr hxF]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hgz _ hxF) ht.le)
    · exact (h x hx hxF).le
  have hall := linear_bound_hull l hle
  have eqG : ∀ {x : Space}, x ∈ (V : Set Space) →
      (x ∈ l.toExposed (convexHull ℝ (V : Set Space)) ↔ x ∈ G) := by
    intro x hx
    have hP := subset_convexHull ℝ (V : Set Space) hx
    have e : x ∈ l.toExposed (convexHull ℝ (V : Set Space)) ↔ l x = l z :=
      ⟨fun h => le_antisymm (hle x hx) (h.2 _ hzP),
       fun heq => ⟨hP, fun u hu => (hall _ hu).trans heq.ge⟩⟩
    rw [e, eval, eval]
    by_cases hxF : x ∈ F
    · rw [(hfx hP).mpr hxF, add_right_inj, mul_right_inj' ht.ne', hgx hxF]
    · exact iff_of_false (h x hx hxF).ne (fun h => hxF (hG.subset h))
  have same : (V : Set Space) ∩ l.toExposed (convexHull ℝ (V : Set Space)) =
      ((V : Set Space) ∩ F) ∩ G := by
    ext x
    exact ⟨fun ⟨hx, he⟩ => ⟨⟨hx, hG.subset ((eqG hx).mp he)⟩, (eqG hx).mp he⟩,
      fun ⟨⟨hx, _⟩, hg⟩ => ⟨hx, (eqG hx).mpr hg⟩⟩
  refine ⟨l, ?_⟩
  change G = l.toExposed (convexHull ℝ (V : Set Space))
  have hG' : IsExposed ℝ (convexHull ℝ ((V : Set Space) ∩ F)) G := exposed_eq_generated hF ▸ hG
  calc G = convexHull ℝ (((V : Set Space) ∩ F) ∩ G) := exposed_eq_generated hG'
       _ = _ := by
         rw [← same]
         exact (exposed_eq_generated (ContinuousLinearMap.toExposed.isExposed (l := l))).symm

/-! ## Relative Interior Subsumption & Lemmas A4, A5 -/

/-- If `F` and `G` are exposed faces of `P`, and `x ∈ intrinsicInterior ℝ F` lies in `G`,
then `F ⊆ G`. -/
private lemma subset_of_mem_intrinsicInterior_of_isExposed {P F G : Set Space}
    (hF : IsExposed ℝ P F) (hG : IsExposed ℝ P G)
    {x : Space} (hxF : x ∈ intrinsicInterior ℝ F) (hxG : x ∈ G) :
    F ⊆ G := by
  obtain ⟨l, hl⟩ := hG ⟨x, hxG⟩
  change G = l.toExposed P at hl
  have hx_max : ∀ z ∈ P, l z ≤ l x := (hl ▸ hxG : x ∈ l.toExposed P).2
  obtain ⟨⟨x', hx'A⟩, hx'_int, hx_eq⟩ := mem_intrinsicInterior.mp hxF
  dsimp only at hx_eq
  subst hx_eq
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior (⟨x', hx'A⟩ : affineSpan ℝ F) hx'_int
  intro y hyF
  have hyP : y ∈ P := hF.subset hyF
  have hly_le : l y ≤ l x' := hx_max y hyP
  have hly_ge : l x' ≤ l y := by
    by_cases hyx : y = x'
    · rw [hyx]
    · have hpos : 0 < ‖y - x'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      set t : ℝ := r / (2 * ‖y - x'‖)
      have ht : 0 < t := by positivity
      set z : Space := x' + (-t) • (y - x')
      have hzA : z ∈ affineSpan ℝ F := by
        have hyA : y ∈ affineSpan ℝ F := subset_affineSpan ℝ F hyF
        have hv : y -ᵥ x' ∈ (affineSpan ℝ F).direction := AffineSubspace.vsub_mem_direction hyA hx'A
        have htv : (-t) • (y -ᵥ x') ∈ (affineSpan ℝ F).direction :=
          (affineSpan ℝ F).direction.smul_mem (-t) hv
        have := AffineSubspace.vadd_mem_of_mem_direction htv hx'A
        simpa [z, vadd_eq_add, vsub_eq_sub, add_comm] using this
      have hz_ball : (⟨z, hzA⟩ : affineSpan ℝ F) ∈ Metric.ball (⟨x', hx'A⟩ : affineSpan ℝ F) r := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
        have : z - x' = (-t) • (y - x') := by simp [z]
        rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht]
        calc t * ‖y - x'‖ = r / 2 := by dsimp only [t]; field_simp
          _ < r := half_lt_self hr
      have hzF : z ∈ F := interior_subset (s := ((↑) ⁻¹' F : Set (affineSpan ℝ F))) (hr_ball hz_ball)
      have hlz : l z ≤ l x' := hx_max z (hF.subset hzF)
      simp only [z, map_add, map_smul, map_sub, smul_eq_mul, neg_mul] at hlz
      have h1 : t * (l x' - l y) ≤ 0 := by linarith
      have h2 : l x' - l y ≤ 0 := nonpos_of_mul_nonpos_right h1 ht
      linarith
  have hly_eq : l y = l x' := le_antisymm hly_le hly_ge
  rw [hl]
  exact ⟨hyP, fun w hw => (hx_max w hw).trans hly_eq.ge⟩

private lemma faceDim_eq_zero_of_empty : faceDim (∅ : Set Space) = 0 := by
  simp [faceDim]

/-- **Lemma A4**: Every facet of a tile `P ∈ tiles` is shared by a unique other tile
`Q ∈ tiles`, with `P ∩ Q = f` and `IsExposed ℝ Q f`. -/
lemma facet_shared_unique {tiles : Set (Set Space)}
    (hDod : ∀ P ∈ tiles, IsDodecahedral P)
    (hTile : IsFaceToFaceTiling tiles)
    {P : Set Space} (hP : P ∈ tiles)
    {f : Set Space} (hf : IsExposed ℝ P f) (hf_dim : faceDim f = 2) :
    (∃! Q : Set Space, Q ∈ tiles ∧ Q ≠ P ∧ f ⊆ Q) ∧
    (∀ Q ∈ tiles, Q ≠ P → f ⊆ Q → P ∩ Q = f ∧ IsExposed ℝ Q f) := by
  have hf_ne : f.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp; rw [hemp, faceDim_eq_zero_of_empty] at hf_dim; omega
  have hP_conv : Convex ℝ P := by
    obtain ⟨V, hV⟩ := (hDod P hP).2.1; rw [hV]; exact convex_convexHull ℝ _
  have hf_conv : Convex ℝ f := hf.convex hP_conv
  obtain ⟨x, hx_int⟩ := hf_ne.intrinsicInterior hf_conv
  have hxf : x ∈ f := intrinsicInterior_subset hx_int
  have hxP : x ∈ P := hf.subset hxf
  obtain ⟨d, hd_le, hcard, hface⟩ := hTile.2.2 x
  obtain ⟨G, hG_exp, hxG_int, hG_dim⟩ := hface P hP hxP
  have hGf : G = f := Subset.antisymm
    (subset_of_mem_intrinsicInterior_of_isExposed hG_exp hf hxG_int hxf)
    (subset_of_mem_intrinsicInterior_of_isExposed hf hG_exp hx_int (intrinsicInterior_subset hxG_int))
  have hd2 : d = 2 := by rw [← hG_dim, hGf, ← faceDim, hf_dim]
  have hcard2 : {R ∈ tiles | x ∈ R}.ncard = 2 := by rw [hcard, hd2]
  have hfin : {R ∈ tiles | x ∈ R}.Finite := Set.finite_of_ncard_ne_zero (by omega)
  -- Helper: any `Q ∈ tiles` with `Q ≠ P` and `x ∈ Q` satisfies `P ∩ Q = f` and `IsExposed ℝ Q f`.
  have hgeom : ∀ Q ∈ tiles, Q ≠ P → x ∈ Q → P ∩ Q = f ∧ IsExposed ℝ Q f := by
    intro Q hQ hne hxQ
    have hPQ := hTile.2.1 P hP Q hQ hne.symm
    have hf_sub_PQ : f ⊆ P ∩ Q :=
      subset_of_mem_intrinsicInterior_of_isExposed hf hPQ.1 hx_int ⟨hxP, hxQ⟩
    have hPQ_ne_P : P ∩ Q ≠ P := by
      intro heq
      have hP_sub_Q : P ⊆ Q := by rw [← heq]; exact Set.inter_subset_right
      obtain ⟨y, hy⟩ := (hDod P hP).1
      exact Set.disjoint_left.mp (disjoint_interior_of_ne hDod hTile hP hQ hne.symm)
        hy (interior_mono hP_sub_Q hy)
    have hPQ_dim_lt : faceDim (P ∩ Q) < 3 := by
      have h3 : faceDim P = 3 := by
        rw [faceDim, affineSpan_eq_top_of_interior_nonempty (hDod P hP).1,
          AffineSubspace.direction_top, finrank_top, finrank_space]
      rw [← h3]
      exact exposed_faceDim_lt hPQ.1 ⟨x, hxP, hxQ⟩ hPQ_ne_P
    have hf_eq_PQ : f = P ∩ Q := by
      by_contra hne_f
      have hlt : faceDim f < faceDim (P ∩ Q) :=
        exposed_faceDim_lt (hf.mono hPQ.1.subset hf_sub_PQ) hf_ne hne_f
      omega
    exact ⟨hf_eq_PQ.symm, hf_eq_PQ ▸ hPQ.2⟩
  constructor
  · -- Existence and uniqueness of `Q ∈ tiles` with `Q ≠ P` and `f ⊆ Q`.
    have hdiff_card : ({R ∈ tiles | x ∈ R} \ {P}).ncard = 1 := by
      have hmem : P ∈ {R ∈ tiles | x ∈ R} := ⟨hP, hxP⟩
      rw [Set.ncard_sdiff_singleton_of_mem hmem, hcard2]
    obtain ⟨Q, hQ_eq⟩ := Set.ncard_eq_one.mp hdiff_card
    have hQ_mem : Q ∈ {R ∈ tiles | x ∈ R} \ {P} := by rw [hQ_eq]; exact Set.mem_singleton Q
    have hQt : Q ∈ tiles := hQ_mem.1.1
    have hxQ : x ∈ Q := hQ_mem.1.2
    have hQne : Q ≠ P := hQ_mem.2
    have hfQ : f ⊆ Q := by rw [← (hgeom Q hQt hQne hxQ).1]; exact Set.inter_subset_right
    refine ⟨Q, ⟨hQt, hQne, hfQ⟩, ?_⟩
    rintro R ⟨hRt, hRne, hfR⟩
    have hR_mem : R ∈ {S ∈ tiles | x ∈ S} \ {P} := ⟨⟨hRt, hfR hxf⟩, hRne⟩
    rw [hQ_eq] at hR_mem
    exact hR_mem
  · intro Q hQ hne hfQ
    exact hgeom Q hQ hne (hfQ hxf)

/-- **Lemma A5**: Every edge of a tile `P ∈ tiles` lies in exactly 3 tiles. -/
lemma edge_in_three_tiles {tiles : Set (Set Space)}
    (hDod : ∀ P ∈ tiles, IsDodecahedral P)
    (hTile : IsFaceToFaceTiling tiles)
    {P : Set Space} (hP : P ∈ tiles)
    {e : Set Space} (he : IsExposed ℝ P e) (he_dim : faceDim e = 1) :
    {Q ∈ tiles | e ⊆ Q}.ncard = 3 := by
  have he_ne : e.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp; rw [hemp, faceDim_eq_zero_of_empty] at he_dim; omega
  have hP_conv : Convex ℝ P := by
    obtain ⟨V, hV⟩ := (hDod P hP).2.1; rw [hV]; exact convex_convexHull ℝ _
  have he_conv : Convex ℝ e := he.convex hP_conv
  obtain ⟨x, hx_int⟩ := he_ne.intrinsicInterior he_conv
  have hxe : x ∈ e := intrinsicInterior_subset hx_int
  have hxP : x ∈ P := he.subset hxe
  obtain ⟨d, hd_le, hcard, hface⟩ := hTile.2.2 x
  obtain ⟨G, hG_exp, hxG_int, hG_dim⟩ := hface P hP hxP
  have hGe : G = e := Subset.antisymm
    (subset_of_mem_intrinsicInterior_of_isExposed hG_exp he hxG_int hxe)
    (subset_of_mem_intrinsicInterior_of_isExposed he hG_exp hx_int (intrinsicInterior_subset hxG_int))
  have hd1 : d = 1 := by rw [← hG_dim, hGe, ← faceDim, he_dim]
  have hset_eq : {Q ∈ tiles | e ⊆ Q} = {Q ∈ tiles | x ∈ Q} := by
    ext Q
    constructor
    · rintro ⟨hQ, heQ⟩; exact ⟨hQ, heQ hxe⟩
    · rintro ⟨hQ, hxQ⟩
      refine ⟨hQ, ?_⟩
      by_cases hQP : Q = P
      · subst hQP; exact he.subset
      · have hPQ := (hTile.2.1 P hP Q hQ (Ne.symm hQP)).1
        exact (subset_of_mem_intrinsicInterior_of_isExposed he hPQ hx_int ⟨hxP, hxQ⟩).trans
          Set.inter_subset_right
  rw [hset_eq, hcard, hd1]

/-- **Assembly of Part (a)**: Construct the `H₄` Coxeter flag
action from A2–A5. -/
lemma flag_action_of_tiling {tiles : Set (Set Space)}
    (hDod : ∀ P ∈ tiles, IsDodecahedral P)
    (hTile : IsFaceToFaceTiling tiles) :
    Nonempty (H4FlagAction tiles) := by
  classical
  have hDodStr := dodecahedron_flag_structure hDod
  obtain ⟨_, _, hTileFlag, s0, s1, s2, hs0_inv, hs1_inv, hs2_inv,
    hs01, hs12, hs02, hs0_fix, hs1_fix, hs2_fix, hs0_uniq, hs1_uniq, hs2_uniq, htrans⟩ := hDodStr
  have htiles_ne : tiles.Nonempty := by
    have h0 : (0 : Space) ∈ (⋃ P ∈ tiles, P) := by rw [hTile.1]; trivial
    rcases mem_iUnion₂.mp h0 with ⟨P, hP, _⟩
    exact ⟨P, hP⟩
  have hs3_ex : ∀ Φ : Flag tiles, ∃ Q, Q ∈ tiles ∧ Q ≠ Φ.P ∧ Φ.f ⊆ Q :=
    fun Φ => (facet_shared_unique hDod hTile Φ.hP Φ.hf_exp Φ.hf_dim).1.exists
  let s3Tile : Flag tiles → Set Space := fun Φ => Classical.choose (hs3_ex Φ)
  have hs3_mem : ∀ Φ, s3Tile Φ ∈ tiles ∧ s3Tile Φ ≠ Φ.P ∧ Φ.f ⊆ s3Tile Φ :=
    fun Φ => Classical.choose_spec (hs3_ex Φ)
  have hs3_geom : ∀ Φ, Φ.P ∩ s3Tile Φ = Φ.f ∧ IsExposed ℝ (s3Tile Φ) Φ.f := fun Φ =>
    (facet_shared_unique hDod hTile Φ.hP Φ.hf_exp Φ.hf_dim).2
      (s3Tile Φ) (hs3_mem Φ).1 (hs3_mem Φ).2.1 (hs3_mem Φ).2.2
  have hs3_uniq : ∀ (Φ : Flag tiles) (Q : Set Space),
      Q ∈ tiles → Q ≠ Φ.P → Φ.f ⊆ Q → s3Tile Φ = Q := fun Φ Q hQ hne hfQ =>
    (facet_shared_unique hDod hTile Φ.hP Φ.hf_exp Φ.hf_dim).1.unique
      (hs3_mem Φ) ⟨hQ, hne, hfQ⟩
  have hQ_exp : ∀ (Φ : Flag tiles) (G : Set Space), IsExposed ℝ Φ.P G → G ⊆ Φ.f →
      IsExposed ℝ (s3Tile Φ) G := by
    intro Φ G hG hGf
    have hGf_exp : IsExposed ℝ Φ.f G := hG.mono Φ.hf_exp.subset hGf
    obtain ⟨V, hV⟩ := (hDod (s3Tile Φ) (hs3_mem Φ).1).2.1
    rw [hV]
    exact exposed_face_hereditary (hV ▸ (hs3_geom Φ).2) hGf_exp
  let s3 : Flag tiles → Flag tiles := fun Φ =>
    { v := Φ.v
      e := Φ.e
      f := Φ.f
      P := s3Tile Φ
      hP := (hs3_mem Φ).1
      hv_exp := hQ_exp Φ Φ.v Φ.hv_exp (Φ.hve.trans Φ.hef)
      he_exp := hQ_exp Φ Φ.e Φ.he_exp Φ.hef
      hf_exp := (hs3_geom Φ).2
      hv_ne := Φ.hv_ne
      hve := Φ.hve
      hef := Φ.hef
      hv_dim := Φ.hv_dim
      he_dim := Φ.he_dim
      hf_dim := Φ.hf_dim }
  have flag_ext : ∀ {Φ Ψ : Flag tiles}, Φ.v = Ψ.v → Φ.e = Ψ.e → Φ.f = Ψ.f → Φ.P = Ψ.P → Φ = Ψ := by
    intro Φ Ψ hv he hf hP
    cases Φ; cases Ψ; simp only at hv he hf hP; subst hv; subst he; subst hf; subst hP; rfl
  have hs3_inv : ∀ Φ, s3 (s3 Φ) = Φ := by
    intro Φ
    exact flag_ext rfl rfl rfl
      (hs3_uniq (s3 Φ) Φ.P Φ.hP (hs3_mem Φ).2.1.symm Φ.hf_exp.subset)
  have hs03 : ∀ Φ, s0 (s3 Φ) = s3 (s0 Φ) := by
    intro Φ
    have hP_eq : (s3 (s0 Φ)).P = (s3 Φ).P := by
      have h1 := hs0_fix Φ
      exact hs3_uniq (s0 Φ) (s3Tile Φ) (hs3_mem Φ).1 (h1.1.symm ▸ (hs3_mem Φ).2.1)
        (h1.2.2.1.symm ▸ (hs3_mem Φ).2.2)
    exact hs0_uniq (s3 Φ) (s3 (s0 Φ)) hP_eq.symm (hs0_fix Φ).2.1.symm (hs0_fix Φ).2.2.1.symm
      (hs0_fix Φ).2.2.2.symm
  have hs13 : ∀ Φ, s1 (s3 Φ) = s3 (s1 Φ) := by
    intro Φ
    have hP_eq : (s3 (s1 Φ)).P = (s3 Φ).P := by
      have h1 := hs1_fix Φ
      exact hs3_uniq (s1 Φ) (s3Tile Φ) (hs3_mem Φ).1 (h1.1.symm ▸ (hs3_mem Φ).2.1)
        (h1.2.2.1.symm ▸ (hs3_mem Φ).2.2)
    exact hs1_uniq (s3 Φ) (s3 (s1 Φ)) hP_eq.symm (hs1_fix Φ).2.1.symm (hs1_fix Φ).2.2.1.symm
      (hs1_fix Φ).2.2.2.symm
  have hs23 : ∀ Φ, s2 (s3 (s2 Φ)) = s3 (s2 (s3 Φ)) := by
    intro Φ
    -- Walk around edge `Φ.e` by alternating `s3` and `s2`: `(s2 ∘ s3)³ Φ = Φ`.
    set Φ₁ := s3 Φ
    set Φ₂ := s2 Φ₁
    set Φ₃ := s3 Φ₂
    set Φ₄ := s2 Φ₃
    set Φ₅ := s3 Φ₄
    have hP12 : Φ₁.P ≠ Φ.P := (hs3_mem Φ).2.1
    have hP23 : Φ₃.P ≠ Φ₁.P := by
      have : Φ₂.P = Φ₁.P := (hs2_fix Φ₁).1
      rw [← this]; exact (hs3_mem Φ₂).2.1
    have hP13 : Φ₃.P ≠ Φ.P := by
      intro heq
      have hf2_sub_P1 : Φ₂.f ⊆ Φ.P := heq ▸ (hs3_mem Φ₂).2.2
      have hf2_sub_P2 : Φ₂.f ⊆ Φ₁.P := (hs2_fix Φ₁).1 ▸ Φ₂.hf_exp.subset
      have hf2_sub_f1 : Φ₂.f ⊆ Φ.f := by
        rw [← (hs3_geom Φ).1]
        exact Set.subset_inter hf2_sub_P1 hf2_sub_P2
      exact (hs2_fix Φ₁).2.2.2.2 hf2_sub_f1
    -- All three distinct tiles `Φ.P, Φ₁.P, Φ₃.P` contain `Φ.e`.
    have he_eq1 : Φ₁.e = Φ.e := rfl
    have he_eq2 : Φ₂.e = Φ.e := (hs2_fix Φ₁).2.2.1
    have he_eq3 : Φ₃.e = Φ.e := he_eq2
    have he_eq4 : Φ₄.e = Φ.e := (hs2_fix Φ₃).2.2.1.trans he_eq3
    have he_eq5 : Φ₅.e = Φ.e := he_eq4
    have h3card : {Q ∈ tiles | Φ.e ⊆ Q}.ncard = 3 :=
      edge_in_three_tiles hDod hTile Φ.hP Φ.he_exp Φ.he_dim
    have hfin : {Q ∈ tiles | Φ.e ⊆ Q}.Finite := Set.finite_of_ncard_ne_zero (by omega)
    have hsub3 : ({Φ.P, Φ₁.P, Φ₃.P} : Set (Set Space)) ⊆ {Q ∈ tiles | Φ.e ⊆ Q} := by
      rintro Q (rfl | rfl | rfl)
      · exact ⟨Φ.hP, Φ.he_exp.subset⟩
      · exact ⟨Φ₁.hP, he_eq1 ▸ Φ₁.he_exp.subset⟩
      · exact ⟨Φ₃.hP, he_eq3 ▸ Φ₃.he_exp.subset⟩
    have hcard3 : ({Φ.P, Φ₁.P, Φ₃.P} : Set (Set Space)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair hP23.symm]
      simp [hP12.symm, hP13.symm]
    have hset_eq : ({Φ.P, Φ₁.P, Φ₃.P} : Set (Set Space)) = {Q ∈ tiles | Φ.e ⊆ Q} :=
      Set.eq_of_subset_of_ncard_le hsub3 (by rw [hcard3, h3card]) hfin
    -- `Φ₅.P` is in `{Q ∈ tiles | Φ.e ⊆ Q} = {Φ.P, Φ₁.P, Φ₃.P}`, and `Φ₅.P ≠ Φ₃.P`, `Φ₅.P ≠ Φ₁.P`.
    have hP5_mem : Φ₅.P ∈ ({Φ.P, Φ₁.P, Φ₃.P} : Set (Set Space)) := by
      rw [hset_eq]; exact ⟨Φ₅.hP, he_eq5 ▸ Φ₅.he_exp.subset⟩
    have hP5_ne3 : Φ₅.P ≠ Φ₃.P := by
      have : Φ₄.P = Φ₃.P := (hs2_fix Φ₃).1
      rw [← this]; exact (hs3_mem Φ₄).2.1
    have hP5_ne1 : Φ₅.P ≠ Φ₁.P := by
      intro heq
      have hf4_sub_P2 : Φ₄.f ⊆ Φ₂.P := by rw [(hs2_fix Φ₁).1, ← heq]; exact (hs3_mem Φ₄).2.2
      have hf4_sub_P3 : Φ₄.f ⊆ Φ₃.P := (hs2_fix Φ₃).1 ▸ Φ₄.hf_exp.subset
      have hf4_sub_f2 : Φ₄.f ⊆ Φ₂.f := by
        rw [← (hs3_geom Φ₂).1]
        exact Set.subset_inter hf4_sub_P2 hf4_sub_P3
      exact (hs2_fix Φ₃).2.2.2.2 hf4_sub_f2
    have hP5_eq : Φ₅.P = Φ.P := by
      rcases hP5_mem with h | h | h
      · exact h
      · exact (hP5_ne1 h).elim
      · exact (hP5_ne3 h).elim
    -- Also `Φ₅.f ≠ Φ.f` (else `Φ₃.P` would be a second tile `≠ Φ.P` containing `Φ.f`,
    -- contradicting uniqueness of `Φ₁.P`).
    have hf5_ne : Φ₅.f ≠ Φ.f := by
      intro heq
      have hf_sub_P3 : Φ.f ⊆ Φ₃.P := by
        have : Φ₄.f ⊆ Φ₃.P := (hs2_fix Φ₃).1 ▸ Φ₄.hf_exp.subset
        exact heq ▸ this
      have := hs3_uniq Φ Φ₃.P Φ₃.hP hP13 hf_sub_P3
      exact hP23 this.symm
    have hv_eq5 : Φ₅.v = Φ.v := (hs2_fix Φ₃).2.1.trans (hs2_fix Φ₁).2.1
    have hs2_Φ5 : s2 Φ₅ = Φ := hs2_uniq Φ₅ Φ hP5_eq hv_eq5 he_eq5 hf5_ne
    -- Now `s2 (s3 (s2 (s3 (s2 (s3 Φ))))) = Φ`, so apply `s2` and `s3` to rearrange!
    have h6 : s2 (s3 (s2 (s3 (s2 (s3 Φ))))) = Φ := hs2_Φ5
    calc s2 (s3 (s2 Φ))
        = s2 (s3 (s2 (s2 (s3 (s2 (s3 (s2 (s3 Φ)))))))) := by rw [h6]
      _ = s2 (s3 (s3 (s2 (s3 (s2 (s3 Φ)))))) := by rw [hs2_inv]
      _ = s2 (s2 (s3 (s2 (s3 Φ)))) := by rw [hs3_inv]
      _ = s3 (s2 (s3 Φ)) := by rw [hs2_inv]
  let s : Fin 4 → Flag tiles → Flag tiles := fun k =>
    match k with
    | 0 => s0
    | 1 => s1
    | 2 => s2
    | 3 => s3
  refine ⟨
    { s := s
      s_inv := fun k Φ => by fin_cases k <;> simp [s, hs0_inv, hs1_inv, hs2_inv, hs3_inv]
      s01_braid := hs01
      s12_braid := hs12
      s23_braid := hs23
      s02_comm := hs02
      s03_comm := hs03
      s13_comm := hs13
      tile_eq_of_ne3 := fun k hk Φ => by
        fin_cases k
        · exact (hs0_fix Φ).1
        · exact (hs1_fix Φ).1
        · exact (hs2_fix Φ).1
        · exact (hk rfl).elim
      facet_trans := fun Φ f' hf' hf'_dim => by
        obtain ⟨w, hw⟩ := htrans Φ f' hf' hf'_dim
        refine ⟨w.map Fin.castSucc, fun k hk => ?_, ?_⟩
        · rcases List.mem_map.mp hk with ⟨m, _, rfl⟩
          fin_cases m <;> decide
        · have hfold : ∀ (l : List (Fin 3)) (Ψ : Flag tiles),
              (l.map Fin.castSucc).foldl (fun Ψ k => s k Ψ) Ψ =
              l.foldl (fun Ψ k => match k with | 0 => s0 Ψ | 1 => s1 Ψ | 2 => s2 Ψ) Ψ := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons m ls ih =>
              intro Ψ
              simp only [List.map_cons, List.foldl_cons]
              rw [ih]
              fin_cases m <;> rfl
          rw [hfold]
          exact hw
      s3_facet := fun Φ Q hQ hne hfQ => hs3_uniq Φ Q hQ hne hfQ
      nonempty := by
        obtain ⟨P, hP⟩ := htiles_ne
        obtain ⟨Φ, _⟩ := hTileFlag P hP
        exact ⟨Φ⟩ }⟩

/-! ## Part (b): Finite Forcing via H₄ / H₃ Coxeter Coset Rewriting -/

/-- Apply a word of generators `k ∈ Fin 4` left-to-right to a flag. -/
def applyWord {tiles : Set (Set Space)} (A : H4FlagAction tiles)
    (Φ : Flag tiles) (w : List (Fin 4)) : Flag tiles :=
  w.foldl (fun Ψ k => A.s k Ψ) Φ

lemma applyWord_nil {tiles : Set (Set Space)} (A : H4FlagAction tiles) (Φ : Flag tiles) :
    applyWord A Φ [] = Φ := rfl

lemma applyWord_cons {tiles : Set (Set Space)} (A : H4FlagAction tiles) (Φ : Flag tiles)
    (k : Fin 4) (w : List (Fin 4)) :
    applyWord A Φ (k :: w) = applyWord A (A.s k Φ) w := rfl

lemma applyWord_append {tiles : Set (Set Space)} (A : H4FlagAction tiles) (Φ : Flag tiles)
    (u v : List (Fin 4)) :
    applyWord A Φ (u ++ v) = applyWord A (applyWord A Φ u) v := by
  simp [applyWord, List.foldl_append]

/-- A word in the dodecahedron stabilizer `H₃ = ⟨s₀, s₁, s₂⟩`. -/
def HWord (w : List (Fin 4)) : Prop := ∀ k ∈ w, k ≠ 3

lemma tile_applyWord_of_HWord {tiles : Set (Set Space)} (A : H4FlagAction tiles)
    (Φ : Flag tiles) {h : List (Fin 4)} (hh : HWord h) :
    (applyWord A Φ h).P = Φ.P := by
  induction h generalizing Φ with
  | nil => rfl
  | cons k hs ih =>
    rw [applyWord_cons, ih _ (fun j hj => hh j (List.mem_cons_of_mem k hj))]
    exact A.tile_eq_of_ne3 k (hh k (List.mem_cons_self ..)) Φ

/-- Equivalence of words in the Coxeter group `H₄ = [5,3,3]`, generated by the
Coxeter relations (one involution move per generator and the six braid/commutation moves). -/
inductive CoxeterEquiv : List (Fin 4) → List (Fin 4) → Prop
  | refl (w) : CoxeterEquiv w w
  | symm {u v} : CoxeterEquiv u v → CoxeterEquiv v u
  | trans {u v w} : CoxeterEquiv u v → CoxeterEquiv v w → CoxeterEquiv u w
  | append {u₁ u₂ v₁ v₂} :
      CoxeterEquiv u₁ u₂ → CoxeterEquiv v₁ v₂ → CoxeterEquiv (u₁ ++ v₁) (u₂ ++ v₂)
  | inv (k : Fin 4) : CoxeterEquiv [k, k] []
  | braid01 : CoxeterEquiv [0, 1, 0, 1, 0] [1, 0, 1, 0, 1]
  | braid12 : CoxeterEquiv [1, 2, 1] [2, 1, 2]
  | braid23 : CoxeterEquiv [2, 3, 2] [3, 2, 3]
  | comm02 : CoxeterEquiv [0, 2] [2, 0]
  | comm03 : CoxeterEquiv [0, 3] [3, 0]
  | comm13 : CoxeterEquiv [1, 3] [3, 1]

/-- **Soundness of `CoxeterEquiv`**: equivalent words act identically on any
`H4FlagAction`. -/
lemma coxeterEquiv_sound {tiles : Set (Set Space)} (A : H4FlagAction tiles)
    {u v : List (Fin 4)} (h : CoxeterEquiv u v) :
    ∀ Φ : Flag tiles, applyWord A Φ u = applyWord A Φ v := by
  induction h with
  | refl _ => intro _; rfl
  | symm _ ih => intro Φ; exact (ih Φ).symm
  | trans _ _ ih1 ih2 => intro Φ; exact (ih1 Φ).trans (ih2 Φ)
  | append _ _ ih1 ih2 =>
    intro Φ
    rw [applyWord_append, applyWord_append, ih1 Φ, ih2]
  | inv k => intro Φ; simp [applyWord, A.s_inv]
  | braid01 => intro Φ; simp only [applyWord, List.foldl]; exact A.s01_braid Φ
  | braid12 => intro Φ; simp only [applyWord, List.foldl]; exact A.s12_braid Φ
  | braid23 => intro Φ; simp only [applyWord, List.foldl]; exact A.s23_braid Φ
  | comm02 => intro Φ; simp only [applyWord, List.foldl]; exact (A.s02_comm Φ).symm
  | comm03 => intro Φ; simp only [applyWord, List.foldl]; exact (A.s03_comm Φ).symm
  | comm13 => intro Φ; simp only [applyWord, List.foldl]; exact (A.s13_comm Φ).symm

private def h4Word (i : Fin 120) : List (Fin 4) :=
  match i.val with
  | 0 => []
  | 1 => [3]
  | 2 => [2, 3]
  | 3 => [1, 2, 3]
  | 4 => [0, 1, 2, 3]
  | 5 => [1, 0, 1, 2, 3]
  | 6 => [0, 1, 0, 1, 2, 3]
  | 7 => [2, 1, 0, 1, 2, 3]
  | 8 => [2, 0, 1, 0, 1, 2, 3]
  | 9 => [3, 2, 1, 0, 1, 2, 3]
  | 10 => [1, 2, 0, 1, 0, 1, 2, 3]
  | 11 => [3, 2, 0, 1, 0, 1, 2, 3]
  | 12 => [0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 13 => [3, 1, 2, 0, 1, 0, 1, 2, 3]
  | 14 => [1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 15 => [3, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 16 => [2, 3, 1, 2, 0, 1, 0, 1, 2, 3]
  | 17 => [2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 18 => [3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 19 => [2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 20 => [3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 21 => [2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 22 => [1, 2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 23 => [2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 24 => [1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 25 => [0, 1, 2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 26 => [1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 27 => [0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 28 => [1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 29 => [0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 30 => [1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 31 => [2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 32 => [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 33 => [0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 34 => [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 35 => [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 36 => [0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 37 => [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 38 => [2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 39 => [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 40 => [2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 41 => [3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 42 => [1, 2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 43 => [3, 2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 44 => [1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 45 => [3, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 46 => [0, 1, 2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 47 => [3, 1, 2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 48 => [0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 49 => [3, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 50 => [3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 51 => [2, 3, 1, 2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 52 => [1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 53 => [3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 54 => [2, 3, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 55 => [2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 56 => [2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 57 => [3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 58 => [2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 59 => [1, 2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 60 => [3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 61 => [2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 62 => [1, 2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 63 => [0, 1, 2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 64 => [2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 65 => [1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 66 => [0, 1, 2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 67 => [1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 68 => [1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 69 => [0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 70 => [1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 71 => [2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 72 => [0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 73 => [1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 74 => [2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 75 => [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 76 => [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 77 => [0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 78 => [2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 79 => [3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 80 => [0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 81 => [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 82 => [2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 83 => [3, 2, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 84 => [2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 85 => [3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 86 => [1, 2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 87 => [3, 2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 88 => [1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 89 => [3, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 90 => [3, 1, 2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 91 => [0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 92 => [3, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 93 => [2, 3, 1, 2, 0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 94 => [1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 95 => [3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 96 => [2, 3, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 97 => [2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 98 => [3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 99 => [2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 100 => [3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 101 => [2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 102 => [1, 2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 103 => [2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 104 => [1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 105 => [0, 1, 2, 3, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 106 => [1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 107 => [0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 108 => [0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 109 => [1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 110 => [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 111 => [0, 1, 0, 1, 2, 3, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 112 => [0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 113 => [2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 114 => [2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 115 => [1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 116 => [0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 117 => [1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | 118 => [2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]
  | _ => [3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3]

private def h4Trans (i : Fin 120) (k : Fin 4) : Fin 120 × List (Fin 4) × List Nat :=
  match i.val, k.val with
  | 0, 0 => (0, [0], [])
  | 0, 1 => (0, [1], [])
  | 0, 2 => (0, [2], [])
  | 0, _ => (1, [], [])
  | 1, 0 => (1, [0], [8])
  | 1, 1 => (1, [1], [9])
  | 1, 2 => (2, [], [])
  | 1, _ => (0, [], [3])
  | 2, 0 => (2, [0], [7, 18])
  | 2, 1 => (3, [], [])
  | 2, 2 => (1, [], [2])
  | 2, _ => (2, [2], [6])
  | 3, 0 => (4, [], [])
  | 3, 1 => (2, [], [1])
  | 3, 2 => (3, [1], [5, 29])
  | 3, _ => (3, [2], [9, 16])
  | 4, 0 => (3, [], [0])
  | 4, 1 => (5, [], [])
  | 4, 2 => (4, [1], [7, 15, 39])
  | 4, _ => (4, [2], [8, 19, 26])
  | 5, 0 => (6, [], [])
  | 5, 1 => (4, [], [1])
  | 5, 2 => (7, [], [])
  | 5, _ => (5, [2], [9, 18, 29, 36])
  | 6, 0 => (5, [], [0])
  | 6, 1 => (6, [0], [4, 47, 58])
  | 6, 2 => (8, [], [])
  | 6, _ => (6, [2], [8, 19, 28, 39, 46])
  | 7, 0 => (8, [], [7])
  | 7, 1 => (7, [1], [5, 27, 35, 59])
  | 7, 2 => (5, [], [2])
  | 7, _ => (9, [], [])
  | 8, 0 => (7, [], [17, 0])
  | 8, 1 => (10, [], [])
  | 8, 2 => (6, [], [2])
  | 8, _ => (11, [], [])
  | 9, 0 => (11, [], [8, 17])
  | 9, 1 => (9, [1], [9, 15, 37, 45, 69])
  | 9, 2 => (9, [2], [6, 29, 38, 49, 56])
  | 9, _ => (7, [], [3])
  | 10, 0 => (12, [], [])
  | 10, 1 => (8, [], [1])
  | 10, 2 => (10, [0], [5, 24, 67, 78])
  | 10, _ => (13, [], [])
  | 11, 0 => (9, [], [27, 18, 0])
  | 11, 1 => (13, [], [27, 9, 27])
  | 11, 2 => (11, [2], [6, 28, 39, 48, 59, 66])
  | 11, _ => (8, [], [3])
  | 12, 0 => (10, [], [0])
  | 12, 1 => (14, [], [])
  | 12, 2 => (12, [0], [37, 7, 37, 15, 34, 77, 88])
  | 12, _ => (15, [], [])
  | 13, 0 => (15, [], [37, 8, 37])
  | 13, 1 => (11, [], [37, 19, 37, 1])
  | 13, 2 => (16, [], [])
  | 13, _ => (10, [], [3])
  | 14, 0 => (14, [1], [47, 4, 45, 67, 75, 37, 99])
  | 14, 1 => (12, [], [1])
  | 14, 2 => (17, [], [])
  | 14, _ => (18, [], [])
  | 15, 0 => (13, [], [47, 18, 47, 0])
  | 15, 1 => (18, [], [47, 9, 47])
  | 15, 2 => (19, [], [])
  | 15, _ => (12, [], [3])
  | 16, 0 => (19, [], [47, 29, 38, 7, 38, 29, 18, 47])
  | 16, 1 => (16, [2], [47, 29, 38, 5, 38, 47, 26, 48, 59, 68, 79, 86, 37, 19, 37])
  | 16, 2 => (13, [], [2])
  | 16, _ => (16, [0], [47, 6, 47, 25, 44, 87, 98])
  | 17, 0 => (17, [1], [57, 7, 14, 55, 77, 85, 47, 109])
  | 17, 1 => (17, [0], [57, 5, 27, 57, 35, 54, 97, 108])
  | 17, 2 => (14, [], [2])
  | 17, _ => (20, [], [])
  | 18, 0 => (18, [1], [57, 8, 14, 55, 77, 85, 47, 109])
  | 18, 1 => (15, [], [57, 19, 57, 1])
  | 18, 2 => (21, [], [])
  | 18, _ => (14, [], [3])
  | 19, 0 => (16, [], [57, 28, 39, 48, 17, 48, 39, 57, 0])
  | 19, 1 => (22, [], [])
  | 19, 2 => (15, [], [2])
  | 19, _ => (19, [0], [57, 6, 27, 57, 35, 54, 97, 108])
  | 20, 0 => (20, [1], [67, 8, 17, 24, 65, 87, 95, 57, 119])
  | 20, 1 => (20, [0], [67, 9, 15, 37, 67, 45, 64, 107, 118])
  | 20, 2 => (23, [], [])
  | 20, _ => (17, [], [3])
  | 21, 0 => (21, [1], [67, 29, 38, 49, 58, 7, 58, 49, 38, 29, 18, 24, 65, 87, 95, 57, 119])
  | 21, 1 => (24, [], [])
  | 21, 2 => (18, [], [2])
  | 21, _ => (23, [], [67, 6, 67])
  | 22, 0 => (25, [], [])
  | 22, 1 => (19, [], [1])
  | 22, 2 => (24, [], [67, 38, 49, 58, 5, 58, 49, 38, 29, 67])
  | 22, _ => (22, [0], [67, 38, 49, 58, 27, 9, 27, 58, 49, 38, 16, 37, 67, 45, 64, 107, 118])
  | 23, 0 => (23, [1], [77, 7, 18, 27, 34, 75, 97, 105, 67, 129])
  | 23, 1 => (26, [], [])
  | 23, 2 => (20, [], [2])
  | 23, _ => (21, [], [77, 16, 77, 3])
  | 24, 0 => (27, [], [])
  | 24, 1 => (21, [], [1])
  | 24, 2 => (22, [], [77, 39, 48, 59, 68, 15, 68, 59, 48, 77, 2])
  | 24, _ => (26, [], [77, 39, 48, 59, 68, 9, 68, 59, 48, 39, 16, 77])
  | 25, 0 => (22, [], [0])
  | 25, 1 => (28, [], [])
  | 25, 2 => (27, [], [77, 48, 59, 68, 37, 7, 37, 15, 68, 59, 48, 39, 77])
  | 25, _ => (25, [0], [77, 48, 59, 68, 37, 8, 19, 37, 68, 59, 48, 26, 47, 77, 55, 74, 117, 128])
  | 26, 0 => (29, [], [])
  | 26, 1 => (23, [], [1])
  | 26, 2 => (26, [0], [87, 5, 29, 35, 57, 87, 65, 84, 127, 138])
  | 26, _ => (24, [], [87, 26, 49, 58, 69, 78, 19, 78, 69, 58, 49, 87, 3])
  | 27, 0 => (24, [], [0])
  | 27, 1 => (30, [], [])
  | 27, 2 => (25, [], [87, 49, 58, 69, 78, 25, 47, 17, 47, 78, 69, 58, 87, 2])
  | 27, _ => (29, [], [87, 49, 58, 69, 78, 8, 19, 78, 69, 58, 49, 26, 87])
  | 28, 0 => (28, [2], [87, 58, 69, 78, 47, 4, 45, 67, 37, 76, 99, 108, 119, 126, 68, 59, 48, 77])
  | 28, 1 => (25, [], [1])
  | 28, 2 => (31, [], [])
  | 28, _ => (28, [0], [87, 58, 69, 78, 47, 9, 18, 29, 47, 78, 69, 58, 36, 57, 87, 65, 84, 127, 138])
  | 29, 0 => (26, [], [0])
  | 29, 1 => (32, [], [])
  | 29, 2 => (29, [0], [97, 7, 15, 39, 45, 67, 97, 75, 94, 137, 148])
  | 29, _ => (27, [], [97, 36, 59, 68, 79, 88, 29, 18, 88, 79, 68, 59, 97, 3])
  | 30, 0 => (33, [], [])
  | 30, 1 => (27, [], [1])
  | 30, 2 => (34, [], [])
  | 30, _ => (32, [], [97, 59, 68, 79, 88, 9, 18, 29, 88, 79, 68, 59, 36, 97])
  | 31, 0 => (31, [2], [97, 68, 79, 88, 57, 7, 14, 55, 77, 47, 86, 109, 118, 129, 136, 78, 69, 58, 87])
  | 31, 1 => (34, [], [97, 68, 79, 88, 57, 5, 27, 57, 35, 88, 79, 68, 59, 97])
  | 31, 2 => (28, [], [2])
  | 31, _ => (35, [], [])
  | 32, 0 => (36, [], [])
  | 32, 1 => (29, [], [1])
  | 32, 2 => (37, [], [])
  | 32, _ => (30, [], [107, 46, 69, 78, 89, 98, 39, 28, 19, 98, 89, 78, 69, 107, 3])
  | 33, 0 => (30, [], [0])
  | 33, 1 => (33, [1], [107, 69, 78, 89, 98, 4, 47, 98, 89, 78, 69, 58, 64, 105, 127, 135, 97, 159])
  | 33, 2 => (38, [], [])
  | 33, _ => (36, [], [107, 69, 78, 89, 98, 8, 19, 28, 39, 98, 89, 78, 69, 46, 107])
  | 34, 0 => (38, [], [107, 69, 78, 89, 98, 7, 98, 89, 78, 69, 107])
  | 34, 1 => (31, [], [107, 69, 78, 89, 98, 45, 67, 37, 15, 67, 98, 89, 78, 107, 1])
  | 34, 2 => (30, [], [2])
  | 34, _ => (39, [], [])
  | 35, 0 => (35, [2], [107, 78, 89, 98, 67, 8, 17, 24, 65, 87, 57, 96, 119, 128, 139, 146, 88, 79, 68, 97])
  | 35, 1 => (39, [], [107, 78, 89, 98, 67, 9, 15, 37, 67, 45, 98, 89, 78, 69, 107])
  | 35, 2 => (35, [0], [107, 78, 89, 98, 67, 6, 29, 38, 49, 67, 98, 89, 78, 56, 77, 107, 85, 104, 147, 158])
  | 35, _ => (31, [], [3])
  | 36, 0 => (32, [], [0])
  | 36, 1 => (36, [1], [117, 4, 47, 58, 67, 74, 115, 137, 145, 107, 169])
  | 36, 2 => (40, [], [])
  | 36, _ => (33, [], [117, 56, 79, 88, 99, 108, 49, 38, 29, 18, 108, 99, 88, 79, 117, 3])
  | 37, 0 => (40, [], [117, 7, 117])
  | 37, 1 => (37, [0], [117, 5, 27, 35, 59, 65, 87, 117, 95, 114, 157, 168])
  | 37, 2 => (32, [], [2])
  | 37, _ => (41, [], [])
  | 38, 0 => (34, [], [117, 79, 88, 99, 108, 17, 108, 99, 88, 79, 117, 0])
  | 38, 1 => (42, [], [])
  | 38, 2 => (33, [], [2])
  | 38, _ => (43, [], [])
  | 39, 0 => (43, [], [117, 79, 88, 99, 108, 55, 77, 47, 25, 8, 25, 47, 77, 55, 17, 108, 99, 88, 79, 117])
  | 39, 1 => (35, [], [117, 79, 88, 99, 108, 55, 77, 47, 25, 19, 77, 108, 99, 88, 117, 1])
  | 39, 2 => (41, [], [117, 79, 88, 99, 108, 6, 29, 38, 49, 108, 99, 88, 79, 56, 117])
  | 39, _ => (34, [], [3])
  | 40, 0 => (37, [], [127, 17, 127, 0])
  | 40, 1 => (44, [], [])
  | 40, 2 => (36, [], [2])
  | 40, _ => (45, [], [])
  | 41, 0 => (45, [], [127, 8, 17, 127])
  | 41, 1 => (41, [0], [127, 9, 15, 37, 45, 69, 75, 97, 127, 105, 124, 167, 178])
  | 41, 2 => (39, [], [127, 66, 89, 98, 109, 118, 59, 48, 39, 16, 118, 109, 98, 89, 127, 2])
  | 41, _ => (37, [], [3])
  | 42, 0 => (46, [], [])
  | 42, 1 => (38, [], [1])
  | 42, 2 => (42, [1], [127, 89, 98, 109, 118, 5, 24, 67, 118, 109, 98, 89, 78, 84, 125, 147, 155, 117, 179])
  | 42, _ => (47, [], [])
  | 43, 0 => (39, [], [127, 89, 98, 109, 118, 27, 65, 87, 57, 35, 18, 35, 57, 87, 65, 118, 109, 98, 89, 127, 0])
  | 43, 1 => (47, [], [127, 89, 98, 109, 118, 27, 65, 87, 57, 35, 9, 35, 57, 87, 65, 27, 118, 109, 98, 89, 127])
  | 43, 2 => (45, [], [127, 89, 98, 109, 118, 6, 28, 39, 48, 59, 118, 109, 98, 89, 66, 127])
  | 43, _ => (38, [], [3])
  | 44, 0 => (48, [], [])
  | 44, 1 => (40, [], [1])
  | 44, 2 => (44, [1], [137, 5, 24, 67, 78, 87, 94, 135, 157, 165, 127, 189])
  | 44, _ => (49, [], [])
  | 45, 0 => (41, [], [137, 27, 18, 137, 0])
  | 45, 1 => (49, [], [137, 27, 9, 27, 137])
  | 45, 2 => (43, [], [137, 76, 99, 108, 119, 128, 69, 58, 49, 38, 16, 128, 119, 108, 99, 137, 2])
  | 45, _ => (40, [], [3])
  | 46, 0 => (42, [], [0])
  | 46, 1 => (46, [2], [137, 99, 108, 119, 128, 37, 75, 97, 67, 45, 4, 47, 54, 35, 57, 95, 117, 87, 65, 27, 126, 149, 158, 169, 176, 118, 109, 98, 89, 127])
  | 46, 2 => (46, [1], [137, 99, 108, 119, 128, 37, 75, 97, 67, 45, 7, 45, 67, 97, 75, 37, 15, 34, 77, 128, 119, 108, 99, 88, 94, 135, 157, 165, 127, 189])
  | 46, _ => (50, [], [])
  | 47, 0 => (50, [], [137, 99, 108, 119, 128, 37, 75, 97, 67, 45, 8, 45, 67, 97, 75, 37, 128, 119, 108, 99, 137])
  | 47, 1 => (43, [], [137, 99, 108, 119, 128, 37, 75, 97, 67, 45, 19, 45, 67, 97, 75, 37, 128, 119, 108, 99, 137, 1])
  | 47, 2 => (51, [], [])
  | 47, _ => (42, [], [3])
  | 48, 0 => (44, [], [0])
  | 48, 1 => (52, [], [])
  | 48, 2 => (48, [1], [147, 37, 7, 37, 15, 34, 77, 88, 97, 104, 145, 167, 175, 137, 199])
  | 48, _ => (53, [], [])
  | 49, 0 => (53, [], [147, 37, 8, 37, 147])
  | 49, 1 => (45, [], [147, 37, 19, 37, 147, 1])
  | 49, 2 => (54, [], [])
  | 49, _ => (44, [], [3])
  | 50, 0 => (47, [], [147, 109, 118, 129, 138, 47, 85, 107, 77, 55, 18, 55, 77, 107, 85, 47, 138, 129, 118, 109, 147, 0])
  | 50, 1 => (50, [2], [147, 109, 118, 129, 138, 47, 85, 107, 77, 55, 9, 14, 57, 64, 45, 67, 105, 127, 97, 75, 37, 136, 159, 168, 179, 186, 128, 119, 108, 99, 137])
  | 50, 2 => (55, [], [])
  | 50, _ => (46, [], [3])
  | 51, 0 => (55, [], [147, 109, 118, 129, 138, 47, 85, 107, 77, 55, 29, 38, 49, 7, 49, 38, 29, 18, 55, 77, 107, 85, 47, 138, 129, 118, 109, 147])
  | 51, 1 => (54, [], [147, 109, 118, 129, 138, 47, 85, 107, 77, 55, 29, 38, 49, 5, 49, 38, 55, 77, 107, 85, 47, 26, 48, 59, 68, 79, 138, 129, 118, 109, 86, 37, 19, 37, 147])
  | 51, 2 => (47, [], [2])
  | 51, _ => (51, [1], [147, 109, 118, 129, 138, 47, 85, 107, 77, 55, 6, 55, 77, 107, 85, 47, 25, 44, 87, 138, 129, 118, 109, 98, 104, 145, 167, 175, 137, 199])
  | 52, 0 => (52, [0], [157, 47, 4, 45, 67, 75, 37, 99, 105, 127, 157, 135, 154, 197, 208])
  | 52, 1 => (48, [], [1])
  | 52, 2 => (56, [], [])
  | 52, _ => (57, [], [])
  | 53, 0 => (49, [], [157, 47, 18, 47, 157, 0])
  | 53, 1 => (57, [], [157, 47, 9, 47, 157])
  | 53, 2 => (58, [], [])
  | 53, _ => (48, [], [3])
  | 54, 0 => (58, [], [157, 47, 29, 38, 96, 119, 128, 139, 148, 89, 78, 69, 46, 95, 117, 87, 65, 59, 7, 59, 65, 87, 117, 95, 46, 69, 78, 89, 148, 139, 128, 119, 96, 38, 29, 18, 47, 157])
  | 54, 1 => (51, [], [157, 47, 29, 47, 96, 119, 128, 139, 148, 89, 78, 69, 58, 36, 57, 95, 117, 87, 65, 48, 59, 15, 59, 48, 39, 65, 87, 117, 95, 57, 148, 139, 128, 119, 157, 1])
  | 54, 2 => (49, [], [2])
  | 54, _ => (54, [1], [157, 47, 6, 47, 25, 44, 87, 98, 107, 114, 155, 177, 185, 147, 209])
  | 55, 0 => (51, [], [157, 119, 128, 139, 148, 57, 95, 117, 87, 65, 28, 39, 48, 59, 17, 59, 48, 39, 65, 87, 117, 95, 57, 148, 139, 128, 119, 157, 0])
  | 55, 1 => (59, [], [])
  | 55, 2 => (50, [], [2])
  | 55, _ => (55, [1], [157, 119, 128, 139, 148, 57, 95, 117, 87, 65, 6, 27, 65, 87, 117, 95, 57, 35, 54, 97, 148, 139, 128, 119, 108, 114, 155, 177, 185, 147, 209])
  | 56, 0 => (56, [0], [167, 57, 7, 14, 55, 77, 85, 47, 109, 115, 137, 167, 145, 164, 207, 218])
  | 56, 1 => (56, [1], [167, 57, 5, 27, 57, 35, 54, 97, 108, 117, 124, 165, 187, 195, 157, 219])
  | 56, 2 => (52, [], [2])
  | 56, _ => (60, [], [])
  | 57, 0 => (57, [0], [167, 57, 8, 14, 55, 77, 85, 47, 109, 115, 137, 167, 145, 164, 207, 218])
  | 57, 1 => (53, [], [167, 57, 19, 57, 167, 1])
  | 57, 2 => (61, [], [])
  | 57, _ => (52, [], [3])
  | 58, 0 => (54, [], [167, 57, 28, 39, 48, 106, 129, 138, 149, 158, 99, 88, 79, 56, 105, 127, 97, 75, 69, 17, 69, 75, 97, 127, 105, 56, 79, 88, 99, 158, 149, 138, 129, 106, 48, 39, 57, 167, 0])
  | 58, 1 => (62, [], [])
  | 58, 2 => (53, [], [2])
  | 58, _ => (58, [1], [167, 57, 6, 27, 57, 35, 54, 97, 108, 117, 124, 165, 187, 195, 157, 219])
  | 59, 0 => (63, [], [])
  | 59, 1 => (55, [], [1])
  | 59, 2 => (59, [2], [167, 129, 138, 149, 158, 67, 105, 127, 97, 75, 38, 49, 58, 69, 5, 69, 58, 49, 38, 29, 34, 77, 84, 65, 87, 125, 147, 117, 95, 57, 156, 179, 188, 199, 206, 148, 139, 128, 119, 157])
  | 59, _ => (59, [1], [167, 129, 138, 149, 158, 67, 105, 127, 97, 75, 38, 49, 58, 69, 27, 9, 27, 69, 58, 49, 38, 16, 37, 75, 97, 127, 105, 67, 45, 64, 107, 158, 149, 138, 129, 118, 124, 165, 187, 195, 157, 219])
  | 60, 0 => (60, [0], [177, 67, 8, 17, 24, 65, 87, 95, 57, 119, 125, 147, 177, 155, 174, 217, 228])
  | 60, 1 => (60, [1], [177, 67, 9, 15, 37, 67, 45, 64, 107, 118, 127, 134, 175, 197, 205, 167, 229])
  | 60, 2 => (64, [], [])
  | 60, _ => (56, [], [3])
  | 61, 0 => (61, [0], [177, 67, 29, 38, 49, 58, 116, 139, 148, 159, 168, 109, 98, 89, 66, 115, 137, 107, 85, 79, 7, 79, 85, 107, 137, 115, 66, 89, 98, 109, 168, 159, 148, 139, 116, 58, 49, 38, 29, 18, 24, 65, 87, 95, 57, 119, 125, 147, 177, 155, 174, 217, 228])
  | 61, 1 => (65, [], [])
  | 61, 2 => (57, [], [2])
  | 61, _ => (64, [], [177, 67, 6, 67, 177])
  | 62, 0 => (66, [], [])
  | 62, 1 => (58, [], [1])
  | 62, 2 => (65, [], [177, 67, 38, 49, 58, 116, 139, 148, 159, 168, 109, 98, 89, 66, 115, 137, 107, 85, 79, 5, 79, 85, 107, 137, 115, 66, 89, 98, 109, 168, 159, 148, 139, 116, 58, 49, 38, 29, 67, 177])
  | 62, _ => (62, [1], [177, 67, 38, 49, 58, 116, 139, 148, 159, 168, 109, 98, 89, 66, 115, 137, 107, 85, 79, 27, 57, 35, 9, 35, 57, 27, 79, 85, 107, 137, 115, 66, 89, 98, 109, 168, 159, 148, 139, 116, 58, 49, 38, 16, 37, 67, 45, 64, 107, 118, 127, 134, 175, 197, 205, 167, 229])
  | 63, 0 => (59, [], [0])
  | 63, 1 => (67, [], [])
  | 63, 2 => (63, [2], [177, 139, 148, 159, 168, 77, 115, 137, 107, 85, 48, 59, 68, 79, 37, 7, 37, 15, 79, 68, 59, 48, 39, 44, 87, 94, 75, 97, 135, 157, 127, 105, 67, 166, 189, 198, 209, 216, 158, 149, 138, 129, 167])
  | 63, _ => (63, [1], [177, 139, 148, 159, 168, 77, 115, 137, 107, 85, 48, 59, 68, 79, 37, 8, 19, 37, 79, 68, 59, 48, 26, 47, 85, 107, 137, 115, 77, 55, 74, 117, 168, 159, 148, 139, 128, 134, 175, 197, 205, 167, 229])
  | 64, 0 => (64, [0], [187, 77, 7, 18, 27, 34, 75, 97, 105, 67, 129, 135, 157, 187, 165, 184, 227, 238])
  | 64, 1 => (68, [], [])
  | 64, 2 => (60, [], [2])
  | 64, _ => (61, [], [187, 77, 16, 77, 187, 3])
  | 65, 0 => (69, [], [])
  | 65, 1 => (61, [], [1])
  | 65, 2 => (62, [], [187, 77, 39, 48, 59, 68, 126, 149, 158, 169, 178, 119, 108, 99, 76, 125, 147, 117, 95, 89, 15, 89, 95, 117, 147, 125, 76, 99, 108, 119, 178, 169, 158, 149, 126, 68, 59, 48, 77, 187, 2])
  | 65, _ => (68, [], [187, 77, 39, 48, 59, 68, 126, 149, 158, 169, 178, 119, 108, 99, 76, 125, 147, 117, 95, 89, 9, 89, 95, 117, 147, 125, 76, 99, 108, 119, 178, 169, 158, 149, 126, 68, 59, 48, 39, 16, 77, 187])
  | 66, 0 => (62, [], [0])
  | 66, 1 => (70, [], [])
  | 66, 2 => (69, [], [187, 77, 48, 59, 68, 126, 149, 158, 169, 178, 119, 108, 99, 76, 125, 147, 117, 95, 89, 37, 67, 45, 7, 45, 67, 37, 15, 89, 95, 117, 147, 125, 76, 99, 108, 119, 178, 169, 158, 149, 126, 68, 59, 48, 39, 77, 187])
  | 66, _ => (66, [1], [187, 77, 48, 59, 68, 126, 149, 158, 169, 178, 119, 108, 99, 76, 125, 147, 117, 95, 89, 37, 67, 45, 8, 19, 45, 67, 37, 89, 95, 117, 147, 125, 76, 99, 108, 119, 178, 169, 158, 149, 126, 68, 59, 48, 26, 47, 77, 55, 74, 117, 128, 137, 144, 185, 207, 215, 177, 239])
  | 67, 0 => (70, [], [187, 149, 158, 169, 178, 87, 125, 147, 117, 95, 58, 69, 78, 89, 47, 4, 45, 67, 37, 89, 95, 117, 147, 125, 76, 99, 108, 119, 178, 169, 158, 149, 126, 68, 59, 48, 77, 187])
  | 67, 1 => (63, [], [1])
  | 67, 2 => (71, [], [])
  | 67, _ => (67, [1], [187, 149, 158, 169, 178, 87, 125, 147, 117, 95, 58, 69, 78, 89, 47, 9, 18, 29, 47, 89, 78, 69, 58, 36, 57, 95, 117, 147, 125, 87, 65, 84, 127, 178, 169, 158, 149, 138, 144, 185, 207, 215, 177, 239])
  | 68, 0 => (72, [], [])
  | 68, 1 => (64, [], [1])
  | 68, 2 => (68, [1], [197, 87, 5, 29, 35, 57, 87, 65, 84, 127, 138, 147, 154, 195, 217, 225, 187, 249])
  | 68, _ => (65, [], [197, 87, 26, 49, 58, 69, 78, 136, 159, 168, 179, 188, 129, 118, 109, 86, 135, 157, 127, 105, 99, 19, 99, 105, 127, 157, 135, 86, 109, 118, 129, 188, 179, 168, 159, 136, 78, 69, 58, 49, 87, 197, 3])
  | 69, 0 => (65, [], [0])
  | 69, 1 => (73, [], [])
  | 69, 2 => (66, [], [197, 87, 49, 58, 69, 78, 136, 159, 168, 179, 188, 129, 118, 109, 86, 135, 157, 127, 105, 99, 25, 47, 77, 55, 17, 55, 77, 47, 99, 105, 127, 157, 135, 86, 109, 118, 129, 188, 179, 168, 159, 136, 78, 69, 58, 87, 197, 2])
  | 69, _ => (72, [], [197, 87, 49, 58, 69, 78, 136, 159, 168, 179, 188, 129, 118, 109, 86, 135, 157, 127, 105, 99, 8, 19, 99, 105, 127, 157, 135, 86, 109, 118, 129, 188, 179, 168, 159, 136, 78, 69, 58, 49, 26, 87, 197])
  | 70, 0 => (67, [], [197, 87, 58, 69, 78, 136, 159, 168, 179, 188, 129, 118, 109, 86, 135, 157, 127, 105, 99, 47, 77, 55, 14, 57, 99, 88, 79, 68, 105, 127, 157, 135, 97, 188, 179, 168, 159, 197, 0])
  | 70, 1 => (66, [], [1])
  | 70, 2 => (74, [], [])
  | 70, _ => (70, [1], [197, 87, 58, 69, 78, 136, 159, 168, 179, 188, 129, 118, 109, 86, 135, 157, 127, 105, 99, 47, 77, 55, 9, 18, 29, 55, 77, 47, 99, 105, 127, 157, 135, 86, 109, 118, 129, 188, 179, 168, 159, 136, 78, 69, 58, 36, 57, 87, 65, 84, 127, 138, 147, 154, 195, 217, 225, 187, 249])
  | 71, 0 => (74, [], [197, 159, 168, 179, 188, 97, 135, 157, 127, 105, 68, 79, 88, 99, 57, 7, 14, 55, 77, 47, 99, 105, 127, 157, 135, 86, 109, 118, 129, 188, 179, 168, 159, 136, 78, 69, 58, 87, 197])
  | 71, 1 => (71, [2], [197, 159, 168, 179, 188, 97, 135, 157, 127, 105, 68, 79, 88, 99, 57, 5, 27, 57, 35, 99, 88, 79, 68, 59, 64, 107, 114, 95, 117, 155, 177, 147, 125, 87, 186, 209, 218, 229, 236, 178, 169, 158, 149, 187])
  | 71, 2 => (67, [], [2])
  | 71, _ => (75, [], [])
  | 72, 0 => (68, [], [0])
  | 72, 1 => (76, [], [])
  | 72, 2 => (72, [1], [207, 97, 7, 15, 39, 45, 67, 97, 75, 94, 137, 148, 157, 164, 205, 227, 235, 197, 259])
  | 72, _ => (69, [], [207, 97, 36, 59, 68, 79, 88, 146, 169, 178, 189, 198, 139, 128, 119, 96, 145, 167, 137, 115, 109, 29, 18, 109, 115, 137, 167, 145, 96, 119, 128, 139, 198, 189, 178, 169, 146, 88, 79, 68, 59, 97, 207, 3])
  | 73, 0 => (77, [], [])
  | 73, 1 => (69, [], [1])
  | 73, 2 => (78, [], [])
  | 73, _ => (76, [], [207, 97, 59, 68, 79, 88, 146, 169, 178, 189, 198, 139, 128, 119, 96, 145, 167, 137, 115, 109, 9, 18, 29, 109, 115, 137, 167, 145, 96, 119, 128, 139, 198, 189, 178, 169, 146, 88, 79, 68, 59, 36, 97, 207])
  | 74, 0 => (71, [], [207, 97, 68, 79, 88, 146, 169, 178, 189, 198, 139, 128, 119, 96, 145, 167, 137, 115, 109, 57, 87, 65, 24, 17, 67, 109, 98, 89, 78, 115, 137, 167, 145, 107, 198, 189, 178, 169, 207, 0])
  | 74, 1 => (78, [], [207, 97, 68, 79, 88, 146, 169, 178, 189, 198, 139, 128, 119, 96, 145, 167, 137, 115, 109, 57, 87, 65, 5, 27, 65, 87, 57, 35, 109, 115, 137, 167, 145, 96, 119, 128, 139, 198, 189, 178, 169, 146, 88, 79, 68, 59, 97, 207])
  | 74, 2 => (70, [], [2])
  | 74, _ => (79, [], [])
  | 75, 0 => (79, [], [207, 169, 178, 189, 198, 107, 145, 167, 137, 115, 78, 89, 98, 109, 67, 8, 17, 24, 65, 87, 57, 109, 115, 137, 167, 145, 96, 119, 128, 139, 198, 189, 178, 169, 146, 88, 79, 68, 97, 207])
  | 75, 1 => (75, [2], [207, 169, 178, 189, 198, 107, 145, 167, 137, 115, 78, 89, 98, 109, 67, 9, 15, 37, 67, 45, 109, 98, 89, 78, 69, 74, 117, 124, 105, 127, 165, 187, 157, 135, 97, 196, 219, 228, 239, 246, 188, 179, 168, 159, 197])
  | 75, 2 => (75, [1], [207, 169, 178, 189, 198, 107, 145, 167, 137, 115, 78, 89, 98, 109, 67, 6, 29, 38, 49, 67, 109, 98, 89, 78, 56, 77, 115, 137, 167, 145, 107, 85, 104, 147, 198, 189, 178, 169, 158, 164, 205, 227, 235, 197, 259])
  | 75, _ => (71, [], [3])
  | 76, 0 => (80, [], [])
  | 76, 1 => (72, [], [1])
  | 76, 2 => (81, [], [])
  | 76, _ => (73, [], [217, 107, 46, 69, 78, 89, 98, 156, 179, 188, 199, 208, 149, 138, 129, 106, 155, 177, 147, 125, 119, 39, 28, 19, 119, 125, 147, 177, 155, 106, 129, 138, 149, 208, 199, 188, 179, 156, 98, 89, 78, 69, 107, 217, 3])
  | 77, 0 => (73, [], [0])
  | 77, 1 => (77, [0], [217, 107, 69, 78, 89, 98, 156, 179, 188, 199, 208, 149, 138, 129, 106, 155, 177, 147, 125, 119, 4, 47, 119, 125, 147, 177, 155, 106, 129, 138, 149, 208, 199, 188, 179, 156, 98, 89, 78, 69, 58, 64, 105, 127, 135, 97, 159, 165, 187, 217, 195, 214, 257, 268])
  | 77, 2 => (82, [], [])
  | 77, _ => (80, [], [217, 107, 69, 78, 89, 98, 156, 179, 188, 199, 208, 149, 138, 129, 106, 155, 177, 147, 125, 119, 8, 19, 28, 39, 119, 125, 147, 177, 155, 106, 129, 138, 149, 208, 199, 188, 179, 156, 98, 89, 78, 69, 46, 107, 217])
  | 78, 0 => (82, [], [217, 107, 69, 78, 89, 98, 156, 179, 188, 199, 208, 149, 138, 129, 106, 155, 177, 147, 125, 119, 7, 119, 125, 147, 177, 155, 106, 129, 138, 149, 208, 199, 188, 179, 156, 98, 89, 78, 69, 107, 217])
  | 78, 1 => (74, [], [217, 107, 69, 78, 89, 98, 156, 179, 188, 199, 208, 149, 138, 129, 106, 155, 177, 147, 125, 119, 45, 67, 97, 75, 37, 15, 75, 97, 67, 119, 125, 147, 177, 155, 106, 129, 138, 149, 208, 199, 188, 179, 156, 98, 89, 78, 107, 217, 1])
  | 78, 2 => (73, [], [2])
  | 78, _ => (83, [], [])
  | 79, 0 => (75, [], [217, 107, 78, 89, 98, 156, 179, 188, 199, 208, 149, 138, 129, 106, 155, 177, 147, 125, 119, 67, 97, 75, 34, 27, 18, 77, 119, 108, 99, 88, 125, 147, 177, 155, 117, 208, 199, 188, 179, 217, 0])
  | 79, 1 => (83, [], [217, 107, 78, 89, 98, 156, 179, 188, 199, 208, 149, 138, 129, 106, 155, 177, 147, 125, 119, 67, 97, 75, 34, 27, 9, 27, 34, 15, 37, 75, 97, 67, 45, 119, 125, 147, 177, 155, 106, 129, 138, 149, 208, 199, 188, 179, 156, 98, 89, 78, 69, 107, 217])
  | 79, 2 => (79, [1], [217, 107, 78, 89, 98, 156, 179, 188, 199, 208, 149, 138, 129, 106, 155, 177, 147, 125, 119, 67, 97, 75, 34, 6, 34, 29, 38, 49, 75, 97, 67, 119, 125, 147, 177, 155, 106, 129, 138, 149, 208, 199, 188, 179, 156, 98, 89, 78, 56, 77, 107, 85, 104, 147, 158, 167, 174, 215, 237, 245, 207, 269])
  | 79, _ => (74, [], [3])
  | 80, 0 => (76, [], [0])
  | 80, 1 => (80, [0], [227, 117, 4, 47, 58, 67, 74, 115, 137, 145, 107, 169, 175, 197, 227, 205, 224, 267, 278])
  | 80, 2 => (84, [], [])
  | 80, _ => (77, [], [227, 117, 56, 79, 88, 99, 108, 166, 189, 198, 209, 218, 159, 148, 139, 116, 165, 187, 157, 135, 129, 49, 38, 29, 18, 129, 135, 157, 187, 165, 116, 139, 148, 159, 218, 209, 198, 189, 166, 108, 99, 88, 79, 117, 227, 3])
  | 81, 0 => (84, [], [227, 117, 7, 117, 227])
  | 81, 1 => (81, [1], [227, 117, 5, 27, 35, 59, 65, 87, 117, 95, 114, 157, 168, 177, 184, 225, 247, 255, 217, 279])
  | 81, 2 => (76, [], [2])
  | 81, _ => (85, [], [])
  | 82, 0 => (78, [], [227, 117, 79, 88, 99, 108, 166, 189, 198, 209, 218, 159, 148, 139, 116, 165, 187, 157, 135, 129, 17, 129, 135, 157, 187, 165, 116, 139, 148, 159, 218, 209, 198, 189, 166, 108, 99, 88, 79, 117, 227, 0])
  | 82, 1 => (86, [], [])
  | 82, 2 => (77, [], [2])
  | 82, _ => (87, [], [])
  | 83, 0 => (87, [], [227, 117, 79, 88, 99, 108, 166, 189, 198, 209, 218, 159, 148, 139, 116, 165, 187, 157, 135, 129, 55, 77, 107, 85, 47, 25, 44, 37, 8, 37, 44, 25, 47, 85, 107, 77, 55, 17, 129, 135, 157, 187, 165, 116, 139, 148, 159, 218, 209, 198, 189, 166, 108, 99, 88, 79, 117, 227])
  | 83, 1 => (79, [], [227, 117, 79, 88, 99, 108, 166, 189, 198, 209, 218, 159, 148, 139, 116, 165, 187, 157, 135, 129, 55, 77, 107, 85, 47, 25, 44, 37, 19, 37, 44, 85, 107, 77, 129, 135, 157, 187, 165, 116, 139, 148, 159, 218, 209, 198, 189, 166, 108, 99, 88, 117, 227, 1])
  | 83, 2 => (85, [], [227, 117, 79, 88, 99, 108, 166, 189, 198, 209, 218, 159, 148, 139, 116, 165, 187, 157, 135, 129, 6, 29, 38, 49, 129, 135, 157, 187, 165, 116, 139, 148, 159, 218, 209, 198, 189, 166, 108, 99, 88, 79, 56, 117, 227])
  | 83, _ => (78, [], [3])
  | 84, 0 => (81, [], [237, 127, 17, 127, 237, 0])
  | 84, 1 => (88, [], [])
  | 84, 2 => (80, [], [2])
  | 84, _ => (89, [], [])
  | 85, 0 => (89, [], [237, 127, 8, 17, 127, 237])
  | 85, 1 => (85, [1], [237, 127, 9, 15, 37, 45, 69, 75, 97, 127, 105, 124, 167, 178, 187, 194, 235, 257, 265, 227, 289])
  | 85, 2 => (83, [], [237, 127, 66, 89, 98, 109, 118, 176, 199, 208, 219, 228, 169, 158, 149, 126, 175, 197, 167, 145, 139, 59, 48, 39, 16, 139, 145, 167, 197, 175, 126, 149, 158, 169, 228, 219, 208, 199, 176, 118, 109, 98, 89, 127, 237, 2])
  | 85, _ => (81, [], [3])
  | 86, 0 => (86, [2], [237, 127, 89, 98, 109, 118, 176, 199, 208, 219, 228, 169, 158, 149, 126, 175, 197, 167, 145, 139, 27, 65, 87, 117, 95, 57, 35, 54, 47, 4, 45, 67, 97, 75, 94, 87, 37, 44, 25, 47, 85, 107, 77, 55, 17, 138, 129, 147, 154, 135, 157, 195, 217, 187, 165, 116, 139, 148, 159, 226, 249, 258, 269, 276, 218, 209, 198, 189, 166, 108, 99, 88, 79, 117, 227])
  | 86, 1 => (82, [], [1])
  | 86, 2 => (86, [0], [237, 127, 89, 98, 109, 118, 176, 199, 208, 219, 228, 169, 158, 149, 126, 175, 197, 167, 145, 139, 5, 24, 67, 139, 145, 167, 197, 175, 126, 149, 158, 169, 228, 219, 208, 199, 176, 118, 109, 98, 89, 78, 84, 125, 147, 155, 117, 179, 185, 207, 237, 215, 234, 277, 288])
  | 86, _ => (90, [], [])
  | 87, 0 => (83, [], [237, 127, 89, 98, 109, 118, 176, 199, 208, 219, 228, 169, 158, 149, 126, 175, 197, 167, 145, 139, 27, 65, 87, 117, 95, 57, 35, 54, 47, 18, 47, 54, 35, 57, 95, 117, 87, 65, 139, 145, 167, 197, 175, 126, 149, 158, 169, 228, 219, 208, 199, 176, 118, 109, 98, 89, 127, 237, 0])
  | 87, 1 => (90, [], [237, 127, 89, 98, 109, 118, 176, 199, 208, 219, 228, 169, 158, 149, 126, 175, 197, 167, 145, 139, 27, 65, 87, 117, 95, 57, 35, 54, 47, 9, 47, 54, 35, 57, 95, 117, 87, 65, 27, 139, 145, 167, 197, 175, 126, 149, 158, 169, 228, 219, 208, 199, 176, 118, 109, 98, 89, 127, 237])
  | 87, 2 => (89, [], [237, 127, 89, 98, 109, 118, 176, 199, 208, 219, 228, 169, 158, 149, 126, 175, 197, 167, 145, 139, 6, 28, 39, 48, 59, 139, 145, 167, 197, 175, 126, 149, 158, 169, 228, 219, 208, 199, 176, 118, 109, 98, 89, 66, 127, 237])
  | 87, _ => (82, [], [3])
  | 88, 0 => (91, [], [])
  | 88, 1 => (84, [], [1])
  | 88, 2 => (88, [0], [247, 137, 5, 24, 67, 78, 87, 94, 135, 157, 165, 127, 189, 195, 217, 247, 225, 244, 287, 298])
  | 88, _ => (92, [], [])
  | 89, 0 => (85, [], [247, 137, 27, 18, 137, 247, 0])
  | 89, 1 => (92, [], [247, 137, 27, 9, 27, 137, 247])
  | 89, 2 => (87, [], [247, 137, 76, 99, 108, 119, 128, 186, 209, 218, 229, 238, 179, 168, 159, 136, 185, 207, 177, 155, 149, 69, 58, 49, 38, 16, 149, 155, 177, 207, 185, 136, 159, 168, 179, 238, 229, 218, 209, 186, 128, 119, 108, 99, 137, 247, 2])
  | 89, _ => (84, [], [3])
  | 90, 0 => (90, [2], [247, 137, 99, 108, 119, 128, 186, 209, 218, 229, 238, 179, 168, 159, 136, 185, 207, 177, 155, 149, 37, 75, 97, 127, 105, 67, 45, 64, 57, 8, 14, 55, 77, 107, 85, 104, 97, 47, 54, 35, 57, 95, 117, 87, 65, 27, 148, 139, 157, 164, 145, 167, 205, 227, 197, 175, 126, 149, 158, 169, 236, 259, 268, 279, 286, 228, 219, 208, 199, 176, 118, 109, 98, 89, 127, 237])
  | 90, 1 => (87, [], [247, 137, 99, 108, 119, 128, 186, 209, 218, 229, 238, 179, 168, 159, 136, 185, 207, 177, 155, 149, 37, 75, 97, 127, 105, 67, 45, 64, 57, 19, 57, 64, 45, 67, 105, 127, 97, 75, 37, 149, 155, 177, 207, 185, 136, 159, 168, 179, 238, 229, 218, 209, 186, 128, 119, 108, 99, 137, 247, 1])
  | 90, 2 => (93, [], [])
  | 90, _ => (86, [], [3])
  | 91, 0 => (88, [], [0])
  | 91, 1 => (94, [], [])
  | 91, 2 => (91, [0], [257, 147, 37, 7, 37, 15, 34, 77, 88, 97, 104, 145, 167, 175, 137, 199, 205, 227, 257, 235, 254, 297, 308])
  | 91, _ => (95, [], [])
  | 92, 0 => (95, [], [257, 147, 37, 8, 37, 147, 257])
  | 92, 1 => (89, [], [257, 147, 37, 19, 37, 147, 257, 1])
  | 92, 2 => (96, [], [])
  | 92, _ => (88, [], [3])
  | 93, 0 => (93, [2], [257, 147, 109, 118, 129, 138, 196, 219, 228, 239, 248, 189, 178, 169, 146, 195, 217, 187, 165, 159, 47, 85, 107, 137, 115, 77, 55, 74, 67, 29, 38, 49, 58, 7, 58, 49, 38, 29, 18, 24, 65, 87, 117, 95, 114, 107, 57, 64, 45, 67, 105, 127, 97, 75, 37, 158, 149, 167, 174, 155, 177, 215, 237, 207, 185, 136, 159, 168, 179, 246, 269, 278, 289, 296, 238, 229, 218, 209, 186, 128, 119, 108, 99, 137, 247])
  | 93, 1 => (96, [], [257, 147, 109, 118, 129, 138, 196, 219, 228, 239, 248, 189, 178, 169, 146, 195, 217, 187, 165, 159, 47, 85, 107, 137, 115, 77, 55, 74, 67, 29, 38, 49, 58, 5, 58, 49, 38, 67, 74, 55, 77, 115, 137, 107, 85, 47, 26, 48, 59, 68, 79, 159, 165, 187, 217, 195, 146, 169, 178, 189, 248, 239, 228, 219, 196, 138, 129, 118, 109, 86, 37, 19, 37, 147, 257])
  | 93, 2 => (90, [], [2])
  | 93, _ => (93, [0], [257, 147, 109, 118, 129, 138, 196, 219, 228, 239, 248, 189, 178, 169, 146, 195, 217, 187, 165, 159, 47, 85, 107, 137, 115, 77, 55, 74, 67, 6, 67, 74, 55, 77, 115, 137, 107, 85, 47, 25, 44, 87, 159, 165, 187, 217, 195, 146, 169, 178, 189, 248, 239, 228, 219, 196, 138, 129, 118, 109, 98, 104, 145, 167, 175, 137, 199, 205, 227, 257, 235, 254, 297, 308])
  | 94, 0 => (94, [1], [267, 157, 47, 4, 45, 67, 75, 37, 99, 105, 127, 157, 135, 154, 197, 208, 217, 224, 265, 287, 295, 257, 319])
  | 94, 1 => (91, [], [1])
  | 94, 2 => (97, [], [])
  | 94, _ => (98, [], [])
  | 95, 0 => (92, [], [267, 157, 47, 18, 47, 157, 267, 0])
  | 95, 1 => (98, [], [267, 157, 47, 9, 47, 157, 267])
  | 95, 2 => (99, [], [])
  | 95, _ => (91, [], [3])
  | 96, 0 => (99, [], [267, 157, 47, 29, 38, 96, 119, 128, 139, 148, 206, 229, 238, 249, 258, 199, 188, 179, 156, 205, 227, 197, 175, 169, 89, 78, 69, 46, 95, 117, 147, 125, 87, 65, 84, 77, 59, 68, 7, 68, 59, 77, 84, 65, 87, 125, 147, 117, 95, 46, 69, 78, 89, 169, 175, 197, 227, 205, 156, 179, 188, 199, 258, 249, 238, 229, 206, 148, 139, 128, 119, 96, 38, 29, 18, 47, 157, 267])
  | 96, 1 => (93, [], [267, 157, 47, 29, 47, 96, 119, 128, 139, 148, 206, 229, 238, 249, 258, 199, 188, 179, 156, 205, 227, 197, 175, 169, 89, 78, 69, 58, 36, 57, 95, 117, 147, 125, 87, 65, 84, 77, 48, 59, 68, 15, 68, 59, 48, 39, 77, 84, 65, 87, 125, 147, 117, 95, 57, 169, 175, 197, 227, 205, 156, 179, 188, 199, 258, 249, 238, 229, 206, 148, 139, 128, 119, 157, 267, 1])
  | 96, 2 => (92, [], [2])
  | 96, _ => (96, [0], [267, 157, 47, 6, 47, 25, 44, 87, 98, 107, 114, 155, 177, 185, 147, 209, 215, 237, 267, 245, 264, 307, 318])
  | 97, 0 => (97, [1], [277, 167, 57, 7, 14, 55, 77, 85, 47, 109, 115, 137, 167, 145, 164, 207, 218, 227, 234, 275, 297, 305, 267, 329])
  | 97, 1 => (97, [0], [277, 167, 57, 5, 27, 57, 35, 54, 97, 108, 117, 124, 165, 187, 195, 157, 219, 225, 247, 277, 255, 274, 317, 328])
  | 97, 2 => (94, [], [2])
  | 97, _ => (100, [], [])
  | 98, 0 => (98, [1], [277, 167, 57, 8, 14, 55, 77, 85, 47, 109, 115, 137, 167, 145, 164, 207, 218, 227, 234, 275, 297, 305, 267, 329])
  | 98, 1 => (95, [], [277, 167, 57, 19, 57, 167, 277, 1])
  | 98, 2 => (101, [], [])
  | 98, _ => (94, [], [3])
  | 99, 0 => (96, [], [277, 167, 57, 28, 39, 48, 106, 129, 138, 149, 158, 216, 239, 248, 259, 268, 209, 198, 189, 166, 215, 237, 207, 185, 179, 99, 88, 79, 56, 105, 127, 157, 135, 97, 75, 94, 87, 69, 78, 17, 78, 69, 87, 94, 75, 97, 135, 157, 127, 105, 56, 79, 88, 99, 179, 185, 207, 237, 215, 166, 189, 198, 209, 268, 259, 248, 239, 216, 158, 149, 138, 129, 106, 48, 39, 57, 167, 277, 0])
  | 99, 1 => (102, [], [])
  | 99, 2 => (95, [], [2])
  | 99, _ => (99, [0], [277, 167, 57, 6, 27, 57, 35, 54, 97, 108, 117, 124, 165, 187, 195, 157, 219, 225, 247, 277, 255, 274, 317, 328])
  | 100, 0 => (100, [1], [287, 177, 67, 8, 17, 24, 65, 87, 95, 57, 119, 125, 147, 177, 155, 174, 217, 228, 237, 244, 285, 307, 315, 277, 339])
  | 100, 1 => (100, [0], [287, 177, 67, 9, 15, 37, 67, 45, 64, 107, 118, 127, 134, 175, 197, 205, 167, 229, 235, 257, 287, 265, 284, 327, 338])
  | 100, 2 => (103, [], [])
  | 100, _ => (97, [], [3])
  | 101, 0 => (101, [1], [287, 177, 67, 29, 38, 49, 58, 116, 139, 148, 159, 168, 226, 249, 258, 269, 278, 219, 208, 199, 176, 225, 247, 217, 195, 189, 109, 98, 89, 66, 115, 137, 167, 145, 107, 85, 104, 97, 79, 88, 7, 88, 79, 97, 104, 85, 107, 145, 167, 137, 115, 66, 89, 98, 109, 189, 195, 217, 247, 225, 176, 199, 208, 219, 278, 269, 258, 249, 226, 168, 159, 148, 139, 116, 58, 49, 38, 29, 18, 24, 65, 87, 95, 57, 119, 125, 147, 177, 155, 174, 217, 228, 237, 244, 285, 307, 315, 277, 339])
  | 101, 1 => (104, [], [])
  | 101, 2 => (98, [], [2])
  | 101, _ => (103, [], [287, 177, 67, 6, 67, 177, 287])
  | 102, 0 => (105, [], [])
  | 102, 1 => (99, [], [1])
  | 102, 2 => (104, [], [287, 177, 67, 38, 49, 58, 116, 139, 148, 159, 168, 226, 249, 258, 269, 278, 219, 208, 199, 176, 225, 247, 217, 195, 189, 109, 98, 89, 66, 115, 137, 167, 145, 107, 85, 104, 97, 79, 88, 5, 88, 79, 97, 104, 85, 107, 145, 167, 137, 115, 66, 89, 98, 109, 189, 195, 217, 247, 225, 176, 199, 208, 219, 278, 269, 258, 249, 226, 168, 159, 148, 139, 116, 58, 49, 38, 29, 67, 177, 287])
  | 102, _ => (102, [0], [287, 177, 67, 38, 49, 58, 116, 139, 148, 159, 168, 226, 249, 258, 269, 278, 219, 208, 199, 176, 225, 247, 217, 195, 189, 109, 98, 89, 66, 115, 137, 167, 145, 107, 85, 104, 97, 79, 88, 27, 57, 35, 9, 35, 57, 27, 88, 79, 97, 104, 85, 107, 145, 167, 137, 115, 66, 89, 98, 109, 189, 195, 217, 247, 225, 176, 199, 208, 219, 278, 269, 258, 249, 226, 168, 159, 148, 139, 116, 58, 49, 38, 16, 37, 67, 45, 64, 107, 118, 127, 134, 175, 197, 205, 167, 229, 235, 257, 287, 265, 284, 327, 338])
  | 103, 0 => (103, [1], [297, 187, 77, 7, 18, 27, 34, 75, 97, 105, 67, 129, 135, 157, 187, 165, 184, 227, 238, 247, 254, 295, 317, 325, 287, 349])
  | 103, 1 => (106, [], [])
  | 103, 2 => (100, [], [2])
  | 103, _ => (101, [], [297, 187, 77, 16, 77, 187, 297, 3])
  | 104, 0 => (107, [], [])
  | 104, 1 => (101, [], [1])
  | 104, 2 => (102, [], [297, 187, 77, 39, 48, 59, 68, 126, 149, 158, 169, 178, 236, 259, 268, 279, 288, 229, 218, 209, 186, 235, 257, 227, 205, 199, 119, 108, 99, 76, 125, 147, 177, 155, 117, 95, 114, 107, 89, 98, 15, 98, 89, 107, 114, 95, 117, 155, 177, 147, 125, 76, 99, 108, 119, 199, 205, 227, 257, 235, 186, 209, 218, 229, 288, 279, 268, 259, 236, 178, 169, 158, 149, 126, 68, 59, 48, 77, 187, 297, 2])
  | 104, _ => (106, [], [297, 187, 77, 39, 48, 59, 68, 126, 149, 158, 169, 178, 236, 259, 268, 279, 288, 229, 218, 209, 186, 235, 257, 227, 205, 199, 119, 108, 99, 76, 125, 147, 177, 155, 117, 95, 114, 107, 89, 98, 9, 98, 89, 107, 114, 95, 117, 155, 177, 147, 125, 76, 99, 108, 119, 199, 205, 227, 257, 235, 186, 209, 218, 229, 288, 279, 268, 259, 236, 178, 169, 158, 149, 126, 68, 59, 48, 39, 16, 77, 187, 297])
  | 105, 0 => (102, [], [0])
  | 105, 1 => (105, [2], [297, 187, 77, 48, 59, 68, 126, 149, 158, 169, 178, 236, 259, 268, 279, 288, 229, 218, 209, 186, 235, 257, 227, 205, 199, 119, 108, 99, 76, 125, 147, 177, 155, 117, 95, 114, 107, 89, 98, 37, 67, 45, 4, 47, 54, 35, 57, 27, 99, 88, 79, 105, 127, 157, 135, 154, 147, 97, 104, 85, 107, 145, 167, 137, 115, 66, 89, 98, 109, 198, 189, 207, 214, 195, 217, 255, 277, 247, 225, 176, 199, 208, 219, 286, 309, 318, 329, 336, 278, 269, 258, 249, 226, 168, 159, 148, 139, 116, 58, 49, 38, 67, 177, 287])
  | 105, 2 => (107, [], [297, 187, 77, 48, 59, 68, 126, 149, 158, 169, 178, 236, 259, 268, 279, 288, 229, 218, 209, 186, 235, 257, 227, 205, 199, 119, 108, 99, 76, 125, 147, 177, 155, 117, 95, 114, 107, 89, 98, 37, 67, 45, 7, 45, 67, 37, 15, 98, 89, 107, 114, 95, 117, 155, 177, 147, 125, 76, 99, 108, 119, 199, 205, 227, 257, 235, 186, 209, 218, 229, 288, 279, 268, 259, 236, 178, 169, 158, 149, 126, 68, 59, 48, 39, 77, 187, 297])
  | 105, _ => (105, [0], [297, 187, 77, 48, 59, 68, 126, 149, 158, 169, 178, 236, 259, 268, 279, 288, 229, 218, 209, 186, 235, 257, 227, 205, 199, 119, 108, 99, 76, 125, 147, 177, 155, 117, 95, 114, 107, 89, 98, 37, 67, 45, 8, 19, 45, 67, 37, 98, 89, 107, 114, 95, 117, 155, 177, 147, 125, 76, 99, 108, 119, 199, 205, 227, 257, 235, 186, 209, 218, 229, 288, 279, 268, 259, 236, 178, 169, 158, 149, 126, 68, 59, 48, 26, 47, 77, 55, 74, 117, 128, 137, 144, 185, 207, 215, 177, 239, 245, 267, 297, 275, 294, 337, 348])
  | 106, 0 => (108, [], [])
  | 106, 1 => (103, [], [1])
  | 106, 2 => (106, [0], [307, 197, 87, 5, 29, 35, 57, 87, 65, 84, 127, 138, 147, 154, 195, 217, 225, 187, 249, 255, 277, 307, 285, 304, 347, 358])
  | 106, _ => (104, [], [307, 197, 87, 26, 49, 58, 69, 78, 136, 159, 168, 179, 188, 246, 269, 278, 289, 298, 239, 228, 219, 196, 245, 267, 237, 215, 209, 129, 118, 109, 86, 135, 157, 187, 165, 127, 105, 124, 117, 99, 108, 19, 108, 99, 117, 124, 105, 127, 165, 187, 157, 135, 86, 109, 118, 129, 209, 215, 237, 267, 245, 196, 219, 228, 239, 298, 289, 278, 269, 246, 188, 179, 168, 159, 136, 78, 69, 58, 49, 87, 197, 307, 3])
  | 107, 0 => (104, [], [0])
  | 107, 1 => (109, [], [])
  | 107, 2 => (105, [], [307, 197, 87, 49, 58, 69, 78, 136, 159, 168, 179, 188, 246, 269, 278, 289, 298, 239, 228, 219, 196, 245, 267, 237, 215, 209, 129, 118, 109, 86, 135, 157, 187, 165, 127, 105, 124, 117, 99, 108, 25, 47, 77, 55, 17, 55, 77, 47, 108, 99, 117, 124, 105, 127, 165, 187, 157, 135, 86, 109, 118, 129, 209, 215, 237, 267, 245, 196, 219, 228, 239, 298, 289, 278, 269, 246, 188, 179, 168, 159, 136, 78, 69, 58, 87, 197, 307, 2])
  | 107, _ => (108, [], [307, 197, 87, 49, 58, 69, 78, 136, 159, 168, 179, 188, 246, 269, 278, 289, 298, 239, 228, 219, 196, 245, 267, 237, 215, 209, 129, 118, 109, 86, 135, 157, 187, 165, 127, 105, 124, 117, 99, 108, 8, 19, 108, 99, 117, 124, 105, 127, 165, 187, 157, 135, 86, 109, 118, 129, 209, 215, 237, 267, 245, 196, 219, 228, 239, 298, 289, 278, 269, 246, 188, 179, 168, 159, 136, 78, 69, 58, 49, 26, 87, 197, 307])
  | 108, 0 => (106, [], [0])
  | 108, 1 => (110, [], [])
  | 108, 2 => (108, [0], [317, 207, 97, 7, 15, 39, 45, 67, 97, 75, 94, 137, 148, 157, 164, 205, 227, 235, 197, 259, 265, 287, 317, 295, 314, 357, 368])
  | 108, _ => (107, [], [317, 207, 97, 36, 59, 68, 79, 88, 146, 169, 178, 189, 198, 256, 279, 288, 299, 308, 249, 238, 229, 206, 255, 277, 247, 225, 219, 139, 128, 119, 96, 145, 167, 197, 175, 137, 115, 134, 127, 109, 118, 29, 18, 118, 109, 127, 134, 115, 137, 175, 197, 167, 145, 96, 119, 128, 139, 219, 225, 247, 277, 255, 206, 229, 238, 249, 308, 299, 288, 279, 256, 198, 189, 178, 169, 146, 88, 79, 68, 59, 97, 207, 317, 3])
  | 109, 0 => (111, [], [])
  | 109, 1 => (107, [], [1])
  | 109, 2 => (109, [2], [317, 207, 97, 59, 68, 79, 88, 146, 169, 178, 189, 198, 256, 279, 288, 299, 308, 249, 238, 229, 206, 255, 277, 247, 225, 219, 139, 128, 119, 96, 145, 167, 197, 175, 137, 115, 134, 127, 109, 118, 35, 57, 87, 65, 27, 5, 24, 17, 67, 74, 55, 77, 47, 25, 119, 108, 99, 125, 147, 177, 155, 174, 167, 117, 124, 105, 127, 165, 187, 157, 135, 86, 109, 118, 129, 218, 209, 227, 234, 215, 237, 275, 297, 267, 245, 196, 219, 228, 239, 306, 329, 338, 349, 356, 298, 289, 278, 269, 246, 188, 179, 168, 159, 136, 78, 69, 58, 49, 87, 197, 307])
  | 109, _ => (110, [], [317, 207, 97, 59, 68, 79, 88, 146, 169, 178, 189, 198, 256, 279, 288, 299, 308, 249, 238, 229, 206, 255, 277, 247, 225, 219, 139, 128, 119, 96, 145, 167, 197, 175, 137, 115, 134, 127, 109, 118, 9, 18, 29, 118, 109, 127, 134, 115, 137, 175, 197, 167, 145, 96, 119, 128, 139, 219, 225, 247, 277, 255, 206, 229, 238, 249, 308, 299, 288, 279, 256, 198, 189, 178, 169, 146, 88, 79, 68, 59, 36, 97, 207, 317])
  | 110, 0 => (112, [], [])
  | 110, 1 => (108, [], [1])
  | 110, 2 => (113, [], [])
  | 110, _ => (109, [], [327, 217, 107, 46, 69, 78, 89, 98, 156, 179, 188, 199, 208, 266, 289, 298, 309, 318, 259, 248, 239, 216, 265, 287, 257, 235, 229, 149, 138, 129, 106, 155, 177, 207, 185, 147, 125, 144, 137, 119, 128, 39, 28, 19, 128, 119, 137, 144, 125, 147, 185, 207, 177, 155, 106, 129, 138, 149, 229, 235, 257, 287, 265, 216, 239, 248, 259, 318, 309, 298, 289, 266, 208, 199, 188, 179, 156, 98, 89, 78, 69, 107, 217, 327, 3])
  | 111, 0 => (109, [], [0])
  | 111, 1 => (111, [1], [327, 217, 107, 69, 78, 89, 98, 156, 179, 188, 199, 208, 266, 289, 298, 309, 318, 259, 248, 239, 216, 265, 287, 257, 235, 229, 149, 138, 129, 106, 155, 177, 207, 185, 147, 125, 144, 137, 119, 128, 4, 47, 128, 119, 137, 144, 125, 147, 185, 207, 177, 155, 106, 129, 138, 149, 229, 235, 257, 287, 265, 216, 239, 248, 259, 318, 309, 298, 289, 266, 208, 199, 188, 179, 156, 98, 89, 78, 69, 58, 64, 105, 127, 135, 97, 159, 165, 187, 217, 195, 214, 257, 268, 277, 284, 325, 347, 355, 317, 379])
  | 111, 2 => (111, [2], [327, 217, 107, 69, 78, 89, 98, 156, 179, 188, 199, 208, 266, 289, 298, 309, 318, 259, 248, 239, 216, 265, 287, 257, 235, 229, 149, 138, 129, 106, 155, 177, 207, 185, 147, 125, 144, 137, 119, 128, 7, 45, 67, 97, 75, 37, 15, 34, 27, 77, 84, 65, 87, 57, 35, 129, 118, 109, 135, 157, 187, 165, 184, 177, 127, 134, 115, 137, 175, 197, 167, 145, 96, 119, 128, 139, 228, 219, 237, 244, 225, 247, 285, 307, 277, 255, 206, 229, 238, 249, 316, 339, 348, 359, 366, 308, 299, 288, 279, 256, 198, 189, 178, 169, 146, 88, 79, 68, 59, 97, 207, 317])
  | 111, _ => (112, [], [327, 217, 107, 69, 78, 89, 98, 156, 179, 188, 199, 208, 266, 289, 298, 309, 318, 259, 248, 239, 216, 265, 287, 257, 235, 229, 149, 138, 129, 106, 155, 177, 207, 185, 147, 125, 144, 137, 119, 128, 8, 19, 28, 39, 128, 119, 137, 144, 125, 147, 185, 207, 177, 155, 106, 129, 138, 149, 229, 235, 257, 287, 265, 216, 239, 248, 259, 318, 309, 298, 289, 266, 208, 199, 188, 179, 156, 98, 89, 78, 69, 46, 107, 217, 327])
  | 112, 0 => (110, [], [0])
  | 112, 1 => (112, [1], [337, 227, 117, 4, 47, 58, 67, 74, 115, 137, 145, 107, 169, 175, 197, 227, 205, 224, 267, 278, 287, 294, 335, 357, 365, 327, 389])
  | 112, 2 => (114, [], [])
  | 112, _ => (111, [], [337, 227, 117, 56, 79, 88, 99, 108, 166, 189, 198, 209, 218, 276, 299, 308, 319, 328, 269, 258, 249, 226, 275, 297, 267, 245, 239, 159, 148, 139, 116, 165, 187, 217, 195, 157, 135, 154, 147, 129, 138, 49, 38, 29, 18, 138, 129, 147, 154, 135, 157, 195, 217, 187, 165, 116, 139, 148, 159, 239, 245, 267, 297, 275, 226, 249, 258, 269, 328, 319, 308, 299, 276, 218, 209, 198, 189, 166, 108, 99, 88, 79, 117, 227, 337, 3])
  | 113, 0 => (114, [], [337, 227, 117, 7, 117, 227, 337])
  | 113, 1 => (113, [0], [337, 227, 117, 5, 27, 35, 59, 65, 87, 117, 95, 114, 157, 168, 177, 184, 225, 247, 255, 217, 279, 285, 307, 337, 315, 334, 377, 388])
  | 113, 2 => (110, [], [2])
  | 113, _ => (113, [2], [337, 227, 117, 56, 79, 88, 99, 108, 166, 189, 198, 209, 218, 276, 299, 308, 319, 328, 269, 258, 249, 226, 275, 297, 267, 245, 239, 159, 148, 139, 116, 165, 187, 217, 195, 157, 135, 154, 147, 129, 138, 49, 38, 29, 6, 55, 77, 107, 85, 47, 25, 44, 37, 87, 94, 75, 97, 67, 45, 19, 28, 39, 139, 128, 119, 145, 167, 197, 175, 194, 187, 137, 144, 125, 147, 185, 207, 177, 155, 106, 129, 138, 149, 238, 229, 247, 254, 235, 257, 295, 317, 287, 265, 216, 239, 248, 259, 326, 349, 358, 369, 376, 318, 309, 298, 289, 266, 208, 199, 188, 179, 156, 98, 89, 78, 69, 46, 107, 217, 327])
  | 114, 0 => (113, [], [347, 237, 127, 17, 127, 237, 347, 0])
  | 114, 1 => (115, [], [])
  | 114, 2 => (112, [], [2])
  | 114, _ => (114, [2], [347, 237, 127, 66, 89, 98, 109, 118, 176, 199, 208, 219, 228, 286, 309, 318, 329, 338, 279, 268, 259, 236, 285, 307, 277, 255, 249, 169, 158, 149, 126, 175, 197, 227, 205, 167, 145, 164, 157, 139, 148, 59, 48, 39, 28, 6, 27, 65, 87, 117, 95, 57, 35, 54, 47, 97, 104, 85, 107, 77, 55, 18, 29, 38, 49, 149, 138, 129, 155, 177, 207, 185, 204, 197, 147, 154, 135, 157, 195, 217, 187, 165, 116, 139, 148, 159, 248, 239, 257, 264, 245, 267, 305, 327, 297, 275, 226, 249, 258, 269, 336, 359, 368, 379, 386, 328, 319, 308, 299, 276, 218, 209, 198, 189, 166, 108, 99, 88, 79, 56, 117, 227, 337])
  | 115, 0 => (116, [], [])
  | 115, 1 => (114, [], [1])
  | 115, 2 => (115, [1], [357, 247, 137, 5, 24, 67, 78, 87, 94, 135, 157, 165, 127, 189, 195, 217, 247, 225, 244, 287, 298, 307, 314, 355, 377, 385, 347, 409])
  | 115, _ => (115, [2], [357, 247, 137, 27, 9, 27, 76, 99, 108, 119, 128, 186, 209, 218, 229, 238, 296, 319, 328, 339, 348, 289, 278, 269, 246, 295, 317, 287, 265, 259, 179, 168, 159, 136, 185, 207, 237, 215, 177, 155, 174, 167, 149, 158, 69, 58, 49, 38, 16, 37, 75, 97, 127, 105, 67, 45, 64, 57, 107, 114, 95, 117, 87, 65, 28, 39, 48, 59, 159, 148, 139, 165, 187, 217, 195, 214, 207, 157, 164, 145, 167, 205, 227, 197, 175, 126, 149, 158, 169, 258, 249, 267, 274, 255, 277, 315, 337, 307, 285, 236, 259, 268, 279, 346, 369, 378, 389, 396, 338, 329, 318, 309, 286, 228, 219, 208, 199, 176, 118, 109, 98, 89, 66, 127, 237, 347])
  | 116, 0 => (115, [], [0])
  | 116, 1 => (117, [], [])
  | 116, 2 => (116, [1], [367, 257, 147, 37, 7, 37, 15, 34, 77, 88, 97, 104, 145, 167, 175, 137, 199, 205, 227, 257, 235, 254, 297, 308, 317, 324, 365, 387, 395, 357, 419])
  | 116, _ => (116, [2], [367, 257, 147, 37, 8, 19, 37, 86, 109, 118, 129, 138, 196, 219, 228, 239, 248, 306, 329, 338, 349, 358, 299, 288, 279, 256, 305, 327, 297, 275, 269, 189, 178, 169, 146, 195, 217, 247, 225, 187, 165, 184, 177, 159, 168, 79, 68, 59, 48, 26, 47, 85, 107, 137, 115, 77, 55, 74, 67, 117, 124, 105, 127, 97, 75, 38, 49, 58, 69, 169, 158, 149, 175, 197, 227, 205, 224, 217, 167, 174, 155, 177, 215, 237, 207, 185, 136, 159, 168, 179, 268, 259, 277, 284, 265, 287, 325, 347, 317, 295, 246, 269, 278, 289, 356, 379, 388, 399, 406, 348, 339, 328, 319, 296, 238, 229, 218, 209, 186, 128, 119, 108, 99, 76, 137, 247, 357])
  | 117, 0 => (117, [0], [377, 267, 157, 47, 4, 45, 67, 75, 37, 99, 105, 127, 157, 135, 154, 197, 208, 217, 224, 265, 287, 295, 257, 319, 325, 347, 377, 355, 374, 417, 428])
  | 117, 1 => (116, [], [1])
  | 117, 2 => (118, [], [])
  | 117, _ => (117, [2], [377, 267, 157, 47, 9, 18, 29, 47, 96, 119, 128, 139, 148, 206, 229, 238, 249, 258, 316, 339, 348, 359, 368, 309, 298, 289, 266, 315, 337, 307, 285, 279, 199, 188, 179, 156, 205, 227, 257, 235, 197, 175, 194, 187, 169, 178, 89, 78, 69, 58, 36, 57, 95, 117, 147, 125, 87, 65, 84, 77, 127, 134, 115, 137, 107, 85, 48, 59, 68, 79, 179, 168, 159, 185, 207, 237, 215, 234, 227, 177, 184, 165, 187, 225, 247, 217, 195, 146, 169, 178, 189, 278, 269, 287, 294, 275, 297, 335, 357, 327, 305, 256, 279, 288, 299, 366, 389, 398, 409, 416, 358, 349, 338, 329, 306, 248, 239, 228, 219, 196, 138, 129, 118, 109, 86, 147, 257, 367])
  | 118, 0 => (118, [0], [387, 277, 167, 57, 7, 14, 55, 77, 85, 47, 109, 115, 137, 167, 145, 164, 207, 218, 227, 234, 275, 297, 305, 267, 329, 335, 357, 387, 365, 384, 427, 438])
  | 118, 1 => (118, [1], [387, 277, 167, 57, 5, 27, 57, 35, 54, 97, 108, 117, 124, 165, 187, 195, 157, 219, 225, 247, 277, 255, 274, 317, 328, 337, 344, 385, 407, 415, 377, 439])
  | 118, 2 => (117, [], [2])
  | 118, _ => (119, [], [])
  | _, 0 => (119, [0], [397, 287, 177, 67, 8, 17, 24, 65, 87, 95, 57, 119, 125, 147, 177, 155, 174, 217, 228, 237, 244, 285, 307, 315, 277, 339, 345, 367, 397, 375, 394, 437, 448])
  | _, 1 => (119, [1], [397, 287, 177, 67, 9, 15, 37, 67, 45, 64, 107, 118, 127, 134, 175, 197, 205, 167, 229, 235, 257, 287, 265, 284, 327, 338, 347, 354, 395, 417, 425, 387, 449])
  | _, 2 => (119, [2], [397, 287, 177, 67, 6, 29, 38, 49, 67, 116, 139, 148, 159, 168, 226, 249, 258, 269, 278, 336, 359, 368, 379, 388, 329, 318, 309, 286, 335, 357, 327, 305, 299, 219, 208, 199, 176, 225, 247, 277, 255, 217, 195, 214, 207, 189, 198, 109, 98, 89, 78, 56, 77, 115, 137, 167, 145, 107, 85, 104, 97, 147, 154, 135, 157, 127, 105, 68, 79, 88, 99, 199, 188, 179, 205, 227, 257, 235, 254, 247, 197, 204, 185, 207, 245, 267, 237, 215, 166, 189, 198, 209, 298, 289, 307, 314, 295, 317, 355, 377, 347, 325, 276, 299, 308, 319, 386, 409, 418, 429, 436, 378, 369, 358, 349, 326, 268, 259, 248, 239, 216, 158, 149, 138, 129, 106, 167, 277, 387])
  | _, _ => (118, [], [3])

private def applyMoveAt : Nat → List (Fin 4) → Option (List (Fin 4))
  | 0, 0 :: 0 :: rest => some rest
  | 1, 1 :: 1 :: rest => some rest
  | 2, 2 :: 2 :: rest => some rest
  | 3, 3 :: 3 :: rest => some rest
  | 4, 0 :: 1 :: 0 :: 1 :: 0 :: rest => some (1 :: 0 :: 1 :: 0 :: 1 :: rest)
  | 4, 1 :: 0 :: 1 :: 0 :: 1 :: rest => some (0 :: 1 :: 0 :: 1 :: 0 :: rest)
  | 5, 1 :: 2 :: 1 :: rest => some (2 :: 1 :: 2 :: rest)
  | 5, 2 :: 1 :: 2 :: rest => some (1 :: 2 :: 1 :: rest)
  | 6, 2 :: 3 :: 2 :: rest => some (3 :: 2 :: 3 :: rest)
  | 6, 3 :: 2 :: 3 :: rest => some (2 :: 3 :: 2 :: rest)
  | 7, 0 :: 2 :: rest => some (2 :: 0 :: rest)
  | 7, 2 :: 0 :: rest => some (0 :: 2 :: rest)
  | 8, 0 :: 3 :: rest => some (3 :: 0 :: rest)
  | 8, 3 :: 0 :: rest => some (0 :: 3 :: rest)
  | 9, 1 :: 3 :: rest => some (3 :: 1 :: rest)
  | 9, 3 :: 1 :: rest => some (1 :: 3 :: rest)
  | _, _ => none

private def applyMovePos : Nat → Nat → List (Fin 4) → Option (List (Fin 4))
  | 0, rule, w => applyMoveAt rule w
  | _ + 1, _, [] => none
  | p + 1, rule, a :: w =>
    match applyMovePos p rule w with
    | some w' => some (a :: w')
    | none => none

private def applyMoves (w : List (Fin 4)) : List Nat → Option (List (Fin 4))
  | [] => some w
  | c :: cs =>
    match applyMovePos (c / 10) (c % 10) w with
    | some w' => applyMoves w' cs
    | none => none

private lemma cox_cons (a : Fin 4) {u v : List (Fin 4)} (h : CoxeterEquiv u v) :
    CoxeterEquiv (a :: u) (a :: v) := by
  have := CoxeterEquiv.append (CoxeterEquiv.refl [a]) h
  simpa using this

private lemma cox_prefix {p q r : List (Fin 4)} (h : CoxeterEquiv p q) :
    CoxeterEquiv (p ++ r) (q ++ r) :=
  CoxeterEquiv.append h (CoxeterEquiv.refl r)

private lemma applyMoveAt_sound (rule : Nat) (w w' : List (Fin 4))
    (h : applyMoveAt rule w = some w') : CoxeterEquiv w w' := by
  unfold applyMoveAt at h
  split at h <;> first
    | (injection h with h; subst h; simpa using cox_prefix (CoxeterEquiv.inv 0))
    | (injection h with h; subst h; simpa using cox_prefix (CoxeterEquiv.inv 1))
    | (injection h with h; subst h; simpa using cox_prefix (CoxeterEquiv.inv 2))
    | (injection h with h; subst h; simpa using cox_prefix (CoxeterEquiv.inv 3))
    | (injection h with h; subst h; simpa using cox_prefix CoxeterEquiv.braid01)
    | (injection h with h; subst h; simpa using cox_prefix CoxeterEquiv.braid01.symm)
    | (injection h with h; subst h; simpa using cox_prefix CoxeterEquiv.braid12)
    | (injection h with h; subst h; simpa using cox_prefix CoxeterEquiv.braid12.symm)
    | (injection h with h; subst h; simpa using cox_prefix CoxeterEquiv.braid23)
    | (injection h with h; subst h; simpa using cox_prefix CoxeterEquiv.braid23.symm)
    | (injection h with h; subst h; simpa using cox_prefix CoxeterEquiv.comm02)
    | (injection h with h; subst h; simpa using cox_prefix CoxeterEquiv.comm02.symm)
    | (injection h with h; subst h; simpa using cox_prefix CoxeterEquiv.comm03)
    | (injection h with h; subst h; simpa using cox_prefix CoxeterEquiv.comm03.symm)
    | (injection h with h; subst h; simpa using cox_prefix CoxeterEquiv.comm13)
    | (injection h with h; subst h; simpa using cox_prefix CoxeterEquiv.comm13.symm)
    | cases h

private lemma applyMovePos_sound (pos rule : Nat) (w w' : List (Fin 4))
    (h : applyMovePos pos rule w = some w') : CoxeterEquiv w w' := by
  induction pos generalizing w w' with
  | zero => exact applyMoveAt_sound rule w w' h
  | succ p ih =>
    cases w with
    | nil => simp [applyMovePos] at h
    | cons a ws =>
      simp only [applyMovePos] at h
      cases hrec : applyMovePos p rule ws with
      | none => rw [hrec] at h; simp at h
      | some ws' =>
        rw [hrec] at h; injection h with h; subst h
        exact cox_cons a (ih ws ws' hrec)

private lemma applyMoves_sound (moves : List Nat) (w w' : List (Fin 4))
    (h : applyMoves w moves = some w') : CoxeterEquiv w w' := by
  induction moves generalizing w with
  | nil => simp only [applyMoves] at h; injection h with h; subst h; exact CoxeterEquiv.refl w
  | cons c cs ih =>
    simp only [applyMoves] at h
    cases h1 : applyMovePos (c / 10) (c % 10) w with
    | none => rw [h1] at h; simp at h
    | some w1 =>
      rw [h1] at h
      exact (applyMovePos_sound (c / 10) (c % 10) w w1 h1).trans (ih w1 h)


private def checkTrans (i : Fin 120) (k : Fin 4) : Bool :=
  let t := h4Trans i k
  t.2.1.all (fun m => m != 3) && (applyMoves (k :: h4Word i) t.2.2 == some (h4Word t.1 ++ t.2.1))

private lemma checkTrans_sound (i : Fin 120) (k : Fin 4) (h : checkTrans i k = true) :
    ∃ (j : Fin 120) (hw : List (Fin 4)),
      HWord hw ∧ CoxeterEquiv (k :: h4Word i) (h4Word j ++ hw) := by
  simp only [checkTrans, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  exact ⟨(h4Trans i k).1, (h4Trans i k).2.1, h.1, applyMoves_sound _ _ _ h.2⟩

private lemma check_chunk_0 :
    ∀ (i : Fin 120), 0 ≤ i.val → i.val < 15 → ∀ (k : Fin 4), checkTrans i k = true := by
  decide +kernel

private lemma check_chunk_1 :
    ∀ (i : Fin 120), 15 ≤ i.val → i.val < 30 → ∀ (k : Fin 4), checkTrans i k = true := by
  decide +kernel

private lemma check_chunk_2 :
    ∀ (i : Fin 120), 30 ≤ i.val → i.val < 45 → ∀ (k : Fin 4), checkTrans i k = true := by
  decide +kernel

private lemma check_chunk_3 :
    ∀ (i : Fin 120), 45 ≤ i.val → i.val < 60 → ∀ (k : Fin 4), checkTrans i k = true := by
  decide +kernel

private lemma check_chunk_4 :
    ∀ (i : Fin 120), 60 ≤ i.val → i.val < 75 → ∀ (k : Fin 4), checkTrans i k = true := by
  decide +kernel

private lemma check_chunk_5 :
    ∀ (i : Fin 120), 75 ≤ i.val → i.val < 90 → ∀ (k : Fin 4), checkTrans i k = true := by
  decide +kernel

private lemma check_chunk_6 :
    ∀ (i : Fin 120), 90 ≤ i.val → i.val < 105 → ∀ (k : Fin 4), checkTrans i k = true := by
  decide +kernel

private lemma check_chunk_7 :
    ∀ (i : Fin 120), 105 ≤ i.val → i.val < 120 → ∀ (k : Fin 4), checkTrans i k = true := by
  decide +kernel


lemma h4_coset_table_exists :
    ∃ W : Fin 120 → List (Fin 4),
      W 0 = [] ∧
      ∀ (i : Fin 120) (k : Fin 4),
        ∃ (j : Fin 120) (h : List (Fin 4)),
          HWord h ∧ CoxeterEquiv (k :: W i) (W j ++ h) := by
  refine ⟨h4Word, rfl, fun i k => checkTrans_sound i k ?_⟩
  have hlt := i.isLt
  by_cases h0 : i.val < 15
  · exact check_chunk_0 i (by omega) h0 k
  · by_cases h1 : i.val < 30
    · exact check_chunk_1 i (by omega) h1 k
    · by_cases h2 : i.val < 45
      · exact check_chunk_2 i (by omega) h2 k
      · by_cases h3 : i.val < 60
        · exact check_chunk_3 i (by omega) h3 k
        · by_cases h4 : i.val < 75
          · exact check_chunk_4 i (by omega) h4 k
          · by_cases h5 : i.val < 90
            · exact check_chunk_5 i (by omega) h5 k
            · by_cases h6 : i.val < 105
              · exact check_chunk_6 i (by omega) h6 k
              · exact check_chunk_7 i (by omega) hlt k

/-- **Part (b) Core Theorem**: From any `H4FlagAction`, every word
reduces to one of 120 listed representatives modulo `H₃`, yielding a nonempty `Finset` of ≤ 120 tiles closed
under facet-neighbours. -/
lemma finite_facet_closed_set_of_flag_action {tiles : Set (Set Space)}
    (A : H4FlagAction tiles) :
    ∃ S : Finset (Set Space),
      S.Nonempty ∧
      (∀ P ∈ S, P ∈ tiles) ∧
      (∀ P ∈ S, ∀ f : Set Space, IsExposed ℝ P f → faceDim f = 2 →
        ∀ Q ∈ tiles, Q ≠ P → f ⊆ Q → Q ∈ S) := by
  classical
  obtain ⟨W, hW0, hstep⟩ := h4_coset_table_exists
  -- Every word `u : List (Fin 4)` is Coxeter-equivalent to `W i ++ h` for some `i` and `HWord h`.
  have hreduce : ∀ u : List (Fin 4),
      ∃ (i : Fin 120) (h : List (Fin 4)), HWord h ∧ CoxeterEquiv u (W i ++ h) := by
    intro u
    induction u with
    | nil =>
      refine ⟨0, [], fun _ hk => (List.not_mem_nil hk).elim, ?_⟩
      rw [hW0]; exact CoxeterEquiv.refl []
    | cons k u' ih =>
      obtain ⟨i, h', hh', heq'⟩ := ih
      obtain ⟨j, h, hh, heq_step⟩ := hstep i k
      refine ⟨j, h ++ h', ?_, ?_⟩
      · intro m hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hh m hm
        · exact hh' m hm
      · have h1 : CoxeterEquiv (k :: u') (k :: (W i ++ h')) := by
          have := CoxeterEquiv.append (CoxeterEquiv.refl [k]) heq'
          simpa using this
        have h2 : CoxeterEquiv ((k :: W i) ++ h') ((W j ++ h) ++ h') :=
          CoxeterEquiv.append heq_step (CoxeterEquiv.refl h')
        have h3 : (k :: (W i ++ h')) = (k :: W i) ++ h' := rfl
        have h4 : (W j ++ h) ++ h' = W j ++ (h ++ h') := List.append_assoc _ _ _
        rw [h3] at h1
        rw [h4] at h2
        exact h1.trans h2
  obtain ⟨Φ₀⟩ := A.nonempty
  let S : Finset (Set Space) := Finset.univ.image (fun i : Fin 120 => (applyWord A Φ₀ (W i)).P)
  refine ⟨S, ?_, ?_, ?_⟩
  · exact ⟨(applyWord A Φ₀ (W 0)).P, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
  · intro P hP
    rcases Finset.mem_image.mp hP with ⟨i, _, rfl⟩
    exact (applyWord A Φ₀ (W i)).hP
  · intro P hP f hf hf_dim Q hQ hne hfQ
    rcases Finset.mem_image.mp hP with ⟨i, _, rfl⟩
    set Φi := applyWord A Φ₀ (W i)
    obtain ⟨w, hw, hwf⟩ := A.facet_trans Φi f hf hf_dim
    set Φ₁ := applyWord A Φi w
    have hΦ₁_P : Φ₁.P = Φi.P := tile_applyWord_of_HWord A Φi hw
    have hΦ₁_f : Φ₁.f = f := hwf
    have hQ_eq : (A.s 3 Φ₁).P = Q :=
      A.s3_facet Φ₁ Q hQ (hΦ₁_P.symm ▸ hne) (hΦ₁_f.symm ▸ hfQ)
    have hΦ₁_word : A.s 3 Φ₁ = applyWord A Φ₀ (W i ++ w ++ [3]) := by
      simp [Φ₁, Φi, applyWord]
    obtain ⟨j, h, hh, heq⟩ := hreduce (W i ++ w ++ [3])
    have htile_eq : Q = (applyWord A Φ₀ (W j)).P := by
      rw [← hQ_eq, hΦ₁_word, coxeterEquiv_sound A heq Φ₀, applyWord_append]
      exact tile_applyWord_of_HWord A (applyWord A Φ₀ (W j)) hh
    rw [htile_eq]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩

/-! ## Part (c): Closure & Clopen Contradiction -/

/-- A proper affine subspace of `Space` is closed and has empty interior. -/
lemma proper_affine_isClosed (A : AffineSubspace ℝ Space) : IsClosed (A : Set Space) :=
  AffineSubspace.closed_of_finiteDimensional A

lemma proper_affine_interior_empty {A : AffineSubspace ℝ Space} (hA : A ≠ ⊤) :
    interior (A : Set Space) = ∅ := by
  by_contra hne
  have hne' : (interior (A : Set Space)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have htop : affineSpan ℝ (A : Set Space) = ⊤ := affineSpan_eq_top_of_interior_nonempty hne'
  rw [AffineSubspace.affineSpan_coe] at htop
  exact hA htop

/-- A nonempty open set in `Space` cannot be covered by finitely many proper affine subspaces. -/
lemma open_not_subset_finite_proper_affine {U : Set Space} (hU_open : IsOpen U)
    (hU_ne : U.Nonempty) (L : Finset (AffineSubspace ℝ Space))
    (hL : ∀ A ∈ L, A ≠ ⊤) :
    ¬ U ⊆ ⋃ A ∈ L, (A : Set Space) := by
  classical
  induction L using Finset.induction_on generalizing U with
  | empty =>
    intro hsub
    obtain ⟨x, hx⟩ := hU_ne
    simpa using hsub hx
  | insert A L' hAL' ih =>
    intro hsub
    have hA_ne : A ≠ ⊤ := hL A (Finset.mem_insert_self A L')
    have hU_not_sub_A : ¬ U ⊆ (A : Set Space) := by
      intro hUA
      have hsub_int : U ⊆ interior (A : Set Space) := interior_maximal hUA hU_open
      rw [proper_affine_interior_empty hA_ne] at hsub_int
      obtain ⟨x, hx⟩ := hU_ne
      exact hsub_int hx
    obtain ⟨x, hxU, hxA⟩ := Set.not_subset.mp hU_not_sub_A
    have hU'_open : IsOpen (U \ (A : Set Space)) :=
      hU_open.sdiff (proper_affine_isClosed A)
    have hU'_ne : (U \ (A : Set Space)).Nonempty := ⟨x, hxU, hxA⟩
    have hsub' : U \ (A : Set Space) ⊆ ⋃ B ∈ L', (B : Set Space) := by
      intro y ⟨hyU, hyA⟩
      have hy := hsub hyU
      simp only [Finset.mem_insert, mem_iUnion, exists_prop] at hy ⊢
      rcases hy with ⟨B, rfl | hBL', hyB⟩
      · exact (hyA hyB).elim
      · exact ⟨B, hBL', hyB⟩
    exact ih hU'_open hU'_ne (fun B hB => hL B (Finset.mem_insert_of_mem hB)) hsub'

/-- Joining a point `a` to an affine subspace `A` of dimension `≤ 1` yields a proper affine
subspace of `Space` (dimension `≤ 2 < 3`). -/
lemma affineSpan_insert_ne_top_of_finrank_le_one (a : Space) (A : AffineSubspace ℝ Space)
    (hA : Module.finrank ℝ A.direction ≤ 1) :
    affineSpan ℝ (insert a (A : Set Space)) ≠ ⊤ := by
  intro htop
  by_cases hAne : (A : Set Space).Nonempty
  · obtain ⟨p, hp⟩ := hAne
    have hdir_le : Module.finrank ℝ (affineSpan ℝ (insert a (A : Set Space))).direction ≤ 2 := by
      have hsub : (affineSpan ℝ (insert a (A : Set Space))).direction ≤
          A.direction ⊔ Submodule.span ℝ {a -ᵥ p} := by
        rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        dsimp only
        have hmem : ∀ z ∈ insert a (A : Set Space),
            z -ᵥ p ∈ A.direction ⊔ Submodule.span ℝ {a -ᵥ p} := by
          intro z hz
          rcases hz with rfl | hzA
          · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
          · exact Submodule.mem_sup_left (AffineSubspace.vsub_mem_direction hzA hp)
        have hx' := hmem x hx
        have hy' := hmem y hy
        have hxy : x -ᵥ y = (x -ᵥ p) - (y -ᵥ p) := by simp [vsub_eq_sub]
        rw [hxy]
        exact Submodule.sub_mem _ hx' hy'
      have h1 := Submodule.finrank_mono hsub
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq A.direction (Submodule.span ℝ {a -ᵥ p})
      have h3 : Module.finrank ℝ (Submodule.span ℝ ({a -ᵥ p} : Set Space)) ≤ 1 := by
        by_cases h0 : a -ᵥ p = 0
        · rw [h0, Submodule.span_zero_singleton, finrank_bot]; omega
        · rw [finrank_span_singleton h0]
      omega
    rw [htop, AffineSubspace.direction_top, finrank_top, finrank_space] at hdir_le
    omega
  · have hAempty : (A : Set Space) = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
    rw [hAempty] at htop
    have h0 : Module.finrank ℝ (affineSpan ℝ (insert a (∅ : Set Space))).direction = 0 := by
      simp [direction_affineSpan]
    rw [htop, AffineSubspace.direction_top, finrank_top, finrank_space] at h0
    omega

/-- The complement of a finite union of affine subspaces of dimension `≤ 1` in `Space`
is preconnected. -/
lemma compl_finite_lines_isPreconnected (L : Finset (AffineSubspace ℝ Space))
    (hL : ∀ A ∈ L, Module.finrank ℝ A.direction ≤ 1) :
    IsPreconnected (⋃ A ∈ L, (A : Set Space))ᶜ := by
  classical
  apply isPreconnected_of_forall_pair
  intro a ha b hb
  -- For each `A ∈ L`, `span({a} ∪ A)` and `span({b} ∪ A)` are proper affine subspaces.
  let bad : Finset (AffineSubspace ℝ Space) :=
    L.image (fun A : AffineSubspace ℝ Space => affineSpan ℝ (insert a (A : Set Space))) ∪
    L.image (fun A : AffineSubspace ℝ Space => affineSpan ℝ (insert b (A : Set Space)))
  have hbad : ∀ B ∈ bad, B ≠ ⊤ := by
    intro B hB
    rcases Finset.mem_union.mp hB with hB | hB
    · rcases Finset.mem_image.mp hB with ⟨A, hAL, rfl⟩
      exact affineSpan_insert_ne_top_of_finrank_le_one a A (hL A hAL)
    · rcases Finset.mem_image.mp hB with ⟨A, hAL, rfl⟩
      exact affineSpan_insert_ne_top_of_finrank_le_one b A (hL A hAL)
  have hnot_cov := open_not_subset_finite_proper_affine isOpen_univ ⟨0, trivial⟩ bad hbad
  obtain ⟨c, _, hc_not⟩ := Set.not_subset.mp hnot_cov
  -- Show segment `[a, c]` and segment `[c, b]` miss every `A ∈ L`.
  have hseg_miss : ∀ (p : Space), p ∈ (⋃ A ∈ L, (A : Set Space))ᶜ →
      (∀ A ∈ L, c ∉ affineSpan ℝ (insert p (A : Set Space))) →
      segment ℝ p c ⊆ (⋃ A ∈ L, (A : Set Space))ᶜ := by
    intro p hp hc_miss x hx
    rw [Set.mem_compl_iff]
    intro hxU
    simp only [mem_iUnion, exists_prop] at hxU
    obtain ⟨A, hAL, hxA⟩ := hxU
    rw [segment_eq_image] at hx
    rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    by_cases ht : t = 0
    · subst ht
      simp only [sub_zero, one_smul, zero_smul, add_zero] at hxA
      exact hp (by simp only [mem_iUnion, exists_prop]; exact ⟨A, hAL, hxA⟩)
    · -- `x = (1 - t) • p + t • c ∈ A` with `t ≠ 0` implies `c ∈ affineSpan (insert p A)`!
      have ht_ne : t ≠ 0 := ht
      have hspan := hc_miss A hAL
      apply hspan
      have hp_mem : p ∈ affineSpan ℝ (insert p (A : Set Space)) :=
        subset_affineSpan ℝ _ (Set.mem_insert p _)
      have hx_mem : (1 - t) • p + t • c ∈ affineSpan ℝ (insert p (A : Set Space)) :=
        subset_affineSpan ℝ _ (Set.mem_insert_of_mem p hxA)
      have hv : ((1 - t) • p + t • c) -ᵥ p ∈
          (affineSpan ℝ (insert p (A : Set Space))).direction :=
        AffineSubspace.vsub_mem_direction hx_mem hp_mem
      have hv_eq : ((1 - t) • p + t • c) -ᵥ p = t • (c -ᵥ p) := by
        simp only [vsub_eq_sub]
        module
      rw [hv_eq] at hv
      have hcv : c -ᵥ p ∈ (affineSpan ℝ (insert p (A : Set Space))).direction := by
        have h1 := (affineSpan ℝ (insert p (A : Set Space))).direction.smul_mem t⁻¹ hv
        rw [smul_smul, inv_mul_cancel₀ ht_ne, one_smul] at h1
        exact h1
      have := AffineSubspace.vadd_mem_of_mem_direction hcv hp_mem
      simpa [vadd_eq_add, vsub_eq_sub] using this
  have hca : ∀ A ∈ L, c ∉ affineSpan ℝ (insert a (A : Set Space)) := by
    intro A hAL hmem
    apply hc_not
    simp only [mem_iUnion, exists_prop]
    exact ⟨affineSpan ℝ (insert a (A : Set Space)),
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨A, hAL, rfl⟩), hmem⟩
  have hcb : ∀ A ∈ L, c ∉ affineSpan ℝ (insert b (A : Set Space)) := by
    intro A hAL hmem
    apply hc_not
    simp only [mem_iUnion, exists_prop]
    exact ⟨affineSpan ℝ (insert b (A : Set Space)),
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨A, hAL, rfl⟩), hmem⟩
  refine ⟨segment ℝ a c ∪ segment ℝ b c, ?_, Or.inl (left_mem_segment ℝ a c),
    Or.inr (left_mem_segment ℝ b c), ?_⟩
  · exact Set.union_subset (hseg_miss a ha hca) (hseg_miss b hb hcb)
  · exact (convex_segment a c).isPreconnected.union c
      (right_mem_segment ℝ a c) (right_mem_segment ℝ b c)
      (convex_segment b c).isPreconnected

/-- Open half-cone lemma: if `P` is convex, `f ⊆ P`, `x ∈ intrinsicInterior ℝ f`,
`l : StrongDual ℝ Space` satisfies `affineSpan ℝ f = {y | l y = l x}`, and `p₀ ∈ P` has
`l p₀ < l x`, then `{y ∈ ball x δ | l y < l x} ⊆ P` for some `δ > 0`. -/
lemma open_half_cone_subset {P f : Set Space} (hP : Convex ℝ P) (hfP : f ⊆ P)
    {x : Space} (hx : x ∈ intrinsicInterior ℝ f)
    (l : StrongDual ℝ Space) (hspan : ∀ y : Space, y ∈ affineSpan ℝ f ↔ l y = l x)
    {p₀ : Space} (hp₀ : p₀ ∈ P) (hlp₀ : l p₀ < l x) :
    ∃ δ > 0, ∀ y ∈ Metric.ball x δ, l y < l x → y ∈ P := by
  -- Unpack `x ∈ intrinsicInterior ℝ f` to get a radius `r > 0` in `affineSpan ℝ f`.
  obtain ⟨⟨x', hx'A⟩, hx'_int, hx_eq⟩ := mem_intrinsicInterior.mp hx
  dsimp only at hx_eq
  subst hx_eq
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior (⟨x', hx'A⟩ : affineSpan ℝ f) hx'_int
  -- `d := l x' - l p₀ > 0`.
  set d : ℝ := l x' - l p₀
  have hd : 0 < d := sub_pos.mpr hlp₀
  have hl_cont : Continuous l := l.continuous
  -- Choose `δ > 0` small enough that for `y ∈ ball x' δ` with `l y < l x'`:
  -- `0 < t := (l x' - l y) / d < 1/2` and `‖(y - x') - t • (p₀ - x')‖ < r / 2`.
  let φ : Space → Space := fun y =>
    x' + (1 - (l x' - l y) / d)⁻¹ • ((y - x') - ((l x' - l y) / d) • (p₀ - x'))
  have hφ_x' : φ x' = x' := by simp [φ]
  have ht_cont : Continuous (fun y : Space => (l x' - l y) / d) :=
    (continuous_const.sub hl_cont).div_const d
  have ht_x' : (l x' - l x') / d = 0 := by simp
  -- Neighborhood where `(l x' - l y) / d < 1/2` and `‖φ y - x'‖ < r`
  have h1_open : IsOpen {y : Space | (l x' - l y) / d < 1 / 2} :=
    isOpen_lt ht_cont continuous_const
  have h1_mem : x' ∈ {y : Space | (l x' - l y) / d < 1 / 2} := by
    show (l x' - l x') / d < 1 / 2; norm_num
  -- Continuity of `φ` at `x'`
  have hφ_contAt : ContinuousAt φ x' := by
    have hdenom : (1 : ℝ) - (l x' - l x') / d ≠ 0 := by norm_num
    have hinv : ContinuousAt (fun y : Space => (1 - (l x' - l y) / d)⁻¹) x' :=
      (continuousAt_const.sub ht_cont.continuousAt).inv₀ hdenom
    have hvec : ContinuousAt
        (fun y : Space => (y - x') - ((l x' - l y) / d) • (p₀ - x')) x' :=
      (continuousAt_id.sub continuousAt_const).sub (ht_cont.continuousAt.smul continuousAt_const)
    exact continuousAt_const.add (hinv.smul hvec)
  have h2_nhds : {y : Space | φ y ∈ Metric.ball x' r} ∈ nhds x' :=
    hφ_contAt.preimage_mem_nhds (by rw [hφ_x']; exact Metric.ball_mem_nhds x' hr)
  have h_nhds : {y : Space | (l x' - l y) / d < 1 / 2} ∩
      {y : Space | φ y ∈ Metric.ball x' r} ∈ nhds x' :=
    Filter.inter_mem (h1_open.mem_nhds h1_mem) h2_nhds
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp h_nhds
  refine ⟨δ, hδ, fun y hy hy_lt => ?_⟩
  have hspec := hδ_sub hy
  set t : ℝ := (l x' - l y) / d
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hy_lt) hd
  have ht_half : t < 1 / 2 := hspec.1
  have ht_lt1 : t < 1 := by linarith
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
  -- Show `φ y ∈ affineSpan ℝ f` by checking `l (φ y) = l x'`.
  have hlφ : l (φ y) = l x' := by
    simp only [φ, map_add, map_smul, map_sub, smul_eq_mul]
    have htd : t * (l p₀ - l x') = -(l x' - l y) := by
      have : l p₀ - l x' = -d := by ring
      rw [this]; dsimp only [t]; field_simp [hd.ne']
    have hzero : (l y - l x') - t * (l p₀ - l x') = 0 := by linarith
    change l x' + (1 - t)⁻¹ * ((l y - l x') - t * (l p₀ - l x')) = l x'
    rw [hzero, mul_zero, add_zero]
  have hφ_span : φ y ∈ affineSpan ℝ f := (hspan (φ y)).mpr hlφ
  have hφ_f : φ y ∈ f := by
    have hmem_ball : (⟨φ y, hφ_span⟩ : affineSpan ℝ f) ∈ Metric.ball (⟨x', hx'A⟩ : affineSpan ℝ f) r := by
      simpa [Subtype.dist_eq] using hspec.2
    exact interior_subset (s := ((↑) ⁻¹' f : Set (affineSpan ℝ f))) (hr_ball hmem_ball)
  -- Express `y` as convex combination `t • p₀ + (1 - t) • (φ y)`.
  have hy_eq : y = t • p₀ + (1 - t) • φ y := by
    change y = t • p₀ + (1 - t) • (x' + (1 - t)⁻¹ • ((y - x') - t • (p₀ - x')))
    rw [smul_add, smul_smul, mul_inv_cancel₀ h1t_pos.ne', one_smul, sub_smul, one_smul, smul_sub]
    abel
  rw [hy_eq]
  exact hP hp₀ (hfP hφ_f) ht_pos.le h1t_pos.le (by ring)

/-- **2-tile facet-gluing lemma**: If two convex sets `P, Q` with nonempty disjoint
interiors share a 2-dimensional exposed face `f`, then `intrinsicInterior ℝ f ⊆ interior (P ∪ Q)`. -/
lemma facet_gluing_interior {P Q f : Set Space}
    (hP_conv : Convex ℝ P) (hQ_conv : Convex ℝ Q)
    (hP_int : (interior P).Nonempty) (hQ_int : (interior Q).Nonempty)
    (hdisj : Disjoint (interior P) (interior Q))
    (hPf : IsExposed ℝ P f) (hQf : IsExposed ℝ Q f)
    (hf_dim : faceDim f = 2)
    {x : Space} (hx : x ∈ intrinsicInterior ℝ f) :
    x ∈ interior (P ∪ Q) := by
  have hxf : x ∈ f := intrinsicInterior_subset hx
  have hf_ne : f.Nonempty := ⟨x, hxf⟩
  obtain ⟨lP, hlP_eq⟩ := hPf hf_ne
  obtain ⟨lQ, hlQ_eq⟩ := hQf hf_ne
  -- Both `lP` and `lQ` are nonzero (otherwise `f = P` or `f = Q`, contradicting `faceDim f = 2`).
  have hlP_ne : lP ≠ 0 := by
    intro h0
    have hfp : f = P := by
      rw [hlP_eq]; ext y; simp [h0]
    have h3 : faceDim f = 3 := by
      rw [faceDim, hfp, affineSpan_eq_top_of_interior_nonempty hP_int,
        AffineSubspace.direction_top, finrank_top, finrank_space]
    omega
  have hlQ_ne : lQ ≠ 0 := by
    intro h0
    have hfq : f = Q := by
      rw [hlQ_eq]; ext y; simp [h0]
    have h3 : faceDim f = 3 := by
      rw [faceDim, hfq, affineSpan_eq_top_of_interior_nonempty hQ_int,
        AffineSubspace.direction_top, finrank_top, finrank_space]
    omega
  -- `lP` is constant on `f`, so `(affineSpan ℝ f).direction ≤ LinearMap.ker lP.toLinearMap`.
  have hkerP : (affineSpan ℝ f).direction = LinearMap.ker lP.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, vsub_eq_sub, map_sub]
      have ha' : a ∈ {y ∈ P | ∀ z ∈ P, lP z ≤ lP y} := hlP_eq ▸ ha
      have hb' : b ∈ {y ∈ P | ∀ z ∈ P, lP z ≤ lP y} := hlP_eq ▸ hb
      linarith [ha'.2 b hb'.1, hb'.2 a ha'.1]
    · have hrk := LinearMap.finrank_range_add_finrank_ker lP.toLinearMap
      have hrg : Module.finrank ℝ (LinearMap.range lP.toLinearMap) = 1 := by
        have hle : Module.finrank ℝ (LinearMap.range lP.toLinearMap) ≤ 1 := by
          simpa using Submodule.finrank_le (LinearMap.range lP.toLinearMap)
        have hne : LinearMap.range lP.toLinearMap ≠ ⊥ := by
          intro hbot
          apply hlP_ne
          ext v
          have : lP v ∈ (⊥ : Submodule ℝ ℝ) := hbot ▸ LinearMap.mem_range_self lP.toLinearMap v
          simpa using this
        have hpos : 0 < Module.finrank ℝ (LinearMap.range lP.toLinearMap) := by
          by_contra h0
          push Not at h0
          exact hne (Submodule.finrank_eq_zero.mp (Nat.le_zero.mp h0))
        omega
      rw [finrank_space] at hrk
      change faceDim f = _
      omega
  have hkerQ : (affineSpan ℝ f).direction = LinearMap.ker lQ.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, vsub_eq_sub, map_sub]
      have ha' : a ∈ {y ∈ Q | ∀ z ∈ Q, lQ z ≤ lQ y} := hlQ_eq ▸ ha
      have hb' : b ∈ {y ∈ Q | ∀ z ∈ Q, lQ z ≤ lQ y} := hlQ_eq ▸ hb
      linarith [ha'.2 b hb'.1, hb'.2 a ha'.1]
    · have hrk := LinearMap.finrank_range_add_finrank_ker lQ.toLinearMap
      have hrg : Module.finrank ℝ (LinearMap.range lQ.toLinearMap) = 1 := by
        have hle : Module.finrank ℝ (LinearMap.range lQ.toLinearMap) ≤ 1 := by
          simpa using Submodule.finrank_le (LinearMap.range lQ.toLinearMap)
        have hne : LinearMap.range lQ.toLinearMap ≠ ⊥ := by
          intro hbot
          apply hlQ_ne
          ext v
          have : lQ v ∈ (⊥ : Submodule ℝ ℝ) := hbot ▸ LinearMap.mem_range_self lQ.toLinearMap v
          simpa using this
        have hpos : 0 < Module.finrank ℝ (LinearMap.range lQ.toLinearMap) := by
          by_contra h0
          push Not at h0
          exact hne (Submodule.finrank_eq_zero.mp (Nat.le_zero.mp h0))
        omega
      rw [finrank_space] at hrk
      change faceDim f = _
      omega
  have hspanP : ∀ y : Space, y ∈ affineSpan ℝ f ↔ lP y = lP x := by
    intro y
    have hxA : x ∈ affineSpan ℝ f := subset_affineSpan ℝ f hxf
    constructor
    · intro hy
      have hv : y -ᵥ x ∈ (affineSpan ℝ f).direction := AffineSubspace.vsub_mem_direction hy hxA
      rw [hkerP, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, vsub_eq_sub, map_sub] at hv
      linarith
    · intro hly
      have hv : y -ᵥ x ∈ (affineSpan ℝ f).direction := by
        rw [hkerP, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, vsub_eq_sub, map_sub]
        linarith
      have := AffineSubspace.vadd_mem_of_mem_direction hv hxA
      simpa [vadd_eq_add, vsub_eq_sub] using this
  -- Since `ker lP = ker lQ`, `lQ = c • lP` for some `c ≠ 0`.
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Space, lP v₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hlP_ne (by ext v; exact h v)
  set c : ℝ := lQ v₀ / lP v₀
  have hlQ_eq_c : ∀ v : Space, lQ v = c * lP v := by
    intro v
    have hker : v - (lP v / lP v₀) • v₀ ∈ LinearMap.ker lP.toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul, smul_eq_mul]
      field_simp [hv₀]; ring
    rw [← hkerP, hkerQ, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      map_sub, map_smul, smul_eq_mul] at hker
    have : lQ v = (lP v / lP v₀) * lQ v₀ := by linarith
    rw [this]; dsimp only [c]; field_simp [hv₀]
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hlQ_ne
    ext v; simp [hlQ_eq_c v, hc0]
  -- Pick interior points `p₀ ∈ interior P`, `q₀ ∈ interior Q`.
  obtain ⟨p₀, hp₀_int⟩ := hP_int
  obtain ⟨q₀, hq₀_int⟩ := hQ_int
  have hp₀ : p₀ ∈ P := interior_subset hp₀_int
  have hq₀ : q₀ ∈ Q := interior_subset hq₀_int
  have hxP_max : ∀ z ∈ P, lP z ≤ lP x := (hlP_eq ▸ hxf).2
  have hxQ_max : ∀ z ∈ Q, lQ z ≤ lQ x := (hlQ_eq ▸ hxf).2
  -- `lP p₀ < lP x` (since `p₀ ∈ interior P`, `lP` cannot attain max on `P` at `p₀`).
  have hlp₀ : lP p₀ < lP x := by
    rcases lt_or_eq_of_le (hxP_max p₀ hp₀) with hlt | heq
    · exact hlt
    · exfalso
      have hp₀f : p₀ ∈ f := by
        rw [hlP_eq]
        exact ⟨hp₀, fun z hz => (hxP_max z hz).trans_eq heq.symm⟩
      have hfp : f = P := isExposed_eq_self_of_inter_interior hPf hp₀f hp₀_int
      have h3 : faceDim f = 3 := by
        rw [faceDim, hfp, affineSpan_eq_top_of_interior_nonempty ⟨p₀, hp₀_int⟩,
          AffineSubspace.direction_top, finrank_top, finrank_space]
      omega
  have hlq₀_Q : lQ q₀ < lQ x := by
    rcases lt_or_eq_of_le (hxQ_max q₀ hq₀) with hlt | heq
    · exact hlt
    · exfalso
      have hq₀f : q₀ ∈ f := by
        rw [hlQ_eq]
        exact ⟨hq₀, fun z hz => (hxQ_max z hz).trans_eq heq.symm⟩
      have hfq : f = Q := isExposed_eq_self_of_inter_interior hQf hq₀f hq₀_int
      have h3 : faceDim f = 3 := by
        rw [faceDim, hfq, affineSpan_eq_top_of_interior_nonempty ⟨q₀, hq₀_int⟩,
          AffineSubspace.direction_top, finrank_top, finrank_space]
      omega
  -- Get open half-cone in `P` on `{lP y < lP x}`.
  obtain ⟨δ₁, hδ₁, hconeP⟩ := open_half_cone_subset hP_conv hPf.subset hx lP hspanP hp₀ hlp₀
  -- Rule out `c > 0`: if `c > 0`, `lP q₀ < lP x`, so a point on `(x, q₀)` lies in `interior P ∩ interior Q`.
  have hc_neg : c < 0 := by
    rcases lt_or_gt_of_ne hc_ne with hlt | hgt
    · exact hlt
    · exfalso
      have hlpq₀ : lP q₀ < lP x := by
        have h1 : c * lP q₀ < c * lP x := by simpa [hlQ_eq_c] using hlq₀_Q
        exact lt_of_mul_lt_mul_left h1 hgt.le
      -- Choose small `t ∈ (0, 1)` so `z := (1 - t) • x + t • q₀` is in `ball x δ₁` and `lP z < lP x`.
      have hqx_ne : q₀ - x ≠ 0 := by
        intro h0
        have : q₀ = x := sub_eq_zero.mp h0
        rw [this] at hlpq₀
        exact lt_irrefl _ hlpq₀
      set t : ℝ := min (1 / 2) (δ₁ / (2 * ‖q₀ - x‖))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ₁ (by positivity))
      have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      set z : Space := (1 - t) • x + t • q₀
      have hz_ball : z ∈ Metric.ball x δ₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : z - x = t • (q₀ - x) := by dsimp only [z]; module
        rw [this, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hle : t ≤ δ₁ / (2 * ‖q₀ - x‖) := min_le_right _ _
        have hnorm_pos : 0 < ‖q₀ - x‖ := norm_pos_iff.mpr hqx_ne
        calc t * ‖q₀ - x‖ ≤ (δ₁ / (2 * ‖q₀ - x‖)) * ‖q₀ - x‖ :=
              mul_le_mul_of_nonneg_right hle hnorm_pos.le
          _ = δ₁ / 2 := by field_simp
          _ < δ₁ := half_lt_self hδ₁
      have hz_lt : lP z < lP x := by
        simp only [z, map_add, map_smul, smul_eq_mul]
        nlinarith
      -- `{y ∈ ball x δ₁ | lP y < lP x}` is open and `⊆ P`, so `z ∈ interior P`.
      have hz_intP : z ∈ interior P := by
        have hopen : IsOpen (Metric.ball x δ₁ ∩ {y | lP y < lP x}) :=
          Metric.isOpen_ball.inter (isOpen_lt lP.continuous continuous_const)
        exact interior_maximal (fun y hy => hconeP y hy.1 hy.2) hopen ⟨hz_ball, hz_lt⟩
      -- Also `z = t • q₀ + (1 - t) • x ∈ interior Q` since `q₀ ∈ interior Q`, `x ∈ Q`.
      have hz_intQ : z ∈ interior Q := by
        open scoped Pointwise in
        have hmem : t • q₀ + (1 - t) • x ∈ t • interior Q + (1 - t) • Q :=
          Set.add_mem_add (Set.smul_mem_smul_set hq₀_int) (Set.smul_mem_smul_set (hQf.subset hxf))
        open scoped Pointwise in
        have hsub := hQ_conv.combo_interior_self_subset_interior ht_pos (sub_nonneg.mpr ht_lt1.le)
          (by ring)
        simpa [z, add_comm] using hsub hmem
      exact Set.disjoint_left.mp hdisj hz_intP hz_intQ
  -- Now `c < 0`, so `(-lP) q₀ < (-lP) x` (i.e. `lP x < lP q₀`).
  have hlpq₀_gt : (-lP) q₀ < (-lP) x := by
    have h1 : c * lP q₀ < c * lP x := by simpa [hlQ_eq_c] using hlq₀_Q
    have h2 : lP x < lP q₀ := by nlinarith
    simp [h2]
  have hspanNeg : ∀ y : Space, y ∈ affineSpan ℝ f ↔ (-lP) y = (-lP) x := by
    intro y; simp [hspanP y]
  obtain ⟨δ₂, hδ₂, hconeQ⟩ := open_half_cone_subset hQ_conv hQf.subset hx (-lP) hspanNeg hq₀ hlpq₀_gt
  -- Also `x ∈ intrinsicInterior ℝ f` gives `r > 0` with `ball x r ∩ affineSpan ℝ f ⊆ f`.
  obtain ⟨⟨x', hx'A⟩, hx'_int, hx_eq⟩ := mem_intrinsicInterior.mp hx
  dsimp only at hx_eq
  subst hx_eq
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior (⟨x', hx'A⟩ : affineSpan ℝ f) hx'_int
  -- Combine `δ := min (min δ₁ δ₂) r > 0`: every `y ∈ ball x' δ` lies in `P ∪ Q`.
  set δ : ℝ := min (min δ₁ δ₂) r
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hr
  have hball_sub : Metric.ball x' δ ⊆ P ∪ Q := by
    intro y hy
    have hy1 : y ∈ Metric.ball x' δ₁ :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy
    have hy2 : y ∈ Metric.ball x' δ₂ :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hy
    have hyr : y ∈ Metric.ball x' r := Metric.ball_subset_ball (min_le_right _ _) hy
    rcases lt_trichotomy (lP y) (lP x') with hlt | heq | hgt
    · exact Or.inl (hconeP y hy1 hlt)
    · have hyA : y ∈ affineSpan ℝ f := (hspanP y).mpr heq
      have hy_ballA : (⟨y, hyA⟩ : affineSpan ℝ f) ∈ Metric.ball (⟨x', hx'A⟩ : affineSpan ℝ f) r := by
        simpa [Subtype.dist_eq] using hyr
      exact Or.inl (hPf.subset (interior_subset (s := ((↑) ⁻¹' f : Set (affineSpan ℝ f))) (hr_ball hy_ballA)))
    · exact Or.inr (hconeQ y hy2 (by simp [hgt]))
  exact interior_maximal hball_sub Metric.isOpen_ball (Metric.mem_ball_self hδ)

/-- **Part (c) Main Theorem**:
A nonempty finite facet-closed set `S ⊆ tiles` cannot exist in a face-to-face dodecahedral
tiling of `ℝ³`. -/
theorem no_finite_facet_closed_subtiling {tiles : Set (Set Space)}
    (hDod : ∀ P ∈ tiles, IsDodecahedral P)
    (hTile : IsFaceToFaceTiling tiles)
    (hFacesFin : ∀ P ∈ tiles, {F : Set Space | IsExposed ℝ P F}.Finite)
    (hFacetShare : ∀ P ∈ tiles, ∀ f : Set Space, IsExposed ℝ P f → faceDim f = 2 →
      ∃ Q ∈ tiles, Q ≠ P ∧ f ⊆ Q ∧ IsExposed ℝ Q f)
    (S : Finset (Set Space))
    (hS_ne : S.Nonempty)
    (hS_sub : ∀ P ∈ S, P ∈ tiles)
    (hS_closed : ∀ P ∈ S, ∀ f : Set Space, IsExposed ℝ P f → faceDim f = 2 →
      ∀ Q ∈ tiles, Q ≠ P → f ⊆ Q → Q ∈ S) :
    False := by
  classical
  -- `U := ⋃ P ∈ S, P` is compact (finite union of compact convex hulls), hence closed and bounded.
  let U : Set Space := ⋃ P ∈ S, P
  have hU_compact : IsCompact U := by
    refine S.isCompact_biUnion fun P hP => ?_
    obtain ⟨V, hV⟩ := (hDod P (hS_sub P hP)).2.1
    rw [hV]
    exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) V.finite_toSet
  have hU_closed : IsClosed U := hU_compact.isClosed
  -- Collect all affine spans of exposed faces of dim ≤ 1 of all tiles `P ∈ S` into a `Finset`.
  let lowFaces (P : Set Space) : Set (Set Space) :=
    {F : Set Space | IsExposed ℝ P F ∧ faceDim F ≤ 1}
  have hlow_fin : ∀ P ∈ S, (lowFaces P).Finite := fun P hP =>
    (hFacesFin P (hS_sub P hP)).subset (fun _ hF => hF.1)
  let L : Finset (AffineSubspace ℝ Space) :=
    S.biUnion fun P =>
      if hP : P ∈ S then ((hlow_fin P hP).toFinset).image (affineSpan ℝ) else ∅
  have hL_dim : ∀ A ∈ L, Module.finrank ℝ A.direction ≤ 1 := by
    intro A hA
    rcases Finset.mem_biUnion.mp hA with ⟨P, hPS, hAP⟩
    rw [dif_pos hPS] at hAP
    rcases Finset.mem_image.mp hAP with ⟨F, hF, rfl⟩
    exact ((Set.Finite.mem_toFinset _).mp hF).2
  have hL_proper : ∀ A ∈ L, A ≠ ⊤ := by
    intro A hA htop
    have hle := hL_dim A hA
    rw [htop, AffineSubspace.direction_top, finrank_top, finrank_space] at hle
    omega
  let E : Set Space := ⋃ A ∈ L, (A : Set Space)
  -- Key: `Eᶜ` is preconnected.
  have hEc_conn : IsPreconnected Eᶜ := compl_finite_lines_isPreconnected L hL_dim
  -- Every `x ∈ U ∩ Eᶜ` lies in `interior U`.
  have hU_open_on_Ec : U ∩ Eᶜ ⊆ interior U := by
    intro x ⟨hxU, hxEc⟩
    rcases mem_iUnion₂.mp hxU with ⟨P, hPS, hxP⟩
    have hPt : P ∈ tiles := hS_sub P hPS
    obtain ⟨d, hd_le, _, hface⟩ := hTile.2.2 x
    obtain ⟨F, hF_exp, hxF_int, hF_dim⟩ := hface P hPt hxP
    have hxF : x ∈ F := intrinsicInterior_subset hxF_int
    -- `d` cannot be `≤ 1`, otherwise `x ∈ F ⊆ affineSpan ℝ F ⊆ E`.
    have hd_gt1 : 1 < d := by
      by_contra hle
      push Not at hle
      apply hxEc
      have hF_low : F ∈ lowFaces P := ⟨hF_exp, by rw [faceDim, hF_dim]; exact hle⟩
      have hA_L : affineSpan ℝ F ∈ L := by
        refine Finset.mem_biUnion.mpr ⟨P, hPS, ?_⟩
        rw [dif_pos hPS]
        exact Finset.mem_image.mpr ⟨F, (Set.Finite.mem_toFinset _).mpr hF_low, rfl⟩
      exact mem_iUnion₂.mpr ⟨affineSpan ℝ F, hA_L, subset_affineSpan ℝ F hxF⟩
    -- So `d = 2` or `d = 3`.
    have hd23 : d = 2 ∨ d = 3 := by omega
    rcases hd23 with rfl | rfl
    · -- `d = 2`: `F` is a facet of `P`; by facet-sharing and facet-closure, `Q ∈ S`,
      -- and `facet_gluing_interior` gives `x ∈ interior (P ∪ Q) ⊆ interior U`.
      obtain ⟨Q, hQt, hne, hFQ, hQF_exp⟩ := hFacetShare P hPt F hF_exp hF_dim
      have hQS : Q ∈ S := hS_closed P hPS F hF_exp hF_dim Q hQt hne hFQ
      have hP_conv : Convex ℝ P := by
        obtain ⟨V, hV⟩ := (hDod P hPt).2.1; rw [hV]; exact convex_convexHull ℝ _
      have hQ_conv : Convex ℝ Q := by
        obtain ⟨V, hV⟩ := (hDod Q hQt).2.1; rw [hV]; exact convex_convexHull ℝ _
      have hx_intPQ : x ∈ interior (P ∪ Q) :=
        facet_gluing_interior hP_conv hQ_conv (hDod P hPt).1 (hDod Q hQt).1
          (disjoint_interior_of_ne hDod hTile hPt hQt hne.symm)
          hF_exp hQF_exp hF_dim hxF_int
      have hPQ_sub : P ∪ Q ⊆ U :=
        Set.union_subset (Set.subset_biUnion_of_mem (u := fun R => R) hPS)
          (Set.subset_biUnion_of_mem (u := fun R => R) hQS)
      exact interior_mono hPQ_sub hx_intPQ
    · -- `d = 3`: `affineSpan ℝ F = ⊤`, so `x ∈ intrinsicInterior ℝ F ⊆ interior P ⊆ interior U`.
      have htop : affineSpan ℝ F = ⊤ := by
        have hdir : (affineSpan ℝ F).direction = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [hF_dim, finrank_space])
        rw [eq_top_iff]
        intro y _
        have hxA : x ∈ affineSpan ℝ F := subset_affineSpan ℝ F hxF
        have hv : y -ᵥ x ∈ (affineSpan ℝ F).direction := by rw [hdir]; trivial
        have := AffineSubspace.vadd_mem_of_mem_direction hv hxA
        simpa [vadd_eq_add, vsub_eq_sub] using this
      obtain ⟨⟨x', hx'A⟩, hx'_int, hx_eq⟩ := mem_intrinsicInterior.mp hxF_int
      dsimp only at hx_eq
      subst hx_eq
      obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior (⟨x', hx'A⟩ : affineSpan ℝ F) hx'_int
      have hball_F : Metric.ball x' r ⊆ F := by
        intro y hy
        have hyA : y ∈ affineSpan ℝ F := by rw [htop]; trivial
        have hy_ball : (⟨y, hyA⟩ : affineSpan ℝ F) ∈ Metric.ball (⟨x', hx'A⟩ : affineSpan ℝ F) r := by
          simpa [Subtype.dist_eq] using hy
        exact interior_subset (s := ((↑) ⁻¹' F : Set (affineSpan ℝ F))) (hr_ball hy_ball)
      have hball_U : Metric.ball x' r ⊆ U :=
        hball_F.trans (hF_exp.subset.trans (Set.subset_biUnion_of_mem (u := fun R => R) hPS))
      exact interior_maximal hball_U Metric.isOpen_ball (Metric.mem_ball_self hr)
  -- `U ∩ Eᶜ` is nonempty (pick `P ∈ S`; `interior P` is nonempty open, hence not `⊆ E`).
  have hU_Ec_ne : (Eᶜ ∩ interior U).Nonempty := by
    obtain ⟨P, hPS⟩ := hS_ne
    have hnot := open_not_subset_finite_proper_affine isOpen_interior (hDod P (hS_sub P hPS)).1
      L hL_proper
    obtain ⟨x, hxP, hxE⟩ := Set.not_subset.mp hnot
    exact ⟨x, hxE, interior_mono (Set.subset_biUnion_of_mem (u := fun R => R) hPS) hxP⟩
  -- `Uᶜ ∩ Eᶜ` is nonempty (since `U` is compact/bounded, `(closedBall 0 R)ᶜ` is nonempty open, not `⊆ E`).
  have hUc_Ec_ne : (Eᶜ ∩ Uᶜ).Nonempty := by
    obtain ⟨R, hUR⟩ := hU_compact.isBounded.subset_closedBall (0 : Space)
    have hopen : IsOpen (Metric.closedBall (0 : Space) R)ᶜ := Metric.isClosed_closedBall.isOpen_compl
    have hne : ((Metric.closedBall (0 : Space) R)ᶜ).Nonempty := by
      let z : Space := WithLp.toLp 2 ![max R 0 + 1, 0, 0]
      refine ⟨z, ?_⟩
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right]
      have hz_norm : ‖z‖ = max R 0 + 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [z, Fin.sum_univ_three]
        rw [Real.sqrt_sq (by positivity)]
      rw [hz_norm]
      linarith [le_max_left R 0]
    have hnot := open_not_subset_finite_proper_affine hopen hne L hL_proper
    obtain ⟨z, hz_out, hzE⟩ := Set.not_subset.mp hnot
    exact ⟨z, hzE, fun hzU => hz_out (hUR hzU)⟩
  -- Contradict `IsPreconnected Eᶜ` using the two open sets `interior U` and `Uᶜ`.
  have hcov : Eᶜ ⊆ interior U ∪ Uᶜ := by
    intro x hxEc
    by_cases hxU : x ∈ U
    · exact Or.inl (hU_open_on_Ec ⟨hxU, hxEc⟩)
    · exact Or.inr hxU
  have hmeet := hEc_conn (interior U) Uᶜ isOpen_interior hU_closed.isOpen_compl
    hcov hU_Ec_ne hUc_Ec_ne
  obtain ⟨x, _, hx_intU, hx_nU⟩ := hmeet
  exact hx_nU (interior_subset hx_intU)

/-! ## Main Theorem -/

theorem solution_main :
    ¬ ∃ tiles : Set (Set Space),
      (∀ P ∈ tiles, IsDodecahedral P) ∧ IsFaceToFaceTiling tiles := by
  rintro ⟨tiles, hDod, hTile⟩
  obtain ⟨A⟩ := flag_action_of_tiling hDod hTile
  obtain ⟨S, hS_ne, hS_sub, hS_closed⟩ := finite_facet_closed_set_of_flag_action A
  have hFacesFin : ∀ P ∈ tiles, {F : Set Space | IsExposed ℝ P F}.Finite :=
    (dodecahedron_flag_structure hDod).1
  have hFacetShare : ∀ P ∈ tiles, ∀ f : Set Space, IsExposed ℝ P f → faceDim f = 2 →
      ∃ Q ∈ tiles, Q ≠ P ∧ f ⊆ Q ∧ IsExposed ℝ Q f := by
    intro P hP f hf hf_dim
    have hA4 := facet_shared_unique hDod hTile hP hf hf_dim
    obtain ⟨Q, hQ, hne, hfQ⟩ := hA4.1.exists
    exact ⟨Q, hQ, hne, hfQ, (hA4.2 Q hQ hne hfQ).2⟩
  exact no_finite_facet_closed_subtiling hDod hTile hFacesFin hFacetShare
    S hS_ne hS_sub hS_closed

end OMA.P_mo_475104

theorem OMA.solution : type_of% @OMA.S_mo_475104.main :=
  OMA.P_mo_475104.solution_main
