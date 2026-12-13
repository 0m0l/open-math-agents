import OMAStatements.S_mo_494950
import Mathlib

open OMA.S_mo_494950
open Set MeasureTheory
open scoped BigOperators

namespace Mo494950Proof

/-! ### Section 1: Coordinates and Euclidean distances -/

private noncomputable def mkPlane (u v : ℝ) : Plane :=
  WithLp.toLp 2 ![u, v]

private noncomputable def mkSpace (x y z : ℝ) : Space :=
  WithLp.toLp 2 ![x, y, z]

@[simp] private lemma mkPlane_zero (u v : ℝ) : mkPlane u v 0 = u := rfl
@[simp] private lemma mkPlane_one (u v : ℝ) : mkPlane u v 1 = v := rfl
@[simp] private lemma mkSpace_zero (x y z : ℝ) : mkSpace x y z 0 = x := rfl
@[simp] private lemma mkSpace_one (x y z : ℝ) : mkSpace x y z 1 = y := rfl
@[simp] private lemma mkSpace_two (x y z : ℝ) : mkSpace x y z 2 = z := rfl

private lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> assumption

private lemma space_ext {x y : Space} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i; fin_cases i <;> assumption

private lemma dist_plane_sq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma dist_space_sq (x y : Space) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

private lemma dist_eq_of_sq {p q : Plane} {x y : Space}
    (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 =
         (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) :
    dist x y = dist p q := by
  have hsq : dist x y ^ 2 = dist p q ^ 2 := by
    rw [dist_space_sq, dist_plane_sq, h]
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := p) (y := q)]

private lemma dist_plane_eq_of_sq {p q r s : Plane}
    (h : (r 0 - s 0) ^ 2 + (r 1 - s 1) ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) :
    dist r s = dist p q := by
  have hsq : dist r s ^ 2 = dist p q ^ 2 := by
    rw [dist_plane_sq, dist_plane_sq, h]
  nlinarith [dist_nonneg (x := r) (y := s), dist_nonneg (x := p) (y := q)]

/-! ### Section 2: Rectangles and volumes in Plane -/

private def rect (a b c d : ℝ) : Set Plane :=
  {p | a ≤ p 0 ∧ p 0 ≤ b ∧ c ≤ p 1 ∧ p 1 ≤ d}

private lemma continuous_plane_coord (i : Fin 2) : Continuous (fun p : Plane => p i) :=
  (EuclideanSpace.proj i).continuous

private lemma continuous_space_coord (i : Fin 3) : Continuous (fun x : Space => x i) :=
  (EuclideanSpace.proj i).continuous

private lemma isClosed_le_plane (f g : Plane → ℝ) (hf : Continuous f) (hg : Continuous g) :
    IsClosed {p : Plane | f p ≤ g p} :=
  isClosed_le hf hg

private lemma rect_isClosed (a b c d : ℝ) : IsClosed (rect a b c d) := by
  have h1 : IsClosed {p : Plane | a ≤ p 0} := isClosed_le continuous_const (continuous_plane_coord 0)
  have h2 : IsClosed {p : Plane | p 0 ≤ b} := isClosed_le (continuous_plane_coord 0) continuous_const
  have h3 : IsClosed {p : Plane | c ≤ p 1} := isClosed_le continuous_const (continuous_plane_coord 1)
  have h4 : IsClosed {p : Plane | p 1 ≤ d} := isClosed_le (continuous_plane_coord 1) continuous_const
  simpa [rect, Set.ofPred_and] using (h1.inter (h2.inter (h3.inter h4)))

private lemma rect_convex (a b c d : ℝ) : Convex ℝ (rect a b c d) := by
  intro p hp q hq t₁ t₂ ht₁ ht₂ ht
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩
  rcases hq with ⟨hq1, hq2, hq3, hq4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · calc a = t₁ * a + t₂ * a := by linear_combination -a * ht
      _ ≤ t₁ * p 0 + t₂ * q 0 := add_le_add (mul_le_mul_of_nonneg_left hp1 ht₁) (mul_le_mul_of_nonneg_left hq1 ht₂)
  · calc t₁ * p 0 + t₂ * q 0 ≤ t₁ * b + t₂ * b :=
          add_le_add (mul_le_mul_of_nonneg_left hp2 ht₁) (mul_le_mul_of_nonneg_left hq2 ht₂)
      _ = b := by linear_combination b * ht
  · calc c = t₁ * c + t₂ * c := by linear_combination -c * ht
      _ ≤ t₁ * p 1 + t₂ * q 1 := add_le_add (mul_le_mul_of_nonneg_left hp3 ht₁) (mul_le_mul_of_nonneg_left hq3 ht₂)
  · calc t₁ * p 1 + t₂ * q 1 ≤ t₁ * d + t₂ * d :=
          add_le_add (mul_le_mul_of_nonneg_left hp4 ht₁) (mul_le_mul_of_nonneg_left hq4 ht₂)
      _ = d := by linear_combination d * ht

private lemma rect_isCompact (a b c d : ℝ) : IsCompact (rect a b c d) := by
  have hpre : rect a b c d =
      (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' (Set.univ.pi ![Icc a b, Icc c d]) := by
    ext p
    simp [rect, Fin.forall_fin_two]; tauto
  rw [hpre]
  have hcomp : IsCompact (Set.univ.pi ![Icc a b, Icc c d]) := by
    apply isCompact_univ_pi
    intro i; fin_cases i <;> exact isCompact_Icc
  exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.mpr hcomp

private lemma rect_interior_nonempty {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    (interior (rect a b c d)).Nonempty := by
  let U : Set Plane := {p | a < p 0 ∧ p 0 < b ∧ c < p 1 ∧ p 1 < d}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {p : Plane | a < p 0} := isOpen_lt continuous_const (continuous_plane_coord 0)
    have h2 : IsOpen {p : Plane | p 0 < b} := isOpen_lt (continuous_plane_coord 0) continuous_const
    have h3 : IsOpen {p : Plane | c < p 1} := isOpen_lt continuous_const (continuous_plane_coord 1)
    have h4 : IsOpen {p : Plane | p 1 < d} := isOpen_lt (continuous_plane_coord 1) continuous_const
    simpa [U, setOf_and] using (h1.inter (h2.inter (h3.inter h4)))
  have hU_sub : U ⊆ rect a b c d := by
    intro p ⟨h1, h2, h3, h4⟩
    exact ⟨h1.le, h2.le, h3.le, h4.le⟩
  refine ⟨mkPlane ((a + b) / 2) ((c + d) / 2), ?_⟩
  apply interior_mono hU_sub
  rw [hU_open.interior_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

private lemma rect_volume {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (MeasureTheory.volume (rect a b c d)).toReal = (b - a) * (d - c) := by
  have hpre : rect a b c d =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (Set.univ.pi ![Icc a b, Icc c d]) := by
    ext p
    simp [rect, Fin.forall_fin_two]; tauto
  rw [hpre]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  rw [hmp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding]
  rw [MeasureTheory.volume_pi_pi]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

private def openUnitSq : Set Plane :=
  {p | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1}

private lemma openUnitSq_volume : MeasureTheory.volume openUnitSq = 1 := by
  have hpre : openUnitSq =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (Set.univ.pi fun i : Fin 2 => Ioo (0 : ℝ) 1) := by
    ext p
    simp [openUnitSq, Fin.forall_fin_two]; tauto
  rw [hpre]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  rw [hmp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding]
  rw [Real.volume_pi_Ioo]
  simp

/-! ### Section 3: Fold combinators -/

private lemma continuousOn_of_isometryOn {C : Set Plane} {g : Plane → Space}
    (hiso : ∀ x ∈ C, ∀ y ∈ C, dist (g x) (g y) = dist x y) :
    ContinuousOn g C := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  exact ⟨ε, hε, fun y hy hxy => by rw [hiso y hy x hx]; exact hxy⟩

private lemma continuousOn_biUnion_finset_of_isClosed {ι : Type*} (s : Finset ι)
    (P : ι → Set Plane) (g : Plane → Space)
    (hclosed : ∀ i ∈ s, IsClosed (P i))
    (hcont : ∀ i ∈ s, ContinuousOn g (P i)) :
    ContinuousOn g (⋃ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    have hcl_a : IsClosed (P a) := hclosed a (Finset.mem_insert_self a s)
    have hcl_s : IsClosed (⋃ i ∈ s, P i) :=
      s.finite_toSet.isClosed_biUnion (fun i hi => hclosed i (Finset.mem_insert_of_mem hi))
    have hca : ContinuousOn g (P a) := hcont a (Finset.mem_insert_self a s)
    have hcs : ContinuousOn g (⋃ i ∈ s, P i) :=
      ih (fun i hi => hclosed i (Finset.mem_insert_of_mem hi))
         (fun i hi => hcont i (Finset.mem_insert_of_mem hi))
    exact hca.union_of_isClosed hcs hcl_a hcl_s

private lemma fold_of_closed_convex_cover {S : Set Plane} {g : Plane → Space}
    (panels : Finset (Set Plane))
    (hcov : S = ⋃ C ∈ panels, C)
    (hclosed : ∀ C ∈ panels, IsClosed C)
    (hconv : ∀ C ∈ panels, Convex ℝ C)
    (hiso : ∀ C ∈ panels, ∀ x ∈ C, ∀ y ∈ C, dist (g x) (g y) = dist x y) :
    Fold S g := by
  refine ⟨?_, panels, hcov, fun C hC => ⟨hclosed C hC, hconv C hC, hiso C hC⟩⟩
  rw [hcov]
  exact continuousOn_biUnion_finset_of_isClosed panels id g hclosed
    (fun C hC => continuousOn_of_isometryOn (hiso C hC))

private lemma fold_mono {S T : Set Plane} {g : Plane → Space}
    (hf : Fold S g) (hTS : T ⊆ S) (hTcl : IsClosed T) (hTcv : Convex ℝ T) :
    Fold T g := by
  classical
  rcases hf with ⟨_, panels, hcov, hp⟩
  refine fold_of_closed_convex_cover (panels.image (fun C => C ∩ T)) ?_ ?_ ?_ ?_
  · ext x
    simp only [Finset.mem_image, mem_iUnion, exists_prop]
    constructor
    · intro hx
      have hxS : x ∈ S := hTS hx
      rw [hcov] at hxS
      rcases mem_iUnion₂.mp hxS with ⟨C, hC, hxC⟩
      exact ⟨C ∩ T, ⟨C, hC, rfl⟩, hxC, hx⟩
    · rintro ⟨_, ⟨C, -, rfl⟩, -, hxT⟩
      exact hxT
  · intro D hD
    rcases Finset.mem_image.mp hD with ⟨C, hC, rfl⟩
    exact (hp C hC).1.inter hTcl
  · intro D hD
    rcases Finset.mem_image.mp hD with ⟨C, hC, rfl⟩
    exact (hp C hC).2.1.inter hTcv
  · intro D hD x hx y hy
    rcases Finset.mem_image.mp hD with ⟨C, hC, rfl⟩
    exact (hp C hC).2.2 x hx.1 y hy.1

private lemma fold_union_of_closed {A B : Set Plane} {g : Plane → Space}
    (hA : Fold A g) (hB : Fold B g) (hAcl : IsClosed A) (hBcl : IsClosed B) :
    Fold (A ∪ B) g := by
  classical
  rcases hA with ⟨hcA, pA, hcovA, hpA⟩
  rcases hB with ⟨hcB, pB, hcovB, hpB⟩
  refine ⟨hcA.union_of_isClosed hcB hAcl hBcl, pA ∪ pB, ?_, ?_⟩
  · ext x
    simp only [mem_union, Finset.mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro (hx | hx)
      · rw [hcovA] at hx; rcases mem_iUnion₂.mp hx with ⟨C, hC, hxC⟩; exact ⟨C, Or.inl hC, hxC⟩
      · rw [hcovB] at hx; rcases mem_iUnion₂.mp hx with ⟨C, hC, hxC⟩; exact ⟨C, Or.inr hC, hxC⟩
    · rintro ⟨C, hC | hC, hxC⟩
      · left; rw [hcovA]; exact mem_iUnion₂.mpr ⟨C, hC, hxC⟩
      · right; rw [hcovB]; exact mem_iUnion₂.mpr ⟨C, hC, hxC⟩
  · intro C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · exact hpA C hC
    · exact hpB C hC

private structure PlaneIso where
  toFun : Plane → Plane
  dist_eq : ∀ p q, dist (toFun p) (toFun q) = dist p q
  affine : ∀ (a b : ℝ), a + b = 1 → ∀ p q, toFun (a • p + b • q) = a • toFun p + b • toFun q

private lemma PlaneIso.continuous (φ : PlaneIso) : Continuous φ.toFun :=
  (Isometry.of_dist_eq φ.dist_eq).continuous

private lemma PlaneIso.convex_preimage (φ : PlaneIso) {C : Set Plane} (hC : Convex ℝ C) :
    Convex ℝ (φ.toFun ⁻¹' C) := by
  intro p hp q hq a b ha hb hab
  show φ.toFun (a • p + b • q) ∈ C
  rw [φ.affine a b hab p q]
  exact hC hp hq ha hb hab

private lemma fold_comp_planeIso {S T : Set Plane} {g : Plane → Space} (φ : PlaneIso)
    (hT : Fold T g) (hScl : IsClosed S) (hScv : Convex ℝ S) (hmap : ∀ p ∈ S, φ.toFun p ∈ T) :
    Fold S (g ∘ φ.toFun) := by
  classical
  rcases hT with ⟨_, panels, hcov, hp⟩
  refine fold_of_closed_convex_cover (panels.image (fun C => S ∩ φ.toFun ⁻¹' C)) ?_ ?_ ?_ ?_
  · ext x
    simp only [Finset.mem_image, mem_iUnion, exists_prop]
    constructor
    · intro hx
      have hφx : φ.toFun x ∈ T := hmap x hx
      rw [hcov] at hφx
      rcases mem_iUnion₂.mp hφx with ⟨C, hC, hxC⟩
      exact ⟨S ∩ φ.toFun ⁻¹' C, ⟨C, hC, rfl⟩, hx, hxC⟩
    · rintro ⟨_, ⟨C, -, rfl⟩, hxS, -⟩
      exact hxS
  · intro D hD
    rcases Finset.mem_image.mp hD with ⟨C, hC, rfl⟩
    exact hScl.inter ((hp C hC).1.preimage φ.continuous)
  · intro D hD
    rcases Finset.mem_image.mp hD with ⟨C, hC, rfl⟩
    exact hScv.inter (φ.convex_preimage (hp C hC).2.1)
  · intro D hD x hx y hy
    rcases Finset.mem_image.mp hD with ⟨C, hC, rfl⟩
    exact ((hp C hC).2.2 (φ.toFun x) hx.2 (φ.toFun y) hy.2).trans (φ.dist_eq x y)

private noncomputable def affineIso (s0 s1 : ℝ) (swap : Bool) (dx dy : ℝ)
    (hs0 : s0 ^ 2 = 1) (hs1 : s1 ^ 2 = 1) : PlaneIso where
  toFun p :=
    if swap then mkPlane (s0 * p 1 + dx) (s1 * p 0 + dy)
    else mkPlane (s0 * p 0 + dx) (s1 * p 1 + dy)
  dist_eq p q := by
    apply dist_plane_eq_of_sq
    cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte, mkPlane_zero, mkPlane_one]
    · have : (s0 * p 0 + dx - (s0 * q 0 + dx)) ^ 2 + (s1 * p 1 + dy - (s1 * q 1 + dy)) ^ 2 =
          s0 ^ 2 * (p 0 - q 0) ^ 2 + s1 ^ 2 * (p 1 - q 1) ^ 2 := by ring
      rw [this, hs0, hs1]; ring
    · have : (s0 * p 1 + dx - (s0 * q 1 + dx)) ^ 2 + (s1 * p 0 + dy - (s1 * q 0 + dy)) ^ 2 =
          s0 ^ 2 * (p 1 - q 1) ^ 2 + s1 ^ 2 * (p 0 - q 0) ^ 2 := by ring
      rw [this, hs0, hs1]; ring
  affine a b hab p q := by
    cases swap <;> apply plane_ext <;>
      simp only [Bool.false_eq_true, ↓reduceIte, mkPlane_zero, mkPlane_one,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · linear_combination -dx * hab
    · linear_combination -dy * hab
    · linear_combination -dx * hab
    · linear_combination -dy * hab

private noncomputable def transIso (dx dy : ℝ) : PlaneIso :=
  affineIso 1 1 false dx dy (by norm_num) (by norm_num)

private noncomputable def swapTransIso (dx dy : ℝ) : PlaneIso :=
  affineIso 1 1 true dx dy (by norm_num) (by norm_num)

/-! ### Section 4: Lower bound `6 / n ≤ a` for all `a ∈ feasible n` -/

private lemma line_affineSubspace_ne_top (q w : Plane) :
    AffineSubspace.mk' q (Submodule.span ℝ {w}) ≠ ⊤ := by
  intro htop
  have hdir : (AffineSubspace.mk' q (Submodule.span ℝ {w})).direction = ⊤ := by
    rw [htop, AffineSubspace.direction_top]
  rw [AffineSubspace.direction_mk'] at hdir
  by_cases hw : w = 0
  · have hmem : mkPlane 1 0 ∈ Submodule.span ℝ ({w} : Set Plane) := by rw [hdir]; trivial
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have h0 := congrArg (fun p : Plane => p 0) hc
    simp [hw] at h0
  · have hmem : mkPlane (-w 1) (w 0) ∈ Submodule.span ℝ ({w} : Set Plane) := by rw [hdir]; trivial
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have h0 := congrArg (fun p : Plane => p 0) hc
    have h1 := congrArg (fun p : Plane => p 1) hc
    simp only [PiLp.smul_apply, smul_eq_mul, mkPlane_zero, mkPlane_one] at h0 h1
    have hsq : w 0 ^ 2 + w 1 ^ 2 = 0 := by linear_combination w 1 * h0 - w 0 * h1
    have hw0 : w 0 = 0 := by nlinarith
    have hw1 : w 1 = 0 := by nlinarith
    exact hw (plane_ext (by simpa using hw0) (by simpa using hw1))

set_option maxHeartbeats 800000 in
private lemma volume_image_le_of_isometryOn {E : Set Plane} {h : Plane → Plane}
    (hh : ∀ x ∈ E, ∀ y ∈ E, dist (h x) (h y) = dist x y) :
    MeasureTheory.volume (h '' E) ≤ MeasureTheory.volume E := by
  by_cases hE0 : E = ∅
  · simp [hE0]
  obtain ⟨p₀, hp₀⟩ := Set.nonempty_iff_ne_empty.mpr hE0
  by_cases hE1 : ∀ x ∈ E, x = p₀
  · have hsub : h '' E ⊆ {h p₀} := by
      rintro _ ⟨x, hx, rfl⟩; simp [hE1 x hx]
    calc MeasureTheory.volume (h '' E)
        ≤ MeasureTheory.volume ({h p₀} : Set Plane) := measure_mono hsub
      _ = 0 := measure_singleton _
      _ ≤ MeasureTheory.volume E := bot_le
  push_neg at hE1
  obtain ⟨p₁, hp₁, hp₁_ne⟩ := hE1
  set v₁ : Plane := p₁ - p₀
  set w₁ : Plane := h p₁ - h p₀
  have hv₁_sq : v₁ 0 ^ 2 + v₁ 1 ^ 2 = dist p₁ p₀ ^ 2 := by
    rw [dist_plane_sq]; simp [v₁]
  have hw₁_sq : w₁ 0 ^ 2 + w₁ 1 ^ 2 = v₁ 0 ^ 2 + v₁ 1 ^ 2 := by
    have h1 := hh p₁ hp₁ p₀ hp₀
    have h2 : dist (h p₁) (h p₀) ^ 2 = dist p₁ p₀ ^ 2 := by rw [h1]
    rw [dist_plane_sq, dist_plane_sq] at h2
    simpa [v₁, w₁] using h2
  by_cases hcol : ∀ x ∈ E, ∃ t : ℝ, x - p₀ = t • v₁
  · -- E lies in a 1D line, so h '' E lies in the 1D line through h p₀ with direction w₁
    have hsub : h '' E ⊆ (AffineSubspace.mk' (h p₀) (Submodule.span ℝ {w₁}) : Set Plane) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨t, ht⟩ := hcol x hx
      have hx0 : (h x 0 - h p₀ 0) ^ 2 + (h x 1 - h p₀ 1) ^ 2 =
          t ^ 2 * (v₁ 0 ^ 2 + v₁ 1 ^ 2) := by
        have h1 : dist (h x) (h p₀) ^ 2 = dist x p₀ ^ 2 := by rw [hh x hx p₀ hp₀]
        rw [dist_plane_sq, dist_plane_sq] at h1
        have ht0 : x 0 - p₀ 0 = t * v₁ 0 := by
          simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using congrFun (congrArg WithLp.ofLp ht) 0
        have ht1 : x 1 - p₀ 1 = t * v₁ 1 := by
          simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using congrFun (congrArg WithLp.ofLp ht) 1
        rw [h1, ht0, ht1]; ring
      have hx1 : (h x 0 - h p₁ 0) ^ 2 + (h x 1 - h p₁ 1) ^ 2 =
          (t - 1) ^ 2 * (v₁ 0 ^ 2 + v₁ 1 ^ 2) := by
        have h1 : dist (h x) (h p₁) ^ 2 = dist x p₁ ^ 2 := by rw [hh x hx p₁ hp₁]
        rw [dist_plane_sq, dist_plane_sq] at h1
        have ht0 : x 0 - p₀ 0 = t * v₁ 0 := by
          simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using congrFun (congrArg WithLp.ofLp ht) 0
        have ht1 : x 1 - p₀ 1 = t * v₁ 1 := by
          simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using congrFun (congrArg WithLp.ofLp ht) 1
        have hd0 : x 0 - p₁ 0 = (t - 1) * v₁ 0 := by simp [v₁] at ht0 ⊢; linarith
        have hd1 : x 1 - p₁ 1 = (t - 1) * v₁ 1 := by simp [v₁] at ht1 ⊢; linarith
        rw [h1, hd0, hd1]; ring
      have hdiff_sq : ((h x 0 - h p₀ 0) - t * w₁ 0) ^ 2 +
          ((h x 1 - h p₀ 1) - t * w₁ 1) ^ 2 = 0 := by
        have hw10 : h p₁ 0 = h p₀ 0 + w₁ 0 := by simp [w₁]
        have hw11 : h p₁ 1 = h p₀ 1 + w₁ 1 := by simp [w₁]
        rw [hw10, hw11] at hx1
        nlinarith [hx0, hx1, hw₁_sq]
      have h0 : h x 0 - h p₀ 0 = t * w₁ 0 := by nlinarith
      have h1 : h x 1 - h p₀ 1 = t * w₁ 1 := by nlinarith
      have hvec : h x -ᵥ h p₀ = t • w₁ := by
        apply plane_ext <;> simp [vsub_eq_sub, h0, h1]
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', hvec]
      exact Submodule.smul_mem _ t (Submodule.subset_span rfl)
    calc MeasureTheory.volume (h '' E)
        ≤ MeasureTheory.volume (AffineSubspace.mk' (h p₀) (Submodule.span ℝ {w₁}) : Set Plane) :=
          measure_mono hsub
      _ = 0 := MeasureTheory.Measure.addHaar_affineSubspace _ _ (line_affineSubspace_ne_top _ _)
      _ ≤ MeasureTheory.volume E := bot_le
  · -- Non-collinear triple p₀, p₁, p₂ ∈ E: h extends to an affine isometry of Plane
    push_neg at hcol
    obtain ⟨p₂, hp₂, hp₂_nc⟩ := hcol
    set v₂ : Plane := p₂ - p₀
    set w₂ : Plane := h p₂ - h p₀
    set D : ℝ := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
    have hD_ne : D ≠ 0 := by
      intro hD
      by_cases hv10 : v₁ 0 = 0
      · have hv11 : v₁ 1 ≠ 0 := by
          intro h11
          apply hp₁_ne
          apply plane_ext
          · simp [v₁] at hv10; linarith
          · simp [v₁] at h11; linarith
        have hv20 : v₂ 0 = 0 := by
          have : v₁ 1 * v₂ 0 = 0 := by
            have hD' : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 = 0 := hD
            rw [hv10] at hD'; linarith
          exact (mul_eq_zero.mp this).resolve_left hv11
        apply hp₂_nc (v₂ 1 / v₁ 1)
        apply plane_ext
        · simp [v₂, hv10, hv20]
        · simp only [PiLp.smul_apply, smul_eq_mul]; change v₂ 1 = (v₂ 1 / v₁ 1) * v₁ 1
          field_simp [hv11]
      · apply hp₂_nc (v₂ 0 / v₁ 0)
        apply plane_ext
        · simp only [PiLp.smul_apply, smul_eq_mul]; change v₂ 0 = (v₂ 0 / v₁ 0) * v₁ 0
          field_simp [hv10]
        · simp only [PiLp.smul_apply, smul_eq_mul]; change v₂ 1 = (v₂ 0 / v₁ 0) * v₁ 1
          have : v₁ 0 * v₂ 1 = v₁ 1 * v₂ 0 := by
            have hD' : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 = 0 := hD
            linarith
          field_simp [hv10]; linarith
    have hw₂_sq : w₂ 0 ^ 2 + w₂ 1 ^ 2 = v₂ 0 ^ 2 + v₂ 1 ^ 2 := by
      have h1 : dist (h p₂) (h p₀) ^ 2 = dist p₂ p₀ ^ 2 := by rw [hh p₂ hp₂ p₀ hp₀]
      rw [dist_plane_sq, dist_plane_sq] at h1
      simpa [v₂, w₂] using h1
    have hw12_dot : w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1 = v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1 := by
      have h1 : dist (h p₁) (h p₂) ^ 2 = dist p₁ p₂ ^ 2 := by rw [hh p₁ hp₁ p₂ hp₂]
      rw [dist_plane_sq, dist_plane_sq] at h1
      have hd1 : h p₁ 0 - h p₂ 0 = w₁ 0 - w₂ 0 := by simp [w₁, w₂]
      have hd2 : h p₁ 1 - h p₂ 1 = w₁ 1 - w₂ 1 := by simp [w₁, w₂]
      have hd3 : p₁ 0 - p₂ 0 = v₁ 0 - v₂ 0 := by simp [v₁, v₂]
      have hd4 : p₁ 1 - p₂ 1 = v₁ 1 - v₂ 1 := by simp [v₁, v₂]
      rw [hd1, hd2, hd3, hd4] at h1
      have hexp1 : (w₁ 0 - w₂ 0) ^ 2 + (w₁ 1 - w₂ 1) ^ 2 =
          (w₁ 0 ^ 2 + w₁ 1 ^ 2) + (w₂ 0 ^ 2 + w₂ 1 ^ 2) - 2 * (w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1) := by ring
      have hexp2 : (v₁ 0 - v₂ 0) ^ 2 + (v₁ 1 - v₂ 1) ^ 2 =
          (v₁ 0 ^ 2 + v₁ 1 ^ 2) + (v₂ 0 ^ 2 + v₂ 1 ^ 2) - 2 * (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1) := by ring
      linarith
    let Lfun : Plane → Plane := fun u =>
      let c₁ := (u 0 * v₂ 1 - u 1 * v₂ 0) / D
      let c₂ := (v₁ 0 * u 1 - v₁ 1 * u 0) / D
      c₁ • w₁ + c₂ • w₂
    let Llin : Plane →ₗ[ℝ] Plane :=
      { toFun := Lfun
        map_add' := fun u u' => by
          apply plane_ext <;> simp only [Lfun, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
            field_simp [hD_ne] <;> ring
        map_smul' := fun r u => by
          apply plane_ext <;> simp only [Lfun, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;>
            field_simp [hD_ne] <;> ring }
    have hLnorm : ∀ u : Plane, ‖Llin u‖ = ‖u‖ := by
      intro u
      have hsq : ‖Llin u‖ ^ 2 = ‖u‖ ^ 2 := by
        have hLu_sq : ‖Llin u‖ ^ 2 = (Llin u 0) ^ 2 + (Llin u 1) ^ 2 := by
          simpa using dist_plane_sq (Llin u) 0
        have hu_sq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
          simpa using dist_plane_sq u 0
        rw [hLu_sq, hu_sq]
        set c₁ := (u 0 * v₂ 1 - u 1 * v₂ 0) / D
        set c₂ := (v₁ 0 * u 1 - v₁ 1 * u 0) / D
        have hu0 : u 0 = c₁ * v₁ 0 + c₂ * v₂ 0 := by
          dsimp [c₁, c₂]; field_simp [hD_ne]; dsimp [D]; ring
        have hu1 : u 1 = c₁ * v₁ 1 + c₂ * v₂ 1 := by
          dsimp [c₁, c₂]; field_simp [hD_ne]; dsimp [D]; ring
        have hl0 : Llin u 0 = c₁ * w₁ 0 + c₂ * w₂ 0 := by
          simp [Llin, Lfun, c₁, c₂]
        have hl1 : Llin u 1 = c₁ * w₁ 1 + c₂ * w₂ 1 := by
          simp [Llin, Lfun, c₁, c₂]
        rw [hl0, hl1, hu0, hu1]
        linear_combination c₁ ^ 2 * hw₁_sq + c₂ ^ 2 * hw₂_sq + 2 * c₁ * c₂ * hw12_dot
      nlinarith [norm_nonneg (Llin u), norm_nonneg u]
    let Liso : Plane →ₗᵢ[ℝ] Plane := ⟨Llin, hLnorm⟩
    let Lequiv : Plane ≃ₗᵢ[ℝ] Plane :=
      Liso.toLinearIsometryEquiv (by simp)
    have hagree : ∀ x ∈ E, h x = (h p₀ - Lequiv p₀) + Lequiv x := by
      intro x hx
      set u : Plane := x - p₀
      set w : Plane := h x - h p₀
      have hdot1 : w 0 * w₁ 0 + w 1 * w₁ 1 = u 0 * v₁ 0 + u 1 * v₁ 1 := by
        have h0 : w 0 ^ 2 + w 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
          have := congrArg (· ^ 2) (hh x hx p₀ hp₀)
          rw [dist_plane_sq, dist_plane_sq] at this
          simpa only [w, u, PiLp.sub_apply] using this
        have h1 : (w 0 - w₁ 0) ^ 2 + (w 1 - w₁ 1) ^ 2 = (u 0 - v₁ 0) ^ 2 + (u 1 - v₁ 1) ^ 2 := by
          have := congrArg (· ^ 2) (hh x hx p₁ hp₁)
          rw [dist_plane_sq, dist_plane_sq] at this
          have ha : h x 0 - h p₁ 0 = w 0 - w₁ 0 := by simp [w, w₁]
          have hb : h x 1 - h p₁ 1 = w 1 - w₁ 1 := by simp [w, w₁]
          have hc : x 0 - p₁ 0 = u 0 - v₁ 0 := by simp [u, v₁]
          have hd : x 1 - p₁ 1 = u 1 - v₁ 1 := by simp [u, v₁]
          rwa [ha, hb, hc, hd] at this
        linear_combination (h0 + hw₁_sq - h1) / 2
      have hdot2 : w 0 * w₂ 0 + w 1 * w₂ 1 = u 0 * v₂ 0 + u 1 * v₂ 1 := by
        have h0 : w 0 ^ 2 + w 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
          have := congrArg (· ^ 2) (hh x hx p₀ hp₀)
          rw [dist_plane_sq, dist_plane_sq] at this
          simpa only [w, u, PiLp.sub_apply] using this
        have h2 : (w 0 - w₂ 0) ^ 2 + (w 1 - w₂ 1) ^ 2 = (u 0 - v₂ 0) ^ 2 + (u 1 - v₂ 1) ^ 2 := by
          have := congrArg (· ^ 2) (hh x hx p₂ hp₂)
          rw [dist_plane_sq, dist_plane_sq] at this
          have ha : h x 0 - h p₂ 0 = w 0 - w₂ 0 := by simp [w, w₂]
          have hb : h x 1 - h p₂ 1 = w 1 - w₂ 1 := by simp [w, w₂]
          have hc : x 0 - p₂ 0 = u 0 - v₂ 0 := by simp [u, v₂]
          have hd : x 1 - p₂ 1 = u 1 - v₂ 1 := by simp [u, v₂]
          rwa [ha, hb, hc, hd] at this
        linear_combination (h0 + hw₂_sq - h2) / 2
      set c₁ := (u 0 * v₂ 1 - u 1 * v₂ 0) / D
      set c₂ := (v₁ 0 * u 1 - v₁ 1 * u 0) / D
      have hu0 : u 0 = c₁ * v₁ 0 + c₂ * v₂ 0 := by
        dsimp [c₁, c₂]; field_simp [hD_ne]; dsimp [D]; ring
      have hu1 : u 1 = c₁ * v₁ 1 + c₂ * v₂ 1 := by
        dsimp [c₁, c₂]; field_simp [hD_ne]; dsimp [D]; ring
      set Lu : Plane := Llin u
      have hl0 : Lu 0 = c₁ * w₁ 0 + c₂ * w₂ 0 := by simp [Lu, Llin, Lfun, c₁, c₂]
      have hl1 : Lu 1 = c₁ * w₁ 1 + c₂ * w₂ 1 := by simp [Lu, Llin, Lfun, c₁, c₂]
      have hdw1 : (w 0 - Lu 0) * w₁ 0 + (w 1 - Lu 1) * w₁ 1 = 0 := by
        rw [hl0, hl1]
        have hu : u 0 * v₁ 0 + u 1 * v₁ 1 =
            c₁ * (v₁ 0 ^ 2 + v₁ 1 ^ 2) + c₂ * (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1) := by
          rw [hu0, hu1]; ring
        linear_combination hdot1 + hu - c₁ * hw₁_sq - c₂ * hw12_dot
      have hdw2 : (w 0 - Lu 0) * w₂ 0 + (w 1 - Lu 1) * w₂ 1 = 0 := by
        rw [hl0, hl1]
        have hu : u 0 * v₂ 0 + u 1 * v₂ 1 =
            c₁ * (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1) + c₂ * (v₂ 0 ^ 2 + v₂ 1 ^ 2) := by
          rw [hu0, hu1]; ring
        linear_combination hdot2 + hu - c₁ * hw12_dot - c₂ * hw₂_sq
      have hDw_sq : (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) ^ 2 = D ^ 2 := by
        have h1 : (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) ^ 2 =
            (w₁ 0 ^ 2 + w₁ 1 ^ 2) * (w₂ 0 ^ 2 + w₂ 1 ^ 2) - (w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1) ^ 2 := by ring
        have h2 : D ^ 2 =
            (v₁ 0 ^ 2 + v₁ 1 ^ 2) * (v₂ 0 ^ 2 + v₂ 1 ^ 2) - (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1) ^ 2 := by
          dsimp [D]; ring
        rw [h1, h2, hw₁_sq, hw₂_sq, hw12_dot]
      have hDw_ne : w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 ≠ 0 := by
        intro hz; apply hD_ne; nlinarith
      have heq0 : w 0 - Lu 0 = 0 := by
        have : (w 0 - Lu 0) * (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) =
            ((w 0 - Lu 0) * w₁ 0 + (w 1 - Lu 1) * w₁ 1) * w₂ 1 -
            ((w 0 - Lu 0) * w₂ 0 + (w 1 - Lu 1) * w₂ 1) * w₁ 1 := by ring
        rw [hdw1, hdw2] at this
        exact (mul_eq_zero.mp (by linarith)).resolve_right hDw_ne
      have heq1 : w 1 - Lu 1 = 0 := by
        have : (w 1 - Lu 1) * (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) =
            ((w 0 - Lu 0) * w₂ 0 + (w 1 - Lu 1) * w₂ 1) * w₁ 0 -
            ((w 0 - Lu 0) * w₁ 0 + (w 1 - Lu 1) * w₁ 1) * w₂ 0 := by ring
        rw [hdw1, hdw2] at this
        exact (mul_eq_zero.mp (by linarith)).resolve_right hDw_ne
      have hweq : w = Lu := plane_ext (sub_eq_zero.mp heq0) (sub_eq_zero.mp heq1)
      have hLeq : Lequiv u = Lu := rfl
      have hLsub : Lequiv x - Lequiv p₀ = Lequiv u := by
        rw [← map_sub]
      calc h x = h p₀ + w := by simp [w]
        _ = h p₀ + Lequiv u := by rw [hweq, hLeq]
        _ = h p₀ + (Lequiv x - Lequiv p₀) := by rw [hLsub]
        _ = (h p₀ - Lequiv p₀) + Lequiv x := by abel
    have himg : h '' E = (fun y => (h p₀ - Lequiv p₀) + y) '' (Lequiv '' E) := by
      ext y
      simp only [mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hagree x hx).symm⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hagree x hx⟩
    rw [himg, image_add_left, measure_preimage_add]
    have hpre : (Lequiv '' E) = Lequiv.symm ⁻¹' E := by
      ext y
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨Lequiv.symm y, hy, by simp⟩
    rw [hpre]
    have hmp := Lequiv.symm.measurePreserving
    have hemb : MeasurableEmbedding (Lequiv.symm : Plane → Plane) :=
      Lequiv.symm.toHomeomorph.measurableEmbedding
    rw [hmp.measure_preimage_emb hemb]

private noncomputable def faceEmb : Fin 6 → Plane → Space
  | 0 => fun p => mkSpace (p 0) (p 1) 0
  | 1 => fun p => mkSpace (p 0) (p 1) 1
  | 2 => fun p => mkSpace (p 0) 0 (p 1)
  | 3 => fun p => mkSpace (p 0) 1 (p 1)
  | 4 => fun p => mkSpace 0 (p 0) (p 1)
  | 5 => fun p => mkSpace 1 (p 0) (p 1)

private noncomputable def faceProj : Fin 6 → Space → Plane
  | 0 => fun x => mkPlane (x 0) (x 1)
  | 1 => fun x => mkPlane (x 0) (x 1)
  | 2 => fun x => mkPlane (x 0) (x 2)
  | 3 => fun x => mkPlane (x 0) (x 2)
  | 4 => fun x => mkPlane (x 1) (x 2)
  | 5 => fun x => mkPlane (x 1) (x 2)

private def openFace : Fin 6 → Set Space
  | 0 => {x | x 2 = 0 ∧ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}
  | 1 => {x | x 2 = 1 ∧ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}
  | 2 => {x | x 1 = 0 ∧ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 2 ∧ x 2 < 1}
  | 3 => {x | x 1 = 1 ∧ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 2 ∧ x 2 < 1}
  | 4 => {x | x 0 = 0 ∧ 0 < x 1 ∧ x 1 < 1 ∧ 0 < x 2 ∧ x 2 < 1}
  | 5 => {x | x 0 = 1 ∧ 0 < x 1 ∧ x 1 < 1 ∧ 0 < x 2 ∧ x 2 < 1}

private lemma openFace_sub_surface (i : Fin 6) : openFace i ⊆ surface := by
  fin_cases i <;> intro x hx <;> rcases hx with ⟨heq, h1, h2, h3, h4⟩ <;>
    refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> exact ⟨by simp <;> linarith, by simp <;> linarith⟩
  · exact ⟨2, Or.inl heq⟩
  · fin_cases j <;> exact ⟨by simp <;> linarith, by simp <;> linarith⟩
  · exact ⟨2, Or.inr heq⟩
  · fin_cases j <;> exact ⟨by simp <;> linarith, by simp <;> linarith⟩
  · exact ⟨1, Or.inl heq⟩
  · fin_cases j <;> exact ⟨by simp <;> linarith, by simp <;> linarith⟩
  · exact ⟨1, Or.inr heq⟩
  · fin_cases j <;> exact ⟨by simp <;> linarith, by simp <;> linarith⟩
  · exact ⟨0, Or.inl heq⟩
  · fin_cases j <;> exact ⟨by simp <;> linarith, by simp <;> linarith⟩
  · exact ⟨0, Or.inr heq⟩

private lemma openFace_disjoint : Pairwise (fun i j : Fin 6 => Disjoint (openFace i) (openFace j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  fin_cases i <;> fin_cases j <;> simp_all [openFace] <;> linarith

private lemma faceEmb_mem_openFace (i : Fin 6) {p : Plane} (hp : p ∈ openUnitSq) :
    faceEmb i p ∈ openFace i := by
  rcases hp with ⟨h1, h2, h3, h4⟩
  fin_cases i <;> simp [faceEmb, openFace, h1, h2, h3, h4]

private lemma faceProj_faceEmb (i : Fin 6) (p : Plane) :
    faceProj i (faceEmb i p) = p := by
  fin_cases i <;> apply plane_ext <;> simp [faceProj, faceEmb]

private lemma faceProj_dist_on_openFace (i : Fin 6) {x y : Space}
    (hx : x ∈ openFace i) (hy : y ∈ openFace i) :
    dist (faceProj i x) (faceProj i y) = dist x y := by
  have hsq : dist (faceProj i x) (faceProj i y) ^ 2 = dist x y ^ 2 := by
    rw [dist_plane_sq, dist_space_sq]
    fin_cases i <;> rcases hx with ⟨hxe, -⟩ <;> rcases hy with ⟨hye, -⟩ <;>
      simp [faceProj, hxe, hye]
  nlinarith [dist_nonneg (x := faceProj i x) (y := faceProj i y), dist_nonneg (x := x) (y := y)]

private lemma measurableSet_openFace (i : Fin 6) : MeasurableSet (openFace i) := by
  have hcl (k : Fin 3) (c : ℝ) : MeasurableSet {x : Space | x k = c} :=
    (isClosed_eq (continuous_space_coord k) continuous_const).measurableSet
  have hgt (k : Fin 3) (c : ℝ) : MeasurableSet {x : Space | c < x k} :=
    (isOpen_lt continuous_const (continuous_space_coord k)).measurableSet
  have hlt (k : Fin 3) (c : ℝ) : MeasurableSet {x : Space | x k < c} :=
    (isOpen_lt (continuous_space_coord k) continuous_const).measurableSet
  fin_cases i <;> simp only [openFace, setOf_and] <;>
    exact (hcl _ _).inter ((hgt _ _).inter ((hlt _ _).inter ((hgt _ _).inter (hlt _ _))))

private lemma measurableSet_inter_preimage_openFace {S : Set Plane} {g : Plane → Space}
    (hScl : IsClosed S) (hcont : ContinuousOn g S) (i : Fin 6) :
    MeasurableSet (S ∩ g ⁻¹' openFace i) := by
  have hcl_pre (k : Fin 3) (c : ℝ) : MeasurableSet (S ∩ g ⁻¹' {x : Space | x k = c}) := by
    have hcomp : ContinuousOn (fun p => g p k) S := (continuous_space_coord k).comp_continuousOn hcont
    have h := hcomp.preimage_isClosed_of_isClosed hScl (isClosed_singleton (x := c))
    simpa [preimage] using h.measurableSet
  have hgt_pre (k : Fin 3) (c : ℝ) : MeasurableSet (S ∩ g ⁻¹' {x : Space | c < x k}) := by
    have hcomp : ContinuousOn (fun p => g p k) S := (continuous_space_coord k).comp_continuousOn hcont
    obtain ⟨U, hUo, hUeq⟩ := (continuousOn_iff'.mp hcomp) (Ioi c) isOpen_Ioi
    have : S ∩ g ⁻¹' {x : Space | c < x k} = U ∩ S := by
      ext p
      have hp := Set.ext_iff.mp hUeq p
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_setOf_eq] at hp ⊢
      tauto
    rw [this]
    exact hUo.measurableSet.inter hScl.measurableSet
  have hlt_pre (k : Fin 3) (c : ℝ) : MeasurableSet (S ∩ g ⁻¹' {x : Space | x k < c}) := by
    have hcomp : ContinuousOn (fun p => g p k) S := (continuous_space_coord k).comp_continuousOn hcont
    obtain ⟨U, hUo, hUeq⟩ := (continuousOn_iff'.mp hcomp) (Iio c) isOpen_Iio
    have : S ∩ g ⁻¹' {x : Space | x k < c} = U ∩ S := by
      ext p
      have hp := Set.ext_iff.mp hUeq p
      simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_setOf_eq] at hp ⊢
      tauto
    rw [this]
    exact hUo.measurableSet.inter hScl.measurableSet
  have hsplit : ∀ (A B C D E : Set Space),
      S ∩ g ⁻¹' (A ∩ (B ∩ (C ∩ (D ∩ E)))) =
      (S ∩ g ⁻¹' A) ∩ ((S ∩ g ⁻¹' B) ∩ ((S ∩ g ⁻¹' C) ∩ ((S ∩ g ⁻¹' D) ∩ (S ∩ g ⁻¹' E)))) := by
    intro A B C D E; ext p; simp; tauto
  fin_cases i <;> simp only [openFace, setOf_and] <;> rw [hsplit] <;>
    exact (hcl_pre _ _).inter ((hgt_pre _ _).inter ((hlt_pre _ _).inter ((hgt_pre _ _).inter (hlt_pre _ _))))

private lemma feasible_lower_bound {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : a ∈ feasible n) :
    6 / (n : ℝ) ≤ a := by
  classical
  rcases ha with ⟨S, hScomp, -, -, hSvol, g, hfold, hcov⟩
  have hScl : IsClosed S := hScomp.isClosed
  have hSfin : MeasureTheory.volume S ≠ ⊤ := hScomp.measure_lt_top.ne
  -- For each j : Fin n, extract an indexed disjointification of the panels of g j
  choose hcont_g panels_g hcov_g hpanel_g using hfold
  let K : Fin n → ℕ := fun j => (panels_g j).card
  let eqv : ∀ j, Fin (K j) ≃ (panels_g j) := fun j => (panels_g j).equivFin.symm
  let C : ∀ j, Fin (K j) → Set Plane := fun j k => (eqv j k).1
  let D : ∀ j, Fin (K j) → Set Plane := fun j k => C j k \ ⋃ r : Fin (K j), if r < k then C j r else ∅
  have hD_sub_C : ∀ j k, D j k ⊆ C j k := fun j k => diff_subset
  have hC_sub_S : ∀ j k, C j k ⊆ S := by
    intro j k x hx
    rw [hcov_g j]
    exact mem_iUnion₂.mpr ⟨(eqv j k).1, (eqv j k).2, hx⟩
  have hD_sub_S : ∀ j k, D j k ⊆ S := fun j k => (hD_sub_C j k).trans (hC_sub_S j k)
  have hD_meas : ∀ j k, MeasurableSet (D j k) := by
    intro j k
    have hCcl : ∀ r, IsClosed (C j r) := fun r => (hpanel_g j _ (eqv j r).2).1
    refine (hCcl k).measurableSet.diff ?_
    refine MeasurableSet.iUnion fun r => ?_
    split_ifs
    · exact (hCcl r).measurableSet
    · exact MeasurableSet.empty
  have hD_disj : ∀ j, Pairwise (fun k₁ k₂ => Disjoint (D j k₁) (D j k₂)) := by
    intro j k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply hx2.2
      exact mem_iUnion.mpr ⟨k₁, by simp [hlt, hx1.1]⟩
    · apply hx1.2
      exact mem_iUnion.mpr ⟨k₂, by simp [hgt, hx2.1]⟩
  have hD_cover : ∀ j, ∀ x ∈ S, ∃ k : Fin (K j), x ∈ D j k := by
    intro j x hx
    rw [hcov_g j] at hx
    rcases mem_iUnion₂.mp hx with ⟨P, hP, hxP⟩
    have hex : ∃ m : ℕ, ∃ hm : m < K j, x ∈ C j ⟨m, hm⟩ := by
      let k0 : Fin (K j) := (eqv j).symm ⟨P, hP⟩
      refine ⟨k0.1, k0.2, ?_⟩
      simpa [C, k0] using hxP
    let m0 := Nat.find hex
    obtain ⟨hm0, hxm0⟩ := Nat.find_spec hex
    refine ⟨⟨m0, hm0⟩, hxm0, ?_⟩
    intro hmem
    rcases mem_iUnion.mp hmem with ⟨r, hr⟩
    split_ifs at hr with hlt
    · exact Nat.find_min hex hlt ⟨r.2, hr⟩
    · exact hr
  -- Define E j i k = D j k ∩ (g j)⁻¹' (openFace i)
  have hE_eq : ∀ j i k, D j k ∩ (g j) ⁻¹' openFace i = D j k ∩ (S ∩ (g j) ⁻¹' openFace i) := by
    intro j i k; ext x; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hD_sub_S j k h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
  have hE_meas : ∀ j i k, MeasurableSet (D j k ∩ (g j) ⁻¹' openFace i) := by
    intro j i k
    rw [hE_eq]
    exact (hD_meas j k).inter (measurableSet_inter_preimage_openFace hScl (hcont_g j) i)
  -- For each i : Fin 6, openUnitSq ⊆ ⋃ j, ⋃ k, (faceProj i ∘ g j) '' (D j k ∩ (g j)⁻¹' openFace i)
  have hface_bound : ∀ i : Fin 6,
      (1 : ENNReal) ≤ ∑ j : Fin n, ∑ k : Fin (K j),
        MeasureTheory.volume (D j k ∩ (g j) ⁻¹' openFace i) := by
    intro i
    rw [← openUnitSq_volume]
    have hsub : openUnitSq ⊆
        ⋃ j : Fin n, ⋃ k : Fin (K j), (faceProj i ∘ g j) '' (D j k ∩ (g j) ⁻¹' openFace i) := by
      intro p hp
      have hy : faceEmb i p ∈ surface := openFace_sub_surface i (faceEmb_mem_openFace i hp)
      obtain ⟨j, x, hxS, hgx⟩ := hcov (faceEmb i p) hy
      obtain ⟨k, hxD⟩ := hD_cover j x hxS
      refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨k, x, ⟨hxD, ?_⟩, ?_⟩⟩
      · show g j x ∈ openFace i
        rw [hgx]; exact faceEmb_mem_openFace i hp
      · show faceProj i (g j x) = p
        rw [hgx, faceProj_faceEmb]
    calc MeasureTheory.volume openUnitSq
        ≤ MeasureTheory.volume (⋃ j : Fin n, ⋃ k : Fin (K j),
            (faceProj i ∘ g j) '' (D j k ∩ (g j) ⁻¹' openFace i)) := measure_mono hsub
      _ ≤ ∑ j : Fin n, MeasureTheory.volume (⋃ k : Fin (K j),
            (faceProj i ∘ g j) '' (D j k ∩ (g j) ⁻¹' openFace i)) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ j : Fin n, ∑ k : Fin (K j), MeasureTheory.volume
            ((faceProj i ∘ g j) '' (D j k ∩ (g j) ⁻¹' openFace i)) :=
          Finset.sum_le_sum fun j _ => measure_iUnion_fintype_le _ _
      _ ≤ ∑ j : Fin n, ∑ k : Fin (K j),
            MeasureTheory.volume (D j k ∩ (g j) ⁻¹' openFace i) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          apply volume_image_le_of_isometryOn
          intro x hx y hy
          have h1 := faceProj_dist_on_openFace i hx.2 hy.2
          have h2 := (hpanel_g j _ (eqv j k).2).2.2 x (hD_sub_C j k hx.1) y (hD_sub_C j k hy.1)
          exact h1.trans h2
  -- For each j : Fin n, the family (i, k) ↦ D j k ∩ (g j)⁻¹' openFace i is pairwise disjoint in S
  have hsheet_bound : ∀ j : Fin n,
      ∑ i : Fin 6, ∑ k : Fin (K j), MeasureTheory.volume (D j k ∩ (g j) ⁻¹' openFace i) ≤
        MeasureTheory.volume S := by
    intro j
    rw [← Fintype.sum_prod_type']
    have hdisj_ik : Pairwise (fun p₁ p₂ : Fin 6 × Fin (K j) =>
        Disjoint (D j p₁.2 ∩ (g j) ⁻¹' openFace p₁.1) (D j p₂.2 ∩ (g j) ⁻¹' openFace p₂.1)) := by
      rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hne
      rw [Set.disjoint_left]
      intro x hx1 hx2
      by_cases hi : i₁ = i₂
      · subst hi
        have hk : k₁ ≠ k₂ := fun h => hne (by simp [h])
        exact Set.disjoint_left.mp (hD_disj j hk) hx1.1 hx2.1
      · exact Set.disjoint_left.mp (openFace_disjoint hi) hx1.2 hx2.2
    rw [← MeasureTheory.measure_biUnion_finset (s := Finset.univ)
      (fun p₁ _ p₂ _ h => hdisj_ik h) (fun p _ => hE_meas j p.1 p.2)]
    apply measure_mono
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨⟨i, k⟩, _, hx1, _⟩
    exact hD_sub_S j k hx1
  -- Sum over i : Fin 6 and swap sums
  have htotal : (6 : ENNReal) ≤ (n : ENNReal) * MeasureTheory.volume S := by
    calc (6 : ENNReal)
        = ∑ _i : Fin 6, (1 : ENNReal) := by simp
      _ ≤ ∑ i : Fin 6, ∑ j : Fin n, ∑ k : Fin (K j),
            MeasureTheory.volume (D j k ∩ (g j) ⁻¹' openFace i) :=
          Finset.sum_le_sum fun i _ => hface_bound i
      _ = ∑ j : Fin n, ∑ i : Fin 6, ∑ k : Fin (K j),
            MeasureTheory.volume (D j k ∩ (g j) ⁻¹' openFace i) := Finset.sum_comm
      _ ≤ ∑ _j : Fin n, MeasureTheory.volume S :=
          Finset.sum_le_sum fun j _ => hsheet_bound j
      _ = (n : ENNReal) * MeasureTheory.volume S := by simp
  have htotal_real : (6 : ℝ) ≤ (n : ℝ) * a := by
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hSfin) htotal
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, hSvol] at hle
    simpa using hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact (div_le_iff₀ hn_pos).mpr (by linarith)

/-! ### Section 5: List helpers, slicing, and exact constructions for 2|n, 3|n, ¬Squarefree n -/

private lemma feasible_of_list {n : ℕ} {S : Set Plane}
    (hcomp : IsCompact S) (hconv : Convex ℝ S) (hint : (interior S).Nonempty)
    (gs : List (Plane → Space)) (hlen : gs.length = n)
    (hfold : ∀ g ∈ gs, Fold S g)
    (hcov : ∀ y ∈ surface, ∃ g ∈ gs, ∃ x ∈ S, g x = y) :
    (MeasureTheory.volume S).toReal ∈ feasible n := by
  refine ⟨S, hcomp, hconv, hint, rfl, fun j => gs.get (j.cast hlen.symm), ?_, ?_⟩
  · intro j; exact hfold _ (List.get_mem gs _)
  · intro y hy
    obtain ⟨g, hg, x, hx, hgx⟩ := hcov y hy
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hg
    exact ⟨idx.cast hlen, x, hx, by simpa using hgx⟩

private lemma feasible_mul_slice_y {k m : ℕ} {L W : ℝ} (hL : 0 < L) (hW : 0 < W) (hm : 0 < m)
    (gs : List (Plane → Space)) (hlen : gs.length = k)
    (hfold : ∀ g ∈ gs, Fold (rect 0 L 0 W) g)
    (hcov : ∀ y ∈ surface, ∃ g ∈ gs, ∃ x ∈ rect 0 L 0 W, g x = y) :
    L * (W / (m : ℝ)) ∈ feasible (k * m) := by
  set w : ℝ := W / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hw_pos : 0 < w := div_pos hW hm_pos
  let S : Set Plane := rect 0 L 0 w
  let gs' : List (Plane → Space) :=
    gs.flatMap fun g => (List.range m).map fun (j : ℕ) => g ∘ (transIso 0 ((j : ℝ) * w)).toFun
  have hlen' : gs'.length = k * m := by
    simp [gs', List.length_flatMap, hlen]
  have hvol : (MeasureTheory.volume S).toReal = L * w := by
    simpa [S] using rect_volume hL.le hw_pos.le
  rw [← hvol]
  apply feasible_of_list (rect_isCompact 0 L 0 w) (rect_convex 0 L 0 w)
    (rect_interior_nonempty hL hw_pos) gs' hlen'
  · intro f hf
    simp only [gs', List.mem_flatMap, List.mem_map, List.mem_range] at hf
    rcases hf with ⟨g, hg, j, hjlt, rfl⟩
    apply fold_comp_planeIso (transIso 0 ((j : ℝ) * w)) (hfold g hg)
      (rect_isClosed 0 L 0 w) (rect_convex 0 L 0 w)
    intro p ⟨hp0, hp1, hp2, hp3⟩
    have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjlt
    have hmul : ((j : ℝ) + 1) * w ≤ W := by
      dsimp [w]
      rw [mul_div_assoc', div_le_iff₀ hm_pos]
      nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [transIso, affineIso] <;> nlinarith
  · intro y hy
    obtain ⟨g, hg, x, ⟨hx0, hx1, hx2, hx3⟩, hgx⟩ := hcov y hy
    let jnat : ℕ := min (m - 1) ⌊x 1 / w⌋₊
    have hjlt : jnat < m := by omega
    have hj_lo : (jnat : ℝ) * w ≤ x 1 := by
      have h1 : (jnat : ℝ) ≤ (⌊x 1 / w⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
      have h2 : (⌊x 1 / w⌋₊ : ℝ) ≤ x 1 / w := Nat.floor_le (div_nonneg hx2 hw_pos.le)
      exact (le_div_iff₀ hw_pos).mp (h1.trans h2)
    have hj_hi : x 1 ≤ ((jnat : ℝ) + 1) * w := by
      by_cases hfl : ⌊x 1 / w⌋₊ < m - 1
      · have hj_eq : jnat = ⌊x 1 / w⌋₊ := Nat.min_eq_right hfl.le
        rw [hj_eq]
        have hlt : x 1 / w < (⌊x 1 / w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        exact ((div_lt_iff₀ hw_pos).mp hlt).le
      · have hj_eq : jnat = m - 1 := Nat.min_eq_left (by omega)
        have hsum : (jnat : ℝ) + 1 = (m : ℝ) := by
          rw [hj_eq]; exact_mod_cast Nat.sub_add_cancel hm
        rw [hsum]
        have : (m : ℝ) * w = W := mul_div_cancel₀ W hm_pos.ne'
        linarith
    refine ⟨g ∘ (transIso 0 ((jnat : ℝ) * w)).toFun, ?_, mkPlane (x 0) (x 1 - (jnat : ℝ) * w), ?_, ?_⟩
    · simp only [gs', List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨g, hg, jnat, hjlt, rfl⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
    · have hpt : (transIso 0 ((jnat : ℝ) * w)).toFun (mkPlane (x 0) (x 1 - (jnat : ℝ) * w)) = x := by
        apply plane_ext <;> simp [transIso, affineIso]
      simp [hpt, hgx]

private lemma feasible_mul_slice_x {k m : ℕ} {L W : ℝ} (hL : 0 < L) (hW : 0 < W) (hm : 0 < m)
    (gs : List (Plane → Space)) (hlen : gs.length = k)
    (hfold : ∀ g ∈ gs, Fold (rect 0 L 0 W) g)
    (hcov : ∀ y ∈ surface, ∃ g ∈ gs, ∃ x ∈ rect 0 L 0 W, g x = y) :
    (L / (m : ℝ)) * W ∈ feasible (k * m) := by
  set l : ℝ := L / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hl_pos : 0 < l := div_pos hL hm_pos
  let S : Set Plane := rect 0 l 0 W
  let gs' : List (Plane → Space) :=
    gs.flatMap fun g => (List.range m).map fun (j : ℕ) => g ∘ (transIso ((j : ℝ) * l) 0).toFun
  have hlen' : gs'.length = k * m := by
    simp [gs', List.length_flatMap, hlen]
  have hvol : (MeasureTheory.volume S).toReal = l * W := by
    simpa [S] using rect_volume hl_pos.le hW.le
  rw [← hvol]
  apply feasible_of_list (rect_isCompact 0 l 0 W) (rect_convex 0 l 0 W)
    (rect_interior_nonempty hl_pos hW) gs' hlen'
  · intro f hf
    simp only [gs', List.mem_flatMap, List.mem_map, List.mem_range] at hf
    rcases hf with ⟨g, hg, j, hjlt, rfl⟩
    apply fold_comp_planeIso (transIso ((j : ℝ) * l) 0) (hfold g hg)
      (rect_isClosed 0 l 0 W) (rect_convex 0 l 0 W)
    intro p ⟨hp0, hp1, hp2, hp3⟩
    have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjlt
    have hmul : ((j : ℝ) + 1) * l ≤ L := by
      dsimp [l]
      rw [mul_div_assoc', div_le_iff₀ hm_pos]
      nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [transIso, affineIso] <;> nlinarith
  · intro y hy
    obtain ⟨g, hg, x, ⟨hx0, hx1, hx2, hx3⟩, hgx⟩ := hcov y hy
    let jnat : ℕ := min (m - 1) ⌊x 0 / l⌋₊
    have hjlt : jnat < m := by omega
    have hj_lo : (jnat : ℝ) * l ≤ x 0 := by
      have h1 : (jnat : ℝ) ≤ (⌊x 0 / l⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
      have h2 : (⌊x 0 / l⌋₊ : ℝ) ≤ x 0 / l := Nat.floor_le (div_nonneg hx0 hl_pos.le)
      exact (le_div_iff₀ hl_pos).mp (h1.trans h2)
    have hj_hi : x 0 ≤ ((jnat : ℝ) + 1) * l := by
      by_cases hfl : ⌊x 0 / l⌋₊ < m - 1
      · have hj_eq : jnat = ⌊x 0 / l⌋₊ := Nat.min_eq_right hfl.le
        rw [hj_eq]
        have hlt : x 0 / l < (⌊x 0 / l⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        exact ((div_lt_iff₀ hl_pos).mp hlt).le
      · have hj_eq : jnat = m - 1 := Nat.min_eq_left (by omega)
        have hsum : (jnat : ℝ) + 1 = (m : ℝ) := by
          rw [hj_eq]; exact_mod_cast Nat.sub_add_cancel hm
        rw [hsum]
        have : (m : ℝ) * l = L := mul_div_cancel₀ L hm_pos.ne'
        linarith
    refine ⟨g ∘ (transIso ((jnat : ℝ) * l) 0).toFun, ?_, mkPlane (x 0 - (jnat : ℝ) * l) (x 1), ?_, ?_⟩
    · simp only [gs', List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨g, hg, jnat, hjlt, rfl⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
    · have hpt : (transIso ((jnat : ℝ) * l) 0).toFun (mkPlane (x 0 - (jnat : ℝ) * l) (x 1)) = x := by
        apply plane_ext <;> simp [transIso, affineIso]
      simp [hpt, hgx]

-- Two global 3-face strip maps:
-- mapA covers Front (z=0), Left (x=0), Back (z=1) on rect 0 3 0 1
private noncomputable def mapA (p : Plane) : Space :=
  if p 0 ≤ 1 then mkSpace (1 - p 0) (p 1) 0
  else if p 0 ≤ 2 then mkSpace 0 (p 1) (p 0 - 1)
  else mkSpace (p 0 - 2) (p 1) 1

-- mapB covers Bottom (y=0), Right (x=1), Top (y=1) on rect 0 3 0 1
private noncomputable def mapB (p : Plane) : Space :=
  if p 0 ≤ 1 then mkSpace (p 0) 0 (p 1)
  else if p 0 ≤ 2 then mkSpace 1 (p 0 - 1) (p 1)
  else mkSpace (3 - p 0) 1 (p 1)

private def slab0 : Set Plane := {p | p 0 ≤ 1}
private def slab1 : Set Plane := {p | 1 ≤ p 0 ∧ p 0 ≤ 2}
private def slab2 : Set Plane := {p | 2 ≤ p 0}

private lemma slab0_closed : IsClosed slab0 :=
  isClosed_le (continuous_plane_coord 0) continuous_const
private lemma slab1_closed : IsClosed slab1 :=
  (isClosed_le continuous_const (continuous_plane_coord 0)).inter
    (isClosed_le (continuous_plane_coord 0) continuous_const)
private lemma slab2_closed : IsClosed slab2 :=
  isClosed_le continuous_const (continuous_plane_coord 0)

private lemma slab0_convex : Convex ℝ slab0 := by
  intro p hp q hq a b ha hb hab
  simp only [slab0, mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢; nlinarith
private lemma slab1_convex : Convex ℝ slab1 := by
  intro p hp q hq a b ha hb hab
  simp only [slab1, mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  exact ⟨by nlinarith, by nlinarith⟩
private lemma slab2_convex : Convex ℝ slab2 := by
  intro p hp q hq a b ha hb hab
  simp only [slab2, mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢; nlinarith

private lemma mapA_eq_slab0 {p : Plane} (hp : p ∈ slab0) :
    mapA p = mkSpace (1 - p 0) (p 1) 0 := by
  unfold mapA; exact if_pos hp

private lemma mapA_eq_slab1 {p : Plane} (hp : p ∈ slab1) :
    mapA p = mkSpace 0 (p 1) (p 0 - 1) := by
  rcases hp with ⟨h1, h2⟩
  unfold mapA
  split_ifs with hlt
  · have heq : p 0 = 1 := le_antisymm hlt h1
    apply space_ext <;> simp [heq]
  · rfl

private lemma mapA_eq_slab2 {p : Plane} (hp : p ∈ slab2) :
    mapA p = mkSpace (p 0 - 2) (p 1) 1 := by
  unfold mapA
  split_ifs with h1 h2
  · linarith [show (2 : ℝ) ≤ p 0 from hp]
  · have heq : p 0 = 2 := le_antisymm h2 hp
    apply space_ext <;> simp [heq] <;> norm_num
  · rfl

private lemma mapB_eq_slab0 {p : Plane} (hp : p ∈ slab0) :
    mapB p = mkSpace (p 0) 0 (p 1) := by
  unfold mapB; exact if_pos hp

private lemma mapB_eq_slab1 {p : Plane} (hp : p ∈ slab1) :
    mapB p = mkSpace 1 (p 0 - 1) (p 1) := by
  rcases hp with ⟨h1, h2⟩
  unfold mapB
  split_ifs with hlt
  · have heq : p 0 = 1 := le_antisymm hlt h1
    apply space_ext <;> simp [heq]
  · rfl

private lemma mapB_eq_slab2 {p : Plane} (hp : p ∈ slab2) :
    mapB p = mkSpace (3 - p 0) 1 (p 1) := by
  unfold mapB
  split_ifs with h1 h2
  · linarith [show (2 : ℝ) ≤ p 0 from hp]
  · have heq : p 0 = 2 := le_antisymm h2 hp
    apply space_ext <;> simp [heq] <;> norm_num
  · rfl

private lemma fold_mapA_univ : Fold Set.univ mapA := by
  classical
  refine fold_of_closed_convex_cover ({slab0, slab1, slab2} : Finset (Set Plane)) ?_ ?_ ?_ ?_
  · ext p
    simp only [mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton, mem_iUnion, exists_prop]
    by_cases h1 : p 0 ≤ 1
    · exact ⟨slab0, Or.inl rfl, h1⟩
    · by_cases h2 : p 0 ≤ 2
      · exact ⟨slab1, Or.inr (Or.inl rfl), le_of_not_ge h1, h2⟩
      · exact ⟨slab2, Or.inr (Or.inr rfl), le_of_not_ge h2⟩
  · intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · exact slab0_closed
    · exact slab1_closed
    · exact slab2_closed
  · intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · exact slab0_convex
    · exact slab1_convex
    · exact slab2_convex
  · intro C hC x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · rw [mapA_eq_slab0 hx, mapA_eq_slab0 hy]; apply dist_eq_of_sq; simp; ring
    · rw [mapA_eq_slab1 hx, mapA_eq_slab1 hy]; apply dist_eq_of_sq; simp; ring
    · rw [mapA_eq_slab2 hx, mapA_eq_slab2 hy]; apply dist_eq_of_sq; simp

private lemma fold_mapB_univ : Fold Set.univ mapB := by
  classical
  refine fold_of_closed_convex_cover ({slab0, slab1, slab2} : Finset (Set Plane)) ?_ ?_ ?_ ?_
  · ext p
    simp only [mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton, mem_iUnion, exists_prop]
    by_cases h1 : p 0 ≤ 1
    · exact ⟨slab0, Or.inl rfl, h1⟩
    · by_cases h2 : p 0 ≤ 2
      · exact ⟨slab1, Or.inr (Or.inl rfl), le_of_not_ge h1, h2⟩
      · exact ⟨slab2, Or.inr (Or.inr rfl), le_of_not_ge h2⟩
  · intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · exact slab0_closed
    · exact slab1_closed
    · exact slab2_closed
  · intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · exact slab0_convex
    · exact slab1_convex
    · exact slab2_convex
  · intro C hC x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · rw [mapB_eq_slab0 hx, mapB_eq_slab0 hy]; apply dist_eq_of_sq; simp
    · rw [mapB_eq_slab1 hx, mapB_eq_slab1 hy]; apply dist_eq_of_sq; simp
    · rw [mapB_eq_slab2 hx, mapB_eq_slab2 hy]; apply dist_eq_of_sq; simp; ring

private lemma surface_covered_by_mapA_mapB {y : Space} (hy : y ∈ surface) :
    (∃ p ∈ rect 0 3 0 1, mapA p = y) ∨ (∃ p ∈ rect 0 3 0 1, mapB p = y) := by
  rcases hy with ⟨hb, ⟨j, hj⟩⟩
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj
  · rcases hj with hj | hj
    · left; refine ⟨mkPlane (1 + y 2) (y 1), ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
      rw [mapA_eq_slab1 ⟨by simp; linarith, by simp; linarith⟩]
      apply space_ext <;> simp [hj]
    · right; refine ⟨mkPlane (1 + y 1) (y 2), ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
      rw [mapB_eq_slab1 ⟨by simp; linarith, by simp; linarith⟩]
      apply space_ext <;> simp [hj]
  · rcases hj with hj | hj
    · right; refine ⟨mkPlane (y 0) (y 2), ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
      rw [mapB_eq_slab0 (by simp [slab0]; linarith)]
      apply space_ext <;> simp [hj]
    · right; refine ⟨mkPlane (3 - y 0) (y 2), ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
      rw [mapB_eq_slab2 (by simp [slab2]; linarith)]
      apply space_ext <;> simp [hj]
  · rcases hj with hj | hj
    · left; refine ⟨mkPlane (1 - y 0) (y 1), ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
      rw [mapA_eq_slab0 (by simp [slab0]; linarith)]
      apply space_ext <;> simp [hj]
    · left; refine ⟨mkPlane (2 + y 0) (y 1), ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
      rw [mapA_eq_slab2 (by simp [slab2]; linarith)]
      apply space_ext <;> simp [hj]

private lemma feasible_of_two_dvd {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) :
    6 / (n : ℝ) ∈ feasible n := by
  rcases h2 with ⟨m, rfl⟩
  have hm : 0 < m := by omega
  have hmem := feasible_mul_slice_y (k := 2) (m := m) (L := 3) (W := 1)
    (by norm_num) (by norm_num) hm [mapA, mapB] rfl
    (by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact fold_mono fold_mapA_univ (subset_univ _) (rect_isClosed _ _ _ _) (rect_convex _ _ _ _)
      · exact fold_mono fold_mapB_univ (subset_univ _) (rect_isClosed _ _ _ _) (rect_convex _ _ _ _))
    (by
      intro y hy
      rcases surface_covered_by_mapA_mapB hy with ⟨p, hp, hpy⟩ | ⟨p, hp, hpy⟩
      · exact ⟨mapA, by simp, p, hp, hpy⟩
      · exact ⟨mapB, by simp, p, hp, hpy⟩)
  convert hmem using 1
  push_cast
  field_simp [Nat.cast_ne_zero.mpr hm.ne']
  ring

-- Three 2-face strip maps on rect 0 2 0 1:
-- map2_0: Front (z=0) + Right (x=1)
private noncomputable def map2_0 (p : Plane) : Space :=
  if p 0 ≤ 1 then mkSpace (p 0) (p 1) 0
  else mkSpace 1 (p 1) (p 0 - 1)

-- map2_1: Back (z=1) + Top (y=1)
private noncomputable def map2_1 (p : Plane) : Space :=
  if p 0 ≤ 1 then mkSpace (p 1) (p 0) 1
  else mkSpace (p 1) 1 (2 - p 0)

-- map2_2: Left (x=0) + Bottom (y=0)
private noncomputable def map2_2 (p : Plane) : Space :=
  if p 0 ≤ 1 then mkSpace 0 (1 - p 0) (p 1)
  else mkSpace (p 0 - 1) 0 (p 1)

private def halfL : Set Plane := {p | p 0 ≤ 1}
private def halfR : Set Plane := {p | 1 ≤ p 0}

private lemma fold_of_two_halves {g : Plane → Space}
    (hL : ∀ x ∈ halfL, ∀ y ∈ halfL, dist (g x) (g y) = dist x y)
    (hR : ∀ x ∈ halfR, ∀ y ∈ halfR, dist (g x) (g y) = dist x y) :
    Fold (rect 0 2 0 1) g := by
  classical
  apply fold_mono (S := Set.univ) _ (subset_univ _) (rect_isClosed _ _ _ _) (rect_convex _ _ _ _)
  refine fold_of_closed_convex_cover ({halfL, halfR} : Finset (Set Plane)) ?_ ?_ ?_ ?_
  · ext p
    simp only [mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton, mem_iUnion, exists_prop]
    rcases le_total (p 0) 1 with h | h
    · exact ⟨halfL, Or.inl rfl, h⟩
    · exact ⟨halfR, Or.inr rfl, h⟩
  · intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact isClosed_le (continuous_plane_coord 0) continuous_const
    · exact isClosed_le continuous_const (continuous_plane_coord 0)
  · intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · intro p hp q hq a b ha hb hab
      simp only [halfL, mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢; nlinarith
    · intro p hp q hq a b ha hb hab
      simp only [halfR, mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢; nlinarith
  · intro C hC x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact hL x hx y hy
    · exact hR x hx y hy

private lemma map2_0_eq_L {p : Plane} (hp : p ∈ halfL) : map2_0 p = mkSpace (p 0) (p 1) 0 := by
  unfold map2_0; exact if_pos hp
private lemma map2_0_eq_R {p : Plane} (hp : p ∈ halfR) : map2_0 p = mkSpace 1 (p 1) (p 0 - 1) := by
  unfold map2_0; split_ifs with h
  · have : p 0 = 1 := le_antisymm h hp; apply space_ext <;> simp [this]
  · rfl

private lemma map2_1_eq_L {p : Plane} (hp : p ∈ halfL) : map2_1 p = mkSpace (p 1) (p 0) 1 := by
  unfold map2_1; exact if_pos hp
private lemma map2_1_eq_R {p : Plane} (hp : p ∈ halfR) : map2_1 p = mkSpace (p 1) 1 (2 - p 0) := by
  unfold map2_1; split_ifs with h
  · have : p 0 = 1 := le_antisymm h hp; apply space_ext <;> simp [this] <;> norm_num
  · rfl

private lemma map2_2_eq_L {p : Plane} (hp : p ∈ halfL) : map2_2 p = mkSpace 0 (1 - p 0) (p 1) := by
  unfold map2_2; exact if_pos hp
private lemma map2_2_eq_R {p : Plane} (hp : p ∈ halfR) : map2_2 p = mkSpace (p 0 - 1) 0 (p 1) := by
  unfold map2_2; split_ifs with h
  · have : p 0 = 1 := le_antisymm h hp; apply space_ext <;> simp [this]
  · rfl

private lemma feasible_of_three_dvd {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) :
    6 / (n : ℝ) ∈ feasible n := by
  rcases h3 with ⟨m, rfl⟩
  have hm : 0 < m := by omega
  have hmem := feasible_mul_slice_y (k := 3) (m := m) (L := 2) (W := 1)
    (by norm_num) (by norm_num) hm [map2_0, map2_1, map2_2] rfl
    (by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact fold_of_two_halves
          (fun x hx y hy => by rw [map2_0_eq_L hx, map2_0_eq_L hy]; apply dist_eq_of_sq; simp)
          (fun x hx y hy => by rw [map2_0_eq_R hx, map2_0_eq_R hy]; apply dist_eq_of_sq; simp; ring)
      · exact fold_of_two_halves
          (fun x hx y hy => by rw [map2_1_eq_L hx, map2_1_eq_L hy]; apply dist_eq_of_sq; simp; ring)
          (fun x hx y hy => by rw [map2_1_eq_R hx, map2_1_eq_R hy]; apply dist_eq_of_sq; simp; ring)
      · exact fold_of_two_halves
          (fun x hx y hy => by rw [map2_2_eq_L hx, map2_2_eq_L hy]; apply dist_eq_of_sq; simp; ring)
          (fun x hx y hy => by rw [map2_2_eq_R hx, map2_2_eq_R hy]; apply dist_eq_of_sq; simp))
    (by
      intro y ⟨hb, j, hj⟩
      have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj
      · rcases hj with hj | hj
        · refine ⟨map2_2, by simp, mkPlane (1 - y 1) (y 2),
            ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
          rw [map2_2_eq_L (by simp [halfL]; linarith)]; apply space_ext <;> simp [hj]
        · refine ⟨map2_0, by simp, mkPlane (1 + y 2) (y 1),
            ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
          rw [map2_0_eq_R (by simp [halfR]; linarith)]; apply space_ext <;> simp [hj]
      · rcases hj with hj | hj
        · refine ⟨map2_2, by simp, mkPlane (1 + y 0) (y 2),
            ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
          rw [map2_2_eq_R (by simp [halfR]; linarith)]; apply space_ext <;> simp [hj]
        · refine ⟨map2_1, by simp, mkPlane (2 - y 2) (y 0),
            ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
          rw [map2_1_eq_R (by simp [halfR]; linarith)]; apply space_ext <;> simp [hj]
      · rcases hj with hj | hj
        · refine ⟨map2_0, by simp, mkPlane (y 0) (y 1),
            ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
          rw [map2_0_eq_L (by simp [halfL]; linarith)]; apply space_ext <;> simp [hj]
        · refine ⟨map2_1, by simp, mkPlane (y 1) (y 0),
            ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
          rw [map2_1_eq_L (by simp [halfL]; linarith)]; apply space_ext <;> simp [hj])
  convert hmem using 1
  push_cast
  field_simp [Nat.cast_ne_zero.mpr hm.ne']
  ring

-- Exact k^2 tiling by (3/k) x (2/k) rectangles for any odd k >= 3!
private noncomputable def bridgeMap (k : ℕ) (p : Plane) : Space :=
  let s : ℝ := 1 / (k : ℝ)
  if p 1 ≤ s then mkSpace (p 0) (1 - s + p 1) 1
  else mkSpace (p 0) 1 (1 + s - p 1)

private lemma fold_bridgeMap (k : ℕ) (hk : 0 < k) :
    Fold (rect 0 (3 / (k : ℝ)) 0 (2 / (k : ℝ))) (bridgeMap k) := by
  classical
  set s : ℝ := 1 / (k : ℝ)
  let B1 : Set Plane := {p | p 1 ≤ s}
  let B2 : Set Plane := {p | s ≤ p 1}
  have h1 : ∀ x ∈ B1, bridgeMap k x = mkSpace (x 0) (1 - s + x 1) 1 := by
    intro x hx; unfold bridgeMap; exact if_pos hx
  have h2 : ∀ x ∈ B2, bridgeMap k x = mkSpace (x 0) 1 (1 + s - x 1) := by
    intro x hx; unfold bridgeMap; dsimp only; split_ifs with hlt
    · have heq : x 1 = s := le_antisymm hlt hx
      apply space_ext <;> simp [heq, s]
    · rfl
  apply fold_mono (S := Set.univ) _ (subset_univ _) (rect_isClosed _ _ _ _) (rect_convex _ _ _ _)
  refine fold_of_closed_convex_cover ({B1, B2} : Finset (Set Plane)) ?_ ?_ ?_ ?_
  · ext p
    simp only [mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton, mem_iUnion, exists_prop]
    rcases le_total (p 1) s with h | h
    · exact ⟨B1, Or.inl rfl, h⟩
    · exact ⟨B2, Or.inr rfl, h⟩
  · intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact isClosed_le (continuous_plane_coord 1) continuous_const
    · exact isClosed_le continuous_const (continuous_plane_coord 1)
  · intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · intro p hp q hq a b ha hb hab
      simp only [B1, mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
      calc a * p 1 + b * q 1
          ≤ a * s + b * s := add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
        _ = s := by linear_combination s * hab
    · intro p hp q hq a b ha hb hab
      simp only [B2, mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
      calc s = a * s + b * s := by linear_combination -s * hab
        _ ≤ a * p 1 + b * q 1 := add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
  · intro C hC x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · rw [h1 x hx, h1 y hy]; apply dist_eq_of_sq; simp
    · rw [h2 x hx, h2 y hy]; apply dist_eq_of_sq; simp; ring

private noncomputable def oddSqTiles (k : ℕ) : List (Plane → Space) :=
  let s : ℝ := 1 / (k : ℝ)
  let r : ℕ := (k - 3) / 2
  let tilesA1 : List (Plane → Space) :=
    (List.range k).flatMap fun (i : ℕ) =>
      (List.range r).map fun (j : ℕ) =>
        mapA ∘ (transIso ((3 * (i : ℝ)) * s) ((2 * (j : ℝ)) * s)).toFun
  let tilesA2 : List (Plane → Space) :=
    (List.range k).map fun (i : ℕ) =>
      mapA ∘ (swapTransIso ((2 * (i : ℝ)) * s) (((k - 3 : ℕ) : ℝ) * s)).toFun
  let tilesA3 : List (Plane → Space) :=
    [mapA ∘ (transIso ((2 * (k : ℝ)) * s) (((k - 3 : ℕ) : ℝ) * s)).toFun]
  let tilesA4 : List (Plane → Space) :=
    (List.range r).map fun (i : ℕ) =>
      mapA ∘ (swapTransIso (((2 * k + 3 + 2 * i : ℕ) : ℝ) * s) (((k - 3 : ℕ) : ℝ) * s)).toFun
  let tilesB1 : List (Plane → Space) :=
    (List.range k).flatMap fun (i : ℕ) =>
      (List.range r).map fun (j : ℕ) =>
        mapB ∘ (transIso ((3 * (i : ℝ)) * s) ((2 * (j : ℝ)) * s)).toFun
  let tilesB2 : List (Plane → Space) :=
    (List.range (3 * r + 3)).map fun (i : ℕ) =>
      mapB ∘ (swapTransIso ((2 * (i : ℝ)) * s) (((k - 3 : ℕ) : ℝ) * s)).toFun
  let tilesB3 : List (Plane → Space) :=
    [mapB ∘ (transIso (((3 * k - 3 : ℕ) : ℝ) * s) (((k - 3 : ℕ) : ℝ) * s)).toFun]
  tilesA1 ++ tilesA2 ++ tilesA3 ++ tilesA4 ++ tilesB1 ++ tilesB2 ++ tilesB3 ++ [bridgeMap k]

private lemma oddSqTiles_length {k : ℕ} (hk3 : 3 ≤ k) (hkodd : k % 2 = 1) :
    (oddSqTiles k).length = k * k := by
  set r : ℕ := (k - 3) / 2
  have hk_eq : k = 2 * r + 3 := by omega
  unfold oddSqTiles
  dsimp only
  simp only [List.length_append, List.length_flatMap, List.length_map, List.length_range,
    List.length_singleton, List.map_const', List.sum_replicate, smul_eq_mul]
  change k * r + k + 1 + r + k * r + (3 * r + 3) + 1 + 1 = k * k
  rw [hk_eq]
  ring

private lemma oddSqTiles_fold {k : ℕ} (hk : 0 < k) :
    ∀ g ∈ oddSqTiles k, Fold (rect 0 (3 / (k : ℝ)) 0 (2 / (k : ℝ))) g := by
  intro g hg
  have hA_iso : ∀ φ : PlaneIso, Fold (rect 0 (3 / (k : ℝ)) 0 (2 / (k : ℝ))) (mapA ∘ φ.toFun) :=
    fun φ => fold_comp_planeIso φ fold_mapA_univ (rect_isClosed _ _ _ _) (rect_convex _ _ _ _)
      (fun _ _ => trivial)
  have hB_iso : ∀ φ : PlaneIso, Fold (rect 0 (3 / (k : ℝ)) 0 (2 / (k : ℝ))) (mapB ∘ φ.toFun) :=
    fun φ => fold_comp_planeIso φ fold_mapB_univ (rect_isClosed _ _ _ _) (rect_convex _ _ _ _)
      (fun _ _ => trivial)
  unfold oddSqTiles at hg
  dsimp only at hg
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_singleton] at hg
  rcases hg with (((((((⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩) | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl) | rfl)
  · exact hA_iso _
  · exact hA_iso _
  · exact hA_iso _
  · exact hA_iso _
  · exact hB_iso _
  · exact hB_iso _
  · exact hB_iso _
  · exact fold_bridgeMap k hk

set_option maxHeartbeats 800000 in
private lemma oddSqTiles_cover_A {k : ℕ} (hk3 : 3 ≤ k) (hkodd : k % 2 = 1)
    {p : Plane} (hp : p ∈ rect 0 3 0 1) :
    ∃ g ∈ oddSqTiles k, ∃ x ∈ rect 0 (3 / (k : ℝ)) 0 (2 / (k : ℝ)), g x = mapA p := by
  rcases hp with ⟨hp0, hp1, hp2, hp3⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set s : ℝ := 1 / (k : ℝ)
  have hs_pos : 0 < s := by positivity
  have hks : (k : ℝ) * s = 1 := mul_one_div_cancel hk_pos.ne'
  set r : ℕ := (k - 3) / 2
  have hk_eq : k = 2 * r + 3 := by omega
  set u : ℝ := p 0 * (k : ℝ)
  set v : ℝ := p 1 * (k : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 3 * (k : ℝ) := by dsimp [u]; nlinarith
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ (k : ℝ) := by dsimp [v]; nlinarith
  have hp0_eq : p 0 = u * s := by dsimp [u, s]; field_simp [hk_pos.ne']
  have hp1_eq : p 1 = v * s := by dsimp [v, s]; field_simp [hk_pos.ne']
  have h3s : (3 : ℝ) / (k : ℝ) = 3 * s := by dsimp [s]; ring
  have h2s : (2 : ℝ) / (k : ℝ) = 2 * s := by dsimp [s]; ring
  by_cases hv_bot : v ≤ (2 * r : ℝ) ∧ 0 < r
  · rcases hv_bot with ⟨hv_le, hr_pos⟩
    let inat : ℕ := min (k - 1) ⌊u / 3⌋₊
    let jnat : ℕ := min (r - 1) ⌊v / 2⌋₊
    have hilt : inat < k := by omega
    have hjlt : jnat < r := by omega
    have hi_lo : 3 * (inat : ℝ) ≤ u := by
      have h1 : (inat : ℝ) ≤ (⌊u / 3⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
      have h2 : (⌊u / 3⌋₊ : ℝ) ≤ u / 3 := Nat.floor_le (by positivity)
      linarith
    have hi_hi : u ≤ 3 * ((inat : ℝ) + 1) := by
      by_cases hfl : ⌊u / 3⌋₊ < k - 1
      · rw [show inat = ⌊u / 3⌋₊ from Nat.min_eq_right hfl.le]
        linarith [Nat.lt_floor_add_one (u / 3)]
      · rw [show inat = k - 1 from Nat.min_eq_left (by omega)]
        have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
        linarith
    have hj_lo : 2 * (jnat : ℝ) ≤ v := by
      have h1 : (jnat : ℝ) ≤ (⌊v / 2⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
      have h2 : (⌊v / 2⌋₊ : ℝ) ≤ v / 2 := Nat.floor_le (by positivity)
      linarith
    have hj_hi : v ≤ 2 * ((jnat : ℝ) + 1) := by
      by_cases hfl : ⌊v / 2⌋₊ < r - 1
      · rw [show jnat = ⌊v / 2⌋₊ from Nat.min_eq_right hfl.le]
        linarith [Nat.lt_floor_add_one (v / 2)]
      · rw [show jnat = r - 1 from Nat.min_eq_left (by omega)]
        have : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr_pos
        linarith
    refine ⟨mapA ∘ (transIso ((3 * (inat : ℝ)) * s) ((2 * (jnat : ℝ)) * s)).toFun,
      ?_, mkPlane (p 0 - (3 * (inat : ℝ)) * s) (p 1 - (2 * (jnat : ℝ)) * s), ?_, ?_⟩
    · unfold oddSqTiles; dsimp only
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      left; left; left; left; left; left; left
      exact ⟨inat, hilt, jnat, hjlt, rfl⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [mkPlane_zero, mkPlane_one]
      · rw [hp0_eq]; nlinarith [hi_lo, hs_pos]
      · rw [hp0_eq, h3s]; nlinarith [hi_hi, hs_pos]
      · rw [hp1_eq]; nlinarith [hj_lo, hs_pos]
      · rw [hp1_eq, h2s]; nlinarith [hj_hi, hs_pos]
    · have hpt : (transIso ((3 * (inat : ℝ)) * s) ((2 * (jnat : ℝ)) * s)).toFun
          (mkPlane (p 0 - (3 * (inat : ℝ)) * s) (p 1 - (2 * (jnat : ℝ)) * s)) = p := by
        apply plane_ext <;> simp [transIso, affineIso]
      simp [hpt]
  · have hv_lo : ((k - 3 : ℕ) : ℝ) ≤ v := by
      have hksub : ((k - 3 : ℕ) : ℝ) = (2 * r : ℝ) := by exact_mod_cast (show k - 3 = 2 * r by omega)
      rw [hksub]
      by_cases hr0 : r = 0
      · simp [hr0]; linarith
      · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
        by_contra hlt
        exact hv_bot ⟨le_of_not_ge hlt, hr_pos⟩
    have hk3r : ((k - 3 : ℕ) : ℝ) + 3 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk3
    by_cases hu2 : u ≤ 2 * (k : ℝ)
    · let inat : ℕ := min (k - 1) ⌊u / 2⌋₊
      have hilt : inat < k := by omega
      have hi_lo : 2 * (inat : ℝ) ≤ u := by
        have h1 : (inat : ℝ) ≤ (⌊u / 2⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
        have h2 : (⌊u / 2⌋₊ : ℝ) ≤ u / 2 := Nat.floor_le (by positivity)
        linarith
      have hi_hi : u ≤ 2 * ((inat : ℝ) + 1) := by
        by_cases hfl : ⌊u / 2⌋₊ < k - 1
        · rw [show inat = ⌊u / 2⌋₊ from Nat.min_eq_right hfl.le]
          linarith [Nat.lt_floor_add_one (u / 2)]
        · rw [show inat = k - 1 from Nat.min_eq_left (by omega)]
          have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
          linarith
      refine ⟨mapA ∘ (swapTransIso ((2 * (inat : ℝ)) * s) (((k - 3 : ℕ) : ℝ) * s)).toFun,
        ?_, mkPlane (p 1 - ((k - 3 : ℕ) : ℝ) * s) (p 0 - (2 * (inat : ℝ)) * s), ?_, ?_⟩
      · unfold oddSqTiles; dsimp only
        simp only [List.mem_append, List.mem_map, List.mem_range]
        left; left; left; left; left; left; right; exact ⟨inat, hilt, rfl⟩
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [mkPlane_zero, mkPlane_one]
        · rw [hp1_eq]; nlinarith [hv_lo, hs_pos]
        · rw [hp1_eq, h3s]; nlinarith [hv1, hk3r, hs_pos]
        · rw [hp0_eq]; nlinarith [hi_lo, hs_pos]
        · rw [hp0_eq, h2s]; nlinarith [hi_hi, hs_pos]
      · have hpt : (swapTransIso ((2 * (inat : ℝ)) * s) (((k - 3 : ℕ) : ℝ) * s)).toFun
            (mkPlane (p 1 - ((k - 3 : ℕ) : ℝ) * s) (p 0 - (2 * (inat : ℝ)) * s)) = p := by
          apply plane_ext <;> simp [swapTransIso, affineIso]
        simp [hpt]
    · have hu2_ge : 2 * (k : ℝ) ≤ u := le_of_not_ge hu2
      by_cases hu3 : u ≤ 2 * (k : ℝ) + 3
      · by_cases hv_mid : v ≤ (k : ℝ) - 1
        · refine ⟨mapA ∘ (transIso ((2 * (k : ℝ)) * s) (((k - 3 : ℕ) : ℝ) * s)).toFun,
            ?_, mkPlane (p 0 - (2 * (k : ℝ)) * s) (p 1 - ((k - 3 : ℕ) : ℝ) * s), ?_, ?_⟩
          · unfold oddSqTiles; dsimp only
            simp only [List.mem_append, List.mem_singleton]
            left; left; left; left; left; right; rfl
          · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [mkPlane_zero, mkPlane_one]
            · rw [hp0_eq]; nlinarith [hu2_ge, hs_pos]
            · rw [hp0_eq, h3s]; nlinarith [hu3, hs_pos]
            · rw [hp1_eq]; nlinarith [hv_lo, hs_pos]
            · rw [hp1_eq, h2s]; nlinarith [hv_mid, hk3r, hs_pos]
          · have hpt : (transIso ((2 * (k : ℝ)) * s) (((k - 3 : ℕ) : ℝ) * s)).toFun
                (mkPlane (p 0 - (2 * (k : ℝ)) * s) (p 1 - ((k - 3 : ℕ) : ℝ) * s)) = p := by
              apply plane_ext <;> simp [transIso, affineIso]
            simp [hpt]
        · have hv_hi : (k : ℝ) - 1 ≤ v := le_of_not_ge hv_mid
          have hp0_ge2 : (2 : ℝ) ≤ p 0 := by
            have h := mul_le_mul_of_nonneg_right hu2_ge hs_pos.le
            rw [← hp0_eq] at h
            have h2k : 2 * (k : ℝ) * s = 2 := by linear_combination 2 * hks
            linarith
          have hp0_le : p 0 ≤ 2 + 3 * s := by
            have h := mul_le_mul_of_nonneg_right hu3 hs_pos.le
            rw [← hp0_eq] at h
            have h2k3 : (2 * (k : ℝ) + 3) * s = 2 + 3 * s := by linear_combination 2 * hks
            linarith
          have hp1_ge : 1 - s ≤ p 1 := by
            have h := mul_le_mul_of_nonneg_right hv_hi hs_pos.le
            rw [← hp1_eq] at h
            have hk1 : ((k : ℝ) - 1) * s = 1 - s := by linear_combination hks
            linarith
          refine ⟨bridgeMap k, ?_, mkPlane (p 0 - 2) (p 1 - (1 - s)), ?_, ?_⟩
          · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
          · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [mkPlane_zero, mkPlane_one]
            · linarith
            · rw [h3s]; linarith
            · linarith
            · rw [h2s]; linarith
          · have hle_s : (mkPlane (p 0 - 2) (p 1 - (1 - s))) 1 ≤ 1 / (k : ℝ) := by
              simp only [mkPlane_one]; dsimp [s]; linarith
            rw [mapA_eq_slab2 hp0_ge2]
            unfold bridgeMap; dsimp only
            rw [if_pos hle_s]
            apply space_ext <;> simp [s] <;> ring
      · have hr_pos : 0 < r := by
          by_contra hr0
          have hk3' : (k : ℝ) = 3 := by exact_mod_cast (show k = 3 by omega)
          linarith
        set w_u : ℝ := u - (2 * (k : ℝ) + 3)
        have hwu0 : 0 ≤ w_u := by dsimp [w_u]; linarith
        have hwu1 : w_u ≤ 2 * (r : ℝ) := by
          have : (k : ℝ) - 3 = 2 * (r : ℝ) := by exact_mod_cast (show k - 3 = 2 * r by omega)
          dsimp [w_u]; linarith
        let inat : ℕ := min (r - 1) ⌊w_u / 2⌋₊
        have hilt : inat < r := by omega
        have hi_lo : 2 * (inat : ℝ) ≤ w_u := by
          have h1 : (inat : ℝ) ≤ (⌊w_u / 2⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
          have h2 : (⌊w_u / 2⌋₊ : ℝ) ≤ w_u / 2 := Nat.floor_le (by positivity)
          linarith
        have hi_hi : w_u ≤ 2 * ((inat : ℝ) + 1) := by
          by_cases hfl : ⌊w_u / 2⌋₊ < r - 1
          · rw [show inat = ⌊w_u / 2⌋₊ from Nat.min_eq_right hfl.le]
            linarith [Nat.lt_floor_add_one (w_u / 2)]
          · rw [show inat = r - 1 from Nat.min_eq_left (by omega)]
            have : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr_pos
            linarith
        refine ⟨mapA ∘ (swapTransIso (((2 * k + 3 + 2 * inat : ℕ) : ℝ) * s)
            (((k - 3 : ℕ) : ℝ) * s)).toFun,
          ?_, mkPlane (p 1 - ((k - 3 : ℕ) : ℝ) * s)
              (p 0 - (((2 * k + 3 + 2 * inat : ℕ) : ℝ) * s)), ?_, ?_⟩
        · unfold oddSqTiles; dsimp only
          simp only [List.mem_append, List.mem_map, List.mem_range]
          left; left; left; left; right; exact ⟨inat, hilt, rfl⟩
        · have hcast : ((2 * k + 3 + 2 * inat : ℕ) : ℝ) = 2 * (k : ℝ) + 3 + 2 * (inat : ℝ) := by
            push_cast; ring
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [mkPlane_zero, mkPlane_one]
          · rw [hp1_eq]; nlinarith [hv_lo, hs_pos]
          · rw [hp1_eq, h3s]; nlinarith [hv1, hk3r, hs_pos]
          · rw [hp0_eq, hcast]; dsimp [w_u] at hi_lo; nlinarith [hi_lo, hs_pos]
          · rw [hp0_eq, hcast, h2s]; dsimp [w_u] at hi_hi; nlinarith [hi_hi, hs_pos]
        · have hpt : (swapTransIso (((2 * k + 3 + 2 * inat : ℕ) : ℝ) * s)
              (((k - 3 : ℕ) : ℝ) * s)).toFun
              (mkPlane (p 1 - ((k - 3 : ℕ) : ℝ) * s)
                (p 0 - (((2 * k + 3 + 2 * inat : ℕ) : ℝ) * s))) = p := by
            apply plane_ext <;> simp [swapTransIso, affineIso]
          exact congrArg mapA hpt

set_option maxHeartbeats 800000 in
private lemma oddSqTiles_cover_B {k : ℕ} (hk3 : 3 ≤ k) (hkodd : k % 2 = 1)
    {p : Plane} (hp : p ∈ rect 0 3 0 1) :
    ∃ g ∈ oddSqTiles k, ∃ x ∈ rect 0 (3 / (k : ℝ)) 0 (2 / (k : ℝ)), g x = mapB p := by
  rcases hp with ⟨hp0, hp1, hp2, hp3⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set s : ℝ := 1 / (k : ℝ)
  have hs_pos : 0 < s := by positivity
  have hks : (k : ℝ) * s = 1 := mul_one_div_cancel hk_pos.ne'
  set r : ℕ := (k - 3) / 2
  have hk_eq : k = 2 * r + 3 := by omega
  set u : ℝ := p 0 * (k : ℝ)
  set v : ℝ := p 1 * (k : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 3 * (k : ℝ) := by dsimp [u]; nlinarith
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ (k : ℝ) := by dsimp [v]; nlinarith
  have hp0_eq : p 0 = u * s := by dsimp [u, s]; field_simp [hk_pos.ne']
  have hp1_eq : p 1 = v * s := by dsimp [v, s]; field_simp [hk_pos.ne']
  have h3s : (3 : ℝ) / (k : ℝ) = 3 * s := by dsimp [s]; ring
  have h2s : (2 : ℝ) / (k : ℝ) = 2 * s := by dsimp [s]; ring
  by_cases hv_bot : v ≤ (2 * r : ℝ) ∧ 0 < r
  · rcases hv_bot with ⟨hv_le, hr_pos⟩
    let inat : ℕ := min (k - 1) ⌊u / 3⌋₊
    let jnat : ℕ := min (r - 1) ⌊v / 2⌋₊
    have hilt : inat < k := by omega
    have hjlt : jnat < r := by omega
    have hi_lo : 3 * (inat : ℝ) ≤ u := by
      have h1 : (inat : ℝ) ≤ (⌊u / 3⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
      have h2 : (⌊u / 3⌋₊ : ℝ) ≤ u / 3 := Nat.floor_le (by positivity)
      linarith
    have hi_hi : u ≤ 3 * ((inat : ℝ) + 1) := by
      by_cases hfl : ⌊u / 3⌋₊ < k - 1
      · rw [show inat = ⌊u / 3⌋₊ from Nat.min_eq_right hfl.le]
        linarith [Nat.lt_floor_add_one (u / 3)]
      · rw [show inat = k - 1 from Nat.min_eq_left (by omega)]
        have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
        linarith
    have hj_lo : 2 * (jnat : ℝ) ≤ v := by
      have h1 : (jnat : ℝ) ≤ (⌊v / 2⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
      have h2 : (⌊v / 2⌋₊ : ℝ) ≤ v / 2 := Nat.floor_le (by positivity)
      linarith
    have hj_hi : v ≤ 2 * ((jnat : ℝ) + 1) := by
      by_cases hfl : ⌊v / 2⌋₊ < r - 1
      · rw [show jnat = ⌊v / 2⌋₊ from Nat.min_eq_right hfl.le]
        linarith [Nat.lt_floor_add_one (v / 2)]
      · rw [show jnat = r - 1 from Nat.min_eq_left (by omega)]
        have : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr_pos
        linarith
    refine ⟨mapB ∘ (transIso ((3 * (inat : ℝ)) * s) ((2 * (jnat : ℝ)) * s)).toFun,
      ?_, mkPlane (p 0 - (3 * (inat : ℝ)) * s) (p 1 - (2 * (jnat : ℝ)) * s), ?_, ?_⟩
    · unfold oddSqTiles; dsimp only
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      left; left; left; right
      exact ⟨inat, hilt, jnat, hjlt, rfl⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [mkPlane_zero, mkPlane_one]
      · rw [hp0_eq]; nlinarith [hi_lo, hs_pos]
      · rw [hp0_eq, h3s]; nlinarith [hi_hi, hs_pos]
      · rw [hp1_eq]; nlinarith [hj_lo, hs_pos]
      · rw [hp1_eq, h2s]; nlinarith [hj_hi, hs_pos]
    · have hpt : (transIso ((3 * (inat : ℝ)) * s) ((2 * (jnat : ℝ)) * s)).toFun
          (mkPlane (p 0 - (3 * (inat : ℝ)) * s) (p 1 - (2 * (jnat : ℝ)) * s)) = p := by
        apply plane_ext <;> simp [transIso, affineIso]
      simp [hpt]
  · have hv_lo : ((k - 3 : ℕ) : ℝ) ≤ v := by
      have hksub : ((k - 3 : ℕ) : ℝ) = (2 * r : ℝ) := by exact_mod_cast (show k - 3 = 2 * r by omega)
      rw [hksub]
      by_cases hr0 : r = 0
      · simp [hr0]; linarith
      · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
        by_contra hlt
        exact hv_bot ⟨le_of_not_ge hlt, hr_pos⟩
    have hk3r : ((k - 3 : ℕ) : ℝ) + 3 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk3
    by_cases hu_left : u ≤ ((3 * k - 3 : ℕ) : ℝ)
    · let M : ℕ := 3 * r + 3
      have hM_pos : 0 < M := by omega
      have h2M : (2 * (M : ℝ)) = ((3 * k - 3 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * M = 3 * k - 3 by omega)
      let inat : ℕ := min (M - 1) ⌊u / 2⌋₊
      have hilt : inat < M := by omega
      have hi_lo : 2 * (inat : ℝ) ≤ u := by
        have h1 : (inat : ℝ) ≤ (⌊u / 2⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
        have h2 : (⌊u / 2⌋₊ : ℝ) ≤ u / 2 := Nat.floor_le (by positivity)
        linarith
      have hi_hi : u ≤ 2 * ((inat : ℝ) + 1) := by
        by_cases hfl : ⌊u / 2⌋₊ < M - 1
        · rw [show inat = ⌊u / 2⌋₊ from Nat.min_eq_right hfl.le]
          linarith [Nat.lt_floor_add_one (u / 2)]
        · rw [show inat = M - 1 from Nat.min_eq_left (by omega)]
          have : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM_pos
          linarith
      refine ⟨mapB ∘ (swapTransIso ((2 * (inat : ℝ)) * s) (((k - 3 : ℕ) : ℝ) * s)).toFun,
        ?_, mkPlane (p 1 - ((k - 3 : ℕ) : ℝ) * s) (p 0 - (2 * (inat : ℝ)) * s), ?_, ?_⟩
      · unfold oddSqTiles; dsimp only
        simp only [List.mem_append, List.mem_map, List.mem_range]
        left; left; right; exact ⟨inat, hilt, rfl⟩
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [mkPlane_zero, mkPlane_one]
        · rw [hp1_eq]; nlinarith [hv_lo, hs_pos]
        · rw [hp1_eq, h3s]; nlinarith [hv1, hk3r, hs_pos]
        · rw [hp0_eq]; nlinarith [hi_lo, hs_pos]
        · rw [hp0_eq, h2s]; nlinarith [hi_hi, hs_pos]
      · have hpt : (swapTransIso ((2 * (inat : ℝ)) * s) (((k - 3 : ℕ) : ℝ) * s)).toFun
            (mkPlane (p 1 - ((k - 3 : ℕ) : ℝ) * s) (p 0 - (2 * (inat : ℝ)) * s)) = p := by
          apply plane_ext <;> simp [swapTransIso, affineIso]
        simp [hpt]
    · have hu_ge : ((3 * k - 3 : ℕ) : ℝ) ≤ u := le_of_not_ge hu_left
      have h3k3 : ((3 * k - 3 : ℕ) : ℝ) + 3 = 3 * (k : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 3 ≤ 3 * k)
      by_cases hv_mid : v ≤ (k : ℝ) - 1
      · refine ⟨mapB ∘ (transIso (((3 * k - 3 : ℕ) : ℝ) * s) (((k - 3 : ℕ) : ℝ) * s)).toFun,
          ?_, mkPlane (p 0 - ((3 * k - 3 : ℕ) : ℝ) * s) (p 1 - ((k - 3 : ℕ) : ℝ) * s), ?_, ?_⟩
        · unfold oddSqTiles; dsimp only
          simp only [List.mem_append, List.mem_singleton]
          left; right; rfl
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [mkPlane_zero, mkPlane_one]
          · rw [hp0_eq]; exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hu_ge hs_pos.le)
          · rw [hp0_eq, h3s]
            have h := mul_le_mul_of_nonneg_right (show u - ((3 * k - 3 : ℕ) : ℝ) ≤ 3 by linarith) hs_pos.le
            linarith
          · rw [hp1_eq]; exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hv_lo hs_pos.le)
          · rw [hp1_eq, h2s]
            have h := mul_le_mul_of_nonneg_right (show v - ((k - 3 : ℕ) : ℝ) ≤ 2 by linarith) hs_pos.le
            linarith
        · have hpt : (transIso (((3 * k - 3 : ℕ) : ℝ) * s) (((k - 3 : ℕ) : ℝ) * s)).toFun
              (mkPlane (p 0 - ((3 * k - 3 : ℕ) : ℝ) * s) (p 1 - ((k - 3 : ℕ) : ℝ) * s)) = p := by
            apply plane_ext <;> simp [transIso, affineIso]
          simp [hpt]
      · have hv_hi : (k : ℝ) - 1 ≤ v := le_of_not_ge hv_mid
        have hp0_ge : 3 - 3 * s ≤ p 0 := by
          have h1 : 3 * (k : ℝ) - 3 ≤ u := by linarith
          have h2 := mul_le_mul_of_nonneg_right h1 hs_pos.le
          rw [← hp0_eq] at h2; linarith [show (3 * (k : ℝ) - 3) * s = 3 - 3 * s by linarith [hks]]
        have hp1_ge : 1 - s ≤ p 1 := by
          have h2 := mul_le_mul_of_nonneg_right hv_hi hs_pos.le
          rw [← hp1_eq] at h2; linarith [show ((k : ℝ) - 1) * s = 1 - s by linarith [hks]]
        have h2p : (2 : ℝ) ≤ p 0 := by
          have hk3_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
          have h3s_le1 : 3 * s ≤ 1 := by
            have := mul_le_mul_of_nonneg_right hk3_r hs_pos.le
            linarith [hks]
          linarith
        refine ⟨bridgeMap k, ?_, mkPlane (3 - p 0) (1 + s - p 1), ?_, ?_⟩
        · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [mkPlane_zero, mkPlane_one]
          · linarith
          · rw [h3s]; linarith
          · linarith
          · rw [h2s]; linarith
        · rw [mapB_eq_slab2 h2p]
          unfold bridgeMap; dsimp only
          by_cases hle : (mkPlane (3 - p 0) (1 + s - p 1)) 1 ≤ 1 / (k : ℝ)
          · rw [if_pos hle]
            have heq : p 1 = 1 := by simp only [mkPlane_one] at hle; dsimp [s] at hle; linarith
            apply space_ext <;> simp [heq, s]
          · rw [if_neg hle]
            apply space_ext <;> simp [s] <;> ring

private lemma feasible_of_odd_sq_dvd {n k : ℕ} (hn : 0 < n) (hk3 : 3 ≤ k) (hkodd : k % 2 = 1)
    (hdvd : k * k ∣ n) :
    6 / (n : ℝ) ∈ feasible n := by
  rcases hdvd with ⟨m, rfl⟩
  have hm : 0 < m := Nat.pos_of_mul_pos_left hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hL : (0 : ℝ) < 3 / (k : ℝ) := by positivity
  have hW : (0 : ℝ) < 2 / (k : ℝ) := by positivity
  have hmem := feasible_mul_slice_y hL hW hm (oddSqTiles k)
    (oddSqTiles_length hk3 hkodd) (oddSqTiles_fold (by omega))
    (by
      intro y hy
      rcases surface_covered_by_mapA_mapB hy with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact oddSqTiles_cover_A hk3 hkodd hp
      · exact oddSqTiles_cover_B hk3 hkodd hp)
  convert hmem using 1
  push_cast
  field_simp [hk_pos.ne', Nat.cast_ne_zero.mpr hm.ne']
  ring

private lemma feasible_of_not_squarefree {n : ℕ} (hn : 0 < n) (hns : ¬ Squarefree n) :
    6 / (n : ℝ) ∈ feasible n := by
  rw [Squarefree] at hns
  push_neg at hns
  obtain ⟨x, hx_dvd, hx_nu⟩ := hns
  have hx_ne0 : x ≠ 0 := by
    intro h0; subst h0; simp at hx_dvd; omega
  have hx_ne1 : x ≠ 1 := fun h1 => hx_nu (by simp [h1])
  have hx_ge2 : 2 ≤ x := by omega
  let p : ℕ := x.minFac
  have hp_prime : p.Prime := Nat.minFac_prime hx_ne1
  have hp_dvd_x : p ∣ x := Nat.minFac_dvd x
  have hp2_dvd : p * p ∣ n := dvd_trans (mul_dvd_mul hp_dvd_x hp_dvd_x) hx_dvd
  by_cases hp2 : p = 2
  · exact feasible_of_two_dvd hn (dvd_trans (by rw [hp2]; exact dvd_mul_right 2 2) hp2_dvd)
  · have hp_odd : p % 2 = 1 := by
      have h2 := hp_prime.eq_two_or_odd
      exact h2.resolve_left hp2
    have hp_ge3 : 3 ≤ p := by
      have := hp_prime.two_le; omega
    exact feasible_of_odd_sq_dvd hn hp_ge3 hp_odd hp2_dvd

/-! ### Section 6: Upper bound via arbitrarily thin single ribbon -/

-- 2D zigzag ribbon of width w = 1/m (for even m >= 2) covering rect 0 3 0 1
private noncomputable def zzPeriod (m : ℕ) : ℝ := 3 + 2 / (m : ℝ)

private noncomputable def zzHalfLen (m : ℕ) : ℝ :=
  ((m - 1 : ℕ) : ℝ) * zzPeriod m + 3

private noncomputable def zigZag (m : ℕ) (p : Plane) : Plane :=
  let w : ℝ := 1 / (m : ℝ)
  let P : ℝ := zzPeriod m
  let r : ℕ := min (m - 1) ⌊p 0 / P⌋₊
  let up : ℝ := p 0 - (r : ℝ) * P
  if up ≤ 3 then
    if r % 2 = 0 then mkPlane up ((r : ℝ) * w + p 1)
    else mkPlane (3 - up) (((r : ℝ) + 1) * w - p 1)
  else
    let u : ℝ := up - 3
    if r % 2 = 0 then
      if u ≤ p 1 then mkPlane (3 + u) ((r : ℝ) * w + p 1)
      else if u ≤ 2 * w - p 1 then mkPlane (3 + p 1) ((r : ℝ) * w + u)
      else mkPlane (3 + (2 * w - u)) (((r : ℝ) + 2) * w - p 1)
    else
      if u ≤ w - p 1 then mkPlane (-u) (((r : ℝ) + 1) * w - p 1)
      else if u ≤ w + p 1 then mkPlane (p 1 - w) ((r : ℝ) * w + u)
      else mkPlane (u - 2 * w) (((r : ℝ) + 1) * w + p 1)

private noncomputable def singleRibbon (m : ℕ) (p : Plane) : Space :=
  let Lh : ℝ := zzHalfLen m
  if p 0 ≤ Lh then
    mapA (zigZag m p)
  else if p 0 ≤ Lh + 2 then
    let u : ℝ := p 0 - Lh
    if u ≤ 1 then mkSpace (1 - u) (1 - p 1) 0
    else if u ≤ 1 + p 1 then mkSpace 0 (1 - p 1) (u - 1)
    else mkSpace 0 (2 - u) (p 1)
  else
    mapB (zigZag m (mkPlane (p 0 - (Lh + 2)) (p 1)))

private lemma zigZag_on_pass {m : ℕ} (hm : 2 ≤ m) (r : ℕ) (hr : r < m)
    {p : Plane} (hp0 : (r : ℝ) * zzPeriod m ≤ p 0) (hp1 : p 0 ≤ (r : ℝ) * zzPeriod m + 3)
    (ht0 : 0 ≤ p 1) (ht1 : p 1 ≤ 1 / (m : ℝ)) :
    zigZag m p =
      if r % 2 = 0 then mkPlane (p 0 - (r : ℝ) * zzPeriod m) ((r : ℝ) * (1 / (m : ℝ)) + p 1)
      else mkPlane (3 - (p 0 - (r : ℝ) * zzPeriod m)) (((r : ℝ) + 1) * (1 / (m : ℝ)) - p 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set w : ℝ := 1 / (m : ℝ)
  have hw_pos : 0 < w := by positivity
  set P : ℝ := zzPeriod m
  have hP_pos : 0 < P := by dsimp [P, zzPeriod]; positivity
  have hfl : ⌊p 0 / P⌋₊ = r := by
    rw [Nat.floor_eq_iff (div_nonneg (by nlinarith) hP_pos.le)]
    constructor
    · exact (le_div_iff₀ hP_pos).mpr (by linarith)
    · rw [div_lt_iff₀ hP_pos]
      have hP_gt : 3 < P := by dsimp [P, zzPeriod]; linarith [show (0 : ℝ) < 2 / (m : ℝ) by positivity]
      linarith
  have hrmin : min (m - 1) ⌊p 0 / P⌋₊ = r := by rw [hfl]; omega
  unfold zigZag
  dsimp only [P, w]
  rw [show min (m - 1) ⌊p 0 / zzPeriod m⌋₊ = r from hrmin]
  have hup : p 0 - (r : ℝ) * zzPeriod m ≤ 3 := by linarith
  rw [if_pos hup]

private lemma zigZag_on_uturn_even {m : ℕ} (hm : 2 ≤ m) (r : ℕ) (hr : r + 1 < m) (heven : r % 2 = 0)
    {p : Plane} (hp0 : (r : ℝ) * zzPeriod m + 3 ≤ p 0) (hp1 : p 0 ≤ ((r : ℝ) + 1) * zzPeriod m)
    (ht0 : 0 ≤ p 1) (ht1 : p 1 ≤ 1 / (m : ℝ)) :
    let u := p 0 - ((r : ℝ) * zzPeriod m + 3)
    let w := 1 / (m : ℝ)
    zigZag m p =
      if u ≤ p 1 then mkPlane (3 + u) ((r : ℝ) * w + p 1)
      else if u ≤ 2 * w - p 1 then mkPlane (3 + p 1) ((r : ℝ) * w + u)
      else mkPlane (3 + (2 * w - u)) (((r : ℝ) + 2) * w - p 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set w : ℝ := 1 / (m : ℝ)
  have hw_pos : 0 < w := by positivity
  set P : ℝ := zzPeriod m
  have hP_pos : 0 < P := by dsimp [P, zzPeriod]; positivity
  by_cases htop : p 0 = ((r : ℝ) + 1) * P
  · have hpass := zigZag_on_pass hm (r + 1) hr (p := p)
      (by push_cast; linarith) (by push_cast; linarith) ht0 ht1
    have hodd : (r + 1) % 2 ≠ 0 := by omega
    rw [hpass, if_neg hodd]
    dsimp only
    have hu_eq : p 0 - ((r : ℝ) * P + 3) = 2 * w := by
      rw [htop]; dsimp [P, zzPeriod, w]; ring
    rw [hu_eq]
    have hp0_sub : p 0 - ((r + 1 : ℕ) : ℝ) * zzPeriod m = 0 := by
      rw [htop]; push_cast; dsimp [P]; ring
    split_ifs with h1 h2
    · linarith
    · have ht_zero : p 1 = 0 := by linarith
      apply plane_ext
      · simp only [mkPlane_zero, hp0_sub, ht_zero]; ring
      · simp only [mkPlane_one, ht_zero]; push_cast; dsimp [w]; ring
    · apply plane_ext
      · simp only [mkPlane_zero, hp0_sub]; ring
      · simp only [mkPlane_one]; push_cast; dsimp [w]; ring
  · have hlt_top : p 0 < ((r : ℝ) + 1) * P := lt_of_le_of_ne hp1 htop
    have hfl : ⌊p 0 / P⌋₊ = r := by
      rw [Nat.floor_eq_iff (div_nonneg (by nlinarith) hP_pos.le)]
      exact ⟨(le_div_iff₀ hP_pos).mpr (by linarith), (div_lt_iff₀ hP_pos).mpr (by linarith)⟩
    have hrmin : min (m - 1) ⌊p 0 / P⌋₊ = r := by rw [hfl]; omega
    unfold zigZag
    dsimp only [P, w]
    rw [show min (m - 1) ⌊p 0 / zzPeriod m⌋₊ = r from hrmin]
    by_cases hbot : p 0 - (r : ℝ) * zzPeriod m ≤ 3
    · have heq : p 0 = (r : ℝ) * zzPeriod m + 3 := by linarith
      rw [if_pos hbot, if_pos heven]
      have hu0 : p 0 - ((r : ℝ) * zzPeriod m + 3) = 0 := by linarith
      rw [hu0, if_pos ht0]
      apply plane_ext <;> simp [heq]
    · rw [if_neg hbot, if_pos heven]
      have hu_eq : p 0 - (r : ℝ) * zzPeriod m - 3 = p 0 - ((r : ℝ) * zzPeriod m + 3) := by ring
      rw [hu_eq]

private lemma zigZag_on_uturn_odd {m : ℕ} (hm : 2 ≤ m) (r : ℕ) (hr : r + 1 < m) (hodd : r % 2 = 1)
    {p : Plane} (hp0 : (r : ℝ) * zzPeriod m + 3 ≤ p 0) (hp1 : p 0 ≤ ((r : ℝ) + 1) * zzPeriod m)
    (ht0 : 0 ≤ p 1) (ht1 : p 1 ≤ 1 / (m : ℝ)) :
    let u := p 0 - ((r : ℝ) * zzPeriod m + 3)
    let w := 1 / (m : ℝ)
    zigZag m p =
      if u ≤ w - p 1 then mkPlane (-u) (((r : ℝ) + 1) * w - p 1)
      else if u ≤ w + p 1 then mkPlane (p 1 - w) ((r : ℝ) * w + u)
      else mkPlane (u - 2 * w) (((r : ℝ) + 1) * w + p 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set w : ℝ := 1 / (m : ℝ)
  have hw_pos : 0 < w := by positivity
  set P : ℝ := zzPeriod m
  have hP_pos : 0 < P := by dsimp [P, zzPeriod]; positivity
  by_cases htop : p 0 = ((r : ℝ) + 1) * P
  · have hpass := zigZag_on_pass hm (r + 1) hr (p := p)
      (by push_cast; linarith) (by push_cast; linarith) ht0 ht1
    have hev : (r + 1) % 2 = 0 := by omega
    rw [hpass, if_pos hev]
    dsimp only
    have hu_eq : p 0 - ((r : ℝ) * P + 3) = 2 * w := by
      rw [htop]; dsimp [P, zzPeriod, w]; ring
    rw [hu_eq]
    have hp0_sub : p 0 - ((r + 1 : ℕ) : ℝ) * zzPeriod m = 0 := by
      rw [htop]; push_cast; dsimp [P]; ring
    split_ifs with h1 h2
    · linarith
    · have ht_w : p 1 = w := by linarith
      apply plane_ext
      · simp only [mkPlane_zero, hp0_sub, ht_w]; ring
      · simp only [mkPlane_one, ht_w]; push_cast; dsimp [w]; ring
    · apply plane_ext
      · simp only [mkPlane_zero, hp0_sub]; ring
      · simp only [mkPlane_one]; push_cast; dsimp [w]
  · have hlt_top : p 0 < ((r : ℝ) + 1) * P := lt_of_le_of_ne hp1 htop
    have hfl : ⌊p 0 / P⌋₊ = r := by
      rw [Nat.floor_eq_iff (div_nonneg (by nlinarith) hP_pos.le)]
      exact ⟨(le_div_iff₀ hP_pos).mpr (by linarith), (div_lt_iff₀ hP_pos).mpr (by linarith)⟩
    have hrmin : min (m - 1) ⌊p 0 / P⌋₊ = r := by rw [hfl]; omega
    unfold zigZag
    dsimp only [P, w]
    rw [show min (m - 1) ⌊p 0 / zzPeriod m⌋₊ = r from hrmin]
    have hne0 : r % 2 ≠ 0 := by omega
    by_cases hbot : p 0 - (r : ℝ) * zzPeriod m ≤ 3
    · have heq : p 0 = (r : ℝ) * zzPeriod m + 3 := by linarith
      rw [if_pos hbot, if_neg hne0]
      have hu0 : p 0 - ((r : ℝ) * zzPeriod m + 3) = 0 := by linarith
      rw [hu0, if_pos (by linarith)]
      apply plane_ext <;> simp [heq]
    · rw [if_neg hbot, if_neg hne0]
      have hu_eq : p 0 - (r : ℝ) * zzPeriod m - 3 = p 0 - ((r : ℝ) * zzPeriod m + 3) := by ring
      rw [hu_eq]

-- Helper to prove Fold (S) (M ∘ Z) when S is covered by closed convex panels on each of which Z agrees with a PlaneIso
private lemma fold_comp_piecewise_iso {S : Set Plane} {Z : Plane → Plane} {M : Plane → Space}
    (hM : Fold Set.univ M)
    (pieces : List (Set Plane × PlaneIso))
    (hcov : S = ⋃ pc ∈ pieces, pc.1)
    (hspec : ∀ pc ∈ pieces, IsClosed pc.1 ∧ Convex ℝ pc.1 ∧ ∀ p ∈ pc.1, Z p = pc.2.toFun p) :
    Fold S (M ∘ Z) := by
  classical
  have hpiece : ∀ pc ∈ pieces, Fold pc.1 (M ∘ Z) := by
    intro pc hpc
    obtain ⟨hcl, hcv, hag⟩ := hspec pc hpc
    have hfold_iso : Fold pc.1 (M ∘ pc.2.toFun) :=
      fold_comp_planeIso pc.2 hM hcl hcv (fun _ _ => trivial)
    rcases hfold_iso with ⟨_, panels, hp_cov, hp_spec⟩
    refine fold_of_closed_convex_cover panels hp_cov
      (fun C hC => (hp_spec C hC).1)
      (fun C hC => (hp_spec C hC).2.1)
      (fun C hC x hx y hy => ?_)
    have hxpc : x ∈ pc.1 := by rw [hp_cov]; exact mem_iUnion₂.mpr ⟨C, hC, hx⟩
    have hypc : y ∈ pc.1 := by rw [hp_cov]; exact mem_iUnion₂.mpr ⟨C, hC, hy⟩
    simp only [Function.comp_apply, hag x hxpc, hag y hypc]
    exact (hp_spec C hC).2.2 x hx y hy
  -- Induct over pieces
  suffices h : ∀ (l : List (Set Plane × PlaneIso)),
      (∀ pc ∈ l, IsClosed pc.1 ∧ Fold pc.1 (M ∘ Z)) →
      IsClosed (⋃ pc ∈ l, pc.1) ∧ Fold (⋃ pc ∈ l, pc.1) (M ∘ Z) by
    rw [hcov]
    exact (h pieces (fun pc hpc => ⟨(hspec pc hpc).1, hpiece pc hpc⟩)).2
  intro l hl
  induction l with
  | nil =>
    simp only [List.not_mem_nil, iUnion_of_empty, iUnion_empty]
    refine ⟨isClosed_empty, continuousOn_empty _, ∅, by simp, by simp⟩
  | cons a t ih =>
    have ha := hl a List.mem_cons_self
    have ht := ih (fun pc hpc => hl pc (List.mem_cons_of_mem a hpc))
    have hunion : (⋃ pc ∈ a :: t, pc.1) = a.1 ∪ (⋃ pc ∈ t, pc.1) := by
      ext x; simp
    rw [hunion]
    exact ⟨ha.1.union ht.1, fold_union_of_closed ha.2 ht.2 ha.1 ht.1⟩

-- Build the closed convex polygon pieces of zigZag m on rect 0 (zzHalfLen m) 0 (1/m)
private lemma fold_map_comp_zigZag {m : ℕ} (hm : 2 ≤ m) {M : Plane → Space} (hM : Fold Set.univ M) :
    Fold (rect 0 (zzHalfLen m) 0 (1 / (m : ℝ))) (M ∘ zigZag m) := by
  set w : ℝ := 1 / (m : ℝ)
  set P : ℝ := zzPeriod m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hw_pos : 0 < w := by positivity
  have hP_pos : 0 < P := by dsimp [P, zzPeriod]; positivity
  -- Pass pieces for r ∈ 0..m-1
  let passPieces : List (Set Plane × PlaneIso) :=
    (List.range m).map fun (r : ℕ) =>
      let S := rect ((r : ℝ) * P) ((r : ℝ) * P + 3) 0 w
      let φ := if r % 2 = 0 then
        affineIso 1 1 false (-(r : ℝ) * P) ((r : ℝ) * w) (by norm_num) (by norm_num)
      else
        affineIso (-1) (-1) false (3 + (r : ℝ) * P) (((r : ℝ) + 1) * w) (by norm_num) (by norm_num)
      (S, φ)
  -- U-turn pieces for r ∈ 0..m-2 (3 triangles/trapezoids per U-turn!)
  let uturnPieces : List (Set Plane × PlaneIso) :=
    (List.range (m - 1)).flatMap fun (r : ℕ) =>
      let s0 : ℝ := (r : ℝ) * P + 3
      let s1 : ℝ := ((r : ℝ) + 1) * P
      if r % 2 = 0 then
        [ ({p ∈ rect s0 s1 0 w | p 0 - s0 ≤ p 1},
            affineIso 1 1 false (3 - s0) ((r : ℝ) * w) (by norm_num) (by norm_num)),
          ({p ∈ rect s0 s1 0 w | p 1 ≤ p 0 - s0 ∧ p 0 - s0 ≤ 2 * w - p 1},
            affineIso 1 1 true 3 ((r : ℝ) * w - s0) (by norm_num) (by norm_num)),
          ({p ∈ rect s0 s1 0 w | 2 * w - p 1 ≤ p 0 - s0},
            affineIso (-1) (-1) false (3 + 2 * w + s0) (((r : ℝ) + 2) * w) (by norm_num) (by norm_num)) ]
      else
        [ ({p ∈ rect s0 s1 0 w | p 0 - s0 ≤ w - p 1},
            affineIso (-1) (-1) false s0 (((r : ℝ) + 1) * w) (by norm_num) (by norm_num)),
          ({p ∈ rect s0 s1 0 w | w - p 1 ≤ p 0 - s0 ∧ p 0 - s0 ≤ w + p 1},
            affineIso 1 1 true (-w) ((r : ℝ) * w - s0) (by norm_num) (by norm_num)),
          ({p ∈ rect s0 s1 0 w | w + p 1 ≤ p 0 - s0},
            affineIso 1 1 false (-s0 - 2 * w) (((r : ℝ) + 1) * w) (by norm_num) (by norm_num)) ]
  let pieces := passPieces ++ uturnPieces
  apply fold_comp_piecewise_iso hM pieces
  · -- Cover check: rect 0 (zzHalfLen m) 0 w = ⋃ pc ∈ pieces, pc.1
    ext p
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hp0, hp1, ht0, ht1⟩
      let rnat : ℕ := min (m - 1) ⌊p 0 / P⌋₊
      have hrlt : rnat < m := by omega
      have hr_lo : (rnat : ℝ) * P ≤ p 0 := by
        have h1 : (rnat : ℝ) ≤ (⌊p 0 / P⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
        have h2 : (⌊p 0 / P⌋₊ : ℝ) ≤ p 0 / P := Nat.floor_le (div_nonneg hp0 hP_pos.le)
        exact (le_div_iff₀ hP_pos).mp (h1.trans h2)
      by_cases hpass : p 0 ≤ (rnat : ℝ) * P + 3
      · refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨rnat, List.mem_range.mpr hrlt, rfl⟩), ?_⟩
        exact ⟨hr_lo, hpass, ht0, ht1⟩
      · have hrm1 : rnat < m - 1 := by
          by_contra hge
          have heq : rnat = m - 1 := by omega
          rw [heq] at hpass
          dsimp [zzHalfLen, P] at hp1
          linarith
        have hfl_eq : ⌊p 0 / P⌋₊ = rnat := by
          have : rnat = ⌊p 0 / P⌋₊ := by
            by_contra hne
            have : rnat = m - 1 := Nat.min_eq_left (by omega)
            omega
          exact this.symm
        have hr_hi : p 0 ≤ ((rnat : ℝ) + 1) * P := by
          have := Nat.lt_floor_add_one (p 0 / P)
          rw [hfl_eq] at this
          exact ((div_lt_iff₀ hP_pos).mp this).le
        have hrect : p ∈ rect ((rnat : ℝ) * P + 3) (((rnat : ℝ) + 1) * P) 0 w :=
          ⟨le_of_not_ge hpass, hr_hi, ht0, ht1⟩
        set s0 : ℝ := (rnat : ℝ) * P + 3
        by_cases hev : rnat % 2 = 0
        · by_cases c1 : p 0 - s0 ≤ p 1
          · refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨rnat, List.mem_range.mpr hrm1,
              by simp only [hev, ↓reduceIte, List.mem_cons]; left; rfl⟩), ?_⟩
            exact ⟨hrect, c1⟩
          · by_cases c2 : p 0 - s0 ≤ 2 * w - p 1
            · refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨rnat, List.mem_range.mpr hrm1,
                by simp only [hev, ↓reduceIte, List.mem_cons]; right; left; rfl⟩), ?_⟩
              exact ⟨hrect, le_of_not_ge c1, c2⟩
            · refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨rnat, List.mem_range.mpr hrm1,
                by simp only [hev, ↓reduceIte, List.mem_cons]; right; right; left; rfl⟩), ?_⟩
              exact ⟨hrect, le_of_not_ge c2⟩
        · by_cases c1 : p 0 - s0 ≤ w - p 1
          · refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨rnat, List.mem_range.mpr hrm1,
              by simp only [hev, ↓reduceIte, List.mem_cons]; left; rfl⟩), ?_⟩
            exact ⟨hrect, c1⟩
          · by_cases c2 : p 0 - s0 ≤ w + p 1
            · refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨rnat, List.mem_range.mpr hrm1,
                by simp only [hev, ↓reduceIte, List.mem_cons]; right; left; rfl⟩), ?_⟩
              exact ⟨hrect, le_of_not_ge c1, c2⟩
            · refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨rnat, List.mem_range.mpr hrm1,
                by simp only [hev, ↓reduceIte, List.mem_cons]; right; right; left; rfl⟩), ?_⟩
              exact ⟨hrect, le_of_not_ge c2⟩
    · rintro ⟨pc, hpc, hmem⟩
      simp only [pieces, passPieces, uturnPieces, List.mem_append, List.mem_map, List.mem_flatMap,
        List.mem_range] at hpc
      rcases hpc with ⟨r, hrlt, rfl⟩ | ⟨r, hrlt, hr_mem⟩
      · rcases hmem with ⟨h0, h1, h2, h3⟩
        have hrle : (r : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt hrlt
        refine ⟨by nlinarith, ?_, h2, h3⟩
        dsimp [zzHalfLen]; nlinarith
      · have hr_le : (r : ℝ) + 1 ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hrlt
        have hsub : pc.1 ⊆ rect ((r : ℝ) * P + 3) (((r : ℝ) + 1) * P) 0 w := by
          split_ifs at hr_mem
          all_goals
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
            rcases hr_mem with rfl | rfl | rfl <;> exact fun x hx => hx.1
        rcases hsub hmem with ⟨h0, h1, h2, h3⟩
        refine ⟨by nlinarith, ?_, h2, h3⟩
        dsimp [zzHalfLen]; nlinarith
  · -- Verify closed, convex, and agreement with zigZag m on every piece!
    intro pc hpc
    have hcl_lin : ∀ (a b c : ℝ), IsClosed {p : Plane | a * p 0 + b * p 1 ≤ c} := fun a b c =>
      isClosed_le ((continuous_const.mul (continuous_plane_coord 0)).add
        (continuous_const.mul (continuous_plane_coord 1))) continuous_const
    have hcv_lin : ∀ (a b c : ℝ), Convex ℝ {p : Plane | a * p 0 + b * p 1 ≤ c} := fun a b c => by
      intro p hp q hq t₁ t₂ ht₁ ht₂ ht
      simp only [mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
      calc a * (t₁ * p 0 + t₂ * q 0) + b * (t₁ * p 1 + t₂ * q 1)
          = t₁ * (a * p 0 + b * p 1) + t₂ * (a * q 0 + b * q 1) := by ring
        _ ≤ t₁ * c + t₂ * c :=
            add_le_add (mul_le_mul_of_nonneg_left hp ht₁) (mul_le_mul_of_nonneg_left hq ht₂)
        _ = c := by linear_combination c * ht
    simp only [pieces, passPieces, uturnPieces, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_range] at hpc
    rcases hpc with ⟨r, hrlt, rfl⟩ | ⟨r, hrlt, hr_mem⟩
    · refine ⟨rect_isClosed _ _ _ _, rect_convex _ _ _ _, fun p hp => ?_⟩
      rcases hp with ⟨h0, h1, h2, h3⟩
      rw [zigZag_on_pass hm r hrlt h0 h1 h2 h3]
      split_ifs <;> apply plane_ext <;> simp [affineIso] <;> ring
    · set s0 : ℝ := (r : ℝ) * P + 3
      set s1 : ℝ := ((r : ℝ) + 1) * P
      have hr1 : r + 1 < m := by omega
      split_ifs at hr_mem with hev
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
        rcases hr_mem with rfl | rfl | rfl
        · have hcl1 : IsClosed {p : Plane | p 0 - s0 ≤ p 1} := by
            have := hcl_lin 1 (-1) s0
            convert this using 1; ext p; simp; constructor <;> intro h <;> linarith
          have hcv1 : Convex ℝ {p : Plane | p 0 - s0 ≤ p 1} := by
            have := hcv_lin 1 (-1) s0
            convert this using 1; ext p; simp; constructor <;> intro h <;> linarith
          refine ⟨(rect_isClosed _ _ _ _).inter hcl1, (rect_convex _ _ _ _).inter hcv1, ?_⟩
          intro p ⟨⟨h0, h1, h2, h3⟩, hc⟩
          rw [zigZag_on_uturn_even hm r hr1 hev h0 h1 h2 h3]
          dsimp only; rw [if_pos hc]
          apply plane_ext <;> simp [affineIso, s0] <;> ring
        · have hcl1 : IsClosed {p : Plane | p 1 ≤ p 0 - s0} := by
            have := hcl_lin (-1) 1 (-s0)
            convert this using 1; ext p; simp; constructor <;> intro h <;> linarith
          have hcl2 : IsClosed {p : Plane | p 0 - s0 ≤ 2 * w - p 1} := by
            have := hcl_lin 1 1 (2 * w + s0)
            convert this using 1; ext p; simp; constructor <;> intro h <;> linarith
          have hcv1 : Convex ℝ {p : Plane | p 1 ≤ p 0 - s0} := by
            have := hcv_lin (-1) 1 (-s0)
            convert this using 1; ext p; simp; constructor <;> intro h <;> linarith
          have hcv2 : Convex ℝ {p : Plane | p 0 - s0 ≤ 2 * w - p 1} := by
            have := hcv_lin 1 1 (2 * w + s0)
            convert this using 1; ext p; simp; constructor <;> intro h <;> linarith
          refine ⟨(rect_isClosed _ _ _ _).inter (hcl1.inter hcl2),
            (rect_convex _ _ _ _).inter (hcv1.inter hcv2), ?_⟩
          intro p ⟨⟨h0, h1, h2, h3⟩, hc1, hc2⟩
          rw [zigZag_on_uturn_even hm r hr1 hev h0 h1 h2 h3]
          dsimp only; split_ifs with hlt
          · have heq : p 0 - s0 = p 1 := le_antisymm hlt hc1
            apply plane_ext <;> simp [affineIso, s0, w] <;> linarith
          · apply plane_ext <;> simp [affineIso, s0, w] <;> ring
        · have hcl1 : IsClosed {p : Plane | 2 * w - p 1 ≤ p 0 - s0} := by
            have := hcl_lin (-1) (-1) (-(2 * w + s0))
            convert this using 1; ext p; simp; constructor <;> intro h <;> linarith
          have hcv1 : Convex ℝ {p : Plane | 2 * w - p 1 ≤ p 0 - s0} := by
            have := hcv_lin (-1) (-1) (-(2 * w + s0))
            convert this using 1; ext p; simp; constructor <;> intro h <;> linarith
          refine ⟨(rect_isClosed _ _ _ _).inter hcl1, (rect_convex _ _ _ _).inter hcv1, ?_⟩
          intro p ⟨⟨h0, h1, h2, h3⟩, hc⟩
          rw [zigZag_on_uturn_even hm r hr1 hev h0 h1 h2 h3]
          dsimp only; split_ifs with hlt1 hlt2
          · have : p 1 = w ∧ p 0 - s0 = w := ⟨by linarith, by linarith⟩
            dsimp only [s0, P, w] at this
            simp only [one_div] at this
            apply plane_ext <;> simp [affineIso, s0, P, w] <;> linarith
          · have heq : p 0 - s0 = 2 * w - p 1 := le_antisymm hlt2 hc
            dsimp only [s0, P, w] at heq
            simp only [one_div] at heq
            apply plane_ext <;> simp [affineIso, s0, P, w] <;> linarith
          · apply plane_ext <;> simp [affineIso, s0, P, w] <;> ring
      · have hodd : r % 2 = 1 := by omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
        rcases hr_mem with rfl | rfl | rfl
        · have hcl1 : IsClosed {p : Plane | p 0 - s0 ≤ w - p 1} := by
            have := hcl_lin 1 1 (w + s0)
            convert this using 1; ext p; simp; constructor <;> intro h <;> linarith
          have hcv1 : Convex ℝ {p : Plane | p 0 - s0 ≤ w - p 1} := by
            have := hcv_lin 1 1 (w + s0)
            convert this using 1; ext p; simp; constructor <;> intro h <;> linarith
          refine ⟨(rect_isClosed _ _ _ _).inter hcl1, (rect_convex _ _ _ _).inter hcv1, ?_⟩
          intro p ⟨⟨h0, h1, h2, h3⟩, hc⟩
          rw [zigZag_on_uturn_odd hm r hr1 hodd h0 h1 h2 h3]
          dsimp only; rw [if_pos hc]
          apply plane_ext <;> simp [affineIso, s0] <;> ring
        · have hcl1 : IsClosed {p : Plane | w - p 1 ≤ p 0 - s0} := by
            have := hcl_lin (-1) (-1) (-(w + s0))
            convert this using 1; ext p; simp; constructor <;> intro h <;> linarith
          have hcl2 : IsClosed {p : Plane | p 0 - s0 ≤ w + p 1} := by
            have := hcl_lin 1 (-1) (w + s0)
            convert this using 1; ext p; simp; constructor <;> intro h <;> linarith
          have hcv1 : Convex ℝ {p : Plane | w - p 1 ≤ p 0 - s0} := by
            have := hcv_lin (-1) (-1) (-(w + s0))
            convert this using 1; ext p; simp; constructor <;> intro h <;> linarith
          have hcv2 : Convex ℝ {p : Plane | p 0 - s0 ≤ w + p 1} := by
            have := hcv_lin 1 (-1) (w + s0)
            convert this using 1; ext p; simp; constructor <;> intro h <;> linarith
          refine ⟨(rect_isClosed _ _ _ _).inter (hcl1.inter hcl2),
            (rect_convex _ _ _ _).inter (hcv1.inter hcv2), ?_⟩
          intro p ⟨⟨h0, h1, h2, h3⟩, hc1, hc2⟩
          rw [zigZag_on_uturn_odd hm r hr1 hodd h0 h1 h2 h3]
          dsimp only; split_ifs with hlt
          · have heq : p 0 - s0 = w - p 1 := le_antisymm hlt hc1
            dsimp only [s0, P, w] at heq
            simp only [one_div] at heq
            apply plane_ext <;> simp [affineIso, s0, P, w] <;> linarith
          · apply plane_ext <;> simp [affineIso, s0, P, w] <;> ring
        · have hcl1 : IsClosed {p : Plane | w + p 1 ≤ p 0 - s0} := by
            have := hcl_lin (-1) 1 (-(w + s0))
            convert this using 1; ext p; simp; constructor <;> intro h <;> linarith
          have hcv1 : Convex ℝ {p : Plane | w + p 1 ≤ p 0 - s0} := by
            have := hcv_lin (-1) 1 (-(w + s0))
            convert this using 1; ext p; simp; constructor <;> intro h <;> linarith
          refine ⟨(rect_isClosed _ _ _ _).inter hcl1, (rect_convex _ _ _ _).inter hcv1, ?_⟩
          intro p ⟨⟨h0, h1, h2, h3⟩, hc⟩
          rw [zigZag_on_uturn_odd hm r hr1 hodd h0 h1 h2 h3]
          dsimp only; split_ifs with hlt1 hlt2
          · have : p 1 = 0 ∧ p 0 - s0 = w := ⟨by linarith, by linarith⟩
            dsimp only [s0, P, w] at this
            simp only [one_div] at this
            apply plane_ext <;> simp [affineIso, s0, P, w] <;> linarith
          · have heq : p 0 - s0 = w + p 1 := le_antisymm hlt2 hc
            dsimp only [s0, P, w] at heq
            simp only [one_div] at heq
            apply plane_ext <;> simp [affineIso, s0, P, w] <;> linarith
          · apply plane_ext <;> simp [affineIso, s0, P, w] <;> ring

private lemma zigZag_covers_strip {m : ℕ} (hm : 2 ≤ m) {q : Plane} (hq : q ∈ rect 0 3 0 1) :
    ∃ p ∈ rect 0 (zzHalfLen m) 0 (1 / (m : ℝ)), zigZag m p = q := by
  rcases hq with ⟨hq0, hq1, hq2, hq3⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set w : ℝ := 1 / (m : ℝ)
  have hw_pos : 0 < w := by positivity
  have hmw : (m : ℝ) * w = 1 := mul_one_div_cancel hm_pos.ne'
  set P : ℝ := zzPeriod m
  have hP_pos : 0 < P := by dsimp [P, zzPeriod]; positivity
  let rnat : ℕ := min (m - 1) ⌊q 1 / w⌋₊
  have hrlt : rnat < m := by omega
  have hr_lo : (rnat : ℝ) * w ≤ q 1 := by
    have h1 : (rnat : ℝ) ≤ (⌊q 1 / w⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
    have h2 : (⌊q 1 / w⌋₊ : ℝ) ≤ q 1 / w := Nat.floor_le (div_nonneg hq2 hw_pos.le)
    exact (le_div_iff₀ hw_pos).mp (h1.trans h2)
  have hr_hi : q 1 ≤ ((rnat : ℝ) + 1) * w := by
    by_cases hfl : ⌊q 1 / w⌋₊ < m - 1
    · rw [show rnat = ⌊q 1 / w⌋₊ from Nat.min_eq_right hfl.le]
      exact ((div_lt_iff₀ hw_pos).mp (Nat.lt_floor_add_one (q 1 / w))).le
    · rw [show rnat = m - 1 from Nat.min_eq_left (by omega)]
      have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
      rw [this, hmw]; linarith
  have hrle : (rnat : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt hrlt
  by_cases hev : rnat % 2 = 0
  · let p := mkPlane ((rnat : ℝ) * P + q 0) (q 1 - (rnat : ℝ) * w)
    refine ⟨p, ⟨by simp [p]; nlinarith, by simp [p, zzHalfLen]; nlinarith,
        by simp [p]; linarith, by simp only [p, mkPlane_one]; dsimp [w] at hr_hi ⊢; linarith⟩, ?_⟩
    rw [zigZag_on_pass hm rnat hrlt (by simp [p, P]; linarith) (by simp [p, P]; linarith)
        (by simp [p]; linarith) (by simp only [p, mkPlane_one]; dsimp [w] at hr_hi ⊢; linarith), if_pos hev]
    apply plane_ext <;> simp [p, P, w]
  · let p := mkPlane ((rnat : ℝ) * P + (3 - q 0)) (((rnat : ℝ) + 1) * w - q 1)
    refine ⟨p, ⟨by simp [p]; nlinarith, by simp [p, zzHalfLen]; nlinarith,
        by simp [p]; linarith, by simp only [p, mkPlane_one]; dsimp [w] at hr_lo ⊢; linarith⟩, ?_⟩
    rw [zigZag_on_pass hm rnat hrlt (by simp [p, P]; linarith) (by simp [p, P]; linarith)
        (by simp [p]; linarith) (by simp only [p, mkPlane_one]; dsimp [w] at hr_lo ⊢; linarith), if_neg hev]
    apply plane_ext <;> simp [p, P, w]

private lemma fold_singleRibbon {m : ℕ} (hm : 2 ≤ m) (heven : m % 2 = 0) :
    Fold (rect 0 (2 * zzHalfLen m + 2) 0 (1 / (m : ℝ))) (singleRibbon m) := by
  classical
  set w : ℝ := 1 / (m : ℝ)
  set Lh : ℝ := zzHalfLen m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hw_pos : 0 < w := by positivity
  have hmw : (m : ℝ) * w = 1 := mul_one_div_cancel hm_pos.ne'
  have hLh_pos : 0 < Lh := by dsimp [Lh, zzHalfLen, zzPeriod]; positivity
  -- Piece 1: [0, Lh] x [0, w] where singleRibbon m = mapA ∘ zigZag m
  have hfold1 : Fold (rect 0 Lh 0 w) (singleRibbon m) := by
    have hf := fold_map_comp_zigZag hm fold_mapA_univ
    rcases hf with ⟨_, panels, hcov, hp⟩
    refine fold_of_closed_convex_cover panels hcov
      (fun C hC => (hp C hC).1) (fun C hC => (hp C hC).2.1) (fun C hC x hx y hy => ?_)
    have hxR : x ∈ rect 0 Lh 0 w := by rw [hcov]; exact mem_iUnion₂.mpr ⟨C, hC, hx⟩
    have hyR : y ∈ rect 0 Lh 0 w := by rw [hcov]; exact mem_iUnion₂.mpr ⟨C, hC, hy⟩
    have hx_eq : singleRibbon m x = mapA (zigZag m x) := by unfold singleRibbon; exact if_pos hxR.2.1
    have hy_eq : singleRibbon m y = mapA (zigZag m y) := by unfold singleRibbon; exact if_pos hyR.2.1
    rw [hx_eq, hy_eq]
    exact (hp C hC).2.2 x hx y hy
  -- Piece 2: [Lh, Lh + 2] x [0, w] (3 bridge panels!)
  have hfold2 : Fold (rect Lh (Lh + 2) 0 w) (singleRibbon m) := by
    let P1 : Set Plane := {p ∈ rect Lh (Lh + 2) 0 w | p 0 ≤ Lh + 1}
    let P2 : Set Plane := {p ∈ rect Lh (Lh + 2) 0 w | Lh + 1 ≤ p 0 ∧ p 0 ≤ Lh + 1 + p 1}
    let P3 : Set Plane := {p ∈ rect Lh (Lh + 2) 0 w | Lh + 1 + p 1 ≤ p 0}
    have hcl_lin : ∀ (a b c : ℝ), IsClosed {p : Plane | a * p 0 + b * p 1 ≤ c} := fun a b c =>
      isClosed_le ((continuous_const.mul (continuous_plane_coord 0)).add
        (continuous_const.mul (continuous_plane_coord 1))) continuous_const
    have hcv_lin : ∀ (a b c : ℝ), Convex ℝ {p : Plane | a * p 0 + b * p 1 ≤ c} := fun a b c => by
      intro p hp q hq t₁ t₂ ht₁ ht₂ ht
      simp only [mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
      calc a * (t₁ * p 0 + t₂ * q 0) + b * (t₁ * p 1 + t₂ * q 1)
          = t₁ * (a * p 0 + b * p 1) + t₂ * (a * q 0 + b * q 1) := by ring
        _ ≤ t₁ * c + t₂ * c :=
            add_le_add (mul_le_mul_of_nonneg_left hp ht₁) (mul_le_mul_of_nonneg_left hq ht₂)
        _ = c := by linear_combination c * ht
    have hP1_eq : ∀ p ∈ P1, singleRibbon m p = mkSpace (1 - (p 0 - Lh)) (1 - p 1) 0 := by
      intro p ⟨⟨h0, h1, h2, h3⟩, hc⟩
      unfold singleRibbon; dsimp only
      change (if p 0 ≤ Lh then mapA (zigZag m p)
        else if p 0 ≤ Lh + 2 then
          if p 0 - Lh ≤ 1 then mkSpace (1 - (p 0 - Lh)) (1 - p 1) 0
          else if p 0 - Lh ≤ 1 + p 1 then mkSpace 0 (1 - p 1) ((p 0 - Lh) - 1)
          else mkSpace 0 (2 - (p 0 - Lh)) (p 1)
        else mapB (zigZag m (mkPlane (p 0 - (Lh + 2)) (p 1)))) = _
      rw [if_pos h1, if_pos (by linarith : p 0 - Lh ≤ 1)]
      split_ifs with hle1
      · have hp0 : p 0 = Lh := le_antisymm hle1 h0
        have hm1_odd : (m - 1) % 2 ≠ 0 := by omega
        have hzz := zigZag_on_pass hm (m - 1) (by omega) (p := p)
          (by dsimp [Lh, zzHalfLen] at hp0; linarith)
          (by dsimp [Lh, zzHalfLen] at hp0; linarith) h2 h3
        rw [hzz, if_neg hm1_odd]
        have hup : p 0 - ((m - 1 : ℕ) : ℝ) * zzPeriod m = 3 := by dsimp [Lh, zzHalfLen] at hp0; linarith
        have hm1 : (((m - 1 : ℕ) : ℝ) + 1) * (m : ℝ)⁻¹ = 1 := by
          have : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
          rw [this]; simpa [w, one_div] using hmw
        rw [mapA_eq_slab0 (by simp [slab0, hup])]
        apply space_ext <;> simp [hp0, hm1, Lh, zzHalfLen] <;> ring
      · rfl
    have hP2_eq : ∀ p ∈ P2, singleRibbon m p = mkSpace 0 (1 - p 1) ((p 0 - Lh) - 1) := by
      intro p ⟨⟨h0, h1, h2, h3⟩, hc1, hc2⟩
      unfold singleRibbon; dsimp only
      change (if p 0 ≤ Lh then mapA (zigZag m p)
        else if p 0 ≤ Lh + 2 then
          if p 0 - Lh ≤ 1 then mkSpace (1 - (p 0 - Lh)) (1 - p 1) 0
          else if p 0 - Lh ≤ 1 + p 1 then mkSpace 0 (1 - p 1) ((p 0 - Lh) - 1)
          else mkSpace 0 (2 - (p 0 - Lh)) (p 1)
        else mapB (zigZag m (mkPlane (p 0 - (Lh + 2)) (p 1)))) = _
      rw [if_pos h1]
      split_ifs with hle1 hle2 hle3
      · linarith
      · have : p 0 = Lh + 1 := by linarith
        apply space_ext <;> simp [this]
      · rfl
      · linarith
    have hP3_eq : ∀ p ∈ P3, singleRibbon m p = mkSpace 0 (2 - (p 0 - Lh)) (p 1) := by
      intro p ⟨⟨h0, h1, h2, h3⟩, hc⟩
      unfold singleRibbon; dsimp only
      change (if p 0 ≤ Lh then mapA (zigZag m p)
        else if p 0 ≤ Lh + 2 then
          if p 0 - Lh ≤ 1 then mkSpace (1 - (p 0 - Lh)) (1 - p 1) 0
          else if p 0 - Lh ≤ 1 + p 1 then mkSpace 0 (1 - p 1) ((p 0 - Lh) - 1)
          else mkSpace 0 (2 - (p 0 - Lh)) (p 1)
        else mapB (zigZag m (mkPlane (p 0 - (Lh + 2)) (p 1)))) = _
      rw [if_pos h1]
      split_ifs with hle1 hle2 hle3
      · linarith
      · have : p 1 = 0 ∧ p 0 = Lh + 1 := ⟨by linarith, by linarith⟩
        apply space_ext <;> simp [this.1, this.2] <;> ring
      · have : p 0 = Lh + 1 + p 1 := by linarith
        apply space_ext <;> simp [this] <;> ring
      · rfl
    refine fold_of_closed_convex_cover ({P1, P2, P3} : Finset (Set Plane)) ?_ ?_ ?_ ?_
    · ext p
      simp only [Finset.mem_insert, Finset.mem_singleton, mem_iUnion, exists_prop]
      constructor
      · intro hp
        by_cases c1 : p 0 ≤ Lh + 1
        · exact ⟨P1, Or.inl rfl, hp, c1⟩
        · by_cases c2 : p 0 ≤ Lh + 1 + p 1
          · exact ⟨P2, Or.inr (Or.inl rfl), hp, le_of_not_ge c1, c2⟩
          · exact ⟨P3, Or.inr (Or.inr rfl), hp, le_of_not_ge c2⟩
      · rintro ⟨C, rfl | rfl | rfl, hp, -⟩ <;> exact hp
    · intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      · exact (rect_isClosed _ _ _ _).inter (isClosed_le (continuous_plane_coord 0) continuous_const)
      · refine (rect_isClosed _ _ _ _).inter ((isClosed_le continuous_const (continuous_plane_coord 0)).inter ?_)
        have hset : {p : Plane | p 0 ≤ Lh + 1 + p 1} = {p : Plane | 1 * p 0 + (-1) * p 1 ≤ Lh + 1} := by
          ext p; simp
        change IsClosed {p : Plane | p 0 ≤ Lh + 1 + p 1}
        rw [hset]; exact hcl_lin 1 (-1) (Lh + 1)
      · refine (rect_isClosed _ _ _ _).inter ?_
        have hset : {p : Plane | Lh + 1 + p 1 ≤ p 0} = {p : Plane | (-1) * p 0 + 1 * p 1 ≤ -(Lh + 1)} := by
          ext p; simp; constructor <;> intro h <;> linarith
        change IsClosed {p : Plane | Lh + 1 + p 1 ≤ p 0}
        rw [hset]; exact hcl_lin (-1) 1 (-(Lh + 1))
    · intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      · refine (rect_convex _ _ _ _).inter ?_
        have hset : {p : Plane | p 0 ≤ Lh + 1} = {p : Plane | 1 * p 0 + 0 * p 1 ≤ Lh + 1} := by
          ext p; simp
        change Convex ℝ {p : Plane | p 0 ≤ Lh + 1}
        rw [hset]; exact hcv_lin 1 0 (Lh + 1)
      · refine (rect_convex _ _ _ _).inter ?_
        have h1 : Convex ℝ {p : Plane | Lh + 1 ≤ p 0} := by
          have hset : {p : Plane | Lh + 1 ≤ p 0} = {p : Plane | (-1) * p 0 + 0 * p 1 ≤ -(Lh + 1)} := by
            ext p; simp
          rw [hset]; exact hcv_lin (-1) 0 (-(Lh + 1))
        have h2 : Convex ℝ {p : Plane | p 0 ≤ Lh + 1 + p 1} := by
          have hset : {p : Plane | p 0 ≤ Lh + 1 + p 1} = {p : Plane | 1 * p 0 + (-1) * p 1 ≤ Lh + 1} := by
            ext p; simp
          rw [hset]; exact hcv_lin 1 (-1) (Lh + 1)
        exact h1.inter h2
      · refine (rect_convex _ _ _ _).inter ?_
        have hset : {p : Plane | Lh + 1 + p 1 ≤ p 0} = {p : Plane | (-1) * p 0 + 1 * p 1 ≤ -(Lh + 1)} := by
          ext p; simp; constructor <;> intro h <;> linarith
        change Convex ℝ {p : Plane | Lh + 1 + p 1 ≤ p 0}
        rw [hset]; exact hcv_lin (-1) 1 (-(Lh + 1))
    · intro C hC x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      · rw [hP1_eq x hx, hP1_eq y hy]; apply dist_eq_of_sq; simp; ring
      · rw [hP2_eq x hx, hP2_eq y hy]; apply dist_eq_of_sq; simp; ring
      · rw [hP3_eq x hx, hP3_eq y hy]; apply dist_eq_of_sq; simp; ring
  -- Piece 3: [Lh + 2, 2*Lh + 2] x [0, w] where singleRibbon m = (mapB ∘ zigZag m) ∘ transIso (-(Lh+2)) 0
  have hfold3 : Fold (rect (Lh + 2) (2 * Lh + 2) 0 w) (singleRibbon m) := by
    have hfB := fold_map_comp_zigZag hm fold_mapB_univ
    have hf3 := fold_comp_planeIso (transIso (-(Lh + 2)) 0) hfB
      (rect_isClosed (Lh + 2) (2 * Lh + 2) 0 w) (rect_convex (Lh + 2) (2 * Lh + 2) 0 w)
      (fun p ⟨h0, h1, h2, h3⟩ => ⟨by simp [transIso, affineIso]; linarith,
        by simp [transIso, affineIso]; linarith,
        by simp [transIso, affineIso]; linarith,
        by simp [transIso, affineIso]; simpa [w, one_div] using h3⟩)
    rcases hf3 with ⟨_, panels, hcov, hp⟩
    refine fold_of_closed_convex_cover panels hcov
      (fun C hC => (hp C hC).1) (fun C hC => (hp C hC).2.1) (fun C hC x hx y hy => ?_)
    have hxR : x ∈ rect (Lh + 2) (2 * Lh + 2) 0 w := by rw [hcov]; exact mem_iUnion₂.mpr ⟨C, hC, hx⟩
    have hyR : y ∈ rect (Lh + 2) (2 * Lh + 2) 0 w := by rw [hcov]; exact mem_iUnion₂.mpr ⟨C, hC, hy⟩
    have heq_on : ∀ p ∈ rect (Lh + 2) (2 * Lh + 2) 0 w,
        singleRibbon m p = (mapB ∘ zigZag m) ((transIso (-(Lh + 2)) 0).toFun p) := by
      intro p ⟨h0, h1, h2, h3⟩
      have htrans : (transIso (-(Lh + 2)) 0).toFun p = mkPlane (p 0 - (Lh + 2)) (p 1) := by
        apply plane_ext <;> simp [transIso, affineIso] <;> ring
      rw [htrans]
      unfold singleRibbon; dsimp only [Function.comp_apply]
      change (if p 0 ≤ Lh then mapA (zigZag m p)
        else if p 0 ≤ Lh + 2 then
          if p 0 - Lh ≤ 1 then mkSpace (1 - (p 0 - Lh)) (1 - p 1) 0
          else if p 0 - Lh ≤ 1 + p 1 then mkSpace 0 (1 - p 1) ((p 0 - Lh) - 1)
          else mkSpace 0 (2 - (p 0 - Lh)) (p 1)
        else mapB (zigZag m (mkPlane (p 0 - (Lh + 2)) (p 1)))) = _
      split_ifs with hle1 hle2 hle3 hle4
      · linarith
      · have hp0 : p 0 = Lh + 2 := le_antisymm hle2 h0
        linarith
      · have hp0 : p 0 = Lh + 2 := le_antisymm hle2 h0
        have hw1 : w ≤ 1 := by dsimp [w]; rw [div_le_one hm_pos]; exact_mod_cast (by omega : 1 ≤ m)
        have hlt : 2 ≤ 1 + p 1 := by linarith
        have : p 1 = 1 ∧ w = 1 := ⟨by linarith, by linarith⟩
        have : (m : ℝ) = 1 := by dsimp [w] at this; field_simp [hm_pos.ne'] at this; linarith
        have : m = 1 := by exact_mod_cast this
        omega
      · have hp0 : p 0 = Lh + 2 := le_antisymm hle2 h0
        have hzz := zigZag_on_pass hm 0 (by omega) (p := mkPlane (p 0 - (Lh + 2)) (p 1))
          (by simp [hp0]) (by simp [hp0]) (by simp [h2]) (by simp only [mkPlane_one]; exact h3)
        rw [hzz, if_pos rfl, mapB_eq_slab0 (by simp [slab0, hp0])]
        apply space_ext <;> simp [hp0]
      · rfl
    rw [heq_on x hxR, heq_on y hyR]
    exact (hp C hC).2.2 x hx y hy
  -- Glue Pieces 1, 2, 3 together!
  have hunion12 : rect 0 Lh 0 w ∪ rect Lh (Lh + 2) 0 w = rect 0 (Lh + 2) 0 w := by
    ext p; simp only [mem_union, rect, mem_setOf_eq]
    constructor
    · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩) <;> exact ⟨by linarith, by linarith, h2, h3⟩
    · rintro ⟨h0, h1, h2, h3⟩
      rcases le_total (p 0) Lh with h | h
      · exact Or.inl ⟨h0, h, h2, h3⟩
      · exact Or.inr ⟨h, h1, h2, h3⟩
  have hunion123 : rect 0 (Lh + 2) 0 w ∪ rect (Lh + 2) (2 * Lh + 2) 0 w =
      rect 0 (2 * Lh + 2) 0 w := by
    ext p; simp only [mem_union, rect, mem_setOf_eq]
    constructor
    · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩) <;> exact ⟨by linarith, by linarith, h2, h3⟩
    · rintro ⟨h0, h1, h2, h3⟩
      rcases le_total (p 0) (Lh + 2) with h | h
      · exact Or.inl ⟨h0, h, h2, h3⟩
      · exact Or.inr ⟨h, h1, h2, h3⟩
  have hfold12 : Fold (rect 0 (Lh + 2) 0 w) (singleRibbon m) := by
    rw [← hunion12]
    exact fold_union_of_closed hfold1 hfold2 (rect_isClosed _ _ _ _) (rect_isClosed _ _ _ _)
  rw [← hunion123]
  exact fold_union_of_closed hfold12 hfold3 (rect_isClosed _ _ _ _) (rect_isClosed _ _ _ _)

private lemma singleRibbon_covers_surface {m : ℕ} (hm : 2 ≤ m) {y : Space} (hy : y ∈ surface) :
    ∃ p ∈ rect 0 (2 * zzHalfLen m + 2) 0 (1 / (m : ℝ)), singleRibbon m p = y := by
  set w : ℝ := 1 / (m : ℝ)
  set Lh : ℝ := zzHalfLen m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hLh_pos : 0 < Lh := by dsimp [Lh, zzHalfLen, zzPeriod]; positivity
  rcases surface_covered_by_mapA_mapB hy with ⟨q, hq, hqy⟩ | ⟨q, hq, hqy⟩
  · obtain ⟨p, ⟨h0, h1, h2, h3⟩, hpq⟩ := zigZag_covers_strip hm hq
    refine ⟨p, ⟨h0, by linarith, h2, h3⟩, ?_⟩
    unfold singleRibbon; dsimp only
    rw [if_pos h1, hpq, hqy]
  · obtain ⟨p, ⟨h0, h1, h2, h3⟩, hpq⟩ := zigZag_covers_strip hm hq
    by_cases hp0 : p 0 = 0
    · -- At p 0 = 0, zigZag m p = (0, p 1), mapB (0, p 1) = (0, 0, p 1) = bridge end at Lh + 2!
      refine ⟨mkPlane (Lh + 2) (p 1), ⟨by simp; linarith, by simp; linarith, by simp [h2], by simp only [mkPlane_one]; exact h3⟩, ?_⟩
      have hzz0 := zigZag_on_pass hm 0 (by omega) (p := p) (by simp [hp0]) (by simp [hp0]) h2 h3
      rw [hzz0, if_pos rfl] at hpq
      have hmapB0 : mapB q = mkSpace 0 0 (p 1) := by
        rw [← hpq, mapB_eq_slab0 (by simp [slab0, hp0])]
        apply space_ext <;> simp [hp0]
      rw [← hqy, hmapB0]
      unfold singleRibbon; dsimp only
      have hw_lt : p 1 < 1 := by
        have : w < 1 := by dsimp [w]; rw [div_lt_one hm_pos]; exact_mod_cast (by omega : 1 < m)
        linarith
      rw [if_neg (show ¬ (mkPlane (Lh + 2) (p 1)) 0 ≤ zzHalfLen m by simp only [mkPlane_zero]; dsimp [Lh]; linarith),
          if_pos (show (mkPlane (Lh + 2) (p 1)) 0 ≤ zzHalfLen m + 2 by simp only [mkPlane_zero]; dsimp [Lh]; linarith),
          if_neg (show ¬ (mkPlane (Lh + 2) (p 1)) 0 - zzHalfLen m ≤ 1 by simp only [mkPlane_zero]; dsimp [Lh]; linarith),
          if_neg (show ¬ (mkPlane (Lh + 2) (p 1)) 0 - zzHalfLen m ≤ 1 + (mkPlane (Lh + 2) (p 1)) 1 by
            simp only [mkPlane_zero, mkPlane_one]; dsimp [Lh]; linarith)]
      apply space_ext <;> simp [Lh] <;> ring
    · have hp0_pos : 0 < p 0 := lt_of_le_of_ne h0 (Ne.symm hp0)
      refine ⟨mkPlane (p 0 + (Lh + 2)) (p 1),
        ⟨by simp; linarith, by simp; linarith, by simp [h2], by simp only [mkPlane_one]; exact h3⟩, ?_⟩
      unfold singleRibbon; dsimp only
      rw [if_neg (by simp; linarith), if_neg (by simp; linarith)]
      have hpt : mkPlane (p 0 + (Lh + 2) - (Lh + 2)) (p 1) = p := by
        apply plane_ext <;> simp
      rw [show mkPlane (mkPlane (p 0 + (Lh + 2)) (p 1) 0 - (Lh + 2)) (mkPlane (p 0 + (Lh + 2)) (p 1) 1) = p by
        simpa using hpt, hpq, hqy]

private lemma feasible_isGLB {n : ℕ} (hn : 0 < n) :
    IsGLB (feasible n) (6 / (n : ℝ)) := by
  refine ⟨fun a ha => feasible_lower_bound hn ha, ?_⟩
  intro b hb
  by_contra hlt
  push_neg at hlt
  set ε : ℝ := b - 6 / (n : ℝ)
  have hε : 0 < ε := sub_pos.mpr hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Choose even m = 2 * k >= 2 with 6 / (n * m) < ε
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / ((n : ℝ) * ε))
  let m : ℕ := 2 * max 1 k
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hmeven : m % 2 = 0 := by dsimp [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_gt : 6 / ((n : ℝ) * ε) < (m : ℝ) := by
    have hk_le : (k : ℝ) ≤ (max 1 k : ℝ) := by exact_mod_cast le_max_right 1 k
    have hm_eq : (m : ℝ) = 2 * (max 1 k : ℝ) := by dsimp [m]; push_cast; ring
    have h6 : 6 / ((n : ℝ) * ε) = 2 * (3 / ((n : ℝ) * ε)) := by ring
    linarith
  set Ltot : ℝ := 2 * zzHalfLen m + 2
  set w : ℝ := 1 / (m : ℝ)
  have hLtot_pos : 0 < Ltot := by dsimp [Ltot, zzHalfLen, zzPeriod]; positivity
  have hw_pos : 0 < w := by positivity
  have hmem := feasible_mul_slice_x (k := 1) (m := n) hLtot_pos hw_pos hn [singleRibbon m] rfl
    (by
      intro g hg
      simp only [List.mem_singleton] at hg; subst hg
      exact fold_singleRibbon hm2 hmeven)
    (by
      intro y hy
      obtain ⟨p, hp, hpy⟩ := singleRibbon_covers_surface hm2 hy
      exact ⟨singleRibbon m, by simp, p, hp, hpy⟩)
  rw [one_mul] at hmem
  have hb_le : b ≤ (Ltot / (n : ℝ)) * w := hb hmem
  have harea_lt : (Ltot / (n : ℝ)) * w < 6 / (n : ℝ) + ε := by
    have hLw : Ltot * w < 6 + 6 * w := by
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ m)
      have hmw : (m : ℝ) * w = 1 := mul_one_div_cancel hm_pos.ne'
      dsimp [Ltot, zzHalfLen, zzPeriod, w]
      rw [hm1]
      field_simp [hm_pos.ne']
      nlinarith [hm_pos]
    have h6w : 6 * w / (n : ℝ) < ε := by
      dsimp [w]
      have : 6 * (1 / (m : ℝ)) / (n : ℝ) = 6 / ((n : ℝ) * (m : ℝ)) := by ring
      rw [this, div_lt_iff₀ (mul_pos hn_pos hm_pos)]
      have := (div_lt_iff₀ (mul_pos hn_pos hε)).mp hm_gt
      linarith
    have hdiv : (Ltot / (n : ℝ)) * w = (Ltot * w) / (n : ℝ) := by ring
    rw [hdiv]
    have h1 : (Ltot * w) / (n : ℝ) < (6 + 6 * w) / (n : ℝ) :=
      div_lt_div_of_pos_right hLw hn_pos
    linarith [show (6 + 6 * w) / (n : ℝ) = 6 / (n : ℝ) + 6 * w / (n : ℝ) by ring]
  linarith

end Mo494950Proof

theorem OMA.solution : type_of% @OMA.S_mo_494950.main := by
  intro n hn
  have hglb : IsGLB (feasible n) (6 / (n : ℝ)) := Mo494950Proof.feasible_isGLB hn
  refine ⟨hglb, ?_, ?_⟩
  · intro a
    constructor
    · intro ha
      exact ⟨ha.isGLB.unique hglb, ha.1⟩
    · rintro ⟨rfl, hmem⟩
      exact ⟨hmem, hglb.1⟩
  · intro hcond
    have hmem : 6 / (n : ℝ) ∈ feasible n := by
      rcases hcond with h2 | h3 | hns
      · exact Mo494950Proof.feasible_of_two_dvd hn h2
      · exact Mo494950Proof.feasible_of_three_dvd hn h3
      · exact Mo494950Proof.feasible_of_not_squarefree hn hns
    exact ⟨hmem, hglb.1⟩
