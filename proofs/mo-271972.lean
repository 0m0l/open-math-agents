import OMAStatements.S_mo_271972
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
# Reduction of MathOverflow 271972 (Iriyeh-Shibata equipartition) to its topological core

We follow the proof of Fradelizi, Hubard, Meyer, Roldan-Pensado and Zvavitch
(Equipartitions and Mahler volumes of symmetric convex bodies, arXiv 1904.10765, Theorem 2).
Frames are matrices `U` in `SO(3)` (rows `u1, u2, u3`).  The dihedral group `D4` acts freely on
`SO(3)` by `g1 U = (-u1, u2, -u3)` and `g2 U = (u1, u3, -u2)` and linearly on `R^3` by
`g1 x = (x1, -x3, -x2)`, `g2 x = (-x1, x3, -x2)`.

* `H1` (topological core): every continuous `D4`-equivariant map `SO(3) -> R^3` has a zero.
  (The map `F0 U = (U11^2 - U21^2, U20 + U10, U20 - U10)` is equivariant and has exactly one free
  orbit of 8 transversal zeros; the equivariant bordism argument of FHMRZ then gives `H1`.)
* `H2` (the FHMRZ construction): for a symmetric convex body there is a continuous equivariant
  family of three normals `Phi U`, with the first two halfspaces and the first and third halfspaces
  cutting `K` in quarters, and the section by the first plane quadrisected by the other two.
* `H3` (regularity): continuity of the octant volume and of section and quadrant areas as
  functions of linearly independent normals.

Proved here: finiteness of central sections for `μH[2]` (via the Euclidean Hausdorff measure),
volume-nullity of planes, `μH[2]`-nullity of lines, invariance under `x ↦ -x`, the octant and
quadrant bookkeeping, continuity and equivariance of the test map, and that a zero of the test map
gives all 8 sector volumes and all 12 quadrant areas.
-/

namespace OMA.R_mo_271972_R1

open MeasureTheory Set
open OMA.S_mo_271972 (sector)

/-- Topological core: every map `SO(3) -> R^3`, continuous on `SO(3)` and equivariant for the free
`D4`-action `g1 U = (-u1, u2, -u3)`, `g2 U = (u1, u3, -u2)` (rows) and the linear action
`g1 x = (x1, -x3, -x2)`, `g2 x = (-x1, x3, -x2)`, has a zero on `SO(3)`. -/
def H1 : Prop :=
  ∀ F : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ),
    ContinuousOn F (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) →
    (∀ U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      F (Matrix.of ![-U 0, U 1, -U 2]) = ![F U 0, -F U 2, -F U 1]) →
    (∀ U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      F (Matrix.of ![U 0, U 2, -U 1]) = ![-F U 0, F U 2, -F U 1]) →
    ∃ U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, F U = 0

/-- The FHMRZ construction: for an origin-symmetric convex body `K` there is a family of normals
`Φ U` (`U ∈ SO(3)`), continuous, linearly independent, equivariant
(`Φ (g1 U) = (-n1, n3, n2)`, `Φ (g2 U) = (n1, -n3, n2)`), such that the halfspaces
`n1 > 0, n2 > 0` and `n1 > 0, n3 > 0` each cut a quarter of the volume of `K`, and the quadrant
`n2 > 0, n3 > 0` of the section `K ∩ {n1 = 0}` has a quarter of its area. -/
def H2 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (∀ x ∈ K, -x ∈ K) →
    ∃ Φ : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → EuclideanSpace ℝ (Fin 3)),
      ContinuousOn Φ (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) ∧
      ∀ U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        LinearIndependent ℝ (Φ U) ∧
        Φ (Matrix.of ![-U 0, U 1, -U 2]) = ![-Φ U 0, Φ U 2, Φ U 1] ∧
        Φ (Matrix.of ![U 0, U 2, -U 1]) = ![Φ U 0, -Φ U 2, Φ U 1] ∧
        volume (K ∩ {x | 0 < inner ℝ (Φ U 0) x ∧ 0 < inner ℝ (Φ U 1) x}) = volume K / 4 ∧
        volume (K ∩ {x | 0 < inner ℝ (Φ U 0) x ∧ 0 < inner ℝ (Φ U 2) x}) = volume K / 4 ∧
        μH[2] (K ∩ {x | inner ℝ (Φ U 0) x = 0 ∧ 0 < inner ℝ (Φ U 1) x ∧ 0 < inner ℝ (Φ U 2) x}) =
          μH[2] (K ∩ {x | inner ℝ (Φ U 0) x = 0}) / 4

/-- Regularity: for an origin-symmetric convex body, the octant volume, the central section areas
and the quadrant areas of central sections depend continuously on linearly independent normals. -/
def H3 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (∀ x ∈ K, -x ∈ K) →
    ContinuousOn (fun n : Fin 3 → EuclideanSpace ℝ (Fin 3) =>
        (volume (K ∩ {x | 0 < inner ℝ (n 0) x ∧ 0 < inner ℝ (n 1) x ∧
          0 < inner ℝ (n 2) x})).toReal) {n | LinearIndependent ℝ n} ∧
    ∀ i j k : Fin 3,
      ContinuousOn (fun n : Fin 3 → EuclideanSpace ℝ (Fin 3) =>
        (μH[2] (K ∩ {x | inner ℝ (n i) x = 0})).toReal) {n | LinearIndependent ℝ n} ∧
      ContinuousOn (fun n : Fin 3 → EuclideanSpace ℝ (Fin 3) =>
        (μH[2] (K ∩ {x | inner ℝ (n i) x = 0 ∧ 0 < inner ℝ (n j) x ∧
          0 < inner ℝ (n k) x})).toReal) {n | LinearIndependent ℝ n}

/-! ## The two generators preserve `SO(3)` (so `H1` and `H2` are not vacuous) -/

lemma g1_mem (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Matrix.of ![-U 0, U 1, -U 2] ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hD : (Matrix.diagonal ![-1, 1, -1] : Matrix (Fin 3) (Fin 3) ℝ) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · rw [Matrix.det_diagonal, Fin.prod_univ_three]
      simp [Matrix.cons_val_two]
  have he : Matrix.of ![-U 0, U 1, -U 2] = Matrix.diagonal ![-1, 1, -1] * U := by
    ext i j
    fin_cases i <;> simp [Matrix.diagonal_mul]
  rw [he]
  exact Submonoid.mul_mem _ hD hU

lemma g2_mem (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Matrix.of ![U 0, U 2, -U 1] ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hP : (!![1, 0, 0; 0, 0, 1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.det_fin_three]
  have he : Matrix.of ![U 0, U 2, -U 1] = !![1, 0, 0; 0, 0, 1; 0, -1, 0] * U := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [he]
  exact Submonoid.mul_mem _ hP hU

/-! ## Sets and measures -/

lemma toReal_add_eq {a b c : ENNReal} (h : a + b = c) (hc : c ≠ ⊤) :
    a.toReal + b.toReal = c.toReal := by
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hc (h ▸ le_self_add)
  have hb : b ≠ ⊤ := ne_top_of_le_ne_top hc (h ▸ le_add_self)
  rw [← h, ENNReal.toReal_add ha hb]

lemma vol_neg (A : Set (EuclideanSpace ℝ (Fin 3))) : volume (-A) = volume A :=
  Measure.measure_neg volume A

lemma haus_neg (A : Set (EuclideanSpace ℝ (Fin 3))) : μH[2] (-A) = μH[2] A :=
  (IsometryEquiv.neg (EuclideanSpace ℝ (Fin 3))).hausdorffMeasure_preimage 2 A

lemma sector_neg (K : Set (EuclideanSpace ℝ (Fin 3))) (hK : ∀ x ∈ K, -x ∈ K)
    (n : Fin 3 → EuclideanSpace ℝ (Fin 3)) (s : Fin 3 → Bool) (I : Finset (Fin 3)) :
    -(K ∩ sector n s I) = K ∩ sector n (fun j => !s j) I := by
  ext x
  simp only [Set.mem_neg, Set.mem_inter_iff, sector, Set.mem_ofPred_eq, inner_neg_right]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using hK _ h1, fun j hj => ?_⟩
    have h3 := h2 j hj
    rcases Bool.eq_false_or_eq_true (s j) with h | h <;> simp only [h] at h3 ⊢ <;>
      simp at h3 ⊢ <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨hK _ h1, fun j hj => ?_⟩
    have h3 := h2 j hj
    rcases Bool.eq_false_or_eq_true (s j) with h | h <;> simp only [h] at h3 ⊢ <;>
      simp at h3 ⊢ <;> linarith

lemma sector_congr (n : Fin 3 → EuclideanSpace ℝ (Fin 3)) {s t : Fin 3 → Bool}
    {I : Finset (Fin 3)} (h : ∀ j ∈ I, s j = t j) : sector n s I = sector n t I := by
  ext x
  simp only [sector, mem_ofPred_eq]
  constructor
  · intro hx j hj
    rw [← h j hj]
    exact hx j hj
  · intro hx j hj
    rw [h j hj]
    exact hx j hj

lemma sector_empty (n : Fin 3 → EuclideanSpace ℝ (Fin 3)) (s : Fin 3 → Bool) :
    sector n s ∅ = univ := by
  ext x
  simp [sector]

lemma sector_insert (n : Fin 3 → EuclideanSpace ℝ (Fin 3)) (s : Fin 3 → Bool) (I : Finset (Fin 3))
    (j : Fin 3) (hj : j ∉ I) (b : Bool) :
    sector n (Function.update s j b) (insert j I) =
      sector n s I ∩ {x | if b then 0 < inner ℝ (n j) x else inner ℝ (n j) x < 0} := by
  ext x
  simp only [sector, Finset.mem_insert, forall_eq_or_imp, Function.update_self, mem_inter_iff,
    mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, h1⟩
    have h3 := h2 k hk
    rwa [Function.update_of_ne (by rintro rfl; exact hj hk)] at h3
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun k hk => ?_⟩
    rw [Function.update_of_ne (by rintro rfl; exact hj hk)]
    exact h1 k hk

lemma split_meas (μ : Measure (EuclideanSpace ℝ (Fin 3))) (B : Set (EuclideanSpace ℝ (Fin 3)))
    (v : EuclideanSpace ℝ (Fin 3)) (h0 : μ (B ∩ {x | inner ℝ v x = 0}) = 0) :
    μ (B ∩ {x | 0 < inner ℝ v x}) + μ (B ∩ {x | inner ℝ v x < 0}) = μ B := by
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin 3) | 0 < inner ℝ v x} :=
    measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
  rw [← measure_inter_add_sdiff B hm]
  congr 1
  apply le_antisymm
  · apply measure_mono
    intro x hx
    have h1 : inner ℝ v x < 0 := hx.2
    refine ⟨hx.1, ?_⟩
    intro h2
    have h3 : 0 < inner ℝ v x := h2
    linarith
  · calc μ (B \ {x | 0 < inner ℝ v x})
        ≤ μ ((B ∩ {x | inner ℝ v x < 0}) ∪ (B ∩ {x | inner ℝ v x = 0})) := by
          apply measure_mono
          intro x hx
          have h2 : ¬ (0 < inner ℝ v x) := hx.2
          rcases lt_or_eq_of_le (not_lt.1 h2) with h | h
          · exact Or.inl ⟨hx.1, h⟩
          · exact Or.inr ⟨hx.1, h⟩
      _ ≤ μ (B ∩ {x | inner ℝ v x < 0}) + μ (B ∩ {x | inner ℝ v x = 0}) := measure_union_le _ _
      _ = μ (B ∩ {x | inner ℝ v x < 0}) := by rw [h0, add_zero]

lemma split_sector (μ : Measure (EuclideanSpace ℝ (Fin 3))) (A : Set (EuclideanSpace ℝ (Fin 3)))
    (n : Fin 3 → EuclideanSpace ℝ (Fin 3)) (s : Fin 3 → Bool) (I : Finset (Fin 3)) (j : Fin 3)
    (hj : j ∉ I) (h0 : μ (A ∩ {x | inner ℝ (n j) x = 0}) = 0) :
    μ (A ∩ sector n (Function.update s j true) (insert j I)) +
      μ (A ∩ sector n (Function.update s j false) (insert j I)) = μ (A ∩ sector n s I) := by
  rw [sector_insert n s I j hj, sector_insert n s I j hj, ← inter_assoc, ← inter_assoc]
  simp only [if_true, Bool.false_eq_true, if_false]
  exact split_meas μ _ (n j) (measure_mono_null (inter_subset_inter_left _ inter_subset_left) h0)

lemma half_sector (μ : Measure (EuclideanSpace ℝ (Fin 3))) (hμ : ∀ B, μ (-B) = μ B)
    (A : Set (EuclideanSpace ℝ (Fin 3))) (hA : ∀ x ∈ A, -x ∈ A) (hfin : μ A ≠ ⊤)
    (n : Fin 3 → EuclideanSpace ℝ (Fin 3)) (j : Fin 3)
    (h0 : μ (A ∩ {x | inner ℝ (n j) x = 0}) = 0) (s : Fin 3 → Bool) :
    (μ (A ∩ sector n s {j})).toReal = (μ A).toReal / 2 := by
  have hsplit := split_sector μ A n s ∅ j (by simp) h0
  rw [sector_empty, inter_univ, Finset.insert_empty] at hsplit
  have hsym : μ (A ∩ sector n (Function.update s j true) {j}) =
      μ (A ∩ sector n (Function.update s j false) {j}) := by
    rw [← hμ, sector_neg A hA]
    apply congrArg μ
    apply congrArg (A ∩ ·)
    apply sector_congr
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    simp
  have hreal := toReal_add_eq hsplit hfin
  have hsymR := congrArg ENNReal.toReal hsym
  cases h : s j
  · have e : Function.update s j false = s := Function.update_eq_self_iff.2 h.symm
    rw [e] at hreal hsymR
    linarith
  · have e : Function.update s j true = s := Function.update_eq_self_iff.2 h.symm
    rw [e] at hreal hsymR
    linarith

lemma quad_a (μ : Measure (EuclideanSpace ℝ (Fin 3))) (hμ : ∀ B, μ (-B) = μ B)
    (A : Set (EuclideanSpace ℝ (Fin 3))) (hA : ∀ x ∈ A, -x ∈ A) (hfin : μ A ≠ ⊤)
    (n : Fin 3 → EuclideanSpace ℝ (Fin 3)) (j k : Fin 3) (hjk : j ≠ k)
    (h0j : μ (A ∩ {x | inner ℝ (n j) x = 0}) = 0) (h0k : μ (A ∩ {x | inner ℝ (n k) x = 0}) = 0)
    (s : Fin 3 → Bool) :
    (μ (A ∩ sector n s {j, k})).toReal +
      (μ (A ∩ sector n (Function.update s k (!s k)) {j, k})).toReal = (μ A).toReal / 2 := by
  have hk : k ∉ ({j} : Finset (Fin 3)) := by
    rw [Finset.mem_singleton]
    exact fun h => hjk h.symm
  have hsplit := split_sector μ A n s {j} k hk h0k
  have hins : (insert k {j} : Finset (Fin 3)) = {j, k} := Finset.pair_comm k j
  rw [hins] at hsplit
  have hhalf := half_sector μ hμ A hA hfin n j h0j s
  have hfin2 : μ (A ∩ sector n s {j}) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hreal := toReal_add_eq hsplit hfin2
  cases h : s k
  · have e : Function.update s k false = s := Function.update_eq_self_iff.2 h.symm
    rw [e] at hreal
    simp only [Bool.not_false]
    linarith
  · have e : Function.update s k true = s := Function.update_eq_self_iff.2 h.symm
    rw [e] at hreal
    simp only [Bool.not_true]
    linarith

lemma quad_b (μ : Measure (EuclideanSpace ℝ (Fin 3))) (hμ : ∀ B, μ (-B) = μ B)
    (A : Set (EuclideanSpace ℝ (Fin 3))) (hA : ∀ x ∈ A, -x ∈ A) (hfin : μ A ≠ ⊤)
    (n : Fin 3 → EuclideanSpace ℝ (Fin 3)) (j k : Fin 3) (hjk : j ≠ k)
    (h0j : μ (A ∩ {x | inner ℝ (n j) x = 0}) = 0) (h0k : μ (A ∩ {x | inner ℝ (n k) x = 0}) = 0)
    (t : Fin 3 → Bool) (htj : t j = true) (htk : t k = true)
    (ht : (μ (A ∩ sector n t {j, k})).toReal = (μ A).toReal / 4) (s : Fin 3 → Bool) :
    μ (A ∩ sector n s {j, k}) = μ A / 4 := by
  have hpc : ({k, j} : Finset (Fin 3)) = {j, k} := Finset.pair_comm k j
  have a1 := quad_a μ hμ A hA hfin n j k hjk h0j h0k t
  have a2 := quad_a μ hμ A hA hfin n k j hjk.symm h0k h0j t
  rw [hpc] at a2
  have a3 := quad_a μ hμ A hA hfin n j k hjk h0j h0k (Function.update t j false)
  rw [htk] at a1
  rw [htj] at a2
  rw [Function.update_of_ne hjk.symm, htk] at a3
  simp only [Bool.not_true] at a1 a2 a3
  have key : (μ (A ∩ sector n s {j, k})).toReal = (μ A).toReal / 4 := by
    cases hsj : s j <;> cases hsk : s k
    · have e : sector n s {j, k} =
          sector n (Function.update (Function.update t j false) k false) {j, k} := by
        apply sector_congr
        intro i hi
        rw [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · rw [Function.update_of_ne hjk, Function.update_self, hsj]
        · rw [Function.update_self, hsk]
      rw [e]
      linarith
    · have e : sector n s {j, k} = sector n (Function.update t j false) {j, k} := by
        apply sector_congr
        intro i hi
        rw [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · rw [Function.update_self, hsj]
        · rw [Function.update_of_ne hjk.symm, hsk, htk]
      rw [e]
      linarith
    · have e : sector n s {j, k} = sector n (Function.update t k false) {j, k} := by
        apply sector_congr
        intro i hi
        rw [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · rw [Function.update_of_ne hjk, hsj, htj]
        · rw [Function.update_self, hsk]
      rw [e]
      linarith
    · have e : sector n s {j, k} = sector n t {j, k} := by
        apply sector_congr
        intro i hi
        rw [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · rw [hsj, htj]
        · rw [hsk, htk]
      rw [e]
      exact ht
  have hfin1 : μ (A ∩ sector n s {j, k}) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hfin4 : μ A / 4 ≠ ⊤ := ENNReal.div_ne_top hfin (by norm_num)
  rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin4, key, ENNReal.toReal_div]
  norm_num

/-! ## Null sets and finiteness -/

lemma plane_eq (v : EuclideanSpace ℝ (Fin 3)) :
    {x : EuclideanSpace ℝ (Fin 3) | inner ℝ v x = 0} =
      ((Submodule.span ℝ {v})ᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) := by
  ext x
  simp [Submodule.mem_orthogonal_singleton_iff_inner_right]

lemma plane_null (v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0) (A : Set (EuclideanSpace ℝ (Fin 3))) :
    volume (A ∩ {x | inner ℝ v x = 0}) = 0 := by
  apply measure_mono_null inter_subset_right
  rw [plane_eq]
  apply Measure.addHaar_submodule
  intro h
  apply hv
  have hm : v ∈ (Submodule.span ℝ {v})ᗮ := by rw [h]; trivial
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hm
  exact inner_self_eq_zero.1 hm

lemma line_null (a b : EuclideanSpace ℝ (Fin 3)) (hab : LinearIndependent ℝ ![a, b])
    (A : Set (EuclideanSpace ℝ (Fin 3))) :
    μH[2] (A ∩ {x | inner ℝ a x = 0} ∩ {x | inner ℝ b x = 0}) = 0 := by
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (Submodule.span ℝ (Set.range ![a, b]))ᗮ
    with hWdef
  have hW : Module.finrank ℝ W = 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range ![a, b]))
    rw [finrank_span_eq_card hab, finrank_euclideanSpace_fin] at h1
    simp only [Fintype.card_fin] at h1
    rw [hWdef]
    omega
  have hsub : A ∩ {x | inner ℝ a x = 0} ∩ {x | inner ℝ b x = 0} ⊆ (W : Set _) := by
    rintro x ⟨⟨-, ha⟩, hb⟩
    rw [SetLike.mem_coe, hWdef, Submodule.mem_orthogonal]
    intro u hu
    have hle : Submodule.span ℝ (Set.range ![a, b]) ≤
        (Submodule.span ℝ {x})ᗮ := by
      rw [Submodule.span_le]
      rintro y ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [real_inner_comm]
        exact ha
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [real_inner_comm]
        exact hb
    have hu2 := hle hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hu2
    rw [real_inner_comm]
    exact hu2
  have hzero : μH[2] (W : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
    have h2 : (μH[2] : Measure W) = 0 :=
      Real.hausdorffMeasure_of_finrank_lt (by rw [hW]; norm_num)
    have h3 := isometry_subtype_coe.hausdorffMeasure_image (d := 2)
      (Or.inl (by norm_num)) (univ : Set W)
    rw [image_univ, Subtype.range_coe] at h3
    rw [h3, h2]
    rfl
  exact measure_mono_null hsub hzero

lemma section_fin (K : Set (EuclideanSpace ℝ (Fin 3))) (hKc : IsCompact K)
    (v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0) :
    μH[2] (K ∩ {x | inner ℝ v x = 0}) ≠ ⊤ := by
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (Submodule.span ℝ {v})ᗮ with hWdef
  have hW : Module.finrank ℝ W = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v})
    rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at h1
    rw [hWdef]
    omega
  have hset : K ∩ {x | inner ℝ v x = 0} = Subtype.val '' (Subtype.val ⁻¹' K : Set W) := by
    rw [plane_eq]
    ext x
    constructor
    · rintro ⟨hxK, hxW⟩
      exact ⟨⟨x, hxW⟩, hxK, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.2⟩
  rw [hset, isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by norm_num))]
  have hcomp : IsCompact (Subtype.val ⁻¹' K : Set W) :=
    (Submodule.closed_of_finiteDimensional W).isClosedEmbedding_subtypeVal.isCompact_preimage hKc
  have hvol : volume (Subtype.val ⁻¹' K : Set W) ≠ ⊤ := hcomp.measure_lt_top.ne
  have hE := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := W)
  rw [Measure.euclideanHausdorffMeasure_def] at hE
  have hc := Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero (Module.finrank ℝ W)
  have h2 : ((Module.finrank ℝ W : ℕ) : ℝ) = 2 := by rw [hW]; norm_num
  intro htop
  rw [← h2] at htop
  apply hvol
  rw [← hE, Measure.smul_apply, htop, ENNReal.smul_def, smul_eq_mul,
    ENNReal.mul_top (ENNReal.coe_ne_zero.2 hc)]

/-! ## The octant bookkeeping -/

lemma oct_facts (K : Set (EuclideanSpace ℝ (Fin 3))) (hK : ∀ x ∈ K, -x ∈ K) (hKc : IsCompact K)
    (n : Fin 3 → EuclideanSpace ℝ (Fin 3)) (hn : LinearIndependent ℝ n)
    (hq1 : volume (K ∩ sector n ![true, true, true] {0, 1}) = volume K / 4)
    (hq2 : volume (K ∩ sector n ![true, true, true] {0, 2}) = volume K / 4) :
    (volume (K ∩ sector n ![false, true, true] Finset.univ)).toReal =
        (volume (K ∩ sector n ![true, true, true] Finset.univ)).toReal ∧
      (volume (K ∩ sector n ![true, true, false] Finset.univ)).toReal =
        (volume K).toReal / 4 - (volume (K ∩ sector n ![true, true, true] Finset.univ)).toReal ∧
      ((volume (K ∩ sector n ![true, true, true] Finset.univ)).toReal = (volume K).toReal / 8 →
        ∀ s, volume (K ∩ sector n s Finset.univ) = volume K / 8) := by
  have hfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have hnull : ∀ j, volume (K ∩ {x | inner ℝ (n j) x = 0}) = 0 :=
    fun j => plane_null (n j) (hn.ne_zero j) K
  have hfinS : ∀ s I, volume (K ∩ sector n s I) ≠ ⊤ :=
    fun s I => ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hU01 : (insert 2 {0, 1} : Finset (Fin 3)) = Finset.univ := by decide
  have hU02 : (insert 1 {0, 2} : Finset (Fin 3)) = Finset.univ := by decide
  have hI01 : (insert 1 {0} : Finset (Fin 3)) = {0, 1} := by decide
  -- splits
  have s1 := split_sector volume K n ![true, true, true] {0, 1} 2 (by decide) (hnull 2)
  have s2 := split_sector volume K n ![true, false, true] {0, 1} 2 (by decide) (hnull 2)
  have s3 := split_sector volume K n ![true, true, true] {0, 2} 1 (by decide) (hnull 1)
  have s4 := split_sector volume K n ![true, true, true] {0} 1 (by decide) (hnull 1)
  have e1 : Function.update ![true, true, true] (2 : Fin 3) true = ![true, true, true] := by decide
  have e2 : Function.update ![true, true, true] (2 : Fin 3) false = ![true, true, false] := by
    decide
  have e3 : Function.update ![true, false, true] (2 : Fin 3) true = ![true, false, true] := by
    decide
  have e4 : Function.update ![true, false, true] (2 : Fin 3) false = ![true, false, false] := by
    decide
  have e5 : Function.update ![true, true, true] (1 : Fin 3) true = ![true, true, true] := by decide
  have e6 : Function.update ![true, true, true] (1 : Fin 3) false = ![true, false, true] := by
    decide
  rw [e1, e2, hU01] at s1
  rw [e3, e4, hU01] at s2
  rw [e5, e6, hU02] at s3
  rw [e5, e6, hI01] at s4
  have r1 := toReal_add_eq s1 (hfinS _ _)
  have r2 := toReal_add_eq s2 (hfinS _ _)
  have r3 := toReal_add_eq s3 (hfinS _ _)
  have r4 := toReal_add_eq s4 (hfinS _ _)
  have h0 := half_sector volume vol_neg K hK hfin n 0 (hnull 0) ![true, true, true]
  have hq1R : (volume (K ∩ sector n ![true, true, true] {0, 1})).toReal = (volume K).toReal / 4 := by
    rw [hq1, ENNReal.toReal_div]; norm_num
  have hq2R : (volume (K ∩ sector n ![true, true, true] {0, 2})).toReal = (volume K).toReal / 4 := by
    rw [hq2, ENNReal.toReal_div]; norm_num
  -- symmetry
  have sym : ∀ s : Fin 3 → Bool, (volume (K ∩ sector n s Finset.univ)).toReal =
      (volume (K ∩ sector n (fun j => !s j) Finset.univ)).toReal := by
    intro s
    rw [← sector_neg K hK, vol_neg]
  have y1 := sym ![true, true, true]
  have y2 := sym ![true, true, false]
  have y3 := sym ![true, false, true]
  have y4 := sym ![true, false, false]
  have f1 : (fun j => !(![true, true, true] : Fin 3 → Bool) j) = ![false, false, false] := by
    decide
  have f2 : (fun j => !(![true, true, false] : Fin 3 → Bool) j) = ![false, false, true] := by
    decide
  have f3 : (fun j => !(![true, false, true] : Fin 3 → Bool) j) = ![false, true, false] := by
    decide
  have f4 : (fun j => !(![true, false, false] : Fin 3 → Bool) j) = ![false, true, true] := by
    decide
  rw [f1] at y1
  rw [f2] at y2
  rw [f3] at y3
  rw [f4] at y4
  refine ⟨by linarith, by linarith, fun ha s => ?_⟩
  have hs : s = ![s 0, s 1, s 2] := by
    funext i
    fin_cases i <;> rfl
  have hval : (volume (K ∩ sector n s Finset.univ)).toReal = (volume K).toReal / 8 := by
    rw [hs]
    generalize s 0 = a
    generalize s 1 = b
    generalize s 2 = c
    cases a <;> cases b <;> cases c <;> linarith
  have hfin8 : volume K / 8 ≠ ⊤ := ENNReal.div_ne_top hfin (by norm_num)
  rw [← ENNReal.toReal_eq_toReal_iff' (hfinS _ _) hfin8, hval, ENNReal.toReal_div]
  norm_num

/-! ## Set conversions -/

lemma mem_sector_univ (n : Fin 3 → EuclideanSpace ℝ (Fin 3)) (s : Fin 3 → Bool)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ sector n s Finset.univ ↔
      (if s 0 then 0 < inner ℝ (n 0) x else inner ℝ (n 0) x < 0) ∧
      (if s 1 then 0 < inner ℝ (n 1) x else inner ℝ (n 1) x < 0) ∧
      (if s 2 then 0 < inner ℝ (n 2) x else inner ℝ (n 2) x < 0) := by
  simp only [sector, mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨h 0 (Finset.mem_univ _), h 1 (Finset.mem_univ _), h 2 (Finset.mem_univ _)⟩
  · rintro ⟨h0, h1, h2⟩ j -
    fin_cases j
    · exact h0
    · exact h1
    · exact h2

lemma mem_sector_pair (n : Fin 3 → EuclideanSpace ℝ (Fin 3)) (s : Fin 3 → Bool) (j k : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ sector n s {j, k} ↔
      (if s j then 0 < inner ℝ (n j) x else inner ℝ (n j) x < 0) ∧
      (if s k then 0 < inner ℝ (n k) x else inner ℝ (n k) x < 0) := by
  simp only [sector, mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq]

lemma cv_oct (K : Set (EuclideanSpace ℝ (Fin 3))) (n : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    K ∩ {x | 0 < inner ℝ (n 0) x ∧ 0 < inner ℝ (n 1) x ∧ 0 < inner ℝ (n 2) x} =
      K ∩ sector n ![true, true, true] Finset.univ := by
  ext x
  simp only [mem_inter_iff, mem_sector_univ]
  simp

lemma cv_oct_g1 (K : Set (EuclideanSpace ℝ (Fin 3))) (n : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    K ∩ {x | 0 < inner ℝ (-n 0) x ∧ 0 < inner ℝ (n 2) x ∧ 0 < inner ℝ (n 1) x} =
      K ∩ sector n ![false, true, true] Finset.univ := by
  ext x
  simp only [mem_inter_iff, mem_sector_univ]
  simp only [mem_ofPred_eq, inner_neg_left, Left.neg_pos_iff, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Bool.false_eq_true, if_false, if_true]
  tauto

lemma cv_oct_g2 (K : Set (EuclideanSpace ℝ (Fin 3))) (n : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    K ∩ {x | 0 < inner ℝ (n 0) x ∧ 0 < inner ℝ (-n 2) x ∧ 0 < inner ℝ (n 1) x} =
      K ∩ sector n ![true, true, false] Finset.univ := by
  ext x
  simp only [mem_inter_iff, mem_sector_univ]
  simp only [mem_ofPred_eq, inner_neg_left, Left.neg_pos_iff, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, if_true]
  tauto

lemma cv_pair (K : Set (EuclideanSpace ℝ (Fin 3))) (n : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (j k : Fin 3) (t : Fin 3 → Bool) (htj : t j = true) (htk : t k = true) :
    K ∩ {x | 0 < inner ℝ (n j) x ∧ 0 < inner ℝ (n k) x} = K ∩ sector n t {j, k} := by
  ext x
  simp only [mem_inter_iff, mem_sector_pair, htj, htk, if_true, mem_ofPred_eq]

lemma cv_quad (K : Set (EuclideanSpace ℝ (Fin 3))) (n : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (i j k : Fin 3) (t : Fin 3 → Bool) (htj : t j = true) (htk : t k = true) :
    K ∩ {x | inner ℝ (n i) x = 0 ∧ 0 < inner ℝ (n j) x ∧ 0 < inner ℝ (n k) x} =
      K ∩ {x | inner ℝ (n i) x = 0} ∩ sector n t {j, k} := by
  ext x
  simp only [mem_inter_iff, mem_sector_pair, htj, htk, if_true, mem_ofPred_eq]
  tauto

lemma cv_quad_negj (K : Set (EuclideanSpace ℝ (Fin 3))) (n : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (i j k : Fin 3) (t : Fin 3 → Bool) (htj : t j = false) (htk : t k = true) :
    K ∩ {x | inner ℝ (n i) x = 0 ∧ 0 < inner ℝ (-n j) x ∧ 0 < inner ℝ (n k) x} =
      K ∩ {x | inner ℝ (n i) x = 0} ∩ sector n t {j, k} := by
  ext x
  simp only [mem_inter_iff, mem_sector_pair, htj, htk, if_true, Bool.false_eq_true, if_false,
    mem_ofPred_eq, inner_neg_left, Left.neg_pos_iff]
  tauto

lemma cv_quad_negk (K : Set (EuclideanSpace ℝ (Fin 3))) (n : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (i j k : Fin 3) (t : Fin 3 → Bool) (htj : t j = true) (htk : t k = false) :
    K ∩ {x | inner ℝ (n i) x = 0 ∧ 0 < inner ℝ (n j) x ∧ 0 < inner ℝ (-n k) x} =
      K ∩ {x | inner ℝ (n i) x = 0} ∩ sector n t {j, k} := by
  ext x
  simp only [mem_inter_iff, mem_sector_pair, htj, htk, if_true, Bool.false_eq_true, if_false,
    mem_ofPred_eq, inner_neg_left, Left.neg_pos_iff]
  tauto

/-! ## The main theorem -/

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_271972.main := by
  intro h1 h2 h3 K hconv hcomp hint hsymm
  obtain ⟨Φ, hΦc, hΦ⟩ := h2 K hconv hcomp hint hsymm
  obtain ⟨hvc, hac⟩ := h3 K hconv hcomp hint hsymm
  have hmaps : Set.MapsTo Φ
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ))
      {n | LinearIndependent ℝ n} := fun U hU => (hΦ U hU).1
  have hfinV : volume K ≠ ⊤ := hcomp.measure_lt_top.ne
  -- facts at a fixed admissible family of normals
  have hplane : ∀ (n : Fin 3 → EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
      ∀ x ∈ K ∩ {x | inner ℝ (n i) x = 0}, -x ∈ K ∩ {x | inner ℝ (n i) x = 0} := by
    rintro n i x ⟨hx1, hx2⟩
    refine ⟨hsymm x hx1, ?_⟩
    simp only [mem_ofPred_eq, inner_neg_right] at hx2 ⊢
    rw [hx2, neg_zero]
  have hlnull : ∀ (n : Fin 3 → EuclideanSpace ℝ (Fin 3)), LinearIndependent ℝ n →
      ∀ i j : Fin 3, i ≠ j →
      μH[2] ((K ∩ {x | inner ℝ (n i) x = 0}) ∩ {x | inner ℝ (n j) x = 0}) = 0 := by
    intro n hn i j hij
    have hab : LinearIndependent ℝ ![n i, n j] := by
      have hinj : Function.Injective ![i, j] := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
      have := hn.comp ![i, j] hinj
      convert this using 1
      funext t
      fin_cases t <;> rfl
    exact line_null (n i) (n j) hab K
  -- quadrant relations on the section by plane `i`, with the pair of other indices `j, k`
  have hquadA : ∀ (n : Fin 3 → EuclideanSpace ℝ (Fin 3)), LinearIndependent ℝ n →
      ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ s : Fin 3 → Bool,
      (μH[2] (K ∩ {x | inner ℝ (n i) x = 0} ∩ sector n s {j, k})).toReal +
        (μH[2] (K ∩ {x | inner ℝ (n i) x = 0} ∩
          sector n (Function.update s k (!s k)) {j, k})).toReal =
        (μH[2] (K ∩ {x | inner ℝ (n i) x = 0})).toReal / 2 := by
    intro n hn i j k hij hik hjk s
    exact quad_a μH[2] haus_neg _ (hplane n i) (section_fin K hcomp (n i) (hn.ne_zero i)) n j k
      hjk (hlnull n hn i j hij) (hlnull n hn i k hik) s
  have hquadB : ∀ (n : Fin 3 → EuclideanSpace ℝ (Fin 3)), LinearIndependent ℝ n →
      ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (μH[2] (K ∩ {x | inner ℝ (n i) x = 0} ∩ sector n ![true, true, true] {j, k})).toReal =
        (μH[2] (K ∩ {x | inner ℝ (n i) x = 0})).toReal / 4 → ∀ s : Fin 3 → Bool,
      μH[2] (K ∩ {x | inner ℝ (n i) x = 0} ∩ sector n s {j, k}) =
        μH[2] (K ∩ {x | inner ℝ (n i) x = 0}) / 4 := by
    intro n hn i j k hij hik hjk ht s
    exact quad_b μH[2] haus_neg _ (hplane n i) (section_fin K hcomp (n i) (hn.ne_zero i)) n j k
      hjk (hlnull n hn i j hij) (hlnull n hn i k hik) ![true, true, true]
      (by fin_cases j <;> rfl) (by fin_cases k <;> rfl) ht s
  -- the test map
  let F : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ) := fun U =>
    ![(volume K).toReal / 8 - (volume (K ∩ {x | 0 < inner ℝ (Φ U 0) x ∧
          0 < inner ℝ (Φ U 1) x ∧ 0 < inner ℝ (Φ U 2) x})).toReal,
      (μH[2] (K ∩ {x | inner ℝ (Φ U 1) x = 0})).toReal / 4 -
        (μH[2] (K ∩ {x | inner ℝ (Φ U 1) x = 0 ∧ 0 < inner ℝ (Φ U 0) x ∧
          0 < inner ℝ (Φ U 2) x})).toReal,
      (μH[2] (K ∩ {x | inner ℝ (Φ U 2) x = 0})).toReal / 4 -
        (μH[2] (K ∩ {x | inner ℝ (Φ U 2) x = 0 ∧ 0 < inner ℝ (Φ U 0) x ∧
          0 < inner ℝ (Φ U 1) x})).toReal]
  have hcont : ContinuousOn F
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
    refine continuousOn_pi.2 (fun i => ?_)
    fin_cases i
    · exact continuousOn_const.sub (hvc.comp hΦc hmaps)
    · exact (((hac 1 0 2).1.comp hΦc hmaps).div_const 4).sub ((hac 1 0 2).2.comp hΦc hmaps)
    · exact (((hac 2 0 1).1.comp hΦc hmaps).div_const 4).sub ((hac 2 0 1).2.comp hΦc hmaps)
  have hoct : ∀ U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (volume (K ∩ sector (Φ U) ![false, true, true] Finset.univ)).toReal =
        (volume (K ∩ sector (Φ U) ![true, true, true] Finset.univ)).toReal ∧
      (volume (K ∩ sector (Φ U) ![true, true, false] Finset.univ)).toReal =
        (volume K).toReal / 4 - (volume (K ∩ sector (Φ U) ![true, true, true] Finset.univ)).toReal ∧
      ((volume (K ∩ sector (Φ U) ![true, true, true] Finset.univ)).toReal = (volume K).toReal / 8 →
        ∀ s, volume (K ∩ sector (Φ U) s Finset.univ) = volume K / 8) := by
    intro U hU
    obtain ⟨hli, -, -, hq1, hq2, -⟩ := hΦ U hU
    rw [cv_pair K (Φ U) 0 1 ![true, true, true] rfl rfl] at hq1
    rw [cv_pair K (Φ U) 0 2 ![true, true, true] rfl rfl] at hq2
    exact oct_facts K hsymm hcomp (Φ U) hli hq1 hq2
  have heq1 : ∀ U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      F (Matrix.of ![-U 0, U 1, -U 2]) = ![F U 0, -F U 2, -F U 1] := by
    intro U hU
    obtain ⟨hli, hg1, -, -, -, -⟩ := hΦ U hU
    have o := hoct U hU
    have a1 := hquadA (Φ U) hli 2 1 0 (by decide) (by decide) (by decide) ![true, true, true]
    have a2 := hquadA (Φ U) hli 1 2 0 (by decide) (by decide) (by decide) ![true, true, true]
    have e0 : Function.update ![true, true, true] (0 : Fin 3)
        (!(![true, true, true] : Fin 3 → Bool) 0) = ![false, true, true] := by decide
    rw [Finset.pair_comm 1 0, e0] at a1
    rw [Finset.pair_comm 2 0, e0] at a2
    simp only [F, hg1]
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [cv_oct_g1, cv_oct]
      linarith [o.1]
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [cv_quad_negj K (Φ U) 2 0 1 ![false, true, true] rfl rfl,
        cv_quad K (Φ U) 2 0 1 ![true, true, true] rfl rfl]
      linarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [cv_quad_negj K (Φ U) 1 0 2 ![false, true, true] rfl rfl,
        cv_quad K (Φ U) 1 0 2 ![true, true, true] rfl rfl]
      linarith
  have heq2 : ∀ U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      F (Matrix.of ![U 0, U 2, -U 1]) = ![-F U 0, F U 2, -F U 1] := by
    intro U hU
    obtain ⟨hli, -, hg2, -, -, -⟩ := hΦ U hU
    have o := hoct U hU
    have a3 := hquadA (Φ U) hli 1 0 2 (by decide) (by decide) (by decide) ![true, true, true]
    have e2 : Function.update ![true, true, true] (2 : Fin 3)
        (!(![true, true, true] : Fin 3 → Bool) 2) = ![true, true, false] := by decide
    rw [e2] at a3
    simp only [F, hg2]
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [cv_oct_g2, cv_oct]
      linarith [o.2.1]
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, inner_neg_left, neg_eq_zero]
    · simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [cv_quad_negk K (Φ U) 1 0 2 ![true, true, false] rfl rfl,
        cv_quad K (Φ U) 1 0 2 ![true, true, true] rfl rfl]
      linarith
  obtain ⟨U, hU, hF⟩ := h1 F hcont heq1 heq2
  obtain ⟨hli, -, -, -, -, hqa⟩ := hΦ U hU
  have c0 := congrFun hF 0
  have c1 := congrFun hF 1
  have c2 := congrFun hF 2
  simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at c0 c1 c2
  rw [cv_oct] at c0
  rw [cv_quad K (Φ U) 1 0 2 ![true, true, true] rfl rfl] at c1
  rw [cv_quad K (Φ U) 2 0 1 ![true, true, true] rfl rfl] at c2
  rw [cv_quad K (Φ U) 0 1 2 ![true, true, true] rfl rfl] at hqa
  refine ⟨Φ U, hli, (hoct U hU).2.2 (by linarith), ?_⟩
  intro i s
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
  · rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide]
    refine hquadB (Φ U) hli 0 1 2 (by decide) (by decide) (by decide) ?_ s
    rw [hqa, ENNReal.toReal_div]
    norm_num
  · rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide]
    exact hquadB (Φ U) hli 1 0 2 (by decide) (by decide) (by decide) (by linarith) s
  · rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide]
    exact hquadB (Φ U) hli 2 0 1 (by decide) (by decide) (by decide) (by linarith) s

end OMA.R_mo_271972_R1


namespace OMACombCase1


namespace MO271972

/-! # Local 1D, 2D, and 3D Mod-2 Parity Lemmas -/

/-- 2D determinant of two vectors in `ℝ × ℝ`. -/
def det2 (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

/-- 3D determinant of three vectors in `ℝ × (ℝ × ℝ)`. -/
def det3 (a b c : ℝ × (ℝ × ℝ)) : ℝ :=
  a.1 * det2 b.2 c.2 + b.1 * det2 c.2 a.2 + c.1 * det2 a.2 b.2

lemma det2_swap (a b : ℝ × ℝ) : det2 b a = -det2 a b := by
  unfold det2; ring

lemma plucker (q0 q1 q2 q3 : ℝ × ℝ) :
    det2 q0 q1 * det2 q2 q3 - det2 q0 q2 * det2 q1 q3 + det2 q0 q3 * det2 q1 q2 = 0 := by
  unfold det2; ring

lemma det2_linear_comb_1 (a b c : ℝ × ℝ) :
    det2 b c * a.1 + det2 c a * b.1 + det2 a b * c.1 = 0 := by
  unfold det2; ring

lemma det2_linear_comb_2 (a b c : ℝ × ℝ) :
    det2 b c * a.2 + det2 c a * b.2 + det2 a b * c.2 = 0 := by
  unfold det2; ring

/-- Indicator `Prop → ZMod 2`. -/
noncomputable def ind2 (P : Prop) : ZMod 2 :=
  by classical exact if P then 1 else 0

lemma ind2_congr {P Q : Prop} (h : P ↔ Q) : ind2 P = ind2 Q := by
  unfold ind2; classical simp only [h]

lemma ind2_true {P : Prop} (h : P) : ind2 P = 1 := by
  unfold ind2; classical exact if_pos h

lemma ind2_false {P : Prop} (h : ¬P) : ind2 P = 0 := by
  unfold ind2; classical exact if_neg h

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

/-- `hitsOrigin2P a b c` holds iff `(0, 0)` lies in the open triangle `conv°(a, b, c)`. -/
def hitsOrigin2P (a b c : ℝ × ℝ) : Prop :=
  (0 < det2 b c ∧ 0 < det2 c a ∧ 0 < det2 a b) ∨
  (det2 b c < 0 ∧ det2 c a < 0 ∧ det2 a b < 0)

noncomputable def hitsOrigin2 (a b c : ℝ × ℝ) : ZMod 2 := ind2 (hitsOrigin2P a b c)

/-- `hitsRay3P a b c` holds iff the open triangle `conv°(a, b, c)` hits `{(t, 0, 0) | t > 0}`. -/
def hitsRay3P (a b c : ℝ × (ℝ × ℝ)) : Prop :=
  (0 < det2 b.2 c.2 ∧ 0 < det2 c.2 a.2 ∧ 0 < det2 a.2 b.2 ∧ 0 < det3 a b c) ∨
  (det2 b.2 c.2 < 0 ∧ det2 c.2 a.2 < 0 ∧ det2 a.2 b.2 < 0 ∧ det3 a b c < 0)

noncomputable def hitsRay3 (a b c : ℝ × (ℝ × ℝ)) : ZMod 2 := ind2 (hitsRay3P a b c)

/-- `crossesPosXP a b` holds iff the open segment `(a, b)` crosses `{(x, 0) | x > 0}`. -/
def crossesPosXP (a b : ℝ × ℝ) : Prop :=
  (a.2 < 0 ∧ 0 < b.2 ∧ 0 < det2 a b) ∨ (b.2 < 0 ∧ 0 < a.2 ∧ det2 a b < 0)

noncomputable def crossesPosX (a b : ℝ × ℝ) : ZMod 2 := ind2 (crossesPosXP a b)

/-- Quadrant / half-plane indicators for Lemma 1D. -/
noncomputable def inQ1 (a : ℝ × ℝ) : ZMod 2 := ind2 (0 < a.1 ∧ 0 < a.2)
noncomputable def inQ4 (a : ℝ × ℝ) : ZMod 2 := ind2 (0 < a.1 ∧ a.2 < 0)
noncomputable def inHPos (a : ℝ × ℝ) : ZMod 2 := ind2 (0 < a.2)

/-! ### Symmetry lemmas -/

lemma det3_perm_12 (a b c : ℝ × (ℝ × ℝ)) : det3 b a c = -det3 a b c := by
  unfold det3 det2; ring

lemma det3_perm_23 (a b c : ℝ × (ℝ × ℝ)) : det3 a c b = -det3 a b c := by
  unfold det3 det2; ring

lemma det3_cyc (a b c : ℝ × (ℝ × ℝ)) : det3 b c a = det3 a b c := by
  unfold det3 det2; ring

lemma hitsOrigin2P_cyc (a b c : ℝ × ℝ) : hitsOrigin2P b c a ↔ hitsOrigin2P a b c := by
  unfold hitsOrigin2P; tauto

lemma hitsOrigin2P_swap12 (a b c : ℝ × ℝ) : hitsOrigin2P b a c ↔ hitsOrigin2P a b c := by
  unfold hitsOrigin2P
  rw [det2_swap c a, det2_swap a b, det2_swap b c]
  constructor <;> rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · right; exact ⟨by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith⟩

lemma hitsOrigin2_cyc (a b c : ℝ × ℝ) : hitsOrigin2 b c a = hitsOrigin2 a b c :=
  ind2_congr (hitsOrigin2P_cyc a b c)

lemma hitsOrigin2_swap12 (a b c : ℝ × ℝ) : hitsOrigin2 b a c = hitsOrigin2 a b c :=
  ind2_congr (hitsOrigin2P_swap12 a b c)

lemma hitsOrigin2_swap23 (a b c : ℝ × ℝ) : hitsOrigin2 a c b = hitsOrigin2 a b c := by
  rw [← hitsOrigin2_cyc, hitsOrigin2_swap12, hitsOrigin2_cyc, hitsOrigin2_cyc]

lemma hitsRay3P_cyc (a b c : ℝ × (ℝ × ℝ)) : hitsRay3P b c a ↔ hitsRay3P a b c := by
  unfold hitsRay3P; rw [det3_cyc]; tauto

lemma hitsRay3P_swap12 (a b c : ℝ × (ℝ × ℝ)) : hitsRay3P b a c ↔ hitsRay3P a b c := by
  unfold hitsRay3P
  rw [det2_swap c.2 a.2, det2_swap a.2 b.2, det2_swap b.2 c.2, det3_perm_12]
  constructor <;> rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
  · right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma hitsRay3_cyc (a b c : ℝ × (ℝ × ℝ)) : hitsRay3 b c a = hitsRay3 a b c :=
  ind2_congr (hitsRay3P_cyc a b c)

lemma hitsRay3_swap12 (a b c : ℝ × (ℝ × ℝ)) : hitsRay3 b a c = hitsRay3 a b c :=
  ind2_congr (hitsRay3P_swap12 a b c)

lemma hitsRay3_swap23 (a b c : ℝ × (ℝ × ℝ)) : hitsRay3 a c b = hitsRay3 a b c := by
  rw [← hitsRay3_cyc, hitsRay3_swap12, hitsRay3_cyc, hitsRay3_cyc]

lemma crossesPosXP_symm (a b : ℝ × ℝ) : crossesPosXP b a ↔ crossesPosXP a b := by
  unfold crossesPosXP
  rw [det2_swap a b]
  constructor <;> rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · right; exact ⟨h1, h2, by linarith⟩
  · left; exact ⟨h1, h2, by linarith⟩
  · right; exact ⟨h1, h2, by linarith⟩
  · left; exact ⟨h1, h2, by linarith⟩

lemma crossesPosX_symm (a b : ℝ × ℝ) : crossesPosX b a = crossesPosX a b :=
  ind2_congr (crossesPosXP_symm a b)

/-! ### D4 actions on `ℝ × (ℝ × ℝ)` and `ℝ × ℝ` -/

def g1_2 (v : ℝ × ℝ) : ℝ × ℝ := (-v.1, v.2)
def g2_2 (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

def g1_3 (v : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) := (v.1, g1_2 v.2)
def g2_3 (v : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) := (-v.1, g2_2 v.2)

lemma det2_g1 (a b : ℝ × ℝ) : det2 (g1_2 a) (g1_2 b) = -det2 a b := by
  unfold det2 g1_2; ring

lemma det2_g2 (a b : ℝ × ℝ) : det2 (g2_2 a) (g2_2 b) = det2 a b := by
  unfold det2 g2_2; ring

lemma det3_g1 (a b c : ℝ × (ℝ × ℝ)) : det3 (g1_3 a) (g1_3 b) (g1_3 c) = -det3 a b c := by
  unfold det3 g1_3 det2 g1_2; ring

lemma det3_g2 (a b c : ℝ × (ℝ × ℝ)) : det3 (g2_3 a) (g2_3 b) (g2_3 c) = -det3 a b c := by
  unfold det3 g2_3 det2 g2_2; ring

lemma hitsRay3_g1 (a b c : ℝ × (ℝ × ℝ)) :
    hitsRay3 (g1_3 a) (g1_3 b) (g1_3 c) = hitsRay3 a b c := by
  apply ind2_congr
  unfold hitsRay3P
  rw [det3_g1]
  simp only [g1_3, det2_g1]
  constructor <;> rintro (⟨h1, h2, h4, h5⟩ | ⟨h1, h2, h4, h5⟩)
  · right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma hitsRay3_g2_g2 (a b c : ℝ × (ℝ × ℝ)) :
    hitsRay3 (g2_3 (g2_3 a)) (g2_3 (g2_3 b)) (g2_3 (g2_3 c)) = hitsRay3 a b c := by
  apply ind2_congr
  unfold hitsRay3P
  have h3 : det3 (g2_3 (g2_3 a)) (g2_3 (g2_3 b)) (g2_3 (g2_3 c)) = det3 a b c := by
    rw [det3_g2, det3_g2, neg_neg]
  rw [h3]
  simp only [g2_3, det2_g2]

lemma hitsRay3_g2_add (a b c : ℝ × (ℝ × ℝ)) (hd : det3 a b c ≠ 0) :
    hitsRay3 a b c + hitsRay3 (g2_3 a) (g2_3 b) (g2_3 c) = hitsOrigin2 a.2 b.2 c.2 := by
  have hg2 : hitsRay3P (g2_3 a) (g2_3 b) (g2_3 c) ↔
      (0 < det2 b.2 c.2 ∧ 0 < det2 c.2 a.2 ∧ 0 < det2 a.2 b.2 ∧ det3 a b c < 0) ∨
      (det2 b.2 c.2 < 0 ∧ det2 c.2 a.2 < 0 ∧ det2 a.2 b.2 < 0 ∧ 0 < det3 a b c) := by
    unfold hitsRay3P
    rw [det3_g2]
    simp only [g2_3, det2_g2]
    constructor <;> rintro (⟨h1, h2, h4, h5⟩ | ⟨h1, h2, h4, h5⟩)
    · left; exact ⟨h1, h2, h4, by linarith⟩
    · right; exact ⟨h1, h2, h4, by linarith⟩
    · left; exact ⟨h1, h2, h4, by linarith⟩
    · right; exact ⟨h1, h2, h4, by linarith⟩
  unfold hitsRay3 hitsOrigin2
  rw [ind2_congr hg2]
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · by_cases hpos : 0 < det2 b.2 c.2 ∧ 0 < det2 c.2 a.2 ∧ 0 < det2 a.2 b.2
    · rw [ind2_false (by unfold hitsRay3P; rintro (⟨_,_,_,h⟩|⟨h,_,_,_⟩) <;> linarith [hpos.1]),
          ind2_true (Or.inl ⟨hpos.1, hpos.2.1, hpos.2.2, hlt⟩),
          ind2_true (P := hitsOrigin2P a.2 b.2 c.2) (Or.inl hpos)]; decide
    · by_cases hneg : det2 b.2 c.2 < 0 ∧ det2 c.2 a.2 < 0 ∧ det2 a.2 b.2 < 0
      · rw [ind2_true (P := hitsRay3P a b c) (Or.inr ⟨hneg.1, hneg.2.1, hneg.2.2, hlt⟩),
            ind2_false (by rintro (⟨h,_,_,_⟩|⟨_,_,_,h⟩) <;> linarith [hneg.1]),
            ind2_true (P := hitsOrigin2P a.2 b.2 c.2) (Or.inr hneg)]; decide
      · rw [ind2_false (by unfold hitsRay3P; rintro (⟨x,y,z,_⟩|⟨x,y,z,_⟩); exact hpos ⟨x,y,z⟩; exact hneg ⟨x,y,z⟩),
            ind2_false (by rintro (⟨x,y,z,_⟩|⟨x,y,z,_⟩); exact hpos ⟨x,y,z⟩; exact hneg ⟨x,y,z⟩),
            ind2_false (by unfold hitsOrigin2P; tauto)]; decide
  · by_cases hpos : 0 < det2 b.2 c.2 ∧ 0 < det2 c.2 a.2 ∧ 0 < det2 a.2 b.2
    · rw [ind2_true (P := hitsRay3P a b c) (Or.inl ⟨hpos.1, hpos.2.1, hpos.2.2, hgt⟩),
          ind2_false (by rintro (⟨_,_,_,h⟩|⟨h,_,_,_⟩) <;> linarith [hpos.1]),
          ind2_true (P := hitsOrigin2P a.2 b.2 c.2) (Or.inl hpos)]; decide
    · by_cases hneg : det2 b.2 c.2 < 0 ∧ det2 c.2 a.2 < 0 ∧ det2 a.2 b.2 < 0
      · rw [ind2_false (by unfold hitsRay3P; rintro (⟨h,_,_,_⟩|⟨_,_,_,h⟩) <;> linarith [hneg.1]),
            ind2_true (Or.inr ⟨hneg.1, hneg.2.1, hneg.2.2, hgt⟩),
            ind2_true (P := hitsOrigin2P a.2 b.2 c.2) (Or.inr hneg)]; decide
      · rw [ind2_false (by unfold hitsRay3P; rintro (⟨x,y,z,_⟩|⟨x,y,z,_⟩); exact hpos ⟨x,y,z⟩; exact hneg ⟨x,y,z⟩),
            ind2_false (by rintro (⟨x,y,z,_⟩|⟨x,y,z,_⟩); exact hpos ⟨x,y,z⟩; exact hneg ⟨x,y,z⟩),
            ind2_false (by unfold hitsOrigin2P; tauto)]; decide

/-! ### Fast Boolean sign helper for 1D and 2D parity lemmas -/

/-- Sign of a nonzero real as a `Bool` (`true` iff `> 0`). -/
noncomputable def posB (x : ℝ) : Bool := by classical exact decide (0 < x)

lemma posB_eq_true {x : ℝ} : posB x = true ↔ 0 < x := by
  unfold posB; classical simp

lemma posB_eq_false {x : ℝ} (hx : x ≠ 0) : posB x = false ↔ x < 0 := by
  unfold posB; classical
  simp only [decide_eq_false_iff_not, not_lt]
  exact ⟨fun h => lt_of_le_of_ne h hx, fun h => h.le⟩

lemma ind2_of_bool (b : Bool) {P : Prop} (h : P ↔ b = true) :
    ind2 P = if b then 1 else 0 := by
  cases b
  · rw [ind2_false (by simp [h])]; rfl
  · rw [ind2_true (by simp [h])]; rfl

lemma crossesPosX_eq_bool (a b : ℝ × ℝ) (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) (hd : det2 a b ≠ 0) :
    crossesPosX a b =
      if ((!posB a.2 && posB b.2 && posB (det2 a b)) ||
          (!posB b.2 && posB a.2 && !posB (det2 a b))) then 1 else 0 := by
  apply ind2_of_bool
  unfold crossesPosXP
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    posB_eq_true, posB_eq_false ha, posB_eq_false hb, posB_eq_false hd, and_assoc]

/-! ### Lemma 1D: Edge crossing identities under `D4` -/

lemma det2_sign_constraint (a b : ℝ × ℝ)
    (ha1 : a.1 ≠ 0) (ha2 : a.2 ≠ 0) (hb1 : b.1 ≠ 0) (hb2 : b.2 ≠ 0) (hd : det2 a b ≠ 0) :
    let sa1 := posB a.1; let sa2 := posB a.2
    let sb1 := posB b.1; let sb2 := posB b.2
    let sd := posB (det2 a b)
    (sa1 == sb2) = true ∧ (sa2 == sb1) = false → sd = true := by
  dsimp only
  rintro ⟨h1, h2⟩
  rw [posB_eq_true]
  by_contra hle
  have hlt : det2 a b < 0 := lt_of_le_of_ne (not_lt.mp hle) hd
  unfold det2 at hlt
  cases hsa1 : posB a.1 <;> cases hsa2 : posB a.2 <;>
  cases hsb1 : posB b.1 <;> cases hsb2 : posB b.2 <;>
  simp_all [posB_eq_true, posB_eq_false ha1, posB_eq_false ha2,
            posB_eq_false hb1, posB_eq_false hb2] <;> nlinarith

lemma det2_sign_constraint_neg (a b : ℝ × ℝ)
    (ha1 : a.1 ≠ 0) (ha2 : a.2 ≠ 0) (hb1 : b.1 ≠ 0) (hb2 : b.2 ≠ 0) (hd : det2 a b ≠ 0) :
    let sa1 := posB a.1; let sa2 := posB a.2
    let sb1 := posB b.1; let sb2 := posB b.2
    let sd := posB (det2 a b)
    (sa1 == sb2) = false ∧ (sa2 == sb1) = true → sd = false := by
  dsimp only
  rintro ⟨h1, h2⟩
  rw [posB_eq_false hd]
  by_contra hge
  have hgt : 0 < det2 a b := lt_of_le_of_ne (not_lt.mp hge) hd.symm
  unfold det2 at hgt
  cases hsa1 : posB a.1 <;> cases hsa2 : posB a.2 <;>
  cases hsb1 : posB b.1 <;> cases hsb2 : posB b.2 <;>
  simp_all [posB_eq_true, posB_eq_false ha1, posB_eq_false ha2,
            posB_eq_false hb1, posB_eq_false hb2] <;> nlinarith

private lemma edge_bool_g2_3 :
    ∀ sa1 sa2 sb1 sb2 sd : Bool,
      ((sa1 == sb2) = true ∧ (sa2 == sb1) = false → sd = true) →
      ((sa1 == sb2) = false ∧ (sa2 == sb1) = true → sd = false) →
      (if ((!sa2 && sb2 && sd) || (!sb2 && sa2 && !sd)) then (1 : ZMod 2) else 0) +
      (if ((sa1 && !sb1 && sd) || (sb1 && !sa1 && !sd)) then (1 : ZMod 2) else 0) =
      (if (sa1 && sa2) then 1 else 0) + (if (sb1 && sb2) then 1 else 0) := by
  decide

lemma edge_cross_g2_3 (a b : ℝ × ℝ)
    (ha1 : a.1 ≠ 0) (ha2 : a.2 ≠ 0) (hb1 : b.1 ≠ 0) (hb2 : b.2 ≠ 0) (hd : det2 a b ≠ 0) :
    crossesPosX a b + crossesPosX (g2_2 (g2_2 (g2_2 a))) (g2_2 (g2_2 (g2_2 b))) =
      inQ1 a + inQ1 b := by
  have h1 := crossesPosX_eq_bool a b ha2 hb2 hd
  have h2 : crossesPosX (g2_2 (g2_2 (g2_2 a))) (g2_2 (g2_2 (g2_2 b))) =
      if ((posB a.1 && !posB b.1 && posB (det2 a b)) ||
          (posB b.1 && !posB a.1 && !posB (det2 a b))) then 1 else 0 := by
    apply ind2_of_bool
    unfold crossesPosXP
    rw [det2_g2, det2_g2, det2_g2]
    simp only [g2_2, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false ha1, posB_eq_false hb1, posB_eq_false hd, and_assoc]
    constructor <;> rintro (⟨x,y,z⟩|⟨x,y,z⟩)
    · left; exact ⟨by linarith, by linarith, z⟩
    · right; exact ⟨by linarith, by linarith, z⟩
    · left; exact ⟨by linarith, by linarith, z⟩
    · right; exact ⟨by linarith, by linarith, z⟩
  have h3 : inQ1 a = if (posB a.1 && posB a.2) then 1 else 0 := by
    apply ind2_of_bool; simp [posB_eq_true]
  have h4 : inQ1 b = if (posB b.1 && posB b.2) then 1 else 0 := by
    apply ind2_of_bool; simp [posB_eq_true]
  rw [h1, h2, h3, h4]
  exact edge_bool_g2_3 (posB a.1) (posB a.2) (posB b.1) (posB b.2) (posB (det2 a b))
    (det2_sign_constraint a b ha1 ha2 hb1 hb2 hd)
    (det2_sign_constraint_neg a b ha1 ha2 hb1 hb2 hd)

lemma edge_cross_g2_3_g1 (a b : ℝ × ℝ)
    (ha1 : a.1 ≠ 0) (ha2 : a.2 ≠ 0) (hb1 : b.1 ≠ 0) (hb2 : b.2 ≠ 0) (hd : det2 a b ≠ 0) :
    crossesPosX a b + crossesPosX (g2_2 (g2_2 (g2_2 (g1_2 a)))) (g2_2 (g2_2 (g2_2 (g1_2 b)))) =
      inQ1 a + inQ1 b := by
  have h1 := crossesPosX_eq_bool a b ha2 hb2 hd
  have h2 : crossesPosX (g2_2 (g2_2 (g2_2 (g1_2 a)))) (g2_2 (g2_2 (g2_2 (g1_2 b)))) =
      if ((posB a.1 && !posB b.1 && posB (det2 a b)) ||
          (posB b.1 && !posB a.1 && !posB (det2 a b))) then 1 else 0 := by
    apply ind2_of_bool
    unfold crossesPosXP
    rw [det2_g2, det2_g2, det2_g2, det2_g1]
    simp only [g2_2, g1_2, neg_neg, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false ha1, posB_eq_false hb1, posB_eq_false hd, and_assoc]
    constructor <;> rintro (⟨x,y,z⟩|⟨x,y,z⟩)
    · right; exact ⟨by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith⟩
  have h3 : inQ1 a = if (posB a.1 && posB a.2) then 1 else 0 := by
    apply ind2_of_bool; simp [posB_eq_true]
  have h4 : inQ1 b = if (posB b.1 && posB b.2) then 1 else 0 := by
    apply ind2_of_bool; simp [posB_eq_true]
  rw [h1, h2, h3, h4]
  exact edge_bool_g2_3 (posB a.1) (posB a.2) (posB b.1) (posB b.2) (posB (det2 a b))
    (det2_sign_constraint a b ha1 ha2 hb1 hb2 hd)
    (det2_sign_constraint_neg a b ha1 ha2 hb1 hb2 hd)

lemma edge_cross_g2_2_g1 (a b : ℝ × ℝ) :
    crossesPosX a b + crossesPosX (g2_2 (g2_2 (g1_2 a))) (g2_2 (g2_2 (g1_2 b))) = 0 := by
  have h : crossesPosX (g2_2 (g2_2 (g1_2 a))) (g2_2 (g2_2 (g1_2 b))) = crossesPosX a b := by
    apply ind2_congr
    unfold crossesPosXP
    rw [det2_g2, det2_g2, det2_g1]
    simp only [g2_2, g1_2, neg_neg]
    constructor <;> rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · right; exact ⟨by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith⟩
  rw [h, zmod2_add_self]

private lemma edge_bool_g2_g1 :
    ∀ sa1 sa2 sb1 sb2 sd : Bool,
      ((sa1 == sb2) = true ∧ (sa2 == sb1) = false → sd = true) →
      ((sa1 == sb2) = false ∧ (sa2 == sb1) = true → sd = false) →
      (if ((!sa2 && sb2 && sd) || (!sb2 && sa2 && !sd)) then (1 : ZMod 2) else 0) +
      (if ((sa1 && !sb1 && !sd) || (sb1 && !sa1 && sd)) then (1 : ZMod 2) else 0) =
      (if (sa1 && !sa2) then 1 else 0) + (if (sb1 && !sb2) then 1 else 0) := by
  decide

lemma edge_cross_g2_g1 (a b : ℝ × ℝ)
    (ha1 : a.1 ≠ 0) (ha2 : a.2 ≠ 0) (hb1 : b.1 ≠ 0) (hb2 : b.2 ≠ 0) (hd : det2 a b ≠ 0) :
    crossesPosX a b + crossesPosX (g2_2 (g1_2 a)) (g2_2 (g1_2 b)) = inQ4 a + inQ4 b := by
  have h1 := crossesPosX_eq_bool a b ha2 hb2 hd
  have h2 : crossesPosX (g2_2 (g1_2 a)) (g2_2 (g1_2 b)) =
      if ((posB a.1 && !posB b.1 && !posB (det2 a b)) ||
          (posB b.1 && !posB a.1 && posB (det2 a b))) then 1 else 0 := by
    apply ind2_of_bool
    unfold crossesPosXP
    rw [det2_g2, det2_g1]
    simp only [g2_2, g1_2, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false ha1, posB_eq_false hb1, posB_eq_false hd, and_assoc]
    constructor <;> rintro (⟨x,y,z⟩|⟨x,y,z⟩)
    · left; exact ⟨by linarith, by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith, by linarith⟩
  have h3 : inQ4 a = if (posB a.1 && !posB a.2) then 1 else 0 := by
    apply ind2_of_bool; simp [posB_eq_true, posB_eq_false ha2]
  have h4 : inQ4 b = if (posB b.1 && !posB b.2) then 1 else 0 := by
    apply ind2_of_bool; simp [posB_eq_true, posB_eq_false hb2]
  rw [h1, h2, h3, h4]
  exact edge_bool_g2_g1 (posB a.1) (posB a.2) (posB b.1) (posB b.2) (posB (det2 a b))
    (det2_sign_constraint a b ha1 ha2 hb1 hb2 hd)
    (det2_sign_constraint_neg a b ha1 ha2 hb1 hb2 hd)

private lemma edge_bool_g1 :
    ∀ sa2 sb2 sd : Bool,
      (if ((!sa2 && sb2 && sd) || (!sb2 && sa2 && !sd)) then (1 : ZMod 2) else 0) +
      (if ((!sa2 && sb2 && !sd) || (!sb2 && sa2 && sd)) then (1 : ZMod 2) else 0) =
      (if sa2 then 1 else 0) + (if sb2 then 1 else 0) := by
  decide

lemma edge_cross_g1 (a b : ℝ × ℝ)
    (ha2 : a.2 ≠ 0) (hb2 : b.2 ≠ 0) (hd : det2 a b ≠ 0) :
    crossesPosX a b + crossesPosX (g1_2 a) (g1_2 b) = inHPos a + inHPos b := by
  have h1 := crossesPosX_eq_bool a b ha2 hb2 hd
  have h2 : crossesPosX (g1_2 a) (g1_2 b) =
      if ((!posB a.2 && posB b.2 && !posB (det2 a b)) ||
          (!posB b.2 && posB a.2 && posB (det2 a b))) then 1 else 0 := by
    apply ind2_of_bool
    unfold crossesPosXP
    rw [det2_g1]
    simp only [g1_2, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false ha2, posB_eq_false hb2, posB_eq_false hd, and_assoc]
    constructor <;> rintro (⟨x,y,z⟩|⟨x,y,z⟩)
    · left; exact ⟨x, y, by linarith⟩
    · right; exact ⟨x, y, by linarith⟩
    · left; exact ⟨x, y, by linarith⟩
    · right; exact ⟨x, y, by linarith⟩
  have h3 : inHPos a = if posB a.2 then 1 else 0 := by
    apply ind2_of_bool; simp [posB_eq_true]
  have h4 : inHPos b = if posB b.2 then 1 else 0 := by
    apply ind2_of_bool; simp [posB_eq_true]
  rw [h1, h2, h3, h4]
  exact edge_bool_g1 (posB a.2) (posB b.2) (posB (det2 a b))

/-! ### Lemma 2D: Triangle parity -/

private lemma tri_bool :
    ∀ sa sb sc dab dbc dca : Bool,
      ¬((dbc == sa) = true ∧ (dca == sb) = true ∧ (dab == sc) = true) →
      ¬((dbc == sa) = false ∧ (dca == sb) = false ∧ (dab == sc) = false) →
      (if ((dbc && dca && dab) || (!dbc && !dca && !dab)) then (1 : ZMod 2) else 0) =
      (if ((!sa && sb && dab) || (!sb && sa && !dab)) then 1 else 0) +
      (if ((!sb && sc && dbc) || (!sc && sb && !dbc)) then 1 else 0) +
      (if ((!sc && sa && dca) || (!sa && sc && !dca)) then 1 else 0) := by
  decide

lemma tri_hitsOrigin2_eq (a b c : ℝ × ℝ)
    (ha2 : a.2 ≠ 0) (hb2 : b.2 ≠ 0) (hc2 : c.2 ≠ 0)
    (hab : det2 a b ≠ 0) (hbc : det2 b c ≠ 0) (hca : det2 c a ≠ 0) :
    hitsOrigin2 a b c = crossesPosX a b + crossesPosX b c + crossesPosX c a := by
  have hl := det2_linear_comb_2 a b c
  have h0 : hitsOrigin2 a b c =
      if ((posB (det2 b c) && posB (det2 c a) && posB (det2 a b)) ||
          (!posB (det2 b c) && !posB (det2 c a) && !posB (det2 a b))) then 1 else 0 := by
    apply ind2_of_bool
    unfold hitsOrigin2P
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false hab, posB_eq_false hbc, posB_eq_false hca, and_assoc]
  rw [h0, crossesPosX_eq_bool a b ha2 hb2 hab,
          crossesPosX_eq_bool b c hb2 hc2 hbc,
          crossesPosX_eq_bool c a hc2 ha2 hca]
  apply tri_bool
  · rintro ⟨h1, h2, h3⟩
    have p1 : 0 < det2 b c * a.2 := by
      cases hx : posB (det2 b c) <;> cases hy : posB a.2 <;>
      simp_all [posB_eq_true, posB_eq_false hbc, posB_eq_false ha2] <;> nlinarith
    have p2 : 0 < det2 c a * b.2 := by
      cases hx : posB (det2 c a) <;> cases hy : posB b.2 <;>
      simp_all [posB_eq_true, posB_eq_false hca, posB_eq_false hb2] <;> nlinarith
    have p3 : 0 < det2 a b * c.2 := by
      cases hx : posB (det2 a b) <;> cases hy : posB c.2 <;>
      simp_all [posB_eq_true, posB_eq_false hab, posB_eq_false hc2] <;> nlinarith
    linarith
  · rintro ⟨h1, h2, h3⟩
    have p1 : det2 b c * a.2 < 0 := by
      cases hx : posB (det2 b c) <;> cases hy : posB a.2 <;>
      simp_all [posB_eq_true, posB_eq_false hbc, posB_eq_false ha2] <;> nlinarith
    have p2 : det2 c a * b.2 < 0 := by
      cases hx : posB (det2 c a) <;> cases hy : posB b.2 <;>
      simp_all [posB_eq_true, posB_eq_false hca, posB_eq_false hb2] <;> nlinarith
    have p3 : det2 a b * c.2 < 0 := by
      cases hx : posB (det2 a b) <;> cases hy : posB c.2 <;>
      simp_all [posB_eq_true, posB_eq_false hab, posB_eq_false hc2] <;> nlinarith
    linarith

/-! ### Lemma 3D: Tetrahedron parity -/

lemma hitsOrigin2P_witness {a b c : ℝ × (ℝ × ℝ)} (h : hitsOrigin2P a.2 b.2 c.2) :
    ∃ w1 w2 w3 : ℝ, 0 < w1 ∧ 0 < w2 ∧ 0 < w3 ∧ w1 + w2 + w3 = 1 ∧
      w1 * a.2.1 + w2 * b.2.1 + w3 * c.2.1 = 0 ∧
      w1 * a.2.2 + w2 * b.2.2 + w3 * c.2.2 = 0 ∧
      (hitsRay3P a b c ↔ 0 < w1 * a.1 + w2 * b.1 + w3 * c.1) ∧
      (det3 a b c ≠ 0 → w1 * a.1 + w2 * b.1 + w3 * c.1 ≠ 0) := by
  have lc1 := det2_linear_comb_1 a.2 b.2 c.2
  have lc2 := det2_linear_comb_2 a.2 b.2 c.2
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · set D := det2 b.2 c.2 + det2 c.2 a.2 + det2 a.2 b.2
    have hD : 0 < D := by linarith
    refine ⟨det2 b.2 c.2 / D, det2 c.2 a.2 / D, det2 a.2 b.2 / D,
      div_pos h1 hD, div_pos h2 hD, div_pos h3 hD, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hD.ne']; rfl
    · field_simp [hD.ne']; linarith
    · field_simp [hD.ne']; linarith
    · have hval : det2 b.2 c.2 / D * a.1 + det2 c.2 a.2 / D * b.1 + det2 a.2 b.2 / D * c.1 =
          det3 a b c / D := by unfold det3; field_simp [hD.ne']
      rw [hval, div_pos_iff_of_pos_right hD]
      unfold hitsRay3P
      constructor
      · rintro (⟨_, _, _, h4⟩ | ⟨h, _, _, _⟩)
        · exact h4
        · linarith
      · intro h4; exact Or.inl ⟨h1, h2, h3, h4⟩
    · intro hd
      have hval : det2 b.2 c.2 / D * a.1 + det2 c.2 a.2 / D * b.1 + det2 a.2 b.2 / D * c.1 =
          det3 a b c / D := by unfold det3; field_simp [hD.ne']
      rw [hval]; exact div_ne_zero hd hD.ne'
  · set D := -(det2 b.2 c.2 + det2 c.2 a.2 + det2 a.2 b.2)
    have hD : 0 < D := by linarith
    refine ⟨-det2 b.2 c.2 / D, -det2 c.2 a.2 / D, -det2 a.2 b.2 / D,
      div_pos (by linarith) hD, div_pos (by linarith) hD, div_pos (by linarith) hD,
      ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hD.ne']; ring
    · field_simp [hD.ne']; linarith
    · field_simp [hD.ne']; linarith
    · have hval : -det2 b.2 c.2 / D * a.1 + -det2 c.2 a.2 / D * b.1 + -det2 a.2 b.2 / D * c.1 =
          -det3 a b c / D := by unfold det3; field_simp [hD.ne']; ring
      rw [hval, div_pos_iff_of_pos_right hD]
      unfold hitsRay3P
      constructor
      · rintro (⟨h, _, _, _⟩ | ⟨_, _, _, h4⟩)
        · linarith
        · linarith
      · intro h4; exact Or.inr ⟨h1, h2, h3, by linarith⟩
    · intro hd
      have hval : -det2 b.2 c.2 / D * a.1 + -det2 c.2 a.2 / D * b.1 + -det2 a.2 b.2 / D * c.1 =
          -det3 a b c / D := by unfold det3; field_simp [hD.ne']; ring
      rw [hval]; exact div_ne_zero (neg_ne_zero.mpr hd) hD.ne'

lemma same_ray_sign_of_no_zero {p0 p1 p2 p3 : ℝ × (ℝ × ℝ)}
    (hno0 : ∀ w0 w1 w2 w3 : ℝ, 0 ≤ w0 → 0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → w0 + w1 + w2 + w3 = 1 →
      ¬ (w0 * p0.1 + w1 * p1.1 + w2 * p2.1 + w3 * p3.1 = 0 ∧
         w0 * p0.2.1 + w1 * p1.2.1 + w2 * p2.2.1 + w3 * p3.2.1 = 0 ∧
         w0 * p0.2.2 + w1 * p1.2.2 + w2 * p2.2.2 + w3 * p3.2.2 = 0))
    {u0 u1 u2 u3 v0 v1 v2 v3 : ℝ}
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hus : u0 + u1 + u2 + u3 = 1)
    (hux : u0 * p0.2.1 + u1 * p1.2.1 + u2 * p2.2.1 + u3 * p3.2.1 = 0)
    (huy : u0 * p0.2.2 + u1 * p1.2.2 + u2 * p2.2.2 + u3 * p3.2.2 = 0)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hv3 : 0 ≤ v3) (hvs : v0 + v1 + v2 + v3 = 1)
    (hvx : v0 * p0.2.1 + v1 * p1.2.1 + v2 * p2.2.1 + v3 * p3.2.1 = 0)
    (hvy : v0 * p0.2.2 + v1 * p1.2.2 + v2 * p2.2.2 + v3 * p3.2.2 = 0)
    (hu_nz : u0 * p0.1 + u1 * p1.1 + u2 * p2.1 + u3 * p3.1 ≠ 0)
    (hv_nz : v0 * p0.1 + v1 * p1.1 + v2 * p2.1 + v3 * p3.1 ≠ 0) :
    (0 < u0 * p0.1 + u1 * p1.1 + u2 * p2.1 + u3 * p3.1) ↔
      (0 < v0 * p0.1 + v1 * p1.1 + v2 * p2.1 + v3 * p3.1) := by
  set U := u0 * p0.1 + u1 * p1.1 + u2 * p2.1 + u3 * p3.1
  set V := v0 * p0.1 + v1 * p1.1 + v2 * p2.1 + v3 * p3.1
  constructor <;> intro h
  · by_contra hle
    have hV : V < 0 := lt_of_le_of_ne (not_lt.mp hle) hv_nz
    set t := -V / (U - V)
    have hUV : 0 < U - V := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hUV.le
    have ht1 : 0 ≤ 1 - t := by
      have : 1 - t = U / (U - V) := by unfold t; field_simp [hUV.ne']; ring
      rw [this]; exact div_nonneg h.le hUV.le
    apply hno0 (t * u0 + (1 - t) * v0) (t * u1 + (1 - t) * v1)
               (t * u2 + (1 - t) * v2) (t * u3 + (1 - t) * v3)
    · positivity
    · positivity
    · positivity
    · positivity
    · linear_combination t * hus + (1 - t) * hvs
    · refine ⟨?_, ?_, ?_⟩
      · have h1 : (t * u0 + (1 - t) * v0) * p0.1 + (t * u1 + (1 - t) * v1) * p1.1 +
                  (t * u2 + (1 - t) * v2) * p2.1 + (t * u3 + (1 - t) * v3) * p3.1 =
                  t * U + (1 - t) * V := by ring
        rw [h1]; unfold t; field_simp [hUV.ne']; ring
      · linear_combination t * hux + (1 - t) * hvx
      · linear_combination t * huy + (1 - t) * hvy
  · by_contra hle
    have hU : U < 0 := lt_of_le_of_ne (not_lt.mp hle) hu_nz
    set t := -U / (V - U)
    have hVU : 0 < V - U := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hVU.le
    have ht1 : 0 ≤ 1 - t := by
      have : 1 - t = V / (V - U) := by unfold t; field_simp [hVU.ne']; ring
      rw [this]; exact div_nonneg h.le hVU.le
    apply hno0 (t * v0 + (1 - t) * u0) (t * v1 + (1 - t) * u1)
               (t * v2 + (1 - t) * u2) (t * v3 + (1 - t) * u3)
    · positivity
    · positivity
    · positivity
    · positivity
    · linear_combination t * hvs + (1 - t) * hus
    · refine ⟨?_, ?_, ?_⟩
      · have h1 : (t * v0 + (1 - t) * u0) * p0.1 + (t * v1 + (1 - t) * u1) * p1.1 +
                  (t * v2 + (1 - t) * u2) * p2.1 + (t * v3 + (1 - t) * u3) * p3.1 =
                  t * V + (1 - t) * U := by ring
        rw [h1]; unfold t; field_simp [hVU.ne']; ring
      · linear_combination t * hvx + (1 - t) * hux
      · linear_combination t * hvy + (1 - t) * huy

private lemma plucker_bool :
    ∀ d01 d02 d03 d12 d13 d23 : Bool,
      ¬((d01 == d23) = true ∧ (d03 == d12) = true ∧ (d02 == d13) = false) →
      ¬((d01 == d23) = false ∧ (d03 == d12) = false ∧ (d02 == d13) = true) →
      let f0 := (d23 && !d13 && d12) || (!d23 && d13 && !d12)
      let f1 := (d23 && !d03 && d02) || (!d23 && d03 && !d02)
      let f2 := (d13 && !d03 && d01) || (!d13 && d03 && !d01)
      let f3 := (d12 && !d02 && d01) || (!d12 && d02 && !d01)
      (f0 = false ∧ f1 = false ∧ f2 = false ∧ f3 = false) ∨
      (f0 = true ∧ f1 = true ∧ f2 = false ∧ f3 = false) ∨
      (f0 = true ∧ f1 = false ∧ f2 = true ∧ f3 = false) ∨
      (f0 = true ∧ f1 = false ∧ f2 = false ∧ f3 = true) ∨
      (f0 = false ∧ f1 = true ∧ f2 = true ∧ f3 = false) ∨
      (f0 = false ∧ f1 = true ∧ f2 = false ∧ f3 = true) ∨
      (f0 = false ∧ f1 = false ∧ f2 = true ∧ f3 = true) := by
  decide

lemma plucker_zero_or_two (q0 q1 q2 q3 : ℝ × ℝ)
    (h01 : det2 q0 q1 ≠ 0) (h02 : det2 q0 q2 ≠ 0) (h03 : det2 q0 q3 ≠ 0)
    (h12 : det2 q1 q2 ≠ 0) (h13 : det2 q1 q3 ≠ 0) (h23 : det2 q2 q3 ≠ 0) :
    let f0 := hitsOrigin2P q1 q2 q3
    let f1 := hitsOrigin2P q0 q2 q3
    let f2 := hitsOrigin2P q0 q1 q3
    let f3 := hitsOrigin2P q0 q1 q2
    (¬f0 ∧ ¬f1 ∧ ¬f2 ∧ ¬f3) ∨
    (f0 ∧ f1 ∧ ¬f2 ∧ ¬f3) ∨ (f0 ∧ ¬f1 ∧ f2 ∧ ¬f3) ∨ (f0 ∧ ¬f1 ∧ ¬f2 ∧ f3) ∨
    (¬f0 ∧ f1 ∧ f2 ∧ ¬f3) ∨ (¬f0 ∧ f1 ∧ ¬f2 ∧ f3) ∨ (¬f0 ∧ ¬f1 ∧ f2 ∧ f3) := by
  have hp := plucker q0 q1 q2 q3
  have hf0 : hitsOrigin2P q1 q2 q3 ↔
      ((posB (det2 q2 q3) && !posB (det2 q1 q3) && posB (det2 q1 q2)) ||
       (!posB (det2 q2 q3) && posB (det2 q1 q3) && !posB (det2 q1 q2))) = true := by
    unfold hitsOrigin2P; rw [det2_swap q1 q3]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false h23, posB_eq_false h13, posB_eq_false h12, and_assoc]
    constructor <;> rintro (⟨a,b,c⟩|⟨a,b,c⟩)
    · left; exact ⟨a, by linarith, c⟩
    · right; exact ⟨a, by linarith, c⟩
    · left; exact ⟨a, by linarith, c⟩
    · right; exact ⟨a, by linarith, c⟩
  have hf1 : hitsOrigin2P q0 q2 q3 ↔
      ((posB (det2 q2 q3) && !posB (det2 q0 q3) && posB (det2 q0 q2)) ||
       (!posB (det2 q2 q3) && posB (det2 q0 q3) && !posB (det2 q0 q2))) = true := by
    unfold hitsOrigin2P; rw [det2_swap q0 q3]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false h23, posB_eq_false h03, posB_eq_false h02, and_assoc]
    constructor <;> rintro (⟨a,b,c⟩|⟨a,b,c⟩)
    · left; exact ⟨a, by linarith, c⟩
    · right; exact ⟨a, by linarith, c⟩
    · left; exact ⟨a, by linarith, c⟩
    · right; exact ⟨a, by linarith, c⟩
  have hf2 : hitsOrigin2P q0 q1 q3 ↔
      ((posB (det2 q1 q3) && !posB (det2 q0 q3) && posB (det2 q0 q1)) ||
       (!posB (det2 q1 q3) && posB (det2 q0 q3) && !posB (det2 q0 q1))) = true := by
    unfold hitsOrigin2P; rw [det2_swap q0 q3]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false h13, posB_eq_false h03, posB_eq_false h01, and_assoc]
    constructor <;> rintro (⟨a,b,c⟩|⟨a,b,c⟩)
    · left; exact ⟨a, by linarith, c⟩
    · right; exact ⟨a, by linarith, c⟩
    · left; exact ⟨a, by linarith, c⟩
    · right; exact ⟨a, by linarith, c⟩
  have hf3 : hitsOrigin2P q0 q1 q2 ↔
      ((posB (det2 q1 q2) && !posB (det2 q0 q2) && posB (det2 q0 q1)) ||
       (!posB (det2 q1 q2) && posB (det2 q0 q2) && !posB (det2 q0 q1))) = true := by
    unfold hitsOrigin2P; rw [det2_swap q0 q2]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false h12, posB_eq_false h02, posB_eq_false h01, and_assoc]
    constructor <;> rintro (⟨a,b,c⟩|⟨a,b,c⟩)
    · left; exact ⟨a, by linarith, c⟩
    · right; exact ⟨a, by linarith, c⟩
    · left; exact ⟨a, by linarith, c⟩
    · right; exact ⟨a, by linarith, c⟩
  have hb := plucker_bool (posB (det2 q0 q1)) (posB (det2 q0 q2)) (posB (det2 q0 q3))
                          (posB (det2 q1 q2)) (posB (det2 q1 q3)) (posB (det2 q2 q3))
    (by
      rintro ⟨c1, c2, c3⟩
      have p1 : 0 < det2 q0 q1 * det2 q2 q3 := by
        cases hx : posB (det2 q0 q1) <;> cases hy : posB (det2 q2 q3) <;>
        simp_all [posB_eq_true, posB_eq_false h01, posB_eq_false h23] <;> nlinarith
      have p2 : 0 < det2 q0 q3 * det2 q1 q2 := by
        cases hx : posB (det2 q0 q3) <;> cases hy : posB (det2 q1 q2) <;>
        simp_all [posB_eq_true, posB_eq_false h03, posB_eq_false h12] <;> nlinarith
      have p3 : det2 q0 q2 * det2 q1 q3 < 0 := by
        cases hx : posB (det2 q0 q2) <;> cases hy : posB (det2 q1 q3) <;>
        simp_all [posB_eq_true, posB_eq_false h02, posB_eq_false h13] <;> nlinarith
      linarith)
    (by
      rintro ⟨c1, c2, c3⟩
      have p1 : det2 q0 q1 * det2 q2 q3 < 0 := by
        cases hx : posB (det2 q0 q1) <;> cases hy : posB (det2 q2 q3) <;>
        simp_all [posB_eq_true, posB_eq_false h01, posB_eq_false h23] <;> nlinarith
      have p2 : det2 q0 q3 * det2 q1 q2 < 0 := by
        cases hx : posB (det2 q0 q3) <;> cases hy : posB (det2 q1 q2) <;>
        simp_all [posB_eq_true, posB_eq_false h03, posB_eq_false h12] <;> nlinarith
      have p3 : 0 < det2 q0 q2 * det2 q1 q3 := by
        cases hx : posB (det2 q0 q2) <;> cases hy : posB (det2 q1 q3) <;>
        simp_all [posB_eq_true, posB_eq_false h02, posB_eq_false h13] <;> nlinarith
      linarith)
  dsimp only at hb ⊢
  simp only [hf0, hf1, hf2, hf3]
  rcases hb with h | h | h | h | h | h | h <;> simp_all

lemma hitsRay3_of_not_hitsOrigin2 {a b c : ℝ × (ℝ × ℝ)} (h : ¬hitsOrigin2P a.2 b.2 c.2) :
    hitsRay3 a b c = 0 := by
  apply ind2_false
  unfold hitsRay3P
  rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩)
  · exact h (Or.inl ⟨h1, h2, h3⟩)
  · exact h (Or.inr ⟨h1, h2, h3⟩)

/-- **Lemma 3D**: On any generic tetrahedron whose convex hull avoids `0`,
    the sum of `hitsRay3` over its 4 faces is `0 : ZMod 2`. -/
lemma tetra_hitsRay3_sum_zero (p0 p1 p2 p3 : ℝ × (ℝ × ℝ))
    (hno0 : ∀ w0 w1 w2 w3 : ℝ, 0 ≤ w0 → 0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → w0 + w1 + w2 + w3 = 1 →
      ¬ (w0 * p0.1 + w1 * p1.1 + w2 * p2.1 + w3 * p3.1 = 0 ∧
         w0 * p0.2.1 + w1 * p1.2.1 + w2 * p2.2.1 + w3 * p3.2.1 = 0 ∧
         w0 * p0.2.2 + w1 * p1.2.2 + w2 * p2.2.2 + w3 * p3.2.2 = 0))
    (h01 : det2 p0.2 p1.2 ≠ 0) (h02 : det2 p0.2 p2.2 ≠ 0) (h03 : det2 p0.2 p3.2 ≠ 0)
    (h12 : det2 p1.2 p2.2 ≠ 0) (h13 : det2 p1.2 p3.2 ≠ 0) (h23 : det2 p2.2 p3.2 ≠ 0)
    (hd0 : det3 p1 p2 p3 ≠ 0) (hd1 : det3 p0 p2 p3 ≠ 0)
    (hd2 : det3 p0 p1 p3 ≠ 0) (hd3 : det3 p0 p1 p2 ≠ 0) :
    hitsRay3 p1 p2 p3 + hitsRay3 p0 p2 p3 + hitsRay3 p0 p1 p3 + hitsRay3 p0 p1 p2 = 0 := by
  have hcases := plucker_zero_or_two p0.2 p1.2 p2.2 p3.2 h01 h02 h03 h12 h13 h23
  rcases hcases with ⟨n0, n1, n2, n3⟩ | ⟨f0, f1, n2, n3⟩ | ⟨f0, n1, f2, n3⟩ | ⟨f0, n1, n2, f3⟩ |
                     ⟨n0, f1, f2, n3⟩ | ⟨n0, f1, n2, f3⟩ | ⟨n0, n1, f2, f3⟩
  · simp [hitsRay3_of_not_hitsOrigin2 n0, hitsRay3_of_not_hitsOrigin2 n1,
          hitsRay3_of_not_hitsOrigin2 n2, hitsRay3_of_not_hitsOrigin2 n3]
  · rw [hitsRay3_of_not_hitsOrigin2 n2, hitsRay3_of_not_hitsOrigin2 n3, add_zero, add_zero]
    obtain ⟨a1, a2, a3, ha1, ha2, ha3, has, hax, hay, har, hanz⟩ := hitsOrigin2P_witness f0
    obtain ⟨b0, b2, b3, hb0, hb2, hb3, hbs, hbx, hby, hbr, hbnz⟩ := hitsOrigin2P_witness f1
    have heq := same_ray_sign_of_no_zero hno0
      (le_refl 0) ha1.le ha2.le ha3.le (by linarith) (by linarith) (by linarith)
      hb0.le (le_refl 0) hb2.le hb3.le (by linarith) (by linarith) (by linarith)
      (by simpa using hanz hd0) (by simpa using hbnz hd1)
    simp only [zero_mul, zero_add, add_zero] at heq
    have hiff : hitsRay3P p1 p2 p3 ↔ hitsRay3P p0 p2 p3 := har.trans (heq.trans hbr.symm)
    rw [hitsRay3, hitsRay3, ind2_congr hiff, zmod2_add_self]
  · rw [hitsRay3_of_not_hitsOrigin2 n1, hitsRay3_of_not_hitsOrigin2 n3, add_zero, add_zero]
    obtain ⟨a1, a2, a3, ha1, ha2, ha3, has, hax, hay, har, hanz⟩ := hitsOrigin2P_witness f0
    obtain ⟨b0, b1, b3, hb0, hb1, hb3, hbs, hbx, hby, hbr, hbnz⟩ := hitsOrigin2P_witness f2
    have heq := same_ray_sign_of_no_zero hno0
      (le_refl 0) ha1.le ha2.le ha3.le (by linarith) (by linarith) (by linarith)
      hb0.le hb1.le (le_refl 0) hb3.le (by linarith) (by linarith) (by linarith)
      (by simpa using hanz hd0) (by simpa using hbnz hd2)
    simp only [zero_mul, zero_add, add_zero] at heq
    have hiff : hitsRay3P p1 p2 p3 ↔ hitsRay3P p0 p1 p3 := har.trans (heq.trans hbr.symm)
    rw [hitsRay3, hitsRay3, ind2_congr hiff, zmod2_add_self]
  · rw [hitsRay3_of_not_hitsOrigin2 n1, hitsRay3_of_not_hitsOrigin2 n2, add_zero, add_zero]
    obtain ⟨a1, a2, a3, ha1, ha2, ha3, has, hax, hay, har, hanz⟩ := hitsOrigin2P_witness f0
    obtain ⟨b0, b1, b2, hb0, hb1, hb2, hbs, hbx, hby, hbr, hbnz⟩ := hitsOrigin2P_witness f3
    have heq := same_ray_sign_of_no_zero hno0
      (le_refl 0) ha1.le ha2.le ha3.le (by linarith) (by linarith) (by linarith)
      hb0.le hb1.le hb2.le (le_refl 0) (by linarith) (by linarith) (by linarith)
      (by simpa using hanz hd0) (by simpa using hbnz hd3)
    simp only [zero_mul, zero_add, add_zero] at heq
    have hiff : hitsRay3P p1 p2 p3 ↔ hitsRay3P p0 p1 p2 := har.trans (heq.trans hbr.symm)
    rw [hitsRay3, hitsRay3, ind2_congr hiff, zmod2_add_self]
  · rw [hitsRay3_of_not_hitsOrigin2 n0, hitsRay3_of_not_hitsOrigin2 n3, zero_add, add_zero]
    obtain ⟨a0, a2, a3, ha0, ha2, ha3, has, hax, hay, har, hanz⟩ := hitsOrigin2P_witness f1
    obtain ⟨b0, b1, b3, hb0, hb1, hb3, hbs, hbx, hby, hbr, hbnz⟩ := hitsOrigin2P_witness f2
    have heq := same_ray_sign_of_no_zero hno0
      ha0.le (le_refl 0) ha2.le ha3.le (by linarith) (by linarith) (by linarith)
      hb0.le hb1.le (le_refl 0) hb3.le (by linarith) (by linarith) (by linarith)
      (by simpa using hanz hd1) (by simpa using hbnz hd2)
    simp only [zero_mul, add_zero] at heq
    have hiff : hitsRay3P p0 p2 p3 ↔ hitsRay3P p0 p1 p3 := har.trans (heq.trans hbr.symm)
    rw [hitsRay3, hitsRay3, ind2_congr hiff, zmod2_add_self]
  · rw [hitsRay3_of_not_hitsOrigin2 n0, hitsRay3_of_not_hitsOrigin2 n2, zero_add, add_zero]
    obtain ⟨a0, a2, a3, ha0, ha2, ha3, has, hax, hay, har, hanz⟩ := hitsOrigin2P_witness f1
    obtain ⟨b0, b1, b2, hb0, hb1, hb2, hbs, hbx, hby, hbr, hbnz⟩ := hitsOrigin2P_witness f3
    have heq := same_ray_sign_of_no_zero hno0
      ha0.le (le_refl 0) ha2.le ha3.le (by linarith) (by linarith) (by linarith)
      hb0.le hb1.le hb2.le (le_refl 0) (by linarith) (by linarith) (by linarith)
      (by simpa using hanz hd1) (by simpa using hbnz hd3)
    simp only [zero_mul, add_zero] at heq
    have hiff : hitsRay3P p0 p2 p3 ↔ hitsRay3P p0 p1 p2 := har.trans (heq.trans hbr.symm)
    rw [hitsRay3, hitsRay3, ind2_congr hiff, zmod2_add_self]
  · rw [hitsRay3_of_not_hitsOrigin2 n0, hitsRay3_of_not_hitsOrigin2 n1, zero_add, zero_add]
    obtain ⟨a0, a1, a3, ha0, ha1, ha3, has, hax, hay, har, hanz⟩ := hitsOrigin2P_witness f2
    obtain ⟨b0, b1, b2, hb0, hb1, hb2, hbs, hbx, hby, hbr, hbnz⟩ := hitsOrigin2P_witness f3
    have heq := same_ray_sign_of_no_zero hno0
      ha0.le ha1.le (le_refl 0) ha3.le (by linarith) (by linarith) (by linarith)
      hb0.le hb1.le hb2.le (le_refl 0) (by linarith) (by linarith) (by linarith)
      (by simpa using hanz hd2) (by simpa using hbnz hd3)
    simp only [zero_mul, add_zero] at heq
    have hiff : hitsRay3P p0 p1 p3 ↔ hitsRay3P p0 p1 p2 := har.trans (heq.trans hbr.symm)
    rw [hitsRay3, hitsRay3, ind2_congr hiff, zmod2_add_self]

/-! ### Corner orbit algebraic identity (sum of the 4 corner orbits = 1 mod 2) -/

private lemma corner2_bool :
    ∀ s1 s2 : Bool,
      (if (s1 && s2) then (1 : ZMod 2) else 0) +
      (if (!s2 && s1) then (1 : ZMod 2) else 0) +
      (if !s1 then (1 : ZMod 2) else 0) = 1 := by
  decide

private lemma corner3_bool :
    ∀ s1 s2 : Bool,
      (if (s1 && s2) then (1 : ZMod 2) else 0) +
      (if (s2 && !s1) then (1 : ZMod 2) else 0) +
      (if s2 then (1 : ZMod 2) else 0) = 0 := by
  decide

lemma corner_orbit_sum (p0 p1 p2 p3 : ℝ × ℝ)
    (hp2_1 : p2.1 ≠ 0) (hp2_2 : p2.2 ≠ 0) (hp3_1 : p3.1 ≠ 0) :
    (inQ1 p0 + inQ1 (g2_2 (g2_2 (g2_2 (g1_2 p0))))) +
    (inQ1 p1 + inQ4 (g2_2 (g2_2 (g1_2 p1)))) +
    (inQ1 p2 + inQ4 (g2_2 (g1_2 p2)) + inHPos (g2_2 (g1_2 p2))) +
    (inQ1 p3 + inQ1 (g2_2 (g2_2 (g2_2 p3))) + inHPos (g1_2 p3)) = 1 := by
  have h0 : inQ1 p0 + inQ1 (g2_2 (g2_2 (g2_2 (g1_2 p0)))) = 0 := by
    have : inQ1 (g2_2 (g2_2 (g2_2 (g1_2 p0)))) = inQ1 p0 := by
      apply ind2_congr; unfold g2_2 g1_2; simp only [neg_neg, and_comm]
    rw [this, zmod2_add_self]
  have h1 : inQ1 p1 + inQ4 (g2_2 (g2_2 (g1_2 p1))) = 0 := by
    have : inQ4 (g2_2 (g2_2 (g1_2 p1))) = inQ1 p1 := by
      apply ind2_congr; unfold g2_2 g1_2; simp only [neg_neg, Left.neg_neg_iff]
    rw [this, zmod2_add_self]
  have h2 : inQ1 p2 + inQ4 (g2_2 (g1_2 p2)) + inHPos (g2_2 (g1_2 p2)) = 1 := by
    have a1 : inQ1 p2 = if (posB p2.1 && posB p2.2) then 1 else 0 := by
      apply ind2_of_bool; simp [posB_eq_true]
    have a2 : inQ4 (g2_2 (g1_2 p2)) = if (!posB p2.2 && posB p2.1) then 1 else 0 := by
      apply ind2_of_bool; unfold g2_2 g1_2
      simp only [Bool.and_eq_true, Bool.not_eq_true', posB_eq_true, posB_eq_false hp2_2]
      constructor <;> rintro ⟨x, y⟩ <;> exact ⟨by linarith, by linarith⟩
    have a3 : inHPos (g2_2 (g1_2 p2)) = if !posB p2.1 then 1 else 0 := by
      apply ind2_of_bool; unfold g2_2 g1_2
      simp only [Bool.not_eq_true', posB_eq_false hp2_1]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    rw [a1, a2, a3]; exact corner2_bool (posB p2.1) (posB p2.2)
  have h3 : inQ1 p3 + inQ1 (g2_2 (g2_2 (g2_2 p3))) + inHPos (g1_2 p3) = 0 := by
    have a1 : inQ1 p3 = if (posB p3.1 && posB p3.2) then 1 else 0 := by
      apply ind2_of_bool; simp [posB_eq_true]
    have a2 : inQ1 (g2_2 (g2_2 (g2_2 p3))) = if (posB p3.2 && !posB p3.1) then 1 else 0 := by
      apply ind2_of_bool; unfold g2_2
      simp only [neg_neg, Bool.and_eq_true, Bool.not_eq_true', posB_eq_true, posB_eq_false hp3_1]
      constructor <;> rintro ⟨x, y⟩ <;> exact ⟨by linarith, by linarith⟩
    have a3 : inHPos (g1_2 p3) = if posB p3.2 then 1 else 0 := by
      apply ind2_of_bool; unfold g1_2; simp [posB_eq_true]
    rw [a1, a2, a3]; exact corner3_bool (posB p3.1) (posB p3.2)
  rw [h0, h1, h2, h3]; decide

end MO271972

namespace MO271972

open Finset

/-! # Combinatorial `ZMod 2` Telescoping on the Octagonal Prism `P₀` -/

/-- 1D telescoping sum in `ZMod 2`. -/
lemma sum_range_add_zmod2 (f : ℕ → ZMod 2) (N : ℕ) :
    ∑ i ∈ range N, (f i + f (i + 1)) = f 0 + f N := by
  induction N with
  | zero => simp [zmod2_add_self]
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h : f 0 + f n + (f n + f (n + 1)) = f 0 + (f n + f n) + f (n + 1) := by ring
    rw [h, zmod2_add_self, add_zero]

/-- 2D rectangular grid telescoping in `ZMod 2`. -/
lemma rectGrid_sum_zmod2 (e : ℕ → ℕ → ℕ → ℕ → ZMod 2)
    (hsym : ∀ h1 t1 h2 t2, e h2 t2 h1 t1 = e h1 t1 h2 t2) (N : ℕ) :
    ∑ h ∈ range N, ∑ t ∈ range N,
      (e h t (h + 1) t + e (h + 1) t (h + 1) (t + 1) +
       e (h + 1) (t + 1) h (t + 1) + e h (t + 1) h t) =
    (∑ h ∈ range N, e h 0 (h + 1) 0) +
    (∑ h ∈ range N, e h N (h + 1) N) +
    (∑ t ∈ range N, e 0 t 0 (t + 1)) +
    (∑ t ∈ range N, e N t N (t + 1)) := by
  have hsplit : ∀ h t,
      e h t (h + 1) t + e (h + 1) t (h + 1) (t + 1) +
      e (h + 1) (t + 1) h (t + 1) + e h (t + 1) h t =
      (e h t (h + 1) t + e h (t + 1) (h + 1) (t + 1)) +
      (e h t h (t + 1) + e (h + 1) t (h + 1) (t + 1)) := by
    intro h t
    rw [hsym (h + 1) (t + 1) h (t + 1), hsym h (t + 1) h t]
    ring
  have h1 : ∑ h ∈ range N, ∑ t ∈ range N, (e h t (h + 1) t + e h (t + 1) (h + 1) (t + 1)) =
      (∑ h ∈ range N, e h 0 (h + 1) 0) + (∑ h ∈ range N, e h N (h + 1) N) := by
    simp_rw [sum_range_add_zmod2 (fun t => e _ t (_ + 1) t) N, sum_add_distrib]
  have h2 : ∑ h ∈ range N, ∑ t ∈ range N, (e h t h (t + 1) + e (h + 1) t (h + 1) (t + 1)) =
      (∑ t ∈ range N, e 0 t 0 (t + 1)) + (∑ t ∈ range N, e N t N (t + 1)) := by
    rw [sum_comm]
    simp_rw [sum_range_add_zmod2 (fun h => e h _ h (_ + 1)) N, sum_add_distrib]
  have hcomb :
      ∑ h ∈ range N, ∑ t ∈ range N,
        (e h t (h + 1) t + e (h + 1) t (h + 1) (t + 1) +
         e (h + 1) (t + 1) h (t + 1) + e h (t + 1) h t) =
      (∑ h ∈ range N, ∑ t ∈ range N, (e h t (h + 1) t + e h (t + 1) (h + 1) (t + 1))) +
      (∑ h ∈ range N, ∑ t ∈ range N, (e h t h (t + 1) + e (h + 1) t (h + 1) (t + 1))) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro h _
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro t _
    exact hsplit h t
  rw [hcomb, h1, h2]; ring

/-- 2D triangular grid telescoping in `ZMod 2` on `{(i, j) | i + j ≤ N}`.
    Does NOT require symmetry of `e`! -/
lemma triGrid_sum_zmod2 (e : ℕ → ℕ → ℕ → ℕ → ZMod 2) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range (N - i),
      (e i j (i + 1) j + e (i + 1) j i (j + 1) + e i j i (j + 1))) +
    (∑ i ∈ range N, ∑ j ∈ range (N - 1 - i),
      (e (i + 1) j i (j + 1) + e i (j + 1) (i + 1) (j + 1) + e (i + 1) j (i + 1) (j + 1))) =
    (∑ i ∈ range N, e i 0 (i + 1) 0) +
    (∑ j ∈ range N, e 0 j 0 (j + 1)) +
    (∑ t ∈ range N, e (N - t) t (N - t - 1) (t + 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hup :
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1 - i),
          (e i j (i + 1) j + e (i + 1) j i (j + 1) + e i j i (j + 1)) =
        (∑ i ∈ range n, ∑ j ∈ range (n - i),
          (e i j (i + 1) j + e (i + 1) j i (j + 1) + e i j i (j + 1))) +
        ∑ i ∈ range (n + 1),
          (e i (n - i) (i + 1) (n - i) + e (i + 1) (n - i) i (n - i + 1) +
           e i (n - i) i (n - i + 1)) := by
      rw [sum_range_succ (f := fun i => ∑ j ∈ range (n + 1 - i), _)]
      have hlast : n + 1 - n = 1 := by omega
      rw [hlast, sum_range_one]
      have hinner : ∑ i ∈ range n, ∑ j ∈ range (n + 1 - i),
            (e i j (i + 1) j + e (i + 1) j i (j + 1) + e i j i (j + 1)) =
          (∑ i ∈ range n, ∑ j ∈ range (n - i),
            (e i j (i + 1) j + e (i + 1) j i (j + 1) + e i j i (j + 1))) +
          ∑ i ∈ range n,
            (e i (n - i) (i + 1) (n - i) + e (i + 1) (n - i) i (n - i + 1) +
             e i (n - i) i (n - i + 1)) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        have heq : n + 1 - i = (n - i) + 1 := by omega
        rw [heq, sum_range_succ]
      have htail :
          ∑ i ∈ range (n + 1),
            (e i (n - i) (i + 1) (n - i) + e (i + 1) (n - i) i (n - i + 1) +
             e i (n - i) i (n - i + 1)) =
          (∑ i ∈ range n,
            (e i (n - i) (i + 1) (n - i) + e (i + 1) (n - i) i (n - i + 1) +
             e i (n - i) i (n - i + 1))) +
          (e n 0 (n + 1) 0 + e (n + 1) 0 n (0 + 1) + e n 0 n (0 + 1)) := by
        rw [sum_range_succ, Nat.sub_self]
      rw [hinner, htail]; ring
    have hdn :
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1 - 1 - i),
          (e (i + 1) j i (j + 1) + e i (j + 1) (i + 1) (j + 1) + e (i + 1) j (i + 1) (j + 1)) =
        (∑ i ∈ range n, ∑ j ∈ range (n - 1 - i),
          (e (i + 1) j i (j + 1) + e i (j + 1) (i + 1) (j + 1) + e (i + 1) j (i + 1) (j + 1))) +
        ∑ i ∈ range n,
          (e (i + 1) (n - 1 - i) i (n - 1 - i + 1) +
           e i (n - 1 - i + 1) (i + 1) (n - 1 - i + 1) +
           e (i + 1) (n - 1 - i) (i + 1) (n - 1 - i + 1)) := by
      rw [sum_range_succ (f := fun i => ∑ j ∈ range (n + 1 - 1 - i), _)]
      have hlast : n + 1 - 1 - n = 0 := by omega
      rw [hlast, range_zero, sum_empty, add_zero]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have heq : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
      rw [heq, sum_range_succ]
    rw [hup, hdn]
    have hcomb : ∀ a b c d : ZMod 2, (a + b) + (c + d) = (a + c) + (b + d) := by intros; ring
    rw [hcomb, ih]
    have hdiag_old :
        ∑ t ∈ range n, e (n - t) t (n - t - 1) (t + 1) =
        ∑ i ∈ range n, e (i + 1) (n - 1 - i) i (n - 1 - i + 1) := by
      rw [← sum_range_reflect (fun t => e (n - t) t (n - t - 1) (t + 1)) n]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have h2 : n - (n - 1 - i) - 1 = i := by omega
      have h1 : n - (n - 1 - i) = i + 1 := by omega
      rw [h2, h1]
    have hdiag_new :
        ∑ t ∈ range (n + 1), e (n + 1 - t) t (n + 1 - t - 1) (t + 1) =
        ∑ i ∈ range (n + 1), e (i + 1) (n - i) i (n - i + 1) := by
      rw [← sum_range_reflect (fun t => e (n + 1 - t) t (n + 1 - t - 1) (t + 1)) (n + 1)]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have h1 : n + 1 - 1 - i = n - i := by omega
      have h3 : n + 1 - (n - i) - 1 = i := by omega
      have h2 : n + 1 - (n - i) = i + 1 := by omega
      rw [h1, h3, h2]
    have hup_strip :
        ∑ i ∈ range (n + 1),
          (e i (n - i) (i + 1) (n - i) + e (i + 1) (n - i) i (n - i + 1) +
           e i (n - i) i (n - i + 1)) =
        (∑ i ∈ range n, e i (n - i) (i + 1) (n - i)) + e n 0 (n + 1) 0 +
        (∑ i ∈ range (n + 1), e (i + 1) (n - i) i (n - i + 1)) +
        e 0 n 0 (n + 1) + (∑ i ∈ range n, e (i + 1) (n - 1 - i) (i + 1) (n - 1 - i + 1)) := by
      simp_rw [sum_add_distrib]
      have ha : ∑ i ∈ range (n + 1), e i (n - i) (i + 1) (n - i) =
          (∑ i ∈ range n, e i (n - i) (i + 1) (n - i)) + e n 0 (n + 1) 0 := by
        rw [sum_range_succ, Nat.sub_self]
      have hb : ∑ i ∈ range (n + 1), e i (n - i) i (n - i + 1) =
          e 0 n 0 (n + 1) + ∑ i ∈ range n, e (i + 1) (n - 1 - i) (i + 1) (n - 1 - i + 1) := by
        rw [sum_range_succ']
        have h0 : n - 0 = n := Nat.sub_zero n
        rw [h0, add_comm]
        congr 1
        apply sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        have hsub : n - (i + 1) = n - 1 - i := by omega
        rw [hsub]
      rw [ha, hb]; ring
    have hdn_strip :
        ∑ i ∈ range n,
          (e (i + 1) (n - 1 - i) i (n - 1 - i + 1) +
           e i (n - 1 - i + 1) (i + 1) (n - 1 - i + 1) +
           e (i + 1) (n - 1 - i) (i + 1) (n - 1 - i + 1)) =
        (∑ i ∈ range n, e (i + 1) (n - 1 - i) i (n - 1 - i + 1)) +
        (∑ i ∈ range n, e i (n - i) (i + 1) (n - i)) +
        (∑ i ∈ range n, e (i + 1) (n - 1 - i) (i + 1) (n - 1 - i + 1)) := by
      simp_rw [sum_add_distrib]
      congr 1; congr 1
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have hsub : n - 1 - i + 1 = n - i := by omega
      rw [hsub]
    rw [hup_strip, hdn_strip, hdiag_old, hdiag_new,
        sum_range_succ (f := fun i => e i 0 (i + 1) 0),
        sum_range_succ (f := fun j => e 0 j 0 (j + 1))]
    set S1 := ∑ i ∈ range n, e i 0 (i + 1) 0
    set S2 := ∑ j ∈ range n, e 0 j 0 (j + 1)
    set D_old := ∑ i ∈ range n, e (i + 1) (n - 1 - i) i (n - 1 - i + 1)
    set D_new := ∑ i ∈ range (n + 1), e (i + 1) (n - i) i (n - i + 1)
    set H := ∑ i ∈ range n, e i (n - i) (i + 1) (n - i)
    set V := ∑ i ∈ range n, e (i + 1) (n - 1 - i) (i + 1) (n - 1 - i + 1)
    have hrearr :
        S1 + S2 + D_old + (H + e n 0 (n + 1) 0 + D_new + e 0 n 0 (n + 1) + V + (D_old + H + V)) =
        (S1 + e n 0 (n + 1) 0 + (S2 + e 0 n 0 (n + 1)) + D_new) +
        (D_old + D_old) + (H + H) + (V + V) := by ring
    rw [hrearr, zmod2_add_self, zmod2_add_self, zmod2_add_self]
    ring

/-! ### Single triangular prism cancellation -/

/-- Oriented side rectangle contribution of a prism edge `(X0, Y0)` to `(X1, Y1)`. -/
noncomputable def sideRect (X0 Y0 X1 Y1 : ℝ × (ℝ × ℝ)) : ZMod 2 :=
  hitsRay3 X0 Y0 Y1 + hitsRay3 X0 X1 Y1

lemma sideRect_rev (a b c d : ℝ × (ℝ × ℝ)) : sideRect d b c a = sideRect a b c d := by
  unfold sideRect
  rw [← hitsRay3_swap12 d b a, ← hitsRay3_swap23 b d a, ← hitsRay3_swap12 b a d,
      ← hitsRay3_swap12 d c a, ← hitsRay3_swap23 c d a, ← hitsRay3_swap12 c a d]

/-- The sum of the 4-face sums of the 3 Kuhn tetrahedra of a prism `(A0, B0, C0, A1, B1, C1)`
    equals `bottom + top + 3 side rectangles`. -/
lemma prism_boundary_eq (A0 B0 C0 A1 B1 C1 : ℝ × (ℝ × ℝ))
    (ht1 : hitsRay3 B0 C0 C1 + hitsRay3 A0 C0 C1 + hitsRay3 A0 B0 C1 + hitsRay3 A0 B0 C0 = 0)
    (ht2 : hitsRay3 B0 B1 C1 + hitsRay3 A0 B1 C1 + hitsRay3 A0 B0 C1 + hitsRay3 A0 B0 B1 = 0)
    (ht3 : hitsRay3 A1 B1 C1 + hitsRay3 A0 B1 C1 + hitsRay3 A0 A1 C1 + hitsRay3 A0 A1 B1 = 0) :
    (hitsRay3 A0 B0 C0 + hitsRay3 A1 B1 C1) +
    (sideRect A0 B0 A1 B1 + sideRect B0 C0 B1 C1 + sideRect A0 C0 A1 C1) = 0 := by
  unfold sideRect
  have hsum :
      (hitsRay3 B0 C0 C1 + hitsRay3 A0 C0 C1 + hitsRay3 A0 B0 C1 + hitsRay3 A0 B0 C0) +
      (hitsRay3 B0 B1 C1 + hitsRay3 A0 B1 C1 + hitsRay3 A0 B0 C1 + hitsRay3 A0 B0 B1) +
      (hitsRay3 A1 B1 C1 + hitsRay3 A0 B1 C1 + hitsRay3 A0 A1 C1 + hitsRay3 A0 A1 B1) = 0 := by
    rw [ht1, ht2, ht3]; ring
  have hrearr :
      ((hitsRay3 A0 B0 C0 + hitsRay3 A1 B1 C1) +
       ((hitsRay3 A0 B0 B1 + hitsRay3 A0 A1 B1) +
        (hitsRay3 B0 C0 C1 + hitsRay3 B0 B1 C1) +
        (hitsRay3 A0 C0 C1 + hitsRay3 A0 A1 C1))) +
      (hitsRay3 A0 B0 C1 + hitsRay3 A0 B0 C1) +
      (hitsRay3 A0 B1 C1 + hitsRay3 A0 B1 C1) =
      (hitsRay3 B0 C0 C1 + hitsRay3 A0 C0 C1 + hitsRay3 A0 B0 C1 + hitsRay3 A0 B0 C0) +
      (hitsRay3 B0 B1 C1 + hitsRay3 A0 B1 C1 + hitsRay3 A0 B0 C1 + hitsRay3 A0 B0 B1) +
      (hitsRay3 A1 B1 C1 + hitsRay3 A0 B1 C1 + hitsRay3 A0 A1 C1 + hitsRay3 A0 A1 B1) := by ring
  rw [hsum, zmod2_add_self, zmod2_add_self, add_zero, add_zero] at hrearr
  exact hrearr

/-! ### `Fin 8` cyclic shift cancellation in `ZMod 2` -/

lemma fin8_sum_shift (f : Fin 8 → ZMod 2) :
    ∑ k : Fin 8, f (k + 1) = ∑ k : Fin 8, f k :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin 8)) f

/-! ### Lateral `D4` action helper -/

def gLat3 (k : Fin 4) (x : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  match k with
  | 0 => g2_3 (g2_3 (g2_3 (g1_3 x)))
  | 1 => g2_3 (g2_3 (g1_3 x))
  | 2 => g2_3 (g1_3 x)
  | 3 => g1_3 x

lemma hitsRay3_gLat3_cancel_1 (a b c : ℝ × (ℝ × ℝ)) :
    hitsRay3 (gLat3 1 a) (gLat3 1 b) (gLat3 1 c) = hitsRay3 a b c := by
  unfold gLat3; rw [hitsRay3_g2_g2, hitsRay3_g1]

lemma hitsRay3_gLat3_cancel_3 (a b c : ℝ × (ℝ × ℝ)) :
    hitsRay3 (gLat3 3 a) (gLat3 3 b) (gLat3 3 c) = hitsRay3 a b c := by
  unfold gLat3; rw [hitsRay3_g1]

lemma hitsRay3_gLat3_add_0 (a b c : ℝ × (ℝ × ℝ)) (hd : det3 a b c ≠ 0) :
    hitsRay3 a b c + hitsRay3 (gLat3 0 a) (gLat3 0 b) (gLat3 0 c) = hitsOrigin2 a.2 b.2 c.2 := by
  unfold gLat3
  have h1 : hitsRay3 (g2_3 (g2_3 (g2_3 (g1_3 a)))) (g2_3 (g2_3 (g2_3 (g1_3 b))))
      (g2_3 (g2_3 (g2_3 (g1_3 c)))) =
      hitsRay3 (g2_3 (g1_3 a)) (g2_3 (g1_3 b)) (g2_3 (g1_3 c)) := hitsRay3_g2_g2 _ _ _
  rw [h1]
  have h2 : hitsRay3 a b c = hitsRay3 (g1_3 a) (g1_3 b) (g1_3 c) := (hitsRay3_g1 a b c).symm
  rw [h2, hitsRay3_g2_add (g1_3 a) (g1_3 b) (g1_3 c) (by rw [det3_g1]; exact neg_ne_zero.mpr hd)]
  apply ind2_congr
  unfold hitsOrigin2P g1_3
  simp only [det2_g1]
  constructor <;> rintro (⟨x, y, z⟩ | ⟨x, y, z⟩)
  · right; exact ⟨by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith⟩

lemma hitsRay3_gLat3_add_2 (a b c : ℝ × (ℝ × ℝ)) (hd : det3 a b c ≠ 0) :
    hitsRay3 a b c + hitsRay3 (gLat3 2 a) (gLat3 2 b) (gLat3 2 c) = hitsOrigin2 a.2 b.2 c.2 := by
  unfold gLat3
  have h2 : hitsRay3 a b c = hitsRay3 (g1_3 a) (g1_3 b) (g1_3 c) := (hitsRay3_g1 a b c).symm
  rw [h2, hitsRay3_g2_add (g1_3 a) (g1_3 b) (g1_3 c) (by rw [det3_g1]; exact neg_ne_zero.mpr hd)]
  apply ind2_congr
  unfold hitsOrigin2P g1_3
  simp only [det2_g1]
  constructor <;> rintro (⟨x, y, z⟩ | ⟨x, y, z⟩)
  · right; exact ⟨by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith⟩

/-- Inverses of `g2_3` and `gLat3`. -/
lemma g2_3_inv (x : ℝ × (ℝ × ℝ)) : g2_3 (g2_3 (g2_3 (g2_3 x))) = x := by
  rcases x with ⟨x0, x1, x2⟩; unfold g2_3 g2_2; simp

lemma g2_2_inv (x : ℝ × ℝ) : g2_2 (g2_2 (g2_2 (g2_2 x))) = x := by
  rcases x with ⟨x1, x2⟩; unfold g2_2; simp

lemma g1_2_inv (x : ℝ × ℝ) : g1_2 (g1_2 x) = x := by
  rcases x with ⟨x1, x2⟩; unfold g1_2; simp

lemma gLat3_snd_0 (x : ℝ × (ℝ × ℝ)) : (gLat3 0 x).2 = g2_2 (g2_2 (g2_2 (g1_2 x.2))) := rfl
lemma gLat3_snd_1 (x : ℝ × (ℝ × ℝ)) : (gLat3 1 x).2 = g2_2 (g2_2 (g1_2 x.2)) := rfl
lemma gLat3_snd_2 (x : ℝ × (ℝ × ℝ)) : (gLat3 2 x).2 = g2_2 (g1_2 x.2) := rfl
lemma gLat3_snd_3 (x : ℝ × (ℝ × ℝ)) : (gLat3 3 x).2 = g1_2 x.2 := rfl

lemma gLat2_inv_0 (x : ℝ × ℝ) : g2_2 (g2_2 (g2_2 (g1_2 (g2_2 (g2_2 (g2_2 (g1_2 x))))))) = x := by
  rcases x with ⟨x1, x2⟩; unfold g2_2 g1_2; simp

lemma gLat2_inv_1 (x : ℝ × ℝ) : g2_2 (g2_2 (g1_2 (g2_2 (g2_2 (g1_2 x))))) = x := by
  rcases x with ⟨x1, x2⟩; unfold g2_2 g1_2; simp

lemma gLat2_inv_2 (x : ℝ × ℝ) : g2_2 (g1_2 (g2_2 (g1_2 x))) = x := by
  rcases x with ⟨x1, x2⟩; unfold g2_2 g1_2; simp

/-! ### Main Combinatorial Contradiction on the `N`-Subdivision of `P₀` -/

/-- Any generic `D4`-equivariant grid assignment `Y` on the `N`-subdivision of `P₀`
    whose tetrahedra all satisfy the 3D mod-2 parity condition leads to `False`. -/
theorem grid_contradiction (N : ℕ) (Y : Fin 8 → ℕ → ℕ → ℕ → ℝ × (ℝ × ℝ))
    (hray : ∀ k : Fin 8, ∀ h r, h ≤ N → r ≤ N → Y k h 0 r = Y (k + 1) h r 0)
    (hcap : ∀ k : Fin 8, ∀ i j, i + j ≤ N → Y k 0 i j = g2_3 (Y (k + 1) N i j))
    (hlat : ∀ k : Fin 4, ∀ h t, h ≤ N → t ≤ N →
      Y ⟨k.val + 4, by omega⟩ (N - t) h (N - h) =
      gLat3 k (Y ⟨k.val, by omega⟩ h (N - t) t))
    (hprism_up : ∀ k : Fin 8, ∀ h < N, ∀ i < N, ∀ j < N - i,
      let A0 := Y k h i j; let B0 := Y k h (i + 1) j; let C0 := Y k h i (j + 1)
      let A1 := Y k (h + 1) i j; let B1 := Y k (h + 1) (i + 1) j; let C1 := Y k (h + 1) i (j + 1)
      (hitsRay3 A0 B0 C0 + hitsRay3 A1 B1 C1) +
      (sideRect A0 B0 A1 B1 + sideRect B0 C0 B1 C1 + sideRect A0 C0 A1 C1) = 0)
    (hprism_dn : ∀ k : Fin 8, ∀ h < N, ∀ i < N, ∀ j < N - 1 - i,
      let A0 := Y k h (i + 1) j; let B0 := Y k h i (j + 1); let C0 := Y k h (i + 1) (j + 1)
      let A1 := Y k (h + 1) (i + 1) j; let B1 := Y k (h + 1) i (j + 1); let C1 := Y k (h + 1) (i + 1) (j + 1)
      (hitsRay3 A0 B0 C0 + hitsRay3 A1 B1 C1) +
      (sideRect A0 B0 A1 B1 + sideRect B0 C0 B1 C1 + sideRect A0 C0 A1 C1) = 0)
    (hd3_top_up : ∀ k : Fin 8, ∀ i < N, ∀ j < N - i,
      det3 (Y k N i j) (Y k N (i + 1) j) (Y k N i (j + 1)) ≠ 0)
    (hd3_top_dn : ∀ k : Fin 8, ∀ i < N, ∀ j < N - 1 - i,
      det3 (Y k N (i + 1) j) (Y k N i (j + 1)) (Y k N (i + 1) (j + 1)) ≠ 0)
    (hd3_lat : ∀ k : Fin 8, k = 0 ∨ k = 2 → ∀ h < N, ∀ t < N,
      det3 (Y k h (N - t) t) (Y k h (N - t - 1) (t + 1)) (Y k (h + 1) (N - t - 1) (t + 1)) ≠ 0 ∧
      det3 (Y k h (N - t) t) (Y k (h + 1) (N - t) t) (Y k (h + 1) (N - t - 1) (t + 1)) ≠ 0)
    (hv_nz : ∀ k : Fin 8, ∀ h ≤ N, ∀ i j, i + j ≤ N →
      (Y k h i j).2.1 ≠ 0 ∧ (Y k h i j).2.2 ≠ 0)
    (he_top_up : ∀ k : Fin 8, ∀ i < N, ∀ j < N - i,
      det2 (Y k N i j).2 (Y k N (i + 1) j).2 ≠ 0 ∧
      det2 (Y k N (i + 1) j).2 (Y k N i (j + 1)).2 ≠ 0 ∧
      det2 (Y k N i (j + 1)).2 (Y k N i j).2 ≠ 0)
    (he_top_dn : ∀ k : Fin 8, ∀ i < N, ∀ j < N - 1 - i,
      det2 (Y k N (i + 1) j).2 (Y k N i (j + 1)).2 ≠ 0 ∧
      det2 (Y k N i (j + 1)).2 (Y k N (i + 1) (j + 1)).2 ≠ 0 ∧
      det2 (Y k N (i + 1) (j + 1)).2 (Y k N (i + 1) j).2 ≠ 0)
    (he_lat : ∀ k : Fin 8, k = 0 ∨ k = 2 → ∀ h < N, ∀ t < N,
      let v00 := (Y k h (N - t) t).2
      let v01 := (Y k h (N - t - 1) (t + 1)).2
      let v10 := (Y k (h + 1) (N - t) t).2
      let v11 := (Y k (h + 1) (N - t - 1) (t + 1)).2
      det2 v00 v01 ≠ 0 ∧ det2 v01 v11 ≠ 0 ∧ det2 v11 v00 ≠ 0 ∧
      det2 v00 v10 ≠ 0 ∧ det2 v10 v11 ≠ 0) :
    False := by
  -- Step 1: 3D prism telescoping → `botCap + topCap + ∑ lat = 0`
  let capSum (h : ℕ) (k : Fin 8) : ZMod 2 :=
    (∑ i ∈ range N, ∑ j ∈ range (N - i),
      hitsRay3 (Y k h i j) (Y k h (i + 1) j) (Y k h i (j + 1))) +
    (∑ i ∈ range N, ∑ j ∈ range (N - 1 - i),
      hitsRay3 (Y k h (i + 1) j) (Y k h i (j + 1)) (Y k h (i + 1) (j + 1)))
  let latSum (k : Fin 8) : ZMod 2 :=
    ∑ h ∈ range N, ∑ t ∈ range N,
      sideRect (Y k h (N - t) t) (Y k h (N - t - 1) (t + 1))
               (Y k (h + 1) (N - t) t) (Y k (h + 1) (N - t - 1) (t + 1))
  let raySum (k : Fin 8) : ZMod 2 :=
    ∑ h ∈ range N, ∑ i ∈ range N,
      sideRect (Y k h i 0) (Y k h (i + 1) 0) (Y k (h + 1) i 0) (Y k (h + 1) (i + 1) 0)
  have hsector : ∀ k : Fin 8, capSum 0 k + capSum N k + (raySum k + raySum (k + 1) + latSum k) = 0 := by
    intro k
    have hsum_h : ∀ h ∈ range N,
        (capSum h k + capSum (h + 1) k) +
        ((∑ i ∈ range N, sideRect (Y k h i 0) (Y k h (i + 1) 0) (Y k (h + 1) i 0) (Y k (h + 1) (i + 1) 0)) +
         (∑ j ∈ range N, sideRect (Y k h 0 j) (Y k h 0 (j + 1)) (Y k (h + 1) 0 j) (Y k (h + 1) 0 (j + 1))) +
         (∑ t ∈ range N, sideRect (Y k h (N - t) t) (Y k h (N - t - 1) (t + 1))
                                  (Y k (h + 1) (N - t) t) (Y k (h + 1) (N - t - 1) (t + 1)))) = 0 := by
      intro h hh; rw [mem_range] at hh
      have hup0 :
          ((∑ i ∈ range N, ∑ j ∈ range (N - i), hitsRay3 (Y k h i j) (Y k h (i + 1) j) (Y k h i (j + 1))) +
           (∑ i ∈ range N, ∑ j ∈ range (N - i), hitsRay3 (Y k (h + 1) i j) (Y k (h + 1) (i + 1) j) (Y k (h + 1) i (j + 1)))) +
          (∑ i ∈ range N, ∑ j ∈ range (N - i),
            (sideRect (Y k h i j) (Y k h (i + 1) j) (Y k (h + 1) i j) (Y k (h + 1) (i + 1) j) +
             sideRect (Y k h (i + 1) j) (Y k h i (j + 1)) (Y k (h + 1) (i + 1) j) (Y k (h + 1) i (j + 1)) +
             sideRect (Y k h i j) (Y k h i (j + 1)) (Y k (h + 1) i j) (Y k (h + 1) i (j + 1)))) = 0 := by
        simp only [← sum_add_distrib]
        apply sum_eq_zero; intro i hi; rw [mem_range] at hi
        apply sum_eq_zero; intro j hj; rw [mem_range] at hj
        exact hprism_up k h hh i hi j hj
      have hdn0 :
          ((∑ i ∈ range N, ∑ j ∈ range (N - 1 - i), hitsRay3 (Y k h (i + 1) j) (Y k h i (j + 1)) (Y k h (i + 1) (j + 1))) +
           (∑ i ∈ range N, ∑ j ∈ range (N - 1 - i), hitsRay3 (Y k (h + 1) (i + 1) j) (Y k (h + 1) i (j + 1)) (Y k (h + 1) (i + 1) (j + 1)))) +
          (∑ i ∈ range N, ∑ j ∈ range (N - 1 - i),
            (sideRect (Y k h (i + 1) j) (Y k h i (j + 1)) (Y k (h + 1) (i + 1) j) (Y k (h + 1) i (j + 1)) +
             sideRect (Y k h i (j + 1)) (Y k h (i + 1) (j + 1)) (Y k (h + 1) i (j + 1)) (Y k (h + 1) (i + 1) (j + 1)) +
             sideRect (Y k h (i + 1) j) (Y k h (i + 1) (j + 1)) (Y k (h + 1) (i + 1) j) (Y k (h + 1) (i + 1) (j + 1)))) = 0 := by
        simp only [← sum_add_distrib]
        apply sum_eq_zero; intro i hi; rw [mem_range] at hi
        apply sum_eq_zero; intro j hj; rw [mem_range] at hj
        exact hprism_dn k h hh i hi j hj
      have htri := triGrid_sum_zmod2
        (fun i1 j1 i2 j2 => sideRect (Y k h i1 j1) (Y k h i2 j2) (Y k (h + 1) i1 j1) (Y k (h + 1) i2 j2)) N
      rw [← htri]
      dsimp only [capSum]
      linear_combination hup0 + hdn0
    have hsum_all :
        (∑ h ∈ range N, (capSum h k + capSum (h + 1) k)) +
        (raySum k +
         (∑ h ∈ range N, ∑ j ∈ range N, sideRect (Y k h 0 j) (Y k h 0 (j + 1)) (Y k (h + 1) 0 j) (Y k (h + 1) 0 (j + 1))) +
         latSum k) = 0 := by
      dsimp only [raySum, latSum]
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_eq_zero hsum_h
    rw [sum_range_add_zmod2 (fun h => capSum h k) N] at hsum_all
    have hray_eq :
        ∑ h ∈ range N, ∑ j ∈ range N,
          sideRect (Y k h 0 j) (Y k h 0 (j + 1)) (Y k (h + 1) 0 j) (Y k (h + 1) 0 (j + 1)) =
        raySum (k + 1) := by
      apply sum_congr rfl; intro h hh; rw [mem_range] at hh
      apply sum_congr rfl; intro j hj; rw [mem_range] at hj
      rw [hray k h j (by omega) (by omega), hray k h (j + 1) (by omega) (by omega),
          hray k (h + 1) j (by omega) (by omega), hray k (h + 1) (j + 1) (by omega) (by omega)]
    rw [hray_eq] at hsum_all
    exact hsum_all
  have hbdry_zero : (∑ k : Fin 8, capSum 0 k) + (∑ k : Fin 8, capSum N k) + (∑ k : Fin 8, latSum k) = 0 := by
    have h := sum_eq_zero (s := (univ : Finset (Fin 8))) (fun k _ => hsector k)
    simp_rw [sum_add_distrib] at h
    have hr : (∑ k : Fin 8, raySum k) + (∑ k : Fin 8, raySum (k + 1)) = 0 := by
      rw [fin8_sum_shift, zmod2_add_self]
    linear_combination h - hr
  -- Step 2: Pair up Top + Bottom caps and the 4 pairs of lateral faces
  let topOrigin2 (k : Fin 8) : ZMod 2 :=
    (∑ i ∈ range N, ∑ j ∈ range (N - i),
      hitsOrigin2 (Y k N i j).2 (Y k N (i + 1) j).2 (Y k N i (j + 1)).2) +
    (∑ i ∈ range N, ∑ j ∈ range (N - 1 - i),
      hitsOrigin2 (Y k N (i + 1) j).2 (Y k N i (j + 1)).2 (Y k N (i + 1) (j + 1)).2)
  have hcap_pair : (∑ k : Fin 8, capSum 0 k) + (∑ k : Fin 8, capSum N k) = ∑ k : Fin 8, topOrigin2 k := by
    rw [← fin8_sum_shift (fun k => capSum N k), ← sum_add_distrib, ← fin8_sum_shift topOrigin2]
    apply sum_congr rfl; intro k _
    dsimp only [capSum, topOrigin2]
    have hup :
        (∑ i ∈ range N, ∑ j ∈ range (N - i), hitsRay3 (Y k 0 i j) (Y k 0 (i + 1) j) (Y k 0 i (j + 1))) +
        (∑ i ∈ range N, ∑ j ∈ range (N - i), hitsRay3 (Y (k + 1) N i j) (Y (k + 1) N (i + 1) j) (Y (k + 1) N i (j + 1))) =
        ∑ i ∈ range N, ∑ j ∈ range (N - i),
          hitsOrigin2 (Y (k + 1) N i j).2 (Y (k + 1) N (i + 1) j).2 (Y (k + 1) N i (j + 1)).2 := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro i hi; rw [mem_range] at hi
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro j hj; rw [mem_range] at hj
      rw [hcap k i j (by omega), hcap k (i + 1) j (by omega), hcap k i (j + 1) (by omega),
          add_comm, hitsRay3_g2_add _ _ _ (hd3_top_up (k + 1) i hi j hj)]
    have hdn :
        (∑ i ∈ range N, ∑ j ∈ range (N - 1 - i), hitsRay3 (Y k 0 (i + 1) j) (Y k 0 i (j + 1)) (Y k 0 (i + 1) (j + 1))) +
        (∑ i ∈ range N, ∑ j ∈ range (N - 1 - i), hitsRay3 (Y (k + 1) N (i + 1) j) (Y (k + 1) N i (j + 1)) (Y (k + 1) N (i + 1) (j + 1))) =
        ∑ i ∈ range N, ∑ j ∈ range (N - 1 - i),
          hitsOrigin2 (Y (k + 1) N (i + 1) j).2 (Y (k + 1) N i (j + 1)).2 (Y (k + 1) N (i + 1) (j + 1)).2 := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro i hi; rw [mem_range] at hi
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro j hj; rw [mem_range] at hj
      rw [hcap k (i + 1) j (by omega), hcap k i (j + 1) (by omega), hcap k (i + 1) (j + 1) (by omega),
          add_comm, hitsRay3_g2_add _ _ _ (hd3_top_dn (k + 1) i hi j hj)]
    linear_combination hup + hdn
  have hlat_reindex : ∀ k : Fin 4,
      latSum ⟨k.val + 4, by omega⟩ =
      ∑ h ∈ range N, ∑ t ∈ range N,
        sideRect (gLat3 k (Y ⟨k.val, by omega⟩ h (N - t) t))
                 (gLat3 k (Y ⟨k.val, by omega⟩ h (N - t - 1) (t + 1)))
                 (gLat3 k (Y ⟨k.val, by omega⟩ (h + 1) (N - t) t))
                 (gLat3 k (Y ⟨k.val, by omega⟩ (h + 1) (N - t - 1) (t + 1))) := by
    intro k
    dsimp only [latSum]
    rw [← sum_range_reflect (fun h' => ∑ t' ∈ range N,
          sideRect (Y ⟨k.val + 4, by omega⟩ h' (N - t') t')
                   (Y ⟨k.val + 4, by omega⟩ h' (N - t' - 1) (t' + 1))
                   (Y ⟨k.val + 4, by omega⟩ (h' + 1) (N - t') t')
                   (Y ⟨k.val + 4, by omega⟩ (h' + 1) (N - t' - 1) (t' + 1))) N]
    have href : ∀ t ∈ range N,
        ∑ t' ∈ range N,
          sideRect (Y ⟨k.val + 4, by omega⟩ (N - 1 - t) (N - t') t')
                   (Y ⟨k.val + 4, by omega⟩ (N - 1 - t) (N - t' - 1) (t' + 1))
                   (Y ⟨k.val + 4, by omega⟩ (N - 1 - t + 1) (N - t') t')
                   (Y ⟨k.val + 4, by omega⟩ (N - 1 - t + 1) (N - t' - 1) (t' + 1)) =
        ∑ h ∈ range N,
          sideRect (gLat3 k (Y ⟨k.val, by omega⟩ h (N - t) t))
                   (gLat3 k (Y ⟨k.val, by omega⟩ h (N - t - 1) (t + 1)))
                   (gLat3 k (Y ⟨k.val, by omega⟩ (h + 1) (N - t) t))
                   (gLat3 k (Y ⟨k.val, by omega⟩ (h + 1) (N - t - 1) (t + 1))) := by
      intro t ht; rw [mem_range] at ht
      rw [← sum_range_reflect (fun t' =>
            sideRect (Y ⟨k.val + 4, by omega⟩ (N - 1 - t) (N - t') t')
                     (Y ⟨k.val + 4, by omega⟩ (N - 1 - t) (N - t' - 1) (t' + 1))
                     (Y ⟨k.val + 4, by omega⟩ (N - 1 - t + 1) (N - t') t')
                     (Y ⟨k.val + 4, by omega⟩ (N - 1 - t + 1) (N - t' - 1) (t' + 1))) N]
      apply sum_congr rfl; intro h hh; rw [mem_range] at hh
      have e2 : N - 1 - t + 1 = N - t := by omega
      have e1 : N - 1 - t = N - (t + 1) := by omega
      have e5 : N - (N - 1 - h) - 1 = h := by omega
      have e3 : N - (N - 1 - h) = h + 1 := by omega
      have e6 : N - 1 - h + 1 = N - h := by omega
      have e4 : N - 1 - h = N - (h + 1) := by omega
      rw [e2, e1, e5, e3, e6, e4]
      rw [hlat k (h + 1) (t + 1) (by omega) (by omega),
          hlat k h (t + 1) (by omega) (by omega),
          hlat k (h + 1) t (by omega) (by omega),
          hlat k h t (by omega) (by omega)]
      have e7 : N - (t + 1) = N - t - 1 := by omega
      rw [e7]
      exact sideRect_rev _ _ _ _
    rw [sum_congr rfl href, sum_comm]
  let latOrigin2 (k : Fin 8) : ZMod 2 :=
    ∑ h ∈ range N, ∑ t ∈ range N,
      (hitsOrigin2 (Y k h (N - t) t).2 (Y k h (N - t - 1) (t + 1)).2 (Y k (h + 1) (N - t - 1) (t + 1)).2 +
       hitsOrigin2 (Y k h (N - t) t).2 (Y k (h + 1) (N - t) t).2 (Y k (h + 1) (N - t - 1) (t + 1)).2)
  have hlat_15 : latSum 1 + latSum 5 = 0 := by
    have h5 : latSum 5 = ∑ h ∈ range N, ∑ t ∈ range N,
        sideRect (gLat3 1 (Y 1 h (N - t) t)) (gLat3 1 (Y 1 h (N - t - 1) (t + 1)))
                 (gLat3 1 (Y 1 (h + 1) (N - t) t)) (gLat3 1 (Y 1 (h + 1) (N - t - 1) (t + 1))) :=
      hlat_reindex 1
    rw [h5]
    have heq : ∑ h ∈ range N, ∑ t ∈ range N,
          sideRect (gLat3 1 (Y 1 h (N - t) t)) (gLat3 1 (Y 1 h (N - t - 1) (t + 1)))
                   (gLat3 1 (Y 1 (h + 1) (N - t) t)) (gLat3 1 (Y 1 (h + 1) (N - t - 1) (t + 1))) =
        latSum 1 := by
      dsimp only [latSum, sideRect]
      apply sum_congr rfl; intro h _; apply sum_congr rfl; intro t _
      rw [hitsRay3_gLat3_cancel_1, hitsRay3_gLat3_cancel_1]
    rw [heq, zmod2_add_self]
  have hlat_37 : latSum 3 + latSum 7 = 0 := by
    have h7 : latSum 7 = ∑ h ∈ range N, ∑ t ∈ range N,
        sideRect (gLat3 3 (Y 3 h (N - t) t)) (gLat3 3 (Y 3 h (N - t - 1) (t + 1)))
                 (gLat3 3 (Y 3 (h + 1) (N - t) t)) (gLat3 3 (Y 3 (h + 1) (N - t - 1) (t + 1))) :=
      hlat_reindex 3
    rw [h7]
    have heq : ∑ h ∈ range N, ∑ t ∈ range N,
          sideRect (gLat3 3 (Y 3 h (N - t) t)) (gLat3 3 (Y 3 h (N - t - 1) (t + 1)))
                   (gLat3 3 (Y 3 (h + 1) (N - t) t)) (gLat3 3 (Y 3 (h + 1) (N - t - 1) (t + 1))) =
        latSum 3 := by
      dsimp only [latSum, sideRect]
      apply sum_congr rfl; intro h _; apply sum_congr rfl; intro t _
      rw [hitsRay3_gLat3_cancel_3, hitsRay3_gLat3_cancel_3]
    rw [heq, zmod2_add_self]
  have hlat_04 : latSum 0 + latSum 4 = latOrigin2 0 := by
    have h4 : latSum 4 = ∑ h ∈ range N, ∑ t ∈ range N,
        sideRect (gLat3 0 (Y 0 h (N - t) t)) (gLat3 0 (Y 0 h (N - t - 1) (t + 1)))
                 (gLat3 0 (Y 0 (h + 1) (N - t) t)) (gLat3 0 (Y 0 (h + 1) (N - t - 1) (t + 1))) :=
      hlat_reindex 0
    rw [h4]
    dsimp only [latSum, latOrigin2, sideRect]
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro h hh; rw [mem_range] at hh
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro t ht; rw [mem_range] at ht
    obtain ⟨hd1, hd2⟩ := hd3_lat 0 (Or.inl rfl) h hh t ht
    have a1 := hitsRay3_gLat3_add_0 _ _ _ hd1
    have a2 := hitsRay3_gLat3_add_0 _ _ _ hd2
    linear_combination a1 + a2
  have hlat_26 : latSum 2 + latSum 6 = latOrigin2 2 := by
    have h6 : latSum 6 = ∑ h ∈ range N, ∑ t ∈ range N,
        sideRect (gLat3 2 (Y 2 h (N - t) t)) (gLat3 2 (Y 2 h (N - t - 1) (t + 1)))
                 (gLat3 2 (Y 2 (h + 1) (N - t) t)) (gLat3 2 (Y 2 (h + 1) (N - t - 1) (t + 1))) :=
      hlat_reindex 2
    rw [h6]
    dsimp only [latSum, latOrigin2, sideRect]
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro h hh; rw [mem_range] at hh
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro t ht; rw [mem_range] at ht
    obtain ⟨hd1, hd2⟩ := hd3_lat 2 (Or.inr rfl) h hh t ht
    have a1 := hitsRay3_gLat3_add_2 _ _ _ hd1
    have a2 := hitsRay3_gLat3_add_2 _ _ _ hd2
    linear_combination a1 + a2
  have h2d_zero : (∑ k : Fin 8, topOrigin2 k) + latOrigin2 0 + latOrigin2 2 = 0 := by
    rw [hcap_pair, Fin.sum_univ_eight (f := latSum)] at hbdry_zero
    linear_combination hbdry_zero - hlat_04 - hlat_15 - hlat_26 - hlat_37
  -- Step 3: Reduce `topOrigin2` and `latOrigin2` to 1D boundary edges via Lemma 2D
  let botEdge (k : Fin 8) : ZMod 2 :=
    ∑ t ∈ range N, crossesPosX (Y k 0 (N - t) t).2 (Y k 0 (N - t - 1) (t + 1)).2
  let topEdge (k : Fin 8) : ZMod 2 :=
    ∑ t ∈ range N, crossesPosX (Y k N (N - t) t).2 (Y k N (N - t - 1) (t + 1)).2
  let vertEdge (k : Fin 8) : ZMod 2 :=
    ∑ h ∈ range N, crossesPosX (Y k h N 0).2 (Y k (h + 1) N 0).2
  have htop_1d : ∑ k : Fin 8, topOrigin2 k = ∑ k : Fin 8, topEdge k := by
    let rayTop (k : Fin 8) : ZMod 2 :=
      ∑ i ∈ range N, crossesPosX (Y k N i 0).2 (Y k N (i + 1) 0).2
    have hk : ∀ k : Fin 8, topOrigin2 k = rayTop k + rayTop (k + 1) + topEdge k := by
      intro k
      have htri := triGrid_sum_zmod2
        (fun i1 j1 i2 j2 => crossesPosX (Y k N i1 j1).2 (Y k N i2 j2).2) N
      have hup_eq :
          ∑ i ∈ range N, ∑ j ∈ range (N - i),
            hitsOrigin2 (Y k N i j).2 (Y k N (i + 1) j).2 (Y k N i (j + 1)).2 =
          ∑ i ∈ range N, ∑ j ∈ range (N - i),
            (crossesPosX (Y k N i j).2 (Y k N (i + 1) j).2 +
             crossesPosX (Y k N (i + 1) j).2 (Y k N i (j + 1)).2 +
             crossesPosX (Y k N i j).2 (Y k N i (j + 1)).2) := by
        apply sum_congr rfl; intro i hi; rw [mem_range] at hi
        apply sum_congr rfl; intro j hj; rw [mem_range] at hj
        obtain ⟨e1, e2, e3⟩ := he_top_up k i hi j hj
        rw [tri_hitsOrigin2_eq _ _ _ (hv_nz k N (le_refl N) i j (by omega)).2
              (hv_nz k N (le_refl N) (i + 1) j (by omega)).2
              (hv_nz k N (le_refl N) i (j + 1) (by omega)).2 e1 e2 e3,
            crossesPosX_symm (Y k N i (j + 1)).2 (Y k N i j).2]
      have hdn_eq :
          ∑ i ∈ range N, ∑ j ∈ range (N - 1 - i),
            hitsOrigin2 (Y k N (i + 1) j).2 (Y k N i (j + 1)).2 (Y k N (i + 1) (j + 1)).2 =
          ∑ i ∈ range N, ∑ j ∈ range (N - 1 - i),
            (crossesPosX (Y k N (i + 1) j).2 (Y k N i (j + 1)).2 +
             crossesPosX (Y k N i (j + 1)).2 (Y k N (i + 1) (j + 1)).2 +
             crossesPosX (Y k N (i + 1) j).2 (Y k N (i + 1) (j + 1)).2) := by
        apply sum_congr rfl; intro i hi; rw [mem_range] at hi
        apply sum_congr rfl; intro j hj; rw [mem_range] at hj
        obtain ⟨e1, e2, e3⟩ := he_top_dn k i hi j hj
        rw [tri_hitsOrigin2_eq _ _ _ (hv_nz k N (le_refl N) (i + 1) j (by omega)).2
              (hv_nz k N (le_refl N) i (j + 1) (by omega)).2
              (hv_nz k N (le_refl N) (i + 1) (j + 1) (by omega)).2 e1 e2 e3,
            crossesPosX_symm (Y k N (i + 1) (j + 1)).2 (Y k N (i + 1) j).2]
      dsimp only [topOrigin2]
      rw [hup_eq, hdn_eq, htri]
      have hray_t : ∑ j ∈ range N, crossesPosX (Y k N 0 j).2 (Y k N 0 (j + 1)).2 = rayTop (k + 1) := by
        apply sum_congr rfl; intro j hj; rw [mem_range] at hj
        rw [hray k N j (le_refl N) (by omega), hray k N (j + 1) (le_refl N) (by omega)]
      rw [hray_t]
    simp_rw [hk, sum_add_distrib]
    have hc : (∑ k : Fin 8, rayTop k) + (∑ k : Fin 8, rayTop (k + 1)) = 0 := by
      rw [fin8_sum_shift, zmod2_add_self]
    rw [hc, zero_add]
  have hlat_1d : ∀ k : Fin 8, k = 0 ∨ k = 2 →
      latOrigin2 k = vertEdge k + vertEdge (k + 1) + botEdge k + topEdge k := by
    intro k hk
    have hrect := rectGrid_sum_zmod2
      (fun h1 t1 h2 t2 => crossesPosX (Y k h1 (N - t1) t1).2 (Y k h2 (N - t2) t2).2)
      (fun h1 t1 h2 t2 => crossesPosX_symm _ _) N
    have hcell : latOrigin2 k =
        ∑ h ∈ range N, ∑ t ∈ range N,
          (crossesPosX (Y k h (N - t) t).2 (Y k (h + 1) (N - t) t).2 +
           crossesPosX (Y k (h + 1) (N - t) t).2 (Y k (h + 1) (N - (t + 1)) (t + 1)).2 +
           crossesPosX (Y k (h + 1) (N - (t + 1)) (t + 1)).2 (Y k h (N - (t + 1)) (t + 1)).2 +
           crossesPosX (Y k h (N - (t + 1)) (t + 1)).2 (Y k h (N - t) t).2) := by
      dsimp only [latOrigin2]
      apply sum_congr rfl; intro h hh; rw [mem_range] at hh
      apply sum_congr rfl; intro t ht; rw [mem_range] at ht
      obtain ⟨e1, e2, e3, e4, e5⟩ := he_lat k hk h hh t ht
      have t1 := tri_hitsOrigin2_eq _ _ _
        (hv_nz k h (by omega) (N - t) t (by omega)).2
        (hv_nz k h (by omega) (N - t - 1) (t + 1) (by omega)).2
        (hv_nz k (h + 1) (by omega) (N - t - 1) (t + 1) (by omega)).2 e1 e2 e3
      have t2 := tri_hitsOrigin2_eq _ _ _
        (hv_nz k h (by omega) (N - t) t (by omega)).2
        (hv_nz k (h + 1) (by omega) (N - t) t (by omega)).2
        (hv_nz k (h + 1) (by omega) (N - t - 1) (t + 1) (by omega)).2 e4 e5 e3
      rw [t1, t2]
      have esub : N - (t + 1) = N - t - 1 := by omega
      rw [esub]
      rw [crossesPosX_symm (Y k h (N - t - 1) (t + 1)).2 (Y k h (N - t) t).2,
          crossesPosX_symm (Y k (h + 1) (N - t - 1) (t + 1)).2 (Y k h (N - t - 1) (t + 1)).2]
      set diag := crossesPosX (Y k (h + 1) (N - t - 1) (t + 1)).2 (Y k h (N - t) t).2
      have hd_cancel : diag + diag = 0 := zmod2_add_self diag
      linear_combination hd_cancel
    rw [hcell, hrect]
    have e0 : ∑ h ∈ range N, crossesPosX (Y k h (N - 0) 0).2 (Y k (h + 1) (N - 0) 0).2 = vertEdge k := by
      simp [vertEdge]
    have eN : ∑ h ∈ range N, crossesPosX (Y k h (N - N) N).2 (Y k (h + 1) (N - N) N).2 = vertEdge (k + 1) := by
      simp only [Nat.sub_self]
      apply sum_congr rfl; intro h hh; rw [mem_range] at hh
      rw [hray k h N (by omega) (le_refl N), hray k (h + 1) N (by omega) (le_refl N)]
    have eb : ∑ t ∈ range N, crossesPosX (Y k 0 (N - t) t).2 (Y k 0 (N - (t + 1)) (t + 1)).2 = botEdge k := by
      apply sum_congr rfl; intro t ht; rw [mem_range] at ht
      rw [show N - (t + 1) = N - t - 1 by omega]
    have et : ∑ t ∈ range N, crossesPosX (Y k N (N - t) t).2 (Y k N (N - (t + 1)) (t + 1)).2 = topEdge k := by
      apply sum_congr rfl; intro t ht; rw [mem_range] at ht
      rw [show N - (t + 1) = N - t - 1 by omega]
    rw [e0, eN, eb, et]
  have hlat_1d_0 : latOrigin2 0 = vertEdge 0 + vertEdge 1 + botEdge 0 + topEdge 0 :=
    hlat_1d 0 (Or.inl rfl)
  have hlat_1d_2 : latOrigin2 2 = vertEdge 2 + vertEdge 3 + botEdge 2 + topEdge 2 :=
    hlat_1d 2 (Or.inr rfl)
  rw [htop_1d, hlat_1d_0, hlat_1d_2, Fin.sum_univ_eight] at h2d_zero
  -- Cancel `topEdge 0` and `topEdge 2` to obtain the 12-edge sum `Γ = 0`!
  have hgamma_zero :
      (botEdge 0 + topEdge 1) + (botEdge 2 + topEdge 3) +
      (topEdge 4 + vertEdge 0) + (topEdge 5 + vertEdge 1) +
      (topEdge 6 + vertEdge 2) + (topEdge 7 + vertEdge 3) = 0 := by
    have c0 : topEdge 0 + topEdge 0 = 0 := zmod2_add_self _
    have c2 : topEdge 2 + topEdge 2 = 0 := zmod2_add_self _
    linear_combination h2d_zero - c0 - c2
  -- Step 4: Evaluate each of the 6 edge pairs via Lemma 1D + 1D telescoping!
  have hcap_inv : ∀ k : Fin 8, ∀ i j, i + j ≤ N →
      (Y (k + 1) N i j).2 = g2_2 (g2_2 (g2_2 (Y k 0 i j).2)) := by
    intro k i j hij
    rw [hcap k i j hij]; exact (g2_2_inv _).symm
  have hpair_cap : ∀ k : Fin 8, k = 0 ∨ k = 2 →
      botEdge k + topEdge (k + 1) = inQ1 (Y k 0 N 0).2 + inQ1 (Y k 0 0 N).2 := by
    intro k hk
    dsimp only [botEdge, topEdge]
    rw [← sum_add_distrib]
    have hstep : ∀ t ∈ range N,
        crossesPosX (Y k 0 (N - t) t).2 (Y k 0 (N - t - 1) (t + 1)).2 +
        crossesPosX (Y (k + 1) N (N - t) t).2 (Y (k + 1) N (N - t - 1) (t + 1)).2 =
        inQ1 (Y k 0 (N - t) t).2 + inQ1 (Y k 0 (N - (t + 1)) (t + 1)).2 := by
      intro t ht; rw [mem_range] at ht
      rw [hcap_inv k (N - t) t (by omega), hcap_inv k (N - t - 1) (t + 1) (by omega)]
      have hnz1 := hv_nz k 0 (Nat.zero_le N) (N - t) t (by omega)
      have hnz2 := hv_nz k 0 (Nat.zero_le N) (N - t - 1) (t + 1) (by omega)
      have hdet := (he_lat k hk 0 (by omega) t ht).1
      rw [edge_cross_g2_3 _ _ hnz1.1 hnz1.2 hnz2.1 hnz2.2 hdet]
      rw [show N - (t + 1) = N - t - 1 by omega]
    rw [sum_congr rfl hstep, sum_range_add_zmod2 (fun t => inQ1 (Y k 0 (N - t) t).2) N]
    simp
  have hpair1 : botEdge 0 + topEdge 1 = inQ1 (Y 0 0 N 0).2 + inQ1 (Y 0 0 0 N).2 :=
    hpair_cap 0 (Or.inl rfl)
  have hpair2 : botEdge 2 + topEdge 3 = inQ1 (Y 2 0 N 0).2 + inQ1 (Y 2 0 0 N).2 :=
    hpair_cap 2 (Or.inr rfl)
  have hvert_reflect : ∀ k : Fin 4,
      vertEdge ⟨k.val, by omega⟩ =
      ∑ t ∈ range N,
        crossesPosX (Y ⟨k.val, by omega⟩ (N - t) N 0).2
                    (Y ⟨k.val, by omega⟩ (N - t - 1) N 0).2 := by
    intro k
    dsimp only [vertEdge]
    rw [← sum_range_reflect (fun h => crossesPosX (Y ⟨k.val, by omega⟩ h N 0).2
                                                  (Y ⟨k.val, by omega⟩ (h + 1) N 0).2) N]
    apply sum_congr rfl; intro t ht; rw [mem_range] at ht
    rw [show N - 1 - t + 1 = N - t by omega, show N - 1 - t = N - t - 1 by omega, crossesPosX_symm]
  have htop_det : ∀ k : Fin 8, ∀ t < N,
      det2 (Y k N (N - t) t).2 (Y k N (N - t - 1) (t + 1)).2 ≠ 0 := by
    intro k t ht
    have := (he_top_up k (N - t - 1) (by omega) t (by omega)).2.1
    rw [show N - t - 1 + 1 = N - t by omega] at this
    exact this
  have hpair3 : topEdge 4 + vertEdge 0 = inQ1 (Y 4 N N 0).2 + inQ1 (Y 4 N 0 N).2 := by
    have hv0 : vertEdge 0 = ∑ t ∈ range N,
        crossesPosX (Y 0 (N - t) N 0).2 (Y 0 (N - t - 1) N 0).2 := hvert_reflect 0
    rw [hv0]; dsimp only [topEdge]; rw [← sum_add_distrib]
    have hstep : ∀ t ∈ range N,
        crossesPosX (Y 4 N (N - t) t).2 (Y 4 N (N - t - 1) (t + 1)).2 +
        crossesPosX (Y 0 (N - t) N 0).2 (Y 0 (N - t - 1) N 0).2 =
        inQ1 (Y 4 N (N - t) t).2 + inQ1 (Y 4 N (N - (t + 1)) (t + 1)).2 := by
      intro t ht; rw [mem_range] at ht
      have hl1 : (Y 4 N (N - t) t).2 = g2_2 (g2_2 (g2_2 (g1_2 (Y 0 (N - t) N 0).2))) := by
        have := congrArg Prod.snd (hlat 0 (N - t) 0 (by omega) (Nat.zero_le N))
        simpa [Nat.sub_zero, show N - (N - t) = t by omega, gLat3_snd_0] using this
      have hl2 : (Y 4 N (N - t - 1) (t + 1)).2 = g2_2 (g2_2 (g2_2 (g1_2 (Y 0 (N - t - 1) N 0).2))) := by
        have := congrArg Prod.snd (hlat 0 (N - t - 1) 0 (by omega) (Nat.zero_le N))
        simpa [Nat.sub_zero, show N - (N - t - 1) = t + 1 by omega, gLat3_snd_0] using this
      have hi1 : (Y 0 (N - t) N 0).2 = g2_2 (g2_2 (g2_2 (g1_2 (Y 4 N (N - t) t).2))) := by
        rw [hl1, gLat2_inv_0]
      have hi2 : (Y 0 (N - t - 1) N 0).2 = g2_2 (g2_2 (g2_2 (g1_2 (Y 4 N (N - t - 1) (t + 1)).2))) := by
        rw [hl2, gLat2_inv_0]
      rw [hi1, hi2]
      have hnz1 := hv_nz 4 N (le_refl N) (N - t) t (by omega)
      have hnz2 := hv_nz 4 N (le_refl N) (N - t - 1) (t + 1) (by omega)
      rw [edge_cross_g2_3_g1 _ _ hnz1.1 hnz1.2 hnz2.1 hnz2.2 (htop_det 4 t ht),
          show N - (t + 1) = N - t - 1 by omega]
    rw [sum_congr rfl hstep, sum_range_add_zmod2 (fun t => inQ1 (Y 4 N (N - t) t).2) N]
    simp
  have hpair4 : topEdge 5 + vertEdge 1 = 0 := by
    have hv1 : vertEdge 1 = ∑ t ∈ range N,
        crossesPosX (Y 1 (N - t) N 0).2 (Y 1 (N - t - 1) N 0).2 := hvert_reflect 1
    rw [hv1]; dsimp only [topEdge]; rw [← sum_add_distrib]
    apply sum_eq_zero; intro t ht; rw [mem_range] at ht
    have hl1 : (Y 5 N (N - t) t).2 = g2_2 (g2_2 (g1_2 (Y 1 (N - t) N 0).2)) := by
      have := congrArg Prod.snd (hlat 1 (N - t) 0 (by omega) (Nat.zero_le N))
      simpa [Nat.sub_zero, show N - (N - t) = t by omega, gLat3_snd_1] using this
    have hl2 : (Y 5 N (N - t - 1) (t + 1)).2 = g2_2 (g2_2 (g1_2 (Y 1 (N - t - 1) N 0).2)) := by
      have := congrArg Prod.snd (hlat 1 (N - t - 1) 0 (by omega) (Nat.zero_le N))
      simpa [Nat.sub_zero, show N - (N - t - 1) = t + 1 by omega, gLat3_snd_1] using this
    have hi1 : (Y 1 (N - t) N 0).2 = g2_2 (g2_2 (g1_2 (Y 5 N (N - t) t).2)) := by
      rw [hl1, gLat2_inv_1]
    have hi2 : (Y 1 (N - t - 1) N 0).2 = g2_2 (g2_2 (g1_2 (Y 5 N (N - t - 1) (t + 1)).2)) := by
      rw [hl2, gLat2_inv_1]
    rw [hi1, hi2]; exact edge_cross_g2_2_g1 _ _
  have hpair5 : topEdge 6 + vertEdge 2 = inQ4 (Y 6 N N 0).2 + inQ4 (Y 6 N 0 N).2 := by
    have hv2 : vertEdge 2 = ∑ t ∈ range N,
        crossesPosX (Y 2 (N - t) N 0).2 (Y 2 (N - t - 1) N 0).2 := hvert_reflect 2
    rw [hv2]; dsimp only [topEdge]; rw [← sum_add_distrib]
    have hstep : ∀ t ∈ range N,
        crossesPosX (Y 6 N (N - t) t).2 (Y 6 N (N - t - 1) (t + 1)).2 +
        crossesPosX (Y 2 (N - t) N 0).2 (Y 2 (N - t - 1) N 0).2 =
        inQ4 (Y 6 N (N - t) t).2 + inQ4 (Y 6 N (N - (t + 1)) (t + 1)).2 := by
      intro t ht; rw [mem_range] at ht
      have hl1 : (Y 6 N (N - t) t).2 = g2_2 (g1_2 (Y 2 (N - t) N 0).2) := by
        have := congrArg Prod.snd (hlat 2 (N - t) 0 (by omega) (Nat.zero_le N))
        simpa [Nat.sub_zero, show N - (N - t) = t by omega, gLat3_snd_2] using this
      have hl2 : (Y 6 N (N - t - 1) (t + 1)).2 = g2_2 (g1_2 (Y 2 (N - t - 1) N 0).2) := by
        have := congrArg Prod.snd (hlat 2 (N - t - 1) 0 (by omega) (Nat.zero_le N))
        simpa [Nat.sub_zero, show N - (N - t - 1) = t + 1 by omega, gLat3_snd_2] using this
      have hi1 : (Y 2 (N - t) N 0).2 = g2_2 (g1_2 (Y 6 N (N - t) t).2) := by
        rw [hl1, gLat2_inv_2]
      have hi2 : (Y 2 (N - t - 1) N 0).2 = g2_2 (g1_2 (Y 6 N (N - t - 1) (t + 1)).2) := by
        rw [hl2, gLat2_inv_2]
      rw [hi1, hi2]
      have hnz1 := hv_nz 6 N (le_refl N) (N - t) t (by omega)
      have hnz2 := hv_nz 6 N (le_refl N) (N - t - 1) (t + 1) (by omega)
      rw [edge_cross_g2_g1 _ _ hnz1.1 hnz1.2 hnz2.1 hnz2.2 (htop_det 6 t ht),
          show N - (t + 1) = N - t - 1 by omega]
    rw [sum_congr rfl hstep, sum_range_add_zmod2 (fun t => inQ4 (Y 6 N (N - t) t).2) N]
    simp
  have hpair6 : topEdge 7 + vertEdge 3 = inHPos (Y 7 N N 0).2 + inHPos (Y 7 N 0 N).2 := by
    have hv3 : vertEdge 3 = ∑ t ∈ range N,
        crossesPosX (Y 3 (N - t) N 0).2 (Y 3 (N - t - 1) N 0).2 := hvert_reflect 3
    rw [hv3]; dsimp only [topEdge]; rw [← sum_add_distrib]
    have hstep : ∀ t ∈ range N,
        crossesPosX (Y 7 N (N - t) t).2 (Y 7 N (N - t - 1) (t + 1)).2 +
        crossesPosX (Y 3 (N - t) N 0).2 (Y 3 (N - t - 1) N 0).2 =
        inHPos (Y 7 N (N - t) t).2 + inHPos (Y 7 N (N - (t + 1)) (t + 1)).2 := by
      intro t ht; rw [mem_range] at ht
      have hl1 : (Y 7 N (N - t) t).2 = g1_2 (Y 3 (N - t) N 0).2 := by
        have := congrArg Prod.snd (hlat 3 (N - t) 0 (by omega) (Nat.zero_le N))
        simpa [Nat.sub_zero, show N - (N - t) = t by omega, gLat3_snd_3] using this
      have hl2 : (Y 7 N (N - t - 1) (t + 1)).2 = g1_2 (Y 3 (N - t - 1) N 0).2 := by
        have := congrArg Prod.snd (hlat 3 (N - t - 1) 0 (by omega) (Nat.zero_le N))
        simpa [Nat.sub_zero, show N - (N - t - 1) = t + 1 by omega, gLat3_snd_3] using this
      have hi1 : (Y 3 (N - t) N 0).2 = g1_2 (Y 7 N (N - t) t).2 := by rw [hl1, g1_2_inv]
      have hi2 : (Y 3 (N - t - 1) N 0).2 = g1_2 (Y 7 N (N - t - 1) (t + 1)).2 := by rw [hl2, g1_2_inv]
      rw [hi1, hi2]
      have hnz1 := hv_nz 7 N (le_refl N) (N - t) t (by omega)
      have hnz2 := hv_nz 7 N (le_refl N) (N - t - 1) (t + 1) (by omega)
      rw [edge_cross_g1 _ _ hnz1.2 hnz2.2 (htop_det 7 t ht),
          show N - (t + 1) = N - t - 1 by omega]
    rw [sum_congr rfl hstep, sum_range_add_zmod2 (fun t => inHPos (Y 7 N (N - t) t).2) N]
    simp
  -- Step 5: Express all 10 corner endpoints in terms of the 4 base corners `p0, p1, p2, p3`!
  set p0 := (Y 0 0 N 0).2
  set p1 := (Y 1 0 N 0).2
  set p2 := (Y 2 0 N 0).2
  set p3 := (Y 3 0 N 0).2
  have hc_00N : (Y 0 0 0 N).2 = p1 := by
    have := congrArg Prod.snd (hray 0 0 N (Nat.zero_le N) (le_refl N))
    exact this
  have hc_20N : (Y 2 0 0 N).2 = p3 := by
    have := congrArg Prod.snd (hray 2 0 N (Nat.zero_le N) (le_refl N))
    exact this
  have hc_4NN0 : (Y 4 N N 0).2 = g2_2 (g2_2 (g2_2 p3)) := by
    exact hcap_inv 3 N 0 (by omega)
  have hc_4N0N : (Y 4 N 0 N).2 = g2_2 (g2_2 (g2_2 (g1_2 p0))) := by
    have := congrArg Prod.snd (hlat 0 0 0 (Nat.zero_le N) (Nat.zero_le N))
    simpa [gLat3_snd_0] using this
  have hc_6NN0 : (Y 6 N N 0).2 = g2_2 (g2_2 (g1_2 p1)) := by
    have h1 : (Y 5 N 0 N).2 = g2_2 (g2_2 (g1_2 p1)) := by
      have := congrArg Prod.snd (hlat 1 0 0 (Nat.zero_le N) (Nat.zero_le N))
      simpa [gLat3_snd_1] using this
    have h2 : (Y 5 N 0 N).2 = (Y 6 N N 0).2 :=
      congrArg Prod.snd (hray 5 N N (le_refl N) (le_refl N))
    exact h2.symm.trans h1
  have hc_6N0N : (Y 6 N 0 N).2 = g2_2 (g1_2 p2) := by
    have := congrArg Prod.snd (hlat 2 0 0 (Nat.zero_le N) (Nat.zero_le N))
    simpa [gLat3_snd_2] using this
  have hc_7NN0 : (Y 7 N N 0).2 = g2_2 (g1_2 p2) := by
    have h2 : (Y 6 N 0 N).2 = (Y 7 N N 0).2 :=
      congrArg Prod.snd (hray 6 N N (le_refl N) (le_refl N))
    exact h2.symm.trans hc_6N0N
  have hc_7N0N : (Y 7 N 0 N).2 = g1_2 p3 := by
    have := congrArg Prod.snd (hlat 3 0 0 (Nat.zero_le N) (Nat.zero_le N))
    simpa [gLat3_snd_3] using this
  rw [hpair1, hpair2, hpair3, hpair4, hpair5, hpair6,
      hc_00N, hc_20N, hc_4NN0, hc_4N0N, hc_6NN0, hc_6N0N, hc_7NN0, hc_7N0N] at hgamma_zero
  have h1 := corner_orbit_sum p0 p1 p2 p3
    (hv_nz 2 0 (Nat.zero_le N) N 0 (by omega)).1
    (hv_nz 2 0 (Nat.zero_le N) N 0 (by omega)).2
    (hv_nz 3 0 (Nat.zero_le N) N 0 (by omega)).1
  have h01 : (0 : ZMod 2) = 1 := by linear_combination -hgamma_zero + h1
  exact zero_ne_one h01

end MO271972

namespace MO271972

open Finset

/-! # Geometry of `P₀ ⊂ ℝ⁴`, `Q₁₆`-Action, Orbit Separation, and Equivariant Perturbation -/

abbrev R4 := (ℝ × ℝ) × (ℝ × ℝ)
abbrev R3 := ℝ × (ℝ × ℝ)

noncomputable def s2 : ℝ := Real.sqrt 2 / 2

lemma s2_sq : s2 * s2 = 1 / 2 := by
  unfold s2
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

lemma s2_pos : 0 < s2 := by
  unfold s2; positivity

lemma s2_lt_three_quarters : s2 < 3 / 4 := by
  have h1 := s2_sq
  have h2 := s2_pos
  nlinarith

def normSq4 (p : R4) : ℝ :=
  p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

def distSq4 (p q : R4) : ℝ :=
  (p.1.1 - q.1.1) ^ 2 + (p.1.2 - q.1.2) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2

def distInf3 (a b : R3) : ℝ :=
  max |a.1 - b.1| (max |a.2.1 - b.2.1| |a.2.2 - b.2.2|)

lemma distInf3_self (a : R3) : distInf3 a a = 0 := by
  simp [distInf3]

lemma distInf3_nonneg (a b : R3) : 0 ≤ distInf3 a b := by
  unfold distInf3; exact le_trans (abs_nonneg _) (le_max_left _ _)

lemma distInf3_triangle (a b c : R3) : distInf3 a c ≤ distInf3 a b + distInf3 b c := by
  unfold distInf3
  have h1 : |a.1 - c.1| ≤ |a.1 - b.1| + |b.1 - c.1| := by
    simpa [sub_add_sub_cancel] using abs_add_le (a.1 - b.1) (b.1 - c.1)
  have h2 : |a.2.1 - c.2.1| ≤ |a.2.1 - b.2.1| + |b.2.1 - c.2.1| := by
    simpa [sub_add_sub_cancel] using abs_add_le (a.2.1 - b.2.1) (b.2.1 - c.2.1)
  have h3 : |a.2.2 - c.2.2| ≤ |a.2.2 - b.2.2| + |b.2.2 - c.2.2| := by
    simpa [sub_add_sub_cancel] using abs_add_le (a.2.2 - b.2.2) (b.2.2 - c.2.2)
  exact max_le (by linarith [le_max_left |a.1 - b.1| (max |a.2.1 - b.2.1| |a.2.2 - b.2.2|),
                             le_max_left |b.1 - c.1| (max |b.2.1 - c.2.1| |b.2.2 - c.2.2|)])
    (max_le (by linarith [le_trans (le_max_left _ _) (le_max_right |a.1 - b.1| (max |a.2.1 - b.2.1| |a.2.2 - b.2.2|)),
                          le_trans (le_max_left _ _) (le_max_right |b.1 - c.1| (max |b.2.1 - c.2.1| |b.2.2 - c.2.2|))])
            (by linarith [le_trans (le_max_right _ _) (le_max_right |a.1 - b.1| (max |a.2.1 - b.2.1| |a.2.2 - b.2.2|)),
                          le_trans (le_max_right _ _) (le_max_right |b.1 - c.1| (max |b.2.1 - c.2.1| |b.2.2 - c.2.2|))]))

/-! ### The `Q₁₆` group `Fin 8 × Bool` and its actions on `ℝ⁴` and `ℝ³` -/

abbrev Q16 := Fin 8 × Bool

def q1 (p : R4) : R4 := ((-p.2.1, p.2.2), (p.1.1, -p.1.2))

noncomputable def q2 (p : R4) : R4 :=
  ((s2 * (p.1.1 + p.1.2), s2 * (p.1.2 - p.1.1)),
   (s2 * (p.2.1 + p.2.2), s2 * (p.2.2 - p.2.1)))

noncomputable def q2Pow : Fin 8 → R4 → R4
  | 0, p => p
  | 1, p => q2 p
  | 2, ((a, b), (c, d)) => ((b, -a), (d, -c))
  | 3, ((a, b), (c, d)) => ((s2 * (b - a), s2 * (-a - b)), (s2 * (d - c), s2 * (-c - d)))
  | 4, ((a, b), (c, d)) => ((-a, -b), (-c, -d))
  | 5, ((a, b), (c, d)) => ((s2 * (-a - b), s2 * (a - b)), (s2 * (-c - d), s2 * (c - d)))
  | 6, ((a, b), (c, d)) => ((-b, a), (-d, c))
  | 7, ((a, b), (c, d)) => ((s2 * (a - b), s2 * (a + b)), (s2 * (c - d), s2 * (c + d)))

noncomputable def act4 (g : Q16) (p : R4) : R4 :=
  q2Pow g.1 (if g.2 then q1 p else p)

def g2Pow3 : Fin 8 → R3 → R3
  | 0, y => y
  | 1, y => g2_3 y
  | 2, (y0, (y1, y2)) => (y0, (-y1, -y2))
  | 3, (y0, (y1, y2)) => (-y0, (y2, -y1))
  | 4, y => y
  | 5, y => g2_3 y
  | 6, (y0, (y1, y2)) => (y0, (-y1, -y2))
  | 7, (y0, (y1, y2)) => (-y0, (y2, -y1))

def act3 (g : Q16) (y : R3) : R3 :=
  g2Pow3 g.1 (if g.2 then g1_3 y else y)

def qmul (g h : Q16) : Q16 :=
  match g.2, h.2 with
  | false, false => (g.1 + h.1, false)
  | false, true  => (g.1 + h.1, true)
  | true,  false => (g.1 - h.1, true)
  | true,  true  => (g.1 - h.1 + 4, false)

def qinv (g : Q16) : Q16 :=
  match g.2 with
  | false => (-g.1, false)
  | true  => (g.1 + 4, true)

lemma qmul_inv_left (g : Q16) : qmul (qinv g) g = (0, false) := by
  rcases g with ⟨a, b⟩; fin_cases a <;> cases b <;> decide

lemma qmul_inv_right (g : Q16) : qmul g (qinv g) = (0, false) := by
  rcases g with ⟨a, b⟩; fin_cases a <;> cases b <;> decide

lemma act4_id (p : R4) : act4 (0, false) p = p := rfl

lemma act3_id (y : R3) : act3 (0, false) y = y := rfl

lemma q2Pow_step (a : Fin 8) (p : R4) : q2 (q2Pow a p) = q2Pow (a + 1) p := by
  rcases p with ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩
  have hs2 : s2 ^ 2 = 1 / 2 := by rw [sq]; exact s2_sq
  fin_cases a <;> simp [Fin.add_def, q2Pow, q2] <;> (repeat' constructor) <;> (try exact Or.inl trivial) <;> (try trivial) <;> (ring_nf; try rw [hs2]; ring)

lemma q2Pow_add (a b : Fin 8) (p : R4) : q2Pow a (q2Pow b p) = q2Pow (a + b) p := by
  revert b
  induction a using Fin.induction with
  | zero => intro b; simp [q2Pow]
  | succ k ih =>
    intro b
    have hk : k.succ = k.castSucc + 1 := by fin_cases k <;> decide
    rw [hk, ← q2Pow_step k.castSucc (q2Pow b p), ih b, q2Pow_step (k.castSucc + b) p]
    congr 1; abel

lemma q1_q2Pow (b : Fin 8) (p : R4) : q1 (q2Pow b p) = q2Pow (-b) (q1 p) := by
  rcases p with ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩
  fin_cases b <;> simp [Fin.neg_def, q2Pow, q2, q1] <;> (repeat' constructor) <;> (try exact Or.inl trivial) <;> (try trivial) <;> ring

lemma q1_q1 (p : R4) : q1 (q1 p) = q2Pow 4 p := by
  rcases p with ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩
  simp [q1, q2Pow]

lemma act4_mul (g h : Q16) (p : R4) : act4 (qmul g h) p = act4 g (act4 h p) := by
  rcases g with ⟨a, bg⟩; rcases h with ⟨b, bh⟩
  cases bg <;> cases bh
  · simp only [qmul, act4, Bool.false_eq_true, ↓reduceIte, q2Pow_add]
  · simp only [qmul, act4, Bool.false_eq_true, ↓reduceIte, q2Pow_add]
  · simp only [qmul, act4, Bool.false_eq_true, ↓reduceIte, q1_q2Pow, q2Pow_add, sub_eq_add_neg]
  · simp only [qmul, act4, Bool.false_eq_true, ↓reduceIte, q1_q2Pow, q1_q1, q2Pow_add]
    congr 1; abel

lemma g2Pow3_add (a b : Fin 8) (y : R3) : g2Pow3 a (g2Pow3 b y) = g2Pow3 (a + b) y := by
  rcases y with ⟨y0, y1, y2⟩
  fin_cases a <;> fin_cases b <;> simp [Fin.add_def, g2Pow3, g2_3, g2_2]

lemma g1_3_g2Pow3 (b : Fin 8) (y : R3) : g1_3 (g2Pow3 b y) = g2Pow3 (-b) (g1_3 y) := by
  rcases y with ⟨y0, y1, y2⟩
  fin_cases b <;> simp [Fin.neg_def, g2Pow3, g2_3, g2_2, g1_3, g1_2]

lemma g1_3_g1_3 (y : R3) : g1_3 (g1_3 y) = g2Pow3 4 y := by
  rcases y with ⟨y0, y1, y2⟩; simp [g1_3, g1_2, g2Pow3]

lemma act3_mul (g h : Q16) (y : R3) : act3 (qmul g h) y = act3 g (act3 h y) := by
  rcases g with ⟨a, bg⟩; rcases h with ⟨b, bh⟩
  cases bg <;> cases bh
  · simp only [qmul, act3, Bool.false_eq_true, ↓reduceIte, g2Pow3_add]
  · simp only [qmul, act3, Bool.false_eq_true, ↓reduceIte, g2Pow3_add]
  · simp only [qmul, act3, Bool.false_eq_true, ↓reduceIte, g1_3_g2Pow3, g2Pow3_add, sub_eq_add_neg]
  · simp only [qmul, act3, Bool.false_eq_true, ↓reduceIte, g1_3_g2Pow3, g1_3_g1_3, g2Pow3_add]
    congr 1; abel

lemma act4_inv_left (g : Q16) (p : R4) : act4 (qinv g) (act4 g p) = p := by
  rw [← act4_mul, qmul_inv_left, act4_id]

lemma act4_inv_right (g : Q16) (p : R4) : act4 g (act4 (qinv g) p) = p := by
  rw [← act4_mul, qmul_inv_right, act4_id]

lemma act3_inv_left (g : Q16) (y : R3) : act3 (qinv g) (act3 g y) = y := by
  rw [← act3_mul, qmul_inv_left, act3_id]

lemma act3_inv_right (g : Q16) (y : R3) : act3 g (act3 (qinv g) y) = y := by
  rw [← act3_mul, qmul_inv_right, act3_id]

lemma distInf3_act3 (g : Q16) (a b : R3) : distInf3 (act3 g a) (act3 g b) = distInf3 a b := by
  rcases g with ⟨k, bl⟩; rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
  fin_cases k <;> cases bl <;>
    simp only [act3, g2Pow3, g2_3, g2_2, g1_3, g1_2, distInf3, Bool.false_eq_true, ↓reduceIte] <;>
    simp only [neg_sub_neg, abs_sub_comm, max_comm]

lemma act3_nz_iff (g : Q16) (y : R3) :
    ((act3 g y).2.1 ≠ 0 ∧ (act3 g y).2.2 ≠ 0) ↔ (y.2.1 ≠ 0 ∧ y.2.2 ≠ 0) := by
  rcases g with ⟨k, bl⟩; rcases y with ⟨y0, y1, y2⟩
  fin_cases k <;> cases bl <;>
    simp only [act3, g2Pow3, g2_3, g2_2, g1_3, g1_2, Bool.false_eq_true, ↓reduceIte,
      neg_ne_zero, and_comm]

lemma det2_act3_ne_zero_iff (g : Q16) (a b : R3) :
    det2 (act3 g a).2 (act3 g b).2 ≠ 0 ↔ det2 a.2 b.2 ≠ 0 := by
  rcases g with ⟨k, bl⟩; rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
  fin_cases k <;> cases bl <;>
    simp only [act3, g2Pow3, g2_3, g2_2, g1_3, g1_2, Bool.false_eq_true, ↓reduceIte, det2] <;>
    constructor <;> intro h h0 <;> apply h <;> linarith

lemma det3_act3_ne_zero_iff (g : Q16) (a b c : R3) :
    det3 (act3 g a) (act3 g b) (act3 g c) ≠ 0 ↔ det3 a b c ≠ 0 := by
  rcases g with ⟨k, bl⟩; rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩; rcases c with ⟨c0, c1, c2⟩
  fin_cases k <;> cases bl <;>
    simp only [act3, g2Pow3, g2_3, g2_2, g1_3, g1_2, Bool.false_eq_true, ↓reduceIte, det3, det2] <;>
    constructor <;> intro h h0 <;> apply h <;> linarith

/-! ### Orbit Separation for `Q₁₆` on `{p | normSq4 p ≥ 1/2}` -/

lemma distSq4_act4_ge (g : Q16) (hg : g ≠ (0, false)) (p : R4) (hp : 1 / 2 ≤ normSq4 p) :
    1 / 4 ≤ distSq4 (act4 g p) p := by
  rcases g with ⟨k, bl⟩
  rcases p with ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩
  have hs := s2_sq
  have hsp := s2_pos
  have hslt := s2_lt_three_quarters
  have hp' : 1 / 2 ≤ p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p4 ^ 2 := hp
  fin_cases k <;> cases bl
  · exact absurd rfl hg
  all_goals
    simp only [act4, q2Pow, q2, q1, distSq4, Bool.false_eq_true, ↓reduceIte]
    nlinarith [sq_nonneg p1, sq_nonneg p2, sq_nonneg p3, sq_nonneg p4]

lemma act4_injective_of_normSq (p : R4) (hp : 1 / 2 ≤ normSq4 p) {g h : Q16}
    (heq : act4 g p = act4 h p) : g = h := by
  by_contra hne
  have hgh : qmul (qinv h) g ≠ (0, false) := by
    intro h0
    apply hne
    have := congrArg (qmul h) h0
    have hl : qmul h (qmul (qinv h) g) = g := by
      rcases h with ⟨a, bh⟩; rcases g with ⟨b, bg⟩
      fin_cases a <;> fin_cases b <;> cases bh <;> cases bg <;> decide
    have hr : qmul h (0, false) = h := by
      rcases h with ⟨a, bh⟩; fin_cases a <;> cases bh <;> decide
    rw [hl, hr] at this; exact this
  have hfix : act4 (qmul (qinv h) g) p = p := by
    rw [act4_mul, heq, act4_inv_left]
  have hge := distSq4_act4_ge (qmul (qinv h) g) hgh p hp
  rw [hfix] at hge
  have h0 : distSq4 p p = 0 := by simp [distSq4]
  linarith

/-! ### Octagon Vertices and Fundamental Domain `P₀` -/

noncomputable def vOct : Fin 8 → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (s2, s2)
  | 2 => (0, 1)
  | 3 => (-s2, s2)
  | 4 => (-1, 0)
  | 5 => (-s2, -s2)
  | 6 => (0, -1)
  | 7 => (s2, -s2)

noncomputable def ptC (k : Fin 8) (u v w : ℝ) : R4 :=
  (((1 - u) * (vOct 0).1 + u * (vOct 1).1,
    (1 - u) * (vOct 0).2 + u * (vOct 1).2),
   (v * (vOct k).1 + w * (vOct (k + 1)).1,
    v * (vOct k).2 + w * (vOct (k + 1)).2))

noncomputable def pt (N : ℕ) (k : Fin 8) (h i j : ℕ) : R4 :=
  ptC k ((h : ℝ) / N) ((i : ℝ) / N) ((j : ℝ) / N)

lemma ptC_normSq4_ge (k : Fin 8) {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 / 2 ≤ normSq4 (ptC k u v w) := by
  unfold normSq4 ptC vOct
  have hs := s2_sq
  have hsp := s2_pos
  have hprod : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
  nlinarith [sq_nonneg (2 * u - 1),
             sq_nonneg (v * (vOct k).1 + w * (vOct (k + 1)).1),
             sq_nonneg (v * (vOct k).2 + w * (vOct (k + 1)).2)]

lemma ptC_injective (k : Fin 8) {u1 v1 w1 u2 v2 w2 : ℝ}
    (heq : ptC k u1 v1 w1 = ptC k u2 v2 w2) :
    u1 = u2 ∧ v1 = v2 ∧ w1 = w2 := by
  have hsp := s2_pos
  have hs := s2_sq
  unfold ptC at heq
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨⟨_, hz2⟩, ⟨hw1, hw2⟩⟩
  simp only [vOct, mul_zero, zero_add] at hz2
  have hu : u1 = u2 := by nlinarith
  refine ⟨hu, ?_, ?_⟩
  · fin_cases k <;> simp only [Fin.add_def, vOct] at hw1 hw2 <;> nlinarith
  · fin_cases k <;> simp only [Fin.add_def, vOct] at hw1 hw2 <;> nlinarith

lemma ptC_distSq4_bound (k : Fin 8) {u1 v1 w1 u2 v2 w2 d : ℝ} (hd : 0 ≤ d)
    (hu : |u1 - u2| ≤ d) (hv : |v1 - v2| ≤ d) (hw : |w1 - w2| ≤ d) :
    distSq4 (ptC k u1 v1 w1) (ptC k u2 v2 w2) ≤ 10 * d ^ 2 := by
  have hs := s2_sq
  have hsp := s2_pos
  have hslt := s2_lt_three_quarters
  have hu2 : (u1 - u2) ^ 2 ≤ d ^ 2 := by nlinarith [abs_le.mp hu]
  have hv2 : (v1 - v2) ^ 2 ≤ d ^ 2 := by nlinarith [abs_le.mp hv]
  have hw2 : (w1 - w2) ^ 2 ≤ d ^ 2 := by nlinarith [abs_le.mp hw]
  have hvw : |(v1 - v2) * (w1 - w2)| ≤ d ^ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg (v1 - v2), abs_nonneg (w1 - w2)]
  have hvw_le := abs_le.mp hvw
  unfold distSq4 ptC
  fin_cases k <;> simp only [Fin.add_def, vOct] <;> nlinarith

lemma pt_not_same_orbit (N : ℕ) (hN : 10 ≤ N) (k : Fin 8)
    {h1 i1 j1 h2 i2 j2 : ℕ} (hh1 : h1 ≤ N) (hh2 : h2 ≤ N)
    (hdh : |(h1 : ℝ) - h2| ≤ 1) (hdi : |(i1 : ℝ) - i2| ≤ 1) (hdj : |(j1 : ℝ) - j2| ≤ 1)
    (hne : (h1, i1, j1) ≠ (h2, i2, j2)) :
    ∀ g : Q16, act4 g (pt N k h1 i1 j1) ≠ pt N k h2 i2 j2 := by
  intro g heq
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNge : (10 : ℝ) ≤ N := by exact_mod_cast hN
  by_cases hg : g = (0, false)
  · subst hg
    rw [act4_id] at heq
    obtain ⟨hu, hv, hw⟩ := ptC_injective k heq
    have hh : h1 = h2 := by
      have : (h1 : ℝ) = (h2 : ℝ) := by field_simp at hu; linarith
      exact_mod_cast this
    have hi : i1 = i2 := by
      have : (i1 : ℝ) = (i2 : ℝ) := by field_simp at hv; linarith
      exact_mod_cast this
    have hj : j1 = j2 := by
      have : (j1 : ℝ) = (j2 : ℝ) := by field_simp at hw; linarith
      exact_mod_cast this
    exact hne (by rw [hh, hi, hj])
  · have hnorm : 1 / 2 ≤ normSq4 (pt N k h1 i1 j1) :=
      ptC_normSq4_ge k (div_nonneg (Nat.cast_nonneg _) hNpos.le)
        ((div_le_one hNpos).mpr (by exact_mod_cast hh1))
    have hge := distSq4_act4_ge g hg (pt N k h1 i1 j1) hnorm
    rw [heq] at hge
    have hd_nonneg : (0 : ℝ) ≤ 1 / N := by positivity
    have hdu : |(h2 : ℝ) / N - (h1 : ℝ) / N| ≤ 1 / N := by
      rw [← sub_div, abs_div, abs_of_pos hNpos, abs_sub_comm]
      exact div_le_div_of_nonneg_right hdh hNpos.le
    have hdv : |(i2 : ℝ) / N - (i1 : ℝ) / N| ≤ 1 / N := by
      rw [← sub_div, abs_div, abs_of_pos hNpos, abs_sub_comm]
      exact div_le_div_of_nonneg_right hdi hNpos.le
    have hdw : |(j2 : ℝ) / N - (j1 : ℝ) / N| ≤ 1 / N := by
      rw [← sub_div, abs_div, abs_of_pos hNpos, abs_sub_comm]
      exact div_le_div_of_nonneg_right hdj hNpos.le
    have hle := ptC_distSq4_bound k hd_nonneg hdu hdv hdw
    have h10 : 10 * (1 / (N : ℝ)) ^ 2 < 1 / 4 := by
      rw [div_pow, one_pow, mul_one_div]
      rw [div_lt_div_iff₀ (sq_pos_of_pos hNpos) (by norm_num)]
      nlinarith
    unfold pt at hge; linarith

/-! ### Exact Boundary Gluing Equations for `pt N` -/

lemma pt_ray (N : ℕ) (k : Fin 8) (h r : ℕ) :
    pt N k h 0 r = pt N (k + 1) h r 0 := by
  simp [pt, ptC]

lemma pt_cap (N : ℕ) (hN : 0 < N) (k : Fin 8) (i j : ℕ) :
    pt N k 0 i j = act4 (1, false) (pt N (k + 1) N i j) := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs := s2_sq
  unfold pt ptC act4 q2Pow q2
  simp only [Nat.cast_zero, zero_div, div_self hNpos, Bool.false_eq_true, ↓reduceIte]
  have hs2 : s2 ^ 2 = 1 / 2 := by rw [sq]; exact s2_sq
  fin_cases k <;> simp [Fin.add_def, vOct] <;> (repeat' constructor) <;> (try trivial) <;> (ring_nf; try rw [hs2]; ring)

lemma pt_lat (N : ℕ) (hN : 0 < N) (k : Fin 4) (h t : ℕ) (hh : h ≤ N) (ht : t ≤ N) :
    pt N ⟨k.val + 4, by omega⟩ (N - t) h (N - h) =
    act4 (⟨3 - k.val, by omega⟩, true) (pt N ⟨k.val, by omega⟩ h (N - t) t) := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs := s2_sq
  have hsub_t : ((N - t : ℕ) : ℝ) / N = 1 - (t : ℝ) / N := by
    rw [Nat.cast_sub ht, sub_div, div_self hNpos]
  have hsub_h : ((N - h : ℕ) : ℝ) / N = 1 - (h : ℝ) / N := by
    rw [Nat.cast_sub hh, sub_div, div_self hNpos]
  unfold pt
  rw [hsub_t, hsub_h]
  set u := (h : ℝ) / N
  set τ := (t : ℝ) / N
  have hs2 : s2 ^ 2 = 1 / 2 := by rw [sq]; exact s2_sq
  fin_cases k <;> simp [ptC, act4, q2Pow, q2, q1, vOct, Fin.add_def] <;> (repeat' constructor) <;> (try trivial) <;> (ring_nf; try rw [hs2]; ring)

lemma act3_lat (k : Fin 4) (y : R3) :
    act3 (⟨3 - k.val, by omega⟩, true) y = gLat3 k y := by
  rcases y with ⟨y0, y1, y2⟩
  fin_cases k <;> simp [act3, g2Pow3, gLat3, g2_3, g2_2, g1_3, g1_2]

/-! ### Finite Hyperplane Avoidance on Open Boxes in `ℝ³` -/

def dot3 (n y : R3) : ℝ := n.1 * y.1 + n.2.1 * y.2.1 + n.2.2 * y.2.2

def cross3 (u v : R3) : R3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   (u.2.2 * v.1 - u.1 * v.2.2,
    u.1 * v.2.1 - u.2.1 * v.1))

lemma dot3_cross3_eq_det3 (y u v : R3) : dot3 (cross3 u v) y = det3 y u v := by
  unfold dot3 cross3 det3 det2; ring

lemma cross3_ne_zero_of_det2_ne_zero {u v : R3} (h : det2 u.2 v.2 ≠ 0) :
    cross3 u v ≠ (0, (0, 0)) := by
  intro h0
  apply h
  have := congrArg Prod.fst h0
  simpa [cross3, det2] using this

lemma exists_ball_avoid_finset (S : Finset R3) (y1 : R3) (hS : ∀ m ∈ S, dot3 m y1 ≠ 0) :
    ∃ δ1 > 0, ∀ y : R3, distInf3 y y1 < δ1 → ∀ m ∈ S, dot3 m y ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, fun _ _ _ hm => absurd hm (notMem_empty _)⟩
  | @insert m S hm ih =>
    have hS' : ∀ n ∈ S, dot3 n y1 ≠ 0 := fun n hn => hS n (mem_insert_of_mem hn)
    obtain ⟨δS, hδS_pos, hδS⟩ := ih hS'
    have hm_nz : dot3 m y1 ≠ 0 := hS m (mem_insert_self m S)
    set M := |m.1| + |m.2.1| + |m.2.2| + 1
    have hM_pos : 0 < M := by positivity
    set δm := |dot3 m y1| / M
    have hδm_pos : 0 < δm := div_pos (abs_pos.mpr hm_nz) hM_pos
    refine ⟨min δS δm, lt_min hδS_pos hδm_pos, fun y hy n hn => ?_⟩
    rcases mem_insert.mp hn with rfl | hnS
    · intro h0
      have hdiff : |dot3 n y1| ≤ (|n.1| + |n.2.1| + |n.2.2|) * distInf3 y y1 := by
        have heq : dot3 n y1 = n.1 * (y1.1 - y.1) + n.2.1 * (y1.2.1 - y.2.1) + n.2.2 * (y1.2.2 - y.2.2) := by
          unfold dot3 at h0 ⊢; linarith
        rw [heq]
        have h1 : |n.1 * (y1.1 - y.1)| ≤ |n.1| * distInf3 y y1 := by
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
        have h2 : |n.2.1 * (y1.2.1 - y.2.1)| ≤ |n.2.1| * distInf3 y y1 := by
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_right _ _)) (abs_nonneg _)
        have h3 : |n.2.2 * (y1.2.2 - y.2.2)| ≤ |n.2.2| * distInf3 y y1 := by
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _)) (abs_nonneg _)
        calc |n.1 * (y1.1 - y.1) + n.2.1 * (y1.2.1 - y.2.1) + n.2.2 * (y1.2.2 - y.2.2)|
            ≤ |n.1 * (y1.1 - y.1) + n.2.1 * (y1.2.1 - y.2.1)| + |n.2.2 * (y1.2.2 - y.2.2)| := abs_add_le _ _
          _ ≤ |n.1 * (y1.1 - y.1)| + |n.2.1 * (y1.2.1 - y.2.1)| + |n.2.2 * (y1.2.2 - y.2.2)| := by
              linarith [abs_add_le (n.1 * (y1.1 - y.1)) (n.2.1 * (y1.2.1 - y.2.1))]
          _ ≤ (|n.1| + |n.2.1| + |n.2.2|) * distInf3 y y1 := by linarith
      have hy_lt : distInf3 y y1 < δm := lt_of_lt_of_le hy (min_le_right _ _)
      have hmul : (|n.1| + |n.2.1| + |n.2.2|) * distInf3 y y1 < |dot3 n y1| := by
        have hle1 : (|n.1| + |n.2.1| + |n.2.2|) * distInf3 y y1 ≤ M * distInf3 y y1 := by
          have : 0 ≤ distInf3 y y1 := distInf3_nonneg _ _
          nlinarith
        have hlt2 : M * distInf3 y y1 < M * δm := mul_lt_mul_of_pos_left hy_lt hM_pos
        have hMeq : M * δm = |dot3 n y1| := mul_div_cancel₀ _ hM_pos.ne'
        linarith
      linarith
    · exact hδS y (lt_of_lt_of_le hy (min_le_left _ _)) n hnS

lemma exists_avoid_planes (S : Finset R3) (hS : ∀ n ∈ S, n ≠ (0, (0, 0)))
    (y0 : R3) (δ : ℝ) (hδ : 0 < δ) :
    ∃ y : R3, distInf3 y y0 < δ ∧ ∀ n ∈ S, dot3 n y ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨y0, by rw [distInf3_self]; exact hδ, fun _ hm => absurd hm (notMem_empty _)⟩
  | @insert n S hn ih =>
    obtain ⟨y1, hy1_dist, hy1_avoid⟩ := ih (fun m hm => hS m (mem_insert_of_mem hm))
    by_cases hny1 : dot3 n y1 ≠ 0
    · refine ⟨y1, hy1_dist, fun m hm => ?_⟩
      rcases mem_insert.mp hm with rfl | hmS
      · exact hny1
      · exact hy1_avoid m hmS
    · push_neg at hny1
      obtain ⟨δ1, hδ1_pos, hδ1⟩ := exists_ball_avoid_finset S y1 hy1_avoid
      let r := min (δ - distInf3 y1 y0) δ1 / 2
      have hr_pos : 0 < r := by
        have : 0 < min (δ - distInf3 y1 y0) δ1 := lt_min (by linarith) hδ1_pos
        dsimp only [r]; linarith
      have hr_lt_δ1 : r < δ1 := by dsimp only [r]; linarith [min_le_right (δ - distInf3 y1 y0) δ1]
      have hr_lt_rem : r < δ - distInf3 y1 y0 := by dsimp only [r]; linarith [min_le_left (δ - distInf3 y1 y0) δ1]
      have hn_nz : n ≠ (0, (0, 0)) := hS n (mem_insert_self n S)
      have hcoord : n.1 ≠ 0 ∨ n.2.1 ≠ 0 ∨ n.2.2 ≠ 0 := by
        by_contra hc; push_neg at hc
        apply hn_nz; rcases n with ⟨n1, n2, n3⟩; simp_all
      rcases hcoord with h1 | h2 | h3
      · let y : R3 := (y1.1 + r, (y1.2.1, y1.2.2))
        have hdy : distInf3 y y1 = r := by
          simp [y, distInf3, abs_of_pos hr_pos, hr_pos.le]
        refine ⟨y, lt_of_le_of_lt (distInf3_triangle y y1 y0) (by linarith), fun m hm => ?_⟩
        rcases mem_insert.mp hm with rfl | hmS
        · have : dot3 m y = dot3 m y1 + m.1 * r := by unfold dot3; simp [y]; ring
          rw [this, hny1, zero_add]; exact mul_ne_zero h1 hr_pos.ne'
        · exact hδ1 y (by rw [hdy]; exact hr_lt_δ1) m hmS
      · let y : R3 := (y1.1, (y1.2.1 + r, y1.2.2))
        have hdy : distInf3 y y1 = r := by
          simp [y, distInf3, abs_of_pos hr_pos, hr_pos.le]
        refine ⟨y, lt_of_le_of_lt (distInf3_triangle y y1 y0) (by linarith), fun m hm => ?_⟩
        rcases mem_insert.mp hm with rfl | hmS
        · have : dot3 m y = dot3 m y1 + m.2.1 * r := by unfold dot3; simp [y]; ring
          rw [this, hny1, zero_add]; exact mul_ne_zero h2 hr_pos.ne'
        · exact hδ1 y (by rw [hdy]; exact hr_lt_δ1) m hmS
      · let y : R3 := (y1.1, (y1.2.1, y1.2.2 + r))
        have hdy : distInf3 y y1 = r := by
          simp [y, distInf3, abs_of_pos hr_pos, hr_pos.le]
        refine ⟨y, lt_of_le_of_lt (distInf3_triangle y y1 y0) (by linarith), fun m hm => ?_⟩
        rcases mem_insert.mp hm with rfl | hmS
        · have : dot3 m y = dot3 m y1 + m.2.2 * r := by unfold dot3; simp [y]; ring
          rw [this, hny1, zero_add]; exact mul_ne_zero h3 hr_pos.ne'
        · exact hδ1 y (by rw [hdy]; exact hr_lt_δ1) m hmS

/-! ### Inductive `Q₁₆`-Equivariant Generic Perturbation on a Finite Set `V` -/

def SameOrbit (p q : R4) : Prop := ∃ g : Q16, act4 g p = q

lemma sameOrbit_refl (p : R4) : SameOrbit p p := ⟨(0, false), rfl⟩

lemma sameOrbit_symm {p q : R4} (h : SameOrbit p q) : SameOrbit q p := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨qinv g, act4_inv_left g p⟩

lemma sameOrbit_trans {p q r : R4} (h1 : SameOrbit p q) (h2 : SameOrbit q r) : SameOrbit p r := by
  obtain ⟨g, rfl⟩ := h1; obtain ⟨h, rfl⟩ := h2
  exact ⟨qmul h g, act4_mul h g p⟩

theorem exists_equivariant_perturbation (V : Finset R4)
    (hV_norm : ∀ p ∈ V, 1 / 2 ≤ normSq4 p)
    (Φ : R4 → R3)
    (hΦ_equiv : ∀ p ∈ V, ∀ g : Q16, Φ (act4 g p) = act3 g (Φ p))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ f : R4 → R3,
      (∀ p ∈ V, ∀ g : Q16, f (act4 g p) = act3 g (f p)) ∧
      (∀ p ∈ V, distInf3 (f p) (Φ p) < δ) ∧
      (∀ p ∈ V, (f p).2.1 ≠ 0 ∧ (f p).2.2 ≠ 0) ∧
      (∀ p ∈ V, ∀ q ∈ V, ¬SameOrbit p q → det2 (f p).2 (f q).2 ≠ 0) ∧
      (∀ p ∈ V, ∀ q ∈ V, ∀ r ∈ V,
        ¬SameOrbit p q → ¬SameOrbit p r → ¬SameOrbit q r →
        det3 (f p) (f q) (f r) ≠ 0) := by
  classical
  -- Induct on `V` maintaining a `Q16`-invariant closure `Done` containing `V`.
  suffices h : ∀ (W : Finset R4), (∀ p ∈ W, 1 / 2 ≤ normSq4 p) →
      (∀ p ∈ W, ∀ g : Q16, Φ (act4 g p) = act3 g (Φ p)) →
      ∃ (Done : Finset R4) (f : R4 → R3),
        (∀ p ∈ W, p ∈ Done) ∧
        (∀ p ∈ Done, 1 / 2 ≤ normSq4 p) ∧
        (∀ p ∈ Done, ∀ g : Q16, act4 g p ∈ Done) ∧
        (∀ p ∈ Done, ∀ g : Q16, f (act4 g p) = act3 g (f p)) ∧
        (∀ p ∈ Done, distInf3 (f p) (Φ p) < δ) ∧
        (∀ p ∈ Done, (f p).2.1 ≠ 0 ∧ (f p).2.2 ≠ 0) ∧
        (∀ p ∈ Done, ∀ q ∈ Done, ¬SameOrbit p q → det2 (f p).2 (f q).2 ≠ 0) ∧
        (∀ p ∈ Done, ∀ q ∈ Done, ∀ r ∈ Done,
          ¬SameOrbit p q → ¬SameOrbit p r → ¬SameOrbit q r →
          det3 (f p) (f q) (f r) ≠ 0) by
    obtain ⟨Done, f, hsub, _, _, heq, hdist, hnz, hd2, hd3⟩ := h V hV_norm hΦ_equiv
    exact ⟨f, fun p hp => heq p (hsub p hp), fun p hp => hdist p (hsub p hp),
      fun p hp => hnz p (hsub p hp),
      fun p hp q hq hne => hd2 p (hsub p hp) q (hsub q hq) hne,
      fun p hp q hq r hr h1 h2 h3 => hd3 p (hsub p hp) q (hsub q hq) r (hsub r hr) h1 h2 h3⟩
  intro W
  induction W using Finset.induction_on with
  | empty =>
    intro _ _
    exact ⟨∅, Φ, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | @insert x W hxW ih =>
    intro hW_norm hW_equiv
    obtain ⟨Done, f, hsub, hD_norm, hD_inv, hf_eq, hf_dist, hf_nz, hf_d2, hf_d3⟩ :=
      ih (fun p hp => hW_norm p (mem_insert_of_mem hp))
         (fun p hp => hW_equiv p (mem_insert_of_mem hp))
    by_cases hxD : x ∈ Done
    · refine ⟨Done, f, fun p hp => ?_, hD_norm, hD_inv, hf_eq, hf_dist, hf_nz, hf_d2, hf_d3⟩
      rcases mem_insert.mp hp with rfl | hpW
      · exact hxD
      · exact hsub p hpW
    · -- `x ∉ Done`, so `orb x` is disjoint from `Done`!
      have hx_norm : 1 / 2 ≤ normSq4 x := hW_norm x (mem_insert_self x W)
      have horb_disj : ∀ g : Q16, act4 g x ∉ Done := by
        intro g hmem
        have := hD_inv (act4 g x) hmem (qinv g)
        rw [act4_inv_left] at this
        exact hxD this
      -- Collect all nonzero normal vectors to avoid for `y = f' x`:
      let S_axes : Finset R3 := {(0, (1, 0)), (0, (0, 1))}
      let S_d2 : Finset R3 := Done.image (fun p => (0, ((f p).2.2, -(f p).2.1)))
      let S_d3 : Finset R3 :=
        ((Done ×ˢ Done).filter (fun pq => ¬SameOrbit pq.1 pq.2)).image
          (fun pq => cross3 (f pq.1) (f pq.2))
      let S : Finset R3 := S_axes ∪ (S_d2 ∪ S_d3)
      have hS_nz : ∀ n ∈ S, n ≠ (0, (0, 0)) := by
        intro n hn
        simp only [S, S_axes, S_d2, S_d3, mem_union, mem_insert, mem_singleton, mem_image,
          mem_filter, mem_product] at hn
        rcases hn with (rfl | rfl) | ⟨p, hp, rfl⟩ | ⟨⟨p, q⟩, ⟨⟨hp, hq⟩, hne⟩, rfl⟩
        · intro h0; norm_num at h0
        · intro h0; norm_num at h0
        · intro h0
          have h1 := congrArg (fun t : R3 => t.2.1) h0
          exact (hf_nz p hp).2 h1
        · exact cross3_ne_zero_of_det2_ne_zero (hf_d2 p hp q hq hne)
      obtain ⟨y, hy_dist, hy_avoid⟩ := exists_avoid_planes S hS_nz (Φ x) δ hδ
      have hy_nz : y.2.1 ≠ 0 ∧ y.2.2 ≠ 0 := by
        constructor
        · have := hy_avoid (0, (1, 0)) (by simp [S, S_axes])
          simpa [dot3] using this
        · have := hy_avoid (0, (0, 1)) (by simp [S, S_axes])
          simpa [dot3] using this
      have hy_d2 : ∀ p ∈ Done, det2 y.2 (f p).2 ≠ 0 := by
        intro p hp
        have := hy_avoid (0, ((f p).2.2, -(f p).2.1))
          (mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨p, hp, rfl⟩)))
        have heq : dot3 (0, ((f p).2.2, -(f p).2.1)) y = det2 y.2 (f p).2 := by
          unfold dot3 det2; ring
        rwa [heq] at this
      have hy_d3 : ∀ p ∈ Done, ∀ q ∈ Done, ¬SameOrbit p q → det3 y (f p) (f q) ≠ 0 := by
        intro p hp q hq hne
        have := hy_avoid (cross3 (f p) (f q))
          (mem_union_right _ (mem_union_right _ (mem_image.mpr
            ⟨(p, q), mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, hne⟩, rfl⟩)))
        rwa [dot3_cross3_eq_det3] at this
      -- Define `Done' = Done ∪ orb x` and `f'` extending `f` on `orb x`.
      let orbX : Finset R4 := univ.image (fun g : Q16 => act4 g x)
      let Done' : Finset R4 := Done ∪ orbX
      let f' : R4 → R3 := fun z =>
        if h : ∃ g : Q16, act4 g x = z then act3 h.choose y else f z
      have hf'_orb : ∀ g : Q16, f' (act4 g x) = act3 g y := by
        intro g
        have hex : ∃ g' : Q16, act4 g' x = act4 g x := ⟨g, rfl⟩
        simp only [f', hex, ↓reduceDIte]
        have heq := act4_injective_of_normSq x hx_norm hex.choose_spec
        rw [heq]
      have hf'_old : ∀ p ∈ Done, f' p = f p := by
        intro p hp
        have hnot : ¬∃ g : Q16, act4 g x = p := by
          rintro ⟨g, rfl⟩; exact horb_disj g hp
        simp only [f', hnot, ↓reduceDIte]
      have hact4_norm : ∀ g : Q16, normSq4 (act4 g x) = normSq4 x := by
        intro g
        rcases g with ⟨k, bl⟩; rcases x with ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩
        have hs := s2_sq
        fin_cases k <;> cases bl <;>
          simp only [act4, q2Pow, q2, q1, normSq4, Bool.false_eq_true, ↓reduceIte] <;> nlinarith
      refine ⟨Done', f', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases mem_insert.mp hp with rfl | hpW
        · exact mem_union_right _ (mem_image.mpr ⟨(0, false), mem_univ _, rfl⟩)
        · exact mem_union_left _ (hsub p hpW)
      · intro p hp
        rcases mem_union.mp hp with hpD | hpO
        · exact hD_norm p hpD
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rw [hact4_norm g]; exact hx_norm
      · intro p hp g
        rcases mem_union.mp hp with hpD | hpO
        · exact mem_union_left _ (hD_inv p hpD g)
        · rcases mem_image.mp hpO with ⟨h, _, rfl⟩
          rw [← act4_mul]
          exact mem_union_right _ (mem_image.mpr ⟨qmul g h, mem_univ _, rfl⟩)
      · intro p hp g
        rcases mem_union.mp hp with hpD | hpO
        · rw [hf'_old (act4 g p) (hD_inv p hpD g), hf'_old p hpD, hf_eq p hpD g]
        · rcases mem_image.mp hpO with ⟨h, _, rfl⟩
          rw [← act4_mul, hf'_orb, hf'_orb, act3_mul]
      · intro p hp
        rcases mem_union.mp hp with hpD | hpO
        · rw [hf'_old p hpD]; exact hf_dist p hpD
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rw [hf'_orb g, hW_equiv x (mem_insert_self x W) g, distInf3_act3]
          exact hy_dist
      · intro p hp
        rcases mem_union.mp hp with hpD | hpO
        · rw [hf'_old p hpD]; exact hf_nz p hpD
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rw [hf'_orb g, act3_nz_iff]; exact hy_nz
      · intro p hp q hq hne
        rcases mem_union.mp hp with hpD | hpO <;> rcases mem_union.mp hq with hqD | hqO
        · rw [hf'_old p hpD, hf'_old q hqD]; exact hf_d2 p hpD q hqD hne
        · rcases mem_image.mp hqO with ⟨g, _, rfl⟩
          rw [hf'_old p hpD, hf'_orb g]
          have h1 : det2 (f p).2 (act3 g y).2 ≠ 0 ↔
              det2 (act3 (qinv g) (f p)).2 (act3 (qinv g) (act3 g y)).2 ≠ 0 :=
            (det2_act3_ne_zero_iff (qinv g) (f p) (act3 g y)).symm
          rw [h1, act3_inv_left, ← hf_eq p hpD (qinv g)]
          rw [det2_swap]
          exact neg_ne_zero.mpr (hy_d2 (act4 (qinv g) p) (hD_inv p hpD (qinv g)))
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rw [hf'_orb g, hf'_old q hqD]
          have h1 : det2 (act3 g y).2 (f q).2 ≠ 0 ↔
              det2 (act3 (qinv g) (act3 g y)).2 (act3 (qinv g) (f q)).2 ≠ 0 :=
            (det2_act3_ne_zero_iff (qinv g) (act3 g y) (f q)).symm
          rw [h1, act3_inv_left, ← hf_eq q hqD (qinv g)]
          exact hy_d2 (act4 (qinv g) q) (hD_inv q hqD (qinv g))
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rcases mem_image.mp hqO with ⟨h, _, rfl⟩
          exact absurd (sameOrbit_trans (sameOrbit_symm ⟨g, rfl⟩) ⟨h, rfl⟩) hne
      · intro p hp q hq r hr hpq hpr hqr
        rcases mem_union.mp hp with hpD | hpO <;>
        rcases mem_union.mp hq with hqD | hqO <;>
        rcases mem_union.mp hr with hrD | hrO
        · rw [hf'_old p hpD, hf'_old q hqD, hf'_old r hrD]
          exact hf_d3 p hpD q hqD r hrD hpq hpr hqr
        · rcases mem_image.mp hrO with ⟨g, _, rfl⟩
          rw [hf'_old p hpD, hf'_old q hqD, hf'_orb g]
          rw [← det3_act3_ne_zero_iff (qinv g), act3_inv_left,
              ← hf_eq p hpD (qinv g), ← hf_eq q hqD (qinv g)]
          have heq : det3 (f (act4 (qinv g) p)) (f (act4 (qinv g) q)) y =
              det3 y (f (act4 (qinv g) p)) (f (act4 (qinv g) q)) := by
            unfold det3 det2; ring
          rw [heq]
          exact hy_d3 _ (hD_inv p hpD (qinv g)) _ (hD_inv q hqD (qinv g))
            (fun hs => hpq (sameOrbit_trans ⟨qinv g, rfl⟩ (sameOrbit_trans hs (sameOrbit_symm ⟨qinv g, rfl⟩))))
        · rcases mem_image.mp hqO with ⟨g, _, rfl⟩
          rw [hf'_old p hpD, hf'_orb g, hf'_old r hrD]
          rw [← det3_act3_ne_zero_iff (qinv g), act3_inv_left,
              ← hf_eq p hpD (qinv g), ← hf_eq r hrD (qinv g)]
          have heq : det3 (f (act4 (qinv g) p)) y (f (act4 (qinv g) r)) =
              -det3 y (f (act4 (qinv g) p)) (f (act4 (qinv g) r)) := by
            unfold det3 det2; ring
          rw [heq]
          exact neg_ne_zero.mpr (hy_d3 _ (hD_inv p hpD (qinv g)) _ (hD_inv r hrD (qinv g))
            (fun hs => hpr (sameOrbit_trans ⟨qinv g, rfl⟩ (sameOrbit_trans hs (sameOrbit_symm ⟨qinv g, rfl⟩)))))
        · rcases mem_image.mp hqO with ⟨g, _, rfl⟩
          rcases mem_image.mp hrO with ⟨h, _, rfl⟩
          exact absurd (sameOrbit_trans (sameOrbit_symm ⟨g, rfl⟩) ⟨h, rfl⟩) hqr
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rw [hf'_orb g, hf'_old q hqD, hf'_old r hrD]
          rw [← det3_act3_ne_zero_iff (qinv g), act3_inv_left,
              ← hf_eq q hqD (qinv g), ← hf_eq r hrD (qinv g)]
          exact hy_d3 _ (hD_inv q hqD (qinv g)) _ (hD_inv r hrD (qinv g))
            (fun hs => hqr (sameOrbit_trans ⟨qinv g, rfl⟩ (sameOrbit_trans hs (sameOrbit_symm ⟨qinv g, rfl⟩))))
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rcases mem_image.mp hrO with ⟨h, _, rfl⟩
          exact absurd (sameOrbit_trans (sameOrbit_symm ⟨g, rfl⟩) ⟨h, rfl⟩) hpr
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rcases mem_image.mp hqO with ⟨h, _, rfl⟩
          exact absurd (sameOrbit_trans (sameOrbit_symm ⟨g, rfl⟩) ⟨h, rfl⟩) hpq
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rcases mem_image.mp hqO with ⟨h, _, rfl⟩
          exact absurd (sameOrbit_trans (sameOrbit_symm ⟨g, rfl⟩) ⟨h, rfl⟩) hpq

end MO271972

namespace MO271972

open Finset Matrix

/-! # Quaternion Cover `ℝ⁴ \ {0} → SO(3)`, Continuity/Compactness, and Proof of `H1` -/

/-- The quadratic quaternion-to-`SO(3)` covering map on `ℝ⁴ \ {0}`. -/
noncomputable def quatToSO3 (p : R4) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := p.1.1; let b := p.1.2; let c := p.2.1; let d := p.2.2
  let r := normSq4 p
  Matrix.of ![
    ![(a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / r, 2 * (b * c - a * d) / r, 2 * (b * d + a * c) / r],
    ![2 * (b * c + a * d) / r, (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / r, 2 * (c * d - a * b) / r],
    ![2 * (b * d - a * c) / r, 2 * (c * d + a * b) / r, (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / r]
  ]

lemma quatToSO3_mem_SO3 (p : R4) (hp : normSq4 p ≠ 0) :
    quatToSO3 p ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have hr : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≠ 0 := hp
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quatToSO3, normSq4, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;>
      field_simp [hr] <;> ring
  · rw [Matrix.det_fin_three]
    simp [quatToSO3, normSq4]
    field_simp [hr]
    ring

lemma quatToSO3_q1 (p : R4) :
    quatToSO3 (q1 p) = Matrix.of ![-(quatToSO3 p) 0, (quatToSO3 p) 1, -(quatToSO3 p) 2] := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatToSO3, q1, normSq4] <;> ring

lemma quatToSO3_q2 (p : R4) :
    quatToSO3 (q2 p) = Matrix.of ![(quatToSO3 p) 0, (quatToSO3 p) 2, -(quatToSO3 p) 1] := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have hs2 : s2 ^ 2 = 1 / 2 := by rw [sq]; exact s2_sq
  have hnorm : normSq4 (q2 ((a, b), (c, d))) = normSq4 ((a, b), (c, d)) := by
    simp only [q2, normSq4]
    ring_nf; rw [hs2]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [quatToSO3]; rw [hnorm]; simp [q2]; ring_nf; rw [hs2]; ring)

lemma quatToSO3_continuousOn :
    ContinuousOn quatToSO3 {p : R4 | normSq4 p ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro i j
  change Continuous ({p : R4 | normSq4 p ≠ 0}.domRestrict (fun p => quatToSO3 p i j))
  rw [← continuousOn_iff_continuous_domRestrict]
  have hnorm_cont : Continuous normSq4 := by unfold normSq4; fun_prop
  fin_cases i <;> fin_cases j <;>
    (simp only [quatToSO3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Fin.zero_eta, Fin.mk_one];
     exact Continuous.continuousOn (by fun_prop) |>.div hnorm_cont.continuousOn (fun p hp => hp))

/-- Coordinate change `ℝ³ → ℝ × (ℝ × ℝ)` diagonalizing the `D₄`-action. -/
def coordY (v : Fin 3 → ℝ) : R3 := (v 0, (v 1 + v 2, v 1 - v 2))

lemma coordY_continuous : Continuous coordY := by
  unfold coordY; fun_prop

lemma coordY_eq_zero_iff (v : Fin 3 → ℝ) : coordY v = (0, (0, 0)) ↔ v = 0 := by
  constructor
  · intro h
    unfold coordY at h
    simp only [Prod.mk.injEq] at h
    funext i; fin_cases i <;> simp <;> linarith [h.1, h.2.1, h.2.2]
  · intro h; subst h; simp [coordY]

lemma coordY_g1 (v : Fin 3 → ℝ) :
    coordY ![v 0, -v 2, -v 1] = g1_3 (coordY v) := by
  simp [coordY, g1_3, g1_2]
  ring

lemma coordY_g2 (v : Fin 3 → ℝ) :
    coordY ![-v 0, v 2, -v 1] = g2_3 (coordY v) := by
  simp [coordY, g2_3, g2_2]
  constructor <;> ring

/-! ### Compact Parameter Domain `K3 ⊂ ℝ × (ℝ × ℝ)` for Each Sector of `P₀` -/

def K3 : Set R3 :=
  {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 ∧ x.2.1 + x.2.2 ≤ 1}

lemma isCompact_K3 : IsCompact K3 := by
  let B : Set R3 :=
    Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : K3 ⊆ B := by
    intro x hx
    rcases hx with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, by linarith⟩, ⟨h4, by linarith⟩⟩
  have hclosed : IsClosed K3 := by
    have h1 : IsClosed {x : R3 | 0 ≤ x.1} := isClosed_le continuous_const (by fun_prop)
    have h2 : IsClosed {x : R3 | x.1 ≤ 1} := isClosed_le (by fun_prop) continuous_const
    have h3 : IsClosed {x : R3 | 0 ≤ x.2.1} := isClosed_le continuous_const (by fun_prop)
    have h4 : IsClosed {x : R3 | 0 ≤ x.2.2} := isClosed_le continuous_const (by fun_prop)
    have h5 : IsClosed {x : R3 | x.2.1 + x.2.2 ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  exact hB.of_isClosed_subset hclosed hsub

lemma K3_nonempty : K3.Nonempty :=
  ⟨(0, (0, 0)), by norm_num [K3]⟩

lemma ptC_sector_continuous (k : Fin 8) :
    Continuous (fun x : R3 => ptC k x.1 x.2.1 x.2.2) := by
  unfold ptC; fun_prop

lemma dist_eq_distInf3 (a b : R3) : dist a b = distInf3 a b := by
  simp only [Prod.dist_eq, Real.dist_eq, distInf3]

/-! ### Helper: Strictly Signed Coordinate Prevents `0 ∈ conv(a, b, c, d)` -/

lemma conv4_pos_ne_zero {a b c d la lb lc ld : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hla : 0 ≤ la) (hlb : 0 ≤ lb) (hlc : 0 ≤ lc) (hld : 0 ≤ ld)
    (hsum : la + lb + lc + ld = 1) :
    la * a + lb * b + lc * c + ld * d ≠ 0 := by
  let m := min (min a b) (min c d)
  have hm_pos : 0 < m := lt_min (lt_min ha hb) (lt_min hc hd)
  have hma : m ≤ a := le_trans (min_le_left _ _) (min_le_left _ _)
  have hmb : m ≤ b := le_trans (min_le_left _ _) (min_le_right _ _)
  have hmc : m ≤ c := le_trans (min_le_right _ _) (min_le_left _ _)
  have hmd : m ≤ d := le_trans (min_le_right _ _) (min_le_right _ _)
  have hge : m ≤ la * a + lb * b + lc * c + ld * d := by nlinarith
  linarith

lemma not_zero_in_conv4 {a b c d : R3} {y0 : R3} {ε : ℝ}
    (h0 : ε ≤ distInf3 y0 (0, (0, 0)))
    (ha : distInf3 a y0 < ε) (hb : distInf3 b y0 < ε)
    (hc : distInf3 c y0 < ε) (hd : distInf3 d y0 < ε) :
    ¬∃ la lb lc ld : ℝ, 0 ≤ la ∧ 0 ≤ lb ∧ 0 ≤ lc ∧ 0 ≤ ld ∧
      la + lb + lc + ld = 1 ∧
      la * a.1 + lb * b.1 + lc * c.1 + ld * d.1 = 0 ∧
      la * a.2.1 + lb * b.2.1 + lc * c.2.1 + ld * d.2.1 = 0 ∧
      la * a.2.2 + lb * b.2.2 + lc * c.2.2 + ld * d.2.2 = 0 := by
  rintro ⟨la, lb, lc, ld, hla, hlb, hlc, hld, hsum, hx1, hx2, hx3⟩
  have hmax : ε ≤ |y0.1| ∨ ε ≤ |y0.2.1| ∨ ε ≤ |y0.2.2| := by
    unfold distInf3 at h0; simp only [sub_zero] at h0
    rcases le_max_iff.mp h0 with h | h
    · exact Or.inl h
    · rcases le_max_iff.mp h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  have h1 : ∀ z : R3, distInf3 z y0 < ε → |z.1 - y0.1| < ε := fun z hz =>
    lt_of_le_of_lt (le_max_left _ _) hz
  have h2 : ∀ z : R3, distInf3 z y0 < ε → |z.2.1 - y0.2.1| < ε := fun z hz =>
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hz
  have h3 : ∀ z : R3, distInf3 z y0 < ε → |z.2.2 - y0.2.2| < ε := fun z hz =>
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hz
  rcases hmax with hm | hm | hm
  · have ha1 := abs_lt.mp (h1 a ha); have hb1 := abs_lt.mp (h1 b hb)
    have hc1 := abs_lt.mp (h1 c hc); have hd1 := abs_lt.mp (h1 d hd)
    rcases le_or_gt 0 y0.1 with hy | hy
    · rw [abs_of_nonneg hy] at hm
      exact conv4_pos_ne_zero (by linarith) (by linarith) (by linarith) (by linarith) hla hlb hlc hld hsum hx1
    · rw [abs_of_neg hy] at hm
      exact conv4_pos_ne_zero (a := -a.1) (b := -b.1) (c := -c.1) (d := -d.1)
        (by linarith) (by linarith) (by linarith) (by linarith) hla hlb hlc hld hsum (by linarith)
  · have ha2 := abs_lt.mp (h2 a ha); have hb2 := abs_lt.mp (h2 b hb)
    have hc2 := abs_lt.mp (h2 c hc); have hd2 := abs_lt.mp (h2 d hd)
    rcases le_or_gt 0 y0.2.1 with hy | hy
    · rw [abs_of_nonneg hy] at hm
      exact conv4_pos_ne_zero (by linarith) (by linarith) (by linarith) (by linarith) hla hlb hlc hld hsum hx2
    · rw [abs_of_neg hy] at hm
      exact conv4_pos_ne_zero (a := -a.2.1) (b := -b.2.1) (c := -c.2.1) (d := -d.2.1)
        (by linarith) (by linarith) (by linarith) (by linarith) hla hlb hlc hld hsum (by linarith)
  · have ha3 := abs_lt.mp (h3 a ha); have hb3 := abs_lt.mp (h3 b hb)
    have hc3 := abs_lt.mp (h3 c hc); have hd3 := abs_lt.mp (h3 d hd)
    rcases le_or_gt 0 y0.2.2 with hy | hy
    · rw [abs_of_nonneg hy] at hm
      exact conv4_pos_ne_zero (by linarith) (by linarith) (by linarith) (by linarith) hla hlb hlc hld hsum hx3
    · rw [abs_of_neg hy] at hm
      exact conv4_pos_ne_zero (a := -a.2.2) (b := -b.2.2) (c := -c.2.2) (d := -d.2.2)
        (by linarith) (by linarith) (by linarith) (by linarith) hla hlb hlc hld hsum (by linarith)

/-! ### Main Theorem `H1` -/

set_option maxHeartbeats 1000000 in
theorem main_H1 :
    ∀ F : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ),
      ContinuousOn F (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) →
      (∀ U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        F (Matrix.of ![-U 0, U 1, -U 2]) = ![F U 0, -F U 2, -F U 1]) →
      (∀ U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        F (Matrix.of ![U 0, U 2, -U 1]) = ![-F U 0, F U 2, -F U 1]) →
      ∃ U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, F U = 0 := by
  intro F hF_cont hF_g1 hF_g2
  by_contra hno_zero
  push Not at hno_zero
  -- Define pulled-back map `Φ : R4 → R3` and per-sector `Ψ : Fin 8 → R3 → R3`.
  let Φ : R4 → R3 := fun p => coordY (F (quatToSO3 p))
  let Ψ : Fin 8 → R3 → R3 := fun k x => Φ (ptC k x.1 x.2.1 x.2.2)
  -- Equivariance of `Φ` under `Q16` on `{p | normSq4 p ≠ 0}`:
  have hΦ_q1 : ∀ p : R4, normSq4 p ≠ 0 → Φ (q1 p) = g1_3 (Φ p) := by
    intro p hp
    dsimp only [Φ]
    rw [quatToSO3_q1, hF_g1 _ (quatToSO3_mem_SO3 p hp), coordY_g1]
  have hΦ_q2 : ∀ p : R4, normSq4 p ≠ 0 → Φ (q2 p) = g2_3 (Φ p) := by
    intro p hp
    dsimp only [Φ]
    rw [quatToSO3_q2, hF_g2 _ (quatToSO3_mem_SO3 p hp), coordY_g2]
  have hnorm_q2Pow : ∀ (a : Fin 8) (p : R4), normSq4 (q2Pow a p) = normSq4 p := by
    intro a p
    rcases p with ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩
    have hs2 : s2 ^ 2 = 1 / 2 := by rw [sq]; exact s2_sq
    fin_cases a <;> simp only [q2Pow, q2, normSq4] <;> ring_nf <;> (try rw [hs2]) <;> ring
  have hΦ_q2Pow : ∀ (a : Fin 8) (p : R4), normSq4 p ≠ 0 → Φ (q2Pow a p) = g2Pow3 a (Φ p) := by
    intro a
    induction a using Fin.induction with
    | zero => intro p _; rfl
    | succ k ih =>
      intro p hp
      have hk : k.succ = k.castSucc + 1 := by fin_cases k <;> decide
      rw [hk, ← q2Pow_step, hΦ_q2 _ (by rw [hnorm_q2Pow]; exact hp), ih p hp]
      have hstep : ∀ (m : Fin 8) (y : R3), g2_3 (g2Pow3 m y) = g2Pow3 (m + 1) y := by
        intro m y
        simpa [g2Pow3] using g2Pow3_add 1 m y |>.trans (by congr 1; abel)
      exact hstep k.castSucc (Φ p)
  have hΦ_equiv : ∀ p : R4, normSq4 p ≠ 0 → ∀ g : Q16, Φ (act4 g p) = act3 g (Φ p) := by
    intro p hp g
    rcases g with ⟨a, b⟩
    cases b
    · simp only [act4, act3, Bool.false_eq_true, ↓reduceIte]
      exact hΦ_q2Pow a p hp
    · simp only [act4, act3, ↓reduceIte]
      have hnorm_q1 : normSq4 (q1 p) = normSq4 p := by
        rcases p with ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩; simp [q1, normSq4]; ring
      rw [hΦ_q2Pow a (q1 p) (by rw [hnorm_q1]; exact hp), hΦ_q1 p hp]
  -- Continuity of `Ψ k` on compact `K3` for each `k : Fin 8`:
  have hK3_norm : ∀ (k : Fin 8), ∀ x ∈ K3, 1 / 2 ≤ normSq4 (ptC k x.1 x.2.1 x.2.2) :=
    fun k x hx => ptC_normSq4_ge k hx.1 hx.2.1
  have hΨ_cont : ∀ k : Fin 8, ContinuousOn (Ψ k) K3 := by
    intro k
    have hpt_maps : Set.MapsTo (fun x : R3 => ptC k x.1 x.2.1 x.2.2) K3
        {p : R4 | normSq4 p ≠ 0} := fun x hx => ne_of_gt (by linarith [hK3_norm k x hx])
    have hq_cont : ContinuousOn (fun x : R3 => quatToSO3 (ptC k x.1 x.2.1 x.2.2)) K3 :=
      quatToSO3_continuousOn.comp (ptC_sector_continuous k).continuousOn hpt_maps
    have hq_maps : Set.MapsTo (fun x : R3 => quatToSO3 (ptC k x.1 x.2.1 x.2.2)) K3
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) :=
      fun x hx => quatToSO3_mem_SO3 _ (hpt_maps hx)
    exact coordY_continuous.continuousOn.comp (hF_cont.comp hq_cont hq_maps) (Set.mapsTo_univ _ _)
  -- Minimum `ε > 0` of `dist (Ψ k x) 0` over all `k : Fin 8` and `x ∈ K3`:
  have hsec_min : ∀ k : Fin 8, ∃ εk > 0, ∀ x ∈ K3, εk ≤ distInf3 (Ψ k x) (0, (0, 0)) := by
    intro k
    have hnorm_cont : ContinuousOn (fun x : R3 => dist (Ψ k x) (0, (0, 0))) K3 :=
      (continuous_id.dist continuous_const).continuousOn.comp (hΨ_cont k) (Set.mapsTo_univ _ _)
    obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_K3.exists_isMinOn K3_nonempty hnorm_cont
    refine ⟨dist (Ψ k xmin) (0, (0, 0)), ?_, fun x hx => ?_⟩
    · rw [gt_iff_lt, dist_pos]
      intro h0
      have hF0 := (coordY_eq_zero_iff _).mp h0
      exact hno_zero _ (quatToSO3_mem_SO3 _ (ne_of_gt (by linarith [hK3_norm k xmin hxmin_mem]))) hF0
    · rw [← dist_eq_distInf3]; exact hxmin hx
  choose εk hεk_pos hεk_ge using hsec_min
  let ε : ℝ := (univ : Finset (Fin 8)).inf' ⟨0, mem_univ 0⟩ εk
  have hε_pos : 0 < ε := (lt_inf'_iff _).mpr (fun k _ => hεk_pos k)
  have hΨ_ge : ∀ (k : Fin 8), ∀ x ∈ K3, ε ≤ distInf3 (Ψ k x) (0, (0, 0)) :=
    fun k x hx => le_trans (inf'_le εk (mem_univ k)) (hεk_ge k x hx)
  -- Uniform continuity of `Ψ k` on `K3` for each `k : Fin 8` gives a common `δ > 0`:
  have hsec_uc : ∀ k : Fin 8, ∃ δk > 0,
      ∀ x ∈ K3, ∀ y ∈ K3, dist x y < δk → distInf3 (Ψ k x) (Ψ k y) < ε / 4 := by
    intro k
    have huc := isCompact_K3.uniformContinuousOn_of_continuous (hΨ_cont k)
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δk, hδk_pos, hδk⟩ := huc (ε / 4) (by linarith)
    exact ⟨δk, hδk_pos, fun x hx y hy hxy => by rw [← dist_eq_distInf3]; exact hδk x hx y hy hxy⟩
  choose δk hδk_pos hδk using hsec_uc
  let δ : ℝ := (univ : Finset (Fin 8)).inf' ⟨0, mem_univ 0⟩ δk
  have hδ_pos : 0 < δ := (lt_inf'_iff _).mpr (fun k _ => hδk_pos k)
  have hδ : ∀ (k : Fin 8), ∀ x ∈ K3, ∀ y ∈ K3, dist x y < δ → distInf3 (Ψ k x) (Ψ k y) < ε / 4 :=
    fun k x hx y hy hxy => hδk k x hx y hy (lt_of_lt_of_le hxy (inf'_le δk (mem_univ k)))
  -- Pick `N ≥ 10` with `1 / N < δ`:
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 10 (1 / δ))
  have hN10 : 10 ≤ N := by
    have : (10 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast this.le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hinv_lt_δ : 1 / (N : ℝ) < δ := by
    have h1 : 1 / δ < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    rw [div_lt_iff₀ hNpos]
    have h2 := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  -- Collect all grid points into a `Finset R4`:
  let idxSet : Finset (Fin 8 × ℕ × ℕ × ℕ) :=
    (univ : Finset (Fin 8)) ×ˢ (range (N + 1) ×ˢ (range (N + 1) ×ˢ range (N + 1)))
  let V : Finset R4 := idxSet.image (fun idx => pt N idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)
  have hpt_mem_V : ∀ k : Fin 8, ∀ h ≤ N, ∀ i ≤ N, ∀ j ≤ N, pt N k h i j ∈ V := by
    intro k h hh i hi j hj
    refine mem_image.mpr ⟨(k, h, i, j), ?_, rfl⟩
    simp only [idxSet, mem_product, mem_univ, mem_range, true_and]
    exact ⟨by omega, by omega, by omega⟩
  have hV_norm : ∀ p ∈ V, 1 / 2 ≤ normSq4 p := by
    intro p hp
    rcases mem_image.mp hp with ⟨⟨k, h, i, j⟩, hidx, rfl⟩
    simp only [idxSet, mem_product, mem_univ, mem_range, true_and] at hidx
    exact ptC_normSq4_ge k (div_nonneg (Nat.cast_nonneg _) hNpos.le)
      ((div_le_one hNpos).mpr (by exact_mod_cast (by omega : h ≤ N)))
  have hΦ_equiv_V : ∀ p ∈ V, ∀ g : Q16, Φ (act4 g p) = act3 g (Φ p) :=
    fun p hp g => hΦ_equiv p (ne_of_gt (by linarith [hV_norm p hp])) g
  -- Apply equivariant generic perturbation with bound `ε / 4`:
  obtain ⟨f, hf_eq, hf_dist, hf_nz, hf_d2, hf_d3⟩ :=
    exists_equivariant_perturbation V hV_norm Φ hΦ_equiv_V (ε / 4) (by linarith)
  let Y : Fin 8 → ℕ → ℕ → ℕ → R3 := fun k h i j => f (pt N k h i j)
  -- Helper: any grid point `(h, i, j)` with `h ≤ N, i + j ≤ N` lies in `K3`.
  have hgrid_K3 : ∀ h ≤ N, ∀ i j, i + j ≤ N →
      ((((h : ℝ) / N, ((i : ℝ) / N, (j : ℝ) / N))) : R3) ∈ K3 := by
    intro h hh i j hij
    refine ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
            (div_le_one hNpos).mpr (by exact_mod_cast hh),
            div_nonneg (Nat.cast_nonneg _) hNpos.le,
            div_nonneg (Nat.cast_nonneg _) hNpos.le, ?_⟩
    rw [← add_div, div_le_one hNpos]
    exact_mod_cast hij
  -- Helper: any two grid points in the same cell have `distInf3 (Φ p1) (Φ p2) < ε / 4`.
  have hcell_Φ : ∀ k : Fin 8, ∀ h1 i1 j1 h2 i2 j2 : ℕ,
      h1 ≤ N → i1 + j1 ≤ N → h2 ≤ N → i2 + j2 ≤ N →
      |(h1 : ℝ) - h2| ≤ 1 → |(i1 : ℝ) - i2| ≤ 1 → |(j1 : ℝ) - j2| ≤ 1 →
      distInf3 (Φ (pt N k h1 i1 j1)) (Φ (pt N k h2 i2 j2)) < ε / 4 := by
    intro k h1 i1 j1 h2 i2 j2 hh1 hij1 hh2 hij2 hdh hdi hdj
    let x1 : R3 := ((h1 : ℝ) / N, ((i1 : ℝ) / N, (j1 : ℝ) / N))
    let x2 : R3 := ((h2 : ℝ) / N, ((i2 : ℝ) / N, (j2 : ℝ) / N))
    have hdist_x : dist x1 x2 < δ := by
      have hd1 : |(h1 : ℝ) / N - (h2 : ℝ) / N| ≤ 1 / N := by
        rw [← sub_div, abs_div, abs_of_pos hNpos]
        exact div_le_div_of_nonneg_right hdh hNpos.le
      have hd2 : |(i1 : ℝ) / N - (i2 : ℝ) / N| ≤ 1 / N := by
        rw [← sub_div, abs_div, abs_of_pos hNpos]
        exact div_le_div_of_nonneg_right hdi hNpos.le
      have hd3 : |(j1 : ℝ) / N - (j2 : ℝ) / N| ≤ 1 / N := by
        rw [← sub_div, abs_div, abs_of_pos hNpos]
        exact div_le_div_of_nonneg_right hdj hNpos.le
      have hle : dist x1 x2 ≤ 1 / N := by
        simp only [x1, x2, Prod.dist_eq, Real.dist_eq]
        exact max_le hd1 (max_le hd2 hd3)
      exact lt_of_le_of_lt hle hinv_lt_δ
    exact hδ k x1 (hgrid_K3 h1 hh1 i1 j1 hij1) x2 (hgrid_K3 h2 hh2 i2 j2 hij2) hdist_x
  -- Helper: any 4 distinct vertices in the same cell satisfy the 3D mod-2 tetrahedron lemma!
  have htetra : ∀ k : Fin 8,
      ∀ h0 i0 j0 h1 i1 j1 h2 i2 j2 h3 i3 j3 : ℕ,
      h0 ≤ N → i0 + j0 ≤ N → h1 ≤ N → i1 + j1 ≤ N → h2 ≤ N → i2 + j2 ≤ N → h3 ≤ N → i3 + j3 ≤ N →
      |(h1 : ℝ) - h0| ≤ 1 → |(i1 : ℝ) - i0| ≤ 1 → |(j1 : ℝ) - j0| ≤ 1 →
      |(h2 : ℝ) - h0| ≤ 1 → |(i2 : ℝ) - i0| ≤ 1 → |(j2 : ℝ) - j0| ≤ 1 →
      |(h3 : ℝ) - h0| ≤ 1 → |(i3 : ℝ) - i0| ≤ 1 → |(j3 : ℝ) - j0| ≤ 1 →
      |(h2 : ℝ) - h1| ≤ 1 → |(i2 : ℝ) - i1| ≤ 1 → |(j2 : ℝ) - j1| ≤ 1 →
      |(h3 : ℝ) - h1| ≤ 1 → |(i3 : ℝ) - i1| ≤ 1 → |(j3 : ℝ) - j1| ≤ 1 →
      |(h3 : ℝ) - h2| ≤ 1 → |(i3 : ℝ) - i2| ≤ 1 → |(j3 : ℝ) - j2| ≤ 1 →
      (h0, i0, j0) ≠ (h1, i1, j1) → (h0, i0, j0) ≠ (h2, i2, j2) → (h0, i0, j0) ≠ (h3, i3, j3) →
      (h1, i1, j1) ≠ (h2, i2, j2) → (h1, i1, j1) ≠ (h3, i3, j3) → (h2, i2, j2) ≠ (h3, i3, j3) →
      hitsRay3 (Y k h1 i1 j1) (Y k h2 i2 j2) (Y k h3 i3 j3) +
      hitsRay3 (Y k h0 i0 j0) (Y k h2 i2 j2) (Y k h3 i3 j3) +
      hitsRay3 (Y k h0 i0 j0) (Y k h1 i1 j1) (Y k h3 i3 j3) +
      hitsRay3 (Y k h0 i0 j0) (Y k h1 i1 j1) (Y k h2 i2 j2) = 0 := by
    intro k h0 i0 j0 h1 i1 j1 h2 i2 j2 h3 i3 j3
      hh0 hij0 hh1 hij1 hh2 hij2 hh3 hij3
      dh10 di10 dj10 dh20 di20 dj20 dh30 di30 dj30
      dh21 di21 dj21 dh31 di31 dj31 dh32 di32 dj32
      n01 n02 n03 n12 n13 n23
    have m0 : pt N k h0 i0 j0 ∈ V := hpt_mem_V k h0 hh0 i0 (by omega) j0 (by omega)
    have m1 : pt N k h1 i1 j1 ∈ V := hpt_mem_V k h1 hh1 i1 (by omega) j1 (by omega)
    have m2 : pt N k h2 i2 j2 ∈ V := hpt_mem_V k h2 hh2 i2 (by omega) j2 (by omega)
    have m3 : pt N k h3 i3 j3 ∈ V := hpt_mem_V k h3 hh3 i3 (by omega) j3 (by omega)
    have o01 : ¬SameOrbit (pt N k h0 i0 j0) (pt N k h1 i1 j1) := fun ⟨g, hg⟩ =>
      pt_not_same_orbit N hN10 k hh0 hh1 (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
        (by rwa [abs_sub_comm]) n01 g hg
    have o02 : ¬SameOrbit (pt N k h0 i0 j0) (pt N k h2 i2 j2) := fun ⟨g, hg⟩ =>
      pt_not_same_orbit N hN10 k hh0 hh2 (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
        (by rwa [abs_sub_comm]) n02 g hg
    have o03 : ¬SameOrbit (pt N k h0 i0 j0) (pt N k h3 i3 j3) := fun ⟨g, hg⟩ =>
      pt_not_same_orbit N hN10 k hh0 hh3 (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
        (by rwa [abs_sub_comm]) n03 g hg
    have o12 : ¬SameOrbit (pt N k h1 i1 j1) (pt N k h2 i2 j2) := fun ⟨g, hg⟩ =>
      pt_not_same_orbit N hN10 k hh1 hh2 (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
        (by rwa [abs_sub_comm]) n12 g hg
    have o13 : ¬SameOrbit (pt N k h1 i1 j1) (pt N k h3 i3 j3) := fun ⟨g, hg⟩ =>
      pt_not_same_orbit N hN10 k hh1 hh3 (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
        (by rwa [abs_sub_comm]) n13 g hg
    have o23 : ¬SameOrbit (pt N k h2 i2 j2) (pt N k h3 i3 j3) := fun ⟨g, hg⟩ =>
      pt_not_same_orbit N hN10 k hh2 hh3 (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
        (by rwa [abs_sub_comm]) n23 g hg
    apply tetra_hitsRay3_sum_zero
    · intro w0 w1 w2 w3 hw0 hw1 hw2 hw3 hsum ⟨hx1, hx2, hx3⟩
      refine not_zero_in_conv4 (a := Y k h0 i0 j0) (b := Y k h1 i1 j1) (c := Y k h2 i2 j2)
        (d := Y k h3 i3 j3) (y0 := Φ (pt N k h0 i0 j0)) (ε := ε) ?_ ?_ ?_ ?_ ?_
        ⟨w0, w1, w2, w3, hw0, hw1, hw2, hw3, hsum, hx1, hx2, hx3⟩
      · exact hΨ_ge k ((h0 : ℝ) / N, ((i0 : ℝ) / N, (j0 : ℝ) / N)) (hgrid_K3 h0 hh0 i0 j0 hij0)
      · exact lt_trans (hf_dist _ m0) (by linarith)
      · exact lt_of_le_of_lt (distInf3_triangle _ (Φ (pt N k h1 i1 j1)) _)
          (by linarith [hf_dist _ m1, hcell_Φ k h1 i1 j1 h0 i0 j0 hh1 hij1 hh0 hij0 dh10 di10 dj10])
      · exact lt_of_le_of_lt (distInf3_triangle _ (Φ (pt N k h2 i2 j2)) _)
          (by linarith [hf_dist _ m2, hcell_Φ k h2 i2 j2 h0 i0 j0 hh2 hij2 hh0 hij0 dh20 di20 dj20])
      · exact lt_of_le_of_lt (distInf3_triangle _ (Φ (pt N k h3 i3 j3)) _)
          (by linarith [hf_dist _ m3, hcell_Φ k h3 i3 j3 h0 i0 j0 hh3 hij3 hh0 hij0 dh30 di30 dj30])
    · exact hf_d2 _ m0 _ m1 o01
    · exact hf_d2 _ m0 _ m2 o02
    · exact hf_d2 _ m0 _ m3 o03
    · exact hf_d2 _ m1 _ m2 o12
    · exact hf_d2 _ m1 _ m3 o13
    · exact hf_d2 _ m2 _ m3 o23
    · exact hf_d3 _ m1 _ m2 _ m3 o12 o13 o23
    · exact hf_d3 _ m0 _ m2 _ m3 o02 o03 o23
    · exact hf_d3 _ m0 _ m1 _ m3 o01 o03 o13
    · exact hf_d3 _ m0 _ m1 _ m2 o01 o02 o12
  -- Helper for `|(a : ℝ) - b| ≤ 1` from `Nat` bounds:
  have hnat_abs1 : ∀ a b : ℕ, a ≤ b + 1 → b ≤ a + 1 → |(a : ℝ) - b| ≤ 1 := by
    intro a b h1 h2
    rw [abs_le]
    have h1' : (a : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast h1
    have h2' : (b : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast h2
    constructor <;> linarith
  -- Now invoke `grid_contradiction`!
  apply grid_contradiction N Y
  · -- hray
    intro k h r _ _
    dsimp only [Y]; rw [pt_ray]
  · -- hcap
    intro k i j hij
    dsimp only [Y]
    rw [pt_cap N (by omega) k i j,
        hf_eq _ (hpt_mem_V (k + 1) N (le_refl N) i (by omega) j (by omega)) (1, false)]
    rfl
  · -- hlat
    intro k h t hh ht
    dsimp only [Y]
    rw [pt_lat N (by omega) k h t hh ht,
        hf_eq _ (hpt_mem_V ⟨k.val, by omega⟩ h hh (N - t) (by omega) t ht) (⟨3 - k.val, by omega⟩, true),
        act3_lat]
  · -- hprism_up
    intro k h hh i hi j hj
    apply prism_boundary_eq
    · exact htetra k h i j h (i + 1) j h i (j + 1) (h + 1) i (j + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
    · exact htetra k h i j h (i + 1) j (h + 1) (i + 1) j (h + 1) i (j + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
    · exact htetra k h i j (h + 1) i j (h + 1) (i + 1) j (h + 1) i (j + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
  · -- hprism_dn
    intro k h hh i hi j hj
    apply prism_boundary_eq
    · exact htetra k h (i + 1) j h i (j + 1) h (i + 1) (j + 1) (h + 1) (i + 1) (j + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
    · exact htetra k h (i + 1) j h i (j + 1) (h + 1) i (j + 1) (h + 1) (i + 1) (j + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
    · exact htetra k h (i + 1) j (h + 1) (i + 1) j (h + 1) i (j + 1) (h + 1) (i + 1) (j + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
  · -- hd3_top_up
    intro k i hi j hj
    exact hf_d3 _ (hpt_mem_V k N (le_refl N) i (by omega) j (by omega))
                _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) j (by omega))
                _ (hpt_mem_V k N (le_refl N) i (by omega) (j + 1) (by omega))
      (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
      (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
      (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
  · -- hd3_top_dn
    intro k i hi j hj
    exact hf_d3 _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) j (by omega))
                _ (hpt_mem_V k N (le_refl N) i (by omega) (j + 1) (by omega))
                _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) (j + 1) (by omega))
      (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
      (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
      (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
  · -- hd3_lat
    intro k _ h hh t ht
    constructor
    · exact hf_d3 _ (hpt_mem_V k h (by omega) (N - t) (by omega) t (by omega))
                  _ (hpt_mem_V k h (by omega) (N - t - 1) (by omega) (t + 1) (by omega))
                  _ (hpt_mem_V k (h + 1) (by omega) (N - t - 1) (by omega) (t + 1) (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d3 _ (hpt_mem_V k h (by omega) (N - t) (by omega) t (by omega))
                  _ (hpt_mem_V k (h + 1) (by omega) (N - t) (by omega) t (by omega))
                  _ (hpt_mem_V k (h + 1) (by omega) (N - t - 1) (by omega) (t + 1) (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
  · -- hv_nz
    intro k h hh i j hij
    exact hf_nz _ (hpt_mem_V k h hh i (by omega) j (by omega))
  · -- he_top_up
    intro k i hi j hj
    refine ⟨?_, ?_, ?_⟩
    · exact hf_d2 _ (hpt_mem_V k N (le_refl N) i (by omega) j (by omega))
                  _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) j (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d2 _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) j (by omega))
                  _ (hpt_mem_V k N (le_refl N) i (by omega) (j + 1) (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d2 _ (hpt_mem_V k N (le_refl N) i (by omega) (j + 1) (by omega))
                  _ (hpt_mem_V k N (le_refl N) i (by omega) j (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
  · -- he_top_dn
    intro k i hi j hj
    refine ⟨?_, ?_, ?_⟩
    · exact hf_d2 _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) j (by omega))
                  _ (hpt_mem_V k N (le_refl N) i (by omega) (j + 1) (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d2 _ (hpt_mem_V k N (le_refl N) i (by omega) (j + 1) (by omega))
                  _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) (j + 1) (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d2 _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) (j + 1) (by omega))
                  _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) j (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
  · -- he_lat
    intro k _ h hh t ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hf_d2 _ (hpt_mem_V k h (by omega) (N - t) (by omega) t (by omega))
                  _ (hpt_mem_V k h (by omega) (N - t - 1) (by omega) (t + 1) (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d2 _ (hpt_mem_V k h (by omega) (N - t - 1) (by omega) (t + 1) (by omega))
                  _ (hpt_mem_V k (h + 1) (by omega) (N - t - 1) (by omega) (t + 1) (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d2 _ (hpt_mem_V k (h + 1) (by omega) (N - t - 1) (by omega) (t + 1) (by omega))
                  _ (hpt_mem_V k h (by omega) (N - t) (by omega) t (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d2 _ (hpt_mem_V k h (by omega) (N - t) (by omega) t (by omega))
                  _ (hpt_mem_V k (h + 1) (by omega) (N - t) (by omega) t (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d2 _ (hpt_mem_V k (h + 1) (by omega) (N - t) (by omega) t (by omega))
                  _ (hpt_mem_V k (h + 1) (by omega) (N - t - 1) (by omega) (t + 1) (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)


end MO271972
theorem mo_271972_case1Proof : OMA.R_mo_271972_R1.H1 :=
  MO271972.main_H1

end OMACombCase1


namespace OMACombCase2


open MeasureTheory Set Filter Topology
open OMA.R_mo_271972_R1

namespace OMA_mo_271972_R1_H2

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev SO3Set : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ))
instance : FirstCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
  show FirstCountableTopology (Fin 3 → Fin 3 → ℝ) from inferInstance

abbrev Orth2Set : Set (E3 × E3) :=
  {p : E3 × E3 | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ inner ℝ p.1 p.2 = 0}

/-! ## General 1D unique-root continuity -/

lemma continuousOn_unique_root_mono {X : Type*} [TopologicalSpace X]
    {S : Set X} {a b : ℝ} (_hab : a ≤ b)
    {f : X → ℝ → ℝ} {g r : X → ℝ}
    (hf : ContinuousOn (fun p : X × ℝ => f p.1 p.2) (S ×ˢ Icc a b))
    (hg : ContinuousOn g S)
    (hmono : ∀ x ∈ S, StrictMonoOn (f x) (Icc a b))
    (hr_mem : ∀ x ∈ S, r x ∈ Icc a b)
    (hr_eq : ∀ x ∈ S, f x (r x) = g x) :
    ContinuousOn r S := by
  intro x₀ hx₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have h_upper : ∀ᶠ x in 𝓝[S] x₀, r x < r x₀ + ε := by
    by_cases hb : r x₀ < b
    · set t := min b (r x₀ + ε)
      have ht_gt : r x₀ < t := lt_min hb (by linarith)
      have ht_mem : t ∈ Icc a b := ⟨le_trans (hr_mem x₀ hx₀).1 ht_gt.le, min_le_left _ _⟩
      have hpos : 0 < f x₀ t - g x₀ := by
        rw [← hr_eq x₀ hx₀]
        exact sub_pos.2 (hmono x₀ hx₀ (hr_mem x₀ hx₀) ht_mem ht_gt)
      have hcont : ContinuousWithinAt (fun x => f x t - g x) S x₀ := by
        have hft : ContinuousWithinAt (fun x => f x t) S x₀ := by
          have hf_at : ContinuousWithinAt (fun p : X × ℝ => f p.1 p.2) (S ×ˢ Icc a b) (x₀, t) :=
            hf (x₀, t) ⟨hx₀, ht_mem⟩
          have hpair : ContinuousWithinAt (fun x => (x, t)) S x₀ :=
            continuousWithinAt_id.prodMk continuousWithinAt_const
          have hmap : MapsTo (fun x => (x, t)) S (S ×ˢ Icc a b) := fun x hx => ⟨hx, ht_mem⟩
          exact ContinuousWithinAt.comp (g := fun p : X × ℝ => f p.1 p.2) (f := fun x => (x, t)) hf_at hpair hmap
        exact hft.sub (hg x₀ hx₀)
      have hev : ∀ᶠ x in 𝓝[S] x₀, 0 < f x t - g x :=
        hcont.eventually (Ioi_mem_nhds hpos)
      filter_upwards [hev, self_mem_nhdsWithin] with x hx hxS
      have hlt : r x < t := by
        by_contra hge
        push Not at hge
        have hle : f x t ≤ f x (r x) := (hmono x hxS).monotoneOn ht_mem (hr_mem x hxS) hge
        rw [hr_eq x hxS] at hle
        linarith
      exact lt_of_lt_of_le hlt (min_le_right _ _)
    · have heq : r x₀ = b := le_antisymm (hr_mem x₀ hx₀).2 (not_lt.1 hb)
      filter_upwards [self_mem_nhdsWithin] with x hxS
      have hle : r x ≤ b := (hr_mem x hxS).2
      linarith
  have h_lower : ∀ᶠ x in 𝓝[S] x₀, r x₀ - ε < r x := by
    by_cases ha : a < r x₀
    · set t := max a (r x₀ - ε)
      have ht_lt : t < r x₀ := max_lt ha (by linarith)
      have ht_mem : t ∈ Icc a b := ⟨le_max_left _ _, le_trans ht_lt.le (hr_mem x₀ hx₀).2⟩
      have hpos : 0 < g x₀ - f x₀ t := by
        rw [← hr_eq x₀ hx₀]
        exact sub_pos.2 (hmono x₀ hx₀ ht_mem (hr_mem x₀ hx₀) ht_lt)
      have hcont : ContinuousWithinAt (fun x => g x - f x t) S x₀ := by
        have hft : ContinuousWithinAt (fun x => f x t) S x₀ := by
          have hf_at : ContinuousWithinAt (fun p : X × ℝ => f p.1 p.2) (S ×ˢ Icc a b) (x₀, t) :=
            hf (x₀, t) ⟨hx₀, ht_mem⟩
          have hpair : ContinuousWithinAt (fun x => (x, t)) S x₀ :=
            continuousWithinAt_id.prodMk continuousWithinAt_const
          have hmap : MapsTo (fun x => (x, t)) S (S ×ˢ Icc a b) := fun x hx => ⟨hx, ht_mem⟩
          exact ContinuousWithinAt.comp (g := fun p : X × ℝ => f p.1 p.2) (f := fun x => (x, t)) hf_at hpair hmap
        exact (hg x₀ hx₀).sub hft
      have hev : ∀ᶠ x in 𝓝[S] x₀, 0 < g x - f x t :=
        hcont.eventually (Ioi_mem_nhds hpos)
      filter_upwards [hev, self_mem_nhdsWithin] with x hx hxS
      have hgt : t < r x := by
        by_contra hle
        push Not at hle
        have hle' : f x (r x) ≤ f x t := (hmono x hxS).monotoneOn (hr_mem x hxS) ht_mem hle
        rw [hr_eq x hxS] at hle'
        linarith
      exact lt_of_le_of_lt (le_max_right _ _) hgt
    · have heq : r x₀ = a := le_antisymm (not_lt.1 ha) (hr_mem x₀ hx₀).1
      filter_upwards [self_mem_nhdsWithin] with x hxS
      have hge : a ≤ r x := (hr_mem x hxS).1
      linarith
  filter_upwards [h_upper, h_lower] with x hu hl
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma continuousOn_unique_root_anti {X : Type*} [TopologicalSpace X]
    {S : Set X} {a b : ℝ} (_hab : a ≤ b)
    {f : X → ℝ → ℝ} {g r : X → ℝ}
    (hf : ContinuousOn (fun p : X × ℝ => f p.1 p.2) (S ×ˢ Icc a b))
    (hg : ContinuousOn g S)
    (hanti : ∀ x ∈ S, StrictAntiOn (f x) (Icc a b))
    (hr_mem : ∀ x ∈ S, r x ∈ Icc a b)
    (hr_eq : ∀ x ∈ S, f x (r x) = g x) :
    ContinuousOn r S := by
  refine continuousOn_unique_root_mono (f := fun x t => -f x t) (g := fun x => -g x)
    _hab hf.neg hg.neg ?_ hr_mem ?_
  · intro x hx
    exact (hanti x hx).neg
  · intro x hx
    simp [hr_eq x hx]

/-! ## Symmetric convex body basics -/

lemma zero_mem_interior_of_symm {K : Set E3} (hKconv : Convex ℝ K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K) :
    (0 : E3) ∈ interior K := by
  rcases hKint with ⟨x₀, hx₀⟩
  have hneg_mem : -x₀ ∈ interior K := by
    have hsub : -(interior K) ⊆ K := by
      intro y hy
      have hy' : -y ∈ interior K := by simpa using hy
      have : -(-y) ∈ K := hKsym (-y) (interior_subset hy')
      simpa using this
    have hopen : IsOpen (-(interior K)) := isOpen_interior.neg
    have hsub_int : -(interior K) ⊆ interior K := interior_maximal hsub hopen
    exact hsub_int (by simpa using hx₀)
  have h0 : (0 : E3) = (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (-x₀) := by
    rw [smul_neg, add_neg_cancel]
  rw [h0]
  exact hKconv.interior hx₀ hneg_mem (by norm_num) (by norm_num) (by norm_num)

lemma exists_ball_subset_K {K : Set E3} (hKconv : Convex ℝ K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball (0 : E3) δ ⊆ K := by
  have h0 := zero_mem_interior_of_symm hKconv hKint hKsym
  rcases Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0) with ⟨δ, hδ, hsub⟩
  exact ⟨δ, hδ, hsub⟩

lemma exists_K_subset_closedBall {K : Set E3} (hKcomp : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ K ⊆ Metric.closedBall (0 : E3) R := by
  rcases hKcomp.isBounded.subset_closedBall (0 : E3) with ⟨R, hR⟩
  refine ⟨max R 1, by positivity, hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩

/-! ## SO(3) rows and orthonormal frames -/

def row (U : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : E3 :=
  WithLp.toLp 2 (U i)

lemma continuous_row (i : Fin 3) : Continuous (fun U : Matrix (Fin 3) (Fin 3) ℝ => row U i) := by
  unfold row
  have h1 : Continuous (fun U : Matrix (Fin 3) (Fin 3) ℝ => U i) :=
    continuous_pi fun j => (continuous_apply j).comp (continuous_apply i)
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.continuous_of_finiteDimensional.comp h1

lemma inner_row_eq (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ SO3Set) (i j : Fin 3) :
    inner ℝ (row U i) (row U j) = if i = j then 1 else 0 := by
  have horth : U * U.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hU.1
  have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) horth
  rw [Matrix.mul_apply, Matrix.one_apply] at hij
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, row, WithLp.ofLp_toLp]
  simpa [Matrix.transpose_apply, mul_comm] using hij

lemma norm_row (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ SO3Set) (i : Fin 3) :
    ‖row U i‖ = 1 := by
  have h := inner_row_eq U hU i i
  simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (row U i)]

lemma row_g1 (U : Matrix (Fin 3) (Fin 3) ℝ) :
    row (Matrix.of ![-U 0, U 1, -U 2]) 0 = -row U 0 ∧
    row (Matrix.of ![-U 0, U 1, -U 2]) 1 = row U 1 ∧
    row (Matrix.of ![-U 0, U 1, -U 2]) 2 = -row U 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> simp [row]

lemma row_g2 (U : Matrix (Fin 3) (Fin 3) ℝ) :
    row (Matrix.of ![U 0, U 2, -U 1]) 0 = row U 0 ∧
    row (Matrix.of ![U 0, U 2, -U 1]) 1 = row U 2 ∧
    row (Matrix.of ![U 0, U 2, -U 1]) 2 = -row U 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> simp [row]

/-! ## Embedding E2 into E3 and Hausdorff measure -/

def embed (u₁ u₂ : E3) : E2 →ₗ[ℝ] E3 where
  toFun y := y 0 • u₁ + y 1 • u₂
  map_add' y z := by simp [add_smul]; abel
  map_smul' c y := by simp [smul_add, mul_smul]

lemma continuous_embed_uncurry :
    Continuous (fun p : (E3 × E3) × E2 => embed p.1.1 p.1.2 p.2) := by
  unfold embed
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have h0 : Continuous (fun y : E2 => y 0) :=
    (continuous_apply (0 : Fin 2)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).continuous_of_finiteDimensional
  have h1 : Continuous (fun y : E2 => y 1) :=
    (continuous_apply (1 : Fin 2)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).continuous_of_finiteDimensional
  exact ((h0.comp continuous_snd).smul (continuous_fst.comp continuous_fst)).add
    ((h1.comp continuous_snd).smul (continuous_snd.comp continuous_fst))

lemma norm_embed {u₁ u₂ : E3} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h12 : inner ℝ u₁ u₂ = 0)
    (y : E2) : ‖embed u₁ u₂ y‖ = ‖y‖ := by
  have h21 : inner ℝ u₂ u₁ = 0 := by rw [real_inner_comm, h12]
  have hsq : ‖embed u₁ u₂ y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hL : inner ℝ (embed u₁ u₂ y) (embed u₁ u₂ y) = (y 0) ^ 2 + (y 1) ^ 2 := by
      simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, h1, h2, h12, h21,
        conj_trivial]
      ring
    have hR : inner ℝ y y = (y 0) ^ 2 + (y 1) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two]
      ring
    rw [hL, hR]
  nlinarith [norm_nonneg (embed u₁ u₂ y), norm_nonneg y]

lemma isometry_embed {u₁ u₂ : E3} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h12 : inner ℝ u₁ u₂ = 0) :
    Isometry (embed u₁ u₂) :=
  AddMonoidHomClass.isometry_of_norm (embed u₁ u₂) (norm_embed h1 h2 h12)

lemma range_embed_eq_plane (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ SO3Set) :
    Set.range (embed (row U 1) (row U 2)) = {x : E3 | inner ℝ (row U 0) x = 0} := by
  have h01 : inner ℝ (row U 0) (row U 1) = 0 := by simpa using inner_row_eq U hU 0 1
  have h02 : inner ℝ (row U 0) (row U 2) = 0 := by simpa using inner_row_eq U hU 0 2
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    simp only [mem_ofPred_eq, embed, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right,
      inner_smul_right, h01, h02]
    norm_num
  · intro hx
    refine ⟨WithLp.toLp 2 ![inner ℝ (row U 1) x, inner ℝ (row U 2) x], ?_⟩
    have hbasis : ∀ v : E3, v = inner ℝ (row U 0) v • row U 0 +
        inner ℝ (row U 1) v • row U 1 + inner ℝ (row U 2) v • row U 2 := by
      intro v
      have horth : U.transpose * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hU.1
      ext j
      have hsum : ∑ i : Fin 3, (row U i j) * (inner ℝ (row U i) v) = v j := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, row,
          WithLp.ofLp_toLp, Finset.mul_sum]
        rw [Finset.sum_comm]
        have h2 : ∀ k : Fin 3, ∑ i : Fin 3, U i j * (v k * U i k) =
            (U.transpose * U) j k * v k := by
          intro k
          rw [Matrix.mul_apply]
          simp only [Matrix.transpose_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        simp_rw [h2, horth, Matrix.one_apply]
        simp
      have h3 := hsum.symm
      rw [Fin.sum_univ_three] at h3
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    have hx' := hbasis x
    simp only [mem_ofPred_eq] at hx
    rw [hx, zero_smul, zero_add] at hx'
    simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact hx'.symm

lemma hausdorffMeasure_E2_eq_smul_volume :
    ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧ (μH[2] : Measure E2) = c • volume := by
  have hinst : Measure.IsAddHaarMeasure (μH[2] : Measure E2) := by
    have hfin : (Module.finrank ℝ E2 : ℝ) = 2 := by simp [E2]
    rw [← hfin]
    exact MeasureTheory.isAddHaarMeasure_hausdorffMeasure
  have heq : (μH[2] : Measure E2) =
      Measure.addHaarScalarFactor (μH[2] : Measure E2) volume • volume :=
    Measure.isAddLeftInvariant_eq_smul (μH[2] : Measure E2) volume
  refine ⟨Measure.addHaarScalarFactor (μH[2] : Measure E2) volume, ?_, ?_, heq⟩
  · exact ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  · exact ENNReal.coe_ne_top

/-! ## Step 1: 2D quadrant-bisecting angle `tStar` -/

def K2 (K : Set E3) (U : Matrix (Fin 3) (Fin 3) ℝ) : Set E2 :=
  {y : E2 | embed (row U 1) (row U 2) y ∈ K}

def S2 (K : Set E3) (U : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : Set E2 :=
  K2 K U ∩ {y : E2 | 0 < y 0 * Real.cos t + y 1 * Real.sin t ∧
    0 < y 0 * Real.cos t - y 1 * Real.sin t}

lemma convex_K2 {K : Set E3} (hKconv : Convex ℝ K) (U : Matrix (Fin 3) (Fin 3) ℝ) :
    Convex ℝ (K2 K U) :=
  hKconv.linear_preimage (embed (row U 1) (row U 2))

lemma isClosed_K2 {K : Set E3} (hKcomp : IsCompact K) (U : Matrix (Fin 3) (Fin 3) ℝ) :
    IsClosed (K2 K U) :=
  hKcomp.isClosed.preimage (embed (row U 1) (row U 2)).continuous_of_finiteDimensional

lemma measurableSet_S2 {K : Set E3} (hKcomp : IsCompact K)
    (U : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    MeasurableSet (S2 K U t) := by
  have h0 : Continuous (fun y : E2 => y 0) :=
    (continuous_apply (0 : Fin 2)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).continuous_of_finiteDimensional
  have h1 : Continuous (fun y : E2 => y 1) :=
    (continuous_apply (1 : Fin 2)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).continuous_of_finiteDimensional
  have ho1 : IsOpen {y : E2 | 0 < y 0 * Real.cos t + y 1 * Real.sin t} :=
    isOpen_lt continuous_const ((h0.mul continuous_const).add (h1.mul continuous_const))
  have ho2 : IsOpen {y : E2 | 0 < y 0 * Real.cos t - y 1 * Real.sin t} :=
    isOpen_lt continuous_const ((h0.mul continuous_const).sub (h1.mul continuous_const))
  exact (isClosed_K2 hKcomp U).measurableSet.inter (ho1.inter ho2).measurableSet

lemma K2_subset_closedBall {K : Set E3} {R : ℝ} (hKR : K ⊆ Metric.closedBall (0 : E3) R)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    K2 K U ⊆ Metric.closedBall (0 : E2) R := by
  intro y hy
  have h1 : ‖embed (row U 1) (row U 2) y‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hKR hy
  rw [norm_embed (norm_row U hU 1) (norm_row U hU 2) (by simpa using inner_row_eq U hU 1 2)] at h1
  simpa [Metric.mem_closedBall, dist_zero_right] using h1

lemma ball_subset_K2 {K : Set E3} {δ : ℝ} (hKδ : Metric.ball (0 : E3) δ ⊆ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    Metric.ball (0 : E2) δ ⊆ K2 K U := by
  intro y hy
  apply hKδ
  rw [Metric.mem_ball, dist_zero_right,
    norm_embed (norm_row U hU 1) (norm_row U hU 2) (by simpa using inner_row_eq U hU 1 2)]
  simpa [Metric.mem_ball, dist_zero_right] using hy

lemma volume_K2_ne_top {K : Set E3} (hKcomp : IsCompact K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    volume (K2 K U) ≠ ⊤ := by
  rcases exists_K_subset_closedBall hKcomp with ⟨R, _, hKR⟩
  exact ne_top_of_le_ne_top (measure_closedBall_lt_top.ne)
    (measure_mono (K2_subset_closedBall hKR hU))

lemma volume_K2_pos {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    0 < (volume (K2 K U)).toReal := by
  rcases exists_ball_subset_K hKconv hKint hKsym with ⟨δ, hδ, hKδ⟩
  have hpos : 0 < volume (K2 K U) :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume 0 hδ) (measure_mono (ball_subset_K2 hKδ hU))
  exact ENNReal.toReal_pos hpos.ne' (volume_K2_ne_top hKcomp hU)

lemma embed_mem_interior_of_mem_interior_K2 {K : Set E3} (hKconv : Convex ℝ K)
    {δ : ℝ} (hδ : 0 < δ) (hKδ : Metric.ball (0 : E3) δ ⊆ K)
    (U : Matrix (Fin 3) (Fin 3) ℝ) {y : E2} (hy : y ∈ interior (K2 K U)) :
    embed (row U 1) (row U 2) y ∈ interior K := by
  rcases Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy) with ⟨r, hr, hball⟩
  set ε : ℝ := r / (2 * (‖y‖ + 1))
  have hε : 0 < ε := by positivity
  have hyε : (1 + ε) • y ∈ K2 K U := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (1 + ε) • y - y = ε • y := by rw [add_smul, one_smul, add_sub_cancel_left]
    rw [hsub, norm_smul, Real.norm_of_nonneg hε.le]
    have h1 : ε * ‖y‖ = r / 2 * (‖y‖ / (‖y‖ + 1)) := by dsimp [ε]; field_simp
    have h2 : ‖y‖ / (‖y‖ + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    nlinarith
  have h_emb : embed (row U 1) (row U 2) ((1 + ε) • y) ∈ K := hyε
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨ε / (1 + ε) * δ, by positivity, ?_⟩
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  set w : E3 := ((1 + ε) / ε) • (z - embed (row U 1) (row U 2) y)
  have hw : w ∈ K := by
    apply hKδ
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmul : (1 + ε) / ε * (ε / (1 + ε) * δ) = δ := by field_simp
    calc (1 + ε) / ε * ‖z - embed (row U 1) (row U 2) y‖
        < (1 + ε) / ε * (ε / (1 + ε) * δ) := by gcongr
      _ = δ := hmul
  have hz_eq : z = (1 / (1 + ε)) • embed (row U 1) (row U 2) ((1 + ε) • y) +
      (ε / (1 + ε)) • w := by
    rw [map_smul, smul_smul, smul_smul]
    have h1 : 1 / (1 + ε) * (1 + ε) = 1 := by field_simp
    have h2 : ε / (1 + ε) * ((1 + ε) / ε) = 1 := by field_simp
    rw [h1, h2, one_smul, one_smul, add_sub_cancel]
  rw [hz_eq]
  exact hKconv h_emb hw (by positivity) (by positivity) (by field_simp)

lemma line_null_E2 (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {y : E2 | y 0 * a + y 1 * b = 0} = 0 := by
  let L : E2 →ₗ[ℝ] ℝ :=
    { toFun := fun y => y 0 * a + y 1 * b
      map_add' := fun x y => by simp; ring
      map_smul' := fun c x => by simp; ring }
  have hker : {y : E2 | y 0 * a + y 1 * b = 0} = (LinearMap.ker L : Set E2) := by
    ext y; simp [L]
  rw [hker]
  apply Measure.addHaar_submodule
  intro htop
  have h1 : L (WithLp.toLp 2 ![a, b]) = 0 := by
    have : WithLp.toLp 2 ![a, b] ∈ LinearMap.ker L := by rw [htop]; trivial
    exact this
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
  rcases hab with ha | hb
  · nlinarith [mul_self_pos.2 ha, mul_self_nonneg b]
  · nlinarith [mul_self_pos.2 hb, mul_self_nonneg a]

lemma continuousOn_area2 {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K) :
    ContinuousOn (fun U => (volume (K2 K U)).toReal) SO3Set := by
  classical
  rcases exists_ball_subset_K hKconv hKint hKsym with ⟨δ, hδ, hKδ⟩
  rcases exists_K_subset_closedBall hKcomp with ⟨R, _, hKR⟩
  intro U₀ hU₀
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
  intro u hu
  have h_eq : ∀ U, (volume (K2 K U)).toReal =
      ∫ y : E2, (K2 K U).indicator (1 : E2 → ℝ) y := by
    intro U
    rw [integral_indicator_one (isClosed_K2 hKcomp U).measurableSet]
    rfl
  have hu_mem : ∀ᶠ n in atTop, u n ∈ SO3Set := hu.eventually self_mem_nhdsWithin
  have hu_val : Tendsto u atTop (𝓝 U₀) := tendsto_nhds_of_tendsto_nhdsWithin hu
  -- Pass to a tail or use indicator on u n ∈ SO3Set
  have htail : Tendsto (fun n => ∫ y : E2,
      (if u n ∈ SO3Set then K2 K (u n) else ∅).indicator (1 : E2 → ℝ) y) atTop
      (𝓝 (∫ y : E2, (K2 K U₀).indicator (1 : E2 → ℝ) y)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := (Metric.closedBall (0 : E2) R).indicator (fun _ => (1 : ℝ))) ?_ ?_ ?_ ?_
    · intro n
      by_cases hn : u n ∈ SO3Set
      · simp only [hn, ↓reduceIte]
        exact aestronglyMeasurable_const.indicator (isClosed_K2 hKcomp (u n)).measurableSet
      · simp only [hn, ↓reduceIte, indicator_empty]; exact aestronglyMeasurable_const
    · exact (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
    · intro n
      filter_upwards with y
      by_cases hn : u n ∈ SO3Set
      · simp only [hn, ↓reduceIte]
        by_cases hy : y ∈ K2 K (u n)
        · have hyR := K2_subset_closedBall hKR hn hy
          simp [hy, hyR]
        · by_cases hyR : y ∈ Metric.closedBall (0 : E2) R <;> simp [hy, hyR]
      · by_cases hyR : y ∈ Metric.closedBall (0 : E2) R <;> simp [hn, hyR]
    · have hfront : volume (frontier (K2 K U₀)) = 0 :=
        (convex_K2 hKconv U₀).addHaar_frontier (μ := volume)
      have hfront_ae : ∀ᵐ y ∂volume, y ∉ frontier (K2 K U₀) := by
        rw [ae_iff]; simpa using hfront
      filter_upwards [hfront_ae] with y hy
      have hemb : Tendsto (fun n => embed (row (u n) 1) (row (u n) 2) y) atTop
          (𝓝 (embed (row U₀ 1) (row U₀ 2) y)) := by
        have h1 := (continuous_row 1).tendsto U₀ |>.comp hu_val
        have h2 := (continuous_row 2).tendsto U₀ |>.comp hu_val
        exact (tendsto_const_nhds.smul h1).add (tendsto_const_nhds.smul h2)
      by_cases hyK : y ∈ K2 K U₀
      · have hy_int : y ∈ interior (K2 K U₀) := by
          have hcl : y ∈ closure (K2 K U₀) := subset_closure hyK
          by_contra hni
          exact hy ⟨hcl, hni⟩
        have hK_int := embed_mem_interior_of_mem_interior_K2 hKconv hδ hKδ U₀ hy_int
        have hev : ∀ᶠ n in atTop, embed (row (u n) 1) (row (u n) 2) y ∈ K :=
          hemb.eventually (mem_interior_iff_mem_nhds.1 hK_int)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hu_mem, hev] with n hmem hn
        have hn' : y ∈ K2 K (u n) := hn
        simp [hmem, hyK, hn']
      · have hnotK : embed (row U₀ 1) (row U₀ 2) y ∈ Kᶜ := hyK
        have hev : ∀ᶠ n in atTop, embed (row (u n) 1) (row (u n) 2) y ∈ Kᶜ :=
          hemb.eventually (hKcomp.isClosed.isOpen_compl.mem_nhds hnotK)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hu_mem, hev] with n hmem hn
        have hn' : y ∉ K2 K (u n) := hn
        simp [hmem, hyK, hn']
  rw [h_eq U₀]
  refine htail.congr' ?_
  filter_upwards [hu_mem] with n hmem
  simp [hmem, h_eq (u n)]

lemma continuousOn_sec2 {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K) :
    ContinuousOn (fun p : Matrix (Fin 3) (Fin 3) ℝ × ℝ => (volume (S2 K p.1 p.2)).toReal)
      (SO3Set ×ˢ Icc 0 (Real.pi / 2)) := by
  classical
  rcases exists_ball_subset_K hKconv hKint hKsym with ⟨δ, hδ, hKδ⟩
  rcases exists_K_subset_closedBall hKcomp with ⟨R, _, hKR⟩
  intro p₀ hp₀
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
  intro u hu
  have h_eq : ∀ p : Matrix (Fin 3) (Fin 3) ℝ × ℝ,
      (volume (S2 K p.1 p.2)).toReal =
      ∫ y : E2, (S2 K p.1 p.2).indicator (1 : E2 → ℝ) y := by
    intro p
    rw [integral_indicator_one (measurableSet_S2 hKcomp p.1 p.2)]
    rfl
  have hu_mem : ∀ᶠ n in atTop, u n ∈ SO3Set ×ˢ Icc 0 (Real.pi / 2) :=
    hu.eventually self_mem_nhdsWithin
  have hu_val : Tendsto u atTop (𝓝 p₀) := tendsto_nhds_of_tendsto_nhdsWithin hu
  have htail : Tendsto (fun n => ∫ y : E2,
      (if (u n).1 ∈ SO3Set then S2 K (u n).1 (u n).2 else ∅).indicator (1 : E2 → ℝ) y) atTop
      (𝓝 (∫ y : E2, (S2 K p₀.1 p₀.2).indicator (1 : E2 → ℝ) y)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := (Metric.closedBall (0 : E2) R).indicator (fun _ => (1 : ℝ))) ?_ ?_ ?_ ?_
    · intro n
      by_cases hn : (u n).1 ∈ SO3Set
      · simp only [hn, ↓reduceIte]
        exact aestronglyMeasurable_const.indicator (measurableSet_S2 hKcomp (u n).1 (u n).2)
      · simp only [hn, ↓reduceIte, indicator_empty]; exact aestronglyMeasurable_const
    · exact (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
    · intro n
      filter_upwards with y
      by_cases hn : (u n).1 ∈ SO3Set
      · simp only [hn, ↓reduceIte]
        by_cases hy : y ∈ S2 K (u n).1 (u n).2
        · have hyR := K2_subset_closedBall hKR hn hy.1
          simp [hy, hyR]
        · by_cases hyR : y ∈ Metric.closedBall (0 : E2) R <;> simp [hy, hyR]
      · by_cases hyR : y ∈ Metric.closedBall (0 : E2) R <;> simp [hn, hyR]
    · have hfront : volume (frontier (K2 K p₀.1)) = 0 :=
        (convex_K2 hKconv p₀.1).addHaar_frontier (μ := volume)
      have hcs : Real.cos p₀.2 ≠ 0 ∨ Real.sin p₀.2 ≠ 0 := by
        by_contra h
        push Not at h
        have h1 := Real.cos_sq_add_sin_sq p₀.2
        rw [h.1, h.2] at h1
        norm_num at h1
      have hcs' : Real.cos p₀.2 ≠ 0 ∨ -Real.sin p₀.2 ≠ 0 := by
        rcases hcs with h | h
        · exact Or.inl h
        · exact Or.inr (neg_ne_zero.2 h)
      have hl1 : volume {y : E2 | y 0 * Real.cos p₀.2 + y 1 * Real.sin p₀.2 = 0} = 0 :=
        line_null_E2 _ _ hcs
      have hl2 : volume {y : E2 | y 0 * Real.cos p₀.2 + y 1 * (-Real.sin p₀.2) = 0} = 0 :=
        line_null_E2 _ _ hcs'
      have hfront_ae : ∀ᵐ (y : E2) ∂volume, y ∉ frontier (K2 K p₀.1) := by
        rw [ae_iff]; simpa using hfront
      have hl1_ae : ∀ᵐ (y : E2) ∂volume, y 0 * Real.cos p₀.2 + y 1 * Real.sin p₀.2 ≠ 0 := by
        rw [ae_iff]; simpa using hl1
      have hl2_ae : ∀ᵐ (y : E2) ∂volume, y 0 * Real.cos p₀.2 + y 1 * (-Real.sin p₀.2) ≠ 0 := by
        rw [ae_iff]; simpa using hl2
      filter_upwards [hfront_ae, hl1_ae, hl2_ae] with y hyf hyl1 hyl2
      have hU : Tendsto (fun n => (u n).1) atTop (𝓝 p₀.1) :=
        continuous_fst.tendsto p₀ |>.comp hu_val
      have ht : Tendsto (fun n => (u n).2) atTop (𝓝 p₀.2) :=
        continuous_snd.tendsto p₀ |>.comp hu_val
      have hemb : Tendsto (fun n => embed (row (u n).1 1) (row (u n).1 2) y) atTop
          (𝓝 (embed (row p₀.1 1) (row p₀.1 2) y)) := by
        have h1 := (continuous_row 1).tendsto p₀.1 |>.comp hU
        have h2 := (continuous_row 2).tendsto p₀.1 |>.comp hU
        exact (tendsto_const_nhds.smul h1).add (tendsto_const_nhds.smul h2)
      have hlin1 : Tendsto (fun n => y 0 * Real.cos (u n).2 + y 1 * Real.sin (u n).2) atTop
          (𝓝 (y 0 * Real.cos p₀.2 + y 1 * Real.sin p₀.2)) :=
        (tendsto_const_nhds.mul (Real.continuous_cos.tendsto _ |>.comp ht)).add
          (tendsto_const_nhds.mul (Real.continuous_sin.tendsto _ |>.comp ht))
      have hlin2 : Tendsto (fun n => y 0 * Real.cos (u n).2 - y 1 * Real.sin (u n).2) atTop
          (𝓝 (y 0 * Real.cos p₀.2 - y 1 * Real.sin p₀.2)) :=
        (tendsto_const_nhds.mul (Real.continuous_cos.tendsto _ |>.comp ht)).sub
          (tendsto_const_nhds.mul (Real.continuous_sin.tendsto _ |>.comp ht))
      have hyl2' : y 0 * Real.cos p₀.2 - y 1 * Real.sin p₀.2 ≠ 0 := by
        intro h; apply hyl2; linarith
      by_cases hyS : y ∈ S2 K p₀.1 p₀.2
      · have hy_int : y ∈ interior (K2 K p₀.1) := by
          have hcl : y ∈ closure (K2 K p₀.1) := subset_closure hyS.1
          by_contra hni; exact hyf ⟨hcl, hni⟩
        have hK_int := embed_mem_interior_of_mem_interior_K2 hKconv hδ hKδ p₀.1 hy_int
        have hevK : ∀ᶠ n in atTop, y ∈ K2 K (u n).1 :=
          hemb.eventually (mem_interior_iff_mem_nhds.1 hK_int)
        have hev1 : ∀ᶠ n in atTop, 0 < y 0 * Real.cos (u n).2 + y 1 * Real.sin (u n).2 :=
          hlin1.eventually (Ioi_mem_nhds hyS.2.1)
        have hev2 : ∀ᶠ n in atTop, 0 < y 0 * Real.cos (u n).2 - y 1 * Real.sin (u n).2 :=
          hlin2.eventually (Ioi_mem_nhds hyS.2.2)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hu_mem, hevK, hev1, hev2] with n hmem hK' h1' h2'
        have hn : y ∈ S2 K (u n).1 (u n).2 := ⟨hK', h1', h2'⟩
        simp [hmem.1, hyS, hn]
      · have hnot : y ∉ K2 K p₀.1 ∨
            y 0 * Real.cos p₀.2 + y 1 * Real.sin p₀.2 < 0 ∨
            y 0 * Real.cos p₀.2 - y 1 * Real.sin p₀.2 < 0 := by
          by_contra h
          push Not at h
          have h1 : 0 < y 0 * Real.cos p₀.2 + y 1 * Real.sin p₀.2 :=
            lt_of_le_of_ne h.2.1 (Ne.symm hyl1)
          have h2 : 0 < y 0 * Real.cos p₀.2 - y 1 * Real.sin p₀.2 :=
            lt_of_le_of_ne h.2.2 (Ne.symm hyl2')
          exact hyS ⟨h.1, h1, h2⟩
        have hev_not : ∀ᶠ n in atTop, y ∉ S2 K (u n).1 (u n).2 := by
          rcases hnot with hnotK | hneg1 | hneg2
          · have hevK : ∀ᶠ n in atTop, embed (row (u n).1 1) (row (u n).1 2) y ∈ Kᶜ :=
              hemb.eventually (hKcomp.isClosed.isOpen_compl.mem_nhds hnotK)
            filter_upwards [hevK] with n hn hmem
            exact hn hmem.1
          · have hev1 : ∀ᶠ n in atTop, y 0 * Real.cos (u n).2 + y 1 * Real.sin (u n).2 < 0 :=
              hlin1.eventually (Iio_mem_nhds hneg1)
            filter_upwards [hev1] with n hn hmem
            linarith [hmem.2.1]
          · have hev2 : ∀ᶠ n in atTop, y 0 * Real.cos (u n).2 - y 1 * Real.sin (u n).2 < 0 :=
              hlin2.eventually (Iio_mem_nhds hneg2)
            filter_upwards [hev2] with n hn hmem
            linarith [hmem.2.2]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hu_mem, hev_not] with n hmem hn
        simp [hmem.1, hyS, hn]
  rw [h_eq p₀]
  refine htail.congr' ?_
  filter_upwards [hu_mem] with n hmem
  simp [hmem.1, h_eq (u n)]

lemma strictAntiOn_sec2 {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    StrictAntiOn (fun t => (volume (S2 K U t)).toReal) (Icc 0 (Real.pi / 2)) := by
  rcases exists_ball_subset_K hKconv hKint hKsym with ⟨δ, hδ, hKδ⟩
  intro t₁ ht₁ t₂ ht₂ hlt
  have hsub : S2 K U t₂ ⊆ S2 K U t₁ := by
    intro y hy
    have h1 := hy.2.1
    have h2 := hy.2.2
    have hcos2 : 0 ≤ Real.cos t₂ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht₂.1, Real.pi_pos], ht₂.2⟩
    have hcos1_gt : Real.cos t₂ < Real.cos t₁ :=
      Real.strictAntiOn_cos ⟨ht₁.1, by linarith [ht₁.2, Real.pi_pos]⟩
        ⟨ht₂.1, by linarith [ht₂.2, Real.pi_pos]⟩ hlt
    have hcos1_pos : 0 < Real.cos t₁ := lt_of_le_of_lt hcos2 hcos1_gt
    have hsin1_lt : Real.sin t₁ < Real.sin t₂ :=
      Real.strictMonoOn_sin ⟨by linarith [ht₁.1, Real.pi_pos], ht₁.2⟩
        ⟨by linarith [ht₂.1, Real.pi_pos], ht₂.2⟩ hlt
    have hsin1_nn : 0 ≤ Real.sin t₁ :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht₁.1 (by linarith [ht₁.2, Real.pi_pos])
    have hy0_pos : 0 < y 0 := by nlinarith
    have habs : |y 1| * Real.sin t₂ < y 0 * Real.cos t₂ := by
      rcases le_or_gt 0 (y 1) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg h]; linarith
    have habs1 : |y 1| * Real.sin t₁ < y 0 * Real.cos t₁ := by
      calc |y 1| * Real.sin t₁ ≤ |y 1| * Real.sin t₂ := by gcongr
        _ < y 0 * Real.cos t₂ := habs
        _ < y 0 * Real.cos t₁ := by gcongr
    refine ⟨hy.1, ?_, ?_⟩
    · rcases le_or_gt 0 (y 1) with h | h
      · linarith [mul_pos hy0_pos hcos1_pos, mul_nonneg h hsin1_nn]
      · rw [abs_of_neg h] at habs1; linarith
    · rcases le_or_gt 0 (y 1) with h | h
      · rw [abs_of_nonneg h] at habs1; linarith
      · linarith [mul_pos hy0_pos hcos1_pos, mul_nonneg (neg_nonneg.2 h.le) hsin1_nn]
  set θ := (t₁ + t₂) / 2 with hθ_def
  set y₀ : E2 := (δ / 2) • WithLp.toLp 2 ![Real.sin θ, Real.cos θ]
  set W : Set E2 := Metric.ball (0 : E2) δ ∩
    {y : E2 | 0 < y 0 * Real.cos t₁ + y 1 * Real.sin t₁} ∩
    {y : E2 | 0 < y 0 * Real.cos t₁ - y 1 * Real.sin t₁} ∩
    {y : E2 | y 0 * Real.cos t₂ - y 1 * Real.sin t₂ < 0}
  have hW_open : IsOpen W := by
    have h0 : Continuous (fun y : E2 => y 0) :=
      (continuous_apply (0 : Fin 2)).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).continuous_of_finiteDimensional
    have h1 : Continuous (fun y : E2 => y 1) :=
      (continuous_apply (1 : Fin 2)).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).continuous_of_finiteDimensional
    exact ((Metric.isOpen_ball.inter
      (isOpen_lt continuous_const ((h0.mul continuous_const).add (h1.mul continuous_const)))).inter
      (isOpen_lt continuous_const ((h0.mul continuous_const).sub (h1.mul continuous_const)))).inter
      (isOpen_lt ((h0.mul continuous_const).sub (h1.mul continuous_const)) continuous_const)
  have hy₀_mem : y₀ ∈ W := by
    have hnorm : ‖y₀‖ = δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖(WithLp.toLp 2 ![Real.sin θ, Real.cos θ] : E2)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have := Real.sin_sq_add_cos_sq θ
        nlinarith
      have h2 : ‖(WithLp.toLp 2 ![Real.sin θ, Real.cos θ] : E2)‖ = 1 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.sin θ, Real.cos θ] : E2)]
      rw [h2, mul_one]
    have hy0_0 : y₀ 0 = (δ / 2) * Real.sin θ := by simp [y₀]
    have hy0_1 : y₀ 1 = (δ / 2) * Real.cos θ := by simp [y₀]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, hnorm]; linarith
    · simp only [mem_ofPred_eq, hy0_0, hy0_1]
      have htrig : δ / 2 * Real.sin θ * Real.cos t₁ + δ / 2 * Real.cos θ * Real.sin t₁ =
          δ / 2 * Real.sin (θ + t₁) := by rw [Real.sin_add]; ring
      rw [htrig]
      exact mul_pos (by positivity)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht₁.1, hθ_def]) (by linarith [ht₂.2, hθ_def]))
    · simp only [mem_ofPred_eq, hy0_0, hy0_1]
      have htrig : δ / 2 * Real.sin θ * Real.cos t₁ - δ / 2 * Real.cos θ * Real.sin t₁ =
          δ / 2 * Real.sin (θ - t₁) := by rw [Real.sin_sub]; ring
      rw [htrig]
      exact mul_pos (by positivity)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_def])
          (by linarith [ht₁.1, ht₂.2, Real.pi_pos, hθ_def]))
    · simp only [mem_ofPred_eq, hy0_0, hy0_1]
      have htrig : δ / 2 * Real.sin θ * Real.cos t₂ - δ / 2 * Real.cos θ * Real.sin t₂ =
          -(δ / 2 * Real.sin (t₂ - θ)) := by rw [Real.sin_sub]; ring
      rw [htrig]
      have hpos : 0 < δ / 2 * Real.sin (t₂ - θ) :=
        mul_pos (by positivity)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_def])
            (by linarith [ht₁.1, ht₂.2, Real.pi_pos, hθ_def]))
      linarith
  have hW_sub : W ⊆ S2 K U t₁ \ S2 K U t₂ := by
    intro y hy
    refine ⟨⟨ball_subset_K2 hKδ hU hy.1.1.1, hy.1.1.2, hy.1.2⟩, fun hmem => ?_⟩
    have hlt' : y 0 * Real.cos t₂ - y 1 * Real.sin t₂ < 0 := hy.2
    linarith [hmem.2.2]
  have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨y₀, hy₀_mem⟩
  have hfin1 : volume (S2 K U t₁) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_K2_ne_top hKcomp hU) (measure_mono inter_subset_left)
  have hlt_meas : volume (S2 K U t₂) < volume (S2 K U t₁) := by
    have hdiff : volume (S2 K U t₁) = volume (S2 K U t₂) + volume (S2 K U t₁ \ S2 K U t₂) := by
      rw [← measure_union disjoint_sdiff_self_right
        ((measurableSet_S2 hKcomp U t₁).diff (measurableSet_S2 hKcomp U t₂)),
        union_sdiff_cancel hsub]
    rw [hdiff]
    have hpos_diff : 0 < volume (S2 K U t₁ \ S2 K U t₂) := lt_of_lt_of_le hW_pos (measure_mono hW_sub)
    have hfin2 : volume (S2 K U t₂) ≠ ⊤ := ne_top_of_le_ne_top hfin1 (measure_mono hsub)
    exact ENNReal.lt_add_right hfin2 hpos_diff.ne'
  exact ENNReal.toReal_strict_mono hfin1 hlt_meas

lemma sec2_zero {K : Set E3} (hKcomp : IsCompact K) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    (volume (S2 K U 0)).toReal = (volume (K2 K U)).toReal / 2 := by
  have hS0 : S2 K U 0 = K2 K U ∩ {y : E2 | 0 < y 0} := by
    ext y; simp [S2]
  rw [hS0]
  have hneg_K2 : ∀ y : E2, y ∈ K2 K U → -y ∈ K2 K U := by
    intro y hy
    change embed (row U 1) (row U 2) (-y) ∈ K
    rw [map_neg]
    exact hKsym _ hy
  have hsym : volume (K2 K U ∩ {y : E2 | 0 < y 0}) = volume (K2 K U ∩ {y : E2 | y 0 < 0}) := by
    rw [← Measure.measure_neg volume]
    congr 1
    ext y
    simp only [Set.mem_neg, mem_inter_iff, mem_ofPred_eq, PiLp.neg_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa using hneg_K2 (-y) h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hneg_K2 y h1, by linarith⟩
  have h0 : volume (K2 K U ∩ {y : E2 | y 0 = 0}) = 0 := by
    apply measure_mono_null inter_subset_right
    have heq : {y : E2 | y 0 = 0} = {y : E2 | y 0 * 1 + y 1 * 0 = 0} := by ext y; simp
    rw [heq]
    exact line_null_E2 1 0 (Or.inl one_ne_zero)
  have hm : MeasurableSet {y : E2 | 0 < y 0} := by
    have hcont : Continuous (fun y : E2 => y 0) :=
      (continuous_apply (0 : Fin 2)).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).continuous_of_finiteDimensional
    exact (isOpen_lt continuous_const hcont).measurableSet
  have hsplit : volume (K2 K U ∩ {y : E2 | 0 < y 0}) + volume (K2 K U ∩ {y : E2 | y 0 < 0}) =
      volume (K2 K U) := by
    rw [← measure_inter_add_sdiff (K2 K U) hm]
    congr 1
    apply le_antisymm
    · apply measure_mono; intro y hy
      have h1 : y 0 < 0 := hy.2
      refine ⟨hy.1, fun h => ?_⟩
      have h2 : 0 < y 0 := h
      linarith
    · calc volume (K2 K U \ {y : E2 | 0 < y 0})
          ≤ volume ((K2 K U ∩ {y : E2 | y 0 < 0}) ∪ (K2 K U ∩ {y : E2 | y 0 = 0})) := by
            apply measure_mono; intro y hy
            have h2 : ¬ (0 < y 0) := hy.2
            rcases lt_or_eq_of_le (not_lt.1 h2) with h | h
            · exact Or.inl ⟨hy.1, h⟩
            · exact Or.inr ⟨hy.1, h⟩
        _ ≤ volume (K2 K U ∩ {y : E2 | y 0 < 0}) + volume (K2 K U ∩ {y : E2 | y 0 = 0}) :=
            measure_union_le _ _
        _ = volume (K2 K U ∩ {y : E2 | y 0 < 0}) := by rw [h0, add_zero]
  have hreal := toReal_add_eq hsplit (volume_K2_ne_top hKcomp hU)
  have hsymR := congrArg ENNReal.toReal hsym
  linarith

lemma sec2_pi_div_two {K : Set E3} (U : Matrix (Fin 3) (Fin 3) ℝ) :
    (volume (S2 K U (Real.pi / 2))).toReal = 0 := by
  have hempty : S2 K U (Real.pi / 2) = ∅ := by
    ext y
    simp only [S2, mem_inter_iff, mem_ofPred_eq, Real.cos_pi_div_two, Real.sin_pi_div_two,
      mul_zero, zero_add, zero_sub, mul_one, mem_empty_iff_false, iff_false, not_and]
    intro _ h1 h2
    linarith
  simp [hempty]

lemma exists_tStar {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    ∃ t ∈ Ioo 0 (Real.pi / 2), (volume (S2 K U t)).toReal = (volume (K2 K U)).toReal / 4 := by
  have hcont : ContinuousOn (fun t => (volume (S2 K U t)).toReal) (Icc 0 (Real.pi / 2)) :=
    (continuousOn_sec2 hKconv hKcomp hKint hKsym).comp
      (f := fun t : ℝ => (U, t))
      (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨hU, ht⟩)
  have hpos := volume_K2_pos hKconv hKcomp hKint hKsym hU
  have hmem : (volume (K2 K U)).toReal / 4 ∈
      Icc ((volume (S2 K U (Real.pi / 2))).toReal) ((volume (S2 K U 0)).toReal) := by
    rw [sec2_pi_div_two, sec2_zero hKcomp hKsym hU]
    exact ⟨by linarith, by linarith⟩
  rcases intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ Real.pi / 2) hcont hmem with
    ⟨t, ht, hteq⟩
  dsimp only at hteq
  refine ⟨t, ⟨?_, ?_⟩, hteq⟩
  · refine lt_of_le_of_ne ht.1 ?_
    rintro rfl
    rw [sec2_zero hKcomp hKsym hU] at hteq
    linarith
  · refine lt_of_le_of_ne ht.2 ?_
    rintro rfl
    rw [sec2_pi_div_two] at hteq
    linarith

noncomputable def tStar {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    (U : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := by
  classical
  exact if hU : U ∈ SO3Set then Classical.choose (exists_tStar hKconv hKcomp hKint hKsym hU) else 0

lemma tStar_mem {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    tStar hKconv hKcomp hKint hKsym U ∈ Ioo 0 (Real.pi / 2) := by
  classical
  simp only [tStar, dif_pos hU]
  exact (Classical.choose_spec (exists_tStar hKconv hKcomp hKint hKsym hU)).1

lemma tStar_eq {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    (volume (S2 K U (tStar hKconv hKcomp hKint hKsym U))).toReal =
      (volume (K2 K U)).toReal / 4 := by
  classical
  simp only [tStar, dif_pos hU]
  exact (Classical.choose_spec (exists_tStar hKconv hKcomp hKint hKsym hU)).2

lemma tStar_unique {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) {t : ℝ}
    (ht : t ∈ Icc 0 (Real.pi / 2))
    (heq : (volume (S2 K U t)).toReal = (volume (K2 K U)).toReal / 4) :
    t = tStar hKconv hKcomp hKint hKsym U := by
  have hanti := strictAntiOn_sec2 hKconv hKcomp hKint hKsym hU
  have ht0 := tStar_mem hKconv hKcomp hKint hKsym hU
  have heq0 := tStar_eq hKconv hKcomp hKint hKsym hU
  exact hanti.injOn ht ⟨ht0.1.le, ht0.2.le⟩ (heq.trans heq0.symm)

lemma continuousOn_tStar {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K) :
    ContinuousOn (tStar hKconv hKcomp hKint hKsym) SO3Set := by
  refine continuousOn_unique_root_anti (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    (continuousOn_sec2 hKconv hKcomp hKint hKsym)
    ((continuousOn_area2 hKconv hKcomp hKint hKsym).div_const 4)
    (fun U hU => strictAntiOn_sec2 hKconv hKcomp hKint hKsym hU)
    (fun U hU => let h := tStar_mem hKconv hKcomp hKint hKsym hU; ⟨h.1.le, h.2.le⟩)
    (fun U hU => tStar_eq hKconv hKcomp hKint hKsym hU)

/-! ## Equivariance of `tStar` and 2D normals `w1, w2` -/

noncomputable def w1 (U : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : E3 :=
  Real.cos t • row U 1 + Real.sin t • row U 2

noncomputable def w2 (U : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : E3 :=
  Real.cos t • row U 1 - Real.sin t • row U 2

lemma w1_w2_orth {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) (t : ℝ) :
    ‖w1 U t‖ = 1 ∧ ‖w2 U t‖ = 1 ∧
    inner ℝ (row U 0) (w1 U t) = 0 ∧ inner ℝ (row U 0) (w2 U t) = 0 := by
  have h11 : ‖row U 1‖ = 1 := norm_row U hU 1
  have h22 : ‖row U 2‖ = 1 := norm_row U hU 2
  have h12 : inner ℝ (row U 1) (row U 2) = 0 := by simpa using inner_row_eq U hU 1 2
  have h21 : inner ℝ (row U 2) (row U 1) = 0 := by simpa using inner_row_eq U hU 2 1
  have h01 : inner ℝ (row U 0) (row U 1) = 0 := by simpa using inner_row_eq U hU 0 1
  have h02 : inner ℝ (row U 0) (row U 2) = 0 := by simpa using inner_row_eq U hU 0 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsq : ‖w1 U t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w1, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, h11, h22, h12, h21, conj_trivial]
      have := Real.cos_sq_add_sin_sq t
      nlinarith
    nlinarith [norm_nonneg (w1 U t)]
  · have hsq : ‖w2 U t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w2, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, h11, h22, h12, h21, conj_trivial]
      have := Real.cos_sq_add_sin_sq t
      nlinarith
    nlinarith [norm_nonneg (w2 U t)]
  · simp [w1, inner_add_right, inner_smul_right, h01, h02]
  · simp [w2, inner_sub_right, inner_smul_right, h01, h02]

lemma embed_image_K2 {K : Set E3} {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    embed (row U 1) (row U 2) '' K2 K U = K ∩ {x : E3 | inner ℝ (row U 0) x = 0} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨hy, ?_⟩
    have hmem : embed (row U 1) (row U 2) y ∈ Set.range (embed (row U 1) (row U 2)) := ⟨y, rfl⟩
    rwa [range_embed_eq_plane U hU] at hmem
  · rintro ⟨hxK, hxP⟩
    rw [← range_embed_eq_plane U hU] at hxP
    rcases hxP with ⟨y, rfl⟩
    exact ⟨y, hxK, rfl⟩

lemma embed_image_S2 {K : Set E3} {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) (t : ℝ) :
    embed (row U 1) (row U 2) '' S2 K U t =
      K ∩ {x : E3 | inner ℝ (row U 0) x = 0 ∧ 0 < inner ℝ (w1 U t) x ∧
        0 < inner ℝ (w2 U t) x} := by
  have h11 : inner ℝ (row U 1) (row U 1) = 1 := by simpa using inner_row_eq U hU 1 1
  have h22 : inner ℝ (row U 2) (row U 2) = 1 := by simpa using inner_row_eq U hU 2 2
  have h12 : inner ℝ (row U 1) (row U 2) = 0 := by simpa using inner_row_eq U hU 1 2
  have h21 : inner ℝ (row U 2) (row U 1) = 0 := by simpa using inner_row_eq U hU 2 1
  have hw1 : ∀ y : E2, inner ℝ (w1 U t) (embed (row U 1) (row U 2) y) =
      y 0 * Real.cos t + y 1 * Real.sin t := by
    intro y
    simp only [w1, embed, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, h11, h22, h12, h21, conj_trivial]
    ring
  have hw2 : ∀ y : E2, inner ℝ (w2 U t) (embed (row U 1) (row U 2) y) =
      y 0 * Real.cos t - y 1 * Real.sin t := by
    intro y
    simp only [w2, embed, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_add_right,
      inner_smul_left, inner_smul_right, h11, h22, h12, h21, conj_trivial]
    ring
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hxP : inner ℝ (row U 0) (embed (row U 1) (row U 2) y) = 0 := by
      have hmem : embed (row U 1) (row U 2) y ∈ Set.range (embed (row U 1) (row U 2)) := ⟨y, rfl⟩
      rwa [range_embed_eq_plane U hU] at hmem
    refine ⟨hy.1, hxP, ?_, ?_⟩
    · rw [hw1]; exact hy.2.1
    · rw [hw2]; exact hy.2.2
  · rintro ⟨hxK, hxP, h1, h2⟩
    have hxR : x ∈ Set.range (embed (row U 1) (row U 2)) := by
      rw [range_embed_eq_plane U hU]; exact hxP
    rcases hxR with ⟨y, rfl⟩
    refine ⟨y, ⟨hxK, ?_, ?_⟩, rfl⟩
    · rw [← hw1]; exact h1
    · rw [← hw2]; exact h2

lemma tStar_g1 {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    tStar hKconv hKcomp hKint hKsym (Matrix.of ![-U 0, U 1, -U 2]) =
      tStar hKconv hKcomp hKint hKsym U := by
  set U' := Matrix.of ![-U 0, U 1, -U 2]
  have hU' : U' ∈ SO3Set := g1_mem U hU
  set t := tStar hKconv hKcomp hKint hKsym U
  have ht := tStar_mem hKconv hKcomp hKint hKsym hU
  symm
  refine tStar_unique hKconv hKcomp hKint hKsym hU' ⟨ht.1.le, ht.2.le⟩ ?_
  have hr := row_g1 U
  have hr0 : row U' 0 = -row U 0 := hr.1
  have hplane : K ∩ {x : E3 | inner ℝ (row U' 0) x = 0} =
      K ∩ {x : E3 | inner ℝ (row U 0) x = 0} := by
    ext x; simp [hr0, inner_neg_left]
  have hw1' : w1 U' t = w2 U t := by
    simp [U', w1, w2, hr.2.1, hr.2.2, smul_neg, sub_eq_add_neg]
  have hw2' : w2 U' t = w1 U t := by
    simp [U', w1, w2, hr.2.1, hr.2.2, smul_neg, sub_neg_eq_add]
  have hS : K ∩ {x : E3 | inner ℝ (row U' 0) x = 0 ∧ 0 < inner ℝ (w1 U' t) x ∧
      0 < inner ℝ (w2 U' t) x} =
      K ∩ {x : E3 | inner ℝ (row U 0) x = 0 ∧ 0 < inner ℝ (w1 U t) x ∧
        0 < inner ℝ (w2 U t) x} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, hr0, inner_neg_left, neg_eq_zero, hw1', hw2']
    tauto
  rcases hausdorffMeasure_E2_eq_smul_volume with ⟨c, hc0, hcT, hc⟩
  have hiso := isometry_embed (norm_row U hU 1) (norm_row U hU 2)
    (by simpa using inner_row_eq U hU 1 2)
  have hiso' := isometry_embed (norm_row U' hU' 1) (norm_row U' hU' 2)
    (by simpa using inner_row_eq U' hU' 1 2)
  have hK_eq : volume (K2 K U') = volume (K2 K U) := by
    have h1 : c * volume (K2 K U') = c * volume (K2 K U) := by
      calc c * volume (K2 K U')
          = μH[2] (K2 K U') := by rw [hc]; rfl
        _ = μH[2] (embed (row U' 1) (row U' 2) '' K2 K U') :=
            (hiso'.hausdorffMeasure_image (Or.inl (by norm_num)) _).symm
        _ = μH[2] (K ∩ {x : E3 | inner ℝ (row U' 0) x = 0}) := by rw [embed_image_K2 hU']
        _ = μH[2] (K ∩ {x : E3 | inner ℝ (row U 0) x = 0}) := by rw [hplane]
        _ = μH[2] (embed (row U 1) (row U 2) '' K2 K U) := by rw [embed_image_K2 hU]
        _ = μH[2] (K2 K U) := hiso.hausdorffMeasure_image (Or.inl (by norm_num)) _
        _ = c * volume (K2 K U) := by rw [hc]; rfl
    exact (ENNReal.mul_right_inj hc0 hcT).1 h1
  have hS_eq : volume (S2 K U' t) = volume (S2 K U t) := by
    have h1 : c * volume (S2 K U' t) = c * volume (S2 K U t) := by
      calc c * volume (S2 K U' t)
          = μH[2] (S2 K U' t) := by rw [hc]; rfl
        _ = μH[2] (embed (row U' 1) (row U' 2) '' S2 K U' t) :=
            (hiso'.hausdorffMeasure_image (Or.inl (by norm_num)) _).symm
        _ = μH[2] (K ∩ {x : E3 | inner ℝ (row U' 0) x = 0 ∧ 0 < inner ℝ (w1 U' t) x ∧
              0 < inner ℝ (w2 U' t) x}) := by rw [embed_image_S2 hU' t]
        _ = μH[2] (K ∩ {x : E3 | inner ℝ (row U 0) x = 0 ∧ 0 < inner ℝ (w1 U t) x ∧
              0 < inner ℝ (w2 U t) x}) := by rw [hS]
        _ = μH[2] (embed (row U 1) (row U 2) '' S2 K U t) := by rw [embed_image_S2 hU t]
        _ = μH[2] (S2 K U t) := hiso.hausdorffMeasure_image (Or.inl (by norm_num)) _
        _ = c * volume (S2 K U t) := by rw [hc]; rfl
    exact (ENNReal.mul_right_inj hc0 hcT).1 h1
  rw [hS_eq, hK_eq]
  exact tStar_eq hKconv hKcomp hKint hKsym hU

lemma tStar_g2 {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    tStar hKconv hKcomp hKint hKsym (Matrix.of ![U 0, U 2, -U 1]) =
      Real.pi / 2 - tStar hKconv hKcomp hKint hKsym U := by
  set U' := Matrix.of ![U 0, U 2, -U 1]
  have hU' : U' ∈ SO3Set := g2_mem U hU
  set t := tStar hKconv hKcomp hKint hKsym U
  have ht := tStar_mem hKconv hKcomp hKint hKsym hU
  symm
  refine tStar_unique hKconv hKcomp hKint hKsym hU' ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_
  have hr := row_g2 U
  have hr0 : row U' 0 = row U 0 := hr.1
  have hplane : K ∩ {x : E3 | inner ℝ (row U' 0) x = 0} =
      K ∩ {x : E3 | inner ℝ (row U 0) x = 0} := by
    simp [hr0]
  have hw1' : w1 U' (Real.pi / 2 - t) = -w2 U t := by
    simp only [U', w1, w2, hr.2.1, hr.2.2, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      smul_neg, neg_sub]
    abel
  have hw2' : w2 U' (Real.pi / 2 - t) = w1 U t := by
    simp only [U', w1, w2, hr.2.1, hr.2.2, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      smul_neg, sub_neg_eq_add]
    abel
  rcases hausdorffMeasure_E2_eq_smul_volume with ⟨c, hc0, hcT, hc⟩
  have hiso := isometry_embed (norm_row U hU 1) (norm_row U hU 2)
    (by simpa using inner_row_eq U hU 1 2)
  have hiso' := isometry_embed (norm_row U' hU' 1) (norm_row U' hU' 2)
    (by simpa using inner_row_eq U' hU' 1 2)
  set P : Set E3 := K ∩ {x : E3 | inner ℝ (row U 0) x = 0} with hP_def
  have hP_sym : ∀ x ∈ P, -x ∈ P := by
    rintro x ⟨hxK, hx0⟩
    have hx0' : inner ℝ (row U 0) x = 0 := hx0
    exact ⟨hKsym x hxK, by simp [inner_neg_right, hx0']⟩
  have hP_fin : μH[2] P ≠ ⊤ := by
    have h1 : μH[2] P = c * volume (K2 K U) := by
      rw [hP_def, ← embed_image_K2 hU, hiso.hausdorffMeasure_image (Or.inl (by norm_num)), hc]; rfl
    rw [h1]
    exact ENNReal.mul_ne_top hcT (volume_K2_ne_top hKcomp hU)
  have hw1_0 : inner ℝ (w1 U t) (row U 0) = 0 := by
    rw [real_inner_comm]; exact (w1_w2_orth hU t).2.2.1
  have hw2_0 : inner ℝ (w2 U t) (row U 0) = 0 := by
    rw [real_inner_comm]; exact (w1_w2_orth hU t).2.2.2
  have hlin1 : LinearIndependent ℝ ![row U 0, w1 U t] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 = 0 := by
      have := congrArg (inner ℝ (row U 0)) hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, inner_add_right, inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq, norm_row U hU 0, (w1_w2_orth hU t).2.2.1] at this
      linarith
    have h1 : g 1 = 0 := by
      have := congrArg (inner ℝ (w1 U t)) hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, inner_add_right, inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq, (w1_w2_orth hU t).1, hw1_0] at this
      linarith
    intro i; fin_cases i <;> assumption
  have hlin2 : LinearIndependent ℝ ![row U 0, w2 U t] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 = 0 := by
      have := congrArg (inner ℝ (row U 0)) hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, inner_add_right, inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq, norm_row U hU 0, (w1_w2_orth hU t).2.2.2] at this
      linarith
    have h1 : g 1 = 0 := by
      have := congrArg (inner ℝ (w2 U t)) hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, inner_add_right, inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq, (w1_w2_orth hU t).2.1, hw2_0] at this
      linarith
    intro i; fin_cases i <;> assumption
  have hnull1 : μH[2] (P ∩ {x : E3 | inner ℝ (w1 U t) x = 0}) = 0 :=
    line_null (row U 0) (w1 U t) hlin1 K
  have hnull2 : μH[2] (P ∩ {x : E3 | inner ℝ (w2 U t) x = 0}) = 0 :=
    line_null (row U 0) (w2 U t) hlin2 K
  have hhalf1 : (μH[2] (P ∩ {x : E3 | 0 < inner ℝ (w1 U t) x})).toReal = (μH[2] P).toReal / 2 := by
    have hsp := split_meas (μH[2]) P (w1 U t) hnull1
    have hsym : μH[2] (P ∩ {x : E3 | 0 < inner ℝ (w1 U t) x}) =
        μH[2] (P ∩ {x : E3 | inner ℝ (w1 U t) x < 0}) := by
      rw [← haus_neg]
      congr 1
      ext x
      simp only [Set.mem_neg, mem_inter_iff, mem_ofPred_eq, inner_neg_right]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by simpa using hP_sym _ h1, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨hP_sym _ h1, by linarith⟩⟩
    have hr1 := toReal_add_eq hsp hP_fin
    have hr2 := congrArg ENNReal.toReal hsym
    linarith
  have hsplit2 : μH[2] ((P ∩ {x : E3 | 0 < inner ℝ (w1 U t) x}) ∩ {x : E3 | 0 < inner ℝ (w2 U t) x}) +
      μH[2] ((P ∩ {x : E3 | 0 < inner ℝ (w1 U t) x}) ∩ {x : E3 | inner ℝ (w2 U t) x < 0}) =
      μH[2] (P ∩ {x : E3 | 0 < inner ℝ (w1 U t) x}) :=
    split_meas (μH[2]) _ (w2 U t)
      (measure_mono_null (inter_subset_inter_left _ inter_subset_left) hnull2)
  have hfin_half : μH[2] (P ∩ {x : E3 | 0 < inner ℝ (w1 U t) x}) ≠ ⊤ :=
    ne_top_of_le_ne_top hP_fin (measure_mono inter_subset_left)
  have hsum_real := toReal_add_eq hsplit2 hfin_half
  have hQ1 : (P ∩ {x : E3 | 0 < inner ℝ (w1 U t) x}) ∩ {x : E3 | 0 < inner ℝ (w2 U t) x} =
      embed (row U 1) (row U 2) '' S2 K U t := by
    rw [embed_image_S2 hU t]
    ext x; simp only [P, mem_inter_iff, mem_ofPred_eq]; tauto
  have hQ2 : (P ∩ {x : E3 | 0 < inner ℝ (w1 U t) x}) ∩ {x : E3 | inner ℝ (w2 U t) x < 0} =
      embed (row U' 1) (row U' 2) '' S2 K U' (Real.pi / 2 - t) := by
    rw [embed_image_S2 hU' (Real.pi / 2 - t)]
    ext x
    simp only [P, hr0, hw1', hw2', mem_inter_iff, mem_ofPred_eq, inner_neg_left]
    constructor
    · rintro ⟨⟨⟨hK, h0⟩, h1⟩, h2⟩; exact ⟨hK, h0, by linarith, h1⟩
    · rintro ⟨hK, h0, h2, h1⟩; exact ⟨⟨⟨hK, h0⟩, h1⟩, by linarith⟩
  rw [hQ1, hQ2, hiso.hausdorffMeasure_image (Or.inl (by norm_num)),
    hiso'.hausdorffMeasure_image (Or.inl (by norm_num)), hhalf1] at hsum_real
  have hμP : (μH[2] P).toReal = c.toReal * (volume (K2 K U)).toReal := by
    have h1 : μH[2] P = c * volume (K2 K U) := by
      rw [hP_def, ← embed_image_K2 hU, hiso.hausdorffMeasure_image (Or.inl (by norm_num)), hc]; rfl
    rw [h1, ENNReal.toReal_mul]
  have hμP' : (μH[2] P).toReal = c.toReal * (volume (K2 K U')).toReal := by
    have h1 : μH[2] P = c * volume (K2 K U') := by
      rw [← hplane, ← embed_image_K2 hU',
        hiso'.hausdorffMeasure_image (Or.inl (by norm_num)), hc]; rfl
    rw [h1, ENNReal.toReal_mul]
  have hμS1 : (μH[2] (S2 K U t)).toReal = c.toReal * (volume (S2 K U t)).toReal := by
    rw [hc]; exact ENNReal.toReal_mul
  have hμS2 : (μH[2] (S2 K U' (Real.pi / 2 - t))).toReal =
      c.toReal * (volume (S2 K U' (Real.pi / 2 - t))).toReal := by
    rw [hc]; exact ENNReal.toReal_mul
  rw [hμS1, hμS2, tStar_eq hKconv hKcomp hKint hKsym hU] at hsum_real
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hcT
  have hK_eq : (volume (K2 K U')).toReal = (volume (K2 K U)).toReal := by
    nlinarith
  rw [hμP] at hsum_real
  nlinarith

/-! ## Step 2: 3D tilting angle `alphaStar` -/

noncomputable def nVec (u w : E3) (α : ℝ) : E3 :=
  Real.cos α • w + Real.sin α • u

def H3set (K : Set E3) (u w : E3) (α : ℝ) : Set E3 :=
  K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (nVec u w α) x}

lemma norm_nVec {u w : E3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : inner ℝ u w = 0) (α : ℝ) :
    ‖nVec u w α‖ = 1 := by
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm, huw]
  have hsq : ‖nVec u w α‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [nVec, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hu, hw, huw, hwu, conj_trivial]
    have := Real.cos_sq_add_sin_sq α
    nlinarith
  nlinarith [norm_nonneg (nVec u w α)]

lemma measurableSet_H3set {K : Set E3} (hKcomp : IsCompact K) (u w : E3) (α : ℝ) :
    MeasurableSet (H3set K u w α) := by
  have ho1 : IsOpen {x : E3 | 0 < inner ℝ u x} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have ho2 : IsOpen {x : E3 | 0 < inner ℝ (nVec u w α) x} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  exact hKcomp.isClosed.measurableSet.inter (ho1.inter ho2).measurableSet

lemma continuousOn_vol3 {K : Set E3} (hKcomp : IsCompact K) :
    ContinuousOn (fun q : (E3 × E3) × ℝ => (volume (H3set K q.1.1 q.1.2 q.2)).toReal)
      (Orth2Set ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro q₀ hq₀
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
  intro u hu
  have h_eq : ∀ q : (E3 × E3) × ℝ,
      (volume (H3set K q.1.1 q.1.2 q.2)).toReal =
      ∫ x : E3, (H3set K q.1.1 q.1.2 q.2).indicator (1 : E3 → ℝ) x := by
    intro q
    rw [integral_indicator_one (measurableSet_H3set hKcomp q.1.1 q.1.2 q.2)]
    rfl
  have hu_val : Tendsto u atTop (𝓝 q₀) := tendsto_nhds_of_tendsto_nhdsWithin hu
  change Tendsto (fun n => (volume (H3set K (u n).1.1 (u n).1.2 (u n).2)).toReal) atTop _
  simp_rw [h_eq]
  refine tendsto_integral_of_dominated_convergence
    (bound := K.indicator (fun _ => (1 : ℝ))) ?_ ?_ ?_ ?_
  · intro n
    exact aestronglyMeasurable_const.indicator
      (measurableSet_H3set hKcomp (u n).1.1 (u n).1.2 (u n).2)
  · exact (integrableOn_const hKcomp.measure_lt_top.ne).integrable_indicator
      hKcomp.isClosed.measurableSet
  · intro n
    filter_upwards with x
    by_cases hx : x ∈ H3set K (u n).1.1 (u n).1.2 (u n).2
    · simp [hx, hx.1]
    · by_cases hxK : x ∈ K <;> simp [hx, hxK]
  · have hu0_ne : q₀.1.1 ≠ 0 := by
      intro h; have := hq₀.1.1; simp [h] at this
    have hn0_ne : nVec q₀.1.1 q₀.1.2 q₀.2 ≠ 0 := by
      intro h
      have := norm_nVec hq₀.1.1 hq₀.1.2.1 hq₀.1.2.2 q₀.2
      simp [h] at this
    have hp1 : volume {x : E3 | inner ℝ q₀.1.1 x = 0} = 0 := by
      have := plane_null q₀.1.1 hu0_ne univ
      simpa using this
    have hp2 : volume {x : E3 | inner ℝ (nVec q₀.1.1 q₀.1.2 q₀.2) x = 0} = 0 := by
      have := plane_null (nVec q₀.1.1 q₀.1.2 q₀.2) hn0_ne univ
      simpa using this
    have hp1_ae : ∀ᵐ (x : E3) ∂volume, inner ℝ q₀.1.1 x ≠ 0 := by
      rw [ae_iff]; simpa using hp1
    have hp2_ae : ∀ᵐ (x : E3) ∂volume, inner ℝ (nVec q₀.1.1 q₀.1.2 q₀.2) x ≠ 0 := by
      rw [ae_iff]; simpa using hp2
    filter_upwards [hp1_ae, hp2_ae] with x hx1 hx2
    have hu1 : Tendsto (fun n => (u n).1.1) atTop (𝓝 q₀.1.1) :=
      (continuous_fst.comp continuous_fst).tendsto q₀ |>.comp hu_val
    have hu2 : Tendsto (fun n => (u n).1.2) atTop (𝓝 q₀.1.2) :=
      (continuous_snd.comp continuous_fst).tendsto q₀ |>.comp hu_val
    have hα : Tendsto (fun n => (u n).2) atTop (𝓝 q₀.2) :=
      continuous_snd.tendsto q₀ |>.comp hu_val
    have hn : Tendsto (fun n => nVec (u n).1.1 (u n).1.2 (u n).2) atTop
        (𝓝 (nVec q₀.1.1 q₀.1.2 q₀.2)) :=
      ((Real.continuous_cos.tendsto _ |>.comp hα).smul hu2).add
        ((Real.continuous_sin.tendsto _ |>.comp hα).smul hu1)
    have hi1 : Tendsto (fun n => inner ℝ (u n).1.1 x) atTop (𝓝 (inner ℝ q₀.1.1 x)) :=
      hu1.inner tendsto_const_nhds
    have hi2 : Tendsto (fun n => inner ℝ (nVec (u n).1.1 (u n).1.2 (u n).2) x) atTop
        (𝓝 (inner ℝ (nVec q₀.1.1 q₀.1.2 q₀.2) x)) :=
      hn.inner tendsto_const_nhds
    by_cases hxH : x ∈ H3set K q₀.1.1 q₀.1.2 q₀.2
    · have hev1 : ∀ᶠ n in atTop, 0 < inner ℝ (u n).1.1 x :=
        hi1.eventually (Ioi_mem_nhds hxH.2.1)
      have hev2 : ∀ᶠ n in atTop, 0 < inner ℝ (nVec (u n).1.1 (u n).1.2 (u n).2) x :=
        hi2.eventually (Ioi_mem_nhds hxH.2.2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev1, hev2] with n h1' h2'
      have hn' : x ∈ H3set K (u n).1.1 (u n).1.2 (u n).2 := ⟨hxH.1, h1', h2'⟩
      simp [hxH, hn']
    · have hnot : x ∉ K ∨ inner ℝ q₀.1.1 x < 0 ∨
          inner ℝ (nVec q₀.1.1 q₀.1.2 q₀.2) x < 0 := by
        by_contra h
        push Not at h
        have h1 : 0 < inner ℝ q₀.1.1 x := lt_of_le_of_ne h.2.1 (Ne.symm hx1)
        have h2 : 0 < inner ℝ (nVec q₀.1.1 q₀.1.2 q₀.2) x :=
          lt_of_le_of_ne h.2.2 (Ne.symm hx2)
        exact hxH ⟨h.1, h1, h2⟩
      have hev_not : ∀ᶠ n in atTop, x ∉ H3set K (u n).1.1 (u n).1.2 (u n).2 := by
        rcases hnot with hnotK | hneg1 | hneg2
        · exact Eventually.of_forall fun n hmem => hnotK hmem.1
        · filter_upwards [hi1.eventually (Iio_mem_nhds hneg1)] with n hn hmem
          linarith [hmem.2.1]
        · filter_upwards [hi2.eventually (Iio_mem_nhds hneg2)] with n hn hmem
          linarith [hmem.2.2]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_not] with n hn
      simp [hxH, hn]

lemma strictMonoOn_vol3 {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {p : E3 × E3} (hp : p ∈ Orth2Set) :
    StrictMonoOn (fun α => (volume (H3set K p.1 p.2 α)).toReal)
      (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  rcases exists_ball_subset_K hKconv hKint hKsym with ⟨δ, hδ, hKδ⟩
  have hp21 : inner ℝ p.2 p.1 = 0 := by rw [real_inner_comm, hp.2.2]
  intro α₁ hα₁ α₂ hα₂ hlt
  have hsub : H3set K p.1 p.2 α₁ ⊆ H3set K p.1 p.2 α₂ := by
    intro x hx
    refine ⟨hx.1, hx.2.1, ?_⟩
    by_cases hleft : α₁ = -(Real.pi / 2)
    · exfalso
      have h2 := hx.2.2
      rw [hleft] at h2
      simp only [nVec, Real.cos_neg, Real.cos_pi_div_two, zero_smul, Real.sin_neg,
        Real.sin_pi_div_two, zero_add, neg_smul, one_smul, inner_neg_left] at h2
      linarith [hx.2.1]
    · have hα₁_gt : -(Real.pi / 2) < α₁ := lt_of_le_of_ne hα₁.1 (Ne.symm hleft)
      have hcos1 : 0 < Real.cos α₁ := Real.cos_pos_of_mem_Ioo ⟨hα₁_gt, by linarith [hα₂.2]⟩
      have hcos2 : 0 ≤ Real.cos α₂ := Real.cos_nonneg_of_mem_Icc hα₂
      have hsin_diff : 0 < Real.sin (α₂ - α₁) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα₂.2])
      have hid : Real.cos α₁ * inner ℝ (nVec p.1 p.2 α₂) x =
          Real.cos α₂ * inner ℝ (nVec p.1 p.2 α₁) x +
            Real.sin (α₂ - α₁) * inner ℝ p.1 x := by
        simp only [nVec, inner_add_left, inner_smul_left, conj_trivial]
        rw [Real.sin_sub]
        ring
      have hpos : 0 < Real.cos α₁ * inner ℝ (nVec p.1 p.2 α₂) x := by
        rw [hid]
        have h1 : 0 ≤ Real.cos α₂ * inner ℝ (nVec p.1 p.2 α₁) x :=
          mul_nonneg hcos2 hx.2.2.le
        have h2 : 0 < Real.sin (α₂ - α₁) * inner ℝ p.1 x :=
          mul_pos hsin_diff hx.2.1
        linarith
      exact (mul_pos_iff_of_pos_left hcos1).1 hpos
  set θ := (α₁ + α₂) / 2 with hθ_def
  set x₀ : E3 := (δ / 2) • (Real.cos θ • p.1 - Real.sin θ • p.2)
  set W : Set E3 := Metric.ball (0 : E3) δ ∩
    {x : E3 | 0 < inner ℝ p.1 x} ∩
    {x : E3 | 0 < inner ℝ (nVec p.1 p.2 α₂) x} ∩
    {x : E3 | inner ℝ (nVec p.1 p.2 α₁) x < 0}
  have hW_open : IsOpen W :=
    ((Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))).inter
      (isOpen_lt continuous_const (continuous_const.inner continuous_id))).inter
      (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
  have hx₀_mem : x₀ ∈ W := by
    have hnorm : ‖x₀‖ = δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hsq : ‖Real.cos θ • p.1 - Real.sin θ • p.2‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, hp.1, hp.2.1, hp.2.2, hp21, conj_trivial]
        have := Real.cos_sq_add_sin_sq θ
        nlinarith
      have h1 : ‖Real.cos θ • p.1 - Real.sin θ • p.2‖ = 1 := by
        nlinarith [norm_nonneg (Real.cos θ • p.1 - Real.sin θ • p.2)]
      rw [h1, mul_one]
    have hi_u : inner ℝ p.1 x₀ = (δ / 2) * Real.cos θ := by
      simp only [x₀, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hp.1, hp.2.2]
      ring
    have hi_n : ∀ α : ℝ, inner ℝ (nVec p.1 p.2 α) x₀ = (δ / 2) * Real.sin (α - θ) := by
      intro α
      simp only [x₀, nVec, inner_smul_right, inner_sub_right, inner_add_left, inner_smul_left,
        real_inner_self_eq_norm_sq, hp.1, hp.2.1, hp.2.2, hp21, conj_trivial]
      rw [Real.sin_sub]
      ring
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, hnorm]; linarith
    · simp only [mem_ofPred_eq, hi_u]
      exact mul_pos (by positivity)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₁.1, hθ_def], by linarith [hα₂.2, hθ_def]⟩)
    · simp only [mem_ofPred_eq, hi_n]
      exact mul_pos (by positivity)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_def])
          (by linarith [hα₁.1, hα₂.2, Real.pi_pos, hθ_def]))
    · simp only [mem_ofPred_eq, hi_n]
      have hneg : Real.sin (α₁ - θ) = -Real.sin (θ - α₁) := by
        rw [← Real.sin_neg]; congr 1; ring
      rw [hneg]
      have hpos : 0 < δ / 2 * Real.sin (θ - α₁) :=
        mul_pos (by positivity)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_def])
            (by linarith [hα₁.1, hα₂.2, Real.pi_pos, hθ_def]))
      linarith
  have hW_sub : W ⊆ H3set K p.1 p.2 α₂ \ H3set K p.1 p.2 α₁ := by
    intro x hx
    refine ⟨⟨hKδ hx.1.1.1, hx.1.1.2, hx.1.2⟩, fun hmem => ?_⟩
    have hlt' : inner ℝ (nVec p.1 p.2 α₁) x < 0 := hx.2
    linarith [hmem.2.2]
  have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨x₀, hx₀_mem⟩
  have hfin2 : volume (H3set K p.1 p.2 α₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hKcomp.measure_lt_top.ne (measure_mono inter_subset_left)
  have hlt_meas : volume (H3set K p.1 p.2 α₁) < volume (H3set K p.1 p.2 α₂) := by
    have hdiff : volume (H3set K p.1 p.2 α₂) =
        volume (H3set K p.1 p.2 α₁) + volume (H3set K p.1 p.2 α₂ \ H3set K p.1 p.2 α₁) := by
      rw [← measure_union disjoint_sdiff_self_right
        ((measurableSet_H3set hKcomp p.1 p.2 α₂).diff (measurableSet_H3set hKcomp p.1 p.2 α₁)),
        union_sdiff_cancel hsub]
    rw [hdiff]
    have hpos_diff : 0 < volume (H3set K p.1 p.2 α₂ \ H3set K p.1 p.2 α₁) :=
      lt_of_lt_of_le hW_pos (measure_mono hW_sub)
    have hfin1 : volume (H3set K p.1 p.2 α₁) ≠ ⊤ := ne_top_of_le_ne_top hfin2 (measure_mono hsub)
    exact ENNReal.lt_add_right hfin1 hpos_diff.ne'
  exact ENNReal.toReal_strict_mono hfin2 hlt_meas

lemma vol3_neg_pi_div_two {K : Set E3} (u w : E3) :
    (volume (H3set K u w (-(Real.pi / 2)))).toReal = 0 := by
  have hempty : H3set K u w (-(Real.pi / 2)) = ∅ := by
    ext x
    simp only [H3set, nVec, Real.cos_neg, Real.cos_pi_div_two, zero_smul, Real.sin_neg,
      Real.sin_pi_div_two, zero_add, neg_smul, one_smul, inner_neg_left, mem_inter_iff,
      mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ h1 h2
    linarith
  simp [hempty]

lemma vol_half_K {K : Set E3} (hKcomp : IsCompact K) (hKsym : ∀ x ∈ K, -x ∈ K)
    {u : E3} (hu : u ≠ 0) :
    (volume (K ∩ {x : E3 | 0 < inner ℝ u x})).toReal = (volume K).toReal / 2 := by
  have hsp := split_meas volume K u (plane_null u hu K)
  have hsym : volume (K ∩ {x : E3 | 0 < inner ℝ u x}) =
      volume (K ∩ {x : E3 | inner ℝ u x < 0}) := by
    rw [← vol_neg]
    congr 1
    ext x
    simp only [Set.mem_neg, mem_inter_iff, mem_ofPred_eq, inner_neg_right]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by simpa using hKsym _ h1, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨hKsym _ h1, by linarith⟩⟩
  have hr1 := toReal_add_eq hsp hKcomp.measure_lt_top.ne
  have hr2 := congrArg ENNReal.toReal hsym
  linarith

lemma vol3_pi_div_two {K : Set E3} (hKcomp : IsCompact K) (hKsym : ∀ x ∈ K, -x ∈ K)
    {u w : E3} (hu : u ≠ 0) :
    (volume (H3set K u w (Real.pi / 2))).toReal = (volume K).toReal / 2 := by
  have heq : H3set K u w (Real.pi / 2) = K ∩ {x : E3 | 0 < inner ℝ u x} := by
    ext x
    simp [H3set, nVec, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [heq]
  exact vol_half_K hKcomp hKsym hu

lemma exists_alphaStar {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {p : E3 × E3} (hp : p ∈ Orth2Set) :
    ∃ α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      (volume (H3set K p.1 p.2 α)).toReal = (volume K).toReal / 4 := by
  have hu_ne : p.1 ≠ 0 := by intro h; have := hp.1; simp [h] at this
  have hcont : ContinuousOn (fun α => (volume (H3set K p.1 p.2 α)).toReal)
      (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    (continuousOn_vol3 hKcomp).comp (f := fun α : ℝ => (p, α))
      (continuousOn_const.prodMk continuousOn_id) (fun α hα => ⟨hp, hα⟩)
  rcases exists_ball_subset_K hKconv hKint hKsym with ⟨δ, hδ, hKδ⟩
  have hKpos : 0 < (volume K).toReal :=
    ENNReal.toReal_pos
      (lt_of_lt_of_le (Metric.measure_ball_pos volume 0 hδ) (measure_mono hKδ)).ne'
      hKcomp.measure_lt_top.ne
  have hmem : (volume K).toReal / 4 ∈
      Icc ((volume (H3set K p.1 p.2 (-(Real.pi / 2)))).toReal)
        ((volume (H3set K p.1 p.2 (Real.pi / 2))).toReal) := by
    rw [vol3_neg_pi_div_two, vol3_pi_div_two hKcomp hKsym hu_ne]
    exact ⟨by linarith, by linarith⟩
  rcases intermediate_value_Icc (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)
      hcont hmem with ⟨α, hα, hαeq⟩
  dsimp only at hαeq
  refine ⟨α, ⟨?_, ?_⟩, hαeq⟩
  · refine lt_of_le_of_ne hα.1 ?_
    rintro rfl
    rw [vol3_neg_pi_div_two] at hαeq
    linarith
  · refine lt_of_le_of_ne hα.2 ?_
    rintro rfl
    rw [vol3_pi_div_two hKcomp hKsym hu_ne] at hαeq
    linarith

noncomputable def alphaStar {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K) (p : E3 × E3) : ℝ := by
  classical
  exact if hp : p ∈ Orth2Set then Classical.choose (exists_alphaStar hKconv hKcomp hKint hKsym hp) else 0

lemma alphaStar_mem {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {p : E3 × E3} (hp : p ∈ Orth2Set) :
    alphaStar hKconv hKcomp hKint hKsym p ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  classical
  simp only [alphaStar, dif_pos hp]
  exact (Classical.choose_spec (exists_alphaStar hKconv hKcomp hKint hKsym hp)).1

lemma alphaStar_eq {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {p : E3 × E3} (hp : p ∈ Orth2Set) :
    (volume (H3set K p.1 p.2 (alphaStar hKconv hKcomp hKint hKsym p))).toReal =
      (volume K).toReal / 4 := by
  classical
  simp only [alphaStar, dif_pos hp]
  exact (Classical.choose_spec (exists_alphaStar hKconv hKcomp hKint hKsym hp)).2

lemma alphaStar_unique {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {p : E3 × E3} (hp : p ∈ Orth2Set) {α : ℝ}
    (hα : α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (heq : (volume (H3set K p.1 p.2 α)).toReal = (volume K).toReal / 4) :
    α = alphaStar hKconv hKcomp hKint hKsym p := by
  have hmono := strictMonoOn_vol3 hKconv hKcomp hKint hKsym hp
  have hα0 := alphaStar_mem hKconv hKcomp hKint hKsym hp
  have heq0 := alphaStar_eq hKconv hKcomp hKint hKsym hp
  exact hmono.injOn hα ⟨hα0.1.le, hα0.2.le⟩ (heq.trans heq0.symm)

lemma continuousOn_alphaStar {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K) :
    ContinuousOn (alphaStar hKconv hKcomp hKint hKsym) Orth2Set := by
  refine continuousOn_unique_root_mono (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)
    (continuousOn_vol3 hKcomp)
    continuousOn_const
    (fun p hp => strictMonoOn_vol3 hKconv hKcomp hKint hKsym hp)
    (fun p hp => let h := alphaStar_mem hKconv hKcomp hKint hKsym hp; ⟨h.1.le, h.2.le⟩)
    (fun p hp => alphaStar_eq hKconv hKcomp hKint hKsym hp)

lemma alphaStar_neg_left {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {u w : E3} (hp : (u, w) ∈ Orth2Set) :
    alphaStar hKconv hKcomp hKint hKsym (-u, w) = -alphaStar hKconv hKcomp hKint hKsym (u, w) := by
  have hp' : (-u, w) ∈ Orth2Set := by
    refine ⟨by simpa using hp.1, hp.2.1, by simp [inner_neg_left, hp.2.2]⟩
  set α := alphaStar hKconv hKcomp hKint hKsym (u, w)
  have hα := alphaStar_mem hKconv hKcomp hKint hKsym hp
  symm
  refine alphaStar_unique hKconv hKcomp hKint hKsym hp' ⟨by linarith [hα.2], by linarith [hα.1]⟩ ?_
  have hn_eq : nVec (-u) w (-α) = nVec u w α := by
    simp [nVec, Real.cos_neg, Real.sin_neg, smul_neg]
  have hu_ne : u ≠ 0 := by intro h; have := hp.1; simp [h] at this
  have hn_ne : nVec u w α ≠ 0 := by
    intro h; have := norm_nVec hp.1 hp.2.1 hp.2.2 α; simp [h] at this
  have hsp := split_meas volume (K ∩ {x : E3 | 0 < inner ℝ (nVec u w α) x}) u
    (measure_mono_null (inter_subset_inter_left _ inter_subset_left) (plane_null u hu_ne K))
  have hfin : volume (K ∩ {x : E3 | 0 < inner ℝ (nVec u w α) x}) ≠ ⊤ :=
    ne_top_of_le_ne_top hKcomp.measure_lt_top.ne (measure_mono inter_subset_left)
  have hsum := toReal_add_eq hsp hfin
  have h1 : (K ∩ {x : E3 | 0 < inner ℝ (nVec u w α) x}) ∩ {x : E3 | 0 < inner ℝ u x} =
      H3set K u w α := by
    ext x; simp only [H3set, mem_inter_iff, mem_ofPred_eq]; tauto
  have h2 : (K ∩ {x : E3 | 0 < inner ℝ (nVec u w α) x}) ∩ {x : E3 | inner ℝ u x < 0} =
      H3set K (-u) w (-α) := by
    ext x
    simp only [H3set, hn_eq, mem_inter_iff, mem_ofPred_eq, inner_neg_left]
    constructor
    · rintro ⟨⟨hK, hn⟩, hu'⟩; exact ⟨hK, by linarith, hn⟩
    · rintro ⟨hK, hu', hn⟩; exact ⟨⟨hK, hn⟩, by linarith⟩
  rw [h1, h2, alphaStar_eq hKconv hKcomp hKint hKsym hp, vol_half_K hKcomp hKsym hn_ne] at hsum
  linarith

lemma alphaStar_neg_right {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {u w : E3} (hp : (u, w) ∈ Orth2Set) :
    alphaStar hKconv hKcomp hKint hKsym (u, -w) = -alphaStar hKconv hKcomp hKint hKsym (u, w) := by
  have hp' : (u, -w) ∈ Orth2Set := by
    refine ⟨hp.1, by simpa using hp.2.1, by simp [inner_neg_right, hp.2.2]⟩
  set α := alphaStar hKconv hKcomp hKint hKsym (u, w)
  have hα := alphaStar_mem hKconv hKcomp hKint hKsym hp
  symm
  refine alphaStar_unique hKconv hKcomp hKint hKsym hp' ⟨by linarith [hα.2], by linarith [hα.1]⟩ ?_
  have hn_eq : nVec u (-w) (-α) = -nVec u w α := by
    simp only [nVec, Real.cos_neg, Real.sin_neg, smul_neg, neg_smul]
    abel
  have hu_ne : u ≠ 0 := by intro h; have := hp.1; simp [h] at this
  have hn_ne : nVec u w α ≠ 0 := by
    intro h; have := norm_nVec hp.1 hp.2.1 hp.2.2 α; simp [h] at this
  have hsp := split_meas volume (K ∩ {x : E3 | 0 < inner ℝ u x}) (nVec u w α)
    (measure_mono_null (inter_subset_inter_left _ inter_subset_left) (plane_null _ hn_ne K))
  have hfin : volume (K ∩ {x : E3 | 0 < inner ℝ u x}) ≠ ⊤ :=
    ne_top_of_le_ne_top hKcomp.measure_lt_top.ne (measure_mono inter_subset_left)
  have hsum := toReal_add_eq hsp hfin
  have h1 : (K ∩ {x : E3 | 0 < inner ℝ u x}) ∩ {x : E3 | 0 < inner ℝ (nVec u w α) x} =
      H3set K u w α := by
    ext x; simp only [H3set, mem_inter_iff, mem_ofPred_eq]; tauto
  have h2 : (K ∩ {x : E3 | 0 < inner ℝ u x}) ∩ {x : E3 | inner ℝ (nVec u w α) x < 0} =
      H3set K u (-w) (-α) := by
    ext x
    simp only [H3set, hn_eq, mem_inter_iff, mem_ofPred_eq, inner_neg_left]
    constructor
    · rintro ⟨⟨hK, hu'⟩, hn⟩; exact ⟨hK, hu', by linarith⟩
    · rintro ⟨hK, hu', hn⟩; exact ⟨⟨hK, hu'⟩, by linarith⟩
  rw [h1, h2, alphaStar_eq hKconv hKcomp hKint hKsym hp, vol_half_K hKcomp hKsym hu_ne] at hsum
  linarith

/-! ## Step 3: Assemble `Φ` and prove `H2` -/

theorem prove_H2 : OMA.R_mo_271972_R1.H2 := by
  intro K hKconv hKcomp hKint hKsym
  let tS := tStar hKconv hKcomp hKint hKsym
  let αS := alphaStar hKconv hKcomp hKint hKsym
  let N : E3 → E3 → E3 := fun u w => nVec u w (αS (u, w))
  let Φ : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → E3) := fun U =>
    ![row U 0, N (row U 0) (w1 U (tS U)), N (row U 0) (w2 U (tS U))]
  have hN_neg_left : ∀ {u w : E3}, (u, w) ∈ Orth2Set → N (-u) w = N u w := by
    intro u w hp
    dsimp only [N, αS]
    rw [alphaStar_neg_left hKconv hKcomp hKint hKsym hp]
    simp [nVec, Real.cos_neg, Real.sin_neg, smul_neg]
  have hN_neg_right : ∀ {u w : E3}, (u, w) ∈ Orth2Set → N u (-w) = -N u w := by
    intro u w hp
    dsimp only [N, αS]
    rw [alphaStar_neg_right hKconv hKcomp hKint hKsym hp]
    simp only [nVec, Real.cos_neg, Real.sin_neg, smul_neg, neg_smul]
    abel
  have hcont_tS : ContinuousOn tS SO3Set := continuousOn_tStar hKconv hKcomp hKint hKsym
  have hcont_w1 : ContinuousOn (fun U => w1 U (tS U)) SO3Set :=
    ((Real.continuous_cos.comp_continuousOn hcont_tS).smul (continuous_row 1).continuousOn).add
      ((Real.continuous_sin.comp_continuousOn hcont_tS).smul (continuous_row 2).continuousOn)
  have hcont_w2 : ContinuousOn (fun U => w2 U (tS U)) SO3Set :=
    ((Real.continuous_cos.comp_continuousOn hcont_tS).smul (continuous_row 1).continuousOn).sub
      ((Real.continuous_sin.comp_continuousOn hcont_tS).smul (continuous_row 2).continuousOn)
  have hmap1 : MapsTo (fun U => (row U 0, w1 U (tS U))) SO3Set Orth2Set := fun U hU =>
    ⟨norm_row U hU 0, (w1_w2_orth hU (tS U)).1, (w1_w2_orth hU (tS U)).2.2.1⟩
  have hmap2 : MapsTo (fun U => (row U 0, w2 U (tS U))) SO3Set Orth2Set := fun U hU =>
    ⟨norm_row U hU 0, (w1_w2_orth hU (tS U)).2.1, (w1_w2_orth hU (tS U)).2.2.2⟩
  have hcont_α1 : ContinuousOn (fun U => αS (row U 0, w1 U (tS U))) SO3Set :=
    (continuousOn_alphaStar hKconv hKcomp hKint hKsym).comp
      ((continuous_row 0).continuousOn.prodMk hcont_w1) hmap1
  have hcont_α2 : ContinuousOn (fun U => αS (row U 0, w2 U (tS U))) SO3Set :=
    (continuousOn_alphaStar hKconv hKcomp hKint hKsym).comp
      ((continuous_row 0).continuousOn.prodMk hcont_w2) hmap2
  have hcont_N1 : ContinuousOn (fun U => N (row U 0) (w1 U (tS U))) SO3Set :=
    ((Real.continuous_cos.comp_continuousOn hcont_α1).smul hcont_w1).add
      ((Real.continuous_sin.comp_continuousOn hcont_α1).smul (continuous_row 0).continuousOn)
  have hcont_N2 : ContinuousOn (fun U => N (row U 0) (w2 U (tS U))) SO3Set :=
    ((Real.continuous_cos.comp_continuousOn hcont_α2).smul hcont_w2).add
      ((Real.continuous_sin.comp_continuousOn hcont_α2).smul (continuous_row 0).continuousOn)
  refine ⟨Φ, ?_, ?_⟩
  · rw [continuousOn_pi]
    intro i
    fin_cases i
    · exact (continuous_row 0).continuousOn
    · exact hcont_N1
    · exact hcont_N2
  · intro U hU
    have ht : tS U ∈ Ioo 0 (Real.pi / 2) := tStar_mem hKconv hKcomp hKint hKsym hU
    have hp1 : (row U 0, w1 U (tS U)) ∈ Orth2Set := hmap1 hU
    have hp2 : (row U 0, w2 U (tS U)) ∈ Orth2Set := hmap2 hU
    have hα1 : αS (row U 0, w1 U (tS U)) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      alphaStar_mem hKconv hKcomp hKint hKsym hp1
    have hα2 : αS (row U 0, w2 U (tS U)) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      alphaStar_mem hKconv hKcomp hKint hKsym hp2
    have hcos_t : 0 < Real.cos (tS U) := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hsin_t : 0 < Real.sin (tS U) := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have hcos_α1 : 0 < Real.cos (αS (row U 0, w1 U (tS U))) := Real.cos_pos_of_mem_Ioo hα1
    have hcos_α2 : 0 < Real.cos (αS (row U 0, w2 U (tS U))) := Real.cos_pos_of_mem_Ioo hα2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- LinearIndependent ℝ (Φ U)
      rw [Fintype.linearIndependent_iff]
      intro c hc
      set a1 := αS (row U 0, w1 U (tS U))
      set a2 := αS (row U 0, w2 U (tS U))
      have h00 : inner ℝ (row U 0) (row U 0) = 1 := by simpa using inner_row_eq U hU 0 0
      have h10 : inner ℝ (row U 1) (row U 0) = 0 := by simpa using inner_row_eq U hU 1 0
      have h12 : inner ℝ (row U 1) (row U 2) = 0 := by simpa using inner_row_eq U hU 1 2
      have h20 : inner ℝ (row U 2) (row U 0) = 0 := by simpa using inner_row_eq U hU 2 0
      have h21 : inner ℝ (row U 2) (row U 1) = 0 := by simpa using inner_row_eq U hU 2 1
      have h1w1 : inner ℝ (row U 1) (w1 U (tS U)) = Real.cos (tS U) := by
        simp [w1, inner_add_right, inner_smul_right, norm_row U hU 1, h12]
      have h1w2 : inner ℝ (row U 1) (w2 U (tS U)) = Real.cos (tS U) := by
        simp [w2, inner_sub_right, inner_smul_right, norm_row U hU 1, h12]
      have h2w1 : inner ℝ (row U 2) (w1 U (tS U)) = Real.sin (tS U) := by
        simp [w1, inner_add_right, inner_smul_right, h21, norm_row U hU 2]
      have h2w2 : inner ℝ (row U 2) (w2 U (tS U)) = -Real.sin (tS U) := by
        simp [w2, inner_sub_right, inner_smul_right, h21, norm_row U hU 2]
      have eq1 : c 1 * Real.cos a1 * Real.cos (tS U) + c 2 * Real.cos a2 * Real.cos (tS U) = 0 := by
        have := congrArg (inner ℝ (row U 1)) hc
        simp only [Fin.sum_univ_three, Φ, N, nVec, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          inner_add_right, inner_smul_right, inner_zero_right, h10, h1w1, h1w2] at this
        linarith
      have eq2 : c 1 * Real.cos a1 * Real.sin (tS U) - c 2 * Real.cos a2 * Real.sin (tS U) = 0 := by
        have := congrArg (inner ℝ (row U 2)) hc
        simp only [Fin.sum_univ_three, Φ, N, nVec, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          inner_add_right, inner_smul_right, inner_zero_right, h20, h2w1, h2w2] at this
        linarith
      have hc12_add : c 1 * Real.cos a1 + c 2 * Real.cos a2 = 0 := by
        have : (c 1 * Real.cos a1 + c 2 * Real.cos a2) * Real.cos (tS U) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hcos_t.ne'
      have hc12_sub : c 1 * Real.cos a1 - c 2 * Real.cos a2 = 0 := by
        have : (c 1 * Real.cos a1 - c 2 * Real.cos a2) * Real.sin (tS U) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hsin_t.ne'
      have hc1 : c 1 = 0 := by
        have : c 1 * Real.cos a1 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hcos_α1.ne'
      have hc2 : c 2 = 0 := by
        have : c 2 * Real.cos a2 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hcos_α2.ne'
      have hc0 : c 0 = 0 := by
        have := congrArg (inner ℝ (row U 0)) hc
        simp only [Fin.sum_univ_three, Φ, hc1, hc2, zero_smul, add_zero, Matrix.cons_val_zero,
          inner_smul_right, inner_zero_right, h00] at this
        linarith
      intro i; fin_cases i <;> assumption
    · -- g1 equivariance
      have hr := row_g1 U
      have ht1 : tS (Matrix.of ![-U 0, U 1, -U 2]) = tS U :=
        tStar_g1 hKconv hKcomp hKint hKsym hU
      have hw1' : w1 (Matrix.of ![-U 0, U 1, -U 2]) (tS (Matrix.of ![-U 0, U 1, -U 2])) =
          w2 U (tS U) := by
        rw [ht1]; simp [w1, w2, hr.2.1, hr.2.2, smul_neg, sub_eq_add_neg]
      have hw2' : w2 (Matrix.of ![-U 0, U 1, -U 2]) (tS (Matrix.of ![-U 0, U 1, -U 2])) =
          w1 U (tS U) := by
        rw [ht1]; simp [w1, w2, hr.2.1, hr.2.2, smul_neg, sub_neg_eq_add]
      ext i j
      fin_cases i
      · simp [Φ, hr.1]
      · simp [Φ, hr.1, hw1', hN_neg_left hp2]
      · simp [Φ, hr.1, hw2', hN_neg_left hp1]
    · -- g2 equivariance
      have hr := row_g2 U
      have ht2 : tS (Matrix.of ![U 0, U 2, -U 1]) = Real.pi / 2 - tS U :=
        tStar_g2 hKconv hKcomp hKint hKsym hU
      have hw1' : w1 (Matrix.of ![U 0, U 2, -U 1]) (tS (Matrix.of ![U 0, U 2, -U 1])) =
          -w2 U (tS U) := by
        rw [ht2]
        simp only [w1, w2, hr.2.1, hr.2.2, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
          smul_neg, neg_sub]
        abel
      have hw2' : w2 (Matrix.of ![U 0, U 2, -U 1]) (tS (Matrix.of ![U 0, U 2, -U 1])) =
          w1 U (tS U) := by
        rw [ht2]
        simp only [w1, w2, hr.2.1, hr.2.2, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
          smul_neg, sub_neg_eq_add]
        abel
      ext i j
      fin_cases i
      · simp [Φ, hr.1]
      · simp [Φ, hr.1, hw1', hN_neg_right hp2]
      · simp [Φ, hr.1, hw2']
    · -- volume quarter 1
      have heq := alphaStar_eq hKconv hKcomp hKint hKsym hp1
      have hfin1 : volume (H3set K (row U 0) (w1 U (tS U)) (αS (row U 0, w1 U (tS U)))) ≠ ⊤ :=
        ne_top_of_le_ne_top hKcomp.measure_lt_top.ne (measure_mono inter_subset_left)
      have hfin4 : volume K / 4 ≠ ⊤ := ENNReal.div_ne_top hKcomp.measure_lt_top.ne (by norm_num)
      change volume (H3set K (row U 0) (w1 U (tS U)) (αS (row U 0, w1 U (tS U)))) = volume K / 4
      rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin4, heq, ENNReal.toReal_div]
      norm_num
    · -- volume quarter 2
      have heq := alphaStar_eq hKconv hKcomp hKint hKsym hp2
      have hfin1 : volume (H3set K (row U 0) (w2 U (tS U)) (αS (row U 0, w2 U (tS U)))) ≠ ⊤ :=
        ne_top_of_le_ne_top hKcomp.measure_lt_top.ne (measure_mono inter_subset_left)
      have hfin4 : volume K / 4 ≠ ⊤ := ENNReal.div_ne_top hKcomp.measure_lt_top.ne (by norm_num)
      change volume (H3set K (row U 0) (w2 U (tS U)) (αS (row U 0, w2 U (tS U)))) = volume K / 4
      rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin4, heq, ENNReal.toReal_div]
      norm_num
    · -- μH[2] quadrant quarter
      have hset : K ∩ {x : E3 | inner ℝ (Φ U 0) x = 0 ∧ 0 < inner ℝ (Φ U 1) x ∧
          0 < inner ℝ (Φ U 2) x} = embed (row U 1) (row U 2) '' S2 K U (tS U) := by
        rw [embed_image_S2 hU (tS U)]
        ext x
        simp only [Φ, N, nVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, mem_inter_iff, mem_ofPred_eq, inner_add_left,
          inner_smul_left, conj_trivial]
        constructor
        · rintro ⟨hxK, hx0, h1, h2⟩
          rw [hx0, mul_zero, add_zero] at h1 h2
          exact ⟨hxK, hx0, (mul_pos_iff_of_pos_left hcos_α1).1 h1,
            (mul_pos_iff_of_pos_left hcos_α2).1 h2⟩
        · rintro ⟨hxK, hx0, h1, h2⟩
          refine ⟨hxK, hx0, ?_, ?_⟩
          · rw [hx0, mul_zero, add_zero]; exact mul_pos hcos_α1 h1
          · rw [hx0, mul_zero, add_zero]; exact mul_pos hcos_α2 h2
      have hP : K ∩ {x : E3 | inner ℝ (Φ U 0) x = 0} =
          embed (row U 1) (row U 2) '' K2 K U := by
        simpa [Φ] using (embed_image_K2 (K := K) hU).symm
      rw [hset, hP]
      rcases hausdorffMeasure_E2_eq_smul_volume with ⟨c, hc0, hcT, hc⟩
      have hiso := isometry_embed (norm_row U hU 1) (norm_row U hU 2)
        (by simpa using inner_row_eq U hU 1 2)
      rw [hiso.hausdorffMeasure_image (Or.inl (by norm_num)),
        hiso.hausdorffMeasure_image (Or.inl (by norm_num)), hc]
      simp only [Measure.smul_apply, smul_eq_mul]
      have hvol_eq : volume (S2 K U (tS U)) = volume (K2 K U) / 4 := by
        have hfinS : volume (S2 K U (tS U)) ≠ ⊤ :=
          ne_top_of_le_ne_top (volume_K2_ne_top hKcomp hU) (measure_mono inter_subset_left)
        have hfinK4 : volume (K2 K U) / 4 ≠ ⊤ :=
          ENNReal.div_ne_top (volume_K2_ne_top hKcomp hU) (by norm_num)
        rw [← ENNReal.toReal_eq_toReal_iff' hfinS hfinK4, tStar_eq hKconv hKcomp hKint hKsym hU,
          ENNReal.toReal_div]
        norm_num
      rw [hvol_eq, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

end OMA_mo_271972_R1_H2

theorem mo_271972_case2Proof : OMA.R_mo_271972_R1.H2 :=
  OMA_mo_271972_R1_H2.prove_H2

end OMACombCase2


namespace OMACombCase3


namespace EquipartitionContinuity

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev Frame := Fin 3 → E

/-- On a finite measure space, eventual pointwise agreement almost everywhere is
sufficient for convergence of the measures of moving measurable sets. -/
private theorem tendsto_measureReal {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    (S : ι → Set α) (T : Set α) (hS : ∀ n, MeasurableSet (S n)) (hT : MeasurableSet T)
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in l, x ∈ S n ↔ x ∈ T) :
    Tendsto (fun n => (μ (S n)).toReal) l (𝓝 (μ T).toReal) := by
  have hlim : Tendsto (fun n => ∫ x, (S n).indicator (1 : α → ℝ) x ∂μ) l
      (𝓝 (∫ x, T.indicator (1 : α → ℝ) x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun n => (stronglyMeasurable_const.indicator (hS n)).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun x => by
        by_cases hx : x ∈ S n <;> simp [hx]
    · exact integrable_const 1
    · filter_upwards [h] with x hx
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [hx] with n hn
      by_cases ht : x ∈ T <;> simp [ht, hn]
  simpa only [integral_indicator_one (hS _), integral_indicator_one hT, measureReal_def] using hlim

private theorem sign_stable {ι : Type*} {l : Filter ι} {f : ι → ℝ} {a : ℝ}
    (h : Tendsto f l (𝓝 a)) (ha : a ≠ 0) : ∀ᶠ n in l, 0 < f n ↔ 0 < a := by
  rcases lt_or_gt_of_ne ha with hm | hp
  · filter_upwards [(tendsto_order.1 h).2 0 hm] with n hn
    exact iff_of_false (not_lt_of_ge hn.le) (not_lt_of_ge hm.le)
  · filter_upwards [(tendsto_order.1 h).1 0 hp] with n hn
    exact iff_of_true hn hp

private theorem set_stable {ι : Type*} {l : Filter ι} {f : ι → E} {x : E} {K : Set E}
    (hk : IsClosed K) (h : Tendsto f l (𝓝 x)) (hx : x ∉ frontier K) :
    ∀ᶠ n in l, f n ∈ K ↔ x ∈ K := by
  by_cases hxK : x ∈ K
  · have hin : x ∈ interior K := by
      by_contra hn
      exact hx ⟨hk.closure_eq.symm ▸ hxK, hn⟩
    filter_upwards [h.eventually (isOpen_interior.mem_nhds hin)] with n hn
    exact iff_of_true (interior_subset hn) hxK
  · filter_upwards [h.eventually (hk.isOpen_compl.mem_nhds hxK)] with n hn
    exact iff_of_false hn hxK

private noncomputable def direction (v : E) : E := ‖v‖⁻¹ • v

private theorem direction_norm {v : E} (hv : v ≠ 0) : ‖direction v‖ = 1 := by
  simp [direction, norm_smul, hv]

private theorem direction_inner {v : E} (hv : v ≠ 0) (x : E) :
    inner ℝ (direction v) x = 0 ↔ inner ℝ v x = 0 := by
  simp [direction, inner_smul_left, hv]

private theorem direction_cont {v : E} (hv : v ≠ 0) : ContinuousAt direction v := by
  exact ((continuous_norm.continuousAt).inv₀ (norm_ne_zero_iff.mpr hv)).smul continuousAt_id

private noncomputable def reflect (u : E) : E ≃ₗᵢ[ℝ] E :=
  (Submodule.span ℝ {u})ᗮ.reflection

/-- Two reflections transport the first unit normal to the second, and approach the identity
as the second normal approaches the first. -/
private noncomputable def transport (u v : E) : E ≃ₗᵢ[ℝ] E :=
  (reflect u).trans (reflect (-u - v))

private theorem transport_normal {u v : E} (h : ‖u‖ = ‖v‖) : transport u v u = v := by
  change reflect (-u - v) (reflect u u) = v
  rw [show reflect u u = -u from Submodule.reflection_orthogonalComplement_singleton_eq_neg u]
  exact Submodule.reflection_sub (by simpa using h)

private theorem transport_self (u x : E) : transport u u x = x := by
  have he : -u - u = (-2 : ℝ) • u := by module
  have hspan : Submodule.span ℝ {-u - u} = Submodule.span ℝ {u} := by
    rw [he, Submodule.span_singleton_smul_eq (by norm_num : IsUnit (-2 : ℝ))]
  have hr : reflect (-u - u) = reflect u :=
    congrArg (fun W : Submodule ℝ E => Wᗮ.reflection) hspan
  unfold transport
  rw [hr, reflect, Submodule.reflection_trans_reflection]
  rfl

private theorem transport_cont {u : E} (hu : u ≠ 0) (x : E) :
    ContinuousAt (fun v => transport u v x) u := by
  let y := reflect u x
  change ContinuousAt (fun v => ((Submodule.span ℝ {-u - v})ᗮ).reflection y) u
  simp only [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  have hn : -u - u ≠ 0 := by
    rw [show -u - u = (-2 : ℝ) • u by module]
    exact smul_ne_zero (by norm_num) hu
  have hA : Continuous (fun v : E => -u - v) := by fun_prop
  have hl : ContinuousAt (fun v : E => inner ℝ (-u - v) y) u := by fun_prop
  have hr : ContinuousAt (fun v : E => ‖-u - v‖ ^ 2) u := by fun_prop
  exact (((continuousAt_const.smul ((hl.div hr (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))).smul
    hA.continuousAt)).sub continuousAt_const)).neg

private theorem zero_mem_interior {K : Set E} (hK : Convex ℝ K)
    (hi : (interior K).Nonempty) (hs : ∀ x ∈ K, -x ∈ K) : (0 : E) ∈ interior K := by
  rcases hi with ⟨x, hx⟩
  have hneg : -x ∈ interior K := by
    have hinv : (fun y : E => -y) ⁻¹' K = K := by
      ext y
      change -y ∈ K ↔ y ∈ K
      exact ⟨fun hy => by simpa using hs (-y) hy, fun hy => hs y hy⟩
    have hpre : -x ∈ (fun y : E => -y) ⁻¹' interior K := by
      change - -x ∈ interior K
      simpa using hx
    have hsub := preimage_interior_subset_interior_preimage (t := K)
      (continuous_neg : Continuous (fun y : E => -y))
    simpa only [hinv] using hsub hpre
  have h := hK.interior (a := (1/2 : ℝ)) (b := 1/2) hx hneg (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- An interior point of a central section of a convex body is an ambient interior point.
Extend the ray from zero slightly inside the section and take a strict convex combination. -/
private theorem section_interior {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∈ interior K)
    (W : Submodule ℝ E) (x : W) (hx : x ∈ interior (Subtype.val ⁻¹' K : Set W)) :
    (x : E) ∈ interior K := by
  have hcont : Continuous (fun t : ℝ => t • x) := by fun_prop
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 1, t • x ∈ (Subtype.val ⁻¹' K : Set W) := by
    have ht₀ := hcont.tendsto (1 : ℝ)
    have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) :=
      (by simpa only [one_smul] using ht₀.mono_left nhdsWithin_le_nhds)
    exact (ht.eventually (isOpen_interior.mem_nhds hx)).mono fun _ hz => interior_subset hz
  obtain ⟨t, htK, ht⟩ := (hnear.and (self_mem_nhdsWithin : Set.Ioi (1 : ℝ) ∈ 𝓝[>] 1)).exists
  have hp : (0 : ℝ) < t := zero_lt_one.trans ht
  have h := hK.combo_interior_self_mem_interior h0 (show t • (x : E) ∈ K from htK)
    (a := 1 - t⁻¹) (b := t⁻¹) (by simpa using inv_lt_one_of_one_lt₀ ht)
    (inv_nonneg.mpr hp.le) (by ring)
  simpa [smul_smul, inv_mul_cancel₀ hp.ne'] using h

private theorem section_frontier_null {K : Set E} (hK : Convex ℝ K) (hc : IsClosed K)
    (h0 : (0 : E) ∈ interior K) (v : E) (hv : v ≠ 0) :
    μH[2] (frontier K ∩ {x | inner ℝ v x = 0}) = 0 := by
  let W : Submodule ℝ E := (Submodule.span ℝ {v})ᗮ
  have hd : Module.finrank ℝ W = 2 := by
    have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v})
    rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at h
    exact Nat.add_left_cancel (show 1 + Module.finrank ℝ W = 1 + 2 from h)
  have hset : frontier K ∩ {x | inner ℝ v x = 0} = Subtype.val '' (Subtype.val ⁻¹' frontier K : Set W) := by
    rw [OMA.R_mo_271972_R1.plane_eq]
    ext x
    constructor
    · rintro ⟨hx, hxW⟩
      exact ⟨⟨_, hxW⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.2⟩
  rw [hset, isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by norm_num))]
  have hnull : (μH[2] : Measure W) (frontier (Subtype.val ⁻¹' K : Set W)) = 0 := by
    have : Measure.IsAddHaarMeasure (μH[2] : Measure W) := by
      simpa only [hd, Nat.cast_ofNat] using
        (inferInstance : Measure.IsAddHaarMeasure (μH[Module.finrank ℝ W] : Measure W))
    exact (hK.linear_preimage W.subtype).addHaar_frontier _
  apply measure_mono_null _ hnull
  intro x hx
  have hc' : IsClosed (Subtype.val ⁻¹' K : Set W) := hc.preimage continuous_subtype_val
  exact ⟨hc'.closure_eq.symm ▸ (hc.closure_eq ▸ hx.1 : (x : E) ∈ K),
    fun hy => hx.2 (section_interior hK h0 W x hy)⟩

private def positiveSides (n : Frame) (J : Finset (Fin 3)) : Set E :=
  {x | ∀ j ∈ J, 0 < inner ℝ (n j) x}

private def plane (v : E) : Set E := {x | inner ℝ v x = 0}

private theorem measurable_positive (n : Frame) (J : Finset (Fin 3)) :
    MeasurableSet (positiveSides n J) := by
  have h : positiveSides n J = ⋂ j ∈ J, {x | 0 < inner ℝ (n j) x} := by
    ext x; simp [positiveSides]
  rw [h]
  exact J.measurableSet_biInter fun j _hj => measurableSet_lt measurable_const (by fun_prop)

private theorem closed_plane (v : E) : IsClosed (plane v) :=
  isClosed_eq (by fun_prop) continuous_const

private theorem nonzero_of_null {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (h : μ {x | f x = 0} = 0) : ∀ᵐ x ∂μ, f x ≠ 0 := by
  rw [ae_iff]
  simpa only [not_not] using h

private theorem eventually_positiveSides {l : Filter Frame} {m : Frame}
    (h : Tendsto id l (𝓝 m)) (J : Finset (Fin 3)) {x : E} (g : Frame → E)
    (hg : Tendsto g l (𝓝 x)) (hx : ∀ j ∈ J, inner ℝ (m j) x ≠ 0) :
    ∀ᶠ n in l, g n ∈ positiveSides n J ↔ x ∈ positiveSides m J := by
  have ht := (eventually_all_finset J).2 fun j hj =>
    sign_stable (((continuous_apply j).tendsto m |>.comp h).inner hg) (hx j hj)
  filter_upwards [ht] with n hn
  exact ⟨fun hp j hj => (hn j hj).mp (hp j hj), fun hp j hj => (hn j hj).mpr (hp j hj)⟩

private theorem volume_cont (K : Set E) (hc : IsCompact K) (J : Finset (Fin 3)) :
    ContinuousOn (fun n : Frame => (volume (K ∩ positiveSides n J)).toReal)
      {n | LinearIndependent ℝ n} := by
  intro m hm
  let l := 𝓝[{n : Frame | LinearIndependent ℝ n}] m
  have hlim : Tendsto id l (𝓝 m) := nhdsWithin_le_nhds
  let μ : Measure E := volume.restrict K
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hc.measure_lt_top (μ := volume)⟩
  have hne (j : Fin 3) : ∀ᵐ x ∂μ, inner ℝ (m j) x ≠ 0 := by
    apply nonzero_of_null
    change (volume.restrict K) (plane (m j)) = 0
    rw [Measure.restrict_apply (closed_plane (m j)).measurableSet, inter_comm]
    exact OMA.R_mo_271972_R1.plane_null (m j) (hm.ne_zero j) K
  have hstable : ∀ᵐ x ∂μ, ∀ᶠ n in l, x ∈ positiveSides n J ↔ x ∈ positiveSides m J := by
    filter_upwards [(eventually_all_finset J).2 fun j _ => hne j] with x hx
    exact eventually_positiveSides hlim J (fun _ => x) tendsto_const_nhds hx
  have h := tendsto_measureReal μ (l := l) (fun n => positiveSides n J) (positiveSides m J)
    (fun n => measurable_positive n J) (measurable_positive m J) hstable
  have he (n : Frame) : μ (positiveSides n J) = volume (K ∩ positiveSides n J) := by
    change (volume.restrict K) (positiveSides n J) = _
    rw [Measure.restrict_apply (measurable_positive _ _), inter_comm]
  unfold ContinuousWithinAt
  simpa only [he] using h

private theorem independent_pair {n : Frame} (hn : LinearIndependent ℝ n) {i j : Fin 3}
    (hij : i ≠ j) : LinearIndependent ℝ ![n i, n j] := by
  have hinj : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  convert hn.comp ![i, j] hinj using 1
  funext t
  fin_cases t <;> rfl

/-- The area of any sign sector cut out on a moving central plane is continuous. -/
private theorem section_cont (K : Set E) (hK : Convex ℝ K) (hc : IsCompact K)
    (h0 : (0 : E) ∈ interior K) (i : Fin 3) (J : Finset (Fin 3)) (hi : i ∉ J) :
    ContinuousOn (fun n : Frame => (μH[2] (K ∩ plane (n i) ∩ positiveSides n J)).toReal)
      {n | LinearIndependent ℝ n} := by
  intro m hm
  let l := 𝓝[{n : Frame | LinearIndependent ℝ n}] m
  have hlim : Tendsto id l (𝓝 m) := nhdsWithin_le_nhds
  have hm0 : m i ≠ 0 := hm.ne_zero i
  let A (n : Frame) := transport (direction (m i)) (direction (n i))
  have hA (x : E) : Tendsto (fun n => A n x) l (𝓝 x) := by
    have hu : direction (m i) ≠ 0 := by
      intro he
      simpa [he] using direction_norm hm0
    have hv := (direction_cont hm0).tendsto.comp (((continuous_apply i).tendsto m).comp hlim)
    have ht := (transport_cont hu x).tendsto.comp hv
    change Tendsto (fun n => A n x) l (𝓝 (A m x)) at ht
    rwa [show A m x = x from transport_self _ _] at ht
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : E)
  let C := Metric.closedBall (0 : E) R
  let D := C ∩ plane (m i)
  let μ : Measure E := (μH[2] : Measure E).restrict D
  have : IsFiniteMeasure μ := ⟨by
    change ((μH[2] : Measure E).restrict D) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (lt_top_iff_ne_top).2 (OMA.R_mo_271972_R1.section_fin C (isCompact_closedBall _ _) _ hm0)⟩
  let S (n : Frame) := A n ⁻¹' (K ∩ positiveSides n J)
  have hs (n : Frame) : MeasurableSet (S n) :=
    (hc.isClosed.measurableSet.inter (measurable_positive n J)).preimage (A n).continuous.measurable
  have hboundary : ∀ᵐ x ∂μ, x ∉ frontier K := by
    rw [ae_iff]
    simpa only [Set.ofPred_mem_eq, not_not] using show μ (frontier K) = 0 by
      change ((μH[2] : Measure E).restrict D) (frontier K) = 0
      rw [Measure.restrict_apply isClosed_frontier.measurableSet]
      apply measure_mono_null _ (section_frontier_null hK hc.isClosed h0 (m i) hm0)
      exact fun _ hx => ⟨hx.1, hx.2.2⟩
  have hsign (j : Fin 3) (hj : j ∈ J) : ∀ᵐ x ∂μ, inner ℝ (m j) x ≠ 0 := by
    apply nonzero_of_null
    change ((μH[2] : Measure E).restrict D) (plane (m j)) = 0
    rw [Measure.restrict_apply (closed_plane _).measurableSet, inter_comm]
    have hij : i ≠ j := by
      intro he
      exact hi (by simpa only [he] using hj)
    exact OMA.R_mo_271972_R1.line_null _ _ (independent_pair hm hij) C
  have hstable : ∀ᵐ x ∂μ, ∀ᶠ n in l, x ∈ S n ↔ x ∈ S m := by
    filter_upwards [hboundary, (eventually_all_finset J).2 hsign] with x hx hj
    have hkeep := set_stable hc.isClosed (hA x) hx
    have hside := eventually_positiveSides hlim J (fun n => A n x) (hA x) hj
    filter_upwards [hkeep, hside] with n hkn hsn
    change (A n x ∈ K ∧ A n x ∈ positiveSides n J) ↔
      (A m x ∈ K ∧ A m x ∈ positiveSides m J)
    rw [hkn, hsn, show A m x = x from transport_self _ _]
  have heq (n : Frame) (hn : n i ≠ 0) :
      μ (S n) = μH[2] (K ∩ plane (n i) ∩ positiveSides n J) := by
    have hnormal : A n (direction (m i)) = direction (n i) :=
      transport_normal ((direction_norm hm0).trans (direction_norm hn).symm)
    have hp (x : E) : A n x ∈ plane (n i) ↔ x ∈ plane (m i) := by
      change inner ℝ (n i) (A n x) = 0 ↔ inner ℝ (m i) x = 0
      rw [← direction_inner hn, ← direction_inner hm0, ← hnormal, (A n).inner_map_map]
    have hset : S n ∩ D = A n ⁻¹' (K ∩ plane (n i) ∩ positiveSides n J) := by
      ext x
      change ((A n x ∈ K ∧ A n x ∈ positiveSides n J) ∧ (x ∈ C ∧ x ∈ plane (m i))) ↔
        ((A n x ∈ K ∧ A n x ∈ plane (n i)) ∧ A n x ∈ positiveSides n J)
      rw [hp x]
      refine ⟨fun h => ⟨⟨h.1.1, h.2.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, ?_, h.1.2⟩⟩
      have hb : A n x ∈ C := hR h.1.1
      simpa only [C, Metric.mem_closedBall, dist_zero_right, (A n).norm_map] using hb
    change ((μH[2] : Measure E).restrict D) (S n) = _
    rw [Measure.restrict_apply (hs n), hset]
    exact (A n).toIsometryEquiv.hausdorffMeasure_preimage 2 _
  have hmar := tendsto_measureReal μ (l := l) S (S m) hs (hs m) hstable
  rw [heq m hm0] at hmar
  refine hmar.congr' ?_
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ n in l, LinearIndependent ℝ n)] with n hn
  exact congrArg ENNReal.toReal (heq n (hn.ne_zero i))

private theorem solution : OMA.R_mo_271972_R1.H3 := by
  intro K hK hc hi hs
  have h0 := zero_mem_interior hK hi hs
  refine ⟨?_, fun i j k => ⟨?_, ?_⟩⟩
  · have he (n : Frame) : positiveSides n Finset.univ =
        {x | 0 < inner ℝ (n 0) x ∧ 0 < inner ℝ (n 1) x ∧ 0 < inner ℝ (n 2) x} := by
      ext x
      simp [positiveSides, Fin.forall_fin_succ]
    simpa only [he] using volume_cont K hc Finset.univ
  · simpa only [plane, positiveSides, Finset.notMem_empty, false_implies, implies_true, Set.ofPred_true,
      inter_univ] using section_cont K hK hc h0 i ∅ (by simp)
  · by_cases hij : i = j
    · subst j
      have he (n : Frame) : K ∩ {x | inner ℝ (n i) x = 0 ∧
          0 < inner ℝ (n i) x ∧ 0 < inner ℝ (n k) x} = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => lt_irrefl _ (h.2.1 ▸ h.2.2.1)
      simp only [he, measure_empty, ENNReal.toReal_zero]
      exact continuousOn_const
    · by_cases hik : i = k
      · subst k
        have he (n : Frame) : K ∩ {x | inner ℝ (n i) x = 0 ∧
            0 < inner ℝ (n j) x ∧ 0 < inner ℝ (n i) x} = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun h => lt_irrefl _ (h.2.1 ▸ h.2.2.2)
        simp only [he, measure_empty, ENNReal.toReal_zero]
        exact continuousOn_const
      · have he (n : Frame) : K ∩ plane (n i) ∩ positiveSides n {j, k} =
            K ∩ {x | inner ℝ (n i) x = 0 ∧ 0 < inner ℝ (n j) x ∧ 0 < inner ℝ (n k) x} := by
          ext x
          simp [plane, positiveSides, and_assoc]
        simpa only [he] using section_cont K hK hc h0 i {j, k} (by simp [hij, hik])

end EquipartitionContinuity

theorem mo_271972_case3Proof : OMA.R_mo_271972_R1.H3 := EquipartitionContinuity.solution

end OMACombCase3


theorem OMA.solution : type_of% @OMA.S_mo_271972.main :=
  OMA.R_mo_271972_R1.main OMACombCase1.mo_271972_case1Proof OMACombCase2.mo_271972_case2Proof OMACombCase3.mo_271972_case3Proof
