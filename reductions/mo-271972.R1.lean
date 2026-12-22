import OMAStatements.S_mo_271972
import Mathlib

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
