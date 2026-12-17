import OMAStatements.S_arxiv_2601_12017
import Mathlib

-- Problem: arxiv-2601.12017
-- Credit: @apullin

-- Verified from sol62 (Round 0):

open scoped BigOperators DirectSum
open OMA.S_arxiv_2601_12017

namespace OMA.AffineRigidity

universe u

private theorem binomial_zero_left_of_pos {i : ℕ} (hi : 0 < i) :
    binomial 0 i = 0 := by
  unfold binomial
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr hi)]
  · exact zero_div _
  · simp

private theorem binomial_zero_right (m : ℤ) : binomial m 0 = 1 := by
  simp [binomial]

private theorem binomial_one_right (m : ℤ) : binomial m 1 = (m : ℂ) := by
  simp [binomial]

private theorem binomial_neg_one (i : ℕ) :
    binomial (-1) i = (-1 : ℂ) ^ i := by
  have hfact : ∏ j ∈ Finset.range i, (1 + (j : ℂ)) = (i.factorial : ℂ) := by
    induction i with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast
      ring
  have hterm (j : ℕ) : (((-1 - (j : ℤ) : ℤ)) : ℂ) = (-1 : ℂ) * (1 + (j : ℂ)) := by
    push_cast
    ring
  simp only [binomial, hterm, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, hfact]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero i)

variable {V : Type u} [AddCommGroup V] [Module ℂ V]
variable (A : VertexAlgebra V)

private theorem commutator_sum (m k : ℤ) (a b c : V) {M : ℕ}
    (hM : ∀ i : ℕ, M ≤ i → A.mode (i : ℤ) a b = 0) :
    A.mode m a (A.mode k b c) - A.mode k b (A.mode m a c) =
      ∑ i ∈ Finset.range M, binomial m i • A.mode (m + k - i) (A.mode i a b) c := by
  obtain ⟨N, hN⟩ := A.jacobi m 0 k a b c
  let T : ℕ := max (max 1 M) N
  have h := hN T (le_max_right _ _)
  have hT : 0 ∈ Finset.range T := Finset.mem_range.mpr (show 0 < T by omega)
  simp only [zero_add, zpow_zero, one_smul] at h
  conv at h => rhs; rw [Finset.sum_eq_single 0 (fun j _ hj => by
    rw [binomial_zero_left_of_pos (Nat.pos_of_ne_zero hj), mul_zero, zero_smul])
      (fun hn => (hn hT).elim)]
  simp only [pow_zero, binomial_zero_right, mul_one, one_smul, Nat.cast_zero,
    add_zero, sub_zero] at h
  rw [← h]
  symm
  exact Finset.sum_subset (Finset.range_mono (show M ≤ T by omega))
    (fun i hi hiM => by
      rw [hM i (by simpa [Finset.mem_range] using hiM), map_zero, LinearMap.zero_apply,
        smul_zero])

private theorem iterate_mem (S : Submodule ℂ V) (n k : ℤ) (a b c : V) (hc : c ∈ S)
    (ha : ∀ (p : ℤ) (v : V), v ∈ S → A.mode p a v ∈ S)
    (hb : ∀ (p : ℤ) (v : V), v ∈ S → A.mode p b v ∈ S) :
    A.mode k (A.mode n a b) c ∈ S := by
  obtain ⟨N, hN⟩ := A.jacobi 0 n k a b c
  have h := hN (N + 1) (by omega)
  have hN' : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single 0 (fun j _ hj => by
    rw [binomial_zero_left_of_pos (Nat.pos_of_ne_zero hj), zero_smul])
      (fun hn => (hn hN').elim)] at h
  simp only [binomial_zero_right, one_smul, zero_add, Nat.cast_zero, sub_zero, add_zero] at h
  rw [h]
  exact Submodule.sum_mem S fun i _ =>
    S.smul_mem _ <| S.sub_mem (ha _ _ (hb _ _ hc)) (S.smul_mem _ (hb _ _ (ha _ _ hc)))

private theorem commutator_current {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {level : ℝ} (j : Currents (𝔤 := 𝔤) level A) (m k : ℤ) (x y : 𝔤) (c : V) :
    A.mode m (j.map x) (A.mode k (j.map y) c) - A.mode k (j.map y) (A.mode m (j.map x) c) =
      A.mode (m + k) (j.map ⁅x,y⁆) c +
        (if m + k = 0 then ((m : ℂ) * ((level : ℂ) * LieModule.traceForm ℂ 𝔤 𝔤 x y)) • c
         else 0) := by
  classical
  rw [commutator_sum A m k (j.map x) (j.map y) c (M := 2) (fun i hi =>
    j.higher_modes i (by exact_mod_cast hi) x y)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
    Nat.cast_one, binomial_zero_right, one_smul, zero_add, sub_zero, binomial_one_right,
    j.zero_mode, j.first_mode, map_smul, LinearMap.smul_apply, A.vacuum_mode]
  split_ifs with h₁ h₂
  · rw [smul_smul]
  · omega
  · omega
  · simp

private theorem normal_product_sum (a b c : V) {M : ℕ}
    (hM : ∀ i : ℕ, M ≤ i → A.mode (1 + i) b c = 0 ∧ A.mode (i : ℤ) a c = 0) :
    A.mode 1 (A.mode (-1) a b) c =
      ∑ i ∈ Finset.range M,
        (A.mode (-1 - i) a (A.mode (1 + i) b c) +
          A.mode (-((i : ℕ) : ℤ)) b (A.mode i a c)) := by
  obtain ⟨N, hN⟩ := A.jacobi 0 (-1) 1 a b c
  let T : ℕ := max (max 1 M) N
  have h := hN T (le_max_right _ _)
  have hT : 0 ∈ Finset.range T := Finset.mem_range.mpr (show 0 < T by omega)
  rw [Finset.sum_eq_single 0 (fun j _ hj => by
    rw [binomial_zero_left_of_pos (Nat.pos_of_ne_zero hj), zero_smul])
      (fun hn => (hn hT).elim)] at h
  have hone : (-1 : ℂ) ^ (-1 : ℤ) = -1 := by norm_num
  simp only [binomial_zero_right, one_smul, zero_add, Nat.cast_zero, sub_zero,
    add_zero, binomial_neg_one, hone, neg_smul, one_smul, sub_neg_eq_add, neg_sub,
    neg_zero, neg_add_cancel, zero_sub] at h
  have hsign (i : ℕ) : (-1 : ℂ) ^ i * (-1 : ℂ) ^ i = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  simp only [hsign, one_smul] at h
  rw [h]
  apply Eq.symm
  apply Finset.sum_subset (Finset.range_mono (show M ≤ T by omega))
  intro i hi hiM
  obtain ⟨h₁, h₂⟩ := hM i (by simpa [Finset.mem_range] using hiM)
  simp [h₁, h₂]

end OMA.AffineRigidity
namespace OMA.AffineRigidity

universe u

variable {V W : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private noncomputable def components (A : VertexAlgebra V) :
    V ≃ₗ[ℂ] (⨁ n : ℤ, A.grade n) :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap A.grade) A.direct_sum).symm

private noncomputable def gradeProj (A : VertexAlgebra V) (n : ℤ) : V →ₗ[ℂ] V :=
  (A.grade n).subtype.comp ((DFinsupp.lapply n).comp (components A).toLinearMap)

@[simp] private theorem proj_apply (A : VertexAlgebra V) (n : ℤ) (v : V) :
    gradeProj A n v = ((components A v) n : V) := rfl

private theorem proj_mem (A : VertexAlgebra V) (n : ℤ) (v : V) :
    gradeProj A n v ∈ A.grade n := (components A v n).property

private theorem proj_self (A : VertexAlgebra V) {n : ℤ} {v : V} (hv : v ∈ A.grade n) :
    gradeProj A n v = v := by
  rw [proj_apply, components, A.direct_sum.ofBijective_coeLinearMap_of_mem hv]

private theorem proj_other (A : VertexAlgebra V) {m n : ℤ} {v : V}
    (hmn : m ≠ n) (hv : v ∈ A.grade m) : gradeProj A n v = 0 := by
  rw [proj_apply, components, A.direct_sum.ofBijective_coeLinearMap_of_mem_ne hmn hv]
  rfl

private theorem submodule_of_proj (A : VertexAlgebra V) (S : Submodule ℂ V) {v : V}
    (hv : ∀ n, gradeProj A n v ∈ S) : v ∈ S := by
  classical
  have eq : v = (components A v).sum fun n x => (x : V) := by
    rw [← DirectSum.coeLinearMap_eq_dfinsuppSum]
    exact ((components A).symm_apply_apply v).symm
  rw [eq]
  exact Submodule.sum_mem S fun i _ => hv i

private theorem grade_le_of_le_on_pieces (A : VertexAlgebra V) (S : Submodule ℂ V)
    (h : ∀ n, A.grade n ≤ S) : S = ⊤ := by
  rw [eq_top_iff, ← A.direct_sum.submodule_iSup_eq_top]
  exact iSup_le h

private theorem gradeProj_comm (A : VertexAlgebra V) (B : VertexAlgebra W)
    (f : V →ₗ[ℂ] W) (hf : ∀ n v, v ∈ A.grade n → f v ∈ B.grade n)
    (n : ℤ) (v : V) : gradeProj B n (f v) = f (gradeProj A n v) := by
  have H : LinearMap.ker ((gradeProj B n).comp f - f.comp (gradeProj A n)) = ⊤ := by
    apply grade_le_of_le_on_pieces A
    intro m x hx
    change (gradeProj B n (f x) - f (gradeProj A n x)) = 0
    by_cases h : m = n
    · subst m
      rw [proj_self A hx, proj_self B (hf _ _ hx), sub_self]
    · rw [proj_other A h hx, proj_other B h (hf _ _ hx), map_zero, sub_self]
  have hv := LinearMap.congr_fun (LinearMap.ker_eq_top.mp H) v
  exact sub_eq_zero.mp hv

private theorem grade_surj (A : VertexAlgebra V) (B : VertexAlgebra W)
    (f : V →ₗ[ℂ] W) (hf : ∀ n v, v ∈ A.grade n → f v ∈ B.grade n)
    (hs : Function.Surjective f) (n : ℤ) (w : W) (hw : w ∈ B.grade n) :
    ∃ v ∈ A.grade n, f v = w := by
  obtain ⟨v, rfl⟩ := hs w
  exact ⟨gradeProj A n v, proj_mem _ _ _, (gradeProj_comm A B f hf n v).symm.trans
    (proj_self B hw)⟩

private theorem graded_ker (A : VertexAlgebra V) (B : VertexAlgebra W)
    (f : V →ₗ[ℂ] W) (hf : ∀ n v, v ∈ A.grade n → f v ∈ B.grade n) :
    (⨆ n : ℤ, LinearMap.ker f ⊓ A.grade n) = LinearMap.ker f := by
  refine le_antisymm (iSup_le fun _ => inf_le_left) ?_
  intro x hx
  apply submodule_of_proj A
  intro n
  apply le_iSup (fun i => LinearMap.ker f ⊓ A.grade i) n
  refine ⟨?_, proj_mem _ _ _⟩
  change f (gradeProj A n x) = 0
  rw [← gradeProj_comm A B f hf, LinearMap.mem_ker.mp hx, map_zero]

private theorem indep_of_projections {ι : Type*} (F : ι → Submodule ℂ V)
    (P : ι → V →ₗ[ℂ] V)
    (hself : ∀ i v, v ∈ F i → P i v = v)
    (hother : ∀ i j v, j ≠ i → v ∈ F j → P i v = 0) :
    iSupIndep F := by
  rw [iSupIndep_def]
  intro i
  have H : (⨆ j, ⨆ (_ : j ≠ i), F j) ≤ LinearMap.ker (P i) :=
    iSup_le fun j => iSup_le fun h v hv => hother i j v h hv
  rw [Submodule.disjoint_def]
  intro v hv hw
  exact (hself i v hv).symm.trans (H hw)

private def restrictedModes (A : VertexAlgebra V) (S : Submodule ℂ V)
    (hmode : ∀ n (a b : V), a ∈ S → b ∈ S → A.mode n a b ∈ S) :
    Modes S := fun n =>
    { toFun := fun a => ((A.mode n a).comp S.subtype).codRestrict S
        (fun b => hmode n a b a.property b.property)
      map_add' := fun a b => LinearMap.ext fun c => Subtype.ext (by
        change A.mode n ((a : V) + (b : V)) c = A.mode n a c + A.mode n b c
        simp)
      map_smul' := fun r a => LinearMap.ext fun b => Subtype.ext (by
        change A.mode n (r • (a : V)) b = r • A.mode n a b
        simp) }

@[simp] private theorem restrictedModes_coe (A : VertexAlgebra V) (S : Submodule ℂ V)
    (hmode : ∀ n (a b : V), a ∈ S → b ∈ S → A.mode n a b ∈ S) (n : ℤ) (a b : S) :
    (restrictedModes A S hmode n a b : V) = A.mode n a b := rfl

private noncomputable def restrictVA (A : VertexAlgebra V) (S : Submodule ℂ V)
    (hvac : A.vacuum ∈ S)
    (hmode : ∀ n (a b : V), a ∈ S → b ∈ S → A.mode n a b ∈ S)
    (hgraded : ∀ n (v : V), v ∈ S → gradeProj A n v ∈ S) :
    VertexAlgebra S where
  grade n := (A.grade n).comap S.subtype
  direct_sum := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · apply indep_of_projections _ (fun n => ((gradeProj A n).comp S.subtype).codRestrict S
        (fun v => hgraded n v v.property))
      · intro n x hx
        exact Subtype.ext (proj_self A hx)
      · intro i j v hij hv
        exact Subtype.ext (proj_other A hij hv)
    · apply eq_top_iff.mpr
      intro v _
      let T := ⨆ n : ℤ, (A.grade n).comap S.subtype
      have H : (v : V) ∈ T.map S.subtype := by
        apply submodule_of_proj A
        intro n
        refine ⟨⟨gradeProj A n v, hgraded n v v.property⟩, ?_, rfl⟩
        apply le_iSup (fun n => (A.grade n).comap S.subtype) n
        exact proj_mem A n v
      obtain ⟨x, hx, he⟩ := H
      exact (Subtype.ext he : x = v) ▸ hx
  finite_grade n := by
    letI := A.finite_grade n
    let f : ((A.grade n).comap S.subtype) →ₗ[ℂ] A.grade n :=
      ((S.subtype).comp ((A.grade n).comap S.subtype).subtype).codRestrict (A.grade n)
        (fun v => v.property)
    exact Module.Finite.of_injective f (by
      intro x y h
      exact Subtype.ext (Subtype.ext (congrArg (fun z : A.grade n => (z : V)) h)))
  bounded_below := by
    obtain ⟨n, hn⟩ := A.bounded_below
    refine ⟨n, fun i hi => ?_⟩
    simp [hn i hi, LinearMap.ker_eq_bot.mpr S.subtype_injective]
  vacuum := ⟨A.vacuum, hvac⟩
  vacuum_grade := A.vacuum_grade
  mode := restrictedModes A S hmode
  grading := fun p q n a b ha hb => A.grading p q n a b ha hb
  truncation := by
    intro a b
    obtain ⟨n, hn⟩ := A.truncation a b
    exact ⟨n, fun i hi => Subtype.ext (hn i hi)⟩
  vacuum_mode := by
    intro n a
    apply Subtype.ext
    change A.mode n A.vacuum (a : V) = ((if n = -1 then a else 0 : S) : V)
    by_cases h : n = -1 <;> simpa [h] using A.vacuum_mode n (a : V)
  creation := fun a => ⟨Subtype.ext (A.creation a).1, fun n hn =>
    Subtype.ext ((A.creation a).2 n hn)⟩
  translation := (A.translation.comp S.subtype).codRestrict S (fun a => by
    rw [LinearMap.comp_apply, A.translation_def]
    exact hmode (-2) a A.vacuum a.property hvac)
  translation_def := fun a => Subtype.ext (A.translation_def a)
  translation_rule := fun n a b => ⟨Subtype.ext (A.translation_rule n a b).1,
    Subtype.ext (A.translation_rule n a b).2⟩
  jacobi := by
    intro m n k a b c
    obtain ⟨N, hN⟩ := A.jacobi m n k a b c
    refine ⟨N, fun M hM => Subtype.ext ?_⟩
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_sub, restrictedModes_coe] using hN M hM

end OMA.AffineRigidity
namespace OMA.AffineRigidity

universe u

variable {V W 𝔤 : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

private def wordDegree : List (ℕ × 𝔤) → ℕ
  | [] => 0
  | p :: ps => (p.1 + 1) + wordDegree ps

private def wordEval (A : VertexAlgebra V) (j : 𝔤 →ₗ[ℂ] V) :
    List (ℕ × 𝔤) → V
  | [] => A.vacuum
  | p :: ps => A.mode (-((p.1 + 1 : ℕ) : ℤ)) (j p.2) (wordEval A j ps)

private theorem wordEval_mem (A : VertexAlgebra V) (j : 𝔤 →ₗ[ℂ] V)
    (hj : ∀ x, j x ∈ A.grade 1) (w : List (ℕ × 𝔤)) :
    wordEval A j w ∈ A.grade (wordDegree w : ℤ) := by
  induction w with
  | nil => exact A.vacuum_grade
  | cons p w ih =>
    have h : (1 + (wordDegree w : ℤ) - (-((p.1 + 1 : ℕ) : ℤ)) - 1) =
        (wordDegree (p :: w) : ℤ) := by simp only [wordDegree, Nat.cast_add, Nat.cast_one]; omega
    rw [wordEval, ← h]
    exact A.grading 1 (wordDegree w : ℤ) (-((p.1 + 1 : ℕ) : ℤ))
      (j p.2) (wordEval A j w) (hj _) ih

private def wordSpan (A : VertexAlgebra V) (j : 𝔤 →ₗ[ℂ] V) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range (wordEval A j))

private def wordSlice (A : VertexAlgebra V) (j : 𝔤 →ₗ[ℂ] V) (n : ℤ) : Submodule ℂ V :=
  Submodule.span ℂ {v | ∃ w : List (ℕ × 𝔤), (wordDegree w : ℤ) = n ∧ wordEval A j w = v}

private theorem word_mem_span (A : VertexAlgebra V) (j : 𝔤 →ₗ[ℂ] V) (w : List (ℕ × 𝔤)) :
    wordEval A j w ∈ wordSpan A j :=
  Submodule.subset_span (Set.mem_range_self w)

private theorem word_span_proj_mem (A : VertexAlgebra V) (j : 𝔤 →ₗ[ℂ] V)
    (hj : ∀ x, j x ∈ A.grade 1) (n : ℤ) {v : V} (hv : v ∈ wordSpan A j) :
    gradeProj A n v ∈ wordSlice A j n := by
  have H : wordSpan A j ≤ (wordSlice A j n).comap (gradeProj A n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    change gradeProj A n (wordEval A j w) ∈ wordSlice A j n
    by_cases h : (wordDegree w : ℤ) = n
    · rw [proj_self A (h ▸ wordEval_mem A j hj w)]
      exact Submodule.subset_span ⟨w, h, rfl⟩
    · rw [proj_other A h (wordEval_mem A j hj w)]
      exact Submodule.zero_mem _
  exact H hv

private theorem wordSlice_le (A : VertexAlgebra V) (j : 𝔤 →ₗ[ℂ] V) (n : ℤ) :
    wordSlice A j n ≤ wordSpan A j :=
  Submodule.span_le.mpr (by rintro _ ⟨w, _, rfl⟩; exact word_mem_span A j w)

private theorem grade_eq_wordSlice (A : VertexAlgebra V) (j : 𝔤 →ₗ[ℂ] V)
    (hj : ∀ x, j x ∈ A.grade 1) (hs : wordSpan A j = ⊤) (n : ℤ) :
    A.grade n = wordSlice A j n := by
  apply le_antisymm
  · intro v hv
    rw [← proj_self A hv]
    exact word_span_proj_mem A j hj n (hs ▸ Submodule.mem_top)
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, h, rfl⟩
    exact h ▸ wordEval_mem A j hj w

private theorem word_span_neg_modes (A : VertexAlgebra V) (j : 𝔤 →ₗ[ℂ] V)
    (n : ℤ) (hn : n < 0) (x : 𝔤) {v : V} (hv : v ∈ wordSpan A j) :
    A.mode n (j x) v ∈ wordSpan A j := by
  have H : wordSpan A j ≤ (wordSpan A j).comap (A.mode n (j x)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    let p := (-n - 1).toNat
    have hp : (-((p + 1 : ℕ) : ℤ)) = n := by dsimp [p]; omega
    change A.mode n (j x) (wordEval A j w) ∈ wordSpan A j
    rw [← hp]
    exact word_mem_span A j ((p, x) :: w)
  exact H hv

private theorem word_span_current_modes (A : VertexAlgebra V) {level : ℝ}
    (j : Currents (𝔤 := 𝔤) level A) (n : ℤ) (x : 𝔤) {v : V}
    (hv : v ∈ wordSpan A j.map) : A.mode n (j.map x) v ∈ wordSpan A j.map := by
  suffices H : wordSpan A j.map ≤ (wordSpan A j.map).comap (A.mode n (j.map x)) from H hv
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  change A.mode n (j.map x) (wordEval A j.map w) ∈ wordSpan A j.map
  induction w generalizing n x with
  | nil =>
    by_cases hn : n < 0
    · exact word_span_neg_modes A j.map n hn x (word_mem_span A j.map [])
    · rw [wordEval, (A.creation (j.map x)).2 n (le_of_not_gt hn)]
      exact Submodule.zero_mem _
  | cons p w ih =>
    let k : ℤ := -(p.1 + 1 : ℕ)
    change A.mode n (j.map x) (A.mode k (j.map p.2) (wordEval A j.map w)) ∈ wordSpan A j.map
    rw [sub_eq_iff_eq_add.mp (commutator_current A j n k x p.2 (wordEval A j.map w))]
    refine Submodule.add_mem _ (Submodule.add_mem _ (ih _ _) ?_) ?_
    · split_ifs
      · exact Submodule.smul_mem _ _ (word_mem_span A j.map w)
      · exact Submodule.zero_mem _
    · apply word_span_neg_modes A j.map k (by dsimp [k]; omega) p.2
      exact ih _ _

private def stableModes (A : VertexAlgebra V) (S : Submodule ℂ V) : Submodule ℂ V where
  carrier := {a | ∀ n (b : V), b ∈ S → A.mode n a b ∈ S}
  zero_mem' := by intro n b hb; simp
  add_mem' := by
    intro a b ha hb n v hv
    change A.mode n (a + b) v ∈ S
    simp only [map_add, LinearMap.add_apply]
    exact S.add_mem (ha n v hv) (hb n v hv)
  smul_mem' := by
    intro r a ha n v hv
    change A.mode n (r • a) v ∈ S
    simp only [map_smul, LinearMap.smul_apply]
    exact S.smul_mem _ (ha n v hv)

private theorem stableModes_vacuum (A : VertexAlgebra V) (S : Submodule ℂ V) :
    A.vacuum ∈ stableModes A S := by
  intro n b hb
  rw [A.vacuum_mode]
  split_ifs
  · exact hb
  · exact S.zero_mem

private theorem stableModes_closed (A : VertexAlgebra V) (S : Submodule ℂ V) (n : ℤ)
    {a b : V} (ha : a ∈ stableModes A S) (hb : b ∈ stableModes A S) :
    A.mode n a b ∈ stableModes A S := fun k c hc => iterate_mem A S n k a b c hc ha hb

private theorem stableModes_of_currents (A : VertexAlgebra V) (j : 𝔤 →ₗ[ℂ] V)
    (S : Submodule ℂ V) (h : ∀ x, j x ∈ stableModes A S) :
    wordSpan A j ≤ stableModes A S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  induction w with
  | nil => exact stableModes_vacuum A S
  | cons p w ih => exact stableModes_closed A S _ (h p.2) ih

private def gradedId (A : VertexAlgebra V) : GradedHom A A where
  map := LinearMap.id
  grading := fun _ _ h => h
  vacuum := rfl
  modes := fun _ _ _ => rfl

private def gradedComp {X : Type u} [AddCommGroup X] [Module ℂ X]
    {A : VertexAlgebra V} {B : VertexAlgebra W} {C : VertexAlgebra X}
    (g : GradedHom B C) (f : GradedHom A B) : GradedHom A C where
  map := g.map.comp f.map
  grading := fun n v hv => g.grading n _ (f.grading n v hv)
  vacuum := by rw [LinearMap.comp_apply, f.vacuum, g.vacuum]
  modes := fun n a b => by simp only [LinearMap.comp_apply, f.modes, g.modes]

private theorem universal_wordSpan (A : VertexAlgebra V) {level : ℝ}
    (j : Currents (𝔤 := 𝔤) level A) (hU : Universal A j) : wordSpan A j.map = ⊤ := by
  let S := wordSpan A j.map
  have hvac : A.vacuum ∈ S := word_mem_span A j.map []
  have hclosed : S ≤ stableModes A S :=
    stableModes_of_currents A j.map S fun x n b hb => word_span_current_modes A j n x hb
  let B := restrictVA A S hvac (fun n a b ha hb => hclosed ha n b hb)
    (fun n _ hv => wordSlice_le A j.map n (word_span_proj_mem A j.map j.weight_one n hv))
  have hj (x : 𝔤) : j.map x ∈ S := by
    have h := word_mem_span A j.map [(0,x)]
    change A.mode (-1) (j.map x) A.vacuum ∈ S at h
    rwa [(A.creation _).1] at h
  let j' : Currents (𝔤 := 𝔤) level B :=
    { map := j.map.codRestrict S hj
      weight_one := j.weight_one
      zero_mode := fun x y => Subtype.ext (j.zero_mode x y)
      first_mode := fun x y => Subtype.ext (j.first_mode x y)
      higher_modes := fun n hn x y => Subtype.ext (j.higher_modes n hn x y) }
  let g : GradedHom B A :=
    { map := S.subtype
      grading := fun _ _ h => h
      vacuum := rfl
      modes := fun _ _ _ => rfl }
  obtain ⟨f, hf, _⟩ := hU S B j'
  obtain ⟨f₀, hf₀, huniq⟩ := hU V A j
  have eq₁ : gradedComp g f = f₀ := huniq _ (fun x => by
    change ((f.map (j.map x) : S) : V) = j.map x
    rw [hf x]
    rfl)
  have eq₂ : gradedId A = f₀ := huniq _ fun _ => rfl
  have eq := eq₁.trans eq₂.symm
  apply eq_top_iff.mpr
  intro v _
  have h := congrArg (fun h : GradedHom A A => h.map v) eq
  change ((f.map v : S) : V) = v at h
  exact h ▸ (f.map v).property

private def mapCurrents (A : VertexAlgebra V) (B : VertexAlgebra W) {level : ℝ}
    (j : Currents (𝔤 := 𝔤) level A) (f : GradedHom A B) : Currents (𝔤 := 𝔤) level B where
  map := f.map.comp j.map
  weight_one := fun x => f.grading _ _ (j.weight_one x)
  zero_mode := fun x y => by simp only [LinearMap.comp_apply, ← f.modes, j.zero_mode]
  first_mode := fun x y => by
    simp only [LinearMap.comp_apply, ← f.modes, j.first_mode, map_smul, f.vacuum]
  higher_modes := fun n hn x y => by
    simp only [LinearMap.comp_apply, ← f.modes, j.higher_modes n hn, map_zero]

private theorem map_wordEval (A : VertexAlgebra V) (B : VertexAlgebra W) (j : 𝔤 →ₗ[ℂ] V)
    (f : GradedHom A B) (w : List (ℕ × 𝔤)) :
    f.map (wordEval A j w) = wordEval B (f.map.comp j) w := by
  induction w with
  | nil => exact f.vacuum
  | cons p w ih => rw [wordEval, wordEval, f.modes, ih]; rfl

private theorem wordSpan_map (A : VertexAlgebra V) (B : VertexAlgebra W) (j : 𝔤 →ₗ[ℂ] V)
    (f : GradedHom A B) : (wordSpan A j).map f.map = wordSpan B (f.map.comp j) := by
  rw [wordSpan, wordSpan, Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, (map_wordEval A B j f w).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨w, rfl⟩, map_wordEval A B j f w⟩

private theorem wordSpan_of_surj (A : VertexAlgebra V) (B : VertexAlgebra W)
    (j : 𝔤 →ₗ[ℂ] V) (f : GradedHom A B)
    (hs : Function.Surjective f.map) (ht : wordSpan A j = ⊤) :
    wordSpan B (f.map.comp j) = ⊤ := by
  rw [← wordSpan_map A B j f, ht, Submodule.map_top, LinearMap.range_eq_top]
  exact hs

private theorem word_grades (A : VertexAlgebra V) (j : 𝔤 →ₗ[ℂ] V)
    (hj : ∀ x, j x ∈ A.grade 1) (hs : wordSpan A j = ⊤) :
    (∀ n < (0 : ℤ), A.grade n = ⊥) ∧ A.grade 0 = ℂ ∙ A.vacuum ∧
      A.grade 1 = LinearMap.range j := by
  refine ⟨fun n hn => ?_, ?_, ?_⟩
  · rw [grade_eq_wordSlice A j hj hs]
    apply le_antisymm (Submodule.span_le.mpr ?_) bot_le
    rintro _ ⟨w, hw, rfl⟩
    omega
  · rw [grade_eq_wordSlice A j hj hs]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨w, hw, rfl⟩
      cases w with
      | nil => exact Submodule.subset_span (Set.mem_singleton _)
      | cons p w => simp only [wordDegree, Nat.cast_add] at hw; omega
    · apply Submodule.span_le.mpr
      rintro _ (rfl : _ = A.vacuum)
      exact Submodule.subset_span ⟨[], rfl, rfl⟩
  · rw [grade_eq_wordSlice A j hj hs]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨w, hw, rfl⟩
      cases w with
      | nil => simp [wordDegree] at hw
      | cons p w =>
        have hp : p.1 = 0 := by simp only [wordDegree, Nat.cast_add] at hw; omega
        cases w with
        | nil =>
          refine ⟨p.2, ?_⟩
          simp only [wordEval, hp]
          exact (A.creation _).1.symm
        | cons q w =>
          simp only [wordDegree, Nat.cast_add] at hw
          omega
    · rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨[(0,x)], rfl, (A.creation _).1⟩

end OMA.AffineRigidity
namespace OMA.AffineRigidity

universe u

variable {W : Type u} [AddCommGroup W] [Module ℂ W]

private theorem prodGrade_internal (A : VertexAlgebra W) :
    DirectSum.IsInternal (fun n : ℤ => (A.grade n).prod (A.grade n)) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · apply indep_of_projections _ (fun n => (gradeProj A n).prodMap (gradeProj A n))
    · intro i v hv
      exact Prod.ext (proj_self A hv.1) (proj_self A hv.2)
    · intro i j v h hv
      exact Prod.ext (proj_other A h hv.1) (proj_other A h hv.2)
  · apply eq_top_iff.mpr
    rintro ⟨v₁, v₂⟩ _
    let T := ⨆ n : ℤ, (A.grade n).prod (A.grade n)
    have h₁ : (v₁, 0) ∈ T := by
      change v₁ ∈ T.comap (LinearMap.inl ℂ W W)
      rw [grade_le_of_le_on_pieces A (T.comap (LinearMap.inl ℂ W W)) (fun n v h =>
        le_iSup (fun n : ℤ => (A.grade n).prod (A.grade n)) n
          (Submodule.mem_prod.mpr ⟨h, (A.grade n).zero_mem⟩))]
      trivial
    have h₂ : (0, v₂) ∈ T := by
      change v₂ ∈ T.comap (LinearMap.inr ℂ W W)
      rw [grade_le_of_le_on_pieces A (T.comap (LinearMap.inr ℂ W W)) (fun n v h =>
        le_iSup (fun n : ℤ => (A.grade n).prod (A.grade n)) n
          (Submodule.mem_prod.mpr ⟨(A.grade n).zero_mem, h⟩))]
      trivial
    simpa using T.add_mem h₁ h₂

private def liftModes (A : VertexAlgebra W) (f : Modes W) : Modes (W × W) := fun n =>
  LinearMap.mk₂ ℂ (deformedMode A f n)
    (by
      intro a b c
      apply Prod.ext
      · simp [deformedMode]
      · simp [deformedMode] <;> abel)
    (by
      intro r a b
      apply Prod.ext <;> simp [deformedMode, smul_add])
    (by
      intro a b c
      apply Prod.ext
      · simp [deformedMode]
      · simp [deformedMode] <;> abel)
    (by
      intro r a b
      apply Prod.ext <;> simp [deformedMode, smul_add])

private noncomputable def deformedVA (A : VertexAlgebra W) (f : Modes W)
    (hf : FirstOrderDeformation A f) : VertexAlgebra (W × W) where
  grade n := (A.grade n).prod (A.grade n)
  direct_sum := prodGrade_internal A
  finite_grade n := by
    letI := A.finite_grade n
    let g : ((A.grade n).prod (A.grade n)) →ₗ[ℂ] (A.grade n) × (A.grade n) :=
      (((LinearMap.fst ℂ W W).comp ((A.grade n).prod (A.grade n)).subtype).codRestrict
        (A.grade n) (fun v => v.property.1)).prod
        (((LinearMap.snd ℂ W W).comp ((A.grade n).prod (A.grade n)).subtype).codRestrict
        (A.grade n) (fun v => v.property.2))
    apply Module.Finite.of_injective g
    intro a b h
    exact Subtype.ext (Prod.ext (congrArg (fun z => (z.1 : W)) h)
      (congrArg (fun z => (z.2 : W)) h))
  bounded_below := by
    obtain ⟨n, hn⟩ := A.bounded_below
    exact ⟨n, fun i hi => by simp [hn i hi]⟩
  vacuum := (A.vacuum, 0)
  vacuum_grade := ⟨A.vacuum_grade, Submodule.zero_mem _⟩
  mode := liftModes A f
  grading := by
    intro p q n a b ha hb
    exact ⟨A.grading p q n _ _ ha.1 hb.1, Submodule.add_mem _
      (Submodule.add_mem _ (A.grading p q n _ _ ha.1 hb.2)
        (A.grading p q n _ _ ha.2 hb.1)) (hf.1 p q n _ _ ha.1 hb.1)⟩
  truncation := by
    intro a b
    obtain ⟨N₁, h₁⟩ := A.truncation a.1 b.1
    obtain ⟨N₂, h₂⟩ := A.truncation a.1 b.2
    obtain ⟨N₃, h₃⟩ := A.truncation a.2 b.1
    obtain ⟨N₄, h₄⟩ := hf.2.1 a.1 b.1
    let N := max (max N₁ N₂) (max N₃ N₄)
    refine ⟨N, fun n hn => ?_⟩
    change deformedMode A f n a b = 0
    simp [deformedMode, h₁ n (by omega), h₂ n (by omega), h₃ n (by omega), h₄ n (by omega)]
  vacuum_mode := by
    intro n a
    change deformedMode A f n (A.vacuum, 0) a = _
    by_cases hn : n = -1 <;> simp [deformedMode, A.vacuum_mode, hf.2.2.1, hn]
  creation := by
    intro a
    constructor
    · change deformedMode A f (-1) a (A.vacuum, 0) = a
      simp [deformedMode, A.creation, hf.2.2.1]
    · intro n hn
      change deformedMode A f n a (A.vacuum, 0) = 0
      simp [deformedMode, (A.creation _).2 n hn, hf.2.2.1]
  translation := A.translation.prodMap A.translation
  translation_def := by
    intro a
    change (A.translation a.1, A.translation a.2) = deformedMode A f (-2) a (A.vacuum, 0)
    simp [deformedMode, A.translation_def, hf.2.2.1]
  translation_rule := by
    intro n a b
    have h₁ := (A.translation_rule n a.1 b.1).1
    have h₂ := (A.translation_rule n a.1 b.2).1
    have h₃ := (A.translation_rule n a.2 b.1).1
    have h₄ := (hf.2.2.2.1 n a.1 b.1).1
    have h₅ := (A.translation_rule n a.1 b.1).2
    have h₆ := (A.translation_rule n a.1 b.2).2
    have h₇ := (A.translation_rule n a.2 b.1).2
    have h₈ := (hf.2.2.2.1 n a.1 b.1).2
    constructor
    · apply Prod.ext
      · exact h₁
      · change A.translation (A.mode n a.1 b.2 + A.mode n a.2 b.1 + f n a.1 b.1) -
          (A.mode n a.1 (A.translation b.2) + A.mode n a.2 (A.translation b.1) +
            f n a.1 (A.translation b.1)) = _
        change _ = (-(n : ℂ)) • (A.mode (n-1) a.1 b.2 + A.mode (n-1) a.2 b.1 + f (n-1) a.1 b.1)
        simp only [map_add, smul_add]
        rw [← h₂, ← h₃, ← h₄]
        abel
    · apply Prod.ext
      · exact h₅
      · change A.mode n (A.translation a.1) b.2 + A.mode n (A.translation a.2) b.1 +
          f n (A.translation a.1) b.1 = (-(n : ℂ)) •
            (A.mode (n-1) a.1 b.2 + A.mode (n-1) a.2 b.1 + f (n-1) a.1 b.1)
        rw [h₆, h₇, h₈, smul_add, smul_add]
  jacobi := hf.2.2.2.2

private noncomputable def deformFst (A : VertexAlgebra W) (f : Modes W)
    (hf : FirstOrderDeformation A f) : GradedHom (deformedVA A f hf) A where
  map := LinearMap.fst ℂ W W
  grading := fun _ _ h => h.1
  vacuum := rfl
  modes := fun _ _ _ => rfl

private theorem deformProj_fst (A : VertexAlgebra W) (f : Modes W)
    (hf : FirstOrderDeformation A f) (n : ℤ) (v : W × W) :
    (gradeProj (deformedVA A f hf) n v).1 = gradeProj A n v.1 :=
  (gradeProj_comm (deformedVA A f hf) A (LinearMap.fst ℂ W W) (fun _ _ h => h.1) n v).symm

private theorem deformProj_snd (A : VertexAlgebra W) (f : Modes W)
    (hf : FirstOrderDeformation A f) (n : ℤ) (v : W × W) :
    (gradeProj (deformedVA A f hf) n v).2 = gradeProj A n v.2 :=
  (gradeProj_comm (deformedVA A f hf) A (LinearMap.snd ℂ W W) (fun _ _ h => h.2) n v).symm

end OMA.AffineRigidity
namespace OMA.AffineRigidity

universe u

variable {V W 𝔤 : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

-- The factorization uses the simplicity of the original quotient, as in Linshaw–Qi,
-- arXiv:2601.12017, Section 3.
private theorem trivial_of_current_lift {level : ℝ} (U : VertexAlgebra V) (L : VertexAlgebra W)
    (j : Currents (𝔤 := 𝔤) level U) (hU : Universal U j)
    (π : GradedHom U L) (hπ : Function.Surjective π.map) (hs : GradedSimple L)
    (infinitesimal : Modes W) (hd : FirstOrderDeformation L infinitesimal)
    (j' : Currents (𝔤 := 𝔤) level (deformedVA L infinitesimal hd))
    (hj' : ∀ x, (j'.map x).1 = π.map (j.map x)) :
    TrivialDeformation L infinitesimal := by
  classical
  let E := deformedVA L infinitesimal hd
  obtain ⟨f, hf, _⟩ := hU (W × W) E j'
  obtain ⟨π₀, _, hπ₀⟩ := hU W L (mapCurrents U L j π)
  have H : gradedComp (deformFst L infinitesimal hd) f = π := by
    apply (hπ₀ _ (fun x => ?_)).trans (hπ₀ π fun _ => rfl).symm
    change (f.map (j.map x)).1 = π.map (j.map x)
    rw [hf x, hj' x]
  have hfst (v : V) : (f.map v).1 = π.map v :=
    congrArg (fun g : GradedHom U L => g.map v) H
  let I : Submodule ℂ W := f.map.range.comap (LinearMap.inr ℂ W W)
  have hIgraded : (⨆ n : ℤ, I ⊓ L.grade n) = I := by
    apply le_antisymm (iSup_le fun _ => inf_le_left)
    intro w hw
    apply submodule_of_proj L
    intro n
    apply le_iSup (fun n : ℤ => I ⊓ L.grade n) n
    refine ⟨?_, proj_mem _ _ _⟩
    obtain ⟨v, hv⟩ : ∃ v, f.map v = (0, w) := hw
    refine ⟨gradeProj U n v, ?_⟩
    rw [← gradeProj_comm U E f.map f.grading, hv]
    exact Prod.ext (by rw [deformProj_fst]; simp) (deformProj_snd L infinitesimal hd n (0,w))
  have hIideal : ∀ (n : ℤ) (a b : W), b ∈ I → L.mode n a b ∈ I ∧ L.mode n b a ∈ I := by
    intro n a b hb
    obtain ⟨v, hv⟩ : ∃ v, f.map v = (0, b) := hb
    obtain ⟨u, hu⟩ := hπ a
    have hau : (f.map u).1 = a := (hfst u).trans hu
    constructor
    · refine ⟨U.mode n u v, ?_⟩
      rw [f.modes, hv]
      change deformedMode L infinitesimal n (f.map u) (0,b) = _
      simp [deformedMode, hau]
    · refine ⟨U.mode n v u, ?_⟩
      rw [f.modes, hv]
      change deformedMode L infinitesimal n (0,b) (f.map u) = _
      simp [deformedMode, hau]
  have hIbot : I = ⊥ := (hs.2 _ hIgraded hIideal).resolve_right (by
    intro htop
    have hw : L.vacuum ∈ I := htop ▸ Submodule.mem_top
    obtain ⟨v, hv⟩ : ∃ v, f.map v = (0,L.vacuum) := hw
    have hw₀ : (0,L.vacuum) ∈ E.grade 0 := ⟨Submodule.zero_mem _, L.vacuum_grade⟩
    let u := gradeProj U 0 v
    have hu : f.map u = (0,L.vacuum) := by
      rw [show u = gradeProj U 0 v from rfl, ← gradeProj_comm U E f.map f.grading,
        hv, proj_self E hw₀]
    have hg := (word_grades U j.map j.weight_one (universal_wordSpan U j hU)).2.1
    have hu₀ : u ∈ ℂ ∙ U.vacuum := hg ▸ proj_mem U 0 v
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hu₀
    rw [← hr, map_smul, f.vacuum] at hu
    apply hs.1
    simpa [E, deformedVA] using (congrArg Prod.snd hu).symm)
  have hker (v : V) (hv : π.map v = 0) : f.map v = 0 := by
    have hx : (f.map v).1 = 0 := (hfst v).trans hv
    have hi : (f.map v).2 ∈ I := ⟨v, Prod.ext hx rfl⟩
    rw [hIbot, Submodule.mem_bot] at hi
    exact Prod.ext hx hi
  obtain ⟨s, hsid⟩ := π.map.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hπ)
  have hsec (a : W) : π.map (s a) = a := LinearMap.congr_fun hsid a
  let g : W →ₗ[ℂ] W := (LinearMap.snd ℂ W W).comp (f.map.comp s)
  have hg (v : V) : g (π.map v) = (f.map v).2 := by
    have eq : f.map (s (π.map v) - v) = 0 :=
      hker _ (by simp only [map_sub, hsec, sub_self])
    rw [map_sub, sub_eq_zero] at eq
    exact congrArg Prod.snd eq
  refine ⟨-g, ?_, ?_, ?_⟩
  · intro n a ha
    obtain ⟨v, hv, rfl⟩ := grade_surj U L π.map π.grading hπ n a ha
    change -g (π.map v) ∈ L.grade n
    rw [hg]
    exact (L.grade n).neg_mem (f.grading n v hv).2
  · rw [LinearMap.neg_apply, ← π.vacuum, hg, f.vacuum]
    simp [E, deformedVA]
  · intro n a b
    obtain ⟨u, rfl⟩ := hπ a
    obtain ⟨v, rfl⟩ := hπ b
    have hh := congrArg Prod.snd (f.modes n u v)
    change (f.map (U.mode n u v)).2 =
      L.mode n (f.map u).1 (f.map v).2 + L.mode n (f.map u).2 (f.map v).1 +
        infinitesimal n (f.map u).1 (f.map v).1 at hh
    rw [← hg, π.modes, hfst, hfst, ← hg, ← hg] at hh
    simp only [LinearMap.neg_apply, map_neg]
    rw [hh]
    abel

private theorem trivial_of_zero_current {level : ℝ} (L : VertexAlgebra W)
    (j : Currents (𝔤 := 𝔤) level L) (hspan : wordSpan L j.map = ⊤)
    (hz : j.map = 0) (f : Modes W) (hf : FirstOrderDeformation L f) :
    TrivialDeformation L f := by
  have h : wordSpan L j.map ≤ ℂ ∙ L.vacuum := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    cases w with
    | nil => exact Submodule.subset_span (Set.mem_singleton _)
    | cons p w => simp [wordEval, hz]
  refine ⟨0, fun n a ha => by simp, by simp, fun n a b => ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (h (hspan ▸ Submodule.mem_top) : a ∈ _)
  rw [← hr]
  simp [hf.2.2.1]

private theorem current_inj_or_zero {level : ℝ} [LieAlgebra.IsSimple ℂ 𝔤]
    (A : VertexAlgebra V) (j : Currents (𝔤 := 𝔤) level A) :
    Function.Injective j.map ∨ j.map = 0 := by
  let K : LieIdeal ℂ 𝔤 :=
    { LinearMap.ker j.map with
      lie_mem := fun {x y} hy => by
        change j.map ⁅x, y⁆ = 0
        rw [← j.zero_mode, LinearMap.mem_ker.mp hy, map_zero] }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top K with H | H
  · exact Or.inl (LinearMap.ker_eq_bot.mp (congrArg LieSubmodule.toSubmodule H))
  · exact Or.inr (LinearMap.ker_eq_top.mp (congrArg LieSubmodule.toSubmodule H))

end OMA.AffineRigidity
namespace OMA.AffineRigidity

universe u

variable {V W 𝔤 : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

private theorem mode_comm_two (A : VertexAlgebra V) (m k : ℤ) (a b c : V)
    (h : ∀ i : ℕ, 2 ≤ i → A.mode (i : ℤ) a b = 0) :
    A.mode m a (A.mode k b c) - A.mode k b (A.mode m a c) =
      A.mode (m + k) (A.mode 0 a b) c +
        (m : ℂ) • A.mode (m + k - 1) (A.mode 1 a b) c := by
  rw [commutator_sum A m k a b c h]
  simp [Finset.sum_range_succ, binomial_zero_right, binomial_one_right]

private theorem mode_zero_comm (A : VertexAlgebra V) (k : ℤ) (a b c : V) :
    A.mode 0 a (A.mode k b c) - A.mode k b (A.mode 0 a c) =
      A.mode k (A.mode 0 a b) c := by
  obtain ⟨n, hn⟩ := A.truncation a b
  let M := n.toNat + 1
  have hM : ∀ i : ℕ, M ≤ i → A.mode (i : ℤ) a b = 0 := fun i hi =>
    hn i (by dsimp [M] at hi; omega)
  rw [commutator_sum A 0 k a b c hM, Finset.sum_eq_single 0]
  · simp [binomial_zero_right]
  · intro i hi hi0
    simp [binomial_zero_left_of_pos (Nat.pos_of_ne_zero hi0)]
  · simp [M]

private theorem mode_zero_skew (A : VertexAlgebra V) (a b : V)
    (h : ∀ i : ℕ, 2 ≤ i → A.mode (i : ℤ) a b = 0)
    (hD : A.translation (A.mode 1 a b) = 0) :
    A.mode 0 a b = -A.mode 0 b a := by
  have H := mode_comm_two A (-1) 0 a b A.vacuum h
  norm_num only [A.creation, map_zero, zero_sub, Int.cast_neg, Int.cast_one, add_zero,
    neg_smul, one_smul] at H
  rw [← A.translation_def, hD, neg_zero, add_zero] at H
  exact H.symm

private theorem translation_vacuum (A : VertexAlgebra V) :
    A.translation A.vacuum = 0 := by
  rw [A.translation_def, A.vacuum_mode]
  rw [if_neg (by decide : (-2 : ℤ) ≠ -1)]

private def bilinearIn {X Y Z : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
    [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z] (f : X →ₗ[ℂ] Y →ₗ[ℂ] Z)
    (S : Submodule ℂ Z) (h : ∀ x y, f x y ∈ S) : X →ₗ[ℂ] Y →ₗ[ℂ] S :=
  LinearMap.mk₂ ℂ (fun x y => ⟨f x y, h x y⟩)
    (fun x y z => Subtype.ext (by simp))
    (fun a x y => Subtype.ext (by simp))
    (fun x y z => Subtype.ext (by simp))
    (fun a x y => Subtype.ext (by simp))

private noncomputable def vacuumEquiv (A : VertexAlgebra V) (h₀ : A.grade 0 = ℂ ∙ A.vacuum)
    (hv : A.vacuum ≠ 0) : ℂ ≃ₗ[ℂ] A.grade 0 :=
  LinearEquiv.ofBijective
    { toFun := fun c => ⟨c • A.vacuum, Submodule.smul_mem _ c A.vacuum_grade⟩
      map_add' := fun _ _ => Subtype.ext (add_smul _ _ _)
      map_smul' := fun _ _ => Subtype.ext (smul_assoc _ _ _) }
    ⟨fun c d h => by
      have hcd : c • A.vacuum = d • A.vacuum := congrArg Subtype.val h
      exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hcd, sub_self])).resolve_right hv),
     fun x => by
      have hx : (x : V) ∈ ℂ ∙ A.vacuum := h₀ ▸ x.property
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
      exact ⟨a, Subtype.ext ha⟩⟩

private noncomputable def currentEquiv {level : ℝ} (A : VertexAlgebra V)
    (j : Currents (𝔤 := 𝔤) level A)
    (h : A.grade 1 = LinearMap.range j.map) (hinj : Function.Injective j.map) :
    𝔤 ≃ₗ[ℂ] A.grade 1 :=
  LinearEquiv.ofBijective (j.map.codRestrict _ j.weight_one)
    ⟨fun _ _ he => hinj (congrArg Subtype.val he), fun x => by
      obtain ⟨y, hy⟩ : (x : V) ∈ LinearMap.range j.map := h ▸ x.property
      exact ⟨y, Subtype.ext hy⟩⟩

private structure Normalized {level : ℝ} (L : VertexAlgebra W) (f : Modes W)
    (hf : FirstOrderDeformation L f) (j : Currents (𝔤 := 𝔤) level L) where
  map : 𝔤 →ₗ[ℂ] W × W
  delta : ℂ
  fst : ∀ x, (map x).1 = j.map x
  grade : ∀ x, map x ∈ (deformedVA L f hf).grade 1
  zero : ∀ x y, deformedMode L f 0 (map x) (map y) = map ⁅x,y⁆
  one : ∀ x y, deformedMode L f 1 (map x) (map y) =
    (((level : ℂ) * LieModule.traceForm ℂ 𝔤 𝔤 x y) • L.vacuum,
      (delta * LieModule.traceForm ℂ 𝔤 𝔤 x y) • L.vacuum)
  higher : ∀ (n : ℤ), 2 ≤ n → ∀ x y, deformedMode L f n (map x) (map y) = 0

private theorem lifted_higher (L : VertexAlgebra W) (f : Modes W) (hf : FirstOrderDeformation L f)
    (hn : ∀ i < (0 : ℤ), L.grade i = ⊥) (a b : W × W)
    (ha : a ∈ (deformedVA L f hf).grade 1) (hb : b ∈ (deformedVA L f hf).grade 1)
    (n : ℤ) (h : 2 ≤ n) : deformedMode L f n a b = 0 := by
  have H := (deformedVA L f hf).grading 1 1 n a b ha hb
  change deformedMode L f n a b ∈ (L.grade (1 + 1 - n - 1)).prod
    (L.grade (1 + 1 - n - 1)) at H
  have hz := hn (1 + 1 - n - 1) (by omega)
  rw [hz] at H
  exact Prod.ext (by simpa using H.1) (by simpa using H.2)

private theorem normalized_to_currents {level : ℝ} (L : VertexAlgebra W) (f : Modes W)
    (hf : FirstOrderDeformation L f) (j : Currents (𝔤 := 𝔤) level L)
    (c : Normalized L f hf j) (h : c.delta = 0) :
    ∃ j' : Currents (𝔤 := 𝔤) level (deformedVA L f hf),
      ∀ x, (j'.map x).1 = j.map x := by
  refine ⟨
    { map := c.map
      weight_one := c.grade
      zero_mode := c.zero
      first_mode := fun x y => ?_
      higher_modes := c.higher }, c.fst⟩
  rw [show (deformedVA L f hf).mode 1 (c.map x) (c.map y) =
    deformedMode L f 1 (c.map x) (c.map y) by rfl, c.one, h]
  simp [deformedVA]

end OMA.AffineRigidity

open scoped BigOperators
open Module

namespace OMA.AffineRigidity

universe u

variable {𝔤 M : Type u} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsSimple ℂ 𝔤] [AddCommGroup M] [Module ℂ M]

private noncomputable abbrev kill (𝔤 : Type u) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] :=
  killingForm ℂ 𝔤

private noncomputable def kb (𝔤 : Type u) [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    [FiniteDimensional ℂ 𝔤] : Basis (Fin (Module.finrank ℂ 𝔤)) ℂ 𝔤 :=
  Module.finBasis ℂ 𝔤

private noncomputable def kd (𝔤 : Type u) [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤] :
    Basis (Fin (Module.finrank ℂ 𝔤)) ℂ 𝔤 :=
  (kill 𝔤).dualBasis (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ 𝔤) (kb 𝔤)

private theorem kill_symm (x y : 𝔤) : kill 𝔤 x y = kill 𝔤 y x :=
  LieModule.traceForm_comm ℂ 𝔤 𝔤 x y

private theorem kd_coord (x : 𝔤) (i : Fin (Module.finrank ℂ 𝔤)) :
    (kd 𝔤).repr x i = kill 𝔤 x (kb 𝔤 i) :=
  LinearMap.BilinForm.dualBasis_repr_apply _ _ _ _

private theorem kb_coord (x : 𝔤) (i : Fin (Module.finrank ℂ 𝔤)) :
    (kb 𝔤).repr x i = kill 𝔤 x (kd 𝔤 i) := by
  have H : (kill 𝔤).dualBasis (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ 𝔤)
      (kd 𝔤) = kb 𝔤 :=
    LinearMap.BilinForm.dualBasis_dualBasis _ ⟨kill_symm⟩ _
  conv_lhs => rw [← H]
  exact LinearMap.BilinForm.dualBasis_repr_apply _ _ _ _

private theorem kb_expand (x : 𝔤) :
    (∑ i, kill 𝔤 x (kd 𝔤 i) • kb 𝔤 i) = x := by
  simpa only [← kb_coord] using (kb 𝔤).sum_repr x

private theorem kd_expand (x : 𝔤) :
    (∑ i, kill 𝔤 x (kb 𝔤 i) • kd 𝔤 i) = x := by
  simpa only [← kd_coord] using (kd 𝔤).sum_repr x

-- A symmetric dual pair can be exchanged in any bilinear expression.
private theorem dual_sum_swap (F : 𝔤 →ₗ[ℂ] 𝔤 →ₗ[ℂ] M) :
    (∑ i, F (kb 𝔤 i) (kd 𝔤 i)) = ∑ i, F (kd 𝔤 i) (kb 𝔤 i) := by
  calc
    _ = ∑ i, ∑ j, kill 𝔤 (kd 𝔤 i) (kd 𝔤 j) • F (kb 𝔤 i) (kb 𝔤 j) := by
      apply Finset.sum_congr rfl
      intro i _
      have H := congrArg (fun z => F (kb 𝔤 i) z) (kb_expand (kd 𝔤 i))
      simpa only [map_sum, map_smul] using H.symm
    _ = ∑ j, ∑ i, kill 𝔤 (kd 𝔤 j) (kd 𝔤 i) • F (kb 𝔤 i) (kb 𝔤 j) := by
      rw [Finset.sum_comm]
      congr 1
      funext j
      exact Finset.sum_congr rfl fun i _ => by rw [kill_symm (kd 𝔤 i) (kd 𝔤 j)]
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have H := congrArg (fun z => F z (kb 𝔤 j)) (kb_expand (kd 𝔤 j))
      simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] using H

private theorem dual_sum_inv (x : 𝔤) (F : 𝔤 →ₗ[ℂ] 𝔤 →ₗ[ℂ] M) :
    (∑ i, F ⁅x, kb 𝔤 i⁆ (kd 𝔤 i)) + (∑ i, F (kb 𝔤 i) ⁅x, kd 𝔤 i⁆) = 0 := by
  have h₁ : (∑ i, F ⁅x, kb 𝔤 i⁆ (kd 𝔤 i)) =
      ∑ i, ∑ j, kill 𝔤 ⁅x, kb 𝔤 j⁆ (kd 𝔤 i) • F (kb 𝔤 i) (kd 𝔤 j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => arg 1; rw [← kb_expand ⁅x, kb 𝔤 j⁆]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have h₂ : (∑ i, F (kb 𝔤 i) ⁅x, kd 𝔤 i⁆) =
      ∑ i, ∑ j, kill 𝔤 ⁅x, kd 𝔤 i⁆ (kb 𝔤 j) • F (kb 𝔤 i) (kd 𝔤 j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => arg 2; rw [← kd_expand ⁅x, kd 𝔤 i⁆]
    simp only [map_sum, map_smul]
  rw [h₁, h₂, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j hj
  have h := LieModule.traceForm_apply_lie_apply' ℂ 𝔤 𝔤 x (kb 𝔤 j) (kd 𝔤 i)
  change kill 𝔤 ⁅x, kb 𝔤 j⁆ (kd 𝔤 i) = -kill 𝔤 (kb 𝔤 j) ⁅x, kd 𝔤 i⁆ at h
  rw [← add_smul, h, kill_symm ⁅x, kd 𝔤 i⁆ (kb 𝔤 j), neg_add_cancel, zero_smul]

private theorem kill_sum_diag :
    (∑ i, kill 𝔤 (kd 𝔤 i) (kb 𝔤 i)) = (Module.finrank ℂ 𝔤 : ℂ) := by
  simp [← kd_coord]

private theorem adj_casimir (x : 𝔤) :
    (∑ i, ⁅kb 𝔤 i, ⁅kd 𝔤 i, x⁆⁆) = x := by
  apply sub_eq_zero.mp
  apply (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ 𝔤).1
  intro y
  change kill 𝔤 ((∑ i, ⁅kb 𝔤 i, ⁅kd 𝔤 i, x⁆⁆) - x) y = 0
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  simp only [map_sum, LinearMap.sum_apply]
  calc
    _ = ∑ i, kill 𝔤 (kd 𝔤 i) ⁅x, ⁅y, kb 𝔤 i⁆⁆ := by
      apply Finset.sum_congr rfl
      intro i hi
      change LieModule.traceForm ℂ 𝔤 𝔤 ⁅kb 𝔤 i, ⁅kd 𝔤 i, x⁆⁆ y =
        LieModule.traceForm ℂ 𝔤 𝔤 (kd 𝔤 i) ⁅x, ⁅y, kb 𝔤 i⁆⁆
      rw [LieModule.traceForm_comm _ _ _ _ y,
        ← LieModule.traceForm_apply_lie_apply ℂ 𝔤 𝔤 y (kb 𝔤 i) ⁅kd 𝔤 i, x⁆,
        LieModule.traceForm_comm _ _ _ _ ⁅kd 𝔤 i, x⁆,
        LieModule.traceForm_apply_lie_apply]
    _ = _ := by
      rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ (kb 𝔤)]
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.comp_apply,
        LieAlgebra.ad_apply, kb_coord]
      exact Finset.sum_congr rfl fun i _ => kill_symm _ _

private theorem bracket_span :
    Submodule.span ℂ (Set.range fun p : 𝔤 × 𝔤 => ⁅p.1,p.2⁆) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  rw [← adj_casimir x]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨(_, _), rfl⟩

end OMA.AffineRigidity
namespace OMA.AffineRigidity

universe u

variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsSimple ℂ 𝔤]

private abbrev br (𝔤 : Type u) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] :
    𝔤 →ₗ[ℂ] 𝔤 →ₗ[ℂ] 𝔤 := LieModule.toEnd ℂ 𝔤 𝔤

-- The adjoint-valued Whitehead contraction uses the Killing-normalized Casimir.
private theorem adjoint_cocycle_exact (c : 𝔤 →ₗ[ℂ] 𝔤 →ₗ[ℂ] 𝔤)
    (hc : ∀ u x y : 𝔤, ⁅x, c u y⁆ - ⁅y, c u x⁆ - c u ⁅x,y⁆ =
      ⁅u, c x y⁆ - c ⁅u,x⁆ y + c ⁅u,y⁆ x) :
    ∃ f : 𝔤 →ₗ[ℂ] 𝔤, ∀ x y, ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x,y⁆ = c x y := by
  let f : 𝔤 →ₗ[ℂ] 𝔤 := ∑ i, (br 𝔤 (kb 𝔤 i)).comp (c (kd 𝔤 i))
  have hf (x : 𝔤) : f x = ∑ i, ⁅kb 𝔤 i, c (kd 𝔤 i) x⁆ := by
    simp only [f, LinearMap.sum_apply, LinearMap.comp_apply]
    rfl
  refine ⟨f, fun x y => ?_⟩
  have inv (x y : 𝔤) : (∑ i, ⁅⁅x, kb 𝔤 i⁆, c (kd 𝔤 i) y⁆) +
      (∑ i, ⁅kb 𝔤 i, c ⁅x, kd 𝔤 i⁆ y⁆) = 0 := by
    exact dual_sum_inv x ((br 𝔤).compl₁₂ LinearMap.id (c.flip y))
  rw [hf x, hf y, hf ⁅x,y⁆, lie_sum, lie_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  calc
    _ = (∑ i, ⁅kb 𝔤 i, ⁅kd 𝔤 i, c x y⁆⁆) +
        ((∑ i, ⁅⁅x, kb 𝔤 i⁆, c (kd 𝔤 i) y⁆) + (∑ i, ⁅kb 𝔤 i, c ⁅x, kd 𝔤 i⁆ y⁆)) -
        ((∑ i, ⁅⁅y, kb 𝔤 i⁆, c (kd 𝔤 i) x⁆) + (∑ i, ⁅kb 𝔤 i, c ⁅y, kd 𝔤 i⁆ x⁆)) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have H := congrArg (fun z : 𝔤 => ⁅kb 𝔤 i, z⁆) (hc (kd 𝔤 i) x y)
      simp only [lie_sub, lie_add] at H
      rw [← lie_skew (kd 𝔤 i) x, ← lie_skew (kd 𝔤 i) y] at H
      simp only [map_neg, LinearMap.neg_apply, lie_neg, neg_neg] at H
      rw [leibniz_lie x (kb 𝔤 i) (c (kd 𝔤 i) y), leibniz_lie y (kb 𝔤 i) (c (kd 𝔤 i) x)]
      calc
        _ = (⁅kb 𝔤 i, ⁅x, c (kd 𝔤 i) y⁆⁆ - ⁅kb 𝔤 i, ⁅y, c (kd 𝔤 i) x⁆⁆ -
            ⁅kb 𝔤 i, c (kd 𝔤 i) ⁅x,y⁆⁆) +
            ⁅⁅x, kb 𝔤 i⁆, c (kd 𝔤 i) y⁆ - ⁅⁅y, kb 𝔤 i⁆, c (kd 𝔤 i) x⁆ := by abel
        _ = _ := by rw [H]; abel
    _ = _ := by simp only [inv, add_zero, sub_zero, adj_casimir]

private theorem invariant_scalar (F : 𝔤 →ₗ[ℂ] 𝔤 →ₗ[ℂ] ℂ)
    (hF : ∀ x y z : 𝔤, F ⁅x,y⁆ z = -F y ⁅x,z⁆) :
    ∃ a : ℂ, ∀ x y, F x y = a * kill 𝔤 x y := by
  classical
  letI := LieAlgebra.IsSimple.nontrivial ℂ (L := 𝔤)
  let e := (kill 𝔤).toDual (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ 𝔤)
  let T : Module.End ℂ 𝔤 := e.symm.toLinearMap.comp F
  have he (x y : 𝔤) : kill 𝔤 (T x) y = F x y :=
    LinearMap.congr_fun (e.apply_symm_apply (F x)) y
  have hT (x y : 𝔤) : T ⁅x,y⁆ = ⁅x, T y⁆ := by
    apply e.injective
    ext z
    change kill 𝔤 (T ⁅x,y⁆) z = kill 𝔤 ⁅x,T y⁆ z
    rw [he, hF, LieModule.traceForm_apply_lie_apply', he]
  obtain ⟨a, ha⟩ := T.exists_eigenvalue
  let K : LieIdeal ℂ 𝔤 :=
    { T.eigenspace a with
      lie_mem := fun {x y} hy => by
        change y ∈ T.eigenspace a at hy
        change ⁅x,y⁆ ∈ T.eigenspace a
        rw [Module.End.mem_eigenspace_iff] at hy ⊢
        rw [hT, hy, lie_smul] }
  have hK : K ≠ ⊥ := fun H => ha (congrArg LieSubmodule.toSubmodule H)
  have htop := (LieAlgebra.IsSimple.eq_bot_or_eq_top K).resolve_left hK
  refine ⟨a, fun x y => ?_⟩
  have hx : x ∈ K := htop ▸ LieSubmodule.mem_top _
  change x ∈ T.eigenspace a at hx
  rw [← he, Module.End.mem_eigenspace_iff.mp hx, map_smul, LinearMap.smul_apply, smul_eq_mul]

end OMA.AffineRigidity
namespace OMA.AffineRigidity

universe u

variable {W 𝔤 : Type u} [AddCommGroup W] [Module ℂ W]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤]

private theorem normalize {level : ℝ} (L : VertexAlgebra W)
    (j : Currents (𝔤 := 𝔤) level L) (hs : wordSpan L j.map = ⊤) (hvac : L.vacuum ≠ 0)
    (hinj : Function.Injective j.map) (f : Modes W) (hf : FirstOrderDeformation L f) :
    Nonempty (Normalized L f hf j) := by
  classical
  let E := deformedVA L f hf
  obtain ⟨hn, h₀, h₁⟩ := word_grades L j.map j.weight_one hs
  let e := currentEquiv L j h₁ hinj
  let c : 𝔤 →ₗ[ℂ] 𝔤 →ₗ[ℂ] 𝔤 :=
    (bilinearIn ((f 0).compl₁₂ j.map j.map) (L.grade 1) (fun x y => by
      change f 0 (j.map x) (j.map y) ∈ L.grade 1
      simpa using hf.1 1 1 0 _ _ (j.weight_one x) (j.weight_one y))).compr₂ e.symm.toLinearMap
  have hc (x y : 𝔤) : j.map (c x y) = f 0 (j.map x) (j.map y) :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have hmix (x y z t : 𝔤) :
      (E.mode 0 (j.map x,j.map y) (j.map z,j.map t)).2 =
        j.map (⁅x,t⁆ + ⁅y,z⁆ + c x z) := by
    change L.mode 0 (j.map x) (j.map t) + L.mode 0 (j.map y) (j.map z) +
      f 0 (j.map x) (j.map z) = _
    rw [j.zero_mode, j.zero_mode, ← hc, map_add, map_add]
  let v (x : 𝔤) : W × W := (j.map x, 0)
  have vg (x : 𝔤) : v x ∈ E.grade 1 := ⟨j.weight_one x, (L.grade 1).zero_mem⟩
  have v0 (x y : 𝔤) : E.mode 0 (v x) (v y) = (j.map ⁅x,y⁆, j.map (c x y)) := by
    change deformedMode L f 0 _ _ = _
    simp [deformedMode, v, j.zero_mode, hc]
  have grade_zero_pair {a : W × W} (ha : a ∈ E.grade 0) :
      ∃ (r s : ℂ), a = (r • L.vacuum,s • L.vacuum) := by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (h₀ ▸ ha.1)
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (h₀ ▸ ha.2)
    exact ⟨r, s, Prod.ext hr.symm hs.symm⟩
  have g1 (x y : W × W) (hx : x ∈ E.grade 1) (hy : y ∈ E.grade 1) :
      E.mode 1 x y ∈ E.grade 0 := by
    simpa using E.grading 1 1 1 x y hx hy
  have cskew (x y : 𝔤) : c x y = -c y x := by
    have H := mode_zero_skew E (v x) (v y)
      (fun i hi => lifted_higher L f hf hn _ _ (vg x) (vg y) i (by exact_mod_cast hi))
      (by
        obtain ⟨r, s, he⟩ := grade_zero_pair (g1 _ _ (vg x) (vg y))
        rw [he]
        change (L.translation (r • L.vacuum), L.translation (s • L.vacuum)) = 0
        simp [translation_vacuum])
    rw [v0, v0] at H
    apply hinj
    simpa only [Prod.snd_neg, map_neg] using congrArg Prod.snd H
  have cj (u x y : 𝔤) : ⁅x, c u y⁆ - ⁅y, c u x⁆ - c u ⁅x,y⁆ =
      ⁅u, c x y⁆ - c ⁅u,x⁆ y + c ⁅u,y⁆ x := by
    have H := mode_zero_comm E 0 (v u) (v x) (v y)
    rw [v0, v0, v0] at H
    have HH := congrArg Prod.snd H
    simp only [Prod.snd_sub, v] at HH
    have hm₁ (x y t : 𝔤) :
        (E.mode 0 (j.map x,0) (j.map y,j.map t)).2 =
          j.map (⁅x,t⁆ + c x y) := by
      have hh := hmix x 0 y t
      simpa only [map_zero, zero_lie, add_zero] using hh
    have hm₂ (x y t : 𝔤) :
        (E.mode 0 (j.map x,j.map y) (j.map t,0)).2 =
          j.map (⁅y,t⁆ + c x t) := by
      have hh := hmix x y t 0
      simpa only [map_zero, lie_zero, zero_add] using hh
    rw [hm₁, hm₁, hm₂, ← map_sub] at HH
    have HHH := hinj HH
    rw [← lie_skew (c u x) y, cskew x ⁅u,y⁆] at HHH
    calc
      _ = -(⁅u, c x y⁆ + c u ⁅x,y⁆ - (⁅x, c u y⁆ + -c ⁅u,y⁆ x)) +
          ⁅u, c x y⁆ + c ⁅u,y⁆ x - ⁅y, c u x⁆ := by abel
      _ = _ := by rw [HHH]; abel
  obtain ⟨k, hk⟩ := adjoint_cocycle_exact c cj
  let J : 𝔤 →ₗ[ℂ] W × W := j.map.prod (j.map.comp (-k))
  have Jg (x : 𝔤) : J x ∈ E.grade 1 := ⟨j.weight_one x, j.weight_one (-k x)⟩
  have Jz (x y : 𝔤) : E.mode 0 (J x) (J y) = J ⁅x,y⁆ := by
    apply Prod.ext
    · exact j.zero_mode x y
    · change (E.mode 0 (j.map x,j.map (-k x)) (j.map y,j.map (-k y))).2 =
        j.map (-k ⁅x,y⁆)
      rw [hmix]
      apply congrArg (fun v : 𝔤 => j.map v)
      rw [← hk x y, lie_neg, neg_lie, ← lie_skew (k x) y]
      abel
  let e₀ := vacuumEquiv L h₀ hvac
  let P : 𝔤 →ₗ[ℂ] 𝔤 →ₗ[ℂ] ℂ :=
    (bilinearIn (((E.mode 1).compl₁₂ J J).compr₂ (LinearMap.snd ℂ W W)) (L.grade 0)
      (fun x y => (g1 _ _ (Jg x) (Jg y)).2)).compr₂ e₀.symm.toLinearMap
  have hP (x y : 𝔤) : P x y • L.vacuum = (E.mode 1 (J x) (J y)).2 :=
    congrArg Subtype.val (e₀.apply_symm_apply _)
  have hP_inv (x y z : 𝔤) : P ⁅x,y⁆ z = - P y ⁅x,z⁆ := by
    have H := mode_zero_comm E 1 (J x) (J y) (J z)
    have Hvac : E.mode 0 (J x) (E.mode 1 (J y) (J z)) = 0 := by
      obtain ⟨r, s, he⟩ := grade_zero_pair (g1 _ _ (Jg y) (Jg z))
      rw [he]
      change deformedMode L f 0 (J x) (r • L.vacuum, s • L.vacuum) = 0
      simp [deformedMode, (L.creation _).2, hf.2.2.1]
    rw [Hvac, Jz, Jz, zero_sub] at H
    have H' := congrArg Prod.snd H
    simp only [Prod.snd_neg, ← hP, ← neg_smul] at H'
    exact e₀.injective (Subtype.ext H'.symm)
  obtain ⟨δ, hδ⟩ := invariant_scalar P hP_inv
  refine ⟨
    { map := J
      delta := δ
      fst := fun _ => rfl
      grade := Jg
      zero := Jz
      one := ?_
      higher := fun n hn' x y => lifted_higher L f hf hn _ _ (Jg x) (Jg y) n hn' }⟩
  intro x y
  apply Prod.ext
  · exact j.first_mode x y
  · change (E.mode 1 (J x) (J y)).2 = (δ * kill 𝔤 x y) • L.vacuum
    simpa only [hδ] using (hP x y).symm

end OMA.AffineRigidity

namespace OMA.AffineRigidity

open scoped BigOperators
open Module

universe u

variable {V 𝔤 : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤]

private structure AffineSystem (A : VertexAlgebra V) where
  j : 𝔤 →ₗ[ℂ] V
  Z : Module.End ℂ V
  grade : ∀ x, j x ∈ A.grade 1
  zero : ∀ x y, A.mode 0 (j x) (j y) = j ⁅x,y⁆
  one : ∀ x y, A.mode 1 (j x) (j y) = kill 𝔤 x y • Z A.vacuum
  higher : ∀ (n : ℤ), 2 ≤ n → ∀ x y, A.mode n (j x) (j y) = 0
  central₁ : ∀ n a b, A.mode n (Z a) b = Z (A.mode n a b)
  central₂ : ∀ n a b, A.mode n a (Z b) = Z (A.mode n a b)

namespace AffineSystem

variable {A : VertexAlgebra V} (T : AffineSystem (𝔤 := 𝔤) A)

private abbrev J (n : ℤ) (x : 𝔤) : Module.End ℂ V := A.mode n (T.j x)

private theorem affine_comm (m n : ℤ) (x y : 𝔤) (v : V) :
    T.J m x (T.J n y v) - T.J n y (T.J m x v) =
      T.J (m + n) ⁅x,y⁆ v +
        (if m + n = 0 then ((m : ℂ) * kill 𝔤 x y) • T.Z v else 0) := by
  simp only [J]
  rw [mode_comm_two A m n (T.j x) (T.j y) v
    (fun i hi => T.higher i (by exact_mod_cast hi) x y), T.zero, T.one]
  rw [map_smul, LinearMap.smul_apply, T.central₁, A.vacuum_mode]
  split_ifs with a b c
  · rw [smul_smul]
  · omega
  · omega
  · simp

private theorem dual_bracket_zero :
    (∑ i, ⁅kb 𝔤 i, kd 𝔤 i⁆) = 0 := by
  have H := dual_sum_swap (br 𝔤)
  change (∑ i, ⁅kb 𝔤 i, kd 𝔤 i⁆) = ∑ i, ⁅kd 𝔤 i, kb 𝔤 i⁆ at H
  have hrev : (∑ i, ⁅kd 𝔤 i, kb 𝔤 i⁆) = -(∑ i, ⁅kb 𝔤 i, kd 𝔤 i⁆) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (lie_skew (kd 𝔤 i) (kb 𝔤 i)).symm
  have h : (2 : ℂ) • (∑ i, ⁅kb 𝔤 i, kd 𝔤 i⁆) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (H.trans hrev)
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

private theorem adj_casimir_rev (x : 𝔤) :
    (∑ i, ⁅⁅x, kb 𝔤 i⁆, kd 𝔤 i⁆) = x := by
  let F : 𝔤 →ₗ[ℂ] 𝔤 →ₗ[ℂ] 𝔤 :=
    (br 𝔤).compl₁₂ (br 𝔤 x) LinearMap.id
  have H := dual_sum_swap F
  change (∑ i, ⁅⁅x, kb 𝔤 i⁆, kd 𝔤 i⁆) =
    ∑ i, ⁅⁅x, kd 𝔤 i⁆, kb 𝔤 i⁆ at H
  rw [H]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (adj_casimir x)
  rw [← lie_skew ⁅x, kd 𝔤 i⁆ (kb 𝔤 i), ← lie_skew x (kd 𝔤 i), lie_neg, neg_neg]

private noncomputable def sugState : V :=
  ∑ i, T.J (-1) (kb 𝔤 i) (T.j (kd 𝔤 i))

private noncomputable def sugOp : Module.End ℂ V := A.mode 1 T.sugState

private def energyScalar : Module.End ℂ V := (2 : ℕ) • T.Z + LinearMap.id

private theorem current_sug_step (n : ℤ) (x y z : 𝔤) :
    T.J n x (T.J (-1) y (T.j z)) =
      T.J (n - 1) ⁅x,y⁆ (T.j z) +
      (if n - 1 = 0 then ((n : ℂ) * kill 𝔤 x y) • T.Z (T.j z) else 0) +
      T.J (-1) y (T.J n x (T.j z)) := by
  simpa only [sub_eq_add_neg] using
    sub_eq_iff_eq_add.mp (T.affine_comm n (-1) x y (T.j z))

private theorem current_sug_zero (x : 𝔤) : T.J 0 x T.sugState = 0 := by
  rw [sugState, map_sum]
  simp only [T.current_sug_step, zero_sub, neg_ne_zero.mpr one_ne_zero,
    if_false, add_zero, J, T.zero, Finset.sum_add_distrib]
  let F : 𝔤 →ₗ[ℂ] 𝔤 →ₗ[ℂ] V := (A.mode (-1)).compl₁₂ T.j T.j
  exact dual_sum_inv x F

private theorem current_sug_one (x : 𝔤) : T.J 1 x T.sugState = T.energyScalar (T.j x) := by
  rw [sugState, map_sum]
  simp only [T.current_sug_step, sub_self, if_true, Int.cast_one, one_mul,
    Finset.sum_add_distrib, J, T.zero, T.one]
  have ha : (∑ i, T.j ⁅⁅x, kb 𝔤 i⁆, kd 𝔤 i⁆) = T.j x := by
    rw [← map_sum, adj_casimir_rev]
  have hb : (∑ i, kill 𝔤 x (kb 𝔤 i) • T.Z (T.j (kd 𝔤 i))) = T.Z (T.j x) := by
    simp only [← map_smul T.Z, ← map_smul T.j, ← map_sum T.Z, ← map_sum T.j, kd_expand]
  have hc : (∑ i, A.mode (-1) (T.j (kb 𝔤 i))
      (kill 𝔤 x (kd 𝔤 i) • T.Z A.vacuum)) = T.Z (T.j x) := by
    simp only [map_smul, T.central₂, (A.creation _).1]
    simp only [← map_smul T.Z, ← map_smul T.j, ← map_sum T.Z, ← map_sum T.j, kb_expand]
  rw [ha, hb, hc, energyScalar, LinearMap.add_apply, two_nsmul, LinearMap.add_apply,
    LinearMap.id_apply]
  abel

private theorem current_sug_higher (n : ℤ) (hn : 2 ≤ n) (x : 𝔤) :
    T.J n x T.sugState = 0 := by
  rw [sugState, map_sum]
  simp only [T.current_sug_step, if_neg (show n - 1 ≠ 0 by omega), J, T.higher n hn,
    map_zero, add_zero]
  by_cases h : n = 2
  · subst n
    norm_num only at *
    simp only [T.one, ← Finset.sum_smul]
    have hsum : (∑ i, kill 𝔤 ⁅x, kb 𝔤 i⁆ (kd 𝔤 i)) = 0 := by
      change (∑ i, LieModule.traceForm ℂ 𝔤 𝔤 ⁅x, kb 𝔤 i⁆ (kd 𝔤 i)) = 0
      simp_rw [LieModule.traceForm_apply_lie_apply]
      rw [← map_sum, dual_bracket_zero, map_zero]
    rw [hsum, zero_smul]
  · exact Finset.sum_eq_zero fun i _ => T.higher _ (by omega) _ _

private theorem sug_comm (n : ℤ) (x : 𝔤) (v : V) :
    T.sugOp (T.J n x v) - T.J n x (T.sugOp v) =
      (-(n : ℂ)) • T.energyScalar (T.J n x v) := by
  have h := mode_comm_two A n 1 (T.j x) T.sugState v
    (fun i hi => T.current_sug_higher i (by exact_mod_cast hi) x)
  have hzero : A.mode 0 (T.j x) T.sugState = 0 := T.current_sug_zero x
  have hone : A.mode 1 (T.j x) T.sugState = T.energyScalar (T.j x) := T.current_sug_one x
  simp only [hzero, hone, map_zero, LinearMap.zero_apply, zero_add,
    show n + 1 - 1 = n by omega] at h
  change T.J n x (T.sugOp v) - T.sugOp (T.J n x v) = _ at h
  rw [← neg_sub, h, neg_smul]
  congr 1
  simp only [J, energyScalar, two_nsmul, LinearMap.add_apply, LinearMap.id_apply, map_add,
    T.central₁]

private theorem energy_on_word (w : List (ℕ × 𝔤)) :
    T.sugOp (wordEval A T.j w) = (wordDegree w : ℂ) • T.energyScalar (wordEval A T.j w) := by
  induction w with
  | nil => simp [wordDegree, wordEval, sugOp, (A.creation _).2]
  | cons p w ih =>
    let n : ℤ := -((p.1 + 1 : ℕ) : ℤ)
    change T.sugOp (T.J n p.2 (wordEval A T.j w)) =
      (wordDegree (p :: w) : ℂ) • T.energyScalar (T.J n p.2 (wordEval A T.j w))
    rw [sub_eq_iff_eq_add.mp (T.sug_comm n p.2 (wordEval A T.j w)), ih, map_smul]
    have hcomm : T.J n p.2 (T.energyScalar (wordEval A T.j w)) =
        T.energyScalar (T.J n p.2 (wordEval A T.j w)) := by
      simp only [J, energyScalar, two_nsmul, LinearMap.add_apply, LinearMap.id_apply, map_add,
        T.central₂]
    rw [hcomm, ← add_smul]
    congr 1
    simp [n, wordDegree]

private theorem current_mem_grade {q : ℤ} (n : ℤ) (x : 𝔤) {v : V} (hv : v ∈ A.grade q) :
    T.J n x v ∈ A.grade (q - n) := by
  have h := A.grading 1 q n (T.j x) v (T.grade x) hv
  rwa [show 1 + q - n - 1 = q - n by omega] at h

private theorem current_grade_vanish (hn : ∀ n < (0 : ℤ), A.grade n = ⊥)
    {q : ℤ} (n : ℤ) (hq : q < n) (x : 𝔤) {v : V} (hv : v ∈ A.grade q) :
    T.J n x v = 0 := by
  have h := T.current_mem_grade n x hv
  rwa [hn _ (by omega), Submodule.mem_bot] at h

private theorem sug_normal (hn : ∀ n < (0 : ℤ), A.grade n = ⊥)
    (d : ℕ) (v : V) (hv : v ∈ A.grade d) :
    T.sugOp v = (∑ i, T.J 0 (kb 𝔤 i) (T.J 0 (kd 𝔤 i) v)) +
      (2 : ℕ) • (∑ p ∈ Finset.range d, ∑ i,
        T.J (-((p + 1 : ℕ) : ℤ)) (kb 𝔤 i) (T.J ((p + 1 : ℕ) : ℤ) (kd 𝔤 i) v)) := by
  simp only [sugOp, sugState, map_sum, LinearMap.sum_apply]
  have h (p : ℕ) :
      (∑ i, T.J (-(p : ℤ)) (kd 𝔤 i) (T.J (p : ℤ) (kb 𝔤 i) v)) =
        ∑ i, T.J (-(p : ℤ)) (kb 𝔤 i) (T.J (p : ℤ) (kd 𝔤 i) v) := by
    let F : 𝔤 →ₗ[ℂ] 𝔤 →ₗ[ℂ] V := (A.mode (-(p : ℤ))).compl₁₂ T.j
      ((LinearMap.applyₗ (R := ℂ) v).comp ((A.mode (p : ℤ)).comp T.j))
    exact (dual_sum_swap F).symm
  have heq (i : Fin (Module.finrank ℂ 𝔤)) :
      A.mode 1 (T.J (-1) (kb 𝔤 i) (T.j (kd 𝔤 i))) v =
        ∑ p ∈ Finset.range (d+1),
          (T.J (-1 - p) (kb 𝔤 i) (T.J (1+p) (kd 𝔤 i) v) +
            T.J (-(p : ℤ)) (kd 𝔤 i) (T.J p (kb 𝔤 i) v)) :=
    normal_product_sum A _ _ _ (fun p hp => ⟨T.current_grade_vanish hn _ (by omega) _ hv,
      T.current_grade_vanish hn _ (by omega) _ hv⟩)
  simp only [heq]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, h]
  conv_lhs =>
    arg 1
    rw [Finset.sum_range_succ]
  conv_lhs =>
    arg 2
    rw [Finset.sum_range_succ']
  have hkill : (∑ i, T.J (-1 - (d : ℤ)) (kb 𝔤 i) (T.J (1 + (d : ℤ)) (kd 𝔤 i) v)) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [T.current_grade_vanish hn _ (by omega) _ hv, map_zero]
  rw [hkill, add_zero, two_nsmul]
  simp only [Int.natCast_succ, Nat.cast_add, Nat.cast_one, Nat.cast_zero, neg_zero,
    show ∀ p : ℕ, -1 - (p : ℤ) = -(p + 1) by intro p; omega,
    add_comm (1 : ℤ)]
  abel

end AffineSystem

end OMA.AffineRigidity

namespace OMA.AffineRigidity

open scoped BigOperators
open Module

universe u

variable {W 𝔤 : Type u} [AddCommGroup W] [Module ℂ W] [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤]

private def jetShift : Module.End ℂ (W × W) :=
  (0 : W × W →ₗ[ℂ] W).prod (LinearMap.fst ℂ W W)

private theorem jet_mode_shift (L : VertexAlgebra W) (f : Modes W) (n : ℤ) (a b : W × W) :
    deformedMode L f n (jetShift a) b = jetShift (deformedMode L f n a b) ∧
      deformedMode L f n a (jetShift b) = jetShift (deformedMode L f n a b) := by
  simp [jetShift, deformedMode]

namespace Normalized

variable {level : ℝ} {L : VertexAlgebra W} {f : Modes W} {hf : FirstOrderDeformation L f}
  {j : Currents (𝔤 := 𝔤) level L} (c : Normalized L f hf j)

private noncomputable abbrev E (_ : Normalized L f hf j) := deformedVA L f hf

private noncomputable def system : AffineSystem (𝔤 := 𝔤) (c.E) where
  j := c.map
  Z := (level : ℂ) • LinearMap.id + c.delta • jetShift
  grade := c.grade
  zero := c.zero
  one := fun x y => by
    change deformedMode L f 1 (c.map x) (c.map y) = _
    rw [c.one]
    apply Prod.ext
    · change (((level : ℂ) * kill 𝔤 x y) • L.vacuum : W) =
        kill 𝔤 x y • ((level : ℂ) • L.vacuum + c.delta • (0 : W))
      rw [smul_zero, add_zero, smul_smul, mul_comm]
    · change ((c.delta * kill 𝔤 x y) • L.vacuum : W) =
        kill 𝔤 x y • ((level : ℂ) • (0 : W) + c.delta • L.vacuum)
      rw [smul_zero, zero_add, smul_smul, mul_comm]
  higher := c.higher
  central₁ := fun n a b => by
    change (deformedVA L f hf).mode n
      ((level : ℂ) • a + c.delta • jetShift a) b = _
    have h := (jet_mode_shift L f n a b).1
    change (deformedVA L f hf).mode n _ _ = _ at h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h]
    rfl
  central₂ := fun n a b => by
    change (deformedVA L f hf).mode n a
      ((level : ℂ) • b + c.delta • jetShift b) = _
    have h := (jet_mode_shift L f n a b).2
    change (deformedVA L f hf).mode n _ _ = _ at h
    simp only [map_add, map_smul, h]
    rfl

private theorem energy_on_grade (hs : wordSpan L j.map = ⊤) (d : ℕ) (v : W × W)
    (hv : v ∈ c.E.grade d) :
    c.system.sugOp v = (d : ℂ) • c.system.energyScalar v := by
  let K : Submodule ℂ (W × W) :=
    LinearMap.ker (c.system.sugOp - (d : ℂ) • c.system.energyScalar)
  have hK : wordSlice c.E c.map d ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    have hw' : wordDegree w = d := by exact_mod_cast hw
    exact sub_eq_zero.mpr (hw' ▸ c.system.energy_on_word w)
  have hmap : (wordSlice c.E c.map d).map (deformFst L f hf).map = L.grade d := by
    rw [wordSlice, Submodule.map_span, grade_eq_wordSlice L j.map j.weight_one hs, wordSlice]
    congr 1
    ext a
    have hw (w : List (ℕ × 𝔤)) :
        (deformFst L f hf).map (wordEval c.E c.map w) = wordEval L j.map w := by
      rw [map_wordEval]
      congr 1
      exact LinearMap.ext c.fst
    constructor
    · rintro ⟨_, ⟨w, hw', rfl⟩, rfl⟩
      exact ⟨w, hw', (hw w).symm⟩
    · rintro ⟨w, hw', rfl⟩
      exact ⟨_, ⟨w, hw', rfl⟩, hw w⟩
  have hpre (a : W) (ha : a ∈ L.grade d) :
      ∃ z : W × W, z ∈ wordSlice c.E c.map d ∧ z.1 = a := by
    have hh : a ∈ (wordSlice c.E c.map d).map (deformFst L f hf).map := hmap ▸ ha
    exact hh
  have hε {z : W × W} (hz : z ∈ K) : jetShift z ∈ K := by
    have h₁ : c.system.sugOp (jetShift z) = jetShift (c.system.sugOp z) :=
      (jet_mode_shift L f 1 c.system.sugState z).2
    have h₂ : c.system.energyScalar (jetShift z) = jetShift (c.system.energyScalar z) := by
      rcases z with ⟨a,b⟩
      apply Prod.ext <;> simp [AffineSystem.energyScalar, system, jetShift, two_nsmul]
    change c.system.sugOp z - (d : ℂ) • c.system.energyScalar z = 0 at hz
    change c.system.sugOp (jetShift z) - (d : ℂ) • c.system.energyScalar (jetShift z) = 0
    rw [h₁, h₂, ← map_smul jetShift, ← map_sub jetShift, hz, map_zero]
  obtain ⟨a, ha, haf⟩ := hpre v.1 hv.1
  have ham : a ∈ c.E.grade d := by
    refine (Submodule.span_le.mpr ?_) ha
    rintro _ ⟨w, hw, rfl⟩
    exact hw ▸ wordEval_mem c.E c.map c.grade w
  obtain ⟨b, hb, hbf⟩ := hpre (v.2 - a.2) ((L.grade d).sub_mem hv.2 ham.2)
  have hv' : a + jetShift b = v := Prod.ext (by simpa [jetShift] using haf)
    (by change a.2 + b.1 = v.2; rw [hbf]; abel)
  have h := K.add_mem (hK ha) (hε (hK hb))
  rw [hv'] at h
  exact sub_eq_zero.mp h

private instance gradeFinite (L : VertexAlgebra W) (d : ℤ) : FiniteDimensional ℂ (L.grade d) :=
  L.finite_grade d

private def base (p q : ℤ) (x : 𝔤) : L.grade p →ₗ[ℂ] L.grade q :=
  ((L.mode (p-q) (j.map x)).comp (L.grade p).subtype).codRestrict (L.grade q) (fun v => by
    have h := L.grading 1 p (p-q) _ _ (j.weight_one x) v.property
    rwa [show 1 + p - (p-q) - 1 = q by omega] at h)

private noncomputable def tangent (p q : ℤ) (x : 𝔤) : L.grade p →ₗ[ℂ] L.grade q :=
  ((LinearMap.snd ℂ W W).comp ((c.system.J (p-q) x).comp
    ((L.grade p).subtype.prod 0))).codRestrict (L.grade q) (fun v => by
      have h := c.system.current_mem_grade (p-q) x
        (show ((v : W), (0 : W)) ∈ c.E.grade p from ⟨v.property, Submodule.zero_mem _⟩)
      rw [show p - (p-q) = q by omega] at h
      exact h.2)

private theorem jet_apply (p q : ℤ) (x : 𝔤) (a b : L.grade p) :
    c.system.J (p-q) x ((a : W), (b : W)) =
      ((base (j := j) p q x a : W),
       ((base (j := j) p q x b + c.tangent p q x a : L.grade q) : W)) := by
  change deformedMode L f (p-q) (c.map x) ((a : W), (b : W)) = _
  apply Prod.ext
  · change L.mode (p-q) (c.map x).1 a = L.mode (p-q) (j.map x) a
    rw [c.fst]
  · change L.mode (p-q) (c.map x).1 b + L.mode (p-q) (c.map x).2 a +
      f (p-q) (c.map x).1 a = L.mode (p-q) (j.map x) b +
      (L.mode (p-q) (c.map x).1 0 + L.mode (p-q) (c.map x).2 a + f (p-q) (c.map x).1 a)
    rw [c.fst, map_zero, zero_add, add_assoc]

private noncomputable def tangentProd (p q r : ℤ) (x y : 𝔤) : L.grade p →ₗ[ℂ] L.grade r :=
  (base (j := j) q r x).comp (c.tangent p q y) +
    (c.tangent q r x).comp (base (j := j) p q y)

private theorem jet_product_snd (p q r : ℤ) (x y : 𝔤) (v : L.grade p) :
    (c.system.J (q-r) x (c.system.J (p-q) y ((v : W), 0))).2 =
      (c.tangentProd p q r x y v : W) := by
  have h := c.jet_apply p q y v 0
  rw [map_zero, zero_add] at h
  rw [show ((v : W), (0 : W)) = ((v : W), ((0 : L.grade p) : W)) from rfl, h]
  rw [c.jet_apply q r x]
  rfl

private theorem tangent_comm (p m : ℤ) (x y : 𝔤) :
    c.tangentProd p (p+m) p x y - c.tangentProd p (p-m) p y x =
      c.tangent p p ⁅x,y⁆ + (((m : ℂ) * kill 𝔤 x y) * c.delta) • LinearMap.id := by
  ext v
  have H := congrArg Prod.snd (c.system.affine_comm m (-m) x y ((v : W), 0))
  simp only [add_neg_cancel, if_true, Prod.snd_sub, Prod.snd_add, Prod.snd_smul] at H
  have h₁ := c.jet_product_snd p (p+m) p x y v
  simp only [show p + m - p = m by omega, show p - (p+m) = -m by omega] at h₁
  have h₂ := c.jet_product_snd p (p-m) p y x v
  simp only [show p - m - p = -m by omega, show p - (p-m) = m by omega] at h₂
  have h₀ := c.jet_apply p p ⁅x,y⁆ v (0 : L.grade p)
  simp only [sub_self, map_zero, zero_add, Submodule.coe_zero] at h₀
  rw [h₁, h₂, h₀] at H
  simpa [system, jetShift, smul_smul] using H

end Normalized

end OMA.AffineRigidity

namespace OMA.AffineRigidity

open scoped BigOperators
open Module

universe u

variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsSimple ℂ 𝔤]

private theorem tracePair_skew (F : 𝔤 →ₗ[ℂ] 𝔤 →ₗ[ℂ] ℂ)
    (hF : ∀ x y z, F ⁅x,y⁆ z = F x ⁅y,z⁆ - F y ⁅x,z⁆) (x y : 𝔤) :
    F x y = -F y x := by
  let e := (kill 𝔤).toDual (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ 𝔤)
  let D := e.symm.toLinearMap.comp F
  have hD (x y : 𝔤) : kill 𝔤 (D x) y = F x y :=
    LinearMap.BilinForm.apply_toDual_symm_apply
      (hB := LieAlgebra.IsKilling.killingForm_nondegenerate ℂ 𝔤) (F x) y
  have H (x y z : 𝔤) : kill 𝔤 ⁅x,D y⁆ z = - F y ⁅x,z⁆ := by
    change (LieModule.traceForm ℂ 𝔤 𝔤) ⁅x,D y⁆ z = _
    rw [LieModule.traceForm_apply_lie_apply' ℂ 𝔤 𝔤 x (D y) z]
    exact congrArg Neg.neg (hD y ⁅x,z⁆)
  let der : LieDerivation ℂ 𝔤 𝔤 := ⟨D, fun a b => by
    apply e.injective
    ext z
    change kill 𝔤 (D ⁅a,b⁆) z = kill 𝔤 (⁅a,D b⁆ - ⁅b,D a⁆) z
    rw [map_sub, LinearMap.sub_apply, hD, H, H, hF]
    abel⟩
  obtain ⟨t, ht⟩ := LieDerivation.IsKilling.exists_eq_ad der
  have ht' (a : 𝔤) : D a = ⁅t,a⁆ := by
    have H := congrArg (fun s : LieDerivation ℂ 𝔤 𝔤 => s a) ht.symm
    change D a = -⁅a,t⁆ at H
    exact H.trans (lie_skew t a)
  calc
    F x y = kill 𝔤 ⁅t,x⁆ y := by rw [← ht', hD]
    _ = -F y x := by
      change (LieModule.traceForm ℂ 𝔤 𝔤) ⁅t,x⁆ y = _
      rw [LieModule.traceForm_apply_lie_apply' ℂ 𝔤 𝔤 t x y]
      change -kill 𝔤 x ⁅t,y⁆ = _
      rw [kill_symm, ← ht', hD]

private theorem trace_lie_transfer {X : Type u} [AddCommGroup X] [Module ℂ X]
    (a b c : Module.End ℂ X) :
    LinearMap.trace ℂ X (⁅a,b⁆ * c) = LinearMap.trace ℂ X (a * ⁅b,c⁆) := by
  simp only [LieRing.of_associative_ring_bracket, sub_mul, mul_sub, map_sub, mul_assoc]
  congr 1
  rw [LinearMap.trace_mul_comm ℂ b (a*c), mul_assoc]

namespace Normalized

variable {W : Type u} [AddCommGroup W] [Module ℂ W]
  {level : ℝ} {L : VertexAlgebra W} {f : Modes W} {hf : FirstOrderDeformation L f}
  {j : Currents (𝔤 := 𝔤) level L} (c : Normalized L f hf j)

private def baseLin (p q : ℤ) : 𝔤 →ₗ[ℂ] L.grade p →ₗ[ℂ] L.grade q where
  toFun := base (j := j) p q
  map_add' := by intro x y; ext v; simp [base, LinearMap.codRestrict_apply] <;> rfl
  map_smul' := by intro a x; ext v; simp [base, LinearMap.codRestrict_apply] <;> rfl

private noncomputable def tangentLin (p q : ℤ) : 𝔤 →ₗ[ℂ] L.grade p →ₗ[ℂ] L.grade q where
  toFun := c.tangent p q
  map_add' := by intro x y; ext v; simp [tangent, AffineSystem.J, system]
  map_smul' := by intro a x; ext v; simp [tangent, AffineSystem.J, system]

private abbrev baseZero (p : ℤ) (x : 𝔤) : Module.End ℂ (L.grade p) := base (j := j) p p x

private noncomputable abbrev tangentZero (p : ℤ) (x : 𝔤) : Module.End ℂ (L.grade p) :=
  c.tangent p p x

private theorem base_zero_bracket (p : ℤ) (x y : 𝔤) :
    baseZero (j := j) p ⁅x,y⁆ = ⁅baseZero (j := j) p x, baseZero (j := j) p y⁆ := by
  ext v
  have H := mode_zero_comm L 0 (j.map x) (j.map y) v
  rw [j.zero_mode] at H
  simpa [baseZero, base, LieRing.of_associative_ring_bracket, Module.End.mul_apply,
    LinearMap.codRestrict_apply] using H.symm

private theorem tangent_zero_bracket (p : ℤ) (x y : 𝔤) :
    c.tangentZero p ⁅x,y⁆ = ⁅baseZero (j := j) p x, c.tangentZero p y⁆ +
      ⁅c.tangentZero p x, baseZero (j := j) p y⁆ := by
  have H := c.tangent_comm p 0 x y
  simp only [add_zero, sub_zero, Int.cast_zero, zero_mul, zero_smul] at H
  change baseZero (j := j) p x * c.tangentZero p y + c.tangentZero p x * baseZero (j := j) p y -
    (baseZero (j := j) p y * c.tangentZero p x + c.tangentZero p y * baseZero (j := j) p x) =
      c.tangentZero p ⁅x,y⁆ at H
  rw [← H]
  simp only [LieRing.of_associative_ring_bracket]
  abel

private theorem trace_zero_product (p : ℤ) (x y : 𝔤) :
    LinearMap.trace ℂ (L.grade p) (c.tangentProd p p p x y) = 0 := by
  let F : 𝔤 →ₗ[ℂ] 𝔤 →ₗ[ℂ] ℂ :=
    ((LinearMap.mul ℂ (Module.End ℂ (L.grade p))).compl₁₂
      (c.tangentLin p p) (baseLin (j := j) p p)).compr₂ (LinearMap.trace ℂ (L.grade p))
  have hF (x y z : 𝔤) : F ⁅x,y⁆ z = F x ⁅y,z⁆ - F y ⁅x,z⁆ := by
    change LinearMap.trace ℂ _ (c.tangentZero p ⁅x,y⁆ * baseZero (j := j) p z) =
      LinearMap.trace ℂ _ (c.tangentZero p x * baseZero (j := j) p ⁅y,z⁆) -
      LinearMap.trace ℂ _ (c.tangentZero p y * baseZero (j := j) p ⁅x,z⁆)
    rw [c.tangent_zero_bracket, base_zero_bracket, base_zero_bracket, add_mul, map_add,
      trace_lie_transfer (c.tangentZero p x) (baseZero (j := j) p y) (baseZero (j := j) p z),
      ← trace_lie_transfer (c.tangentZero p y) (baseZero (j := j) p x) (baseZero (j := j) p z)]
    simp only [LieRing.of_associative_ring_bracket, sub_mul, map_sub]
    abel
  have H := tracePair_skew F hF x y
  change LinearMap.trace ℂ _ (baseZero (j := j) p x * c.tangentZero p y +
      c.tangentZero p x * baseZero (j := j) p y) = 0
  rw [map_add, LinearMap.trace_mul_comm ℂ (baseZero (j := j) p x)]
  change F y x + F x y = 0
  rw [H, add_neg_cancel]

private theorem trace_tangentProd_swap (p q : ℤ) (x y : 𝔤) :
    LinearMap.trace ℂ (L.grade p) (c.tangentProd p q p x y) =
      LinearMap.trace ℂ (L.grade q) (c.tangentProd q p q y x) := by
  simp only [tangentProd, map_add]
  rw [LinearMap.trace_comp_comm' (c.tangent p q y),
    LinearMap.trace_comp_comm' (base (j := j) p q y), add_comm]

private noncomputable def posTrace (d : ℤ) (n : ℕ) (i : Fin (Module.finrank ℂ 𝔤)) : ℂ :=
  LinearMap.trace ℂ (L.grade d) (c.tangentProd d (d - (n : ℤ)) d (kb 𝔤 i) (kd 𝔤 i))

private theorem posTrace_step (d : ℤ) (n : ℕ) (i : Fin (Module.finrank ℂ 𝔤)) :
    c.posTrace d n i = c.posTrace (d - (n : ℤ)) n i +
      c.delta * (n : ℂ) * (Module.finrank ℂ (L.grade (d - (n : ℤ))) : ℂ) := by
  let p : ℤ := d - n
  have hp : p + (n : ℤ) = d := by dsimp [p]; omega
  have H := c.tangent_comm p (n : ℤ) (kd 𝔤 i) (kb 𝔤 i)
  rw [hp] at H
  have Htr := congrArg (LinearMap.trace ℂ (L.grade p)) H
  have hz : LinearMap.trace ℂ (L.grade p) (c.tangent p p ⁅kd 𝔤 i,kb 𝔤 i⁆) = 0 := by
    change LinearMap.trace ℂ (L.grade p) (c.tangentZero p ⁅kd 𝔤 i,kb 𝔤 i⁆) = 0
    rw [c.tangent_zero_bracket, map_add, LinearMap.trace_lie, LinearMap.trace_lie, add_zero]
  have hdiag : kill 𝔤 (kd 𝔤 i) (kb 𝔤 i) = 1 := by simp [← kd_coord]
  have hId : LinearMap.trace ℂ (L.grade p) (LinearMap.id : Module.End ℂ (L.grade p)) =
      (Module.finrank ℂ (L.grade p) : ℂ) :=
    LinearMap.trace_one ℂ (L.grade p)
  rw [map_sub, map_add, hz, zero_add, map_smul, hdiag, mul_one, hId,
    ← c.trace_tangentProd_swap d p (kb 𝔤 i) (kd 𝔤 i)] at Htr
  change c.posTrace d n i - c.posTrace p n i = _ at Htr
  simp only [Int.cast_natCast, smul_eq_mul] at Htr
  change c.posTrace d n i = c.posTrace p n i + _
  linear_combination Htr

private theorem posTrace_zero (hn : ∀ n < (0 : ℤ), L.grade n = ⊥)
    (d : ℤ) (n : ℕ) (i : Fin (Module.finrank ℂ 𝔤)) (h : d < n) : c.posTrace d n i = 0 := by
  have hz (v : L.grade (d - (n : ℤ))) : v = 0 := by
    apply Subtype.ext
    change (v : W) = 0
    simpa only [Submodule.mem_bot] using
      (show (v : W) ∈ (⊥ : Submodule ℂ W) from hn (d - (n : ℤ)) (by omega) ▸ v.property)
  have H : c.tangentProd d (d - (n : ℤ)) d (kb 𝔤 i) (kd 𝔤 i) = 0 := by
    ext v
    simp only [tangentProd, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    rw [hz (c.tangent _ _ _ _), hz (base (j := j) _ _ _ _), map_zero, map_zero, add_zero]
  rw [posTrace, H, map_zero]

end Normalized

end OMA.AffineRigidity

namespace OMA.AffineRigidity

open scoped BigOperators
open Module

private def bagWeight {α : Type*} (w : α → ℕ) (s : Multiset α) : ℕ :=
  (s.map w).sum

private abbrev Bag {α : Type*} (w : α → ℕ) (d : ℕ) := {s : Multiset α // bagWeight w s = d}

private theorem bagWeight_cons {α : Type*} (w : α → ℕ) (a : α) (s : Multiset α) :
    bagWeight w (a ::ₘ s) = w a + bagWeight w s := by simp [bagWeight]

private theorem card_le_bagWeight {α : Type*} {w : α → ℕ} (hw : ∀ a, 0 < w a)
    (s : Multiset α) : s.card ≤ bagWeight w s := by
  induction s using Multiset.induction_on with
  | empty => simp [bagWeight]
  | cons a s ih =>
    rw [bagWeight_cons, Multiset.card_cons]
    have := hw a
    omega

private noncomputable def bagFintype {α : Type*} [Fintype α] [DecidableEq α] {w : α → ℕ}
    (hw : ∀ a, 0 < w a) (d : ℕ) : Fintype (Bag w d) := by
  classical
  let f : Bag w d → α → Fin (d + 1) := fun s a =>
    ⟨s.val.count a, by
      have h := (Multiset.count_le_card a s.val).trans (card_le_bagWeight hw s.val)
      rw [s.property] at h
      omega⟩
  exact Fintype.ofInjective f (fun s t h => Subtype.ext
    (Multiset.ext.mpr (fun a => congrArg Fin.val (congrFun h a))))

private theorem bag_card_zero {α : Type*} [Fintype α] [DecidableEq α] {w : α → ℕ}
    (hw : ∀ a, 0 < w a) :
    letI := bagFintype hw 0
    Fintype.card (Bag w 0) = 1 := by
  letI := bagFintype hw 0
  letI : Unique (Bag w 0) := ⟨⟨⟨0, rfl⟩⟩, fun s => Subtype.ext (by
    apply Multiset.card_eq_zero.mp
    exact Nat.eq_zero_of_le_zero ((card_le_bagWeight hw s.val).trans_eq s.property))⟩
  exact Fintype.card_unique

private noncomputable def bagCount {α : Type*} [Fintype α] [DecidableEq α] {w : α → ℕ}
    (hw : ∀ a, 0 < w a) (d : ℕ) : ℕ :=
  letI := bagFintype hw d
  Fintype.card (Bag w d)

private noncomputable def bagTrace {α : Type*} [Fintype α] [DecidableEq α] {w : α → ℕ}
    (hw : ∀ a, 0 < w a) (d : ℕ) (a : α) : ℂ :=
  letI := bagFintype hw d
  ∑ s : Bag w d, (s.val.count a : ℂ)

private theorem bagTrace_zero {α : Type*} [Fintype α] [DecidableEq α] {w : α → ℕ}
    (hw : ∀ a, 0 < w a) (d : ℕ) (a : α) (hd : d < w a) :
    bagTrace hw d a = 0 := by
  letI := bagFintype hw d
  apply Finset.sum_eq_zero
  intro s _
  have ha : a ∉ s.val := by
    intro ha
    have h := bagWeight_cons w a (s.val.erase a)
    rw [Multiset.cons_erase ha, s.property] at h
    omega
  simp [Multiset.count_eq_zero.mpr ha]

private theorem bagTrace_step {α : Type*} [Fintype α] [DecidableEq α] {w : α → ℕ}
    (hw : ∀ a, 0 < w a) (d : ℕ) (a : α) (hd : w a ≤ d) :
    bagTrace hw d a = bagTrace hw (d - w a) a + (bagCount hw (d - w a) : ℂ) := by
  letI := bagFintype hw d
  letI := bagFintype hw (d - w a)
  let f : Bag w (d - w a) → Bag w d := fun s =>
    ⟨a ::ₘ s.val, by rw [bagWeight_cons, s.property]; omega⟩
  have hf : Function.Injective f := by
    intro s t h
    have H : a ::ₘ s.val = a ::ₘ t.val := congrArg Subtype.val h
    exact Subtype.ext (by simpa only [Multiset.erase_cons_head] using congrArg (fun u : Multiset α => u.erase a) H)
  change (∑ s : Bag w d, (s.val.count a : ℂ)) =
    (∑ s : Bag w (d - w a), (s.val.count a : ℂ)) + (Fintype.card (Bag w (d - w a)) : ℂ)
  calc
    _ = ∑ s ∈ Finset.univ.image f, (s.val.count a : ℂ) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      have hna : a ∉ s.val := by
        intro ha
        have h := bagWeight_cons w a (s.val.erase a)
        rw [Multiset.cons_erase ha, s.property] at h
        let t : Bag w (d - w a) := ⟨s.val.erase a, by omega⟩
        exact hs (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, Subtype.ext (Multiset.cons_erase ha)⟩)
      simp [Multiset.count_eq_zero.mpr hna]
    _ = ∑ s : Bag w (d - w a), ((s.val.count a : ℂ) + 1) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hf h)]
      simp [f]
    _ = _ := by simp [Finset.sum_add_distrib]

private theorem bagWeight_counts {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℕ)
    (s : Multiset α) : (∑ a, (w a : ℂ) * (s.count a : ℂ)) = (bagWeight w s : ℂ) := by
  induction s using Multiset.induction_on with
  | empty => simp [bagWeight]
  | cons a s ih =>
    have hc (b : α) : ((a ::ₘ s).count b : ℂ) = (if b = a then 1 else 0) + (s.count b : ℂ) := by
      by_cases h : b = a <;> simp [h, add_comm]
    simp only [hc, mul_add, Finset.sum_add_distrib, ih, bagWeight_cons, Nat.cast_add]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ h; simp [h]
    · simp

private theorem bagTrace_total {α : Type*} [Fintype α] [DecidableEq α] {w : α → ℕ}
    (hw : ∀ a, 0 < w a) (d : ℕ) :
    (∑ a, (w a : ℂ) * bagTrace hw d a) = (d : ℂ) * (bagCount hw d : ℂ) := by
  letI := bagFintype hw d
  simp only [bagTrace, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [bagWeight_counts]
  calc
    _ = ∑ _s : Bag w d, (d : ℂ) := Finset.sum_congr rfl fun s _ => by rw [s.property]
    _ = _ := by simp [bagCount, nsmul_eq_mul, mul_comm]

private theorem bag_dimensions {α : Type*} [Fintype α] [DecidableEq α] {w : α → ℕ}
    (hw : ∀ a, 0 < w a) (D : ℕ) (q : ℕ → ℕ) (δ : ℂ) (hδ : δ ≠ 0) (t : ℕ → α → ℂ)
    (h₀ : q 0 = 1) (hz : ∀ d a, d < w a → t d a = 0)
    (hr : ∀ d a, w a ≤ d → t d a = t (d - w a) a + δ * (w a : ℂ) * (q (d-w a) : ℂ))
    (he : ∀ d, d ≤ D → δ * ((d : ℂ) * (q d : ℂ)) = ∑ a, t d a) :
    ∀ d ≤ D, q d = bagCount hw d := by
  intro d
  suffices ∀ d ≤ D, q d = bagCount hw d ∧ ∀ a, t d a = δ * ((w a : ℂ) * bagTrace hw d a)
    from fun hd => (this d hd).1
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    have ht (a : α) : t d a = δ * ((w a : ℂ) * bagTrace hw d a) := by
      by_cases hh : w a ≤ d
      · have hlt : d - w a < d := by have := hw a; omega
        rw [hr d a hh, (ih _ hlt (by omega)).1, (ih _ hlt (by omega)).2,
          bagTrace_step hw d a hh]
        ring
      · rw [hz d a (by omega), bagTrace_zero hw d a (by omega), mul_zero, mul_zero]
    refine ⟨?_, ht⟩
    by_cases h : d = 0
    · subst d
      exact h₀.trans (bag_card_zero hw).symm
    have hs := he d hd
    simp only [ht, ← Finset.mul_sum, bagTrace_total] at hs
    exact_mod_cast mul_left_cancel₀ (show (d : ℂ) ≠ 0 by exact_mod_cast h)
      (mul_left_cancel₀ hδ hs)

end OMA.AffineRigidity

namespace OMA.AffineRigidity

open scoped BigOperators
open Module

universe u

variable {V 𝔤 : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

private abbrev Letter (D : ℕ) (𝔤 : Type u) [AddCommGroup 𝔤] [Module ℂ 𝔤] :=
  Fin D × Fin (Module.finrank ℂ 𝔤)

private def letterWeight {D : ℕ} (a : Letter D 𝔤) : ℕ := a.1.val + 1

private theorem letterWeight_pos {D : ℕ} (a : Letter D 𝔤) : 0 < letterWeight a := by
  simp [letterWeight]

private noncomputable def letterWord {D : ℕ} (w : List (Letter D 𝔤)) : List (ℕ × 𝔤) :=
  w.map (fun a => (a.1.val, kb 𝔤 a.2))

private theorem letterWord_degree {D : ℕ} (w : List (Letter D 𝔤)) :
    wordDegree (letterWord w) = bagWeight letterWeight (w : Multiset (Letter D 𝔤)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change letterWeight a + wordDegree (letterWord w) =
      bagWeight letterWeight (a ::ₘ (w : Multiset (Letter D 𝔤)))
    rw [bagWeight_cons, ih]

private theorem wordDegree_append (p q : List (ℕ × 𝔤)) :
    wordDegree (p ++ q) = wordDegree p + wordDegree q := by
  induction p with
  | nil => simp [wordDegree]
  | cons a p ih => simp [wordDegree, ih, Nat.add_assoc]

private theorem wordDegree_perm {p q : List (ℕ × 𝔤)} (H : p.Perm q) :
    wordDegree p = wordDegree q := by
  induction H with
  | nil => rfl
  | cons a _ ih => simp [wordDegree, ih]
  | swap a b p => simp [wordDegree, Nat.add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

variable (A : VertexAlgebra V) {level : ℝ} (j : Currents (𝔤 := 𝔤) level A)

private def wordOperator : List (ℕ × 𝔤) → Module.End ℂ V
  | [] => LinearMap.id
  | (p,x)::w => (A.mode (-((p + 1 : ℕ) : ℤ)) (j.map x)).comp (wordOperator w)

private theorem word_eval_append (p q : List (ℕ × 𝔤)) :
    wordEval A j.map (p ++ q) = wordOperator A j p (wordEval A j.map q) := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a; simp only [List.cons_append, wordEval, wordOperator,
      LinearMap.comp_apply, ih]

private theorem word_eval_swap (pre tail : List (ℕ × 𝔤)) (x y : ℕ × 𝔤) :
    wordEval A j.map (pre ++ x :: y :: tail) - wordEval A j.map (pre ++ y :: x :: tail) =
      wordEval A j.map (pre ++ (x.1+y.1+1, ⁅x.2,y.2⁆) :: tail) := by
  simp only [word_eval_append, wordEval, ← map_sub]
  rw [commutator_current]
  have h : (-((x.1 + 1 : ℕ) : ℤ)) + (-((y.1 + 1 : ℕ) : ℤ)) =
      -((x.1+y.1+1+1 : ℕ) : ℤ) := by push_cast; omega
  rw [h, if_neg (by push_cast; omega), add_zero]

private theorem perm_diff_mem (S : Submodule ℂ V) (n d : ℕ)
    (hshort : ∀ w : List (ℕ × 𝔤), w.length ≤ n → wordDegree w = d → wordEval A j.map w ∈ S)
    {p q : List (ℕ × 𝔤)} (H : p.Perm q) :
    ∀ pre : List (ℕ × 𝔤), (pre ++ p).length ≤ n + 1 → wordDegree (pre ++ p) = d →
      wordEval A j.map (pre ++ p) - wordEval A j.map (pre ++ q) ∈ S := by
  induction H with
  | nil => intro pre _ _; simp
  | cons a _ ih =>
    intro pre hlen hwt
    simpa only [List.append_assoc, List.singleton_append] using
      ih (pre ++ [a]) (by simpa using hlen) (by simpa using hwt)
  | swap x y tail =>
    intro pre hlen hwt
    rw [word_eval_swap]
    apply hshort
    · simp only [List.length_append, List.length_cons] at *
      omega
    · simp only [wordDegree_append, wordDegree] at *
      omega
  | trans H₁ H₂ ih₁ ih₂ =>
    intro pre hlen hwt
    have hperm := H₁.append_left pre
    have h := S.add_mem (ih₁ pre hlen hwt)
      (ih₂ pre (hperm.length_eq ▸ hlen) (wordDegree_perm hperm ▸ hwt))
    rwa [sub_add_sub_cancel] at h

private def letterSpan (D d n : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ {v | ∃ w : List (Letter D 𝔤),
    wordDegree (letterWord w) = d ∧ w.length = n ∧ wordEval A j.map (letterWord w) = v}

private theorem word_mem_letterSpan (D : ℕ) (w : List (ℕ × 𝔤)) (h : wordDegree w ≤ D) :
    wordEval A j.map w ∈ letterSpan A j D (wordDegree w) w.length := by
  induction w with
  | nil =>
    apply Submodule.subset_span
    exact ⟨[], rfl, rfl, rfl⟩
  | cons a w ih =>
    obtain ⟨p,x⟩ := a
    have hₚ : p < D := by simp only [wordDegree] at h; omega
    have hw : wordDegree w ≤ D := by simp only [wordDegree] at h; omega
    let m : ℤ := -((p + 1 : ℕ) : ℤ)
    let S := letterSpan A j D (p+1+wordDegree w) (w.length+1)
    have hstep (i : Fin (Module.finrank ℂ 𝔤)) :
        letterSpan A j D (wordDegree w) w.length ≤
          S.comap (A.mode m (j.map (kb 𝔤 i))) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hwt, hlen, rfl⟩
      change A.mode m (j.map (kb 𝔤 i)) (wordEval A j.map (letterWord v)) ∈ S
      apply Submodule.subset_span
      refine ⟨(⟨p, hₚ⟩, i) :: v, ?_, ?_, rfl⟩
      · change p + 1 + wordDegree (letterWord v) = p+1+wordDegree w
        rw [hwt]
      · simp [hlen]
    change A.mode m (j.map x) (wordEval A j.map w) ∈ S
    rw [← (kb 𝔤).sum_repr x, map_sum, map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hstep i (ih hw))

-- Commuting adjacent negative modes only adds words of smaller length.
private theorem word_grade_rank_le (hs : wordSpan A j.map = ⊤) (D d : ℕ) (hd : d ≤ D) :
    Module.finrank ℂ (A.grade d) ≤ bagCount (letterWeight_pos (𝔤 := 𝔤) (D := D)) d := by
  classical
  letI := bagFintype (letterWeight_pos (𝔤 := 𝔤) (D := D)) d
  let B (s : Bag (letterWeight (𝔤 := 𝔤) (D := D)) d) : V :=
    wordEval A j.map (letterWord s.val.toList)
  let S := Submodule.span ℂ (Set.range B)
  have hB (s : Bag (letterWeight (𝔤 := 𝔤) (D := D)) d) : B s ∈ A.grade d := by
    have h : wordDegree (letterWord s.val.toList) = d := by
      rw [letterWord_degree, Multiset.coe_toList, s.property]
    simpa only [h] using wordEval_mem A j.map j.weight_one (letterWord s.val.toList)
  have hS : S ≤ A.grade d := Submodule.span_le.mpr (by rintro _ ⟨s, rfl⟩; exact hB s)
  have hall (n : ℕ) : ∀ w : List (ℕ × 𝔤), w.length ≤ n → wordDegree w = d →
      wordEval A j.map w ∈ S := by
    induction n with
    | zero =>
      intro w hw hwt
      obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      let b : Bag (letterWeight (𝔤 := 𝔤) (D := D)) d := ⟨0, hwt⟩
      apply Submodule.subset_span
      exact ⟨b, by simp [B, b, letterWord]⟩
    | succ n ih =>
      intro w hw hwt
      have hspan : letterSpan A j D d w.length ≤ S := by
        apply Submodule.span_le.mpr
        rintro _ ⟨v,hv,hvl,rfl⟩
        let b : Bag (letterWeight (𝔤 := 𝔤) (D := D)) d :=
          ⟨v, (letterWord_degree v).symm.trans hv⟩
        have hp : v.Perm b.val.toList :=
          Multiset.coe_eq_coe.mp (Multiset.coe_toList b.val).symm
        have hperm : (letterWord v).Perm (letterWord b.val.toList) := hp.map _
        have hlen : (letterWord v).length ≤ n+1 := by simpa [letterWord, hvl] using hw
        have hdiff := perm_diff_mem A j S n d ih hperm [] hlen hv
        simp only [List.nil_append] at hdiff
        exact sub_add_cancel (wordEval A j.map (letterWord v)) (B b) ▸
          S.add_mem hdiff (Submodule.subset_span (Set.mem_range_self b))
      apply hspan
      simpa only [hwt] using word_mem_letterSpan A j D w (hwt ▸ hd)
  have hs' : A.grade d ≤ S := by
    rw [grade_eq_wordSlice A j.map j.weight_one hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact hall w.length w le_rfl (by exact_mod_cast hw)
  rw [le_antisymm hs' hS]
  exact finrank_range_le_card B

end OMA.AffineRigidity

namespace OMA.AffineRigidity

open scoped BigOperators
open Module

universe u

variable {W 𝔤 : Type u} [AddCommGroup W] [Module ℂ W]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤]

namespace Normalized

variable {level : ℝ} {L : VertexAlgebra W} {f : Modes W} {hf : FirstOrderDeformation L f}
  {j : Currents (𝔤 := 𝔤) level L} (c : Normalized L f hf j)

private theorem energy_jet (hs : wordSpan L j.map = ⊤) (d : ℕ) :
    (∑ i, c.tangentProd d d d (kb 𝔤 i) (kd 𝔤 i)) +
      (2 : ℕ) • (∑ p ∈ Finset.range d, ∑ i,
        c.tangentProd d ((d : ℤ) - ((p+1 : ℕ) : ℤ)) d (kb 𝔤 i) (kd 𝔤 i)) =
        ((d : ℂ) * (2 * c.delta)) • LinearMap.id := by
  ext v
  have hv : ((v : W), (0 : W)) ∈ c.E.grade d := ⟨v.property, Submodule.zero_mem _⟩
  have hn := (word_grades L j.map j.weight_one hs).1
  have hE : ∀ n < (0 : ℤ), c.E.grade n = ⊥ := by
    intro n hn'
    change (L.grade n).prod (L.grade n) = ⊥
    rw [hn n hn']
    ext v
    rcases v with ⟨a,b⟩
    simp [Submodule.mem_prod, Prod.ext_iff]
  have H := c.system.sug_normal hE d ((v : W), 0) hv
  rw [c.energy_on_grade hs d _ hv] at H
  have H' := congrArg (LinearMap.snd ℂ W W) H
  simp only [map_smul, map_sum, map_add, map_nsmul, LinearMap.snd_apply] at H'
  have hb (x y : 𝔤) :
      (c.system.J 0 x (c.system.J 0 y ((v : W), (0 : W)))).2 =
        (c.tangentProd d d d x y v : W) := by
    simpa only [sub_self] using c.jet_product_snd d d d x y v
  have hp (p : ℕ) (x y : 𝔤) :
      (c.system.J (-((p+1 : ℕ) : ℤ)) x
        (c.system.J ((p+1 : ℕ) : ℤ) y ((v : W), (0 : W)))).2 =
        (c.tangentProd d ((d : ℤ) - ((p+1 : ℕ) : ℤ)) d x y v : W) := by
    simpa only [show ∀ a b : ℤ, a - b - a = -b by intros; omega,
      show ∀ a b : ℤ, a - (a - b) = b by intros; omega] using
      c.jet_product_snd d ((d : ℤ) - ((p+1 : ℕ) : ℤ)) d x y v
  have hZ : (c.system.energyScalar ((v : W), (0 : W))).2 = (2 * c.delta) • (v : W) := by
    simp [AffineSystem.energyScalar, system, jetShift, two_nsmul, two_mul, add_smul]
  simp only [hb, hp, hZ, smul_smul] at H'
  simpa only [LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul,
    two_nsmul] using H'.symm

private theorem energy_trace (hs : wordSpan L j.map = ⊤) (d : ℕ) :
    c.delta * ((d : ℂ) * (Module.finrank ℂ (L.grade d) : ℂ)) =
      ∑ p ∈ Finset.range d, ∑ i, c.posTrace d (p+1) i := by
  have H := congrArg (LinearMap.trace ℂ (L.grade (d : ℤ))) (c.energy_jet hs d)
  have hid : LinearMap.trace ℂ (L.grade (d : ℤ)) (LinearMap.id : Module.End ℂ (L.grade d)) =
      (Module.finrank ℂ (L.grade d) : ℂ) := LinearMap.trace_one ℂ (L.grade d)
  simp only [map_add, map_nsmul, map_sum, map_smul, hid, c.trace_zero_product,
    Finset.sum_const_zero, zero_add, two_nsmul, smul_eq_mul] at H
  let s := ∑ p ∈ Finset.range d, ∑ i, c.posTrace d (p+1) i
  change s + s = _ at H
  change _ = s
  linear_combination -(1/2 : ℂ) * H

private theorem rank_eq_bags (hs : wordSpan L j.map = ⊤) (hv : L.vacuum ≠ 0)
    (hδ : c.delta ≠ 0) (D d : ℕ) (hd : d ≤ D) :
    Module.finrank ℂ (L.grade d) = bagCount (letterWeight_pos (𝔤 := 𝔤) (D := D)) d := by
  obtain ⟨hn,h0,_⟩ := word_grades L j.map j.weight_one hs
  have hc₀ : Module.finrank ℂ (L.grade 0) = 1 := by
    simpa using (vacuumEquiv L h0 hv).finrank_eq.symm
  refine bag_dimensions (letterWeight_pos (𝔤 := 𝔤) (D := D)) D
    (fun d => Module.finrank ℂ (L.grade (d : ℤ))) c.delta hδ
    (fun d a => c.posTrace d (a.1.val+1) a.2) hc₀ ?_ ?_ ?_ d hd
  · intro q a h
    exact c.posTrace_zero hn _ _ _ (by exact_mod_cast h)
  · intro q a h
    have hc : ((q - letterWeight a : ℕ) : ℤ) = (q : ℤ) - (letterWeight a : ℕ) :=
      Int.ofNat_sub h
    have heq := congrArg (fun z : ℤ => c.posTrace z (letterWeight a) a.2 +
      c.delta * (letterWeight a : ℂ) * (Module.finrank ℂ (L.grade z) : ℂ)) hc
    exact (c.posTrace_step q (letterWeight a) a.2).trans heq.symm
  · intro q hq
    change _ = ∑ a : Letter D 𝔤, c.posTrace q (a.1.val+1) a.2
    rw [Fintype.sum_prod_type,
      Fin.sum_univ_eq_sum_range (fun p => ∑ i, c.posTrace q (p+1) i),
      c.energy_trace hs q]
    apply Finset.sum_subset (Finset.range_mono hq)
    intro p hp hnp
    exact Finset.sum_eq_zero fun i _ => c.posTrace_zero hn _ _ _ (by
      simp only [Finset.mem_range] at hnp
      omega)

end Normalized

end OMA.AffineRigidity

open OMA.AffineRigidity in
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_12017.main := by
  intro 𝔤 V W _ _ _ _ _ _ _ _ level U L j hU π hπ hproper hL f hf
  let jL := mapCurrents U L j π
  have hUs := universal_wordSpan U j hU
  have hLs : wordSpan L jL.map = ⊤ := wordSpan_of_surj U L j.map π hπ hUs
  rcases current_inj_or_zero L jL with hj | hj
  · obtain ⟨c⟩ := normalize L jL hLs hL.1 hj f hf
    have hδ : c.delta = 0 := by
      by_contra hδ
      have hUn := (word_grades U j.map j.weight_one hUs).1
      have hinj (d : ℕ) :
          Function.Injective ((π.map.comp (U.grade d).subtype).codRestrict (L.grade d)
            (fun v => π.grading d v v.property)) := by
        let F : U.grade d →ₗ[ℂ] L.grade d :=
          (π.map.comp (U.grade d).subtype).codRestrict (L.grade d)
            (fun v => π.grading d v v.property)
        change Function.Injective F
        letI := U.finite_grade d
        letI := L.finite_grade d
        have hsurj : Function.Surjective F := by
          intro v
          obtain ⟨u, hu, hp⟩ := grade_surj U L π.map π.grading hπ d v v.property
          exact ⟨⟨u,hu⟩, Subtype.ext hp⟩
        have hge := LinearMap.finrank_le_finrank_of_surjective hsurj
        have hle := word_grade_rank_le U j hUs d d le_rfl
        rw [← c.rank_eq_bags hLs hL.1 hδ d d le_rfl] at hle
        exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (le_antisymm hle hge)).2 hsurj
      apply hproper
      apply LinearMap.ker_eq_bot.mp
      rw [← graded_ker U L π.map π.grading]
      refine le_antisymm (iSup_le fun n v hv => ?_) bot_le
      by_cases hn : n < 0
      · exact hUn n hn ▸ hv.2
      · have hd : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (le_of_not_gt hn)
        have hvd : v ∈ U.grade (n.toNat : ℤ) := hd ▸ hv.2
        have H := hinj n.toNat (a₁ := ⟨v,hvd⟩) (a₂ := 0)
          (Subtype.ext (by
            change π.map v = π.map (0 : V)
            rw [map_zero]
            exact LinearMap.mem_ker.mp hv.1))
        simpa only [Submodule.mem_bot, Submodule.coe_zero] using congrArg Subtype.val H
    obtain ⟨j', hj'⟩ := normalized_to_currents L f hf jL c hδ
    exact trivial_of_current_lift U L j hU π hπ hL f hf j' hj'
  · exact trivial_of_zero_current L jL hLs hj f hf
