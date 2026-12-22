import OMAReductions.R_mo_365240_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.Topology.PartitionOfUnity

open Filter ZeroAtInfty

namespace MO365240

variable {X A : Type*} [TopologicalSpace X] [NonUnitalCStarAlgebra A]

/-- Multiplication of a section by a compactly supported real weight. -/
noncomputable def weightedSection (w : C(X, ℝ)) (hw : HasCompactSupport w) (g : C₀(X, A)) :
    C₀(X, A) :=
  ⟨⟨fun x => w x • g x, w.continuous.smul g.continuous⟩,
    (hw.mono fun _ h hz => h (by simp [hz])).is_zero_at_infty⟩

@[simp]
theorem weightedSection_apply (w : C(X, ℝ)) (hw : HasCompactSupport w)
    (g : C₀(X, A)) (x : X) :
    weightedSection w hw g x = w x • g x := rfl

/-- A compactly supported real weight preserves membership in a closed ideal,
including when the coefficient algebra is nonunital. -/
theorem weightedSection_mem (I : TwoSidedIdeal C₀(X, A))
    (hI : IsClosed (I : Set C₀(X, A))) (w : C(X, ℝ)) (hw : HasCompactSupport w)
    {g : C₀(X, A)} (hg : g ∈ I) : weightedSection w hw g ∈ I := by
  let := CStarAlgebra.spectralOrder (C₀(X, A))
  let := CStarAlgebra.spectralOrderedRing (C₀(X, A))
  let v := weightedSection w hw g
  have ht := (CStarAlgebra.increasingApproximateUnit (A := C₀(X, A))).tendsto_mul_right v
  apply hI.mem_of_tendsto ht
  apply Eventually.of_forall
  intro u
  have he : u * v = weightedSection w hw u * g := by
    ext x
    simp [v, ZeroAtInftyContinuousMap.mul_apply, mul_smul_comm, smul_mul_assoc]
  rw [he]
  exact I.mul_mem_left _ _ hg

end MO365240

open scoped BigOperators

namespace MO365240

/-- A nonnegative weighted sum of local approximants has uniformly bounded error.
The residual weight is zero where the partition sums to one. Elsewhere the
target can itself be bounded by the tolerance. -/
theorem norm_sub_weighted_sum_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ι → ℝ) (g : ι → E) (f : E) (ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1)
    (herr : ∀ i, w i ≠ 0 → ‖f - g i‖ ≤ ε)
    (hres : ∑ i, w i ≠ 1 → ‖f‖ ≤ ε) :
    ‖f - ∑ i, w i • g i‖ ≤ ε := by
  classical
  have hexpand :
      f - ∑ i, w i • g i = (1 - ∑ i, w i) • f + ∑ i, w i • (f - g i) := by
    let ev : ℝ →+ E :=
      { toFun := fun r => r • f
        map_zero' := zero_smul ℝ f
        map_add' := fun r s => add_smul r s f }
    have hsum : (∑ i, w i) • f = ∑ i, w i • f := map_sum ev _ _
    simp only [sub_smul, one_smul, smul_sub, Finset.sum_sub_distrib, hsum]
    abel
  have hterm (i : ι) : ‖w i • (f - g i)‖ ≤ w i * ε := by
    by_cases h : w i = 0
    · simp [h]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (herr i h) (hw i)
  have hrest : ‖(1 - ∑ i, w i) • f‖ ≤ (1 - ∑ i, w i) * ε := by
    by_cases h : ∑ i, w i = 1
    · simp [h]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs)]
      exact mul_le_mul_of_nonneg_left (hres h) (sub_nonneg.mpr hs)
  rw [hexpand]
  calc
    _ ≤ ‖(1 - ∑ i, w i) • f‖ + ‖∑ i, w i • (f - g i)‖ := norm_add_le _ _
    _ ≤ (1 - ∑ i, w i) * ε + ∑ i, w i * ε :=
      add_le_add hrest ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hterm i))
    _ = ε := by rw [← Finset.sum_mul, ← add_mul, sub_add_cancel, one_mul]

end MO365240

open Filter Set ZeroAtInfty
open scoped BigOperators Topology

namespace MO365240

universe u v

variable {X : Type u} {A : Type v} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [NonUnitalCStarAlgebra A]

/-- A section whose evaluations belong to the closures of the ideal's
evaluation images already belongs to the closed ideal. -/
theorem mem_of_pointwise_closure (I : TwoSidedIdeal C₀(X, A))
    (hI : IsClosed (I : Set C₀(X, A))) (f : C₀(X, A))
    (hf : ∀ x, f x ∈ closure ((fun g : C₀(X, A) => g x) '' (I : Set C₀(X, A)))) :
    f ∈ I := by
  classical
  apply hI.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let K : Set X := {x | δ ≤ ‖f x‖}
  have hK : IsCompact K := by
    obtain ⟨L, hL, hLsub⟩ := mem_cocompact.mp
      (Metric.tendsto_nhds.mp (zero_at_infty f) δ hδ)
    refine hL.of_isClosed_subset (isClosed_le continuous_const f.continuous.norm) ?_
    intro x hx
    by_contra hn
    have h := hLsub hn
    change dist (f x) 0 < δ at h
    rw [dist_zero_right] at h
    exact (not_lt_of_ge hx) h
  have hlocal (x : X) : ∃ g : C₀(X, A), g ∈ I ∧ dist (f x) (g x) < δ := by
    obtain ⟨a, ⟨g, hg, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (hf x) δ hδ
    exact ⟨g, hg, ha⟩
  choose g hg hnear using hlocal
  let U (x : X) : Set X := {y | dist (f y) (g x y) < δ}
  have hU (x : X) : IsOpen (U x) :=
    isOpen_lt (f.continuous.dist (g x).continuous) continuous_const
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hnear x⟩)
  obtain ⟨w, hwsub, hwcompact⟩ :=
    PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space hK
      (fun i : s => U i) (fun i => hU i) (locallyFinite_of_finite _) (by
        intro x hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
        obtain ⟨his, hix⟩ := mem_iUnion.mp hi
        exact mem_iUnion.mpr ⟨⟨i, his⟩, hix⟩)
  let v (i : s) := weightedSection (w i) (hwcompact i) (g i)
  have hv : (∑ i, v i) ∈ I := sum_mem fun i _ =>
    weightedSection_mem I hI (w i) (hwcompact i) (hg i)
  refine ⟨∑ i, v i, hv, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  change ‖(f - ∑ i, v i).toBCF‖ ≤ δ
  apply (BoundedContinuousFunction.norm_le hδ.le).2
  intro x
  let ev : C₀(X, A) →+ A :=
    ⟨⟨fun z => z x, rfl⟩, fun _ _ => rfl⟩
  change ‖f x - ev (∑ i, v i)‖ ≤ δ
  rw [map_sum]
  change ‖f x - ∑ i : s, w i x • g i x‖ ≤ δ
  apply norm_sub_weighted_sum_le (w := fun i : s => w i x)
  · exact fun i => w.nonneg i x
  · rw [← finsum_eq_sum_of_fintype]
    exact w.sum_le_one x
  · intro i hi
    have hx : x ∈ U i := hwsub i (subset_closure hi)
    change dist (f x) (g i x) < δ at hx
    rw [dist_eq_norm] at hx
    exact hx.le
  · intro hsum
    by_contra! h
    exact hsum (by rw [← finsum_eq_sum_of_fintype]; exact w.sum_eq_one h.le)

private theorem eval_surjective (x : X) :
    Function.Surjective (fun f : C₀(X, A) => f x) := by
  intro a
  obtain ⟨w, hw, _, hc, _⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x)) isClosed_empty (disjoint_empty _)
  let f : C₀(X, A) := ⟨⟨fun y => w y • a, w.continuous.smul continuous_const⟩,
    (hc.mono fun _ h hz => h (by simp [hz])).is_zero_at_infty⟩
  refine ⟨f, ?_⟩
  change w x • a = a
  have hx : w x = (1 : ℝ) := hw (mem_singleton x)
  rw [hx, one_smul]

/-- Every closed ideal of sections is recovered from its closed evaluation ideals. -/
theorem reconstruction (I : TwoSidedIdeal C₀(X, A))
    (hI : IsClosed (I : Set C₀(X, A))) :
    ∃ Q : X → TwoSidedIdeal A,
      (∀ x, (Q x : Set A) = closure ((fun f : C₀(X, A) => f x) '' (I : Set C₀(X, A)))) ∧
      ∀ f : C₀(X, A), f ∈ I ↔ ∀ x, f x ∈ Q x := by
  let S (x : X) := (fun f : C₀(X, A) => f x) '' (I : Set C₀(X, A))
  have lift_closure (x : X) {B : Type v} [TopologicalSpace B] {s : Set B}
      {m : B → A} (hm : Continuous m) (hs : Set.MapsTo m s (S x))
      {b : B} (hb : b ∈ closure s) : m b ∈ closure (S x) :=
    closure_mono hs.image_subset (mem_closure_image hm.continuousAt hb)
  let Q (x : X) : TwoSidedIdeal A := TwoSidedIdeal.mk' (closure (S x))
    (subset_closure ⟨0, I.zero_mem, rfl⟩)
    (fun {a b} ha hb => by
      have hm : Set.MapsTo (fun p : A × A => p.1 + p.2) (S x ×ˢ S x) (S x) := by
        intro p hp
        obtain ⟨a, b⟩ := p
        change a ∈ S x ∧ b ∈ S x at hp
        rcases hp with ⟨⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩⟩
        exact ⟨f + g, I.add_mem hf hg, rfl⟩
      have hc : (a, b) ∈ closure (S x ×ˢ S x) := by
        rw [closure_prod_eq]
        exact ⟨ha, hb⟩
      exact lift_closure x (continuous_fst.add continuous_snd) hm hc)
    (fun {a} ha => by
      have hm : Set.MapsTo (fun z : A => -z) (S x) (S x) := by
        intro z hz
        rcases hz with ⟨f, hf, rfl⟩
        exact ⟨-f, I.neg_mem hf, rfl⟩
      exact lift_closure x continuous_neg hm ha)
    (fun {a b} hb => by
      obtain ⟨f, rfl⟩ := eval_surjective x a
      have hm : Set.MapsTo (fun z : A => f x * z) (S x) (S x) := by
        intro z hz
        rcases hz with ⟨g, hg, rfl⟩
        exact ⟨f * g, I.mul_mem_left _ _ hg, rfl⟩
      exact lift_closure x (continuous_const.mul continuous_id) hm hb)
    (fun {a b} ha => by
      obtain ⟨g, rfl⟩ := eval_surjective x b
      have hm : Set.MapsTo (fun z : A => z * g x) (S x) (S x) := by
        intro z hz
        rcases hz with ⟨f, hf, rfl⟩
        exact ⟨f * g, I.mul_mem_right _ _ hf, rfl⟩
      exact lift_closure x (continuous_id.mul continuous_const) hm ha)
  have hQ (x : X) : (Q x : Set A) = closure (S x) := TwoSidedIdeal.coe_mk' ..
  refine ⟨Q, hQ, fun f => ⟨fun hf x => ?_, fun hf => ?_⟩⟩
  · change f x ∈ (Q x : Set A)
    rw [hQ]
    exact subset_closure ⟨f, hf, rfl⟩
  · apply mem_of_pointwise_closure I hI f
    intro x
    rw [← hQ x]
    exact hf x

end MO365240
theorem OMA.solution : OMA.R_mo_365240_R1.H2 := by
  intro X _ _ _ _ A _ _ I hI
  exact MO365240.reconstruction I hI
