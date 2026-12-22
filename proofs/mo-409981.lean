import OMAStatements.S_mo_409981
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum

-- Source: https://mathoverflow.net/questions/409981
-- Credit: @PianothShaveck
-- Crux. Anchor one point of the pattern. All relevant placements then
-- lie in a compact set of linear maps times a compact target. Hence a
-- single rigid motion realizes every test point from the first interior.

namespace PackingScore
open OMA.S_mo_409981 Set MeasureTheory
open scoped ENNReal

noncomputable def compose (m n : Motion) : Motion := (n.1.trans m.1, move m n.2)

lemma comp (m n : Motion) (x : Plane) :
    move (compose m n) x = move m (move n x) := by
  simp [compose, move, add_assoc]

noncomputable def inverse (m : Motion) : Motion := (m.1.symm, -m.1.symm m.2)

lemma undo (m : Motion) (x : Plane) : move (inverse m) (move m x) = x := by
  simp [inverse, move, add_assoc]

lemma redo (m : Motion) (x : Plane) : move m (move (inverse m) x) = x := by
  simp [inverse, move, add_assoc]

lemma fits_move (q : ℕ → Plane) (S : Finset ℕ) (K : Set Plane) (m : Motion) :
    Fits q S (move m '' K) ↔ Fits q S K := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨compose (inverse m) n, fun i hi => ?_⟩
    obtain ⟨x,hx,he⟩ := h i hi
    rwa [comp, ← he, undo]
  · rintro ⟨n,h⟩
    exact ⟨compose m n, fun i hi => ⟨_,h i hi,(comp m n _).symm⟩⟩

lemma mono_score (q : ℕ → Plane) (tests : ℕ → Finset ℕ) {K L : Set Plane}
    (h : K ⊆ L) : score q tests K ≤ score q tests L := by
  classical
  unfold score
  refine mul_le_mul_of_nonneg_left (Cardinal.cantorFunction_le (by norm_num) (by norm_num) ?_)
    (by norm_num)
  intro n hn
  obtain ⟨m,hm⟩ := of_decide_eq_true hn
  exact decide_eq_true ⟨m,fun i hi => h (hm i hi)⟩

lemma decode {q : ℕ → Plane} {tests : ℕ → Finset ℕ} (ht : Function.Surjective tests)
    {K L : Set Plane} (he : score q tests K = score q tests L) (S : Finset ℕ) :
    Fits q S K ↔ Fits q S L := by
  classical
  obtain ⟨n,rfl⟩ := ht S
  unfold score at he
  have hb := Cardinal.cantorFunction_injective (by norm_num : (0:ℝ) < 1/3)
    (by norm_num) (mul_left_cancel₀ (by norm_num : (2:ℝ)/3 ≠ 0) he)
  simpa using congrFun hb n

abbrev Op := Plane →L[ℝ] Plane

def orth : Set Op := {A | ∀ x, ‖A x‖ = ‖x‖}

lemma compact_orth : IsCompact orth := by
  have hclosed : IsClosed orth := by
    unfold orth
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_closedBall (0 : Op) 1).of_isClosed_subset hclosed ?_
  intro A hA
  rw [Metric.mem_closedBall, dist_zero_right]
  exact A.opNorm_le_bound zero_le_one fun x => by rw [hA x, one_mul]

noncomputable def toMotion (A : Op) (h : A ∈ orth) (a y : Plane) : Motion :=
  (({ toLinearMap := A.toLinearMap, norm_map' := h } : Plane →ₗᵢ[ℝ] Plane).toLinearIsometryEquiv rfl,
    y - A a)

lemma rigid_fit {K L : Set Plane} (hk : Body K) (hl : Body L)
    {q : ℕ → Plane} (hq : DenseRange q)
    (hf : ∀ S, Fits q S K → Fits q S L) : ∃ m : Motion, move m '' K ⊆ L := by
  classical
  obtain ⟨x,hx,ix,hix⟩ := (dense_iff_inter_open.mp hq) (interior K) isOpen_interior hk.2.2
  let a := q ix
  have ha : a ∈ K := interior_subset (show q ix ∈ interior K by rwa [hix])
  let I := {i : ℕ // q i ∈ K}
  let T (i : I) := {u : Op × Plane | u.1 (q i - a) + u.2 ∈ L}
  have hclosed (i : I) : IsClosed (T i) :=
    hl.1.isClosed.preimage (show Continuous (fun u : Op × Plane => u.1 (q i - a) + u.2) by fun_prop)
  have hfin (s : Finset I) : ((orth ×ˢ L) ∩ ⋂ i ∈ s, T i).Nonempty := by
    let S := insert ix (s.image Subtype.val)
    have hS : Fits q S K := by
      refine ⟨(LinearIsometryEquiv.refl ℝ Plane,0), fun j hj => ?_⟩
      change q j + 0 ∈ K
      rw [add_zero]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ha
      · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
        exact k.property
    obtain ⟨m,hm⟩ := hf S hS
    refine ⟨(m.1.toLinearIsometry.toContinuousLinearMap,move m a),
      ⟨fun z => m.1.norm_map z,hm ix (Finset.mem_insert_self _ _)⟩, ?_⟩
    refine mem_iInter₂.mpr fun i hi => ?_
    change m.1 (q i - a) + (m.1 a + m.2) ∈ L
    rw [map_sub, ← add_assoc, sub_add_cancel]
    exact hm i (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hi))
  obtain ⟨⟨A,y⟩,⟨hA,_⟩,hu⟩ :=
    (compact_orth.prod hl.1).inter_iInter_nonempty T hclosed hfin
  let m := toMotion A hA a y
  refine ⟨m, image_subset_iff.mpr ?_⟩
  have hsub : interior K ∩ range q ⊆ move m ⁻¹' L := by
    rintro _ ⟨hz,i,rfl⟩
    have hh := mem_iInter.mp hu (⟨i,interior_subset hz⟩ : I)
    change A (q i - a) + y ∈ L at hh
    change A (q i) + (y - A a) ∈ L
    rwa [map_sub, sub_add_eq_add_sub, add_sub_assoc] at hh
  have hcl := closure_minimal hsub
    (hl.1.isClosed.preimage (show Continuous (move m) by unfold move; fun_prop))
  have hk' := closure_mono ((show Dense (range q) from hq).open_subset_closure_inter (isOpen_interior (s := K)))
  rw [closure_closure, hk.2.1.closure_interior_eq_closure_of_nonempty_interior hk.2.2,
    hk.1.isClosed.closure_eq] at hk'
  exact hk'.trans hcl

lemma motion_preserves (m : Motion) : MeasurePreserving (move m) :=
  (measurePreserving_add_right volume m.2).comp m.1.measurePreserving

lemma motion_preimage (m : Motion) (K : Set Plane) : move m ⁻¹' (move m '' K) = K :=
  preimage_image_eq K (Function.LeftInverse.injective (undo m))

lemma motion_volume (m : Motion) {K : Set Plane} (hc : IsCompact K) :
    volume (move m '' K) = volume K := by
  have hm := (hc.image (show Continuous (move m) by unfold move; fun_prop)).measurableSet
  rw [← (motion_preserves m).measure_preimage hm.nullMeasurableSet, motion_preimage]

lemma full {K L : Set Plane} (hk : Body K) (hl : IsClosed L)
    (he : volume (K ∩ L) = volume K) : K ⊆ L := by
  have hzero : volume (K \ L) = 0 := by
    have hh := measure_sdiff_add_inter (μ := volume) K hl.measurableSet
    rw [he] at hh
    exact (ENNReal.add_left_inj hk.1.measure_lt_top.ne).mp (hh.trans (zero_add _).symm)
  have hopen : IsOpen (interior K \ L) := isOpen_interior.sdiff hl
  have hem : (interior K \ L) = ∅ :=
    hopen.eq_empty_of_measure_zero (measure_mono_null (show interior K \ L ⊆ K \ L from fun z hz => ⟨interior_subset hz.1,hz.2⟩) hzero)
  have hsub : interior K ⊆ L := by
    intro x hx
    by_contra hn
    exact (show x ∉ interior K \ L by rw [hem]; simp) ⟨hx,hn⟩
  have hh := closure_minimal hsub hl
  rwa [hk.2.1.closure_interior_eq_closure_of_nonempty_interior hk.2.2, hk.1.isClosed.closure_eq] at hh

lemma optimum {K L : Set Plane} (hk : Body K) (hl : Body L)
    {r s : Motion} (hr : move r '' K ⊆ L) (hs : move s '' L ⊆ K) :
    (∃ m, ∀ n, overlap K L n ≤ overlap K L m) ∧
    ∀ m, (∀ n, overlap K L n ≤ overlap K L m) →
      move m '' L = K ∧ ∀ n, hullArea K L m ≤ hullArea K L n := by
  have hv : volume K = volume L := le_antisymm
    ((motion_volume r hk.1).symm.le.trans (measure_mono hr))
    ((motion_volume s hl.1).symm.le.trans (measure_mono hs))
  have hsfull : overlap K L s = volume K := by
    rw [overlap, inter_eq_self_of_subset_right hs, motion_volume s hl.1,hv]
  have hbound (n : Motion) : overlap K L n ≤ volume K := measure_mono inter_subset_left
  refine ⟨⟨s,fun n => (hbound n).trans hsfull.ge⟩, ?_⟩
  intro m hm
  have he : overlap K L m = volume K := le_antisymm (hbound m) (hsfull.ge.trans (hm s))
  have hc : Continuous (move m) := by unfold move; fun_prop
  have heq : move m '' L = K := by
    refine le_antisymm (image_subset_iff.mpr ?_) (full hk (hl.1.image hc).isClosed he)
    apply full hl (hk.1.isClosed.preimage hc)
    have hmeas := (hk.1.inter (hl.1.image hc)).measurableSet
    have hh := (motion_preserves m).measure_preimage hmeas.nullMeasurableSet
    rw [preimage_inter, motion_preimage, inter_comm] at hh
    exact hh.trans (he.trans hv)
  refine ⟨heq,fun n => ?_⟩
  rw [hullArea, heq, union_self, hk.2.1.convexHull_eq]
  exact measure_mono (subset_union_left.trans (subset_convexHull ℝ _))

end PackingScore

open OMA.S_mo_409981 PackingScore Set

theorem OMA.solution : type_of% @OMA.S_mo_409981.main := by
  classical
  obtain ⟨q,hq⟩ := TopologicalSpace.exists_dense_seq Plane
  obtain ⟨tests,ht⟩ := exists_surjective_nat (Finset ℕ)
  refine ⟨score q tests, fun _ _ h => mono_score q tests h, ?_, ⟨q,tests,hq,ht,rfl⟩, ?_⟩
  · intro K m
    simp only [score, fits_move]
  · intro K L hk hl he
    obtain ⟨r,hr⟩ := rigid_fit hk hl hq (fun S => (decode ht he S).mp)
    obtain ⟨s,hs⟩ := rigid_fit hl hk hq (fun S => (decode ht he S).mpr)
    exact optimum hk hl hr hs
