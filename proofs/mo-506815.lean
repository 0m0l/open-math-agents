import OMAStatements.S_mo_506815
import Mathlib

open OMA.S_mo_506815
open scoped Matrix Matrix.Norms.Elementwise Topology

noncomputable section

variable {n : ℕ} {c : ℂ}

private def outer (p : Pairs n) : Mat n := Matrix.vecMulVec p.1 p.2

private lemma outer_analytic : AnalyticOnNhd ℂ (outer (n := n)) Set.univ := by
  intro p _
  let L : (Fin (n+1) → V n) →L[ℂ] Mat n :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
  have h : AnalyticAt ℂ (fun q : Pairs n => fun i j => q.1 i * q.2 j) p := by
    let ev (i : Fin (n+1)) : V n →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hf : AnalyticAt ℂ (fun q : Pairs n => q.1) p := analyticAt_fst
    have hg : AnalyticAt ℂ (fun q : Pairs n => q.2) p := analyticAt_snd
    exact AnalyticAt.pi fun i => AnalyticAt.pi fun j =>
      (((ev i).analyticAt _).comp hf).mul (((ev j).analyticAt _).comp hg)
  exact (L.analyticAt _).comp h

private lemma invariant (p q : Level n c) (h : orbit p q) : outer p.val = outer q.val := by
  obtain ⟨s, _, hz, hw⟩ := h
  ext i j
  change p.val.1 i * p.val.2 j = q.val.1 i * q.val.2 j
  rw [hz, hw]
  ring

private def embed : Rotated n c → Mat n :=
  Quotient.lift (fun p : Level n c => outer p.val) invariant

private lemma outer_mem (p : Level n c) : outer p.val ∈ affineLocus n c := by
  constructor
  · exact (Matrix.trace_vecMulVec _ _).trans p.property
  · intro i j k l
    simp only [outer, Matrix.vecMulVec_apply]
    ring

private lemma pivot {A : Mat n} (h : A ∈ affineLocus n c) (hc : c ≠ 0) :
    ∃ i, A i i ≠ 0 := by
  by_contra! hz
  apply hc
  rw [← h.1, Matrix.trace]
  simp [Matrix.diag, hz]

private lemma embed_inj (hc : c ≠ 0) : Function.Injective (embed (n := n) (c := c)) := by
  intro a b
  induction a using Quotient.inductionOn with
  | _ p =>
    induction b using Quotient.inductionOn with
    | _ q =>
      intro h
      change outer p.val = outer q.val at h
      have he (i j : Fin (n+1)) : p.val.1 i * p.val.2 j = q.val.1 i * q.val.2 j :=
        congrArg (fun A : Mat n => A i j) h
      obtain ⟨k, hk⟩ := pivot (outer_mem p) hc
      change p.val.1 k * p.val.2 k ≠ 0 at hk
      have hp := left_ne_zero_of_mul hk
      have hw := right_ne_zero_of_mul hk
      rw [he] at hk
      have hq := left_ne_zero_of_mul hk
      apply Quotient.sound
      refine ⟨q.val.1 k / p.val.1 k, div_ne_zero hq hp, ?_, ?_⟩
      · intro i
        apply mul_right_cancel₀ hw
        rw [mul_assoc, he i k]
        rw [div_mul_eq_mul_div, eq_div_iff hp]
        calc
          _ = q.val.1 i * (p.val.1 k * p.val.2 k) := by ring
          _ = _ := by rw [he k k]; ring
      · intro j
        rw [div_mul_eq_mul_div, eq_div_iff hp, mul_comm]
        exact he k j

private def slice (i : Fin (n+1)) (A : Mat n) : Pairs n :=
  (fun k => A k i, fun l => A i l / A i i)

private lemma slice_lift {A : Mat n} (h : A ∈ affineLocus n c)
    {i : Fin (n+1)} (hi : A i i ≠ 0) :
    ∃ p : Level n c, p.val = slice i A ∧ embed (project p) = A := by
  have he : outer (slice i A) = A := by
    ext k l
    change A k i * (A i l / A i i) = A k l
    rw [← mul_div_assoc, h.2 k i i l, mul_div_cancel_right₀ _ hi]
  have ht := congrArg Matrix.trace he
  rw [outer, Matrix.trace_vecMulVec, h.1] at ht
  exact ⟨⟨slice i A, ht⟩, rfl, he⟩

private lemma image_eq (n : ℕ) (hc : c ≠ 0) :
    Set.range (embed (n := n) (c := c)) = affineLocus n c := by
  ext A
  constructor
  · rintro ⟨a, rfl⟩
    induction a using Quotient.inductionOn with
    | _ p => exact outer_mem p
  · intro h
    obtain ⟨i, hi⟩ := pivot h hc
    obtain ⟨p, _, hp⟩ := slice_lift h hi
    exact ⟨project p, hp⟩

private lemma entry_analytic (A : Mat n) (i j : Fin (n+1)) :
    AnalyticAt ℂ (fun B : Mat n => B i j) A :=
  (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt A

private lemma slice_analytic {A : Mat n} {i : Fin (n+1)} (hi : A i i ≠ 0) :
    AnalyticAt ℂ (slice i) A := by
  unfold slice
  apply AnalyticAt.prod
  · exact AnalyticAt.pi (fun j => entry_analytic A j i)
  · exact AnalyticAt.pi (fun j => (entry_analytic A i j).div (entry_analytic A i i) hi)

private lemma pivot_open (i : Fin (n+1)) : IsOpen {A : Mat n | A i i ≠ 0} :=
  isOpen_ne_fun (continuous_id.matrix_elem i i) continuous_const

private lemma locus_closed (n : ℕ) (c : ℂ) : IsClosed (affineLocus n c) := by
  have h (i j : Fin (n+1)) : Continuous (fun A : Mat n => A i j) :=
    continuous_id.matrix_elem i j
  unfold affineLocus
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_eq continuous_id.matrix_trace continuous_const).inter ?_
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
    isClosed_iInter fun l => isClosed_eq ((h i k).mul (h j l)) ((h i l).mul (h j k))

-- A closed set upstairs is closed in every local slice of the image.
private lemma embed_closed (hc : c ≠ 0) : IsClosedMap (embed (n := n) (c := c)) := by
  intro S hS
  have hp : Continuous (project (n := n) (c := c)) := continuous_quotient_mk'
  obtain ⟨T, hT, hpre⟩ : ∃ T : Set (Pairs n), IsClosed T ∧
      Subtype.val ⁻¹' T = project ⁻¹' S := isClosed_induced_iff.mp (hS.preimage hp)
  have hr : IsClosed (Set.range (embed (n := n) (c := c))) := by
    rw [image_eq n hc]
    exact locus_closed n c
  apply isClosed_iff_frequently.mpr
  intro A hA
  have ha := isClosed_iff_frequently.mp hr A (hA.mono fun _ h => Set.image_subset_range _ _ h)
  rw [image_eq n hc] at ha
  obtain ⟨i, hi⟩ := pivot ha hc
  obtain ⟨p, hval, he⟩ := slice_lift ha hi
  refine ⟨project p, ?_, he⟩
  change p ∈ project ⁻¹' S
  rw [← hpre, Set.mem_preimage, hval]
  refine hT.mem_of_frequently_of_tendsto ?_ (slice_analytic hi).continuousAt
  apply (hA.and_eventually ((pivot_open i).mem_nhds hi)).mono
  rintro B ⟨⟨a, haS, rfl⟩, hB⟩
  have hb := Set.mem_range_self (f := embed) a
  rw [image_eq n hc] at hb
  obtain ⟨q, hq, heq⟩ := slice_lift hb hB
  rw [← hq]
  change q ∈ Subtype.val ⁻¹' T
  rw [hpre, Set.mem_preimage, embed_inj hc heq]
  exact haS

theorem OMA.solution : type_of% @OMA.S_mo_506815.main := by
  intro n c hc
  refine ⟨embed, ?_, image_eq n hc, ?_, ⟨outer, outer_analytic, fun _ => rfl⟩, ?_⟩
  · refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap ?_ (embed_inj hc)
      (embed_closed hc)
    have ho : Continuous (outer (n := n)) :=
      continuous_iff_continuousAt.mpr fun p => (outer_analytic p (Set.mem_univ _)).continuousAt
    have hh : Continuous (fun p : Level n c => outer p.val) := ho.comp continuous_subtype_val
    exact hh.quotient_lift (s := scalarOrbits n c) invariant
  · intro g p
    change Matrix.vecMulVec (g.val *ᵥ p.val.1) (p.val.2 ᵥ* star g.val) =
      g.val * Matrix.vecMulVec p.val.1 p.val.2 * star g.val
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  · rw [image_eq n hc]
    intro A hA
    obtain ⟨i, hi⟩ := pivot hA hc
    exact ⟨_, pivot_open i, hi, slice i, fun _ h => slice_analytic h,
      fun _ h => slice_lift h.2 h.1⟩

end
