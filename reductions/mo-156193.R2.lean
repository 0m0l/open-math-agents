import OMAStatements.S_mo_156193
import Mathlib

/-!
# MO 156193: delete a vertex and count nearby predecessors

The source asks for an individual extension estimate. A global exponential
enumeration bound controls only a geometric mean, as observed in desk
note 1340942. Compare PR 255961, which asks for growth of the expected
number of paths on two different sample sizes.

Here both open geometric hypotheses concern the same random noncrossing
path. H1 asks that a positive fraction of its vertices can be removed
without producing a crossing. H2 asks for tightness of the rank of a
typical edge, using the sup metric on the square. Neither hypothesis
assumes a bound on ratios across sample sizes. The last vertex can always
be deleted, but that alone does not imply H1.

We prove measurability, including degenerate configurations (desk note
2412568), and a finite estimate with no geometric assumptions. The
expected number of successful deletions is bounded by the long-rank
tail plus R times the probability of a shorter simple path. The proof
separates the deleted vertex from the surviving tuple with their product
law, and counts all possible predecessors of small rank simultaneously.
-/

namespace OMA.R_mo_156193_R2
open Set MeasureTheory OMA.S_mo_156193
noncomputable section

private theorem measurable_disjoint {n : ℕ} (i j : Fin n) :
    MeasurableSet {x : Fin (n+1) → Plane |
      Disjoint (openSegment ℝ (x i.castSucc) (x i.succ))
        (openSegment ℝ (x j.castSucc) (x j.succ))} := by
  let X := Fin (n+1) → Plane
  let edge (x : X) (k : Fin n) (s : ℝ) := (1-s) • x k.castSucc + s • x k.succ
  let I (q : ℚ) := Icc (q:ℝ) (1 - (q:ℝ))
  let hit (q : ℚ) : Set X := {x | ∃ s ∈ I q, ∃ t ∈ I q, edge x i s = edge x j t}
  have hclosed (q : ℚ) : IsClosed (hit q) := by
    let : CompactSpace ↥(I q) := isCompact_iff_compactSpace.mp isCompact_Icc
    let H : Set (X × (↥(I q) × ↥(I q))) := {p | edge p.1 i p.2.1 = edge p.1 j p.2.2}
    have hc : IsClosed H := by
      apply isClosed_eq <;> dsimp [edge, X, I] <;> fun_prop
    have he : hit q = Prod.fst '' H := by
      ext x
      constructor
      · rintro ⟨s, hs, t, ht, h⟩
        exact ⟨(x, ⟨s,hs⟩, ⟨t,ht⟩), h, rfl⟩
      · rintro ⟨⟨x, s, t⟩, h, rfl⟩
        exact ⟨s, s.property, t, t.property, h⟩
    rw [he]
    exact isClosedMap_fst_of_compactSpace H hc
  have heq :
      {x : X | Disjoint (openSegment ℝ (x i.castSucc) (x i.succ))
        (openSegment ℝ (x j.castSucc) (x j.succ))} =
      (⋃ q : {q : ℚ // 0 < q}, hit q.val)ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, Set.disjoint_left,
      openSegment_eq_image, Set.mem_image]
    constructor
    · intro hd
      rintro ⟨q, s, hs, t, ht, h⟩
      have hq : (0:ℝ) < q.val := by exact_mod_cast q.property
      exact hd (a := edge x i s) ⟨s, ⟨hq.trans_le hs.1, by linarith [hs.2]⟩, rfl⟩
        ⟨t, ⟨hq.trans_le ht.1, by linarith [ht.2]⟩, h.symm⟩
    · intro h y hy hz
      obtain ⟨s, hs, rfl⟩ := hy
      obtain ⟨t, ht, he⟩ := hz
      have hmin : (0:ℝ) < min (min s (1-s)) (min t (1-t)) :=
        lt_min (lt_min hs.1 (sub_pos.mpr hs.2)) (lt_min ht.1 (sub_pos.mpr ht.2))
      obtain ⟨q, hq0, hq⟩ := exists_rat_btwn hmin
      have hqr : (0:ℚ) < q := by exact_mod_cast hq0
      obtain ⟨⟨h1,h2⟩,h3,h4⟩ := (lt_min_iff.mp hq).imp lt_min_iff.mp lt_min_iff.mp
      exact h ⟨⟨q,hqr⟩,s,⟨h1.le,by linarith⟩,t,⟨h3.le,by linarith⟩,he.symm⟩
  rw [heq]
  exact (MeasurableSet.iUnion (fun q : {q : ℚ // 0 < q} => (hclosed q.val).measurableSet)).compl

theorem measurable_noncrossing (n : ℕ) :
    MeasurableSet {x : Fin (n + 1) → Plane | Noncrossing x} := by
  change MeasurableSet {x : Fin (n+1) → Plane |
    ∀ i j : Fin n, i ≠ j →
      Disjoint (openSegment ℝ (x i.castSucc) (x i.succ))
        (openSegment ℝ (x j.castSucc) (x j.succ))}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
    MeasurableSet.iInter (fun _ => measurable_disjoint i j)))

theorem uniformSquare_probability : IsProbabilityMeasure uniformSquare := by
  let : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  unfold uniformSquare
  infer_instance

theorem path_split (k : ℕ) (i : Fin (k + 1)) :
    MeasurePreserving
      (fun x : Fin (k + 2) → Plane => ((fun j : Fin (k + 1) => x (i.succ.succAbove j)), x i.succ))
      (Measure.pi fun _ => uniformSquare)
      ((Measure.pi fun _ : Fin (k + 1) => uniformSquare).prod uniformSquare) := by
  let : IsProbabilityMeasure uniformSquare := uniformSquare_probability
  exact Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove
    (fun _ : Fin (k+2) => uniformSquare) i.succ)

theorem preceding (k : ℕ) (i : Fin (k + 1)) : i.succ.succAbove i = i.castSucc := by
  exact Fin.succAbove_of_castSucc_lt i.succ i (by simp)

theorem few {n R : ℕ} (d : Fin n → ℝ) :
    (Finset.univ.filter fun i => (Finset.univ.filter fun j => d j ≤ d i).card ≤ R).card ≤ R := by
  classical
  let good := Finset.univ.filter fun i => (Finset.univ.filter fun j => d j ≤ d i).card ≤ R
  change good.card ≤ R
  by_cases h : good.Nonempty
  · obtain ⟨i, hi, hmax⟩ := good.exists_max_image d h
    have hbound : (Finset.univ.filter fun j => d j ≤ d i).card ≤ R :=
      (Finset.mem_filter.mp hi).2
    exact (Finset.card_le_card (fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmax j hj⟩)).trans hbound
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem rank_measurable {n R : ℕ} (i : Fin n) :
    MeasurableSet {p : (Fin n → (Fin 2 → ℝ)) × (Fin 2 → ℝ) |
      (Finset.univ.filter fun j => dist (p.1 j) p.2 ≤ dist (p.1 i) p.2).card ≤ R} := by
  classical
  let D (j : Fin n) (p : (Fin n → (Fin 2 → ℝ)) × (Fin 2 → ℝ)) := dist (p.1 j) p.2
  have hD (j : Fin n) : Continuous (D j) :=
    ((continuous_apply j).comp continuous_fst).dist continuous_snd
  have hh (j : Fin n) : Measurable (fun p => if D j p ≤ D i p then (1:ℕ) else 0) :=
    Measurable.ite (measurableSet_le (hD j).measurable (hD i).measurable)
      measurable_const measurable_const
  simp_rw [Finset.card_filter]
  exact measurableSet_le (Finset.measurable_fun_sum _ fun j _ => hh j) measurable_const

theorem small_rank_mass (k R : ℕ) :
    (∑ i : Fin (k+1), ((Measure.pi fun _ : Fin (k+1) => uniformSquare).prod uniformSquare).real
      {p | Noncrossing p.1 ∧
        (Finset.univ.filter fun j => dist (p.1 j) p.2 ≤ dist (p.1 i) p.2).card ≤ R})
      ≤ (R : ℝ) * simpleProbability k := by
  classical
  let : IsProbabilityMeasure uniformSquare := uniformSquare_probability
  let T := (Fin (k+1) → Plane) × Plane
  let μ := (Measure.pi fun _ : Fin (k+1) => uniformSquare).prod uniformSquare
  let A : Set T := {x | Noncrossing x.1}
  let B (i : Fin (k+1)) : Set T :=
    {p | (Finset.univ.filter fun j => dist (p.1 j) p.2 ≤ dist (p.1 i) p.2).card ≤ R}
  have hA : MeasurableSet A := (measurable_noncrossing k).preimage measurable_fst
  have hB (i : Fin (k+1)) : MeasurableSet (A ∩ B i) := hA.inter (rank_measurable i)
  have mA : μ.real A = simpleProbability k := by
    have e : A = {x : Fin (k+1) → Plane | Noncrossing x} ×ˢ (Set.univ : Set Plane) := by
      ext p
      exact ⟨fun hp => ⟨hp, Set.mem_univ _⟩, fun h => h.1⟩
    rw [e, measureReal_prod_prod]
    simp [simpleProbability]
  let f (i : Fin (k+1)) := (A ∩ B i).indicator (fun _ => (1:ℝ))
  have hf (i) : Integrable (f i) μ := (integrable_const _).indicator (hB i)
  change (∑ i, μ.real (A ∩ B i)) ≤ (R : ℝ) * simpleProbability k
  calc
    _ = ∫ p, ∑ i, f i p ∂μ := by
      rw [integral_finsetSum _ fun i _ => hf i]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (integral_indicator_one (μ := μ) (hB i)).symm
    _ ≤ ∫ p, A.indicator (fun _ => (R : ℝ)) p ∂μ := by
      apply integral_mono (integrable_finsetSum _ (fun i _ => hf i))
        ((integrable_const _).indicator hA)
      intro p
      by_cases hp : p ∈ A
      · have h := few (R := R) (fun j => dist (p.1 j) p.2)
        simp only [f, Set.indicator, Set.mem_inter_iff, hp, true_and, if_true]
        rw [Finset.sum_boole (fun i => p ∈ B i)]
        have h' : (Finset.univ.filter fun i => p ∈ B i).card ≤ R := by
          convert h using 2
          ext j
          simp [B]
        exact_mod_cast h'
      · simp [f, Set.indicator, hp]
    _ = (R : ℝ) * simpleProbability k := by
      rw [integral_indicator_const _ hA, mA, smul_eq_mul, mul_comm]

theorem deletion_tail (k R : ℕ) :
    (∑ i : Fin (k+1), (Measure.pi fun _ : Fin (k+2) => uniformSquare).real
      {x | Noncrossing x ∧ Noncrossing (fun j : Fin (k+1) => x (i.succ.succAbove j))}) ≤
    (∑ i : Fin (k+1), (Measure.pi fun _ : Fin (k+2) => uniformSquare).real
      {x | Noncrossing x ∧ R < (Finset.univ.filter fun j : Fin (k+1) =>
        dist (x (i.succ.succAbove j)) (x i.succ) ≤ dist (x i.castSucc) (x i.succ)).card}) +
    (R : ℝ) * simpleProbability k := by
  let : IsProbabilityMeasure uniformSquare := uniformSquare_probability
  refine le_trans ?_ (add_le_add_right (small_rank_mass k R) _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let D : Set ((Fin (k+1) → Plane) × Plane) :=
    {p | Noncrossing p.1 ∧
      (Finset.univ.filter fun j => dist (p.1 j) p.2 ≤ dist (p.1 i) p.2).card ≤ R}
  have hm : MeasurableSet D :=
    ((measurable_noncrossing k).preimage measurable_fst).inter (rank_measurable i)
  rw [← (path_split k i).measureReal_preimage hm.nullMeasurableSet]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro x hx
  obtain ⟨hn, hd⟩ := hx
  by_cases h : R < (Finset.univ.filter fun j : Fin (k+1) =>
      dist (x (i.succ.succAbove j)) (x i.succ) ≤ dist (x i.castSucc) (x i.succ)).card
  · exact Or.inl ⟨hn,h⟩
  · refine Or.inr ⟨hd,?_⟩
    simp only [preceding]
    exact le_of_not_gt h

/-- Positive mean fraction of admissible deletions among noninitial vertices. -/
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ,
    δ * ((k : ℝ) + 1) * simpleProbability (k+1) ≤
      ∑ i : Fin (k+1), (Measure.pi fun _ : Fin (k+2) => uniformSquare).real
        {x | Noncrossing x ∧ Noncrossing (fun j : Fin (k+1) => x (i.succ.succAbove j))}

/-- Uniform tightness of the number of other points no farther from the end
of a typical oriented edge than its beginning is, conditional on simplicity. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ k : ℕ,
    (∑ i : Fin (k+1), (Measure.pi fun _ : Fin (k+2) => uniformSquare).real
      {x | Noncrossing x ∧ R < (Finset.univ.filter fun j : Fin (k+1) =>
        dist (x (i.succ.succAbove j)) (x i.succ) ≤ dist (x i.castSucc) (x i.succ)).card})
      ≤ ε * ((k : ℝ) + 1) * simpleProbability (k+1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_156193.main := by
  rintro ⟨δ, hd, a⟩ h
  obtain ⟨R, b⟩ := h (δ / 2) (by positivity)
  refine ⟨((R : ℝ)+1) / (δ/2), by positivity, ?_⟩
  intro k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h0 : 0 ≤ simpleProbability k := measureReal_nonneg
  have h1 := (a k).trans ((deletion_tail k R).trans (add_le_add_left (b k) _))
  unfold extendProbability
  rw [Nat.succ_sub_one, Nat.cast_succ]
  by_cases e : simpleProbability k = 0
  · rw [e, div_zero]
    positivity
  rw [div_le_div_iff₀ (lt_of_le_of_ne h0 (Ne.symm e)) (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

end
end OMA.R_mo_156193_R2
