import OMAStatements.S_arxiv_2505_07145
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.NormNum
import Mathlib.Probability.Distributions.SetBernoulli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases

/-!
OpenAI/math, Apache-2.0, selected generic BK ingredients.
Source commit 3344da59991ed94f9ba711217b29c1d760badfa6, blob
2d60b090e30e95ebd16e1ea65fcd2d17da876be9:
lean/OAI/Probability/UnimodularPercolation/ProductMeasure/Association.lean.
The declarations below reproduce proved ingredients, not a proof of
arxiv-2505.07145. Namespace/import trimming is by d6. No source root
solution is used. Credit OpenAI and the van den Berg--Kesten inequality
if these ingredients are used in a submission.
-/


namespace D6.Zoo.BK
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
universe u
variable {E : Type u}
open scoped Classical

noncomputable def law (p : unitInterval) : Measure (Set E) :=
  setBernoulli Set.univ p

instance law_probability (p : unitInterval) : IsProbabilityMeasure (law p : Measure (Set E)) := by
  unfold law
  infer_instance

section Restriction

theorem measurable_set_restrict (s : Set E) :
    Measurable (fun ω : Set E => (Subtype.val ⁻¹' ω : Set s)) :=
  measurable_setOfPred.comp (measurable_pi_lambda _
    (fun e => (measurable_pi_apply e.val).comp MeasurableEquiv.setOfPred.symm.measurable))

 
theorem law_map_restrict (p : unitInterval) (s : Set E) :
    (law p : Measure (Set E)).map (fun ω => (Subtype.val ⁻¹' ω : Set s)) = law p := by
  have hm := measurable_set_restrict s
  unfold law
  rw [setBernoulli_eq_map, Measure.map_map hm measurable_setOfPred]
  have he : (fun ω : Set E => (Subtype.val ⁻¹' ω : Set s)) ∘
      (fun f : E → Prop => {e | f e}) =
      (fun f : s → Prop => {e | f e}) ∘ s.domRestrict := rfl
  rw [he, ← Measure.map_map measurable_setOfPred (by fun_prop),
    Measure.infinitePi_map_restrict', setBernoulli_eq_map]
  simp only [Set.mem_univ]

end Restriction


def FiniteWitness (A : Set (Set E)) : Prop :=
  ∀ ω ∈ A, ∃ s : Finset E, (s : Set E) ⊆ ω ∧ (s : Set E) ∈ A


 noncomputable def edgeExhaustion [Encodable E] (n : ℕ) : Finset E :=
  (Finset.range n).preimage Encodable.encode Encodable.encode_injective.injOn

 theorem edgeExhaustion_mono [Encodable E] :
    Monotone (edgeExhaustion : ℕ → Finset E) := by
  intro m n h e he
  simp only [edgeExhaustion, Finset.mem_preimage, Finset.mem_range] at he ⊢
  exact he.trans_le h

private theorem subset_edgeExhaustion [Encodable E] (s : Finset E) :
    ∃ n, s ⊆ edgeExhaustion n := by
  refine ⟨s.sup Encodable.encode + 1, ?_⟩
  intro e he
  simp only [edgeExhaustion, Finset.mem_preimage, Finset.mem_range]
  exact Nat.lt_succ_of_le (Finset.le_sup he)

 theorem witness_eq_union [Encodable E] (A : Set (Set E))
    (hA : IsUpperSet A) (hf : FiniteWitness A) :
    A = ⋃ n, {ω | ω ∩ (edgeExhaustion (E := E) n : Set E) ∈ A} := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · intro hω
    obtain ⟨s, hs, hsa⟩ := hf ω hω
    obtain ⟨n, hn⟩ := subset_edgeExhaustion s
    exact ⟨n, hA (fun _ he => ⟨hs he, hn he⟩) hsa⟩
  · rintro ⟨n, hn⟩
    exact hA Set.inter_subset_left hn

 


section DisjointWitness
open scoped Classical

 
def DisjointOccurrence (A B : Set (Set E)) : Set (Set E) :=
  {ω | ∃ s t : Finset E, (s : Set E) ⊆ ω ∧ (t : Set E) ⊆ ω ∧
    Disjoint s t ∧ (s : Set E) ∈ A ∧ (t : Set E) ∈ B}

theorem disjointOccurrence_upper (A B : Set (Set E)) : IsUpperSet (DisjointOccurrence A B) := by
  rintro ω η h ⟨s, t, hs, ht, hd, ha, hb⟩
  exact ⟨s, t, hs.trans h, ht.trans h, hd, ha, hb⟩

theorem finiteWitness_disjointOccurrence (A B : Set (Set E)) :
    FiniteWitness (DisjointOccurrence A B) := by
  rintro ω ⟨s, t, hs, ht, hd, ha, hb⟩
  refine ⟨s ∪ t, ?_, s, t, ?_, ?_, hd, ha, hb⟩
  · simpa only [Finset.coe_union] using Set.union_subset hs ht
  · simp
  · simp

theorem disjointOccurrence_mono {A A' B B' : Set (Set E)}
    (hA : A ⊆ A') (hB : B ⊆ B') : DisjointOccurrence A B ⊆ DisjointOccurrence A' B' := by
  rintro ω ⟨s, t, hs, ht, hd, ha, hb⟩
  exact ⟨s, t, hs, ht, hd, hA ha, hB hb⟩

 
def openSection (A : Set (Set E)) (e : E) : Set (Set E) := {ω | insert e ω ∈ A}

theorem openSection_upper {A : Set (Set E)} (hA : IsUpperSet A) (e : E) :
    IsUpperSet (openSection A e) :=
  fun _ _ h hω => hA (Set.insert_subset_insert h) hω

theorem subset_openSection {A : Set (Set E)} (hA : IsUpperSet A) (e : E) :
    A ⊆ openSection A e := fun ω hω => hA (Set.subset_insert e ω) hω

 
theorem openSection_disjointOccurrence (A B : Set (Set E)) (_hA : IsUpperSet A)
    (hB : IsUpperSet B) (e : E) :
    openSection (DisjointOccurrence A B) e ⊆
      DisjointOccurrence (openSection A e) B ∪ DisjointOccurrence A (openSection B e) := by
  rintro ω ⟨s, t, hs, ht, hd, ha, hb⟩
  by_cases he : e ∈ s
  · left
    have het : e ∉ t := fun h => Finset.disjoint_left.mp hd he h
    refine ⟨s.erase e, t, ?_, ?_, Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hd, ?_, hb⟩
    · intro z hz
      exact (hs (Finset.mem_of_mem_erase hz)).resolve_left (Finset.ne_of_mem_erase hz)
    · intro z hz
      rcases ht hz with rfl | hz'
      · exact (het hz).elim
      · exact hz'
    · change insert e (↑(s.erase e) : Set E) ∈ A
      simpa only [← Finset.coe_insert, Finset.insert_erase he] using ha
  · right
    refine ⟨s, t.erase e, ?_, ?_, Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hd, ha, ?_⟩
    · intro z hz
      rcases hs hz with rfl | hz'
      · exact (he hz).elim
      · exact hz'
    · intro z hz
      exact (ht (Finset.mem_of_mem_erase hz)).resolve_left (Finset.ne_of_mem_erase hz)
    · apply hB ?_ hb
      intro z hz
      by_cases hze : z = e
      · exact Or.inl hze
      · exact Or.inr (Finset.mem_erase.mpr ⟨hze, hz⟩)

 

noncomputable def finiteProbability (p : unitInterval) (s : Finset E) (A : Set (Set E)) : ℝ :=
  ∑ t ∈ s.powerset, if (t : Set E) ∈ A then
    (p : ℝ) ^ t.card * (1 - p : ℝ) ^ (s.card - t.card) else 0

theorem finiteProbability_nonneg (p : unitInterval) (s : Finset E) (A : Set (Set E)) :
    0 ≤ finiteProbability p s A := by
  apply Finset.sum_nonneg
  intro t _
  split_ifs
  · exact mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  · exact le_rfl

theorem finiteProbability_mono (p : unitInterval) (s : Finset E)
    {A B : Set (Set E)} (h : A ⊆ B) : finiteProbability p s A ≤ finiteProbability p s B := by
  apply Finset.sum_le_sum
  intro t _
  split_ifs with ha hb hb
  · exact le_rfl
  · exact (hb (h ha)).elim
  · exact mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  · exact le_rfl

theorem finiteProbability_union_add_inter (p : unitInterval) (s : Finset E)
    (A B : Set (Set E)) :
    finiteProbability p s (A ∪ B) + finiteProbability p s (A ∩ B) =
      finiteProbability p s A + finiteProbability p s B := by
  simp only [finiteProbability, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ha : (t : Set E) ∈ A <;> by_cases hb : (t : Set E) ∈ B <;> simp [ha, hb]

@[simp] theorem finiteProbability_empty (p : unitInterval) (A : Set (Set E)) :
    finiteProbability p ∅ A = if ∅ ∈ A then 1 else 0 := by
  simp [finiteProbability]

theorem finiteProbability_insert (p : unitInterval) (s : Finset E) (e : E) (he : e ∉ s)
    (A : Set (Set E)) :
    finiteProbability p (insert e s) A =
      (1 - p : ℝ) * finiteProbability p s A + (p : ℝ) * finiteProbability p s (openSection A e) := by
  have hd : Disjoint s.powerset (s.powerset.image (insert e)) := by
    apply Finset.disjoint_left.mpr
    intro t ht himg
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp himg
    exact he ((Finset.mem_powerset.mp ht) (by simp))
  have hinj : Set.InjOn (insert e) (↑s.powerset : Set (Finset E)) := by
    intro t ht r hr h
    have ht' : e ∉ t := fun h => he (Finset.mem_powerset.mp ht h)
    have hr' : e ∉ r := fun h => he (Finset.mem_powerset.mp hr h)
    have hh := congrArg (fun t : Finset E => t.erase e) h
    simpa [ht', hr'] using hh
  simp only [finiteProbability, Finset.powerset_insert, Finset.sum_union hd,
    Finset.sum_image hinj, Finset.mul_sum, Finset.card_insert_of_notMem he]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    have hcard := Finset.card_le_card (Finset.mem_powerset.mp ht)
    have hexp : s.card + 1 - t.card = (s.card - t.card) + 1 := by omega
    rw [hexp, pow_succ]
    split_ifs <;> simp_all [mul_comm, mul_left_comm]
  · apply Finset.sum_congr rfl
    intro t ht
    have het : e ∉ t := fun h => he (Finset.mem_powerset.mp ht h)
    simp only [Finset.card_insert_of_notMem het, Nat.add_sub_add_right, pow_succ,
      Finset.coe_insert, openSection, Set.mem_ofPred_eq]
    split_ifs <;> simp_all [mul_assoc, mul_comm]

end DisjointWitness

section FiniteBK
open scoped Classical

@[simp] theorem empty_mem_disjointOccurrence (A B : Set (Set E)) :
    (∅ : Set E) ∈ DisjointOccurrence A B ↔ ∅ ∈ A ∧ ∅ ∈ B := by
  constructor
  · rintro ⟨s, t, hs, ht, _, ha, hb⟩
    have hse : (s : Set E) = ∅ := Set.subset_empty_iff.mp hs
    have hte : (t : Set E) = ∅ := Set.subset_empty_iff.mp ht
    exact ⟨hse ▸ ha, hte ▸ hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨∅, ∅, by simp, by simp, by simp, by simpa using ha, by simpa using hb⟩

 

theorem finiteProbability_disjointOccurrence_le_half (p : unitInterval)
    (hp : (p : ℝ) ≤ 1 / 2) (s : Finset E) (A B : Set (Set E))
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    finiteProbability p s (DisjointOccurrence A B) ≤
      finiteProbability p s A * finiteProbability p s B := by
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    simp only [finiteProbability_empty, empty_mem_disjointOccurrence]
    by_cases ha : (∅ : Set E) ∈ A <;> by_cases hb : (∅ : Set E) ∈ B <;> simp [ha, hb]
  | @insert e s he ih =>
    let A1 := openSection A e
    let B1 := openSection B e
    let D00 := DisjointOccurrence A B
    let D10 := DisjointOccurrence A1 B
    let D01 := DisjointOccurrence A B1
    have hD : D00 ⊆ D10 ∩ D01 := by
      intro ω hω
      exact ⟨disjointOccurrence_mono (subset_openSection hA e) (Set.Subset.refl _) hω,
        disjointOccurrence_mono (Set.Subset.refl _) (subset_openSection hB e) hω⟩
    have hsec : finiteProbability p s (openSection D00 e) ≤
        finiteProbability p s D10 + finiteProbability p s D01 - finiteProbability p s D00 := by
      have h1 := finiteProbability_mono p s (openSection_disjointOccurrence A B hA hB e)
      have h2 := finiteProbability_mono p s hD
      have h3 := finiteProbability_union_add_inter p s D10 D01
      change finiteProbability p s (openSection D00 e) ≤
        finiteProbability p s (D10 ∪ D01) at h1
      linarith
    have h00 := ih A B hA hB
    have h10 := ih A1 B (openSection_upper hA e) hB
    have h01 := ih A B1 hA (openSection_upper hB e)
    have ha := finiteProbability_mono p s (subset_openSection hA e)
    have hb := finiteProbability_mono p s (subset_openSection hB e)
    have hcoef : 0 ≤ 1 - 2 * (p : ℝ) := by linarith
    have hdif : 0 ≤ ((p : ℝ) ^ 2) *
        (finiteProbability p s A1 - finiteProbability p s A) *
        (finiteProbability p s B1 - finiteProbability p s B) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ha)) (sub_nonneg.mpr hb)
    rw [finiteProbability_insert p s e he, finiteProbability_insert p s e he,
      finiteProbability_insert p s e he]
    have hm := mul_le_mul_of_nonneg_left hsec p.2.1
    have hm00 := mul_le_mul_of_nonneg_left h00 hcoef
    have hm10 := mul_le_mul_of_nonneg_left h10 p.2.1
    have hm01 := mul_le_mul_of_nonneg_left h01 p.2.1
    change (1 - (p : ℝ)) * finiteProbability p s D00 +
      (p : ℝ) * finiteProbability p s (openSection D00 e) ≤
      ((1 - (p : ℝ)) * finiteProbability p s A + (p : ℝ) * finiteProbability p s A1) *
      ((1 - (p : ℝ)) * finiteProbability p s B + (p : ℝ) * finiteProbability p s B1)
    nlinarith

end FiniteBK

section BKMeasure
open scoped Classical
open Filter Topology

 
theorem finiteProbability_univ [Fintype E] (p : unitInterval) (A : Set (Set E)) :
    finiteProbability p Finset.univ A = (law p).real A := by
  have he : (law p).real A = ∑ ω : Set E, if ω ∈ A then (law p).real {ω} else 0 := by
    have h := sum_measureReal_singleton (μ := law p)
      (Finset.univ.filter fun ω : Set E => ω ∈ A)
    have heq : (↑(Finset.univ.filter fun ω : Set E => ω ∈ A) : Set (Set E)) = A := by
      ext ω
      simp
    rw [heq] at h
    simpa only [Finset.sum_filter] using h.symm
  rw [he, finiteProbability]
  apply Finset.sum_bij (fun (t : Finset E) _ => (t : Set E))
  · simp
  · intro a _ b _ h
    exact Finset.coe_injective h
  · intro ω _
    exact ⟨ω.toFinset, by simp, by simp⟩
  · intro t _
    rw [law, setBernoulli_real_singleton p (Set.subset_univ _) Set.finite_univ]
    simp [Set.ncard_sdiff' (Set.subset_univ _) Set.finite_univ, Set.ncard_univ,
      Nat.card_eq_fintype_card]

theorem disjointOccurrence_image {F : Type*} (f : F ↪ E) (A B : Set (Set E)) :
    (fun ω => f '' ω) ⁻¹' DisjointOccurrence A B =
      DisjointOccurrence ((fun ω => f '' ω) ⁻¹' A) ((fun ω => f '' ω) ⁻¹' B) := by
  ext ω
  constructor
  · rintro ⟨s, t, hs, ht, hd, ha, hb⟩
    let s' := s.preimage f f.injective.injOn
    let t' := t.preimage f f.injective.injOn
    have hs' : (s' : Set F) = f ⁻¹' (s : Set E) := by simp [s']
    have ht' : (t' : Set F) = f ⁻¹' (t : Set E) := by simp [t']
    have hsI : f '' (s' : Set F) = (s : Set E) := by
      rw [hs', Set.image_preimage_eq_of_subset]
      exact hs.trans (Set.image_subset_range _ _)
    have htI : f '' (t' : Set F) = (t : Set E) := by
      rw [ht', Set.image_preimage_eq_of_subset]
      exact ht.trans (Set.image_subset_range _ _)
    refine ⟨s', t', ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs']
      exact (Set.preimage_mono hs).trans (by rw [Set.preimage_image_eq _ f.injective])
    · rw [ht']
      exact (Set.preimage_mono ht).trans (by rw [Set.preimage_image_eq _ f.injective])
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      exact Finset.disjoint_left.mp hd (by simpa [s'] using hx) (by simpa [t'] using hy)
    · change f '' (s' : Set F) ∈ A
      rwa [hsI]
    · change f '' (t' : Set F) ∈ B
      rwa [htI]
  · rintro ⟨s, t, hs, ht, hd, ha, hb⟩
    refine ⟨s.map f, t.map f, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Finset.coe_map] using Set.image_mono hs
    · simpa only [Finset.coe_map] using Set.image_mono ht
    · exact (Finset.disjoint_map f).mpr hd
    · simpa only [Finset.coe_map, Set.mem_preimage] using ha
    · simpa only [Finset.coe_map, Set.mem_preimage] using hb

theorem bk_finite_half [Fintype E] (p : unitInterval) (hp : (p : ℝ) ≤ 1 / 2)
    (A B : Set (Set E)) (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (law p).real (DisjointOccurrence A B) ≤ (law p).real A * (law p).real B := by
  simpa only [finiteProbability_univ] using
    finiteProbability_disjointOccurrence_le_half p hp Finset.univ A B hA hB

theorem bk_restricted_half (p : unitInterval) (hp : (p : ℝ) ≤ 1 / 2)
    (A B : Set (Set E)) (hA : IsUpperSet A) (hB : IsUpperSet B) (s : Finset E) :
    (law p).real {ω | ω ∩ (s : Set E) ∈ DisjointOccurrence A B} ≤
      (law p).real {ω | ω ∩ (s : Set E) ∈ A} *
      (law p).real {ω | ω ∩ (s : Set E) ∈ B} := by
  let f : (s : Set E) ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  have hreal (C : Set (Set E)) :
      (law p).real {ω | ω ∩ (s : Set E) ∈ C} =
        (law p).real {η : Set (s : Set E) | f '' η ∈ C} := by
    rw [← law_map_restrict p (s : Set E)]
    simp only [Measure.real]
    rw [Measure.map_apply (measurable_set_restrict _) MeasurableSet.of_discrete]
    congr 2
    ext ω
    change ω ∩ (s : Set E) ∈ C ↔ f '' (Subtype.val ⁻¹' ω) ∈ C
    have he : f '' (Subtype.val ⁻¹' ω) = ω ∩ (s : Set E) := by
      ext e
      simp [f, and_comm]
    rw [he]
  rw [hreal, hreal, hreal]
  have hh := bk_finite_half p hp ((fun ω => f '' ω) ⁻¹' A)
    ((fun ω => f '' ω) ⁻¹' B)
    (fun _ _ h hω => hA (Set.image_mono h) hω)
    (fun _ _ h hω => hB (Set.image_mono h) hω)
  rw [← disjointOccurrence_image] at hh
  exact hh

 
theorem bk_finiteWitness_half [Countable E] (p : unitInterval) (hp : (p : ℝ) ≤ 1 / 2)
    (A B : Set (Set E)) (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hfA : FiniteWitness A) (hfB : FiniteWitness B) :
    (law p).real (DisjointOccurrence A B) ≤ (law p).real A * (law p).real B := by
  let := Encodable.ofCountable E
  have hlim (C : Set (Set E)) (hC : IsUpperSet C) (hfC : FiniteWitness C) :
      Tendsto (fun n => (law p).real {ω | ω ∩ (edgeExhaustion (E := E) n : Set E) ∈ C})
        atTop (𝓝 ((law p).real C)) := by
    have hm : Monotone (fun n => {ω : Set E | ω ∩ (edgeExhaustion (E := E) n : Set E) ∈ C}) := by
      intro m n h ω hω
      exact hC (Set.inter_subset_inter_right _ (edgeExhaustion_mono h)) hω
    have h := tendsto_measure_iUnion_atTop (μ := law p) hm
    rw [← witness_eq_union C hC hfC] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  apply le_of_tendsto_of_tendsto
    (hlim _ (disjointOccurrence_upper A B) (finiteWitness_disjointOccurrence A B))
    ((hlim A hA hfA).mul (hlim B hB hfB))
  exact Filter.Eventually.of_forall fun n => bk_restricted_half p hp A B hA hB (edgeExhaustion n)

end BKMeasure


end D6.Zoo.BK



namespace D6.Zoo.BK

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

universe u
variable {E : Type u}
open scoped Classical

noncomputable def disjointList : List (Set (Set E)) → Set (Set E)
  | [] => Set.univ
  | A :: L => DisjointOccurrence A (disjointList L)

lemma disjointList_upper (L : List (Set (Set E))) : IsUpperSet (disjointList L) := by
  cases L with
  | nil => exact fun _ _ _ _ => Set.mem_univ _
  | cons A L => exact disjointOccurrence_upper A (disjointList L)

lemma disjointList_finiteWitness (L : List (Set (Set E))) : FiniteWitness (disjointList L) := by
  cases L with
  | nil =>
    intro ω hω
    exact ⟨∅, by simp, Set.mem_univ _⟩
  | cons A L => exact finiteWitness_disjointOccurrence A (disjointList L)

theorem disjointList_probability [Countable E] (p : unitInterval) (hp : (p : ℝ) ≤ 1 / 2)
    (L : List (Set (Set E)))
    (hu : ∀ A ∈ L, IsUpperSet A) (hf : ∀ A ∈ L, FiniteWitness A) :
    (law p).real (disjointList L) ≤ (L.map fun A => (law p).real A).prod := by
  induction L with
  | nil => simp [disjointList]
  | cons A L ih =>
    have hh := bk_finiteWitness_half p hp A (disjointList L)
      (hu A (by simp)) (disjointList_upper L)
      (hf A (by simp)) (disjointList_finiteWitness L)
    have ht := ih (fun B hB => hu B (by simp [hB]))
      (fun B hB => hf B (by simp [hB]))
    exact hh.trans (by simpa [List.map_cons, List.prod_cons] using
      mul_le_mul_of_nonneg_left ht (measureReal_nonneg : 0 ≤ (law p).real A))

noncomputable def witnessUnion (w : List (Finset E)) : Finset E :=
  w.foldr (· ∪ ·) ∅

lemma disjoint_witnessUnion (s : Finset E) (w : List (Finset E))
    (h : ∀ t ∈ w, Disjoint s t) : Disjoint s (witnessUnion w) := by
  induction w with
  | nil => simp [witnessUnion]
  | cons t w ih =>
    simp only [witnessUnion, List.foldr_cons, Finset.disjoint_union_right]
    exact ⟨h t (by simp), ih (fun r hr => h r (by simp [hr]))⟩

/-- Pairwise disjoint finite certificates imply nested disjoint occurrence.
This is a generic ingredient, not the yet-unproved extraction of certificates
from a zoo connection. -/
lemma witnessUnion_mem_disjointList {w : List (Finset E)} {L : List (Set (Set E))}
    (hm : List.Forall₂ (fun (s : Finset E) (A : Set (Set E)) => (s : Set E) ∈ A) w L)
    (hd : w.Pairwise Disjoint) : (witnessUnion w : Set E) ∈ disjointList L := by
  induction hm with
  | nil => exact Set.mem_univ _
  | @cons s A w L hhead hrest ih =>
    rcases List.pairwise_cons.mp hd with ⟨hdis,htail⟩
    refine ⟨s,witnessUnion w,?_,?_,disjoint_witnessUnion s w hdis,hhead,ih htail⟩
    · simp [witnessUnion]
    · simp [witnessUnion]

lemma event_contains_witnessUnion {w : List (Finset E)} {L : List (Set (Set E))}
    (hm : List.Forall₂ (fun (s : Finset E) (A : Set (Set E)) => (s : Set E) ∈ A) w L)
    (hd : w.Pairwise Disjoint) {ω : Set E} (hw : (witnessUnion w : Set E) ⊆ ω) :
    ω ∈ disjointList L :=
  disjointList_upper L hw (witnessUnion_mem_disjointList hm hd)

/-- Exact probability that all bits of a finite certificate are open. -/
lemma probability_contains_finset (p : unitInterval) (s : Finset E) :
    (law p).real {ω : Set E | (s : Set E) ⊆ ω} = (p : ℝ) ^ s.card := by
  let e : Set E → Set (s : Set E) := fun ω => Subtype.val ⁻¹' ω
  have he : {ω : Set E | (s : Set E) ⊆ ω} = e ⁻¹' {Set.univ} := by
    ext ω
    simp [e, Set.eq_univ_iff_forall, Set.subset_def]
  rw [he, measureReal_def]
  rw [← Measure.map_apply (measurable_set_restrict (s : Set E)) MeasurableSet.of_discrete]
  rw [law_map_restrict]
  change (law p : Measure (Set (s : Set E))).real {(Set.univ : Set (s : Set E))} = _
  rw [law, setBernoulli_real_singleton p (by simp) Set.finite_univ]
  simp [Set.ncard_univ, Nat.card_eq_fintype_card]


end D6.Zoo.BK


namespace D6.Zoo.Chain
open Set MeasureTheory
open scoped BigOperators
universe u v
variable {X : Type u} {E : Type v}
open scoped Classical

/-- Finite bits belonging to the interior grains of a connection. -/
noncomputable def certificate (bits : X → Finset E) (L : List X) : Finset E :=
  L.toFinset.biUnion bits

lemma bits_subset_certificate (bits : X → Finset E) {L : List X} {x : X}
    (hx : x ∈ L) : bits x ⊆ certificate bits L := by
  intro e he
  simp only [certificate, Finset.mem_biUnion, List.mem_toFinset]
  exact ⟨x,hx,he⟩

lemma certificate_subset (bits : X → Finset E) {L : List X} {ω : Set E}
    (h : ∀ x ∈ L, (bits x : Set E) ⊆ ω) : (certificate bits L : Set E) ⊆ ω := by
  intro e he
  simp only [certificate, Finset.mem_coe, Finset.mem_biUnion, List.mem_toFinset] at he
  obtain ⟨x,hx,he⟩ := he
  exact h x hx he

/-- Endpoints are forced seeds; only interior grains require activation. -/
def connection (R : X → X → Prop) (bits : X → Finset E) (allowed : Set X)
    (n : ℕ) (a b : X) : Set (Set E) :=
  {ω | a = b ∨ ∃ L : List X, L.length ≤ n ∧
    (a :: L ++ [b]).IsChain R ∧ (a :: L ++ [b]).Nodup ∧
    ∀ x ∈ L, x ∈ allowed ∧ (bits x : Set E) ⊆ ω}

def fullConnection (R : X → X → Prop) (bits : X → Finset E) (allowed : Set X)
    (a b : X) : Set (Set E) := ⋃ n, connection R bits allowed n a b

lemma connection_upper (R : X → X → Prop) (bits : X → Finset E)
    (allowed : Set X) (n : ℕ) (a b : X) :
    IsUpperSet (connection R bits allowed n a b) := by
  rintro ω η hωη (hab | ⟨L,hn,hR,hd,hL⟩)
  · exact Or.inl hab
  · exact Or.inr ⟨L,hn,hR,hd,fun x hx => ⟨(hL x hx).1,(hL x hx).2.trans hωη⟩⟩

lemma connection_finiteWitness (R : X → X → Prop) (bits : X → Finset E)
    (allowed : Set X) (n : ℕ) (a b : X) :
    BK.FiniteWitness (connection R bits allowed n a b) := by
  rintro ω (hab | ⟨L,hn,hR,hd,hL⟩)
  · exact ⟨∅, by simp, Or.inl hab⟩
  · exact ⟨certificate bits L,certificate_subset bits (fun x hx => (hL x hx).2),
      Or.inr ⟨L,hn,hR,hd,fun x hx =>
        ⟨(hL x hx).1,bits_subset_certificate bits hx⟩⟩⟩

lemma fullConnection_upper (R : X → X → Prop) (bits : X → Finset E)
    (allowed : Set X) (a b : X) : IsUpperSet (fullConnection R bits allowed a b) := by
  intro ω η hωη hω
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hω
  exact Set.mem_iUnion.mpr ⟨n,connection_upper R bits allowed n a b hωη hn⟩

lemma fullConnection_finiteWitness (R : X → X → Prop) (bits : X → Finset E)
    (allowed : Set X) (a b : X) : BK.FiniteWitness (fullConnection R bits allowed a b) := by
  intro ω hω
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hω
  obtain ⟨s,hs,hns⟩ := connection_finiteWitness R bits allowed n a b ω hn
  exact ⟨s,hs,Set.mem_iUnion.mpr ⟨n,hns⟩⟩

lemma first_outside (old : Set X) (L : List X) :
    (∀ x ∈ L, x ∈ old) ∨ ∃ U z W, L = U ++ z :: W ∧
      (∀ x ∈ U, x ∈ old) ∧ z ∉ old := by
  induction L with
  | nil => exact Or.inl (by simp)
  | cons x L ih =>
    by_cases hx : x ∈ old
    · rcases ih with hL | ⟨U,z,W,h,hU,hz⟩
      · exact Or.inl (by simpa using And.intro hx hL)
      · exact Or.inr ⟨x :: U,z,W,by simp [h],by simpa using And.intro hx hU,hz⟩
    · exact Or.inr ⟨[],x,L,rfl,by simp,hx⟩

lemma chain_split {R : X → X → Prop} {a b z : X} {U W : List X}
    (h : (a :: (U ++ z :: W) ++ [b]).IsChain R) :
    (a :: U ++ [z]).IsChain R ∧ (z :: W ++ [b]).IsChain R := by
  constructor
  · have hh : ((a :: U ++ [z]) ++ (W ++ [b])).IsChain R := by
      simpa [List.append_assoc] using h
    exact hh.left_of_append
  · have hh : (a :: U ++ (z :: W ++ [b])).IsChain R := by simpa using h
    exact hh.right_of_append

lemma nodup_split {a b z : X} {U W : List X}
    (h : (a :: (U ++ z :: W) ++ [b]).Nodup) :
    (a :: U ++ [z]).Nodup ∧ (z :: W ++ [b]).Nodup ∧
    z ∉ U ∧ z ∉ W ∧ List.Disjoint U W := by
  have hn : (U ++ z :: W).Nodup := (List.nodup_cons.mp h).2.of_append_left
  have hparts := List.nodup_append.mp hn
  have hzW : z ∉ W := (List.nodup_cons.mp hparts.2.1).1
  have hzU : z ∉ U := by
    intro hz
    exact hparts.2.2 z hz z (by simp) rfl
  have hUW : List.Disjoint U W := fun x hx hW => hparts.2.2 x hx x (by simp [hW]) rfl
  refine ⟨?_,?_,hzU,hzW,hUW⟩
  · have hh : ((a :: U) ++ (z :: W ++ [b])).Nodup := by simpa using h
    have hpre : ((a :: U) ++ [z]).Nodup := by
      apply List.Nodup.sublist _ hh
      exact List.Sublist.append (List.Sublist.refl _) (by simp)
    simpa using hpre
  · have hh : ((a :: U) ++ (z :: W ++ [b])).Nodup := by simpa using h
    exact hh.of_append_right

lemma certificate_disjoint (bits : X → Finset E)
    (hb : ∀ x y, x ≠ y → Disjoint (bits x) (bits y))
    {U W : List X} (hd : List.Disjoint U W) :
    Disjoint (certificate bits U) (certificate bits W) := by
  apply Finset.disjoint_left.mpr
  intro e heU heW
  simp only [certificate, Finset.mem_biUnion, List.mem_toFinset] at heU heW
  obtain ⟨x,hx,hex⟩ := heU
  obtain ⟨y,hy,hey⟩ := heW
  have hxy : x ≠ y := fun h => hd hx (h ▸ hy)
  exact Finset.disjoint_left.mp (hb x y hxy) hex hey

lemma certificate_disjoint_bit (bits : X → Finset E)
    (hb : ∀ x y, x ≠ y → Disjoint (bits x) (bits y))
    {U : List X} {z : X} (hz : z ∉ U) :
    Disjoint (certificate bits U) (bits z) := by
  simpa [certificate] using certificate_disjoint bits hb (U := U) (W := [z]) (by
    intro x hx hxz
    have : x = z := by simpa using hxz
    exact hz (this ▸ hx))

/-- Deterministic extraction of the three disjoint certificates at the first
new grain. This is the missing combinatorial input for the BK recurrence. -/
theorem connection_succ_split (R : X → X → Prop) (bits : X → Finset E)
    (hb : ∀ x y, x ≠ y → Disjoint (bits x) (bits y))
    (old new : Set X) (n : ℕ) (a b : X) :
    connection R bits (old ∪ new) (n+1) a b ⊆
      fullConnection R bits old a b ∪ ⋃ z ∈ new,
        BK.disjointList [fullConnection R bits old a z,
          {ω : Set E | (bits z : Set E) ⊆ ω},
          connection R bits (old ∪ new) n z b] := by
  rintro ω (hab | ⟨L,hn,hR,hd,hL⟩)
  · exact Or.inl (Set.mem_iUnion.mpr ⟨0,Or.inl hab⟩)
  · rcases first_outside old L with hOld | ⟨U,z,W,hSplit,hU,hz⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨n+1,Or.inr
        ⟨L,hn,hR,hd,fun x hx => ⟨hOld x hx,(hL x hx).2⟩⟩⟩)
    · subst L
      have hzm : z ∈ old ∪ new := (hL z (by simp)).1
      have hznew : z ∈ new := hzm.resolve_left hz
      obtain ⟨hRU,hRW⟩ := chain_split hR
      obtain ⟨hdU,hdW,hzU,hzW,hUW⟩ := nodup_split hd
      have hwlen : W.length ≤ n := by simp only [List.length_append,List.length_cons] at hn; omega
      have hW : (certificate bits W : Set E) ∈
          connection R bits (old ∪ new) n z b :=
        Or.inr ⟨W,hwlen,hRW,hdW,fun x hx =>
          ⟨(hL x (by simp [hx])).1,bits_subset_certificate bits hx⟩⟩
      have hUcert : (certificate bits U : Set E) ∈ fullConnection R bits old a z :=
        Set.mem_iUnion.mpr ⟨U.length,Or.inr ⟨U,le_rfl,hRU,hdU,
          fun x hx => ⟨hU x hx,bits_subset_certificate bits hx⟩⟩⟩
      have hm : List.Forall₂ (fun (s : Finset E) (A : Set (Set E)) => (s : Set E) ∈ A)
          [certificate bits U,bits z,certificate bits W]
          [fullConnection R bits old a z,{ω : Set E | (bits z : Set E) ⊆ ω},
            connection R bits (old ∪ new) n z b] := by
        exact .cons hUcert (.cons Set.Subset.rfl (.cons hW .nil))
      have hdis : [certificate bits U,bits z,certificate bits W].Pairwise Disjoint := by
        apply List.pairwise_cons.mpr
        refine ⟨?_,List.pairwise_cons.mpr ⟨?_,by simp⟩⟩
        · intro t ht
          simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          rcases ht with rfl | rfl
          · exact certificate_disjoint_bit bits hb hzU
          · exact certificate_disjoint bits hb hUW
        · intro t ht
          have heq : t = certificate bits W := by simpa using ht
          subst t
          exact (certificate_disjoint_bit bits hb hzW).symm
      have hsub : (BK.witnessUnion [certificate bits U,bits z,certificate bits W] : Set E) ⊆ ω := by
        simp only [BK.witnessUnion,List.foldr_cons,List.foldr_nil,Finset.union_empty,
          Finset.coe_union,Set.union_subset_iff]
        exact ⟨certificate_subset bits (L := U) (fun x hx => (hL x (by simp [hx])).2),
          (hL z (by simp)).2,
          certificate_subset bits (L := W) (fun x hx => (hL x (by simp [hx])).2)⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨hznew,
        BK.event_contains_witnessUnion hm hdis hsub⟩⟩)

end D6.Zoo.Chain

/- This measurability ingredient is also reproduced from the same credited
OpenAI/math Association.lean source as the generic BK prefix. -/
namespace D6.Zoo.BK
open MeasureTheory Set
open scoped Classical
lemma measurableSet_finiteWitness [Countable E] (A : Set (Set E))
    (hA : IsUpperSet A) (hfA : FiniteWitness A) : MeasurableSet A := by
  let := Encodable.ofCountable E
  rw [witness_eq_union A hA hfA]
  apply MeasurableSet.iUnion
  intro n
  let s := edgeExhaustion (E := E) n
  have he : {ω : Set E | ω ∩ (s : Set E) ∈ A} =
      (fun ω => (Subtype.val ⁻¹' ω : Set (s : Set E))) ⁻¹'
        {η | Subtype.val '' η ∈ A} := by
    ext ω
    change ω ∩ (s : Set E) ∈ A ↔ Subtype.val '' (Subtype.val ⁻¹' ω : Set (s : Set E)) ∈ A
    have hi : Subtype.val '' (Subtype.val ⁻¹' ω : Set (s : Set E)) = ω ∩ (s : Set E) := by
      ext e
      simp [and_comm]
    rw [hi]
  change MeasurableSet {ω : Set E | ω ∩ (s : Set E) ∈ A}
  rw [he]
  exact MeasurableSet.preimage .of_discrete (measurable_set_restrict _)

lemma openBits_upper (s : Finset E) :
    IsUpperSet {ω : Set E | (s : Set E) ⊆ ω} :=
  fun _ _ h hω => hω.trans h

lemma openBits_finiteWitness (s : Finset E) :
    FiniteWitness {ω : Set E | (s : Set E) ⊆ ω} :=
  fun _ hω => ⟨s,hω,Set.Subset.rfl⟩

lemma measure_disjoint_three [Countable E] (p : unitInterval) (hp : (p : ℝ) ≤ 1/2)
    (A B C : Set (Set E))
    (huA : IsUpperSet A) (huB : IsUpperSet B) (huC : IsUpperSet C)
    (hfA : FiniteWitness A) (hfB : FiniteWitness B) (hfC : FiniteWitness C) :
    law p (disjointList [A,B,C]) ≤ law p A * law p B * law p C := by
  have hu : ∀ S ∈ [A,B,C], IsUpperSet S := by
    intro S hS
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hS
    rcases hS with rfl | rfl | rfl
    · exact huA
    · exact huB
    · exact huC
  have hf : ∀ S ∈ [A,B,C], FiniteWitness S := by
    intro S hS
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hS
    rcases hS with rfl | rfl | rfl
    · exact hfA
    · exact hfB
    · exact hfC
  have h := disjointList_probability p hp [A,B,C] hu hf
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h
  have h' := ENNReal.ofReal_le_ofReal h
  simp only [ENNReal.ofReal_mul (measureReal_nonneg),measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'
  simpa [mul_assoc] using h'

lemma measure_openBits (p : unitInterval) (s : Finset E) :
    law p {ω : Set E | (s : Set E) ⊆ ω} = ENNReal.ofReal ((p : ℝ)^s.card) := by
  rw [← probability_contains_finset]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
end D6.Zoo.BK

namespace D6.Zoo.Chain
open Set MeasureTheory
open scoped BigOperators
universe u v
variable {X : Type u} {E : Type v}
open scoped Classical

lemma measurable_connection [Countable E] (R : X → X → Prop) (bits : X → Finset E)
    (allowed : Set X) (n : ℕ) (a b : X) :
    MeasurableSet (connection R bits allowed n a b) :=
  BK.measurableSet_finiteWitness _ (connection_upper R bits allowed n a b)
    (connection_finiteWitness R bits allowed n a b)

lemma measurable_fullConnection [Countable E] (R : X → X → Prop) (bits : X → Finset E)
    (allowed : Set X) (a b : X) : MeasurableSet (fullConnection R bits allowed a b) :=
  MeasurableSet.iUnion (fun n => measurable_connection R bits allowed n a b)

/-- Probability version of the deterministic first-new-grain split. -/
theorem connection_succ_measure [Countable X] [Countable E]
    (p : unitInterval) (hp : (p : ℝ) ≤ 1/2)
    (R : X → X → Prop) (bits : X → Finset E)
    (hb : ∀ x y, x ≠ y → Disjoint (bits x) (bits y))
    (old new : Set X) (n : ℕ) (a b : X) :
    BK.law p (connection R bits (old ∪ new) (n+1) a b) ≤
      BK.law p (fullConnection R bits old a b) +
        ∑' z : new, BK.law p (fullConnection R bits old a z) *
          ENNReal.ofReal ((p : ℝ)^(bits z).card) *
            BK.law p (connection R bits (old ∪ new) n z b) := by
  have hm := measure_mono (μ := BK.law p) (connection_succ_split R bits hb old new n a b)
  have heq : (⋃ z ∈ new, BK.disjointList [fullConnection R bits old a z,
      {ω : Set E | (bits z : Set E) ⊆ ω},connection R bits (old ∪ new) n z b]) =
      ⋃ z : new, BK.disjointList [fullConnection R bits old a z,
      {ω : Set E | (bits z : Set E) ⊆ ω},connection R bits (old ∪ new) n z b] := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨z,hz,hw⟩; exact ⟨⟨z,hz⟩,hw⟩
    · rintro ⟨z,hw⟩; exact ⟨z,z.property,hw⟩
  rw [heq] at hm
  refine hm.trans ((measure_union_le _ _).trans (add_le_add le_rfl
    ((measure_iUnion_le _).trans ?_)))
  apply ENNReal.tsum_le_tsum
  intro z
  have hz := BK.measure_disjoint_three p hp
    (fullConnection R bits old a z) {ω : Set E | (bits z : Set E) ⊆ ω}
    (connection R bits (old ∪ new) n z b)
    (fullConnection_upper R bits old a z) (BK.openBits_upper _)
    (connection_upper R bits (old ∪ new) n z b)
    (fullConnection_finiteWitness R bits old a z) (BK.openBits_finiteWitness _)
    (connection_finiteWitness R bits (old ∪ new) n z b)
  rwa [BK.measure_openBits] at hz

end D6.Zoo.Chain


namespace D6.Zoo.Kernel
open scoped BigOperators ENNReal
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

noncomputable def bound (C ρ : ℝ≥0∞) : ℝ≥0∞ := ∑' n : ℕ, C * ρ^n

lemma bound_eq (C ρ : ℝ≥0∞) : bound C ρ = C + ρ * bound C ρ := by
  calc
    bound C ρ = C + ∑' n : ℕ, C * ρ^(n+1) := by
      simpa only [bound,pow_zero,mul_one] using
        (tsum_eq_zero_add' (f := fun n : ℕ => C * ρ^n) ENNReal.summable)
    _ = C + ρ * bound C ρ := by
      congr 1
      rw [bound,← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      rw [pow_succ']
      ac_rfl

lemma le_bound (C ρ : ℝ≥0∞) : C ≤ bound C ρ := by
  simpa [bound] using ENNReal.le_tsum (f := fun n : ℕ => C * ρ^n) 0

lemma bound_lt_top {C ρ : ℝ≥0∞} (hC : C < ∞) (hρ : ρ < 1) : bound C ρ < ∞ := by
  rw [bound,ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top hC ((tsum_geometric_lt_top).mpr hρ)

/-- A first-new-grain BK recurrence preserves a uniform finite row bound
whenever the total new-grain transition mass is less than one. -/
theorem row_bound (q : ℕ → X → Y → ℝ≥0∞) (σ : X → Y → ℝ≥0∞)
    (κ : X → Z → ℝ≥0∞) (seed : Z → X) (p C K : ℝ≥0∞)
    (h0 : ∀ a b, q 0 a b ≤ σ a b)
    (hstep : ∀ n a b, q (n+1) a b ≤ σ a b +
      ∑' z, κ a z * p * q n (seed z) b)
    (hσ : ∀ z, (∑' b, σ (seed z) b) ≤ C)
    (hκ : ∀ z, (∑' z', κ (seed z) z') ≤ K) :
    ∀ n z, (∑' b, q n (seed z) b) ≤ bound C (p*K) := by
  intro n
  induction n with
  | zero =>
    intro z
    exact (ENNReal.tsum_le_tsum (fun b => h0 (seed z) b)).trans
      ((hσ z).trans (le_bound C (p*K)))
  | succ n ih =>
    intro z
    calc
      (∑' b, q (n+1) (seed z) b) ≤
          ∑' b, (σ (seed z) b + ∑' z', κ (seed z) z' * p * q n (seed z') b) :=
        ENNReal.tsum_le_tsum (fun b => hstep n (seed z) b)
      _ = (∑' b, σ (seed z) b) +
          ∑' z', κ (seed z) z' * p * (∑' b, q n (seed z') b) := by
        rw [ENNReal.tsum_add,ENNReal.tsum_comm]
        simp only [ENNReal.tsum_mul_left]
      _ ≤ C + ∑' z', κ (seed z) z' * p * bound C (p*K) := by
        exact add_le_add (hσ z) (ENNReal.tsum_le_tsum (fun z' =>
          mul_le_mul' le_rfl (ih z')))
      _ = C + p * (∑' z', κ (seed z) z') * bound C (p*K) := by
        simp only [ENNReal.tsum_mul_right]
        ac_rfl
      _ ≤ C + (p*K) * bound C (p*K) :=
        add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl (hκ z)) le_rfl)
      _ = bound C (p*K) := (bound_eq C (p*K)).symm

/-- Increasing limits commute with the nonnegative row sum. -/
lemma tsum_iSup_nat (q : ℕ → Y → ℝ≥0∞) (hq : ∀ b, Monotone (fun n => q n b)) :
    (∑' b, ⨆ n, q n b) = ⨆ n, ∑' b, q n b := by
  classical
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  calc
    (⨆ s : Finset Y, ∑ b ∈ s, ⨆ n, q n b) =
      ⨆ s : Finset Y, ⨆ n, ∑ b ∈ s, q n b := by
        simp_rw [ENNReal.finsetSum_iSup_of_monotone hq]
    _ = ⨆ n, ⨆ s : Finset Y, ∑ b ∈ s, q n b := iSup_comm

/-- General seed-to-point susceptibility bound after adding one new grain type.
The old seed-to-new-grain row is allowed to differ from the new-to-new row K. -/
theorem full_row_bound (q : ℕ → X → Y → ℝ≥0∞) (σ : X → Y → ℝ≥0∞)
    (κ : X → Z → ℝ≥0∞) (seed : Z → X) (p C K : ℝ≥0∞)
    (h0 : ∀ a b, q 0 a b ≤ σ a b)
    (hstep : ∀ n a b, q (n+1) a b ≤ σ a b +
      ∑' z, κ a z * p * q n (seed z) b)
    (hσ : ∀ z, (∑' b, σ (seed z) b) ≤ C)
    (hκ : ∀ z, (∑' z', κ (seed z) z') ≤ K)
    (hmono : ∀ a b, Monotone (fun n => q n a b)) (a : X) :
    (∑' b, ⨆ n, q n a b) ≤
      (∑' b, σ a b) + p * (∑' z, κ a z) * bound C (p*K) := by
  rw [tsum_iSup_nat _ (hmono a)]
  apply iSup_le
  intro n
  cases n with
  | zero =>
    exact (ENNReal.tsum_le_tsum (h0 a)).trans (le_add_right le_rfl)
  | succ n =>
    calc
      (∑' b, q (n+1) a b) ≤
          ∑' b, (σ a b + ∑' z, κ a z * p * q n (seed z) b) :=
        ENNReal.tsum_le_tsum (hstep n a)
      _ = (∑' b, σ a b) + ∑' z, κ a z * p * (∑' b, q n (seed z) b) := by
        rw [ENNReal.tsum_add,ENNReal.tsum_comm]
        simp only [ENNReal.tsum_mul_left]
      _ ≤ (∑' b, σ a b) + ∑' z, κ a z * p * bound C (p*K) :=
        add_le_add le_rfl (ENNReal.tsum_le_tsum (fun z => mul_le_mul' le_rfl
          (row_bound q σ κ seed p C K h0 hstep hσ hκ n z)))
      _ = (∑' b, σ a b) + p * (∑' z, κ a z) * bound C (p*K) := by
        simp only [ENNReal.tsum_mul_right]
        ac_rfl

end D6.Zoo.Kernel

namespace D6.Zoo.Chain
open MeasureTheory Set
open scoped BigOperators ENNReal
universe u v w
variable {X : Type u} {E : Type v} {Y : Type w}
open scoped Classical

lemma connection_mono_length (R : X → X → Prop) (bits : X → Finset E)
    (allowed : Set X) (a b : X) : Monotone (fun n => connection R bits allowed n a b) := by
  intro n m hnm ω hω
  rcases hω with hab | ⟨L,hn,hR,hd,hL⟩
  · exact Or.inl hab
  · exact Or.inr ⟨L,hn.trans hnm,hR,hd,hL⟩

lemma zero_subset_full (R : X → X → Prop) (bits : X → Finset E)
    (allowed old : Set X) (a b : X) :
    connection R bits allowed 0 a b ⊆ fullConnection R bits old a b := by
  rintro ω (hab | ⟨L,hn,hR,hd,hL⟩)
  · exact Set.mem_iUnion.mpr ⟨0,Or.inl hab⟩
  · have hnil : L=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    subst L
    exact Set.mem_iUnion.mpr ⟨0,Or.inr ⟨[],le_rfl,hR,hd,by simp⟩⟩

lemma measure_full_eq_iSup (p : unitInterval) (R : X → X → Prop) (bits : X → Finset E)
    (allowed : Set X) (a b : X) :
    BK.law p (fullConnection R bits allowed a b) =
      ⨆ n, BK.law p (connection R bits allowed n a b) :=
  (connection_mono_length R bits allowed a b).directed_le.measure_iUnion

/-- Actual susceptibility estimate for independent finite-bit grains. The
three row assumptions are precisely the old seed kernel bounds later supplied
by translation invariance and the central-rod compression theorem. -/
theorem susceptibility_bound [Countable X] [Countable E]
    (p : unitInterval) (hp : (p : ℝ) ≤ 1/2)
    (R : X → X → Prop) (bits : X → Finset E)
    (hb : ∀ x y, x ≠ y → Disjoint (bits x) (bits y))
    (old new : Set X) (points : Y → X) (k : ℕ)
    (hk : ∀ z ∈ new, (bits z).card = k) (C K : ℝ≥0∞)
    (hσ : ∀ z : new, (∑' y, BK.law p (fullConnection R bits old z (points y))) ≤ C)
    (hκ : ∀ z : new, (∑' z' : new, BK.law p (fullConnection R bits old z z')) ≤ K)
    (a : X) :
    (∑' y, BK.law p (fullConnection R bits (old ∪ new) a (points y))) ≤
      (∑' y, BK.law p (fullConnection R bits old a (points y))) +
      ENNReal.ofReal ((p : ℝ)^k) *
        (∑' z : new, BK.law p (fullConnection R bits old a z)) *
          Kernel.bound C (ENNReal.ofReal ((p : ℝ)^k)*K) := by
  let q : ℕ → X → Y → ℝ≥0∞ := fun n a y =>
    BK.law p (connection R bits (old ∪ new) n a (points y))
  let σ : X → Y → ℝ≥0∞ := fun a y => BK.law p (fullConnection R bits old a (points y))
  let κ : X → new → ℝ≥0∞ := fun a z => BK.law p (fullConnection R bits old a z)
  have h0 : ∀ a y, q 0 a y ≤ σ a y := fun a y =>
    measure_mono (zero_subset_full R bits (old ∪ new) old a (points y))
  have hstep : ∀ n a y, q (n+1) a y ≤ σ a y +
      ∑' z : new, κ a z * ENNReal.ofReal ((p : ℝ)^k) * q n z y := by
    intro n a y
    have h := connection_succ_measure p hp R bits hb old new n a (points y)
    simpa only [q,σ,κ,hk _ (Subtype.property _)] using h
  have hm : ∀ a y, Monotone (fun n => q n a y) := fun a y n m hnm =>
    measure_mono (connection_mono_length R bits (old ∪ new) a (points y) hnm)
  have h := Kernel.full_row_bound q σ κ (fun z : new => (z : X))
    (ENNReal.ofReal ((p : ℝ)^k)) C K h0 hstep hσ hκ hm a
  simpa only [q,σ,κ,← measure_full_eq_iSup] using h

/-- Finiteness form of the one-type perturbation estimate. -/
theorem susceptibility_finite [Countable X] [Countable E]
    (p : unitInterval) (hp : (p : ℝ) ≤ 1/2)
    (R : X → X → Prop) (bits : X → Finset E)
    (hb : ∀ x y, x ≠ y → Disjoint (bits x) (bits y))
    (old new : Set X) (points : Y → X) (k : ℕ)
    (hk : ∀ z ∈ new, (bits z).card = k) (C K : ℝ≥0∞)
    (hσ : ∀ z : new, (∑' y, BK.law p (fullConnection R bits old z (points y))) ≤ C)
    (hκ : ∀ z : new, (∑' z' : new, BK.law p (fullConnection R bits old z z')) ≤ K)
    (hC : C < ∞) (hsub : ENNReal.ofReal ((p : ℝ)^k)*K < 1) (a : X)
    (hpoint : (∑' y, BK.law p (fullConnection R bits old a (points y))) < ∞)
    (hnew : (∑' z : new, BK.law p (fullConnection R bits old a z)) < ∞) :
    (∑' y, BK.law p (fullConnection R bits (old ∪ new) a (points y))) < ∞ := by
  apply lt_of_le_of_lt (susceptibility_bound p hp R bits hb old new points k hk C K hσ hκ a)
  apply ENNReal.add_lt_top.mpr
  refine ⟨hpoint,ENNReal.mul_lt_top ?_ (Kernel.bound_lt_top hC hsub)⟩
  exact ENNReal.mul_lt_top (ENNReal.ofReal_lt_top) hnew

end D6.Zoo.Chain


namespace D6.Zoo.Geometry
open scoped BigOperators Finset
open scoped Classical

abbrev H := FreeGroup Bool
abbrev V := H × Multiplicative ℤ

noncomputable def nextLetter (g : H) : Bool := !(g.toWord.headD (false,true)).1
noncomputable def child (g : H) (b : Bool) : H :=
  FreeGroup.mk ((nextLetter g,b) :: g.toWord)

lemma child_word (g : H) (b : Bool) :
    (child g b).toWord = (nextLetter g,b) :: g.toWord := by
  rw [child,FreeGroup.toWord_mk,FreeGroup.reduce.cons,FreeGroup.reduce_toWord]
  generalize hw : FreeGroup.toWord g = L
  cases L with
  | nil => rfl
  | cons x L =>
    simp only [nextLetter,hw,List.headD_cons]
    cases x.1 <;> simp

lemma child_injective : Function.Injective (fun p : H × Bool => child p.1 p.2) := by
  rintro ⟨g,b⟩ ⟨h,c⟩ he
  have hh := congrArg FreeGroup.toWord he
  rw [child_word,child_word] at hh
  have ht : g = h := FreeGroup.toWord_injective (List.cons.inj hh).2
  subst h
  have hb : b = c := congrArg Prod.snd (List.cons.inj hh).1
  cases hb
  rfl

lemma child_ne (g : H) (b : Bool) : child g b ≠ g := by
  intro he
  have hh := congrArg (fun x : H => x.toWord.length) he
  rw [child_word,List.length_cons] at hh
  omega

noncomputable def horizontal (l : Bool × Bool) : V := (FreeGroup.mk [l],1)
noncomputable def generators : Finset V :=
  Finset.univ.image horizontal ∪ {(1,Multiplicative.ofAdd 1)}

noncomputable def graph : SimpleGraph V :=
  SimpleGraph.fromRel (fun x y => ∃ s ∈ generators, s*x=y)

lemma graph_adj (x y : V) : graph.Adj x y ↔
    x ≠ y ∧ ((∃ s ∈ generators,s*x=y) ∨ (∃ s ∈ generators,s*y=x)) := by
  simp only [graph,SimpleGraph.fromRel_adj]

lemma adj_or_eq_of_step (s : V) (hs : s ∈ generators) (x : V) :
    graph.Adj x (s*x) ∨ x=s*x := by
  by_cases h : x=s*x
  · exact Or.inr h
  · exact Or.inl ((graph_adj _ _).mpr ⟨h,Or.inl ⟨s,hs,rfl⟩⟩)

lemma reachable_step (s : V) (hs : s ∈ generators) (x : V) :
    graph.Reachable x (s*x) := by
  rcases adj_or_eq_of_step s hs x with h | h
  · exact h.reachable
  · exact h ▸ SimpleGraph.Reachable.refl x

lemma child_mul (g : H) (b : Bool) : child g b = FreeGroup.mk [(nextLetter g,b)] * g := by
  change FreeGroup.mk ([(nextLetter g,b)] ++ g.toWord) = _
  rw [← FreeGroup.mul_mk,FreeGroup.mk_toWord]

noncomputable def productChild (p : V × Bool) : V := (child p.1.1 p.2,p.1.2)

lemma productChild_injective : Function.Injective productChild := by
  rintro ⟨⟨g,z⟩,b⟩ ⟨⟨h,t⟩,c⟩ he
  have hgc : (g,b)=(h,c) := child_injective (congrArg Prod.fst he)
  have hzt : z=t := congrArg Prod.snd he
  cases hgc
  cases hzt
  rfl

lemma productChild_adj (p : V × Bool) : graph.Adj p.1 (productChild p) := by
  apply (graph_adj _ _).mpr
  constructor
  · intro he
    exact child_ne p.1.1 p.2 (congrArg Prod.fst he).symm
  · left
    refine ⟨horizontal (nextLetter p.1.1,p.2),?_,?_⟩
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(nextLetter p.1.1,p.2),Finset.mem_univ _,rfl⟩
    · change (FreeGroup.mk [(nextLetter p.1.1,p.2)] * p.1.1,1*p.1.2) = _
      simpa only [productChild,one_mul] using congrArg (fun g => (g,p.1.2)) (child_mul p.1.1 p.2).symm

lemma local_finite (x : V) : (graph.neighborSet x).Finite := by
  have hf : (↑(generators.image (fun s => s*x) ∪ generators.image (fun s => s⁻¹*x)) : Set V).Finite :=
    Finset.finite_toSet _
  apply hf.subset
  intro y hy
  obtain ⟨hne,h | h⟩ := (graph_adj x y).mp hy
  · obtain ⟨s,hs,rfl⟩ := h
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s,hs,rfl⟩)
  · obtain ⟨s,hs,h⟩ := h
    have he : s⁻¹*x=y := by rw [← h,inv_mul_cancel_left]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s,hs,he⟩)

/-- Two injectively assigned neighbors at each vertex give positive exterior
vertex expansion. This argument also applies to the direct-product graph. -/
lemma exterior_expansion (A : Finset V) :
    (A.card : ℝ) ≤ (Nat.card {v : V // v ∉ A ∧ ∃ u ∈ A, graph.Adj u v} : ℝ) := by
  let B : Finset V := (A ×ˢ (Finset.univ : Finset Bool)).image productChild
  have hcard : B.card = 2*A.card := by
    dsimp only [B]
    rw [Finset.card_image_of_injective _ productChild_injective,Finset.card_product]
    simp [Nat.mul_comm]
  have hsub : ∀ x ∈ B \ A, x ∉ A ∧ ∃ u ∈ A,graph.Adj u x := by
    intro x hx
    obtain ⟨hxB,hxA⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨⟨u,b⟩,hu,rfl⟩ := Finset.mem_image.mp hxB
    exact ⟨hxA,u,(Finset.mem_product.mp hu).1,productChild_adj (u,b)⟩
  have hf : {v : V | v ∉ A ∧ ∃ u ∈ A,graph.Adj u v}.Finite := by
    apply Set.Finite.subset (A.finite_toSet.biUnion (fun u _ => local_finite u))
    intro v hv
    obtain ⟨u,hu,ha⟩ := hv.2
    exact Set.mem_iUnion.mpr ⟨u,Set.mem_iUnion.mpr ⟨hu,ha⟩⟩
  letI : Fintype {v : V // v ∉ A ∧ ∃ u ∈ A,graph.Adj u v} := hf.fintype
  have hi : (B \ A).card ≤ Nat.card {v : V // v ∉ A ∧ ∃ u ∈ A,graph.Adj u v} := by
    rw [Nat.card_eq_fintype_card]
    simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_coe_finset] using Fintype.card_le_of_injective
      (fun x : (↑(B \ A) : Set V) => (⟨x,hsub x x.property⟩ :
        {v : V // v ∉ A ∧ ∃ u ∈ A,graph.Adj u v}))
      (fun x y h => Subtype.ext (congrArg (fun t : {v : V // v ∉ A ∧ ∃ u ∈ A,graph.Adj u v} => t.val) h))
  have hh : A.card ≤ (B \ A).card := by
    have hle : B.card ≤ A.card + (B \ A).card := by
      calc
        B.card ≤ (A ∪ (B \ A)).card := Finset.card_le_card (by intro v hv; by_cases h:v∈A <;> simp [h,hv])
        _ ≤ A.card + (B \ A).card := Finset.card_union_le _ _
    omega
  exact_mod_cast hh.trans hi

lemma graph_adj_right (g x y : V) : graph.Adj (x*g) (y*g) ↔ graph.Adj x y := by
  rw [graph_adj,graph_adj]
  constructor
  · rintro ⟨hne,h | h⟩
    · obtain ⟨s,hs,he⟩ := h
      exact ⟨(fun heq => hne (congrArg (fun t => t*g) heq)),Or.inl ⟨s,hs,mul_right_cancel (by simpa [mul_assoc] using he)⟩⟩
    · obtain ⟨s,hs,he⟩ := h
      exact ⟨(fun heq => hne (congrArg (fun t => t*g) heq)),Or.inr ⟨s,hs,mul_right_cancel (by simpa [mul_assoc] using he)⟩⟩
  · rintro ⟨hne,h | h⟩
    · obtain ⟨s,hs,he⟩ := h
      exact ⟨(fun heq => hne (mul_right_cancel heq)),Or.inl ⟨s,hs,by simp [← mul_assoc,he]⟩⟩
    · obtain ⟨s,hs,he⟩ := h
      exact ⟨(fun heq => hne (mul_right_cancel heq)),Or.inr ⟨s,hs,by simp [← mul_assoc,he]⟩⟩

end D6.Zoo.Geometry

namespace D6.Zoo.BK
open MeasureTheory ProbabilityTheory Set
universe u
variable {E : Type u}
open scoped Classical

lemma measurable_equiv_image (e : E ≃ E) : Measurable (fun ω : Set E => e '' ω) := by
  have heq : (fun ω : Set E => e '' ω) = (fun ω : Set E => {i | e.symm i ∈ ω}) := by
    funext ω
    ext i
    simp
  rw [heq]
  exact measurable_setOfPred.comp (measurable_pi_lambda _ (fun i =>
    (measurable_pi_apply (e.symm i)).comp MeasurableEquiv.setOfPred.symm.measurable))

/-- The fair-bit model is invariant under arbitrary relabelings of its bits. -/
lemma law_map_equiv_image (p : unitInterval) (e : E ≃ E) :
    (law p).map (fun ω : Set E => e '' ω) = law p := by
  rw [law,setBernoulli_eq_map,Measure.map_map (measurable_equiv_image e) measurable_setOfPred]
  have he : (fun ω : Set E => e '' ω) ∘ (fun f : E → Prop => {i | f i}) =
      (fun f : E → Prop => {i | f i}) ∘ (MeasurableEquiv.piCongrLeft (fun _ : E => Prop) e) := by
    funext f
    ext i
    simp [MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft_apply]
  rw [he,← Measure.map_map measurable_setOfPred (by fun_prop)]
  congr 1
  simpa only [Set.mem_univ] using Measure.infinitePi_map_piCongrLeft
    (fun _ : E => unitInterval.toNNReal p • Measure.dirac True +
      unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac False) e

end D6.Zoo.BK

namespace D6.Zoo.Chain
open Set MeasureTheory Filter
open scoped BigOperators ENNReal
universe u v
variable {X : Type u} {E : Type v}
open scoped Classical

noncomputable def recordEvent (R : X → X → Prop) (bits : X → Finset E)
    (allowed : Set X) (kind : X → ℕ) (a : X) (j : ℕ) : Set (Set E) :=
  ⋃ z : {z : X // z ∈ allowed ∧ kind z=j},
    BK.DisjointOccurrence
      (fullConnection R bits {x | x ∈ allowed ∧ kind x<j} a z)
      {ω : Set E | (bits z : Set E) ⊆ ω}

/-- Every path to an activated grain of high type has a record grain whose
prefix uses strictly earlier types. Only a finite simple chain is needed. -/
theorem exists_record_of_reach (R : X → X → Prop) (bits : X → Finset E)
    (hb : ∀ x y, x ≠ y → Disjoint (bits x) (bits y))
    (allowed : Set X) (kind : X → ℕ) (a b : X) {ω : Set E} (N : ℕ)
    (hbA : b ∈ allowed) (hbω : (bits b : Set E) ⊆ ω)
    (hreach : ω ∈ fullConnection R bits allowed a b) (hN : N ≤ kind b) :
    ∃ j, N ≤ j ∧ ω ∈ recordEvent R bits allowed kind a j := by
  obtain ⟨n,hab | ⟨L,hlen,hchain,hnod,hL⟩⟩ := Set.mem_iUnion.mp hreach
  · subst b
    refine ⟨kind a,hN,Set.mem_iUnion.mpr ⟨⟨a,hbA,rfl⟩,?_⟩⟩
    refine ⟨∅,bits a,by simp,hbω,by simp,?_,Set.Subset.rfl⟩
    exact Set.mem_iUnion.mpr ⟨0,Or.inl rfl⟩
  · let T := L ++ [b]
    have hT : ∀ x ∈ T, x ∈ allowed ∧ (bits x : Set E) ⊆ ω := by
      intro x hx
      simp only [T,List.mem_append,List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hL x hx
      · exact ⟨hbA,hbω⟩
    rcases first_outside {x : X | kind x<N} T with hOld | ⟨U,z,W,hSplit,hU,hz⟩
    · have hh : kind b<N := hOld b (by simp [T])
      omega
    · have hzN : N ≤ kind z := Nat.le_of_not_gt hz
      have hzm : z ∈ T := by rw [hSplit]; simp
      have hzA : z ∈ allowed := (hT z hzm).1
      have hUin : ∀ x ∈ U, x ∈ T := by intro x hx; rw [hSplit]; simp [hx]
      have hchain' : ((a::U) ++ z::W).IsChain R := by
        have he : a::T = (a::U) ++ z::W := by rw [hSplit]; simp
        rw [← he]
        exact hchain
      have hnod' : ((a::U) ++ z::W).Nodup := by
        have he : a::T = (a::U) ++ z::W := by rw [hSplit]; simp
        rw [← he]
        exact hnod
      have hpre : (a::U ++ [z]).IsChain R := (List.isChain_split.mp hchain').1
      have hpreD : (a::U ++ [z]).Nodup := by
        apply List.Nodup.sublist _ hnod'
        exact List.Sublist.append (List.Sublist.refl _) (by simp)
      have hzU : z ∉ U := by
        have hh : (U ++ z::W).Nodup := (List.nodup_cons.mp hnod').2
        intro hzu
        exact (List.nodup_append.mp hh).2.2 z hzu z (by simp) rfl
      have hprefix : (certificate bits U : Set E) ∈
          fullConnection R bits {x | x ∈ allowed ∧ kind x<kind z} a z := by
        apply Set.mem_iUnion.mpr
        refine ⟨U.length,Or.inr ⟨U,le_rfl,hpre,hpreD,?_⟩⟩
        intro x hx
        exact ⟨⟨(hT x (hUin x hx)).1,(hU x hx).trans_le hzN⟩,
          bits_subset_certificate bits hx⟩
      refine ⟨kind z,hzN,Set.mem_iUnion.mpr ⟨⟨z,hzA,rfl⟩,?_⟩⟩
      exact ⟨certificate bits U,bits z,certificate_subset bits
        (fun x hx => (hT x (hUin x hx)).2),(hT z hzm).2,
        certificate_disjoint_bit bits hb hzU,hprefix,Set.Subset.rfl⟩

/-- Summable record probabilities force bounded types among all reached
activated grains, almost surely. -/
theorem ae_bounded_reached_types [Countable E]
    (p : unitInterval) (R : X → X → Prop) (bits : X → Finset E)
    (hb : ∀ x y, x ≠ y → Disjoint (bits x) (bits y))
    (allowed : Set X) (kind : X → ℕ) (a : X)
    (hrecord : (∑' j, BK.law p (recordEvent R bits allowed kind a j)) ≠ ∞) :
    ∀ᵐ ω ∂BK.law p, ∃ N, ∀ b ∈ allowed, (bits b : Set E) ⊆ ω →
      ω ∈ fullConnection R bits allowed a b → kind b<N := by
  filter_upwards [MeasureTheory.ae_eventually_notMem hrecord] with ω hω
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hω
  refine ⟨N,?_⟩
  intro b hbA hbω hreach
  by_contra h
  obtain ⟨j,hj,hrec⟩ := exists_record_of_reach R bits hb allowed kind a b N hbA hbω hreach
    (Nat.le_of_not_gt h)
  exact hN j hj hrec

end D6.Zoo.Chain

namespace D6.Zoo.Chain
open Set MeasureTheory
universe u v
variable {X : Type u} {E : Type v}
open scoped Classical

lemma connection_map (R : X → X → Prop) (bits : X → Finset E)
    (allowed allowed' : Set X) (f : X ≃ X) (e : E ≃ E)
    (hR : ∀ x y, R x y → R (f x) (f y))
    (hA : ∀ x ∈ allowed, f x ∈ allowed')
    (hbits : ∀ x, (bits (f x) : Set E) = e '' (bits x : Set E))
    (n : ℕ) (a b : X) {ω : Set E} (hω : ω ∈ connection R bits allowed n a b) :
    e '' ω ∈ connection R bits allowed' n (f a) (f b) := by
  rcases hω with hab | ⟨L,hlen,hchain,hnod,hL⟩
  · exact Or.inl (congrArg f hab)
  · refine Or.inr ⟨L.map f,by simpa using hlen,?_,?_,?_⟩
    · simpa only [List.map_cons,List.map_append,List.map_singleton,List.map_nil] using
        List.isChain_map_of_isChain f hR hchain
    · simpa only [List.map_cons,List.map_append,List.map_singleton,List.map_nil] using
        List.Nodup.map f.injective hnod
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      refine ⟨hA y (hL y hy).1,?_⟩
      rw [hbits]
      exact Set.image_mono (hL y hy).2

lemma connection_measure_map_le [Countable E] (p : unitInterval)
    (R : X → X → Prop) (bits : X → Finset E)
    (allowed allowed' : Set X) (f : X ≃ X) (e : E ≃ E)
    (hR : ∀ x y, R x y → R (f x) (f y))
    (hA : ∀ x ∈ allowed, f x ∈ allowed')
    (hbits : ∀ x, (bits (f x) : Set E) = e '' (bits x : Set E))
    (n : ℕ) (a b : X) :
    BK.law p (connection R bits allowed n a b) ≤
      BK.law p (connection R bits allowed' n (f a) (f b)) := by
  calc
    BK.law p (connection R bits allowed n a b) ≤
      BK.law p ((fun ω : Set E => e '' ω) ⁻¹'
        connection R bits allowed' n (f a) (f b)) :=
      measure_mono (fun ω hω => connection_map R bits allowed allowed' f e hR hA hbits n a b hω)
    _ = BK.law p (connection R bits allowed' n (f a) (f b)) := by
      rw [← Measure.map_apply (BK.measurable_equiv_image e)
        (measurable_connection R bits allowed' n (f a) (f b)),BK.law_map_equiv_image]

lemma fullConnection_measure_invariant [Countable E] (p : unitInterval)
    (R : X → X → Prop) (bits : X → Finset E) (allowed : Set X)
    (f : X ≃ X) (e : E ≃ E)
    (hR : ∀ x y, R (f x) (f y) ↔ R x y)
    (hA : ∀ x, f x ∈ allowed ↔ x ∈ allowed)
    (hbits : ∀ x, (bits (f x) : Set E) = e '' (bits x : Set E)) (a b : X) :
    BK.law p (fullConnection R bits allowed (f a) (f b)) =
      BK.law p (fullConnection R bits allowed a b) := by
  have hbi : ∀ x, (bits (f.symm x) : Set E) = e.symm '' (bits x : Set E) := by
    intro x
    have hh := hbits (f.symm x)
    simp only [Equiv.apply_symm_apply] at hh
    rw [hh]
    simp
  have hRi : ∀ x y, R x y → R (f.symm x) (f.symm y) := by
    intro x y hxy
    exact (hR (f.symm x) (f.symm y)).mp (by simpa using hxy)
  have hAi : ∀ x ∈ allowed, f.symm x ∈ allowed := by
    intro x hx
    exact (hA (f.symm x)).mp (by simpa using hx)
  simp only [measure_full_eq_iSup]
  apply le_antisymm
  · apply iSup_mono
    intro n
    simpa only [Equiv.symm_apply_apply] using
      (connection_measure_map_le p R bits allowed allowed f.symm e.symm hRi hAi hbi n (f a) (f b))
  · exact iSup_mono (fun n => connection_measure_map_le p R bits allowed allowed f e
      (fun x y hxy => (hR x y).mpr hxy) (fun x hx => (hA x).mpr hx) hbits n a b)

end D6.Zoo.Chain

/-! Own central-interval compression argument for the proposed zoo counterexample.
This is an analytic ingredient, not a percolation or target theorem. -/


namespace D6.Zoo.Compression

open scoped BigOperators
open Filter Topology

universe u
variable {H : Type u}
open scoped Classical

def shift (d : ℤ) : H × ℤ ≃ H × ℤ where
  toFun x := (x.1, x.2 + d)
  invFun x := (x.1, x.2 - d)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

noncomputable def pairSum (f : H × ℤ → ℝ) (R : ℕ) (x : H × ℤ) : ℝ :=
  ∑ a ∈ Finset.range R, ∑ b ∈ Finset.range R, f (x.1, x.2 + b - a)

noncomputable def envelope (f : H × ℤ → ℝ) (R : ℕ) (x : H × ℤ) : ℝ :=
  min 1 (pairSum f R x)

lemma shift_summable {f : H × ℤ → ℝ} (hf : Summable f) (a b : ℕ) :
    Summable (fun x : H × ℤ => f (x.1, x.2 + b - a)) := by
  have h := hf.comp_injective (shift (H := H) ((b : ℤ) - a)).injective
  simpa [Function.comp_def, shift, add_sub_assoc] using h

lemma shift_tsum (f : H × ℤ → ℝ) (a b : ℕ) :
    (∑' x : H × ℤ, f (x.1, x.2 + b - a)) = ∑' x, f x := by
  simpa [shift, add_sub_assoc] using
    (shift (H := H) ((b : ℤ) - a)).tsum_eq f

lemma pairSum_summable {f : H × ℤ → ℝ} (hf : Summable f) (R : ℕ) :
    Summable (pairSum f R) := by
  exact summable_sum fun a _ => summable_sum fun b _ => shift_summable hf a b

lemma pairSum_tsum {f : H × ℤ → ℝ} (hf : Summable f) (R : ℕ) :
    (∑' x, pairSum f R x) = (R : ℝ) ^ 2 * ∑' x, f x := by
  unfold pairSum
  rw [Summable.tsum_finsetSum
    (fun a _ => summable_sum fun b _ => shift_summable hf a b)]
  have he (a : ℕ) :
      (∑' x : H × ℤ, ∑ b ∈ Finset.range R, f (x.1, x.2 + b - a)) =
        ∑ b ∈ Finset.range R, ∑' x : H × ℤ, f (x.1, x.2 + b - a) :=
    Summable.tsum_finsetSum (fun b _ => shift_summable hf a b)
  simp_rw [he, shift_tsum]
  simp [pow_two, mul_assoc]

lemma pairSum_nonneg {f : H × ℤ → ℝ} (hf : ∀ x, 0 ≤ f x) (R : ℕ) (x : H × ℤ) :
    0 ≤ pairSum f R x := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _

lemma envelope_nonneg {f : H × ℤ → ℝ} (hf : ∀ x, 0 ≤ f x) (R : ℕ) (x : H × ℤ) :
    0 ≤ envelope f R x := le_min zero_le_one (pairSum_nonneg hf R x)

lemma envelope_summable {f : H × ℤ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hs : Summable f) (R : ℕ) : Summable (envelope f R) :=
  Summable.of_nonneg_of_le (envelope_nonneg hf R)
    (fun _ => min_le_right _ _) (pairSum_summable hs R)

noncomputable def cover (F : Finset (H × ℤ)) (R : ℕ) : Finset (H × ℤ) := by
  classical
  exact F.biUnion fun p =>
    (Finset.Icc (p.2 - R) (p.2 + R)).image fun z => (p.1,z)

lemma cover_card (F : Finset (H × ℤ)) (R : ℕ) :
    (cover F R).card ≤ F.card * (2 * R + 1) := by
  classical
  unfold cover
  apply Finset.card_biUnion_le_card_mul
  intro p hp
  apply Finset.card_image_le.trans
  simp only [Int.card_Icc]
  omega

lemma point_in_cover (F : Finset (H × ℤ)) (R : ℕ) (x : H × ℤ)
    (a b : ℕ) (ha : a ∈ Finset.range R) (hb : b ∈ Finset.range R)
    (hx : (x.1, x.2 + b - a) ∈ F) : x ∈ cover F R := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨(x.1, x.2 + b - a), hx, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨x.2, ?_, by simp⟩
  simp only [Finset.mem_Icc, Finset.mem_range] at *
  constructor <;> omega

noncomputable def tail (f : H × ℤ → ℝ) (F : Finset (H × ℤ)) (x : H × ℤ) : ℝ := by
  classical
  exact if x ∈ F then 0 else f x

lemma tail_nonneg {f : H × ℤ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (F : Finset (H × ℤ)) (x : H × ℤ) : 0 ≤ tail f F x := by
  classical
  by_cases hx : x ∈ F
  · simp [tail,hx]
  · simpa [tail,hx] using hf x

lemma tail_summable {f : H × ℤ → ℝ} (hs : Summable f) (F : Finset (H × ℤ)) :
    Summable (tail f F) := by
  classical
  have he : tail f F = ({x | x ∉ F} : Set (H × ℤ)).indicator f := by
    funext x
    by_cases hx : x ∈ F <;> simp [tail, Set.indicator, hx]
  rw [he]
  exact hs.indicator _

lemma tail_tsum (f : H × ℤ → ℝ) (F : Finset (H × ℤ)) :
    (∑' x, tail f F x) = ∑' x : {x // x ∉ F}, f x := by
  classical
  calc
    (∑' x, tail f F x) = ∑' x, ({x | x ∉ F} : Set (H × ℤ)).indicator f x := by
      apply tsum_congr
      intro x
      by_cases hx : x ∈ F <;> simp [tail, Set.indicator, hx]
    _ = ∑' x : {x // x ∉ F}, f x := (tsum_subtype ({x : H × ℤ | x ∉ F}) f).symm

lemma envelope_le_cover_add_tail {f : H × ℤ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (F : Finset (H × ℤ)) (R : ℕ) (x : H × ℤ) :
    envelope f R x ≤ (if x ∈ cover F R then 1 else 0) + pairSum (tail f F) R x := by
  classical
  by_cases hx : x ∈ cover F R
  · simp only [if_pos hx]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (pairSum_nonneg (tail_nonneg hf F) R x))
  · have he : pairSum f R x = pairSum (tail f F) R x := by
      unfold pairSum
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      have hh : (x.1, x.2 + b - a) ∉ F := fun h => hx (point_in_cover F R x a b ha hb h)
      simp [tail, hh]
    simp only [if_neg hx, zero_add]
    exact (min_le_right _ _).trans_eq he

lemma envelope_tsum_bound {f : H × ℤ → ℝ} (hf : ∀ x, 0 ≤ f x) (hs : Summable f)
    (F : Finset (H × ℤ)) (R : ℕ) :
    (∑' x, envelope f R x) ≤
      (F.card : ℝ) * (2 * R + 1) + (R : ℝ) ^ 2 * ∑' x : {x // x ∉ F}, f x := by
  classical
  let h : H × ℤ → ℝ := fun x => if x ∈ cover F R then 1 else 0
  have hh : Summable h := summable_of_ne_finset_zero (s := cover F R)
    (by intro x hx; simp [h,hx])
  have hht : (∑' x, h x) = ((cover F R).card : ℝ) := by
    rw [tsum_eq_sum (s := cover F R) (by intro x hx; simp [h,hx])]
    simp [h]
  have ht := pairSum_summable (tail_summable hs F) R
  have hle := Summable.tsum_le_tsum (envelope_le_cover_add_tail hf F R)
    (envelope_summable hf hs R) (hh.add ht)
  rw [hh.tsum_add ht, hht, pairSum_tsum (tail_summable hs F), tail_tsum] at hle
  have hc : ((cover F R).card : ℝ) ≤ (F.card : ℝ) * (2 * R + 1) := by
    exact_mod_cast cover_card F R
  linarith

/-- Long central intervals compress every summable nonnegative kernel:
the total probability envelope is subquadratic in their length. -/
theorem envelope_subquadratic {f : H × ℤ → ℝ} (hf : ∀ x, 0 ≤ f x) (hs : Summable f) :
    Tendsto (fun R : ℕ => (∑' x, envelope f R x) / (R : ℝ) ^ 2)
      atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have he : 0 < ε / 2 := by positivity
  obtain ⟨F,hF⟩ := ((tendsto_tsum_compl_atTop_zero f).eventually (gt_mem_nhds he)).exists
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (6 * (F.card : ℝ) / ε))
  refine ⟨N, fun R hRN => ?_⟩
  have hNR : (N : ℝ) ≤ R := by exact_mod_cast hRN
  have hR1 : (1 : ℝ) < R := lt_of_le_of_lt (le_max_left _ _) hN |>.trans_le hNR
  have hR : 0 < (R : ℝ) := by linarith
  have hR2 : 0 < (R : ℝ) ^ 2 := sq_pos_of_pos hR
  have hsize : 6 * (F.card : ℝ) < ε * R := by
    have hd : 6 * (F.card : ℝ) / ε < R :=
      (lt_of_le_of_lt (le_max_right _ _) hN).trans_le hNR
    have hh := (div_lt_iff₀ hε).mp hd
    nlinarith
  have hK := envelope_tsum_bound hf hs F R
  have hA : (F.card : ℝ) * (2 * R + 1) ≤ 3 * F.card * R := by
    have hc : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
    nlinarith
  have hB : 3 * (F.card : ℝ) * R < (ε / 2) * (R : ℝ) ^ 2 := by
    have hh := mul_lt_mul_of_pos_right hsize hR
    nlinarith
  have hC : (R : ℝ) ^ 2 * (∑' x : {x // x ∉ F}, f x) < (ε / 2) * (R : ℝ) ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_left hF hR2]
  have hnonneg : 0 ≤ (∑' x, envelope f R x) / (R : ℝ) ^ 2 :=
    div_nonneg (tsum_nonneg (envelope_nonneg hf R)) (sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  apply (div_lt_iff₀ hR2).mpr
  nlinarith


end D6.Zoo.Compression

namespace D6.Zoo.Seed
open Set MeasureTheory
open scoped BigOperators ENNReal
universe u v
variable {W : Type u} {E : Type v}
open scoped Classical

/-- The contact graph of finite grains, including direct adjacency. -/
def touch (near : W → W → Prop) (A B : Finset W) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B,near a b

lemma touch_symm {near : W → W → Prop} (hs : Symmetric near)
    {A B : Finset W} (h : touch near A B) : touch near B A := by
  obtain ⟨a,ha,b,hb,hab⟩ := h
  exact ⟨b,hb,a,ha,hs hab⟩

lemma left_point {near : W → W → Prop} {A B : Finset W} {L : List (Finset W)}
    (hc : (A::L++[B]).IsChain (touch near)) :
    ∃ a ∈ A, (({a} : Finset W)::L++[B]).IsChain (touch near) := by
  cases L with
  | nil =>
    have hh : touch near A B := List.isChain_pair.mp hc
    obtain ⟨a,ha,b,hb,hab⟩ := hh
    refine ⟨a,ha,List.isChain_pair.mpr ?_⟩
    exact ⟨a,by simp,b,hb,hab⟩
  | cons C L =>
    obtain ⟨a,ha,c,hc',hac⟩ := hc.rel
    refine ⟨a,ha,List.isChain_cons_cons.mpr ⟨?_,hc.tail⟩⟩
    exact ⟨a,by simp,c,hc',hac⟩

lemma chain_reverse {near : W → W → Prop} (hs : Symmetric near)
    {A B : Finset W} {L : List (Finset W)}
    (hc : (A::L++[B]).IsChain (touch near)) :
    (B::L.reverse++[A]).IsChain (touch near) := by
  have hh := List.isChain_reverse.mpr (hc.imp (fun _ _ h => touch_symm hs h))
  simpa only [List.reverse_cons,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.append_assoc,List.reverse_nil,List.nil_append,List.cons_append] using hh

lemma chain_points {near : W → W → Prop} (hs : Symmetric near)
    {A B : Finset W} {L : List (Finset W)}
    (hc : (A::L++[B]).IsChain (touch near)) :
    ∃ a ∈ A, ∃ b ∈ B, (({a} : Finset W)::L++[({b} : Finset W)]).IsChain (touch near) := by
  obtain ⟨a,ha,hca⟩ := left_point hc
  obtain ⟨b,hb,hcb⟩ := left_point (chain_reverse hs hca)
  exact ⟨a,ha,b,hb,by simpa only [List.reverse_reverse] using chain_reverse hs hcb⟩

/-- A connection between two seeds contains a point-to-point connection.
Non-singleton allowed grains prevent a point seed from duplicating an interior
node; this will hold because every chosen rod has length at least two. -/
theorem full_subset_points (near : W → W → Prop) (hs : Symmetric near)
    (bits : Finset W → Finset E) (allowed : Set (Finset W))
    (hlarge : ∀ S ∈ allowed, S.card ≠ 1) (A B : Finset W) (hA : A.Nonempty) :
    Chain.fullConnection (touch near) bits allowed A B ⊆
      ⋃ a ∈ A, ⋃ b ∈ B, Chain.fullConnection (touch near) bits allowed {a} {b} := by
  intro ω hω
  obtain ⟨n,hab | ⟨L,hlen,hchain,hnod,hL⟩⟩ := Set.mem_iUnion.mp hω
  · subst B
    obtain ⟨a,ha⟩ := hA
    exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,Set.mem_iUnion.mpr ⟨a,
      Set.mem_iUnion.mpr ⟨ha,Set.mem_iUnion.mpr ⟨0,Or.inl rfl⟩⟩⟩⟩⟩
  · obtain ⟨a,ha,b,hb,hpoints⟩ := chain_points hs hchain
    refine Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,Set.mem_iUnion.mpr ⟨b,
      Set.mem_iUnion.mpr ⟨hb,?_⟩⟩⟩⟩
    by_cases hab : a=b
    · subst b
      exact Set.mem_iUnion.mpr ⟨0,Or.inl rfl⟩
    · have hsing : ∀ w : W, ({w} : Finset W) ∉ L := by
        intro w hw
        exact hlarge {w} (hL {w} hw).1 (by simp)
      have hndL : L.Nodup := (List.nodup_cons.mp hnod).2.of_append_left
      have hnd : (({a} : Finset W)::L++[({b} : Finset W)]).Nodup := by
        simp only [List.cons_append]
        rw [List.nodup_cons]
        refine ⟨?_,List.nodup_append.mpr ⟨hndL,by simp,?_⟩⟩
        · simp only [List.mem_append,List.mem_singleton,not_or]
          exact ⟨hsing a,fun he => hab (Finset.singleton_injective he)⟩
        · intro S hS T hT
          have he : T=({b} : Finset W) := by simpa using hT
          subst T
          intro he
          exact hsing b (he ▸ hS)
      exact Set.mem_iUnion.mpr ⟨n,Or.inr ⟨L,hlen,hpoints,hnd,hL⟩⟩

/-- Finite seed union bound for the actual independent-grain connection law. -/
theorem seed_measure_le [Countable E] (p : unitInterval)
    (near : W → W → Prop) (hs : Symmetric near)
    (bits : Finset W → Finset E) (allowed : Set (Finset W))
    (hlarge : ∀ S ∈ allowed, S.card ≠ 1) (A B : Finset W) (hA : A.Nonempty) :
    BK.law p (Chain.fullConnection (touch near) bits allowed A B) ≤
      ∑ a ∈ A, ∑ b ∈ B, BK.law p (Chain.fullConnection (touch near) bits allowed {a} {b}) := by
  calc
    BK.law p (Chain.fullConnection (touch near) bits allowed A B) ≤
      BK.law p (⋃ a ∈ A, ⋃ b ∈ B,Chain.fullConnection (touch near) bits allowed {a} {b}) :=
      measure_mono (full_subset_points near hs bits allowed hlarge A B hA)
    _ ≤ ∑ a ∈ A, BK.law p (⋃ b ∈ B,Chain.fullConnection (touch near) bits allowed {a} {b}) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ a ∈ A, ∑ b ∈ B, BK.law p (Chain.fullConnection (touch near) bits allowed {a} {b}) :=
      Finset.sum_le_sum (fun a ha => measure_biUnion_finset_le _ _)

end D6.Zoo.Seed

namespace D6.Zoo.Regular
open scoped BigOperators ENNReal NNReal
universe u
variable (K : Type u) [Group K]
open scoped Classical

noncomputable def group : Subgroup (Equiv.Perm K) where
  carrier := {f | ∃ a : K, f=Equiv.mulRight a}
  one_mem' := ⟨1,by ext x; simp⟩
  mul_mem' := by
    rintro f g ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨b*a,by ext x; simp [mul_assoc]⟩
  inv_mem' := by
    rintro f ⟨a,rfl⟩
    exact ⟨a⁻¹,by ext x; simp⟩

lemma mem_group (a : K) : Equiv.mulRight a ∈ group K := ⟨a,rfl⟩

lemma transitive (x y : K) : ∃ g : group K, g.val x=y := by
  refine ⟨⟨Equiv.mulRight (x⁻¹*y),mem_group K _⟩,?_⟩
  simp

/-- The mass transport identity for the regular action is an explicit
inversion/reindexing identity; no Haar-measure library is needed. -/
theorem unimodular (f : K → K → ℝ≥0)
    (hf : ∀ (g : group K) (x y : K),f (g.val x) (g.val y)=f x y) (x : K) :
    (∑' y, (f y x : ℝ≥0∞)) = ∑' y, (f x y : ℝ≥0∞) := by
  let e : K ≃ K :=
    { toFun := fun y => x*y⁻¹*x
      invFun := fun y => x*y⁻¹*x
      left_inv := by intro y; simp [mul_assoc]
      right_inv := by intro y; simp [mul_assoc] }
  calc
    (∑' y, (f y x : ℝ≥0∞)) = ∑' y, (f x (e y) : ℝ≥0∞) := by
      apply tsum_congr
      intro y
      have h := hf ⟨Equiv.mulRight (y⁻¹*x),mem_group K _⟩ y x
      simp only [Equiv.coe_mulRight] at h
      change (f y x : ℝ≥0∞) = (f x (x*y⁻¹*x) : ℝ≥0∞)
      simpa only [mul_inv_cancel_left,mul_assoc] using congrArg (fun t : ℝ≥0 => (t : ℝ≥0∞)) h.symm
    _ = ∑' y, (f x y : ℝ≥0∞) := e.tsum_eq (fun y : K => (f x y : ℝ≥0∞))

end D6.Zoo.Regular

namespace D6.Zoo.Geometry
open scoped BigOperators
open scoped Classical

lemma horizontal_mem (l : Bool × Bool) : horizontal l ∈ generators := by
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩

lemma horizontal_reachable (z : Multiplicative ℤ) (g : H) :
    graph.Reachable (1,z) (g,z) := by
  obtain ⟨L,rfl⟩ := Quot.exists_rep g
  induction L with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons l L ih =>
    have ht := reachable_step (horizontal l) (horizontal_mem l) (FreeGroup.mk L,z)
    have he : horizontal l * (FreeGroup.mk L,z) = (FreeGroup.mk (l::L),z) := by
      change (FreeGroup.mk [l] * FreeGroup.mk L,1*z) = _
      simp only [FreeGroup.mul_mk,List.singleton_append,one_mul]
    exact ih.trans (he ▸ ht)

lemma vertical_mem : (1,Multiplicative.ofAdd 1) ∈ generators := by simp [generators]

lemma vertical_reachable (z : ℤ) : graph.Reachable (1,1) (1,Multiplicative.ofAdd z) := by
  induction z using Int.induction_on with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    have h := reachable_step (1,Multiplicative.ofAdd 1) vertical_mem
      (1,Multiplicative.ofAdd (n : ℤ))
    apply ih.trans
    convert h using 1 <;> simp [Int.natCast_succ,add_comm,mul_comm]
  | pred n ih =>
    have h := reachable_step (1,Multiplicative.ofAdd 1) vertical_mem
      (1,Multiplicative.ofAdd (-(n : ℤ)-1))
    apply ih.trans
    convert h.symm using 1 <;> simp [Int.natCast_succ,neg_add_rev,sub_eq_add_neg,add_comm,add_left_comm]

lemma connected : graph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨(1,1),?_⟩
  rintro ⟨g,z⟩
  exact (vertical_reachable z.toAdd).trans (horizontal_reachable z g)

lemma action_adj (g : D6.Zoo.Regular.group V) (x y : V) :
    graph.Adj (g.val x) (g.val y) ↔ graph.Adj x y := by
  obtain ⟨a,ha⟩ := g.property
  rw [ha]
  exact graph_adj_right a x y

end D6.Zoo.Geometry

namespace D6.Zoo.Rate
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable def value (p : ℝ≥0) : ℝ≥0 := Real.toNNReal (-Real.log (1-(p:ℝ)))

lemma log_bounds (p : ℝ) (hp : 0 ≤ p) (hhalf : p ≤ 1/2) :
    p ≤ -Real.log (1-p) ∧ -Real.log (1-p) ≤ 2*p := by
  have hd : 0<1-p := by linarith
  have hlo := Real.log_le_sub_one_of_pos hd
  have hlo' : p ≤ -Real.log (1-p) := by linarith
  have hnon : 0 ≤ -Real.log (1-p) := hp.trans hlo'
  have hhi := Real.one_sub_inv_le_log_of_pos hd
  have hh := mul_le_mul_of_nonneg_left hhi hd.le
  have hinv : (1-p)*(1-p)⁻¹=1 := mul_inv_cancel₀ hd.ne'
  constructor
  · exact hlo'
  · nlinarith

lemma coe_value (p : ℝ≥0) (hp : p ≤ 1/2) :
    (value p : ℝ) = -Real.log (1-(p:ℝ)) := by
  have hh : (p:ℝ) ≤ 1/2 := by exact_mod_cast hp
  exact Real.coe_toNNReal _ (le_trans p.coe_nonneg (log_bounds p p.coe_nonneg hh).1)

lemma value_bounds (p : ℝ≥0) (hp : p ≤ 1/2) : p ≤ value p ∧ value p ≤ 2*p := by
  have hh : (p:ℝ) ≤ 1/2 := by exact_mod_cast hp
  have h := log_bounds p p.coe_nonneg hh
  constructor
  · exact_mod_cast (show (p:ℝ) ≤ (value p:ℝ) by rw [coe_value p hp]; exact h.1)
  · exact_mod_cast (show (value p:ℝ) ≤ 2*(p:ℝ) by rw [coe_value p hp]; exact h.2)

lemma exp_neg_value (p : ℝ≥0) (hp : p ≤ 1/2) :
    Real.exp (-(value p:ℝ)) = 1-(p:ℝ) := by
  rw [coe_value p hp,neg_neg,Real.exp_log]
  have hh : (p:ℝ) ≤ 1/2 := by exact_mod_cast hp
  linarith

/-- Exact activation probability, so no stochastic-domination loss is needed
when passing from finite fair-bit certificates to the Poisson law. -/
theorem activation_real (p : ℝ≥0) (hp : p ≤ 1/2) :
    (poissonMeasure (value p)).real {n : ℕ | 0<n} = p := by
  have he : {n : ℕ | 0<n} = ({0} : Set ℕ)ᶜ := by ext n; simp; omega
  rw [he,measureReal_compl (by measurability),poissonMeasure_real_singleton]
  simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one,exp_neg_value p hp]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one]
  ring

end D6.Zoo.Rate

namespace D6.Zoo.BK
open MeasureTheory
open scoped ENNReal
universe u
variable {E : Type u}
lemma measure_disjoint_pair [Countable E] (p : unitInterval) (hp : (p:ℝ) ≤ 1/2)
    (A B : Set (Set E)) (huA : IsUpperSet A) (huB : IsUpperSet B)
    (hfA : FiniteWitness A) (hfB : FiniteWitness B) :
    law p (DisjointOccurrence A B) ≤ law p A * law p B := by
  have h := bk_finiteWitness_half p hp A B huA huB hfA hfB
  have h' := ENNReal.ofReal_le_ofReal h
  simpa only [measureReal_def,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] using h'

end D6.Zoo.BK

namespace D6.Zoo.Chain
open MeasureTheory
open scoped BigOperators ENNReal
universe u v
variable {X : Type u} {E : Type v}
open scoped Classical

theorem record_measure_le [Countable X] [Countable E]
    (p : unitInterval) (hp : (p:ℝ) ≤ 1/2) (R : X → X → Prop)
    (bits : X → Finset E) (allowed : Set X) (kind : X → ℕ) (a : X) (j k : ℕ)
    (hk : ∀ z ∈ allowed,kind z=j → (bits z).card=k) :
    BK.law p (recordEvent R bits allowed kind a j) ≤ ENNReal.ofReal ((p:ℝ)^k) *
      ∑' z : {z : X // z ∈ allowed ∧ kind z=j},
        BK.law p (fullConnection R bits {x | x ∈ allowed ∧ kind x<j} a z) := by
  unfold recordEvent
  calc
    BK.law p (⋃ z : {z : X // z ∈ allowed ∧ kind z=j},BK.DisjointOccurrence
      (fullConnection R bits {x | x ∈ allowed ∧ kind x<j} a z)
      {ω : Set E | (bits z : Set E) ⊆ ω}) ≤
      ∑' z : {z : X // z ∈ allowed ∧ kind z=j}, BK.law p (fullConnection R bits
        {x | x ∈ allowed ∧ kind x<j} a z) * ENNReal.ofReal ((p:ℝ)^k) := by
      apply (measure_iUnion_le _).trans
      apply ENNReal.tsum_le_tsum
      intro z
      have h := BK.measure_disjoint_pair p hp
        (fullConnection R bits {x | x ∈ allowed ∧ kind x<j} a z)
        {ω : Set E | (bits z : Set E) ⊆ ω}
        (fullConnection_upper R bits {x | x ∈ allowed ∧ kind x<j} a z)
        (BK.openBits_upper (bits z))
        (fullConnection_finiteWitness R bits {x | x ∈ allowed ∧ kind x<j} a z)
        (BK.openBits_finiteWitness (bits z))
      rwa [BK.measure_openBits,hk z z.property.1 z.property.2] at h
    _ = _ := by rw [ENNReal.tsum_mul_right,mul_comm]

end D6.Zoo.Chain

namespace D6.Zoo.Geometry
open scoped BigOperators
open scoped Classical

noncomputable def rodPoint (x : V) (n : ℕ) : V :=
  (x.1,Multiplicative.ofAdd (x.2.toAdd+n))

noncomputable def rod (x : V) (R : ℕ) : Finset V :=
  (Finset.range R).image (rodPoint x)

lemma rodPoint_injective (x : V) : Function.Injective (rodPoint x) := by
  intro n m he
  have hh := congrArg (fun p : V => p.2.toAdd) he
  change x.2.toAdd+(n:ℤ)=x.2.toAdd+(m:ℤ) at hh
  omega

lemma rod_card (x : V) (R : ℕ) : (rod x R).card=R := by
  rw [rod,Finset.card_image_of_injective _ (rodPoint_injective x),Finset.card_range]

lemma rod_mem (x y : V) (R : ℕ) : y ∈ rod x R ↔
    y.1=x.1 ∧ x.2.toAdd≤y.2.toAdd ∧ y.2.toAdd<x.2.toAdd+R := by
  constructor
  · intro hy
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hy
    have hnR : n<R := Finset.mem_range.mp hn
    change x.1=x.1 ∧ x.2.toAdd≤x.2.toAdd+(n:ℤ) ∧
      x.2.toAdd+(n:ℤ)<x.2.toAdd+R
    exact ⟨rfl,by omega,by omega⟩
  · rintro ⟨hh,hle,hlt⟩
    let n : ℕ := (y.2.toAdd-x.2.toAdd).toNat
    have hn : (n:ℤ)=y.2.toAdd-x.2.toAdd := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    apply Finset.mem_image.mpr
    refine ⟨n,Finset.mem_range.mpr (by omega),?_⟩
    apply Prod.ext
    · exact hh.symm
    · apply Multiplicative.toAdd.injective
      change x.2.toAdd+(n:ℤ)=y.2.toAdd
      omega

lemma root_mem_rod (x : V) {R : ℕ} (hR : 0<R) : x ∈ rod x R := by
  rw [rod_mem]
  exact ⟨rfl,le_rfl,by omega⟩

lemma rod_injective {x y : V} {R S : ℕ} (hR : 0<R) (hS : 0<S)
    (he : rod x R=rod y S) : x=y ∧ R=S := by
  have hcard := congrArg Finset.card he
  rw [rod_card,rod_card] at hcard
  have hx := root_mem_rod x hR
  have hy := root_mem_rod y hS
  rw [he,rod_mem] at hx
  rw [← he,rod_mem] at hy
  refine ⟨Prod.ext hx.1 (Multiplicative.toAdd.injective (le_antisymm hy.2.1 hx.2.1)),hcard⟩

lemma rodPoint_right (x g : V) (n : ℕ) : rodPoint (x*g) n = rodPoint x n*g := by
  apply Prod.ext
  · rfl
  · apply Multiplicative.toAdd.injective
    change x.2.toAdd+g.2.toAdd+(n:ℤ)=(x.2.toAdd+(n:ℤ))+g.2.toAdd
    omega

lemma rod_right (x g : V) (R : ℕ) :
    (rod x R).map (Equiv.mulRight g).toEmbedding = rod (x*g) R := by
  rw [Finset.map_eq_image,rod,rod,Finset.image_image]
  apply Finset.image_congr
  intro n hn
  exact (rodPoint_right x g n).symm

lemma rodPoint_zero (x : V) : rodPoint x 0=x := by
  apply Prod.ext
  · rfl
  · simp [rodPoint]

lemma rodPoint_adj (x : V) (n : ℕ) : graph.Adj (rodPoint x n) (rodPoint x (n+1)) := by
  apply (graph_adj _ _).mpr
  refine ⟨?_,Or.inl ⟨(1,Multiplicative.ofAdd 1),vertical_mem,?_⟩⟩
  · intro he
    have hh := congrArg (fun p : V => p.2.toAdd) he
    change x.2.toAdd+(n:ℤ)=x.2.toAdd+((n+1:ℕ):ℤ) at hh
    omega
  · apply Prod.ext
    · simp [rodPoint]
    · apply Multiplicative.toAdd.injective
      change 1+(x.2.toAdd+(n:ℤ))=x.2.toAdd+((n+1:ℕ):ℤ)
      omega

/-- Each rod is a finite connected rooted lattice animal in the actual graph. -/
lemma rod_connected (x : V) {R : ℕ} (hR : 0<R) :
    (graph.induce (rod x R : Set V)).Connected := by
  let root : (rod x R : Set V) := ⟨x,root_mem_rod x hR⟩
  have hmem : ∀ n<R,rodPoint x n ∈ rod x R := by
    intro n hn
    exact Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr hn,rfl⟩
  have hreach : ∀ n (hn : n<R),
      (graph.induce (rod x R : Set V)).Reachable root ⟨rodPoint x n,hmem n hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      have he : (⟨rodPoint x 0,hmem 0 hn⟩ : (rod x R : Set V)) = root :=
        Subtype.ext (rodPoint_zero x)
      rw [he]
    | succ n ih =>
      intro hn
      have hn' : n<R := by omega
      exact (ih hn').trans (SimpleGraph.Adj.reachable (rodPoint_adj x n))
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨root,?_⟩
  intro y
  obtain ⟨n,hn,he⟩ := Finset.mem_image.mp y.property
  have hn' : n<R := Finset.mem_range.mp hn
  have hey : y=(⟨rodPoint x n,hmem n hn'⟩ : (rod x R : Set V)) := Subtype.ext he.symm
  rw [hey]
  exact hreach n hn'

end D6.Zoo.Geometry

namespace D6.Zoo.Model
open MeasureTheory Set
open scoped BigOperators Finset NNReal ENNReal
open scoped Classical
abbrev V := Geometry.V
abbrev E := Finset V × ℕ
instance : Countable V := Function.Injective.countable
  (f := fun p : V => (p.1.toWord,p.2.toAdd)) (by
    intro x y h
    exact Prod.ext (FreeGroup.toWord_injective (congrArg (fun p : List (Bool × Bool) × ℤ => p.1) h))
      (Multiplicative.toAdd.injective (congrArg (fun p : List (Bool × Bool) × ℤ => p.2) h)))

noncomputable def bitCount (A : Finset V) : ℕ := 2*Nat.log2 A.card
noncomputable def bits (A : Finset V) : Finset E :=
  {A} ×ˢ Finset.range (bitCount A)

lemma bits_card (A : Finset V) : (bits A).card=bitCount A := by simp [bits]

lemma bits_mem (A : Finset V) (t : E) : t ∈ bits A ↔ t.1=A ∧ t.2<bitCount A := by
  rcases t with ⟨B,n⟩
  simp [bits,eq_comm,and_comm]

lemma bits_disjoint (A B : Finset V) (h : A≠B) : Disjoint (bits A) (bits B) := by
  apply Finset.disjoint_left.mpr
  intro t htA htB
  exact h (((bits_mem A t).mp htA).1.symm.trans ((bits_mem B t).mp htB).1)

noncomputable def animalEquiv (g : V) : Finset V ≃ Finset V := (Equiv.mulRight g).finsetCongr
noncomputable def bitEquiv (g : V) : E ≃ E :=
  Equiv.prodCongr (animalEquiv g) (Equiv.refl ℕ)

lemma animalEquiv_apply (g : V) (A : Finset V) :
    animalEquiv g A = A.map (Equiv.mulRight g).toEmbedding := rfl

lemma animalEquiv_card (g : V) (A : Finset V) : (animalEquiv g A).card=A.card := by
  rw [animalEquiv_apply,Finset.card_map]

lemma bitCount_map (g : V) (A : Finset V) : bitCount (animalEquiv g A)=bitCount A := by
  simp only [bitCount,animalEquiv_card]

lemma bits_map (g : V) (A : Finset V) :
    (bits (animalEquiv g A) : Set E) = bitEquiv g '' (bits A : Set E) := by
  ext t
  constructor
  · intro ht
    obtain ⟨hA,hn⟩ := (bits_mem (animalEquiv g A) t).mp ht
    have hn' : t.2<bitCount A := by simpa only [bitCount_map] using hn
    refine ⟨(A,t.2),(bits_mem A _).mpr ⟨rfl,hn'⟩,?_⟩
    apply Prod.ext
    · exact hA.symm
    · rfl
  · rintro ⟨⟨B,n⟩,ht,rfl⟩
    obtain ⟨hBA,hn⟩ := (bits_mem A (B,n)).mp ht
    change B=A at hBA
    subst B
    apply (bits_mem (animalEquiv g A) _).mpr
    refine ⟨rfl,?_⟩
    change n<bitCount (animalEquiv g A)
    simpa only [bitCount_map] using hn

noncomputable def near (x y : V) : Prop := x=y ∨ Geometry.graph.Adj x y
lemma near_symm : Symmetric near := by
  intro x y h
  exact h.elim (fun he => Or.inl he.symm) (fun ha => Or.inr ha.symm)

noncomputable def contact : Finset V → Finset V → Prop := Seed.touch near

lemma near_right (g x y : V) : near (x*g) (y*g) ↔ near x y := by
  unfold near
  exact or_congr (mul_right_cancel_iff) (Geometry.graph_adj_right g x y)

lemma contact_map (g : V) (A B : Finset V) :
    contact (animalEquiv g A) (animalEquiv g B) ↔ contact A B := by
  constructor
  · rintro ⟨a,ha,b,hb,hab⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    exact ⟨x,hx,y,hy,(near_right g x y).mp hab⟩
  · rintro ⟨a,ha,b,hb,hab⟩
    refine ⟨a*g,Finset.mem_map.mpr ⟨a,ha,rfl⟩,b*g,Finset.mem_map.mpr ⟨b,hb,rfl⟩,?_⟩
    exact (near_right g a b).mpr hab

noncomputable def allowed (lengths : Set ℕ) : Set (Finset V) :=
  {A | ∃ R ∈ lengths,∃ x : V,A=Geometry.rod x R}

lemma animalEquiv_rod (g x : V) (R : ℕ) :
    animalEquiv g (Geometry.rod x R)=Geometry.rod (x*g) R := Geometry.rod_right x g R

lemma allowed_map (lengths : Set ℕ) (g : V) (A : Finset V) :
    animalEquiv g A ∈ allowed lengths ↔ A ∈ allowed lengths := by
  constructor
  · rintro ⟨R,hR,x,he⟩
    refine ⟨R,hR,x*g⁻¹,?_⟩
    apply (animalEquiv g).injective
    rw [he,animalEquiv_rod]
    simp [mul_assoc]
  · rintro ⟨R,hR,x,rfl⟩
    exact ⟨R,hR,x*g,animalEquiv_rod g x R⟩

noncomputable def half : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
noncomputable def sigma (lengths : Set ℕ) (A B : Finset V) : ℝ≥0∞ :=
  BK.law half (Chain.fullConnection contact bits (allowed lengths) A B)
noncomputable def pointSigma (lengths : Set ℕ) (x y : V) : ℝ≥0∞ := sigma lengths {x} {y}
noncomputable def chi (lengths : Set ℕ) : ℝ≥0∞ := ∑' y,pointSigma lengths 1 y

lemma sigma_map (lengths : Set ℕ) (g : V) (A B : Finset V) :
    sigma lengths (animalEquiv g A) (animalEquiv g B)=sigma lengths A B :=
  Chain.fullConnection_measure_invariant half contact bits (allowed lengths) (animalEquiv g)
    (bitEquiv g) (contact_map g) (allowed_map lengths g) (bits_map g) A B

lemma pointSigma_right (lengths : Set ℕ) (g x y : V) :
    pointSigma lengths (x*g) (y*g)=pointSigma lengths x y := by
  simpa [pointSigma,animalEquiv_apply] using sigma_map lengths g {x} {y}

lemma pointSigma_displacement (lengths : Set ℕ) (x y : V) :
    pointSigma lengths x y=pointSigma lengths 1 (y*x⁻¹) := by
  simpa using (pointSigma_right lengths x⁻¹ x y).symm

lemma pointSigma_tsum (lengths : Set ℕ) (x : V) : (∑' y,pointSigma lengths x y)=chi lengths := by
  calc
    (∑' y,pointSigma lengths x y) = ∑' y,pointSigma lengths 1 (y*x⁻¹) :=
      tsum_congr (fun y => pointSigma_displacement lengths x y)
    _ = chi lengths := (Equiv.mulRight x⁻¹).tsum_eq (fun y : V => pointSigma lengths 1 y)

lemma allowed_large (lengths : Set ℕ) (hl : ∀ R ∈ lengths,2≤R) :
    ∀ A ∈ allowed lengths,A.card≠1 := by
  rintro A ⟨R,hR,x,rfl⟩
  rw [Geometry.rod_card]
  have h := hl R hR
  omega

lemma sigma_le_points (lengths : Set ℕ) (hl : ∀ R ∈ lengths,2≤R)
    (A B : Finset V) (hA : A.Nonempty) :
    sigma lengths A B ≤ ∑ a ∈ A,∑ b ∈ B,pointSigma lengths a b :=
  Seed.seed_measure_le half near near_symm bits (allowed lengths) (allowed_large lengths hl) A B hA

/-- The first of the two elementary old-kernel row bounds needed by the
one-type perturbation lemma. -/
lemma seed_point_row (lengths : Set ℕ) (hl : ∀ R ∈ lengths,2≤R)
    (A : Finset V) (hA : A.Nonempty) :
    (∑' y, sigma lengths A {y}) ≤ A.card*chi lengths := by
  calc
    (∑' y,sigma lengths A {y}) ≤ ∑' y,∑ a ∈ A,pointSigma lengths a y := by
      apply ENNReal.tsum_le_tsum
      intro y
      simpa using sigma_le_points lengths hl A {y} hA
    _ = ∑ a ∈ A,∑' y,pointSigma lengths a y := Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ = A.card*chi lengths := by simp [pointSigma_tsum]

end D6.Zoo.Model

namespace D6.Zoo.Lacunary
open scoped BigOperators NNReal ENNReal

noncomputable def activation (m : ℕ) : ℝ≥0 := (1/4)^m
noncomputable def rate (m : ℕ) : ℝ≥0 := Rate.value (activation m)
def length (m : ℕ) : ℕ := 2^m

lemma activation_half {m : ℕ} (hm : 1≤m) : activation m≤1/2 := by
  have h : (1/4:ℝ≥0)^m ≤ (1/4:ℝ≥0)^1 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num [← NNReal.coe_le_coe]) hm
  exact h.trans (by norm_num [← NNReal.coe_le_coe])

lemma rate_pos {m : ℕ} (hm : 1≤m) : 0<rate m := by
  have hp : 0<activation m := pow_pos (by norm_num) _
  exact hp.trans_le (Rate.value_bounds _ (activation_half hm)).1

lemma rate_le {m : ℕ} (hm : 1≤m) : rate m≤2*(1/4:ℝ≥0)^m :=
  (Rate.value_bounds _ (activation_half hm)).2

lemma second_activation (m : ℕ) : (length m : ℝ≥0)^2*activation m=1 := by
  change ((2^m:ℕ):ℝ≥0)^2*(1/4:ℝ≥0)^m=1
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,Nat.mul_comm m 2,pow_mul,← mul_pow]
  norm_num

lemma second_rate {m : ℕ} (hm : 1≤m) : 1≤(length m : ℝ≥0)^2*rate m := by
  rw [← second_activation m]
  exact mul_le_mul' le_rfl (Rate.value_bounds _ (activation_half hm)).1

lemma total_finite (m : ℕ → ℕ) (hm : ∀ j,j+1≤m j) :
    (∑' j,(rate (m j):ℝ≥0∞))<∞ := by
  have hb : ∀ j,(rate (m j):ℝ≥0∞) ≤ ((2*(1/4:ℝ≥0)^j : ℝ≥0):ℝ≥0∞) := by
    intro j
    apply ENNReal.coe_le_coe.mpr
    exact (rate_le (le_trans (by omega : 1≤j+1) (hm j))).trans
      (mul_le_mul' le_rfl (pow_le_pow_of_le_one (by positivity)
        (by norm_num [← NNReal.coe_le_coe]) (by have h:=hm j; omega)))
  have hg : Summable (fun j : ℕ => (2:ℝ≥0)*(1/4:ℝ≥0)^j) :=
    (NNReal.summable_geometric (by norm_num [← NNReal.coe_lt_coe] : (1/4:ℝ≥0)<1)).mul_left 2
  exact lt_of_le_of_lt (ENNReal.tsum_le_tsum hb)
    (lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mpr hg))

lemma second_total (m : ℕ → ℕ) (hm : ∀ j,j+1≤m j) :
    (∑' j,(length (m j):ℝ≥0∞)^2*(rate (m j):ℝ≥0∞))=∞ := by
  apply top_unique
  have hh : (∑' j : ℕ,(1:ℝ≥0∞)) ≤
      ∑' j,(length (m j):ℝ≥0∞)^2*(rate (m j):ℝ≥0∞) := by
    apply ENNReal.tsum_le_tsum
    intro j
    exact_mod_cast second_rate (le_trans (by omega : 1≤j+1) (hm j))
  simpa using hh

noncomputable def total (m : ℕ → ℕ) : ℝ≥0 := (∑' j,(rate (m j):ℝ≥0∞)).toNNReal
noncomputable def weight (m : ℕ → ℕ) (j : ℕ) : ℝ≥0 := rate (m j)/total m

lemma coe_total (m : ℕ → ℕ) (hm : ∀ j,j+1≤m j) :
    (total m : ℝ≥0∞)=∑' j,(rate (m j):ℝ≥0∞) :=
  ENNReal.coe_toNNReal (total_finite m hm).ne

lemma total_ne_zero (m : ℕ → ℕ) (hm : ∀ j,j+1≤m j) : total m≠0 := by
  intro h
  have hp : 0<(rate (m 0):ℝ≥0∞) := by exact_mod_cast rate_pos (hm 0)
  have hh := hp.trans_le (ENNReal.le_tsum (f := fun j => (rate (m j):ℝ≥0∞)) 0)
  rw [← coe_total m hm,h] at hh
  simp at hh

lemma weights_normalized (m : ℕ → ℕ) (hm : ∀ j,j+1≤m j) :
    (∑' j,(weight m j:ℝ≥0∞))=1 := by
  simp only [weight]
  simp_rw [ENNReal.coe_div (total_ne_zero m hm)]
  simp only [div_eq_mul_inv,ENNReal.tsum_mul_right]
  rw [← coe_total m hm]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast total_ne_zero m hm) ENNReal.coe_ne_top

lemma weights_second_infinite (m : ℕ → ℕ) (hm : ∀ j,j+1≤m j) :
    (∑' j,(length (m j):ℝ≥0∞)^2*(weight m j:ℝ≥0∞))=∞ := by
  simp only [weight]
  simp_rw [ENNReal.coe_div (total_ne_zero m hm)]
  simp only [div_eq_mul_inv,← mul_assoc,ENNReal.tsum_mul_right]
  rw [second_total m hm]
  exact ENNReal.top_mul (by simp)

end D6.Zoo.Lacunary

namespace D6.Zoo.Seed
open MeasureTheory Set
open scoped BigOperators
universe u v
variable {W : Type u} {E : Type v}
open scoped Classical
lemma seed_real_le [Countable E] (p : unitInterval)
    (near : W → W → Prop) (hs : Symmetric near)
    (bits : Finset W → Finset E) (allowed : Set (Finset W))
    (hlarge : ∀ S ∈ allowed,S.card≠1) (A B : Finset W) (hA : A.Nonempty) :
    (BK.law p).real (Chain.fullConnection (touch near) bits allowed A B) ≤
      ∑ a ∈ A,∑ b ∈ B,(BK.law p).real (Chain.fullConnection (touch near) bits allowed {a} {b}) := by
  calc
    (BK.law p).real (Chain.fullConnection (touch near) bits allowed A B) ≤
      (BK.law p).real (⋃ a ∈ A,⋃ b ∈ B,Chain.fullConnection (touch near) bits allowed {a} {b}) :=
      measureReal_mono (full_subset_points near hs bits allowed hlarge A B hA) (measure_ne_top _ _)
    _ ≤ ∑ a ∈ A,(BK.law p).real (⋃ b ∈ B,Chain.fullConnection (touch near) bits allowed {a} {b}) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun a ha => measureReal_biUnion_finset_le _ _)
end D6.Zoo.Seed

namespace D6.Zoo.Model
open MeasureTheory Set Filter Topology
open scoped BigOperators NNReal ENNReal
open scoped Classical

noncomputable def coordinate : V ≃ Geometry.H × ℤ :=
  Equiv.prodCongr (Equiv.refl Geometry.H) Multiplicative.toAdd
noncomputable def kernel (lengths : Set ℕ) (q : Geometry.H × ℤ) : ℝ :=
  (pointSigma lengths 1 (q.1,Multiplicative.ofAdd q.2)).toReal
noncomputable def overlapMass (lengths : Set ℕ) (R : ℕ) : ℝ :=
  ∑' q,Compression.envelope (kernel lengths) R q

lemma kernel_nonneg (lengths : Set ℕ) : ∀ q,0≤kernel lengths q := fun _ => ENNReal.toReal_nonneg
lemma kernel_summable (lengths : Set ℕ) (hχ : chi lengths<∞) : Summable (kernel lengths) := by
  have hh := (coordinate.symm.summable_iff).mpr (ENNReal.summable_toReal hχ.ne)
  change Summable (fun q : Geometry.H × ℤ =>
    (pointSigma lengths 1 (q.1,Multiplicative.ofAdd q.2)).toReal)
  simpa [coordinate,Equiv.prodCongr_symm,Function.comp_def,Prod.map] using hh

lemma overlap_subquadratic (lengths : Set ℕ) (hχ : chi lengths<∞) :
    Tendsto (fun R : ℕ => overlapMass lengths R/(R:ℝ)^2) atTop (𝓝 0) :=
  Compression.envelope_subquadratic (kernel_nonneg lengths) (kernel_summable lengths hχ)

lemma sigma_ne_top (lengths : Set ℕ) (A B : Finset V) : sigma lengths A B≠∞ := measure_ne_top _ _

lemma sigma_real_le_points (lengths : Set ℕ) (hl : ∀ R ∈ lengths,2≤R)
    (A B : Finset V) (hA : A.Nonempty) :
    (sigma lengths A B).toReal ≤∑ a ∈ A,∑ b ∈ B,(pointSigma lengths a b).toReal :=
  Seed.seed_real_le half near near_symm bits (allowed lengths) (allowed_large lengths hl) A B hA

lemma rod_displacement (g : V) (a b : ℕ) :
    Geometry.rodPoint g b*(Geometry.rodPoint 1 a)⁻¹ =
      (g.1,Multiplicative.ofAdd (g.2.toAdd+(b:ℤ)-(a:ℤ))) := by
  apply Prod.ext
  · simp [Geometry.rodPoint]
  · apply Multiplicative.toAdd.injective
    change g.2.toAdd+(b:ℤ)+(-(0+(a:ℤ)))=g.2.toAdd+(b:ℤ)-(a:ℤ)
    omega

/-- The geometric union bound is exactly the already-checked central-rod
compression envelope, for the actual connection probabilities. -/
theorem rod_overlap_bound (lengths : Set ℕ) (hl : ∀ R ∈ lengths,2≤R)
    (R : ℕ) (hR : 0<R) (g : V) :
    (sigma lengths (Geometry.rod 1 R) (Geometry.rod g R)).toReal ≤
      Compression.envelope (kernel lengths) R (coordinate g) := by
  have hp := sigma_real_le_points lengths hl (Geometry.rod 1 R) (Geometry.rod g R)
    ⟨1,Geometry.root_mem_rod 1 hR⟩
  have he : (∑ a ∈ Geometry.rod 1 R,∑ b ∈ Geometry.rod g R,(pointSigma lengths a b).toReal) =
      Compression.pairSum (kernel lengths) R (coordinate g) := by
    rw [Geometry.rod,Finset.sum_image (fun a ha b hb he => Geometry.rodPoint_injective 1 he)]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Geometry.rod,Finset.sum_image (fun a ha b hb he => Geometry.rodPoint_injective g he)]
    apply Finset.sum_congr rfl
    intro b hb
    rw [pointSigma_displacement,rod_displacement]
    rfl
  rw [he] at hp
  apply le_min _ hp
  exact measureReal_le_one (μ := BK.law half)

lemma rodPoint_mul (x : V) (n : ℕ) :
    Geometry.rodPoint x n=x*(1,Multiplicative.ofAdd (n:ℤ)) := by
  apply Prod.ext
  · simp [Geometry.rodPoint]
  · rfl

lemma point_rod_row (lengths : Set ℕ) (hl : ∀ R ∈ lengths,2≤R)
    (o : V) (R : ℕ) :
    (∑' x,sigma lengths {o} (Geometry.rod x R)) ≤ R*chi lengths := by
  calc
    (∑' x,sigma lengths {o} (Geometry.rod x R)) ≤
      ∑' x,∑ i ∈ Finset.range R,pointSigma lengths o (Geometry.rodPoint x i) := by
      apply ENNReal.tsum_le_tsum
      intro x
      have h := sigma_le_points lengths hl {o} (Geometry.rod x R) (by simp)
      simpa only [Finset.sum_singleton,Geometry.rod,
        Finset.sum_image (fun a ha b hb he => Geometry.rodPoint_injective x he)] using h
    _ = ∑ i ∈ Finset.range R,∑' x,pointSigma lengths o (Geometry.rodPoint x i) :=
      Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ = R*chi lengths := by
      have hh : ∀ i,(∑' x,pointSigma lengths o (Geometry.rodPoint x i))=chi lengths := by
        intro i
        simp only [rodPoint_mul]
        exact ((Equiv.mulRight (1,Multiplicative.ofAdd (i:ℤ))).tsum_eq
          (fun x => pointSigma lengths o x)).trans (pointSigma_tsum lengths o)
      simp only [hh,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end D6.Zoo.Model

namespace D6.Zoo.Model
open MeasureTheory Set Filter Topology
open scoped BigOperators NNReal ENNReal
open scoped Classical

lemma family_root_exists {R : ℕ} (A : allowed {R}) : ∃ x : V,A.val=Geometry.rod x R := by
  obtain ⟨S,hS,x,hx⟩ := A.property
  have he : S=R := Set.mem_singleton_iff.mp hS
  subst S
  exact ⟨x,hx⟩

noncomputable def familyRoot {R : ℕ} (A : allowed {R}) : V := Classical.choose (family_root_exists A)
lemma familyRoot_spec {R : ℕ} (A : allowed {R}) : A.val=Geometry.rod (familyRoot A) R :=
  Classical.choose_spec (family_root_exists A)

noncomputable def familyEquiv (R : ℕ) (hR : 0<R) : V ≃ allowed {R} where
  toFun x := ⟨Geometry.rod x R,⟨R,by simp,x,rfl⟩⟩
  invFun := familyRoot
  left_inv := by
    intro x
    exact (Geometry.rod_injective hR hR (familyRoot_spec
      (⟨Geometry.rod x R,⟨R,by simp,x,rfl⟩⟩ : allowed {R}))).1.symm
  right_inv := by intro A; exact Subtype.ext (familyRoot_spec A).symm

lemma rod_overlap_row_root (lengths : Set ℕ) (hl : ∀ R ∈ lengths,2≤R)
    (hχ : chi lengths<∞) (R : ℕ) (hR : 0<R) :
    (∑' x,sigma lengths (Geometry.rod 1 R) (Geometry.rod x R)) ≤
      ENNReal.ofReal (overlapMass lengths R) := by
  calc
    (∑' x,sigma lengths (Geometry.rod 1 R) (Geometry.rod x R)) ≤
      ∑' x,ENNReal.ofReal (Compression.envelope (kernel lengths) R (coordinate x)) := by
      apply ENNReal.tsum_le_tsum
      intro x
      have h := ENNReal.ofReal_le_ofReal (rod_overlap_bound lengths hl R hR x)
      rwa [ENNReal.ofReal_toReal (sigma_ne_top _ _ _)] at h
    _ = ∑' q,ENNReal.ofReal (Compression.envelope (kernel lengths) R q) := coordinate.tsum_eq (fun q => ENNReal.ofReal (Compression.envelope (kernel lengths) R q))
    _ = ENNReal.ofReal (overlapMass lengths R) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => Compression.envelope_nonneg (kernel_nonneg lengths) _ _)
        (Compression.envelope_summable (kernel_nonneg lengths) (kernel_summable lengths hχ) R)).symm

lemma rod_overlap_row (lengths : Set ℕ) (hl : ∀ R ∈ lengths,2≤R)
    (hχ : chi lengths<∞) (R : ℕ) (hR : 0<R) (z : V) :
    (∑' x,sigma lengths (Geometry.rod z R) (Geometry.rod x R)) ≤
      ENNReal.ofReal (overlapMass lengths R) := by
  have he : ∀ x,sigma lengths (Geometry.rod z R) (Geometry.rod x R)=
      sigma lengths (Geometry.rod 1 R) (Geometry.rod (x*z⁻¹) R) := by
    intro x
    simpa only [animalEquiv_rod,mul_inv_cancel] using
      (sigma_map lengths z⁻¹ (Geometry.rod z R) (Geometry.rod x R)).symm
  simp_rw [he]
  calc
    (∑' x,sigma lengths (Geometry.rod 1 R) (Geometry.rod (x*z⁻¹) R)) =
        ∑' x,sigma lengths (Geometry.rod 1 R) (Geometry.rod x R) := by
      simpa only [Equiv.coe_mulRight] using (Equiv.mulRight z⁻¹).tsum_eq
        (fun x : V => sigma lengths (Geometry.rod 1 R) (Geometry.rod x R))
    _ ≤ _ := rod_overlap_row_root lengths hl hχ R hR

lemma new_seed_row (lengths : Set ℕ) (hl : ∀ R ∈ lengths,2≤R)
    (R : ℕ) (hR : 0<R) (A : allowed {R}) :
    (∑' y,sigma lengths A {y}) ≤ R*chi lengths := by
  rw [familyRoot_spec A]
  simpa only [Geometry.rod_card] using seed_point_row lengths hl (Geometry.rod (familyRoot A) R)
    ⟨familyRoot A,Geometry.root_mem_rod _ hR⟩

lemma new_transition_row (lengths : Set ℕ) (hl : ∀ R ∈ lengths,2≤R)
    (hχ : chi lengths<∞) (R : ℕ) (hR : 0<R) (A : allowed {R}) :
    (∑' B : allowed {R},sigma lengths A B) ≤ ENNReal.ofReal (overlapMass lengths R) := by
  rw [← (familyEquiv R hR).tsum_eq (fun B : allowed {R} => sigma lengths A B)]
  change (∑' x,sigma lengths A (Geometry.rod x R)) ≤ _
  rw [familyRoot_spec A]
  exact rod_overlap_row lengths hl hχ R hR (familyRoot A)

lemma old_to_new_row (lengths : Set ℕ) (hl : ∀ R ∈ lengths,2≤R)
    (R : ℕ) (hR : 0<R) (o : V) :
    (∑' B : allowed {R},sigma lengths {o} B) ≤ R*chi lengths := by
  rw [← (familyEquiv R hR).tsum_eq (fun B : allowed {R} => sigma lengths {o} B)]
  exact point_rod_row lengths hl o R

end D6.Zoo.Model

namespace D6.Zoo.Model
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
open scoped Classical

lemma allowed_union (S T : Set ℕ) : allowed (S∪T)=allowed S ∪ allowed T := by
  ext A
  simp only [allowed,Set.mem_setOf_eq,Set.mem_union]
  constructor
  · rintro ⟨R,hR,x,hx⟩
    exact hR.elim (fun h => Or.inl ⟨R,h,x,hx⟩) (fun h => Or.inr ⟨R,h,x,hx⟩)
  · rintro (⟨R,hR,x,hx⟩ | ⟨R,hR,x,hx⟩)
    · exact ⟨R,Or.inl hR,x,hx⟩
    · exact ⟨R,Or.inr hR,x,hx⟩

lemma dyadic_bits_card (x : V) (m : ℕ) : (bits (Geometry.rod x (2^m))).card=2*m := by
  simp only [bits_card,bitCount,Geometry.rod_card,Nat.log2_two_pow]

lemma dyadic_activation (m : ℕ) : ENNReal.ofReal ((half:ℝ)^(2*m)) =
    (Lacunary.activation m : ℝ≥0∞) := by
  have h : (half:ℝ)^(2*m)=((Lacunary.activation m:ℝ≥0):ℝ) := by
    change (1/2:ℝ)^(2*m)=((Lacunary.activation m:ℝ≥0):ℝ)
    rw [pow_mul]
    norm_num [Lacunary.activation]
  rw [h,ENNReal.ofReal_coe_nnreal]

/-- All geometric hypotheses of the abstract susceptibility lemma are now
supplied by the actual central rods. This is a one-type theorem, not a root
submission or a reduction of the open question. -/
theorem add_type_finite (S : Set ℕ) (hl : ∀ R ∈ S,2≤R) (hχ : chi S<∞)
    (m : ℕ) (hm : 1≤m)
    (hsub : (Lacunary.activation m:ℝ≥0∞)*ENNReal.ofReal (overlapMass S (2^m))<1) :
    chi (S∪{2^m})<∞ := by
  have hR : 0<(2:ℕ)^m := pow_pos (by decide) _
  have hC : ((2^m:ℕ):ℝ≥0∞)*chi S<∞ := ENNReal.mul_lt_top (by simp) hχ
  have hk : ∀ A ∈ allowed {(2:ℕ)^m},(bits A).card=2*m := by
    rintro A ⟨R,hR',x,rfl⟩
    have he : R=(2:ℕ)^m := Set.mem_singleton_iff.mp hR'
    subst R
    exact dyadic_bits_card x m
  have hsub' : ENNReal.ofReal ((half:ℝ)^(2*m))*ENNReal.ofReal (overlapMass S (2^m))<1 := by
    simpa only [dyadic_activation] using hsub
  have h := Chain.susceptibility_finite half (by change (1/2:ℝ)≤1/2; rfl)
    contact bits bits_disjoint (allowed S) (allowed {(2:ℕ)^m}) (fun y : V => ({y}:Finset V))
    (2*m) hk (((2^m:ℕ):ℝ≥0∞)*chi S) (ENNReal.ofReal (overlapMass S (2^m)))
    (new_seed_row S hl (2^m) hR) (new_transition_row S hl hχ (2^m) hR)
    hC hsub' ({1}:Finset V) hχ
    (lt_of_le_of_lt (old_to_new_row S hl (2^m) hR 1) hC)
  change (∑' y,BK.law half (Chain.fullConnection contact bits (allowed (S∪{2^m})) {1} {y}))<∞
  rwa [allowed_union]

end D6.Zoo.Model

namespace D6.Zoo.Model
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal
open scoped Classical

lemma activation_real_length (m : ℕ) : ((Lacunary.activation m:ℝ≥0):ℝ)=1/(((2^m:ℕ):ℝ)^2) := by
  have h := Lacunary.second_activation m
  have h' : (((2^m:ℕ):ℝ)^2)*((Lacunary.activation m:ℝ≥0):ℝ)=1 := by
    exact_mod_cast h
  have hp : 0<((2^m:ℕ):ℝ)^2 := sq_pos_of_pos (by positivity)
  exact (eq_div_iff hp.ne').mpr (by simpa [mul_comm] using h')

lemma overlapMass_nonneg (S : Set ℕ) (R : ℕ) : 0≤overlapMass S R :=
  tsum_nonneg (fun q => Compression.envelope_nonneg (kernel_nonneg S) R q)

lemma subcritical_tendsto (S : Set ℕ) (hχ : chi S<∞) :
    Tendsto (fun m : ℕ => ((Lacunary.activation m:ℝ≥0):ℝ)*overlapMass S (2^m))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun m : ℕ => (2:ℕ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have h := (overlap_subquadratic S hχ).comp hpow
  convert h using 1
  funext m
  rw [activation_real_length]
  simp only [Function.comp_apply]
  ring

lemma record_tendsto (S : Set ℕ) :
    Tendsto (fun m : ℕ => ((Lacunary.activation m:ℝ≥0):ℝ)*((2^m:ℕ):ℝ)*(chi S).toReal)
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun m : ℕ => (2:ℝ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h := tendsto_const_nhds.div_atTop hpow (a := (chi S).toReal)
  convert h using 1
  funext m
  rw [activation_real_length]
  have hp : ((2^m:ℕ):ℝ)≠0 := by positivity
  push_cast
  field_simp <;> ring

/-- A fresh dyadic rod length can make both its new-to-new transition and
its root-record probability arbitrarily small, while keeping the entire
new finite-stage susceptibility finite. -/
theorem exists_next_type (S : Set ℕ) (hl : ∀ R ∈ S,2≤R) (hχ : chi S<∞)
    (N B : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ m : ℕ,N≤m ∧ B<m ∧ 1≤m ∧ chi (S∪{(2:ℕ)^m})<∞ ∧
      (Lacunary.activation m:ℝ≥0∞)*((2^m:ℕ):ℝ≥0∞)*chi S ≤ ENNReal.ofReal ε := by
  have hs := (subcritical_tendsto S hχ).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have hr := (record_tendsto S).eventually (gt_mem_nhds hε)
  have hh : ∀ᶠ m : ℕ in atTop,N≤m ∧ B<m ∧ 1≤m ∧
      ((Lacunary.activation m:ℝ≥0):ℝ)*overlapMass S (2^m)<1 ∧
      ((Lacunary.activation m:ℝ≥0):ℝ)*((2^m:ℕ):ℝ)*(chi S).toReal<ε := by
    filter_upwards [hs,hr,eventually_ge_atTop (max N (max (B+1) 1))] with m hs hr hm
    exact ⟨by omega,by omega,by omega,hs,hr⟩
  obtain ⟨m,hmN,hmB,hm1,hsub,hrec⟩ := hh.exists
  have hp : (Lacunary.activation m:ℝ≥0∞)≠∞ := ENNReal.coe_ne_top
  have hq : (Lacunary.activation m:ℝ≥0∞)*ENNReal.ofReal (overlapMass S (2^m))≠∞ := by
    exact ENNReal.mul_ne_top hp ENNReal.ofReal_ne_top
  have hsubE : (Lacunary.activation m:ℝ≥0∞)*ENNReal.ofReal (overlapMass S (2^m))<1 := by
    apply (ENNReal.toReal_lt_toReal hq ENNReal.one_ne_top).mp
    simpa only [ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_ofReal (overlapMass_nonneg S _),
      ENNReal.toReal_one] using hsub
  refine ⟨m,hmN,hmB,hm1,add_type_finite S hl hχ m hm1 hsubE,?_⟩
  have hqe : (Lacunary.activation m:ℝ≥0∞)*((2^m:ℕ):ℝ≥0∞)*chi S≠∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hp (by simp)) hχ.ne
  apply (ENNReal.toReal_le_toReal hqe ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hε.le] using hrec.le

end D6.Zoo.Model

namespace D6.Zoo.Chain
open Set
universe u v
variable {X : Type u} {E : Type v}
open scoped Classical
lemma full_empty_iff (R : X → X → Prop) (bits : X → Finset E) (a b : X) (ω : Set E) :
    ω ∈ fullConnection R bits ∅ a b ↔ a=b ∨ R a b := by
  constructor
  · intro h
    obtain ⟨n,hab | ⟨L,hlen,hc,hd,hL⟩⟩ := Set.mem_iUnion.mp h
    · exact Or.inl hab
    · cases L with
      | nil => exact Or.inr (List.isChain_pair.mp hc)
      | cons x L => exact False.elim (hL x (by simp)).1
  · rintro (hab | hR)
    · exact Set.mem_iUnion.mpr ⟨0,Or.inl hab⟩
    · by_cases hab : a=b
      · exact Set.mem_iUnion.mpr ⟨0,Or.inl hab⟩
      · exact Set.mem_iUnion.mpr ⟨0,Or.inr ⟨[],le_rfl,List.isChain_pair.mpr hR,
          by simp [hab],by simp⟩⟩
end D6.Zoo.Chain

namespace D6.Zoo.Model
open MeasureTheory Set
open scoped BigOperators ENNReal
open scoped Classical
lemma allowed_empty : allowed (∅ : Set ℕ)=∅ := by ext A; simp [allowed]

lemma pointSigma_empty_eq_zero (x y : V) (h : ¬near x y) : pointSigma ∅ x y=0 := by
  have he : Chain.fullConnection contact bits (allowed ∅) {x} {y}=∅ := by
    ext ω
    rw [allowed_empty,Chain.full_empty_iff]
    simp only [Set.mem_empty_iff_false,iff_false]
    rintro (he | hc)
    · exact h (Or.inl (Finset.singleton_injective he))
    · exact h (by simpa [contact,Seed.touch] using hc)
  rw [pointSigma,sigma,he,measure_empty]

lemma empty_finite : chi ∅<∞ := by
  let T : Finset V := insert 1 (Geometry.local_finite 1).toFinset
  have hz : ∀ y ∉ T,pointSigma ∅ 1 y=0 := by
    intro y hy
    apply pointSigma_empty_eq_zero
    intro h
    rcases h with h | h
    · exact hy (by simp [T,← h])
    · exact hy (Finset.mem_insert_of_mem (by simpa using h))
  rw [chi,tsum_eq_sum hz,lt_top_iff_ne_top,ENNReal.sum_ne_top]
  intro y hy
  exact sigma_ne_top _ _ _

end D6.Zoo.Model

namespace D6.Zoo.Construction
open Set
open scoped BigOperators NNReal ENNReal
open scoped Classical

noncomputable def lengths (L : List ℕ) : Set ℕ := {R | ∃ m ∈ L,R=(2:ℕ)^m}
lemma lengths_empty : lengths []=∅ := by ext R; simp [lengths]
lemma lengths_append (L : List ℕ) (m : ℕ) : lengths (L++[m])=lengths L ∪ {(2:ℕ)^m} := by
  ext R
  simp only [lengths,Set.mem_ofPred_eq,List.mem_append,List.mem_singleton,Set.mem_union,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨k,hk,hR⟩
    exact hk.elim (fun h => Or.inl ⟨k,h,hR⟩) (fun h => Or.inr (by simpa [h] using hR))
  · rintro (⟨k,hk,hR⟩ | hR)
    · exact ⟨k,Or.inl hk,hR⟩
    · exact ⟨m,Or.inr rfl,hR⟩

structure Stage where
  exps : List ℕ
  positive : ∀ m ∈ exps,1≤m
  finite : Model.chi (lengths exps)<∞

lemma stage_large (s : Stage) : ∀ R ∈ lengths s.exps,2≤R := by
  rintro R ⟨m,hm,rfl⟩
  have h := pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) (s.positive m hm)
  simpa using h

lemma next_exists (s : Stage) :
    ∃ m : ℕ,s.exps.length+1≤m ∧ s.exps.toFinset.sup id<m ∧ 1≤m ∧
      Model.chi (lengths s.exps∪{(2:ℕ)^m})<∞ ∧
      (Lacunary.activation m:ℝ≥0∞)*((2^m:ℕ):ℝ≥0∞)*Model.chi (lengths s.exps) ≤
        ENNReal.ofReal ((1/2:ℝ)^s.exps.length) :=
  Model.exists_next_type _ (stage_large s) s.finite _ _ _ (by positivity)

noncomputable def nextExponent (s : Stage) : ℕ := Classical.choose (next_exists s)
lemma next_spec (s : Stage) :
    s.exps.length+1≤nextExponent s ∧ s.exps.toFinset.sup id<nextExponent s ∧ 1≤nextExponent s ∧
      Model.chi (lengths s.exps∪{(2:ℕ)^(nextExponent s)})<∞ ∧
      (Lacunary.activation (nextExponent s):ℝ≥0∞)*((2^(nextExponent s):ℕ):ℝ≥0∞)*
        Model.chi (lengths s.exps) ≤ ENNReal.ofReal ((1/2:ℝ)^s.exps.length) :=
  Classical.choose_spec (next_exists s)

noncomputable def step (s : Stage) : Stage where
  exps := s.exps++[nextExponent s]
  positive := by
    intro m hm
    simp only [List.mem_append,List.mem_singleton] at hm
    exact hm.elim (s.positive m) (fun he => he ▸ (next_spec s).2.2.1)
  finite := by rw [lengths_append]; exact (next_spec s).2.2.2.1

noncomputable def initial : Stage where
  exps := []
  positive := by simp
  finite := by rw [lengths_empty]; exact Model.empty_finite

noncomputable def stages : ℕ → Stage
  | 0 => initial
  | n+1 => step (stages n)
noncomputable def exponent (n : ℕ) : ℕ := nextExponent (stages n)

lemma stage_succ (n : ℕ) : (stages (n+1)).exps=(stages n).exps++[exponent n] := rfl
lemma stage_length (n : ℕ) : (stages n).exps.length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [stage_succ,List.length_append,List.length_singleton,ih]

lemma exponent_large (j : ℕ) : j+1≤exponent j := by
  simpa only [exponent,stage_length] using (next_spec (stages j)).1

lemma exponent_strict : StrictMono exponent := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hm : exponent j ∈ (stages (j+1)).exps := by rw [stage_succ]; simp
  have hle : exponent j≤(stages (j+1)).exps.toFinset.sup id :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr hm)
  exact hle.trans_lt (next_spec (stages (j+1))).2.1

lemma stage_exps (n : ℕ) : (stages n).exps=(List.range n).map exponent := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [stage_succ,ih,List.range_succ,List.map_append,List.map_cons,List.map_nil]

lemma stage_lengths_iff (n R : ℕ) : R ∈ lengths (stages n).exps ↔ ∃ j<n,R=(2:ℕ)^(exponent j) := by
  rw [stage_exps]
  simp only [lengths,Set.mem_ofPred_eq,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨m,⟨j,hj,rfl⟩,hR⟩; exact ⟨j,hj,hR⟩
  · rintro ⟨j,hj,hR⟩; exact ⟨exponent j,⟨j,hj,rfl⟩,hR⟩

lemma stage_record_bound (j : ℕ) :
    (Lacunary.activation (exponent j):ℝ≥0∞)*((2^(exponent j):ℕ):ℝ≥0∞)*
      Model.chi (lengths (stages j).exps) ≤ ENNReal.ofReal ((1/2:ℝ)^j) := by
  simpa only [exponent,stage_length] using (next_spec (stages j)).2.2.2.2

lemma weights_normalized : (∑' j,(Lacunary.weight exponent j:ℝ≥0∞))=1 :=
  Lacunary.weights_normalized exponent exponent_large
lemma weights_second_infinite :
    (∑' j,((2^(exponent j):ℕ):ℝ≥0∞)^2*(Lacunary.weight exponent j:ℝ≥0∞))=∞ :=
  Lacunary.weights_second_infinite exponent exponent_large

end D6.Zoo.Construction

namespace D6.Zoo.Construction
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal
open scoped Classical
abbrev V := Model.V
abbrev E := Model.E
noncomputable def rodLength (j : ℕ) : ℕ := 2^(exponent j)
noncomputable def allLengths : Set ℕ := Set.range rodLength
noncomputable def allGrains : Set (Finset V) := Model.allowed allLengths

lemma length_strict : StrictMono rodLength := by
  intro i j hij
  exact Nat.pow_lt_pow_right (by decide) (exponent_strict hij)

noncomputable def kind (A : Finset V) : ℕ :=
  if h : ∃ j,A.card=rodLength j then Nat.find h else 0

lemma kind_rod (x : V) (j : ℕ) : kind (Geometry.rod x (rodLength j))=j := by
  have hex : ∃ k,(Geometry.rod x (rodLength j)).card=rodLength k :=
    ⟨j,Geometry.rod_card _ _⟩
  rw [kind,dif_pos hex]
  apply length_strict.injective
  exact (Nat.find_spec hex).symm.trans (Geometry.rod_card _ _)

lemma all_large : ∀ R ∈ allLengths,2≤R := by
  rintro R ⟨j,rfl⟩
  have hj : 1≤exponent j := le_trans (by omega : 1≤j+1) (exponent_large j)
  have h := pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) hj
  simpa [rodLength] using h

lemma lower_grains (j : ℕ) : {A : Finset V | A ∈ allGrains ∧ kind A<j} =
    Model.allowed (lengths (stages j).exps) := by
  ext A
  constructor
  · rintro ⟨⟨R,⟨k,hk⟩,x,hA⟩,hkind⟩
    subst R
    subst A
    rw [kind_rod] at hkind
    exact ⟨rodLength k,(stage_lengths_iff j _).mpr ⟨k,hkind,rfl⟩,x,rfl⟩
  · rintro ⟨R,hR,x,hA⟩
    obtain ⟨k,hk,rfl⟩ := (stage_lengths_iff j R).mp hR
    subst A
    refine ⟨⟨rodLength k,⟨k,rfl⟩,x,rfl⟩,?_⟩
    change kind (Geometry.rod x (rodLength k))<j
    simpa only [kind_rod] using hk

lemma level_grains (j : ℕ) : {A : Finset V | A ∈ allGrains ∧ kind A=j} =
    Model.allowed {rodLength j} := by
  ext A
  constructor
  · rintro ⟨⟨R,⟨k,hk⟩,x,hA⟩,hkind⟩
    subst R
    subst A
    rw [kind_rod] at hkind
    subst k
    exact ⟨rodLength j,by simp,x,rfl⟩
  · rintro ⟨R,hR,x,rfl⟩
    have he : R=rodLength j := Set.mem_singleton_iff.mp hR
    subst R
    exact ⟨⟨rodLength j,⟨j,rfl⟩,x,rfl⟩,kind_rod x j⟩

lemma level_bits (j : ℕ) (A : Finset V) (hA : A ∈ allGrains) (hj : kind A=j) :
    (Model.bits A).card=2*exponent j := by
  have hmem : A ∈ Model.allowed {rodLength j} := by rw [← level_grains]; exact ⟨hA,hj⟩
  obtain ⟨R,hR,x,rfl⟩ := hmem
  have he : R=rodLength j := Set.mem_singleton_iff.mp hR
  subst R
  exact Model.dyadic_bits_card x (exponent j)

lemma record_bound (o : V) (j : ℕ) :
    BK.law Model.half (Chain.recordEvent Model.contact Model.bits allGrains kind {o} j) ≤
      ENNReal.ofReal ((1/2:ℝ)^j) := by
  have h := Chain.record_measure_le Model.half (by change (1/2:ℝ)≤1/2; rfl)
    Model.contact Model.bits allGrains kind {o} j (2*exponent j) (level_bits j)
  rw [lower_grains,Model.dyadic_activation] at h
  have hsum := (Equiv.setCongr (level_grains j)).tsum_eq
    (fun A : Model.allowed {rodLength j} => Model.sigma (lengths (stages j).exps) {o} A)
  change (∑' A : {A : Finset V // A ∈ allGrains ∧ kind A=j},
      Model.sigma (lengths (stages j).exps) {o} A) =
    ∑' A : Model.allowed {rodLength j},Model.sigma (lengths (stages j).exps) {o} A at hsum
  change BK.law Model.half (Chain.recordEvent Model.contact Model.bits allGrains kind {o} j) ≤
    (Lacunary.activation (exponent j):ℝ≥0∞) *
    ∑' A : {A : Finset V // A ∈ allGrains ∧ kind A=j},
      Model.sigma (lengths (stages j).exps) {o} A at h
  rw [hsum] at h
  have hrow := Model.old_to_new_row (lengths (stages j).exps) (stage_large (stages j))
    (rodLength j) (by exact pow_pos (by decide) _) o
  exact h.trans ((mul_le_mul' le_rfl hrow).trans (by simpa only [rodLength,mul_assoc] using stage_record_bound j))

lemma record_sum_finite (o : V) :
    (∑' j,BK.law Model.half (Chain.recordEvent Model.contact Model.bits allGrains kind {o} j))≠∞ := by
  have hs : Summable (fun j : ℕ => (1/2:ℝ)^j) := summable_geometric_of_abs_lt_one (by norm_num)
  exact ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum (record_bound o))

lemma ae_bounded_types (o : V) : ∀ᵐ ω ∂BK.law Model.half,∃ N,∀ A ∈ allGrains,
    (Model.bits A : Set E) ⊆ ω → ω ∈ Chain.fullConnection Model.contact Model.bits allGrains {o} A → kind A<N :=
  Chain.ae_bounded_reached_types Model.half Model.contact Model.bits Model.bits_disjoint
    allGrains kind {o} (record_sum_finite o)

end D6.Zoo.Construction

namespace D6.Zoo.Chain
open Set
universe u v
variable {X : Type u} {E : Type v}
open scoped Classical

lemma restrict_of_reached (R : X → X → Prop) (bits : X → Finset E)
    (allowed old : Set X) (a b : X) {ω : Set E}
    (hbound : ∀ x ∈ allowed,(bits x : Set E) ⊆ ω →
      ω ∈ fullConnection R bits allowed a x → x ∈ old)
    (hreach : ω ∈ fullConnection R bits allowed a b) :
    ω ∈ fullConnection R bits old a b := by
  obtain ⟨n,hab | ⟨L,hlen,hchain,hnod,hL⟩⟩ := Set.mem_iUnion.mp hreach
  · exact Set.mem_iUnion.mpr ⟨0,Or.inl hab⟩
  · refine Set.mem_iUnion.mpr ⟨n,Or.inr ⟨L,hlen,hchain,hnod,?_⟩⟩
    intro x hx
    refine ⟨hbound x (hL x hx).1 (hL x hx).2 ?_,(hL x hx).2⟩
    obtain ⟨U,W,hSplit⟩ := List.mem_iff_append.mp hx
    have hchain' : (a::(U++x::W)++[b]).IsChain R := by simpa only [← hSplit] using hchain
    have hnod' : (a::(U++x::W)++[b]).Nodup := by simpa only [← hSplit] using hnod
    have hpre := (chain_split hchain').1
    have hpreD := (nodup_split hnod').1
    apply Set.mem_iUnion.mpr
    refine ⟨U.length,Or.inr ⟨U,le_rfl,hpre,hpreD,?_⟩⟩
    intro y hy
    exact hL y (by rw [hSplit]; simp [hy])
end D6.Zoo.Chain

namespace D6.Zoo.Construction
open MeasureTheory Set
open scoped BigOperators ENNReal
open scoped Classical

/-- All wired point clusters of the full lacunary finite-bit zoo are finite,
almost surely. The exact Poisson and physical-cluster bridges are separate. -/
theorem ae_finite_wired_cluster (o : V) :
    ∀ᵐ ω ∂BK.law Model.half,
      {y : V | ω ∈ Chain.fullConnection Model.contact Model.bits allGrains {o} {y}}.Finite := by
  have hf : ∀ n,∀ᵐ ω ∂BK.law Model.half,
      {y : V | ω ∈ Chain.fullConnection Model.contact Model.bits
        (Model.allowed (lengths (stages n).exps)) {o} {y}}.Finite := by
    intro n
    apply MeasureTheory.ae_finite_setOfPred_mem
    change (∑' y,Model.pointSigma (lengths (stages n).exps) o y)≠∞
    rw [Model.pointSigma_tsum]
    exact (stages n).finite.ne
  have hfa : ∀ᵐ ω ∂BK.law Model.half,∀ n,
      {y : V | ω ∈ Chain.fullConnection Model.contact Model.bits
        (Model.allowed (lengths (stages n).exps)) {o} {y}}.Finite := ae_all_iff.mpr hf
  filter_upwards [ae_bounded_types o,hfa] with ω hbound hfinite
  obtain ⟨N,hN⟩ := hbound
  apply (hfinite N).subset
  intro y hy
  apply Chain.restrict_of_reached Model.contact Model.bits allGrains
    (Model.allowed (lengths (stages N).exps)) {o} {y} _ hy
  intro A hA hbits hreach
  rw [← lower_grains]
  exact ⟨hA,hN A hA hbits hreach⟩

end D6.Zoo.Construction

namespace D6.Zoo.Flags
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
universe u v w
variable {I : Type u} {E : Type v} {Ω : Type w}
open scoped Classical

noncomputable def flag (A : Set Ω) : Ω → Fin 2 := A.indicator (fun _ => 1)
lemma flag_measurable [MeasurableSpace Ω] {A : Set Ω} (hA : MeasurableSet A) : Measurable (flag A) :=
  measurable_const.indicator hA
lemma flag_one (A : Set Ω) : flag A ⁻¹' ({1} : Set (Fin 2))=A := by
  ext ω
  by_cases h : ω ∈ A <;> simp [flag,h]
lemma flag_zero (A : Set Ω) : flag A ⁻¹' ({0} : Set (Fin 2))=Aᶜ := by
  ext ω
  by_cases h : ω ∈ A <;> simp [flag,h]

lemma block_events_independent [Countable E] (p : unitInterval) (bits : I → Finset E)
    (hb : ∀ i j,i≠j → Disjoint (bits i) (bits j)) :
    iIndepSet (fun i => {ω : Set E | (bits i : Set E) ⊆ ω}) (BK.law p) := by
  rw [iIndepSet_iff_meas_biInter (fun i => BK.measurableSet_finiteWitness _
    (BK.openBits_upper _) (BK.openBits_finiteWitness _))]
  intro s
  have he : (⋂ i ∈ s,{ω : Set E | (bits i : Set E) ⊆ ω}) =
      {ω : Set E | (s.biUnion bits : Set E) ⊆ ω} := by
    ext ω
    simp only [Set.mem_iInter,Set.mem_setOf_eq]
    constructor
    · intro h e he
      obtain ⟨i,hi,hei⟩ := Finset.mem_biUnion.mp he
      exact h i hi hei
    · intro h i hi e he
      exact h (Finset.mem_biUnion.mpr ⟨i,hi,he⟩)
  rw [he]
  simp only [BK.measure_openBits,ENNReal.ofReal_pow p.2.1]
  rw [Finset.card_biUnion (fun i hi j hj hij => hb i j hij)]
  exact (Finset.prod_pow_eq_pow_sum s (fun i => (bits i).card) (ENNReal.ofReal (p:ℝ))).symm

lemma flag_map_eq {Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set Ω) (B : Set Ω') (hA : MeasurableSet A) (hB : MeasurableSet B) (he : μ A=ν B) :
    μ.map (flag A)=ν.map (flag B) := by
  apply Measure.ext_of_singleton
  intro b
  fin_cases b
  · change μ.map (flag A) ({0} : Set (Fin 2))=ν.map (flag B) {0}
    rw [Measure.map_apply (flag_measurable hA) MeasurableSet.of_discrete,
      Measure.map_apply (flag_measurable hB) MeasurableSet.of_discrete,flag_zero,flag_zero,
      measure_compl hA (measure_ne_top _ _),measure_compl hB (measure_ne_top _ _),measure_univ,measure_univ,he]
  · change μ.map (flag A) ({1} : Set (Fin 2))=ν.map (flag B) {1}
    rw [Measure.map_apply (flag_measurable hA) MeasurableSet.of_discrete,
      Measure.map_apply (flag_measurable hB) MeasurableSet.of_discrete,flag_one,flag_one,he]

/-- Matching independent activation flags have the same entire countable
product law, even when their underlying random spaces differ. -/
lemma joint_flags_eq {Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : I → Set Ω) (B : I → Set Ω') (hA : ∀ i,MeasurableSet (A i))
    (hB : ∀ i,MeasurableSet (B i)) (he : ∀ i,μ (A i)=ν (B i))
    (hiA : iIndepSet A μ) (hiB : iIndepFun (fun i => flag (B i)) ν) :
    μ.map (fun ω i => flag (A i) ω)=ν.map (fun ω i => flag (B i) ω) := by
  have hiAF : iIndepFun (fun i => flag (A i)) μ := hiA.iIndepFun_indicator
  rw [hiAF.map_fun_eq_infinitePi_map (fun i => flag_measurable (hA i)),
    hiB.map_fun_eq_infinitePi_map (fun i => flag_measurable (hB i))]
  congr 1
  funext i
  exact flag_map_eq μ ν (A i) (B i) (hA i) (hB i) (he i)

end D6.Zoo.Flags

namespace D6.Zoo.Construction
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open scoped Classical

lemma length_pos (j : ℕ) : 0<rodLength j := pow_pos (by decide) _
lemma rod_fn_injective (x : V) : Function.Injective (fun j => Geometry.rod x (rodLength j)) := by
  intro i j he
  exact length_strict.injective (Geometry.rod_injective (length_pos i) (length_pos j) he).2

noncomputable def animalWeight (x : V) (A : Finset V) : ℝ≥0 :=
  if h : ∃ j,A=Geometry.rod x (rodLength j) then Lacunary.weight exponent (Nat.find h) else 0

lemma animalWeight_rod (x : V) (j : ℕ) :
    animalWeight x (Geometry.rod x (rodLength j))=Lacunary.weight exponent j := by
  have h : ∃ k,Geometry.rod x (rodLength j)=Geometry.rod x (rodLength k) := ⟨j,rfl⟩
  have hi : Nat.find h=j := (rod_fn_injective x (Nat.find_spec h)).symm
  rw [animalWeight,dif_pos h,hi]

lemma animalWeight_support (x : V) (A : Finset V) (h : animalWeight x A≠0) :
    ∃ j,A=Geometry.rod x (rodLength j) := by
  by_contra hn
  simp only [animalWeight,dif_neg hn] at h
  exact h rfl

lemma animalWeight_normalized (x : V) : (∑' A,(animalWeight x A:ℝ≥0∞))=1 := by
  have hs : Function.support (fun A => (animalWeight x A:ℝ≥0∞)) ⊆
      Set.range (fun j => Geometry.rod x (rodLength j)) := by
    intro A hA
    obtain ⟨j,hj⟩ := animalWeight_support x A (fun he => hA (by simp [he]))
    exact ⟨j,hj.symm⟩
  rw [← (rod_fn_injective x).tsum_eq hs]
  simp only [animalWeight_rod]
  exact weights_normalized

lemma animalWeight_second (x : V) :
    (∑' A,(A.card:ℝ≥0∞)^2*(animalWeight x A:ℝ≥0∞))=∞ := by
  have hs : Function.support (fun A => (A.card:ℝ≥0∞)^2*(animalWeight x A:ℝ≥0∞)) ⊆
      Set.range (fun j => Geometry.rod x (rodLength j)) := by
    intro A hA
    have hw : animalWeight x A≠0 := by intro he; exact hA (by simp [he])
    obtain ⟨j,hj⟩ := animalWeight_support x A hw
    exact ⟨j,hj.symm⟩
  rw [← (rod_fn_injective x).tsum_eq hs]
  simp only [Geometry.rod_card,animalWeight_rod]
  exact weights_second_infinite

lemma animalWeight_right (g x : V) (A : Finset V) :
    animalWeight (x*g) (A.map (Equiv.mulRight g).toEmbedding)=animalWeight x A := by
  by_cases h : ∃ j,A=Geometry.rod x (rodLength j)
  · obtain ⟨j,rfl⟩ := h
    rw [Geometry.rod_right,animalWeight_rod,animalWeight_rod]
  · have hn : ¬∃ j,A.map (Equiv.mulRight g).toEmbedding=Geometry.rod (x*g) (rodLength j) := by
      rintro ⟨j,hj⟩
      apply h
      refine ⟨j,?_⟩
      apply (Finset.map_injective (Equiv.mulRight g).toEmbedding)
      rwa [Geometry.rod_right]
    simp only [animalWeight,dif_neg h,dif_neg hn]

lemma animalWeight_animal (x : V) (A : Finset V) (h : animalWeight x A≠0) :
    x ∈ A ∧ (Geometry.graph.induce (A : Set V)).Connected := by
  obtain ⟨j,rfl⟩ := animalWeight_support x A h
  exact ⟨Geometry.root_mem_rod x (length_pos j),Geometry.rod_connected x (length_pos j)⟩

lemma animalWeight_equivariant (g : Regular.group V) (x : V) (A : Finset V) :
    animalWeight (g.val x) (A.map g.val.toEmbedding)=animalWeight x A := by
  obtain ⟨a,ha⟩ := g.property
  rw [ha]
  exact animalWeight_right a x A

noncomputable def intensity : ℝ≥0 := Lacunary.total exponent
lemma intensity_pos : 0 < intensity := pos_iff_ne_zero.mpr (Lacunary.total_ne_zero exponent exponent_large)

noncomputable def asLevel (A : allGrains) : Model.allowed {rodLength (kind A)} :=
  ⟨A,by rw [← level_grains]; exact ⟨A.property,rfl⟩⟩
noncomputable def anchor (A : allGrains) : V := Model.familyRoot (asLevel A)
lemma anchor_spec (A : allGrains) : A.val=Geometry.rod (anchor A) (rodLength (kind A)) :=
  Model.familyRoot_spec (asLevel A)

lemma rate_at_anchor (A : allGrains) : intensity*animalWeight (anchor A) A =
    Lacunary.rate (exponent (kind A)) := by
  have hw := (congrArg (fun B => animalWeight (anchor A) B) (anchor_spec A)).trans
    (animalWeight_rod (anchor A) (kind A))
  rw [hw]
  unfold Lacunary.weight intensity
  exact mul_div_cancel₀ _ (Lacunary.total_ne_zero exponent exponent_large)

lemma animalWeight_elsewhere (x : V) (A : Finset V) (hw : animalWeight x A≠0) :
    ∃ hA : A ∈ allGrains,x=anchor ⟨A,hA⟩ := by
  obtain ⟨j,hj⟩ := animalWeight_support x A hw
  have hA : A ∈ allGrains := ⟨rodLength j,⟨j,rfl⟩,x,hj⟩
  refine ⟨hA,?_⟩
  have he := hj.symm.trans (anchor_spec ⟨A,hA⟩)
  exact (Geometry.rod_injective (length_pos j) (length_pos (kind A)) he).1

noncomputable def poissonZoo : Measure (V × Finset V → ℕ) :=
  Measure.infinitePi (fun i => poissonMeasure (intensity*animalWeight i.1 i.2))

end D6.Zoo.Construction

namespace D6.Zoo.Construction
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open scoped Classical

instance : IsProbabilityMeasure poissonZoo := by unfold poissonZoo; infer_instance

noncomputable def fairEvents (A : allGrains) : Set (Set E) := {ω | (Model.bits A : Set E) ⊆ ω}
noncomputable def poissonEvents (A : allGrains) : Set (V × Finset V → ℕ) :=
  {N | 0<N (anchor A,A.val)}
noncomputable def fairFlags (ω : Set E) (A : allGrains) : Fin 2 := Flags.flag (fairEvents A) ω
noncomputable def poissonFlags (N : V × Finset V → ℕ) (A : allGrains) : Fin 2 :=
  Flags.flag (poissonEvents A) N

lemma fairEvents_measurable (A : allGrains) : MeasurableSet (fairEvents A) :=
  BK.measurableSet_finiteWitness _ (BK.openBits_upper _) (BK.openBits_finiteWitness _)
lemma poissonEvents_measurable (A : allGrains) : MeasurableSet (poissonEvents A) :=
  MeasurableSet.preimage MeasurableSet.of_discrete (measurable_pi_apply (anchor A,A.val))
lemma fairFlags_measurable : Measurable fairFlags :=
  measurable_pi_lambda _ (fun A => Flags.flag_measurable (fairEvents_measurable A))
lemma poissonFlags_measurable : Measurable poissonFlags :=
  measurable_pi_lambda _ (fun A => Flags.flag_measurable (poissonEvents_measurable A))

lemma activation_marginals (A : allGrains) : BK.law Model.half (fairEvents A)=poissonZoo (poissonEvents A) := by
  have hm : 1≤exponent (kind A) := le_trans (by omega : 1≤kind A+1) (exponent_large (kind A))
  have hk := level_bits (kind A) A A.property rfl
  have hz : poissonZoo (poissonEvents A)=
      poissonMeasure (intensity*animalWeight (anchor A) A) {n : ℕ | 0<n} := by
    change poissonZoo ((fun N => N (anchor A,A.val)) ⁻¹' {n : ℕ | 0<n}) = _
    rw [← Measure.map_apply (measurable_pi_apply (anchor A,A.val)) MeasurableSet.of_discrete]
    exact congrArg (fun μ : Measure ℕ => μ {n : ℕ | 0<n})
      (Measure.infinitePi_map_eval (fun i : V × Finset V =>
        poissonMeasure (intensity*animalWeight i.1 i.2)) (anchor A,A.val))
  rw [hz,rate_at_anchor]
  have hp := Rate.activation_real (Lacunary.activation (exponent (kind A))) (Lacunary.activation_half hm)
  have hpE : poissonMeasure (Lacunary.rate (exponent (kind A))) {n : ℕ | 0<n}=
      (Lacunary.activation (exponent (kind A)):ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    change ENNReal.ofReal ((poissonMeasure (Rate.value (Lacunary.activation (exponent (kind A))))).real
      {n : ℕ | 0<n}) = _
    rw [hp,ENNReal.ofReal_coe_nnreal]
  rw [hpE,fairEvents,BK.measure_openBits,hk,Model.dyadic_activation]

/-- Exact equality of the full activation-vector laws of the constructed
Poisson zoo and the independent finite-bit rod model. -/
theorem activation_laws_equal :
    (BK.law Model.half).map fairFlags=poissonZoo.map poissonFlags := by
  have hiA : iIndepSet fairEvents (BK.law Model.half) :=
    Flags.block_events_independent Model.half (fun A : allGrains => Model.bits A)
      (fun A B h => Model.bits_disjoint A B (fun he => h (Subtype.ext he)))
  have hcoord : Function.Injective (fun A : allGrains => (anchor A,A.val)) := by
    intro A B h
    exact Subtype.ext (congrArg (fun p : V × Finset V => p.2) h)
  have hbase := iIndepFun_infinitePi
    (P := fun i : V × Finset V => poissonMeasure (intensity*animalWeight i.1 i.2))
    (X := fun _ => Flags.flag {n : ℕ | 0<n})
    (fun _ => Flags.flag_measurable MeasurableSet.of_discrete)
  have hiB : iIndepFun (fun A => Flags.flag (poissonEvents A)) poissonZoo := by
    have hh := iIndepFun.precomp hcoord hbase
    change iIndepFun (fun A => Flags.flag (poissonEvents A))
      (Measure.infinitePi (fun i : V × Finset V => poissonMeasure (intensity*animalWeight i.1 i.2)))
    convert hh using 1
    funext A N
    by_cases h : 0<N (anchor A,A.val) <;> simp [poissonEvents,Flags.flag,h]
  exact Flags.joint_flags_eq (BK.law Model.half) poissonZoo fairEvents poissonEvents
    fairEvents_measurable poissonEvents_measurable activation_marginals hiA hiB

end D6.Zoo.Construction

namespace D6.Zoo.Chain
open Set
universe u v
variable {X : Type u} {E : Type v}
open scoped Classical
lemma full_activation_iff (R : X → X → Prop) (bits : X → Finset E)
    (allowed : Set X) (a b : X) (ω η : Set E)
    (hact : ∀ A ∈ allowed,(bits A : Set E) ⊆ ω ↔ (bits A : Set E) ⊆ η) :
    ω ∈ fullConnection R bits allowed a b ↔ η ∈ fullConnection R bits allowed a b := by
  have hh : ∀ ξ ζ : Set E,(∀ A ∈ allowed,(bits A : Set E) ⊆ ξ → (bits A : Set E) ⊆ ζ) →
      ξ ∈ fullConnection R bits allowed a b → ζ ∈ fullConnection R bits allowed a b := by
    intro ξ ζ h hξ
    obtain ⟨n,hab | ⟨L,hn,hR,hd,hL⟩⟩ := Set.mem_iUnion.mp hξ
    · exact Set.mem_iUnion.mpr ⟨0,Or.inl hab⟩
    · exact Set.mem_iUnion.mpr ⟨n,Or.inr ⟨L,hn,hR,hd,fun A hA =>
        ⟨(hL A hA).1,h A (hL A hA).1 (hL A hA).2⟩⟩⟩
  exact ⟨hh ω η (fun A hA => (hact A hA).mp),hh η ω (fun A hA => (hact A hA).mpr)⟩
end D6.Zoo.Chain

namespace D6.Zoo.Flags
open Set MeasureTheory
universe u v
variable {W : Type u} {Ω : Type v} [MeasurableSpace Ω]
open scoped Classical
lemma measurable_finite_fibers [Countable W] (A : W → Set Ω) (hA : ∀ w,MeasurableSet (A w)) :
    MeasurableSet {ω | {w | ω ∈ A w}.Finite} := by
  have he : {ω | {w | ω ∈ A w}.Finite} =
      ⋃ s : Finset W,⋂ w ∈ (s : Set W)ᶜ,(A w)ᶜ := by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_iInter,Set.mem_compl_iff,Finset.mem_coe]
    constructor
    · intro hf
      exact ⟨hf.toFinset,fun w hw hwa => hw (hf.mem_toFinset.mpr hwa)⟩
    · rintro ⟨s,hs⟩
      apply s.finite_toSet.subset
      intro w hw
      by_contra hn
      exact hs w hn hw
  rw [he]
  exact MeasurableSet.iUnion (fun s => MeasurableSet.iInter (fun w =>
    MeasurableSet.iInter (fun hw => (hA w).compl)))
end D6.Zoo.Flags

namespace D6.Zoo.Construction
open Set MeasureTheory
open scoped BigOperators ENNReal
open scoped Classical

noncomputable def configuration (q : allGrains → Fin 2) : Set E :=
  {e | ∃ A : allGrains,q A=1 ∧ e ∈ Model.bits A}

lemma configuration_measurable : Measurable configuration := by
  apply measurable_setOfPred.comp
  apply measurable_pi_lambda
  intro e
  apply measurableSet_setOfPred.mp
  have he : {q : allGrains → Fin 2 | ∃ A : allGrains,q A=1 ∧ e ∈ Model.bits A} =
      ⋃ A : allGrains,if e ∈ Model.bits A then {q | q A=1} else ∅ := by
    ext q
    simp only [Set.mem_setOf_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨A,hq,he⟩; exact ⟨A,by simp [he,hq]⟩
    · rintro ⟨A,hA⟩
      by_cases h : e ∈ Model.bits A
      · exact ⟨A,by simpa [h] using hA,h⟩
      · simp [h] at hA
  rw [he]
  apply MeasurableSet.iUnion
  intro A
  split_ifs
  · exact (measurable_pi_apply A) (MeasurableSet.singleton 1)
  · exact MeasurableSet.empty

lemma configuration_active (q : allGrains → Fin 2) (A : allGrains) :
    (Model.bits A : Set E) ⊆ configuration q ↔ q A=1 := by
  constructor
  · intro h
    have hm : 1≤exponent (kind A) := le_trans (by omega : 1≤kind A+1) (exponent_large (kind A))
    have hk : Model.bitCount A=2*exponent (kind A) :=
      (Model.bits_card A).symm.trans (level_bits (kind A) A A.property rfl)
    have he : (A.val,0) ∈ Model.bits A := (Model.bits_mem A _).mpr ⟨rfl,by rw [hk]; omega⟩
    obtain ⟨B,hB,hmem⟩ := h he
    have hAB : A=B := Subtype.ext ((Model.bits_mem B _).mp hmem).1
    exact hAB ▸ hB
  · intro hq e he
    exact ⟨A,hq,he⟩

lemma configuration_fair_active (ω : Set E) (A : allGrains) :
    (Model.bits A : Set E) ⊆ configuration (fairFlags ω) ↔ (Model.bits A : Set E) ⊆ ω := by
  rw [configuration_active]
  by_cases h : (Model.bits A : Set E) ⊆ ω <;> simp [fairFlags,fairEvents,Flags.flag,h]

lemma configuration_fair_connection (ω : Set E) (A B : Finset V) :
    configuration (fairFlags ω) ∈ Chain.fullConnection Model.contact Model.bits allGrains A B ↔
      ω ∈ Chain.fullConnection Model.contact Model.bits allGrains A B :=
  Chain.full_activation_iff Model.contact Model.bits allGrains A B _ _
    (fun C hC => configuration_fair_active ω ⟨C,hC⟩)

lemma measurable_finite_wired (o : V) : MeasurableSet
    {ω : Set E | {y : V | ω ∈ Chain.fullConnection Model.contact Model.bits allGrains {o} {y}}.Finite} :=
  Flags.measurable_finite_fibers _ (fun y => Chain.measurable_fullConnection Model.contact Model.bits allGrains {o} {y})

/-- The full Poisson activation vector inherits finite wired clusters from
the checked finite-bit construction through equality of product laws. -/
theorem ae_finite_poisson_canonical (o : V) : ∀ᵐ N ∂poissonZoo,
    {y : V | configuration (poissonFlags N) ∈
      Chain.fullConnection Model.contact Model.bits allGrains {o} {y}}.Finite := by
  let P : Set E → Prop := fun ω =>
    {y : V | ω ∈ Chain.fullConnection Model.contact Model.bits allGrains {o} {y}}.Finite
  have hf : ∀ᵐ ω ∂BK.law Model.half,P (configuration (fairFlags ω)) := by
    filter_upwards [ae_finite_wired_cluster o] with ω hω
    have he : {y : V | configuration (fairFlags ω) ∈ Chain.fullConnection Model.contact Model.bits allGrains {o} {y}} =
        {y : V | ω ∈ Chain.fullConnection Model.contact Model.bits allGrains {o} {y}} := by
      ext y
      exact configuration_fair_connection ω {o} {y}
    change {y : V | configuration (fairFlags ω) ∈ Chain.fullConnection Model.contact Model.bits allGrains {o} {y}}.Finite
    rw [he]
    exact hω
  have hm : ∀ᵐ q ∂(BK.law Model.half).map fairFlags,P (configuration q) :=
    (ae_map_iff fairFlags_measurable.aemeasurable
      ((measurable_finite_wired o).preimage configuration_measurable)).mpr hf
  rw [activation_laws_equal] at hm
  exact ae_of_ae_map poissonFlags_measurable.aemeasurable hm

end D6.Zoo.Construction

namespace D6.Zoo.Chain
open Set
universe u v
variable {X : Type u} {E : Type v}
open scoped Classical

/-- A graph path through active grains, with two freely wired endpoints,
produces exactly the finite simple-chain certificate used above. -/
lemma of_induced_reachable (R : X → X → Prop) (hs : Symmetric R) (bits : X → Finset E)
    (allowed : Set X) (a b : X) (ω : Set E)
    (S : Set X) (ha : a ∈ S) (hb : b ∈ S)
    (hS : ∀ x ∈ S,x=a ∨ x=b ∨ (x ∈ allowed ∧ (bits x : Set E) ⊆ ω))
    (hr : ((SimpleGraph.fromRel R).induce S).Reachable ⟨a,ha⟩ ⟨b,hb⟩) :
    ω ∈ fullConnection R bits allowed a b := by
  by_cases hab : a=b
  · exact Set.mem_iUnion.mpr ⟨0,Or.inl hab⟩
  obtain ⟨p⟩ := hr
  let q := p.toPath
  have hp := q.property
  generalize hq : q.val = walk at hp
  have hv : ∀ x ∈ walk.support,x.val=a ∨ x.val=b ∨
      (x.val ∈ allowed ∧ (bits x.val : Set E) ⊆ ω) := fun x hx => hS x x.property
  cases walk with
  | nil => exact (hab rfl).elim
  | @cons _ c _ ha' walk =>
    let L : List X := walk.support.dropLast.map Subtype.val
    have ht : walk.support.dropLast++[⟨b,hb⟩]=walk.support := by
      simpa only [SimpleGraph.Walk.getLast_support] using
        List.dropLast_concat_getLast walk.support_ne_nil
    have hlist : ((SimpleGraph.Walk.cons ha' walk).support.map Subtype.val) = a::L++[b] := by
      rw [SimpleGraph.Walk.support_cons,← ht]
      simp only [List.map_cons,List.map_append,List.map_singleton,List.map_nil,List.cons_append,L]
    have hd : (a::L++[b]).Nodup := by
      rw [← hlist]
      exact List.Nodup.map Subtype.val_injective hp.support_nodup
    have hc : (a::L++[b]).IsChain R := by
      rw [← hlist]
      apply List.isChain_map_of_isChain Subtype.val _ (SimpleGraph.Walk.isChain_adj_support _)
      intro x y hxy
      change (SimpleGraph.fromRel R).Adj x.val y.val at hxy
      change x.val ≠ y.val ∧ (R x.val y.val ∨ R y.val x.val) at hxy
      have hh := hxy.2
      exact hh.elim id (fun h => hs h)
    have hna : a ∉ L := by
      intro h
      exact (List.nodup_cons.mp hd).1 (by simp [h])
    have hnb : b ∉ L := by
      intro h
      have hh := List.nodup_append.mp (List.nodup_cons.mp hd).2
      exact hh.2.2 b h b (by simp) rfl
    apply Set.mem_iUnion.mpr
    refine ⟨L.length,Or.inr ⟨L,le_rfl,hc,hd,?_⟩⟩
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    rcases hS z z.property with he | he | hact
    · exact (hna (he ▸ hx)).elim
    · exact (hnb (he ▸ hx)).elim
    · exact hact
end D6.Zoo.Chain

namespace D6.Zoo.Construction
open Set MeasureTheory
open scoped ENNReal
open scoped Classical

noncomputable def carrier (ω : Set E) : Set V :=
  {v | ∃ A ∈ allGrains,v ∈ A ∧ (Model.bits A : Set E) ⊆ ω}

lemma physical_reachable (ω : Set E) (u v : carrier ω)
    (hr : (Geometry.graph.induce (carrier ω)).Reachable u v) :
    ω ∈ Chain.fullConnection Model.contact Model.bits allGrains {u.val} {v.val} := by
  let S : Set (Finset V) := {A | A={u.val} ∨ A={v.val} ∨
    (A ∈ allGrains ∧ (Model.bits A : Set E) ⊆ ω)}
  let G := (SimpleGraph.fromRel Model.contact).induce S
  let a : S := ⟨{u.val},Or.inl rfl⟩
  let b : S := ⟨{v.val},Or.inr (Or.inl rfl)⟩
  let C : carrier ω → Finset V := fun x => Classical.choose x.property
  have hC : ∀ x : carrier ω,C x ∈ allGrains ∧ x.val ∈ C x ∧ (Model.bits (C x) : Set E) ⊆ ω :=
    fun x => Classical.choose_spec x.property
  let f : carrier ω → S := fun x => ⟨C x,Or.inr (Or.inr ⟨(hC x).1,(hC x).2.2⟩)⟩
  have hstep : ∀ x y : S,Model.contact x.val y.val → G.Reachable x y := by
    intro x y hxy
    by_cases he : x=y
    · exact he ▸ SimpleGraph.Reachable.refl x
    · apply SimpleGraph.Adj.reachable
      change (SimpleGraph.fromRel Model.contact).Adj x.val y.val
      change x.val ≠ y.val ∧ (Model.contact x.val y.val ∨ Model.contact y.val x.val)
      exact ⟨fun h => he (Subtype.ext h),Or.inl hxy⟩
  have hwalk : ∀ x y : carrier ω,(Geometry.graph.induce (carrier ω)).Reachable x y →
      G.Reachable (f x) (f y) := by
    intro x y hxy
    obtain ⟨p⟩ := hxy
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z ha p ih =>
      apply (hstep (f x) (f y) _).trans ih
      exact ⟨x.val,(hC x).2.1,y.val,(hC y).2.1,Or.inr ha⟩
  have hstart : G.Reachable a (f u) := hstep _ _
    ⟨u.val,Finset.mem_singleton_self _,u.val,(hC u).2.1,Or.inl rfl⟩
  have hend : G.Reachable (f v) b := hstep _ _
    ⟨v.val,(hC v).2.1,v.val,Finset.mem_singleton_self _,Or.inl rfl⟩
  exact Chain.of_induced_reachable Model.contact (fun _ _ h => Seed.touch_symm Model.near_symm h)
    Model.bits allGrains {u.val} {v.val} ω S a.property b.property (fun _ h => h)
    (hstart.trans ((hwalk u v hr).trans hend))

lemma no_infinite_component (ω : Set E)
    (hf : ∀ o : V,{y : V | ω ∈ Chain.fullConnection Model.contact Model.bits allGrains {o} {y}}.Finite) :
    ¬∃ C : (Geometry.graph.induce (carrier ω)).ConnectedComponent,C.supp.Infinite := by
  rintro ⟨C,hC⟩
  obtain ⟨u,hu⟩ := hC.nonempty
  have hs : C.supp ⊆ Subtype.val ⁻¹'
      {y : V | ω ∈ Chain.fullConnection Model.contact Model.bits allGrains {u.val} {y}} := by
    intro v hv
    exact physical_reachable ω u v (C.reachable_of_mem_supp hu hv)
  exact hC (((hf u.val).preimage Subtype.val_injective.injOn).subset hs)

end D6.Zoo.Construction

namespace D6.Zoo.Construction
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open scoped Classical

lemma poisson_zero : poissonMeasure 0 = Measure.dirac (0 : ℕ) := by
  apply Measure.ext_of_singleton
  intro n
  cases n with
  | zero => simp [poissonMeasure_singleton]
  | succ n => simp [poissonMeasure_singleton]

lemma ae_zero_weight_counts : ∀ᵐ N ∂poissonZoo,
    ∀ i : V × Finset V,animalWeight i.1 i.2=0 → N i=0 := by
  rw [ae_all_iff]
  intro i
  by_cases hw : animalWeight i.1 i.2=0
  · have hd : poissonZoo.map (fun N => N i)=Measure.dirac (0 : ℕ) := by
      change (Measure.infinitePi (fun i : V × Finset V =>
        poissonMeasure (intensity*animalWeight i.1 i.2))).map (fun N => N i)=_
      rw [Measure.infinitePi_map_eval,hw,mul_zero,poisson_zero]
    have hz : ∀ᵐ n ∂poissonZoo.map (fun N => N i),n=0 := by rw [hd]; simp
    filter_upwards [ae_of_ae_map (measurable_pi_apply i).aemeasurable hz] with N hN using fun _ => hN
  · exact Filter.Eventually.of_forall (fun N h => (hw h).elim)

lemma poissonFlags_active (N : V × Finset V → ℕ) (A : allGrains) :
    poissonFlags N A=1 ↔ 0<N (anchor A,A.val) := by
  by_cases h : 0<N (anchor A,A.val) <;> simp [poissonFlags,Flags.flag,poissonEvents,h]

noncomputable def occupied (N : V × Finset V → ℕ) : Set V :=
  {v | ∃ x A,v ∈ A ∧ 0<N (x,A)}

lemma occupied_eq (N : V × Finset V → ℕ)
    (hzero : ∀ i : V × Finset V,animalWeight i.1 i.2=0 → N i=0) :
    occupied N=carrier (configuration (poissonFlags N)) := by
  ext v
  constructor
  · rintro ⟨x,A,hv,hN⟩
    have hw : animalWeight x A≠0 := by
      intro hw
      have hz := hzero (x,A) hw
      omega
    obtain ⟨hA,hx⟩ := animalWeight_elsewhere x A hw
    refine ⟨A,hA,hv,(configuration_active _ ⟨A,hA⟩).mpr ?_⟩
    apply (poissonFlags_active _ _).mpr
    simpa only [hx] using hN
  · rintro ⟨A,hA,hv,hact⟩
    exact ⟨anchor ⟨A,hA⟩,A,hv,(poissonFlags_active _ _).mp
      ((configuration_active _ ⟨A,hA⟩).mp hact)⟩

lemma ae_no_infinite_component : ∀ᵐ N ∂poissonZoo,
    ¬∃ C : (Geometry.graph.induce (occupied N)).ConnectedComponent,C.supp.Infinite := by
  have hf : ∀ᵐ N ∂poissonZoo,∀ o : V,
      {y : V | configuration (poissonFlags N) ∈
        Chain.fullConnection Model.contact Model.bits allGrains {o} {y}}.Finite :=
    (ae_all_iff.mpr ae_finite_poisson_canonical)
  filter_upwards [hf,ae_zero_weight_counts] with N hN hz
  rw [occupied_eq N hz]
  exact no_infinite_component _ hN

lemma no_percolation : poissonZoo
    {N | ∃ C : (Geometry.graph.induce (occupied N)).ConnectedComponent,C.supp.Infinite}=0 := by
  simpa only [ae_iff,not_not] using ae_no_infinite_component

end D6.Zoo.Construction

namespace D6.Zoo.Spec

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {V : Type}

/-- Positive exterior vertex isoperimetric constant, as in (2.3). -/
def Nonamenable (G : SimpleGraph V) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : Finset V, A.Nonempty →
    c * A.card ≤ (Nat.card {v : V // v ∉ A ∧ ∃ u ∈ A, G.Adj u v} : ℝ)

/-- The mass transport principle (2.4). -/
def Unimodular (Γ : Subgroup (Equiv.Perm V)) : Prop :=
  ∀ f : V → V → ℝ≥0, (∀ (g : Γ) (x y : V), f (g.val x) (g.val y) = f x y) →
    ∀ x : V, (∑' y, (f y x : ℝ≥0∞)) = ∑' y, (f x y : ℝ≥0∞)

/-- The law at every root, extended by zero off its rooted lattice animals.
Equivariance is equivalent to choosing a stabilizer-invariant law at one root
and transporting it to all other roots. -/
def AnimalLaws {G : SimpleGraph V} (Γ : Subgroup (Equiv.Perm V))
    (w : V → Finset V → ℝ≥0) : Prop :=
  (∀ x, (∑' A, (w x A : ℝ≥0∞)) = 1) ∧
  (∀ x A, w x A ≠ 0 → x ∈ A ∧ (G.induce (A : Set V)).Connected) ∧
  (∀ (g : Γ) x A, w (g.val x) (A.map g.val.toEmbedding) = w x A)

def occupied (N : V × Finset V → ℕ) : Set V :=
  {v | ∃ (x : V) (A : Finset V), v ∈ A ∧ 0 < N (x, A)}

noncomputable def zoo (w : V → Finset V → ℝ≥0) (intensity : ℝ≥0) :
    Measure (V × Finset V → ℕ) :=
  Measure.infinitePi fun i : V × Finset V => poissonMeasure (intensity * w i.1 i.2)


/-- The exact universally quantified whole-root statement is false. -/
theorem not_main : ¬ (∀ {V : Type},
∀ (G : SimpleGraph V) (Γ : Subgroup (Equiv.Perm V)) (o : V),
      Infinite V → G.Connected → (∀ x, (G.neighborSet x).Finite) →
      (∀ (g : Γ) (x y : V), G.Adj (g.val x) (g.val y) ↔ G.Adj x y) →
      (∀ x y : V, ∃ g : Γ, g.val x = y) → Unimodular Γ → Nonamenable G →
      ∀ w : V → Finset V → ℝ≥0, AnimalLaws (G := G) Γ w →
        (∑' A : Finset V, (A.card : ℝ≥0∞) ^ 2 * (w o A : ℝ≥0∞)) = ∞ →
        ∀ intensity : ℝ≥0, 0 < intensity →
          0 < zoo w intensity {N | ∃ C : (G.induce (occupied N)).ConnectedComponent,
            C.supp.Infinite}) := by
  intro h
  have hn : Nonamenable Geometry.graph := by
    refine ⟨1,by norm_num,?_⟩
    intro A hA
    simpa only [one_mul] using Geometry.exterior_expansion A
  have hw : AnimalLaws (G := Geometry.graph) (Regular.group Geometry.V) Construction.animalWeight :=
    ⟨Construction.animalWeight_normalized,Construction.animalWeight_animal,Construction.animalWeight_equivariant⟩
  have hp := @h Geometry.V Geometry.graph (Regular.group Geometry.V) (1 : Geometry.V)
    (inferInstance : Infinite Geometry.V) Geometry.connected Geometry.local_finite Geometry.action_adj
    (Regular.transitive Geometry.V) (Regular.unimodular Geometry.V) hn
    Construction.animalWeight hw (Construction.animalWeight_second 1)
    Construction.intensity Construction.intensity_pos
  have hz : zoo Construction.animalWeight Construction.intensity
      {N | ∃ C : (Geometry.graph.induce (occupied N)).ConnectedComponent,C.supp.Infinite}=0 :=
    Construction.no_percolation
  rw [hz] at hp
  exact (lt_irrefl (0 : ℝ≥0∞)) hp

end D6.Zoo.Spec

/-- A lacunary central-rod law on FreeGroup Bool × ℤ has infinite second
size moment and no infinite occupied component at a positive intensity. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2505_07145.main) :=
  D6.Zoo.Spec.not_main
