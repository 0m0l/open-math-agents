import OMAStatements.S_mo_306974
import Mathlib

namespace OMA.P_mo_306974

open OMA.S_mo_306974 AnimalBulk SitePercolation
open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators Topology

private lemma shift_card (d : Site) (A : Shape) : (shift d A).card = A.card :=
  Finset.card_image_of_injective _ (add_right_injective d)

private lemma canonical_bounds (B : Shape) (hB : B.Nonempty) :
    ∃ w h, Tight (canon B) w h := by
  classical
  let X := B.image Prod.fst
  let Y := B.image Prod.snd
  have hX : X.Nonempty := hB.image _
  have hY : Y.Nonempty := hB.image _
  let xmin := X.min' hX
  let ymin := Y.min' hY
  let xmax := X.max' hX
  let ymax := Y.max' hY
  have hx : xmin ≤ xmax := X.min'_le _ (X.max'_mem hX)
  have hy : ymin ≤ ymax := Y.min'_le _ (Y.max'_mem hY)
  have hlx : lower X = xmin := dif_pos hX
  have hly : lower Y = ymin := dif_pos hY
  have hc : canon B = shift (-xmin, -ymin) B := by
    unfold canon
    change shift (-lower X, -lower Y) B = _
    rw [hlx, hly]
  rw [hc]
  refine ⟨(xmax - xmin + 1).toNat, (ymax - ymin + 1).toNat, ?_⟩
  constructor
  · intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    have hbx : b.1 ∈ X := Finset.mem_image_of_mem _ hb
    have hby : b.2 ∈ Y := Finset.mem_image_of_mem _ hb
    have hlb := X.min'_le _ hbx
    have hub := X.le_max' _ hbx
    have hlc := Y.min'_le _ hby
    have huc := Y.le_max' _ hby
    simp only [Prod.fst_add, Prod.snd_add]
    change 0 ≤ -xmin + b.1 ∧ -xmin + b.1 < _ ∧
      0 ≤ -ymin + b.2 ∧ -ymin + b.2 < _
    omega
  · obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp (X.min'_mem hX)
    refine ⟨(-xmin, -ymin) + b, Finset.mem_image_of_mem _ hb, ?_⟩
    change -xmin + b.1 = 0
    change b.1 = xmin at hb'
    omega
  · obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp (Y.min'_mem hY)
    refine ⟨(-xmin, -ymin) + b, Finset.mem_image_of_mem _ hb, ?_⟩
    change -ymin + b.2 = 0
    change b.2 = ymin at hb'
    omega
  · obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp (X.max'_mem hX)
    refine ⟨(-xmin, -ymin) + b, Finset.mem_image_of_mem _ hb, ?_⟩
    change -xmin + b.1 + 1 = _
    change b.1 = xmax at hb'
    omega
  · obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp (Y.max'_mem hY)
    refine ⟨(-xmin, -ymin) + b, Finset.mem_image_of_mem _ hb, ?_⟩
    change -ymin + b.2 + 1 = _
    change b.2 = ymax at hb'
    omega

private lemma animal_spec (k : ℕ) (A : Shape) (hA : A ∈ animals k) :
    A.card = k ∧ ∃ w h, Tight A w h := by
  induction k generalizing A with
  | zero => simp [animals] at hA
  | succ k ih =>
    cases k with
    | zero =>
      have he : A = {(0, 0)} := Finset.mem_singleton.mp hA
      subst A
      refine ⟨rfl, 1, 1, ?_⟩
      constructor <;> simp
    | succ k =>
      obtain ⟨B, hB, hAB⟩ := Finset.mem_biUnion.mp hA
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hAB
      have hzB : z ∉ B := (Finset.mem_sdiff.mp hz).2
      refine ⟨?_, canonical_bounds _ (Finset.insert_nonempty _ _)⟩
      unfold canon
      rw [shift_card, Finset.card_insert_of_notMem hzB, (ih B hB).1]

private lemma animal_tight {k : ℕ} {A : Shape} (hA : A ∈ animals k) :
    Tight A (sides A).1 (sides A).2 := by
  classical
  have h := (animal_spec k A hA).2
  unfold sides
  rw [dif_pos h]
  exact h.choose_spec.choose_spec

private lemma prescribed_real {V : Type} [Fintype V] (p : unitInterval)
    (S T : Finset V) (hST : Disjoint S T) :
    (siteLaw p).real {ω | prescribed S T ω} =
      (p : ℝ)^S.card * (1 - (p : ℝ))^T.card := by
  classical
  let b : V → Set Bool := fun i => if i ∈ S then {true} else if i ∈ T then {false} else univ
  have he : {ω | prescribed S T ω} = Set.pi univ b := by
    ext ω
    change prescribed S T ω ↔ ω ∈ Set.pi univ b
    simp only [prescribed, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨hS, hT⟩ i
      by_cases hs : i ∈ S
      · simpa [b, hs] using hS i hs
      · by_cases ht : i ∈ T
        · simpa [b, hs, ht] using hT i ht
        · simp [b, hs, ht]
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · simpa [b, hi] using h i
      · have hn : i ∉ S := fun hs => Finset.disjoint_left.mp hST hs hi
        simpa [b, hn, hi] using h i
  rw [he, measureReal_def, siteLaw, Measure.pi_pi, ENNReal.toReal_prod]
  change (∏ i, (bernoulliMeasure true false p).real (b i)) = _
  have hb (i : V) : (bernoulliMeasure true false p).real (b i) =
      (if i ∈ S then (p : ℝ) else 1) * (if i ∈ T then 1 - (p : ℝ) else 1) := by
    by_cases hs : i ∈ S
    · have ht : i ∉ T := fun ht => Finset.disjoint_left.mp hST hs ht
      simp [b, hs, ht]
    · by_cases ht : i ∈ T <;> simp [b, hs, ht]
  simp_rw [hb]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private noncomputable def interiorPlacements (L w h : ℕ) : Shape :=
  (Finset.Ico (1 : ℤ) ((L : ℤ) - w)) ×ˢ (Finset.Ico (1 : ℤ) ((L : ℤ) - h))

private lemma interior_subset (L w h : ℕ) :
    interiorPlacements L w h ⊆ placements L w h := by
  intro d hd
  simp only [interiorPlacements, Finset.mem_product, Finset.mem_Ico] at hd
  simp only [placements, Finset.mem_product, Finset.mem_Ico]
  omega

private lemma shift_inside_window {L w h : ℕ} {A : Shape} {d : Site}
    (hA : Tight A w h) (hd : d ∈ interiorPlacements L w h) :
    shift d A ⊆ window L ∧ shift d (boundary A) ⊆ window L := by
  simp only [interiorPlacements, Finset.mem_product, Finset.mem_Ico] at hd
  constructor
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    have ha' := hA.box a ha
    simp only [window, Finset.mem_product, Finset.mem_Ico, Prod.fst_add, Prod.snd_add]
    omega
  · intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a, ha, hab⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hb).1
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hab
    have ha' := hA.box a ha
    have hv' : -1 ≤ v.1 ∧ v.1 ≤ 1 ∧ -1 ≤ v.2 ∧ v.2 ≤ 1 := by
      simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [window, Finset.mem_product, Finset.mem_Ico, Prod.fst_add, Prod.snd_add]
    omega

private lemma event_real_bulk {L w h : ℕ} {A : Shape} {d : Site}
    (p : unitInterval) (hA : Tight A w h) (hd : d ∈ interiorPlacements L w h) :
    (siteLaw p).real (event L A d) = (p : ℝ)^A.card * (1 - (p : ℝ))^(boundary A).card := by
  classical
  obtain ⟨hS, hT⟩ := shift_inside_window hA hd
  unfold event
  rw [prescribed_real]
  · simp only [Finset.card_subtype, Finset.filter_eq_self.mpr hS, Finset.filter_eq_self.mpr hT,
      shift_card]
  · refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    have hx := (Finset.mem_subtype.mp hx)
    have hx' := (Finset.mem_subtype.mp hx')
    obtain ⟨a, ha, ea⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, eb⟩ := Finset.mem_image.mp hx'
    have hab := add_left_cancel (ea.trans eb.symm)
    exact (Finset.mem_sdiff.mp hb).2 (hab ▸ ha)

private lemma mean_as_sum (k L : ℕ) (p : unitInterval) :
    meanCount k p L = ∑ A ∈ animals k, ∑ d ∈ placements L (sides A).1 (sides A).2,
      (siteLaw p).real (event L A d) := by
  classical
  let μ : Measure ((window L) → Bool) := siteLaw p
  haveI : IsProbabilityMeasure μ := by unfold μ siteLaw; infer_instance
  have hm (A : Shape) (d : Site) : MeasurableSet (event L A d) := MeasurableSet.of_discrete
  have hi (A : Shape) (d : Site) :
      Integrable ((event L A d).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (hm A d)
  have hcount (ω : (window L) → Bool) :
      (countAt k L ω : ℝ) =
        ∑ A ∈ animals k, ∑ d ∈ placements L (sides A).1 (sides A).2,
          (event L A d).indicator (fun _ => (1 : ℝ)) ω := by
    simp only [countAt, Nat.cast_sum, Finset.natCast_card_filter, Set.indicator_apply]
  simp only [meanCount, hcount]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl (fun d _ => integral_indicator_one (hm A d))
    · exact fun d _ => hi A d
  · exact fun A _ => integrable_finsetSum _ (fun d _ => hi A d)

private lemma normalized_rect (a b : ℝ) :
    Tendsto (fun L : ℕ => ((L : ℝ) - a) * ((L : ℝ) - b) / (L : ℝ)^2)
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun L : ℕ => (L : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun L : ℕ => 1 - a * (L : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul a)
  have hb : Tendsto (fun L : ℕ => 1 - b * (L : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul b)
  have hc : Tendsto (fun L : ℕ => (1 - a * (L : ℝ)⁻¹) * (1 - b * (L : ℝ)⁻¹))
      atTop (𝓝 1) := by simpa using ha.mul hb
  refine hc.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  field_simp

private lemma cast_toNat_real (z : ℤ) (hz : 0 ≤ z) : (z.toNat : ℝ) = (z : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg hz

private lemma bulk_card_limit (w h : ℕ) :
    Tendsto (fun L : ℕ => ((interiorPlacements L w h).card : ℝ) / (L : ℝ)^2)
      atTop (𝓝 1) := by
  refine (normalized_rect ((w : ℝ) + 1) ((h : ℝ) + 1)).congr' ?_
  filter_upwards [eventually_ge_atTop (w + h + 1)] with L hL
  simp only [interiorPlacements, Finset.card_product, Int.card_Ico, Nat.cast_mul]
  have hw : 0 ≤ (L : ℤ) - w - 1 := by omega
  have hh : 0 ≤ (L : ℤ) - h - 1 := by omega
  rw [cast_toNat_real _ hw, cast_toNat_real _ hh]
  push_cast
  ring

private lemma outer_card_limit (w h : ℕ) :
    Tendsto (fun L : ℕ => ((placements L w h).card : ℝ) / (L : ℝ)^2)
      atTop (𝓝 1) := by
  refine (normalized_rect ((w : ℝ) - 1) ((h : ℝ) - 1)).congr' ?_
  filter_upwards [eventually_ge_atTop (w + h + 1)] with L hL
  simp only [placements, Finset.card_product, Int.card_Ico, sub_zero, Nat.cast_mul]
  have hw : 0 ≤ (L : ℤ) + 1 - w := by omega
  have hh : 0 ≤ (L : ℤ) + 1 - h := by omega
  rw [cast_toNat_real _ hw, cast_toNat_real _ hh]
  push_cast
  ring

private lemma placement_limit (p : unitInterval) {k : ℕ} {A : Shape}
    (hA : A ∈ animals k) :
    Tendsto (fun L : ℕ =>
      (∑ d ∈ placements L (sides A).1 (sides A).2, (siteLaw p).real (event L A d)) / (L : ℝ)^2)
      atTop (𝓝 ((p : ℝ)^k * (1 - (p : ℝ))^(boundary A).card)) := by
  classical
  let μ (L : ℕ) : Measure ((window L) → Bool) := siteLaw p
  haveI (L : ℕ) : IsProbabilityMeasure (μ L) := by unfold μ siteLaw; infer_instance
  let w := (sides A).1
  let h := (sides A).2
  let a : ℝ := (p : ℝ)^k * (1 - (p : ℝ))^(boundary A).card
  have hbulk : ∀ L d, d ∈ interiorPlacements L w h → (μ L).real (event L A d) = a := by
    intro L d hd
    rw [event_real_bulk p (animal_tight hA) hd, (animal_spec k A hA).1]
  let lo (L : ℕ) := ((interiorPlacements L w h).card : ℝ) / (L : ℝ)^2 * a
  let hi (L : ℕ) := lo L + ((placements L w h).card / (L : ℝ)^2 -
    (interiorPlacements L w h).card / (L : ℝ)^2)
  have hlo : Tendsto lo atTop (𝓝 a) := by
    simpa [lo] using (bulk_card_limit w h).mul_const a
  have hhi : Tendsto hi atTop (𝓝 a) := by
    simpa [hi] using hlo.add ((outer_card_limit w h).sub (bulk_card_limit w h))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
  · intro L
    have heq : ∑ d ∈ interiorPlacements L w h, (μ L).real (event L A d) =
        ((interiorPlacements L w h).card : ℝ) * a := by
      rw [Finset.sum_congr rfl (fun d hd => hbulk L d hd), Finset.sum_const, nsmul_eq_mul]
    change lo L ≤ (∑ d ∈ placements L w h, (μ L).real (event L A d)) / (L : ℝ)^2
    change ((interiorPlacements L w h).card : ℝ) / (L : ℝ)^2 * a ≤ _
    rw [div_mul_eq_mul_div, ← heq]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (interior_subset L w h) (by intros; positivity))
      (sq_nonneg _)
  · intro L
    let S := interiorPlacements L w h
    let T := placements L w h
    have hST : S ⊆ T := interior_subset L w h
    have hcard : ((T \ S).card : ℝ) = T.card - (S.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hST, Nat.cast_sub (Finset.card_le_card hST)]
    have heq : ∑ d ∈ S, (μ L).real (event L A d) = (S.card : ℝ) * a := by
      rw [Finset.sum_congr rfl (fun d hd => hbulk L d hd), Finset.sum_const, nsmul_eq_mul]
    have hbound : ∑ d ∈ T \ S, (μ L).real (event L A d) ≤ ((T \ S).card : ℝ) := by
      simpa using Finset.sum_le_sum (s := T \ S) (g := fun _ => (1 : ℝ))
        (fun d _ => measureReal_le_one (μ := μ L) (s := event L A d))
    change (∑ d ∈ T, (μ L).real (event L A d)) / (L : ℝ)^2 ≤
      S.card / (L : ℝ)^2 * a + (T.card / (L : ℝ)^2 - S.card / (L : ℝ)^2)
    rw [← Finset.sum_sdiff hST, heq, div_mul_eq_mul_div, ← sub_div, ← add_div, ← hcard]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

private lemma mean_limit (k : ℕ) (p : unitInterval) :
    Tendsto (fun L : ℕ => meanCount k p L / (L : ℝ)^2) atTop (𝓝 (density k p)) := by
  unfold density
  refine (tendsto_finsetSum (animals k) (fun A hA => placement_limit p hA)).congr' ?_
  exact Eventually.of_forall (fun L => by dsimp only; rw [mean_as_sum, Finset.sum_div])

private def perimeterCounts (k : ℕ) : Multiset ℕ :=
  (animals k).val.map fun A => (boundary A).card

private lemma counts_one : perimeterCounts 1 = {8} := by decide
private lemma counts_two :
    perimeterCounts 2 = Multiset.replicate 2 10 + Multiset.replicate 2 12 := by decide
private lemma counts_three :
    perimeterCounts 3 = Multiset.replicate 6 12 + Multiset.replicate 8 14 +
      Multiset.replicate 4 15 + Multiset.replicate 2 16 := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private lemma counts_four :
    perimeterCounts 4 = {12} + Multiset.replicate 18 14 + Multiset.replicate 8 15 +
      Multiset.replicate 28 16 + Multiset.replicate 21 17 + Multiset.replicate 24 18 +
      Multiset.replicate 8 19 + Multiset.replicate 2 20 := by decide

private lemma density_eq (k : ℕ) (p : ℝ) :
    density k p = p^k * ((perimeterCounts k).map (fun b => (1 - p)^b)).sum := by
  simp only [density, perimeterCounts, Finset.sum_eq_multiset_sum, Multiset.map_map,
    Function.comp_def, Multiset.sum_map_mul_left]

private lemma density_comparison (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) : density (k+1) p < density k p := by
  let q := 1 - p
  have hq : 0 < q := sub_pos.mpr hp'
  interval_cases k
  · have hpositive : 0 < p^1 * q^8 *
        (1 * q^0 * p^5 + 5 * q^1 * p^4 + 8 * q^2 * p^3 + 6 * q^3 * p^2 + 1 * q^4 * p^1 + 1 * q^5 * p^0) := by positivity
    have heq : density 1 p - density 2 p = p^1 * q^8 *
        (1 * q^0 * p^5 + 5 * q^1 * p^4 + 8 * q^2 * p^3 + 6 * q^3 * p^2 + 1 * q^4 * p^1 + 1 * q^5 * p^0) := by
      rw [density_eq, density_eq, counts_one, counts_two]
      simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
        Multiset.sum_replicate, Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul]
      dsimp [q]
      ring
    exact sub_pos.mp (heq.symm ▸ hpositive)
  · have hpositive : 0 < p^2 * q^10 *
        (2 * q^0 * p^7 + 14 * q^1 * p^6 + 38 * q^2 * p^5 + 56 * q^3 * p^4 + 46 * q^4 * p^3 + 18 * q^5 * p^2 + 4 * q^6 * p^1 + 4 * q^7 * p^0) := by positivity
    have heq : density 2 p - density 3 p = p^2 * q^10 *
        (2 * q^0 * p^7 + 14 * q^1 * p^6 + 38 * q^2 * p^5 + 56 * q^3 * p^4 + 46 * q^4 * p^3 + 18 * q^5 * p^2 + 4 * q^6 * p^1 + 4 * q^7 * p^0) := by
      rw [density_eq, density_eq, counts_two, counts_three]
      simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
        Multiset.sum_replicate, Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul]
      dsimp [q]
      ring
    exact sub_pos.mp (heq.symm ▸ hpositive)
  · have hpositive : 0 < p^3 * q^12 *
        (5 * q^0 * p^9 + 46 * q^1 * p^8 + 178 * q^2 * p^7 + 392 * q^3 * p^6 + 542 * q^4 * p^5 + 477 * q^5 * p^4 + 251 * q^6 * p^3 + 77 * q^7 * p^2 + 34 * q^8 * p^1 + 20 * q^9 * p^0) := by positivity
    have heq : density 3 p - density 4 p = p^3 * q^12 *
        (5 * q^0 * p^9 + 46 * q^1 * p^8 + 178 * q^2 * p^7 + 392 * q^3 * p^6 + 542 * q^4 * p^5 + 477 * q^5 * p^4 + 251 * q^6 * p^3 + 77 * q^7 * p^2 + 34 * q^8 * p^1 + 20 * q^9 * p^0) := by
      rw [density_eq, density_eq, counts_three, counts_four]
      simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
        Multiset.sum_replicate, Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul]
      dsimp [q]
      ring
    exact sub_pos.mp (heq.symm ▸ hpositive)

end OMA.P_mo_306974


open OMA.P_mo_306974 OMA.S_mo_306974 AnimalBulk Filter in
theorem OMA.solution : type_of% @OMA.S_mo_306974.main := by
  refine ⟨mean_limit, ?_⟩
  intro p hp hp' k hk hk'
  have h := density_comparison p hp hp' k hk hk'
  refine ⟨h, ?_⟩
  filter_upwards
    [(mean_limit (k+1) p).eventually_lt (mean_limit k p) h, eventually_ge_atTop (1 : ℕ)]
    with L hL hpos
  have hpos' : 0 < (L : ℝ)^2 := by positivity
  exact (div_lt_div_iff_of_pos_right hpos').mp hL
