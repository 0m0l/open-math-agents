import OMAReductions.R_Green69_green_69_R4

/-! Line spectrum for the reduction of Ben Green's problem 69 in PR #179312.
Partition ordered pairs by their unique spanned line. -/
namespace GreenSpectrum

open Finset
open scoped Classical

abbrev Point := ℝ × ℝ
abbrev Flat := AffineSubspace ℝ Point

private noncomputable def spanPair (e : Point × Point) : Flat := line[ℝ, e.1, e.2]

private noncomputable def onLine (A : Finset Point) (L : Flat) :=
  A.filter fun x => x ∈ L

private lemma endpoints {A : Finset Point} {x y : Point} (hx : x ∈ A) (hy : y ∈ A) :
    ({x,y} : Finset Point) ⊆ onLine A (spanPair (x,y)) := by
  classical
  refine Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)
  · exact mem_filter.mpr ⟨hx, left_mem_affineSpan_pair ℝ x y⟩
  · exact mem_filter.mpr ⟨hy, right_mem_affineSpan_pair ℝ x y⟩

private lemma third_iff {A : Finset Point} {x y : Point} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    (∃ z ∈ A, z ≠ x ∧ z ≠ y ∧ z ∈ line[ℝ,x,y]) ↔ (onLine A (spanPair (x,y))).card ≠ 2 := by
  classical
  have sub := endpoints hx hy
  have size := Finset.card_pair hxy
  constructor
  · rintro ⟨z,hz,hzx,hzy,hL⟩ heq
    have equal := Finset.eq_of_subset_of_card_le sub (heq.trans size.symm).le
    have h : z ∈ onLine A (spanPair (x,y)) := mem_filter.mpr ⟨hz,hL⟩
    rw [← equal] at h
    simp [hzx,hzy] at h
  · intro hne
    have lower := card_le_card sub
    obtain ⟨z,hz,hout⟩ := exists_mem_notMem_of_card_lt_card (show ({x,y} : Finset Point).card <
      (onLine A (spanPair (x,y))).card by omega)
    obtain ⟨hzA,hzL⟩ := mem_filter.mp hz
    simp only [mem_insert,mem_singleton,not_or] at hout
    exact ⟨z,hzA,hout.1,hout.2,hzL⟩

private lemma fiber {A : Finset Point} {L : Flat} (hL : L ∈ A.offDiag.image spanPair) :
    A.offDiag.filter (fun e => spanPair e = L) = (onLine A L).offDiag := by
  classical
  obtain ⟨⟨p,q⟩,_,rfl⟩ := mem_image.mp hL
  ext ⟨x,y⟩
  simp only [mem_filter,mem_offDiag,onLine]
  constructor
  · rintro ⟨⟨hx,hy,hxy⟩,he⟩
    exact ⟨⟨hx,he ▸ left_mem_affineSpan_pair ℝ x y⟩,
      ⟨hy,he ▸ right_mem_affineSpan_pair ℝ x y⟩,hxy⟩
  · rintro ⟨⟨hx,hxL⟩,⟨hy,hyL⟩,hxy⟩
    exact ⟨⟨hx,hy,hxy⟩,affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hxy⟩

private lemma counts {A : Finset Point} {k : ℕ} (hc : Green69.AtMostOnLine k A)
    {L : Flat} (hL : L ∈ A.offDiag.image spanPair) : 2 ≤ (onLine A L).card ∧ (onLine A L).card ≤ k := by
  classical
  obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp hL
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp he
  refine ⟨(Finset.card_pair hne).symm.le.trans (card_le_card (endpoints hx hy)), ?_⟩
  apply hc _ (filter_subset _ _)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x,y -ᵥ x,fun p hp => ?_⟩
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp hp).2
  exact ⟨t,by simp [AffineMap.lineMap_apply]⟩

private def pairs (n : ℕ) := n * (n-1)

private lemma off_card {α : Type} (s : Finset α) : s.offDiag.card = pairs s.card := by
  simp [pairs,Finset.offDiag_card,Nat.mul_sub_left_distrib]

theorem spectrum : OMA.R_Green69_green_69_R4.H2 := by
  classical
  intro k _ A hcap
  let lines := A.offDiag.image spanPair
  let r := fun L : Flat => (onLine A L).card
  let level := fun j : ℕ => lines.filter (fun L => r L = j)
  let rich := lines.filter (fun L => 4 ≤ r L)
  have off : (A ×ˢ A).filter (fun e => e.1 ≠ e.2) = A.offDiag := by
    ext e
    simp only [mem_filter, mem_product,mem_offDiag,and_assoc]
  dsimp only
  rw [off]
  change 3 + (∑ L ∈ rich, (r L - 3)) ≤ (level 2).card → _
  intro mel
  change Green69.numPairsWithThird A + 2 * (level 2).card = pairs A.card ∧
    (∑ L ∈ rich, pairs (r L)) ≤ pairs k * ((level 2).card - 3) ∧
    pairs A.card ≤ 6 * (level 3).card + (pairs k + 2) * (level 2).card ∧
    (k = 4 → 14 * (level 4).card + 6 * (level 3).card + 6 ≤ pairs A.card)
  have bounds (L) (hL : L ∈ lines) : 2 ≤ r L ∧ r L ≤ k := counts hcap hL
  have fiberCount (L) (hL : L ∈ lines) :
      (A.offDiag.filter fun e => spanPair e = L).card = pairs (r L) := by
    rw [fiber hL,off_card]
  have total : pairs A.card = ∑ L ∈ lines, pairs (r L) := by
    rw [← off_card, Finset.card_eq_sum_card_image spanPair A.offDiag]
    exact sum_congr rfl fiberCount
  have levelSum (j : ℕ) : (∑ L ∈ level j, pairs (r L)) = (level j).card * pairs j :=
    sum_const_nat fun L hL => congrArg pairs (mem_filter.mp hL).2
  have twos : (A.offDiag.filter fun e => r (spanPair e) = 2).card = 2 * (level 2).card := by
    have members : A.offDiag.filter (fun e => r (spanPair e) = 2) =
        A.offDiag.filter (fun e => spanPair e ∈ level 2) := by
      apply filter_congr
      intro e he
      simp [level,lines,mem_image_of_mem spanPair he]
    rw [members, ← sum_card_fiberwise_eq_card_filter, ← Nat.mul_comm]
    calc
      _ = ∑ L ∈ level 2, pairs (r L) := sum_congr rfl fun L hL => fiberCount L (mem_filter.mp hL).1
      _ = _ := levelSum 2
  have counted : Green69.numPairsWithThird A =
      (A.offDiag.filter fun e => r (spanPair e) ≠ 2).card := by
    unfold Green69.numPairsWithThird
    congr 1
    ext ⟨x,y⟩
    simp only [mem_filter,mem_product,mem_offDiag]
    constructor
    · rintro ⟨⟨hx,hy⟩,hxy,h⟩
      exact ⟨⟨hx,hy,hxy⟩,(third_iff hx hy hxy).mp h⟩
    · rintro ⟨⟨hx,hy,hxy⟩,h⟩
      exact ⟨⟨hx,hy⟩,hxy,(third_iff hx hy hxy).mpr h⟩
  have splitSum : pairs A.card = 2 * (level 2).card + 6 * (level 3).card + ∑ L ∈ rich, pairs (r L) := by
    rw [total, Nat.mul_comm 2, Nat.mul_comm 6]
    change _ = (level 2).card * pairs 2 + (level 3).card * pairs 3 + _
    rw [← levelSum 2, ← levelSum 3]
    simp only [level,rich,Finset.sum_filter,← Finset.sum_add_distrib]
    refine sum_congr rfl fun L hL => ?_
    have h := (bounds L hL).1
    by_cases h2 : r L = 2
    · simp [h2]
    by_cases h3 : r L = 3
    · simp [h3]
    simp [h2,h3,show 4 ≤ r L by omega]
  have richBound : (∑ L ∈ rich, pairs (r L)) ≤ pairs k * ((level 2).card - 3) := calc
    _ ≤ ∑ L ∈ rich, pairs k * (r L - 3) := by
      apply sum_le_sum
      intro L hL
      obtain ⟨hmem,h4⟩ := mem_filter.mp hL
      have hk := (bounds L hmem).2
      exact (Nat.mul_le_mul hk (Nat.sub_le_sub_right hk 1)).trans
        (Nat.le_mul_of_pos_right _ (by omega))
    _ = pairs k * ∑ L ∈ rich, (r L - 3) := (Finset.mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_,richBound,?_,?_⟩
  · rw [counted,← twos,← off_card,Nat.add_comm]
    exact Finset.card_filter_add_card_filter_not ..
  · have hu := richBound.trans (Nat.mul_le_mul_left (pairs k) (Nat.sub_le (level 2).card 3))
    rw [Nat.add_mul]
    omega
  · intro hk
    have eqRich : rich = level 4 := by
      ext L
      simp only [rich,level,mem_filter]
      have := bounds L
      grind
    have ex : (∑ L ∈ rich, (r L - 3)) = (level 4).card := by
      rw [eqRich]
      simpa using (sum_const_nat (m := 1) (s := level 4) (f := fun L => r L - 3)
        (fun L hL => by rw [(mem_filter.mp hL).2]))
    rw [eqRich,levelSum] at splitSum
    rw [ex] at mel
    change pairs A.card = _ + (level 4).card * 12 at splitSum
    omega

end GreenSpectrum

theorem OMA.solution : OMA.R_Green69_green_69_R4.H2 := GreenSpectrum.spectrum
