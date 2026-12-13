import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H2_R1

/-!
Separate stability from a weighted secant inequality. On the boundary, each
ordered pair missing the core and each unit of excess in a rich fibre
contribute one mixed ordinary line in aggregate. Clean missed secants
contribute once more as distinct external lines. The counting proof below
adapts the R2 disjointness argument to allow arbitrary rich fibres.
-/
namespace OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H2_R1_H1_R1

open Finset EuclideanGeometry OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2
open scoped Classical

/-- Stability below four fifths. In the balanced case a bounded deletion
leaves the off-line set in general position. -/
def H1 : Prop := ∃ B N : ℕ, ∀ s : Finset ℝ², N ≤ s.card → Odd s.card →
    ¬ Collinear ℝ (s : Set ℝ²) → 5 * (ordinaryLines s).card ≤ 4 * s.card →
    ∃ a b : ℝ², (∃ p ∈ s, p ∉ line[ℝ, a, b]) ∧
      (let A := s.filter (· ∈ line[ℝ, a, b])
       let T := s.filter (· ∉ line[ℝ, a, b])
       T.card ≤ A.card ∨ (T.card = A.card + 1 ∧
         ∃ U ⊆ T, T.card ≤ U.card + B ∧
           ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, p ≠ q → r ∈ line[ℝ, p, q] → r = p ∨ r = q))

/-- Sparse secant inequality for bounded perturbations of general position.
Only the case with an actual triple and small total defect remains. -/
def H2 : Prop := ∀ B : ℕ, ∃ M : ℕ, ∀ (a b : ℝ²) (A T : Finset ℝ²),
    M ≤ A.card → (∀ x ∈ A, x ∈ line[ℝ, a, b]) → (∀ x ∈ T, x ∉ line[ℝ, a, b]) →
    T.card = A.card + 1 →
    (∃ U ⊆ T, T.card ≤ U.card + B ∧
      ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, p ≠ q → r ∈ line[ℝ, p, q] → r = p ∨ r = q) →
    (∃ p ∈ T, ∃ q ∈ T, ∃ r ∈ T, p ≠ q ∧ r ∈ line[ℝ, p, q] ∧ r ≠ p ∧ r ≠ q) →
    let missing := (T.offDiag.filter (fun x => ∀ y ∈ A, y ∉ line[ℝ, x.1, x.2])).card
    let excess := ∑ x ∈ A, ∑ l ∈ (T.image (fun p => line[ℝ, x, p])).filter
      (fun l => 3 ≤ (T.filter (· ∈ l)).card),
        (T.filter (· ∈ l)).card * ((T.filter (· ∈ l)).card - 2)
    let clean := ((T.offDiag.filter (fun xx_ => (∀ a ∈ A, a ∉ line[ℝ, xx_.1, xx_.2]) ∧
      ∀ z ∈ T, z ∈ line[ℝ, xx_.1, xx_.2] → z = xx_.1 ∨ z = xx_.2))).image (fun x => line[ℝ, x.1, x.2])
    2 * (missing + excess) < 3 * A.card →
      3 * (A.card / 2) ≤ clean.card + (missing + excess)

/-- The two disjoint families of ordinary lines. -/
def H3 : Prop := ∀ (s : Finset ℝ²) (L : AffineSubspace ℝ ℝ²),
    let A := s.filter (· ∈ L)
    let T := s.filter (· ∉ L)
    let clean := ((T.offDiag.filter (fun xx_ => (∀ a ∈ A, a ∉ line[ℝ, xx_.1, xx_.2]) ∧
      ∀ z ∈ T, z ∈ line[ℝ, xx_.1, xx_.2] → z = xx_.1 ∨ z = xx_.2))).image (fun x => line[ℝ, x.1, x.2])
    clean.card + ∑ a ∈ A, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card ≤ (ordinaryLines s).card

theorem counting : H3 := by
  intro s L
  let A := s.filter (· ∈ L)
  let T := s.filter (· ∉ L)
  have hA : ∀ a ∈ A, a ∈ L := fun a ha => (mem_filter.mp ha).2
  have hT : ∀ p ∈ T, p ∉ L := fun p hp => (mem_filter.mp hp).2
  have hAs : ∀ a ∈ A, a ∈ s := fun a ha => (mem_filter.mp ha).1
  have hTs : ∀ p ∈ T, p ∈ s := fun p hp => (mem_filter.mp hp).1
  let outOrd := ((T.offDiag.filter (fun xx_ => (∀ a ∈ A, a ∉ line[ℝ, xx_.1, xx_.2]) ∧
      ∀ z ∈ T, z ∈ line[ℝ, xx_.1, xx_.2] → z = xx_.1 ∨ z = xx_.2))).image (fun x => line[ℝ, x.1, x.2])
  have hdisj_iso : (A : Set ℝ²).PairwiseDisjoint ((fun (zz0 : ℝ²) => (((T.image (fun pp_ => line[ℝ, zz0, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1)))) := by
    intro a₁ ha₁ a₂ ha₂ hne
    apply Finset.disjoint_left.mpr
    intro l hl₁ hl₂
    obtain ⟨p₁, hp₁T, rfl⟩ := mem_linesThrough_iff.mp (mem_filter.mp hl₁).1
    obtain ⟨p₂, hp₂T, heq⟩ := mem_linesThrough_iff.mp (mem_filter.mp hl₂).1
    have ha₂l : a₂ ∈ line[ℝ, a₁, p₁] := heq ▸ left_mem_affineSpan_pair ℝ a₂ p₂
    have ha₂l' : a₂ ∈ line[ℝ, p₁, a₁] := by
      rwa [AffineSubspace.affineSpan_pair_comm]
    exact hne (unique_core L (hT p₁ hp₁T) (hA a₁ ha₁) (hA a₂ ha₂) ha₂l').symm
  have hdisj_out_iso : Disjoint outOrd (A.biUnion ((fun (zz0 : ℝ²) => (((T.image (fun pp_ => line[ℝ, zz0, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))))) := by
    apply Finset.disjoint_left.mpr
    intro l hl₁ hl₂
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hl₁
    obtain ⟨a, haA, hla⟩ := mem_biUnion.mp hl₂
    obtain ⟨p, hpT, heq⟩ := mem_linesThrough_iff.mp (mem_filter.mp hla).1
    have hal : a ∈ line[ℝ, x.1, x.2] := heq ▸ left_mem_affineSpan_pair ℝ a p
    exact (mem_filter.mp hx).2.1 a haA hal
  have hiso_sub : A.biUnion ((fun (zz0 : ℝ²) => (((T.image (fun pp_ => line[ℝ, zz0, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1)))) ⊆ ordinaryLines s := by
    intro l hl
    obtain ⟨a, haA, hla⟩ := mem_biUnion.mp hl
    obtain ⟨hlT, hcard1⟩ := mem_filter.mp hla
    obtain ⟨p, hpT, rfl⟩ := mem_linesThrough_iff.mp hlT
    have hap : a ≠ p := fun h => hT p hpT (h ▸ hA a haA)
    apply mem_ordinaryLines.mpr
    refine ⟨⟨a, hAs a haA, p, hTs p hpT, hap, rfl⟩, ?_⟩
    have hpair : s.filter (· ∈ line[ℝ, a, p]) = {a, p} := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxs, hxl⟩ := mem_filter.mp hx
        by_cases hxL : x ∈ L
        · have hxl' : x ∈ line[ℝ, p, a] := by rwa [AffineSubspace.affineSpan_pair_comm]
          have eq := unique_core L (hT p hpT) (hA a haA) hxL hxl'
          simp [eq]
        · have hxfib : x ∈ (T.filter (· ∈ line[ℝ, a, p])) :=
            mem_filter.mpr ⟨mem_filter.mpr ⟨hxs, hxL⟩, hxl⟩
          have hpfib : p ∈ (T.filter (· ∈ line[ℝ, a, p])) :=
            mem_filter.mpr ⟨hpT, right_mem_affineSpan_pair ℝ a p⟩
          have eq : x = p := Finset.card_le_one.mp (le_of_eq hcard1) x hxfib p hpfib
          simp [eq]
      · intro hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨hAs x haA, left_mem_affineSpan_pair ℝ x p⟩
        · obtain rfl := Finset.mem_singleton.mp hx
          exact mem_filter.mpr ⟨hTs x hpT, right_mem_affineSpan_pair ℝ a x⟩
    rw [hpair]; simp [hap]
  have hout_sub : outOrd ⊆ ordinaryLines s := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
    obtain ⟨hxoff, hnoA, hclean⟩ := mem_filter.mp hx
    obtain ⟨hx1T, hx2T, hxne⟩ := mem_offDiag.mp hxoff
    apply mem_ordinaryLines.mpr
    refine ⟨⟨x.1, hTs x.1 hx1T, x.2, hTs x.2 hx2T, hxne, rfl⟩, ?_⟩
    have hpair : s.filter (· ∈ line[ℝ, x.1, x.2]) = {x.1, x.2} := by
      ext z
      constructor
      · intro hz
        obtain ⟨hzs, hzl⟩ := mem_filter.mp hz
        by_cases hzL : z ∈ L
        · exfalso
          exact hnoA z (mem_filter.mpr ⟨hzs, hzL⟩) hzl
        · have hzT : z ∈ T := mem_filter.mpr ⟨hzs, hzL⟩
          rcases hclean z hzT hzl with rfl | rfl <;> simp
      · intro hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨hTs x.1 hx1T, left_mem_affineSpan_pair ℝ x.1 x.2⟩
        · obtain rfl := Finset.mem_singleton.mp hz
          exact mem_filter.mpr ⟨hTs x.2 hx2T, right_mem_affineSpan_pair ℝ x.1 x.2⟩
    rw [hpair]; simp [hxne]
  have hord_ge : outOrd.card + ∑ a ∈ A, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card ≤ (ordinaryLines s).card := by
    rw [← card_biUnion hdisj_iso, ← card_union_of_disjoint hdisj_out_iso]
    exact card_le_card (union_subset hout_sub hiso_sub)
  exact hord_ge

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H2_R1.H1 := by
  rintro ⟨B, N, hstab⟩ hsec hcount
  obtain ⟨M, hM⟩ := hsec B
  apply odd_config_iff.mpr
  refine ⟨max 3 (max N (2 * M + 1)), by omega, ?_⟩
  intro s hs hodd hcol
  by_contra! hfew
  obtain ⟨a,b,⟨p,hp,hoff⟩,h⟩ := hstab s (by omega) hodd hcol (by omega)
  let L := line[ℝ, a, b]
  let A := s.filter (· ∈ L)
  let T := s.filter (· ∉ L)
  have hsplit : A.card + T.card = s.card := card_filter_add_card_filter_not _
  have hT : 0 < T.card := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hoff⟩⟩
  rcases h with hm | ⟨he, hu⟩
  · change T.card ≤ A.card at hm

    have hmix := mixed_secant_bound s L
    change T.card * (A.card - (T.card - 1)) ≤ _ at hmix
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    have hsub : A.card - (T.card - 1) = d + 1 := by omega
    rw [hsub] at hmix
    have hdiv2 : 3 * (s.card / 4) ≤ s.card - 1 := three_mul_div_four_le_pred_of_odd hodd
    rcases hodd with ⟨k, hk⟩
    have hT1 : 1 ≤ T.card := by omega
    have hd1 : 1 ≤ d := by omega
    have hge0 : s.card ≤ T.card * (d + 1) + 1 := by nlinarith [hsplit, hd, hT1, hd1]
    have hge : s.card - 1 ≤ T.card * (d + 1) := by
      simpa using (Nat.sub_le_sub_right hge0 1)
    omega

  · change T.card = A.card + 1 at he
    by_cases hn : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → z ∈ line[ℝ, x, y] → z = x ∨ z = y
    · apply hfew.not_ge
      exact noThreeCollinear_boundary_odd s a b (show s.card = 2 * A.card + 1 by omega) hn
    push Not at hn
    have ha : ∀ x ∈ A, x ∈ L := fun x hx => (mem_filter.mp hx).2
    have ht : ∀ x ∈ T, x ∉ L := fun x hx => (mem_filter.mp hx).2
    have hd := boundary_double_count L ha ht he
    have hc := hcount s L
    have hw := hM a b A T (by omega) ha ht he hu hn
    dsimp only at hc hw
    rw [← hd] at hw
    have hsmall := (Nat.le_add_left _ _).trans hc
    apply hfew.not_ge
    have eq : s.card / 4 = A.card / 2 := by omega
    rw [eq]
    apply le_trans _ hc
    apply hw
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 hsmall)
    omega

end OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H2_R1_H1_R1
