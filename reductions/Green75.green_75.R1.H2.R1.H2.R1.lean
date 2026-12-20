import OMAReductions.R_Green75_green_75_R1_H2_R1

-- Reduction Green75.green_75.R1.H2.R1.H2.R1
-- Credit: @Tharun-IIITB
-- Two distinct median lines through points off a given line each contribute
-- at least 101 points off it, and share at most one of those points.
namespace OMA.R_Green75_green_75_R1_H2_R1_H2_R1

open Green75

-- Helpers from @Satoshi-Kusumoto, through common_point_unique.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c5044aac2dbe191c2c0e39456da6673a1a8ae6b/reductions/Green75.green_75.variants.exists_constant.R2.lean
theorem side_partition (X : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) :
    leftCount X p q + rightCount X p q +
      (X.filter fun x => cross p q x = 0).card = X.card := by
  classical
  let f := cross p q
  change (X.filter fun x => 0 < f x).card +
    (X.filter fun x => f x < 0).card +
    (X.filter fun x => f x = 0).card = X.card
  have hPos := X.card_filter_add_card_filter_not (fun x => 0 < f x)
  have hRest := (X.filter fun x => ¬ 0 < f x).card_filter_add_card_filter_not
    (fun x => f x < 0)
  have hNeg : (X.filter fun x => ¬ 0 < f x ∧ f x < 0) =
      (X.filter fun x => f x < 0) := by
    apply Finset.filter_congr
    intro x _
    exact ⟨And.right, fun hx => ⟨not_lt_of_ge hx.le, hx⟩⟩
  have hZero : (X.filter fun x => ¬ 0 < f x ∧ ¬ f x < 0) =
      (X.filter fun x => f x = 0) := by
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨ha, hb⟩
      exact le_antisymm (le_of_not_gt ha) (le_of_not_gt hb)
    · intro hx
      simp [hx]
  simp only [Finset.filter_filter, hNeg, hZero] at hRest
  omega

theorem open_count_gt {α β : Type*} [TopologicalSpace β]
    (S : Finset α) (f : α → β → ℝ) (hf : ∀ x, Continuous (f x)) (k : ℕ) :
    IsOpen {y : β | k < (S.filter fun x => 0 < f x y).card} := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro y hy
  let T := S.filter fun x => 0 < f x y
  let W : Set β := ⋂ x ∈ T, {z | 0 < f x z}
  have hW : IsOpen W :=
    isOpen_biInter_finset (fun x _ => isOpen_lt continuous_const (hf x))
  have hyW : y ∈ W := by
    simp only [W, Set.mem_iInter, Set.mem_setOf_eq]
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  apply Filter.mem_of_superset (hW.mem_nhds hyW)
  intro z hz
  simp only [W, Set.mem_iInter, Set.mem_setOf_eq] at hz
  have hle : T.card ≤ (S.filter fun x => 0 < f x z).card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hz x hx⟩
  exact lt_of_lt_of_le (show k < T.card from hy) hle

theorem cross_scale (p w q : ℝ × ℝ) (hw : w ≠ p) (hq : q ≠ p)
    (hz : cross p w q = 0) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ x, cross p q x = t * cross p w x := by
  have aux (t : ℝ) (h₁ : q.1 - p.1 = t * (w.1 - p.1))
      (h₂ : q.2 - p.2 = t * (w.2 - p.2)) :
      ∃ t : ℝ, t ≠ 0 ∧ ∀ x, cross p q x = t * cross p w x := by
    refine ⟨t, ?_, ?_⟩
    · intro ht
      rw [ht, zero_mul] at h₁ h₂
      exact hq (Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂))
    · intro x
      unfold cross
      rw [h₁, h₂]
      ring
  by_cases h : w.1 - p.1 = 0
  · have h' : w.2 - p.2 ≠ 0 := by
      intro he
      exact hw (Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp he))
    have hq₁ : q.1 - p.1 = 0 := by
      have hm : (w.2 - p.2) * (q.1 - p.1) = 0 := by
        simpa [cross, h] using hz
      exact (mul_eq_zero.mp hm).resolve_left h'
    refine aux ((q.2 - p.2) / (w.2 - p.2)) ?_ ?_
    · simp [h, hq₁]
    · rw [div_mul_cancel₀ _ h']
  · refine aux ((q.1 - p.1) / (w.1 - p.1)) ?_ ?_
    · rw [div_mul_cancel₀ _ h]
    · rw [div_mul_eq_mul_div]
      apply (eq_div_iff h).2
      calc
        (q.2 - p.2) * (w.1 - p.1) = (w.1 - p.1) * (q.2 - p.2) :=
          mul_comm _ _
        _ = (w.2 - p.2) * (q.1 - p.1) := sub_eq_zero.mp hz
        _ = (q.1 - p.1) * (w.2 - p.2) := mul_comm _ _

theorem median_line {X : Finset (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ X) (hX : 2 ≤ X.card) :
    ∃ q ∈ X, p ≠ q ∧
      2 * leftCount X p q < X.card ∧ 2 * rightCount X p q < X.card := by
  classical
  have scale_counts (w q : ℝ × ℝ) (t : ℝ)
      (hs : ∀ x, cross p q x = t * cross p w x) :
      (0 < t → leftCount X p q = leftCount X p w ∧
        rightCount X p q = rightCount X p w) ∧
      (t < 0 → leftCount X p q = rightCount X p w ∧
        rightCount X p q = leftCount X p w) := by
    constructor <;> intro ht <;> constructor <;>
      simp only [leftCount, rightCount] <;>
      apply congrArg Finset.card <;> apply Finset.filter_congr <;> intro x _
    all_goals simp [hs x, mul_pos_iff, mul_neg_iff, ht, not_lt_of_ge ht.le]
  let flip : ℝ × ℝ → ℝ × ℝ := fun w => (2 * p.1 - w.1, 2 * p.2 - w.2)
  have hflip (w : ℝ × ℝ) :
      leftCount X p (flip w) = rightCount X p w ∧
      rightCount X p (flip w) = leftCount X p w :=
    (scale_counts w (flip w) (-1) (by
      intro x
      dsimp [flip, cross]
      ring)).2 (by norm_num)
  have hSum (w : ℝ × ℝ) : leftCount X p w + rightCount X p w < X.card := by
    have hz : 0 < (X.filter fun x => cross p w x = 0).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, cross_self_left p w⟩⟩
    have hs := side_partition X p w
    omega
  by_cases he : ∃ w : ℝ × ℝ, (X.card - 1) / 2 < leftCount X p w
  · obtain ⟨w, hw⟩ := he
    let P : Set (ℝ × ℝ) := ({p} : Set (ℝ × ℝ))ᶜ
    let U : Set (ℝ × ℝ) := {z | (X.card - 1) / 2 < leftCount X p z}
    let V : Set (ℝ × ℝ) := {z | (X.card - 2) / 2 < rightCount X p z}
    have hc (x : ℝ × ℝ) : Continuous (fun z : ℝ × ℝ => cross p z x) := by
      unfold cross
      exact ((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)
    have hU : IsOpen U :=
      open_count_gt X (fun x z => cross p z x) hc ((X.card - 1) / 2)
    have hV : IsOpen V := by
      simpa only [V, rightCount, neg_pos] using
        open_count_gt X (fun x z => -cross p z x)
          (fun x => (hc x).neg) ((X.card - 2) / 2)
    have hrank : 1 < Module.rank ℝ (ℝ × ℝ) := by
      apply Module.one_lt_rank_of_one_lt_finrank
      norm_num [Module.finrank_prod, CommSemiring.finrank_self]
    have hP : IsPreconnected P :=
      (isConnected_compl_singleton_of_one_lt_rank hrank p).isPreconnected
    have hwp : w ≠ p := by
      intro heq
      subst w
      simpa [leftCount, cross] using hw
    have hfp : flip w ≠ p := by
      intro h
      apply hwp
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      change 2 * p.1 - w.1 = p.1 at h₁
      change 2 * p.2 - w.2 = p.2 at h₂
      exact Prod.ext (by linarith only [h₁]) (by linarith only [h₂])
    have hPU : (P ∩ U).Nonempty := ⟨w, by simpa [P] using hwp, hw⟩
    have hfV : flip w ∈ V := by
      change (X.card - 2) / 2 < rightCount X p (flip w)
      rw [(hflip w).2]
      omega
    have hPV : (P ∩ V).Nonempty := ⟨flip w, by simpa [P] using hfp, hfV⟩
    have hncover : ¬ P ⊆ U ∪ V := by
      intro hcover
      obtain ⟨z, _, hzU, hzV⟩ := hP U V hU hV hcover hPU hPV
      change (X.card - 1) / 2 < leftCount X p z at hzU
      change (X.card - 2) / 2 < rightCount X p z at hzV
      have hs := hSum z
      omega
    obtain ⟨z, hzP, hzUV⟩ := Set.not_subset.mp hncover
    have hzL : ¬ (X.card - 1) / 2 < leftCount X p z :=
      fun h => hzUV (Or.inl h)
    have hzR : ¬ (X.card - 2) / 2 < rightCount X p z :=
      fun h => hzUV (Or.inr h)
    have hzCard : 1 < (X.filter fun x => cross p z x = 0).card := by
      have hs := side_partition X p z
      omega
    obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne hzCard p
    obtain ⟨hqX, hqZero⟩ := Finset.mem_filter.mp hq
    have hzp : z ≠ p := by simpa [P] using hzP
    obtain ⟨t, ht, hs⟩ := cross_scale p z q hzp hqp hqZero
    rcases lt_or_gt_of_ne ht with hn | hp'
    · obtain ⟨hl, hr⟩ := (scale_counts z q t hs).2 hn
      exact ⟨q, hqX, hqp.symm, by omega, by omega⟩
    · obtain ⟨hl, hr⟩ := (scale_counts z q t hs).1 hp'
      exact ⟨q, hqX, hqp.symm, by omega, by omega⟩
  · obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (show 1 < X.card by omega) p
    have hl : ¬ (X.card - 1) / 2 < leftCount X p q := fun h => he ⟨q, h⟩
    have hr : ¬ (X.card - 1) / 2 < leftCount X p (flip q) :=
      fun h => he ⟨flip q, h⟩
    rw [(hflip q).1] at hr
    exact ⟨q, hq, hqp.symm, by omega, by omega⟩

theorem common_point_unique {a b p q x y : ℝ × ℝ}
    (hab : a ≠ b) (hpq : p ≠ q) (hp : cross a b p ≠ 0)
    (hx : cross a b x = 0) (hy : cross a b y = 0)
    (hx' : cross p q x = 0) (hy' : cross p q y = 0) : x = y := by
  by_contra hxy
  have hxp : x ≠ p := by
    intro e
    exact hp (e ▸ hx)
  obtain ⟨s, _, hs⟩ := cross_scale p q x hpq.symm hxp hx'
  have hxyp : cross x y p = 0 := by
    calc
      cross x y p = cross p x y := by unfold cross; ring
      _ = 0 := by rw [hs y, hy', mul_zero]
  let w : ℝ × ℝ := (x.1 + (b.1 - a.1), x.2 + (b.2 - a.2))
  have hw (z : ℝ × ℝ) : cross x w z = cross a b z - cross a b x := by
    dsimp [w, cross]
    ring
  have hwx : w ≠ x := by
    intro e
    apply hab
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    change x.1 + (b.1 - a.1) = x.1 at h₁
    change x.2 + (b.2 - a.2) = x.2 at h₂
    exact Prod.ext (by linarith only [h₁]) (by linarith only [h₂])
  obtain ⟨t, ht, hscale⟩ :=
    cross_scale x w y hwx (Ne.symm hxy) (by rw [hw, hy, hx, sub_self])
  have h := hscale p
  rw [hxyp, hw, hx, sub_zero] at h
  exact hp ((mul_eq_zero.mp h.symm).resolve_left ht)

open Green75 Finset Classical

/-- Configurations supported on two lines. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), 2 ≤ X.card →
    ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ∀ p ∈ X, ∀ q ∈ X, p ≠ q →
    (∀ x ∈ X, cross a b x = 0 ∨ cross p q x = 0) →
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ imbalance X u v ≤ 100

/-- A counterexample outside the two-line case would have a rich median
through every point, with at least 201 points off every determined line. -/
def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), 303 ≤ X.card →
    (∀ a ∈ X, ∀ b ∈ X, a ≠ b → 201 ≤ (X.filter fun x => cross a b x ≠ 0).card) →
    (∀ p ∈ X, ∃ q ∈ X, p ≠ q ∧ 2 * leftCount X p q < X.card ∧
      2 * rightCount X p q < X.card ∧ 102 ≤ (X.filter fun x => cross p q x = 0).card) →
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ imbalance X u v ≤ 100

theorem main : H1 → H2 → OMA.R_Green75_green_75_R1_H2_R1.H2 := by
  intro two many X hX rich
  by_contra bad
  have med (p) (hp : p ∈ X) : ∃ q ∈ X, p ≠ q ∧ 2 * leftCount X p q < X.card ∧
      2 * rightCount X p q < X.card ∧ 102 ≤ (X.filter fun x => cross p q x = 0).card := by
    obtain ⟨q,hq,hpq,hl,hr⟩ := median_line hp hX
    refine ⟨q,hq,hpq,hl,hr,?_⟩
    by_contra small
    have part := side_partition X p q
    apply bad
    refine ⟨p,hp,q,hq,hpq,?_⟩
    unfold imbalance
    exact abs_le.mpr ⟨by omega, by omega⟩
  have outside (a) (ha : a ∈ X) (b) (hb : b ∈ X) (hab : a ≠ b) :
      201 ≤ (X.filter fun x => cross a b x ≠ 0).card := by
    let Y := X.filter fun x => cross a b x ≠ 0
    have transverse (p) (hp : p ∈ Y) :
        ∃ q ∈ X, p ≠ q ∧ 101 ≤ (Y.filter fun x => cross p q x = 0).card := by
      obtain ⟨hpX,hoff⟩ := mem_filter.mp hp
      obtain ⟨q,hq,hpq,_,_,hsize⟩ := med p hpX
      refine ⟨q,hq,hpq,?_⟩
      let L := X.filter fun x => cross p q x = 0
      have one : (L.filter fun x => cross a b x = 0).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        exact common_point_unique hab hpq hoff (mem_filter.mp hx).2 (mem_filter.mp hy).2
          (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp (mem_filter.mp hy).1).2
      have eq : (Y.filter fun x => cross p q x = 0) =
          L.filter fun x => ¬ cross a b x = 0 := by
        ext x
        simp only [Y, L, mem_filter, ne_eq, and_assoc, and_left_comm, and_comm]
      rw [eq]
      have part := L.card_filter_add_card_filter_not (fun x => cross a b x = 0)
      change 102 ≤ L.card at hsize
      omega
    have ex : ∃ p ∈ X, cross a b p ≠ 0 := by
      by_contra no
      exact bad (two X hX a ha b hb hab a ha b hb hab
        (fun x hx => Or.inl (Classical.byContradiction fun hn => no ⟨x,hx,hn⟩)))
    obtain ⟨p,hp,off⟩ := ex
    obtain ⟨q,hq,hpq,hA⟩ := transverse p (mem_filter.mpr ⟨hp,off⟩)
    have ex' : ∃ r ∈ Y, cross p q r ≠ 0 := by
      by_contra no
      apply bad
      apply two X hX a ha b hb hab p hp q hq hpq
      intro x hx
      by_cases onLine : cross a b x = 0
      · exact Or.inl onLine
      · exact Or.inr (Classical.byContradiction fun hn => no ⟨x,mem_filter.mpr ⟨hx,onLine⟩,hn⟩)
    obtain ⟨r,hr,off'⟩ := ex'
    obtain ⟨s,_,hrs,hB⟩ := transverse r hr
    let A := Y.filter fun x => cross p q x = 0
    let B := Y.filter fun x => cross r s x = 0
    have one : (A ∩ B).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨xa,xb⟩ := mem_inter.mp hx
      obtain ⟨ya,yb⟩ := mem_inter.mp hy
      exact common_point_unique hpq hrs off' (mem_filter.mp xa).2 (mem_filter.mp ya).2
        (mem_filter.mp xb).2 (mem_filter.mp yb).2
    have sub : A ∪ B ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
    have le := card_le_card sub
    have count := card_union_add_card_inter A B
    change 101 ≤ A.card at hA
    change 101 ≤ B.card at hB
    change 201 ≤ Y.card
    omega
  obtain ⟨a,ha,b,hb,hab,hline⟩ := rich
  have off := outside a ha b hb hab
  have part := X.card_filter_add_card_filter_not (fun x => cross a b x = 0)
  simp only [ne_eq] at off
  exact bad (many X (by omega) outside med)

end OMA.R_Green75_green_75_R1_H2_R1_H2_R1
