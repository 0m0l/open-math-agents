import OMAReductions.R_Green75_green_75_variants_exists_constant_R2

/-! A transverse sweep forces marked crossings with rich median lines. -/

-- Reduction Green75.green_75.variants.exists_constant.R2.H2.R1 of step Green75.green_75.variants.exists_constant.R2.H2
-- Credit: @winsid96

namespace OMA.R_Green75_green_75_variants_exists_constant_R2_H2_R1

open Green75

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/174a3603791b9cec1891578df68e2fc8889510c9/reductions/Green75.green_75.variants.exists_constant.R2.lean#L9-L35 (via LTS Wiki)
private theorem side_partition (X : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) :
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/174a3603791b9cec1891578df68e2fc8889510c9/reductions/Green75.green_75.variants.exists_constant.R2.lean#L36-L59 (via LTS Wiki)

private theorem open_count_gt {α β : Type*} [TopologicalSpace β]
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
    simp only [W, Set.mem_iInter, Set.mem_ofPred_eq]
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  apply Filter.mem_of_superset (hW.mem_nhds hyW)
  intro z hz
  simp only [W, Set.mem_iInter, Set.mem_ofPred_eq] at hz
  have hle : T.card ≤ (S.filter fun x => 0 < f x z).card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hz x hx⟩
  exact lt_of_lt_of_le (show k < T.card from hy) hle

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/174a3603791b9cec1891578df68e2fc8889510c9/reductions/Green75.green_75.variants.exists_constant.R2.lean#L60-L93 (via LTS Wiki)
private theorem cross_scale (p w q : ℝ × ℝ) (hw : w ≠ p) (hq : q ≠ p)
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

-- A single sufficiently large slope works for all positive leading terms.
private theorem large_parameter (X : Finset (ℝ × ℝ)) (u v : ℝ × ℝ → ℝ) :
    ∃ s : ℝ, (X.filter (fun x => 0 < u x)).card +
      ((X.filter fun x => u x = 0).filter (fun x => 0 < v x)).card ≤
        (X.filter fun x => 0 < s * u x + v x).card := by
  classical
  let A := X.filter fun x => 0 < u x
  let B := (X.filter fun x => u x = 0).filter fun x => 0 < v x
  let T := insert (0 : ℝ) (A.image fun x => -v x / u x)
  let t := T.max' (by exact Finset.insert_nonempty _ _)
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro x ha hb
    exact (Finset.mem_filter.mp ha).2.ne' (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
  refine ⟨t + 1, ?_⟩
  rw [← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_union.mp hx with ha | hb
  · obtain ⟨hxX, hu⟩ := Finset.mem_filter.mp ha
    have hle : -v x / u x ≤ t :=
      Finset.le_max' T _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))
    have hlt := (div_lt_iff₀ hu).mp (lt_of_le_of_lt hle (by linarith : t < t + 1))
    exact Finset.mem_filter.mpr ⟨hxX, by linarith only [hlt]⟩
  · obtain ⟨hx0, hv⟩ := Finset.mem_filter.mp hb
    obtain ⟨hxX, hu⟩ := Finset.mem_filter.mp hx0
    exact Finset.mem_filter.mpr ⟨hxX, by simpa [hu] using hv⟩

-- Move through exactly the directions transverse to ab. A change of counts
-- forces a marked median distinct from the original line through p.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/174a3603791b9cec1891578df68e2fc8889510c9/reductions/Green75.green_75.variants.exists_constant.R2.lean#L95-L184 (via LTS Wiki), adapted to a transverse sweep
private theorem sweep {X : Finset (ℝ × ℝ)} {p a b : ℝ × ℝ}
    (hp : p ∈ X) (hX : 2 ≤ X.card) (hp0 : cross a b p = 0)
    (w : ℝ → ℝ × ℝ) (hw : Continuous w) (htr : ∀ s, cross a b (w s) ≠ 0)
    (hl : ∃ s, X.card ≤ 2 * leftCount X p (w s))
    (hr : ∃ s, X.card ≤ 2 * rightCount X p (w s)) :
    ∃ q ∈ X, cross a b q ≠ 0 ∧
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
  let U : Set ℝ := {s | (X.card - 1) / 2 < leftCount X p (w s)}
  let V : Set ℝ := {s | (X.card - 2) / 2 < rightCount X p (w s)}
  have hc (x : ℝ × ℝ) : Continuous (fun s : ℝ => cross p (w s) x) := by
    unfold cross
    exact ((hw.fst.sub continuous_const).mul continuous_const).sub
      ((hw.snd.sub continuous_const).mul continuous_const)
  have hU : IsOpen U :=
    open_count_gt X (fun x s => cross p (w s) x) hc ((X.card - 1) / 2)
  have hV : IsOpen V := by
    simpa only [V, rightCount, neg_pos] using
      open_count_gt X (fun x s => -cross p (w s) x)
        (fun x => (hc x).neg) ((X.card - 2) / 2)
  obtain ⟨l, hl⟩ := hl
  obtain ⟨r, hr⟩ := hr
  have hncover : ¬ (Set.univ : Set ℝ) ⊆ U ∪ V := by
    intro hcover
    obtain ⟨s, _, hu, hv⟩ := isPreconnected_univ U V hU hV hcover
      ⟨l, Set.mem_univ _, show (X.card - 1) / 2 < leftCount X p (w l) by omega⟩
      ⟨r, Set.mem_univ _, show (X.card - 2) / 2 < rightCount X p (w r) by omega⟩
    change (X.card - 1) / 2 < leftCount X p (w s) at hu
    change (X.card - 2) / 2 < rightCount X p (w s) at hv
    have hz : 0 < (X.filter fun x => cross p (w s) x = 0).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, cross_self_left p (w s)⟩⟩
    have hs := side_partition X p (w s)
    omega
  obtain ⟨s, _, h⟩ := Set.not_subset.mp hncover
  have hL : ¬ (X.card - 1) / 2 < leftCount X p (w s) := fun e => h (Or.inl e)
  have hR : ¬ (X.card - 2) / 2 < rightCount X p (w s) := fun e => h (Or.inr e)
  have hzCard : 1 < (X.filter fun x => cross p (w s) x = 0).card := by
    have hs := side_partition X p (w s)
    omega
  obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne hzCard p
  obtain ⟨hqX, hqZero⟩ := Finset.mem_filter.mp hq
  have hwp : w s ≠ p := fun he => htr s (he.symm ▸ hp0)
  obtain ⟨t, ht, hs⟩ := cross_scale p (w s) q hwp hqp hqZero
  have hqoff : cross a b q ≠ 0 := by
    have hcross (z : ℝ × ℝ) : cross a b z = cross a b p + cross p z a - cross p z b := by
      unfold cross
      ring
    rw [hcross, hp0, hs, hs, zero_add, ← mul_sub]
    apply mul_ne_zero ht
    have hw' := htr s
    rwa [hcross (w s), hp0, zero_add] at hw'
  refine ⟨q, hqX, hqoff, ?_⟩
  rcases lt_or_gt_of_ne ht with hn | hpos
  · obtain ⟨hl', hr'⟩ := (scale_counts (w s) q t hs).2 hn
    constructor <;> omega
  · obtain ⟨hl', hr'⟩ := (scale_counts (w s) q t hs).1 hpos
    constructor <;> omega

private theorem transverse_median {X : Finset (ℝ × ℝ)} {p a b : ℝ × ℝ}
    (hp : p ∈ X) (hX : 2 ≤ X.card) (hab : a ≠ b) (hp0 : cross a b p = 0)
    (f : ℝ × ℝ → ℝ)
    (hf : ∀ x, f x = (b.1 - a.1) * x.1 + (b.2 - a.2) * x.2)
    (hl : X.card ≤ 2 * (leftCount X a b +
      ((X.filter fun x => cross a b x = 0).filter fun x => f p < f x).card))
    (hr : X.card ≤ 2 * (leftCount X a b +
      ((X.filter fun x => cross a b x = 0).filter fun x => f x < f p).card)) :
    ∃ q ∈ X, cross a b q ≠ 0 ∧
      2 * leftCount X p q < X.card ∧ 2 * rightCount X p q < X.card := by
  let w : ℝ → ℝ × ℝ := fun s =>
    (p.1 + s * (b.1 - a.1) + (b.2 - a.2), p.2 + s * (b.2 - a.2) - (b.1 - a.1))
  have hc (s : ℝ) (x : ℝ × ℝ) :
      cross p (w s) x = s * cross a b x + (f x - f p) := by
    rw [hf x, hf p]
    dsimp [cross, w] at hp0 ⊢
    linear_combination -s * hp0
  refine sweep hp hX hp0 w (by unfold w; fun_prop) ?_ ?_ ?_
  · intro s hz
    apply hab
    dsimp [cross, w] at hz hp0
    have he : (b.1 - a.1)^2 + (b.2 - a.2)^2 = 0 := by linear_combination hp0 - hz
    apply Prod.ext <;> symm <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp
    · nlinarith [sq_nonneg (b.2 - a.2)]
    · nlinarith [sq_nonneg (b.1 - a.1)]
  · obtain ⟨s, hs⟩ := large_parameter X (cross a b) (fun x => f x - f p)
    simp only [sub_pos] at hs
    refine ⟨s, ?_⟩
    unfold leftCount at hl ⊢
    simp only [hc]
    exact hl.trans (Nat.mul_le_mul_left 2 hs)
  · obtain ⟨s, hs⟩ := large_parameter X (cross a b) (fun x => f p - f x)
    simp only [sub_pos] at hs
    refine ⟨-s, ?_⟩
    unfold leftCount at hr
    unfold rightCount
    have he (x : ℝ × ℝ) :
        cross p (w (-s)) x < 0 ↔ 0 < s * cross a b x + (f p - f x) := by
      rw [hc]
      constructor <;> intro h <;> linarith only [h]
    simp only [he]
    exact hr.trans (Nat.mul_le_mul_left 2 hs)

private theorem rank_tail (S : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hf : Set.InjOn f (S : Set (ℝ × ℝ))) (k : ℕ) :
    (S.filter fun p => (S.filter fun x => f x < f p).card < k).card ≤ k := by
  classical
  let T := S.filter fun p => (S.filter fun x => f x < f p).card < k
  by_cases ht : T.Nonempty
  · obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image T f ht
    obtain ⟨hpS, hpK⟩ := Finset.mem_filter.mp hp
    have hu : T ⊆ insert p (S.filter fun x => f x < f p) := by
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      rcases (hmax x hx).eq_or_lt with he | hl
      · exact Finset.mem_insert.mpr (Or.inl (hf hxS hpS he))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hxS, hl⟩))
    exact (Finset.card_le_card hu).trans ((Finset.card_insert_le _ _).trans hpK)
  · change T.card ≤ k
    rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.card_empty]
    exact Nat.zero_le _

private theorem projection_inj (X : Finset (ℝ × ℝ)) {a b : ℝ × ℝ} (hab : a ≠ b) :
    Set.InjOn (fun x : ℝ × ℝ => (b.1 - a.1) * x.1 + (b.2 - a.2) * x.2)
      (↑(X.filter fun x => cross a b x = 0) : Set (ℝ × ℝ)) := by
  intro x hx y hy he
  have hx0 := (Finset.mem_filter.mp hx).2
  have hy0 := (Finset.mem_filter.mp hy).2
  have hne : (b.1 - a.1)^2 + (b.2 - a.2)^2 ≠ 0 := by
    intro h
    apply hab
    apply Prod.ext <;> symm <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp
    · nlinarith [sq_nonneg (b.2 - a.2)]
    · nlinarith [sq_nonneg (b.1 - a.1)]
  unfold cross at hx0 hy0
  dsimp only at he
  apply Prod.ext <;> apply sub_eq_zero.mp <;> refine (mul_eq_zero.mp ?_).resolve_left hne
  · linear_combination (b.1 - a.1) * he - (b.2 - a.2) * (hx0 - hy0)
  · linear_combination (b.2 - a.2) * he + (b.1 - a.1) * (hx0 - hy0)

-- Every spanned line, oriented with its larger side on the left, has
-- many distinct marked intersections with other strict medians.
set_option maxHeartbeats 800000 in
private theorem many_crossings {X : Finset (ℝ × ℝ)} {C : ℕ}
    (hX : 2 ≤ X.card)
    (hbad : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → (C : ℤ) < imbalance X p q)
    {a b : ℝ × ℝ} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
    (hab' : rightCount X a b ≤ leftCount X a b) :
    min C (X.filter fun x => cross a b x = 0).card ≤
      ((X.filter fun x => cross a b x = 0).filter fun p => ∃ q ∈ X,
        cross a b q ≠ 0 ∧ 2 * leftCount X p q < X.card ∧
        2 * rightCount X p q < X.card ∧
        C + 2 ≤ (X.filter fun x => cross p q x = 0).card).card := by
  classical
  let S := X.filter fun x => cross a b x = 0
  let f := fun x : ℝ × ℝ => (b.1 - a.1) * x.1 + (b.2 - a.2) * x.2
  let k := (X.card + 1) / 2 - leftCount X a b
  let A := S.filter fun p => (S.filter fun x => f x < f p).card < k
  let B := S.filter fun p => (S.filter fun x => f p < f x).card < k
  have hf : Set.InjOn f (S : Set (ℝ × ℝ)) := projection_inj X hab
  have hA : A.card ≤ k := rank_tail S f hf k
  have hB : B.card ≤ k := by
    have hneg : Set.InjOn (fun x => -f x) (S : Set (ℝ × ℝ)) :=
      fun _ hx _ hy he => hf hx hy (neg_injective he)
    simpa only [B, neg_lt_neg_iff] using rank_tail S _ hneg k
  have hsize : min C S.card ≤ (S \ (A ∪ B)).card := by
    have hsum : leftCount X a b + rightCount X a b + S.card = X.card :=
      side_partition X a b
    have hd := hbad a ha b hb hab
    unfold imbalance at hd
    rw [abs_of_nonneg (by omega : 0 ≤ (leftCount X a b : ℤ) - rightCount X a b)] at hd
    have hu := Finset.card_union_le A B
    have hv := Finset.le_card_sdiff (A ∪ B) S
    unfold k at hA hB
    omega
  refine hsize.trans (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨hpS, htail⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hpx, hp0⟩ := Finset.mem_filter.mp hpS
  have hlo : k ≤ (S.filter fun x => f x < f p).card :=
    le_of_not_gt fun h => htail (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hpS, h⟩)))
  have hhi : k ≤ (S.filter fun x => f p < f x).card :=
    le_of_not_gt fun h => htail (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hpS, h⟩)))
  unfold k at hlo hhi
  obtain ⟨q, hq, hqoff, hl, hr⟩ :=
    transverse_median hpx hX hab hp0 f (fun _ => rfl)
      (by change X.card ≤ 2 * (leftCount X a b + (S.filter fun x => f p < f x).card); omega)
      (by change X.card ≤ 2 * (leftCount X a b + (S.filter fun x => f x < f p).card); omega)
  refine Finset.mem_filter.mpr ⟨hpS, q, hq, hqoff, hl, hr, ?_⟩
  have hd := hbad p hpx q hq (by intro e; exact hqoff (e ▸ hp0))
  have hs := side_partition X p q
  unfold imbalance at hd
  rw [abs_eq_max_neg] at hd
  omega

-- Packing on a transversal. Select k of the intersections and one rich
-- line through each. Each contributes C+1 points off the base, and two
-- chosen lines share at most one. Subtract at most k*(k-1)/2 overlaps.
def H1 : Prop :=
  ∀ (C k : ℕ) (X : Finset (ℝ × ℝ)) (a b : ℝ × ℝ), a ≠ b →
    k ≤ ((X.filter fun x => cross a b x = 0).filter fun p => ∃ q ∈ X,
      cross a b q ≠ 0 ∧ C + 2 ≤ (X.filter fun x => cross p q x = 0).card).card →
    2 * (X.filter fun x => cross a b x = 0).card + k * (2 * C + 3) ≤
      2 * X.card + k * k

-- The remaining configurations have a rich median cover and numerous
-- distinct marked crossings on every spanned line. The last inequality
-- constrains even a line with many more than C points.
def H2 : Prop :=
  ∃ C : ℕ, ∀ X : Finset (ℝ × ℝ), 2 ≤ X.card →
    (∀ a ∈ X, ∀ b ∈ X, a ≠ b →
      2 * (X.filter fun x => cross a b x = 0).card ≤ X.card) →
    (∀ p ∈ X, ∃ q ∈ X, p ≠ q ∧
      2 * leftCount X p q < X.card ∧ 2 * rightCount X p q < X.card ∧
      C + 3 ≤ (X.filter fun x => cross p q x = 0).card + X.card % 2) →
    (∀ a ∈ X, ∀ b ∈ X, a ≠ b → rightCount X a b ≤ leftCount X a b →
      let S := X.filter fun x => cross a b x = 0
      let k := min C S.card
      k ≤ (S.filter fun p => ∃ q ∈ X, cross a b q ≠ 0 ∧
        2 * leftCount X p q < X.card ∧ 2 * rightCount X p q < X.card ∧
        C + 2 ≤ (X.filter fun x => cross p q x = 0).card).card ∧
      2 * S.card + k * (2 * C + 3) ≤ 2 * X.card + k * k) →
    ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ imbalance X p q ≤ (C : ℤ)

theorem main : H1 → H2 → OMA.R_Green75_green_75_variants_exists_constant_R2.H2 := by
  rintro pack ⟨C, dense⟩
  refine ⟨C, ?_⟩
  intro X hX hcap hcover
  by_contra hn
  have hbad : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → (C : ℤ) < imbalance X p q := by
    intro p hp q hq hpq
    exact lt_of_not_ge fun h => hn ⟨p, hp, q, hq, hpq, h⟩
  apply hn
  apply dense X hX hcap hcover
  intro a ha b hb hab hl
  have h := many_crossings hX hbad ha hb hab hl
  refine ⟨h, pack C _ X a b hab (h.trans (Finset.card_le_card ?_))⟩
  intro p hp
  obtain ⟨hps, q, hq, hqoff, _, _, hrich⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hps, q, hq, hqoff, hrich⟩

end OMA.R_Green75_green_75_variants_exists_constant_R2_H2_R1
