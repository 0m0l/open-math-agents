import OMAReductions.R_Green75_green_75_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @mjkang-estrella (Codex)
-- Use the parent reduction's median-line lemma twice. A median on a
-- collinear set stays a median when the viewpoint moves off its line.

namespace Medians
open Green75 Finset OMA.R_Green75_green_75_R1_H2_R1_H2_R1
abbrev P := ℝ × ℝ

lemma swap (u v x : P) : cross u v x = -cross v u x := by unfold cross;ring

lemma flip (X : Finset P) (u v : P) : imbalance X u v = imbalance X v u := by
  have eq (a b : P) : leftCount X a b = rightCount X b a := by
    unfold leftCount rightCount
    congr 1
    apply filter_congr
    intro x _
    rw [swap a b x,neg_pos]
  rw [imbalance,imbalance,eq u v,eq v u,abs_sub_comm]

lemma pointMedian {a b z : P} (hab : a ≠ b) (hz : cross a b z ≠ 0)
    {X : Finset P} (hc : ∀ x ∈ X, cross a b x = 0) (hn : X.Nonempty) :
    ∃ w ∈ X, imbalance X z w ≤ 1 := by
  classical
  have hzx : z ∉ X := fun h => hz (hc z h)
  have hh : 2 ≤ (insert z X).card := by
    rw [card_insert_of_notMem hzx]
    have := Finset.card_pos.mpr hn
    omega
  obtain ⟨w,hw,hwz,hl,hr⟩ := median_line (mem_insert_self z X) hh
  have hw' : w ∈ X := (mem_insert.mp hw).resolve_left hwz.symm
  have hs : (X.filter fun x => cross z w x = 0).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact common_point_unique hab hwz hz (hc x hx) (hc y hy) hx' hy'
  rw [card_insert_of_notMem hzx] at hl hr
  have hl' : leftCount (insert z X) z w = leftCount X z w := by
    simp [leftCount,filter_insert,cross_self_left]
  have hr' : rightCount (insert z X) z w = rightCount X z w := by
    simp [rightCount,filter_insert,cross_self_left]
  rw [hl'] at hl
  rw [hr'] at hr
  have hh' := side_partition X z w
  refine ⟨w,hw',?_⟩
  rw [imbalance,abs_le]
  omega

lemma det {a b u x : P} (hu : cross a b u = 0) (hx : cross a b x = 0) (v z : P) :
    cross a b z * cross u v x = cross a b v * cross u z x := by
  have e : (cross a b z - cross a b u) * cross u v x -
      (cross a b v - cross a b u) * cross u z x =
      (cross a b x - cross a b u) * cross u v z := by unfold cross;ring
  rw [hu,hx,sub_zero,sub_zero,sub_zero,zero_mul] at e
  exact sub_eq_zero.mp e

lemma allZero {a b : P} (hab : a ≠ b) {u v : P}
    (hu : cross a b u = 0) (hv : cross a b v = 0)
    {X : Finset P} (hc : ∀ x ∈ X, cross a b x = 0) : imbalance X u v = 0 := by
  let z : P := (a.1-(b.2-a.2),a.2+(b.1-a.1))
  have hz : cross a b z ≠ 0 := by
    have he : cross a b z = (b.1-a.1)^2+(b.2-a.2)^2 := by unfold z cross;ring
    rw [he]
    intro h
    exact hab (Prod.ext (by nlinarith [sq_nonneg (b.2-a.2)]) (by nlinarith [sq_nonneg (b.1-a.1)]))
  have he (x) (hx : x ∈ X) : cross u v x = 0 := by
    have h := det hu (hc x hx) v z
    rw [hv,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hz
  have hl : X.filter (fun x => 0 < cross u v x) = ∅ := by
    exact filter_eq_empty_iff.mpr fun x hx => by simp [he x hx]
  have hr : X.filter (fun x => cross u v x < 0) = ∅ := by
    exact filter_eq_empty_iff.mpr fun x hx => by simp [he x hx]
  simp [imbalance,leftCount,rightCount,hl,hr]

lemma moveView {X : Finset P} {a b z v u : P}
    (hc : ∀ x ∈ X, cross a b x = 0) (hu : u ∈ X)
    (hz : cross a b z ≠ 0) (hv : cross a b v ≠ 0) :
    imbalance X u v = imbalance X z u := by
  let c := cross a b v / cross a b z
  have hne : c ≠ 0 := div_ne_zero hv hz
  have h (x) (hx : x ∈ X) : cross u v x = c * cross u z x := by
    apply mul_left_cancel₀ hz
    rw [det (hc _ hu) (hc x hx) v z,← mul_assoc]
    unfold c
    rw [mul_div_cancel₀ _ hz]
  rw [flip X z u]
  rcases lt_or_gt_of_ne hne with hn|hp
  · have e₁ : leftCount X u v = rightCount X u z := by
      unfold leftCount rightCount
      congr 1
      apply filter_congr
      intro x hx
      rw [h x hx]
      simp [mul_pos_iff, hn,hn.not_gt]
    have e₂ : rightCount X u v = leftCount X u z := by
      unfold leftCount rightCount
      congr 1
      apply filter_congr
      intro x hx
      rw [h x hx]
      simp [mul_neg_iff,hn,hn.not_gt]
    rw [imbalance,imbalance,e₁,e₂,abs_sub_comm]
  · have e₁ : leftCount X u v = leftCount X u z := by
      unfold leftCount
      congr 1
      apply filter_congr
      intro x hx
      rw [h x hx,mul_pos_iff_of_pos_left hp]
    have e₂ : rightCount X u v = rightCount X u z := by
      unfold rightCount
      congr 1
      apply filter_congr
      intro x hx
      simp [h x hx,mul_neg_iff,hp,hp.not_gt]
    rw [imbalance,imbalance,e₁,e₂]

lemma join (X : Finset P) (f : P → Prop) [DecidablePred f] (u v : P) :
    imbalance X u v ≤ imbalance (X.filter f) u v + imbalance (X.filter (fun x => ¬f x)) u v := by
  classical
  have sp (p : P → Prop) [DecidablePred p] :
      (X.filter p).card = ((X.filter f).filter p).card +
        ((X.filter (fun x => ¬f x)).filter p).card := by
    have he := (X.filter p).card_filter_add_card_filter_not f
    simp only [filter_filter] at he ⊢
    simpa only [and_comm] using he.symm
  have hl := sp (fun x => 0 < cross u v x)
  have hr := sp (fun x => cross u v x < 0)
  unfold imbalance leftCount rightCount
  rw [hl,hr,Int.natCast_add,Int.natCast_add, add_sub_add_comm]
  exact abs_add_le _ _

lemma twoLines : H1 := by
  classical
  intro X _ a ha b hb hab p _ q _ hpq cover
  let A := X.filter (fun x => cross a b x = 0)
  let B := X.filter (fun x => ¬cross a b x = 0)
  have hA (x) (hx : x ∈ A) : cross a b x = 0 := (mem_filter.mp hx).2
  have hN (x) (hx : x ∈ B) : cross a b x ≠ 0 := (mem_filter.mp hx).2
  have hB (x) (hx : x ∈ B) : cross p q x = 0 :=
    (cover x (mem_filter.mp hx).1).resolve_left (hN x hx)
  by_cases hnb : B.Nonempty
  · obtain ⟨z,hz⟩ := hnb
    obtain ⟨u,hu,hmed⟩ := pointMedian hab (hN _ hz) hA
      ⟨a,mem_filter.mpr ⟨ha,cross_self_left _ _⟩⟩
    have hbmed : ∃ v ∈ B, imbalance B u v ≤ 1 := by
      by_cases h : cross p q u = 0
      · exact ⟨z,hz,(allZero hpq h (hB _ hz) hB).le.trans zero_le_one⟩
      exact pointMedian hpq h hB ⟨z,hz⟩
    obtain ⟨v,hv,hm⟩ := hbmed
    refine ⟨u,(mem_filter.mp hu).1,v,(mem_filter.mp hv).1,
      fun e => hN _ hv (e ▸ hA _ hu),?_⟩
    have he := moveView hA hu (hN _ hz) (hN _ hv)
    refine le_trans (join X (fun x => cross a b x = 0) u v) ?_
    change imbalance A u v + imbalance B u v ≤ 100
    omega
  · have hall (x) (hx : x ∈ X) : cross a b x = 0 :=
      by_contra fun h => hnb ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
    refine ⟨a,ha,b,hb,hab,?_⟩
    rw [allZero hab (hall _ ha) (hall _ hb) hall]
    norm_num

end Medians

theorem OMA.solution : OMA.R_Green75_green_75_R1_H2_R1_H2_R1.H1 := Medians.twoLines

