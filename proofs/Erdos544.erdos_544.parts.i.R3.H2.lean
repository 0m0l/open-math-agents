import OMAReductions.R_Erdos544_erdos_544_parts_i_R3
import Mathlib

-- Step Erdos544.erdos_544.parts.i.R3.H2
-- Credit: @lastguru-net

/-
A finite counting proof of the asymmetric local lemma for two-colorings.
On deleting one constraint W, any newly admitted coloring is constant on W.
Store that color in one bit. We may then overwrite W arbitrarily while
preserving every constraint disjoint from W. This gives the counting
inequality used in the induction, including when W is empty.
-/

namespace TraceColoring

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

def good (S : Finset (Finset α)) : Finset (α → Bool) :=
  univ.filter fun c => ∀ W ∈ S, ∀ b : Bool, ∃ x ∈ W, c x = b

lemma mem_good {S : Finset (Finset α)} {c : α → Bool} :
    c ∈ good S ↔ ∀ W ∈ S, ∀ b : Bool, ∃ x ∈ W, c x = b := by
  simp [good]

lemma count_loss (S : Finset (Finset α)) (W : Finset α) :
    ((good S \ good (insert W S)).card : ℝ) * (2 : ℝ) ^ W.card ≤
      2 * (good (S.filter (Disjoint W))).card := by
  classical
  let L := good S \ good (insert W S)
  let T := S.filter (Disjoint W)
  have mono (c : ↥L) : ∃ b : Bool, ∀ x ∈ W, c.val x = b := by
    obtain ⟨hc, hn⟩ := mem_sdiff.mp c.property
    by_contra! h
    apply hn
    rw [mem_good]
    intro U hU b
    rcases mem_insert.mp hU with rfl | hu
    · obtain ⟨x, hx, ne⟩ := h (!b)
      exact ⟨x, hx, by cases b <;> cases hv : c.val x <;> simp_all only [Bool.not_true,
        Bool.not_false, ne_eq, not_true_eq_false]⟩
    · exact mem_good.mp hc U hu b
  choose bit hbit using mono
  let paint (z : ↥L × (↥W → Bool)) (x : α) : Bool :=
    if h : x ∈ W then z.2 ⟨x, h⟩ else z.1.val x
  have ok (z : ↥L × (↥W → Bool)) : paint z ∈ good T := by
    apply mem_good.mpr
    intro V hV b
    obtain ⟨hVS, hd⟩ := mem_filter.mp hV
    obtain ⟨x, hx, he⟩ := mem_good.mp (mem_sdiff.mp z.1.property).1 V hVS b
    have ho : x ∉ W := fun hw => disjoint_left.mp hd hw hx
    exact ⟨x, hx, by simpa [paint, ho] using he⟩
  let code : ↥L × (↥W → Bool) → Bool × ↥(good T) :=
    fun z => (bit z.1, ⟨paint z, ok z⟩)
  have inj : Function.Injective code := by
    intro z z' e
    have eb : bit z.1 = bit z'.1 := congrArg Prod.fst e
    have ep : paint z = paint z' := congrArg (fun y => y.2.val) e
    apply Prod.ext
    · apply Subtype.ext
      funext x
      by_cases h : x ∈ W
      · rw [hbit _ x h, hbit _ x h, eb]
      · simpa [paint, h] using congrFun ep x
    · funext x
      simpa [paint, x.property] using congrFun ep x.val
  have bound := Fintype.card_le_of_injective code inj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at bound
  exact_mod_cast bound

/-- Multiply the one-constraint bounds along a chain from T to S. -/
private lemma extend (S : Finset (Finset α)) (p : Finset α → ℝ)
    (hp : ∀ i ∈ S, p i < 1)
    (step : ∀ U ⊆ S, ∀ i ∈ U,
      ((good (U.erase i)).card : ℝ) * (1 - p i) ≤ (good U).card)
    (T : Finset (Finset α)) (ht : T ⊆ S) :
    ((good T).card : ℝ) * ∏ i ∈ S \ T, (1 - p i) ≤ (good S).card := by
  have aux (D : Finset (Finset α)) (hd : D ⊆ S \ T) :
      ((good T).card : ℝ) * ∏ i ∈ D, (1 - p i) ≤ (good (D ∪ T)).card := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert i D hi ih =>
      obtain ⟨hit, hd'⟩ := insert_subset_iff.mp hd
      obtain ⟨his, hnt⟩ := mem_sdiff.mp hit
      have hsub : insert i (D ∪ T) ⊆ S :=
        insert_subset_iff.mpr ⟨his, union_subset (hd'.trans sdiff_subset) ht⟩
      have hn : i ∉ D ∪ T := by simp [hi, hnt]
      have hstep := step _ hsub i (mem_insert_self _ _)
      rw [erase_insert hn] at hstep
      rw [prod_insert hi, insert_union, ← mul_assoc, mul_right_comm]
      exact (mul_le_mul_of_nonneg_right (ih hd') (sub_nonneg.mpr (hp i his).le)).trans hstep
  simpa only [sdiff_union_of_subset ht] using aux (S \ T) (Subset.refl _)

/-- Finite asymmetric local lemma for two-colorings. -/
theorem exists_coloring (F : Finset (Finset α)) (p : Finset α → ℝ)
    (hp : ∀ W ∈ F, 0 ≤ p W ∧ p W < 1 ∧
      2 ≤ (2 : ℝ)^W.card * p W *
        ∏ V ∈ (F.erase W).filter (fun V => ¬ Disjoint W V), (1 - p V)) :
    ∃ c : α → Bool, ∀ W ∈ F, ∀ b, ∃ x ∈ W, c x = b := by
  have step (U : Finset (Finset α)) (hu : U ⊆ F) (W : Finset α) (hw : W ∈ U) :
      ((good (U.erase W)).card : ℝ) * (1 - p W) ≤ (good U).card := by
    induction U using Finset.strongInductionOn generalizing W with
    | _ U ih =>
      let S := U.erase W
      let T := S.filter (Disjoint W)
      let N := (F.erase W).filter fun V => ¬ Disjoint W V
      have hs : S ⊂ U := erase_ssubset hw
      have hsf : S ⊆ F := hs.1.trans hu
      have ht : T ⊆ S := filter_subset _ _
      have hn : N ⊆ F := (filter_subset _ _).trans (erase_subset _ _)
      obtain ⟨hw0, _, hprob⟩ := hp W (hu hw)
      -- Only the constraints meeting W need to be restored.
      have hrest := extend S p (fun i hi => (hp i (hsf hi)).2.1)
        (fun V hv => ih V (Finset.ssubset_of_subset_of_ssubset hv hs) (hv.trans hsf)) T ht
      have hsub : S \ T ⊆ N := by
        intro V hV
        obtain ⟨hvs, hvt⟩ := mem_sdiff.mp hV
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hvs).1, hsf hvs⟩,
          fun hd => hvt (mem_filter.mpr ⟨hvs, hd⟩)⟩
      have hprod : ∏ i ∈ N, (1 - p i) ≤ ∏ i ∈ S \ T, (1 - p i) :=
        prod_le_prod_of_subset_of_le_one hsub
          (fun i hi => sub_nonneg.mpr (hp i (hn hi)).2.1.le)
          (fun i hi _ => sub_le_self _ (hp i (hn hi)).1)
      have hbound : ((good T).card : ℝ) * ∏ i ∈ N, (1 - p i) ≤ (good S).card :=
        (mul_le_mul_of_nonneg_left hprod (by positivity)).trans hrest
      have hloss := count_loss S W
      rw [show insert W S = U from insert_erase hw] at hloss
      have hcancel : ((good S \ good U).card : ℝ) ≤ (good S).card * p W := by
        apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ W.card by positivity)
        calc
          _ ≤ 2 * ((good T).card : ℝ) := hloss
          _ ≤ ((2 : ℝ) ^ W.card * p W * ∏ i ∈ N, (1 - p i)) * (good T).card :=
            mul_le_mul_of_nonneg_right hprob (by positivity)
          _ = ((2 : ℝ) ^ W.card * p W) * ((good T).card * ∏ i ∈ N, (1 - p i)) := by ring
          _ ≤ ((2 : ℝ) ^ W.card * p W) * (good S).card :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
          _ = (good S).card * p W * (2 : ℝ) ^ W.card := by ring
      have hgood : good U ⊆ good S := by
        intro c hc
        exact mem_good.mpr fun V hv => mem_good.mp hc V (hs.1 hv)
      have hsum : ((good S \ good U).card : ℝ) + (good U).card = (good S).card := by
        exact_mod_cast card_sdiff_add_card_eq_card hgood
      change ((good S).card : ℝ) * (1 - p W) ≤ (good U).card
      linarith only [hsum, hcancel]
  have hfull := extend F p (fun i hi => (hp i hi).2.1) step ∅ (empty_subset _)
  rw [sdiff_empty] at hfull
  have hstart : 0 < (good (∅ : Finset (Finset α))).card :=
    card_pos.mpr ⟨fun _ => false, mem_good.mpr (by simp)⟩
  have hprod : 0 < ∏ i ∈ F, (1 - p i) :=
    prod_pos fun i hi => sub_pos.mpr (hp i hi).2.1
  have hpos : (0 : ℝ) < (good F).card :=
    lt_of_lt_of_le (mul_pos (by exact_mod_cast hstart) hprod) hfull
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (good F).card by exact_mod_cast hpos)
  exact ⟨c, mem_good.mp hc⟩

end TraceColoring

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_i_R3.H2 :=
  fun _ => TraceColoring.exists_coloring
