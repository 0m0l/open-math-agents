import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3_H2_R2_H1_R1
import Mathlib

/-! Counting opposite blocks by averaging over ordered center pairs. -/

-- Credit: @longvvy

open Finset
open scoped Classical

private lemma boundedUnion {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β) (k : ℕ)
    (h : ∀ x ∈ s, (f x).card ≤ k) :
    (s.biUnion f).card ≤ s.card * k := by
  exact card_biUnion_le.trans ((sum_le_sum h).trans_eq (by simp))

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R2_H1_R1.H2 := by
  intro ε he
  obtain ⟨K, hK⟩ := exists_nat_gt (64 / ε)
  refine ⟨ε / 64, by positivity, K, ?_⟩
  intro V E W A I hn four uniq J Q many
  have large : 64 < (W.card : ℝ) * ε :=
    (div_lt_iff₀ he).mp (hK.trans_le (by exact_mod_cast hn))
  have pos : 0 < (W.card : ℝ) := pos_of_mul_pos_left (by linarith : 0 < (W.card : ℝ) * ε) he.le
  -- Choose a center with many ordered completions.
  have avg : (W ×ˢ W).card • (ε / 2 * (W.card : ℝ)^2) < ∑ _t ∈ Q, (1 : ℝ) := by
    rw [card_product, nsmul_eq_mul, sum_const, nsmul_eq_mul, mul_one, Nat.cast_mul]
    linarith [show 0 < ε * (W.card : ℝ)^4 by positivity]
  obtain ⟨⟨p,q⟩, hpq, hcount⟩ := exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum
    (f := Prod.fst) (s := Q) (t := W ×ˢ W) (w := fun _ => (1 : ℝ))
    (fun t ht => (mem_product.mp (mem_filter.mp ht).1).1) avg
  rw [sum_const, nsmul_eq_mul, mul_one] at hcount
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  let F := Q.filter (fun t => t.1 = (p,q))
  change ε / 2 * (W.card : ℝ)^2 < (F.card : ℝ) at hcount
  obtain ⟨⟨c,x,y⟩,ht⟩ := card_pos.mp (show 0 < F.card by
    exact_mod_cast (show (0 : ℝ) < F.card by exact lt_trans (by positivity) hcount))
  obtain ⟨ht, rfl⟩ := mem_filter.mp ht
  obtain ⟨hne,L₀,hL₀,hp₀,hq₀⟩ := (mem_filter.mp ht).2.1
  let D := fun L => W.filter (fun z => I z L)
  let G := W.filter (fun z => ¬ I z L₀ ∧ J p z ∧ J q z)
  let T := A.filter (fun L => ¬ I p L ∧ ¬ I q L ∧ 2 ≤ (G.filter (fun z => I z L)).card)
  refine ⟨p,hp,q,hq,hne,L₀,hL₀,hp₀,hq₀,G,T,filter_subset ..,filter_subset ..,?_,
    fun L hL => (mem_filter.mp hL).2,?_⟩
  · intro z hz
    obtain ⟨_,hnz,hpz,hqz⟩ := mem_filter.mp hz
    exact ⟨hnz,hpz.2,hqz.2⟩
  -- For fixed z and u, the block through them allows at most four choices of v.
  let star := fun z u => W.filter (fun v => z ≠ u ∧ ∃ L ∈ A, I z L ∧ I u L ∧ I v L)
  let fan := fun z => W.biUnion (fun u => ({u} : Finset V) ×ˢ star z u)
  have fanBound (z) (hz : z ∈ W) : (fan z).card ≤ W.card * 4 := by
    refine boundedUnion W (fun u => ({u} : Finset V) ×ˢ star z u) 4 ?_
    intro u hu
    rw [card_product, card_singleton, one_mul]
    by_cases h : (star z u).Nonempty
    · obtain ⟨v,hv⟩ := h
      obtain ⟨hzu,L,hL,hzL,huL,_⟩ := (mem_filter.mp hv).2
      rw [← four L hL]
      apply card_le_card
      intro w hw
      obtain ⟨hw,_,M,hM,hzM,huM,hwM⟩ := mem_filter.mp hw
      have := uniq z hz u hu hzu L hL M hM hzL huL hzM huM
      exact mem_filter.mpr ⟨hw,this.symm ▸ hwM⟩
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      norm_num
  let R := T.biUnion (fun L => D L ×ˢ D L)
  have rb : R.card ≤ T.card * 16 := by
    refine boundedUnion T (fun L => D L ×ˢ D L) 16 ?_
    intro L hL
    simp [D, four L (mem_filter.mp hL).1]
  let U := (D L₀ ×ˢ W) ∪ (W ×ˢ D L₀) ∪ fan p ∪ fan q ∪ R
  have bound : F.card ≤ U.card := by
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨c,u,v⟩ ht
      obtain ⟨ht, rfl⟩ := mem_filter.mp ht
      obtain ⟨hm,_,hpu,hpv,hqu,hqv,huv⟩ := mem_filter.mp ht
      obtain ⟨hu,hv⟩ := mem_product.mp (mem_product.mp hm).2
      obtain ⟨hne',L,hL,huL,hvL⟩ := huv
      simp only [U, mem_coe, mem_union]
      by_cases hu₀ : I u L₀
      · exact .inl (.inl (.inl (.inl (mem_product.mpr ⟨mem_filter.mpr ⟨hu,hu₀⟩,hv⟩))))
      by_cases hv₀ : I v L₀
      · exact .inl (.inl (.inl (.inr (mem_product.mpr ⟨hu,mem_filter.mpr ⟨hv,hv₀⟩⟩))))
      have hit (z) (hzu : J z u) (hzL : I z L) : (u,v) ∈ fan z :=
        mem_biUnion.mpr ⟨u,hu,mem_product.mpr ⟨mem_singleton_self _,
          mem_filter.mpr ⟨hv,hzu.1,L,hL,hzL,huL,hvL⟩⟩⟩
      by_cases hpL : I p L
      · exact .inl (.inl (.inr (hit p hpu hpL)))
      by_cases hqL : I q L
      · exact .inl (.inr (hit q hqu hqL))
      right
      have hT : L ∈ T := mem_filter.mpr ⟨hL,hpL,hqL,one_lt_card.mpr
        ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨hu,hu₀,hpu,hqu⟩,huL⟩,
         v,mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hv₀,hpv,hqv⟩,hvL⟩,hne'⟩⟩
      exact mem_biUnion.mpr ⟨L,hT,mem_product.mpr
        ⟨mem_filter.mpr ⟨hu,huL⟩,mem_filter.mpr ⟨hv,hvL⟩⟩⟩
    · intro t ht t' ht' eq
      exact Prod.ext ((mem_filter.mp ht).2.trans (mem_filter.mp ht').2.symm) eq
  have total : F.card ≤ 16 * W.card + T.card * 16 := by
    have h := bound.trans (card_union_le _ _)
    have i := card_union_le ((D L₀ ×ˢ W) ∪ (W ×ˢ D L₀) ∪ fan p) (fan q)
    have j := card_union_le ((D L₀ ×ˢ W) ∪ (W ×ˢ D L₀)) (fan p)
    have k := card_union_le (D L₀ ×ˢ W) (W ×ˢ D L₀)
    rw [card_product, card_product, show (D L₀).card = 4 from four _ hL₀] at k
    have := fanBound p hp
    have := fanBound q hq
    omega
  have tr : (F.card : ℝ) ≤ 16 * W.card + T.card * 16 := by exact_mod_cast total
  linarith [mul_lt_mul_of_pos_right large pos]
