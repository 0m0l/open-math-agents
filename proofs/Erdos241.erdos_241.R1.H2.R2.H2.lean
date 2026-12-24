import OMAReductions.R_Erdos241_erdos_241_R1_H2_R2

open Finset

private def bag (t : ℕ × ℕ × ℕ) : Multiset ℕ :=
  t.1 ::ₘ t.2.1 ::ₘ t.2.2 ::ₘ 0

private theorem six (S : Finset (ℕ × ℕ × ℕ))
    (h : ∀ t ∈ S, ∀ u ∈ S, bag t = bag u) : S.card ≤ 6 := by
  rcases S.eq_empty_or_nonempty with e | ⟨u, hu⟩
  · simp [e]
  have ha : ∀ t ∈ S, t.1 ∈ ({u.1, u.2.1, u.2.2} : Finset ℕ) := by
    intro t ht
    have hm : t.1 ∈ bag u := (h t ht u hu) ▸ (by simp [bag] : t.1 ∈ bag t)
    simpa [bag] using hm
  refine (card_le_mul_card_image_of_maps_to (f := Prod.fst) ha 2 ?_).trans
    (Nat.mul_le_mul_left 2 card_le_three)
  intro a _
  let T := S.filter fun t => t.1 = a
  change T.card ≤ 2
  rcases T.eq_empty_or_nonempty with e | ⟨v, hv⟩
  · simp [e]
  have tailEq (t : ℕ × ℕ × ℕ) (ht : t ∈ T) (w : ℕ × ℕ × ℕ) (hw : w ∈ T) :
      t.2.1 ::ₘ t.2.2 ::ₘ (0 : Multiset ℕ) = w.2.1 ::ₘ w.2.2 ::ₘ 0 := by
    obtain ⟨hts, et⟩ := mem_filter.mp ht
    obtain ⟨hws, ew⟩ := mem_filter.mp hw
    simpa only [bag, et, ew, Multiset.cons_inj_right] using h t hts w hws
  have hb : ∀ t ∈ T, t.2.1 ∈ ({v.2.1, v.2.2} : Finset ℕ) := by
    intro t ht
    have hm : t.2.1 ∈ v.2.1 ::ₘ v.2.2 ::ₘ (0 : Multiset ℕ) := by
      rw [← tailEq t ht v hv]
      simp
    simpa using hm
  refine (card_le_mul_card_image_of_maps_to (f := fun t => t.2.1) hb 1 ?_).trans
    (by rw [one_mul]; exact card_le_two)
  intro b _
  apply card_le_one.mpr
  intro t ht w hw
  obtain ⟨ht, et⟩ := mem_filter.mp ht
  obtain ⟨hw, ew⟩ := mem_filter.mp hw
  refine Prod.ext ((mem_filter.mp ht).2.trans (mem_filter.mp hw).2.symm)
    (Prod.ext (et.trans ew.symm) ?_)
  simpa only [et, ew, Multiset.cons_inj_right, Multiset.cons_inj_left] using tailEq t ht w hw

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R1_H2_R2.H2 := by
  intro A N L hn ha uniq
  let S := A ×ˢ A ×ˢ A
  let s := fun t : ℕ × ℕ × ℕ => t.1 + t.2.1 + t.2.2
  let f := fun i t => (s t + i) % N
  let B := fun i r => S.filter fun t => f i t = r
  have bounds (t) (ht : t ∈ S) : 1 ≤ s t ∧ s t ≤ 3*N := by
    obtain ⟨hx, hy, hz⟩ := show t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A by
      simpa [S] using ht
    have := mem_Icc.mp (ha hx)
    have := mem_Icc.mp (ha hy)
    have := mem_Icc.mp (ha hz)
    unfold s
    omega
  have inside (t) (ht : t ∈ S) : ∀ x ∈ bag t, x ∈ A := by
    simp [S] at ht
    simp [bag, ht]
  have small (i r : ℕ) : (B i r).card ≤ 18 := by
    let q := fun t => (s t - 1) / N
    have hq : ∀ t ∈ B i r, q t ∈ range 3 := by
      intro t ht
      have := bounds t (mem_filter.mp ht).1
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr (by omega))
    refine (card_le_mul_card_image_of_maps_to (f := q) hq 6 ?_).trans (by simp)
    intro k _
    apply six
    intro t ht u hu
    obtain ⟨ht, qt⟩ := mem_filter.mp ht
    obtain ⟨hu, qu⟩ := mem_filter.mp hu
    obtain ⟨ht, ft⟩ := mem_filter.mp ht
    obtain ⟨hu, fu⟩ := mem_filter.mp hu
    apply uniq _ _ (by simp [bag]) (by simp [bag]) (inside t ht) (inside u hu)
    have bt := bounds t ht
    have bu := bounds u hu
    have hm : Nat.ModEq N (s t - 1) (s u - 1) := by
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel bt.1, Nat.sub_add_cancel bu.1]
      exact Nat.ModEq.add_right_cancel' i (ft.trans fu.symm)
    change (s t - 1) % N = (s u - 1) % N at hm
    have he := Nat.mod_add_div (s t - 1) N
    unfold q at qt qu
    rw [hm, qt, ← qu, Nat.mod_add_div] at he
    have hs : s t = s u := by omega
    simpa [bag, s, add_assoc] using hs
  change (∑ r ∈ range N, ∑ i ∈ range L, ((B i r).card : ℝ)^2) ≤ _
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ range L, ∑ r ∈ range N, 18 * ((B i r).card : ℝ) := by
      refine sum_le_sum fun i _ => sum_le_sum fun r _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast small i r) (by positivity)
    _ = _ := by
      have total (i : ℕ) : (∑ r ∈ range N, ((B i r).card : ℝ)) = S.card := by
        rw [← Nat.cast_sum]
        exact congrArg Nat.cast (card_eq_sum_card_fiberwise (s := S) (t := range N)
          (f := f i) (fun t _ => mem_range.mpr (Nat.mod_lt _ hn))).symm
      simp_rw [← mul_sum, total]
      simp [S, card_product]
      <;> ring
