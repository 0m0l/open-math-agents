import FormalConjectures.ErdosProblems.«282»

section
open Filter Finset
open scoped BigOperators

private def ut (n : ℕ) : ℚ := 1 / (n : ℚ)
private def wt (s : Finset ℕ) : ℚ := ∑ n ∈ s, ut n
private def tw (s : Finset ℕ) (m : ℕ) : ℚ := wt (s.filter (m < ·))
private def alw (s : Finset ℕ) : Set ℕ := {m | m ∈ s ∨ m = 0 ∨ tw s m < ut m}
private abbrev Ft (s : Finset ℕ) (A : Set ℕ) : Prop := 0 ∉ s ∧ (↑s : Set ℕ) ⊆ A ∧ A ⊆ alw s
private noncomputable abbrev rm := Erdos282.greedyUnitFractionRem
private abbrev cn (A : Set ℕ) (x : ℚ) : Set ℕ := {n | n ∈ A ∧ 1 / x ≤ (n : ℚ)}

private lemma ut0 {n : ℕ} (hn : 0 < n) : 0 < ut n := one_div_pos.2 (Nat.cast_pos.2 hn)
private lemma utnn (n : ℕ) : 0 ≤ ut n := one_div_nonneg.2 (Nat.cast_nonneg n)
private lemma wtm {s t : Finset ℕ} (h : s ⊆ t) : wt s ≤ wt t := sum_le_sum_of_subset_of_nonneg h fun n _ _ => utnn n
private lemma cpos {A : Set ℕ} {x : ℚ} {n : ℕ} (hx : 0 < x) (hn : n ∈ cn A x) : 0 < n := Nat.cast_pos.1 ((one_div_pos.2 hx).trans_le hn.2)
private lemma ule {x : ℚ} {n : ℕ} (hx : 0 < x) (hn : 0 < n) : ut n ≤ x ↔ 1 / x ≤ (n : ℚ) := by
  rw [ut, div_le_iff₀ (Nat.cast_pos.2 hn : (0 : ℚ) < n), div_le_iff₀ hx, mul_comm x (n : ℚ)]

private lemma rem0 A {x : ℚ} (hx : x ≤ 0) t : rm A x t = 0 := by cases t <;> simp [rm, Erdos282.greedyUnitFractionRem, hx]
private lemma remZ A {x : ℚ} (hx : 0 < x) : rm A x 0 = x - ut (sInf (cn A x)) := by
  change Erdos282.greedyUnitFractionRem A x 0 = _; rw [Erdos282.greedyUnitFractionRem, if_neg hx.not_ge] <;> rfl
private lemma remS A {x : ℚ} (hx : 0 < x) t : rm A x (t + 1) = rm (A \ {sInf (cn A x)}) (x - ut (sInf (cn A x))) t := by
  change Erdos282.greedyUnitFractionRem A x (t + 1) = _; rw [Erdos282.greedyUnitFractionRem, if_neg hx.not_ge] <;> rfl

private lemma remNo {x : ℚ} (hx : 0 < x) t : ∀ A, ¬ (cn A x).Nonempty → rm A x t = x := by
  induction t with
  | zero => intro A hA; rw [remZ A hx, Set.not_nonempty_iff_eq_empty.1 hA, Nat.sInf_empty]; simp [ut]
  | succ t ih =>
    intro A hA; have hs : sInf (cn A x) = 0 := by rw [Set.not_nonempty_iff_eq_empty.1 hA, Nat.sInf_empty]
    rw [remS A hx, hs, show ut 0 = 0 by simp [ut], sub_zero]; exact ih _ fun ⟨m, hm⟩ => hA ⟨m, hm.1.1, hm.2⟩

private lemma ftE A : Ft ∅ A := ⟨by simp, by simp, fun m _ => if hm : m = 0 then .inr (.inl hm) else .inr (.inr (by simp [tw, wt, ut0 (Nat.pos_of_ne_zero hm)]))⟩

private lemma footOf (t : ℕ) : ∀ {A : Set ℕ} {x : ℚ}, 0 ≤ x → rm A x t = 0 → ∃ s : Finset ℕ, x = wt s ∧ Ft s A := by
  induction t using Nat.strong_induction_on with | h t ih =>
    intro A x hx ht
    by_cases hx0 : x = 0
    · exact ⟨∅, hx0.trans (by simp [wt]), ftE A⟩
    have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hne : (cn A x).Nonempty := by_contra fun hnone => hxpos.ne' ((remNo hxpos t A hnone).symm.trans ht)
    let n := sInf (cn A x); have hleast : IsLeast (cn A x) n := ⟨Nat.sInf_mem hne, fun _ hm => Nat.sInf_le hm⟩
    have hrem : 0 ≤ x - ut n := sub_nonneg.2 ((ule hxpos (cpos hxpos hleast.1)).2 hleast.1.2)
    obtain ⟨s, hs, hs0, hsA, hsAlw⟩ : ∃ s, x - ut n = wt s ∧ Ft s (A \ {n}) := by
      cases t with
      | zero => exact ⟨∅, ((remZ A hxpos).symm.trans ht).trans (by simp [wt]), ftE _⟩
      | succ t => exact ih t (Nat.lt_succ_self t) hrem ((remS A hxpos t).symm.trans ht)
    have hn : n ∉ s := fun hns => (hsA hns).2 rfl
    have hsum : x = wt (insert n s) := by rw [wt, sum_insert hn]; change x = ut n + wt s; linarith only [hs]
    refine ⟨insert n s, hsum, fun h => (mem_insert.1 h).elim (fun h0 => (cpos hxpos hleast.1).ne' h0.symm) hs0,
      fun m hm => (mem_insert.1 hm).elim (fun h => h ▸ hleast.1.1) fun h => (hsA h).1, fun m hm => ?_⟩
    by_cases hmem : m ∈ insert n s
    · exact .inl hmem
    by_cases hm0 : m = 0
    · exact .inr (.inl hm0)
    refine .inr (.inr ?_)
    by_cases hmn : m < n
    · have hlt : x < ut m := lt_of_not_ge fun hle => hmn.not_ge (hleast.2 ⟨hm, (ule hxpos (Nat.pos_of_ne_zero hm0)).1 hle⟩)
      exact (hsum ▸ wtm (filter_subset _ _)).trans_lt hlt
    · have hbound : tw s m < ut m := ((hsAlw ⟨hm, fun heq => hmem (mem_insert.2 (.inl heq))⟩).resolve_left fun hs' => hmem (mem_insert_of_mem hs')).resolve_left hm0
      simpa only [tw, filter_insert, if_neg hmn] using hbound

private lemma zeroOf (s : Finset ℕ) : ∀ A, Ft s A → ∀ t, #s ≤ t → rm A (wt s) t = 0 := by
  induction s using induction_on_min with
  | empty => intro A _ t _; simpa [wt] using rem0 A (x := 0) le_rfl t
  | insert n s hmin ih =>
    intro A ⟨h0, hsub, hallowed⟩ t ht
    have hn : n ∉ s := fun hm => (lt_irrefl n) (hmin n hm)
    have hnpos : 0 < n := Nat.pos_of_ne_zero fun hn0 => h0 (mem_insert.2 (.inl hn0.symm))
    have hwi : wt (insert n s) = ut n + wt s := by simp [wt, hn]
    have hnle : ut n ≤ wt (insert n s) := hwi ▸ le_add_of_nonneg_right (sum_nonneg fun k _ => utnn k)
    have hx : 0 < wt (insert n s) := (ut0 hnpos).trans_le hnle
    have hselect : sInf (cn A (wt (insert n s))) = n := IsLeast.csInf_eq ⟨⟨hsub (mem_insert_self _ _), (ule hx hnpos).1 hnle⟩, fun m hm => le_of_not_gt fun hmn => by
      have hlt k (hk : k ∈ insert n s) : m < k := (mem_insert.1 hk).elim (fun h => h ▸ hmn) fun hk' => hmn.trans (hmin k hk')
      have htail : tw (insert n s) m = wt (insert n s) := by rw [tw, filter_true_of_mem hlt]
      have hmpos := cpos hx hm
      rcases hallowed hm.1 with hmem | hzero | hbound
      · exact (lt_irrefl m) (hlt m hmem)
      · exact hmpos.ne' hzero
      · rw [htail] at hbound; exact hbound.not_ge ((ule hx hmpos).2 hm.2)⟩
    have hfit' : Ft s (A \ {n}) := ⟨fun hm => h0 (mem_insert_of_mem hm), fun m hm => ⟨hsub (mem_insert_of_mem hm), fun heq => (hmin m hm).ne' heq⟩, fun m hm => by
      rcases hallowed hm.1 with hmem | hzero | hbound
      · exact .inl ((mem_insert.1 hmem).resolve_left fun heq => hm.2 heq)
      · exact .inr (.inl hzero)
      · exact .inr (.inr ((wtm (filter_subset_filter _ (subset_insert n s))).trans_lt hbound))⟩
    rw [card_insert_of_notMem hn] at ht
    cases t with
    | zero => omega
    | succ t => rw [remS A hx, hselect, hwi, add_sub_cancel_left]; exact ih _ hfit' t (by omega)

def OMA.answer : Set (ℚ × Set ℕ) := {p | p.1 ≤ 0 ∨ ∃ s : Finset ℕ, p.1 = wt s ∧ Ft s p.2}

theorem OMA.solution : Erdos282.erdos_282.variants.general.answer = OMA.answer → type_of% @Erdos282.erdos_282.variants.general := fun h x A => by
  rw [h]; simp only [OMA.answer, Set.mem_ofPred_eq]
  exact ⟨fun hterm => (le_or_gt x 0).elim .inl fun hx => let ⟨t, ht⟩ := eventually_atTop.1 hterm; .inr (footOf t hx.le (ht t le_rfl)),
    fun h => h.elim (fun hx => eventually_atTop.2 ⟨0, fun t _ => rem0 A hx t⟩) fun ⟨s, hx, hft⟩ => hx ▸ eventually_atTop.2 ⟨#s, zeroOf s A hft⟩⟩

end
