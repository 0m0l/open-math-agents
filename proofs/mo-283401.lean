import OMAStatements.S_mo_283401

open scoped BigOperators

namespace OMA

lemma lowCostSplit {α : Type*} [DecidableEq α] (s : Finset α) (c : α → ℝ)
    (k : ℕ) (hk : k ≤ s.card) :
    ∃ t : Finset α, t ⊆ s ∧ t.card = k ∧
      ∀ i ∈ t, ∀ j ∈ s, j ∉ t → c i ≤ c j := by
  induction k generalizing s with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ k ih =>
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s c hs
    have hk' : k ≤ (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨t, hts, htk, ht⟩ := ih (s.erase a) hk'
    have hat : a ∉ t := fun h => (Finset.mem_erase.mp (hts h)).1 rfl
    refine ⟨insert a t, ?_, by rw [Finset.card_insert_of_notMem hat, htk], ?_⟩
    · exact Finset.insert_subset ha (hts.trans (Finset.erase_subset _ _))
    · intro i hi j hj hj'
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hmin j hj
      · exact ht i hi j (Finset.mem_erase.mpr ⟨fun h => hj' (h ▸ Finset.mem_insert_self _ _), hj⟩)
          (fun h => hj' (Finset.mem_insert_of_mem h))

lemma lowCostRound {α : Type*} [DecidableEq α] (s : Finset α) (c q : α → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hq : ∀ i ∈ s, q i ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) (hk : (k : ℝ) ≤ ∑ i ∈ s, q i) :
    ∃ t : Finset α, t ⊆ s ∧ t.card = k ∧
      (∑ i ∈ t, c i) ≤ ∑ i ∈ s, q i * c i := by
  have hk' : k ≤ s.card := by
    have h : (∑ i ∈ s, q i) ≤ (s.card : ℝ) := by
      simpa using Finset.sum_le_sum (fun i hi => (hq i hi).2)
    exact_mod_cast hk.trans h
  obtain ⟨t, hts, htk, ht⟩ := lowCostSplit s c k hk'
  refine ⟨t, hts, htk, ?_⟩
  by_cases ht' : t.Nonempty
  · obtain ⟨a, ha, haMax⟩ := Finset.exists_max_image t c ht'
    have hqsplit := Finset.sum_sdiff (f := q) hts
    have hmass : (∑ i ∈ t, (1 - q i)) ≤ ∑ i ∈ s \ t, q i := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, htk]
      linarith
    have hcost : (∑ i ∈ t, c i) ≤ ∑ i ∈ t, (q i * c i + (1 - q i) * c a) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_left (haMax i hi) (sub_nonneg.mpr (hq i (hts hi)).2)
      linarith
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hcost
    have hrest : (∑ i ∈ s \ t, q i * c a) ≤ ∑ i ∈ s \ t, q i * c i := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨his, hit⟩ := Finset.mem_sdiff.mp hi
      exact mul_le_mul_of_nonneg_left (ht a ha i his hit) (hq i his).1
    rw [← Finset.sum_mul] at hrest
    have h := mul_le_mul_of_nonneg_right hmass (hc a (hts ha))
    have hsplit := Finset.sum_sdiff (f := fun i => q i * c i) hts
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht', Finset.sum_empty]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hq i hi).1 (hc i hi)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_283401.main := by
  intro A B _ _ _ _ E w x hw hx _ hf
  let p : A × B → A := Prod.fst
  let fibers : A → Finset (A × B) := fun a => E.filter fun e => p e = a
  have hne (a : A) : (fibers a).Nonempty := by
    by_contra hn
    have h : (1 / 2 : ℝ) ≤ ∑ e ∈ fibers a, x e := (hf a).1
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at h
    norm_num at h
  have hmin (a : A) : ∃ e ∈ fibers a, ∀ f ∈ fibers a, w e ≤ w f :=
    Finset.exists_min_image (fibers a) w (hne a)
  choose m hm hmmin using hmin
  have hp (a : A) : p (m a) = a := (Finset.mem_filter.mp (hm a)).2
  have hmE (a : A) : m a ∈ E := (Finset.mem_filter.mp (hm a)).1
  have hinj : Function.Injective m := fun a b h => (hp a).symm.trans ((congrArg p h).trans (hp b))
  let q : A → ℝ := fun a => ∑ e ∈ fibers a, x e
  have hq (a : A) : q a ∈ Set.Icc (0 : ℝ) 1 := ⟨by
    exact Finset.sum_nonneg fun e he => hx e (Finset.mem_filter.mp he).1, (hf a).2⟩
  have hsum : (∑ a : A, q a) = ∑ e ∈ E, x e := Finset.sum_fiberwise E p x
  have hcost : (∑ a : A, q a * w (m a)) ≤ ∑ e ∈ E, x e * w e := by
    rw [← Finset.sum_fiberwise E p (fun e => x e * w e)]
    apply Finset.sum_le_sum
    intro a _
    change (∑ e ∈ fibers a, x e) * w (m a) ≤ ∑ e ∈ fibers a, x e * w e
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun e he =>
      mul_le_mul_of_nonneg_left (hmmin a e he) (hx e (Finset.mem_filter.mp he).1)
  let k := Nat.floor (∑ e ∈ E, x e)
  have hk : (k : ℝ) ≤ ∑ a : A, q a := by
    rw [hsum]
    exact Nat.floor_le (Finset.sum_nonneg hx)
  obtain ⟨t, _, htk, ht⟩ := OMA.lowCostRound Finset.univ (w ∘ m) q
    (fun i _ => hw (m i) (hmE i)) (fun i _ => hq i) k hk
  let emb : A ↪ A × B := ⟨m, hinj⟩
  refine ⟨t.map emb, ?_, ?_, (Finset.card_map emb).trans htk, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
    exact hmE i
  · intro a
    apply Finset.card_le_one.mpr
    intro e he f hf'
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp he).1
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hf').1
    have hi : p (m i) = a := (Finset.mem_filter.mp he).2
    have hj : p (m j) = a := (Finset.mem_filter.mp hf').2
    exact congrArg m ((hp i).symm.trans (hi.trans (hj.symm.trans (hp j))))
  · rw [Finset.sum_map]
    exact ht.trans hcost
