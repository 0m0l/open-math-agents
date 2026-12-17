import OMAReductions.R_oeis_a055180_R2

-- Credit: @Deldor14
-- The split into old and new reporters is due to @istamenkovic in
-- reductions/oeis-a055180.R2.lean. See also https://oeis.org/A055180.
open Finset OMA.S_oeis_a055180 OMA.R_oeis_a055180_R2

private theorem distinct_sources (xs : List ℕ) : xs.eraseDups.Nodup := by
  suffices ∀ ys : List ℕ, ys.Nodup → (List.eraseDupsBy.loop (· == ·) xs ys).Nodup from
    this [] (by simp)
  induction xs with
  | nil => intro ys hy; simpa [List.eraseDupsBy.loop] using hy
  | cons a xs ih =>
    intro ys hy
    rw [List.eraseDupsBy.loop]
    cases h : ys.any (a == ·) with
    | true => exact ih ys hy
    | false =>
      apply ih
      have ha : a ∉ ys := by
        intro hm
        have : ys.any (a == ·) = true := List.any_eq_true.mpr ⟨a, hm, by simp⟩
        simp [h] at this
      exact List.nodup_cons.mpr ⟨ha, hy⟩

private theorem pairs_count (xs ys : List ℕ) (s : Finset ℕ) (hd : ys.Nodup) :
    ∑ x ∈ s, (ys.flatMap (fun y => [y, xs.count y])).count x =
      ∑ y ∈ ys.toFinset, ((if y ∈ s then 1 else 0) + (if xs.count y ∈ s then 1 else 0)) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.nodup_cons.mp hd
    rw [List.toFinset_cons, sum_insert (by simpa using hy)]
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.count_cons,
      beq_iff_eq, sum_add_distrib, ih ht]
    simp [eq_comm, add_comm, add_left_comm, add_assoc]

private def reports (s : Finset ℕ) (i y : ℕ) : Prop :=
  y ∈ stage i ∧ (stage i).count y ∈ s

private instance (s : Finset ℕ) (i y : ℕ) : Decidable (reports s i y) := by
  unfold reports
  infer_instance

private theorem round_bound (s : Finset ℕ) (i T : ℕ) (hi : i ≤ T) :
    ∑ x ∈ s, (nextSegment (stage i)).count x ≤
      s.card + ((stage T).toFinset.filter (reports s i)).card := by
  unfold nextSegment
  rw [pairs_count _ _ _ (distinct_sources _), sum_add_distrib]
  simp only [sum_boole, Nat.cast_id]
  apply Nat.add_le_add
  · exact card_le_card (fun y hy => (mem_filter.mp hy).2)
  · apply card_le_card
    intro y hy
    obtain ⟨hm,hs⟩ := mem_filter.mp hy
    have hm' := List.mem_eraseDups.mp (List.mem_toFinset.mp hm)
    exact mem_filter.mpr ⟨support_mono hi (List.mem_toFinset.mpr hm'),hm',hs⟩

private theorem total_bound (s : Finset ℕ) (T : ℕ) :
    ∑ x ∈ s, (stage T).count x ≤ s.card * (T+1) +
      ∑ y ∈ (stage T).toFinset, ((range T).filter fun i => reports s i y).card := by
  have aux (n : ℕ) (hn : n ≤ T) :
      ∑ x ∈ s, (stage n).count x ≤ s.card * (n+1) +
        ∑ i ∈ range n, ((stage T).toFinset.filter (reports s i)).card := by
    induction n with
    | zero =>
      simp only [stage, zero_add, mul_one, range_zero, sum_empty, add_zero]
      calc
        _ ≤ ∑ _x ∈ s, 1 := by
          apply sum_le_sum
          intro x _
          simp [List.count_cons]
          split <;> simp
        _ = _ := by simp
    | succ n ih =>
      rw [stage, sum_range_succ, Nat.mul_succ s.card (n+1)]
      simp only [List.count_append, sum_add_distrib]
      have h := ih (by omega)
      have hh := round_bound s n T (by omega)
      omega
  have h := aux T le_rfl
  simp only [card_filter] at h ⊢
  rw [sum_comm (s := range T)] at h
  exact h

theorem OMA.solution : OMA.R_oeis_a055180_R2.H1 := by
  intro t h s
  let R (y : ℕ) := ((range (t+h)).filter fun i => reports s i y).card
  have old (y : ℕ) : R y ≤ s.card := by
    apply card_le_card_of_injOn (fun i => (stage i).count y)
    · intro i hi
      exact (mem_filter.mp hi).2.2
    · intro i hi j hj he
      have hyi : y ∈ stage i := (mem_filter.mp hi).2.1
      have hyj : y ∈ stage j := (mem_filter.mp hj).2.1
      change (stage i).count y = (stage j).count y at he
      rcases le_total i j with hij | hji
      · have := count_growth hyi hij
        omega
      · have := count_growth hyj hji
        omega
  have fresh (y : ℕ) (hy : y ∉ (stage t).toFinset) : R y ≤ h := by
    have hc : (Ico t (t+h)).card = h := by simp
    refine le_trans ?_ hc.le
    apply card_le_card
    intro i hi
    obtain ⟨hit,hr⟩ := mem_filter.mp hi
    refine mem_Ico.mpr ⟨?_, mem_range.mp hit⟩
    exact le_of_not_gt fun hlt => hy (support_mono hlt.le (List.mem_toFinset.mpr hr.1))
  have sub := support_mono (Nat.le_add_right t h)
  have ho : ∑ y ∈ (stage t).toFinset, R y ≤ (stage t).toFinset.card * s.card := by
    simpa using sum_le_sum (s := (stage t).toFinset) (fun y _ => old y)
  have hf : ∑ y ∈ (stage (t+h)).toFinset \ (stage t).toFinset, R y ≤
      ((stage (t+h)).toFinset.card - (stage t).toFinset.card) * h := by
    simpa [card_sdiff_of_subset sub] using
      sum_le_sum (s := (stage (t+h)).toFinset \ (stage t).toFinset)
        (fun y hy => fresh y (mem_sdiff.mp hy).2)
  have hr := Nat.add_le_add hf ho
  rw [sum_sdiff sub] at hr
  refine (total_bound s (t+h)).trans ((Nat.add_le_add_left hr _).trans ?_)
  exact le_of_eq (by ring)
