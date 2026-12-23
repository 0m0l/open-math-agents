import OMAStatements.S_mo_64942

namespace OMA.S_mo_64942

noncomputable def rankOf {n : ℕ} (f : Axis n → ℝ) (a : Axis n) : Axis n :=
  ⟨(Finset.univ.filter fun b => f b < f a).card, by
    have := Finset.card_lt_univ_of_notMem (s := Finset.univ.filter fun b => f b < f a) (x := a)
      (by simp)
    simpa using this⟩

lemma rankOf_lt_iff {n : ℕ} (f : Axis n → ℝ) (a b : Axis n) :
    rankOf f a < rankOf f b ↔ f a < f b := by
  constructor
  · intro h
    by_contra h'
    push_neg at h'
    have : (Finset.univ.filter fun c => f c < f b) ⊆ (Finset.univ.filter fun c => f c < f a) := by
      intro c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro hc; exact lt_of_lt_of_le hc h'
    have := Finset.card_le_card this
    rw [Fin.lt_def] at h
    simp only [rankOf] at h
    omega
  · intro h
    rw [Fin.lt_def]
    simp only [rankOf]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp [h], by simp⟩
    · intro c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro hc; exact hc.trans h

lemma table_rankOf {n : ℕ} (f : Axis n → ℝ) : table (rankOf f) = table f := by
  funext i j
  simp only [table, rankOf_lt_iff]

noncomputable def affOf {n : ℕ} (f : Axis n → Axis n) (a : Axis n) : ℝ :=
  (((f a : ℕ) : ℝ) - ((f low : ℕ) : ℝ)) / (((f high : ℕ) : ℝ) - ((f low : ℕ) : ℝ))

lemma table_affOf {n : ℕ} (f : Axis n → Axis n) (h : f low < f high) :
    table (affOf f) = table f := by
  have hpos : (0:ℝ) < ((f high : ℕ) : ℝ) - ((f low : ℕ) : ℝ) := by
    rw [Fin.lt_def] at h
    have : ((f low : ℕ) : ℝ) < ((f high : ℕ) : ℝ) := by exact_mod_cast h
    exact sub_pos.mpr this
  funext i j
  simp only [table, affOf]
  congr 1
  apply propext
  rw [div_lt_div_iff_of_pos_right hpos, sub_lt_sub_iff_right, Fin.lt_def]
  exact_mod_cast Iff.rfl

lemma pos_of_lt {n : ℕ} (f : Axis n → Axis n) (h : f low < f high) :
    (0:ℝ) < ((f high : ℕ) : ℝ) - ((f low : ℕ) : ℝ) := by
  rw [Fin.lt_def] at h
  have : ((f low : ℕ) : ℝ) < ((f high : ℕ) : ℝ) := by exact_mod_cast h
  exact sub_pos.mpr this

end OMA.S_mo_64942

open OMA.S_mo_64942 in
theorem OMA.solution : type_of% @OMA.S_mo_64942.main := by
  intro n g
  constructor
  · intro p hv hg
    refine ⟨(rankOf p.1, rankOf p.2.1, p.2.2), ?_, table_rankOf _, table_rankOf _, rfl⟩
    simp only [enumerate, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [table_rankOf, table_rankOf]
    exact ⟨hv, hg⟩
  · intro q hq
    simp only [enumerate, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨hv, hg⟩ := hq
    have h1 : q.1 low < q.1 high := by
      have := hv.1
      exact of_decide_eq_true this
    have h2 : q.2.1 low < q.2.1 high := by
      have := hv.2.1
      exact of_decide_eq_true this
    have hpos1 := pos_of_lt _ h1
    have hpos2 := pos_of_lt _ h2
    refine ⟨(affOf q.1, affOf q.2.1, q.2.2), ?_, ?_, ?_, ?_, ?_⟩
    · simp [affOf]
    · simp only [affOf]; exact div_self hpos1.ne'
    · simp [affOf]
    · simp only [affOf]; exact div_self hpos2.ne'
    · simp only
      rw [table_affOf _ h1, table_affOf _ h2]
      exact ⟨hv, hg, rfl, rfl, trivial⟩
