import OMAStatements.S_mo_509826

open OMA.S_mo_509826

namespace OMA.P_mo_509826

noncomputable def ratBetween (l r : ℝ) : ℝ :=
  if h : l < r then (Classical.choose (exists_rat_btwn h) : ℚ) else 0

lemma ratBetween_spec {l r : ℝ} (h : l < r) :
    l < ratBetween l r ∧ ratBetween l r < r ∧ ratBetween l r ∈ rationalMoves := by
  unfold ratBetween
  rw [dif_pos h]
  exact ⟨(Classical.choose_spec (exists_rat_btwn h)).1,
    (Classical.choose_spec (exists_rat_btwn h)).2, ⟨_, rfl⟩⟩

lemma pair_pos {M : Set ℝ} {a b : ℕ → ℝ} (h : Legal M a b) (n : ℕ) :
    0 < a n + b n := by
  linarith [(h.1 n).1, (h.1 n).2.1]

lemma boundSeries (f : ℕ → ℝ) (d : ℝ)
    (hn : ∀ n, 0 ≤ f n) (hb : ∀ n, f n ≤ d / 2 / 2 ^ n) :
    ∃ s, 0 ≤ s ∧ s ≤ d ∧ HasSum f s := by
  have hs := Summable.of_nonneg_of_le hn hb (summable_geometric_two' d)
  exact ⟨∑' n, f n, tsum_nonneg hn,
    hasSum_le hb hs.hasSum (hasSum_geometric_two' d), hs.hasSum⟩

lemma shiftSum (f : ℕ → ℝ) (s : ℝ)
    (h : HasSum (fun n => f (n + 1)) s) :
    HasSum f (s + f 0) := by
  simpa using (hasSum_nat_add_iff (f := f) 1).mp h

lemma iwin (α : ℝ) (hp : 0 < α) : IWins Set.univ (Set.Ioo α (2 * α)) := by
  classical
  let mv : ℕ → ℝ → ℝ → ℝ := fun n u v =>
    if u < α then min (v / 2) ((α - u) / 8 / 2 ^ n) else v / 2
  refine ⟨α, mv, hp, Set.mem_univ _, ?_, ?_⟩
  · intro n u v hu hv _ _
    by_cases h : u < α
    · dsimp [mv]
      rw [if_pos h]
      refine ⟨lt_min (by linarith) (by positivity), ?_, Set.mem_univ _⟩
      exact (min_le_left _ _).trans_lt (by linarith)
    · dsimp [mv]
      rw [if_neg h]
      exact ⟨by linarith, by linarith, Set.mem_univ _⟩
  · intro a b hl hfirst hmove
    have hb : b 0 < α := by rw [← hfirst]; exact (hl.1 0).2.1
    have hbound (n : ℕ) : a (n + 1) ≤ (α - b 0) / 8 / 2 ^ n := by
      rw [hmove n]
      simp only [mv, if_pos hb]
      exact min_le_right _ _
    obtain ⟨s, hs0, hsd, hs⟩ :=
      boundSeries (fun n => a (n+1) + b (n+1)) ((α - b 0) / 2)
        (fun n => (pair_pos hl (n+1)).le) (by
          intro n
          have h := hbound n
          have h' := (hl.1 (n+1)).2.1
          have he : ((α - b 0) / 2) / 2 / 2 ^ n =
              2 * ((α - b 0) / 8 / 2 ^ n) := by ring
          rw [he]
          linarith)
    refine ⟨s + (a 0 + b 0), ?_, shiftSum (fun n => a n + b n) s hs⟩
    rw [Set.mem_Ioo, hfirst]
    constructor <;> linarith [(hl.1 0).1]

lemma iiwin (α : ℝ) (hirr : α ∉ rationalMoves) :
    IIWins rationalMoves (Set.Ioo α (2 * α)) := by
  classical
  let mv : ℕ → ℝ → ℝ → ℝ := fun n u v =>
    if u < α then ratBetween 0 (min v ((α - u) / 8 / 2 ^ n))
    else if n = 0 then ratBetween (max 0 (2 * α - u)) v
    else ratBetween 0 v
  refine ⟨mv, ?_, ?_⟩
  · intro n u v hu hv hum hvm he
    by_cases h : u < α
    · have hs := ratBetween_spec (l := 0)
          (lt_min hv (by positivity : 0 < (α - u) / 8 / 2 ^ n))
      simp only [mv, if_pos h]
      exact ⟨hs.1, hs.2.1.trans_le (min_le_left _ _), hs.2.2⟩
    · have hu' : α < u := by
        rcases lt_or_eq_of_le (le_of_not_gt h) with hlt | heq
        · exact hlt
        · exact False.elim (hirr (heq ▸ hum))
      by_cases hn : n = 0
      · have hvu := he hn
        have hh : max 0 (2 * α - u) < v := max_lt hv (by rw [hvu]; linarith)
        have hs := ratBetween_spec hh
        simp only [mv, if_neg h, if_pos hn]
        exact ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩
      · simp only [mv, if_neg h, if_neg hn]
        exact ratBetween_spec hv
  · intro a b hl hmove
    rintro ⟨s, hsA, hs⟩
    have hp (n : ℕ) : 0 < a n := (hl.1 n).1.trans (hl.1 n).2.1
    by_cases h : a 0 < α
    · have hbound (n : ℕ) : b n ≤ (α - a 0) / 8 / 2 ^ n := by
        rw [hmove n]
        simp only [mv, if_pos h]
        have hh : 0 < min (a n) ((α - a 0) / 8 / 2 ^ n) :=
          lt_min (hp n) (by positivity)
        exact (ratBetween_spec hh).2.1.le.trans (min_le_right _ _)
      obtain ⟨t, ht0, htd, ht⟩ :=
        boundSeries (fun n => a (n+1) + b (n+1)) ((α - a 0) / 2)
          (fun n => (pair_pos hl (n+1)).le) (by
            intro n
            have h₁ := hbound n
            have h₂ := hl.2 n
            have h₃ := (hl.1 (n+1)).2.1
            have he : ((α - a 0) / 2) / 2 / 2 ^ n =
                2 * ((α - a 0) / 8 / 2 ^ n) := by ring
            rw [he]
            linarith)
      have hsum := shiftSum (fun n => a n + b n) t ht
      have heq := hs.unique hsum
      have hb := hbound 0
      norm_num at hb
      exact (not_lt_of_ge (show s ≤ α by linarith)) hsA.1
    · have hu' : α < a 0 := by
        rcases lt_or_eq_of_le (le_of_not_gt h) with hlt | heq
        · exact hlt
        · exact False.elim (hirr (heq ▸ (hl.1 0).2.2.1))
      have hb : 2 * α - a 0 < b 0 := by
        rw [hmove 0]
        simp only [mv, if_neg h, if_pos rfl]
        have hh : max 0 (2 * α - a 0) < a 0 :=
          max_lt (hp 0) (by linarith)
        exact (le_max_right _ _).trans_lt (ratBetween_spec hh).1
      have hs0 : a 0 + b 0 ≤ s :=
        le_hasSum hs 0 (fun n _ => (pair_pos hl n).le)
      exact (not_lt_of_ge (show 2 * α ≤ s by linarith)) hsA.2

end OMA.P_mo_509826

theorem OMA.solution : type_of% @OMA.S_mo_509826.main := by
  intro α hp hi
  exact ⟨OMA.P_mo_509826.iwin α hp, OMA.P_mo_509826.iiwin α hi⟩
