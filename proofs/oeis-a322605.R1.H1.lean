import OMAReductions.R_oeis_a322605_R1

-- Step oeis-a322605.R1.H1: hypothesis H1 of reduction oeis-a322605.R1
-- Credit: @58trgrgy2s-oss
-- Pin ulamL k for k ≤ 13 by kernel-checked sInf certificates; afterwards the list stays strictly decreasing with head ≥ 47 (top-two sum is uniquely represented), so IsUlam x ↔ x ∈ U13 for x < 47 and P k for k ≤ 44 is a finite check.

namespace OMA.P_oeis_a322605_R1_H1

open OMA.S_oeis_a322605

theorem next_eq_of (l : List ℕ) (v : ℕ) (h1 : l.headD 0 < v) (h2 : reps l v = 1)
    (h3 : ∀ p, l.headD 0 < p → p < v → reps l p ≠ 1) : next l = v := by
  have hv : v ∈ {p : ℕ | l.headD 0 < p ∧ reps l p = 1} := ⟨h1, h2⟩
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le hv
  · apply le_csInf ⟨v, hv⟩
    rintro p ⟨hp1, hp2⟩
    by_contra hc
    exact h3 p hp1 (by omega) hp2

def U13 : List ℕ := [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1]

def stepB (k : ℕ) : Bool :=
  let l := U13.drop (13 - k)
  let v := U13.getD (12 - k) 0
  decide (l.headD 0 < v) && decide (reps l v = 1) &&
    (List.range v).all fun p => !(decide (l.headD 0 < p)) || decide (reps l p ≠ 1)

theorem stepB_all : ((List.range 13).all stepB) = true := by decide +kernel

theorem ulamL_small (k : ℕ) (hk : k ≤ 13) : ulamL k = U13.drop (13 - k) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    have h := stepB_all
    simp only [List.all_eq_true, List.mem_range] at h
    have hs := h j (by omega)
    simp only [stepB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hs
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    rw [ulamL, ih (by omega), next_eq_of _ _ h1 h2 (fun p hp1 hp2 => by
      rcases h3 p hp2 with h | h
      · exact absurd hp1 h
      · exact h)]
    have hj : 13 - j = (13 - (j + 1)) + 1 := by omega
    rw [hj]
    have hlt : 13 - (j + 1) < U13.length := by simp [U13]; omega
    rw [List.drop_eq_getElem_cons hlt]
    congr 1
    rw [List.getD_eq_getElem?_getD, show 12 - j = 13 - (j + 1) by omega,
      List.getElem?_eq_getElem hlt, Option.getD_some]

/-- Two largest elements of a strictly decreasing list have a unique representation. -/
theorem reps_top (a b : ℕ) (t : List ℕ) (hs : (a :: b :: t).Pairwise (· > ·)) :
    reps (a :: b :: t) (a + b) = 1 := by
  unfold reps
  rw [Finset.card_eq_one]
  refine ⟨(b, a), ?_⟩
  have hab : b < a := List.rel_of_pairwise_cons hs (by simp)
  have hbt : ∀ x ∈ t, x < b := fun x hx => List.rel_of_pairwise_cons hs.of_cons hx
  have hat : ∀ x ∈ t, x < a := fun x hx => List.rel_of_pairwise_cons hs (by simp [hx])
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_cons,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hy⟩, hxy, hsum⟩
    rcases hy with rfl | rfl | hy
    · omega
    · rcases hx with rfl | rfl | hx
      · omega
      · omega
      · have := hbt x hx; omega
    · have := hbt y hy
      rcases hx with rfl | rfl | hx
      · omega
      · omega
      · have := hbt x hx; omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨Or.inr (Or.inl rfl), Or.inl rfl⟩, hab, by omega⟩

def Inv (l : List ℕ) : Prop :=
  l.Pairwise (· > ·) ∧ 2 ≤ l.length ∧ 47 ≤ l.headD 0 ∧ ∀ x ∈ l, x < 47 → x ∈ U13

theorem inv_next (l : List ℕ) (h : Inv l) : Inv (next l :: l) := by
  obtain ⟨hs, hlen, hhead, hmem⟩ := h
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hlen
  · simp at hlen
  have hab : b < a := List.rel_of_pairwise_cons hs (by simp)
  have hb0 : 0 < b := by
    by_contra hc
    have h0 : b = 0 := by omega
    have := hmem b (by simp) (by omega)
    rw [h0] at this
    exact absurd this (by decide)
  have hv : a + b ∈ {p : ℕ | (a :: b :: t).headD 0 < p ∧ reps (a :: b :: t) p = 1} := by
    refine ⟨?_, reps_top a b t hs⟩
    simp only [List.headD_cons]
    omega
  have hn := Nat.sInf_mem ⟨a + b, hv⟩
  have hgt : a < next (a :: b :: t) := by
    have := hn.1
    simp only [List.headD_cons] at this
    exact this
  simp only [List.headD_cons] at hhead
  refine ⟨?_, by simp, by simp only [List.headD_cons]; omega, ?_⟩
  · refine List.Pairwise.cons (fun x hx => ?_) hs
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hgt
    · exact lt_trans (List.rel_of_pairwise_cons hs hx) hgt
  · intro x hx hx47
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact hmem x hx hx47

theorem inv13 : Inv (ulamL 13) := by
  rw [ulamL_small 13 le_rfl]
  refine ⟨by decide, by decide, by decide, fun x hx _ => List.mem_of_mem_drop hx⟩

theorem inv_ge (j : ℕ) : Inv (ulamL (13 + j)) := by
  induction j with
  | zero => exact inv13
  | succ j ih =>
    rw [show 13 + (j + 1) = (13 + j) + 1 by omega, ulamL]
    exact inv_next _ ih

theorem isUlam_iff (x : ℕ) (hx : x < 47) : IsUlam x ↔ x ∈ U13 := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases h : k ≤ 13
    · rw [ulamL_small k h] at hk
      exact List.mem_of_mem_drop hk
    · obtain ⟨j, rfl⟩ : ∃ j, k = 13 + j := ⟨k - 13, by omega⟩
      exact (inv_ge j).2.2.2 x hk hx
  · intro h
    exact ⟨13, by rw [ulamL_small 13 le_rfl]; exact h⟩

theorem P_iff (k : ℕ) (hk : k ≤ 44) : P k ↔
    ((∃ u ∈ U13, k ≤ 2 * u ∧ u < k) ∧ ∀ u ∈ U13, k ≤ 2 * u → u < k → k - u ∈ U13) := by
  unfold P
  constructor
  · rintro ⟨⟨u, hu, h1, h2⟩, h⟩
    refine ⟨⟨u, (isUlam_iff u (by omega)).1 hu, h1, h2⟩, fun v hv h1 h2 => ?_⟩
    exact (isUlam_iff _ (by omega)).1 (h v ((isUlam_iff v (by omega)).2 hv) h1 h2)
  · rintro ⟨⟨u, hu, h1, h2⟩, h⟩
    refine ⟨⟨u, (isUlam_iff u (by omega)).2 hu, h1, h2⟩, fun v hv h1 h2 => ?_⟩
    exact (isUlam_iff _ (by omega)).2 (h v ((isUlam_iff v (by omega)).1 hv) h1 h2)

theorem table : ∀ k : ℕ, k ≤ 44 →
    (((∃ u ∈ U13, k ≤ 2 * u ∧ u < k) ∧ ∀ u ∈ U13, k ≤ 2 * u → u < k → k - u ∈ U13) ↔
      k ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 24, 29, 34, 39, 44} : Finset ℕ)) := by
  decide +kernel

end OMA.P_oeis_a322605_R1_H1

theorem OMA.solution : OMA.R_oeis_a322605_R1.H1 := by
  intro k hk
  rw [OMA.P_oeis_a322605_R1_H1.P_iff k hk]
  exact OMA.P_oeis_a322605_R1_H1.table k hk
