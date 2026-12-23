import OMAReductions.R_oeis_a031928_R1_H2_R1
open OMA.S_oeis_a031928
theorem P139 : P 139 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro q h1 h2
  set_option maxRecDepth 100000 in interval_cases q <;> decide
theorem P181 : P 181 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro q h1 h2
  set_option maxRecDepth 100000 in interval_cases q <;> decide
theorem noP (q : ℕ) (h : q < 139) : ¬ P q := by
  rintro ⟨hp, hp10, hgap⟩
  set_option maxRecDepth 100000 in
  interval_cases q <;> first
    | exact absurd hp (by decide)
    | exact absurd hp10 (by decide)
    | exact absurd (hgap 5 (by decide) (by decide)) (by decide)
    | exact absurd (hgap 11 (by decide) (by decide)) (by decide)
    | exact absurd (hgap 17 (by decide) (by decide)) (by decide)
    | exact absurd (hgap 23 (by decide) (by decide)) (by decide)
    | exact absurd (hgap 37 (by decide) (by decide)) (by decide)
    | exact absurd (hgap 41 (by decide) (by decide)) (by decide)
    | exact absurd (hgap 47 (by decide) (by decide)) (by decide)
    | exact absurd (hgap 67 (by decide) (by decide)) (by decide)
    | exact absurd (hgap 79 (by decide) (by decide)) (by decide)
    | exact absurd (hgap 83 (by decide) (by decide)) (by decide)
    | exact absurd (hgap 101 (by decide) (by decide)) (by decide)
    | exact absurd (hgap 107 (by decide) (by decide)) (by decide)
    | exact absurd (hgap 131 (by decide) (by decide)) (by decide)

theorem a1 : a 1 = 139 := by
  show Nat.nth P 0 = 139
  rw [Nat.nth_zero]
  apply le_antisymm
  · exact Nat.sInf_le P139
  · by_contra hlt
    push Not at hlt
    have hm : P (sInf {p | P p}) := Nat.sInf_mem (s := {p | P p}) ⟨139, P139⟩
    exact noP _ hlt hm

theorem noP2 (q : ℕ) (h1 : 139 < q) (h2 : q < 181) : ¬ P q := by
  rintro ⟨hp, hp10, hgap⟩
  set_option maxRecDepth 100000 in
  interval_cases q <;> first
    | exact absurd hp (by decide)
    | exact absurd hp10 (by decide)
    | exact absurd (hgap 163 (by decide) (by decide)) (by decide)
    | exact absurd (hgap 167 (by decide) (by decide)) (by decide)

theorem two_le_card (hf : (Set.ofPred P).Finite) : 1 < hf.toFinset.card := by
  have h139 : 139 ∈ hf.toFinset := by simp [P139]
  have h181 : 181 ∈ hf.toFinset := by simp [P181]
  have : 1 < ({139, 181} : Finset ℕ).card := by decide
  refine lt_of_lt_of_le this (Finset.card_le_card ?_)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl
  · exact h139
  · exact h181

theorem a2 : a 2 = 181 := by
  show Nat.nth P 1 = 181
  have h0 : Nat.nth P 0 = 139 := a1
  have h01 : Nat.nth P 0 < Nat.nth P 1 := Nat.nth_lt_nth' (by norm_num) (fun hf => two_le_card hf)
  have hmem : P (Nat.nth P 1) := Nat.nth_mem 1 (fun hf => two_le_card hf)
  -- lower bound
  have hlow : 181 ≤ Nat.nth P 1 := by
    by_contra hlt
    push Not at hlt
    have hgt : 139 < Nat.nth P 1 := by omega
    exact noP2 _ hgt hlt hmem
  -- upper bound
  have hup : Nat.nth P 1 ≤ 181 := by
    by_contra hgt
    push Not at hgt
    have := Nat.le_nth_of_lt_nth_succ (k := 0) (a := 181) (by simpa using hgt) P181
    omega
  exact le_antisymm hup hlow

theorem OMA.solution : OMA.R_oeis_a031928_R1_H2_R1.H1 := by
  intro j _ hj
  subst hj
  rw [a2, a1]
  have h1 : ((139 : ℕ) : ℝ) ^ (1 + 1 / ((1 : ℕ) : ℝ)) = 19321 := by
    norm_num
  rw [h1]
  norm_num
