import OMAStatements.S_arxiv_2606_01232

namespace OMA.P_arxiv_2606_01232

open Finset

theorem key (n : ℕ) (a : Fin n → ℝ) :
    ∑ i, ∑ j, (a i - a j) ^ 2 = 2 * (n * ∑ i, a i ^ 2) - 2 * (∑ i, a i) ^ 2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

end OMA.P_arxiv_2606_01232

open Finset OMA.S_arxiv_2606_01232 OMA.P_arxiv_2606_01232 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_01232.main := by
  intro n r hr
  obtain ⟨j0, hj0⟩ : ∃ j, r j ≠ 0 := by
    by_contra h
    exact hr (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
  have hn : (0 : ℝ) < n := by
    have : 0 < n := Fin.pos j0
    exact_mod_cast this
  have hS : 0 < ∑ j, r j ^ 2 :=
    sum_pos' (fun j _ => sq_nonneg _) ⟨j0, mem_univ _, by positivity⟩
  have hQ : ∑ j, r j ^ 4 = ∑ j, (r j ^ 2) ^ 2 := sum_congr rfl fun j _ => by ring
  have hkey := key n (fun j => r j ^ 2)
  rw [← hQ] at hkey
  have hnn : 0 ≤ ∑ i, ∑ j, (r i ^ 2 - r j ^ 2) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have hle : ∀ j, r j ^ 2 ≤ ∑ k, r k ^ 2 := fun j =>
    single_le_sum (f := fun k => r k ^ 2) (fun k _ => sq_nonneg _) (mem_univ j)
  have hdiff : (∑ j, r j ^ 2) ^ 2 - ∑ j, r j ^ 4
      = ∑ j, r j ^ 2 * ((∑ k, r k ^ 2) - r j ^ 2) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [sq]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  have hterm : ∀ j, 0 ≤ r j ^ 2 * ((∑ k, r k ^ 2) - r j ^ 2) := fun j =>
    mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hle j))
  have hdnn : 0 ≤ ∑ j, r j ^ 2 * ((∑ k, r k ^ 2) - r j ^ 2) :=
    sum_nonneg fun j _ => hterm j
  have hS2 : 0 < (∑ j, r j ^ 2) ^ 2 := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold ipr
    rw [le_div_iff₀ hS2]
    linarith
  · unfold ipr
    rw [div_eq_iff hS2.ne']
    constructor
    · intro h i j
      have h0 : ∑ i, ∑ j, (r i ^ 2 - r j ^ 2) ^ 2 = 0 := by linarith
      have h1 := (sum_eq_zero_iff_of_nonneg
        (fun i _ => sum_nonneg fun j _ => sq_nonneg (r i ^ 2 - r j ^ 2))).1 h0 i (mem_univ _)
      have h2 := (sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg (r i ^ 2 - r j ^ 2))).1 h1 j (mem_univ _)
      have h3 : r i ^ 2 = r j ^ 2 := by
        have := (pow_eq_zero_iff two_ne_zero).1 h2
        linarith
      exact (sq_eq_sq_iff_abs_eq_abs _ _).1 h3
    · intro h
      have h0 : ∑ i, ∑ j, (r i ^ 2 - r j ^ 2) ^ 2 = 0 := by
        refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
        rw [(sq_eq_sq_iff_abs_eq_abs _ _).2 (h i j)]
        ring
      linarith
  · unfold ipr
    rw [div_le_iff₀ hS2]
    nlinarith
  · unfold ipr
    rw [div_eq_iff hS2.ne']
    constructor
    · intro h
      have hQS : ∑ j, r j ^ 4 = (∑ j, r j ^ 2) ^ 2 := mul_left_cancel₀ hn.ne' h
      have h0 : ∑ j, r j ^ 2 * ((∑ k, r k ^ 2) - r j ^ 2) = 0 := by linarith
      have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => hterm j)).1 h0
      have hval : ∀ j, r j ≠ 0 → r j ^ 2 = ∑ k, r k ^ 2 := by
        intro j hj
        have := hz j (mem_univ _)
        rcases mul_eq_zero.1 this with h1 | h1
        · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h1) hj
        · linarith
      refine ⟨j0, hj0, fun k hk => ?_⟩
      by_contra hne
      have hpair : ∑ j ∈ ({k, j0} : Finset (Fin n)), r j ^ 2 ≤ ∑ j, r j ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => sq_nonneg _
      rw [sum_pair hne, hval k hk, hval j0 hj0] at hpair
      linarith
    · rintro ⟨j, hj, huniq⟩
      have hz : ∀ k, k ≠ j → r k = 0 := fun k hk => by
        by_contra h
        exact hk (huniq k h)
      have e1 : ∑ k, r k ^ 2 = r j ^ 2 :=
        sum_eq_single j (fun k _ hk => by simp [hz k hk]) (fun h => absurd (mem_univ _) h)
      have e2 : ∑ k, r k ^ 4 = r j ^ 4 :=
        sum_eq_single j (fun k _ hk => by simp [hz k hk]) (fun h => absurd (mem_univ _) h)
      rw [e1, e2]
      ring
  · intro c hc
    unfold ipr
    have e1 : ∑ j, (c • r) j ^ 2 = c ^ 2 * ∑ j, r j ^ 2 := by
      simp [mul_pow, mul_sum]
    have e2 : ∑ j, (c • r) j ^ 4 = c ^ 4 * ∑ j, r j ^ 4 := by
      simp [mul_pow, mul_sum]
    rw [e1, e2]
    field_simp
  · intro d D hd hD
    have hDpos : 0 < D := lt_of_lt_of_le (hd j0) (hD j0)
    have hb : (∑ j, r j ^ 4) / D ≤ ∑ j, r j ^ 4 / d j := by
      rw [sum_div]
      refine sum_le_sum fun j _ => ?_
      exact div_le_div_of_nonneg_left (by positivity) (hd j) (hD j)
    unfold ipr
    have e : (n : ℝ) * (∑ j, r j ^ 4) / (∑ j, r j ^ 2) ^ 2 * (∑ j, r j ^ 2) / (n * D)
        = (∑ j, r j ^ 4) / D / (∑ j, r j ^ 2) := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hb hS.le
