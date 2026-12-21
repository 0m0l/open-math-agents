import OMAStatements.S_mo_360481
import Mathlib

open OMA.S_mo_360481 in
theorem G6_agm (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∀ n m, (bracket x y n).1 ≤ agm x y ∧ agm x y ≤ (bracket x y m).2) ∧
    (∀ n, (bracket x y n).2 - (bracket x y n).1 ≤ (max x y - min x y) * (1 / 2 : ℝ) ^ n) := by
  have hs1 : ∀ n, (bracket x y (n + 1)).1 =
      Real.sqrt ((bracket x y n).1 * (bracket x y n).2) := fun n => rfl
  have hs2 : ∀ n, (bracket x y (n + 1)).2 =
      ((bracket x y n).1 + (bracket x y n).2) / 2 := fun n => rfl
  have h01 : (bracket x y 0).1 = min x y := rfl
  have h02 : (bracket x y 0).2 = max x y := rfl
  have h1 : ∀ n, 0 ≤ (bracket x y n).1 ∧ (bracket x y n).1 ≤ (bracket x y n).2 := by
    intro n
    induction n with
    | zero => rw [h01, h02]; exact ⟨le_min hx hy, min_le_max⟩
    | succ n ih =>
      obtain ⟨ha, hab⟩ := ih
      rw [hs1, hs2]
      refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩⟩
      nlinarith [sq_nonneg ((bracket x y n).1 - (bracket x y n).2)]
  have h2 : ∀ n, (bracket x y n).1 ≤ (bracket x y (n + 1)).1 := by
    intro n
    obtain ⟨ha, hab⟩ := h1 n
    rw [hs1]
    calc (bracket x y n).1 = Real.sqrt ((bracket x y n).1 * (bracket x y n).1) :=
          (Real.sqrt_mul_self ha).symm
      _ ≤ Real.sqrt ((bracket x y n).1 * (bracket x y n).2) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hab ha)
  have h3 : ∀ n, (bracket x y (n + 1)).2 ≤ (bracket x y n).2 := by
    intro n
    obtain ⟨ha, hab⟩ := h1 n
    rw [hs2]; linarith
  have hgap : ∀ n, (bracket x y n).2 - (bracket x y n).1 ≤
      (max x y - min x y) * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => rw [h01, h02]; simp
    | succ n ih =>
      have h4 := h2 n
      have h5 := hs2 n
      rw [pow_succ]
      linarith
  have hmono : Monotone (fun n => (bracket x y n).1) := monotone_nat_of_le_succ h2
  have hanti : Antitone (fun n => (bracket x y n).2) := antitone_nat_of_succ_le h3
  have hcross : ∀ n m, (bracket x y n).1 ≤ (bracket x y m).2 := fun n m =>
    (hmono (le_max_left n m)).trans ((h1 _).2.trans (hanti (le_max_right n m)))
  refine ⟨fun n m => ⟨?_, ?_⟩, hgap⟩
  · unfold agm
    exact le_csSup ⟨(bracket x y 0).2, by rintro _ ⟨k, rfl⟩; exact hcross k 0⟩ ⟨n, rfl⟩
  · unfold agm
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact hcross k m)

open OMA.S_mo_360481 in
theorem OMA.solution : type_of% @OMA.S_mo_360481.main := by
  intro b ε f p q hε hp hq hpb hqb
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a, d, c, e, hall, habs⟩
    obtain ⟨hs, hg⟩ := G6_agm ((a:ℝ)/d) ((c:ℝ)/e) (by positivity) (by positivity)
    have hD : 0 ≤ max ((a:ℝ)/d) ((c:ℝ)/e) - min ((a:ℝ)/d) ((c:ℝ)/e) :=
      sub_nonneg.2 min_le_max
    generalize max ((a:ℝ)/d) ((c:ℝ)/e) - min ((a:ℝ)/d) ((c:ℝ)/e) = D at hD hg
    generalize agm ((a:ℝ)/d) ((c:ℝ)/e) = A at hs habs
    have hδ : 0 < ε - |(p:ℝ)/q - A| := by linarith
    generalize hδe : ε - |(p:ℝ)/q - A| = δ at hδ
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (D + 1) by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have hgn : D * (1 / 2 : ℝ) ^ n < δ := by
      have h1 : D * (1 / 2 : ℝ) ^ n ≤ D * (δ / (D + 1)) := mul_le_mul_of_nonneg_left hn.le hD
      have h2 : D * (δ / (D + 1)) < δ := by
        rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    have h3 := hg n
    have h4 := hs n n
    have h5 := le_abs_self ((p:ℝ)/q - A)
    have h6 := neg_abs_le ((p:ℝ)/q - A)
    have h7 : (p:ℝ)/q - ε < (bracket ((a:ℝ)/d) ((c:ℝ)/e) n).1 := by linarith [h4.1, h4.2]
    have h8 : (bracket ((a:ℝ)/d) ((c:ℝ)/e) n).2 < (p:ℝ)/q + ε := by linarith [h4.1, h4.2]
    exact ⟨n, a, d, c, e, hall, h7, h8⟩
  · rintro ⟨n, a, d, c, e, hall, h1, h2⟩
    obtain ⟨hs, -⟩ := G6_agm ((a:ℝ)/d) ((c:ℝ)/e) (by positivity) (by positivity)
    have h4 := hs n n
    exact ⟨a, d, c, e, hall, abs_lt.2 ⟨by linarith [h4.2], by linarith [h4.1]⟩⟩
  · intro _ _
    obtain ⟨hs, -⟩ := G6_agm ((p:ℝ)/q) ((p:ℝ)/q) (by positivity) (by positivity)
    have h0 := hs 0 0
    have e1 : (bracket ((p:ℝ)/q) ((p:ℝ)/q) 0).1 = (p:ℝ)/q := min_self _
    have e2 : (bracket ((p:ℝ)/q) ((p:ℝ)/q) 0).2 = (p:ℝ)/q := max_self _
    rw [e1, e2] at h0
    have h9 : agm ((p:ℝ)/q) ((p:ℝ)/q) = (p:ℝ)/q := le_antisymm h0.2 h0.1
    rw [h9, sub_self, abs_zero]
    exact hε
