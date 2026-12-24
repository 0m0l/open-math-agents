import OMAStatements.S_oeis_a002839

open Filter

namespace OMA.R_oeis_a002839_R1

def H1 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 4 ≤ n →
    (k : ℝ) * (4 : ℝ) ^ n ≤
      ((k : ℝ) + 1) * (243 * Real.sqrt Real.pi * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) *
        (OMA.S_oeis_a002839.simplePerfectSquaredRectCount n : ℝ))

def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 4 ≤ n →
    ((k : ℝ) + 1) * (243 * Real.sqrt Real.pi * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) *
      (OMA.S_oeis_a002839.simplePerfectSquaredRectCount n : ℝ)) ≤
      ((k : ℝ) + 2) * (4 : ℝ) ^ n

section Helpers

open OMA.S_oeis_a002839

private lemma count_zero : simplePerfectSquaredRectCount 0 = 0 := by
  unfold simplePerfectSquaredRectCount
  have hEmpty : IsEmpty (SquaredRect 0) := by
    refine ⟨fun R => ?_⟩
    have hs : R.squares = ∅ := Finset.card_eq_zero.mp R.hCard
    have ha := R.hArea
    rw [hs, Finset.sum_empty] at ha
    have hpos : 0 < R.W * R.H := Nat.mul_pos R.hW R.hH
    omega
  have hQuotEmpty : IsEmpty (Quot (@RectSymEq 0)) := ⟨fun q => Quot.inductionOn q hEmpty.false⟩
  exact Nat.card_eq_zero.mpr (Or.inl hQuotEmpty)

private lemma count_one : simplePerfectSquaredRectCount 1 = 1 := by
  unfold simplePerfectSquaredRectCount
  let R0 : SquaredRect 1 := {
    W := 1
    H := 1
    squares := {(0, 0, 1)}
    hW := by omega
    hH := by omega
    hCard := by simp
    hPos := by intro q hq; simp at hq; rw [hq]; decide
    hBound := by intro q hq; simp at hq; rw [hq]; decide
    hDisj := by intro p hp q hq hpq; simp at hp hq; exact (hpq (hp.trans hq.symm)).elim
    hArea := by simp
    hPrim := by simp
    hPerfect := by intro p hp q hq _; simp at hp hq; exact hp.trans hq.symm
    hSimple := by intro T hT h2 h1; omega
  }
  have hSub : Subsingleton (SquaredRect 1) := by
    refine ⟨fun R1 R2 => ?_⟩
    have norm_eq : ∀ R : SquaredRect 1, R = R0 := by
      intro R
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp R.hCard
      have hprim := R.hPrim
      rw [hq, Finset.gcd_singleton] at hprim
      have hs : q.2.2 = 1 := by simpa using hprim
      have harea := R.hArea
      rw [hq, Finset.sum_singleton, hs] at harea
      have hWH : R.W = 1 ∧ R.H = 1 := by
        have hW := R.hW
        have hH := R.hH
        have h1 : R.W * R.H = 1 := by simpa using harea.symm
        constructor <;> nlinarith
      have hb := R.hBound q (by rw [hq]; simp)
      have hqeq : q = (0, 0, 1) := by
        rcases q with ⟨x, y, s⟩
        dsimp at hs hb
        have hx : x = 0 := by omega
        have hy : y = 0 := by omega
        subst hx hy hs
        rfl
      cases R
      simp only [R0] at hq hWH ⊢
      congr 1
      · exact hWH.1
      · exact hWH.2
      · rw [hq, hqeq]
    exact (norm_eq R1).trans (norm_eq R2).symm
  have : Subsingleton (Quot (@RectSymEq 1)) := by
    refine ⟨fun a b => ?_⟩
    refine Quot.inductionOn a (fun R1 => Quot.inductionOn b (fun R2 => ?_))
    rw [hSub.elim R1 R2]
  have : Nonempty (Quot (@RectSymEq 1)) := ⟨Quot.mk _ R0⟩
  have : Unique (Quot (@RectSymEq 1)) := uniqueOfSubsingleton (Quot.mk _ R0)
  exact Nat.card_unique

private lemma count_two : simplePerfectSquaredRectCount 2 = 0 := by
  unfold simplePerfectSquaredRectCount
  have hEmpty : IsEmpty (SquaredRect 2) := by
    refine ⟨fun R => ?_⟩
    obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.mp R.hCard
    have hp_mem : p ∈ R.squares := by rw [hs]; simp
    have hq_mem : q ∈ R.squares := by rw [hs]; simp
    have hp_pos : 0 < p.2.2 := R.hPos p hp_mem
    have hq_pos : 0 < q.2.2 := R.hPos q hq_mem
    have hne : p.2.2 ≠ q.2.2 := fun h => hpq (R.hPerfect p hp_mem q hq_mem h)
    have hbp := R.hBound p hp_mem
    have hbq := R.hBound q hq_mem
    have harea := R.hArea
    rw [hs, Finset.sum_pair hpq] at harea
    have hd := R.hDisj p hp_mem q hq_mem hpq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hd with h | h | h | h
      · have hW : p.2.2 + q.2.2 ≤ R.W := by omega
        have hH : q.2.2 ≤ R.H := by omega
        nlinarith
      · have hW : p.2.2 + q.2.2 ≤ R.W := by omega
        have hH : q.2.2 ≤ R.H := by omega
        nlinarith
      · have hH : p.2.2 + q.2.2 ≤ R.H := by omega
        have hW : q.2.2 ≤ R.W := by omega
        nlinarith
      · have hH : p.2.2 + q.2.2 ≤ R.H := by omega
        have hW : q.2.2 ≤ R.W := by omega
        nlinarith
    · rcases hd with h | h | h | h
      · have hW : p.2.2 + q.2.2 ≤ R.W := by omega
        have hH : p.2.2 ≤ R.H := by omega
        nlinarith
      · have hW : p.2.2 + q.2.2 ≤ R.W := by omega
        have hH : p.2.2 ≤ R.H := by omega
        nlinarith
      · have hH : p.2.2 + q.2.2 ≤ R.H := by omega
        have hW : p.2.2 ≤ R.W := by omega
        nlinarith
      · have hH : p.2.2 + q.2.2 ≤ R.H := by omega
        have hW : p.2.2 ≤ R.W := by omega
        nlinarith
  have hQuotEmpty : IsEmpty (Quot (@RectSymEq 2)) := ⟨fun q => Quot.inductionOn q hEmpty.false⟩
  exact Nat.card_eq_zero.mpr (Or.inl hQuotEmpty)

private lemma three_intervals_bound {x1 s1 x2 s2 x3 s3 W : ℕ}
    (hb1 : x1 + s1 ≤ W) (hb2 : x2 + s2 ≤ W) (hb3 : x3 + s3 ≤ W)
    (d12 : x1 + s1 ≤ x2 ∨ x2 + s2 ≤ x1)
    (d13 : x1 + s1 ≤ x3 ∨ x3 + s3 ≤ x1)
    (d23 : x2 + s2 ≤ x3 ∨ x3 + s3 ≤ x2) :
    s1 + s2 + s3 ≤ W := by
  omega

private lemma arith_three_case_a {s1 s2 s3 W H : ℕ}
    (hp1 : 0 < s1) (h12 : s1 < s2) (_h23 : s2 < s3)
    (hW : s2 + s3 ≤ W) (hH : s3 ≤ H) (hH12 : s1 + s2 ≤ H)
    (harea : s1 ^ 2 + s2 ^ 2 + s3 ^ 2 = W * H) : False := by
  rcases le_or_gt s3 (s1 + s2) with hle | hgt
  · nlinarith
  · nlinarith

private lemma no_three_ordered {R : SquaredRect 3} {q1 q2 q3 : ℕ × ℕ × ℕ}
    (h1 : q1 ∈ R.squares) (h2 : q2 ∈ R.squares) (h3 : q3 ∈ R.squares)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3)
    (hs12 : q1.2.2 < q2.2.2) (hs23 : q2.2.2 < q3.2.2)
    (harea : q1.2.2 ^ 2 + q2.2.2 ^ 2 + q3.2.2 ^ 2 = R.W * R.H) : False := by
  have hp1 : 0 < q1.2.2 := R.hPos q1 h1
  have hb1 := R.hBound q1 h1
  have hb2 := R.hBound q2 h2
  have hb3 := R.hBound q3 h3
  have d13 := R.hDisj q1 h1 q3 h3 h13
  have d23 := R.hDisj q2 h2 q3 h3 h23
  have d12 := R.hDisj q1 h1 q2 h2 h12
  have contra_hh :
      (q1.1 + q1.2.2 ≤ q3.1 ∨ q3.1 + q3.2.2 ≤ q1.1) →
      (q2.1 + q2.2.2 ≤ q3.1 ∨ q3.1 + q3.2.2 ≤ q2.1) → False := by
    intro h13x h23x
    have hW23 : q2.2.2 + q3.2.2 ≤ R.W := by omega
    have hH3 : q3.2.2 ≤ R.H := by omega
    rcases d12 with h | h | h | h
    · have hW123 := three_intervals_bound hb1.1 hb2.1 hb3.1 (Or.inl h) h13x h23x
      nlinarith
    · have hW123 := three_intervals_bound hb1.1 hb2.1 hb3.1 (Or.inr h) h13x h23x
      nlinarith
    · exact arith_three_case_a hp1 hs12 hs23 hW23 hH3 (by omega) harea
    · exact arith_three_case_a hp1 hs12 hs23 hW23 hH3 (by omega) harea
  have contra_vv :
      (q1.2.1 + q1.2.2 ≤ q3.2.1 ∨ q3.2.1 + q3.2.2 ≤ q1.2.1) →
      (q2.2.1 + q2.2.2 ≤ q3.2.1 ∨ q3.2.1 + q3.2.2 ≤ q2.2.1) → False := by
    intro h13y h23y
    have hH23 : q2.2.2 + q3.2.2 ≤ R.H := by omega
    have hW3 : q3.2.2 ≤ R.W := by omega
    rcases d12 with h | h | h | h
    · exact arith_three_case_a hp1 hs12 hs23 hH23 hW3 (by omega) (by rw [mul_comm]; exact harea)
    · exact arith_three_case_a hp1 hs12 hs23 hH23 hW3 (by omega) (by rw [mul_comm]; exact harea)
    · have hH123 := three_intervals_bound hb1.2 hb2.2 hb3.2 (Or.inl h) h13y h23y
      nlinarith
    · have hH123 := three_intervals_bound hb1.2 hb2.2 hb3.2 (Or.inr h) h13y h23y
      nlinarith
  have h13_split :
      (q1.1 + q1.2.2 ≤ q3.1 ∨ q3.1 + q3.2.2 ≤ q1.1) ∨
      (q1.2.1 + q1.2.2 ≤ q3.2.1 ∨ q3.2.1 + q3.2.2 ≤ q1.2.1) := by
    rcases d13 with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have h23_split :
      (q2.1 + q2.2.2 ≤ q3.1 ∨ q3.1 + q3.2.2 ≤ q2.1) ∨
      (q2.2.1 + q2.2.2 ≤ q3.2.1 ∨ q3.2.1 + q3.2.2 ≤ q2.2.1) := by
    rcases d23 with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases h13_split with h13x | h13y <;> rcases h23_split with h23x | h23y
  · exact contra_hh h13x h23x
  · have hW : q1.2.2 + q3.2.2 ≤ R.W := by omega
    have hH : q2.2.2 + q3.2.2 ≤ R.H := by omega
    nlinarith
  · have hW : q2.2.2 + q3.2.2 ≤ R.W := by omega
    have hH : q1.2.2 + q3.2.2 ≤ R.H := by omega
    nlinarith
  · exact contra_vv h13y h23y

private lemma count_three : simplePerfectSquaredRectCount 3 = 0 := by
  unfold simplePerfectSquaredRectCount
  have hEmpty : IsEmpty (SquaredRect 3) := by
    refine ⟨fun R => ?_⟩
    obtain ⟨a, b, c, hab, hac, hbc, hs⟩ := Finset.card_eq_three.mp R.hCard
    have ha : a ∈ R.squares := by rw [hs]; simp
    have hb : b ∈ R.squares := by rw [hs]; simp
    have hc : c ∈ R.squares := by rw [hs]; simp
    have hnab : a.2.2 ≠ b.2.2 := fun h => hab (R.hPerfect a ha b hb h)
    have hnac : a.2.2 ≠ c.2.2 := fun h => hac (R.hPerfect a ha c hc h)
    have hnbc : b.2.2 ≠ c.2.2 := fun h => hbc (R.hPerfect b hb c hc h)
    have harea : a.2.2 ^ 2 + b.2.2 ^ 2 + c.2.2 ^ 2 = R.W * R.H := by
      have h := R.hArea
      rw [hs, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at h
      omega
    rcases lt_or_gt_of_ne hnab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hnac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hnbc with h3 | h3
    · exact no_three_ordered ha hb hc hab hac hbc h1 h3 (by linarith)
    · exact no_three_ordered ha hc hb hac hab hbc.symm h2 h3 (by linarith)
    · omega
    · exact no_three_ordered hc ha hb hac.symm hbc.symm hab h2 h1 (by linarith)
    · exact no_three_ordered hb ha hc hab.symm hbc hac h1 h2 (by linarith)
    · omega
    · exact no_three_ordered hb hc ha hbc hab.symm hac.symm h3 h2 (by linarith)
    · exact no_three_ordered hc hb ha hbc.symm hac.symm hab.symm h3 h1 (by linarith)
  have hQuotEmpty : IsEmpty (Quot (@RectSymEq 3)) := ⟨fun q => Quot.inductionOn q hEmpty.false⟩
  exact Nat.card_eq_zero.mpr (Or.inl hQuotEmpty)

private lemma rpow_neg_five_halves {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(5 : ℝ) / 2) * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) = 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
  norm_num

private lemma ratio_eq {n : ℕ} (hn : 1 ≤ n) :
    (simplePerfectSquaredRectCount n : ℝ) /
      ((n : ℝ) ^ (-(5 : ℝ) / 2) * (4 : ℝ) ^ n / (243 * Real.sqrt Real.pi)) =
    (243 * Real.sqrt Real.pi * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) *
      (simplePerfectSquaredRectCount n : ℝ)) / (4 : ℝ) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h4_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
  have hrp : (n : ℝ) ^ (-(5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hmul : (n : ℝ) ^ (-(5 : ℝ) / 2) * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) = 1 :=
    rpow_neg_five_halves hn
  have hinv : ((n : ℝ) ^ (-(5 : ℝ) / 2))⁻¹ = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
    field_simp [hrp]
    linarith
  rw [div_div_eq_mul_div]
  have hstep : (simplePerfectSquaredRectCount n : ℝ) * (243 * Real.sqrt Real.pi) /
      ((n : ℝ) ^ (-(5 : ℝ) / 2) * (4 : ℝ) ^ n) =
      (simplePerfectSquaredRectCount n : ℝ) * (243 * Real.sqrt Real.pi) *
      ((n : ℝ) ^ (-(5 : ℝ) / 2))⁻¹ / (4 : ℝ) ^ n := by
    field_simp [hrp, h4_ne]
  rw [hstep, hinv]
  ring

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002839.main := by
  intro h1 h2
  have _ := count_zero
  have _ := count_one
  have _ := count_two
  have _ := count_three
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N1, hN1⟩ := h1 k
  obtain ⟨N2, hN2⟩ := h2 k
  refine ⟨max 4 (max N1 N2), fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hlow := hN1 n hn1 hn4
  have hhigh := hN2 n hn2 hn4
  have hpos_d : (0 : ℝ) < ((k : ℝ) + 1) * (4 : ℝ) ^ n := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.dist_eq, ratio_eq (by omega : 1 ≤ n)]
  set r : ℝ :=
    (243 * Real.sqrt Real.pi * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) *
      (OMA.S_oeis_a002839.simplePerfectSquaredRectCount n : ℝ)) / (4 : ℝ) ^ n
  have hle_low : 1 - 1 / ((k : ℝ) + 1) ≤ r := by
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    rw [show 1 - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) by field_simp; ring]
    rw [div_le_div_iff₀ hk_pos h4_pos]
    linarith
  have hle_high : r ≤ 1 + 1 / ((k : ℝ) + 1) := by
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    rw [show 1 + 1 / ((k : ℝ) + 1) = ((k : ℝ) + 2) / ((k : ℝ) + 1) by field_simp; ring]
    rw [div_le_div_iff₀ h4_pos hk_pos]
    linarith
  have habs : |r - 1| ≤ 1 / ((k : ℝ) + 1) := by
    rw [abs_le]
    constructor <;> linarith
  exact lt_of_le_of_lt habs hk

end OMA.R_oeis_a002839_R1
