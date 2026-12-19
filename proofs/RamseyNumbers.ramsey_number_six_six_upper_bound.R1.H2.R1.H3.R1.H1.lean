import OMAReductions.R_RamseyNumbers_ramsey_number_six_six_upper_bound_R1_H2_R1_H3_R1

/-! Double-count low-degree neighbours and the ordered edges outside a closed neighbourhood. -/

open Finset
open scoped BigOperators

namespace OMARamseyAverage

variable (G : SimpleGraph (Fin 41)) [DecidableRel G.Adj]

private def w (x y : Fin 41) : ℤ := if G.Adj x y then 1 else 0
private def low (x : Fin 41) : ℤ := if G.degree x = 16 then 1 else 0
private def C (v x : Fin 41) : Prop := G.Adj v x ∨ v = x
private instance (v x : Fin 41) : Decidable (C G v x) :=
  inferInstanceAs (Decidable (G.Adj v x ∨ v = x))

private lemma row (x : Fin 41) : ∑ y, w G x y = G.degree x := by
  classical
  rw [← G.card_neighborFinset_eq_degree x]
  simp only [w, sum_boole, SimpleGraph.neighborFinset_eq_filter]

private lemma symm (x y : Fin 41) : w G x y = w G y x := by
  simp only [w, G.adj_comm]

private lemma degree_eq (hd : ∀ v, 16 ≤ G.degree v ∧ G.degree v ≤ 17)
    (x : Fin 41) : (G.degree x : ℤ) = 17 - low G x := by
  have hx := hd x
  by_cases h : G.degree x = 16
  · simp [low, h]
  · simp [low, h]; omega

private lemma closed_count (v : Fin 41) :
    (∑ x : Fin 41, if C G v x then (1 : ℤ) else 0) = (G.degree v : ℤ) + 1 := by
  have h (x : Fin 41) :
      (if C G v x then (1 : ℤ) else 0) = w G v x + (if v = x then 1 else 0) := by
    by_cases he : v = x
    · subst x; simp [w, C]
    · simp [C, w, he]
  simp_rw [h, sum_add_distrib, row]
  simp

private def L : ℤ := ∑ x, low G x
private def l (v : Fin 41) : ℤ := ∑ x, if G.Adj v x then low G x else 0

private lemma sum_l : ∑ v, l G v = 16 * L G := by
  unfold l L
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x _
  have h (v : Fin 41) :
      (if G.Adj v x then low G x else 0) = w G x v * low G x := by
    by_cases ha : G.Adj v x
    · simp [ha, w, G.adj_comm x v]
    · simp [ha, w, G.adj_comm x v]
  simp_rw [h, ← sum_mul, row]
  by_cases hx : G.degree x = 16 <;> simp [low, hx]

private lemma choose_vertex : ∃ v, 2 * l G v ≤ L G - 9 * low G v := by
  by_contra! h
  have hs := Finset.sum_lt_sum_of_nonempty
    (s := (univ : Finset (Fin 41))) Finset.univ_nonempty (fun v _ => h v)
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, sum_l] at hs
  change 41 * L G - 9 * L G < 2 * (16 * L G) at hs
  omega

private lemma closed_weight (hd : ∀ v, 16 ≤ G.degree v ∧ G.degree v ≤ 17)
    (v : Fin 41) :
    (∑ x : Fin 41, if C G v x then (G.degree x : ℤ) else 0) =
      17 * ((G.degree v : ℤ) + 1) - (l G v + low G v) := by
  have h (x : Fin 41) :
      (if C G v x then (G.degree x : ℤ) else 0) =
        17 * (if C G v x then 1 else 0) -
          ((if G.Adj v x then low G x else 0) + (if v = x then low G x else 0)) := by
    by_cases hx : v = x
    · subst x; simp [C, degree_eq G hd]
    · by_cases ha : G.Adj v x <;> simp [C, hx, ha, degree_eq G hd]
  simp_rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, closed_count]
  simp [l]

private lemma common (v x : Fin 41) :
    (∑ y : Fin 41, if G.Adj v y ∧ G.Adj x y then (1 : ℤ) else 0) =
      ((G.neighborFinset v ∩ G.neighborFinset x).card : ℤ) := by
  classical
  have h : G.neighborFinset v ∩ G.neighborFinset x =
      (univ : Finset (Fin 41)).filter (fun y => G.Adj v y ∧ G.Adj x y) := by
    ext y
    simp
  rw [h]
  exact sum_boole _ _

private lemma closed_edges
    (hc : ∀ u v, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 5)
    (v : Fin 41) :
    (∑ x : Fin 41, ∑ y : Fin 41, if C G v x ∧ C G v y then w G x y else 0)
      ≤ 7 * (G.degree v : ℤ) := by
  have hrow (x : Fin 41) :
      (∑ y : Fin 41, if C G v x ∧ C G v y then w G x y else 0) ≤
        (if v = x then (G.degree v : ℤ) else 0) + (if G.Adj v x then 6 else 0) := by
    by_cases he : v = x
    · subst x
      have hh (y : Fin 41) : (if C G v v ∧ C G v y then w G v y else 0) =
          w G v y := by
        by_cases hy : G.Adj v y <;> simp [C, w, hy]
      simp_rw [hh, row]
      simp
    · by_cases hx : G.Adj v x
      · have hh (y : Fin 41) :
            (if C G v x ∧ C G v y then w G x y else 0) =
              (if G.Adj v y ∧ G.Adj x y then (1 : ℤ) else 0) + (if v = y then 1 else 0) := by
          by_cases hy : v = y
          · subst y; simp [C, w, G.adj_comm x v, hx]
          · by_cases h₁ : G.Adj v y <;> by_cases h₂ : G.Adj x y <;> simp [C, w, hx, hy, h₁, h₂]
        simp_rw [hh, sum_add_distrib, common]
        simp [he, hx]
        have hlt : (G.neighborFinset v ∩ G.neighborFinset x).card < 6 := Nat.lt_succ_of_le (hc v x hx)
        exact_mod_cast hlt
      · simp [C, he, hx]
  calc
    _ ≤ ∑ x : Fin 41, ((if v = x then (G.degree v : ℤ) else 0) +
        (if G.Adj v x then (6 : ℤ) else 0)) :=
      sum_le_sum (fun x _ => hrow x)
    _ = _ := by
      have hh (x : Fin 41) : (if G.Adj v x then (6 : ℤ) else 0) = 6 * w G v x := by
        by_cases hx : G.Adj v x <;> simp [w, hx]
      simp_rw [sum_add_distrib, hh, ← mul_sum, row]
      simp
      omega

private lemma partition (v : Fin 41) :
    (∑ x : Fin 41, ∑ y : Fin 41, if ¬ C G v x ∧ ¬ C G v y then w G x y else 0) =
      (∑ x : Fin 41, (G.degree x : ℤ)) -
      2 * (∑ x : Fin 41, if C G v x then (G.degree x : ℤ) else 0) +
      (∑ x : Fin 41, ∑ y : Fin 41, if C G v x ∧ C G v y then w G x y else 0) := by
  have h (x y : Fin 41) :
      (if ¬ C G v x ∧ ¬ C G v y then w G x y else 0) =
        w G x y - (if C G v x then w G x y else 0) -
          (if C G v y then w G x y else 0) +
            (if C G v x ∧ C G v y then w G x y else 0) := by
    by_cases hx : C G v x <;> by_cases hy : C G v y <;> simp [hx, hy]
  have hx (x : Fin 41) :
      (∑ y : Fin 41, if C G v x then w G x y else 0) =
        if C G v x then (G.degree x : ℤ) else 0 := by
    by_cases hC : C G v x <;> simp [hC, row]
  have hy : (∑ x : Fin 41, ∑ y : Fin 41, if C G v y then w G x y else 0) =
      ∑ x : Fin 41, if C G v x then (G.degree x : ℤ) else 0 := by
    rw [sum_comm]
    simp_rw [symm G _ _, hx]
  simp_rw [h, sum_add_distrib, sum_sub_distrib, row, hx, hy]
  ring

end OMARamseyAverage

open OMARamseyAverage in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_six_six_upper_bound_R1_H2_R1_H3_R1.H1 := by
  intro G inst hd hc
  obtain ⟨v, hv⟩ := choose_vertex G
  refine ⟨v, ?_⟩
  have hE := closed_edges G hc v
  have hT : (∑ x : Fin 41, (G.degree x : ℤ)) = 697 - L G := by
    simp_rw [degree_eq G hd, sum_sub_distrib]
    simp [L]
  have hf (x y : Fin 41) :
      (if G.Adj x y ∧ ¬ G.Adj v x ∧ ¬ G.Adj v y ∧ x ≠ v ∧ y ≠ v then (1 : ℤ) else 0) =
        (if ¬ C G v x ∧ ¬ C G v y then w G x y else 0) := by
    by_cases ha : G.Adj x y
    · simp only [C, w, ha, if_true, true_and, not_or, ne_eq, eq_comm (a := x) (b := v),
        eq_comm (a := y) (b := v)]
      congr 1
      apply propext
      tauto
    · simp [w, ha]
  simp_rw [hf, partition, hT, closed_weight G hd]
  have hdeg := hd v
  by_cases he : G.degree v = 16
  · simp [low, he] at hE hv ⊢
    omega
  · have hh : G.degree v = 17 := by omega
    simp [low, hh] at hE hv ⊢
    omega
