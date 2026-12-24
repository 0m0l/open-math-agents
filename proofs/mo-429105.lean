import OMAStatements.S_mo_429105

open OMA.S_mo_429105
open EllipticOrders

namespace OMA.P_mo_429105

open Polynomial Classical in
lemma affine_fiber_bound {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve.Affine (ZMod p)) (x : ZMod p) :
    ((Finset.univ.filter fun y => W.Equation x y).card : ℕ) ≤ 2 := by
  classical
  let q : (ZMod p)[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X +
    C (-(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆))
  have hq : q ≠ 0 := by
    intro h
    have hc := congrArg (fun f : (ZMod p)[X] => f.coeff 2) h
    norm_num only [q, coeff_add, coeff_C_mul_X, coeff_X_pow, coeff_C, coeff_zero] at hc
    simpa using hc
  have hd : q.natDegree ≤ 2 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · exact natDegree_X_pow_le 2
      · exact (by simpa only [pow_one] using natDegree_C_mul_X_pow_le (W.a₁ * x + W.a₃) 1 :
          (C (W.a₁ * x + W.a₃) * X).natDegree ≤ 1) |>.trans (show 1 ≤ 2 by decide)
    · rw [natDegree_C]; decide
  refine (card_le_degree_of_subset_roots (p := q) ?_).trans hd
  intro y hy
  have hy' := (W.equation_iff' x y).mp (Finset.mem_filter.mp (Finset.mem_val.mp hy)).2
  apply (mem_roots hq).mpr
  change q.eval y = 0
  simpa [q, add_mul, add_assoc, sub_eq_add_neg] using hy'

lemma order_bounds (E : WeierstrassCurve ℤ) {p : ℕ} (hp : p.Prime) :
    0 < orderAt E p ∧ orderAt E p ≤ 1 + 2 * p := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  unfold orderAt
  rw [dif_pos hp]
  refine ⟨Nat.add_pos_left Nat.zero_lt_one _, Nat.add_le_add_left ?_ 1⟩
  calc
    _ ≤ ∑ _x : ZMod p, (2 : ℕ) :=
      Finset.sum_le_sum fun x _ => affine_fiber_bound _ x
    _ = 2 * p := by simp [ZMod.card, Nat.mul_comm]

end OMA.P_mo_429105

open OMA.P_mo_429105

theorem OMA.solution : type_of% @OMA.S_mo_429105.main := by
  classical
  intro E _ hM ε hε
  obtain ⟨K, hK, hM⟩ := hM ε hε
  refine ⟨3 * K * (3 : ℝ) ^ ε, by positivity, ?_⟩
  intro B b a hB hb
  let s := (good E B).filter fun p => orderAt E p ≡ a [MOD b]
  let t := (Finset.range (3 * B + 1)).filter fun n => 0 < n ∧ n ≡ a [MOD b]
  have hmap : (s : Set ℕ).MapsTo (orderAt E) t := by
    intro p hp
    have hs := Finset.mem_filter.mp (show p ∈ s from hp)
    have hg := Finset.mem_filter.mp hs.1
    have hpB : p ≤ B := by
      have := Finset.mem_range.mp hg.1
      omega
    have ho := order_bounds E hg.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ho.1, hs.2⟩
  have ht : t.card ≤ 3 * B / b + 1 := by
    rw [← Finset.card_range (3 * B / b + 1)]
    refine Finset.card_le_card_of_injOn (fun n : ℕ => n / b) ?_ ?_
    · intro n hn
      have hn' := Finset.mem_range.mp (Finset.mem_filter.mp (show n ∈ t from hn)).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro n hn m hm h
      have hn' := (Finset.mem_filter.mp (show n ∈ t from hn)).2.2
      have hm' := (Finset.mem_filter.mp (show m ∈ t from hm)).2.2
      exact Nat.modEq_iff_eq_of_div_eq h |>.mp (hn'.trans hm'.symm)
  have hcount : (s.card : ℝ) ≤ (t.card : ℝ) * (K * (3 * (B : ℝ)) ^ ε) := by
    rw [Finset.card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
    calc
      _ ≤ ∑ _n ∈ t, K * (3 * (B : ℝ)) ^ ε := by
        apply Finset.sum_le_sum
        intro n hn
        have hnt := Finset.mem_filter.mp hn
        have hnB : (n : ℝ) ≤ 3 * (B : ℝ) := by
          exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hnt.1)
        have hsub : s.filter (fun p => orderAt E p = n) ⊆
            (good E B).filter (fun p => orderAt E p = n) := by
          intro p hp
          obtain ⟨hps, he⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hps).1, he⟩
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
          ((hM n hnt.2.1 B).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hnB hε.le) hK.le))
      _ = _ := by simp
  have hdiv : ((3 * B / b : ℕ) : ℝ) ≤ 3 * (B : ℝ) / b := by
    apply (le_div_iff₀ (show 0 < (b : ℝ) by exact_mod_cast hb)).mpr
    exact_mod_cast Nat.div_mul_le_self (3 * B) b
  have ht' : (t.card : ℝ) ≤ 3 * (1 + (B : ℝ) / b) := by
    have he : (t.card : ℝ) ≤ ((3 * B / b : ℕ) : ℝ) + 1 := by exact_mod_cast ht
    rw [mul_div_assoc] at hdiv
    linarith
  change (s.card : ℝ) ≤ _
  refine hcount.trans ?_
  calc
    _ ≤ (3 * (1 + (B : ℝ) / b)) * (K * (3 * (B : ℝ)) ^ ε) :=
      mul_le_mul_of_nonneg_right ht' (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity)]; ring
