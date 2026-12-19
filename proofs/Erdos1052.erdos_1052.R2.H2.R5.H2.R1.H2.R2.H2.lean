import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H2_R2
import Mathlib.Order.WellQuasiOrder
 
/-! Bounded-length products of positive successor ratios bound each denominator. -/

private lemma fixedLength (k : ℕ) (C : ℝ) :
    ∃ B : ℕ, ∀ (x : ℕ) (a : Fin k → ℕ), 0 < x → (∀ i, 0 < a i) →
      (1 + 1 / (x : ℝ)) * (∏ i, (1 + 1 / (a i : ℝ))) = C → x ≤ B := by
  classical
  by_contra! h
  choose x a hx ha he large using h
  obtain ⟨g, hg⟩ := wellQuasiOrdered_le.exists_monotone_subseq a
  let j := x (g 0) + 1
  have hj := g.strictMono.id_le j
  have hlt : x (g 0) < x (g j) := by exact lt_trans (lt_of_lt_of_le (Nat.lt_succ_self _) hj) (large (g j))
  have dec : ∀ i, (1 + 1 / (a (g j) i : ℝ)) ≤ 1 + 1 / (a (g 0) i : ℝ) := by
    intro i
    apply add_le_add_right
    apply one_div_le_one_div_of_le
    · exact_mod_cast ha (g 0) i
    · exact_mod_cast hg 0 j (Nat.zero_le _) i
  have prodLe := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => show 0 ≤ 1 + 1 / (a (g j) i : ℝ) by positivity) (fun i _ => dec i)
  have strict : 1 + 1 / (x (g j) : ℝ) < 1 + 1 / (x (g 0) : ℝ) := by
    apply add_lt_add_right
    apply one_div_lt_one_div_of_lt
    · exact_mod_cast hx (g 0)
    · exact_mod_cast hlt
  have bad := calc
    C = _ := (he (g j)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left prodLe (by positivity)
    _ < _ := mul_lt_mul_of_pos_right strict (Finset.prod_pos fun i _ => by positivity)
    _ = C := he (g 0)
  exact (lt_irrefl C) bad

private lemma fiveDiv (t n : ℕ) (hn : Odd n) : 5 ^ (t+1) ∣ 4 ^ (5^t*n) + 1 := by
  have hp : Nat.Prime 5 := by decide
  let : Fact (Nat.Prime 5) := ⟨hp⟩
  have hm : Odd (5^t*n) := (show Odd (5:ℕ) by decide).pow.mul hn
  have hv := padicValNat.pow_add_pow (p := 5) (x := 4) (y := 1)
    (by decide) (by decide) (by decide) (show Odd (5^t*n) from hm)
  simp only [one_pow, ← Nat.factorization_def _ hp, Nat.reduceAdd, hp.factorization_self] at hv
  apply (hp.pow_dvd_iff_le_factorization (by positivity)).mpr
  rw [hv, Nat.factorization_mul (by positivity) hn.pos.ne', Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self]
  simp
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H2_R2.H2 := by
  classical
  intro V hV d t K
  let C : ℝ := 2 * d * (5:ℝ)^(t+1) / V
  choose B bound using fun k => fixedLength k C
  refine ⟨(Finset.range (K+1)).sup B, ?_⟩
  intro n hn
  intro x
  intro S hk hp he
  change ((x+1)/5^(t+1))*V*_ = 2*x*d*_ at he
  have hd : (x+1)/5^(t+1)*5^(t+1) = x+1 := Nat.div_mul_cancel (fiveDiv t n hn)
  have eqn : (x+1)*V*(∏ p ∈ S, (1+p)) = 2*x*d*(∏ p ∈ S, p)*5^(t+1) := by
    calc
      _ = ((x+1)/5^(t+1)*5^(t+1))*V*(∏ p ∈ S, (1+p)) := by rw [hd]
      _ = _ := by rw [← he]; ring
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hx : 0 < x := by dsimp [x]; positivity
  have sumProd : (∏ i, (1 + 1 / ((e i).val : ℝ))) =
      (∏ p ∈ S, (1 + (p : ℝ))) / (∏ p ∈ S, (p : ℝ)) := by
    rw [← Finset.prod_div_distrib]
    calc
      _ = ∏ p : S, (1 + 1 / (p.val : ℝ)) := e.prod_comp _
      _ = _ := by
        rw [Finset.prod_coe_sort (f := fun p : ℕ => 1 + 1 / (p : ℝ))]
        apply Finset.prod_congr rfl
        intro p h
        field_simp [show (p:ℝ) ≠ 0 by exact_mod_cast (hp p h).ne']
        <;> ring
  have result := bound S.card x (fun i => (e i).val) hx (fun i => hp _ (e i).property) (by
    rw [sumProd]
    dsimp [C]
    have hprod : (∏ p ∈ S, (p : ℝ)) ≠ 0 := (Finset.prod_pos fun p h => by exact_mod_cast hp p h).ne'
    have er : ((x:ℝ)+1)*V*(∏ p ∈ S, (1+(p:ℝ))) =
        2*x*d*(∏ p ∈ S, (p:ℝ))*(5:ℝ)^(t+1) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_prod, Nat.cast_pow] using congrArg (fun z : ℕ => (z : ℝ)) eqn
    field_simp [hprod, show (x:ℝ) ≠ 0 by exact_mod_cast hx.ne',
      show (V:ℝ) ≠ 0 by exact_mod_cast hV.ne']
    linarith only [er])
  have hnx : n ≤ x := by
    calc
      n ≤ 5^t*n := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ _ := Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 4))
  exact hnx.trans (result.trans (Finset.le_sup (f := B) (Finset.mem_range.mpr (by omega))))
