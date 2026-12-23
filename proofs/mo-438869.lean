import OMAStatements.S_mo_438869

namespace OMA.P_mo_438869

open OMA.S_mo_438869
open scoped BigOperators
open Filter Topology

private def mulOneSubStep (s : ℕ) (c : Fin 9 → ℤ) : Fin 9 → ℤ := fun k =>
  if _ : s ≤ k.val then c k - c ⟨k.val - s, by omega⟩ else c k

private def tauVec : ℕ → Fin 9 → ℤ
  | 0 => fun k => if k.val = 0 then 1 else 0
  | m + 1 => (mulOneSubStep (m + 1))^[24] (tauVec m)

private lemma coeff_one_sub_X_pow_mul (s : ℕ) (P : Polynomial ℤ) (k : ℕ) :
    (((1 : Polynomial ℤ) - Polynomial.X ^ s) * P).coeff k =
      P.coeff k - if s ≤ k then P.coeff (k - s) else 0 := by
  rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']

private lemma mulOneSubStep_iterate_spec (s : ℕ) (j : ℕ)
    (c : Fin 9 → ℤ) (P : Polynomial ℤ) (hc : ∀ k : Fin 9, c k = P.coeff k.val) :
    ∀ k : Fin 9, ((mulOneSubStep s)^[j] c) k =
      (((1 : Polynomial ℤ) - Polynomial.X ^ s) ^ j * P).coeff k.val := by
  induction j generalizing c P with
  | zero => simpa using hc
  | succ j ih =>
    intro k
    rw [Function.iterate_succ_apply]
    have hstep : ∀ i : Fin 9, mulOneSubStep s c i =
        (((1 : Polynomial ℤ) - Polynomial.X ^ s) * P).coeff i.val := by
      intro i
      rw [coeff_one_sub_X_pow_mul s P i.val, mulOneSubStep]
      split_ifs with hi
      · rw [hc i, hc ⟨i.val - s, by omega⟩]
      · rw [hc i, sub_zero]
    rw [ih (mulOneSubStep s c) (((1 : Polynomial ℤ) - Polynomial.X ^ s) * P) hstep k]
    rw [← mul_assoc, ← pow_succ]

private lemma tauVec_spec (n : ℕ) (k : Fin 9) :
    tauVec n k =
      (∏ m ∈ Finset.range n, ((1 : Polynomial ℤ) - Polynomial.X ^ (m + 1)) ^ 24).coeff k.val := by
  induction n generalizing k with
  | zero =>
    simp only [tauVec, Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one]
  | succ m ih =>
    rw [tauVec, Finset.prod_range_succ, mul_comm]
    exact mulOneSubStep_iterate_spec (m + 1) 24 (tauVec m) _ ih k

private lemma tauSucc_eq_tauVec (n : ℕ) (hn : n < 9) :
    tauSucc n = tauVec n ⟨n, hn⟩ := by
  rw [tauSucc, tauVec_spec]

private lemma tauVec_vals :
    tauVec 0 ⟨0, by decide⟩ = 1 ∧
    tauVec 1 ⟨1, by decide⟩ = -24 ∧
    tauVec 2 ⟨2, by decide⟩ = 252 ∧
    tauVec 3 ⟨3, by decide⟩ = -1472 ∧
    tauVec 4 ⟨4, by decide⟩ = 4830 ∧
    tauVec 5 ⟨5, by decide⟩ = -6048 ∧
    tauVec 6 ⟨6, by decide⟩ = -16744 ∧
    tauVec 7 ⟨7, by decide⟩ = 84480 ∧
    tauVec 8 ⟨8, by decide⟩ = -113643 := by
  decide +kernel

private noncomputable def W (r : ℝ) (P : Polynomial ℤ) : ℝ :=
  ∑ k ∈ P.support, |(P.coeff k : ℝ)| * r ^ k

private lemma W_nonneg (r : ℝ) (hr : 0 ≤ r) (P : Polynomial ℤ) : 0 ≤ W r P :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr _)

private lemma coeff_le_W (r : ℝ) (hr : 0 ≤ r) (P : Polynomial ℤ) (n : ℕ) :
    |(P.coeff n : ℝ)| * r ^ n ≤ W r P := by
  by_cases hn : n ∈ P.support
  · exact Finset.single_le_sum (f := fun k => |(P.coeff k : ℝ)| * r ^ k)
      (fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr _)) hn
  · have hz : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    simp only [hz, Int.cast_zero, abs_zero, zero_mul]
    exact W_nonneg r hr P

private lemma W_zero (r : ℝ) : W r 0 = 0 := by
  simp [W]

private lemma W_one (r : ℝ) : W r 1 = 1 := by
  have hsupp : (1 : Polynomial ℤ).support = {0} := by
    ext k
    simp [Polynomial.mem_support_iff, Polynomial.coeff_one, eq_comm]
  rw [W, hsupp, Finset.sum_singleton]
  simp

private lemma W_add (r : ℝ) (hr : 0 ≤ r) (P Q : Polynomial ℤ) :
    W r (P + Q) ≤ W r P + W r Q := by
  have hsub : (P + Q).support ⊆ P.support ∪ Q.support := Polynomial.support_add
  calc W r (P + Q)
      ≤ ∑ k ∈ P.support ∪ Q.support, |((P + Q).coeff k : ℝ)| * r ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          mul_nonneg (abs_nonneg _) (pow_nonneg hr _)
    _ ≤ ∑ k ∈ P.support ∪ Q.support, (|(P.coeff k : ℝ)| * r ^ k + |(Q.coeff k : ℝ)| * r ^ k) := by
        apply Finset.sum_le_sum
        intro k _
        rw [Polynomial.coeff_add, Int.cast_add, ← add_mul]
        gcongr
        exact abs_add_le _ _
    _ = (∑ k ∈ P.support ∪ Q.support, |(P.coeff k : ℝ)| * r ^ k) +
          (∑ k ∈ P.support ∪ Q.support, |(Q.coeff k : ℝ)| * r ^ k) := Finset.sum_add_distrib
    _ = W r P + W r Q := by
        congr 1
        · symm
          apply Finset.sum_subset Finset.subset_union_left
          intro k _ hnot
          simp [Polynomial.notMem_support_iff.mp hnot]
        · symm
          apply Finset.sum_subset Finset.subset_union_right
          intro k _ hnot
          simp [Polynomial.notMem_support_iff.mp hnot]

private lemma W_C_mul (r : ℝ) (a : ℤ) (Q : Polynomial ℤ) :
    W r (Polynomial.C a * Q) = |(a : ℝ)| * W r Q := by
  by_cases ha : a = 0
  · subst ha; simp [W_zero]
  · have hsupp : (Polynomial.C a * Q).support = Q.support := by
      ext k
      simp [Polynomial.mem_support_iff, ha]
    rw [W, W, hsupp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]

private lemma W_C (r : ℝ) (a : ℤ) : W r (Polynomial.C a) = |(a : ℝ)| := by
  simpa [W_one] using W_C_mul r a 1

private lemma W_X_mul (r : ℝ) (Q : Polynomial ℤ) :
    W r (Polynomial.X * Q) = r * W r Q := by
  have hsupp : (Polynomial.X * Q).support = Q.support.map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k
    cases k with
    | zero => simp [Polynomial.mem_support_iff]
    | succ k => simp [Polynomial.mem_support_iff, Polynomial.coeff_X_mul]
  rw [W, W, hsupp, Finset.sum_map, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Function.Embedding.coeFn_mk, Polynomial.coeff_X_mul, pow_succ']
  ring

private lemma W_X_pow_mul (r : ℝ) (n : ℕ) (Q : Polynomial ℤ) :
    W r (Polynomial.X ^ n * Q) = r ^ n * W r Q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, W_X_mul, ih, pow_succ', mul_assoc]

private lemma W_monomial_mul (r : ℝ) (n : ℕ) (a : ℤ) (Q : Polynomial ℤ) :
    W r (Polynomial.monomial n a * Q) = |(a : ℝ)| * r ^ n * W r Q := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, W_C_mul, W_X_pow_mul, mul_assoc]

private lemma W_monomial (r : ℝ) (n : ℕ) (a : ℤ) :
    W r (Polynomial.monomial n a) = |(a : ℝ)| * r ^ n := by
  simpa [W_one] using W_monomial_mul r n a 1

private lemma W_monomial_add_of_coeff_zero (r : ℝ) (n : ℕ) (a : ℤ) (p : Polynomial ℤ)
    (hp : p.coeff n = 0) :
    W r (Polynomial.monomial n a + p) = W r (Polynomial.monomial n a) + W r p := by
  by_cases ha : a = 0
  · subst ha; simp [W_zero]
  · have hn_not : n ∉ p.support := Polynomial.notMem_support_iff.mpr hp
    have hsupp : (Polynomial.monomial n a + p).support = insert n p.support := by
      ext k
      by_cases hkn : k = n
      · subst hkn; simp [Polynomial.mem_support_iff, hp, ha]
      · simp [Polynomial.mem_support_iff, Polynomial.coeff_monomial, hkn, Ne.symm hkn]
    rw [W, hsupp, Finset.sum_insert hn_not, W_monomial]
    have hterm_n : |((Polynomial.monomial n a + p).coeff n : ℝ)| * r ^ n = |(a : ℝ)| * r ^ n := by
      simp [hp]
    have hsum_p : ∑ k ∈ p.support, |((Polynomial.monomial n a + p).coeff k : ℝ)| * r ^ k = W r p := by
      rw [W]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≠ n := fun h => hn_not (h ▸ hk)
      simp [Polynomial.coeff_monomial, Ne.symm hkn]
    rw [hterm_n, hsum_p]

private lemma W_mul (r : ℝ) (hr : 0 ≤ r) (P Q : Polynomial ℤ) :
    W r (P * Q) ≤ W r P * W r Q := by
  have hgen : ∀ k : ℕ, ∀ P : Polynomial ℤ, P.support.card = k → W r (P * Q) ≤ W r P * W r Q := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro P hcard
      by_cases hP : P = 0
      · subst hP; simp [W_zero]
      · have hn : P.natDegree ∈ P.support :=
          Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
        let n := P.natDegree
        have hdecomp : Polynomial.monomial n (P.coeff n) + P.erase n = P :=
          Polynomial.monomial_add_erase P n
        have hcard_lt : (P.erase n).support.card < k := by
          rw [← hcard, Polynomial.support_erase]
          exact Finset.card_erase_lt_of_mem hn
        have ih_erase := ih _ hcard_lt (P.erase n) rfl
        have hW_eq : W r P = W r (Polynomial.monomial n (P.coeff n)) + W r (P.erase n) := by
          conv_lhs => rw [← hdecomp]
          exact W_monomial_add_of_coeff_zero r n (P.coeff n) (P.erase n) (Polynomial.erase_same P n)
        conv_lhs => rw [← hdecomp, add_mul]
        calc W r (Polynomial.monomial n (P.coeff n) * Q + P.erase n * Q)
            ≤ W r (Polynomial.monomial n (P.coeff n) * Q) + W r (P.erase n * Q) :=
              W_add r hr _ _
          _ ≤ W r (Polynomial.monomial n (P.coeff n)) * W r Q + W r (P.erase n) * W r Q := by
              rw [W_monomial_mul, W_monomial]
              exact add_le_add le_rfl ih_erase
          _ = W r P * W r Q := by rw [hW_eq, add_mul]
  exact hgen P.support.card P rfl

private lemma W_pow (r : ℝ) (hr : 0 ≤ r) (P : Polynomial ℤ) (k : ℕ) :
    W r (P ^ k) ≤ (W r P) ^ k := by
  induction k with
  | zero => simp [W_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (W_mul r hr (P ^ k) P).trans (mul_le_mul_of_nonneg_right ih (W_nonneg r hr P))

private lemma W_prod (r : ℝ) (hr : 0 ≤ r) (f : ℕ → Polynomial ℤ) (n : ℕ) :
    W r (∏ m ∈ Finset.range n, f m) ≤ ∏ m ∈ Finset.range n, W r (f m) := by
  induction n with
  | zero => simp [W_one]
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact (W_mul r hr _ _).trans (mul_le_mul ih le_rfl (W_nonneg r hr _)
      (Finset.prod_nonneg fun _ _ => W_nonneg r hr _))

private lemma W_one_sub_X_pow (s : ℕ) (hs : 0 < s) (r : ℝ) (hr : 0 ≤ r) :
    W r ((1 : Polynomial ℤ) - Polynomial.X ^ s) ≤ 1 + r ^ s := by
  let P : Polynomial ℤ := 1 - Polynomial.X ^ s
  have hsub : P.support ⊆ ({0, s} : Finset ℕ) := by
    intro k hk
    rw [Polynomial.mem_support_iff] at hk
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases hks : k = s
      · simp [hks]
      · exfalso
        apply hk
        simp [P, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow, h0, hks]
  have hcoeff0 : |(P.coeff 0 : ℝ)| * r ^ 0 = 1 := by
    have : P.coeff 0 = 1 := by
      simp [P, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow, hs.ne]
    simp [this]
  have hcoeffs : |(P.coeff s : ℝ)| * r ^ s = r ^ s := by
    have : P.coeff s = -1 := by
      simp [P, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow, hs.ne']
    simp [this]
  calc W r P
      ≤ ∑ k ∈ ({0, s} : Finset ℕ), |(P.coeff k : ℝ)| * r ^ k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro k _ _
        exact mul_nonneg (abs_nonneg _) (pow_nonneg hr _)
    _ = |(P.coeff 0 : ℝ)| * r ^ 0 + |(P.coeff s : ℝ)| * r ^ s := by
        rw [Finset.sum_pair hs.ne]
    _ = 1 + r ^ s := by rw [hcoeff0, hcoeffs]

private lemma tauSucc_abs_bound (n : ℕ) :
    |(tauSucc n : ℝ)| ≤ 6561 * (4 : ℝ) ^ n := by
  let r : ℝ := 1 / 4
  have hr : 0 ≤ r := by norm_num
  let Q : Polynomial ℤ := ∏ m ∈ Finset.range n, ((1 : Polynomial ℤ) - Polynomial.X ^ (m + 1)) ^ 24
  have hWprod : W r Q ≤ ∏ m ∈ Finset.range n, (1 + r ^ (m + 1)) ^ 24 := by
    refine (W_prod r hr _ n).trans (Finset.prod_le_prod (fun _ _ => W_nonneg r hr _) fun m _ => ?_)
    exact (W_pow r hr _ 24).trans (pow_le_pow_left₀ (W_nonneg r hr _)
      (W_one_sub_X_pow (m + 1) (Nat.succ_pos m) r hr) 24)
  have hExp : ∏ m ∈ Finset.range n, (1 + r ^ (m + 1)) ^ 24 ≤ Real.exp 8 := by
    have hterm : ∀ m ∈ Finset.range n,
        (1 + r ^ (m + 1)) ^ 24 ≤ Real.exp (24 * r ^ (m + 1)) := by
      intro m _
      calc (1 + r ^ (m + 1)) ^ 24
          ≤ (Real.exp (r ^ (m + 1))) ^ 24 := by
            gcongr
            linarith [Real.add_one_le_exp (r ^ (m + 1))]
        _ = Real.exp (24 * r ^ (m + 1)) := by
            rw [← Real.exp_nat_mul]; ring_nf
    calc ∏ m ∈ Finset.range n, (1 + r ^ (m + 1)) ^ 24
        ≤ ∏ m ∈ Finset.range n, Real.exp (24 * r ^ (m + 1)) :=
          Finset.prod_le_prod (fun _ _ => by positivity) hterm
      _ = Real.exp (∑ m ∈ Finset.range n, 24 * r ^ (m + 1)) := by
          rw [Real.exp_sum]
      _ ≤ Real.exp 8 := by
          apply Real.exp_le_exp.mpr
          rw [← Finset.mul_sum]
          have hgeom : ∑ m ∈ Finset.range n, r ^ (m + 1) ≤ 1 / 3 := by
            have hmul : ∑ m ∈ Finset.range n, r ^ (m + 1) = r * ∑ m ∈ Finset.range n, r ^ m := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro m _
              rw [pow_succ']
            rw [hmul, geom_sum_eq (by norm_num [r])]
            have hrn : 0 ≤ r ^ n := by positivity
            have : (r ^ n - 1) / (r - 1) ≤ 1 / (1 - r) := by
              rw [show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by ring]
              gcongr
              linarith
            calc r * ((r ^ n - 1) / (r - 1)) ≤ r * (1 / (1 - r)) := by gcongr
              _ = 1 / 3 := by norm_num [r]
          linarith
  have hExpLt : Real.exp 8 ≤ 6561 := by
    have he1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 8 := by gcongr
      _ = 6561 := by norm_num
  have hcoeff : |(tauSucc n : ℝ)| * r ^ n ≤ 6561 :=
    (coeff_le_W r hr Q n).trans (hWprod.trans (hExp.trans hExpLt))
  calc |(tauSucc n : ℝ)| = |(tauSucc n : ℝ)| * r ^ n * (4 : ℝ) ^ n := by
        rw [mul_assoc, ← mul_pow]; norm_num [r]
    _ ≤ 6561 * (4 : ℝ) ^ n := by gcongr

private lemma etaFactor_pos (d : ℕ) (hd : 0 < d) :
    ∃ y : ℝ, 0 < y ∧ (∏' m : ℕ, (1 - ((-1 / 200 : ℝ) : ℂ) ^ (d * (m + 1)))) = (y : ℂ) := by
  let q₀ : ℝ := -1 / 200
  let a : ℕ → ℝ := fun m => -(q₀ ^ (d * (m + 1)))
  have ha_abs : ∀ m : ℕ, |a m| ≤ (1 / 200 : ℝ) ^ (m + 1) := by
    intro m
    dsimp [a]
    rw [abs_neg, abs_pow, show |q₀| = 1 / 200 by norm_num [q₀]]
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    exact Nat.le_mul_of_pos_left (m + 1) hd
  have ha_ge : ∀ m : ℕ, (1 / 2 : ℝ) ≤ 1 + a m := by
    intro m
    have h1 := ha_abs m
    have h2 : (1 / 200 : ℝ) ^ (m + 1) ≤ 1 / 200 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero m)
    linarith [(abs_le.mp (h1.trans h2)).1]
  have ha_sum : Summable a := by
    refine Summable.of_norm_bounded (g := fun m => (1 / 200 : ℝ) ^ (m + 1)) ?_ ha_abs
    simpa only [pow_succ'] using (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 200)
  have hmult : Multipliable (fun m => 1 + a m) := Real.multipliable_one_add_of_summable ha_sum
  have hprod : HasProd (fun m => 1 + a m) (∏' m, (1 + a m)) := hmult.hasProd
  have hpos : 0 < ∏' m, (1 + a m) := by
    have htend : Tendsto (fun N : ℕ => ∏ m ∈ Finset.range N, (1 + a m)) atTop
        (nhds (∏' m, (1 + a m))) := hprod.tendsto_prod_nat
    have hlog_bd : ∀ N : ℕ, Real.exp (-1) ≤ ∏ m ∈ Finset.range N, (1 + a m) := by
      intro N
      have hpos_term : ∀ m ∈ Finset.range N, 0 < 1 + a m := fun m _ => by linarith [ha_ge m]
      have hprod_eq : ∏ m ∈ Finset.range N, (1 + a m) =
          Real.exp (∑ m ∈ Finset.range N, Real.log (1 + a m)) := by
        rw [Real.exp_sum]
        apply Finset.prod_congr rfl
        intro m hm
        exact (Real.exp_log (hpos_term m hm)).symm
      rw [hprod_eq]
      apply Real.exp_le_exp.mpr
      have hterm_log : ∀ m : ℕ, - (2 * (1 / 200 : ℝ) ^ (m + 1)) ≤ Real.log (1 + a m) := by
        intro m
        have hmpos : 0 < 1 + a m := by linarith [ha_ge m]
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hmpos)
        rw [Real.log_inv] at hinv
        have hneg : - Real.log (1 + a m) ≤ -a m / (1 + a m) := by
          have : (1 + a m)⁻¹ - 1 = -a m / (1 + a m) := by field_simp; ring
          linarith
        have hdiv : -a m / (1 + a m) ≤ 2 * (1 / 200 : ℝ) ^ (m + 1) := by
          have hnum : -a m ≤ (1 / 200 : ℝ) ^ (m + 1) := (neg_le_abs (a m)).trans (ha_abs m)
          calc -a m / (1 + a m) ≤ (1 / 200 : ℝ) ^ (m + 1) / (1 + a m) := by gcongr
            _ ≤ (1 / 200 : ℝ) ^ (m + 1) / (1 / 2) := by
              gcongr
              exact ha_ge m
            _ = 2 * (1 / 200 : ℝ) ^ (m + 1) := by ring
        linarith
      calc (-1 : ℝ) ≤ -(2 * (1 / 199 : ℝ)) := by norm_num
        _ ≤ -(2 * ∑ m ∈ Finset.range N, (1 / 200 : ℝ) ^ (m + 1)) := by
          gcongr
          have hmul : ∑ m ∈ Finset.range N, (1 / 200 : ℝ) ^ (m + 1) =
              (1 / 200) * ∑ m ∈ Finset.range N, (1 / 200 : ℝ) ^ m := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; rw [pow_succ']
          rw [hmul, geom_sum_eq (by norm_num)]
          have : (((1 / 200 : ℝ) ^ N - 1) / (1 / 200 - 1)) ≤ 1 / (1 - 1 / 200) := by
            rw [show ((1 / 200 : ℝ) ^ N - 1) / (1 / 200 - 1) = (1 - (1 / 200) ^ N) / (1 - 1 / 200) by ring]
            gcongr
            linarith [show (0 : ℝ) ≤ (1 / 200 : ℝ) ^ N by positivity]
          linarith
        _ = ∑ m ∈ Finset.range N, -(2 * (1 / 200 : ℝ) ^ (m + 1)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        _ ≤ ∑ m ∈ Finset.range N, Real.log (1 + a m) :=
          Finset.sum_le_sum fun m _ => hterm_log m
    exact lt_of_lt_of_le (Real.exp_pos (-1)) (ge_of_tendsto htend (Filter.Eventually.of_forall hlog_bd))
  refine ⟨∏' m, (1 + a m), hpos, ?_⟩
  have hc : HasProd (fun m => ((1 + a m : ℝ) : ℂ)) ((∏' m, (1 + a m) : ℝ) : ℂ) := by
    have hct := (Complex.continuous_ofReal.tendsto (∏' m, (1 + a m))).comp hprod
    simpa only [HasProd, Function.comp_def, Complex.ofReal_prod] using hct
  have hfun : (fun m : ℕ => (1 - ((q₀ : ℝ) : ℂ) ^ (d * (m + 1)))) =
      fun m : ℕ => ((1 + a m : ℝ) : ℂ) := by
    ext m
    simp [a, sub_eq_add_neg]
  rw [hfun, hc.tprod_eq]

end OMA.P_mo_438869

open OMA.S_mo_438869 OMA.P_mo_438869
open scoped BigOperators

/-- Disproof of the eta-product representation by evaluating at `q = -1 / 200`, where the
infinite eta product is strictly positive while the `τ(n+1)²` series is strictly negative. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438869.main) := by
  rintro ⟨D, r, hDpos, -, hq⟩
  let q₀ : ℝ := -1 / 200
  have hnorm : ‖(q₀ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num [q₀]
  have hsumC := hq (q₀ : ℂ) hnorm
  have hrhs : ∃ R : ℝ, 0 < R ∧
      (∏ d ∈ D, (∏' m : ℕ, (1 - (q₀ : ℂ) ^ (d * (m + 1)))) ^ (r d)) = (R : ℂ) := by
    have hfac : ∀ d ∈ D, ∃ y : ℝ, 0 < y ∧
        (∏' m : ℕ, (1 - (q₀ : ℂ) ^ (d * (m + 1)))) ^ (r d) = (y : ℂ) := by
      intro d hd
      obtain ⟨u, hu, heq⟩ := etaFactor_pos d (hDpos d hd)
      refine ⟨u ^ (r d), zpow_pos hu _, ?_⟩
      rw [heq, Complex.ofReal_zpow]
    have hy_prod : ∀ S : Finset ℕ, (∀ d ∈ S, d ∈ D) →
        ∃ P : ℝ, 0 < P ∧
          (∏ d ∈ S, (∏' m : ℕ, (1 - (q₀ : ℂ) ^ (d * (m + 1)))) ^ (r d)) = (P : ℂ) := by
      intro S hSD
      induction S using Finset.induction_on with
      | empty => exact ⟨1, one_pos, by simp⟩
      | insert a S ha ih =>
        obtain ⟨P, hP, hPeq⟩ := ih (fun d hd => hSD d (Finset.mem_insert_of_mem hd))
        obtain ⟨ya, hya, hyaeq⟩ := hfac a (hSD a (Finset.mem_insert_self a S))
        refine ⟨ya * P, mul_pos hya hP, ?_⟩
        rw [Finset.prod_insert ha, hyaeq, hPeq, Complex.ofReal_mul]
    exact hy_prod D fun _ h => h
  obtain ⟨R, hRpos, hReq⟩ := hrhs
  let f : ℕ → ℝ := fun n => (tauSucc n : ℝ) ^ 2 * q₀ ^ n
  have hf_bound : ∀ n : ℕ, |f n| ≤ 43046721 * (2 / 25 : ℝ) ^ n := by
    intro n
    dsimp [f]
    rw [abs_mul, abs_pow, abs_pow, show |q₀| = 1 / 200 by norm_num [q₀]]
    have htau := tauSucc_abs_bound n
    have hsq : |(tauSucc n : ℝ)| ^ 2 ≤ (6561 * (4 : ℝ) ^ n) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) htau 2
    calc |(tauSucc n : ℝ)| ^ 2 * (1 / 200 : ℝ) ^ n
        ≤ (6561 * (4 : ℝ) ^ n) ^ 2 * (1 / 200 : ℝ) ^ n := by gcongr
      _ = 43046721 * (2 / 25 : ℝ) ^ n := by
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_assoc, ← mul_pow]
        norm_num
  have hf_sum : Summable f := by
    refine Summable.of_norm_bounded (g := fun n => 43046721 * (2 / 25 : ℝ) ^ n) ?_ hf_bound
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 43046721
  have hf_tsum_lt : ∑' n : ℕ, f n < 0 := by
    have hsplit := hf_sum.sum_add_tsum_nat_add 9
    have hhead : ∑ n ∈ Finset.range 9, f n < -1 / 2 := by
      have hvals := tauVec_vals
      have h0 : tauSucc 0 = 1 := by rw [tauSucc_eq_tauVec 0 (by decide)]; exact hvals.1
      have h1 : tauSucc 1 = -24 := by rw [tauSucc_eq_tauVec 1 (by decide)]; exact hvals.2.1
      have h2 : tauSucc 2 = 252 := by rw [tauSucc_eq_tauVec 2 (by decide)]; exact hvals.2.2.1
      have h3 : tauSucc 3 = -1472 := by rw [tauSucc_eq_tauVec 3 (by decide)]; exact hvals.2.2.2.1
      have h4 : tauSucc 4 = 4830 := by rw [tauSucc_eq_tauVec 4 (by decide)]; exact hvals.2.2.2.2.1
      have h5 : tauSucc 5 = -6048 := by rw [tauSucc_eq_tauVec 5 (by decide)]; exact hvals.2.2.2.2.2.1
      have h6 : tauSucc 6 = -16744 := by rw [tauSucc_eq_tauVec 6 (by decide)]; exact hvals.2.2.2.2.2.2.1
      have h7 : tauSucc 7 = 84480 := by rw [tauSucc_eq_tauVec 7 (by decide)]; exact hvals.2.2.2.2.2.2.2.1
      have h8 : tauSucc 8 = -113643 := by rw [tauSucc_eq_tauVec 8 (by decide)]; exact hvals.2.2.2.2.2.2.2.2
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, f]
      rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
      norm_num [q₀]
    have htail : ∑' k : ℕ, f (k + 9) ≤ 1 / 100 := by
      have hsum_maj : Summable (fun k : ℕ => 43046721 * (2 / 25 : ℝ) ^ (k + 9)) :=
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
          (add_left_injective 9)).mul_left 43046721
      have hsum_f9 : Summable (fun k : ℕ => f (k + 9)) :=
        hf_sum.comp_injective (add_left_injective 9)
      calc ∑' k : ℕ, f (k + 9)
          ≤ ∑' k : ℕ, 43046721 * (2 / 25 : ℝ) ^ (k + 9) :=
            Summable.tsum_le_tsum (fun k => (le_abs_self _).trans (hf_bound (k + 9))) hsum_f9 hsum_maj
        _ = 43046721 * (2 / 25 : ℝ) ^ 9 * ∑' k : ℕ, (2 / 25 : ℝ) ^ k := by
            have hcongr : (fun k : ℕ => 43046721 * (2 / 25 : ℝ) ^ (k + 9)) =
                fun k : ℕ => (43046721 * (2 / 25 : ℝ) ^ 9) * (2 / 25 : ℝ) ^ k := by
              ext k; rw [pow_add]; ring
            rw [hcongr, tsum_mul_left]
        _ = 43046721 * (2 / 25 : ℝ) ^ 9 * (1 - 2 / 25)⁻¹ := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ ≤ 1 / 100 := by norm_num
    linarith
  have hsumC' : HasSum (fun n : ℕ => (tauSucc n : ℂ) ^ 2 * (q₀ : ℂ) ^ n) ((∑' n : ℕ, f n : ℝ) : ℂ) := by
    have hr := hf_sum.hasSum
    have hc : HasSum (fun n : ℕ => ((f n : ℝ) : ℂ)) ((∑' n : ℕ, f n : ℝ) : ℂ) := by
      simpa only [HasSum, Function.comp_def, Complex.ofReal_sum] using
        (Complex.continuous_ofReal.tendsto (∑' n : ℕ, f n)).comp hr
    convert hc using 1
    ext n
    simp [f]
  have heqC : ((∑' n : ℕ, f n : ℝ) : ℂ) = (R : ℂ) := by
    rw [← hsumC'.tsum_eq, hsumC.tsum_eq, hReq]
  have heqR : (∑' n : ℕ, f n) = R := by
    simpa using congrArg Complex.re heqC
  linarith
