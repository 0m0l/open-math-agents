import OMAReductions.R_Green97_green_97_variants_simkin_R3

-- Step Green97.green_97.variants.simkin.R3.H4: uniform convex-duality lower bound 1.941 <= c
-- for every finite strictly feasible profile in S.
-- Credit: @para1lel

namespace SimkinH4Proof

-- Part 1: Elementary convexity, Fin helpers, and Gibbs inequalities

private lemma div_lt_left {a b : ℕ} (I : Fin (a * b)) : I.val / b < a :=
  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq I.isLt (Nat.mul_comm a b))

private lemma finProd_val {a b : ℕ} (x : Fin a) (y : Fin b) :
    (finProdFinEquiv (x, y)).val = x.val * b + y.val := by
  simp only [finProdFinEquiv_apply_val]
  ring

private lemma finProd_div {a b : ℕ} (hb : 0 < b) (x : Fin a) (y : Fin b) :
    (finProdFinEquiv (x, y)).val / b = x.val := by
  rw [finProd_val, Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt y.isLt, add_zero]

private lemma gibbs_ineq {x : ℝ} (hx : 0 < x) (a : ℝ) :
    x * a - Real.exp (a - 1) ≤ x * Real.log x := by
  have h := Real.add_one_le_exp (a - 1 - Real.log x)
  have h1 : x * (a - Real.log x) ≤ x * Real.exp (a - 1 - Real.log x) := by
    have h2 : a - Real.log x ≤ Real.exp (a - 1 - Real.log x) := by linarith
    exact mul_le_mul_of_nonneg_left h2 hx.le
  have h3 : x * Real.exp (a - 1 - Real.log x) = Real.exp (a - 1) := by
    rw [Real.exp_sub, Real.exp_log hx]
    field_simp [hx.ne']
  linarith

private lemma exp_ge_poly5 {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 6
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_le_poly6 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + 7 * t ^ 6 / 4320 := by
  have habs : |t| ≤ 1 := by rwa [abs_of_nonneg ht0]
  have h := Real.exp_bound habs (n := 6) (by decide)
  rw [abs_of_nonneg ht0] at h
  have hsub := (abs_le.mp h).2
  simp [Finset.sum_range_succ, Nat.factorial] at hsub
  linarith

private lemma exp_neg_one_le : Real.exp (-1) ≤ (3679 : ℝ) / 10000 := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 8
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have h1 : (13700 : ℝ) / 5040 ≤ Real.exp 1 := by linarith
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [inv_le_comm₀ hpos (by norm_num)]
  linarith

-- Part 2: Finite-sum grid refinement by factor R >= 1

private lemma count_pairs_add_eq (R : ℕ) (r : Fin R) :
    ((Finset.univ : Finset (Fin R × Fin R)).filter (fun ab => ab.1.val + ab.2.val = r.val)).card =
      r.val + 1 := by
  have hbij :
      ((Finset.univ : Finset (Fin R × Fin R)).filter (fun ab => ab.1.val + ab.2.val = r.val)).card =
        (Finset.range (r.val + 1)).card := by
    refine Finset.card_bij (fun ab _ => ab.1.val) ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      simp only [Finset.mem_range]
      omega
    · intro ab1 hab1 ab2 hab2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab1 hab2
      ext
      · exact heq
      · omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      refine ⟨(⟨a, by omega⟩, ⟨r.val - a, by omega⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij, Finset.card_range]

private lemma count_pairs_add_eq_shift (R : ℕ) (r : Fin R) :
    ((Finset.univ : Finset (Fin R × Fin R)).filter
      (fun ab => ab.1.val + ab.2.val = R + r.val)).card = R - 1 - r.val := by
  have hbij :
      ((Finset.univ : Finset (Fin R × Fin R)).filter
        (fun ab => ab.1.val + ab.2.val = R + r.val)).card =
        (Finset.Ico (r.val + 1) R).card := by
    refine Finset.card_bij (fun ab _ => ab.1.val) ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      simp only [Finset.mem_Ico]
      omega
    · intro ab1 hab1 ab2 hab2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab1 hab2
      ext
      · exact heq
      · omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      refine ⟨(⟨a, by omega⟩, ⟨R + r.val - a, by omega⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij, Nat.card_Ico]
  omega

private lemma rev_div_mul (m R : ℕ) (hR : 0 < R) (J : Fin (m * R)) :
    (m * R - (J.val + 1)) / R = m - (J.val / R + 1) := by
  have hlt : J.val < m * R := J.isLt
  have hq : J.val / R < m := div_lt_left J
  have hmod : J.val % R < R := Nat.mod_lt J.val hR
  have hdm : (J.val / R) * R + J.val % R = J.val := by
    linarith [Nat.div_add_mod J.val R]
  have h1 : (m - (J.val / R + 1)) * R + (J.val / R) * R + R = m * R := by
    have hsub : m - (J.val / R + 1) + J.val / R + 1 = m := by omega
    calc
      (m - (J.val / R + 1)) * R + (J.val / R) * R + R
          = (m - (J.val / R + 1) + J.val / R + 1) * R := by ring
      _ = m * R := by rw [hsub]
  have hdecomp : m * R - (J.val + 1) = (m - (J.val / R + 1)) * R + (R - 1 - J.val % R) := by
    omega
  rw [hdecomp, Nat.mul_comm (m - (J.val / R + 1)) R, Nat.mul_add_div hR,
      Nat.div_eq_of_lt (show R - 1 - J.val % R < R by omega), add_zero]

private lemma refine_cost_le {m R : ℕ} (hm : 0 < m) (hR : 0 < R)
    (p : Fin m → Fin m → ℝ)
    (hp_pos : ∀ i j, 0 < p i j)
    (hp_row : ∀ i, ∑ j, p i j = 1)
    (hp_col : ∀ j, ∑ i, p i j = 1)
    (hp_rev : ∀ i j, p i (Fin.rev j) = p i j)
    (hd_pos : ∀ k, 0 < 1 - ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = k then p i j else 0) :
    let q : Fin (m * R) → Fin (m * R) → ℝ := fun I J =>
      p ⟨I.val / R, div_lt_left I⟩ ⟨J.val / R, div_lt_left J⟩ / (R : ℝ)
    let dp := fun k : ℕ => 1 - ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = k then p i j else 0
    let dq := fun K : ℕ => 1 - ∑ I : Fin (m * R), ∑ J : Fin (m * R), if I.val + J.val = K then q I J else 0
    (∀ I J, 0 < q I J) ∧
    (∀ I, ∑ J, q I J = 1) ∧
    (∀ J, ∑ I, q I J = 1) ∧
    (∀ I J, q I (Fin.rev J) = q I J) ∧
    (∀ K, 0 < dq K) ∧
    3 + ((∑ I, ∑ J, q I J * Real.log ((m * R : ℕ) * q I J)) +
      2 * ∑ K ∈ Finset.range (2 * (m * R)), dq K * Real.log (dq K)) / (m * R : ℕ) ≤
    3 + ((∑ i, ∑ j, p i j * Real.log ((m : ℕ) * p i j)) +
      2 * ∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)) / (m : ℕ) := by
  intro q dp dq
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hq_val : ∀ (i : Fin m) (a : Fin R) (j : Fin m) (b : Fin R),
      q (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) = p i j / (R : ℝ) := by
    intro i a j b
    dsimp [q]
    congr 1
    have hi : (⟨(finProdFinEquiv (i, a)).val / R, div_lt_left (finProdFinEquiv (i, a))⟩ : Fin m) = i :=
      Fin.ext (finProd_div hR i a)
    have hj : (⟨(finProdFinEquiv (j, b)).val / R, div_lt_left (finProdFinEquiv (j, b))⟩ : Fin m) = j :=
      Fin.ext (finProd_div hR j b)
    rw [hi, hj]
  have hq_pos : ∀ I J, 0 < q I J := fun I J => div_pos (hp_pos _ _) hRR
  have hq_row : ∀ I, ∑ J, q I J = 1 := by
    intro I
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective I
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [hq_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsimpl : ∀ j : Fin m, (R : ℝ) * (p i j / (R : ℝ)) = p i j := fun j => by
      field_simp [hRR.ne']
    simp_rw [hsimpl]
    exact hp_row i
  have hq_col : ∀ J, ∑ I, q I J = 1 := by
    intro J
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective J
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [hq_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsimpl : ∀ i : Fin m, (R : ℝ) * (p i j / (R : ℝ)) = p i j := fun i => by
      field_simp [hRR.ne']
    simp_rw [hsimpl]
    exact hp_col j
  have hq_rev : ∀ I J, q I (Fin.rev J) = q I J := by
    intro I J
    dsimp [q]
    congr 1
    have hJ : (⟨(Fin.rev J).val / R, div_lt_left (Fin.rev J)⟩ : Fin m) =
        Fin.rev ⟨J.val / R, div_lt_left J⟩ := by
      ext
      simp only [Fin.val_rev]
      exact rev_div_mul m R hR J
    change p ⟨I.val / R, div_lt_left I⟩ ⟨(Fin.rev J).val / R, div_lt_left (Fin.rev J)⟩ =
      p ⟨I.val / R, div_lt_left I⟩ ⟨J.val / R, div_lt_left J⟩
    rw [hJ, hp_rev]
  let dpExt : ℕ → ℝ := fun k => if k = 0 then 1 else dp (k - 1)
  have hdpExt_pos : ∀ k, 0 < dpExt k := by
    intro k
    dsimp [dpExt]
    split_ifs
    · norm_num
    · exact hd_pos (k - 1)
  have hdq_interp : ∀ (k : ℕ) (r : Fin R),
      dq (k * R + r.val) =
        ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) * dp k +
        ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) * dpExt k := by
    intro k r
    let Lq : ℝ := ∑ I : Fin (m * R), ∑ J : Fin (m * R),
      if I.val + J.val = k * R + r.val then q I J else 0
    have hLq : Lq =
        ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) *
          (∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = k then p i j else 0) +
        ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) *
          (if k = 0 then 0 else ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = k - 1 then p i j else 0) := by
      dsimp [Lq]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, hq_val]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin R))) (t := (Finset.univ : Finset (Fin m)))]
      have hsplit : ∀ i j : Fin m,
          (∑ a : Fin R, ∑ b : Fin R,
            if (finProdFinEquiv (i, a)).val + (finProdFinEquiv (j, b)).val = k * R + r.val
            then p i j / (R : ℝ) else 0) =
          (if i.val + j.val = k then ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) * p i j else 0) +
          (if k ≠ 0 ∧ i.val + j.val = k - 1 then ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) * p i j else 0) := by
        intro i j
        have hcond : ∀ a b : Fin R,
            ((finProdFinEquiv (i, a)).val + (finProdFinEquiv (j, b)).val = k * R + r.val) ↔
            ((i.val + j.val = k ∧ a.val + b.val = r.val) ∨
             (k ≠ 0 ∧ i.val + j.val = k - 1 ∧ a.val + b.val = R + r.val)) := by
          intro a b
          rw [finProd_val, finProd_val]
          have ha : a.val < R := a.isLt
          have hb : b.val < R := b.isLt
          have hr : r.val < R := r.isLt
          constructor
          · intro h
            have h1 : (i.val + j.val) * R + (a.val + b.val) = k * R + r.val := by linarith
            by_cases hab : a.val + b.val < R
            · left
              have hq1 : i.val + j.val = k := by nlinarith
              exact ⟨hq1, by nlinarith⟩
            · right
              have hq1 : i.val + j.val + 1 = k := by nlinarith
              exact ⟨by omega, by omega, by nlinarith⟩
          · rintro (⟨h1, h2⟩ | ⟨hk0, h1, h2⟩)
            · nlinarith
            · have hk1 : i.val + j.val + 1 = k := by omega
              nlinarith
        rw [← Fintype.sum_prod_type']
        simp_rw [hcond]
        by_cases h1 : i.val + j.val = k
        · have h2 : ¬ (k ≠ 0 ∧ i.val + j.val = k - 1) := by omega
          rw [if_pos h1, if_neg h2, add_zero]
          have hsimp : ∀ ab : Fin R × Fin R,
              ((i.val + j.val = k ∧ ab.1.val + ab.2.val = r.val) ∨
               (k ≠ 0 ∧ i.val + j.val = k - 1 ∧ ab.1.val + ab.2.val = R + r.val)) ↔
              (ab.1.val + ab.2.val = r.val) := by
            intro ab; constructor
            · rintro (⟨_, ha⟩ | ⟨hk0, h1', _⟩)
              · exact ha
              · omega
            · intro ha; exact Or.inl ⟨h1, ha⟩
          simp_rw [hsimp, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          rw [count_pairs_add_eq R r]
          ring
        · by_cases h2 : k ≠ 0 ∧ i.val + j.val = k - 1
          · rw [if_neg h1, if_pos h2, zero_add]
            have hsimp : ∀ ab : Fin R × Fin R,
                ((i.val + j.val = k ∧ ab.1.val + ab.2.val = r.val) ∨
                 (k ≠ 0 ∧ i.val + j.val = k - 1 ∧ ab.1.val + ab.2.val = R + r.val)) ↔
                (ab.1.val + ab.2.val = R + r.val) := by
              intro ab; constructor
              · rintro (⟨h1', _⟩ | ⟨_, _, ha⟩)
                · exact (h1 h1').elim
                · exact ha
              · intro ha; exact Or.inr ⟨h2.1, h2.2, ha⟩
            simp_rw [hsimp, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            rw [count_pairs_add_eq_shift R r]
            ring
          · rw [if_neg h1, if_neg h2, add_zero]
            refine Finset.sum_eq_zero fun ab _ => ?_
            rw [if_neg]
            rintro (⟨h1', _⟩ | ⟨hk0, h2', _⟩)
            · exact h1 h1'
            · exact h2 ⟨hk0, h2'⟩
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      · by_cases hk : k = 0
        · rw [if_pos hk, mul_zero]
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg (by intro h; exact h.1 hk)]
        · rw [if_neg hk, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i.val + j.val = k - 1
          · rw [if_pos ⟨hk, hij⟩, if_pos hij]
          · rw [if_neg (fun h => hij h.2), if_neg hij, mul_zero]
    have hcoeff : ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) + ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) = 1 := by
      have hr : r.val + 1 ≤ R := r.isLt
      have hsumN : (r.val + 1) + (R - 1 - r.val) = R := by omega
      have hsumR : ((r.val + 1 : ℕ) : ℝ) + ((R - 1 - r.val : ℕ) : ℝ) = (R : ℝ) := by
        exact_mod_cast hsumN
      field_simp [hRR.ne']
      linarith
    dsimp [dq]
    change 1 - Lq = _
    rw [hLq]
    by_cases hk : k = 0
    · dsimp [dp, dpExt]
      rw [if_pos hk, if_pos hk]
      nlinarith [hcoeff]
    · dsimp [dp, dpExt]
      rw [if_neg hk, if_neg hk]
      nlinarith [hcoeff]
  have hdq_pos : ∀ K, 0 < dq K := by
    intro K
    have hmod : K % R < R := Nat.mod_lt K hR
    have hK : K = (K / R) * R + K % R := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    rw [hK, hdq_interp (K / R) ⟨K % R, hmod⟩]
    have h1 : 0 < ((K % R + 1 : ℕ) : ℝ) / (R : ℝ) * dp (K / R) := by
      refine mul_pos (div_pos (by positivity) hRR) (hd_pos (K / R))
    have h2 : 0 ≤ ((R - 1 - K % R : ℕ) : ℝ) / (R : ℝ) * dpExt (K / R) := by
      refine mul_nonneg (by positivity) (hdpExt_pos (K / R)).le
    linarith
  have hcell_eq :
      (∑ I : Fin (m * R), ∑ J : Fin (m * R), q I J * Real.log ((m * R : ℕ) * q I J)) / (m * R : ℕ) =
      (∑ i : Fin m, ∑ j : Fin m, p i j * Real.log ((m : ℕ) * p i j)) / (m : ℕ) := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, hq_val]
    have harg : ∀ i j : Fin m, ((m * R : ℕ) : ℝ) * (p i j / (R : ℝ)) = (m : ℝ) * p i j := by
      intro i j; push_cast; field_simp [hRR.ne']
    simp_rw [harg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum1 : ∀ i : Fin m,
        (R : ℝ) * ∑ j : Fin m, (R : ℝ) * (p i j / (R : ℝ) * Real.log ((m : ℝ) * p i j)) =
          (R : ℝ) * ∑ j : Fin m, p i j * Real.log ((m : ℝ) * p i j) := by
      intro i
      congr 1
      refine Finset.sum_congr rfl fun j _ => by field_simp [hRR.ne']
    simp_rw [hsum1, ← Finset.mul_sum]
    push_cast
    rw [mul_comm (R : ℝ), mul_div_mul_right _ _ hRR.ne']
  have hdiag_le :
      (∑ K ∈ Finset.range (2 * (m * R)), dq K * Real.log (dq K)) / (m * R : ℕ) ≤
      (∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)) / (m : ℕ) := by
    have hsplit_range :
        (∑ K ∈ Finset.range (2 * (m * R)), dq K * Real.log (dq K)) =
        ∑ k ∈ Finset.range (2 * m), ∑ r : Fin R,
          dq (k * R + r.val) * Real.log (dq (k * R + r.val)) := by
      rw [show 2 * (m * R) = (2 * m) * R by ring, ← Fin.sum_univ_eq_sum_range,
          ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp_rw [finProd_val]
      rw [Fin.sum_univ_eq_sum_range (fun k => ∑ r : Fin R, dq (k * R + r.val) * Real.log (dq (k * R + r.val)))]
    rw [hsplit_range]
    have hstep : ∀ k ∈ Finset.range (2 * m), ∀ r : Fin R,
        dq (k * R + r.val) * Real.log (dq (k * R + r.val)) ≤
        ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) * (dp k * Real.log (dp k)) +
        ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) * (dpExt k * Real.log (dpExt k)) := by
      intro k _ r
      rw [hdq_interp k r]
      have ha : 0 ≤ ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) := by positivity
      have hb : 0 ≤ ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) := by positivity
      have hab : ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) + ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) = 1 := by
        have hr : r.val + 1 ≤ R := r.isLt
        have hsumN : (r.val + 1) + (R - 1 - r.val) = R := by omega
        have hsumR : ((r.val + 1 : ℕ) : ℝ) + ((R - 1 - r.val : ℕ) : ℝ) = (R : ℝ) := by
          exact_mod_cast hsumN
        field_simp [hRR.ne']
        linarith
      have hconv := Real.convexOn_mul_log.2
        (show dp k ∈ Set.Ici (0 : ℝ) from (hd_pos k).le)
        (show dpExt k ∈ Set.Ici (0 : ℝ) from (hdpExt_pos k).le) ha hb hab
      simpa [smul_eq_mul] using hconv
    have hsum_le :
        (∑ k ∈ Finset.range (2 * m), ∑ r : Fin R,
          dq (k * R + r.val) * Real.log (dq (k * R + r.val))) ≤
        ∑ r : Fin R, (
          ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) * (∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)) +
          ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) * (∑ k ∈ Finset.range (2 * m), dpExt k * Real.log (dpExt k))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun r _ => ?_
      calc
        ∑ k ∈ Finset.range (2 * m), dq (k * R + r.val) * Real.log (dq (k * R + r.val))
            ≤ ∑ k ∈ Finset.range (2 * m),
                (((r.val + 1 : ℕ) : ℝ) / (R : ℝ) * (dp k * Real.log (dp k)) +
                 ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) * (dpExt k * Real.log (dpExt k))) :=
              Finset.sum_le_sum fun k hk => hstep k hk r
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hshift_eq :
        (∑ k ∈ Finset.range (2 * m), dpExt k * Real.log (dpExt k)) =
        ∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k) := by
      have hm2 : 2 * m = (2 * m - 1) + 1 := by omega
      have hlast : dp (2 * m - 1) = 1 := by
        dsimp [dp]
        have hzero : (∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = 2 * m - 1 then p i j else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg]; omega
        rw [hzero]; norm_num
      rw [hm2, Finset.sum_range_succ', Finset.sum_range_succ]
      simp [dpExt, hlast]
    rw [hshift_eq] at hsum_le
    have hsum_eq :
        (∑ r : Fin R, (
          ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) * (∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)) +
          ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) * (∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)))) =
        (R : ℝ) * ∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k) := by
      have hterm : ∀ r : Fin R,
          ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) * (∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)) +
          ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) * (∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)) =
          ∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k) := by
        intro r
        have hr : r.val + 1 ≤ R := r.isLt
        have hsumN : (r.val + 1) + (R - 1 - r.val) = R := by omega
        have hsumR : ((r.val + 1 : ℕ) : ℝ) + ((R - 1 - r.val : ℕ) : ℝ) = (R : ℝ) := by
          exact_mod_cast hsumN
        rw [← add_mul]
        have h1 : ((r.val + 1 : ℕ) : ℝ) / (R : ℝ) + ((R - 1 - r.val : ℕ) : ℝ) / (R : ℝ) = 1 := by
          field_simp [hRR.ne']; linarith
        rw [h1, one_mul]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_eq] at hsum_le
    have hMR : (0 : ℝ) < (m * R : ℕ) := by exact_mod_cast Nat.mul_pos hm hR
    have hdiv : ((R : ℝ) * ∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)) / ((m * R : ℕ) : ℝ) =
        (∑ k ∈ Finset.range (2 * m), dp k * Real.log (dp k)) / (m : ℝ) := by
      push_cast; field_simp [hRR.ne', hmR.ne']
    exact (div_le_div_of_nonneg_right hsum_le hMR.le).trans_eq hdiv
  refine ⟨hq_pos, hq_row, hq_col, hq_rev, hdq_pos, ?_⟩
  rw [add_div, add_div, mul_div_assoc, mul_div_assoc, hcell_eq]
  linarith

-- Part 3: Quadrant counts on Fin (2 * m) x Fin (2 * m)

private lemma quad1_card (m : ℕ) :
    ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
      (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.1.val ≤ xy.2.val)).card = m * (m + 1) := by
  have h1 :
      ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
        (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.1.val ≤ xy.2.val)).card =
      ∑ x : Fin (2 * m),
        ((Finset.univ : Finset (Fin (2 * m))).filter
          (fun y => x.val + y.val < 2 * m ∧ x.val ≤ y.val)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  rw [h1]
  have hrow : ∀ x : Fin (2 * m),
      ((Finset.univ : Finset (Fin (2 * m))).filter
        (fun y => x.val + y.val < 2 * m ∧ x.val ≤ y.val)).card =
      if x.val < m then 2 * (m - x.val) else 0 := by
    intro x
    split_ifs with hx
    · have hbij :
          ((Finset.univ : Finset (Fin (2 * m))).filter
            (fun y => x.val + y.val < 2 * m ∧ x.val ≤ y.val)).card =
          (Finset.Ico x.val (2 * m - x.val)).card := by
        refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          simp only [Finset.mem_Ico]; omega
        · intro y1 _ y2 _ heq; exact Fin.ext heq
        · intro y hy
          simp only [Finset.mem_Ico] at hy
          refine ⟨⟨y, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hbij, Nat.card_Ico]; omega
    · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ => ?_)
      omega
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun x => if x < m then 2 * (m - x) else 0)]
  have htrunc :
      (∑ x ∈ Finset.range (2 * m), if x < m then 2 * (m - x) else 0) =
      ∑ x ∈ Finset.range m, 2 * (m - x) := by
    rw [show 2 * m = m + m by ring, Finset.sum_range_add]
    have hright : (∑ x ∈ Finset.range m, if m + x < m then 2 * (m - (m + x)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => if_neg (by omega)
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx)
  rw [htrunc]
  clear h1 hrow htrunc
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hstep : (∑ x ∈ Finset.range k, 2 * (k + 1 - (x + 1))) = ∑ x ∈ Finset.range k, 2 * (k - x) := by
      refine Finset.sum_congr rfl fun x _ => by congr 1; omega
    rw [hstep, ih]
    simp only [Nat.sub_zero]
    ring

private lemma quad2_card (m : ℕ) :
    ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
      (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.2.val < xy.1.val)).card = m * m := by
  let S1 := (Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
    (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.1.val ≤ xy.2.val)
  let S2 := (Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
    (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.2.val < xy.1.val)
  let Slt := (Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
    (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.1.val < xy.2.val)
  let Sdiag := (Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
    (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.1.val = xy.2.val)
  have h2eq : S2.card = Slt.card := by
    refine Finset.card_bij (fun xy _ => (xy.2, xy.1)) ?_ ?_ ?_
    · intro xy hxy
      simp only [S2, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      omega
    · intro xy1 _ xy2 _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro xy hxy
      simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      refine ⟨(xy.2, xy.1), ?_, rfl⟩
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint Slt Sdiag := by
    rw [Finset.disjoint_left]
    intro xy h1 h2
    simp only [Slt, Sdiag, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion : Slt ∪ Sdiag = S1 := by
    ext xy
    simp only [S1, Slt, Sdiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdiag : Sdiag.card = m := by
    have hbij : Sdiag.card = (Finset.range m).card := by
      refine Finset.card_bij (fun xy _ => xy.1.val) ?_ ?_ ?_
      · intro xy hxy
        simp only [Sdiag, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        simp only [Finset.mem_range]; omega
      · intro xy1 h1 xy2 h2 heq
        simp only [Sdiag, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        ext <;> omega
      · intro a ha
        have ha' : a < m := Finset.mem_range.mp ha
        refine ⟨(⟨a, by omega⟩, ⟨a, by omega⟩), ?_, rfl⟩
        simp only [Sdiag, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, trivial⟩
    rw [hbij, Finset.card_range]
  have h1card : S1.card = m * (m + 1) := quad1_card m
  have hsum : Slt.card + Sdiag.card = S1.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  change S2.card = m * m
  nlinarith

private lemma quad3_card (m : ℕ) :
    ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
      (fun xy => 2 * m ≤ xy.1.val + xy.2.val ∧ xy.1.val ≤ xy.2.val)).card = m * m := by
  have hbij :
      ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
        (fun xy => 2 * m ≤ xy.1.val + xy.2.val ∧ xy.1.val ≤ xy.2.val)).card =
      ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
        (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.2.val < xy.1.val)).card := by
    refine Finset.card_bij (fun xy _ => (xy.1, Fin.rev xy.2)) ?_ ?_ ?_
    · intro xy hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hxy ⊢
      omega
    · intro xy1 _ xy2 _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext h1 (Fin.rev_injective h2)
    · intro xy hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      refine ⟨(xy.1, Fin.rev xy.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]
      omega
  rw [hbij, quad2_card]

private lemma quad4_card (m : ℕ) :
    ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
      (fun xy => 2 * m ≤ xy.1.val + xy.2.val ∧ xy.2.val < xy.1.val)).card = m * (m - 1) := by
  let U : Finset (Fin (2 * m) × Fin (2 * m)) := Finset.univ
  let S1 := U.filter (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.1.val ≤ xy.2.val)
  let S2 := U.filter (fun xy => xy.1.val + xy.2.val < 2 * m ∧ xy.2.val < xy.1.val)
  let S3 := U.filter (fun xy => 2 * m ≤ xy.1.val + xy.2.val ∧ xy.1.val ≤ xy.2.val)
  let S4 := U.filter (fun xy => 2 * m ≤ xy.1.val + xy.2.val ∧ xy.2.val < xy.1.val)
  have h12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro xy h1 h2
    simp only [S1, S2, U, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have h34 : Disjoint S3 S4 := by
    rw [Finset.disjoint_left]; intro xy h1 h2
    simp only [S3, S4, U, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have h1234 : Disjoint (S1 ∪ S2) (S3 ∪ S4) := by
    rw [Finset.disjoint_left]; intro xy h1 h2
    simp only [S1, S2, S3, S4, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion : (S1 ∪ S2) ∪ (S3 ∪ S4) = U := by
    ext xy
    simp only [S1, S2, S3, S4, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have htot : S1.card + S2.card + S3.card + S4.card = 4 * m * m := by
    have hu : ((S1 ∪ S2) ∪ (S3 ∪ S4)).card = U.card := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint h1234, Finset.card_union_of_disjoint h12,
        Finset.card_union_of_disjoint h34] at hu
    have huc : U.card = 4 * m * m := by
      simp [U, Fintype.card_prod, Fintype.card_fin]; ring
    omega
  have h1c : S1.card = m * (m + 1) := quad1_card m
  have h2c : S2.card = m * m := quad2_card m
  have h3c : S3.card = m * m := quad3_card m
  change S4.card = m * (m - 1)
  cases m with
  | zero => simp [S4, U]
  | succ k =>
    have hmul : (k + 1) * (k + 1 - 1) = (k + 1) * k := by simp
    rw [hmul]
    nlinarith

-- Part 4: Exact universal finite dual lower bound for M = N * (2 * m)

private lemma dual_block_bound {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (q : Fin (N * (2 * m)) → Fin (N * (2 * m)) → ℝ)
    (hq_pos : ∀ I J, 0 < q I J)
    (hq_row : ∀ I, ∑ J, q I J = 1)
    (hq_col : ∀ J, ∑ I, q I J = 1)
    (hq_rev : ∀ I J, q I (Fin.rev J) = q I J)
    (hdq_pos : ∀ K, 0 < 1 - ∑ I : Fin (N * (2 * m)), ∑ J : Fin (N * (2 * m)),
      if I.val + J.val = K then q I J else 0)
    (U : Fin N → ℝ) (V : Fin (2 * N) → ℝ)
    (hU_sym : ∀ a, U (Fin.rev a) = U a)
    (hV_sym : ∀ c, V (Fin.rev c) = V c) :
    let L := 2 * m
    let M := N * L
    let dq := fun K : ℕ => 1 - ∑ I : Fin M, ∑ J : Fin M, if I.val + J.val = K then q I J else 0
    3 + (2 / (N : ℝ)) * (∑ a : Fin N, U a) +
      (2 / (N : ℝ)) * (∑ c : Fin (2 * N), (V c - Real.exp (V c - 1))) -
      (1 / (4 * (N : ℝ) ^ 2)) *
        ∑ a : Fin N, ∑ b : Fin N,
          Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
          (Real.exp (V ⟨a.val + b.val, by omega⟩) +
           Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
          (Real.exp (V ⟨N + a.val - b.val - 1, by omega⟩) +
           Real.exp (V ⟨N + a.val - b.val, by omega⟩)) ≤
    3 + ((∑ I : Fin M, ∑ J : Fin M, q I J * Real.log ((M : ℕ) * q I J)) +
      2 * ∑ K ∈ Finset.range (2 * M), dq K * Real.log (dq K)) / (M : ℕ) := by
  intro L M dq
  have hL : 0 < L := by dsimp [L]; omega
  have hM : 0 < M := Nat.mul_pos hN hL
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let uB : Fin M → ℝ := fun I => U ⟨I.val / L, div_lt_left I⟩
  let vB : ℕ → ℝ := fun K => if h : K < 2 * M then
    V ⟨K / L, Nat.div_lt_of_lt_mul (by
      have h1 : 2 * M = L * (2 * N) := by dsimp [M]; ring
      omega)⟩ else 0
  have huB_prod : ∀ (a : Fin N) (x : Fin L), uB (finProdFinEquiv (a, x)) = U a := by
    intro a x
    dsimp [uB]
    congr 1
    exact Fin.ext (finProd_div hL a x)
  have hvB_prod : ∀ (c : Fin (2 * N)) (r : Fin L), vB (finProdFinEquiv (c, r)).val = V c := by
    intro c r
    dsimp [vB]
    have hlt : (finProdFinEquiv (c, r)).val < 2 * M := by
      have hlt0 := (finProdFinEquiv (c, r)).isLt
      have h2M : 2 * M = (2 * N) * L := by dsimp [M]; ring
      omega
    rw [dif_pos hlt]
    congr 1
    exact Fin.ext (finProd_div hL c r)
  have hcell_gibbs : ∀ I J : Fin M,
      q I J * (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val)) -
        Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1) / (M : ℝ) ≤
      q I J * Real.log ((M : ℝ) * q I J) := by
    intro I J
    have hMq : 0 < (M : ℝ) * q I J := mul_pos hMR (hq_pos I J)
    have hg := gibbs_ineq hMq (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val))
    have hdiv := div_le_div_of_nonneg_right hg hMR.le
    have h1 : ((M : ℝ) * q I J * (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val)) -
        Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1)) / (M : ℝ) =
        q I J * (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val)) -
        Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1) / (M : ℝ) := by
      field_simp [hMR.ne']
    have h2 : ((M : ℝ) * q I J * Real.log ((M : ℝ) * q I J)) / (M : ℝ) =
        q I J * Real.log ((M : ℝ) * q I J) := by
      field_simp [hMR.ne']
    linarith
  have hdiag_gibbs : ∀ K ∈ Finset.range (2 * M),
      dq K * vB K - Real.exp (vB K - 1) ≤ dq K * Real.log (dq K) := by
    intro K _
    exact gibbs_ineq (hdq_pos K) (vB K)
  have hsum_uI : (∑ I : Fin M, ∑ J : Fin M, q I J * uB I) = (L : ℝ) * ∑ a : Fin N, U a := by
    calc
      (∑ I : Fin M, ∑ J : Fin M, q I J * uB I)
          = ∑ I : Fin M, (∑ J : Fin M, q I J) * uB I := by
            refine Finset.sum_congr rfl fun I _ => by rw [Finset.sum_mul]
      _ = ∑ I : Fin M, uB I := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [hq_row I, one_mul]
      _ = ∑ a : Fin N, ∑ x : Fin L, uB (finProdFinEquiv (a, x)) := by
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      _ = (L : ℝ) * ∑ a : Fin N, U a := by
            simp_rw [huB_prod, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
  have hsum_uJ : (∑ I : Fin M, ∑ J : Fin M, q I J * uB J) = (L : ℝ) * ∑ a : Fin N, U a := by
    rw [Finset.sum_comm]
    calc
      (∑ J : Fin M, ∑ I : Fin M, q I J * uB J)
          = ∑ J : Fin M, (∑ I : Fin M, q I J) * uB J := by
            refine Finset.sum_congr rfl fun J _ => by rw [Finset.sum_mul]
      _ = ∑ J : Fin M, uB J := by
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [hq_col J, one_mul]
      _ = ∑ a : Fin N, ∑ x : Fin L, uB (finProdFinEquiv (a, x)) := by
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      _ = (L : ℝ) * ∑ a : Fin N, U a := by
            simp_rw [huB_prod, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
  have hsum_vrev :
      (∑ I : Fin M, ∑ J : Fin M, q I J * vB (I.val + (Fin.rev J).val)) =
      ∑ I : Fin M, ∑ J : Fin M, q I J * vB (I.val + J.val) := by
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Equiv.sum_comp (Fin.revPerm (n := M))]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [Fin.revPerm_apply, hq_rev, Fin.rev_rev]
  have hsum_v_comb :
      (∑ I : Fin M, ∑ J : Fin M, q I J * vB (I.val + J.val)) +
      (∑ K ∈ Finset.range (2 * M), dq K * vB K) =
      (L : ℝ) * ∑ c : Fin (2 * N), V c := by
    have hq_group :
        (∑ I : Fin M, ∑ J : Fin M, q I J * vB (I.val + J.val)) =
        ∑ K ∈ Finset.range (2 * M),
          (∑ I : Fin M, ∑ J : Fin M, if I.val + J.val = K then q I J else 0) * vB K := by
      have h1 : ∀ I J : Fin M,
          q I J * vB (I.val + J.val) =
          ∑ K ∈ Finset.range (2 * M), if I.val + J.val = K then q I J * vB K else 0 := by
        intro I J
        rw [Finset.sum_ite_eq]
        rw [if_pos (Finset.mem_range.mpr (by omega))]
      simp_rw [h1]
      trans (∑ I : Fin M, ∑ K ∈ Finset.range (2 * M), ∑ J : Fin M,
          if I.val + J.val = K then q I J * vB K else 0)
      · refine Finset.sum_congr rfl fun I _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun J _ => by split_ifs <;> ring
    rw [hq_group, ← Finset.sum_add_distrib]
    have hcancel : ∀ K ∈ Finset.range (2 * M),
        (∑ I : Fin M, ∑ J : Fin M, if I.val + J.val = K then q I J else 0) * vB K + dq K * vB K =
        vB K := by
      intro K _; dsimp [dq]; ring
    rw [Finset.sum_congr rfl hcancel]
    have h2M : 2 * M = (2 * N) * L := by dsimp [M]; ring
    rw [h2M, ← Fin.sum_univ_eq_sum_range,
        ← Equiv.sum_comp (finProdFinEquiv (m := 2 * N) (n := L)), Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    change (∑ r : Fin L, vB (finProdFinEquiv (c, r)).val) = (L : ℝ) * V c
    simp_rw [hvB_prod, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_exp_v :
      (∑ K ∈ Finset.range (2 * M), Real.exp (vB K - 1)) =
      (L : ℝ) * ∑ c : Fin (2 * N), Real.exp (V c - 1) := by
    have h2M : 2 * M = (2 * N) * L := by dsimp [M]; ring
    rw [h2M, ← Fin.sum_univ_eq_sum_range,
        ← Equiv.sum_comp (finProdFinEquiv (m := 2 * N) (n := L)), Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    change (∑ r : Fin L, Real.exp (vB (finProdFinEquiv (c, r)).val - 1)) = (L : ℝ) * Real.exp (V c - 1)
    simp_rw [hvB_prod, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_exp_dbl :
      (∑ I : Fin M, ∑ J : Fin M,
        Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1)) =
      ((m : ℝ) * (m : ℝ)) *
        ∑ a : Fin N, ∑ b : Fin N,
          Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
          (Real.exp (V ⟨a.val + b.val, by omega⟩) +
           Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
          (Real.exp (V ⟨N + a.val - b.val - 1, by omega⟩) +
           Real.exp (V ⟨N + a.val - b.val, by omega⟩)) := by
    rw [← Equiv.sum_comp (finProdFinEquiv (m := N) (n := L)), Fintype.sum_prod_type]
    have hinner_split : ∀ (a : Fin N) (x : Fin L),
        (∑ J : Fin M,
          Real.exp (uB (finProdFinEquiv (a, x)) + uB J +
            vB ((finProdFinEquiv (a, x)).val + J.val) +
            vB ((finProdFinEquiv (a, x)).val + (Fin.rev J).val) - 1)) =
        ∑ b : Fin N, ∑ y : Fin L,
          Real.exp (uB (finProdFinEquiv (a, x)) + uB (finProdFinEquiv (b, y)) +
            vB ((finProdFinEquiv (a, x)).val + (finProdFinEquiv (b, y)).val) +
            vB ((finProdFinEquiv (a, x)).val + (Fin.rev (finProdFinEquiv (b, y))).val) - 1) := by
      intro a x
      rw [← Equiv.sum_comp (finProdFinEquiv (m := N) (n := L)), Fintype.sum_prod_type]
    simp_rw [hinner_split]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin L))) (t := (Finset.univ : Finset (Fin N)))]
    let E1 : Fin N → Fin N → ℝ := fun a b =>
      Real.exp (U a + U b + V ⟨a.val + b.val, by omega⟩ + V ⟨N + a.val - b.val - 1, by omega⟩ - 1)
    let E2 : Fin N → Fin N → ℝ := fun a b =>
      Real.exp (U a + U b + V ⟨a.val + b.val, by omega⟩ + V ⟨N + a.val - b.val, by omega⟩ - 1)
    let E3 : Fin N → Fin N → ℝ := fun a b =>
      Real.exp (U a + U b + V ⟨a.val + b.val + 1, by omega⟩ + V ⟨N + a.val - b.val - 1, by omega⟩ - 1)
    let E4 : Fin N → Fin N → ℝ := fun a b =>
      Real.exp (U a + U b + V ⟨a.val + b.val + 1, by omega⟩ + V ⟨N + a.val - b.val, by omega⟩ - 1)
    have hblock : ∀ a b : Fin N,
        (∑ x : Fin L, ∑ y : Fin L,
          Real.exp (uB (finProdFinEquiv (a, x)) + uB (finProdFinEquiv (b, y)) +
            vB ((finProdFinEquiv (a, x)).val + (finProdFinEquiv (b, y)).val) +
            vB ((finProdFinEquiv (a, x)).val + (Fin.rev (finProdFinEquiv (b, y))).val) - 1)) =
        ((m * (m + 1) : ℕ) : ℝ) * E1 a b + ((m * m : ℕ) : ℝ) * E2 a b +
        ((m * m : ℕ) : ℝ) * E3 a b + ((m * (m - 1) : ℕ) : ℝ) * E4 a b := by
      intro a b
      rw [← Fintype.sum_prod_type']
      have hterm : ∀ xy : Fin L × Fin L,
          Real.exp (uB (finProdFinEquiv (a, xy.1)) + uB (finProdFinEquiv (b, xy.2)) +
            vB ((finProdFinEquiv (a, xy.1)).val + (finProdFinEquiv (b, xy.2)).val) +
            vB ((finProdFinEquiv (a, xy.1)).val + (Fin.rev (finProdFinEquiv (b, xy.2))).val) - 1) =
          (if xy.1.val + xy.2.val < L ∧ xy.1.val ≤ xy.2.val then E1 a b else 0) +
          (if xy.1.val + xy.2.val < L ∧ xy.2.val < xy.1.val then E2 a b else 0) +
          (if L ≤ xy.1.val + xy.2.val ∧ xy.1.val ≤ xy.2.val then E3 a b else 0) +
          (if L ≤ xy.1.val + xy.2.val ∧ xy.2.val < xy.1.val then E4 a b else 0) := by
        intro xy
        have hu1 : uB (finProdFinEquiv (a, xy.1)) = U a := huB_prod a xy.1
        have hu2 : uB (finProdFinEquiv (b, xy.2)) = U b := huB_prod b xy.2
        have hsum_val : (finProdFinEquiv (a, xy.1)).val + (finProdFinEquiv (b, xy.2)).val =
            (a.val + b.val) * L + (xy.1.val + xy.2.val) := by
          rw [finProd_val, finProd_val]; ring
        have hrev_val : (finProdFinEquiv (a, xy.1)).val + (Fin.rev (finProdFinEquiv (b, xy.2))).val =
            (N + a.val - b.val - 1) * L + (L - 1 + xy.1.val) - xy.2.val := by
          rw [Fin.val_rev, finProd_val, finProd_val]
          have h1 : (N + a.val - b.val - 1) * L + b.val * L + L = N * L + a.val * L := by
            have hb : b.val + 1 ≤ N + a.val := by omega
            have hsub : N + a.val - b.val - 1 + b.val + 1 = N + a.val := by omega
            calc
              (N + a.val - b.val - 1) * L + b.val * L + L
                  = (N + a.val - b.val - 1 + b.val + 1) * L := by ring
              _ = (N + a.val) * L := by rw [hsub]
              _ = N * L + a.val * L := by ring
          have h2 : b.val * L + xy.2.val < M := by
            rw [← finProd_val]; exact (finProdFinEquiv (b, xy.2)).isLt
          have h3 : M = N * L := rfl
          omega
        have hv1_lt : (finProdFinEquiv (a, xy.1)).val + (finProdFinEquiv (b, xy.2)).val < 2 * M := by
          have h1 := (finProdFinEquiv (a, xy.1)).isLt
          have h2 := (finProdFinEquiv (b, xy.2)).isLt
          omega
        have hv2_lt : (finProdFinEquiv (a, xy.1)).val + (Fin.rev (finProdFinEquiv (b, xy.2))).val < 2 * M := by
          have h1 := (finProdFinEquiv (a, xy.1)).isLt
          have h2 := (Fin.rev (finProdFinEquiv (b, xy.2))).isLt
          omega
        have hvB_eq : ∀ (K : ℕ) (hK : K < 2 * M) (c : Fin (2 * N)), K / L = c.val → vB K = V c := by
          intro K hK c hc
          dsimp only [vB]
          rw [dif_pos hK]
          congr 1
          exact Fin.ext hc
        have hv1 : vB ((finProdFinEquiv (a, xy.1)).val + (finProdFinEquiv (b, xy.2)).val) =
            if xy.1.val + xy.2.val < L
            then V ⟨a.val + b.val, by omega⟩
            else V ⟨a.val + b.val + 1, by omega⟩ := by
          split_ifs with hxy
          · refine hvB_eq _ hv1_lt _ ?_
            rw [hsum_val, Nat.mul_comm (a.val + b.val) L, Nat.mul_add_div hL,
                Nat.div_eq_of_lt hxy, add_zero]
          · refine hvB_eq _ hv1_lt _ ?_
            have hdecomp : (a.val + b.val) * L + (xy.1.val + xy.2.val) =
                (a.val + b.val + 1) * L + (xy.1.val + xy.2.val - L) := by
              have hsub : L + (xy.1.val + xy.2.val - L) = xy.1.val + xy.2.val := by omega
              calc
                (a.val + b.val) * L + (xy.1.val + xy.2.val)
                    = (a.val + b.val) * L + (L + (xy.1.val + xy.2.val - L)) := by rw [hsub]
                _ = (a.val + b.val + 1) * L + (xy.1.val + xy.2.val - L) := by ring
            rw [hsum_val, hdecomp, Nat.mul_comm (a.val + b.val + 1) L, Nat.mul_add_div hL,
                Nat.div_eq_of_lt (by have := xy.1.isLt; have := xy.2.isLt; omega), add_zero]
        have hv2 : vB ((finProdFinEquiv (a, xy.1)).val + (Fin.rev (finProdFinEquiv (b, xy.2))).val) =
            if xy.1.val ≤ xy.2.val
            then V ⟨N + a.val - b.val - 1, by omega⟩
            else V ⟨N + a.val - b.val, by omega⟩ := by
          split_ifs with hxy
          · refine hvB_eq _ hv2_lt _ ?_
            have hdecomp : (N + a.val - b.val - 1) * L + (L - 1 + xy.1.val) - xy.2.val =
                (N + a.val - b.val - 1) * L + (L - 1 + xy.1.val - xy.2.val) := by
              have := xy.2.isLt; omega
            rw [hrev_val, hdecomp, Nat.mul_comm (N + a.val - b.val - 1) L, Nat.mul_add_div hL,
                Nat.div_eq_of_lt (by have := xy.1.isLt; have := xy.2.isLt; omega), add_zero]
          · refine hvB_eq _ hv2_lt _ ?_
            have hdecomp : (N + a.val - b.val - 1) * L + (L - 1 + xy.1.val) - xy.2.val =
                (N + a.val - b.val) * L + (xy.1.val - xy.2.val - 1) := by
              have hb : b.val + 1 ≤ N + a.val := by omega
              have hsub : N + a.val - b.val - 1 + 1 = N + a.val - b.val := by omega
              have hmul : (N + a.val - b.val - 1) * L + L = (N + a.val - b.val) * L := by
                calc
                  (N + a.val - b.val - 1) * L + L = (N + a.val - b.val - 1 + 1) * L := by ring
                  _ = (N + a.val - b.val) * L := by rw [hsub]
              have := xy.1.isLt; have := xy.2.isLt; omega
            rw [hrev_val, hdecomp, Nat.mul_comm (N + a.val - b.val) L, Nat.mul_add_div hL,
                Nat.div_eq_of_lt (by have := xy.1.isLt; have := xy.2.isLt; omega), add_zero]
        rw [hu1, hu2, hv1, hv2]
        by_cases h1 : xy.1.val + xy.2.val < L <;> by_cases h2 : xy.1.val ≤ xy.2.val
        · have h1' : ¬ (L ≤ xy.1.val + xy.2.val) := by omega
          have h2' : ¬ (xy.2.val < xy.1.val) := by omega
          simp [h1, h2, h1', h2', E1]
        · have h1' : ¬ (L ≤ xy.1.val + xy.2.val) := by omega
          have h2' : xy.2.val < xy.1.val := by omega
          simp [h1, h2, h1', h2', E2]
        · have h1' : L ≤ xy.1.val + xy.2.val := by omega
          have h2' : ¬ (xy.2.val < xy.1.val) := by omega
          simp [h1, h2, h1', h2', E3]
        · have h1' : L ≤ xy.1.val + xy.2.val := by omega
          have h2' : xy.2.val < xy.1.val := by omega
          simp [h1, h2, h1', h2', E4]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      dsimp [L]
      rw [quad1_card m, quad2_card m, quad3_card m, quad4_card m]
    simp_rw [hblock, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hE1_eq_E4 : (∑ a : Fin N, ∑ b : Fin N, E1 a b) = ∑ a : Fin N, ∑ b : Fin N, E4 a b := by
      rw [← Equiv.sum_comp (Fin.revPerm (n := N))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp (Fin.revPerm (n := N))]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Fin.revPerm_apply, E1, E4, hU_sym]
      have hidx1 : (⟨(Fin.rev a).val + (Fin.rev b).val, by omega⟩ : Fin (2 * N)) =
          Fin.rev ⟨a.val + b.val + 1, by omega⟩ := by
        ext; simp only [Fin.val_rev]; omega
      have hidx2 : (⟨N + (Fin.rev a).val - (Fin.rev b).val - 1, by omega⟩ : Fin (2 * N)) =
          Fin.rev ⟨N + a.val - b.val, by omega⟩ := by
        ext; simp only [Fin.val_rev]; omega
      rw [hidx1, hidx2, hV_sym, hV_sym]
    have hcast4 : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one]
    have hcast1 : ((m * (m + 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by push_cast; ring
    have hcast2 : ((m * m : ℕ) : ℝ) = (m : ℝ) * (m : ℝ) := by push_cast; ring
    rw [hcast1, hcast2, hcast4, hE1_eq_E4]
    have hcombine :
        (m : ℝ) * ((m : ℝ) + 1) * (∑ a : Fin N, ∑ b : Fin N, E4 a b) +
        (m : ℝ) * (m : ℝ) * (∑ a : Fin N, ∑ b : Fin N, E2 a b) +
        (m : ℝ) * (m : ℝ) * (∑ a : Fin N, ∑ b : Fin N, E3 a b) +
        (m : ℝ) * ((m : ℝ) - 1) * (∑ a : Fin N, ∑ b : Fin N, E4 a b) =
        ((m : ℝ) * (m : ℝ)) *
          ((∑ a : Fin N, ∑ b : Fin N, E1 a b) +
           (∑ a : Fin N, ∑ b : Fin N, E2 a b) +
           (∑ a : Fin N, ∑ b : Fin N, E3 a b) +
           (∑ a : Fin N, ∑ b : Fin N, E4 a b)) := by
      rw [hE1_eq_E4]; ring
    rw [hcombine]
    congr 1
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    dsimp [E1, E2, E3, E4]
    have hfac : ∀ u1 u2 v1 v2 w1 w2 : ℝ,
        Real.exp (u1 + u2 + v1 + w1 - 1) + Real.exp (u1 + u2 + v1 + w2 - 1) +
        Real.exp (u1 + u2 + v2 + w1 - 1) + Real.exp (u1 + u2 + v2 + w2 - 1) =
        Real.exp (u1 - 1 / 2) * Real.exp (u2 - 1 / 2) *
          (Real.exp v1 + Real.exp v2) * (Real.exp w1 + Real.exp w2) := by
      intro u1 u2 v1 v2 w1 w2
      have h1 : ∀ v w : ℝ, Real.exp (u1 + u2 + v + w - 1) =
          Real.exp (u1 - 1 / 2) * Real.exp (u2 - 1 / 2) * Real.exp v * Real.exp w := by
        intro v w
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [h1, h1, h1, h1]; ring
    exact hfac _ _ _ _ _ _
  have hsum_cells :
      (∑ I : Fin M, ∑ J : Fin M,
        (q I J * (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val)) -
         Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1) / (M : ℝ))) ≤
      ∑ I : Fin M, ∑ J : Fin M, q I J * Real.log ((M : ℝ) * q I J) :=
    Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => hcell_gibbs I J
  have hsum_diags :
      (∑ K ∈ Finset.range (2 * M), (dq K * vB K - Real.exp (vB K - 1))) ≤
      ∑ K ∈ Finset.range (2 * M), dq K * Real.log (dq K) :=
    Finset.sum_le_sum fun K hK => hdiag_gibbs K hK
  have hcells_expand :
      (∑ I : Fin M, ∑ J : Fin M,
        (q I J * (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val)) -
         Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1) / (M : ℝ))) =
      2 * (L : ℝ) * (∑ a : Fin N, U a) +
      2 * (∑ I : Fin M, ∑ J : Fin M, q I J * vB (I.val + J.val)) -
      (∑ I : Fin M, ∑ J : Fin M,
        Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1)) / (M : ℝ) := by
    have hsplit : ∀ I J : Fin M,
        q I J * (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val)) -
          Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1) / (M : ℝ) =
        (((q I J * uB I + q I J * uB J) + q I J * vB (I.val + J.val)) +
          q I J * vB (I.val + (Fin.rev J).val)) -
          Real.exp (uB I + uB J + vB (I.val + J.val) + vB (I.val + (Fin.rev J).val) - 1) / (M : ℝ) := by
      intro I J; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hsum_uI, hsum_uJ, hsum_vrev]
    ring
  rw [hcells_expand, hsum_exp_dbl] at hsum_cells
  rw [Finset.sum_sub_distrib, hsum_exp_v] at hsum_diags
  have hcomb :
      2 * (L : ℝ) * (∑ a : Fin N, U a) +
      2 * (L : ℝ) * (∑ c : Fin (2 * N), V c) -
      2 * (L : ℝ) * (∑ c : Fin (2 * N), Real.exp (V c - 1)) -
      ((m : ℝ) * (m : ℝ)) *
        (∑ a : Fin N, ∑ b : Fin N,
          Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
          (Real.exp (V ⟨a.val + b.val, by omega⟩) +
           Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
          (Real.exp (V ⟨N + a.val - b.val - 1, by omega⟩) +
           Real.exp (V ⟨N + a.val - b.val, by omega⟩))) / (M : ℝ) ≤
      (∑ I : Fin M, ∑ J : Fin M, q I J * Real.log ((M : ℝ) * q I J)) +
      2 * ∑ K ∈ Finset.range (2 * M), dq K * Real.log (dq K) := by
    linarith [hsum_v_comb]
  have hdiv := div_le_div_of_nonneg_right hcomb hMR.le
  have hM_eq : (M : ℝ) = (N : ℝ) * (2 * (m : ℝ)) := by
    dsimp [M, L]; push_cast; ring
  have hL_eq : (L : ℝ) = 2 * (m : ℝ) := by
    dsimp [L]; push_cast; ring
  have hdiag_sub :
      (∑ c : Fin (2 * N), (V c - Real.exp (V c - 1))) =
      (∑ c : Fin (2 * N), V c) - (∑ c : Fin (2 * N), Real.exp (V c - 1)) :=
    Finset.sum_sub_distrib _ _
  have hLHS_eq :
      (2 * (L : ℝ) * (∑ a : Fin N, U a) +
       2 * (L : ℝ) * (∑ c : Fin (2 * N), V c) -
       2 * (L : ℝ) * (∑ c : Fin (2 * N), Real.exp (V c - 1)) -
       ((m : ℝ) * (m : ℝ)) *
         (∑ a : Fin N, ∑ b : Fin N,
           Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
           (Real.exp (V ⟨a.val + b.val, by omega⟩) +
            Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
           (Real.exp (V ⟨N + a.val - b.val - 1, by omega⟩) +
            Real.exp (V ⟨N + a.val - b.val, by omega⟩))) / (M : ℝ)) / (M : ℝ) =
      (2 / (N : ℝ)) * (∑ a : Fin N, U a) +
      (2 / (N : ℝ)) * (∑ c : Fin (2 * N), (V c - Real.exp (V c - 1))) -
      (1 / (4 * (N : ℝ) ^ 2)) *
        ∑ a : Fin N, ∑ b : Fin N,
          Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
          (Real.exp (V ⟨a.val + b.val, by omega⟩) +
           Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
          (Real.exp (V ⟨N + a.val - b.val - 1, by omega⟩) +
           Real.exp (V ⟨N + a.val - b.val, by omega⟩)) := by
    rw [hdiag_sub, hM_eq, hL_eq]
    field_simp [hNR.ne', hmR.ne']
    ring
  linarith

-- Part 5: Explicit N = 24 symmetric dual certificate

private def uiHalf : List ℤ :=
  [
    537, 2110, 3600, 4983, 6241, 7359, 8330, 9146, 9805, 10302, 10635, 10802
  ]

private def viHalf : List ℤ :=
  [
    9889, 9630, 9289, 8855, 8318, 7674, 6923, 6070, 5128, 4113, 3044, 1943,
    833, -265, -1329, -2341, -3285, -4149, -4922, -5599, -6174, -6648, -7023, -7301
  ]

private def ewHalf : List ℕ :=
  [
    6400, 7491, 8694, 9984, 11322, 12661, 13952, 15138, 16169, 16993, 17569, 17864
  ]

private def evHalf : List ℕ :=
  [
    26883, 26196, 25318, 24243, 22975, 21542, 19984, 18350, 16700, 15088, 13559, 12145,
    10869, 9739, 8756, 7913, 7201, 6605, 6113, 5713, 5394, 5145, 4955, 4820
  ]

private def fold12 (a : Fin 24) : Fin 12 :=
  if h : a.val < 12 then ⟨a.val, h⟩ else ⟨23 - a.val, by omega⟩

private def fold24 (c : Fin 48) : Fin 24 :=
  if h : c.val < 24 then ⟨c.val, h⟩ else ⟨47 - c.val, by omega⟩

private lemma fold12_rev (a : Fin 24) : fold12 (Fin.rev a) = fold12 a := by
  unfold fold12
  split_ifs with h1 h2 h2
  · exfalso; simp only [Fin.val_rev] at h1; omega
  · ext; simp only [Fin.val_rev]; omega
  · ext; simp only [Fin.val_rev]; omega
  · exfalso; simp only [Fin.val_rev] at h1; omega

private lemma fold24_rev (c : Fin 48) : fold24 (Fin.rev c) = fold24 c := by
  unfold fold24
  split_ifs with h1 h2 h2
  · exfalso; simp only [Fin.val_rev] at h1; omega
  · ext; simp only [Fin.val_rev]; omega
  · ext; simp only [Fin.val_rev]; omega
  · exfalso; simp only [Fin.val_rev] at h1; omega

private def uInt (a : Fin 24) : ℤ := uiHalf.getD (fold12 a).val 0
private def vInt (c : Fin 48) : ℤ := viHalf.getD (fold24 c).val 0
private def ewInt (a : Fin 24) : ℕ := ewHalf.getD (fold12 a).val 0
private def evInt (c : Fin 48) : ℕ := evHalf.getD (fold24 c).val 0

private def expCert (r : ℤ) (E : ℕ) : Bool :=
  match r with
  | Int.ofNat s =>
      decide (s ≤ 10000 ∧
        (4320 * 10000 ^ 6 + 4320 * 10000 ^ 5 * s + 2160 * 10000 ^ 4 * s ^ 2 +
         720 * 10000 ^ 3 * s ^ 3 + 180 * 10000 ^ 2 * s ^ 4 + 36 * 10000 * s ^ 5 + 7 * s ^ 6) *
        10000 ≤ E * (4320 * 10000 ^ 6))
  | Int.negSucc s' =>
      let s := s' + 1
      decide (s ≤ 10000 ∧
        (120 * 10000 ^ 5) * 10000 ≤ E *
        (120 * 10000 ^ 5 + 120 * 10000 ^ 4 * s + 60 * 10000 ^ 3 * s ^ 2 +
         20 * 10000 ^ 2 * s ^ 3 + 5 * 10000 * s ^ 4 + s ^ 5))

private lemma exp_le_of_cert (r : ℤ) (E : ℕ) (hcert : expCert r E = true) :
    Real.exp ((r : ℝ) / 10000) ≤ (E : ℝ) / 10000 := by
  cases r with
  | ofNat s =>
    have hboth : s ≤ 10000 ∧
        (4320 * 10000 ^ 6 + 4320 * 10000 ^ 5 * s + 2160 * 10000 ^ 4 * s ^ 2 +
         720 * 10000 ^ 3 * s ^ 3 + 180 * 10000 ^ 2 * s ^ 4 + 36 * 10000 * s ^ 5 + 7 * s ^ 6) *
        10000 ≤ E * (4320 * 10000 ^ 6) := by
      simpa [expCert] using hcert
    let t : ℝ := (s : ℝ) / 10000
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      dsimp [t]
      have hs : (s : ℝ) ≤ 10000 := by exact_mod_cast hboth.1
      linarith
    have hexp := exp_le_poly6 ht0 ht1
    have hleR :
        ((4320 * 10000 ^ 6 + 4320 * 10000 ^ 5 * (s : ℝ) + 2160 * 10000 ^ 4 * (s : ℝ) ^ 2 +
         720 * 10000 ^ 3 * (s : ℝ) ^ 3 + 180 * 10000 ^ 2 * (s : ℝ) ^ 4 +
         36 * 10000 * (s : ℝ) ^ 5 + 7 * (s : ℝ) ^ 6) * 10000) ≤
        (E : ℝ) * (4320 * 10000 ^ 6) := by
      exact_mod_cast hboth.2
    have hpoly :
        1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + 7 * t ^ 6 / 4320 ≤
        (E : ℝ) / 10000 := by
      dsimp [t]
      linarith
    exact hexp.trans hpoly
  | negSucc s' =>
    let s : ℕ := s' + 1
    have hboth : s ≤ 10000 ∧
        (120 * 10000 ^ 5) * 10000 ≤ E *
        (120 * 10000 ^ 5 + 120 * 10000 ^ 4 * s + 60 * 10000 ^ 3 * s ^ 2 +
         20 * 10000 ^ 2 * s ^ 3 + 5 * 10000 * s ^ 4 + s ^ 5) := by
      simpa [expCert, s] using hcert
    let t : ℝ := (s : ℝ) / 10000
    have ht0 : 0 ≤ t := by positivity
    have hexp := exp_ge_poly5 ht0
    have hpoly_pos : 0 < 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 := by positivity
    have hleR :
        ((120 * 10000 ^ 5 : ℝ) * 10000) ≤
        (E : ℝ) * (120 * 10000 ^ 5 + 120 * 10000 ^ 4 * (s : ℝ) + 60 * 10000 ^ 3 * (s : ℝ) ^ 2 +
         20 * 10000 ^ 2 * (s : ℝ) ^ 3 + 5 * 10000 * (s : ℝ) ^ 4 + (s : ℝ) ^ 5) := by
      exact_mod_cast hboth.2
    have hcast : ((Int.negSucc s' : ℤ) : ℝ) / 10000 = -t := by
      rw [Int.cast_negSucc]
      dsimp [t, s]; push_cast; ring
    rw [hcast, Real.exp_neg]
    have hinv : (Real.exp t)⁻¹ ≤ (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)⁻¹ :=
      inv_anti₀ hpoly_pos hexp
    have hrat : (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)⁻¹ ≤ (E : ℝ) / 10000 := by
      rw [inv_le_iff_one_le_mul₀' hpoly_pos]
      have hmul : 1 ≤ ((E : ℝ) / 10000) *
          (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120) := by
        dsimp [t]
        linarith
      linarith
    exact hinv.trans hrat

private lemma ew_certs :
    ∀ a : Fin 12, expCert (uiHalf.getD a.val 0 - 5000) (ewHalf.getD a.val 0) = true := by decide

private lemma ev_certs :
    ∀ c : Fin 24, expCert (viHalf.getD c.val 0) (evHalf.getD c.val 0) = true := by decide

private lemma final_dual_int_bound :
    let B : ℤ := 10000
    let N : ℤ := 24
    let D4 : ℤ := 4 * N * N * B ^ 4
    let sumU : ℤ := ∑ a : Fin 24, uInt a
    let sumV : ℤ := ∑ c : Fin 48, vInt c
    let sumEv : ℤ := ∑ c : Fin 48, (evInt c : ℤ)
    let sumDbl : ℤ := ∑ a : Fin 24, ∑ b : Fin 24,
      (ewInt a : ℤ) * (ewInt b : ℤ) *
      ((evInt ⟨a.val + b.val, by omega⟩ : ℤ) + (evInt ⟨a.val + b.val + 1, by omega⟩ : ℤ)) *
      ((evInt ⟨24 + a.val - b.val - 1, by omega⟩ : ℤ) + (evInt ⟨24 + a.val - b.val, by omega⟩ : ℤ))
    1941 * D4 ≤
      1000 * (3 * D4 + 8 * N * B ^ 3 * (sumU + sumV) - 8 * N * B ^ 2 * 3679 * sumEv - sumDbl) := by
  decide

end SimkinH4Proof

theorem OMA.solution : OMA.R_Green97_green_97_variants_simkin_R3.H4 := by
  open SimkinH4Proof in
  rintro c ⟨m, hm, p, hp_pos, hp_row, hp_col, hp_rev, hd_pos, rfl⟩
  have href := refine_cost_le hm (R := 48) (by decide) p hp_pos hp_row hp_col hp_rev hd_pos
  obtain ⟨hq_pos, hq_row, hq_col, hq_rev, hdq_pos, hcost_ref⟩ := href
  have hMN : m * 48 = 24 * (2 * m) := by ring
  let e : Fin (24 * (2 * m)) ≃ Fin (m * 48) := finCongr hMN.symm
  let q0 : Fin (m * 48) → Fin (m * 48) → ℝ := fun I J =>
    p ⟨I.val / 48, div_lt_left I⟩ ⟨J.val / 48, div_lt_left J⟩ / (48 : ℝ)
  let q : Fin (24 * (2 * m)) → Fin (24 * (2 * m)) → ℝ := fun I J => q0 (e I) (e J)
  have hq_pos' : ∀ I J, 0 < q I J := fun I J => hq_pos (e I) (e J)
  have hq_row' : ∀ I, ∑ J, q I J = 1 := fun I => by
    dsimp [q]; rw [Equiv.sum_comp e (fun J => q0 (e I) J)]; exact hq_row (e I)
  have hq_col' : ∀ J, ∑ I, q I J = 1 := fun J => by
    dsimp [q]; rw [Equiv.sum_comp e (fun I => q0 I (e J))]; exact hq_col (e J)
  have hq_rev' : ∀ I J, q I (Fin.rev J) = q I J := fun I J => by
    dsimp [q]
    have hre : e (Fin.rev J) = Fin.rev (e J) := by
      ext; simp [e, Fin.val_rev, hMN]
    rw [hre]; exact hq_rev (e I) (e J)
  have hdq_eq : ∀ K : ℕ,
      (1 - ∑ I : Fin (24 * (2 * m)), ∑ J : Fin (24 * (2 * m)), if I.val + J.val = K then q I J else 0) =
      (1 - ∑ I : Fin (m * 48), ∑ J : Fin (m * 48), if I.val + J.val = K then q0 I J else 0) := by
    intro K
    congr 1
    dsimp [q]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp [e]
  have hdq_pos' : ∀ K, 0 < 1 - ∑ I : Fin (24 * (2 * m)), ∑ J : Fin (24 * (2 * m)),
      if I.val + J.val = K then q I J else 0 := by
    intro K; rw [hdq_eq K]; exact hdq_pos K
  have hcost_cast :
      3 + ((∑ I : Fin (24 * (2 * m)), ∑ J : Fin (24 * (2 * m)),
          q I J * Real.log ((24 * (2 * m) : ℕ) * q I J)) +
        2 * ∑ K ∈ Finset.range (2 * (24 * (2 * m))),
          (1 - ∑ I : Fin (24 * (2 * m)), ∑ J : Fin (24 * (2 * m)), if I.val + J.val = K then q I J else 0) *
          Real.log (1 - ∑ I : Fin (24 * (2 * m)), ∑ J : Fin (24 * (2 * m)), if I.val + J.val = K then q I J else 0)) /
        (24 * (2 * m) : ℕ) =
      3 + ((∑ I : Fin (m * 48), ∑ J : Fin (m * 48),
          q0 I J * Real.log ((m * 48 : ℕ) * q0 I J)) +
        2 * ∑ K ∈ Finset.range (2 * (m * 48)),
          (1 - ∑ I : Fin (m * 48), ∑ J : Fin (m * 48), if I.val + J.val = K then q0 I J else 0) *
          Real.log (1 - ∑ I : Fin (m * 48), ∑ J : Fin (m * 48), if I.val + J.val = K then q0 I J else 0)) /
        (m * 48 : ℕ) := by
    have hMNR : ((24 * (2 * m) : ℕ) : ℝ) = ((m * 48 : ℕ) : ℝ) := by exact_mod_cast hMN.symm
    have hcell_c :
        (∑ I : Fin (24 * (2 * m)), ∑ J : Fin (24 * (2 * m)),
          q I J * Real.log ((24 * (2 * m) : ℕ) * q I J)) =
        ∑ I : Fin (m * 48), ∑ J : Fin (m * 48), q0 I J * Real.log ((m * 48 : ℕ) * q0 I J) := by
      dsimp [q]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [hMNR]
    have hdiag_c :
        (∑ K ∈ Finset.range (2 * (24 * (2 * m))),
          (1 - ∑ I : Fin (24 * (2 * m)), ∑ J : Fin (24 * (2 * m)), if I.val + J.val = K then q I J else 0) *
          Real.log (1 - ∑ I : Fin (24 * (2 * m)), ∑ J : Fin (24 * (2 * m)), if I.val + J.val = K then q I J else 0)) =
        ∑ K ∈ Finset.range (2 * (m * 48)),
          (1 - ∑ I : Fin (m * 48), ∑ J : Fin (m * 48), if I.val + J.val = K then q0 I J else 0) *
          Real.log (1 - ∑ I : Fin (m * 48), ∑ J : Fin (m * 48), if I.val + J.val = K then q0 I J else 0) := by
      simp_rw [hdq_eq]
      rw [show 2 * (24 * (2 * m)) = 2 * (m * 48) by ring]
    rw [hcell_c, hdiag_c, hMNR]
  let U : Fin 24 → ℝ := fun a => (uInt a : ℝ) / 10000
  let V : Fin 48 → ℝ := fun c => (vInt c : ℝ) / 10000
  have hU_sym : ∀ a, U (Fin.rev a) = U a := fun a => by
    dsimp [U, uInt]; rw [fold12_rev]
  have hV_sym : ∀ c, V (Fin.rev c) = V c := fun c => by
    dsimp [V, vInt]; rw [fold24_rev]
  have hdual := dual_block_bound hm (N := 24) (by decide) q hq_pos' hq_row' hq_col' hq_rev' hdq_pos'
    U V hU_sym hV_sym
  have hEw : ∀ a : Fin 24, Real.exp (U a - 1 / 2) ≤ (ewInt a : ℝ) / 10000 := by
    intro a
    have harg : U a - 1 / 2 = ((uInt a - 5000 : ℤ) : ℝ) / 10000 := by
      dsimp [U]; push_cast; ring
    rw [harg]
    exact exp_le_of_cert (uiHalf.getD (fold12 a).val 0 - 5000) (ewHalf.getD (fold12 a).val 0)
      (ew_certs (fold12 a))
  have hEv : ∀ c : Fin 48, Real.exp (V c) ≤ (evInt c : ℝ) / 10000 := by
    intro c
    exact exp_le_of_cert (viHalf.getD (fold24 c).val 0) (evHalf.getD (fold24 c).val 0)
      (ev_certs (fold24 c))
  have hEv_sub : ∀ c : Fin 48, Real.exp (V c - 1) ≤ ((evInt c : ℝ) / 10000) * (3679 / 10000) := by
    intro c
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul (hEv c) exp_neg_one_le (Real.exp_pos _).le (by positivity)
  have hsum_Ev_le :
      (∑ c : Fin 48, Real.exp (V c - 1)) ≤
        ((∑ c : Fin 48, (evInt c : ℤ) : ℤ) : ℝ) * 3679 / (10000 * 10000) := by
    calc
      (∑ c : Fin 48, Real.exp (V c - 1))
          ≤ ∑ c : Fin 48, ((evInt c : ℝ) / 10000) * (3679 / 10000) :=
            Finset.sum_le_sum fun c _ => hEv_sub c
      _ = ((∑ c : Fin 48, (evInt c : ℤ) : ℤ) : ℝ) * 3679 / (10000 * 10000) := by
            push_cast
            rw [Finset.sum_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun c _ => by ring
  have hsum_dbl_le :
      (∑ a : Fin 24, ∑ b : Fin 24,
        Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
        (Real.exp (V ⟨a.val + b.val, by omega⟩) +
         Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
        (Real.exp (V ⟨24 + a.val - b.val - 1, by omega⟩) +
         Real.exp (V ⟨24 + a.val - b.val, by omega⟩))) ≤
      ((∑ a : Fin 24, ∑ b : Fin 24,
        (ewInt a : ℤ) * (ewInt b : ℤ) *
        ((evInt ⟨a.val + b.val, by omega⟩ : ℤ) + (evInt ⟨a.val + b.val + 1, by omega⟩ : ℤ)) *
        ((evInt ⟨24 + a.val - b.val - 1, by omega⟩ : ℤ) + (evInt ⟨24 + a.val - b.val, by omega⟩ : ℤ)) : ℤ) : ℝ) /
      (10000 : ℝ) ^ 4 := by
    have hterm : ∀ a b : Fin 24,
        Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
        (Real.exp (V ⟨a.val + b.val, by omega⟩) +
         Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
        (Real.exp (V ⟨24 + a.val - b.val - 1, by omega⟩) +
         Real.exp (V ⟨24 + a.val - b.val, by omega⟩)) ≤
        ((ewInt a : ℝ) / 10000) * ((ewInt b : ℝ) / 10000) *
        ((evInt ⟨a.val + b.val, by omega⟩ : ℝ) / 10000 +
         (evInt ⟨a.val + b.val + 1, by omega⟩ : ℝ) / 10000) *
        ((evInt ⟨24 + a.val - b.val - 1, by omega⟩ : ℝ) / 10000 +
         (evInt ⟨24 + a.val - b.val, by omega⟩ : ℝ) / 10000) := by
      intro a b
      have h1 : Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) ≤
          ((ewInt a : ℝ) / 10000) * ((ewInt b : ℝ) / 10000) :=
        mul_le_mul (hEw a) (hEw b) (Real.exp_pos _).le (by positivity)
      have h2 : Real.exp (V ⟨a.val + b.val, by omega⟩) + Real.exp (V ⟨a.val + b.val + 1, by omega⟩) ≤
          (evInt ⟨a.val + b.val, by omega⟩ : ℝ) / 10000 +
          (evInt ⟨a.val + b.val + 1, by omega⟩ : ℝ) / 10000 :=
        add_le_add (hEv _) (hEv _)
      have h3 : Real.exp (V ⟨24 + a.val - b.val - 1, by omega⟩) +
          Real.exp (V ⟨24 + a.val - b.val, by omega⟩) ≤
          (evInt ⟨24 + a.val - b.val - 1, by omega⟩ : ℝ) / 10000 +
          (evInt ⟨24 + a.val - b.val, by omega⟩ : ℝ) / 10000 :=
        add_le_add (hEv _) (hEv _)
      have h12 : Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
          (Real.exp (V ⟨a.val + b.val, by omega⟩) + Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) ≤
          ((ewInt a : ℝ) / 10000) * ((ewInt b : ℝ) / 10000) *
          ((evInt ⟨a.val + b.val, by omega⟩ : ℝ) / 10000 +
           (evInt ⟨a.val + b.val + 1, by omega⟩ : ℝ) / 10000) :=
        mul_le_mul h1 h2 (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)
      exact mul_le_mul h12 h3 (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)
    calc
      (∑ a : Fin 24, ∑ b : Fin 24,
        Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
        (Real.exp (V ⟨a.val + b.val, by omega⟩) +
         Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
        (Real.exp (V ⟨24 + a.val - b.val - 1, by omega⟩) +
         Real.exp (V ⟨24 + a.val - b.val, by omega⟩)))
          ≤ ∑ a : Fin 24, ∑ b : Fin 24,
              ((ewInt a : ℝ) / 10000) * ((ewInt b : ℝ) / 10000) *
              ((evInt ⟨a.val + b.val, by omega⟩ : ℝ) / 10000 +
               (evInt ⟨a.val + b.val + 1, by omega⟩ : ℝ) / 10000) *
              ((evInt ⟨24 + a.val - b.val - 1, by omega⟩ : ℝ) / 10000 +
               (evInt ⟨24 + a.val - b.val, by omega⟩ : ℝ) / 10000) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
      _ = _ := by
            push_cast
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun b _ => by ring
  have hsumU_eq : (∑ a : Fin 24, U a) = ((∑ a : Fin 24, uInt a : ℤ) : ℝ) / 10000 := by
    dsimp [U]; push_cast; rw [Finset.sum_div]
  have hsumV_eq : (∑ c : Fin 48, V c) = ((∑ c : Fin 48, vInt c : ℤ) : ℝ) / 10000 := by
    dsimp [V]; push_cast; rw [Finset.sum_div]
  have hfinalR :
      (1941 : ℝ) * (4 * 24 * 24 * (10000 : ℝ) ^ 4) ≤
      1000 * (3 * (4 * 24 * 24 * (10000 : ℝ) ^ 4) +
        8 * 24 * (10000 : ℝ) ^ 3 *
          (((∑ a : Fin 24, uInt a : ℤ) : ℝ) + ((∑ c : Fin 48, vInt c : ℤ) : ℝ)) -
        8 * 24 * (10000 : ℝ) ^ 2 * 3679 * ((∑ c : Fin 48, (evInt c : ℤ) : ℤ) : ℝ) -
        ((∑ a : Fin 24, ∑ b : Fin 24,
          (ewInt a : ℤ) * (ewInt b : ℤ) *
          ((evInt ⟨a.val + b.val, by omega⟩ : ℤ) + (evInt ⟨a.val + b.val + 1, by omega⟩ : ℤ)) *
          ((evInt ⟨24 + a.val - b.val - 1, by omega⟩ : ℤ) + (evInt ⟨24 + a.val - b.val, by omega⟩ : ℤ)) : ℤ) : ℝ)) := by
    exact_mod_cast final_dual_int_bound
  have hdual' :
      3 + (2 / (24 : ℝ)) * (∑ a : Fin 24, U a) +
      (2 / (24 : ℝ)) * ((∑ c : Fin 48, V c) - (∑ c : Fin 48, Real.exp (V c - 1))) -
      (1 / (4 * (24 : ℝ) ^ 2)) *
        ∑ a : Fin 24, ∑ b : Fin 24,
          Real.exp (U a - 1 / 2) * Real.exp (U b - 1 / 2) *
          (Real.exp (V ⟨a.val + b.val, by omega⟩) +
           Real.exp (V ⟨a.val + b.val + 1, by omega⟩)) *
          (Real.exp (V ⟨24 + a.val - b.val - 1, by omega⟩) +
           Real.exp (V ⟨24 + a.val - b.val, by omega⟩)) ≤
      3 + ((∑ i : Fin m, ∑ j : Fin m, p i j * Real.log ((m : ℕ) * p i j)) +
        2 * ∑ k ∈ Finset.range (2 * m),
          (1 - ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = k then p i j else 0) *
          Real.log (1 - ∑ i : Fin m, ∑ j : Fin m, if i.val + j.val = k then p i j else 0)) / (m : ℕ) := by
    have hsub : (∑ c : Fin 48, (V c - Real.exp (V c - 1))) =
        (∑ c : Fin 48, V c) - (∑ c : Fin 48, Real.exp (V c - 1)) :=
      Finset.sum_sub_distrib _ _
    rw [hsub] at hdual
    have hnat : ((24 : ℕ) : ℝ) = (24 : ℝ) := by norm_num
    rw [hnat] at hdual
    linarith [hdual, hcost_cast, hcost_ref]
  linarith [hdual', hsumU_eq, hsumV_eq, hsum_Ev_le, hsum_dbl_le, hfinalR]
