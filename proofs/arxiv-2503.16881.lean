import OMAStatements.S_arxiv_2503_16881
import Mathlib

private lemma norm_add_eq_left_of_lt {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b : K} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  apply le_antisymm
  · exact le_trans (IsUltrametricDist.norm_add_le_max a b) (max_le le_rfl (le_of_lt h))
  · have h1 : ‖a‖ ≤ max ‖a + b‖ ‖-b‖ := by
      calc ‖a‖ = ‖(a + b) + (-b)‖ := by ring_nf
        _ ≤ max ‖a + b‖ ‖-b‖ := IsUltrametricDist.norm_add_le_max _ _
    rw [norm_neg] at h1
    rcases le_max_iff.mp h1 with hle | hle
    · exact hle
    · exact absurd hle (not_le_of_gt h)

private lemma norm_natCast_le_one {K : Type*} [NormedField K] [IsUltrametricDist K] (n : ℕ) :
    ‖(n : K)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ih (by simp))

private lemma norm_one_sub_prim_root {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [CharZero K] [IsUltrametricDist K] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ‖ζ - 1‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
  have hζ_norm : ‖ζ‖ = 1 := by
    have hpow : ‖ζ‖ ^ p = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
    have hnn : 0 ≤ ‖ζ‖ := norm_nonneg ζ
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖ζ‖ ^ p < 1 := pow_lt_one₀ hnn hlt hp_prime.ne_zero
      linarith
    · have : 1 < ‖ζ‖ ^ p := one_lt_pow₀ hgt hp_prime.ne_zero
      linarith
  have hle_same : ∀ a : ℕ, ‖ζ ^ a - 1‖ ≤ ‖ζ - 1‖ := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      have : ζ ^ (a + 1) - 1 = ζ * (ζ ^ a - 1) + (ζ - 1) := by ring
      rw [this]
      refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ le_rfl)
      rw [norm_mul, hζ_norm, one_mul]
      exact ih
  have hnorm_eq : ∀ k : ℕ, 1 ≤ k → k < p → ‖1 - ζ ^ k‖ = ‖ζ - 1‖ := by
    intro k hk1 hkp
    have hm_ex : ∃ m : ℕ, k * m % p = 1 := by
      refine ⟨((k : ZMod p)⁻¹).val, ?_⟩
      have hk0 : (k : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
      have h1 : ((k * ((k : ZMod p)⁻¹).val : ℕ) : ZMod p) = 1 := by
        push_cast
        have hv : (((k : ZMod p)⁻¹).val : ZMod p) = (k : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
        rw [hv, mul_inv_cancel₀ hk0]
      have hv := congrArg ZMod.val h1
      have : Fact (1 < p) := ⟨hp_prime.one_lt⟩
      rw [ZMod.val_natCast, ZMod.val_one] at hv
      exact hv
    obtain ⟨m, hm⟩ := hm_ex
    have h1 : ‖1 - ζ ^ k‖ = ‖ζ ^ k - 1‖ := by rw [← norm_neg]; ring_nf
    rw [h1]
    refine le_antisymm (hle_same k) ?_
    have hzk : (ζ ^ k) ^ m = ζ := by
      rw [← pow_mul, ← Nat.div_add_mod (k * m) p, pow_add, pow_mul, hζ.pow_eq_one,
        one_pow, one_mul, hm, pow_one]
    have hstep : ∀ t : ℕ, ‖(ζ ^ k) ^ t - 1‖ ≤ ‖ζ ^ k - 1‖ := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        have : (ζ ^ k) ^ (t + 1) - 1 = ζ ^ k * ((ζ ^ k) ^ t - 1) + (ζ ^ k - 1) := by ring
        rw [this]
        refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ le_rfl)
        rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]
        exact iht
    simpa [hzk] using hstep m
  have hprod_eq : ∏ k ∈ Finset.Ico 1 p, (1 - ζ ^ k) = (p : K) := by
    have hpoly : Polynomial.eval (1 : K) (∏ k ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C (ζ ^ k))) =
        (p : K) := by
      have hgeom : (∑ j ∈ Finset.range p, (Polynomial.X : Polynomial K) ^ j) =
          ∏ k ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
        have hfac : (Polynomial.X : Polynomial K) ^ p - 1 =
            ∏ k ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
          have hmon1 : ((Polynomial.X : Polynomial K) ^ p - 1).Monic :=
            Polynomial.monic_X_pow_sub_C 1 hp_prime.ne_zero
          have hmon2 : (∏ k ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ k))).Monic :=
            Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
          have hdvd : (∏ k ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ k))) ∣
              (Polynomial.X : Polynomial K) ^ p - 1 := by
            have hcop : Set.Pairwise (Finset.range p : Set ℕ) fun i j =>
                IsCoprime (Polynomial.X - Polynomial.C (ζ ^ i))
                  (Polynomial.X - Polynomial.C (ζ ^ j)) := by
              intro i hi j hj hij
              have hne : ζ ^ i ≠ ζ ^ j := fun heq =>
                hij (hζ.pow_inj (Finset.mem_range.mp (Finset.mem_coe.mp hi)) (Finset.mem_range.mp (Finset.mem_coe.mp hj)) heq)
              refine ⟨Polynomial.C ((ζ ^ j - ζ ^ i)⁻¹), -Polynomial.C ((ζ ^ j - ζ ^ i)⁻¹), ?_⟩
              have hsub : ζ ^ j - ζ ^ i ≠ 0 := sub_ne_zero.mpr hne.symm
              calc Polynomial.C (ζ ^ j - ζ ^ i)⁻¹ * (Polynomial.X - Polynomial.C (ζ ^ i)) +
                    -Polynomial.C (ζ ^ j - ζ ^ i)⁻¹ * (Polynomial.X - Polynomial.C (ζ ^ j))
                  = Polynomial.C ((ζ ^ j - ζ ^ i)⁻¹ * (ζ ^ j - ζ ^ i)) := by
                    simp only [map_mul, map_sub]; ring
                _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]
            refine Finset.prod_dvd_of_coprime hcop fun k _ => ?_
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
            simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_one]
            rw [← pow_mul, mul_comm k p, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
          obtain ⟨q, hq⟩ := hdvd
          have hq_ne : q ≠ 0 := fun h0 => hmon1.ne_zero (by simp [hq, h0])
          have hdeg2 : (∏ k ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ k))).natDegree = p := by
            rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C _)]
            simp_rw [Polynomial.natDegree_X_sub_C]; simp
          have hdeg1 : ((Polynomial.X : Polynomial K) ^ p - 1).natDegree = p := by
            rw [show (1 : Polynomial K) = Polynomial.C 1 from rfl,
              Polynomial.natDegree_X_pow_sub_C]
          have hq_deg : q.natDegree = 0 := by
            have := congrArg Polynomial.natDegree hq
            rw [Polynomial.natDegree_mul hmon2.ne_zero hq_ne, hdeg1, hdeg2] at this
            omega
          have hq_mon : q.Monic := by
            have hl := congrArg Polynomial.leadingCoeff hq
            rw [hmon1.leadingCoeff, Polynomial.leadingCoeff_mul, hmon2.leadingCoeff, one_mul] at hl
            exact hl.symm
          have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq_deg
          rw [hq, hq1, mul_one]
        have hsplit : (Polynomial.X : Polynomial K) ^ p - 1 =
            (Polynomial.X - 1) * ∑ j ∈ Finset.range p, Polynomial.X ^ j := by
          simpa [mul_comm] using (geom_sum_mul (Polynomial.X : Polynomial K) p).symm
        have hsplit2 : ∏ k ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ k)) =
            (Polynomial.X - 1) * ∏ k ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
          rw [show Finset.range p = insert 0 (Finset.Ico 1 p) by
            ext x; simp [Finset.mem_range, Finset.mem_Ico]; have := hp_prime.pos; omega]
          rw [Finset.prod_insert (by simp)]
          simp
        rw [hsplit, hsplit2] at hfac
        exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : K)) hfac
      rw [← hgeom, Polynomial.eval_finsetSum]
      simp
    simpa [Polynomial.eval_prod] using hpoly
  have hnorm_pow : ‖ζ - 1‖ ^ (p - 1) = (p : ℝ)⁻¹ := by
    have := congrArg norm hprod_eq
    rw [hp, norm_prod] at this
    have heq_prod : ∏ k ∈ Finset.Ico 1 p, ‖1 - ζ ^ k‖ =
        ∏ _k ∈ Finset.Ico 1 p, ‖ζ - 1‖ :=
      Finset.prod_congr rfl fun k hk => hnorm_eq k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
    rw [heq_prod, Finset.prod_const, Nat.card_Ico] at this
    exact this
  have hnn : 0 ≤ ‖ζ - 1‖ := norm_nonneg _
  have hrhs_nn : 0 ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := Real.rpow_nonneg (le_of_lt hp_pos) _
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpm1_ne : p - 1 ≠ 0 := by have := hp_prime.two_le; omega
  have hrhs_pow : ((p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))) ^ (p - 1) = (p : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hcast, show -(1 / ((p : ℝ) - 1)) * ((p : ℝ) - 1) = -1 by field_simp,
      Real.rpow_neg_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := pow_lt_pow_left₀ hlt hnn hpm1_ne; linarith
  · have := pow_lt_pow_left₀ hgt hrhs_nn hpm1_ne; linarith

private lemma norm_pow_rpow_helper {p : ℕ} (hp : (0 : ℝ) < p) (a : ℝ) (n : ℕ) :
    ((p : ℝ) ^ a) ^ n = (p : ℝ) ^ (a * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_16881.main := by
  intro p _ K _ _ _ hp ζ π γ hζ hπ_cong hγ_cong hπ_eq hγ_eq
  have hp_prime : p.Prime := Fact.out
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpm1_ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hpm1_pos
  have hu : ‖ζ - 1‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := norm_one_sub_prim_root hp hζ
  have hu_pos : 0 < ‖ζ - 1‖ := by rw [hu]; exact Real.rpow_pos_of_pos hp_pos _
  have hu_lt1 : ‖ζ - 1‖ < 1 := by
    rw [hu]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (neg_neg_of_pos (div_pos one_pos hpm1_pos))
  have hu_sq_lt : ‖ζ - 1‖ ^ 2 < ‖ζ - 1‖ := by
    rw [sq]; nlinarith
  have hπ_norm : ‖π‖ = ‖ζ - 1‖ := by
    have : π = (ζ - 1) + (π - (ζ - 1)) := by ring
    rw [this]
    exact norm_add_eq_left_of_lt (lt_of_le_of_lt hπ_cong hu_sq_lt)
  have hγ_norm : ‖γ‖ = ‖ζ - 1‖ := by
    have : γ = (ζ - 1) + (γ - (ζ - 1)) := by ring
    rw [this]
    exact norm_add_eq_left_of_lt (lt_of_le_of_lt hγ_cong hu_sq_lt)
  have hπ_ne : π ≠ 0 := norm_pos_iff.mp (hπ_norm ▸ hu_pos)
  have hγ_ne : γ ≠ 0 := norm_pos_iff.mp (hγ_norm ▸ hu_pos)
  have hp_ne : (p : K) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
  -- Norm of each term γ^(p^i) / p^i
  let a : ℕ → K := fun i => γ ^ (p ^ i) / (p : K) ^ i
  have ha_norm : ∀ i : ℕ, ‖a i‖ = (p : ℝ) ^ ((i : ℝ) - (p : ℝ) ^ i / ((p : ℝ) - 1)) := by
    intro i
    simp only [a, norm_div, norm_pow, hγ_norm, hu, hp]
    rw [norm_pow_rpow_helper hp_pos, Nat.cast_pow,
      show -(1 / ((p : ℝ) - 1)) * (p : ℝ) ^ i = -((p : ℝ) ^ i / ((p : ℝ) - 1)) by ring,
      inv_pow, ← Real.rpow_natCast (p : ℝ) i, ← Real.rpow_neg (le_of_lt hp_pos),
      div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hp_pos), neg_neg,
      ← Real.rpow_add hp_pos]
    congr 1; ring
  -- For all i ≥ 3, ‖a i‖ ≤ p^(-3) * ‖a 2‖
  have ha_ge3 : ∀ i : ℕ, 3 ≤ i → ‖a i‖ ≤ (p : ℝ) ^ (-3 : ℝ) * ‖a 2‖ := by
    intro i hi
    rw [ha_norm i, ha_norm 2, ← Real.rpow_add hp_pos]
    refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) ?_
    have hexp : ∀ k : ℕ, 2 ≤ k →
        ((k + 1 : ℕ) : ℝ) - (p : ℝ) ^ (k + 1) / ((p : ℝ) - 1) ≤
        ((k : ℝ) - (p : ℝ) ^ k / ((p : ℝ) - 1)) - 3 := by
      intro k hk
      have hdiff : ((k + 1 : ℕ) : ℝ) - (p : ℝ) ^ (k + 1) / ((p : ℝ) - 1) -
          ((k : ℝ) - (p : ℝ) ^ k / ((p : ℝ) - 1)) = 1 - (p : ℝ) ^ k := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        field_simp
        ring
      have hpk : (4 : ℝ) ≤ (p : ℝ) ^ k := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (p : ℝ) ^ 2 := by
            have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
            exact pow_le_pow_left₀ (by norm_num) hp2r 2
          _ ≤ (p : ℝ) ^ k := pow_le_pow_right₀ (le_of_lt hp_gt1) hk
      linarith
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases hi2 : i = 2
      · subst hi2
        have hstep := hexp 2 (le_refl 2)
        simp only [Nat.cast_ofNat] at hstep
        linarith
      · have hprev := ih (by omega)
        have hstep := hexp i (by omega)
        linarith
  -- Tail sum S = ∑' j, a (j + 3) satisfies ‖S‖ ≤ p^(-3) * ‖a 2‖ < ‖a 2‖
  have hshift2 : HasSum (fun j : ℕ => a (j + 2)) (-(a 0 + a 1)) := by
    have h := (hasSum_nat_add_iff' (f := a) 2).mpr hγ_eq
    have heq : (0 : K) - ∑ i ∈ Finset.range 2, a i = -(a 0 + a 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; ring
    rwa [heq] at h
  have hshift3 : HasSum (fun j : ℕ => a (j + 3)) (-(a 0 + a 1) - a 2) := by
    have h := (hasSum_nat_add_iff' (f := fun j => a (j + 2)) 1).mpr hshift2
    have heq : (-(a 0 + a 1)) - ∑ i ∈ Finset.range 1, a (i + 2) = -(a 0 + a 1) - a 2 := by
      rw [Finset.sum_range_one]
    rw [heq] at h
    simpa only [add_assoc] using h
  let S : K := -(a 0 + a 1) - a 2
  have hS_le : ‖S‖ ≤ (p : ℝ) ^ (-3 : ℝ) * ‖a 2‖ := by
    have hpartial : ∀ N : ℕ,
        ‖∑ j ∈ Finset.range N, a (j + 3)‖ ≤ (p : ℝ) ^ (-3 : ℝ) * ‖a 2‖ := by
      intro N
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
        exact mul_nonneg (Real.rpow_nonneg (le_of_lt hp_pos) _) (norm_nonneg _)
      | succ N ih =>
        rw [Finset.sum_range_succ]
        exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
          (max_le ih (ha_ge3 (N + 3) (by omega)))
    have htend : Filter.Tendsto (fun N : ℕ => ‖∑ j ∈ Finset.range N, a (j + 3)‖)
        Filter.atTop (nhds ‖S‖) :=
      (hshift3.tendsto_sum_nat).norm
    exact le_of_tendsto htend (Filter.Eventually.of_forall hpartial)
  have ha2_pos : 0 < ‖a 2‖ := by rw [ha_norm 2]; exact Real.rpow_pos_of_pos hp_pos _
  have hS_lt : ‖S‖ < ‖a 2‖ := by
    calc ‖S‖ ≤ (p : ℝ) ^ (-3 : ℝ) * ‖a 2‖ := hS_le
      _ < 1 * ‖a 2‖ := by
          refine mul_lt_mul_of_pos_right ?_ ha2_pos
          exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by norm_num)
      _ = ‖a 2‖ := one_mul _
  have ha01_norm : ‖a 0 + a 1‖ = ‖a 2‖ := by
    have heq : -(a 0 + a 1) = a 2 + S := by simp [S]
    rw [← norm_neg, heq]
    exact norm_add_eq_left_of_lt hS_lt
  -- Compute ‖1 - δ^(p-1)‖ = p^(-(p-1))
  let δ : K := γ / π
  have hπp : π ^ (p - 1) = -(p : K) := by
    have h1 : π * (1 + π ^ (p - 1) / (p : K)) = 0 := by
      rw [mul_add, mul_one, ← mul_div_assoc, ← pow_succ', show p - 1 + 1 = p by omega]
      exact hπ_eq
    have h2 : 1 + π ^ (p - 1) / (p : K) = 0 := (mul_eq_zero.mp h1).resolve_left hπ_ne
    have h3 : π ^ (p - 1) / (p : K) = -1 := eq_neg_of_add_eq_zero_right h2
    calc π ^ (p - 1) = (π ^ (p - 1) / (p : K)) * (p : K) := by field_simp
      _ = -1 * (p : K) := by rw [h3]
      _ = -(p : K) := by ring
  have h1d_eq : 1 - δ ^ (p - 1) = γ⁻¹ * (a 0 + a 1) := by
    simp only [δ, div_pow, hπp, a, pow_zero, pow_one, div_one]
    field_simp
    rw [sub_neg_eq_add, add_mul, ← pow_succ, show p - 1 + 1 = p by omega]
  have h1d_norm : ‖1 - δ ^ (p - 1)‖ = (p : ℝ) ^ (-((p : ℝ) - 1)) := by
    rw [h1d_eq, norm_mul, norm_inv, ha01_norm, hγ_norm, hu, ha_norm 2,
      ← Real.rpow_neg (le_of_lt hp_pos), neg_neg, ← Real.rpow_add hp_pos]
    congr 1
    rw [Nat.cast_ofNat]
    field_simp
    ring
  -- Show ‖1 - δ‖ = p^(-(p-1))
  have h1d_single : ‖1 - δ‖ = (p : ℝ) ^ (-((p : ℝ) - 1)) := by
    by_cases hp2 : p = 2
    · subst hp2; simpa using h1d_norm
    · have hfac : 1 - δ ^ (p - 1) = (1 - δ) * ∑ k ∈ Finset.range (p - 1), δ ^ k := by
        have := geom_sum_mul δ (p - 1)
        rw [mul_comm, show 1 - δ = -(δ - 1) by ring, mul_neg, this, neg_sub]
      have hδ_norm : ‖δ‖ = 1 := by simp [δ, norm_div, hγ_norm, hπ_norm, ne_of_gt hu_pos]
      have hγπ_lt : ‖γ - π‖ ≤ ‖ζ - 1‖ ^ 2 := by
        have : γ - π = (γ - (ζ - 1)) + (-(π - (ζ - 1))) := by ring
        rw [this]
        exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
          (max_le hγ_cong (by rwa [norm_neg]))
      have hδ1_lt1 : ‖δ - 1‖ < 1 := by
        have : δ - 1 = (γ - π) / π := by simp only [δ]; field_simp
        rw [this, norm_div, hπ_norm]
        calc ‖γ - π‖ / ‖ζ - 1‖ ≤ ‖ζ - 1‖ ^ 2 / ‖ζ - 1‖ :=
              div_le_div_of_nonneg_right hγπ_lt (le_of_lt hu_pos)
          _ = ‖ζ - 1‖ := by field_simp
          _ < 1 := hu_lt1
      have hδk : ∀ k : ℕ, ‖δ ^ k - 1‖ ≤ ‖δ - 1‖ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have : δ ^ (k + 1) - 1 = δ * (δ ^ k - 1) + (δ - 1) := by ring
          rw [this]
          refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ le_rfl)
          rw [norm_mul, hδ_norm, one_mul]
          exact ih
      have hsum_close : ‖(∑ k ∈ Finset.range (p - 1), δ ^ k) - ((p - 1 : ℕ) : K)‖ < 1 := by
        have : (∑ k ∈ Finset.range (p - 1), δ ^ k) - ((p - 1 : ℕ) : K) =
            ∑ k ∈ Finset.range (p - 1), (δ ^ k - 1) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [this]
        have hsum_le : ∀ n : ℕ, ‖∑ k ∈ Finset.range n, (δ ^ k - 1)‖ ≤ ‖δ - 1‖ := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ]
            exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ih (hδk n))
        exact lt_of_le_of_lt (hsum_le (p - 1)) hδ1_lt1
      have hsum_norm : ‖∑ k ∈ Finset.range (p - 1), δ ^ k‖ = 1 := by
        have hdecomp : ∑ k ∈ Finset.range (p - 1), δ ^ k =
            (-1 : K) + ((∑ k ∈ Finset.range (p - 1), δ ^ k) - ((p - 1 : ℕ) : K) + (p : K)) := by
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          ring
        rw [hdecomp]
        have hsmall : ‖(∑ k ∈ Finset.range (p - 1), δ ^ k) - ((p - 1 : ℕ) : K) + (p : K)‖ < ‖(-1 : K)‖ := by
          rw [norm_neg, norm_one]
          refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hsum_close ?_)
          rw [hp]
          exact inv_lt_one_of_one_lt₀ hp_gt1
        rw [norm_add_eq_left_of_lt hsmall, norm_neg, norm_one]
      rw [hfac, norm_mul, hsum_norm, mul_one] at h1d_norm
      exact h1d_norm
  have hγπ_eq : γ - π = -(π * (1 - δ)) := by simp only [δ]; field_simp; ring
  rw [hγπ_eq, norm_neg, norm_mul, hπ_norm, hu, h1d_single, ← Real.rpow_add hp_pos]
  congr 1; ring
