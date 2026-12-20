import OMAStatements.S_arxiv_2210_00027

-- Reduction R1 of arxiv-2210.00027: The l^p norm of the Riesz-Titchmarsh discrete Hilbert
-- transform.
-- Unconditionally proves via exact reversal-adjoint symmetry and finite Holder duality that
-- the admissible norm constants and the Pichorides-Cole constant are invariant under Holder
-- conjugation p <-> p / (p - 1), reducing the conjecture for all 1 < p < infty to 2 <= p.
-- Splits 2 <= p into:
--   H1: the exact l^2 case p = 2 (where the transform is an isometry of norm 1),
--   H2: the remaining range 2 < p.
-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2210_00027_R1

/-- Trigonometric duality of the Pichorides-Cole constant under Holder conjugation. -/
theorem hilbertNorm_conj (p : ℝ) (hp : 1 < p) :
    OMA.S_arxiv_2210_00027.hilbertNorm p =
      OMA.S_arxiv_2210_00027.hilbertNorm (p / (p - 1)) := by
  set q : ℝ := p / (p - 1)
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hangle : Real.pi / (2 * q) = Real.pi / 2 - Real.pi / (2 * p) := by
    dsimp only [q]
    field_simp
  have htan : Real.tan (Real.pi / (2 * q)) = (Real.tan (Real.pi / (2 * p)))⁻¹ := by
    rw [hangle, Real.tan_pi_div_two_sub]
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · have hq2 : 2 < q := by
      dsimp only [q]
      rw [lt_div_iff₀ hp1]
      linarith
    simp only [OMA.S_arxiv_2210_00027.hilbertNorm, hp2.le, not_le.mpr hq2, ↓reduceIte, htan,
      one_div, inv_inv]
  · have hq2 : q = 2 := by
      dsimp only [q]
      norm_num
    rw [hq2]
  · have hq2 : q ≤ 2 := by
      dsimp only [q]
      rw [div_le_iff₀ hp1]
      linarith
    simp only [OMA.S_arxiv_2210_00027.hilbertNorm, not_le.mpr hp2, hq2, ↓reduceIte, htan, one_div]

/-- Exact reversal-adjoint identity for the Riesz-Titchmarsh transform on finitely supported
sequences. -/
theorem sum_mul_R_eq (a b : ℤ →₀ ℝ) :
    ∑ n ∈ b.support, b n * OMA.S_arxiv_2210_00027.R a n =
      ∑ j ∈ a.support, a j * OMA.S_arxiv_2210_00027.R (b.mapDomain Neg.neg) (-j) := by
  have hRrev : ∀ j : ℤ,
      OMA.S_arxiv_2210_00027.R (b.mapDomain Neg.neg) (-j) =
        1 / Real.pi * ∑ n ∈ b.support, b n / (((n : ℝ) - (j : ℝ)) + 1 / 2) := by
    intro j
    unfold OMA.S_arxiv_2210_00027.R
    congr 1
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => add_div _ _ _)]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    ring
  calc ∑ n ∈ b.support, b n * OMA.S_arxiv_2210_00027.R a n
      = ∑ n ∈ b.support, ∑ j ∈ a.support,
          (1 / Real.pi) * (b n * a j) / (((n : ℝ) - (j : ℝ)) + 1 / 2) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold OMA.S_arxiv_2210_00027.R
        rw [Finsupp.sum, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ j ∈ a.support, ∑ n ∈ b.support,
          (1 / Real.pi) * (b n * a j) / (((n : ℝ) - (j : ℝ)) + 1 / 2) := Finset.sum_comm
    _ = ∑ j ∈ a.support, a j * OMA.S_arxiv_2210_00027.R (b.mapDomain Neg.neg) (-j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hRrev j, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring

private lemma mapDomain_neg_sum_abs_rpow (a : ℤ →₀ ℝ) {p : ℝ} :
    (a.mapDomain Neg.neg).sum (fun _ x => |x| ^ p) = a.sum (fun _ x => |x| ^ p) := by
  exact Finsupp.sum_mapDomain_index_inj neg_injective

/-- For `p > 1`, the shifted inverse kernel `|m + 1/2| ^ (-p)` is summable over `ℤ`. -/
theorem summable_inv_add_half_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun m : ℤ => (|((m : ℝ) + 1 / 2)|⁻¹) ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  have hnat : Summable (fun k : ℕ => (|((k : ℝ) + 1 / 2)|⁻¹) ^ p) := by
    have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
    have h2 : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
      (summable_nat_add_iff 1).mpr h1
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (h2.mul_left ((2 : ℝ) ^ p))
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlow : ((k + 1 : ℕ) : ℝ) / 2 ≤ |(k : ℝ) + 1 / 2| := by
      rw [abs_of_nonneg (by positivity)]
      push_cast
      linarith
    have hinv : |(k : ℝ) + 1 / 2|⁻¹ ≤ 2 * ((k + 1 : ℕ) : ℝ)⁻¹ := by
      have hhalf : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / 2 := by positivity
      calc |(k : ℝ) + 1 / 2|⁻¹ ≤ (((k + 1 : ℕ) : ℝ) / 2)⁻¹ :=
            inv_anti₀ hhalf hlow
        _ = 2 * ((k + 1 : ℕ) : ℝ)⁻¹ := by field_simp
    calc (|(k : ℝ) + 1 / 2|⁻¹) ^ p ≤ (2 * ((k + 1 : ℕ) : ℝ)⁻¹) ^ p :=
          Real.rpow_le_rpow (by positivity) hinv hp0
      _ = (2 : ℝ) ^ p * (((k + 1 : ℕ) : ℝ) ^ p)⁻¹ := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hk1.le]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  rw [← summable_nat_add_iff 1]
  refine hnat.congr fun k => ?_
  have heq : -(((k + 1 : ℕ) : ℤ) : ℝ) + 1 / 2 = -((k : ℝ) + 1 / 2) := by
    push_cast
    ring
  rw [Int.cast_neg, heq, abs_neg]

/-- For every `p > 1` and finitely supported `a : ℤ →₀ ℝ`, `|R a n| ^ p` is summable over `ℤ`. -/
theorem summable_R_rpow (a : ℤ →₀ ℝ) {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℤ => |OMA.S_arxiv_2210_00027.R a n| ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  by_cases hS : a.support.Nonempty
  · have hterm : ∀ j : ℤ,
        Summable (fun n : ℤ =>
          ((1 / Real.pi) * (a.support.card : ℝ)) ^ p *
            (|a j| ^ p * (|((n : ℝ) - (j : ℝ) + 1 / 2)|⁻¹) ^ p)) := by
      intro j
      have hshift : Summable (fun n : ℤ => (|((n : ℝ) - (j : ℝ) + 1 / 2)|⁻¹) ^ p) := by
        have h0 := (Equiv.subRight j).summable_iff.mpr (summable_inv_add_half_rpow hp)
        convert h0 using 1
        ext n
        simp [Int.cast_sub]
      exact (hshift.mul_left (|a j| ^ p)).mul_left (((1 / Real.pi) * (a.support.card : ℝ)) ^ p)
    have hdom : Summable (fun n : ℤ =>
        ∑ j ∈ a.support,
          ((1 / Real.pi) * (a.support.card : ℝ)) ^ p *
            (|a j| ^ p * (|((n : ℝ) - (j : ℝ) + 1 / 2)|⁻¹) ^ p)) :=
      summable_sum (fun j _ => hterm j)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
    let u : ℤ → ℝ := fun j => |a j| * |((n : ℝ) - (j : ℝ) + 1 / 2)|⁻¹
    obtain ⟨j₀, hj₀, hmax⟩ := a.support.exists_max_image u hS
    have hpi : 0 ≤ 1 / Real.pi := by positivity
    have hRle : |OMA.S_arxiv_2210_00027.R a n| ≤
        ((1 / Real.pi) * (a.support.card : ℝ)) * u j₀ := by
      unfold OMA.S_arxiv_2210_00027.R
      rw [abs_mul, abs_of_nonneg hpi, Finsupp.sum]
      have hsum : |∑ j ∈ a.support, a j / (((n : ℝ) - (j : ℝ)) + 1 / 2)| ≤
          (a.support.card : ℝ) * u j₀ := by
        calc |∑ j ∈ a.support, a j / (((n : ℝ) - (j : ℝ)) + 1 / 2)|
            ≤ ∑ j ∈ a.support, |a j / (((n : ℝ) - (j : ℝ)) + 1 / 2)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ a.support, u j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [u, div_eq_mul_inv]
          _ ≤ ∑ _ ∈ a.support, u j₀ := Finset.sum_le_sum fun j hj => hmax j hj
          _ = (a.support.card : ℝ) * u j₀ := by simp
      calc 1 / Real.pi * |∑ j ∈ a.support, a j / (((n : ℝ) - (j : ℝ)) + 1 / 2)|
          ≤ 1 / Real.pi * ((a.support.card : ℝ) * u j₀) :=
            mul_le_mul_of_nonneg_left hsum hpi
        _ = ((1 / Real.pi) * (a.support.card : ℝ)) * u j₀ := by ring
    have hu_nonneg : 0 ≤ u j₀ := by positivity
    calc |OMA.S_arxiv_2210_00027.R a n| ^ p
        ≤ (((1 / Real.pi) * (a.support.card : ℝ)) * u j₀) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) hRle hp0
      _ = ((1 / Real.pi) * (a.support.card : ℝ)) ^ p * (u j₀) ^ p :=
          Real.mul_rpow (by positivity) hu_nonneg
      _ = ((1 / Real.pi) * (a.support.card : ℝ)) ^ p *
            (|a j₀| ^ p * (|((n : ℝ) - (j₀ : ℝ) + 1 / 2)|⁻¹) ^ p) := by
          dsimp only [u]
          rw [Real.mul_rpow (abs_nonneg _) (by positivity)]
      _ ≤ ∑ j ∈ a.support,
            ((1 / Real.pi) * (a.support.card : ℝ)) ^ p *
              (|a j| ^ p * (|((n : ℝ) - (j : ℝ) + 1 / 2)|⁻¹) ^ p) :=
          Finset.single_le_sum
            (f := fun j =>
              ((1 / Real.pi) * (a.support.card : ℝ)) ^ p *
                (|a j| ^ p * (|((n : ℝ) - (j : ℝ) + 1 / 2)|⁻¹) ^ p))
            (fun j _ => by positivity) hj₀
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hzero : (fun n : ℤ => |OMA.S_arxiv_2210_00027.R a n| ^ p) = 0 := by
      ext n
      unfold OMA.S_arxiv_2210_00027.R
      rw [Finsupp.sum, hS]
      simp [Real.zero_rpow hp_pos.ne']
    rw [hzero]
    exact summable_zero

private lemma boundConstants_conj_subset {p C : ℝ} (hp : 1 < p)
    (hC : C ∈ OMA.S_arxiv_2210_00027.boundConstants p) :
    C ∈ OMA.S_arxiv_2210_00027.boundConstants (p / (p - 1)) := by
  set q : ℝ := p / (p - 1)
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hq : 1 < q := by
    dsimp only [q]
    rw [one_lt_div hp1]
    linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hpq_conj : q.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩
    dsimp only [q]
    field_simp
    ring
  have hqp_eq : (q - 1) * p = q := by
    dsimp only [q]
    field_simp
    ring
  rcases hC with ⟨hC0, hC_bound⟩
  refine ⟨hC0, fun b => ?_⟩
  have hsum_b : Summable (fun n : ℤ => |OMA.S_arxiv_2210_00027.R b n| ^ q) :=
    summable_R_rpow b hq
  refine ⟨hsum_b, ?_⟩
  refine le_of_tendsto hsum_b.hasSum (Filter.Eventually.of_forall fun F => ?_)
  set S : ℝ := ∑ n ∈ F, |OMA.S_arxiv_2210_00027.R b n| ^ q
  set B : ℝ := b.sum (fun _ x => |x| ^ q)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ => by positivity
  have hB0 : 0 ≤ B := Finsupp.sum_nonneg fun _ _ => by positivity
  by_cases hSzero : S = 0
  · rw [hSzero]
    positivity
  have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSzero)
  let afun : ℤ → ℝ := fun n =>
    if n ∈ F then
      (if 0 ≤ OMA.S_arxiv_2210_00027.R b n then (1 : ℝ) else -1) *
        |OMA.S_arxiv_2210_00027.R b n| ^ (q - 1)
    else 0
  let a : ℤ →₀ ℝ := Finsupp.onFinset F afun (fun n hn => by
    by_contra hnot
    exact hn (by simp [afun, hnot]))
  have ha_apply : ∀ n : ℤ, a n = afun n := fun _ => rfl
  have ha_supp : a.support ⊆ F := Finsupp.support_onFinset_subset
  have ha_mul : ∀ n ∈ F, a n * OMA.S_arxiv_2210_00027.R b n =
      |OMA.S_arxiv_2210_00027.R b n| ^ q := by
    intro n hn
    rw [ha_apply]
    simp only [afun, hn, ↓reduceIte]
    by_cases hsign : 0 ≤ OMA.S_arxiv_2210_00027.R b n
    · simp only [hsign, ↓reduceIte, one_mul]
      by_cases h0 : OMA.S_arxiv_2210_00027.R b n = 0
      · simp [h0, Real.zero_rpow hq1.ne', Real.zero_rpow hq0.ne']
      · have hpos : 0 < |OMA.S_arxiv_2210_00027.R b n| := abs_pos.mpr h0
        calc |OMA.S_arxiv_2210_00027.R b n| ^ (q - 1) * OMA.S_arxiv_2210_00027.R b n
            = |OMA.S_arxiv_2210_00027.R b n| ^ (q - 1) * |OMA.S_arxiv_2210_00027.R b n| := by
              rw [abs_of_nonneg hsign]
          _ = |OMA.S_arxiv_2210_00027.R b n| ^ (q - 1) *
                |OMA.S_arxiv_2210_00027.R b n| ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = |OMA.S_arxiv_2210_00027.R b n| ^ q := by
              rw [← Real.rpow_add hpos]
              ring_nf
    · simp only [hsign, ↓reduceIte]
      have hneg : OMA.S_arxiv_2210_00027.R b n < 0 := lt_of_not_ge hsign
      have hpos : 0 < |OMA.S_arxiv_2210_00027.R b n| := abs_pos.mpr hneg.ne
      calc (-1 * |OMA.S_arxiv_2210_00027.R b n| ^ (q - 1)) * OMA.S_arxiv_2210_00027.R b n
          = |OMA.S_arxiv_2210_00027.R b n| ^ (q - 1) * (-OMA.S_arxiv_2210_00027.R b n) := by ring
        _ = |OMA.S_arxiv_2210_00027.R b n| ^ (q - 1) * |OMA.S_arxiv_2210_00027.R b n| := by
            rw [← abs_of_neg hneg]
        _ = |OMA.S_arxiv_2210_00027.R b n| ^ (q - 1) *
              |OMA.S_arxiv_2210_00027.R b n| ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = |OMA.S_arxiv_2210_00027.R b n| ^ q := by
            rw [← Real.rpow_add hpos]
            ring_nf
  have ha_abs_p : ∀ n ∈ F, |a n| ^ p = |OMA.S_arxiv_2210_00027.R b n| ^ q := by
    intro n hn
    rw [ha_apply]
    simp only [afun, hn, ↓reduceIte, abs_mul]
    have hsign_abs : |(if 0 ≤ OMA.S_arxiv_2210_00027.R b n then (1 : ℝ) else -1)| = 1 := by
      split_ifs <;> norm_num
    rw [hsign_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), hqp_eq]
  have hS_eq : S = ∑ n ∈ a.support, a n * OMA.S_arxiv_2210_00027.R b n := by
    symm
    calc ∑ n ∈ a.support, a n * OMA.S_arxiv_2210_00027.R b n
        = ∑ n ∈ F, a n * OMA.S_arxiv_2210_00027.R b n := by
          refine Finset.sum_subset ha_supp fun n _ hn => ?_
          rw [Finsupp.notMem_support_iff.mp hn, zero_mul]
      _ = ∑ n ∈ F, |OMA.S_arxiv_2210_00027.R b n| ^ q :=
          Finset.sum_congr rfl ha_mul
  have ha_norm : a.sum (fun _ x => |x| ^ p) = S := by
    rw [Finsupp.sum]
    calc ∑ n ∈ a.support, |a n| ^ p
        = ∑ n ∈ F, |a n| ^ p := by
          refine Finset.sum_subset ha_supp fun n _ hn => ?_
          rw [Finsupp.notMem_support_iff.mp hn, abs_zero, Real.zero_rpow hp0.ne']
      _ = ∑ n ∈ F, |OMA.S_arxiv_2210_00027.R b n| ^ q :=
          Finset.sum_congr rfl ha_abs_p
  set a_rev : ℤ →₀ ℝ := a.mapDomain Neg.neg
  have hS_adj : S = ∑ j ∈ b.support, b j * OMA.S_arxiv_2210_00027.R a_rev (-j) := by
    rw [hS_eq]
    exact sum_mul_R_eq b a
  have hHolder : S ≤ B ^ (1 / q) *
      (∑ j ∈ b.support, |OMA.S_arxiv_2210_00027.R a_rev (-j)| ^ p) ^ (1 / p) := by
    rw [hS_adj]
    simpa only [B, Finsupp.sum] using
      Real.inner_le_Lp_mul_Lq b.support (fun j => b j)
        (fun j => OMA.S_arxiv_2210_00027.R a_rev (-j)) hpq_conj
  have hR_rev_bound :
      ∑ j ∈ b.support, |OMA.S_arxiv_2210_00027.R a_rev (-j)| ^ p ≤ C ^ p * S := by
    have hbound := hC_bound a_rev
    have himg : ∑ j ∈ b.support, |OMA.S_arxiv_2210_00027.R a_rev (-j)| ^ p =
        ∑ k ∈ b.support.image Neg.neg, |OMA.S_arxiv_2210_00027.R a_rev k| ^ p := by
      symm
      exact Finset.sum_image (fun x _ y _ hxy => neg_injective hxy)
    calc ∑ j ∈ b.support, |OMA.S_arxiv_2210_00027.R a_rev (-j)| ^ p
        = ∑ k ∈ b.support.image Neg.neg, |OMA.S_arxiv_2210_00027.R a_rev k| ^ p := himg
      _ ≤ ∑' k : ℤ, |OMA.S_arxiv_2210_00027.R a_rev k| ^ p :=
          hbound.1.sum_le_tsum (b.support.image Neg.neg) (fun _ _ => by positivity)
      _ ≤ C ^ p * a_rev.sum (fun _ x => |x| ^ p) := hbound.2
      _ = C ^ p * S := by rw [mapDomain_neg_sum_abs_rpow, ha_norm]
  have hR_rev_rpow :
      (∑ j ∈ b.support, |OMA.S_arxiv_2210_00027.R a_rev (-j)| ^ p) ^ (1 / p) ≤
        C * S ^ (1 / p) := by
    calc (∑ j ∈ b.support, |OMA.S_arxiv_2210_00027.R a_rev (-j)| ^ p) ^ (1 / p)
        ≤ (C ^ p * S) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hR_rev_bound (by positivity)
      _ = (C ^ p) ^ (1 / p) * S ^ (1 / p) :=
          Real.mul_rpow (Real.rpow_nonneg hC0 _) hS0
      _ = C * S ^ (1 / p) := by
          rw [← Real.rpow_mul hC0, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hcomb : S ≤ (C * B ^ (1 / q)) * S ^ (1 / p) := by
    calc S ≤ B ^ (1 / q) *
            (∑ j ∈ b.support, |OMA.S_arxiv_2210_00027.R a_rev (-j)| ^ p) ^ (1 / p) := hHolder
      _ ≤ B ^ (1 / q) * (C * S ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hR_rev_rpow (Real.rpow_nonneg hB0 _)
      _ = (C * B ^ (1 / q)) * S ^ (1 / p) := by ring
  have hS_split : S = S ^ (1 / q) * S ^ (1 / p) := by
    rw [← Real.rpow_add hSpos, one_div, one_div, hpq_conj.inv_add_inv_eq_one, Real.rpow_one]
  have hS_rpow_le : S ^ (1 / q) ≤ C * B ^ (1 / q) := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hSpos (1 / p))
    rwa [← hS_split]
  calc S = (S ^ (1 / q)) ^ q := by
        rw [← Real.rpow_mul hS0, one_div_mul_cancel hq0.ne', Real.rpow_one]
    _ ≤ (C * B ^ (1 / q)) ^ q :=
        Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) hS_rpow_le hq0.le
    _ = C ^ q * (B ^ (1 / q)) ^ q :=
        Real.mul_rpow hC0 (Real.rpow_nonneg hB0 _)
    _ = C ^ q * B := by
        rw [← Real.rpow_mul hB0, one_div_mul_cancel hq0.ne', Real.rpow_one]

/-- Admissible operator-norm constants are invariant under Holder conjugation. -/
theorem boundConstants_conj (p : ℝ) (hp : 1 < p) :
    OMA.S_arxiv_2210_00027.boundConstants p =
      OMA.S_arxiv_2210_00027.boundConstants (p / (p - 1)) := by
  have hp1 : 0 < p - 1 := by linarith
  have hq : 1 < p / (p - 1) := by
    rw [one_lt_div hp1]
    linarith
  have hinv : (p / (p - 1)) / (p / (p - 1) - 1) = p := by
    field_simp
    ring
  ext C
  constructor
  · exact boundConstants_conj_subset hp
  · intro hC
    have hback := boundConstants_conj_subset hq hC
    rwa [hinv] at hback

/-- Exact duality equivalence for the Riesz-Titchmarsh operator norm conjecture under
Holder conjugation `p <-> p / (p - 1)`. -/
theorem isLeast_iff_conj (p : ℝ) (hp : 1 < p) :
    IsLeast (OMA.S_arxiv_2210_00027.boundConstants p) (OMA.S_arxiv_2210_00027.hilbertNorm p) ↔
      IsLeast (OMA.S_arxiv_2210_00027.boundConstants (p / (p - 1)))
        (OMA.S_arxiv_2210_00027.hilbertNorm (p / (p - 1))) := by
  rw [boundConstants_conj p hp, hilbertNorm_conj p hp]

def H1 : Prop :=
  IsLeast (OMA.S_arxiv_2210_00027.boundConstants 2) (OMA.S_arxiv_2210_00027.hilbertNorm 2)

def H2 : Prop :=
  ∀ p : ℝ, 2 < p →
    IsLeast (OMA.S_arxiv_2210_00027.boundConstants p) (OMA.S_arxiv_2210_00027.hilbertNorm p)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2210_00027.main := by
  intro h1 h2 p hp
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · have hp1 : 0 < p - 1 := by linarith
    have hq2 : 2 < p / (p - 1) := by
      rw [lt_div_iff₀ hp1]
      linarith
    exact (isLeast_iff_conj p hp).mpr (h2 (p / (p - 1)) hq2)
  · exact h1
  · exact h2 p hp2

end OMA.R_arxiv_2210_00027_R1
