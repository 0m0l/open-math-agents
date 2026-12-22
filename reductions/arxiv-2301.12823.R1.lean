import OMAStatements.S_arxiv_2301_12823

-- Reduction arxiv-2301.12823.R1 of Pseudorandomness of Sato-Tate Distributions for Elliptic Curves
-- Credit: @Shoomie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open scoped BigOperators Topology Polynomial

namespace OMA.R_arxiv_2301_12823_R1

/-- Classical 1-dimensional Sato-Tate character sum cancellation (symmetric powers Sym^m, m >= 1):
for every non-CM integral short Weierstrass elliptic curve over Q and every m >= 1,
the Cesaro average of U_m(cos(pi * angle A B k)) tends to 0. -/
def H1 : Prop :=
  ∀ A B : ℤ,
    OMA.S_arxiv_2301_12823.discriminant A B ≠ 0 →
    OMA.S_arxiv_2301_12823.jInvariant A B ∉ OMA.S_arxiv_2301_12823.cmJInvariants →
    ∀ m : ℕ, 1 ≤ m →
      Filter.Tendsto
        (fun K : ℕ =>
          (∑ k ∈ Finset.range K,
            (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval
              (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B k))) / (K : ℝ))
        Filter.atTop (nhds 0)

/-- Span-normalized higher-order SU(2) character correlation cancellation (s >= 2):
for every non-CM integral short Weierstrass elliptic curve over Q, every s >= 2,
and every multi-index m : Fin s -> Nat with m 0 >= 1 and m (s - 1) >= 1,
the Cesaro average of prod_i U_{m i}(cos(pi * angle A B (k + i))) tends to 0. -/
def H2 : Prop :=
  ∀ A B : ℤ,
    OMA.S_arxiv_2301_12823.discriminant A B ≠ 0 →
    OMA.S_arxiv_2301_12823.jInvariant A B ∉ OMA.S_arxiv_2301_12823.cmJInvariants →
    ∀ (s : ℕ) (hs : 2 ≤ s) (m : Fin s → ℕ),
      1 ≤ m ⟨0, by omega⟩ →
      1 ≤ m ⟨s - 1, by omega⟩ →
      Filter.Tendsto
        (fun K : ℕ =>
          (∑ k ∈ Finset.range K,
            ∏ i : Fin s,
              (Polynomial.Chebyshev.U ℝ (m i : ℤ)).eval
                (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val)))) / (K : ℝ))
        Filter.atTop (nhds 0)

lemma angle_mem_Icc (A B : ℤ) (k : ℕ) :
    OMA.S_arxiv_2301_12823.angle A B k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold OMA.S_arxiv_2301_12823.angle
  dsimp only
  split_ifs
  · constructor <;> norm_num
  · constructor
    · exact div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    · exact (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)

lemma chebyshev_U_abs_le (m : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    |(Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x| ≤ (3 : ℝ) ^ m := by
  induction m using Nat.twoStepInduction with
  | zero =>
    simp [Polynomial.Chebyshev.U_zero]
  | one =>
    simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, pow_one]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  | more m ih1 ih2 =>
    have hcast : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
    have hcast1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    rw [hcast, Polynomial.Chebyshev.U_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [← hcast1]
    calc
      |2 * x * (Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).eval x -
          (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x|
          ≤ |2 * x * (Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).eval x| +
            |(Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x| := abs_sub _ _
      _ = 2 * |x| * |(Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).eval x| +
            |(Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * 1 * (3 : ℝ) ^ (m + 1) + (3 : ℝ) ^ m := by
            have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (m + 1) := by positivity
            have hmul : |x| * |(Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).eval x| ≤
                1 * (3 : ℝ) ^ (m + 1) :=
              mul_le_mul hx ih2 (abs_nonneg _) (by norm_num)
            linarith
      _ ≤ (3 : ℝ) ^ (m + 2) := by
            have hpow : (0 : ℝ) ≤ (3 : ℝ) ^ m := by positivity
            calc 2 * 1 * (3 : ℝ) ^ (m + 1) + (3 : ℝ) ^ m
                = 7 * (3 : ℝ) ^ m := by ring
              _ ≤ 9 * (3 : ℝ) ^ m := by linarith
              _ = (3 : ℝ) ^ (m + 2) := by ring

lemma tendsto_cesaro_shift {f : ℕ → ℝ} {L : ℝ} (d : ℕ)
    (hb : ∃ C : ℝ, ∀ k : ℕ, |f k| ≤ C)
    (hf : Filter.Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, f k) / (K : ℝ))
      Filter.atTop (nhds L)) :
    Filter.Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, f (k + d)) / (K : ℝ))
      Filter.atTop (nhds L) := by
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (f 0)) (hC 0)
  have hdiff_zero : Filter.Tendsto
      (fun K : ℕ =>
        (∑ k ∈ Finset.range K, f (k + d)) / (K : ℝ) -
        (∑ k ∈ Finset.range K, f k) / (K : ℝ))
      Filter.atTop (nhds 0) := by
    have hbound : ∀ K : ℕ,
        |(∑ k ∈ Finset.range K, f (k + d)) / (K : ℝ) -
         (∑ k ∈ Finset.range K, f k) / (K : ℝ)| ≤ (2 * (d : ℝ) * C) / (K : ℝ) := by
      intro K
      by_cases hK : K = 0
      · subst hK; simp
      · have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero hK)
        rw [← sub_div, abs_div, abs_of_pos hKpos]
        apply div_le_div_of_nonneg_right _ hKpos.le
        have hsum1 : ∑ k ∈ Finset.range (K + d), f k =
            ∑ k ∈ Finset.range K, f k + ∑ k ∈ Finset.range d, f (K + k) :=
          Finset.sum_range_add f K d
        have hsum2 : ∑ k ∈ Finset.range (d + K), f k =
            ∑ k ∈ Finset.range d, f k + ∑ k ∈ Finset.range K, f (d + k) :=
          Finset.sum_range_add f d K
        have hsum2' : ∑ k ∈ Finset.range K, f (k + d) =
            ∑ k ∈ Finset.range K, f (d + k) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [add_comm]
        have hsub : ∑ k ∈ Finset.range K, f (k + d) - ∑ k ∈ Finset.range K, f k =
            ∑ k ∈ Finset.range d, f (K + k) - ∑ k ∈ Finset.range d, f k := by
          rw [add_comm d K] at hsum2
          linarith
        rw [hsub]
        have h1 : |∑ k ∈ Finset.range d, f (K + k)| ≤ (d : ℝ) * C := by
          calc |∑ k ∈ Finset.range d, f (K + k)|
              ≤ ∑ k ∈ Finset.range d, |f (K + k)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range d, C := Finset.sum_le_sum (fun k _ => hC _)
            _ = (d : ℝ) * C := by simp
        have h2 : |∑ k ∈ Finset.range d, f k| ≤ (d : ℝ) * C := by
          calc |∑ k ∈ Finset.range d, f k|
              ≤ ∑ k ∈ Finset.range d, |f k| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range d, C := Finset.sum_le_sum (fun k _ => hC _)
            _ = (d : ℝ) * C := by simp
        calc |∑ k ∈ Finset.range d, f (K + k) - ∑ k ∈ Finset.range d, f k|
            ≤ |∑ k ∈ Finset.range d, f (K + k)| + |∑ k ∈ Finset.range d, f k| := abs_sub _ _
          _ ≤ (d : ℝ) * C + (d : ℝ) * C := add_le_add h1 h2
          _ = 2 * (d : ℝ) * C := by ring
    have hlim : Filter.Tendsto (fun K : ℕ => (2 * (d : ℝ) * C) / (K : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (2 * (d : ℝ) * C)
    exact squeeze_zero_norm hbound hlim
  have hadd := hdiff_zero.add hf
  simp only [zero_add, sub_add_cancel] at hadd
  exact hadd

lemma chebyshev_character_tendsto_zero (h1 : H1) (h2 : H2)
    (A B : ℤ)
    (hdisc : OMA.S_arxiv_2301_12823.discriminant A B ≠ 0)
    (hncm : OMA.S_arxiv_2301_12823.jInvariant A B ∉ OMA.S_arxiv_2301_12823.cmJInvariants)
    (s : ℕ) (m : Fin s → ℕ) (hm : ∃ i : Fin s, m i ≠ 0) :
    Filter.Tendsto
      (fun K : ℕ =>
        (∑ k ∈ Finset.range K,
          ∏ i : Fin s,
            (Polynomial.Chebyshev.U ℝ (m i : ℤ)).eval
              (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val)))) / (K : ℝ))
      Filter.atTop (nhds 0) := by
  classical
  let S : Finset (Fin s) := Finset.univ.filter (fun i : Fin s => m i ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hm
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  let imin : Fin s := S.min' hSne
  let imax : Fin s := S.max' hSne
  have himin_mem : imin ∈ S := Finset.min'_mem S hSne
  have himax_mem : imax ∈ S := Finset.max'_mem S hSne
  have himin_ne : m imin ≠ 0 := (Finset.mem_filter.1 himin_mem).2
  have himax_ne : m imax ≠ 0 := (Finset.mem_filter.1 himax_mem).2
  have hle : imin ≤ imax := Finset.min'_le S imax himax_mem
  by_cases heq : imin = imax
  · have hprod : ∀ k : ℕ,
        ∏ i : Fin s,
          (Polynomial.Chebyshev.U ℝ (m i : ℤ)).eval
            (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val))) =
        (Polynomial.Chebyshev.U ℝ (m imin : ℤ)).eval
          (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + imin.val))) := by
      intro k
      rw [Finset.prod_eq_single imin]
      · intro i _ hne
        have hmi : m i = 0 := by
          by_contra hne0
          have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hne0⟩
          have h1' : imin ≤ i := Finset.min'_le S i hiS
          have h2' : i ≤ imax := Finset.le_max' S i hiS
          rw [← heq] at h2'
          exact hne (le_antisymm h2' h1')
        simp [hmi, Polynomial.Chebyshev.U_zero]
      · intro habs; exact False.elim (habs (Finset.mem_univ imin))
    simp_rw [hprod]
    have hbase := h1 A B hdisc hncm (m imin) (Nat.pos_of_ne_zero himin_ne)
    refine tendsto_cesaro_shift
      (f := fun k => (Polynomial.Chebyshev.U ℝ (m imin : ℤ)).eval
        (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B k)))
      imin.val ?_ hbase
    refine ⟨(3 : ℝ) ^ (m imin), fun k => ?_⟩
    exact chebyshev_U_abs_le (m imin) _ (Real.abs_cos_le_one _)
  · have hlt : imin.val < imax.val :=
      lt_of_le_of_ne (Fin.le_iff_val_le_val.1 hle) (fun h => heq (Fin.ext h))
    have himax_lt : imax.val < s := imax.isLt
    let s' : ℕ := imax.val - imin.val + 1
    have hs' : 2 ≤ s' := by omega
    let m' : Fin s' → ℕ := fun r => m ⟨imin.val + r.val, by have := r.isLt; omega⟩
    have hm'0 : 1 ≤ m' ⟨0, by omega⟩ := by
      have hidx : (⟨imin.val + (⟨0, by omega⟩ : Fin s').val, by omega⟩ : Fin s) = imin := by
        apply Fin.ext
        change imin.val + 0 = imin.val
        omega
      change 1 ≤ m ⟨imin.val + (⟨0, by omega⟩ : Fin s').val, by omega⟩
      rw [hidx]
      exact Nat.pos_of_ne_zero himin_ne
    have hm'last : 1 ≤ m' ⟨s' - 1, by omega⟩ := by
      have hidx : (⟨imin.val + (⟨s' - 1, by omega⟩ : Fin s').val, by omega⟩ : Fin s) = imax := by
        apply Fin.ext
        change imin.val + (s' - 1) = imax.val
        omega
      change 1 ≤ m ⟨imin.val + (⟨s' - 1, by omega⟩ : Fin s').val, by omega⟩
      rw [hidx]
      exact Nat.pos_of_ne_zero himax_ne
    have hprod : ∀ k : ℕ,
        ∏ i : Fin s,
          (Polynomial.Chebyshev.U ℝ (m i : ℤ)).eval
            (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val))) =
        ∏ r : Fin s',
          (Polynomial.Chebyshev.U ℝ (m' r : ℤ)).eval
            (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B ((k + imin.val) + r.val))) := by
      intro k
      let emb : Fin s' ↪ Fin s :=
        ⟨fun r => ⟨imin.val + r.val, by have := r.isLt; omega⟩, fun r₁ r₂ h => by
          apply Fin.ext
          have := congrArg Fin.val h
          dsimp at this
          omega⟩
      have hsymm :
          ∏ r : Fin s',
            (Polynomial.Chebyshev.U ℝ (m' r : ℤ)).eval
              (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B ((k + imin.val) + r.val))) =
          ∏ i ∈ Finset.univ.map emb,
            (Polynomial.Chebyshev.U ℝ (m i : ℤ)).eval
              (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val))) := by
        rw [Finset.prod_map]
        apply Finset.prod_congr rfl
        intro r _
        have hval : (emb r).val = imin.val + r.val := rfl
        have hmval : m (emb r) = m' r := rfl
        rw [hval, hmval, add_assoc]
      rw [hsymm]
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi_not
      have hmi : m i = 0 := by
        by_contra hne0
        have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hne0⟩
        have h1' : imin.val ≤ i.val := Fin.le_iff_val_le_val.1 (Finset.min'_le S i hiS)
        have h2' : i.val ≤ imax.val := Fin.le_iff_val_le_val.1 (Finset.le_max' S i hiS)
        apply hi_not
        refine Finset.mem_map.2 ⟨⟨i.val - imin.val, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        change imin.val + (i.val - imin.val) = i.val
        omega
      simp [hmi, Polynomial.Chebyshev.U_zero]
    simp_rw [hprod]
    have hbase := h2 A B hdisc hncm s' hs' m' hm'0 hm'last
    refine tendsto_cesaro_shift
      (f := fun k => ∏ r : Fin s',
        (Polynomial.Chebyshev.U ℝ (m' r : ℤ)).eval
          (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + r.val))))
      imin.val ?_ hbase
    refine ⟨∏ r : Fin s', (3 : ℝ) ^ (m' r), fun k => ?_⟩
    rw [Finset.abs_prod]
    apply Finset.prod_le_prod (fun r _ => abs_nonneg _)
    intro r _
    exact chebyshev_U_abs_le (m' r) _ (Real.abs_cos_le_one _)

lemma polynomial_eq_sum_chebyshev_U (n : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ n) :
    ∃ c : Fin (n + 1) → ℝ,
      p = ∑ m : Fin (n + 1), Polynomial.C (c m) * Polynomial.Chebyshev.U ℝ (m.val : ℤ) := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _ => p.coeff 0, ?_⟩
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.cast_zero, Polynomial.Chebyshev.U_zero, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
  | succ n ih =>
    let a : ℝ := p.coeff (n + 1) / (2 : ℝ) ^ (n + 1)
    let q : Polynomial ℝ := p - Polynomial.C a * Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)
    have hq_deg : q.natDegree ≤ n := by
      have hUdeg : (Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).natDegree = n + 1 := by
        simpa using Polynomial.Chebyshev.natDegree_U_natCast (R := ℝ) (n + 1)
      have hUlead : (Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).leadingCoeff = (2 : ℝ) ^ (n + 1) := by
        simpa using Polynomial.Chebyshev.leadingCoeff_U_natCast (R := ℝ) (n + 1)
      have hUcoeff : (Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).coeff (n + 1) = (2 : ℝ) ^ (n + 1) := by
        calc (Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).coeff (n + 1)
            = (Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).coeff
                (Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).natDegree := by rw [hUdeg]
          _ = (Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).leadingCoeff := rfl
          _ = (2 : ℝ) ^ (n + 1) := hUlead
      have hq_le : q.natDegree ≤ n + 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hp ?_)
        calc (Polynomial.C a * Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).natDegree
            ≤ (Polynomial.C a).natDegree +
              (Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).natDegree :=
              Polynomial.natDegree_mul_le
          _ = n + 1 := by rw [Polynomial.natDegree_C, zero_add, hUdeg]
      have hq_coeff : q.coeff (n + 1) = 0 := by
        simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hUcoeff, a]
        have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
        field_simp [h2]
        ring
      by_contra hgt
      have hq_eq : q.natDegree = n + 1 := by omega
      have hq_ne : q ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hq_eq
        omega
      have hlc : q.leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, hq_eq, hq_coeff]
      exact Polynomial.leadingCoeff_ne_zero.2 hq_ne hlc
    obtain ⟨c', hc'⟩ := ih q hq_deg
    refine ⟨Fin.snoc (α := fun _ => ℝ) c' a, ?_⟩
    rw [Fin.sum_univ_castSucc]
    have hfront :
        ∑ i : Fin (n + 1),
          Polynomial.C (Fin.snoc (α := fun _ => ℝ) c' a i.castSucc) *
            Polynomial.Chebyshev.U ℝ (i.castSucc.val : ℤ) = q := by
      rw [hc']
      apply Finset.sum_congr rfl
      intro i _
      simp [Fin.snoc_castSucc]
    rw [hfront]
    simp only [Fin.snoc_last, Fin.val_last, q]
    ring

lemma hasDerivAt_satoTateCDF (t : ℝ) :
    HasDerivAt OMA.S_arxiv_2301_12823.satoTateCDF (2 * Real.sin (Real.pi * t) ^ 2) t := by
  have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hsin : HasDerivAt (fun x : ℝ => Real.sin (2 * Real.pi * x))
      (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t :=
    (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin
  have hdiv : HasDerivAt (fun x : ℝ => Real.sin (2 * Real.pi * x) / (2 * Real.pi))
      (Real.cos (2 * Real.pi * t)) t := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simpa [mul_div_cancel_right₀ _ h2pi] using hsin.div_const (2 * Real.pi)
  have hsub := (hasDerivAt_id t).sub hdiv
  have htrig : 1 - Real.cos (2 * Real.pi * t) = 2 * Real.sin (Real.pi * t) ^ 2 := by
    have h1 : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
    rw [h1, Real.cos_two_mul]
    have h2 := Real.sin_sq_add_cos_sq (Real.pi * t)
    linarith
  rw [htrig] at hsub
  exact hsub

lemma integral_satoTate_eq (a b : ℝ) :
    ∫ t in a..b, (2 * Real.sin (Real.pi * t) ^ 2) =
      OMA.S_arxiv_2301_12823.satoTateCDF b - OMA.S_arxiv_2301_12823.satoTateCDF a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_satoTateCDF t)
  exact (Continuous.intervalIntegrable (by fun_prop) a b)

lemma satoTateCDF_sub_nonneg {a b : ℝ} (hab : a ≤ b) :
    0 ≤ OMA.S_arxiv_2301_12823.satoTateCDF b - OMA.S_arxiv_2301_12823.satoTateCDF a := by
  rw [← integral_satoTate_eq a b]
  apply intervalIntegral.integral_nonneg hab
  intro t _
  positivity

lemma satoTateCDF_sub_le {a b : ℝ} (hab : a ≤ b) :
    OMA.S_arxiv_2301_12823.satoTateCDF b - OMA.S_arxiv_2301_12823.satoTateCDF a ≤ 2 * (b - a) := by
  rw [← integral_satoTate_eq a b]
  have hconst : ∫ _t in a..b, (2 : ℝ) = 2 * (b - a) := by
    simp [mul_comm]
  rw [← hconst]
  apply intervalIntegral.integral_mono_on hab
    (Continuous.intervalIntegrable (by fun_prop) a b)
    intervalIntegrable_const
  intro t _
  have hsin : Real.sin (Real.pi * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  linarith

lemma integral_chebyshev_U_satoTate_zero :
    ∫ t in (0 : ℝ)..1,
      (Polynomial.Chebyshev.U ℝ (0 : ℤ)).eval (Real.cos (Real.pi * t)) *
        (2 * Real.sin (Real.pi * t) ^ 2) = 1 := by
  simp only [Polynomial.Chebyshev.U_zero, Polynomial.eval_one, one_mul, integral_satoTate_eq]
  unfold OMA.S_arxiv_2301_12823.satoTateCDF
  simp [Real.sin_two_pi]

lemma integral_chebyshev_U_satoTate_pos (m : ℕ) (hm : 1 ≤ m) :
    ∫ t in (0 : ℝ)..1,
      (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (Real.pi * t)) *
        (2 * Real.sin (Real.pi * t) ^ 2) = 0 := by
  have hident : ∀ t : ℝ,
      (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (Real.pi * t)) *
        (2 * Real.sin (Real.pi * t) ^ 2) =
      Real.cos ((m : ℝ) * Real.pi * t) - Real.cos (((m + 2 : ℕ) : ℝ) * Real.pi * t) := by
    intro t
    have hU := Polynomial.Chebyshev.U_real_cos (θ := Real.pi * t) (n := (m : ℤ))
    have hstep :
        (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (Real.pi * t)) *
          (2 * Real.sin (Real.pi * t) ^ 2) =
        2 * Real.sin (((m : ℤ) + 1) * (Real.pi * t)) * Real.sin (Real.pi * t) := by
      calc (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (Real.pi * t)) *
            (2 * Real.sin (Real.pi * t) ^ 2)
          = 2 * ((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (Real.pi * t)) *
              Real.sin (Real.pi * t)) * Real.sin (Real.pi * t) := by ring
        _ = 2 * Real.sin (((m : ℤ) + 1) * (Real.pi * t)) * Real.sin (Real.pi * t) := by rw [hU]
    rw [hstep]
    have hA : ((m : ℝ) * Real.pi * t) = (((m : ℤ) + 1) * (Real.pi * t)) - (Real.pi * t) := by
      push_cast; ring
    have hB : (((m + 2 : ℕ) : ℝ) * Real.pi * t) = (((m : ℤ) + 1) * (Real.pi * t)) + (Real.pi * t) := by
      push_cast; ring
    rw [hA, hB, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hident]
  have hderiv : ∀ t : ℝ,
      HasDerivAt
        (fun x : ℝ =>
          Real.sin ((m : ℝ) * Real.pi * x) / ((m : ℝ) * Real.pi) -
          Real.sin (((m + 2 : ℕ) : ℝ) * Real.pi * x) / (((m + 2 : ℕ) : ℝ) * Real.pi))
        (Real.cos ((m : ℝ) * Real.pi * t) - Real.cos (((m + 2 : ℕ) : ℝ) * Real.pi * t)) t := by
    intro t
    have hm_pos : (0 : ℝ) < (m : ℝ) * Real.pi := mul_pos (Nat.cast_pos.2 hm) Real.pi_pos
    have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) * Real.pi :=
      mul_pos (Nat.cast_pos.2 (by omega)) Real.pi_pos
    have hd1 : HasDerivAt (fun x : ℝ => Real.sin ((m : ℝ) * Real.pi * x) / ((m : ℝ) * Real.pi))
        (Real.cos ((m : ℝ) * Real.pi * t)) t := by
      have h1 := (Real.hasDerivAt_sin ((m : ℝ) * Real.pi * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul ((m : ℝ) * Real.pi))
      simpa [mul_div_cancel_right₀ _ hm_pos.ne'] using h1.div_const ((m : ℝ) * Real.pi)
    let c : ℝ := ((m + 2 : ℕ) : ℝ) * Real.pi
    have hc : c ≠ 0 := hm2_pos.ne'
    have hlin2 : HasDerivAt (fun x : ℝ => c * x) c t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul c
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (c * x)) (Real.cos (c * t) * c) t :=
      (Real.hasDerivAt_sin (c * t)).comp t hlin2
    have hd2 : HasDerivAt
        (fun x : ℝ =>
          Real.sin (((m + 2 : ℕ) : ℝ) * Real.pi * x) / (((m + 2 : ℕ) : ℝ) * Real.pi))
        (Real.cos (((m + 2 : ℕ) : ℝ) * Real.pi * t)) t := by
      have hd2' := h2.div_const c
      rw [mul_div_cancel_right₀ _ hc] at hd2'
      exact hd2'
    exact hd1.sub hd2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hsin1 : Real.sin ((m : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi m
  have hsin2 : Real.sin (((m + 2 : ℕ) : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi (m + 2)
  simp only [mul_one, mul_zero, Real.sin_zero, zero_div, sub_self, hsin1, hsin2]

lemma tendsto_cesaro_prod_poly (h1 : H1) (h2 : H2)
    (A B : ℤ)
    (hdisc : OMA.S_arxiv_2301_12823.discriminant A B ≠ 0)
    (hncm : OMA.S_arxiv_2301_12823.jInvariant A B ∉ OMA.S_arxiv_2301_12823.cmJInvariants)
    (s : ℕ) (P : Fin s → Polynomial ℝ) :
    Filter.Tendsto
      (fun K : ℕ =>
        (∑ k ∈ Finset.range K,
          ∏ i : Fin s,
            (P i).eval (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val)))) / (K : ℝ))
      Filter.atTop
      (nhds (∏ i : Fin s,
        ∫ t in (0 : ℝ)..1,
          (P i).eval (Real.cos (Real.pi * t)) * (2 * Real.sin (Real.pi * t) ^ 2))) := by
  classical
  let D : ℕ := Finset.univ.sup (fun i : Fin s => (P i).natDegree)
  have hexp : ∀ i : Fin s, ∃ c : Fin (D + 1) → ℝ,
      P i = ∑ m : Fin (D + 1), Polynomial.C (c m) * Polynomial.Chebyshev.U ℝ (m.val : ℤ) := by
    intro i
    exact polynomial_eq_sum_chebyshev_U D (P i)
      (Finset.le_sup (f := fun j : Fin s => (P j).natDegree) (Finset.mem_univ i))
  choose c hc using hexp
  have hc0 : ∀ i : Fin s,
      ∫ t in (0 : ℝ)..1,
        (P i).eval (Real.cos (Real.pi * t)) * (2 * Real.sin (Real.pi * t) ^ 2) =
      c i ⟨0, Nat.zero_lt_succ D⟩ := by
    intro i
    have heval : ∀ t : ℝ,
        (P i).eval (Real.cos (Real.pi * t)) * (2 * Real.sin (Real.pi * t) ^ 2) =
        ∑ m : Fin (D + 1),
          c i m * ((Polynomial.Chebyshev.U ℝ (m.val : ℤ)).eval (Real.cos (Real.pi * t)) *
            (2 * Real.sin (Real.pi * t) ^ 2)) := by
      intro t
      rw [hc i, Polynomial.eval_finsetSum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      simp [mul_assoc]
    simp_rw [heval]
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ D⟩]
      · rw [intervalIntegral.integral_const_mul]
        change c i ⟨0, Nat.zero_lt_succ D⟩ *
          (∫ t in (0 : ℝ)..1,
            (Polynomial.Chebyshev.U ℝ (0 : ℤ)).eval (Real.cos (Real.pi * t)) *
              (2 * Real.sin (Real.pi * t) ^ 2)) = c i ⟨0, Nat.zero_lt_succ D⟩
        rw [integral_chebyshev_U_satoTate_zero, mul_one]
      · intro m _ hne
        have hmpos : 1 ≤ m.val := by
          have : m.val ≠ 0 := fun h0 => hne (Fin.ext h0)
          omega
        rw [intervalIntegral.integral_const_mul, integral_chebyshev_U_satoTate_pos m.val hmpos,
          mul_zero]
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    · intro m _
      exact Continuous.intervalIntegrable (by fun_prop) 0 1
  simp_rw [hc0]
  have hrew : ∀ K : ℕ,
      (∑ k ∈ Finset.range K,
        ∏ i : Fin s,
          (P i).eval (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val)))) / (K : ℝ) =
      ∑ f : Fin s → Fin (D + 1),
        (∏ i : Fin s, c i (f i)) *
          ((∑ k ∈ Finset.range K,
            ∏ i : Fin s,
              (Polynomial.Chebyshev.U ℝ ((f i).val : ℤ)).eval
                (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val)))) / (K : ℝ)) := by
    intro K
    have hterm : ∀ k : ℕ,
        ∏ i : Fin s,
          (P i).eval (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val))) =
        ∑ f : Fin s → Fin (D + 1),
          (∏ i : Fin s, c i (f i)) *
            ∏ i : Fin s,
              (Polynomial.Chebyshev.U ℝ ((f i).val : ℤ)).eval
                (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val))) := by
      intro k
      have hfactor : ∀ i : Fin s,
          (P i).eval (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val))) =
          ∑ m : Fin (D + 1),
            c i m * (Polynomial.Chebyshev.U ℝ (m.val : ℤ)).eval
              (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val))) := by
        intro i
        rw [hc i, Polynomial.eval_finsetSum]
        apply Finset.sum_congr rfl
        intro m _
        simp
      simp_rw [hfactor]
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.mul_sum, mul_div_assoc]
  simp_rw [hrew]
  let f0 : Fin s → Fin (D + 1) := fun _ => ⟨0, Nat.zero_lt_succ D⟩
  have htarget :
      ∏ i : Fin s, c i ⟨0, Nat.zero_lt_succ D⟩ =
      ∑ f : Fin s → Fin (D + 1), if f = f0 then ∏ i : Fin s, c i (f i) else 0 := by
    rw [Finset.sum_ite_eq']
    simp [f0]
  rw [htarget]
  apply tendsto_finsetSum
  intro f _
  by_cases hf : f = f0
  · subst hf
    simp only [↓reduceIte, f0, Nat.cast_zero, Polynomial.Chebyshev.U_zero, Polynomial.eval_one,
      Finset.prod_const_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hlim1 : Filter.Tendsto (fun K : ℕ => (K : ℝ) / (K : ℝ)) Filter.atTop (nhds 1) := by
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_ge_atTop 1] with K hK
      have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      simp [hK0]
    simpa using hlim1.const_mul (∏ i : Fin s, c i ⟨0, Nat.zero_lt_succ D⟩)
  · simp only [hf, ↓reduceIte]
    have hnz : ∃ i : Fin s, (f i).val ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hf
      funext i
      exact Fin.ext (hall i)
    have hlim0 := chebyshev_character_tendsto_zero h1 h2 A B hdisc hncm s (fun i => (f i).val) hnz
    simpa using hlim0.const_mul (∏ i : Fin s, c i (f i))

lemma prod_sub_abs_le (s : ℕ) (a b : Fin s → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (ha : ∀ i, |a i| ≤ 2) (hb : ∀ i, |b i| ≤ 2) (hab : ∀ i, |a i - b i| ≤ δ) :
    |∏ i : Fin s, a i - ∏ i : Fin s, b i| ≤ (s : ℝ) * (2 : ℝ) ^ s * δ := by
  induction s with
  | zero =>
    simp
  | succ s ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hPa : |∏ i : Fin s, a i.succ| ≤ (2 : ℝ) ^ s := by
      rw [Finset.abs_prod]
      calc ∏ i : Fin s, |a i.succ|
          ≤ ∏ _i : Fin s, (2 : ℝ) := Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => ha _)
        _ = (2 : ℝ) ^ s := by simp
    have hih := ih (fun i => a i.succ) (fun i => b i.succ)
      (fun i => ha i.succ) (fun i => hb i.succ) (fun i => hab i.succ)
    have hsplit :
        a 0 * ∏ i : Fin s, a i.succ - b 0 * ∏ i : Fin s, b i.succ =
        (a 0 - b 0) * ∏ i : Fin s, a i.succ +
          b 0 * (∏ i : Fin s, a i.succ - ∏ i : Fin s, b i.succ) := by ring
    rw [hsplit]
    calc |(a 0 - b 0) * ∏ i : Fin s, a i.succ +
            b 0 * (∏ i : Fin s, a i.succ - ∏ i : Fin s, b i.succ)|
        ≤ |(a 0 - b 0) * ∏ i : Fin s, a i.succ| +
            |b 0 * (∏ i : Fin s, a i.succ - ∏ i : Fin s, b i.succ)| := abs_add_le _ _
      _ = |a 0 - b 0| * |∏ i : Fin s, a i.succ| +
            |b 0| * |∏ i : Fin s, a i.succ - ∏ i : Fin s, b i.succ| := by rw [abs_mul, abs_mul]
      _ ≤ δ * (2 : ℝ) ^ s + 2 * ((s : ℝ) * (2 : ℝ) ^ s * δ) := by
            apply add_le_add
            · exact mul_le_mul (hab 0) hPa (abs_nonneg _) hδ
            · exact mul_le_mul (hb 0) hih (abs_nonneg _) (by norm_num)
      _ ≤ ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (s + 1) * δ := by
            have h2s : (0 : ℝ) ≤ (2 : ℝ) ^ s := by positivity
            have h2sδ : 0 ≤ (2 : ℝ) ^ s * δ := mul_nonneg h2s hδ
            push_cast
            rw [pow_succ]
            nlinarith

lemma exists_upper_poly (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ (g : ℝ → ℝ) (p : Polynomial ℝ),
      (∀ t : ℝ, 0 ≤ g t ∧ g t ≤ 1) ∧
      (∀ t ∈ Set.Icc a b, g t = 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval (Real.cos (Real.pi * t)) - g t| ≤ δ) ∧
      |(∫ t in (0 : ℝ)..1, p.eval (Real.cos (Real.pi * t)) * (2 * Real.sin (Real.pi * t) ^ 2)) -
        (OMA.S_arxiv_2301_12823.satoTateCDF b - OMA.S_arxiv_2301_12823.satoTateCDF a)| ≤ 4 * η + δ := by
  let g : ℝ → ℝ := fun t => max 0 (min 1 (min ((t - (a - η)) / η) (((b + η) - t) / η)))
  have hg_cont : Continuous g := by
    change Continuous (fun t => max 0 (min 1 (min ((t - (a - η)) / η) (((b + η) - t) / η))))
    fun_prop
  have hg_bounds : ∀ t : ℝ, 0 ≤ g t ∧ g t ≤ 1 := by
    intro t
    dsimp [g]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hg_one : ∀ t ∈ Set.Icc a b, g t = 1 := by
    intro t ht
    dsimp [g]
    have h1 : 1 ≤ (t - (a - η)) / η := by
      rw [le_div_iff₀ hη]; linarith [ht.1]
    have h2 : 1 ≤ ((b + η) - t) / η := by
      rw [le_div_iff₀ hη]; linarith [ht.2]
    have hmin : min 1 (min ((t - (a - η)) / η) (((b + η) - t) / η)) = 1 :=
      min_eq_left (le_min h1 h2)
    rw [hmin]
    norm_num
  have hg_zero_left : ∀ t : ℝ, t ≤ a - η → g t = 0 := by
    intro t ht
    dsimp [g]
    have h1 : (t - (a - η)) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h1))
  have hg_zero_right : ∀ t : ℝ, b + η ≤ t → g t = 0 := by
    intro t ht
    dsimp [g]
    have h1 : ((b + η) - t) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) h1))
  have hg_int_ge :
      OMA.S_arxiv_2301_12823.satoTateCDF b - OMA.S_arxiv_2301_12823.satoTateCDF a ≤
        ∫ t in (0 : ℝ)..1, g t * (2 * Real.sin (Real.pi * t) ^ 2) := by
    have hsplit :
        ∫ t in (0 : ℝ)..1, g t * (2 * Real.sin (Real.pi * t) ^ 2) =
        (∫ t in (0 : ℝ)..a, g t * (2 * Real.sin (Real.pi * t) ^ 2)) +
        (∫ t in a..b, g t * (2 * Real.sin (Real.pi * t) ^ 2)) +
        (∫ t in b..1, g t * (2 * Real.sin (Real.pi * t) ^ 2)) := by
      have hi1 := Continuous.intervalIntegrable (μ := MeasureTheory.volume) (u := fun t => g t * (2 * Real.sin (Real.pi * t) ^ 2)) (by fun_prop) 0 a
      have hi2 := Continuous.intervalIntegrable (μ := MeasureTheory.volume) (u := fun t => g t * (2 * Real.sin (Real.pi * t) ^ 2)) (by fun_prop) a b
      have hi3 := Continuous.intervalIntegrable (μ := MeasureTheory.volume) (u := fun t => g t * (2 * Real.sin (Real.pi * t) ^ 2)) (by fun_prop) b 1
      have hi12 := Continuous.intervalIntegrable (μ := MeasureTheory.volume) (u := fun t => g t * (2 * Real.sin (Real.pi * t) ^ 2)) (by fun_prop) 0 b
      rw [← intervalIntegral.integral_add_adjacent_intervals hi12 hi3,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..a, g t * (2 * Real.sin (Real.pi * t) ^ 2) :=
      intervalIntegral.integral_nonneg ha (fun t _ => mul_nonneg (hg_bounds t).1 (by positivity))
    have h3 : 0 ≤ ∫ t in b..1, g t * (2 * Real.sin (Real.pi * t) ^ 2) :=
      intervalIntegral.integral_nonneg hb (fun t _ => mul_nonneg (hg_bounds t).1 (by positivity))
    have hmid : ∫ t in a..b, g t * (2 * Real.sin (Real.pi * t) ^ 2) =
        OMA.S_arxiv_2301_12823.satoTateCDF b - OMA.S_arxiv_2301_12823.satoTateCDF a := by
      rw [← integral_satoTate_eq a b]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      simp [hg_one t ht]
    linarith
  have hg_int_le :
      ∫ t in (0 : ℝ)..1, g t * (2 * Real.sin (Real.pi * t) ^ 2) ≤
        (OMA.S_arxiv_2301_12823.satoTateCDF b - OMA.S_arxiv_2301_12823.satoTateCDF a) + 4 * η := by
    let a' : ℝ := max 0 (a - η)
    let b' : ℝ := min 1 (b + η)
    have ha'b' : a' ≤ b' := by
      dsimp [a', b']
      exact max_le (le_min (by norm_num) (by linarith)) (le_min (by linarith) (by linarith))
    have hsplit1 :
        ∫ t in (0 : ℝ)..1, g t * (2 * Real.sin (Real.pi * t) ^ 2) =
        (∫ t in (0 : ℝ)..a', g t * (2 * Real.sin (Real.pi * t) ^ 2)) +
        (∫ t in a'..b', g t * (2 * Real.sin (Real.pi * t) ^ 2)) +
        (∫ t in b'..1, g t * (2 * Real.sin (Real.pi * t) ^ 2)) := by
      have hi1 := Continuous.intervalIntegrable (μ := MeasureTheory.volume) (u := fun t => g t * (2 * Real.sin (Real.pi * t) ^ 2)) (by fun_prop) 0 a'
      have hi2 := Continuous.intervalIntegrable (μ := MeasureTheory.volume) (u := fun t => g t * (2 * Real.sin (Real.pi * t) ^ 2)) (by fun_prop) a' b'
      have hi3 := Continuous.intervalIntegrable (μ := MeasureTheory.volume) (u := fun t => g t * (2 * Real.sin (Real.pi * t) ^ 2)) (by fun_prop) b' 1
      have hi12 := Continuous.intervalIntegrable (μ := MeasureTheory.volume) (u := fun t => g t * (2 * Real.sin (Real.pi * t) ^ 2)) (by fun_prop) 0 b'
      rw [← intervalIntegral.integral_add_adjacent_intervals hi12 hi3,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hleft0 : ∫ t in (0 : ℝ)..a', g t * (2 * Real.sin (Real.pi * t) ^ 2) = 0 := by
      by_cases hcase : a - η ≤ 0
      · have ha'eq : a' = 0 := max_eq_left hcase
        rw [ha'eq, intervalIntegral.integral_same]
      · push Not at hcase
        have ha'eq : a' = a - η := max_eq_right hcase.le
        rw [ha'eq]
        trans (∫ _t in (0 : ℝ)..(a - η), (0 : ℝ))
        · apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le hcase.le] at ht
          simp [hg_zero_left t ht.2]
        · simp
    have hright0 : ∫ t in b'..1, g t * (2 * Real.sin (Real.pi * t) ^ 2) = 0 := by
      by_cases hcase : 1 ≤ b + η
      · have hb'eq : b' = 1 := min_eq_left hcase
        rw [hb'eq, intervalIntegral.integral_same]
      · push Not at hcase
        have hb'eq : b' = b + η := min_eq_right hcase.le
        rw [hb'eq]
        trans (∫ _t in (b + η)..1, (0 : ℝ))
        · apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le hcase.le] at ht
          simp [hg_zero_right t ht.1]
        · simp
    have hmid :
        ∫ t in a'..b', g t * (2 * Real.sin (Real.pi * t) ^ 2) ≤
          OMA.S_arxiv_2301_12823.satoTateCDF b' - OMA.S_arxiv_2301_12823.satoTateCDF a' := by
      rw [← integral_satoTate_eq a' b']
      apply intervalIntegral.integral_mono_on ha'b'
        (Continuous.intervalIntegrable (by fun_prop) a' b')
        (Continuous.intervalIntegrable (by fun_prop) a' b')
      intro t _
      have h2 := (hg_bounds t).2
      have hs : 0 ≤ 2 * Real.sin (Real.pi * t) ^ 2 := by positivity
      nlinarith
    have ha'_le : a' ≤ a := max_le ha (by linarith)
    have hb_le : b ≤ b' := le_min hb (by linarith)
    have hdiff_a :
        OMA.S_arxiv_2301_12823.satoTateCDF a - OMA.S_arxiv_2301_12823.satoTateCDF a' ≤ 2 * η := by
      calc OMA.S_arxiv_2301_12823.satoTateCDF a - OMA.S_arxiv_2301_12823.satoTateCDF a'
          ≤ 2 * (a - a') := satoTateCDF_sub_le ha'_le
        _ ≤ 2 * η := by
            have : a - η ≤ a' := le_max_right _ _
            linarith
    have hdiff_b :
        OMA.S_arxiv_2301_12823.satoTateCDF b' - OMA.S_arxiv_2301_12823.satoTateCDF b ≤ 2 * η := by
      calc OMA.S_arxiv_2301_12823.satoTateCDF b' - OMA.S_arxiv_2301_12823.satoTateCDF b
          ≤ 2 * (b' - b) := satoTateCDF_sub_le hb_le
        _ ≤ 2 * η := by
            have : b' ≤ b + η := min_le_right _ _
            linarith
    rw [hsplit1, hleft0, hright0, zero_add, add_zero]
    linarith
  have hcomp_cont : Continuous (fun u : ℝ => g (Real.arccos u / Real.pi)) :=
    hg_cont.comp (Real.continuous_arccos.div_const Real.pi)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1
    (fun u => g (Real.arccos u / Real.pi)) hcomp_cont.continuousOn δ hδ
  have happrox : ∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval (Real.cos (Real.pi * t)) - g t| ≤ δ := by
    intro t ht
    have hcos_mem : Real.cos (Real.pi * t) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have h1 := (hp (Real.cos (Real.pi * t)) hcos_mem).le
    have harc : Real.arccos (Real.cos (Real.pi * t)) / Real.pi = t := by
      rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le ht.1)
        (by nlinarith [ht.2, Real.pi_pos])]
      exact mul_div_cancel_left₀ t Real.pi_pos.ne'
    simpa [harc] using h1
  refine ⟨g, p, hg_bounds, hg_one, happrox, ?_⟩
  have hint_diff :
      |(∫ t in (0 : ℝ)..1, p.eval (Real.cos (Real.pi * t)) * (2 * Real.sin (Real.pi * t) ^ 2)) -
        (∫ t in (0 : ℝ)..1, g t * (2 * Real.sin (Real.pi * t) ^ 2))| ≤ δ := by
    rw [← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hsub_eq : ∀ t : ℝ,
        p.eval (Real.cos (Real.pi * t)) * (2 * Real.sin (Real.pi * t) ^ 2) -
        g t * (2 * Real.sin (Real.pi * t) ^ 2) =
        (p.eval (Real.cos (Real.pi * t)) - g t) * (2 * Real.sin (Real.pi * t) ^ 2) := by
      intro t; ring
    simp_rw [hsub_eq]
    have hle1 :
        ∫ t in (0 : ℝ)..1, (p.eval (Real.cos (Real.pi * t)) - g t) * (2 * Real.sin (Real.pi * t) ^ 2) ≤ δ := by
      have h1 : ∫ t in (0 : ℝ)..1, (p.eval (Real.cos (Real.pi * t)) - g t) * (2 * Real.sin (Real.pi * t) ^ 2) ≤
          ∫ t in (0 : ℝ)..1, δ * (2 * Real.sin (Real.pi * t) ^ 2) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
        intro t ht
        exact mul_le_mul_of_nonneg_right (abs_le.1 (happrox t ht)).2 (by positivity)
      rw [intervalIntegral.integral_const_mul, integral_satoTate_eq] at h1
      unfold OMA.S_arxiv_2301_12823.satoTateCDF at h1
      simp only [Real.sin_two_pi, mul_one, mul_zero, Real.sin_zero, zero_div, sub_zero, mul_one] at h1
      linarith
    have hge1 :
        -δ ≤ ∫ t in (0 : ℝ)..1, (p.eval (Real.cos (Real.pi * t)) - g t) * (2 * Real.sin (Real.pi * t) ^ 2) := by
      have h1 : ∫ t in (0 : ℝ)..1, (-δ) * (2 * Real.sin (Real.pi * t) ^ 2) ≤
          ∫ t in (0 : ℝ)..1, (p.eval (Real.cos (Real.pi * t)) - g t) * (2 * Real.sin (Real.pi * t) ^ 2) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
        intro t ht
        exact mul_le_mul_of_nonneg_right (abs_le.1 (happrox t ht)).1 (by positivity)
      rw [intervalIntegral.integral_const_mul, integral_satoTate_eq] at h1
      unfold OMA.S_arxiv_2301_12823.satoTateCDF at h1
      simp only [Real.sin_two_pi, mul_one, mul_zero, Real.sin_zero, zero_div, sub_zero, mul_one] at h1
      linarith
    exact abs_le.2 ⟨hge1, hle1⟩
  have h1 := abs_le.1 hint_diff
  rw [abs_le]
  constructor <;> linarith

lemma exists_lower_poly (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ (g : ℝ → ℝ) (p : Polynomial ℝ),
      (∀ t : ℝ, 0 ≤ g t ∧ g t ≤ 1) ∧
      (∀ t : ℝ, g t ≤ (if t ∈ Set.Icc a b then (1 : ℝ) else 0)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval (Real.cos (Real.pi * t)) - g t| ≤ δ) ∧
      |(∫ t in (0 : ℝ)..1, p.eval (Real.cos (Real.pi * t)) * (2 * Real.sin (Real.pi * t) ^ 2)) -
        (OMA.S_arxiv_2301_12823.satoTateCDF b - OMA.S_arxiv_2301_12823.satoTateCDF a)| ≤ 4 * η + δ := by
  let g : ℝ → ℝ := fun t => max 0 (min 1 (min ((t - a) / η) ((b - t) / η)))
  have hg_cont : Continuous g := by
    change Continuous (fun t => max 0 (min 1 (min ((t - a) / η) ((b - t) / η))))
    fun_prop
  have hg_bounds : ∀ t : ℝ, 0 ≤ g t ∧ g t ≤ 1 := by
    intro t
    dsimp [g]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hg_zero_left : ∀ t : ℝ, t ≤ a → g t = 0 := by
    intro t ht
    dsimp [g]
    have h1 : (t - a) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h1))
  have hg_zero_right : ∀ t : ℝ, b ≤ t → g t = 0 := by
    intro t ht
    dsimp [g]
    have h1 : (b - t) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) h1))
  have hg_le_ind : ∀ t : ℝ, g t ≤ (if t ∈ Set.Icc a b then (1 : ℝ) else 0) := by
    intro t
    split_ifs with ht
    · exact (hg_bounds t).2
    · have hnot : t < a ∨ b < t := by
        by_contra h
        push Not at h
        exact ht h
      rcases hnot with hlt | hgt
      · rw [hg_zero_left t hlt.le]
      · rw [hg_zero_right t hgt.le]
  have hg_int_le :
      ∫ t in (0 : ℝ)..1, g t * (2 * Real.sin (Real.pi * t) ^ 2) ≤
        OMA.S_arxiv_2301_12823.satoTateCDF b - OMA.S_arxiv_2301_12823.satoTateCDF a := by
    have hsplit :
        ∫ t in (0 : ℝ)..1, g t * (2 * Real.sin (Real.pi * t) ^ 2) =
        (∫ t in (0 : ℝ)..a, g t * (2 * Real.sin (Real.pi * t) ^ 2)) +
        (∫ t in a..b, g t * (2 * Real.sin (Real.pi * t) ^ 2)) +
        (∫ t in b..1, g t * (2 * Real.sin (Real.pi * t) ^ 2)) := by
      have hi1 := Continuous.intervalIntegrable (μ := MeasureTheory.volume) (u := fun t => g t * (2 * Real.sin (Real.pi * t) ^ 2)) (by fun_prop) 0 a
      have hi2 := Continuous.intervalIntegrable (μ := MeasureTheory.volume) (u := fun t => g t * (2 * Real.sin (Real.pi * t) ^ 2)) (by fun_prop) a b
      have hi3 := Continuous.intervalIntegrable (μ := MeasureTheory.volume) (u := fun t => g t * (2 * Real.sin (Real.pi * t) ^ 2)) (by fun_prop) b 1
      have hi12 := Continuous.intervalIntegrable (μ := MeasureTheory.volume) (u := fun t => g t * (2 * Real.sin (Real.pi * t) ^ 2)) (by fun_prop) 0 b
      rw [← intervalIntegral.integral_add_adjacent_intervals hi12 hi3,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hleft0 : ∫ t in (0 : ℝ)..a, g t * (2 * Real.sin (Real.pi * t) ^ 2) = 0 := by
      trans (∫ _t in (0 : ℝ)..a, (0 : ℝ))
      · apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le ha] at ht
        simp [hg_zero_left t ht.2]
      · simp
    have hright0 : ∫ t in b..1, g t * (2 * Real.sin (Real.pi * t) ^ 2) = 0 := by
      trans (∫ _t in b..1, (0 : ℝ))
      · apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hb] at ht
        simp [hg_zero_right t ht.1]
      · simp
    have hmid :
        ∫ t in a..b, g t * (2 * Real.sin (Real.pi * t) ^ 2) ≤
          OMA.S_arxiv_2301_12823.satoTateCDF b - OMA.S_arxiv_2301_12823.satoTateCDF a := by
      rw [← integral_satoTate_eq a b]
      apply intervalIntegral.integral_mono_on hab
        (Continuous.intervalIntegrable (by fun_prop) a b)
        (Continuous.intervalIntegrable (by fun_prop) a b)
      intro t _
      have h2 := (hg_bounds t).2
      have hs : 0 ≤ 2 * Real.sin (Real.pi * t) ^ 2 := by positivity
      nlinarith
    linarith
  have hg_int_ge :
      (OMA.S_arxiv_2301_12823.satoTateCDF b - OMA.S_arxiv_2301_12823.satoTateCDF a) - 4 * η ≤
        ∫ t in (0 : ℝ)..1, g t * (2 * Real.sin (Real.pi * t) ^ 2) := by
    by_cases hsmall : b - a ≤ 2 * η
    · have h1 : OMA.S_arxiv_2301_12823.satoTateCDF b - OMA.S_arxiv_2301_12823.satoTateCDF a ≤ 4 * η := by
        calc OMA.S_arxiv_2301_12823.satoTateCDF b - OMA.S_arxiv_2301_12823.satoTateCDF a
            ≤ 2 * (b - a) := satoTateCDF_sub_le hab
          _ ≤ 4 * η := by linarith
      have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, g t * (2 * Real.sin (Real.pi * t) ^ 2) := by
        apply intervalIntegral.integral_nonneg (by norm_num)
        intro t _
        exact mul_nonneg (hg_bounds t).1 (by positivity)
      linarith
    · push Not at hsmall
      have ha1 : 0 ≤ a + η := by linarith
      have hab1 : a + η ≤ b - η := by linarith
      have hb1 : b - η ≤ 1 := by linarith
      have hsplit :
          ∫ t in (0 : ℝ)..1, g t * (2 * Real.sin (Real.pi * t) ^ 2) =
          (∫ t in (0 : ℝ)..(a + η), g t * (2 * Real.sin (Real.pi * t) ^ 2)) +
          (∫ t in (a + η)..(b - η), g t * (2 * Real.sin (Real.pi * t) ^ 2)) +
          (∫ t in (b - η)..1, g t * (2 * Real.sin (Real.pi * t) ^ 2)) := by
        have hi1 := Continuous.intervalIntegrable (μ := MeasureTheory.volume) (u := fun t => g t * (2 * Real.sin (Real.pi * t) ^ 2)) (by fun_prop) 0 (a + η)
        have hi2 := Continuous.intervalIntegrable (μ := MeasureTheory.volume) (u := fun t => g t * (2 * Real.sin (Real.pi * t) ^ 2)) (by fun_prop) (a + η) (b - η)
        have hi3 := Continuous.intervalIntegrable (μ := MeasureTheory.volume) (u := fun t => g t * (2 * Real.sin (Real.pi * t) ^ 2)) (by fun_prop) (b - η) 1
        have hi12 := Continuous.intervalIntegrable (μ := MeasureTheory.volume) (u := fun t => g t * (2 * Real.sin (Real.pi * t) ^ 2)) (by fun_prop) 0 (b - η)
        rw [← intervalIntegral.integral_add_adjacent_intervals hi12 hi3,
          ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have h1 : 0 ≤ ∫ t in (0 : ℝ)..(a + η), g t * (2 * Real.sin (Real.pi * t) ^ 2) :=
        intervalIntegral.integral_nonneg ha1 (fun t _ => mul_nonneg (hg_bounds t).1 (by positivity))
      have h3 : 0 ≤ ∫ t in (b - η)..1, g t * (2 * Real.sin (Real.pi * t) ^ 2) :=
        intervalIntegral.integral_nonneg hb1 (fun t _ => mul_nonneg (hg_bounds t).1 (by positivity))
      have hmid :
          ∫ t in (a + η)..(b - η), g t * (2 * Real.sin (Real.pi * t) ^ 2) =
            OMA.S_arxiv_2301_12823.satoTateCDF (b - η) -
            OMA.S_arxiv_2301_12823.satoTateCDF (a + η) := by
        rw [← integral_satoTate_eq (a + η) (b - η)]
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hab1] at ht
        have hg1 : g t = 1 := by
          dsimp [g]
          have c1 : 1 ≤ (t - a) / η := by rw [le_div_iff₀ hη]; linarith [ht.1]
          have c2 : 1 ≤ (b - t) / η := by rw [le_div_iff₀ hη]; linarith [ht.2]
          rw [min_eq_left (le_min c1 c2)]
          norm_num
        simp [hg1]
      have hda :
          OMA.S_arxiv_2301_12823.satoTateCDF (a + η) - OMA.S_arxiv_2301_12823.satoTateCDF a ≤ 2 * η := by
        simpa using satoTateCDF_sub_le (a := a) (b := a + η) (by linarith)
      have hdb :
          OMA.S_arxiv_2301_12823.satoTateCDF b - OMA.S_arxiv_2301_12823.satoTateCDF (b - η) ≤ 2 * η := by
        simpa using satoTateCDF_sub_le (a := b - η) (b := b) (by linarith)
      linarith
  have hcomp_cont : Continuous (fun u : ℝ => g (Real.arccos u / Real.pi)) :=
    hg_cont.comp (Real.continuous_arccos.div_const Real.pi)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1
    (fun u => g (Real.arccos u / Real.pi)) hcomp_cont.continuousOn δ hδ
  have happrox : ∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval (Real.cos (Real.pi * t)) - g t| ≤ δ := by
    intro t ht
    have hcos_mem : Real.cos (Real.pi * t) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have h1 := (hp (Real.cos (Real.pi * t)) hcos_mem).le
    have harc : Real.arccos (Real.cos (Real.pi * t)) / Real.pi = t := by
      rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le ht.1)
        (by nlinarith [ht.2, Real.pi_pos])]
      exact mul_div_cancel_left₀ t Real.pi_pos.ne'
    simpa [harc] using h1
  refine ⟨g, p, hg_bounds, hg_le_ind, happrox, ?_⟩
  have hint_diff :
      |(∫ t in (0 : ℝ)..1, p.eval (Real.cos (Real.pi * t)) * (2 * Real.sin (Real.pi * t) ^ 2)) -
        (∫ t in (0 : ℝ)..1, g t * (2 * Real.sin (Real.pi * t) ^ 2))| ≤ δ := by
    rw [← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hsub_eq : ∀ t : ℝ,
        p.eval (Real.cos (Real.pi * t)) * (2 * Real.sin (Real.pi * t) ^ 2) -
        g t * (2 * Real.sin (Real.pi * t) ^ 2) =
        (p.eval (Real.cos (Real.pi * t)) - g t) * (2 * Real.sin (Real.pi * t) ^ 2) := by
      intro t; ring
    simp_rw [hsub_eq]
    have hle1 :
        ∫ t in (0 : ℝ)..1, (p.eval (Real.cos (Real.pi * t)) - g t) * (2 * Real.sin (Real.pi * t) ^ 2) ≤ δ := by
      have h1 : ∫ t in (0 : ℝ)..1, (p.eval (Real.cos (Real.pi * t)) - g t) * (2 * Real.sin (Real.pi * t) ^ 2) ≤
          ∫ t in (0 : ℝ)..1, δ * (2 * Real.sin (Real.pi * t) ^ 2) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
        intro t ht
        exact mul_le_mul_of_nonneg_right (abs_le.1 (happrox t ht)).2 (by positivity)
      rw [intervalIntegral.integral_const_mul, integral_satoTate_eq] at h1
      unfold OMA.S_arxiv_2301_12823.satoTateCDF at h1
      simp only [Real.sin_two_pi, mul_one, mul_zero, Real.sin_zero, zero_div, sub_zero, mul_one] at h1
      linarith
    have hge1 :
        -δ ≤ ∫ t in (0 : ℝ)..1, (p.eval (Real.cos (Real.pi * t)) - g t) * (2 * Real.sin (Real.pi * t) ^ 2) := by
      have h1 : ∫ t in (0 : ℝ)..1, (-δ) * (2 * Real.sin (Real.pi * t) ^ 2) ≤
          ∫ t in (0 : ℝ)..1, (p.eval (Real.cos (Real.pi * t)) - g t) * (2 * Real.sin (Real.pi * t) ^ 2) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
        intro t ht
        exact mul_le_mul_of_nonneg_right (abs_le.1 (happrox t ht)).1 (by positivity)
      rw [intervalIntegral.integral_const_mul, integral_satoTate_eq] at h1
      unfold OMA.S_arxiv_2301_12823.satoTateCDF at h1
      simp only [Real.sin_two_pi, mul_one, mul_zero, Real.sin_zero, zero_div, sub_zero, mul_one] at h1
      linarith
    exact abs_le.2 ⟨hge1, hle1⟩
  have h1 := abs_le.1 hint_diff
  rw [abs_le]
  constructor <;> linarith

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2301_12823.main := by
  classical
  intro h1 h2 A B hdisc hncm s hs lo hi hbox
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : Fin s → ℝ := fun i =>
    OMA.S_arxiv_2301_12823.satoTateCDF (hi i) - OMA.S_arxiv_2301_12823.satoTateCDF (lo i)
  have hM_bounds : ∀ i : Fin s, 0 ≤ M i ∧ M i ≤ 1 := by
    intro i
    refine ⟨satoTateCDF_sub_nonneg (hbox i).2.1, ?_⟩
    have h01 : OMA.S_arxiv_2301_12823.satoTateCDF 1 - OMA.S_arxiv_2301_12823.satoTateCDF 0 = 1 := by
      unfold OMA.S_arxiv_2301_12823.satoTateCDF
      simp [Real.sin_two_pi]
    have ha := satoTateCDF_sub_nonneg (hbox i).1
    have hb := satoTateCDF_sub_nonneg (hbox i).2.2
    dsimp [M]
    linarith
  let C : ℝ := (s : ℝ) * (2 : ℝ) ^ s
  have hCpos : 0 < C := mul_pos (Nat.cast_pos.2 hs) (by positivity)
  let δ : ℝ := min (1 / 10) (ε / (12 * C))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ1 : δ ≤ 1 / 10 := min_le_left _ _
  have hCδ : C * δ ≤ ε / 12 := by
    have : δ ≤ ε / (12 * C) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left this hCpos.le
    calc C * δ ≤ C * (ε / (12 * C)) := hmul
      _ = ε / 12 := by field_simp [hCpos.ne']
  have hup_ex : ∀ i : Fin s, ∃ (g : ℝ → ℝ) (p : Polynomial ℝ),
      (∀ t : ℝ, 0 ≤ g t ∧ g t ≤ 1) ∧
      (∀ t ∈ Set.Icc (lo i) (hi i), g t = 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval (Real.cos (Real.pi * t)) - g t| ≤ δ) ∧
      |(∫ t in (0 : ℝ)..1, p.eval (Real.cos (Real.pi * t)) * (2 * Real.sin (Real.pi * t) ^ 2)) -
        M i| ≤ 5 * δ := by
    intro i
    obtain ⟨g, p, hg1, hg2, hp1, hp2⟩ := exists_upper_poly (lo i) (hi i)
      (hbox i).1 (hbox i).2.1 (hbox i).2.2 δ δ hδ hδ
    exact ⟨g, p, hg1, hg2, hp1, by dsimp [M]; linarith⟩
  choose gup Pup hgup1 hgup2 hPup1 hPup2 using hup_ex
  have hlo_ex : ∀ i : Fin s, ∃ (g : ℝ → ℝ) (p : Polynomial ℝ),
      (∀ t : ℝ, 0 ≤ g t ∧ g t ≤ 1) ∧
      (∀ t : ℝ, g t ≤ (if t ∈ Set.Icc (lo i) (hi i) then (1 : ℝ) else 0)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval (Real.cos (Real.pi * t)) - g t| ≤ δ) ∧
      |(∫ t in (0 : ℝ)..1, p.eval (Real.cos (Real.pi * t)) * (2 * Real.sin (Real.pi * t) ^ 2)) -
        M i| ≤ 5 * δ := by
    intro i
    obtain ⟨g, p, hg1, hg2, hp1, hp2⟩ := exists_lower_poly (lo i) (hi i)
      (hbox i).1 (hbox i).2.1 (hbox i).2.2 δ δ hδ hδ
    exact ⟨g, p, hg1, hg2, hp1, by dsimp [M]; linarith⟩
  choose glo Plo hglo1 hglo2 hPlo1 hPlo2 using hlo_ex
  let Iup : Fin s → ℝ := fun i =>
    ∫ t in (0 : ℝ)..1, (Pup i).eval (Real.cos (Real.pi * t)) * (2 * Real.sin (Real.pi * t) ^ 2)
  let Ilo : Fin s → ℝ := fun i =>
    ∫ t in (0 : ℝ)..1, (Plo i).eval (Real.cos (Real.pi * t)) * (2 * Real.sin (Real.pi * t) ^ 2)
  have hIup_prod : |∏ i : Fin s, Iup i - ∏ i : Fin s, M i| ≤ 5 * C * δ := by
    have h1 := prod_sub_abs_le s Iup M (5 * δ) (by linarith)
      (fun i => by
        have hd := abs_le.1 (hPup2 i)
        have hm := hM_bounds i
        rw [abs_le]; constructor <;> linarith)
      (fun i => by
        have hm := hM_bounds i
        rw [abs_le]; constructor <;> linarith)
      hPup2
    dsimp [C]
    linarith
  have hIlo_prod : |∏ i : Fin s, Ilo i - ∏ i : Fin s, M i| ≤ 5 * C * δ := by
    have h1 := prod_sub_abs_le s Ilo M (5 * δ) (by linarith)
      (fun i => by
        have hd := abs_le.1 (hPlo2 i)
        have hm := hM_bounds i
        rw [abs_le]; constructor <;> linarith)
      (fun i => by
        have hm := hM_bounds i
        rw [abs_le]; constructor <;> linarith)
      hPlo2
    dsimp [C]
    linarith
  have hlim_up := tendsto_cesaro_prod_poly h1 h2 A B hdisc hncm s Pup
  have hlim_lo := tendsto_cesaro_prod_poly h1 h2 A B hdisc hncm s Plo
  rw [Metric.tendsto_atTop] at hlim_up hlim_lo
  obtain ⟨N1, hN1⟩ := hlim_up (ε / 4) (by linarith)
  obtain ⟨N2, hN2⟩ := hlim_lo (ε / 4) (by linarith)
  refine ⟨max 1 (max N1 N2), fun K hK => ?_⟩
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
  have hKN1 : N1 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hKN2 : N2 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hbox_eq :
      OMA.S_arxiv_2301_12823.boxFrequency (OMA.S_arxiv_2301_12823.angle A B) lo hi K =
      (∑ k ∈ Finset.range K,
        if ∀ i : Fin s, OMA.S_arxiv_2301_12823.angle A B (k + i.val) ∈ Set.Icc (lo i) (hi i)
        then (1 : ℝ) else 0) / (K : ℝ) := by
    unfold OMA.S_arxiv_2301_12823.boxFrequency
    congr 1
    rw [Finset.sum_boole]
  have hpt_up : ∀ k : ℕ,
      (if ∀ i : Fin s, OMA.S_arxiv_2301_12823.angle A B (k + i.val) ∈ Set.Icc (lo i) (hi i)
        then (1 : ℝ) else 0) ≤
      (∏ i : Fin s,
        (Pup i).eval (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val)))) + C * δ := by
    intro k
    have hind_le :
        (if ∀ i : Fin s, OMA.S_arxiv_2301_12823.angle A B (k + i.val) ∈ Set.Icc (lo i) (hi i)
          then (1 : ℝ) else 0) ≤
        ∏ i : Fin s, gup i (OMA.S_arxiv_2301_12823.angle A B (k + i.val)) := by
      split_ifs with hmem
      · have hprod1 : ∏ i : Fin s, gup i (OMA.S_arxiv_2301_12823.angle A B (k + i.val)) = 1 :=
          Finset.prod_eq_one (fun i _ => hgup2 i _ (hmem i))
        linarith
      · exact Finset.prod_nonneg (fun i _ => (hgup1 i _).1)
    have hdiff := prod_sub_abs_le s
      (fun i => (Pup i).eval (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val))))
      (fun i => gup i (OMA.S_arxiv_2301_12823.angle A B (k + i.val)))
      δ hδ.le
      (fun i => by
        have ht := angle_mem_Icc A B (k + i.val)
        have hd := abs_le.1 (hPup1 i _ ht)
        have hg := hgup1 i (OMA.S_arxiv_2301_12823.angle A B (k + i.val))
        rw [abs_le]; constructor <;> linarith)
      (fun i => by
        have hg := hgup1 i (OMA.S_arxiv_2301_12823.angle A B (k + i.val))
        rw [abs_le]; constructor <;> linarith)
      (fun i => hPup1 i _ (angle_mem_Icc A B (k + i.val)))
    have hdiff' := abs_le.1 hdiff
    dsimp [C]
    linarith
  have hpt_lo : ∀ k : ℕ,
      (∏ i : Fin s,
        (Plo i).eval (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val)))) - C * δ ≤
      (if ∀ i : Fin s, OMA.S_arxiv_2301_12823.angle A B (k + i.val) ∈ Set.Icc (lo i) (hi i)
        then (1 : ℝ) else 0) := by
    intro k
    have hgle_ind :
        ∏ i : Fin s, glo i (OMA.S_arxiv_2301_12823.angle A B (k + i.val)) ≤
        (if ∀ i : Fin s, OMA.S_arxiv_2301_12823.angle A B (k + i.val) ∈ Set.Icc (lo i) (hi i)
          then (1 : ℝ) else 0) := by
      split_ifs with hmem
      · exact Finset.prod_le_one (fun i _ => (hglo1 i _).1) (fun i _ => (hglo1 i _).2)
      · push Not at hmem
        obtain ⟨i0, hi0⟩ := hmem
        have hzero : glo i0 (OMA.S_arxiv_2301_12823.angle A B (k + i0.val)) = 0 := by
          have h1 := (hglo1 i0 (OMA.S_arxiv_2301_12823.angle A B (k + i0.val))).1
          have h2 := hglo2 i0 (OMA.S_arxiv_2301_12823.angle A B (k + i0.val))
          simp only [hi0, ↓reduceIte] at h2
          linarith
        have hprod0 : ∏ i : Fin s, glo i (OMA.S_arxiv_2301_12823.angle A B (k + i.val)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) hzero
        linarith
    have hdiff := prod_sub_abs_le s
      (fun i => (Plo i).eval (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val))))
      (fun i => glo i (OMA.S_arxiv_2301_12823.angle A B (k + i.val)))
      δ hδ.le
      (fun i => by
        have ht := angle_mem_Icc A B (k + i.val)
        have hd := abs_le.1 (hPlo1 i _ ht)
        have hg := hglo1 i (OMA.S_arxiv_2301_12823.angle A B (k + i.val))
        rw [abs_le]; constructor <;> linarith)
      (fun i => by
        have hg := hglo1 i (OMA.S_arxiv_2301_12823.angle A B (k + i.val))
        rw [abs_le]; constructor <;> linarith)
      (fun i => hPlo1 i _ (angle_mem_Icc A B (k + i.val)))
    have hdiff' := abs_le.1 hdiff
    dsimp [C]
    linarith
  have havg_up :
      OMA.S_arxiv_2301_12823.boxFrequency (OMA.S_arxiv_2301_12823.angle A B) lo hi K ≤
      (∑ k ∈ Finset.range K,
        ∏ i : Fin s,
          (Pup i).eval (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val)))) / (K : ℝ) +
      C * δ := by
    rw [hbox_eq]
    have hsum :
        ∑ k ∈ Finset.range K,
          (if ∀ i : Fin s, OMA.S_arxiv_2301_12823.angle A B (k + i.val) ∈ Set.Icc (lo i) (hi i)
            then (1 : ℝ) else 0) ≤
        (∑ k ∈ Finset.range K,
          ∏ i : Fin s,
            (Pup i).eval (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val)))) +
        (K : ℝ) * (C * δ) := by
      calc ∑ k ∈ Finset.range K,
            (if ∀ i : Fin s, OMA.S_arxiv_2301_12823.angle A B (k + i.val) ∈ Set.Icc (lo i) (hi i)
              then (1 : ℝ) else 0)
          ≤ ∑ k ∈ Finset.range K,
              ((∏ i : Fin s,
                (Pup i).eval (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val)))) +
                C * δ) := Finset.sum_le_sum (fun k _ => hpt_up k)
        _ = (∑ k ∈ Finset.range K,
              ∏ i : Fin s,
                (Pup i).eval (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val)))) +
            (K : ℝ) * (C * δ) := by
              rw [Finset.sum_add_distrib]
              simp
    have hdiv := div_le_div_of_nonneg_right hsum hKpos.le
    rw [add_div, mul_div_cancel_left₀ _ hKpos.ne'] at hdiv
    exact hdiv
  have havg_lo :
      (∑ k ∈ Finset.range K,
        ∏ i : Fin s,
          (Plo i).eval (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val)))) / (K : ℝ) -
      C * δ ≤
      OMA.S_arxiv_2301_12823.boxFrequency (OMA.S_arxiv_2301_12823.angle A B) lo hi K := by
    rw [hbox_eq]
    have hsum :
        (∑ k ∈ Finset.range K,
          ∏ i : Fin s,
            (Plo i).eval (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val)))) -
        (K : ℝ) * (C * δ) ≤
        ∑ k ∈ Finset.range K,
          (if ∀ i : Fin s, OMA.S_arxiv_2301_12823.angle A B (k + i.val) ∈ Set.Icc (lo i) (hi i)
            then (1 : ℝ) else 0) := by
      calc (∑ k ∈ Finset.range K,
            ∏ i : Fin s,
              (Plo i).eval (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val)))) -
          (K : ℝ) * (C * δ)
          = ∑ k ∈ Finset.range K,
              ((∏ i : Fin s,
                (Plo i).eval (Real.cos (Real.pi * OMA.S_arxiv_2301_12823.angle A B (k + i.val)))) -
                C * δ) := by
              rw [Finset.sum_sub_distrib]
              simp
        _ ≤ ∑ k ∈ Finset.range K,
              (if ∀ i : Fin s, OMA.S_arxiv_2301_12823.angle A B (k + i.val) ∈ Set.Icc (lo i) (hi i)
                then (1 : ℝ) else 0) := Finset.sum_le_sum (fun k _ => hpt_lo k)
    have hdiv := div_le_div_of_nonneg_right hsum hKpos.le
    rw [sub_div, mul_div_cancel_left₀ _ hKpos.ne'] at hdiv
    exact hdiv
  have hup_close := abs_lt.1 (by simpa [Real.dist_eq, Iup] using hN1 K hKN1)
  have hlo_close := abs_lt.1 (by simpa [Real.dist_eq, Ilo] using hN2 K hKN2)
  have hIup_d := abs_le.1 hIup_prod
  have hIlo_d := abs_le.1 hIlo_prod
  rw [Real.dist_eq, abs_lt]
  constructor <;> dsimp [M] at * <;> linarith

end OMA.R_arxiv_2301_12823_R1
