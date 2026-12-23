import OMAReductions.R_arxiv_2502_17274_R1_H1_R1

open Polynomial Finset Set Filter
open scoped BigOperators

namespace OMA.P_arxiv_2502_17274_R1_H1_R1_H1

open OMA.S_arxiv_2502_17274

private noncomputable def PPoly (m : ℕ) (a : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (m + 1),
    C (((-1 : ℝ) ^ k * (a + ((m - k : ℕ) : ℝ)) ^ k) / (k.factorial : ℝ)) * X ^ (m - k)

private lemma PPoly_zero_eq (a : ℝ) : PPoly 0 a = 1 := by
  simp [PPoly]

private lemma PPoly_one_eq (a : ℝ) : PPoly 1 a = X - C a := by
  simp [PPoly, Finset.sum_range_succ, sub_eq_add_neg]

private lemma PPoly_monic_and_natDegree (m : ℕ) (a : ℝ) :
    (PPoly m a).Monic ∧ (PPoly m a).natDegree = m := by
  cases m with
  | zero =>
    rw [PPoly_zero_eq]
    exact ⟨monic_one, natDegree_one⟩
  | succ m =>
    have hsplit : PPoly (m + 1) a = X ^ (m + 1) +
        ∑ j ∈ Finset.range (m + 1),
          C (((-1 : ℝ) ^ (j + 1) * (a + ((m - j : ℕ) : ℝ)) ^ (j + 1)) / ((j + 1).factorial : ℝ)) *
            X ^ (m - j) := by
      unfold PPoly
      rw [Finset.sum_range_succ']
      simp [add_comm]
    set tail : ℝ[X] := ∑ j ∈ Finset.range (m + 1),
      C (((-1 : ℝ) ^ (j + 1) * (a + ((m - j : ℕ) : ℝ)) ^ (j + 1)) / ((j + 1).factorial : ℝ)) *
        X ^ (m - j)
    have htail_deg : tail.natDegree < m + 1 := by
      have hle : tail.natDegree ≤ m := by
        refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
        exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le m j)
      omega
    have hlt_deg : tail.degree < (X ^ (m + 1) : ℝ[X]).degree := by
      rw [degree_X_pow]
      by_cases ht : tail = 0
      · rw [ht, degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree ht]
        exact_mod_cast htail_deg
    rw [hsplit]
    refine ⟨(monic_X_pow (m + 1)).add_of_left hlt_deg, ?_⟩
    rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using htail_deg),
      natDegree_X_pow]

private lemma PPoly_eval_zero (m : ℕ) (a : ℝ) :
    (PPoly m a).eval 0 = (-1 : ℝ) ^ m * a ^ m / (m.factorial : ℝ) := by
  unfold PPoly
  rw [eval_finsetSum, Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.range m,
      (C (((-1 : ℝ) ^ k * (a + ((m - k : ℕ) : ℝ)) ^ k) / (k.factorial : ℝ)) * X ^ (m - k)).eval 0 = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    simp [zero_pow (by omega : m - k ≠ 0)]
  rw [hzero, zero_add]
  simp

private lemma PPoly_at_zero (m : ℕ) : PPoly (m + 1) 0 = X * PPoly m 1 := by
  unfold PPoly
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have hlast : C (((-1 : ℝ) ^ (m + 1) * (0 + ((m + 1 - (m + 1) : ℕ) : ℝ)) ^ (m + 1)) /
      ((m + 1).factorial : ℝ)) * X ^ (m + 1 - (m + 1)) = 0 := by
    simp [zero_pow (Nat.succ_ne_zero m)]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have harg : (0 : ℝ) + ((m + 1 - k : ℕ) : ℝ) = 1 + ((m - k : ℕ) : ℝ) := by
    have : m + 1 - k = (m - k) + 1 := by omega
    rw [this]
    push_cast
    ring
  have hpow : (X : ℝ[X]) ^ (m + 1 - k) = X * X ^ (m - k) := by
    rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ']
  rw [harg, hpow]
  ring

private lemma hasDerivAt_PPoly_eval (m : ℕ) (u a : ℝ) :
    HasDerivAt (fun t : ℝ => (PPoly (m + 1) t).eval u) (-(PPoly m a).eval u) a := by
  have heq : (fun t : ℝ => (PPoly (m + 1) t).eval u) = fun t =>
      ∑ k ∈ Finset.range (m + 2),
        ((-1 : ℝ) ^ k * (t + ((m + 1 - k : ℕ) : ℝ)) ^ k / (k.factorial : ℝ)) * u ^ (m + 1 - k) := by
    ext t
    simp [PPoly, eval_finsetSum]
  rw [heq]
  have hsum : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (m + 2),
        ((-1 : ℝ) ^ k * (t + ((m + 1 - k : ℕ) : ℝ)) ^ k / (k.factorial : ℝ)) * u ^ (m + 1 - k))
      (∑ k ∈ Finset.range (m + 2),
        ((-1 : ℝ) ^ k * ((k : ℝ) * (a + ((m + 1 - k : ℕ) : ℝ)) ^ (k - 1)) / (k.factorial : ℝ)) *
          u ^ (m + 1 - k)) a := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => t + ((m + 1 - k : ℕ) : ℝ)) 1 a :=
      (hasDerivAt_id a).add_const _
    have h2 : HasDerivAt (fun t : ℝ => (t + ((m + 1 - k : ℕ) : ℝ)) ^ k)
        ((k : ℝ) * (a + ((m + 1 - k : ℕ) : ℝ)) ^ (k - 1) * 1) a :=
      h1.pow k
    rw [mul_one] at h2
    exact ((h2.const_mul ((-1 : ℝ) ^ k)).div_const (k.factorial : ℝ)).mul_const (u ^ (m + 1 - k))
  convert hsum using 1
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
  simp only [PPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsub : m + 1 - (r + 1) = m - r := by omega
  rw [hsub, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  have hrpos : ((r : ℝ) + 1) ≠ 0 := by positivity
  have hrfac : (r.factorial : ℝ) ≠ 0 := by positivity
  rw [pow_succ']
  field_simp [hrpos, hrfac]

private lemma strict_mono_deriv_step {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hpos : ∀ t ∈ Set.Ioo a b, 0 < c * f' t) :
    c * f a < c * f b := by
  let g : ℝ → ℝ := fun t => c * f t
  have hgd : ∀ t ∈ Set.Icc a b, HasDerivAt g (c * f' t) t :=
    fun t ht => (hd t ht).const_mul c
  have hcont : ContinuousOn g (Set.Icc a b) :=
    fun t ht => (hgd t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Set.Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hgd t (Set.Ioo_subset_Icc_self ht)).deriv]
    exact hpos t ht
  exact hmono (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab

private lemma eq_prod_of_monic_roots (p : ℝ[X]) (m : ℕ) (hmon : p.Monic) (hdeg : p.natDegree = m)
    (r : ℕ → ℝ) (hr_inc : ∀ i j, i < j → j < m → r i < r j)
    (hr_root : ∀ i < m, p.eval (r i) = 0) :
    p = ∏ i ∈ Finset.range m, (X - C (r i)) := by
  let q : ℝ[X] := ∏ i ∈ Finset.range m, (X - C (r i))
  have hq_mon : q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (r i)
  have hq_deg : q.natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (r i)]
    simp
  by_contra hne
  have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (p - q).natDegree < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exfalso
      have hp1 : p = 1 := eq_one_of_monic_natDegree_zero hmon hdeg
      have hq1 : q = 1 := eq_one_of_monic_natDegree_zero hq_mon hq_deg
      exact hne (hp1.trans hq1.symm)
    · rw [natDegree_lt_iff_degree_lt hsub_ne, degree_lt_iff_coeff_zero]
      intro k hk
      rw [coeff_sub]
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [← hdeg, hmon.coeff_natDegree, hdeg, ← hq_deg, hq_mon.coeff_natDegree, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
          sub_self]
  let S : Finset ℝ := (Finset.range m).image r
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' : i < m := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj' : j < m := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hr_inc i j h hj').ne
    · exact h
    · exact absurd hij (hr_inc j i h hi').ne'
  have hSsub : S.val ⊆ (p - q).roots := by
    refine Multiset.subset_iff.mpr fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
    have hi' : i < m := Finset.mem_range.mp hi
    rw [mem_roots hsub_ne, IsRoot.def, eval_sub, hr_root i hi']
    have hq0 : q.eval (r i) = 0 := by
      simp only [q, eval_prod]
      exact Finset.prod_eq_zero hi (by simp)
    rw [hq0, sub_zero]
  have hle := card_le_degree_of_subset_roots hSsub
  rw [hScard] at hle
  omega

private lemma sign_prod_eval {m k : ℕ} (_hk : k ≤ m) (r : ℕ → ℝ) (u : ℝ)
    (hlo : ∀ j < k, r j < u) (hhi : ∀ j, k ≤ j → j < m → u < r j) :
    0 < (-1 : ℝ) ^ (m - k) * (∏ j ∈ Finset.range m, (X - C (r j))).eval u := by
  rw [eval_prod]
  have hrewrite : (-1 : ℝ) ^ (m - k) * ∏ j ∈ Finset.range m, (X - C (r j)).eval u =
      ∏ j ∈ Finset.range m, (if j < k then u - r j else r j - u) := by
    have hcard : ((Finset.range m).filter (fun j => ¬ j < k)).card = m - k := by
      have heq : (Finset.range m).filter (fun j => ¬ j < k) = Finset.Ico k m := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, not_lt]
        tauto
      rw [heq, Nat.card_Ico]
    have hsign : (-1 : ℝ) ^ (m - k) = ∏ j ∈ Finset.range m, (if j < k then (1 : ℝ) else -1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range m) (fun j => j < k)]
      have h1 : ∏ j ∈ (Finset.range m).filter (fun j => j < k), (if j < k then (1 : ℝ) else -1) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        simp [(Finset.mem_filter.mp hj).2]
      have h2 : ∏ j ∈ (Finset.range m).filter (fun j => ¬ j < k), (if j < k then (1 : ℝ) else -1) =
          (-1 : ℝ) ^ (m - k) := by
        have hcongr : ∏ j ∈ (Finset.range m).filter (fun j => ¬ j < k), (if j < k then (1 : ℝ) else -1) =
            ∏ _j ∈ (Finset.range m).filter (fun j => ¬ j < k), (-1 : ℝ) :=
          Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        rw [hcongr, Finset.prod_const, hcard]
      rw [h1, one_mul, h2]
    rw [hsign, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [eval_sub, eval_X, eval_C]
    split_ifs <;> ring
  rw [hrewrite]
  refine Finset.prod_pos fun j hj => ?_
  have hjm : j < m := Finset.mem_range.mp hj
  split_ifs with hjk
  · linarith [hlo j hjk]
  · linarith [hhi j (Nat.le_of_not_lt hjk) hjm]

private lemma ivt_sign {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a < b)
    (h : g a * g b < 0) : ∃ x : ℝ, a < x ∧ x < b ∧ g x = 0 := by
  rcases lt_or_ge (g a) 0 with ha | ha
  · have hb : 0 < g b := pos_of_mul_neg_right h ha.le
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo hab.le hg.continuousOn ⟨ha, hb⟩
    exact ⟨x, hx.1, hx.2, hx0⟩
  · have hb : g b < 0 := neg_of_mul_neg_right h ha
    have ha' : 0 < g a := lt_of_le_of_ne ha fun h0 => by
      rw [← h0, zero_mul] at h
      exact lt_irrefl _ h
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' hab.le hg.continuousOn ⟨hb, ha'⟩
    exact ⟨x, hx.1, hx.2, hx0⟩

private lemma exists_large_pos_of_monic (p : ℝ[X]) (hmon : p.Monic) (B : ℝ) :
    ∃ M : ℝ, B < M ∧ 0 < p.eval M := by
  by_cases hd : p.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hmon hd]
    exact ⟨B + 1, by linarith, by simp⟩
  · have htend : Tendsto (fun x : ℝ => p.eval x) atTop atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg p
        (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd))
        (by rw [hmon.leadingCoeff]; norm_num)
    have hev : ∀ᶠ x : ℝ in atTop, B < x ∧ 0 < p.eval x :=
      (eventually_gt_atTop B).and (htend.eventually (eventually_gt_atTop 0))
    exact hev.exists

private lemma exists_roots_of_alternating (p : ℝ[X]) (m : ℕ) (_hm : 1 ≤ m)
    (hmon : p.Monic) (hdeg : p.natDegree = m)
    (s : ℕ → ℝ) (hs_inc : ∀ i j, i < j → j < m → s i < s j)
    (hsign : ∀ i < m, 0 < (-1 : ℝ) ^ (m - i) * p.eval (s i)) :
    ∃ r : ℕ → ℝ,
      (∀ i < m, s i < r i) ∧
      (∀ i, i + 1 < m → r i < s (i + 1)) ∧
      (∀ i < m, p.eval (r i) = 0) := by
  obtain ⟨M, hM_gt, hM_pos⟩ := exists_large_pos_of_monic p hmon (s (m - 1))
  let t : ℕ → ℝ := fun i => if i < m then s i else M
  have ht_inc : ∀ i < m, t i < t (i + 1) := by
    intro i hi
    by_cases h1 : i + 1 < m
    · simp only [t, if_pos hi, if_pos h1]
      exact hs_inc i (i + 1) (by omega) h1
    · have him : i = m - 1 := by omega
      simp only [t, if_pos hi, if_neg h1]
      rw [him]
      exact hM_gt
  have ht_sign : ∀ i ≤ m, 0 < (-1 : ℝ) ^ (m - i) * p.eval (t i) := by
    intro i hi
    by_cases h1 : i < m
    · simp only [t, if_pos h1]
      exact hsign i h1
    · have him : i = m := by omega
      simp only [t, if_neg h1]
      rw [him, Nat.sub_self, pow_zero, one_mul]
      exact hM_pos
  have hex : ∀ i : ℕ, ∃ y : ℝ, i < m → t i < y ∧ y < t (i + 1) ∧ p.eval y = 0 := by
    intro i
    by_cases hi : i < m
    · have h1 := ht_sign i hi.le
      have h2 := ht_sign (i + 1) (by omega)
      have he : m - i = (m - (i + 1)) + 1 := by omega
      rw [he] at h1
      have hsq : (-1 : ℝ) ^ (m - (i + 1)) * (-1 : ℝ) ^ (m - (i + 1)) = 1 := by
        rw [← mul_pow]; norm_num
      have hprod : p.eval (t i) * p.eval (t (i + 1)) < 0 := by
        have h12 := mul_pos h1 h2
        have hmul : (-1 : ℝ) ^ (m - (i + 1) + 1) * p.eval (t i) *
            ((-1 : ℝ) ^ (m - (i + 1)) * p.eval (t (i + 1))) =
            -((-1 : ℝ) ^ (m - (i + 1)) * (-1 : ℝ) ^ (m - (i + 1)) *
              (p.eval (t i) * p.eval (t (i + 1)))) := by ring
        rw [hmul, hsq, one_mul] at h12
        linarith
      obtain ⟨y, hy1, hy2, hy0⟩ := ivt_sign p.continuous (ht_inc i hi) hprod
      exact ⟨y, fun _ => ⟨hy1, hy2, hy0⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose r hr using hex
  refine ⟨r, ?_, ?_, ?_⟩
  · intro i hi
    simpa [t, hi] using (hr i hi).1
  · intro i hi
    simpa [t, hi] using (hr i (by omega)).2.1
  · intro i hi
    exact (hr i hi).2.2

private lemma strict_inc_eq_of_image_eq {m : ℕ} {f g : ℕ → ℝ}
    (hf : ∀ i j, i < j → j < m → f i < f j)
    (hg : ∀ i j, i < j → j < m → g i < g j)
    (himg : (Finset.range m).image f = (Finset.range m).image g) :
    ∀ i < m, f i = g i := by
  have hle : ∀ (u v : ℕ → ℝ),
      (∀ i j, i < j → j < m → u i < u j) →
      (∀ i j, i < j → j < m → v i < v j) →
      ((Finset.range m).image u = (Finset.range m).image v) →
      ∀ i < m, u i ≤ v i := by
    intro u v hu hv huv i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      by_contra hlt
      push Not at hlt
      have hv_mem : v i ∈ (Finset.range m).image u := by
        rw [huv]
        exact Finset.mem_image_of_mem v (Finset.mem_range.mpr hi)
      obtain ⟨k, hk, hku⟩ := Finset.mem_image.mp hv_mem
      have hkm : k < m := Finset.mem_range.mp hk
      have hki : k < i := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · linarith
        · linarith [hu i k hgt hkm]
      have hvk : u k ≤ v k := ih k hki hkm
      linarith [hv k i hki hi]
  intro i hi
  exact le_antisymm (hle f g hf hg himg i hi) (hle g f hg hf himg.symm i hi)

private lemma interlace_of_alternating_eq (p : ℝ[X]) (m : ℕ) (hm : 1 ≤ m)
    (α : ℕ → ℝ) (hα_inc : ∀ i j, i < j → j < m → α i < α j)
    (hp : p = ∏ i ∈ Finset.range m, (X - C (α i)))
    (s : ℕ → ℝ) (hs_inc : ∀ i j, i < j → j < m → s i < s j)
    (hsign : ∀ i < m, 0 < (-1 : ℝ) ^ (m - i) * p.eval (s i)) :
    (∀ i < m, s i < α i) ∧ (∀ i, i + 1 < m → α i < s (i + 1)) := by
  have hmon : p.Monic := hp ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i)
  have hdeg : p.natDegree = m := by
    rw [hp, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i)]
    simp
  obtain ⟨r, hr_lo, hr_hi, hr_root⟩ :=
    exists_roots_of_alternating p m hm hmon hdeg s hs_inc hsign
  have hr_inc : ∀ i j, i < j → j < m → r i < r j := by
    intro i j hij hj
    have h1 : r i < s (i + 1) := hr_hi i (by omega)
    have h2 : s j < r j := hr_lo j hj
    rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with heq | hlt
    · rw [heq] at h1; exact h1.trans h2
    · exact h1.trans ((hs_inc (i + 1) j hlt hj).trans h2)
  have hsub : (Finset.range m).image r ⊆ (Finset.range m).image α := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have h0 : p.eval (r i) = 0 := hr_root i (Finset.mem_range.mp hi)
    rw [hp, eval_prod] at h0
    obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp h0
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj0
    exact Finset.mem_image.mpr ⟨j, hj, hj0.symm⟩
  have hcard_r : ((Finset.range m).image r).card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' : i < m := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj' : j < m := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hr_inc i j h hj').ne
    · exact h
    · exact absurd hij (hr_inc j i h hi').ne'
  have hcard_α : ((Finset.range m).image α).card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' : i < m := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj' : j < m := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hα_inc i j h hj').ne
    · exact h
    · exact absurd hij (hα_inc j i h hi').ne'
  have himg : (Finset.range m).image r = (Finset.range m).image α :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_r, hcard_α])
  have heq := strict_inc_eq_of_image_eq hr_inc hα_inc himg
  refine ⟨fun i hi => heq i hi ▸ hr_lo i hi, fun i hi => heq i (by omega) ▸ hr_hi i hi⟩

private lemma PPoly_roots_and_interlacing : ∀ m : ℕ, 1 ≤ m →
    ∃ α : ℝ → ℕ → ℝ,
      (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i j, i < j → j < m → α a i < α a j) ∧
      (∀ a ∈ Set.Ioc (0 : ℝ) 1, 0 < α a 0) ∧
      (α 0 0 = 0) ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, PPoly m a = ∏ i ∈ Finset.range m, (X - C (α a i))) ∧
      (∀ a b, 0 ≤ a → a < b → b ≤ 1 →
        (∀ i < m, α a i < α b i) ∧ (∀ i, i + 1 < m → α b i < α a (i + 1))) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨fun a _ => a, ?_, ?_, ?_, ?_, ?_⟩
    · intro a _ i j hij hj; omega
    · intro a ha; exact ha.1
    · rfl
    · intro a _; simp [PPoly_one_eq]
    · intro a b _ hab _
      exact ⟨fun i hi => hab, fun i hi => by omega⟩
  | succ m hm ih =>
    obtain ⟨β, hβ_inc, hβ_pos, hβ_zero, hβ_fac, hβ_int⟩ := ih
    -- Step 1: for each a in (0, 1], construct roots of PPoly (m+1) a interlacing 0 < β a 0 < ... < β a (m-1)
    have hstep_a : ∀ a : ℝ, ∃ r : ℕ → ℝ, a ∈ Set.Ioc (0 : ℝ) 1 →
        (∀ i j, i < j → j < m + 1 → r i < r j) ∧
        0 < r 0 ∧
        (∀ k < m, r k < β a k ∧ β a k < r (k + 1)) ∧
        PPoly (m + 1) a = ∏ i ∈ Finset.range (m + 1), (X - C (r i)) := by
      intro a
      by_cases ha : a ∈ Set.Ioc (0 : ℝ) 1
      · have ha_pos : 0 < a := ha.1
        have ha_le : a ≤ 1 := ha.2
        let s : ℕ → ℝ := fun i => if i = 0 then 0 else β a (i - 1)
        have hs_inc : ∀ i j, i < j → j < m + 1 → s i < s j := by
          intro i j hij hj
          by_cases hi0 : i = 0
          · subst hi0
            have hj0 : j ≠ 0 := by omega
            simp only [s, if_pos rfl, if_neg hj0]
            have h0pos : 0 < β a 0 := hβ_pos a ha
            rcases eq_or_lt_of_le (show 0 ≤ j - 1 by omega) with heq | hlt
            · rw [← heq]; exact h0pos
            · exact h0pos.trans (hβ_inc a ⟨ha_pos.le, ha_le⟩ 0 (j - 1) hlt (by omega))
          · have hj0 : j ≠ 0 := by omega
            simp only [s, if_neg hi0, if_neg hj0]
            exact hβ_inc a ⟨ha_pos.le, ha_le⟩ (i - 1) (j - 1) (by omega) (by omega)
        have hs_sign : ∀ i < m + 1, 0 < (-1 : ℝ) ^ (m + 1 - i) * (PPoly (m + 1) a).eval (s i) := by
          intro i hi
          by_cases hi0 : i = 0
          · subst hi0
            simp only [s, if_pos rfl, Nat.sub_zero, PPoly_eval_zero]
            have hsq : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
              rw [← mul_pow]; norm_num
            have hrew : (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m + 1) * a ^ (m + 1) / ((m + 1).factorial : ℝ)) =
                a ^ (m + 1) / ((m + 1).factorial : ℝ) := by
              calc (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m + 1) * a ^ (m + 1) / ((m + 1).factorial : ℝ))
                  = ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) * (a ^ (m + 1) / ((m + 1).factorial : ℝ)) := by ring
                _ = a ^ (m + 1) / ((m + 1).factorial : ℝ) := by rw [hsq, one_mul]
            rw [hrew]
            positivity
          · simp only [s, if_neg hi0]
            set k := i - 1
            have hkm : k < m := by omega
            have hsub_eq : m + 1 - i = m - k := by omega
            rw [hsub_eq]
            have hβ_ak_pos : 0 < β a k := by
              rcases Nat.eq_zero_or_pos k with hk0 | hkpos
              · rw [hk0]; exact hβ_pos a ha
              · exact (hβ_pos a ha).trans (hβ_inc a ⟨ha_pos.le, ha_le⟩ 0 k hkpos hkm)
            have hstart_nonneg : 0 ≤ (-1 : ℝ) ^ (m - k) * (PPoly (m + 1) 0).eval (β a k) := by
              rw [PPoly_at_zero, eval_mul, eval_X]
              rcases eq_or_lt_of_le ha_le with rfl | ha_lt
              · rw [hβ_fac 1 ⟨by norm_num, le_rfl⟩, eval_prod]
                have hz : ∏ j ∈ Finset.range m, (X - C (β 1 j)).eval (β 1 k) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_range.mpr hkm) (by simp)
                rw [hz, mul_zero, mul_zero]
              · rw [hβ_fac 1 ⟨by norm_num, le_rfl⟩]
                have hsign1 : 0 < (-1 : ℝ) ^ (m - k) * (∏ j ∈ Finset.range m, (X - C (β 1 j))).eval (β a k) := by
                  refine sign_prod_eval hkm.le (β 1) (β a k) ?_ ?_
                  · intro j hjk
                    have h1 : β 1 j < β a (j + 1) := (hβ_int a 1 ha_pos.le ha_lt le_rfl).2 j (by omega)
                    rcases eq_or_lt_of_le (show j + 1 ≤ k by omega) with heq | hlt
                    · rw [← heq]; exact h1
                    · exact h1.trans (hβ_inc a ⟨ha_pos.le, ha_le⟩ (j + 1) k hlt hkm)
                  · intro j hkj hjm
                    have h1 : β a k < β 1 k := (hβ_int a 1 ha_pos.le ha_lt le_rfl).1 k hkm
                    rcases eq_or_lt_of_le hkj with rfl | hlt
                    · exact h1
                    · exact h1.trans (hβ_inc 1 ⟨by norm_num, le_rfl⟩ k j hlt hjm)
                have hmul := mul_pos hβ_ak_pos hsign1
                linarith
            have hderiv_step : (-1 : ℝ) ^ (m - k) * (PPoly (m + 1) 0).eval (β a k) <
                (-1 : ℝ) ^ (m - k) * (PPoly (m + 1) a).eval (β a k) := by
              refine strict_mono_deriv_step ha_pos
                (fun t _ => hasDerivAt_PPoly_eval m (β a k) t) fun t ht => ?_
              have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans ha_le⟩
              rw [hβ_fac t ht_mem]
              have hexp : m - k = (m - (k + 1)) + 1 := by omega
              have hrew : (-1 : ℝ) ^ (m - k) * -(∏ j ∈ Finset.range m, (X - C (β t j))).eval (β a k) =
                  (-1 : ℝ) ^ (m - (k + 1)) * (∏ j ∈ Finset.range m, (X - C (β t j))).eval (β a k) := by
                rw [hexp, pow_succ]; ring
              rw [hrew]
              refine sign_prod_eval (by omega) (β t) (β a k) ?_ ?_
              · intro j hjk
                have h1 : β t k < β a k := (hβ_int t a ht.1.le ht.2 ha_le).1 k hkm
                rcases eq_or_lt_of_le (show j ≤ k by omega) with rfl | hlt
                · exact h1
                · exact (hβ_inc t ht_mem j k hlt hkm).trans h1
              · intro j hkj hjm
                have h1 : β a k < β t (k + 1) := (hβ_int t a ht.1.le ht.2 ha_le).2 k (by omega)
                rcases eq_or_lt_of_le hkj with rfl | hlt
                · exact h1
                · exact h1.trans (hβ_inc t ht_mem (k + 1) j hlt hjm)
            linarith
        have hmd := PPoly_monic_and_natDegree (m + 1) a
        obtain ⟨r, hr_lo, hr_hi, hr_root⟩ :=
          exists_roots_of_alternating (PPoly (m + 1) a) (m + 1) (by omega) hmd.1 hmd.2 s hs_inc hs_sign
        have hr_inc : ∀ i j, i < j → j < m + 1 → r i < r j := by
          intro i j hij hj
          have h1 : r i < s (i + 1) := hr_hi i (by omega)
          have h2 : s j < r j := hr_lo j hj
          rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with heq | hlt
          · rw [heq] at h1; exact h1.trans h2
          · exact h1.trans ((hs_inc (i + 1) j hlt hj).trans h2)
        refine ⟨r, fun _ => ⟨hr_inc, ?_, ?_, eq_prod_of_monic_roots _ _ hmd.1 hmd.2 r hr_inc hr_root⟩⟩
        · simpa [s] using hr_lo 0 (by omega)
        · intro k hk
          refine ⟨?_, ?_⟩
          · simpa [s] using hr_hi k (by omega)
          · simpa [s] using hr_lo (k + 1) (by omega)
      · exact ⟨fun _ => 0, fun h => absurd h ha⟩
    choose r_pos hr_pos using hstep_a
    let α : ℝ → ℕ → ℝ := fun a i =>
      if a = 0 then (if i = 0 then 0 else β 1 (i - 1)) else r_pos a i
    have hα_zero_eq : ∀ i, α 0 i = if i = 0 then 0 else β 1 (i - 1) := by
      intro i; simp [α]
    have hα_pos_eq : ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ i, α a i = r_pos a i := by
      intro a ha i; simp [α, ha.1.ne']
    have hα_inc : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i j, i < j → j < m + 1 → α a i < α a j := by
      intro a ha i j hij hj
      rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
      · rw [hα_zero_eq, hα_zero_eq]
        by_cases hi0 : i = 0
        · subst hi0
          have hj0 : j ≠ 0 := by omega
          simp only [if_neg hj0]
          have h0pos : 0 < β 1 0 := hβ_pos 1 ⟨by norm_num, le_rfl⟩
          rcases eq_or_lt_of_le (show 0 ≤ j - 1 by omega) with heq | hlt
          · rw [← heq]; exact h0pos
          · exact h0pos.trans (hβ_inc 1 ⟨by norm_num, le_rfl⟩ 0 (j - 1) hlt (by omega))
        · have hj0 : j ≠ 0 := by omega
          simp only [if_neg hi0, if_neg hj0]
          exact hβ_inc 1 ⟨by norm_num, le_rfl⟩ (i - 1) (j - 1) (by omega) (by omega)
      · rw [hα_pos_eq a ⟨ha_pos, ha.2⟩, hα_pos_eq a ⟨ha_pos, ha.2⟩]
        exact (hr_pos a ⟨ha_pos, ha.2⟩).1 i j hij hj
    have hα_fac : ∀ a ∈ Set.Icc (0 : ℝ) 1, PPoly (m + 1) a = ∏ i ∈ Finset.range (m + 1), (X - C (α a i)) := by
      intro a ha
      rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
      · rw [PPoly_at_zero, hβ_fac 1 ⟨by norm_num, le_rfl⟩, Finset.prod_range_succ']
        have hzero_term : (X - C (α 0 0) : ℝ[X]) = X := by simp [hα_zero_eq]
        rw [hzero_term, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        simp [hα_zero_eq]
      · simpa only [hα_pos_eq a ⟨ha_pos, ha.2⟩] using (hr_pos a ⟨ha_pos, ha.2⟩).2.2.2
    -- Step 2: Interlacing between 0 and a in (0, 1]
    have hα_zero_int : ∀ a ∈ Set.Ioc (0 : ℝ) 1,
        (∀ i < m + 1, α 0 i < α a i) ∧ (∀ i, i + 1 < m + 1 → α a i < α 0 (i + 1)) := by
      intro a ha
      refine interlace_of_alternating_eq (PPoly (m + 1) a) (m + 1) (by omega)
        (α a) (hα_inc a ⟨ha.1.le, ha.2⟩) (hα_fac a ⟨ha.1.le, ha.2⟩)
        (α 0) (hα_inc 0 ⟨le_rfl, by norm_num⟩) ?_
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        rw [hα_zero_eq 0, if_pos rfl, Nat.sub_zero, PPoly_eval_zero]
        have hsq : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
          rw [← mul_pow]; norm_num
        have hrew : (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m + 1) * a ^ (m + 1) / ((m + 1).factorial : ℝ)) =
            a ^ (m + 1) / ((m + 1).factorial : ℝ) := by
          calc (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m + 1) * a ^ (m + 1) / ((m + 1).factorial : ℝ))
              = ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) * (a ^ (m + 1) / ((m + 1).factorial : ℝ)) := by ring
            _ = a ^ (m + 1) / ((m + 1).factorial : ℝ) := by rw [hsq, one_mul]
        rw [hrew]
        have ha_pos : 0 < a := ha.1
        positivity
      · rw [hα_zero_eq i, if_neg hi0]
        set k := i - 1
        have hkm : k < m := by omega
        have hsub_eq : m + 1 - i = m - k := by omega
        rw [hsub_eq]
        have hstart : (PPoly (m + 1) 0).eval (β 1 k) = 0 := by
          rw [PPoly_at_zero, hβ_fac 1 ⟨by norm_num, le_rfl⟩, eval_mul, eval_prod]
          have hz : ∏ j ∈ Finset.range m, (X - C (β 1 j)).eval (β 1 k) = 0 :=
            Finset.prod_eq_zero (Finset.mem_range.mpr hkm) (by simp)
          rw [hz, mul_zero]
        have hstep := strict_mono_deriv_step (c := (-1 : ℝ) ^ (m - k)) ha.1
          (fun t _ => hasDerivAt_PPoly_eval m (β 1 k) t) fun t ht => ?_
        · rw [hstart, mul_zero] at hstep
          exact hstep
        · have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans ha.2⟩
          have ht_lt1 : t < 1 := lt_of_lt_of_le ht.2 ha.2
          rw [hβ_fac t ht_mem]
          have hexp : m - k = (m - (k + 1)) + 1 := by omega
          have hrew : (-1 : ℝ) ^ (m - k) * -(∏ j ∈ Finset.range m, (X - C (β t j))).eval (β 1 k) =
              (-1 : ℝ) ^ (m - (k + 1)) * (∏ j ∈ Finset.range m, (X - C (β t j))).eval (β 1 k) := by
            rw [hexp, pow_succ]; ring
          rw [hrew]
          refine sign_prod_eval (by omega) (β t) (β 1 k) ?_ ?_
          · intro j hjk
            have h1 : β t k < β 1 k := (hβ_int t 1 ht.1.le ht_lt1 le_rfl).1 k hkm
            rcases eq_or_lt_of_le (show j ≤ k by omega) with rfl | hlt
            · exact h1
            · exact (hβ_inc t ht_mem j k hlt hkm).trans h1
          · intro j hkj hjm
            have h1 : β 1 k < β t (k + 1) := (hβ_int t 1 ht.1.le ht_lt1 le_rfl).2 k (by omega)
            rcases eq_or_lt_of_le hkj with rfl | hlt
            · exact h1
            · exact h1.trans (hβ_inc t ht_mem (k + 1) j hlt hjm)
    -- Step 3: Interlacing between any 0 <= a < b <= 1
    refine ⟨α, hα_inc, ?_, by simp [hα_zero_eq], hα_fac, ?_⟩
    · intro a ha
      rw [hα_pos_eq a ha]
      exact (hr_pos a ha).2.1
    · intro a b ha0 hab hb1
      rcases eq_or_lt_of_le ha0 with rfl | ha_pos
      · exact hα_zero_int b ⟨hab, hb1⟩
      · refine interlace_of_alternating_eq (PPoly (m + 1) b) (m + 1) (by omega)
          (α b) (hα_inc b ⟨ha_pos.le.trans hab.le, hb1⟩) (hα_fac b ⟨ha_pos.le.trans hab.le, hb1⟩)
          (α a) (hα_inc a ⟨ha_pos.le, hab.le.trans hb1⟩) ?_
        intro k hk
        have ha_mem : a ∈ Set.Ioc (0 : ℝ) 1 := ⟨ha_pos, hab.le.trans hb1⟩
        have hstart : (PPoly (m + 1) a).eval (α a k) = 0 := by
          rw [hα_fac a ⟨ha_pos.le, hab.le.trans hb1⟩, eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by simp)
        have hstep := strict_mono_deriv_step (c := (-1 : ℝ) ^ (m + 1 - k)) hab
          (fun t _ => hasDerivAt_PPoly_eval m (α a k) t) fun t ht => ?_
        · rw [hstart, mul_zero] at hstep
          exact hstep
        · have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ha_pos.le.trans ht.1.le, ht.2.le.trans hb1⟩
          have ht_lt1 : t < 1 := lt_of_lt_of_le ht.2 hb1
          rw [hβ_fac t ht_mem]
          have hexp : m + 1 - k = (m - k) + 1 := by omega
          have hrew : (-1 : ℝ) ^ (m + 1 - k) * -(∏ j ∈ Finset.range m, (X - C (β t j))).eval (α a k) =
              (-1 : ℝ) ^ (m - k) * (∏ j ∈ Finset.range m, (X - C (β t j))).eval (α a k) := by
            rw [hexp, pow_succ]; ring
          rw [hrew]
          by_cases hkm : k < m
          · refine sign_prod_eval hkm.le (β t) (α a k) ?_ ?_
            · intro j hjk
              have h1 : β t j < β 1 j := (hβ_int t 1 ht_mem.1 ht_lt1 le_rfl).1 j (by omega)
              have h2 : β 1 j < α a (j + 1) := by
                have := (hα_zero_int a ha_mem).1 (j + 1) (by omega)
                simpa [hα_zero_eq] using this
              rcases eq_or_lt_of_le (show j + 1 ≤ k by omega) with heq | hlt
              · rw [← heq]; exact h1.trans h2
              · exact (h1.trans h2).trans (hα_inc a ⟨ha_pos.le, hab.le.trans hb1⟩ (j + 1) k hlt hk)
            · intro j hkj hjm
              have h1 : α a k < β a k := by
                rw [hα_pos_eq a ha_mem]
                exact ((hr_pos a ha_mem).2.2.1 k hkm).1
              have h2 : β a k < β t k := (hβ_int a t ha_pos.le ht.1 ht_mem.2).1 k hkm
              rcases eq_or_lt_of_le hkj with rfl | hlt
              · exact h1.trans h2
              · exact (h1.trans h2).trans (hβ_inc t ht_mem k j hlt hjm)
          · have hkeq : k = m := by omega
            rw [hkeq]
            refine sign_prod_eval le_rfl (β t) (α a m) ?_ (fun j h1 h2 => by omega)
            intro j hjm
            have h1 : β t j < β 1 j := (hβ_int t 1 ht_mem.1 ht_lt1 le_rfl).1 j hjm
            have h2 : β 1 j < α a (j + 1) := by
              have := (hα_zero_int a ha_mem).1 (j + 1) (by omega)
              simpa [hα_zero_eq] using this
            rcases eq_or_lt_of_le (show j + 1 ≤ m by omega) with heq | hlt
            · rw [← heq]; exact h1.trans h2
            · exact (h1.trans h2).trans (hα_inc a ⟨ha_pos.le, hab.le.trans hb1⟩ (j + 1) m hlt (by omega))

private lemma scaled_sum_eval_of_PPoly_root (m : ℕ) (u : ℝ) (hu : 0 < u)
    (hroot : (PPoly m 1).eval u = 0) :
    (∑ j ∈ Finset.range (m + 1), scaledPower (m - j) ((j : ℂ) + 1)).IsRoot ((-u⁻¹ : ℝ) : ℂ) := by
  rw [Polynomial.IsRoot.def, eval_finsetSum]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (scaledPower (m - j) ((j : ℂ) + 1)).eval ((-u⁻¹ : ℝ) : ℂ) =
      (((u : ℂ) ^ m)⁻¹) *
        (((((-1 : ℝ) ^ (m - j) * (1 + (j : ℝ)) ^ (m - j)) / ((m - j).factorial : ℝ)) * u ^ j : ℝ) : ℂ) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    simp only [scaledPower, eval_mul, eval_C, eval_pow, eval_X, Complex.ofReal_neg, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_natCast]
    have hneg : (-(u : ℂ)⁻¹) ^ (m - j) = (-1 : ℂ) ^ (m - j) * ((u : ℂ) ^ (m - j))⁻¹ := by
      rw [show -(u : ℂ)⁻¹ = (-1 : ℂ) * (u : ℂ)⁻¹ by ring, mul_pow, inv_pow]
    rw [hneg]
    have hpow : (u : ℂ) ^ m = (u : ℂ) ^ (m - j) * (u : ℂ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjm]
    have h1 : (u : ℂ) ^ (m - j) ≠ 0 := pow_ne_zero _ huC
    have h2 : (u : ℂ) ^ j ≠ 0 := pow_ne_zero _ huC
    have h3 : ((m - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hpow, mul_inv]
    field_simp [h1, h2, h3]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
  have hsum_eq : ∑ j ∈ Finset.range (m + 1),
      (((-1 : ℝ) ^ (m - j) * (1 + (j : ℝ)) ^ (m - j)) / ((m - j).factorial : ℝ)) * u ^ j =
      (PPoly m 1).eval u := by
    rw [PPoly, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    have href := Finset.sum_range_reflect
      (fun k => ((-1 : ℝ) ^ k * (1 + ((m - k : ℕ) : ℝ)) ^ k / (k.factorial : ℝ)) * u ^ (m - k))
      (m + 1)
    rw [← href]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : m + 1 - 1 - j = m - j := by omega
    have hsub2 : m - (m - j) = j := by omega
    simp only [hsub1, hsub2]
  rw [hsum_eq, hroot, Complex.ofReal_zero, mul_zero]

end OMA.P_arxiv_2502_17274_R1_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2502_17274_R1_H1_R1.H1 := by
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact ⟨fun _ => -1, fun i j hij hj => by omega, fun i hi => by omega⟩
  · set m := n - 1
    have hm : 1 ≤ m := by omega
    have hn_eq : n = m + 1 := by omega
    obtain ⟨α, hα_inc, hα_pos, -, hα_fac, -⟩ :=
      OMA.P_arxiv_2502_17274_R1_H1_R1_H1.PPoly_roots_and_interlacing m hm
    have hpos_all : ∀ i < m, 0 < α 1 i := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact hα_pos 1 ⟨by norm_num, le_rfl⟩
      · exact (hα_pos 1 ⟨by norm_num, le_rfl⟩).trans (hα_inc 1 ⟨by norm_num, le_rfl⟩ 0 i hipos hi)
    refine ⟨fun i => -(α 1 i)⁻¹, ?_, ?_⟩
    · intro i j hij hj
      have h1 : 0 < α 1 i := hpos_all i (by omega)
      have h2 : α 1 i < α 1 j := hα_inc 1 ⟨by norm_num, le_rfl⟩ i j hij hj
      have hinv : (α 1 j)⁻¹ < (α 1 i)⁻¹ := inv_strictAnti₀ h1 h2
      linarith
    · intro i hi
      have h1 : 0 < α 1 i := hpos_all i hi
      refine ⟨by linarith [inv_pos.mpr h1], ?_⟩
      have hroot : (OMA.P_arxiv_2502_17274_R1_H1_R1_H1.PPoly m 1).eval (α 1 i) = 0 := by
        rw [hα_fac 1 ⟨by norm_num, le_rfl⟩, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp)
      rw [hn_eq]
      simpa only [Nat.add_sub_cancel] using
        OMA.P_arxiv_2502_17274_R1_H1_R1_H1.scaled_sum_eval_of_PPoly_root m (α 1 i) h1 hroot
