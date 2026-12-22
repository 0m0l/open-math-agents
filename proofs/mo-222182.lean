import OMAStatements.S_mo_222182
import Mathlib

namespace OMA.W203

open OMA.S_mo_222182

theorem le_div_minFac {d n : ℕ} (hd : d ∣ n) (hn : 0 < n) (hne : d ≠ n) :
    d ≤ n / n.minFac := by
  obtain ⟨e, rfl⟩ := hd
  have he0 : e ≠ 0 := by rintro rfl; simp at hn
  have he1 : e ≠ 1 := by rintro rfl; simp at hne
  have he2 : 2 ≤ e := by omega
  have hmf : (d * e).minFac ≤ e := Nat.minFac_le_of_dvd he2 (dvd_mul_left e d)
  calc d = d * e / e := (Nat.mul_div_cancel d (by omega)).symm
    _ ≤ d * e / (d * e).minFac := Nat.div_le_div_left hmf (Nat.minFac_pos _)

theorem cand_admissible (M N : ℕ) : Admissible M N (candidate M N) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro a ha b hb hab
  simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq, candidate] at ha hb
  by_cases hg : a.gcd b = a
  · rw [hg]
    have hdvd : a ∣ b := hg ▸ Nat.gcd_dvd_right a b
    exact (le_div_minFac hdvd (by omega) hab).trans hb.2
  · exact (le_div_minFac (Nat.gcd_dvd_left a b) (by omega) hg).trans ha.2

theorem exists_good_div (M : ℕ) (hM : 0 < M) : ∀ n : ℕ, 1 ≤ n → M < n / n.minFac →
    ∃ d, d ∣ n ∧ M < d ∧ d / d.minFac ≤ M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hlt
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at hlt
      omega
    have hmdvd : n / n.minFac ∣ n := Nat.div_dvd_of_dvd (Nat.minFac_dvd n)
    by_cases hm : n / n.minFac / (n / n.minFac).minFac ≤ M
    · exact ⟨n / n.minFac, hmdvd, hlt, hm⟩
    · have hlt' : n / n.minFac < n :=
        Nat.div_lt_self (by omega) (Nat.minFac_prime hn1).one_lt
      obtain ⟨d, hd1, hd2, hd3⟩ := ih (n / n.minFac) hlt' (by omega) (by omega)
      exact ⟨d, hd1.trans hmdvd, hd2, hd3⟩

theorem part1 (M N : ℕ) (hM : 0 < M) :
    IsGreatest {k : ℕ | ∃ A : Finset ℕ, Admissible M N A ∧ A.card = k} (extremal M N) := by
  refine ⟨⟨candidate M N, cand_admissible M N, rfl⟩, ?_⟩
  rintro k ⟨A, ⟨hAsub, hApw⟩, rfl⟩
  have hψ : ∀ a ∈ A, ∃ d, d ∈ candidate M N ∧ d ∣ a ∧ (d = a ∨ M < d) := by
    intro a ha
    have haI := Finset.mem_Icc.mp (hAsub ha)
    by_cases hc : a / a.minFac ≤ M
    · exact ⟨a, Finset.mem_filter.mpr ⟨hAsub ha, hc⟩, dvd_rfl, Or.inl rfl⟩
    · obtain ⟨d, hd1, hd2, hd3⟩ := exists_good_div M hM a haI.1 (by omega)
      have hdle : d ≤ a := Nat.le_of_dvd (by omega) hd1
      refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hd3⟩, hd1,
        Or.inr hd2⟩
  choose! f hf using hψ
  unfold extremal
  refine Finset.card_le_card_of_injOn f (fun a ha => (hf a ha).1) ?_
  intro a ha b hb hfab
  by_contra hab
  have hgle : a.gcd b ≤ M := hApw ha hb hab
  have hapos : 0 < a := (Finset.mem_Icc.mp (hAsub ha)).1
  have hda : f a ∣ a := (hf a ha).2.1
  have hdb : f a ∣ b := hfab ▸ (hf b hb).2.1
  have hdg : f a ≤ a.gcd b := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hapos) (Nat.dvd_gcd hda hdb)
  rcases (hf a ha).2.2 with h1 | h1
  · rcases (hf b hb).2.2 with h2 | h2
    · exact hab (h1.symm.trans (hfab.trans h2))
    · rw [hfab] at hdg; omega
  · omega

end OMA.W203

namespace OMA.W203

open OMA.S_mo_222182 Filter
open scoped Topology

theorem extremal_le (M N K : ℕ) :
    extremal M N ≤ M * K + Nat.totient (primorial K) * (N / primorial K + 1) := by
  have hP := primorial_pos K
  have hsub : candidate M N ⊆ Finset.Icc 1 (M * K) ∪
      (Finset.Ico 1 (1 + N)).filter (fun x => (primorial K).Coprime x) := by
    intro n hn
    simp only [candidate, Finset.mem_filter, Finset.mem_Icc] at hn
    by_cases hk : n.minFac ≤ K
    · apply Finset.mem_union_left
      have h1 : n = n / n.minFac * n.minFac := (Nat.div_mul_cancel (Nat.minFac_dvd n)).symm
      have h2 : n / n.minFac * n.minFac ≤ M * K := Nat.mul_le_mul hn.2 hk
      exact Finset.mem_Icc.mpr ⟨hn.1.1, by omega⟩
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn.1.1, by omega⟩, ?_⟩
      apply Nat.coprime_of_dvd
      intro q hq hqP hqn
      have hq' : q ∈ (primorial K).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqP, hP.ne'⟩
      rw [primeFactors_primorial, Nat.mem_primesLE] at hq'
      have := Nat.minFac_le_of_dvd hq.two_le hqn
      omega
  unfold extremal
  calc (candidate M N).card ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (M * K)).card +
        ((Finset.Ico 1 (1 + N)).filter (fun x => (primorial K).Coprime x)).card :=
          Finset.card_union_le _ _
    _ ≤ M * K + Nat.totient (primorial K) * (N / primorial K + 1) := by
          gcongr
          · simp
          · exact Nat.Ico_filter_coprime_le 1 N hP.ne'

theorem totient_ratio_small (ε : ℝ) (hε : 0 < ε) :
    ∃ K, (Nat.totient (primorial K) : ℝ) / primorial K < ε := by
  have hdiv := not_summable_one_div_on_primes
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg] at hdiv
  swap
  · intro n
    by_cases h : n ∈ {p : ℕ | p.Prime}
    · rw [Set.indicator_of_mem h]; positivity
    · rw [Set.indicator_of_notMem h]
  obtain ⟨K, hK⟩ := (hdiv.eventually_gt_atTop (Real.log (1 / ε))).exists
  refine ⟨K, ?_⟩
  have hP : (0 : ℝ) < primorial K := by exact_mod_cast primorial_pos K
  have htq := Nat.totient_eq_mul_prod_factors (primorial K)
  have ht : (Nat.totient (primorial K) : ℝ) =
      primorial K * ∏ p ∈ (primorial K).primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) htq
    push_cast at this
    exact this
  rw [ht, mul_div_cancel_left₀ _ hP.ne', primeFactors_primorial]
  have hle : ∏ p ∈ Nat.primesLE K, (1 - (p : ℝ)⁻¹) ≤
      ∏ p ∈ Nat.primesLE K, Real.exp (-(1 / (p : ℝ))) := by
    apply Finset.prod_le_prod
    · intro p hp
      have hp1 : (1 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
      linarith
    · intro p _
      have := Real.add_one_le_exp (-(1 / (p : ℝ)))
      rw [one_div] at this ⊢
      linarith
  have hsum : ∑ i ∈ Finset.range K, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i
      ≤ ∑ p ∈ Nat.primesLE K, (1 / (p : ℝ)) := by
    rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
    calc _ ≤ ∑ i ∈ Finset.range (K + 1),
          Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.range_subset_range.mpr (Nat.le_succ K)
            · intro i _ _
              by_cases h : i ∈ {p : ℕ | p.Prime}
              · rw [Set.indicator_of_mem h]; positivity
              · rw [Set.indicator_of_notMem h]
      _ = _ := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases h : i.Prime
            · rw [Set.indicator_of_mem (show i ∈ {p : ℕ | p.Prime} from h), if_pos h]
            · rw [Set.indicator_of_notMem (show i ∉ {p : ℕ | p.Prime} from h), if_neg h]
  rw [← Real.exp_sum, Finset.sum_neg_distrib] at hle
  calc _ ≤ _ := hle
    _ < Real.exp (-(Real.log (1 / ε))) := by
          rw [Real.exp_lt_exp]; linarith
    _ = ε := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

theorem part2 (M : ℕ → ℕ) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (extremal (M N) N : ℝ) / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := totient_ratio_small (ε / 3) (by positivity)
  set P := primorial K
  set T := Nat.totient P
  have hP : (0 : ℝ) < P := by exact_mod_cast primorial_pos K
  have hMK := (Metric.tendsto_atTop.mp hM) (ε / 3 / (K + 1)) (by positivity)
  obtain ⟨N1, hN1⟩ := hMK
  obtain ⟨N2, hN2⟩ := exists_nat_gt ((T : ℝ) * 3 / ε)
  refine ⟨max (max N1 N2) 1, fun N hN => ?_⟩
  have hN1' : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2' : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNpos : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have h1 := hN1 N hN1'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hbound := extremal_le (M N) N K
  have hbound' : (extremal (M N) N : ℝ) ≤ (M N : ℝ) * K + T * ((N : ℝ) / P + 1) := by
    have : (extremal (M N) N : ℝ) ≤ ((M N * K + T * (N / P + 1) : ℕ) : ℝ) := by
      exact_mod_cast hbound
    refine this.trans ?_
    push_cast
    gcongr
    exact Nat.cast_div_le
  rw [div_lt_iff₀ hNr]
  have hA : (M N : ℝ) * K ≤ ε / 3 * N := by
    have := (div_lt_iff₀ hNr).mp h1
    have hK1 : (K : ℝ) ≤ K + 1 := by linarith
    calc (M N : ℝ) * K ≤ (M N : ℝ) * (K + 1) := by gcongr
      _ ≤ ε / 3 / (K + 1) * N * (K + 1) := by gcongr
      _ = ε / 3 * N := by field_simp
  have hB : (T : ℝ) * ((N : ℝ) / P) < ε / 3 * N := by
    have : (T : ℝ) / P < ε / 3 := hK
    calc (T : ℝ) * ((N : ℝ) / P) = (T : ℝ) / P * N := by ring
      _ < ε / 3 * N := by gcongr
  have hC : (T : ℝ) ≤ ε / 3 * N := by
    have h2 : (T : ℝ) * 3 / ε < N := lt_of_lt_of_le hN2 (by exact_mod_cast hN2')
    rw [div_lt_iff₀ hε] at h2
    linarith
  nlinarith

end OMA.W203

theorem OMA.solution : type_of% @OMA.S_mo_222182.main :=
  ⟨OMA.W203.part1, OMA.W203.part2⟩
