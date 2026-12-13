import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1
/- References:
Adam Carter et al., Erdős 1052 reduction R1.H2.R1.H1.R1, 2026.
Repository source: reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean, https://github.com/lefttosolve2/open-math-agents/pull/1834
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow exists_child two_mul_le path_bound one_add_le_B B_step
    B_anti B_nonneg tail_bound prod_le_pow_of_card two_pow_of_no_odd_prime)

namespace OMA.Erdos1052H4

private def forced : Finset ℕ := {5, 7, 11, 13, 23, 43, 137, 257, 547}

private def weight (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

private lemma least_bound {r : ℕ} (hp : r.Prime) (h2 : r ≠ 2)
    (h5 : 5 ∣ r + 1) (h13 : 13 ∣ r + 1) : 389 ≤ r := by
  have even : 2 ∣ r + 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
    omega
  have hd : 130 ∣ r + 1 :=
    (show Nat.Coprime 2 65 by decide).mul_dvd_of_dvd_of_dvd even
      ((show Nat.Coprime 5 13 by decide).mul_dvd_of_dvd_of_dvd h5 h13)
  by_contra! h
  obtain ⟨k, hk⟩ := hd
  have cases : r = 129 ∨ r = 259 := by
    clear * - hk h
    omega
  rcases cases with rfl | rfl <;> norm_num at hp

private lemma roots_bound {P L : Finset ℕ} (hLP : L ⊆ P)
    (hlarge : ∀ q ∈ L, 389 ≤ q)
    (hroot : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ insert 3 forced)
    (hunique : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3} : Finset ℕ) →
      ∀ q ∈ P, ∀ q' ∈ P, c ∣ q + 1 → c ∣ q' + 1 → q = q')
    (hbudget : ¬ 3 ^ 8 ∣ ∏ q ∈ P, (q + 1)) :
    ∏ q ∈ L, weight q ≤ (390 / 388 : ℚ) ^ 16 * (390 / 386) := by
  classical
  let A := L.filter (fun q => 3 ∣ q + 1)
  let U := L.filter (fun q => ¬ 3 ∣ q + 1)
  let M := U.filter (fun q => ∃ k : ℕ, q + 1 = 2 ^ k)
  let D := U.filter (fun q => ¬ ∃ k : ℕ, q + 1 = 2 ^ k)
  have cardA : A.card ≤ 7 := by
    by_contra! h
    apply hbudget
    have hd : 3 ^ A.card ∣ ∏ q ∈ A, (q + 1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
    exact ((pow_dvd_pow 3 (show 8 ≤ A.card by omega)).trans hd).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (fun q hq => hLP (Finset.mem_filter.mp hq).1))
  have select : ∀ q ∈ D, ∃ c ∈ forced, c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ q + 1 := by
    intro q hq
    obtain ⟨hqU, hqpow⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hqU
    by_contra! h
    obtain ⟨k, hk⟩ := two_pow_of_no_odd_prime (M := q + 1) (by
      intro c hc hc2 hd
      have hc3 : c ≠ 3 := by rintro rfl; exact hq3 hd
      have hcF : c ∈ forced := by
        simpa only [Finset.mem_insert, hc3, false_or] using hroot q hqL c hc hc2 hd
      exact h c hcF hc hc2 hc3 hd)
    exact hqpow ⟨k, hk⟩
  choose! f hf using select
  have cardD : D.card ≤ 9 := by
    have hcard : forced.card = 9 := by decide
    rw [← hcard]
    apply Finset.card_le_card_of_injOn f (fun q hq => (hf q hq).1)
    intro q hq q' hq' he
    obtain ⟨_, hp, hp2, hp3, hd⟩ := hf q hq
    exact hunique (f q) hp hp2 (by simpa using hp3)
      q (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      q' (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq').1).1)
      hd (he ▸ (hf q' hq').2.2.2.2)
  have bound {S : Finset ℕ} (hSL : S ⊆ L) {k : ℕ} (hc : S.card ≤ k) :
      ∏ q ∈ S, weight q ≤ (390 / 388 : ℚ) ^ k := by
    apply prod_le_pow_of_card (by norm_num) _ hc
    intro q hq
    have hq' := hlarge q (hSL hq)
    refine ⟨B_nonneg (by omega), ?_⟩
    calc
      weight q ≤ ((389 : ℚ) + 1) / ((389 : ℚ) - 1) := B_anti (by decide : 2 ≤ (389 : ℕ)) hq'
      _ = 390 / 388 := by norm_num
  have boundA := bound (Finset.filter_subset _ _ : A ⊆ L) cardA
  have boundD := bound (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) cardD
  have boundM : ∏ q ∈ M, weight q ≤ (390 / 386 : ℚ) := by
    suffices h : ∏ q ∈ M, weight q ≤ ((389 : ℚ) + 1) / ((389 : ℚ) - 3) by
      convert h using 1
      norm_num
    apply tail_bound M.card M 389 rfl (by omega)
      (fun q hq => hlarge q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
    intro q hq q' hq' hlt
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨k', hk'⟩ := (Finset.mem_filter.mp hq').2
    have hkk : k < k' := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have hdbl := Nat.pow_le_pow_right (by decide : 0 < 2) (show k + 1 ≤ k' by omega)
    rw [pow_succ] at hdbl
    omega
  have hsplit : (∏ q ∈ A, weight q) * ((∏ q ∈ M, weight q) * ∏ q ∈ D, weight q) =
      ∏ q ∈ L, weight q := by
    rw [show (∏ q ∈ M, weight q) * ∏ q ∈ D, weight q = ∏ q ∈ U, weight q from
      Finset.prod_filter_mul_prod_filter_not U (fun q => ∃ k : ℕ, q + 1 = 2 ^ k) weight]
    exact Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) weight
  have hnD : 0 ≤ ∏ q ∈ D, weight q := Finset.prod_nonneg fun q hq =>
    B_nonneg (by have := hlarge q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1; omega)
  have hnM : 0 ≤ ∏ q ∈ M, weight q := Finset.prod_nonneg fun q hq =>
    B_nonneg (by have := hlarge q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1; omega)
  rw [← hsplit]
  refine (mul_le_mul boundA (mul_le_mul boundM boundD hnD (by norm_num))
    (mul_nonneg hnM hnD) (by positivity)).trans_eq ?_
  ring

private lemma balance {a : ℕ} {P : Finset ℕ} (hF : forced ⊆ P)
    (hpos : ∀ p ∈ P, 0 < p)
    (E : (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p)) :
    (1 + 1 / (2 : ℚ) ^ a) * (∏ p ∈ P \ forced, (1 + 1 / (p : ℚ))) = 150345 / 131072 := by
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hcast
  have hpdiv : ∏ p ∈ P, (1 + 1 / (p : ℚ)) =
      (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have ht : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have hprod : (1 + 1 / (2 : ℚ) ^ a) * (∏ p ∈ P, (1 + 1 / (p : ℚ))) =
      2 * 2187 / 2188 := by
    rw [hpdiv]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hf : (∏ p ∈ forced, (1 + 1 / (p : ℚ))) = 15925248 / 9137635 := by
    norm_num [forced, Finset.prod_insert]
  rw [← Finset.prod_sdiff hF, hf, ← mul_assoc] at hprod
  linarith

end OMA.Erdos1052H4

open OMA.Erdos1052H4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1.H4 := by
  intro a P ha _ _ _ hP hF _ _ hbudget E r hrP hrF hmin h5 h13
  classical
  change forced ⊆ P at hF
  let T := P \ forced
  have hT : ∀ q ∈ T, q ∈ P ∧ q ∉ forced := fun q hq => Finset.mem_sdiff.mp hq
  have hlarge : ∀ q ∈ T, 389 ≤ q := fun q hq =>
    (least_bound (hP r hrP).1 (hP r hrP).2.1 h5 h13).trans (hmin q (hT q hq).1 (hT q hq).2)
  have hp (q) (hq : q ∈ P) := (hP q hq).1
  obtain ⟨propagate, _, unique, _, _, _, _, _⟩ :=
    facts (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩)
      (show ∀ c : ℕ, c.Prime → c ∣ 2187 → c ∈ ({3} : Finset ℕ) from
        prime_dvd_prime_pow (e := 7) Nat.prime_three) E
  obtain ⟨g, hg⟩ := exists_child (insert 3 forced)
  have hg_spec (q) (hq : g q ≠ 1) :
      (g q).Prime ∧ g q ≠ 2 ∧ g q ∉ ({3} : Finset ℕ) ∧ g q ∉ forced := by
    obtain ⟨hprime, htwo, hnot⟩ := (hg q).2.2.1 hq
    exact ⟨hprime, htwo, fun h => hnot (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h))),
      fun h => hnot (Finset.mem_insert_of_mem h)⟩
  have hg_mem (q) (hq : q ∈ T) (hne : g q ≠ 1) : g q ∈ T := by
    obtain ⟨hc, hc2, hc3, hcF⟩ := hg_spec q hne
    exact Finset.mem_sdiff.mpr ⟨propagate _ hc hc2 hc3 q (hT q hq).1 (hg q).1, hcF⟩
  have hg_ne (q) (hq : g q ∈ T) : g q ≠ 1 := by
    have := (hp _ (hT _ hq).1).two_le
    omega
  have hstep (q) (hq : q ∈ T) (hc : g q ∈ T) : 2 * g q ≤ q + 1 :=
    two_mul_le (hp _ (hT _ hc).1) (hP _ (hT _ hc).1).2.1
      (hp _ (hT _ hq).1) (hP _ (hT _ hq).1).2.1 (hg q).1
  let L := T.filter (fun q => g q ∉ T)
  have hpath : ∏ q ∈ T, (1 + 1 / (q : ℚ)) ≤ ∏ q ∈ L, weight q := by
    refine path_bound g weight T.card T rfl (fun q hq => (hp _ (hT _ hq).1).pos)
      (fun q hq hc => ?_) (fun q hq q' hq' hc he => ?_)
      (fun q hq => one_add_le_B (hp _ (hT _ hq).1).two_le)
      (fun q hq hc => B_step (hp _ (hT _ hc).1).two_le (hstep q hq hc))
    · have := hstep q hq hc
      have := (hp _ (hT _ hc).1).two_le
      omega
    · obtain ⟨hcP, hc2, hc3, _⟩ := hg_spec q (hg_ne q hc)
      exact unique _ hcP hc2 hc3 q (hT _ hq).1 q' (hT _ hq').1 (hg q).1 (he ▸ (hg q').1)
  have hL : L ⊆ T := Finset.filter_subset _ _
  have hroots := roots_bound (fun q hq => (hT _ (hL hq)).1)
    (fun q hq => hlarge _ (hL hq))
    (fun q hq => (hg q).2.1 (by
      by_contra h
      exact (Finset.mem_filter.mp hq).2 (hg_mem q (hL hq) h))) unique hbudget
  have hpow : (2 : ℚ) ^ 8 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfac : (1 + 1 / (2 : ℚ) ^ a) ≤ 257 / 256 := by
    calc
      1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 8 :=
        add_le_add (le_refl 1) (one_div_le_one_div_of_le (by positivity) hpow)
      _ = 257 / 256 := by norm_num
  have hbal := balance hF (fun q hq => (hp q hq).pos) E
  have hupper := hpath.trans hroots
  have hnonneg : 0 ≤ ∏ q ∈ T, (1 + 1 / (q : ℚ)) :=
    Finset.prod_nonneg fun q _ => by positivity
  have hfinal := mul_le_mul hfac hupper hnonneg (by norm_num : (0 : ℚ) ≤ 257 / 256)
  change (1 + 1 / (2 : ℚ) ^ a) * (∏ q ∈ T, (1 + 1 / (q : ℚ))) = _ at hbal
  rw [hbal] at hfinal
  norm_num at hfinal
