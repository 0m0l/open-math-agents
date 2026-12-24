import OMAReductions.R_oeis_a377027_R2

/-!
# Reduction oeis-a377027.R2.H1.R1: Smooth-number / multiplicity dichotomy

Assuming the negation of `oeis-a377027.R2.H1`, there is a constant `k` such that every dyadic
interval `(M, 2 * M]` contains at most `k` indices with `a j = 1`. From `IsA377027 a` alone:
1. Summing over dyadic blocks `(2^t, 2^(t+1)]` gives `count a N 1 ≤ 1 + k * (Nat.log 2 N + 1)`.
2. Every product step at least doubles the value (`a n = c * a (n - 1) ≥ 2 * a (n - 1)`), while
   `a n < n ≤ N`, so no run of more than `Nat.log 2 N` consecutive product steps can occur in
   `[1, N]`. Hence `N ≤ (1 + distinctCount + count a N 1) * (Nat.log 2 N + 1)`.
3. By strong induction, every prime factor of every term `a n` (`1 ≤ n ≤ N`) is bounded by
   `B = max (count a N 1) (sup_{v ∈ [2, N]} count a N v)`. Thus all distinct values in `a([1, N])`
   are `B`-smooth integers in `[1, N]`.

This reduces `oeis-a377027.R2.H1` cleanly to two orthogonal hypotheses:
- `H1`: a polylogarithmic upper bound on multiplicities of values `v ≥ 2` in A377027.
- `H2`: the smooth-number counting bound (an elementary consequence of Rankin's trick) showing
  that `B`-smooth numbers up to `N` cannot cover `N / (Nat.log 2 N + 1) - count a N 1 - 1`
  for all large `N`.
-/

namespace OMA.R_oeis_a377027_R2_H1_R1

open OMA.S_oeis_a377027

private theorem dyadic_count_pow_le {a : ℕ → ℕ} {k : ℕ}
    (hk : ∀ M : ℕ, ((Finset.Ioc M (2 * M)).filter fun j => a j = 1).card ≤ k) :
    ∀ t : ℕ, count a (2 ^ t) 1 ≤ 1 + k * t
  | 0 => by
    have h1 := OMA.R_oeis_a377027_R2.count_le a 1 1
    simpa using h1
  | t + 1 => by
    have ih := dyadic_count_pow_le hk t
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ t)) (Finset.Ioc (2 ^ t) (2 * 2 ^ t)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hi1 hi2
      omega
    have hunion : Finset.Icc 1 (2 ^ (t + 1)) =
        Finset.Icc 1 (2 ^ t) ∪ Finset.Ioc (2 ^ t) (2 * 2 ^ t) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc, pow_succ]
      omega
    have hcard : count a (2 ^ (t + 1)) 1 =
        count a (2 ^ t) 1 + ((Finset.Ioc (2 ^ t) (2 * 2 ^ t)).filter fun j => a j = 1).card := by
      unfold count
      rw [hunion, Finset.filter_union,
        Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hstep := hk (2 ^ t)
    linarith [Nat.mul_succ k t]

private theorem dyadic_count_ones_le {a : ℕ → ℕ} {k : ℕ}
    (hk : ∀ M : ℕ, ((Finset.Ioc M (2 * M)).filter fun j => a j = 1).card ≤ k) (N : ℕ) :
    count a N 1 ≤ 1 + k * (Nat.log 2 N + 1) := by
  have hle : N ≤ 2 ^ (Nat.log 2 N + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  exact le_trans (OMA.R_oeis_a377027_R2.count_mono hle) (dyadic_count_pow_le hk (Nat.log 2 N + 1))

private theorem all_terms_smooth {a : ℕ → ℕ} (ha : IsA377027 a) (N : ℕ) :
    ∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ p : ℕ, p.Prime → p ∣ a n →
      p ≤ max (count a N 1) ((Finset.Icc 2 N).sup fun v => count a N v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 hnN p hp hpdvd
    by_cases h1 : n = 1
    · subst h1
      rw [ha.1] at hpdvd
      exact absurd (Nat.le_of_dvd (by decide) hpdvd) (not_le_of_gt hp.one_lt)
    have hn2 : 2 ≤ n := by omega
    have hprev_pos : 1 ≤ n - 1 := by omega
    have hprev_lt : n - 1 < n := by omega
    have hprev_leN : n - 1 ≤ N := by omega
    have htb := OMA.R_oeis_a377027_R2.term_bounds ha (n - 1) hprev_pos
    have hcpos : 0 < count a (n - 1) (a (n - 1)) :=
      OMA.R_oeis_a377027_R2.count_pos hprev_pos
    by_cases hc1 : count a (n - 1) (a (n - 1)) = 1
    · rw [(ha.2 n hn2).1 hc1] at hpdvd
      exact ih (a (n - 1)) (by omega) (by omega) (by omega) p hp hpdvd
    have hc2 : 2 ≤ count a (n - 1) (a (n - 1)) := by omega
    by_cases hprod : count a (n - 1) (a (n - 1)) * a (n - 1) < n
    · rw [(ha.2 n hn2).2.1 hc2 hprod] at hpdvd
      rcases hp.dvd_mul.mp hpdvd with hpc | hpv
      · have hplec : p ≤ count a (n - 1) (a (n - 1)) := Nat.le_of_dvd hcpos hpc
        have hcleN : count a (n - 1) (a (n - 1)) ≤ count a N (a (n - 1)) :=
          OMA.R_oeis_a377027_R2.count_mono hprev_leN
        by_cases hv1 : a (n - 1) = 1
        · rw [hv1] at hcleN hplec
          exact le_trans hplec (le_trans hcleN (le_max_left _ _))
        · have hvmem : a (n - 1) ∈ Finset.Icc 2 N :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hsup : count a N (a (n - 1)) ≤ (Finset.Icc 2 N).sup (fun v => count a N v) :=
            Finset.le_sup (f := fun v => count a N v) hvmem
          exact le_trans hplec (le_trans hcleN (le_trans hsup (le_max_right _ _)))
      · exact ih (n - 1) hprev_lt hprev_pos hprev_leN p hp hpv
    · have hres : n ≤ count a (n - 1) (a (n - 1)) * a (n - 1) := Nat.le_of_not_gt hprod
      rw [(ha.2 n hn2).2.2 hc2 hres] at hpdvd
      exact absurd (Nat.le_of_dvd (by decide) hpdvd) (not_le_of_gt hp.one_lt)

private theorem distinct_le_smooth {a : ℕ → ℕ} (ha : IsA377027 a) (N B : ℕ)
    (hB : max (count a N 1) ((Finset.Icc 2 N).sup fun v => count a N v) ≤ B) :
    ((Finset.Icc 1 N).filter fun v => 0 < count a N v).card ≤
      ((Finset.Icc 1 N).filter fun m => ∀ p ∈ m.primeFactors, p ≤ B).card := by
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter] at hv ⊢
  refine ⟨hv.1, fun p hp => ?_⟩
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ v := Nat.dvd_of_mem_primeFactors hp
  have hne : ((Finset.Icc 1 N).filter fun i => a i = v).Nonempty :=
    Finset.card_pos.mp hv.2
  obtain ⟨n, hn⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn
  rw [← hn.2] at hpdvd
  exact le_trans (all_terms_smooth ha N n hn.1.1 hn.1.2 p hprime hpdvd) hB

private theorem product_run_pow_le {a : ℕ → ℕ} (ha : IsA377027 a) :
    ∀ d m : ℕ, 1 ≤ m →
      (∀ t : ℕ, t < d →
        2 ≤ count a (m + t) (a (m + t)) ∧
        count a (m + t) (a (m + t)) * a (m + t) < m + t + 1) →
      2 ^ d * a m ≤ a (m + d)
  | 0, m, _, _ => by simp
  | d + 1, m, hm, hrun => by
    have ih := product_run_pow_le ha d m hm (fun t ht => hrun t (Nat.lt_succ_of_lt ht))
    have hstep := hrun d (Nat.lt_succ_self d)
    have hge2 : 2 ≤ m + d + 1 := by omega
    have ha_next : a (m + d + 1) = count a (m + d) (a (m + d)) * a (m + d) := by
      have h := (ha.2 (m + d + 1) hge2).2.1
      simpa [Nat.add_sub_cancel] using h hstep.1 hstep.2
    have hmul : 2 * a (m + d) ≤ a (m + d + 1) := by
      rw [ha_next]
      exact Nat.mul_le_mul_right (a (m + d)) hstep.1
    have hpow : 2 ^ (d + 1) * a m = 2 * (2 ^ d * a m) := by ring
    rw [show m + (d + 1) = m + d + 1 by omega, hpow]
    exact le_trans (Nat.mul_le_mul_left 2 ih) hmul

private theorem distinct_lower_bound {a : ℕ → ℕ} (ha : IsA377027 a) (N : ℕ) :
    N ≤ (((Finset.Icc 1 N).filter fun v => 0 < count a N v).card +
      count a N 1 + 1) * (Nat.log 2 N + 1) := by
  classical
  let isReset : ℕ → Prop := fun n =>
    2 ≤ n ∧ 2 ≤ count a (n - 1) (a (n - 1)) ∧ n ≤ count a (n - 1) (a (n - 1)) * a (n - 1)
  let isNovel : ℕ → Prop := fun n =>
    2 ≤ n ∧ count a (n - 1) (a (n - 1)) = 1
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun n => n = 1 ∨ isNovel n ∨ isReset n)
  have hcover : Finset.Icc 1 N ⊆ S.biUnion (fun j => Finset.Icc j (j + Nat.log 2 N)) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ (j = 1 ∨ isNovel j ∨ isReset j) ∧
        ∀ i : ℕ, j < i → i ≤ n → ¬ (i = 1 ∨ isNovel i ∨ isReset i) := by
      let T : Finset ℕ := (Finset.Icc 1 n).filter (fun j => j = 1 ∨ isNovel j ∨ isReset j)
      have hTne : T.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn.1⟩, Or.inl rfl⟩⟩
      refine ⟨T.max' hTne, ?_, ?_, ?_, ?_⟩
      · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem T hTne)).1).1
      · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem T hTne)).1).2
      · exact (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2
      · intro i hij hin hiT
        have hmem : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hin⟩, hiT⟩
        have hle := Finset.le_max' T i hmem
        omega
    obtain ⟨j, hj1, hjn, hjS, hno⟩ := hex
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, le_trans hjn hn.2⟩, hjS⟩, ?_⟩
    rw [Finset.mem_Icc]
    refine ⟨hjn, ?_⟩
    have hrun : ∀ t : ℕ, t < n - j →
        2 ≤ count a (j + t) (a (j + t)) ∧
        count a (j + t) (a (j + t)) * a (j + t) < j + t + 1 := by
      intro t ht
      have hnot := hno (j + t + 1) (by omega) (by omega)
      have hpos : 0 < count a (j + t) (a (j + t)) := OMA.R_oeis_a377027_R2.count_pos (by omega)
      have hne1 : count a (j + t) (a (j + t)) ≠ 1 := by
        intro hc1
        exact hnot (Or.inr (Or.inl ⟨by omega, by simpa [Nat.add_sub_cancel] using hc1⟩))
      have hc2 : 2 ≤ count a (j + t) (a (j + t)) := by omega
      have hlt : count a (j + t) (a (j + t)) * a (j + t) < j + t + 1 := by
        by_contra! hge
        exact hnot (Or.inr (Or.inr ⟨by omega, by simpa [Nat.add_sub_cancel] using hc2,
          by simpa [Nat.add_sub_cancel] using hge⟩))
      exact ⟨hc2, hlt⟩
    have hpow := product_run_pow_le ha (n - j) j hj1 hrun
    have hjn_eq : j + (n - j) = n := by omega
    rw [hjn_eq] at hpow
    have haj : 1 ≤ a j := (OMA.R_oeis_a377027_R2.term_bounds ha j hj1).1
    have han : a n ≤ N := le_trans (OMA.R_oeis_a377027_R2.term_bounds ha n hn.1).2.1 hn.2
    have h2le : 2 ^ (n - j) ≤ N := by
      calc 2 ^ (n - j) = 2 ^ (n - j) * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ (n - j) * a j := Nat.mul_le_mul_left _ haj
        _ ≤ a n := hpow
        _ ≤ N := han
    have hlog : n - j ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide : 1 < 2) h2le
    omega
  have hNle : N ≤ S.card * (Nat.log 2 N + 1) := by
    calc N = (Finset.Icc 1 N).card := by simp
      _ ≤ (S.biUnion (fun j => Finset.Icc j (j + Nat.log 2 N))).card := Finset.card_le_card hcover
      _ ≤ ∑ j ∈ S, (Finset.Icc j (j + Nat.log 2 N)).card := Finset.card_biUnion_le
      _ = ∑ _j ∈ S, (Nat.log 2 N + 1) := by
          apply Finset.sum_congr rfl
          intro j _
          simp
          omega
      _ = S.card * (Nat.log 2 N + 1) := by simp
  have hSsub : S ⊆ ({1} : Finset ℕ) ∪
      ((Finset.Icc 1 N).filter isNovel) ∪ ((Finset.Icc 1 N).filter isReset) := by
    intro n hn
    simp only [S, Finset.mem_filter] at hn
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
    rcases hn.2 with rfl | hnov | hres
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨hn.1, hnov⟩)
    · exact Or.inr ⟨hn.1, hres⟩
  have hNov : ((Finset.Icc 1 N).filter isNovel).card ≤
      ((Finset.Icc 1 N).filter fun v => 0 < count a N v).card := by
    apply Finset.card_le_card_of_injOn (fun n => a (n - 1))
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have htb := OMA.R_oeis_a377027_R2.term_bounds ha (n - 1) (by omega)
      refine ⟨⟨htb.1, by omega⟩, ?_⟩
      exact lt_of_lt_of_le (OMA.R_oeis_a377027_R2.count_pos (by omega))
        (OMA.R_oeis_a377027_R2.count_mono (by omega))
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h2 := OMA.R_oeis_a377027_R2.two_visits (a := a) (i := n₁ - 1) (j := n₂ - 1)
          (by omega) (by omega) heq
        have hc1 := hn₂.2.2
        omega
      · have h2 := OMA.R_oeis_a377027_R2.two_visits (a := a) (i := n₂ - 1) (j := n₁ - 1)
          (by omega) (by omega) heq.symm
        have hc1 := hn₁.2.2
        omega
  have hRes : ((Finset.Icc 1 N).filter isReset).card ≤ count a N 1 := by
    unfold count
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hi, hreset⟩ := Finset.mem_filter.mp
      (show n ∈ (Finset.Icc 1 N).filter isReset from hn)
    exact (show n ∈ (Finset.Icc 1 N).filter (fun j => a j = 1) from
      Finset.mem_filter.mpr ⟨hi, (ha.2 n hreset.1).2.2 hreset.2.1 hreset.2.2⟩)
  have hScard : S.card ≤ ((Finset.Icc 1 N).filter fun v => 0 < count a N v).card +
      count a N 1 + 1 := by
    have h1 := Finset.card_le_card hSsub
    have h2 := Finset.card_union_le
      (({1} : Finset ℕ) ∪ ((Finset.Icc 1 N).filter isNovel))
      ((Finset.Icc 1 N).filter isReset)
    have h3 := Finset.card_union_le ({1} : Finset ℕ) ((Finset.Icc 1 N).filter isNovel)
    simp only [Finset.card_singleton] at h3
    omega
  exact le_trans hNle (Nat.mul_le_mul_right _ hScard)

/-- Hypothesis 1 (A377027 dynamics): multiplicities of all values `v ≥ 2` grow at most
polylogarithmically in `N`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a → ∃ d C : ℕ, ∀ N : ℕ,
    ((Finset.Icc 2 N).sup fun v => count a N v) ≤ C * (Nat.log 2 N + 1) ^ d

/-- Hypothesis 2 (smooth-number theory): for any fixed `d, C, k`, the count of
`max (1 + k * (Nat.log 2 N + 1)) (C * (Nat.log 2 N + 1) ^ d)`-smooth integers in `[1, N]`
cannot match `N / (Nat.log 2 N + 1) - (1 + k * (Nat.log 2 N + 1)) - 1` for all large `N`. -/
def H2 : Prop :=
  ∀ d C k : ℕ, ∃ N : ℕ, 2 ≤ N ∧
    (((Finset.Icc 1 N).filter fun m =>
        ∀ p ∈ m.primeFactors,
          p ≤ max (1 + k * (Nat.log 2 N + 1)) (C * (Nat.log 2 N + 1) ^ d)).card +
      (1 + k * (Nat.log 2 N + 1)) + 1) * (Nat.log 2 N + 1) < N

theorem main : H1 → H2 → OMA.R_oeis_a377027_R2.H1 := by
  intro h1 h2 a ha k
  by_contra hnot
  push Not at hnot
  obtain ⟨d, C, hC⟩ := h1 a ha
  obtain ⟨N, _hN2, hN⟩ := h2 d C k
  have hones : count a N 1 ≤ 1 + k * (Nat.log 2 N + 1) := dyadic_count_ones_le hnot N
  have hmax : max (count a N 1) ((Finset.Icc 2 N).sup fun v => count a N v) ≤
      max (1 + k * (Nat.log 2 N + 1)) (C * (Nat.log 2 N + 1) ^ d) :=
    max_le_max hones (hC N)
  have hdist := distinct_le_smooth ha N _ hmax
  have hlow := distinct_lower_bound ha N
  have hbound : (((Finset.Icc 1 N).filter fun v => 0 < count a N v).card +
      count a N 1 + 1) * (Nat.log 2 N + 1) ≤
      (((Finset.Icc 1 N).filter fun m =>
          ∀ p ∈ m.primeFactors,
            p ≤ max (1 + k * (Nat.log 2 N + 1)) (C * (Nat.log 2 N + 1) ^ d)).card +
        (1 + k * (Nat.log 2 N + 1)) + 1) * (Nat.log 2 N + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

end OMA.R_oeis_a377027_R2_H1_R1
