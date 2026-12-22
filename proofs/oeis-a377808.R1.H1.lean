import OMAReductions.R_oeis_a377808_R1

-- Step oeis-a377808.R1.H1: hypothesis H1 of reduction oeis-a377808.R1
-- Credit: @AuraFamerCode
-- Both block sums have closed forms: Gauss's formula for `Icc 1 N`, and the
-- difference of the same formula at `p` and at `N` for `Ioc N p`.

open Finset

private lemma icc_sum (N : ℕ) : ∑ i ∈ Finset.Icc 1 N, i = N * (N + 1) / 2 := by
  have hset : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hset, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_range_id]
  simp only [Nat.nsmul_eq_mul, mul_one]
  have h1 := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self N)
  have h2 := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self N)
  have h3 : N * (N - 1) + 2 * N = N * (N + 1) := by
    rcases N with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      ring
  omega

private lemma ioc_sum (N p : ℕ) (h : N ≤ p) :
    ∑ i ∈ Finset.Ioc N p, i = (p - N) * (p + N + 1) / 2 := by
  have hdisj : Disjoint (Finset.Ioc N p) (Finset.Icc 1 N) := by
    simp only [Finset.disjoint_left, Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hunion : Finset.Ioc N p ∪ Finset.Icc 1 N = Finset.Icc 1 p := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hsum : ∑ x ∈ Finset.Ioc N p ∪ Finset.Icc 1 N, x =
      ∑ x ∈ Finset.Ioc N p, x + ∑ x ∈ Finset.Icc 1 N, x := Finset.sum_union hdisj
  rw [hunion, icc_sum, icc_sum] at hsum
  have hd : (p - N) * (p + N + 1) + N * (N + 1) = p * (p + 1) := by
    set q := p - N with hq
    have hqp : q + N = p := by rw [hq]; exact Nat.sub_add_cancel h
    have h1 : p + N + 1 = q + N + N + 1 := by rw [← hqp]
    calc q * (p + N + 1) + N * (N + 1)
        = q * (q + N + N + 1) + N * (N + 1) := by rw [h1]
      _ = (q + N) * ((q + N) + 1) := by ring
      _ = p * (p + 1) := by rw [hqp]
  have hle : N * (N + 1) ≤ p * (p + 1) := by nlinarith [h]
  have heven : Even ((p - N) * (p + N + 1)) := by
    have hsub : Even (p * (p + 1) - N * (N + 1)) := by
      rw [Nat.even_sub hle]
      exact ⟨fun _ => Nat.even_mul_succ_self N, fun _ => Nat.even_mul_succ_self p⟩
    rwa [← hd, Nat.add_sub_cancel] at hsub
  have hc := Nat.two_mul_div_two_of_even heven
  have ha := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self N)
  have hb := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self p)
  omega

theorem OMA.solution : OMA.R_oeis_a377808_R1.H1 := by
  intro N p h
  exact ⟨icc_sum N, ioc_sum N p h⟩

