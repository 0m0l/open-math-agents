import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H1_R1

-- Credit: @NathanNT
open Finset OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H1_R1.H1 := by
  intro n hn S roots
  let U := S \ roots
  let w (p : ℕ) := 1 / ((p : ℚ) - 1)
  have pick : ∀ p ∈ U, ∃ q ∈ S, q ∣ p + 1 := by
    intro p hp
    obtain ⟨hs, hnr⟩ := mem_sdiff.mp hp
    by_contra! h
    exact hnr (mem_filter.mpr ⟨hs, h⟩)
  choose! g hg using pick
  have sub : ∀ p ∈ U, p ∈ S := fun _ h => (mem_sdiff.mp h).1
  have prime : ∀ q ∈ S, Nat.Prime q :=
    fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have pos : ∀ q ∈ S, 0 < (q : ℚ) - 1 := by
    intro q h
    exact sub_pos.mpr (by exact_mod_cast (prime q h).one_lt)
  -- A singleton prime can occur in at most one shifted factor.
  have inj : Set.InjOn g ↑U := by
    intro p hp r hr h
    by_contra ne
    let q := g p
    have hq : q ∈ S := (hg p hp).1
    have nq : q ≠ 2 := by have := (mem_filter.mp hq).2.1; omega
    let F (z : ℕ) := 1 + z ^ n.factorization z
    have d : ∀ z ∈ U, g z ∣ F z := by
      intro z hz
      unfold F
      rw [(mem_filter.mp (sub z hz)).2.2, pow_one, add_comm]
      exact (hg z hz).2
    have big : q ^ 2 ∣ 2 * n := by
      have inside : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (mem_filter.mp (sub _ hp)).1
        · exact (mem_filter.mp (sub _ hr)).1
      have e : (∏ z ∈ ({p, r} : Finset ℕ), F z) ∣ ∏ z ∈ n.primeFactors, F z :=
        prod_dvd_prod_of_subset _ _ _ inside
      rw [prod_pair ne] at e
      rw [← prod_eq_two_mul hn, pow_two]
      exact dvd_trans (mul_dvd_mul (d p hp) (h.symm ▸ d r hr : g p ∣ F r)) e
    have b := ((prime q hq).pow_dvd_iff_le_factorization
      (show 2 * n ≠ 0 from mul_ne_zero (by decide) hn.2.ne')).mp big
    rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm nq),
      (mem_filter.mp hq).2.2] at b
    omega
  have bound : 2 * ∑ p ∈ U, w p ≤ ∑ q ∈ S, w q := by
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ U, w (g p) := by
        refine sum_le_sum ?_
        intro p hp
        obtain ⟨hq, hd⟩ := hg p hp
        have hle : 2 * g p ≤ p + 1 := by
          have hp3 := (mem_filter.mp (sub p hp)).2.1
          have hq3 := (mem_filter.mp hq).2.1
          obtain ⟨k, hk⟩ := hd
          have hk2 : 2 ≤ k := by
            by_contra! hlt
            interval_cases k <;> simp at hk <;> omega
          rw [hk, mul_comm 2]
          exact Nat.mul_le_mul_left _ hk2
        have le : 2 * (g p : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hle
        unfold w
        rw [← mul_div_assoc, div_le_div_iff₀ (pos p (sub p hp)) (pos (g p) hq)]
        linarith
      _ = ∑ q ∈ U.image g, w q := (sum_image inj).symm
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
          div_nonneg zero_le_one (pos p hp).le)
        intro q hq
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        exact (hg p hp).1
  have split : (∑ p ∈ U, w p) + ∑ p ∈ roots, w p = ∑ p ∈ S, w p :=
    sum_sdiff (show roots ⊆ S from filter_subset _ _)
  change (∑ p ∈ S, w p) ≤ 2 * ∑ p ∈ roots, w p
  linarith
