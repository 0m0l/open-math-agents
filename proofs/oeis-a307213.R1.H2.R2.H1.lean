import OMAReductions.R_oeis_a307213_R1_H2_R2

namespace OMA_aux307213

theorem psi_succ (n : ℕ) :
    Chebyshev.psi ((n+1 : ℕ) : ℝ) = Chebyshev.psi (n : ℝ) + ArithmeticFunction.vonMangoldt (n+1) := by
  simp only [Chebyshev.psi, Nat.floor_natCast]
  first
  | rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]
  | rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
  | simp [Finset.sum_range_succ]

theorem psi_diff (x m : ℕ) :
    Chebyshev.psi ((x+m : ℕ) : ℝ) - Chebyshev.psi (x : ℝ)
      = ∑ n ∈ Finset.Ioc x (x+m), ArithmeticFunction.vonMangoldt n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [(by omega : x + (m+1) = x + m + 1), psi_succ,
      Finset.sum_Ioc_succ_top (Nat.le_add_right x m), ← ih]
    ring

theorem pp_struct (n : ℕ) (hn : IsPrimePow n) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ p^k = n ∧ n.factorization n.minFac = k ∧
      ArithmeticFunction.vonMangoldt n = Real.log p := by
  rw [isPrimePow_nat_iff] at hn
  obtain ⟨p, k, hp, hk, rfl⟩ := hn
  have hm : (p^k).minFac = p := by
    have hne : p^k ≠ 1 := by
      have h1 := Nat.pow_le_pow_right hp.pos (show 1 ≤ k by omega)
      rw [pow_one] at h1
      have := hp.two_le
      omega
    have h1 : (p^k).minFac.Prime := Nat.minFac_prime hne
    exact (Nat.prime_dvd_prime_iff_eq h1 hp).mp (h1.dvd_of_dvd_pow (Nat.minFac_dvd _))
  refine ⟨p, k, hp, hk, rfl, ?_, ?_⟩
  · rw [hm, Nat.factorization_pow]
    simp [hp.factorization_self]
  · rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne', ArithmeticFunction.vonMangoldt_apply_prime hp]

theorem sep_aux (m n e h : ℕ) (hmn : m < n) (hm : h^2 < m^(e+2)) : m^(e+2) + h ≤ n^(e+2) := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at hm
    · exact h0
  have hA : 1 ≤ m^e := Nat.one_le_iff_ne_zero.mpr (pow_pos hm0 e).ne'
  have h2 : m^e ≤ (m+1)^e := Nat.pow_le_pow_left (Nat.le_succ m) e
  have h1 : (m+1)^(e+2) ≤ n^(e+2) := Nat.pow_le_pow_left (Nat.succ_le_of_lt hmn) (e+2)
  simp only [pow_add] at hm h1 ⊢
  have key : h ≤ 2*m^e*m := by
    by_contra hc
    push_neg at hc
    nlinarith [Nat.mul_le_mul hc.le hc.le, Nat.mul_le_mul hA (le_refl (m^e*m^2)),
      Nat.zero_le (m^e*(m^e*m^2))]
  nlinarith [Nat.mul_le_mul h2 (le_refl ((m+1)^2)), key, hA]

theorem sep (m n d h : ℕ) (hd : 2 ≤ d) (hmn : m < n) (hm : h^2 < m^d) : m^d + h ≤ n^d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  exact sep_aux m n e h hmn hm

theorem H1_holds : OMA.R_oeis_a307213_R1_H2_R2.H1 := by
  classical
  intro x h D hx hh hD empty
  rw [psi_diff]
  have hL0 : 0 ≤ Real.log ((x+h : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ x+h by omega))
  have maps : ∀ n ∈ (Finset.Ioc x (x+h)).filter IsPrimePow,
      n.factorization n.minFac ∈ Finset.Icc 2 D := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨h1, h2⟩, hpp⟩ := hn
    obtain ⟨p, k, hp, hk, rfl, hfac, -⟩ := pp_struct n hpp
    rw [hfac, Finset.mem_Icc]
    constructor
    · by_contra hk2
      have : k = 1 := by omega
      subst this
      rw [pow_one] at h1 h2
      exact empty p h1 h2 hp
    · by_contra hkD
      have a1 : 2^(D+1) ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega : D + 1 ≤ k)
      have a2 : 2^k ≤ p^k := Nat.pow_le_pow_left hp.two_le k
      rw [pow_succ] at a1
      first | omega | linarith
  have fiber : ∀ d ∈ Finset.Icc 2 D,
      ∑ n ∈ ((Finset.Ioc x (x+h)).filter IsPrimePow).filter
        (fun n => n.factorization n.minFac = d), ArithmeticFunction.vonMangoldt n
        ≤ Real.log ((x+h : ℕ) : ℝ) * (d:ℝ)⁻¹ := by
    intro d hd
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    have hbound : ∀ n ∈ ((Finset.Ioc x (x+h)).filter IsPrimePow).filter
        (fun n => n.factorization n.minFac = d),
        ArithmeticFunction.vonMangoldt n ≤ Real.log ((x+h : ℕ) : ℝ) * (d:ℝ)⁻¹ := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
      obtain ⟨⟨⟨h1, h2⟩, hpp⟩, hdn⟩ := hn
      obtain ⟨p, k, hp, hk, rfl, hfac, hvm⟩ := pp_struct n hpp
      have e1 : k = d := by rw [← hfac]; exact hdn
      subst e1
      rw [hvm]
      have hlog : (k:ℝ) * Real.log p ≤ Real.log ((x+h : ℕ) : ℝ) := by
        rw [← Real.log_pow]
        apply Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) k)
        exact_mod_cast h2
      have hk0 : (0:ℝ) < k := by exact_mod_cast hk
      rw [← div_eq_mul_inv, le_div_iff₀ hk0]
      first | (rw [mul_comm]; exact hlog) | linarith
    have hcard : (((Finset.Ioc x (x+h)).filter IsPrimePow).filter
        (fun n => n.factorization n.minFac = d)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_Ioc] at ha hb
      obtain ⟨⟨⟨a1, a2⟩, apow⟩, ad⟩ := ha
      obtain ⟨⟨⟨b1, b2⟩, bpow⟩, bd⟩ := hb
      obtain ⟨p, k, hp, hk, rfl, hfa, -⟩ := pp_struct a apow
      obtain ⟨q, k', hq, hk', rfl, hfb, -⟩ := pp_struct b bpow
      have e1 : k = d := by rw [← hfa]; exact ad
      have e2 : k' = d := by rw [← hfb]; exact bd
      subst e1 e2
      rcases lt_trichotomy p q with hpq | hpq | hpq
      · exfalso
        have := sep p q _ h hd2 hpq (lt_of_le_of_lt hh a1)
        linarith
      · rw [hpq]
      · exfalso
        have := sep q p _ h hd2 hpq (lt_of_le_of_lt hh b1)
        linarith
    refine (Finset.sum_le_card_nsmul _ _ _ hbound).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left (mul_nonneg hL0 (by positivity)) (by exact_mod_cast hcard)
  calc ∑ n ∈ Finset.Ioc x (x+h), ArithmeticFunction.vonMangoldt n
      = ∑ n ∈ (Finset.Ioc x (x+h)).filter IsPrimePow, ArithmeticFunction.vonMangoldt n := by
        rw [Finset.sum_filter_of_ne]
        intro n _ hn
        first
        | exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn
        | (rw [ArithmeticFunction.vonMangoldt_apply] at hn; split_ifs at hn with hh'
           · exact hh'
           · exact absurd rfl hn)
    _ = ∑ d ∈ Finset.Icc 2 D, ∑ n ∈ ((Finset.Ioc x (x+h)).filter IsPrimePow).filter
          (fun n => n.factorization n.minFac = d), ArithmeticFunction.vonMangoldt n := by
        first
        | exact (Finset.sum_fiberwise_of_maps_to maps _).symm
        | exact (Finset.sum_fiberwise_of_maps_to (g := fun n => n.factorization n.minFac) maps _).symm
        | rw [Finset.sum_fiberwise_of_maps_to maps]
    _ ≤ ∑ d ∈ Finset.Icc 2 D, Real.log ((x+h : ℕ) : ℝ) * (d:ℝ)⁻¹ := Finset.sum_le_sum fiber
    _ = _ := by rw [Finset.mul_sum]

end OMA_aux307213

theorem OMA.solution : OMA.R_oeis_a307213_R1_H2_R2.H1 := by
  exact OMA_aux307213.H1_holds
