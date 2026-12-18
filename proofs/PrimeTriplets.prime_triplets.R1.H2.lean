import OMAReductions.R_PrimeTriplets_prime_triplets_R1

/-! The higher prime powers contribute sublinearly to the three-shift correlation. -/

-- Credit: @longvvy

open ArithmeticFunction Filter
open scoped BigOperators Topology

private theorem higherPower {m X : ℕ} (h : vonMangoldt m ≠ 0)
    (hn : ¬ m.Prime) (hm : m ≤ X) :
    ∃ p ≤ X.sqrt, ∃ k ≤ Nat.log 2 X, p ^ k = m := by
  obtain ⟨p, k, hp, hk, he⟩ :=
    (isPrimePow_nat_iff m).mp (vonMangoldt_ne_zero_iff.mp h)
  have hk₂ : 2 ≤ k := by
    by_contra! hsmall
    have : k = 1 := by omega
    subst k
    rw [pow_one] at he
    exact hn (he ▸ hp)
  have hpow : p ^ k ≤ X := he ▸ hm
  exact ⟨p, Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hp.pos hk₂).trans hpow),
    k, Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left hp.two_le k).trans hpow), he⟩

theorem OMA.solution : OMA.R_PrimeTriplets_prime_triplets_R1.H2 := by
  classical
  intro ε hε
  let X (N : ℕ) := N + 6
  let x (N : ℕ) : ℝ := X N
  let r (N : ℕ) : ℝ := x N ^ (1 / 16 : ℝ)
  let C : ℝ := 6 * (1 + 1 / Real.log 2)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hxlim : Tendsto x atTop atTop := by
    apply tendsto_atTop_mono (f := fun N : ℕ => (N : ℝ)) _ tendsto_natCast_atTop_atTop
    intro N
    dsimp [x, X]
    norm_num
  have hr4lim : Tendsto (fun N => r N ^ 4) atTop atTop := by
    have h := (_root_.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hxlim
    apply h.congr
    intro N
    change x N ^ (1 / 4 : ℝ) = (x N ^ (1 / 16 : ℝ)) ^ (4 : ℕ)
    rw [← Real.rpow_mul_natCast (by dsimp [x]; positivity)]
    norm_num
  have hlogev : ∀ᶠ N : ℕ in atTop, Real.log (x N) ≤ r N := by
    have h := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp_tendsto
      hxlim).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h] with N hN
    have hrn : 0 ≤ r N := by dsimp [r, x]; positivity
    change ‖Real.log (x N)‖ ≤ 1 * ‖r N‖ at hN
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrn, one_mul] at hN
    exact (le_abs_self _).trans hN
  filter_upwards [hlogev, hr4lim.eventually_ge_atTop (2 * C / ε),
    eventually_ge_atTop (6 : ℕ)] with N hlog hlarge hN
  let F (n : ℕ) := vonMangoldt n * vonMangoldt (n + 2) * vonMangoldt (n + 6)
  let bad := (Finset.range N).filter
    (fun n => ¬ (n.Prime ∧ (n + 2).Prime ∧ (n + 6).Prime))
  let support := bad.filter (fun n => F n ≠ 0)
  let offsets : Finset ℕ := {0, 2, 6}
  let codes := offsets ×ˢ (Finset.range ((X N).sqrt + 1) ×ˢ
    Finset.range (Nat.log 2 (X N) + 1))
  let decode (z : ℕ × (ℕ × ℕ)) := z.2.1 ^ z.2.2 - z.1
  have hsub : support ⊆ codes.image decode := by
    intro n hn
    obtain ⟨hbad, hF⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnN, hnP⟩ := Finset.mem_filter.mp hbad
    have hnlt := Finset.mem_range.mp hnN
    have cover (a : ℕ) (ha : a ∈ offsets) (ha6 : a ≤ 6)
        (hna : vonMangoldt (n + a) ≠ 0) (hnaP : ¬ (n + a).Prime) :
        n ∈ codes.image decode := by
      obtain ⟨p, hp, k, hk, he⟩ := higherPower hna hnaP (show n+a ≤ X N by
        dsimp [X]; omega)
      refine Finset.mem_image.mpr ⟨(a,p,k), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp),
            Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩⟩
      · dsimp [decode]
        omega
    have hf₀ : vonMangoldt n ≠ 0 := fun h => hF (by simp [F, h])
    have hf₂ : vonMangoldt (n + 2) ≠ 0 := fun h => hF (by simp [F, h])
    have hf₆ : vonMangoldt (n + 6) ≠ 0 := fun h => hF (by simp [F, h])
    by_cases h₀ : n.Prime
    · by_cases h₂ : (n + 2).Prime
      · exact cover 6 (by simp [offsets]) (by decide) hf₆ (fun h₆ => hnP ⟨h₀,h₂,h₆⟩)
      · exact cover 2 (by simp [offsets]) (by decide) hf₂ h₂
    · exact cover 0 (by simp [offsets]) (by decide) (by simpa using hf₀)
        (by simpa using h₀)
  have hx1 : 1 ≤ x N := by
    dsimp [x, X]
    push_cast
    have h : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith
  have hr1 : 1 ≤ r N := Real.one_le_rpow hx1 (by norm_num)
  have hr16 : r N ^ (16 : ℕ) = x N := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast (by linarith)]
    norm_num
  have hsqrt : ((X N).sqrt : ℝ) ≤ r N ^ 8 := by
    have hs : ((X N).sqrt : ℝ) ^ 2 ≤ x N := by
      dsimp only [x]
      exact_mod_cast Nat.sqrt_le' (X N)
    have hr8 : (r N ^ 8) ^ 2 = x N := by rw [← pow_mul]; exact hr16
    by_contra! hh
    have hlo : 0 ≤ r N ^ 8 := by positivity
    nlinarith only [hs, hr8, mul_pos (sub_pos.mpr hh)
      (show 0 < ((X N).sqrt : ℝ) + r N ^ 8 by linarith)]
  have hlogNat : (Nat.log 2 (X N) : ℝ) ≤ r N / Real.log 2 := by
    apply (le_div_iff₀ hlog2).mpr
    have hnlog := Nat.pow_log_le_self 2 (show X N ≠ 0 by simp [X])
    have hcast : (2 : ℝ) ^ Nat.log 2 (X N) ≤ x N := by
      dsimp only [x]
      exact_mod_cast hnlog
    have h := Real.strictMonoOn_log.monotoneOn
      (show (2 : ℝ) ^ Nat.log 2 (X N) ∈ Set.Ioi 0 by
        exact pow_pos (by norm_num : (0 : ℝ) < 2) _)
      (show x N ∈ Set.Ioi 0 by exact lt_of_lt_of_le zero_lt_one hx1) hcast
    rw [Real.log_pow] at h
    exact h.trans hlog
  have hcard : (support.card : ℝ) ≤ C * r N ^ 9 := by
    have hcount := (Finset.card_le_card hsub).trans Finset.card_image_le
    have hcount' : (support.card : ℝ) ≤
        3 * (((X N).sqrt : ℝ) + 1) * ((Nat.log 2 (X N) : ℝ) + 1) := by
      have hNat : support.card ≤ 3 * ((X N).sqrt + 1) * (Nat.log 2 (X N) + 1) := by
        simpa [codes, offsets, mul_assoc] using hcount
      exact_mod_cast hNat
    have hr8one : 1 ≤ r N ^ 8 := one_le_pow₀ hr1
    have hp : ((X N).sqrt : ℝ) + 1 ≤ 2 * r N ^ 8 := by linarith
    have hk : (Nat.log 2 (X N) : ℝ) + 1 ≤ (1 + 1 / Real.log 2) * r N := by
      have h := add_le_add hlogNat hr1
      calc
        _ ≤ r N / Real.log 2 + r N := h
        _ = _ := by rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul, add_comm]
    calc
      _ ≤ _ := hcount'
      _ ≤ (3 * (2 * r N ^ 8)) * ((1 + 1 / Real.log 2) * r N) := by
        gcongr
      _ = C * r N ^ 9 := by dsimp [C]; ring
  have hterm (n : ℕ) (hn : n ∈ support) : F n ≤ r N ^ 3 := by
    have hnN := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    have bound (m : ℕ) (hm : m ≤ X N) : vonMangoldt m ≤ r N := by
      by_cases hm0 : m = 0
      · subst m
        have hz : vonMangoldt 0 = 0 := ArithmeticFunction.map_zero
        rw [hz]
        linarith
      · have hmc : (m : ℝ) ≤ x N := by
          dsimp only [x]
          exact_mod_cast hm
        exact vonMangoldt_le_log.trans ((Real.strictMonoOn_log.monotoneOn
          (by simpa using (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0) : (0 : ℝ) < m))
          (by exact lt_of_lt_of_le zero_lt_one hx1) hmc).trans hlog)
    have h₀ := bound n (by dsimp [X]; omega)
    have h₂ := bound (n + 2) (by dsimp [X]; omega)
    have h₆ := bound (n + 6) (by dsimp [X]; omega)
    have h := mul_le_mul (mul_le_mul h₀ h₂ vonMangoldt_nonneg (by linarith))
      h₆ vonMangoldt_nonneg (by positivity : 0 ≤ r N * r N)
    simpa [F, pow_succ] using h
  change ∑ n ∈ bad, F n ≤ _
  calc
    _ = ∑ n ∈ support, F n := by simpa [support] using
      (Finset.sum_filter_of_ne (s := bad) (f := F) (p := fun n => F n ≠ 0)
        (fun _ _ h => h)).symm
    _ ≤ (support.card : ℝ) * r N ^ 3 := by
      simpa [nsmul_eq_mul] using (Finset.sum_le_sum hterm)
    _ ≤ C * r N ^ 12 := by
      calc
        _ ≤ (C * r N ^ 9) * r N ^ 3 :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
    _ ≤ (ε / 2) * x N := by
      have h := (div_le_iff₀ hε).mp hlarge
      have ht : C ≤ ε / 2 * r N ^ 4 := by dsimp [r] at h ⊢; linarith
      calc
        _ ≤ (ε / 2 * r N ^ 4) * r N ^ 12 :=
          mul_le_mul_of_nonneg_right ht (by positivity)
        _ = (ε / 2) * x N := by rw [← hr16]; ring
    _ ≤ ε * (N : ℝ) := by
      have hnx : x N ≤ 2 * (N : ℝ) := by
        have hN' : (6 : ℝ) ≤ N := by exact_mod_cast hN
        dsimp [x, X]
        push_cast
        linarith
      nlinarith only [mul_le_mul_of_nonneg_left hnx (show 0 ≤ ε / 2 by positivity)]

